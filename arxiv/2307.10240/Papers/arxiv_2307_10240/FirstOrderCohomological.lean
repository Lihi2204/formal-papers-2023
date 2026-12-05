module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Thurnher, George Haller, Shobhit
   Jain, "Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
   Systems under Parametric Resonance", arXiv:2307.10240v1, https://arxiv.org/abs/2307.10240.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2307_10240.FirstOrderSetup
public import Papers.arxiv_2307_10240.MultiIndex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First-Order Autonomous and Non-Autonomous Cohomological Equations

Formalizes Appendix A.3 of Thomas Thurnher, George Haller,
and Shobhit Jain, *Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
Systems under Parametric Resonance* (`arXiv:2307.10240v1`), under standard Lean axioms.

## Main declarations
* Autonomous SSM: `firstOrderAutInvarianceAt`, `firstOrderAutInvarianceAt_single_one_iff`,
  `forall_firstOrderAutInvarianceAt_single_one_iff`, `firstOrderAutOp`, `firstOrderAutRHS`,
  `firstOrderAutRHS_congr_lt`, `firstOrderAutInvarianceAt_iff_cohomological`,
  `firstOrderAut_normalForm_iff`, `existsUnique_firstOrderAut_solution`.
* Non-autonomous SSM: `firstOrderNonautInvarianceAt`, `coeff_sum_mul_subst_pderiv`,
  `firstOrderNonautOp`, `firstOrderNonautRHS`, `firstOrderNonautRHS_congr_lt`,
  `firstOrderNonautInvarianceAt_iff_cohomological`, `firstOrderNonautRHS_zero`,
  `firstOrderNonautInvarianceAt_zero_iff`, `firstOrderNonaut_normalForm_iff`,
  `firstOrderNonaut_normalForm_zero_iff`, `firstOrder_nonaut_sign_counterexample`.

## Source correspondence
* `\label{app_eq:AutSSMParam}`,
  `\label{app_eq:Hom_Aut_First}`: Section 1 and Section 2 declarations above.
* `\label{eq:NonAutSSMexp}`,
  `\label{app_eq:InvEqOrder0}`: Section 3 declarations above.

## Formalization Notes
* `\label{app_eq:InvEqOrder0}` (line 1855 of `arXiv:2307.10240v1`): specializing
  `\label{app_eq:Hom_NonAut_First}` to `m = 0` yields `- G_{0,\kappa}` rather than `+ G_{0,\kappa}`
  (`firstOrderNonautRHS_zero`, `firstOrderNonautInvarianceAt_zero_iff`).
* Line 1914 of `arXiv:2307.10240v1`: `(u_i)^* \mathcal{L}_{m,\kappa} X_{m,\kappa} = 0` yields
  `S^i_{m,\kappa} = - (u_i)^* \mathcal{C}_{m,\kappa}` (`firstOrderNonaut_normalForm_iff`), while at
  `m = 0` both signs cancel so line 1916 holds (`firstOrderNonaut_normalForm_zero_iff`,
  `firstOrder_nonaut_sign_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2307_10240

open Matrix MvPowerSeries

/-! ### 1. Autonomous First-Order Formal Power Series Invariance -/

section AutDefs
variable {ι : Type*} [Fintype ι] {M : ℕ} (A B : Matrix ι ι ℂ) (F : ι → MvPowerSeries ι ℂ)
  (W : ι → MvPowerSeries (Fin M) ℂ) (R : Fin M → MvPowerSeries (Fin M) ℂ) (m : Fin M →₀ ℕ)

/-- Coefficient-level autonomous first-order invariance equation at multi-index `m`. -/
def firstOrderAutInvarianceAt : Prop := B *ᵥ (fun l ↦ coeff m (formalDirDeriv W R l)) =
  A *ᵥ (fun l ↦ coeff m (W l)) + fun l ↦ coeff m (MvPowerSeries.subst W (F l))
theorem firstOrderAutInvarianceAt_def : firstOrderAutInvarianceAt A B F W R m =
  (B *ᵥ (fun l ↦ coeff m (formalDirDeriv W R l)) =
    A *ᵥ (fun l ↦ coeff m (W l)) + fun l ↦ coeff m (MvPowerSeries.subst W (F l))) := rfl
@[simp, grind =] theorem firstOrderAutInvarianceAt_iff : firstOrderAutInvarianceAt A B F W R m ↔
  B *ᵥ (fun l ↦ coeff m (formalDirDeriv W R l)) =
    A *ᵥ (fun l ↦ coeff m (W l)) + fun l ↦ coeff m (MvPowerSeries.subst W (F l)) := Iff.rfl
end AutDefs

private lemma coeff_zero_subst {ι σ : Type*} [Finite ι] {W : ι → MvPowerSeries σ ℂ}
    (hW0 : ∀ l, constantCoeff (W l) = 0) (P : MvPowerSeries ι ℂ) :
    coeff 0 (MvPowerSeries.subst W P) = constantCoeff P := by
  rw [coeff_subst_eq_finsum_vecCompCoeff hW0, finsum_eq_single _ 0]; · simp
  · intro n hn; have hpos : (0 : σ →₀ ℕ).degree < n.degree := by
      simpa [Nat.pos_iff_ne_zero, Finsupp.degree_eq_zero_iff] using hn
    simp [vecCompCoeff_eq_zero_of_degree_lt hW0 hpos]

private lemma coeff_subst_eq_zero_of_degree_le_one {ι σ : Type*} [Finite ι]
    {W : ι → MvPowerSeries σ ℂ} (hW0 : ∀ l, constantCoeff (W l) = 0) {F_l : MvPowerSeries ι ℂ}
    (hF : ∀ n : ι →₀ ℕ, n.degree ≤ 1 → coeff n F_l = 0) {m : σ →₀ ℕ} (hm : m.degree ≤ 1) :
    coeff m (MvPowerSeries.subst W F_l) = 0 := by
  rw [coeff_subst_eq_finsum_vecCompCoeff hW0]; refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  by_cases hn : n.degree ≤ 1; · simp [hF n hn]
  · simp [vecCompCoeff_eq_zero_of_degree_lt hW0 (by omega : m.degree < n.degree)]

section AutLeadingOrder
variable {ι : Type*} [Fintype ι] {M : ℕ} (A B : Matrix ι ι ℂ) {F : ι → MvPowerSeries ι ℂ}
  {W : ι → MvPowerSeries (Fin M) ℂ} {R : Fin M → MvPowerSeries (Fin M) ℂ}

/-- At `m = 0`, constant-free `W` and `R` with strictly nonlinear `F` satisfy invariance. -/
theorem firstOrderAutInvarianceAt_zero (hW0 : ∀ l, constantCoeff (W l) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0) :
    firstOrderAutInvarianceAt A B F W R 0 := by
  have hdir : (fun l ↦ coeff (0 : Fin M →₀ ℕ) (formalDirDeriv W R l)) = 0 := funext fun l ↦ by
    rw [coeff_formalDirDeriv_nonaut_left W R (fun j l' ↦ coeff (Finsupp.single j 1) (W l'))
      l (fun _ ↦ rfl) 0]; simp [hR0]
  rw [firstOrderAutInvarianceAt_iff, hdir,
    show (fun l ↦ coeff (0 : Fin M →₀ ℕ) (W l)) = 0 from funext fun l ↦ by simpa using hW0 l,
    show (fun l ↦ coeff (0 : Fin M →₀ ℕ) (MvPowerSeries.subst W (F l))) = 0 from
      funext fun l ↦ coeff_subst_eq_zero_of_degree_le_one hW0 (hF l) (by simp)]; simp

/-- At `Finsupp.single i 1`, autonomous invariance reduces to the linear tangent-space equation. -/
theorem firstOrderAutInvarianceAt_single_one_iff (hW0 : ∀ l, constantCoeff (W l) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0) (i : Fin M) :
    firstOrderAutInvarianceAt A B F W R (Finsupp.single i 1) ↔ B *ᵥ (fun l ↦ ∑ j : Fin M,
      coeff (Finsupp.single j 1) (W l) * coeff (Finsupp.single i 1) (R j)) =
        A *ᵥ (fun l ↦ coeff (Finsupp.single i 1) (W l)) := by
  have hdir : (fun l ↦ coeff (Finsupp.single i 1) (formalDirDeriv W R l)) = fun l ↦
      ∑ j : Fin M, coeff (Finsupp.single j 1) (W l) * coeff (Finsupp.single i 1) (R j) := by
    ext l; rw [coeff_formalDirDeriv_nonaut_left W R (fun j l' ↦ coeff (Finsupp.single j 1) (W l'))
      l (fun _ ↦ rfl) (Finsupp.single i 1)]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uk huk ↦ ?_)
    have hk0 : uk.2 = 0 :=
      (Finsupp.degree_eq_zero_iff uk.2).mp (by simpa using (Finset.mem_filter.mp huk).2)
    simpa [hk0] using Or.inr (hR0 j)
  rw [firstOrderAutInvarianceAt_iff, hdir,
    show (fun l ↦ coeff (Finsupp.single i 1) (MvPowerSeries.subst W (F l))) = 0 from
      funext fun l ↦ coeff_subst_eq_zero_of_degree_le_one hW0 (hF l) (by simp), add_zero]

/-- Pointwise leading-order autonomous invariance for diagonal `R` and tangent vectors `v`. -/
theorem firstOrderAutInvarianceAt_single_one_eigenproblem_iff {v : Fin M → ι → ℂ} {lam : Fin M → ℂ}
    (hW0 : ∀ l, constantCoeff (W l) = 0) (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0)
    (hW1 : ∀ j l, coeff (Finsupp.single j 1) (W l) = v j l)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0) (i : Fin M) :
    firstOrderAutInvarianceAt A B F W R (Finsupp.single i 1) ↔ (A - lam i • B) *ᵥ v i = 0 := by
  rw [firstOrderAutInvarianceAt_single_one_iff A B hW0 hR0 hF i,
    show (fun l ↦ ∑ j : Fin M,
        coeff (Finsupp.single j 1) (W l) * coeff (Finsupp.single i 1) (R j)) = lam i • v i by
      ext l; simp [hW1, hR1, mul_comm],
    show (fun l ↦ coeff (Finsupp.single i 1) (W l)) = v i from funext (hW1 i),
    Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero, eq_comm]

/-- Leading-order autonomous invariance across all `i` iff `(A - lam i • B) *ᵥ v i = 0`. -/
theorem forall_firstOrderAutInvarianceAt_single_one_iff {v : Fin M → ι → ℂ} {lam : Fin M → ℂ}
    (hW0 : ∀ l, constantCoeff (W l) = 0) (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0)
    (hW1 : ∀ j l, coeff (Finsupp.single j 1) (W l) = v j l)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0) :
    (∀ i, firstOrderAutInvarianceAt A B F W R (Finsupp.single i 1)) ↔
      ∀ i, (A - lam i • B) *ᵥ v i = 0 :=
  forall_congr' (firstOrderAutInvarianceAt_single_one_eigenproblem_iff A B hW0 hR0 hF hW1 hR1)
end AutLeadingOrder

/-! ### 2. Higher-Order Autonomous Cohomological Equation and Normal Form -/

/-- Autonomous first-order cohomological matrix operator `A - spectralSum lam m • B`. -/
def firstOrderAutOp {ι : Type*} {M : ℕ} (A B : Matrix ι ι ℂ) (lam : Fin M → ℂ)
    (m : Fin M →₀ ℕ) : Matrix ι ι ℂ := A - spectralSum lam m • B
theorem firstOrderAutOp_def {ι : Type*} {M : ℕ} (A B : Matrix ι ι ℂ) (lam : Fin M → ℂ)
    (m : Fin M →₀ ℕ) : firstOrderAutOp A B lam m = A - spectralSum lam m • B := rfl
@[simp, grind =] theorem firstOrderAutOp_apply {ι : Type*} {M : ℕ} (A B : Matrix ι ι ℂ)
    (lam : Fin M → ℂ) (m : Fin M →₀ ℕ) (i j : ι) :
    firstOrderAutOp A B lam m i j = A i j - spectralSum lam m * B i j := rfl

section AutRHSDefs
variable {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι ι ℂ) (F : ι → MvPowerSeries ι ℂ)
  (W : ι → MvPowerSeries (Fin M) ℂ) (R : Fin M → MvPowerSeries (Fin M) ℂ) (m : Fin M →₀ ℕ)

/-- Lower-order right-hand side vector of the higher-order autonomous cohomological equation. -/
noncomputable def firstOrderAutRHS : ι → ℂ :=
  (∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
      (fun uk : (Fin M →₀ ℕ) × (Fin M →₀ ℕ) ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
    ((uk.1 j : ℂ) * coeff uk.2 (R j)) • (B *ᵥ fun l ↦ coeff uk.1 (W l))) -
    fun l ↦ ∑ᶠ n : ι →₀ ℕ, coeff n (F l) * vecCompCoeff W n m
theorem firstOrderAutRHS_def : firstOrderAutRHS B F W R m =
  (∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
      (fun uk : (Fin M →₀ ℕ) × (Fin M →₀ ℕ) ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
    ((uk.1 j : ℂ) * coeff uk.2 (R j)) • (B *ᵥ fun l ↦ coeff uk.1 (W l))) -
    fun l ↦ ∑ᶠ n : ι →₀ ℕ, coeff n (F l) * vecCompCoeff W n m := rfl
end AutRHSDefs

private lemma mulVec_finset_sum {ι α : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (s : Finset α)
    (f : α → ι → ℂ) : B *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, B *ᵥ f a := by
  ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma mulVec_decomp3 {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι ι ℂ) (s : ℂ)
    (x rem : ι → ℂ) (v : Fin M → ι → ℂ) (r : Fin M → ℂ) :
    B *ᵥ (fun l ↦ s * x l + (∑ j : Fin M, v j l * r j) + rem l) =
      s • (B *ᵥ x) + (∑ j : Fin M, r j • (B *ᵥ v j)) + B *ᵥ rem := by
  rw [show (fun l ↦ s * x l + (∑ j : Fin M, v j l * r j) + rem l) =
      s • x + (∑ j : Fin M, r j • v j) + rem by ext l; simp [Finset.sum_apply, mul_comm],
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_finset_sum]
  simp only [Matrix.mulVec_smul]

private lemma dotProduct_sub_smul_mulVec {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} {u : ι → ℂ}
    {lam_i mu : ℂ} (hu : Matrix.vecMul (star u) (A - lam_i • B) = 0) (x : ι → ℂ) :
    dotProduct (star u) ((A - mu • B) *ᵥ x) = (lam_i - mu) * dotProduct (star u) (B *ᵥ x) := by
  have huA : Matrix.vecMul (star u) A = lam_i • Matrix.vecMul (star u) B :=
    sub_eq_zero.mp (by simpa [Matrix.vecMul_sub, Matrix.vecMul_smul] using hu)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    Matrix.dotProduct_mulVec, huA, smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul,
    smul_eq_mul, sub_mul]

private lemma normalForm_proj_iff {ι : Type*} [Fintype ι] {M : ℕ} {B : Matrix ι ι ℂ}
    {u v : Fin M → ι → ℂ} {i : Fin M} {lhs rhs : ι → ℂ} {coeff_m : Fin M → ℂ}
    (hnorm : ∀ j, dotProduct (star (u i)) (B *ᵥ v j) = if i = j then 1 else 0)
    (hsol : lhs = (∑ j : Fin M, coeff_m j • (B *ᵥ v j)) + rhs) :
    dotProduct (star (u i)) lhs = 0 ↔ coeff_m i = -dotProduct (star (u i)) rhs := by
  rw [hsol, dotProduct_add, dotProduct_sum]; simp only [dotProduct_smul, hnorm, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact ⟨eq_neg_of_add_eq_zero_left, fun h ↦ by rw [h, neg_add_cancel]⟩

private lemma existsUnique_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℂ}
    (hdet : IsUnit L.det) (rhs : ι → ℂ) : ∃! x : ι → ℂ, L *ᵥ x = rhs :=
  ⟨L⁻¹ *ᵥ rhs, by dsimp only; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec], fun x hx ↦ by
    rw [← one_mulVec x, ← nonsing_inv_mul _ hdet, ← mulVec_mulVec, hx]⟩

section AutCohomological
variable {ι : Type*} [Fintype ι] {M : ℕ} {v : Fin M → ι → ℂ} {lam : Fin M → ℂ} {m : Fin M →₀ ℕ}

/-- Strict `< m.degree` dependence of `firstOrderAutRHS` for constant-free `W` and nonlinear `F`. -/
theorem firstOrderAutRHS_congr_lt (B : Matrix ι ι ℂ) {F : ι → MvPowerSeries ι ℂ}
    {W₁ W₂ : ι → MvPowerSeries (Fin M) ℂ} {R₁ R₂ : Fin M → MvPowerSeries (Fin M) ℂ}
    (hW₁0 : ∀ l, constantCoeff (W₁ l) = 0) (hW₂0 : ∀ l, constantCoeff (W₂ l) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0)
    (hW : ∀ l (u : Fin M →₀ ℕ), u.degree < m.degree → coeff u (W₁ l) = coeff u (W₂ l))
    (hR : ∀ j (u : Fin M →₀ ℕ), u.degree < m.degree → coeff u (R₁ j) = coeff u (R₂ j)) :
    firstOrderAutRHS B F W₁ R₁ m = firstOrderAutRHS B F W₂ R₂ m := by
  rw [firstOrderAutRHS_def, firstOrderAutRHS_def]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uk huk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at huk
    have hdeg : uk.1.degree + uk.2.degree = m.degree + 1 := by
      simpa [map_add] using congr_arg Finsupp.degree huk.1
    rw [hR j uk.2 (by omega), show (fun l ↦ coeff uk.1 (W₁ l)) = fun l ↦ coeff uk.1 (W₂ l) from
      funext fun l ↦ hW l uk.1 huk.2.2]
  · ext l; refine finsum_congr fun n ↦ ?_
    by_cases hn : n.degree ≤ 1; · simp [hF l n hn]
    · rw [vecCompCoeff_congr_lt hW₁0 hW₂0 (by omega) hW]

/-- Higher-order (`2 ≤ m.degree`) autonomous formal invariance iff cohomological equation at `m`. -/
theorem firstOrderAutInvarianceAt_iff_cohomological (A B : Matrix ι ι ℂ)
    (F : ι → MvPowerSeries ι ℂ) {W : ι → MvPowerSeries (Fin M) ℂ}
    {R : Fin M → MvPowerSeries (Fin M) ℂ} (hW0 : ∀ l, constantCoeff (W l) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hW1 : ∀ j l, coeff (Finsupp.single j 1) (W l) = v j l)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0)
    (hm : 2 ≤ m.degree) :
    firstOrderAutInvarianceAt A B F W R m ↔ firstOrderAutOp A B lam m *ᵥ (fun l ↦ coeff m (W l)) =
      (∑ j : Fin M, coeff m (R j) • (B *ᵥ v j)) + firstOrderAutRHS B F W R m := by
  rw [firstOrderAutInvarianceAt_iff, firstOrderAutOp_def, firstOrderAutRHS_def]
  simp_rw [coeff_formalDirDeriv_autonomous_decomp W R v lam _ hR0 (fun j ↦ hW1 j _) hR1 hm,
    coeff_subst_eq_finsum_vecCompCoeff hW0 _ m]
  let S := fun j : Fin M ↦ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
    (fun uk : (Fin M →₀ ℕ) × (Fin M →₀ ℕ) ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree)
  have hrem : B *ᵥ (fun l ↦ ∑ j : Fin M, ∑ uk ∈ S j,
      coeff uk.1 (W l) * (uk.1 j : ℂ) * coeff uk.2 (R j)) = ∑ j : Fin M, ∑ uk ∈ S j,
        ((uk.1 j : ℂ) * coeff uk.2 (R j)) • (B *ᵥ fun l ↦ coeff uk.1 (W l)) := by
    rw [show (fun l ↦ _) = ∑ j : Fin M, ∑ uk ∈ S j,
        ((uk.1 j : ℂ) * coeff uk.2 (R j)) • fun l ↦ coeff uk.1 (W l) by
      ext l; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [mulVec_finset_sum, Matrix.mulVec_smul]
  rw [mulVec_decomp3 B (spectralSum lam m) (fun l ↦ coeff m (W l)) _ v (fun j ↦ coeff m (R j)),
    hrem, Matrix.sub_mulVec, Matrix.smul_mulVec]
  constructor <;> intro h <;> ext l <;> have hl := congr_fun h l <;>
    simp only [Pi.add_apply, Pi.sub_apply] at hl ⊢ <;> linear_combination -hl

/-- Graph-style (`R_m = 0`) inverse formula when `firstOrderAutOp A B lam m` is nonsingular. -/
theorem firstOrderAut_graphStyle_eq_inv_mulVec_iff [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (F : ι → MvPowerSeries ι ℂ) (W : ι → MvPowerSeries (Fin M) ℂ)
    (R : Fin M → MvPowerSeries (Fin M) ℂ) (hdet : IsUnit (firstOrderAutOp A B lam m).det)
    (W_m : ι → ℂ) : firstOrderAutOp A B lam m *ᵥ W_m = firstOrderAutRHS B F W R m ↔
      W_m = (firstOrderAutOp A B lam m)⁻¹ *ᵥ firstOrderAutRHS B F W R m :=
  ⟨fun h ↦ by rw [← one_mulVec W_m, ← nonsing_inv_mul _ hdet, ← mulVec_mulVec, h],
    fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩

/-- Unique autonomous cohomological solution `W_m` when `firstOrderAutOp` is nonsingular. -/
theorem existsUnique_firstOrderAut_solution [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (F : ι → MvPowerSeries ι ℂ) (W : ι → MvPowerSeries (Fin M) ℂ)
    (R : Fin M → MvPowerSeries (Fin M) ℂ) (v : Fin M → ι → ℂ)
    (hdet : IsUnit (firstOrderAutOp A B lam m).det) (R_m : Fin M → ℂ) :
    ∃! W_m : ι → ℂ, firstOrderAutOp A B lam m *ᵥ W_m =
      (∑ j : Fin M, R_m j • (B *ᵥ v j)) + firstOrderAutRHS B F W R m :=
  existsUnique_mulVec_eq hdet _
end AutCohomological

section AutProjection
variable {ι : Type*} [Fintype ι] {M : ℕ} {A B : Matrix ι ι ℂ} {u v : Fin M → ι → ℂ}
  {lam : Fin M → ℂ} {F : ι → MvPowerSeries ι ℂ} {W : ι → MvPowerSeries (Fin M) ℂ}
  {R : Fin M → MvPowerSeries (Fin M) ℂ} {i : Fin M} {W_m : ι → ℂ} {R_m : Fin M → ℂ}

/-- Pairing `u i` with `firstOrderAutOp A B lam m *ᵥ x` scales by `lam i - spectralSum lam m`. -/
theorem dotProduct_firstOrderAutOp_mulVec (hu : Matrix.vecMul (star (u i)) (A - lam i • B) = 0)
    (m : Fin M →₀ ℕ) (x : ι → ℂ) : dotProduct (star (u i)) (firstOrderAutOp A B lam m *ᵥ x) =
      (lam i - spectralSum lam m) * dotProduct (star (u i)) (B *ᵥ x) :=
  dotProduct_sub_smul_mulVec hu x

/-- At exact autonomous resonance `spectralSum lam m = lam i`, `firstOrderAutOp *ᵥ x ⊥ u i`. -/
theorem dotProduct_firstOrderAutOp_eq_zero_of_resonance
    (hu : Matrix.vecMul (star (u i)) (A - lam i • B) = 0) {m : Fin M →₀ ℕ}
    (hres : spectralSum lam m = lam i) (x : ι → ℂ) :
    dotProduct (star (u i)) (firstOrderAutOp A B lam m *ᵥ x) = 0 := by
  rw [dotProduct_firstOrderAutOp_mulVec hu, hres, sub_self, zero_mul]

/-- Autonomous normal-form reduced-dynamics projection under `B`-biorthogonal normalization. -/
theorem firstOrderAut_normalForm_iff {m : Fin M →₀ ℕ}
    (hnorm : ∀ j, dotProduct (star (u i)) (B *ᵥ v j) = if i = j then 1 else 0)
    (hsol : firstOrderAutOp A B lam m *ᵥ W_m =
      (∑ j : Fin M, R_m j • (B *ᵥ v j)) + firstOrderAutRHS B F W R m) :
    dotProduct (star (u i)) (firstOrderAutOp A B lam m *ᵥ W_m) = 0 ↔
      R_m i = -dotProduct (star (u i)) (firstOrderAutRHS B F W R m) :=
  normalForm_proj_iff hnorm hsol

/-- Exact autonomous resonance forces `R_m i = -dotProduct (star (u i)) (firstOrderAutRHS ...)`. -/
theorem firstOrderAut_resonant_solvability {m : Fin M →₀ ℕ}
    (hu : Matrix.vecMul (star (u i)) (A - lam i • B) = 0)
    (hnorm : ∀ j, dotProduct (star (u i)) (B *ᵥ v j) = if i = j then 1 else 0)
    (hres : spectralSum lam m = lam i)
    (hsol : firstOrderAutOp A B lam m *ᵥ W_m =
      (∑ j : Fin M, R_m j • (B *ᵥ v j)) + firstOrderAutRHS B F W R m) :
    R_m i = -dotProduct (star (u i)) (firstOrderAutRHS B F W R m) :=
  (firstOrderAut_normalForm_iff hnorm hsol).mp
    (dotProduct_firstOrderAutOp_eq_zero_of_resonance hu hres W_m)
end AutProjection

/-! ### 3. Non-Autonomous First-Order Cohomological Equation and Order-0 Sign Analysis -/

section NonautDefs
variable {ι : Type*} [Fintype ι] {M K : ℕ} (A B : Matrix ι ι ℂ) (F G_kappa : ι → MvPowerSeries ι ℂ)
  (W X_kappa : ι → MvPowerSeries (Fin M) ℂ) (R S_kappa : Fin M → MvPowerSeries (Fin M) ℂ)
  (Omega : Fin K → ℝ) (m : Fin M →₀ ℕ) (kappa : Fin K → ℤ)

/-- Coefficient-level non-autonomous first-order invariance equation at `(m, kappa)`. -/
def firstOrderNonautInvarianceAt : Prop :=
  B *ᵥ (fun l ↦ coeff m (formalDirDeriv W S_kappa l) + coeff m (formalDirDeriv X_kappa R l) +
      (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (X_kappa l)) =
    A *ᵥ (fun l ↦ coeff m (X_kappa l)) +
      (fun l ↦ coeff m (∑ j : ι, X_kappa j * MvPowerSeries.subst W (pderiv j (F l)))) +
      fun l ↦ coeff m (MvPowerSeries.subst W (G_kappa l))
theorem firstOrderNonautInvarianceAt_def :
    firstOrderNonautInvarianceAt A B F G_kappa W X_kappa R S_kappa Omega m kappa =
      (B *ᵥ (fun l ↦ coeff m (formalDirDeriv W S_kappa l) + coeff m (formalDirDeriv X_kappa R l) +
          (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (X_kappa l)) =
        A *ᵥ (fun l ↦ coeff m (X_kappa l)) +
          (fun l ↦ coeff m (∑ j : ι, X_kappa j * MvPowerSeries.subst W (pderiv j (F l)))) +
          fun l ↦ coeff m (MvPowerSeries.subst W (G_kappa l))) := rfl
@[simp, grind =] theorem firstOrderNonautInvarianceAt_iff :
    firstOrderNonautInvarianceAt A B F G_kappa W X_kappa R S_kappa Omega m kappa ↔
      B *ᵥ (fun l ↦ coeff m (formalDirDeriv W S_kappa l) + coeff m (formalDirDeriv X_kappa R l) +
          (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (X_kappa l)) =
        A *ᵥ (fun l ↦ coeff m (X_kappa l)) +
          (fun l ↦ coeff m (∑ j : ι, X_kappa j * MvPowerSeries.subst W (pderiv j (F l)))) +
          fun l ↦ coeff m (MvPowerSeries.subst W (G_kappa l)) := Iff.rfl
end NonautDefs

private lemma finite_multiIndices_degree_le {ι : Type*} [Finite ι] (d : ℕ) :
    {n : ι →₀ ℕ | n.degree ≤ d}.Finite :=
  ((Finset.range (d + 1)).finite_toSet.biUnion fun k _ ↦ Finsupp.finite_of_degree_eq k).subset
    fun n hn ↦ Set.mem_iUnion₂.mpr
      ⟨n.degree, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)), rfl⟩

private lemma single_one_le_of_apply_ne_zero {ι : Type*} {n : ι →₀ ℕ} {j : ι} (hnj : n j ≠ 0) :
    Finsupp.single j 1 ≤ n := fun i ↦ by
  by_cases hij : i = j; · subst hij; simpa [Nat.one_le_iff_ne_zero] using hnj
  · simp [Finsupp.single_eq_of_ne hij]

private lemma degree_sub_single_one {ι : Type*} {n : ι →₀ ℕ} {j : ι} (hnj : n j ≠ 0) :
    (n - Finsupp.single j 1).degree + 1 = n.degree := by
  simpa [map_add] using congr_arg Finsupp.degree
    (tsub_add_cancel_of_le (single_one_le_of_apply_ne_zero hnj))

/-- Multi-index expansion of `∑ j, X_kappa j * subst W (pderiv j F_l)` for constant-free `W`. -/
theorem coeff_sum_mul_subst_pderiv {ι : Type*} [Fintype ι] {M : ℕ}
    {W : ι → MvPowerSeries (Fin M) ℂ} (hW0 : ∀ l, constantCoeff (W l) = 0)
    (F_l : MvPowerSeries ι ℂ) (X_kappa : ι → MvPowerSeries (Fin M) ℂ) (m : Fin M →₀ ℕ) :
    coeff m (∑ j : ι, X_kappa j * MvPowerSeries.subst W (pderiv j F_l)) =
      ∑ᶠ n : ι →₀ ℕ, coeff n F_l * ∑ j : ι, (n j : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
        vecCompCoeff W (n - Finsupp.single j 1) uh.2 * coeff uh.1 (X_kappa j) := by
  classical
  have hsingle (j : ι) : coeff m (X_kappa j * MvPowerSeries.subst W (pderiv j F_l)) =
      ∑ᶠ n : ι →₀ ℕ, coeff n F_l * ((n j : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
        vecCompCoeff W (n - Finsupp.single j 1) uh.2 * coeff uh.1 (X_kappa j)) := by
    rw [coeff_mul]
    have hfin₁ : ∀ uh ∈ Finset.antidiagonal m, Function.HasFiniteSupport (fun n' : ι →₀ ℕ ↦
        coeff uh.1 (X_kappa j) * (coeff n' (pderiv j F_l) * vecCompCoeff W n' uh.2)) :=
      fun uh huh ↦ (finite_multiIndices_degree_le m.degree).subset fun n' hn' ↦ by
        have hdeg_uh : uh.1.degree + uh.2.degree = m.degree := by
          simpa [map_add] using congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp huh)
        by_contra hgt; rw [Set.mem_ofPred_eq, not_le] at hgt; exact Function.mem_support.mp hn'
          (by simp [vecCompCoeff_eq_zero_of_degree_lt hW0 (by omega : uh.2.degree < n'.degree)])
    set term : (ι →₀ ℕ) → ℂ := fun n ↦ coeff n F_l * ((n j : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
      vecCompCoeff W (n - Finsupp.single j 1) uh.2 * coeff uh.1 (X_kappa j))
    rw [Finset.sum_congr rfl fun uh _ ↦ by rw [coeff_subst_eq_finsum_vecCompCoeff hW0, mul_finsum],
      sum_finsum_comm _ _ hfin₁, show (∑ᶠ n' : ι →₀ ℕ, ∑ uh ∈ Finset.antidiagonal m,
          coeff uh.1 (X_kappa j) * (coeff n' (pderiv j F_l) * vecCompCoeff W n' uh.2)) =
        ∑ᶠ n' : ι →₀ ℕ, term (n' + Finsupp.single j 1) from finsum_congr fun n' ↦ by
          simp_rw [coeff_pderiv]; simp only [term, Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← finsum_mem_range (add_left_injective (Finsupp.single j 1)), ← finsum_mem_univ term]
    exact finsum_mem_inter_support_eq' term _ _ fun n hn ↦ ⟨fun _ ↦ Set.mem_univ n, fun _ ↦
      ⟨n - Finsupp.single j 1,
        tsub_add_cancel_of_le (single_one_le_of_apply_ne_zero fun h0 ↦ hn (by simp [term, h0]))⟩⟩
  have hfin₂ : ∀ j ∈ (Finset.univ : Finset ι), Function.HasFiniteSupport (fun n : ι →₀ ℕ ↦
      coeff n F_l * ((n j : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
        vecCompCoeff W (n - Finsupp.single j 1) uh.2 * coeff uh.1 (X_kappa j))) := fun j _ ↦
    (finite_multiIndices_degree_le (m.degree + 1)).subset fun n hn ↦ by
      rw [Function.mem_support] at hn
      have hndeg := degree_sub_single_one (n := n) (j := j) (fun h0 ↦ hn (by simp [h0]))
      by_contra hgt; rw [Set.mem_ofPred_eq, not_le] at hgt
      have hsum0 : (∑ uh ∈ Finset.antidiagonal m,
          vecCompCoeff W (n - Finsupp.single j 1) uh.2 * coeff uh.1 (X_kappa j)) = 0 :=
        Finset.sum_eq_zero fun uh huh ↦ by
          have hdeg_uh : uh.1.degree + uh.2.degree = m.degree := by
            simpa [map_add] using congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp huh)
          simp [vecCompCoeff_eq_zero_of_degree_lt hW0
            (by omega : uh.2.degree < (n - Finsupp.single j 1).degree)]
      exact hn (by simp [hsum0])
  rw [map_sum, Finset.sum_congr rfl fun j _ ↦ hsingle j, sum_finsum_comm _ _ hfin₂]
  exact finsum_congr fun _ ↦ (Finset.mul_sum _ _ _).symm

/-- Non-autonomous first-order cohomological operator `A - shiftedSpectralSum ... • B`. -/
def firstOrderNonautOp {ι : Type*} {M K : ℕ} (A B : Matrix ι ι ℂ) (lam : Fin M → ℂ)
    (Omega : Fin K → ℝ) (m : Fin M →₀ ℕ) (kappa : Fin K → ℤ) : Matrix ι ι ℂ :=
  A - shiftedSpectralSum lam Omega m kappa • B
theorem firstOrderNonautOp_def {ι : Type*} {M K : ℕ} (A B : Matrix ι ι ℂ) (lam : Fin M → ℂ)
    (Omega : Fin K → ℝ) (m : Fin M →₀ ℕ) (kappa : Fin K → ℤ) :
    firstOrderNonautOp A B lam Omega m kappa = A - shiftedSpectralSum lam Omega m kappa • B := rfl
@[simp, grind =] theorem firstOrderNonautOp_apply {ι : Type*} {M K : ℕ} (A B : Matrix ι ι ℂ)
    (lam : Fin M → ℂ) (Omega : Fin K → ℝ) (m : Fin M →₀ ℕ) (kappa : Fin K → ℤ) (i j : ι) :
    firstOrderNonautOp A B lam Omega m kappa i j =
      A i j - shiftedSpectralSum lam Omega m kappa * B i j := rfl
@[simp] theorem firstOrderNonautOp_zero_kappa {ι : Type*} {M K : ℕ} (A B : Matrix ι ι ℂ)
    (lam : Fin M → ℂ) (Omega : Fin K → ℝ) (m : Fin M →₀ ℕ) :
    firstOrderNonautOp A B lam Omega m 0 = firstOrderAutOp A B lam m := by
  simp [firstOrderNonautOp_def, firstOrderAutOp_def]

section NonautRHSDefs
variable {ι : Type*} [Fintype ι] {M : ℕ} (B : Matrix ι ι ℂ) (F G_kappa : ι → MvPowerSeries ι ℂ)
  (W X_kappa : ι → MvPowerSeries (Fin M) ℂ) (R S_kappa : Fin M → MvPowerSeries (Fin M) ℂ)
  (m : Fin M →₀ ℕ)

/-- Lower-order right-hand side vector of the non-autonomous first-order cohomological equation. -/
noncomputable def firstOrderNonautRHS : ι → ℂ :=
  B *ᵥ (fun l ↦
      (∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ uk.2.degree < m.degree),
        coeff uk.1 (W l) * (uk.1 j : ℂ) * coeff uk.2 (S_kappa j)) +
      (∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ uk.1.degree < m.degree),
        coeff uk.1 (X_kappa l) * (uk.1 j : ℂ) * coeff uk.2 (R j))) -
    (fun l ↦ ∑ᶠ n : ι →₀ ℕ, coeff n (G_kappa l) * vecCompCoeff W n m) -
    fun l ↦ ∑ᶠ n : ι →₀ ℕ, coeff n (F l) * ∑ j : ι, (n j : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
      vecCompCoeff W (n - Finsupp.single j 1) uh.2 * coeff uh.1 (X_kappa j)
theorem firstOrderNonautRHS_def : firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa m =
  B *ᵥ (fun l ↦
      (∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ uk.2.degree < m.degree),
        coeff uk.1 (W l) * (uk.1 j : ℂ) * coeff uk.2 (S_kappa j)) +
      (∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ uk.1.degree < m.degree),
        coeff uk.1 (X_kappa l) * (uk.1 j : ℂ) * coeff uk.2 (R j))) -
    (fun l ↦ ∑ᶠ n : ι →₀ ℕ, coeff n (G_kappa l) * vecCompCoeff W n m) -
    fun l ↦ ∑ᶠ n : ι →₀ ℕ, coeff n (F l) * ∑ j : ι, (n j : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
      vecCompCoeff W (n - Finsupp.single j 1) uh.2 * coeff uh.1 (X_kappa j) := rfl
end NonautRHSDefs

section NonautCohomological
variable {ι : Type*} [Fintype ι] {M K : ℕ} {v : Fin M → ι → ℂ} {lam : Fin M → ℂ}

/-- Strict `< m.degree` dependence of `firstOrderNonautRHS` in `X_kappa` and `S_kappa`. -/
theorem firstOrderNonautRHS_congr_lt (B : Matrix ι ι ℂ) {F : ι → MvPowerSeries ι ℂ}
    (G_kappa : ι → MvPowerSeries ι ℂ) {W X₁ X₂ : ι → MvPowerSeries (Fin M) ℂ}
    (R : Fin M → MvPowerSeries (Fin M) ℂ) {S₁ S₂ : Fin M → MvPowerSeries (Fin M) ℂ}
    (hW0 : ∀ l, constantCoeff (W l) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0) {m : Fin M →₀ ℕ}
    (hX : ∀ l (u : Fin M →₀ ℕ), u.degree < m.degree → coeff u (X₁ l) = coeff u (X₂ l))
    (hS : ∀ j (u : Fin M →₀ ℕ), u.degree < m.degree → coeff u (S₁ j) = coeff u (S₂ j)) :
    firstOrderNonautRHS B F G_kappa W X₁ R S₁ m =
      firstOrderNonautRHS B F G_kappa W X₂ R S₂ m := by
  rw [firstOrderNonautRHS_def, firstOrderNonautRHS_def]; congr 1
  · congr 1; congr 1; ext l; refine congr_arg₂ _
      (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uk huk ↦ by
        rw [hS j uk.2 (Finset.mem_filter.mp huk).2])
      (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uk huk ↦ by
        rw [hX l uk.1 (Finset.mem_filter.mp huk).2])
  · ext l; refine finsum_congr fun n ↦ ?_
    by_cases hn : n.degree ≤ 1; · simp [hF l n hn]
    · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hnj : n j = 0; · simp [hnj]
      · congr 1; refine Finset.sum_congr rfl fun uh huh ↦ ?_
        have hndeg := degree_sub_single_one hnj
        have huh_deg : uh.1.degree + uh.2.degree = m.degree := by
          simpa [map_add] using congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp huh)
        by_cases huh2 : uh.2.degree = 0
        · simp [vecCompCoeff_eq_zero_of_degree_lt hW0
            (by omega : uh.2.degree < (n - Finsupp.single j 1).degree)]
        · rw [hX j uh.1 (by omega)]

private lemma add_rearr5 (a b c d e x : ℂ) :
    (a + b) + (c * x + d) + e * x = (c + e) * x + a + (b + d) := by ring

/-- Non-autonomous formal invariance iff decoupled cohomological equation for all `(m, kappa)`. -/
theorem firstOrderNonautInvarianceAt_iff_cohomological (A B : Matrix ι ι ℂ)
    (F G_kappa : ι → MvPowerSeries ι ℂ) {W : ι → MvPowerSeries (Fin M) ℂ}
    (X_kappa : ι → MvPowerSeries (Fin M) ℂ) {R : Fin M → MvPowerSeries (Fin M) ℂ}
    (S_kappa : Fin M → MvPowerSeries (Fin M) ℂ) (Omega : Fin K → ℝ)
    (hW0 : ∀ l, constantCoeff (W l) = 0) (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hW1 : ∀ j l, coeff (Finsupp.single j 1) (W l) = v j l)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0)
    (m : Fin M →₀ ℕ) (kappa : Fin K → ℤ) :
    firstOrderNonautInvarianceAt A B F G_kappa W X_kappa R S_kappa Omega m kappa ↔
      firstOrderNonautOp A B lam Omega m kappa *ᵥ (fun l ↦ coeff m (X_kappa l)) =
        (∑ j : Fin M, coeff m (S_kappa j) • (B *ᵥ v j)) +
          firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa m := by
  rw [firstOrderNonautInvarianceAt_iff, firstOrderNonautOp_def, firstOrderNonautRHS_def]
  simp_rw [coeff_formalDirDeriv_nonaut_left W S_kappa v _ (fun j ↦ hW1 j _) m,
    coeff_formalDirDeriv_nonaut_right X_kappa R lam _ hR0 hR1 m,
    coeff_sum_mul_subst_pderiv hW0 _ X_kappa m, coeff_subst_eq_finsum_vecCompCoeff hW0 _ m,
    add_rearr5, ← shiftedSpectralSum_def]
  rw [mulVec_decomp3 B (shiftedSpectralSum lam Omega m kappa) (fun l ↦ coeff m (X_kappa l)) _ v
    (fun j ↦ coeff m (S_kappa j)), Matrix.sub_mulVec, Matrix.smul_mulVec]
  constructor <;> intro h <;> ext l <;> have hl := congr_fun h l <;>
    simp only [Pi.add_apply, Pi.sub_apply] at hl ⊢ <;> linear_combination -hl

/-- At `m = 0`, constant-free `W` and nonlinear `F` give `firstOrderNonautRHS = -G_{0,κ}`. -/
theorem firstOrderNonautRHS_zero (B : Matrix ι ι ℂ) {F : ι → MvPowerSeries ι ℂ}
    (G_kappa : ι → MvPowerSeries ι ℂ) {W : ι → MvPowerSeries (Fin M) ℂ}
    (X_kappa : ι → MvPowerSeries (Fin M) ℂ) (R S_kappa : Fin M → MvPowerSeries (Fin M) ℂ)
    (hW0 : ∀ l, constantCoeff (W l) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0) :
    firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa 0 =
      -fun l ↦ constantCoeff (G_kappa l) := by
  rw [firstOrderNonautRHS_def]
  have hG0 : (fun l ↦ ∑ᶠ n : ι →₀ ℕ, coeff n (G_kappa l) * vecCompCoeff W n 0) =
      fun l ↦ constantCoeff (G_kappa l) :=
    funext fun l ↦ by rw [← coeff_subst_eq_finsum_vecCompCoeff hW0, coeff_zero_subst hW0]
  have hF0 : (fun l ↦ ∑ᶠ n : ι →₀ ℕ, coeff n (F l) * ∑ j : ι, (n j : ℂ) *
        ∑ uh ∈ Finset.antidiagonal (0 : Fin M →₀ ℕ),
          vecCompCoeff W (n - Finsupp.single j 1) uh.2 * coeff uh.1 (X_kappa j)) = 0 := by
    ext l; rw [← coeff_sum_mul_subst_pderiv hW0 (F l) X_kappa 0, coeff_zero_eq_constantCoeff,
      map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_mul, ← coeff_zero_eq_constantCoeff, coeff_zero_subst hW0,
      ← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add, hF l _ (by simp)]; simp
  rw [show B *ᵥ (fun _ : ι ↦ _) = 0 by
      rw [show (fun _ : ι ↦ _) = 0 by ext; simp, Matrix.mulVec_zero],
    hG0, hF0, zero_sub, sub_zero]

/-- Sharp leading-order (`m = 0`) non-autonomous cohomological equation with `- G_{0,κ}`. -/
theorem firstOrderNonautInvarianceAt_zero_iff (A B : Matrix ι ι ℂ) {F : ι → MvPowerSeries ι ℂ}
    (G_kappa : ι → MvPowerSeries ι ℂ) {W : ι → MvPowerSeries (Fin M) ℂ}
    (X_kappa : ι → MvPowerSeries (Fin M) ℂ) {R : Fin M → MvPowerSeries (Fin M) ℂ}
    (S_kappa : Fin M → MvPowerSeries (Fin M) ℂ) (Omega : Fin K → ℝ)
    (hW0 : ∀ l, constantCoeff (W l) = 0) (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0)
    (hW1 : ∀ j l, coeff (Finsupp.single j 1) (W l) = v j l)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0)
    (kappa : Fin K → ℤ) :
    firstOrderNonautInvarianceAt A B F G_kappa W X_kappa R S_kappa Omega 0 kappa ↔
      (A - (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) • B) *ᵥ
          (fun l ↦ constantCoeff (X_kappa l)) =
        (∑ j : Fin M, constantCoeff (S_kappa j) • (B *ᵥ v j)) -
          fun l ↦ constantCoeff (G_kappa l) := by
  rw [firstOrderNonautInvarianceAt_iff_cohomological A B F G_kappa X_kappa S_kappa Omega
    hW0 hR0 hW1 hR1 0 kappa, firstOrderNonautOp_def, shiftedSpectralSum_zero_left,
    firstOrderNonautRHS_zero B G_kappa X_kappa R S_kappa hW0 hF, ← sub_eq_add_neg]
  simp only [coeff_zero_eq_constantCoeff]

/-- Unique non-autonomous cohomological solution `X_m` when `firstOrderNonautOp` is nonsingular. -/
theorem existsUnique_firstOrderNonaut_solution [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (F G_kappa : ι → MvPowerSeries ι ℂ) (W X_kappa : ι → MvPowerSeries (Fin M) ℂ)
    (R S_kappa : Fin M → MvPowerSeries (Fin M) ℂ) (v : Fin M → ι → ℂ)
    {Omega : Fin K → ℝ} {m : Fin M →₀ ℕ} {kappa : Fin K → ℤ}
    (hdet : IsUnit (firstOrderNonautOp A B lam Omega m kappa).det) (S_m : Fin M → ℂ) :
    ∃! X_m : ι → ℂ, firstOrderNonautOp A B lam Omega m kappa *ᵥ X_m =
      (∑ j : Fin M, S_m j • (B *ᵥ v j)) + firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa m :=
  existsUnique_mulVec_eq hdet _
end NonautCohomological

section NonautProjection
variable {ι : Type*} [Fintype ι] {M K : ℕ} {A B : Matrix ι ι ℂ} {u v : Fin M → ι → ℂ}
  {lam : Fin M → ℂ} {Omega : Fin K → ℝ} {F G_kappa : ι → MvPowerSeries ι ℂ}
  {W X_kappa : ι → MvPowerSeries (Fin M) ℂ} {R S_kappa : Fin M → MvPowerSeries (Fin M) ℂ}
  {i : Fin M}

/-- Pairing `u i` with `firstOrderNonautOp *ᵥ x` scales by `lam i - shiftedSpectralSum ...`. -/
theorem dotProduct_firstOrderNonautOp_mulVec
    (hu : Matrix.vecMul (star (u i)) (A - lam i • B) = 0)
    (m : Fin M →₀ ℕ) (kappa : Fin K → ℤ) (x : ι → ℂ) :
    dotProduct (star (u i)) (firstOrderNonautOp A B lam Omega m kappa *ᵥ x) =
      (lam i - shiftedSpectralSum lam Omega m kappa) * dotProduct (star (u i)) (B *ᵥ x) :=
  dotProduct_sub_smul_mulVec hu x

/-- At exact resonance `shiftedSpectralSum = lam i`, `firstOrderNonautOp *ᵥ x` is orthogonal. -/
theorem dotProduct_firstOrderNonautOp_eq_zero_of_resonance
    (hu : Matrix.vecMul (star (u i)) (A - lam i • B) = 0) {m : Fin M →₀ ℕ} {kappa : Fin K → ℤ}
    (hres : shiftedSpectralSum lam Omega m kappa = lam i) (x : ι → ℂ) :
    dotProduct (star (u i)) (firstOrderNonautOp A B lam Omega m kappa *ᵥ x) = 0 := by
  rw [dotProduct_firstOrderNonautOp_mulVec (Omega := Omega) hu, hres, sub_self, zero_mul]

/-- Repaired normal-form projection: `(u i)^* L_{m,κ} X_m = 0 ↔ S_m i = -(u i)^* C_{m,κ}`. -/
theorem firstOrderNonaut_normalForm_iff {m : Fin M →₀ ℕ} {kappa : Fin K → ℤ}
    {X_m : ι → ℂ} {S_m : Fin M → ℂ}
    (hnorm : ∀ j, dotProduct (star (u i)) (B *ᵥ v j) = if i = j then 1 else 0)
    (hsol : firstOrderNonautOp A B lam Omega m kappa *ᵥ X_m =
      (∑ j : Fin M, S_m j • (B *ᵥ v j)) + firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa m) :
    dotProduct (star (u i)) (firstOrderNonautOp A B lam Omega m kappa *ᵥ X_m) = 0 ↔
      S_m i = -dotProduct (star (u i)) (firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa m) :=
  normalForm_proj_iff hnorm hsol

/-- Exact non-autonomous resonance forces `S_m i = -dotProduct (star (u i)) C_{m,κ}`. -/
theorem firstOrderNonaut_resonant_solvability {m : Fin M →₀ ℕ} {kappa : Fin K → ℤ}
    {X_m : ι → ℂ} {S_m : Fin M → ℂ} (hu : Matrix.vecMul (star (u i)) (A - lam i • B) = 0)
    (hnorm : ∀ j, dotProduct (star (u i)) (B *ᵥ v j) = if i = j then 1 else 0)
    (hres : shiftedSpectralSum lam Omega m kappa = lam i)
    (hsol : firstOrderNonautOp A B lam Omega m kappa *ᵥ X_m =
      (∑ j : Fin M, S_m j • (B *ᵥ v j)) + firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa m) :
    S_m i = -dotProduct (star (u i)) (firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa m) :=
  (firstOrderNonaut_normalForm_iff hnorm hsol).mp
    (dotProduct_firstOrderNonautOp_eq_zero_of_resonance hu hres X_m)

/-- At `m = 0`, both sign negations cancel, giving `S_0 i = dotProduct (star (u i)) G_{0,κ}`. -/
theorem firstOrderNonaut_normalForm_zero_iff {kappa : Fin K → ℤ} {X_0 : ι → ℂ} {S_0 : Fin M → ℂ}
    (hW0 : ∀ l, constantCoeff (W l) = 0)
    (hF : ∀ l (n : ι →₀ ℕ), n.degree ≤ 1 → coeff n (F l) = 0)
    (hnorm : ∀ j, dotProduct (star (u i)) (B *ᵥ v j) = if i = j then 1 else 0)
    (hsol : firstOrderNonautOp A B lam Omega 0 kappa *ᵥ X_0 =
      (∑ j : Fin M, S_0 j • (B *ᵥ v j)) + firstOrderNonautRHS B F G_kappa W X_kappa R S_kappa 0) :
    dotProduct (star (u i)) (firstOrderNonautOp A B lam Omega 0 kappa *ᵥ X_0) = 0 ↔
      S_0 i = dotProduct (star (u i)) (fun l ↦ constantCoeff (G_kappa l)) := by
  rw [firstOrderNonaut_normalForm_iff hnorm hsol,
    firstOrderNonautRHS_zero B G_kappa X_kappa R S_kappa hW0 hF, dotProduct_neg, neg_neg]
end NonautProjection

/-- Concrete 1-DOF damped mechanical system (`M = 1`, `C = 2`, `K = 2`, `lam = ![-1 + I, -1 - I]`)
where the repaired order-0 and resonant parametric equations have explicit solutions while both
`+ G_{0,κ}` (with normal-form projection) and `+ (u 0)^* C_{m,κ}` at resonance have no solution. -/
theorem firstOrder_nonaut_sign_counterexample :
    let M_mass : Matrix (Fin 1) (Fin 1) ℂ := 1
    let C_mat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![2]]
    let K_mat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![2]]
    let A := firstOrderMatrixA M_mass K_mat; let B := firstOrderMatrixB M_mass C_mat
    let lam : Fin 2 → ℂ := ![-1 + Complex.I, -1 - Complex.I]
    let phi : Fin 2 → Fin 1 → ℂ := ![![1], ![1]]
    let theta : Fin 2 → Fin 1 → ℂ := ![![Complex.I / 2], ![-Complex.I / 2]]
    let v : Fin 2 → Fin 1 ⊕ Fin 1 → ℂ := fun i ↦ rightModalLift (phi i) (lam i)
    let u : Fin 2 → Fin 1 ⊕ Fin 1 → ℂ := fun i ↦ leftModalLift (theta i) (lam i)
    let W : Fin 1 ⊕ Fin 1 → MvPowerSeries (Fin 2) ℂ :=
      fun l ↦ ∑ j : Fin 2, MvPowerSeries.monomial (Finsupp.single j 1) (v j l)
    let R : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
      fun j ↦ MvPowerSeries.monomial (Finsupp.single j 1) (lam j)
    let Omega : Fin 1 → ℝ := ![2]; let kappa : Fin 1 → ℤ := ![1]
    let G_ext : Fin 1 ⊕ Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ := Sum.elim ![1] 0
    let G_0 : Fin 1 ⊕ Fin 1 → ℂ := fun l ↦ constantCoeff (G_ext l)
    let S_0 : Fin 2 → ℂ := fun i ↦ dotProduct (star (u i)) G_0
    let G_param : Fin 1 ⊕ Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ :=
      Sum.elim ![MvPowerSeries.X (Sum.inl 0)] 0
    let m_res : Fin 2 →₀ ℕ := Finsupp.single 1 1
    let C_res := firstOrderNonautRHS B 0 G_param W 0 R 0 m_res
    IsUnit M_mass.det ∧ M_mass.map star = M_mass ∧ C_mat.map star = C_mat ∧
      K_mat.map star = K_mat ∧ (∀ i, (lam i).re < 0) ∧
      (∀ i, (A - lam i • B) *ᵥ v i = 0) ∧ (∀ i, Matrix.vecMul (star (u i)) (A - lam i • B) = 0) ∧
      (∀ i j, dotProduct (star (u i)) (B *ᵥ v j) = if i = j then 1 else 0) ∧
      firstOrderNonautInvarianceAt A B 0 G_ext W 0 R (fun j ↦ MvPowerSeries.C (S_0 j))
        Omega 0 kappa ∧
      (¬ ∃ (X_0 : Fin 1 ⊕ Fin 1 → ℂ) (S_1 : ℂ),
        dotProduct (star (u 0)) (firstOrderNonautOp A B lam Omega 0 kappa *ᵥ X_0) = 0 ∧
        firstOrderNonautOp A B lam Omega 0 kappa *ᵥ X_0 =
          S_0 0 • (B *ᵥ v 0) + S_1 • (B *ᵥ v 1) + G_0) ∧
      shiftedSpectralSum lam Omega m_res kappa = lam 0 ∧
      (∃ X_m : Fin 1 ⊕ Fin 1 → ℂ, firstOrderNonautOp A B lam Omega m_res kappa *ᵥ X_m =
        (-dotProduct (star (u 0)) C_res) • (B *ᵥ v 0) + C_res) ∧
      (¬ ∃ (X_m : Fin 1 ⊕ Fin 1 → ℂ) (S_1 : ℂ),
        firstOrderNonautOp A B lam Omega m_res kappa *ᵥ X_m =
          (dotProduct (star (u 0)) C_res) • (B *ᵥ v 0) + S_1 • (B *ᵥ v 1) + C_res) := by
  intro M_mass C_mat K_mat A B lam phi theta v u W R Omega kappa G_ext G_0 S_0 G_param m_res C_res
  have hqR : ∀ i : Fin 2, quadraticPencil M_mass C_mat K_mat (lam i) *ᵥ phi i = 0 := fun i ↦ by
    ext k; fin_cases i <;>
      (fin_cases k; simp [M_mass, C_mat, K_mat, lam, phi, Matrix.mulVec, dotProduct]; ring_nf;
        norm_num [Complex.I_sq])
  have hqL : ∀ i : Fin 2,
      Matrix.vecMul (star (theta i)) (quadraticPencil M_mass C_mat K_mat (lam i)) = 0 := fun i ↦ by
    ext k; fin_cases i <;>
      (fin_cases k; simp [M_mass, C_mat, K_mat, lam, theta, Matrix.vecMul, dotProduct]; ring_nf;
        norm_num [Complex.I_sq])
  have hvR : ∀ i : Fin 2, (A - lam i • B) *ᵥ v i = 0 := fun i ↦
    (rightEigenvalue_firstOrder_iff_quadratic M_mass C_mat K_mat (phi i) (lam i)).mpr (hqR i)
  have huL : ∀ i : Fin 2, Matrix.vecMul (star (u i)) (A - lam i • B) = 0 := fun i ↦
    (leftEigenvalue_firstOrder_iff_quadratic M_mass C_mat K_mat (theta i) (lam i)).mpr (hqL i)
  have hnorm : ∀ i j : Fin 2, dotProduct (star (u i)) (B *ᵥ v j) = if i = j then 1 else 0 :=
    fun i j ↦ by
      rw [dotProduct_firstOrderMatrixB_modalLift]; fin_cases i <;> fin_cases j <;>
        (simp [M_mass, C_mat, lam, phi, theta, Matrix.mulVec, dotProduct]; ring_nf)
      all_goals norm_num [Complex.I_sq]
  have hW0 : ∀ l, constantCoeff (W l) = 0 := fun l ↦ by
    simp [W, ← coeff_zero_eq_constantCoeff, coeff_monomial, eq_comm]
  have hR0 : ∀ j, constantCoeff (R j) = 0 := fun j ↦ by
    simp [R, ← coeff_zero_eq_constantCoeff, coeff_monomial, eq_comm]
  have hW1 : ∀ j l, coeff (Finsupp.single j 1) (W l) = v j l := fun j l ↦ by
    fin_cases j <;> simp [W, coeff_monomial, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
  have hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0 := fun j i ↦ by
    simp [R, coeff_monomial, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), eq_comm]
  have hG0_eq : G_0 = Sum.elim ![1] ![0] := by ext (k | k) <;> (fin_cases k; simp [G_0, G_ext])
  have hinv0 : firstOrderNonautInvarianceAt A B 0 G_ext W 0 R
      (fun j ↦ MvPowerSeries.C (S_0 j)) Omega 0 kappa := by
    rw [firstOrderNonautInvarianceAt_zero_iff A B G_ext 0 _ Omega hW0 hR0
      (fun _ _ _ ↦ by simp) hW1 hR1 kappa,
      show (fun l ↦ constantCoeff ((0 : Fin 1 ⊕ Fin 1 → MvPowerSeries (Fin 2) ℂ) l)) = 0 by
        ext; simp, Matrix.mulVec_zero]
    ext (k | k) <;>
      (fin_cases k; simp [B, M_mass, C_mat, v, u, lam, phi, theta, S_0, G_0, hG0_eq,
        Fin.sum_univ_two, dotProduct, map_ofNat]; ring_nf)
    norm_num [Complex.I_sq]
  have hproj (c S_1 : ℂ) (d : Fin 1 ⊕ Fin 1 → ℂ) :
      dotProduct (star (u 0)) (c • (B *ᵥ v 0) + S_1 • (B *ᵥ v 1) + d) =
        c + dotProduct (star (u 0)) d := by
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hnorm 0 0, hnorm 0 1]
    simp
  have hno0 : ¬ ∃ (X_0 : Fin 1 ⊕ Fin 1 → ℂ) (S_1 : ℂ),
      dotProduct (star (u 0)) (firstOrderNonautOp A B lam Omega 0 kappa *ᵥ X_0) = 0 ∧
      firstOrderNonautOp A B lam Omega 0 kappa *ᵥ X_0 =
        S_0 0 • (B *ᵥ v 0) + S_1 • (B *ᵥ v 1) + G_0 := by
    rintro ⟨X_0, S_1, horth, heq⟩; rw [heq, hproj] at horth
    have hS0 : S_0 0 = -Complex.I / 2 := by simp [S_0, u, theta, lam, hG0_eq, dotProduct, map_ofNat]
    rw [show dotProduct (star (u 0)) G_0 = S_0 0 from rfl, hS0] at horth
    exact absurd (congr_arg Complex.im horth) (by norm_num)
  have hres : shiftedSpectralSum lam Omega m_res kappa = lam 0 := by
    simp [m_res, lam, Omega, kappa]; ring
  have hCres : C_res = Sum.elim ![-1] ![0] := by
    change firstOrderNonautRHS B 0 G_param W 0 R 0 m_res = Sum.elim ![-1] ![0]
    rw [firstOrderNonautRHS_def, show B *ᵥ (fun _ : Fin 1 ⊕ Fin 1 ↦ _) = 0 by
      rw [show (fun _ : Fin 1 ⊕ Fin 1 ↦ _) = 0 by ext; simp, Matrix.mulVec_zero],
      show (fun l ↦ ∑ᶠ n : Fin 1 ⊕ Fin 1 →₀ ℕ, coeff n (G_param l) * vecCompCoeff W n m_res) =
        fun l ↦ coeff m_res (MvPowerSeries.subst W (G_param l)) from
        funext fun l ↦ (coeff_subst_eq_finsum_vecCompCoeff hW0 (G_param l) m_res).symm]
    have hsubW : HasSubst W := hasSubst_of_constantCoeff_zero hW0
    ext (k | k) <;> fin_cases k
    · simp [G_param, MvPowerSeries.subst_X hsubW, m_res, hW1 1 (Sum.inl 0), v, phi]
    · have h0 : MvPowerSeries.subst W (0 : MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ) = 0 := by
        simpa using MvPowerSeries.subst_C (a := W) (0 : ℂ)
      simp [G_param, h0]
  have hdotC : dotProduct (star (u 0)) C_res = Complex.I / 2 := by
    rw [hCres]; simp [u, theta, lam, dotProduct, map_ofNat]; ring
  have hex_res : ∃ X_m : Fin 1 ⊕ Fin 1 → ℂ,
      firstOrderNonautOp A B lam Omega m_res kappa *ᵥ X_m =
        (-dotProduct (star (u 0)) C_res) • (B *ᵥ v 0) + C_res := by
    refine ⟨(1 / 4 : ℂ) • v 1, ?_⟩
    have hv1A : A *ᵥ v 1 = lam 1 • (B *ᵥ v 1) :=
      sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hvR 1)
    rw [firstOrderNonautOp_def, hres, Matrix.mulVec_smul, Matrix.sub_mulVec, hv1A,
      Matrix.smul_mulVec, hdotC, hCres]
    ext (k | k) <;> (fin_cases k; simp [B, M_mass, C_mat, v, lam, phi]; ring_nf)
    norm_num [Complex.I_sq]; ring
  have hno_res : ¬ ∃ (X_m : Fin 1 ⊕ Fin 1 → ℂ) (S_1 : ℂ),
      firstOrderNonautOp A B lam Omega m_res kappa *ᵥ X_m =
        (dotProduct (star (u 0)) C_res) • (B *ᵥ v 0) + S_1 • (B *ᵥ v 1) + C_res := by
    rintro ⟨X_m, S_1, heq⟩
    have horth := dotProduct_firstOrderNonautOp_eq_zero_of_resonance (huL 0) hres X_m
    rw [heq, hproj, hdotC] at horth
    exact absurd (congr_arg Complex.im horth) (by norm_num)
  exact ⟨by simp [M_mass], by ext i j; fin_cases i; fin_cases j; simp [M_mass],
    by ext i j; fin_cases i; fin_cases j; simp [C_mat, map_ofNat],
    by ext i j; fin_cases i; fin_cases j; simp [K_mat, map_ofNat],
    fun i ↦ by fin_cases i <;> norm_num [lam],
    hvR, huL, hnorm, hinv0, hno0, hres, hex_res, hno_res⟩

end Papers.arxiv_2307_10240
