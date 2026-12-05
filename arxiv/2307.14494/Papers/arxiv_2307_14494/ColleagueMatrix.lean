module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2307_14494.RankOneHessenberg
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Basic

/-!
# Three-Term Polynomial Bases and Generalized Colleague Matrices in the Complex Plane

This module formalizes Section 3.1 of Hanwen Zhang and Vladimir Rokhlin, *Finding roots of complex
analytic functions via generalized colleague matrices* (`arXiv:2307.14494`), in Lean with standard
axioms.

Given polynomials $P_0, \ldots, P_n \in \mathbb{C}[X]$ of degrees $\deg P_j = j$ satisfying the
three-term recurrence $z P_j(z) = \beta_j P_{j-1}(z) + \alpha_{j+1} P_j(z) + \beta_{j+1} P_{j+1}(z)$
for $0 \le j < n$ ($\beta_0 P_{-1} = 0$), any degree-$n$ expansion $p(z) = \sum_{j=0}^n c_j P_j(z)$
($c_n \ne 0$) has an associated $n \times n$ generalized colleague matrix $C = A + e_n q^T$ whose
eigenvalues and characteristic-polynomial roots (with algebraic multiplicity) coincide with the
roots of $p$.

## Main declarations

* `Polynomial.IsThreeTermPolyBasis`: three-term polynomial basis predicate and its structural API
  (`beta_ne_zero`, `leadingCoeff_succ`, `leadingCoeff_last`, `linearIndependent`,
  `degree_sum_C_mul_eq_iff`, `existsUnique_eq_sum_C_mul`, `basisDegreeLE`).
* `Matrix.colleagueTridiag`, `Matrix.colleagueRankOneVec`, `Matrix.colleagueMatrix`: tridiagonal
  core $A$, rank-one vector $q$, generalized colleague matrix $C = A + e_n q^T$, and bridges to
  `Matrix.symmFromGenerators` and `Matrix.IsLowerHessenberg`.
* `Polynomial.polyMomentVec`, `Polynomial.colleagueMatrix_mulVec_polyMomentVec`,
  `Polynomial.colleagueMatrix_mulVec_eq_smul_iff`,
  `Polynomial.exists_ne_zero_mulVec_colleagueMatrix_iff_isRoot`,
  `Polynomial.hasEigenvalue_toLin'_colleagueMatrix_iff_isRoot`,
  `Polynomial.charpoly_colleagueMatrix`, `Polynomial.roots_charpoly_colleagueMatrix`.

## Source correspondence

* Section 3.1 (`\label{sec:colleague}`, `\label{eq:three_thm}`–`\label{eq:qvec}`,
  `main.tex:433-486`).

## Formalization Notes

None.
-/

public section

namespace Polynomial

open scoped Matrix

/-! ### Three-term polynomial basis systems -/

private lemma degree_C_mul_le_self (a : ℂ) (p : Polynomial ℂ) : (C a * p).degree ≤ p.degree := by
  by_cases ha : a = 0; · simp [ha]
  rw [degree_C_mul ha]

/-- A family of polynomials $P_0, \ldots, P_n \in \mathbb{C}[X]$ forms a three-term polynomial
basis with recurrence vectors $\alpha, \beta \in \mathbb{C}^n$ if $\deg P_j = j$ and
$X P_j = \beta_j P_{j-1} + \alpha_{j+1} P_j + \beta_{j+1} P_{j+1}$ for $0 \le j < n$ (with
$\beta_0 P_{-1} = 0$ at $j = 0$). -/
def IsThreeTermPolyBasis {n : ℕ} (P : Fin (n + 1) → Polynomial ℂ) (α β : Fin n → ℂ) : Prop :=
  (∀ j : Fin (n + 1), (P j).degree = (j : WithBot ℕ)) ∧
    ∀ j : Fin n, X * P j.castSucc =
      (if hj : 1 ≤ (j : ℕ) then C (β ⟨(j : ℕ) - 1, by omega⟩) * P ⟨(j : ℕ) - 1, by omega⟩ else 0) +
        C (α j) * P j.castSucc + C (β j) * P j.succ

theorem isThreeTermPolyBasis_def {n : ℕ} (P : Fin (n + 1) → Polynomial ℂ) (α β : Fin n → ℂ) :
    IsThreeTermPolyBasis P α β = ((∀ j : Fin (n + 1), (P j).degree = (j : WithBot ℕ)) ∧
      ∀ j : Fin n, X * P j.castSucc =
        (if hj : 1 ≤ (j : ℕ) then C (β ⟨(j : ℕ) - 1, by omega⟩) * P ⟨(j : ℕ) - 1, by omega⟩
         else 0) + C (α j) * P j.castSucc + C (β j) * P j.succ) := by rfl

@[simp, grind =]
theorem isThreeTermPolyBasis_iff {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ} :
    IsThreeTermPolyBasis P α β ↔ (∀ j : Fin (n + 1), (P j).degree = (j : WithBot ℕ)) ∧
      ∀ j : Fin n, X * P j.castSucc =
        (if hj : 1 ≤ (j : ℕ) then C (β ⟨(j : ℕ) - 1, by omega⟩) * P ⟨(j : ℕ) - 1, by omega⟩
         else 0) + C (α j) * P j.castSucc + C (β j) * P j.succ := by rfl

/-- Each polynomial $P_j$ in a three-term polynomial basis has exact degree $j$. -/
theorem IsThreeTermPolyBasis.degree_eq {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (j : Fin (n + 1)) : (P j).degree = (j : WithBot ℕ) := by
  exact hP.1 j

/-- Polynomial identity form of the three-term recurrence for $P_j$. -/
theorem IsThreeTermPolyBasis.three_term_eq {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (j : Fin n) :
    X * P j.castSucc =
      (if hj : 1 ≤ (j : ℕ) then C (β ⟨(j : ℕ) - 1, by omega⟩) * P ⟨(j : ℕ) - 1, by omega⟩ else 0) +
        C (α j) * P j.castSucc + C (β j) * P j.succ := by exact hP.2 j

/-- Every polynomial $P_j$ in a three-term polynomial basis is nonzero. -/
theorem IsThreeTermPolyBasis.ne_zero {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (j : Fin (n + 1)) : P j ≠ 0 :=
  fun h0 ↦ WithBot.bot_ne_coe (h0 ▸ hP.degree_eq j)

/-- Every polynomial $P_j$ in a three-term polynomial basis has nonzero leading coefficient. -/
theorem IsThreeTermPolyBasis.leadingCoeff_ne_zero {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (j : Fin (n + 1)) :
    (P j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hP.ne_zero j)

/-- Each polynomial $P_j$ in a three-term polynomial basis has `natDegree` equal to $j$. -/
theorem IsThreeTermPolyBasis.natDegree_eq {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (j : Fin (n + 1)) :
    (P j).natDegree = (j : ℕ) := natDegree_eq_of_degree_eq_some (hP.degree_eq j)

/-- The zeroth polynomial $P_0$ of a three-term polynomial basis equals `C (P 0).leadingCoeff`. -/
theorem IsThreeTermPolyBasis.eq_C_leadingCoeff_zero {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) : P 0 = C (P 0).leadingCoeff := by
  have hdeg : (P 0).natDegree = 0 := hP.natDegree_eq 0
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg]
  rw [leadingCoeff, hdeg]

/-- Evaluating the constant polynomial $P_0$ at any $z \in \mathbb{C}$ yields a nonzero value. -/
theorem IsThreeTermPolyBasis.eval_zero_ne_zero {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (z : ℂ) : (P 0).eval z ≠ 0 := by
  rw [hP.eq_C_leadingCoeff_zero, eval_C]; exact hP.leadingCoeff_ne_zero 0

private lemma IsThreeTermPolyBasis.leadingCoeff_castSucc_eq_mul_succ {n : ℕ}
    {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (j : Fin n) :
    (P j.castSucc).leadingCoeff = β j * (P j.succ).leadingCoeff := by
  have hcoeff := congr_arg (fun q : Polynomial ℂ ↦ q.coeff ((j : ℕ) + 1)) (hP.three_term_eq j)
  rw [coeff_X_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul] at hcoeff
  have hprev : (if hj : 1 ≤ (j : ℕ) then C (β ⟨(j : ℕ) - 1, by omega⟩) * P ⟨(j : ℕ) - 1, by omega⟩
      else 0).coeff ((j : ℕ) + 1) = 0 := by
    split_ifs with hj
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        (by rw [hP.natDegree_eq]; dsimp only; omega), mul_zero]
    · simp
  have hcurr : (P j.castSucc).coeff ((j : ℕ) + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [hP.natDegree_eq, Fin.val_castSucc]; omega)
  have hlc0 : (P j.castSucc).coeff (j : ℕ) = (P j.castSucc).leadingCoeff := by
    rw [leadingCoeff, hP.natDegree_eq, Fin.val_castSucc]
  have hlc1 : (P j.succ).coeff ((j : ℕ) + 1) = (P j.succ).leadingCoeff := by
    rw [leadingCoeff, hP.natDegree_eq, Fin.val_succ]
  rwa [hprev, hcurr, hlc0, hlc1, mul_zero, zero_add, zero_add] at hcoeff

/-- Every off-diagonal recurrence coefficient $\beta_j$ of a three-term polynomial basis is
automatically nonzero by degree comparison in the recurrence. -/
theorem IsThreeTermPolyBasis.beta_ne_zero {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (j : Fin n) : β j ≠ 0 := fun h0 ↦
  hP.leadingCoeff_ne_zero j.castSucc
    (by simpa [h0] using hP.leadingCoeff_castSucc_eq_mul_succ j)

/-- Stepwise leading-coefficient recurrence
$\mathrm{lc}(P_{j+1}) = \beta_{j+1}^{-1} \mathrm{lc}(P_j)$. -/
theorem IsThreeTermPolyBasis.leadingCoeff_succ {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (j : Fin n) :
    (P j.succ).leadingCoeff = (β j)⁻¹ * (P j.castSucc).leadingCoeff := by
  rw [hP.leadingCoeff_castSucc_eq_mul_succ j, inv_mul_cancel_left₀ (hP.beta_ne_zero j)]

/-- Restricting a three-term polynomial basis of order $n + 1$ to indices $0, \ldots, n$ yields a
three-term polynomial basis of order $n$. -/
theorem IsThreeTermPolyBasis.castSucc {n : ℕ} {P : Fin (n + 2) → Polynomial ℂ}
    {α β : Fin (n + 1) → ℂ} (hP : IsThreeTermPolyBasis P α β) :
    IsThreeTermPolyBasis (fun j : Fin (n + 1) ↦ P j.castSucc)
      (fun j : Fin n ↦ α j.castSucc) (fun j : Fin n ↦ β j.castSucc) :=
  ⟨fun j ↦ by simpa [Fin.val_castSucc] using hP.degree_eq j.castSucc,
   fun j ↦ by simpa [Fin.val_castSucc] using hP.three_term_eq j.castSucc⟩

/-- Closed-form leading coefficient of $P_n$:
$\mathrm{lc}(P_n) = \mathrm{lc}(P_0) \bigl(\prod_{j=0}^{n-1} \beta_{j+1}\bigr)^{-1}$. -/
theorem IsThreeTermPolyBasis.leadingCoeff_last {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) :
    (P (Fin.last n)).leadingCoeff = (P 0).leadingCoeff * (∏ j : Fin n, β j)⁻¹ := by
  induction n with
  | zero => simp [Fin.last]
  | succ m ih =>
    have hprev := ih hP.castSucc; simp only [Fin.castSucc_zero] at hprev
    change (P (Fin.last m).succ).leadingCoeff = _
    rw [hP.leadingCoeff_succ (Fin.last m),
      show (Fin.last m).castSucc = Fin.castSucc (Fin.last m) from rfl, hprev,
      Fin.prod_univ_castSucc, mul_inv]; ring

/-- Pointwise evaluation form of the three-term recurrence on $\mathbb{C}$. -/
theorem IsThreeTermPolyBasis.eval_three_term {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (j : Fin n) (z : ℂ) :
    z * (P j.castSucc).eval z =
      (if hj : 1 ≤ (j : ℕ) then β ⟨(j : ℕ) - 1, by omega⟩ * (P ⟨(j : ℕ) - 1, by omega⟩).eval z
       else 0) + α j * (P j.castSucc).eval z + β j * (P j.succ).eval z := by
  have heval := congr_arg (Polynomial.eval z) (hP.three_term_eq j)
  simp only [eval_mul, eval_X, eval_add, eval_C] at heval; rw [heval]; congr 2; split_ifs <;> simp

private lemma coeff_top_sum_C_mul {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (c : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), C (c j) * P j).coeff n =
      c (Fin.last n) * (P (Fin.last n)).leadingCoeff := by
  rw [finsetSum_coeff, Finset.sum_eq_single (Fin.last n)]
  · rw [coeff_C_mul, leadingCoeff, hP.natDegree_eq (Fin.last n), Fin.val_last]
  · intro j _ hj; rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (by rw [hP.natDegree_eq j]; exact Fin.val_lt_last hj), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Every expansion $\sum_{j=0}^n c_j P_j$ in a three-term polynomial basis has degree $\le n$. -/
theorem IsThreeTermPolyBasis.degree_sum_C_mul_le {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (c : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), C (c j) * P j).degree ≤ (n : WithBot ℕ) :=
  (degree_sum_le Finset.univ _).trans <| Finset.sup_le fun j _ ↦
    (degree_C_mul_le_self _ _).trans ((hP.degree_eq j).trans_le (WithBot.coe_le_coe.mpr j.is_le))

/-- An expansion $p = \sum_{j=0}^n c_j P_j$ in a three-term polynomial basis has exact degree $n$
if and only if $c_n \ne 0$. -/
theorem IsThreeTermPolyBasis.degree_sum_C_mul_eq_iff {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (c : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), C (c j) * P j).degree = (n : WithBot ℕ) ↔ c (Fin.last n) ≠ 0 := by
  constructor
  · intro hdeg hc0
    have hp_ne : (∑ j : Fin (n + 1), C (c j) * P j) ≠ 0 := fun h0 ↦ WithBot.bot_ne_coe (h0 ▸ hdeg)
    refine Polynomial.leadingCoeff_ne_zero.mpr hp_ne ?_
    rw [leadingCoeff, natDegree_eq_of_degree_eq_some hdeg, coeff_top_sum_C_mul hP c, hc0, zero_mul]
  · intro hc
    refine le_antisymm (hP.degree_sum_C_mul_le c) (le_degree_of_ne_zero ?_)
    rw [coeff_top_sum_C_mul hP c]; exact mul_ne_zero hc (hP.leadingCoeff_ne_zero (Fin.last n))

/-- When $c_n \ne 0$, the leading coefficient of $\sum_{j=0}^n c_j P_j$ equals
$c_n \mathrm{lc}(P_n)$. -/
theorem IsThreeTermPolyBasis.leadingCoeff_sum_C_mul {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) {c : Fin (n + 1) → ℂ}
    (hc : c (Fin.last n) ≠ 0) :
    (∑ j : Fin (n + 1), C (c j) * P j).leadingCoeff =
      c (Fin.last n) * (P (Fin.last n)).leadingCoeff := by
  rw [leadingCoeff, natDegree_eq_of_degree_eq_some ((hP.degree_sum_C_mul_eq_iff c).mpr hc),
    coeff_top_sum_C_mul hP c]

/-- Every three-term polynomial basis $P_0, \ldots, P_n \in \mathbb{C}[X]$ is linearly independent
over $\mathbb{C}$. -/
theorem IsThreeTermPolyBasis.linearIndependent {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) : LinearIndependent ℂ P := by
  induction n with
  | zero =>
    rw [Fintype.linearIndependent_iff]; intro c hc j; fin_cases j
    have htop : (∑ i : Fin 1, C (c i) * P i).coeff 0 = 0 := by
      simpa [Polynomial.smul_eq_C_mul] using congr_arg (fun q ↦ q.coeff 0) hc
    rw [coeff_top_sum_C_mul hP c] at htop
    exact (mul_eq_zero.mp htop).resolve_right (hP.leadingCoeff_ne_zero (Fin.last 0))
  | succ m ih =>
    rw [Fintype.linearIndependent_iff]; intro c hc
    have htop : (∑ i : Fin (m + 2), C (c i) * P i).coeff (m + 1) = 0 := by
      simpa [Polynomial.smul_eq_C_mul] using congr_arg (fun q ↦ q.coeff (m + 1)) hc
    rw [coeff_top_sum_C_mul hP c] at htop
    have hlast : c (Fin.last (m + 1)) = 0 :=
      (mul_eq_zero.mp htop).resolve_right (hP.leadingCoeff_ne_zero (Fin.last (m + 1)))
    have hinit := Fintype.linearIndependent_iff.mp (ih hP.castSucc) (fun i ↦ c i.castSucc)
      (by rwa [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hc)
    exact fun j ↦ Fin.lastCases hlast (fun i ↦ hinit i) j

private lemma exists_eq_sum_C_mul_of_degree_le {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) {p : Polynomial ℂ}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    ∃ c : Fin (n + 1) → ℂ, p = ∑ j : Fin (n + 1), C (c j) * P j := by
  induction n generalizing p with
  | zero =>
    obtain ⟨L, hL0, hP0⟩ : ∃ L : ℂ, L ≠ 0 ∧ P 0 = C L :=
      ⟨(P 0).leadingCoeff, hP.leadingCoeff_ne_zero 0, hP.eq_C_leadingCoeff_zero⟩
    refine ⟨fun _ ↦ p.coeff 0 / L, ?_⟩
    rw [Fin.sum_univ_one, hP0, ← C_mul, div_mul_cancel₀ _ hL0]; exact eq_C_of_degree_le_zero hp
  | succ m ih =>
    let a : ℂ := p.coeff (m + 1) / (P (Fin.last (m + 1))).leadingCoeff
    let q : Polynomial ℂ := p - C a * P (Fin.last (m + 1))
    have hq_deg : q.degree ≤ (m : WithBot ℕ) := by
      rw [degree_le_iff_coeff_zero]; intro k hk
      have hk' : m + 1 ≤ k := WithBot.coe_lt_coe.mp hk
      rcases eq_or_lt_of_le hk' with rfl | hgt
      · simp only [q, coeff_sub, coeff_C_mul, a]
        rw [show (P (Fin.last (m + 1))).coeff (m + 1) = (P (Fin.last (m + 1))).leadingCoeff by
          rw [leadingCoeff, hP.natDegree_eq (Fin.last (m + 1)), Fin.val_last],
          div_mul_cancel₀ _ (hP.leadingCoeff_ne_zero (Fin.last (m + 1))), sub_self]
      · simp [q, coeff_eq_zero_of_degree_lt (hp.trans_lt (WithBot.coe_lt_coe.mpr hgt)),
          coeff_eq_zero_of_natDegree_lt
            (by rw [hP.natDegree_eq (Fin.last (m + 1)), Fin.val_last]; exact hgt)]
    obtain ⟨c', hc'⟩ := ih hP.castSucc hq_deg
    refine ⟨Fin.snoc c' a, ?_⟩
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hc', q]; ring

/-- Every polynomial $p \in \mathbb{C}[X]$ of degree $\le n$ admits a unique expansion
$p = \sum_{j=0}^n c_j P_j$ in a three-term polynomial basis. -/
theorem IsThreeTermPolyBasis.existsUnique_eq_sum_C_mul {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) {p : Polynomial ℂ}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    ∃! c : Fin (n + 1) → ℂ, p = ∑ j : Fin (n + 1), C (c j) * P j := by
  obtain ⟨c, hc⟩ := exists_eq_sum_C_mul_of_degree_le hP hp
  refine ⟨c, hc, fun c' hc' ↦ _root_.funext fun j ↦ sub_eq_zero.mp ?_⟩
  refine Fintype.linearIndependent_iff.mp hP.linearIndependent (c' - c) ?_ j
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Polynomial.smul_eq_C_mul, ← hc', ← hc,
    sub_self]

/-- Bundled $\mathbb{C}$-basis of `Polynomial.degreeLE ℂ n` formed by a three-term polynomial
basis $P_0, \ldots, P_n$. -/
noncomputable def IsThreeTermPolyBasis.basisDegreeLE {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) :
    Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLE ℂ n) :=
  let v : Fin (n + 1) → Polynomial.degreeLE ℂ n :=
    fun j ↦ ⟨P j, mem_degreeLE.mpr ((hP.degree_eq j).trans_le (WithBot.coe_le_coe.mpr j.is_le))⟩
  have hli : LinearIndependent ℂ v :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦
      Fintype.linearIndependent_iff.mp hP.linearIndependent c
        (by simpa [v] using congr_arg Subtype.val hc)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨p, hp⟩ -; obtain ⟨c, hc⟩ := exists_eq_sum_C_mul_of_degree_le hP (mem_degreeLE.mp hp)
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, Subtype.ext (by simpa [v, Polynomial.smul_eq_C_mul] using hc.symm)⟩
  Module.Basis.mk hli hsp

@[simp]
theorem IsThreeTermPolyBasis.coe_basisDegreeLE_apply {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (j : Fin (n + 1)) :
    ((hP.basisDegreeLE j : Polynomial.degreeLE ℂ n) : Polynomial ℂ) = P j := by
  rw [IsThreeTermPolyBasis.basisDegreeLE, Module.Basis.mk_apply]

end Polynomial

namespace Matrix

/-! ### Complex symmetric tridiagonal and generalized colleague matrices -/

/-- The complex symmetric tridiagonal matrix $A \in \mathbb{C}^{n \times n}$ with diagonal `α` and
superdiagonal and subdiagonal `β`. -/
def colleagueTridiag {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i = j then α i
    else if h₁ : (i : ℕ) + 1 = (j : ℕ) then β ⟨i, by omega⟩
    else if h₂ : (j : ℕ) + 1 = (i : ℕ) then β ⟨j, by omega⟩ else 0

theorem colleagueTridiag_def {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ) :
    colleagueTridiag α β = Matrix.of fun i j ↦
      if i = j then α i
      else if h₁ : (i : ℕ) + 1 = (j : ℕ) then β ⟨i, by omega⟩
      else if h₂ : (j : ℕ) + 1 = (i : ℕ) then β ⟨j, by omega⟩ else 0 := by rfl

@[simp, grind =]
theorem colleagueTridiag_apply_diag {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (i : Fin n) :
    colleagueTridiag α β i i = α i := by simp [colleagueTridiag_def]

@[simp, grind =]
theorem colleagueTridiag_apply_superdiag {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    {i j : Fin n} (h : (i : ℕ) + 1 = (j : ℕ)) :
    colleagueTridiag α β i j = β ⟨i, by omega⟩ := by
  rw [colleagueTridiag_def, of_apply, ite_eq_right (Fin.ne_of_val_ne (by omega)), dite_eq_left h]

@[simp, grind =]
theorem colleagueTridiag_apply_subdiag {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    {i j : Fin n} (h : (j : ℕ) + 1 = (i : ℕ)) :
    colleagueTridiag α β i j = β ⟨j, by omega⟩ := by
  rw [colleagueTridiag_def, of_apply, ite_eq_right (Fin.ne_of_val_ne (by omega)),
    dite_eq_right (by omega), dite_eq_left h]

@[simp, grind =]
theorem colleagueTridiag_apply_eq_zero {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    {i j : Fin n} (hne : i ≠ j) (hsup : (i : ℕ) + 1 ≠ (j : ℕ)) (hsub : (j : ℕ) + 1 ≠ (i : ℕ)) :
    colleagueTridiag α β i j = 0 := by
  rw [colleagueTridiag_def, of_apply, ite_eq_right hne, dite_eq_right hsup, dite_eq_right hsub]

/-- Rowwise formula for the matrix-vector product `(colleagueTridiag α β *ᵥ u) i`. -/
theorem colleagueTridiag_mulVec_apply {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (u : Fin n → ℂ) (i : Fin n) :
    (colleagueTridiag α β *ᵥ u) i =
      (if hi : 1 ≤ (i : ℕ) then β ⟨(i : ℕ) - 1, by omega⟩ * u ⟨(i : ℕ) - 1, by omega⟩ else 0) +
      α i * u i +
      (if hi' : (i : ℕ) + 1 < n then β ⟨i, by omega⟩ * u ⟨(i : ℕ) + 1, hi'⟩ else 0) := by
  rw [mulVec, dotProduct]
  have hentry : ∀ j : Fin n, colleagueTridiag α β i j * u j =
      (if hsub : (j : ℕ) + 1 = (i : ℕ) then β ⟨j, by omega⟩ * u j else 0) +
      (if i = j then α i * u j else 0) +
      (if hsup : (i : ℕ) + 1 = (j : ℕ) then β ⟨i, by omega⟩ * u j else 0) := fun j ↦ by
    obtain rfl | hne := eq_or_ne i j; · simp
    by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · have hnot_sub : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
      simp [hne, hsup, hnot_sub]
    · by_cases hsub : (j : ℕ) + 1 = (i : ℕ) <;> simp [hne, hsup, hsub]
  simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 2
  · split_ifs with hi
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩
        (fun j _ hj ↦ dite_eq_right fun h ↦ hj (Fin.ext (by dsimp only; omega)))
        (fun h ↦ absurd (Finset.mem_univ _) h), dite_eq_left (by dsimp only; omega)]
    · exact Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by omega)
  · split_ifs with hi'
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi'⟩
        (fun j _ hj ↦ dite_eq_right fun h ↦ hj (Fin.ext h.symm))
        (fun h ↦ absurd (Finset.mem_univ _) h), dite_eq_left rfl]
    · exact Finset.sum_eq_zero fun j _ ↦
        dite_eq_right fun (h : (i : ℕ) + 1 = (j : ℕ)) ↦ hi' (h ▸ j.isLt)

/-- Every tridiagonal matrix `colleagueTridiag α β` is complex symmetric. -/
@[simp]
theorem isSymm_colleagueTridiag {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ) :
    (colleagueTridiag α β).IsSymm := IsSymm.ext fun i j ↦ by
  obtain rfl | hne := eq_or_ne i j; · rfl
  by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
  · rw [colleagueTridiag_apply_subdiag α β hsup, colleagueTridiag_apply_superdiag α β hsup]
  · by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
    · rw [colleagueTridiag_apply_superdiag α β hsub, colleagueTridiag_apply_subdiag α β hsub]
    · rw [colleagueTridiag_apply_eq_zero α β hne.symm hsub hsup,
        colleagueTridiag_apply_eq_zero α β hne hsup hsub]

/-- Every tridiagonal matrix `colleagueTridiag α β` is lower Hessenberg. -/
theorem isLowerHessenberg_colleagueTridiag {n : ℕ} (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ) :
    (colleagueTridiag α β).IsLowerHessenberg :=
  isLowerHessenberg_iff.mpr fun _ _ hij ↦
    colleagueTridiag_apply_eq_zero α β (Fin.ne_of_val_ne (by omega)) (by omega) (by omega)

/-- For $n > 0$ and any $q \in \mathbb{C}^n$, `colleagueTridiag α β` coincides with
`symmFromGenerators α β e_{n-1} q` because $e_{n-1}$ vanishes on all indices $< n - 1$. -/
theorem colleagueTridiag_eq_symmFromGenerators {n : ℕ} (hn : 0 < n)
    (α : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (q : Fin n → ℂ) :
    colleagueTridiag α β = symmFromGenerators α β (Pi.single ⟨n - 1, by omega⟩ 1) q := by
  ext i j
  obtain hgt | hsup | heq | hsub | hlt : (i : ℕ) + 1 < (j : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) ∨
      (i : ℕ) = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := by omega
  · rw [colleagueTridiag_apply_eq_zero α β (Fin.ne_of_val_ne (by omega)) (by omega) (by omega),
      symmFromGenerators_apply_gt _ _ _ _ hgt,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp only; omega))]; ring
  · rw [colleagueTridiag_apply_superdiag α β hsup, symmFromGenerators_apply_superdiag _ _ _ _ hsup]
  · obtain rfl : i = j := Fin.ext heq; simp
  · rw [colleagueTridiag_apply_subdiag α β hsub, symmFromGenerators_apply_subdiag _ _ _ _ hsub]
  · rw [colleagueTridiag_apply_eq_zero α β (Fin.ne_of_val_ne (by omega)) (by omega) (by omega),
      symmFromGenerators_apply_lt _ _ _ _ hlt,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp only; omega))]; ring

/-- The rank-one update vector $q \in \mathbb{C}^n$ of a generalized colleague matrix, with
$q_j = -\beta_n (c_j / c_n)$ for $0 \le j < n$. -/
noncomputable def colleagueRankOneVec {n : ℕ} (βLast : ℂ) (c : Fin (n + 1) → ℂ) : Fin n → ℂ :=
  fun j ↦ -βLast * (c j.castSucc / c (Fin.last n))

theorem colleagueRankOneVec_def {n : ℕ} (βLast : ℂ) (c : Fin (n + 1) → ℂ) :
    colleagueRankOneVec βLast c = fun j ↦ -βLast * (c j.castSucc / c (Fin.last n)) := by rfl

@[simp, grind =]
theorem colleagueRankOneVec_apply {n : ℕ} (βLast : ℂ) (c : Fin (n + 1) → ℂ) (j : Fin n) :
    colleagueRankOneVec βLast c j = -βLast * (c j.castSucc / c (Fin.last n)) := by rfl

/-- The generalized colleague matrix $C = A + e_n q^T \in \mathbb{C}^{n \times n}$ associated with
recurrence vectors $\alpha, \beta \in \mathbb{C}^n$ and coefficients $c \in \mathbb{C}^{n+1}$. -/
noncomputable def colleagueMatrix {n : ℕ} (α β : Fin n → ℂ) (c : Fin (n + 1) → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  colleagueTridiag α (fun k ↦ β ⟨k, by omega⟩) +
    if hn : 0 < n then
      Matrix.vecMulVec (Pi.single ⟨n - 1, by omega⟩ 1)
        (colleagueRankOneVec (β ⟨n - 1, by omega⟩) c)
    else 0

theorem colleagueMatrix_def {n : ℕ} (α β : Fin n → ℂ) (c : Fin (n + 1) → ℂ) :
    colleagueMatrix α β c = colleagueTridiag α (fun k ↦ β ⟨k, by omega⟩) +
      if hn : 0 < n then
        Matrix.vecMulVec (Pi.single ⟨n - 1, by omega⟩ 1)
          (colleagueRankOneVec (β ⟨n - 1, by omega⟩) c)
      else 0 := by rfl

/-- Explicit decomposition $C = A + e_n q^T$ of `colleagueMatrix` when $n > 0$. -/
theorem colleagueMatrix_of_pos {n : ℕ} (hn : 0 < n) (α β : Fin n → ℂ) (c : Fin (n + 1) → ℂ) :
    colleagueMatrix α β c = colleagueTridiag α (fun k ↦ β ⟨k, by omega⟩) +
      Matrix.vecMulVec (Pi.single ⟨n - 1, by omega⟩ 1)
        (colleagueRankOneVec (β ⟨n - 1, by omega⟩) c) := by
  rw [colleagueMatrix_def, dite_eq_left hn]

/-- Representation of `colleagueMatrix α β c` for $n > 0$ in generator form
`symmFromGenerators α τ p q + vecMulVec p q`. -/
theorem colleagueMatrix_eq_symmFromGenerators_add_vecMulVec {n : ℕ} (hn : 0 < n)
    (α β : Fin n → ℂ) (c : Fin (n + 1) → ℂ) :
    colleagueMatrix α β c =
      symmFromGenerators α (fun k ↦ β ⟨k, by omega⟩)
        (Pi.single ⟨n - 1, by omega⟩ 1) (colleagueRankOneVec (β ⟨n - 1, by omega⟩) c) +
      Matrix.vecMulVec (Pi.single ⟨n - 1, by omega⟩ 1)
        (colleagueRankOneVec (β ⟨n - 1, by omega⟩) c) := by
  rw [colleagueMatrix_of_pos hn, ← colleagueTridiag_eq_symmFromGenerators hn]

/-- Every generalized colleague matrix is lower Hessenberg. -/
theorem isLowerHessenberg_colleagueMatrix {n : ℕ} (α β : Fin n → ℂ) (c : Fin (n + 1) → ℂ) :
    (colleagueMatrix α β c).IsLowerHessenberg := by
  by_cases hn : 0 < n
  · rw [colleagueMatrix_eq_symmFromGenerators_add_vecMulVec hn]
    exact isLowerHessenberg_symmFromGenerators_add_vecMulVec _ _ _ _
  · rw [colleagueMatrix_def, dite_eq_right hn, add_zero]
    exact isLowerHessenberg_colleagueTridiag _ _

end Matrix

namespace Polynomial

open scoped Matrix

/-! ### Eigenvalues, eigenvectors, and characteristic polynomial of colleague matrices -/

/-- Polynomial moment vector $(P_0(z), P_1(z), \ldots, P_{n-1}(z))^T \in \mathbb{C}^n$ at $z$. -/
def polyMomentVec {n : ℕ} (P : Fin (n + 1) → Polynomial ℂ) (z : ℂ) : Fin n → ℂ :=
  fun j ↦ (P j.castSucc).eval z

theorem polyMomentVec_def {n : ℕ} (P : Fin (n + 1) → Polynomial ℂ) (z : ℂ) :
    polyMomentVec P z = fun j ↦ (P j.castSucc).eval z := by rfl

@[simp, grind =]
theorem polyMomentVec_apply {n : ℕ} (P : Fin (n + 1) → Polynomial ℂ) (z : ℂ) (j : Fin n) :
    polyMomentVec P z j = (P j.castSucc).eval z := by rfl

/-- Whenever $n > 0$ and $\deg P_0 = 0$, `polyMomentVec P z` is nonzero for all
$z \in \mathbb{C}$. -/
theorem polyMomentVec_ne_zero {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    (hn : 0 < n) (hP0 : (P 0).degree = 0) (z : ℂ) : polyMomentVec P z ≠ 0 := fun h0 ↦ by
  have hval : polyMomentVec P z ⟨0, hn⟩ = 0 := congr_fun h0 ⟨0, hn⟩
  simp only [polyMomentVec_apply, Fin.castSucc_mk, Fin.zero_eta] at hval
  have hC : P 0 = C ((P 0).coeff 0) := eq_C_of_degree_le_zero hP0.le
  rw [hC, eval_C] at hval
  exact WithBot.bot_ne_coe ((by rw [hC, hval, map_zero] : P 0 = 0) ▸ hP0)

/-- For a three-term polynomial basis and $n > 0$, `polyMomentVec P z` is nonzero for all $z$. -/
theorem IsThreeTermPolyBasis.polyMomentVec_ne_zero {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} (hP : IsThreeTermPolyBasis P α β) (hn : 0 < n) (z : ℂ) :
    polyMomentVec P z ≠ 0 := Polynomial.polyMomentVec_ne_zero hn (hP.degree_eq 0) z

/-- Action of a generalized colleague matrix on the polynomial moment vector:
$C (P_0(z), \ldots, P_{n-1}(z))^T = z (P_0(z), \ldots, P_{n-1}(z))^T - (\beta_n / c_n) p(z) e_n$. -/
theorem colleagueMatrix_mulVec_polyMomentVec {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} {c : Fin (n + 1) → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (hn : 0 < n) (hc : c (Fin.last n) ≠ 0) (z : ℂ) :
    Matrix.colleagueMatrix α β c *ᵥ polyMomentVec P z =
      z • polyMomentVec P z -
        (β ⟨n - 1, by omega⟩ / c (Fin.last n) *
          (∑ j : Fin (n + 1), C (c j) * P j).eval z) • Pi.single ⟨n - 1, by omega⟩ 1 := by
  ext i
  rw [Matrix.colleagueMatrix_of_pos hn, Matrix.add_mulVec, Pi.add_apply,
    Matrix.colleagueTridiag_mulVec_apply, show (if hi : 1 ≤ (i : ℕ) then
      β ⟨(i : ℕ) - 1, by omega⟩ * polyMomentVec P z ⟨(i : ℕ) - 1, by omega⟩ else 0) =
      if hi : 1 ≤ (i : ℕ) then β ⟨(i : ℕ) - 1, by omega⟩ * (P ⟨(i : ℕ) - 1, by omega⟩).eval z
      else 0 by split_ifs <;> rfl]
  by_cases hi_lt : (i : ℕ) + 1 < n
  · have hi_ne : i ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    rw [dite_eq_left hi_lt, show (Matrix.vecMulVec (Pi.single ⟨n - 1, by omega⟩ (1 : ℂ))
        (Matrix.colleagueRankOneVec (β ⟨n - 1, by omega⟩) c) *ᵥ polyMomentVec P z) i = 0 by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hi_ne], add_zero]
    simp only [polyMomentVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hi_ne, mul_zero, sub_zero]
    rw [show (⟨(i : ℕ), by omega⟩ : Fin n) = i from Fin.ext rfl,
      show (⟨(i : ℕ) + 1, hi_lt⟩ : Fin n).castSucc = i.succ from Fin.ext rfl,
      hP.eval_three_term i z]
  · let iLast : Fin n := ⟨n - 1, by omega⟩
    rw [dite_eq_right hi_lt, add_zero, show i = iLast from Fin.ext (by dsimp [iLast]; omega)]
    have hrec := hP.eval_three_term iLast z
    rw [show iLast.succ = Fin.last n from
      Fin.ext (by simp only [iLast, Fin.val_succ, Fin.val_last]; omega)] at hrec
    have hp_eval : (∑ j : Fin (n + 1), C (c j) * P j).eval z =
        (∑ j : Fin n, c j.castSucc * (P j.castSucc).eval z) +
          c (Fin.last n) * (P (Fin.last n)).eval z := by
      have hmap := map_sum (evalRingHom z) (fun j : Fin (n + 1) ↦ C (c j) * P j) Finset.univ
      simp only [coe_evalRingHom, eval_mul, eval_C] at hmap; rw [hmap, Fin.sum_univ_castSucc]
    have hrank : (Matrix.vecMulVec (Pi.single iLast (1 : ℂ))
        (Matrix.colleagueRankOneVec (β iLast) c) *ᵥ polyMomentVec P z) iLast =
        β iLast * (P (Fin.last n)).eval z -
          β iLast / c (Fin.last n) * (∑ j : Fin (n + 1), C (c j) * P j).eval z := by
      rw [hp_eval, Matrix.mulVec, dotProduct, show ∑ j : Fin n,
          Matrix.vecMulVec (Pi.single iLast (1 : ℂ)) (Matrix.colleagueRankOneVec (β iLast) c)
            iLast j * polyMomentVec P z j =
          -(β iLast / c (Fin.last n)) * ∑ j : Fin n, c j.castSucc * (P j.castSucc).eval z by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul, Matrix.colleagueRankOneVec_apply,
          polyMomentVec_apply]; ring, mul_add, ← mul_assoc, div_mul_cancel₀ _ hc]; ring
    change _ + (Matrix.vecMulVec (Pi.single iLast (1 : ℂ))
      (Matrix.colleagueRankOneVec (β iLast) c) *ᵥ polyMomentVec P z) iLast =
      ((z • polyMomentVec P z - (β iLast / c (Fin.last n) *
        (∑ j : Fin (n + 1), C (c j) * P j).eval z) •
          (Pi.single iLast (1 : ℂ) : Fin n → ℂ)) : Fin n → ℂ) iLast
    rw [hrank]; simp only [polyMomentVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, mul_one]; linear_combination -hrec

/-- Eigenvector characterization for a generalized colleague matrix ($n > 0$):
$C u = z u$ holds if and only if $u = \kappa (P_0(z), \ldots, P_{n-1}(z))^T$ for some
$\kappa \in \mathbb{C}$ satisfying $p(z) = 0$ whenever $\kappa \ne 0$. -/
theorem colleagueMatrix_mulVec_eq_smul_iff {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} {c : Fin (n + 1) → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (hn : 0 < n) (hc : c (Fin.last n) ≠ 0)
    (u : Fin n → ℂ) (z : ℂ) :
    Matrix.colleagueMatrix α β c *ᵥ u = z • u ↔
      ∃ κ : ℂ, u = κ • polyMomentVec P z ∧
        (κ ≠ 0 → (∑ j : Fin (n + 1), C (c j) * P j).eval z = 0) := by
  constructor
  · intro hu
    let κ : ℂ := u ⟨0, hn⟩ / (P 0).eval z
    have hu_eq : ∀ k : ℕ, ∀ hk : k < n, u ⟨k, hk⟩ = κ * (P ⟨k, by omega⟩).eval z := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk; rcases k with _ | m
        · rw [show (⟨0, hk⟩ : Fin n) = ⟨0, hn⟩ from rfl,
            show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl]
          exact (div_mul_cancel₀ _ (hP.eval_zero_ne_zero z)).symm
        · let mFin : Fin n := ⟨m, by omega⟩
          have hm_ne_last : mFin ≠ ⟨n - 1, by omega⟩ :=
            Fin.ne_of_val_ne (by simp only [mFin]; omega)
          have hrow : (Matrix.colleagueMatrix α β c *ᵥ u) mFin = z * u mFin := by
            simpa [Pi.smul_apply] using congr_fun hu mFin
          rw [Matrix.colleagueMatrix_of_pos hn, Matrix.add_mulVec, Pi.add_apply,
            Matrix.colleagueTridiag_mulVec_apply, dite_eq_left (hk : (mFin : ℕ) + 1 < n),
            show (Matrix.vecMulVec (Pi.single ⟨n - 1, by omega⟩ (1 : ℂ))
              (Matrix.colleagueRankOneVec (β ⟨n - 1, by omega⟩) c) *ᵥ u) mFin = 0 by
                simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
                  Pi.single_eq_of_ne hm_ne_last], add_zero,
            show (if hm1 : 1 ≤ (mFin : ℕ) then
              β ⟨(mFin : ℕ) - 1, by omega⟩ * u ⟨(mFin : ℕ) - 1, by omega⟩ else 0) =
              κ * (if hm1 : 1 ≤ (mFin : ℕ) then
                β ⟨(mFin : ℕ) - 1, by omega⟩ * (P ⟨(mFin : ℕ) - 1, by omega⟩).eval z else 0) by
              split_ifs with hm1
              · rw [ih ((mFin : ℕ) - 1) (by simp only [mFin]; omega) (by simp only [mFin]; omega)]
                ring
              · ring,
            show (⟨(mFin : ℕ), by omega⟩ : Fin n) = mFin from Fin.ext rfl] at hrow
          have ih_m : u mFin = κ * (P mFin.castSucc).eval z := ih m (by omega) (by omega)
          rw [ih_m] at hrow
          have heval_rec := congr_arg (κ * ·) (hP.eval_three_term mFin z)
          rw [show mFin.succ = ⟨m + 1, by omega⟩ from rfl] at heval_rec
          exact mul_left_cancel₀ (hP.beta_ne_zero mFin)
            (by linear_combination hrow - heval_rec.symm)
    have hu_vec : u = κ • polyMomentVec P z := _root_.funext fun (j : Fin n) ↦ hu_eq (j : ℕ) j.isLt
    refine ⟨κ, hu_vec, fun hκ ↦ ?_⟩
    rw [hu_vec, Matrix.mulVec_smul, colleagueMatrix_mulVec_polyMomentVec hP hn hc z,
      smul_sub, smul_smul, mul_comm κ z, ← smul_smul] at hu
    have hlast := congr_fun hu ⟨n - 1, by omega⟩
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      sub_eq_self] at hlast
    exact ((mul_eq_zero.mp hlast).resolve_left hκ |> mul_eq_zero.mp).resolve_left
      (div_ne_zero (hP.beta_ne_zero ⟨n - 1, by omega⟩) hc)
  · rintro ⟨κ, rfl, hκ⟩; by_cases hκ0 : κ = 0; · simp [hκ0]
    rw [Matrix.mulVec_smul, colleagueMatrix_mulVec_polyMomentVec hP hn hc z, hκ hκ0,
      mul_zero, zero_smul, sub_zero, smul_comm]

/-- For $n > 0$ and $c_n \ne 0$, $z \in \mathbb{C}$ admits a nonzero eigenvector of $C$ if and only
if $z$ is a root of $p = \sum_{j=0}^n c_j P_j$. -/
theorem exists_ne_zero_mulVec_colleagueMatrix_iff_isRoot {n : ℕ}
    {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ} {c : Fin (n + 1) → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (hn : 0 < n) (hc : c (Fin.last n) ≠ 0) (z : ℂ) :
    (∃ u : Fin n → ℂ, u ≠ 0 ∧ Matrix.colleagueMatrix α β c *ᵥ u = z • u) ↔
      (∑ j : Fin (n + 1), C (c j) * P j).IsRoot z := by
  rw [Polynomial.IsRoot.def]
  refine ⟨fun ⟨u, hu_ne, hu_eig⟩ ↦ ?_, fun hpz ↦ ⟨polyMomentVec P z, hP.polyMomentVec_ne_zero hn z,
    (colleagueMatrix_mulVec_eq_smul_iff hP hn hc _ z).mpr ⟨1, (one_smul _ _).symm, fun _ ↦ hpz⟩⟩⟩
  obtain ⟨κ, rfl, hκ⟩ := (colleagueMatrix_mulVec_eq_smul_iff hP hn hc u z).mp hu_eig
  exact hκ fun h0 ↦ hu_ne (by simp [h0])

/-- Linear-endomorphism eigenvalue formulation: for $n > 0$ and $c_n \ne 0$, $z \in \mathbb{C}$ is
an eigenvalue of `Matrix.toLin' (Matrix.colleagueMatrix α β c)` iff $z$ is a root of
$\sum_{j=0}^n c_j P_j$. -/
theorem hasEigenvalue_toLin'_colleagueMatrix_iff_isRoot {n : ℕ}
    {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ} {c : Fin (n + 1) → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (hn : 0 < n) (hc : c (Fin.last n) ≠ 0) (z : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (Matrix.colleagueMatrix α β c)) z ↔
      (∑ j : Fin (n + 1), C (c j) * P j).IsRoot z := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
    ← exists_ne_zero_mulVec_colleagueMatrix_iff_isRoot hP hn hc z]
  exact ⟨fun ⟨u, h1, h2⟩ ↦ ⟨u, h2, h1⟩, fun ⟨u, h1, h2⟩ ↦ ⟨u, h2, h1⟩⟩

/-- For every $n \in \mathbb{N}$ and $c_n \ne 0$, the characteristic polynomial of the generalized
colleague matrix equals $\mathrm{lc}(p)^{-1} p$ where $p = \sum_{j=0}^n c_j P_j$. -/
theorem charpoly_colleagueMatrix {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} {c : Fin (n + 1) → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (hc : c (Fin.last n) ≠ 0) :
    (Matrix.colleagueMatrix α β c).charpoly =
      C (∑ j : Fin (n + 1), C (c j) * P j).leadingCoeff⁻¹ *
        ∑ j : Fin (n + 1), C (c j) * P j := by
  let p : Polynomial ℂ := ∑ j : Fin (n + 1), C (c j) * P j
  change (Matrix.colleagueMatrix α β c).charpoly = C p.leadingCoeff⁻¹ * p
  rcases n with _ | m
  · have hp_deg : p.degree = 0 := (hP.degree_sum_C_mul_eq_iff c).mpr hc
    have hp_nat : p.natDegree = 0 := natDegree_eq_of_degree_eq_some hp_deg
    have hp_C : p = C p.leadingCoeff := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hp_nat]
      rw [leadingCoeff, hp_nat]
    calc (Matrix.colleagueMatrix α β c).charpoly = 1 := Matrix.charpoly_isEmpty
      _ = C (p.leadingCoeff⁻¹ * p.leadingCoeff) := by
          rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr
            fun h0 ↦ WithBot.bot_ne_coe (h0 ▸ hp_deg)), map_one]
      _ = C p.leadingCoeff⁻¹ * p := by rw [C_mul, ← hp_C]
  · have hn : 0 < m + 1 := Nat.succ_pos m
    let Cmat := Matrix.colleagueMatrix α β c
    let v : Fin (m + 1) → Polynomial ℂ := fun j ↦ P j.castSucc
    let u : Fin (m + 1) → Polynomial ℂ := fun i ↦ ∑ j : Fin (m + 1), v j * Cmat.charmatrix i j
    have hu_eq : ∀ i : Fin (m + 1), u i =
        if (i : ℕ) = m then C (β (Fin.last m) / c (Fin.last (m + 1))) * p else 0 := fun i ↦ by
      apply Polynomial.funext; intro z
      have hmap := map_sum (evalRingHom z)
        (fun j : Fin (m + 1) ↦ v j * Cmat.charmatrix i j) Finset.univ
      simp only [coe_evalRingHom, eval_mul] at hmap
      have hterm : ∑ j : Fin (m + 1), (v j).eval z * (Cmat.charmatrix i j).eval z =
          z * polyMomentVec P z i - (Cmat *ᵥ polyMomentVec P z) i := by
        simp only [v, Matrix.charmatrix_apply, Matrix.diagonal_apply, eval_sub, eval_C, mul_sub,
          Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, polyMomentVec_apply]
        congr 1
        · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
            (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [mul_comm]
        · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hcol_z := congr_fun (colleagueMatrix_mulVec_polyMomentVec hP hn hc z) i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel] at hcol_z
      change (u i).eval z = _; rw [hmap, hterm, hcol_z]
      rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl]
      by_cases hi : (i : ℕ) = m
      · rw [ite_eq_left hi, show i = Fin.last m from Fin.ext hi, Pi.single_eq_same, eval_mul,
          eval_C]; dsimp [p]; ring
      · rw [ite_eq_right hi, Pi.single_eq_of_ne (Fin.ne_of_val_ne hi), eval_zero]; ring
    have hdet_N : (Cmat.charmatrix.updateCol 0 u).det = P 0 * Cmat.charmatrix.det := by
      simpa [u, v, Fin.castSucc_zero, Polynomial.smul_eq_C_mul] using
        Matrix.det_updateCol_sum Cmat.charmatrix 0 v
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last m)
      (fun i _ hi ↦ by simp [hu_eq, show (i : ℕ) ≠ m from fun h ↦ hi (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hdet_N
    simp only [Fin.val_last, Matrix.updateCol_self, hu_eq, ↓reduceIte] at hdet_N
    let S : Matrix (Fin m) (Fin m) (Polynomial ℂ) :=
      (Cmat.charmatrix.updateCol 0 u).submatrix (Fin.last m).succAbove Fin.succ
    have hS_entry : ∀ i j : Fin m, S i j = Cmat.charmatrix i.castSucc j.succ := fun i j ↦ by
      simp [S, Fin.succAbove_last, Fin.succ_ne_zero]
    have hS_low : S.IsLowerTriangular := fun i j hij ↦ by
      have hij' : i < j := hij
      rw [hS_entry i j, Matrix.charmatrix_apply_ne _ _ _ (Fin.ne_of_val_ne (by
        rw [Fin.val_castSucc, Fin.val_succ]; exact ne_of_lt (Nat.lt_succ_of_lt hij')))]
      have hhess : Cmat i.castSucc j.succ = 0 :=
        Matrix.isLowerHessenberg_iff.mp (Matrix.isLowerHessenberg_colleagueMatrix α β c)
          i.castSucc j.succ (by rw [Fin.val_castSucc, Fin.val_succ]; exact Nat.succ_lt_succ hij')
      rw [hhess, map_zero, neg_zero]
    have hS_diag : ∀ i : Fin m, S i i = -C (β i.castSucc) := fun i ↦ by
      rw [hS_entry i i, Matrix.charmatrix_apply_ne _ _ _ (Fin.ne_of_val_ne (by simp))]
      have hi_ne : i.castSucc ≠ ⟨m + 1 - 1, by omega⟩ := Fin.ne_of_val_ne <| by
        simp only [Fin.val_castSucc, add_tsub_cancel_right, ne_eq]; exact i.isLt.ne
      have hC_sup : Cmat i.castSucc i.succ = β i.castSucc := by
        dsimp only [Cmat]
        rw [Matrix.colleagueMatrix_of_pos hn, Matrix.add_apply,
          Matrix.colleagueTridiag_apply_superdiag _ _ (by simp), Matrix.vecMulVec_apply,
          Pi.single_eq_of_ne hi_ne, zero_mul, add_zero]
      rw [hC_sup]
    have hS_det : S.det = (-1 : Polynomial ℂ) ^ m * C (∏ i : Fin m, β i.castSucc) := by
      rw [Matrix.det_of_isLowerTriangular S hS_low]
      calc ∏ i : Fin m, S i i = ∏ i : Fin m, (-1 : Polynomial ℂ) * C (β i.castSucc) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hS_diag i, neg_one_mul]
        _ = (-1 : Polynomial ℂ) ^ m * C (∏ i : Fin m, β i.castSucc) := by
            rw [Finset.prod_mul_distrib]; simp [map_prod]
    change (-1) ^ m * (C (β (Fin.last m) / c (Fin.last (m + 1))) * p) * S.det =
      P 0 * Cmat.charmatrix.det at hdet_N
    have hprod_ne : (∏ j : Fin (m + 1), β j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hP.beta_ne_zero j
    have hP0_lead_ne : (P 0).leadingCoeff ≠ 0 := hP.leadingCoeff_ne_zero 0
    have hscalar : (P 0).leadingCoeff * p.leadingCoeff⁻¹ =
        (∏ j : Fin (m + 1), β j) / c (Fin.last (m + 1)) := by
      rw [hP.leadingCoeff_sum_C_mul hc, hP.leadingCoeff_last, mul_inv, mul_inv, inv_inv]; field_simp
    have hRHS_eq : (-1 : Polynomial ℂ) ^ m * (C (β (Fin.last m) / c (Fin.last (m + 1))) * p) *
        ((-1 : Polynomial ℂ) ^ m * C (∏ i : Fin m, β i.castSucc)) =
        P 0 * (C p.leadingCoeff⁻¹ * p) := by
      calc (-1 : Polynomial ℂ) ^ m * (C (β (Fin.last m) / c (Fin.last (m + 1))) * p) *
            ((-1 : Polynomial ℂ) ^ m * C (∏ i : Fin m, β i.castSucc))
          = ((-1 : Polynomial ℂ) ^ m * (-1 : Polynomial ℂ) ^ m) *
              (C (β (Fin.last m) / c (Fin.last (m + 1))) * C (∏ i : Fin m, β i.castSucc)) * p := by
              ring
        _ = C ((∏ j : Fin (m + 1), β j) / c (Fin.last (m + 1))) * p := by
              rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← C_mul,
                Fin.prod_univ_castSucc]; congr 2; ring
        _ = P 0 * (C p.leadingCoeff⁻¹ * p) := by
              rw [← hscalar, C_mul, ← hP.eq_C_leadingCoeff_zero, mul_assoc]
    rw [hS_det, hRHS_eq] at hdet_N
    exact mul_left_cancel₀ (hP.ne_zero 0) hdet_N.symm

/-- For every $n \in \mathbb{N}$ and $c_n \ne 0$, the multiset of roots of the characteristic
polynomial of `Matrix.colleagueMatrix α β c` coincides (with algebraic multiplicities) with the
multiset of roots of $\sum_{j=0}^n c_j P_j$. -/
theorem roots_charpoly_colleagueMatrix {n : ℕ} {P : Fin (n + 1) → Polynomial ℂ}
    {α β : Fin n → ℂ} {c : Fin (n + 1) → ℂ}
    (hP : IsThreeTermPolyBasis P α β) (hc : c (Fin.last n) ≠ 0) :
    (Matrix.colleagueMatrix α β c).charpoly.roots = (∑ j : Fin (n + 1), C (c j) * P j).roots := by
  have hp_deg := (hP.degree_sum_C_mul_eq_iff c).mpr hc
  rw [charpoly_colleagueMatrix hP hc, Polynomial.roots_C_mul _
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ WithBot.bot_ne_coe (h0 ▸ hp_deg)))]

end Polynomial


end
