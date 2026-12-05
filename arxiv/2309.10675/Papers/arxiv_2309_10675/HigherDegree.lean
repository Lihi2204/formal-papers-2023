module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pablo A. Parrilo,
   "Improved Nonnegativity Testing in the Bernstein Basis via Geometric Means",
   arXiv:2309.10675v1, https://arxiv.org/abs/2309.10675. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10675.Cubic

/-!
# Arbitrary-Degree Geometric Bernstein Cones, Tridiagonal Gram Matrices, and Subdivision

Arbitrary-degree cones $\mathcal{P}_d, \mathcal{NB}_d, \mathcal{GB}_d$, rotated SOC sufficiency,
tridiagonal Markov–Lukács Gram matrices, and subdivision certification (`arXiv:2309.10675v1`)
under standard Lean axioms.

## Main declarations
- `polyP`, `polyNB`, `mem_polyP_of_exists_rotatedSOC`,
  `exists_counterexample_lemma3_deg_{zero,one,two}`, `two_mul_X_sub_one_pow_four_mem_polyP`,
  `bernsteinCoeff_two_mul_X_sub_one_pow_four`, `not_exists_rotatedSOC_two_mul_X_sub_one_pow_four`.
- `scalarGBChoice`, `scalarGBChoice_of_interior`, `polyGB`,
  `mem_polyGB_iff_endpoints_and_interior`, `polyNB_subset_polyGB`, `polyGB_subset_polyP`,
  `polyNB_ssubset_polyGB`, `polyGB_ssubset_polyP`, `polyP_three_eq_cubicP`,
  `polyNB_three_eq_cubicNB`, `polyGB_three_eq_cubicGB`,
  `scalarGBChoice_three_one_eq_cubicC1_div_three`, `scalarGBChoice_three_two_eq_cubicC2_div_three`.
- `tridiagA`, `tridiagF`, `tridiagGramM1`, `tridiagGramM2`, `eval_eq_tridiagGram_markov_lukacs`,
  `mem_polyP_of_posSemidef_tridiagGram`, `posSemidef_tridiagGram_of_rotatedSOC`, `subdivCertifies`,
  `subdivCertifies_sound`.

## Source correspondence & errata
- Section 2 (`sections/preliminaries.tex`, L5–7):
  `polyP_three_eq_cubicP`, `polyNB_three_eq_cubicNB`, `polyGB_three_eq_cubicGB`.
- Section 4 (`sections/higher_degree.tex`, Defs. 8–10, Lemma 3
  `\label{lem:gen_nonnegative_socp}`, Example 4, Theorem 3 `\label{thm:1in2in3_general}`),
  Appendix B, and Section 6.1.
- Errata: Lemma 3 requires $d \ge 3$ (and eq. (18) writes upper limit $k$ for $d$); counterexamples
  at $d \in \{0, 1, 2\}$ are proved in `exists_counterexample_lemma3_deg_*`, while Theorem 3 holds
  for all $d \in \mathbb{N}$.
-/
public section
noncomputable section
open Polynomial
open scoped Matrix
namespace Papers.arxiv_2309_10675

/-! ### 1. Arbitrary-Degree Cones $\mathcal{P}_d$, $\mathcal{NB}_d$, and Rotated SOC Sufficiency -/

/-- Set $\mathcal{P}_d$ of real polynomials of degree at most $d$ nonnegative on $[0, 1]$. -/
def polyP (d : ℕ) : Set ℝ[X] := nonnegPolyOnUnitInterval d
/-- Definitional unfolding of `polyP`. -/
theorem polyP_def (d : ℕ) : polyP d = nonnegPolyOnUnitInterval d := by rfl
/-- Pointwise membership characterization of `polyP d`. -/
@[simp, grind =] theorem mem_polyP_iff {d : ℕ} {p : ℝ[X]} :
    p ∈ polyP d ↔ p ∈ Polynomial.degreeLE ℝ d ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x := by
  rw [polyP_def, mem_nonnegPolyOnUnitInterval_iff]
/-- Cubic specialization $\mathcal{P}_3 = \mathcal{P}$. -/
theorem polyP_three_eq_cubicP : polyP 3 = cubicP := by
  ext p; rw [mem_polyP_iff, mem_cubicP_iff]; rfl
/-- Set $\mathcal{NB}_d$ of degree-$\le d$ polynomials with nonnegative Bernstein coefficients. -/
def polyNB (d : ℕ) : Set ℝ[X] :=
  {p | p ∈ Polynomial.degreeLE ℝ d ∧ ∀ i : Fin (d + 1), 0 ≤ bernsteinCoeff d p i.1}
/-- Definitional unfolding of `polyNB`. -/
theorem polyNB_def (d : ℕ) : polyNB d = {p | p ∈ Polynomial.degreeLE ℝ d ∧
    ∀ i : Fin (d + 1), 0 ≤ bernsteinCoeff d p i.1} := by rfl
/-- Pointwise membership characterization of `polyNB d`. -/
@[simp, grind =] theorem mem_polyNB_iff {d : ℕ} {p : ℝ[X]} : p ∈ polyNB d ↔
    p ∈ Polynomial.degreeLE ℝ d ∧ ∀ i : Fin (d + 1), 0 ≤ bernsteinCoeff d p i.1 := by
  rw [polyNB_def]; rfl
/-- Cubic specialization $\mathcal{NB}_3 = \mathcal{NB}$. -/
theorem polyNB_three_eq_cubicNB : polyNB 3 = cubicNB := by
  ext p; rw [mem_polyNB_iff, mem_cubicNB_iff]; rfl

private lemma weighted_mem_rotatedSOC {u₀ u₁ a m w₀ w₁ : ℝ} (hm : 0 < m) (hw₀ : 0 < w₀)
    (hw₁ : 0 < w₁) (h : (u₀, u₁, a * Real.sqrt (m / (w₀ * w₁))) ∈ rotatedSOC) :
    (w₀ * u₀, w₁ * u₁, a * Real.sqrt m) ∈ rotatedSOC := by
  rcases mem_rotatedSOC_iff.mp h with ⟨hu₀, hu₁, hsq⟩; have hw := mul_pos hw₀ hw₁
  rw [mem_rotatedSOC_iff]; refine ⟨mul_nonneg hw₀.le hu₀, mul_nonneg hw₁.le hu₁, ?_⟩
  rw [mul_pow, Real.sq_sqrt (div_nonneg hm.le hw.le)] at hsq; rw [mul_pow, Real.sq_sqrt hm.le]
  linarith [mul_le_mul_of_nonneg_left hsq hw.le,
    show w₀ * w₁ * (a ^ 2 * (m / (w₀ * w₁))) = a ^ 2 * m by field_simp [hw.ne']]

/-- Rotated SOC sufficient condition for $p \in \mathcal{P}_d$ ($d \ge 3$, $c_0 = c_d = 0$). -/
theorem mem_polyP_of_exists_rotatedSOC {d : ℕ} (hd : 3 ≤ d) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ d) {c : ℤ → ℝ} (hc0 : c 0 = 0) (hcd : c d = 0)
    (hsoc : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d → (bernsteinCoeff d p ((i : ℤ) - 1) - c ((i : ℤ) - 1),
      bernsteinCoeff d p ((i : ℤ) + 1) - c ((i : ℤ) + 1), c i * Real.sqrt (bernsteinM d i /
        (bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1)))) ∈ rotatedSOC) :
    p ∈ polyP d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  refine mem_polyP_iff.mpr ⟨hp, fun x hx ↦ ?_⟩
  let b : ℕ → ℝ := fun j ↦ (bernsteinPolynomial ℝ (m + 3) j).eval x
  let t : ℕ → ℝ := fun j ↦ bernsteinW (m + 3) j * (bernsteinCoeff (m + 3) p j - c j) * b j
  have hnn : 0 ≤ ∑ k ∈ Finset.range (m + 2), (t k + t (k + 2) + c (k + 1 : ℕ) * b (k + 1)) :=
    Finset.sum_nonneg fun k hk ↦ by
      have hkm := Finset.mem_range.mp hk
      have hm_pos : 0 < bernsteinM (m + 3) (k + 1) := bernsteinM_pos (by omega) (by omega)
      have hdual := self_dual_rotatedSOC
        (weighted_mem_rotatedSOC hm_pos (bernsteinW_pos _ _) (bernsteinW_pos _ _)
          (hsoc (k + 1) (by omega) (by omega)))
        (bernsteinPolynomial_mem_rotatedSOC (d := m + 3) (i := k + 1) (by omega) (by omega) hx)
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega, Nat.add_sub_cancel,
        show k + 1 + 1 = k + 2 from rfl,
        show c (k + 1 : ℕ) * Real.sqrt (bernsteinM (m + 3) (k + 1)) *
            (b (k + 1) / Real.sqrt (bernsteinM (m + 3) (k + 1))) = c (k + 1 : ℕ) * b (k + 1) by
          field_simp [(Real.sqrt_pos.mpr hm_pos).ne']] at hdual; exact hdual
  let g : ℕ → ℝ := fun j ↦ bernsteinCoeff (m + 3) p j * b j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_succ' t (m + 1),
    Finset.sum_range_succ' (fun k ↦ t (k + 1)) m,
    Finset.sum_range_succ (fun k ↦ t (k + 2)) (m + 1), Finset.sum_range_succ (fun k ↦ t (k + 2)) m,
    Finset.sum_range_succ (fun k ↦ c (k + 1 : ℕ) * b (k + 1)) (m + 1),
    Finset.sum_range_succ' (fun k ↦ c (k + 1 : ℕ) * b (k + 1)) m] at hnn
  have hint : (∑ r ∈ Finset.range m, t (r + 1 + 1)) + (∑ r ∈ Finset.range m, t (r + 2)) +
      (∑ r ∈ Finset.range m, c (r + 1 + 1 : ℕ) * b (r + 1 + 1)) =
      ∑ r ∈ Finset.range m, g (r + 1 + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; have hrm := Finset.mem_range.mp hr
    have hwr : bernsteinW (m + 3) (r + 2 : ℕ) = 1 / 2 := by
      rw [bernsteinW_def, ite_eq_left_iff]; omega
    dsimp only [t, g]; simp only [Nat.add_assoc, show 1 + 1 = 2 from rfl, hwr]; ring
  rw [eval_eq_sum_bernsteinCoeff hp x, Fin.sum_univ_eq_sum_range g, Finset.sum_range_succ g (m + 3),
    Finset.sum_range_succ g (m + 2), Finset.sum_range_succ' g (m + 1),
    Finset.sum_range_succ' (fun j ↦ g (j + 1)) m]
  have hbnd : t 0 + t (0 + 1) + t (m + 2) + t (m + 1 + 2) + c (0 + 1 : ℕ) * b (0 + 1) +
      c (m + 1 + 1 : ℕ) * b (m + 1 + 1) = g 0 + g (0 + 1) + g (m + 2) + g (m + 3) := by
    dsimp only [t, g]; simp only [Nat.add_assoc, Nat.zero_add, show 1 + 1 = 2 from rfl,
      show 1 + 2 = 3 from rfl, Nat.cast_zero, Nat.cast_one, hc0, hcd, sub_zero]
    rw [bernsteinW_def, bernsteinW_def, bernsteinW_def, bernsteinW_def]
    split_ifs <;> first | omega | ring
  linarith
/-- Counterexample at $d = 0$: $p = -1$ and $c = 0$ satisfy the vacuous SOC hypothesis. -/
theorem exists_counterexample_lemma3_deg_zero : ∃ (p : ℝ[X]) (c : ℤ → ℝ),
    p ∈ Polynomial.degreeLE ℝ (0 : ℕ) ∧ c 0 = 0 ∧ (∀ i : ℕ, 1 ≤ i → i + 1 ≤ 0 →
      (bernsteinCoeff 0 p ((i : ℤ) - 1) - c ((i : ℤ) - 1), bernsteinCoeff 0 p ((i : ℤ) + 1) -
        c ((i : ℤ) + 1), c i * Real.sqrt (bernsteinM 0 i / (bernsteinW 0 ((i : ℤ) - 1) *
          bernsteinW 0 ((i : ℤ) + 1)))) ∈ rotatedSOC) ∧ p ∉ polyP 0 := by
  refine ⟨-1, 0, by rw [mem_degreeLE_iff_natDegree_le]; simp, rfl, fun _ _ hi ↦ by omega, ?_⟩
  rw [mem_polyP_iff]; rintro ⟨_, hnn⟩; have h0 := hnn 0 ⟨le_rfl, zero_le_one⟩; norm_num at h0
/-- Counterexample at $d = 1$: $p = -1$ and $c = 0$ satisfy the vacuous SOC hypothesis. -/
theorem exists_counterexample_lemma3_deg_one : ∃ (p : ℝ[X]) (c : ℤ → ℝ),
    p ∈ Polynomial.degreeLE ℝ (1 : ℕ) ∧ c 0 = 0 ∧ c 1 = 0 ∧ (∀ i : ℕ, 1 ≤ i → i + 1 ≤ 1 →
      (bernsteinCoeff 1 p ((i : ℤ) - 1) - c ((i : ℤ) - 1), bernsteinCoeff 1 p ((i : ℤ) + 1) -
        c ((i : ℤ) + 1), c i * Real.sqrt (bernsteinM 1 i / (bernsteinW 1 ((i : ℤ) - 1) *
          bernsteinW 1 ((i : ℤ) + 1)))) ∈ rotatedSOC) ∧ p ∉ polyP 1 := by
  refine ⟨-1, 0, by rw [mem_degreeLE_iff_natDegree_le]; simp, rfl, rfl, fun _ _ hi ↦ by omega, ?_⟩
  rw [mem_polyP_iff]; rintro ⟨_, hnn⟩; have h0 := hnn 0 ⟨le_rfl, zero_le_one⟩; norm_num at h0
/-- Counterexample at $d = 2$: $p = (1 - X)^2 - 20 X (1 - X) + X^2$ with $c = 0$ fails $p \ge 0$. -/
theorem exists_counterexample_lemma3_deg_two : ∃ (p : ℝ[X]) (c : ℤ → ℝ),
    p ∈ Polynomial.degreeLE ℝ (2 : ℕ) ∧ c 0 = 0 ∧ c 2 = 0 ∧ (∀ i : ℕ, 1 ≤ i → i + 1 ≤ 2 →
      (bernsteinCoeff 2 p ((i : ℤ) - 1) - c ((i : ℤ) - 1), bernsteinCoeff 2 p ((i : ℤ) + 1) -
        c ((i : ℤ) + 1), c i * Real.sqrt (bernsteinM 2 i / (bernsteinW 2 ((i : ℤ) - 1) *
          bernsteinW 2 ((i : ℤ) + 1)))) ∈ rotatedSOC) ∧ p ∉ polyP 2 := by
  let p : ℝ[X] := (1 - X) ^ 2 - 20 * X * (1 - X) + X ^ 2
  have hexp : p = ∑ j : Fin 3, (![1, -10, 1] : Fin 3 → ℝ) j • bernsteinPolynomial ℝ 2 j.1 := by
    rw [Fin.sum_univ_three]
    simp [p, bernsteinPolynomial, Polynomial.smul_eq_C_mul, map_ofNat]; ring
  refine ⟨p, 0, hexp ▸ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (bernsteinPolynomial_mem_degreeLE 2 j.1), rfl, rfl, fun i _ _ ↦ ?_, ?_⟩
  · obtain rfl : i = 1 := by omega
    norm_num [show bernsteinCoeff 2 p 0 = 1 by simpa using bernsteinCoeff_unique hexp 0,
      show bernsteinCoeff 2 p 2 = 1 by simpa using bernsteinCoeff_unique hexp 2]
  · rw [mem_polyP_iff]; rintro ⟨_, hnn⟩
    have hhalf := hnn (1 / 2) ⟨by norm_num, by norm_num⟩; norm_num [p] at hhalf
/-- The quartic polynomial $(2 X - 1)^4$ belongs to $\mathcal{P}_4$. -/
theorem two_mul_X_sub_one_pow_four_mem_polyP : ((2 * X - 1 : ℝ[X]) ^ 4) ∈ polyP 4 := by
  rw [mem_polyP_iff, mem_degreeLE_iff_natDegree_le]; refine ⟨by compute_degree, fun x _ ↦ ?_⟩
  rw [show ((2 * X - 1 : ℝ[X]) ^ 4).eval x = ((2 * x - 1) ^ 2) ^ 2 by simp; ring]; exact sq_nonneg _
/-- The degree-$4$ Bernstein coefficients of $(2 X - 1)^4$ are $(1, -1, 1, -1, 1)$. -/
theorem bernsteinCoeff_two_mul_X_sub_one_pow_four :
    (fun i : Fin 5 ↦ bernsteinCoeff 4 ((2 * X - 1 : ℝ[X]) ^ 4) i.1) = ![1, -1, 1, -1, 1] := by
  refine funext (bernsteinCoeff_unique ?_); rw [Fin.sum_univ_five]
  have hc2 : (4 : ℕ).choose 2 = 6 := rfl; simp [hc2, bernsteinPolynomial]; ring
/-- No scalars $c_i$ with $c_0 = c_4 = 0$ satisfy the rotated SOC condition for $(2 X - 1)^4$. -/
theorem not_exists_rotatedSOC_two_mul_X_sub_one_pow_four : ¬∃ c : ℤ → ℝ, c 0 = 0 ∧ c 4 = 0 ∧
    ∀ i : ℕ, 1 ≤ i → i + 1 ≤ 4 → (bernsteinCoeff 4 ((2 * X - 1 : ℝ[X]) ^ 4) ((i : ℤ) - 1) -
      c ((i : ℤ) - 1), bernsteinCoeff 4 ((2 * X - 1 : ℝ[X]) ^ 4) ((i : ℤ) + 1) - c ((i : ℤ) + 1),
        c i * Real.sqrt (bernsteinM 4 i / (bernsteinW 4 ((i : ℤ) - 1) *
          bernsteinW 4 ((i : ℤ) + 1)))) ∈ rotatedSOC := by
  rintro ⟨c, hc0, hc4, hsoc⟩; have hc := congrFun bernsteinCoeff_two_mul_X_sub_one_pow_four
  have hp0 := hc 0; have hp1 := hc 1; have hp2 := hc 2; have hp3 := hc 3; have hp4 := hc 4
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 from rfl,
    show (4 : Fin 5).1 = 4 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hp2 hp3 hp4
  have hi1 := mem_rotatedSOC_iff.mp (hsoc 1 le_rfl (by omega))
  have hi2 := mem_rotatedSOC_iff.mp (hsoc 2 (by omega) (by omega))
  have hi3 := mem_rotatedSOC_iff.mp (hsoc 3 (by omega) (by omega))
  norm_num [hp0, hp1, hp2, hp3, hp4, hc0, hc4, bernsteinM_def, bernsteinW_def] at hi1 hi2 hi3
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hi1 hi2 hi3
  rcases hi1 with ⟨_, hsq1⟩; rcases hi2 with ⟨hc1_le, hc3_le, hsq2⟩; rcases hi3 with ⟨_, hsq3⟩
  nlinarith [show (4 / 3 : ℝ) * (-1 - c 1) < -c 2 by nlinarith [sq_nonneg (2 * c 1 + 1)],
    show (4 / 3 : ℝ) * (-1 - c 3) < -c 2 by nlinarith [sq_nonneg (2 * c 3 + 1)]]
/-! ### 2. Scalar Geometric Bernstein Cone $\mathcal{GB}_d$ and General Inclusion Hierarchy -/
/-- Scalar geometric Bernstein choice $c_i$ at degree $d$ and index $i$, guarded at endpoints
$i = 0$ and $i \ge d$ where $m_i = +\infty$ and $1 / m_i = 0$. -/
def scalarGBChoice (d : ℕ) (p : ℝ[X]) (i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i + 1 ≤ d then
    -Real.sqrt ((2 * bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) / bernsteinM d i) *
      ((bernsteinCoeff d p ((i : ℤ) - 1))⁺ * (bernsteinCoeff d p ((i : ℤ) + 1))⁺))
  else 0
/-- Definitional unfolding of `scalarGBChoice`. -/
theorem scalarGBChoice_def (d : ℕ) (p : ℝ[X]) (i : ℕ) : scalarGBChoice d p i =
    if 1 ≤ i ∧ i + 1 ≤ d then
      -Real.sqrt ((2 * bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) / bernsteinM d i) *
        ((bernsteinCoeff d p ((i : ℤ) - 1))⁺ * (bernsteinCoeff d p ((i : ℤ) + 1))⁺))
    else 0 := by rfl
/-- Interior formula for `scalarGBChoice d p i` when $1 \le i$ and $i + 1 \le d$. -/
theorem scalarGBChoice_of_interior {d i : ℕ} (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) (p : ℝ[X]) :
    scalarGBChoice d p i =
      -Real.sqrt ((2 * bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) / bernsteinM d i) *
        ((bernsteinCoeff d p ((i : ℤ) - 1))⁺ * (bernsteinCoeff d p ((i : ℤ) + 1))⁺)) := by
  simp [scalarGBChoice_def, hi1, hid]
/-- Every scalar geometric Bernstein threshold `scalarGBChoice d p i` is nonpositive. -/
theorem scalarGBChoice_nonpos (d : ℕ) (p : ℝ[X]) (i : ℕ) : scalarGBChoice d p i ≤ 0 := by
  rw [scalarGBChoice_def]; split_ifs
  · exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  · exact le_rfl
/-- At boundary index $i = 0$, `scalarGBChoice d p 0 = 0` since $p_{-1} = 0$. -/
@[simp, grind =] theorem scalarGBChoice_zero (d : ℕ) (p : ℝ[X]) : scalarGBChoice d p 0 = 0 := by
  simp [scalarGBChoice_def]
/-- At boundary index $i = d$, `scalarGBChoice d p d = 0` since $p_{d + 1} = 0$. -/
@[simp] theorem scalarGBChoice_self (d : ℕ) (p : ℝ[X]) : scalarGBChoice d p d = 0 := by
  simp [scalarGBChoice_def]
private lemma neg_sqrt_cubic_gb (a b : ℝ) :
    -Real.sqrt (2 * 1 * 1 / (3 / 2) * (a * b)) = -2 * Real.sqrt (a * b / 3) := by
  rw [show 2 * (1 : ℝ) * 1 / (3 / 2) * (a * b) = 2 ^ 2 * (a * b / 3) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
/-- At $d = 3$ and $i = 1$ with $p_0 \ge 0$, `scalarGBChoice 3 p 1 = -2 √(p_0 (p_2)_+ / 3)`. -/
theorem scalarGBChoice_three_one {p : ℝ[X]} (hp0 : 0 ≤ bernsteinCoeff 3 p 0) :
    scalarGBChoice 3 p 1 =
      -2 * Real.sqrt (bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺ / 3) := by
  rw [scalarGBChoice_of_interior le_rfl (by omega)]
  have hw0 : bernsteinW 3 0 = 1 := by rw [bernsteinW_def, ite_eq_right_iff]; omega
  have hw2 : bernsteinW 3 2 = 1 := by rw [bernsteinW_def, ite_eq_right_iff]; omega
  simp only [Nat.cast_one, sub_self, hw0, show (1 : ℤ) + 1 = 2 by rfl, hw2,
    bernsteinM_three_one, posPart_eq_self.mpr hp0]
  exact neg_sqrt_cubic_gb _ _
/-- At $d = 3$ and $i = 1$ with $p_0 \ge 0$, `scalarGBChoice 3 p 1 = cubicC1 p / 3`. -/
theorem scalarGBChoice_three_one_eq_cubicC1_div_three {p : ℝ[X]}
    (hp0 : 0 ≤ bernsteinCoeff 3 p 0) :
    scalarGBChoice 3 p 1 = cubicC1 p / 3 := by
  rw [scalarGBChoice_three_one hp0, cubicC1_def,
    show 3 * bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺ =
      3 ^ 2 * (bernsteinCoeff 3 p 0 * (bernsteinCoeff 3 p 2)⁺ / 3) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring
/-- At $d = 3$ and $i = 2$ with $p_3 \ge 0$, `scalarGBChoice 3 p 2 = -2 √(p_3 (p_1)_+ / 3)`. -/
theorem scalarGBChoice_three_two {p : ℝ[X]} (hp3 : 0 ≤ bernsteinCoeff 3 p 3) :
    scalarGBChoice 3 p 2 =
      -2 * Real.sqrt (bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺ / 3) := by
  rw [scalarGBChoice_of_interior (by omega) le_rfl]
  have hw1 : bernsteinW 3 1 = 1 := by rw [bernsteinW_def, ite_eq_right_iff]; omega
  have hw3 : bernsteinW 3 3 = 1 := by rw [bernsteinW_def, ite_eq_right_iff]; omega
  rw [show ((2 : ℕ) : ℤ) - 1 = 1 by rfl, show ((2 : ℕ) : ℤ) + 1 = 3 by rfl, hw1, hw3,
    bernsteinM_three_two, posPart_eq_self.mpr hp3, mul_comm ((bernsteinCoeff 3 p 1)⁺)]
  exact neg_sqrt_cubic_gb _ _
/-- At $d = 3$ and $i = 2$ with $p_3 \ge 0$, `scalarGBChoice 3 p 2 = cubicC2 p / 3`. -/
theorem scalarGBChoice_three_two_eq_cubicC2_div_three {p : ℝ[X]}
    (hp3 : 0 ≤ bernsteinCoeff 3 p 3) :
    scalarGBChoice 3 p 2 = cubicC2 p / 3 := by
  rw [scalarGBChoice_three_two hp3, cubicC2_def,
    show 3 * bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺ =
      3 ^ 2 * (bernsteinCoeff 3 p 3 * (bernsteinCoeff 3 p 1)⁺ / 3) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring
/-- Scalar geometric Bernstein cone $\mathcal{GB}_d \subseteq \mathbb{R}_d[x]$. -/
def polyGB (d : ℕ) : Set ℝ[X] := {p | p ∈ Polynomial.degreeLE ℝ d ∧
    ∀ i : Fin (d + 1), scalarGBChoice d p i.1 ≤ bernsteinCoeff d p i.1}
/-- Definitional unfolding of `polyGB`. -/
theorem polyGB_def (d : ℕ) : polyGB d = {p | p ∈ Polynomial.degreeLE ℝ d ∧
    ∀ i : Fin (d + 1), scalarGBChoice d p i.1 ≤ bernsteinCoeff d p i.1} := by rfl
/-- Pointwise membership characterization of `polyGB d`. -/
@[simp, grind =] theorem mem_polyGB_iff {d : ℕ} {p : ℝ[X]} : p ∈ polyGB d ↔
    p ∈ Polynomial.degreeLE ℝ d ∧
      ∀ i : Fin (d + 1), scalarGBChoice d p i.1 ≤ bernsteinCoeff d p i.1 := by rw [polyGB_def]; rfl
/-- Endpoint-and-interior characterization of $\mathcal{GB}_d$ ($p_0, p_d \ge 0$ and the explicit
guarded geometric-mean inequalities for $1 \le i \le d - 1$). -/
theorem mem_polyGB_iff_endpoints_and_interior {d : ℕ} {p : ℝ[X]} :
    p ∈ polyGB d ↔ p ∈ Polynomial.degreeLE ℝ d ∧
      0 ≤ bernsteinCoeff d p 0 ∧ 0 ≤ bernsteinCoeff d p d ∧
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d →
        -Real.sqrt ((2 * bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) /
          bernsteinM d i) *
          ((bernsteinCoeff d p ((i : ℤ) - 1))⁺ * (bernsteinCoeff d p ((i : ℤ) + 1))⁺)) ≤
          bernsteinCoeff d p i := by
  rw [mem_polyGB_iff]
  refine ⟨fun ⟨hdeg, hgb⟩ ↦ ⟨hdeg, ?_, ?_, fun i hi1 hid ↦ ?_⟩,
    fun ⟨hdeg, hp0, hpd, hint⟩ ↦ ⟨hdeg, fun ⟨i, hi⟩ ↦ ?_⟩⟩
  · simpa using hgb ⟨0, Nat.succ_pos d⟩
  · simpa using hgb ⟨d, Nat.lt_succ_self d⟩
  · have h := hgb ⟨i, by omega⟩; dsimp only at h
    rwa [scalarGBChoice_of_interior hi1 hid] at h
  · dsimp only
    rcases (by omega : i = 0 ∨ i = d ∨ (1 ≤ i ∧ i + 1 ≤ d)) with rfl | rfl | ⟨hi1, hid⟩
    · simpa using hp0
    · simpa using hpd
    · rw [scalarGBChoice_of_interior hi1 hid]; exact hint i hi1 hid
/-- Cubic specialization $\mathcal{GB}_3 = \mathcal{GB}$. -/
theorem polyGB_three_eq_cubicGB : polyGB 3 = cubicGB := by
  ext p
  rw [mem_polyGB_iff_endpoints_and_interior, mem_cubicGB_iff]
  have hw (k : ℤ) : bernsteinW 3 k = 1 := by rw [bernsteinW_def, ite_eq_right_iff]; omega
  refine ⟨fun ⟨hdeg, hp0, hp3, hint⟩ ↦ ⟨hdeg, hp0, hp3, ?_, ?_⟩,
    fun ⟨hdeg, hp0, hp3, hp2, hp1⟩ ↦ ⟨hdeg, hp0, hp3, fun i hi1 hid ↦ ?_⟩⟩
  · have h2 := hint 2 (by omega) le_rfl
    have hp3' : 0 ≤ bernsteinCoeff 3 p 3 := hp3
    rw [show ((2 : ℕ) : ℤ) - 1 = 1 by rfl, show ((2 : ℕ) : ℤ) + 1 = 3 by rfl,
      show ((2 : ℕ) : ℤ) = 2 by rfl, hw, hw, bernsteinM_three_two, posPart_eq_self.mpr hp3',
      mul_comm ((bernsteinCoeff 3 p 1)⁺)] at h2
    rwa [neg_sqrt_cubic_gb] at h2
  · have h1 := hint 1 le_rfl (by omega)
    simp only [Nat.cast_one, sub_self, show (1 : ℤ) + 1 = 2 by rfl,
      hw, bernsteinM_three_one, posPart_eq_self.mpr hp0] at h1
    rwa [neg_sqrt_cubic_gb] at h1
  · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · simp only [Nat.cast_one, sub_self, show (1 : ℤ) + 1 = 2 by rfl,
        hw, bernsteinM_three_one, posPart_eq_self.mpr hp0]
      rwa [neg_sqrt_cubic_gb]
    · have hp3' : 0 ≤ bernsteinCoeff 3 p 3 := hp3
      rw [show ((2 : ℕ) : ℤ) - 1 = 1 by rfl, show ((2 : ℕ) : ℤ) + 1 = 3 by rfl,
        show ((2 : ℕ) : ℤ) = 2 by rfl, hw, hw, bernsteinM_three_two, posPart_eq_self.mpr hp3',
        mul_comm ((bernsteinCoeff 3 p 1)⁺)]
      rwa [neg_sqrt_cubic_gb]
/-- Every polynomial with nonnegative Bernstein coefficients belongs to $\mathcal{GB}_d$. -/
theorem polyNB_subset_polyGB (d : ℕ) : polyNB d ⊆ polyGB d := fun p hp ↦
  mem_polyGB_iff.mpr ⟨(mem_polyNB_iff.mp hp).1, fun i ↦
    (scalarGBChoice_nonpos d p i.1).trans ((mem_polyNB_iff.mp hp).2 i)⟩
private lemma posPart_le_sub_of_nonpos {x y : ℝ} (hsub : 0 ≤ x - y) (hy : y ≤ 0) :
    x⁺ ≤ x - y := by rw [posPart_def]; exact max_le (by linarith) hsub
/-- Every polynomial in $\mathcal{GB}_d$ is nonnegative on $[0, 1]$ for all $d \in \mathbb{N}$. -/
theorem polyGB_subset_polyP (d : ℕ) : polyGB d ⊆ polyP d := by
  intro p hp; rcases mem_polyGB_iff.mp hp with ⟨hp_deg, hgb⟩; rcases lt_or_ge d 3 with hd3 | hd3
  · rcases le_or_gt d 1 with hd1 | hd1
    · rw [polyP_def]; refine mem_nonnegPolyOnUnitInterval_of_bernsteinCoeff_nonneg hp_deg fun i ↦ ?_
      rcases (by omega : i.1 = 0 ∨ i.1 = d) with hi | hi <;> simpa [hi] using hgb i
    · obtain rfl : d = 2 := by omega
      refine mem_polyP_iff.mpr ⟨hp_deg, fun x hx ↦ ?_⟩
      have hp0 : 0 ≤ bernsteinCoeff 2 p 0 := by simpa using hgb 0
      have hp2 : 0 ≤ bernsteinCoeff 2 p 2 := by simpa using hgb 2
      have h1 := hgb 1; rw [Fin.val_one, scalarGBChoice_of_interior le_rfl le_rfl] at h1
      norm_num [bernsteinW_def, bernsteinM_def, posPart_eq_self.mpr hp0,
        posPart_eq_self.mpr hp2] at h1
      rw [Real.sqrt_mul hp0] at h1; rw [eval_eq_sum_bernsteinCoeff hp_deg x, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, bernsteinPolynomial, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.choose_self, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]; norm_num
      nlinarith [sq_nonneg (Real.sqrt (bernsteinCoeff 2 p 0) * (1 - x) -
        Real.sqrt (bernsteinCoeff 2 p 2) * x), Real.sq_sqrt hp0, Real.sq_sqrt hp2,
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
  · let c : ℤ → ℝ := fun j ↦ if 0 ≤ j ∧ j ≤ d then scalarGBChoice d p j.toNat else 0
    have hc : ∀ j : ℕ, j ≤ d → c j = scalarGBChoice d p j ∧ 0 ≤ bernsteinCoeff d p j - c j :=
      fun j hj ↦ ⟨by simp [c, hj], by have := hgb ⟨j, by omega⟩; simp [c, hj]; linarith⟩
    refine mem_polyP_of_exists_rotatedSOC hd3 hp_deg (by simpa using (hc 0 (by omega)).1)
      (by rw [(hc d le_rfl).1, scalarGBChoice_self]) fun i hi1 hid ↦ ?_
    rcases show ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) ∧ ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by omega with
      ⟨heL, heR⟩
    rcases hc (i - 1) (by omega) with ⟨hcL, hL⟩; rcases hc (i + 1) hid with ⟨hcR, hR⟩
    rw [heL, heR, mem_rotatedSOC_iff]; refine ⟨hL, hR, ?_⟩
    have hm := bernsteinM_pos hi1 hid
    have hwL := bernsteinW_pos d (i - 1 : ℕ); have hwR := bernsteinW_pos d (i + 1 : ℕ)
    have hpL := posPart_le_sub_of_nonpos hL (hcL ▸ scalarGBChoice_nonpos d p (i - 1))
    have hpR := posPart_le_sub_of_nonpos hR (hcR ▸ scalarGBChoice_nonpos d p (i + 1))
    rw [(hc i (by omega)).1, scalarGBChoice_of_interior hi1 hid, heL, heR, mul_pow, neg_sq,
      Real.sq_sqrt (mul_nonneg (div_nonneg (by positivity) hm.le)
        (mul_nonneg (posPart_nonneg _) (posPart_nonneg _))),
      Real.sq_sqrt (div_nonneg hm.le (mul_pos hwL hwR).le),
      show 2 * bernsteinW d (i - 1 : ℕ) * bernsteinW d (i + 1 : ℕ) / bernsteinM d i *
          ((bernsteinCoeff d p (i - 1 : ℕ))⁺ * (bernsteinCoeff d p (i + 1 : ℕ))⁺) *
          (bernsteinM d i / (bernsteinW d (i - 1 : ℕ) * bernsteinW d (i + 1 : ℕ))) =
        2 * ((bernsteinCoeff d p (i - 1 : ℕ))⁺ * (bernsteinCoeff d p (i + 1 : ℕ))⁺)
        by field_simp [hm.ne', hwL.ne', hwR.ne']]
    linarith [mul_le_mul hpL hpR (posPart_nonneg _) hL]
/-- For every degree $d \ge 2$, the inclusion $\mathcal{NB}_d \subset \mathcal{GB}_d$ is strict. -/
theorem polyNB_ssubset_polyGB {d : ℕ} (hd : 2 ≤ d) : polyNB d ⊂ polyGB d := by
  rw [Set.ssubset_iff_subset_ne]; refine ⟨polyNB_subset_polyGB d, fun heq ↦ ?_⟩
  let v : Fin (d + 1) → ℝ := fun i ↦ if i.1 = 1 then -(1 / 2) else if i.1 ≤ 2 then 1 else 0
  let p : ℝ[X] := ∑ i : Fin (d + 1), v i • bernsteinPolynomial ℝ d i.1
  have hp_gb : p ∈ polyGB d := mem_polyGB_iff.mpr ⟨Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (bernsteinPolynomial_mem_degreeLE d i.1), fun i ↦ by
    rw [bernsteinCoeff_sum_bernsteinPolynomial]; by_cases hi1 : i.1 = 1
    · have hw0 : bernsteinW d 0 = 1 := by rw [bernsteinW_def, ite_eq_right_iff]; omega
      have hw2 : (1 / 2 : ℝ) ≤ bernsteinW d 2 := by rw [bernsteinW_def]; split_ifs <;> norm_num
      have hm_pos : 0 < bernsteinM d 1 := bernsteinM_pos le_rfl (by omega)
      have hm_le : bernsteinM d 1 ≤ 2 := by
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        rw [bernsteinM_def, Nat.cast_one, ← sub_nonneg,
          show 2 - 1 / 2 * ((1 + 1) * ((d : ℝ) - 1 + 1) / (1 * ((d : ℝ) - 1))) =
            ((d : ℝ) - 2) / ((d : ℝ) - 1) by field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]; ring]
        exact div_nonneg (by linarith) (by linarith)
      simp only [v, hi1, ↓reduceIte]; rw [scalarGBChoice_of_interior le_rfl (by omega)]
      norm_num [show bernsteinCoeff d p 0 = 1 by
          simpa [p, v] using bernsteinCoeff_sum_bernsteinPolynomial d v ⟨0, by omega⟩,
        show bernsteinCoeff d p 2 = 1 by
          simpa [p, v] using bernsteinCoeff_sum_bernsteinPolynomial d v ⟨2, by omega⟩, hw0]
      have hsq := Real.sqrt_le_sqrt (x := (1 / 2 : ℝ) ^ 2)
        (y := 2 * bernsteinW d 2 / bernsteinM d 1) (by rw [le_div_iff₀ hm_pos]; linarith)
      rw [Real.sqrt_sq (by norm_num)] at hsq; linarith
    · refine (scalarGBChoice_nonpos d p i.1).trans ?_; dsimp [v]; split_ifs <;> norm_num⟩
  have hnb := (mem_polyNB_iff.mp (heq ▸ hp_gb)).2 ⟨1, by omega⟩
  rw [bernsteinCoeff_sum_bernsteinPolynomial] at hnb; norm_num [v] at hnb
/-- For every degree $d \ge 3$, the inclusion $\mathcal{GB}_d \subset \mathcal{P}_d$ is strict. -/
theorem polyGB_ssubset_polyP {d : ℕ} (hd : 3 ≤ d) : polyGB d ⊂ polyP d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  rw [Set.ssubset_iff_subset_ne]; refine ⟨polyGB_subset_polyP (m + 3), fun heq ↦ ?_⟩
  let v : Fin (m + 3 + 1) → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then
      -((m + 3).choose 1 : ℝ)⁻¹ else if i.1 = 2 then -((m + 3).choose 2 : ℝ)⁻¹ else
      if i.1 = 3 then ((m + 3).choose 3 : ℝ)⁻¹ else 0
  let p : ℝ[X] := (1 - X) ^ m * (1 - 2 * X) ^ 2
  have hexp : p = ∑ i : Fin (m + 3 + 1), v i • bernsteinPolynomial ℝ (m + 3) i.1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      show ∑ i : Fin m, v i.succ.succ.succ.succ •
        bernsteinPolynomial ℝ (m + 3) i.succ.succ.succ.succ.1 = 0 from
        Finset.sum_eq_zero fun i _ ↦ by simp [v, Fin.val_succ, add_assoc], add_zero]
    apply Polynomial.funext; intro x
    have hc (k : ℕ) (hk : k ≤ 3) : ((m + 3).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul, Fin.val_zero, Fin.val_succ,
      zero_add, v, ↓reduceIte, show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl,
      show ¬(1 = 0) by omega, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega,
      show ¬(3 = 0) by omega, show ¬(3 = 1) by omega, show ¬(3 = 2) by omega,
      bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, p, Polynomial.eval_ofNat]
    rw [show (1 - x) ^ (m + 3 - 0) = (1 - x) ^ m * (1 - x) ^ 3 by simp [← pow_add],
      show (1 - x) ^ (m + 3 - 1) = (1 - x) ^ m * (1 - x) ^ 2 by
        rw [show m + 3 - 1 = m + 2 by omega, ← pow_add],
      show (1 - x) ^ (m + 3 - 2) = (1 - x) ^ m * (1 - x) ^ 1 by
        rw [show m + 3 - 2 = m + 1 by omega, ← pow_add]]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.add_sub_cancel_right]
    have hc1 := hc 1 (by omega); have hc2 := hc 2 (by omega); have hc3 := hc 3 le_rfl
    field_simp; ring
  have hp_P : p ∈ polyP (m + 3) := mem_polyP_iff.mpr ⟨hexp ▸ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (bernsteinPolynomial_mem_degreeLE (m + 3) i.1), fun x hx ↦ by
    simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (sq_nonneg _)⟩
  have h2 := (mem_polyGB_iff.mp (heq.symm ▸ hp_P)).2 ⟨2, by omega⟩
  have hp1 : bernsteinCoeff (m + 3) p ((2 : ℤ) - 1) ≤ 0 := by
    rw [show ((2 : ℤ) - 1) = ((⟨1, by omega⟩ : Fin (m + 3 + 1)).1 : ℤ) by norm_num,
      bernsteinCoeff_unique hexp]; exact neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [bernsteinCoeff_unique hexp ⟨2, by omega⟩, Fin.val_mk,
    scalarGBChoice_of_interior (by omega) (by omega), Nat.cast_ofNat,
    posPart_eq_zero.mpr hp1, zero_mul, mul_zero, Real.sqrt_zero, neg_zero] at h2
  have hpos : (0 : ℝ) < ((m + 3).choose 2 : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  dsimp only [v] at h2; simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte] at h2
  linarith

/-! ### 3. Odd-Degree Tridiagonal Markov–Lukács Gram Matrices -/

/-- Diagonal binomial scaling $a_j = \binom{2 d + 1}{j} / \binom{d}{\lfloor j / 2 \rfloor}^2$. -/
def tridiagA (d j : ℕ) : ℝ := ((2 * d + 1).choose j : ℝ) / ((d.choose (j / 2) : ℝ) ^ 2)
/-- Definitional unfolding of `tridiagA`. -/
theorem tridiagA_def (d j : ℕ) :
    tridiagA d j = ((2 * d + 1).choose j : ℝ) / ((d.choose (j / 2) : ℝ) ^ 2) := by rfl
/-- Off-diagonal binomial scaling $f_j$ for the degree-$(2 d + 1)$ tridiagonal Gram matrices. -/
def tridiagF (d j : ℕ) : ℝ := ((2 * d + 1).choose j : ℝ) /
    (2 * (d.choose ((j - 1) / 2) : ℝ) * (d.choose ((j - 1) / 2 + 1) : ℝ))
/-- Definitional unfolding of `tridiagF`. -/
theorem tridiagF_def (d j : ℕ) : tridiagF d j = ((2 * d + 1).choose j : ℝ) /
    (2 * (d.choose ((j - 1) / 2) : ℝ) * (d.choose ((j - 1) / 2 + 1) : ℝ)) := by rfl
/-- First tridiagonal Gram matrix $M_1$ at odd degree $2 d + 1$ ($c_0 = 0$ on $(0, 0)$). -/
def tridiagGramM1 (d : ℕ) (p : ℝ[X]) (c : ℤ → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun k l ↦ if k.1 = l.1 then
      tridiagA d (2 * k.1) * (bernsteinCoeff (2 * d + 1) p (2 * k.1 : ℕ) - c (2 * k.1 : ℕ))
    else if k.1 + 1 = l.1 then tridiagF d (2 * k.1 + 1) * c (2 * k.1 + 1 : ℕ)
    else if l.1 + 1 = k.1 then tridiagF d (2 * l.1 + 1) * c (2 * l.1 + 1 : ℕ) else 0
/-- Definitional unfolding of `tridiagGramM1`. -/
theorem tridiagGramM1_def (d : ℕ) (p : ℝ[X]) (c : ℤ → ℝ) : tridiagGramM1 d p c =
    Matrix.of fun k l ↦ if k.1 = l.1 then
      tridiagA d (2 * k.1) * (bernsteinCoeff (2 * d + 1) p (2 * k.1 : ℕ) - c (2 * k.1 : ℕ))
    else if k.1 + 1 = l.1 then tridiagF d (2 * k.1 + 1) * c (2 * k.1 + 1 : ℕ)
    else if l.1 + 1 = k.1 then tridiagF d (2 * l.1 + 1) * c (2 * l.1 + 1 : ℕ) else 0 := by rfl
/-- Second tridiagonal Gram matrix $M_2$ at degree $2 d + 1$ ($c_{2 d + 1} = 0$ on $(d, d)$). -/
def tridiagGramM2 (d : ℕ) (p : ℝ[X]) (c : ℤ → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun k l ↦ if k.1 = l.1 then tridiagA d (2 * k.1 + 1) *
        (bernsteinCoeff (2 * d + 1) p (2 * k.1 + 1 : ℕ) - c (2 * k.1 + 1 : ℕ))
    else if k.1 + 1 = l.1 then tridiagF d (2 * k.1 + 2) * c (2 * k.1 + 2 : ℕ)
    else if l.1 + 1 = k.1 then tridiagF d (2 * l.1 + 2) * c (2 * l.1 + 2 : ℕ) else 0
/-- Definitional unfolding of `tridiagGramM2`. -/
theorem tridiagGramM2_def (d : ℕ) (p : ℝ[X]) (c : ℤ → ℝ) : tridiagGramM2 d p c =
    Matrix.of fun k l ↦ if k.1 = l.1 then tridiagA d (2 * k.1 + 1) *
        (bernsteinCoeff (2 * d + 1) p (2 * k.1 + 1 : ℕ) - c (2 * k.1 + 1 : ℕ))
    else if k.1 + 1 = l.1 then tridiagF d (2 * k.1 + 2) * c (2 * k.1 + 2 : ℕ)
    else if l.1 + 1 = k.1 then tridiagF d (2 * l.1 + 2) * c (2 * l.1 + 2 : ℕ) else 0 := by rfl

private def tridiagEntry (D E : ℕ → ℝ) (k l : ℕ) : ℝ :=
  if k = l then D k else if k + 1 = l then E k else if l + 1 = k then E l else 0
private lemma tridiagEntry_symm (D E : ℕ → ℝ) (k l : ℕ) :
    tridiagEntry D E k l = tridiagEntry D E l k := by
  dsimp [tridiagEntry]; split_ifs <;> first | subst_vars; rfl | omega
private lemma isHermitian_tridiag (d : ℕ) (D E : ℕ → ℝ) :
    (Matrix.of fun k l : Fin (d + 1) ↦ tridiagEntry D E k.1 l.1).IsHermitian := by
  ext k l; simp [Matrix.conjTranspose_apply, tridiagEntry_symm]
private lemma dotProduct_tridiag (d : ℕ) (D E : ℕ → ℝ) (u : Fin (d + 1) → ℝ) :
    u ⬝ᵥ ((Matrix.of fun k l : Fin (d + 1) ↦ tridiagEntry D E k.1 l.1) *ᵥ u) =
      (∑ k : Fin (d + 1), D k.1 * u k ^ 2) + ∑ k : Fin d, 2 * E k.1 * u k.castSucc * u k.succ := by
  induction d with
  | zero => simp [dotProduct, Matrix.mulVec, tridiagEntry]; ring
  | succ d ih =>
    have hprev := ih (fun k ↦ u k.castSucc)
    have hb (k : Fin (d + 1)) :
        tridiagEntry D E k.1 (d + 1) = if k = Fin.last d then E d else 0 := by
      rcases eq_or_ne k (Fin.last d) with rfl | hk
      · simp [tridiagEntry, Fin.val_last]
      · have := Fin.val_lt_last hk; simp [hk, tridiagEntry, show k.1 ≠ d + 1 by omega,
          show k.1 ≠ d by omega, show d + 1 + 1 ≠ k.1 by omega]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply] at hprev ⊢
    simp_rw [Fin.sum_univ_castSucc (n := d + 1), Fin.val_castSucc, Fin.val_last,
      tridiagEntry_symm D E (d + 1), hb,
      show tridiagEntry D E (d + 1) (d + 1) = D (d + 1) by simp [tridiagEntry], mul_add,
      Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hprev]; conv_rhs =>
      rw [Fin.sum_univ_castSucc (f := fun k : Fin (d + 1) ↦ 2 * E k.1 * u k.castSucc * u k.succ)]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.castSucc_succ, Fin.succ_last]; ring
private lemma eval_bernstein_pair {d r k l : ℕ} (hr : r ≤ 1) (hk : k ≤ d) (hl : l ≤ d) (x : ℝ) :
    (((2 * d + 1).choose (r + k + l) : ℝ) / ((d.choose k : ℝ) * (d.choose l : ℝ))) *
      (x ^ r * (1 - x) ^ (1 - r)) * (bernsteinPolynomial ℝ d k).eval x *
      (bernsteinPolynomial ℝ d l).eval x =
      (bernsteinPolynomial ℝ (2 * d + 1) (r + k + l)).eval x := by
  have hck : (d.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hcl : (d.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hl).ne'
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  rw [show x ^ (r + k + l) = x ^ r * x ^ k * x ^ l by rw [← pow_add, ← pow_add],
    show (1 - x) ^ (2 * d + 1 - (r + k + l)) = (1 - x) ^ (1 - r) * (1 - x) ^ (d - k) *
        (1 - x) ^ (d - l) by
      rw [← pow_add, ← pow_add, show 1 - r + (d - k) + (d - l) = 2 * d + 1 - (r + k + l) by omega]]
  field_simp [hck, hcl]
private lemma sum_tridiag_interlace (d : ℕ) (P C B : ℕ → ℝ) :
    ((∑ k ∈ Finset.range (d + 1), (P (2 * k) - C (2 * k)) * B (2 * k)) +
      ∑ k ∈ Finset.range d, C (2 * k + 1) * B (2 * k + 1)) +
    ((∑ k ∈ Finset.range (d + 1), (P (2 * k + 1) - C (2 * k + 1)) * B (2 * k + 1)) +
      ∑ k ∈ Finset.range d, C (2 * k + 2) * B (2 * k + 2)) =
    (∑ j ∈ Finset.range (2 * d + 2), P j * B j) - C 0 * B 0 - C (2 * d + 1) * B (2 * d + 1) := by
  induction d with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ d ih =>
    rw [show 2 * (d + 1) + 2 = 2 * d + 2 + 1 + 1 by omega, Finset.sum_range_succ _ d,
      Finset.sum_range_succ _ d, Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ _ (d + 1),
      Finset.sum_range_succ _ (2 * d + 2 + 1), Finset.sum_range_succ _ (2 * d + 2)]
    simp only [Nat.mul_succ]; linear_combination ih

/-- Tridiagonal Markov–Lukács identity for odd-degree polynomials on $\mathbb{R}$. -/
theorem eval_eq_tridiagGram_markov_lukacs {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ (2 * d + 1 : ℕ)) {c : ℤ → ℝ}
    (hc0 : c 0 = 0) (hcd : c (2 * d + 1 : ℕ) = 0) (x : ℝ) :
    let b : Fin (d + 1) → ℝ := fun k ↦ (bernsteinPolynomial ℝ d k.1).eval x
    p.eval x = (1 - x) * (b ⬝ᵥ (tridiagGramM1 d p c *ᵥ b)) +
      x * (b ⬝ᵥ (tridiagGramM2 d p c *ᵥ b)) := by
  intro b; let B' : ℕ → ℝ := fun j ↦ (bernsteinPolynomial ℝ (2 * d + 1) j).eval x
  let p' : ℕ → ℝ := fun j ↦ bernsteinCoeff (2 * d + 1) p j; let q' : ℕ → ℝ := fun j ↦ p' j - c j
  rw [show tridiagGramM1 d p c = Matrix.of fun k l ↦
      tridiagEntry (fun n ↦ tridiagA d (2 * n) * q' (2 * n))
        (fun n ↦ tridiagF d (2 * n + 1) * c (2 * n + 1 : ℕ)) k.1 l.1 by rw [tridiagGramM1_def]; rfl,
    show tridiagGramM2 d p c = Matrix.of fun k l ↦
      tridiagEntry (fun n ↦ tridiagA d (2 * n + 1) * q' (2 * n + 1))
        (fun n ↦ tridiagF d (2 * n + 2) * c (2 * n + 2 : ℕ)) k.1 l.1 by rw [tridiagGramM2_def]; rfl,
    dotProduct_tridiag, dotProduct_tridiag, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  have hA (r : ℕ) (hr : r ≤ 1) (k : Fin (d + 1)) : x ^ r * (1 - x) ^ (1 - r) *
      (tridiagA d (2 * k.1 + r) * q' (2 * k.1 + r) * b k ^ 2) =
      q' (2 * k.1 + r) * B' (2 * k.1 + r) := by
    have hk := Nat.lt_succ_iff.mp k.2; have hb := eval_bernstein_pair hr hk hk x
    rw [show r + k.1 + k.1 = 2 * k.1 + r by omega] at hb
    dsimp only [b, B']; rw [← hb, tridiagA_def, show (2 * k.1 + r) / 2 = k.1 by omega, sq]; ring
  have hF (r : ℕ) (hr : r ≤ 1) (k : Fin d) : x ^ r * (1 - x) ^ (1 - r) *
      (2 * (tridiagF d (2 * k.1 + 1 + r) * c (2 * k.1 + 1 + r : ℕ)) * b k.castSucc * b k.succ) =
      c (2 * k.1 + 1 + r : ℕ) * B' (2 * k.1 + 1 + r) := by
    have hb := eval_bernstein_pair hr k.2.le k.2 x
    rw [show r + k.1 + (k.1 + 1) = 2 * k.1 + 1 + r by omega] at hb; dsimp only [b, B']
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [← hb, tridiagF_def, show (2 * k.1 + 1 + r - 1) / 2 = k.1 by omega]; ring
  have h10 := hA 0 (Nat.zero_le 1); have h11 := hA 1 le_rfl
  have h20 := hF 0 (Nat.zero_le 1); have h21 := hF 1 le_rfl
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_one, add_zero, Nat.sub_self, mul_one,
    Nat.add_assoc, show 1 + 1 = 2 from rfl] at h10 h11 h20 h21
  simp_rw [h10, h20, h11, h21]; dsimp only [q']
  simp_rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (p' (2 * j) - c (2 * j : ℕ)) * B' (2 * j)),
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ c (2 * j + 1 : ℕ) * B' (2 * j + 1)),
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (p' (2 * j + 1) - c (2 * j + 1 : ℕ)) * B' (2 * j + 1)),
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ c (2 * j + 2 : ℕ) * B' (2 * j + 2))]
  have htot := sum_tridiag_interlace d p' (fun j ↦ c j) B'
  simp only [Nat.cast_zero, hc0, hcd, zero_mul, sub_zero] at htot
  rw [eval_eq_sum_bernsteinCoeff hp x, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ p' j * B' j),
    show 2 * d + 1 + 1 = 2 * d + 2 by omega]; linarith
/-- Positive semidefiniteness of $M_1, M_2$ implies $p \in \mathcal{P}_{2 d + 1}$. -/
theorem mem_polyP_of_posSemidef_tridiagGram {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ (2 * d + 1 : ℕ)) {c : ℤ → ℝ} (hc0 : c 0 = 0)
    (hcd : c (2 * d + 1 : ℕ) = 0) (hM1 : (tridiagGramM1 d p c).PosSemidef)
    (hM2 : (tridiagGramM2 d p c).PosSemidef) : p ∈ polyP (2 * d + 1) := by
  refine mem_polyP_iff.mpr ⟨hp, fun x hx ↦ ?_⟩; rw [eval_eq_tridiagGram_markov_lukacs hp hc0 hcd x]
  let b : Fin (d + 1) → ℝ := fun k ↦ (bernsteinPolynomial ℝ d k.1).eval x
  have hb1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM1).2 b
  have hb2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM2).2 b
  rw [star_trivial] at hb1 hb2
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hb1) (mul_nonneg hx.1 hb2)

private lemma two_mul_tridiagF_sq {d i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ 2 * d) :
    2 * tridiagF d i ^ 2 = bernsteinM (2 * d + 1) i * tridiagA d (i - 1) * tridiagA d (i + 1) := by
  have hev (j : ℕ) (hj : j ≤ 2 * d + 1) : (bernsteinPolynomial ℝ (2 * d + 1) j).eval (1 / 2) =
      ((2 * d + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (2 * d + 1) := by
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    norm_num; rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  have hbm := two_mul_bernsteinM_mul_bernsteinPolynomial (d := 2 * d + 1) hi1 (by omega) (1 / 2)
  rw [hev (i - 1) (by omega), hev (i + 1) (by omega), hev i (by omega)] at hbm
  have hch_eq := mul_right_cancel₀ (by positivity : (((1 / 2 : ℝ) ^ (2 * d + 1)) ^ 2) ≠ 0)
    (show 2 * bernsteinM (2 * d + 1) i * ((2 * d + 1).choose (i - 1) : ℝ) *
        ((2 * d + 1).choose (i + 1) : ℝ) * (((1 / 2 : ℝ) ^ (2 * d + 1)) ^ 2) =
      ((2 * d + 1).choose i : ℝ) ^ 2 * (((1 / 2 : ℝ) ^ (2 * d + 1)) ^ 2) by linear_combination hbm)
  have hch (r : ℕ) (hr : r ≤ d) : (d.choose r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  rw [tridiagF_def, tridiagA_def, tridiagA_def, show (i + 1) / 2 = (i - 1) / 2 + 1 by omega]
  field_simp [hch ((i - 1) / 2) (by omega), hch ((i - 1) / 2 + 1) (by omega)]
  linear_combination -hch_eq
/-- When $d \ge 1$ and the rotated SOC constraints hold at degree $2 d + 1$, both $M_1$ and $M_2$
are positive semidefinite via $2 \times 2$ block interlacing. -/
theorem posSemidef_tridiagGram_of_rotatedSOC {d : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} {c : ℤ → ℝ}
    (hsoc : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ 2 * d + 1 →
      (bernsteinCoeff (2 * d + 1) p ((i : ℤ) - 1) - c ((i : ℤ) - 1),
        bernsteinCoeff (2 * d + 1) p ((i : ℤ) + 1) - c ((i : ℤ) + 1), c i * Real.sqrt
          (bernsteinM (2 * d + 1) i / (bernsteinW (2 * d + 1) ((i : ℤ) - 1) *
            bernsteinW (2 * d + 1) ((i : ℤ) + 1)))) ∈ rotatedSOC) :
    (tridiagGramM1 d p c).PosSemidef ∧ (tridiagGramM2 d p c).PosSemidef := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); let N := 2 * (m + 1) + 1
  let D (s n : ℕ) : ℝ := tridiagA (m + 1) (2 * n + s) *
    (bernsteinCoeff N p (2 * n + s : ℕ) - c (2 * n + s : ℕ))
  let E (s n : ℕ) : ℝ := tridiagF (m + 1) (2 * n + s + 1) * c (2 * n + s + 1 : ℕ)
  have hpar (s : ℕ) (hs : s ≤ 1) :
      (Matrix.of fun k l : Fin (m + 2) ↦ tridiagEntry (D s) (E s) k.1 l.1).PosSemidef := by
    let wL : ℕ → ℝ := fun k ↦ bernsteinW N (2 * k + s : ℕ)
    let wR : ℕ → ℝ := fun k ↦ bernsteinW N (2 * k + s + 2 : ℕ)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_tridiag (m + 1) (D s) (E s), fun u ↦ ?_⟩
    rw [star_trivial, dotProduct_tridiag (m + 1) (D s) (E s)]
    have hdiag : ∑ k : Fin (m + 2), D s k.1 * u k ^ 2 =
        (∑ k : Fin (m + 1), wL k.1 * D s k.1 * u k.castSucc ^ 2) +
          ∑ k : Fin (m + 1), wR k.1 * D s (k.1 + 1) * u k.succ ^ 2 := by
      have hw0 : wL 0 = 1 := by dsimp only [wL]; rw [bernsteinW_def, ite_eq_right_iff]; omega
      have hwm : wR m = 1 := by dsimp only [wR]; rw [bernsteinW_def, ite_eq_right_iff]; omega
      rw [Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_castSucc (n := m),
        Fin.sum_univ_succ (n := m), Fin.sum_univ_castSucc (n := m)]
      simp only [Fin.val_zero, hw0, one_mul, Fin.castSucc_zero, Fin.val_succ, Fin.val_castSucc,
        Fin.val_last, hwm, Fin.succ_last, Fin.castSucc_succ, Nat.succ_eq_add_one]
      have hsum : (∑ r : Fin m, wL (r.1 + 1) * D s (r.1 + 1) * u r.castSucc.succ ^ 2) +
          (∑ r : Fin m, wR r.1 * D s (r.1 + 1) * u r.castSucc.succ ^ 2) =
          ∑ r : Fin m, D s (r.1 + 1) * u r.castSucc.succ ^ 2 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hw : bernsteinW N (2 * r.1 + s + 2 : ℕ) = 1 / 2 := by
          rw [bernsteinW_def, ite_eq_left_iff]; omega
        dsimp only [wL, wR]; rw [show 2 * (r.1 + 1) + s = 2 * r.1 + s + 2 by omega, hw]; ring
      linarith
    have hblk : 0 ≤ ∑ k : Fin (m + 1), (wL k.1 * D s k.1 * u k.castSucc ^ 2 +
        2 * E s k.1 * u k.castSucc * u k.succ + wR k.1 * D s (k.1 + 1) * u k.succ ^ 2) :=
      Finset.sum_nonneg fun k _ ↦ by
        let i := 2 * k.1 + s + 1; have hs_i := hsoc i (by omega) (by omega)
        have hm : 0 < bernsteinM N i := bernsteinM_pos (by omega) (by omega)
        rw [show ((i : ℕ) : ℤ) - 1 = (2 * k.1 + s : ℕ) by omega,
          show ((i : ℕ) : ℤ) + 1 = (2 * k.1 + s + 2 : ℕ) by omega] at hs_i
        rcases mem_rotatedSOC_iff.mp (weighted_mem_rotatedSOC hm (bernsteinW_pos _ _)
          (bernsteinW_pos _ _) hs_i) with ⟨hw0, hw1, hsq⟩
        have hA (j : ℕ) : 0 ≤ tridiagA (m + 1) j := by rw [tridiagA_def]; positivity
        have hdet : E s k.1 ^ 2 ≤ (wL k.1 * D s k.1) * (wR k.1 * D s (k.1 + 1)) := by
          dsimp only [D, E, wL, wR]; rw [show 2 * (k.1 + 1) + s = 2 * k.1 + s + 2 by omega]
          have hf := two_mul_tridiagF_sq (d := m + 1) (i := i) (by omega) (by omega)
          rw [show i - 1 = 2 * k.1 + s by omega, show i + 1 = 2 * k.1 + s + 2 by omega] at hf
          rw [mul_pow, Real.sq_sqrt hm.le] at hsq
          linarith [mul_le_mul_of_nonneg_left hsq
              (mul_nonneg (hA (2 * k.1 + s)) (hA (2 * k.1 + s + 2))),
            show 2 * (tridiagF (m + 1) i * c i) ^ 2 = c i ^ 2 * bernsteinM N i *
              (tridiagA (m + 1) (2 * k.1 + s) * tridiagA (m + 1) (2 * k.1 + s + 2)) by
              linear_combination c i ^ 2 * hf]
        have hAnn : 0 ≤ wL k.1 * D s k.1 := by dsimp only [D, wL]; nlinarith [hA (2 * k.1 + s)]
        have hCnn : 0 ≤ wR k.1 * D s (k.1 + 1) := by
          dsimp only [D, wR]; rw [show 2 * (k.1 + 1) + s = 2 * k.1 + s + 2 by omega]
          nlinarith [hA (2 * k.1 + s + 2)]
        rcases eq_or_lt_of_le hAnn with hAeq | hApos
        · rw [show E s k.1 = 0 by rw [← hAeq, zero_mul] at hdet; nlinarith [sq_nonneg (E s k.1)],
            ← hAeq]; nlinarith [mul_nonneg hCnn (sq_nonneg (u k.succ))]
        · nlinarith [sq_nonneg (wL k.1 * D s k.1 * u k.castSucc + E s k.1 * u k.succ),
            mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg (u k.succ))]
    simp_rw [Finset.sum_add_distrib] at hblk; linarith
  rw [tridiagGramM1_def, tridiagGramM2_def]
  exact ⟨by simpa [tridiagEntry, D, E, N] using hpar 0 (by omega),
    by simpa [tridiagEntry, D, E, N, Nat.add_assoc] using hpar 1 le_rfl⟩
/-! ### 4. Recursive Binary Subdivision Certification -/
/-- Recursive interval-subdivision certification of $p \in \mathbb{R}[X]$ within depth $k$. -/
def subdivCertifies (S : Set ℝ[X]) : ℕ → ℝ[X] → Prop
  | 0, p => p ∈ S
  | k + 1, p => p ∈ S ∨ (subdivCertifies S k (subdivLeft p) ∧ subdivCertifies S k (subdivRight p))
/-- At depth $0$, `subdivCertifies S 0 p` reduces to direct membership $p \in S$. -/
@[simp, grind =] theorem subdivCertifies_zero (S : Set ℝ[X]) (p : ℝ[X]) :
    subdivCertifies S 0 p ↔ p ∈ S := by rw [subdivCertifies]
/-- At depth $k + 1$, `subdivCertifies S (k + 1) p` holds iff $p \in S$ or both halves certify. -/
@[simp, grind =] theorem subdivCertifies_succ (S : Set ℝ[X]) (k : ℕ) (p : ℝ[X]) :
    subdivCertifies S (k + 1) p ↔
      p ∈ S ∨ (subdivCertifies S k (subdivLeft p) ∧ subdivCertifies S k (subdivRight p)) := by
  rw [subdivCertifies]
/-- Soundness of recursive subdivision: if $S \subseteq \mathcal{P}_d$, certified degree-$\le d$
polynomials lie in $\mathcal{P}_d$. -/
theorem subdivCertifies_sound {d : ℕ} {S : Set ℝ[X]} (hS : S ⊆ polyP d) :
    ∀ {k : ℕ} {p : ℝ[X]}, p ∈ Polynomial.degreeLE ℝ d → subdivCertifies S k p → p ∈ polyP d
  | 0, _, _, h => hS ((subdivCertifies_zero S _).mp h)
  | k + 1, p, hp, h => by
    rcases (subdivCertifies_succ S k p).mp h with hpS | ⟨hL, hR⟩
    · exact hS hpS
    · exact mem_polyP_iff.mpr ⟨hp, (nonnegOn_Icc_iff_subdiv p).mpr
        ⟨(mem_polyP_iff.mp (subdivCertifies_sound hS (subdivLeft_mem_degreeLE hp) hL)).2,
         (mem_polyP_iff.mp (subdivCertifies_sound hS (subdivRight_mem_degreeLE hp) hR)).2⟩⟩
/-- Monotonicity of subdivision certification with respect to the termination set. -/
theorem subdivCertifies_mono {S₁ S₂ : Set ℝ[X]} (hST : S₁ ⊆ S₂) :
    ∀ {k : ℕ} {p : ℝ[X]}, subdivCertifies S₁ k p → subdivCertifies S₂ k p
  | 0, _, h => (subdivCertifies_zero S₂ _).mpr (hST ((subdivCertifies_zero S₁ _).mp h))
  | k + 1, p, h => (subdivCertifies_succ S₂ k p).mpr <|
      ((subdivCertifies_succ S₁ k p).mp h).imp (fun hp ↦ hST hp)
        fun ⟨hL, hR⟩ ↦ ⟨subdivCertifies_mono hST hL, subdivCertifies_mono hST hR⟩
/-- Using $\mathcal{GB}_d$ instead of $\mathcal{NB}_d$ never requires more subdivision steps. -/
theorem subdivCertifies_polyNB_imp_polyGB {d k : ℕ} {p : ℝ[X]}
    (h : subdivCertifies (polyNB d) k p) : subdivCertifies (polyGB d) k p :=
  subdivCertifies_mono (polyNB_subset_polyGB d) h
private lemma eq_sum_cubic_bernstein {p : ℝ[X]} {v : Fin 4 → ℝ}
    (h : ∀ x : ℝ, p.eval x = v 0 * (1 - x) ^ 3 + v 1 * (3 * x * (1 - x) ^ 2) +
      v 2 * (3 * x ^ 2 * (1 - x)) + v 3 * x ^ 3) :
    p = ∑ i : Fin 4, v i • bernsteinPolynomial ℝ 3 i.1 := by
  rw [Fin.sum_univ_four]; have hv3 : (3 : Fin 4).1 = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, bernsteinPolynomial_three_zero,
    bernsteinPolynomial_three_one, bernsteinPolynomial_three_two, bernsteinPolynomial_three_three,
    Polynomial.smul_eq_C_mul]; apply Polynomial.funext; intro x; rw [h x]; simp
private lemma bernsteinCoeff_X_sub_half_sq :
    (fun i : Fin 4 ↦ bernsteinCoeff 3 ((X - Polynomial.C (1 / 2 : ℝ)) ^ 2) i.1) =
      ![1 / 4, -(1 / 12), -(1 / 12), 1 / 4] :=
  funext (bernsteinCoeff_unique (eq_sum_cubic_bernstein fun x ↦ by simp; ring))
/-- Written in the cubic Bernstein basis, $(X - 1/2)^2$ does not belong to $\mathcal{NB}_3$. -/
theorem X_sub_half_sq_not_mem_polyNB_three :
    ((X - Polynomial.C (1 / 2 : ℝ)) ^ 2) ∉ polyNB 3 := by
  rw [mem_polyNB_iff]; rintro ⟨_, hnb⟩; have h1 := hnb 1
  have hc1 := congrFun bernsteinCoeff_X_sub_half_sq 1
  norm_num at hc1; rw [Fin.val_one, Nat.cast_one] at h1; linarith
/-- Written in the cubic Bernstein basis, $(X - 1/2)^2$ does not belong to $\mathcal{GB}_3$. -/
theorem X_sub_half_sq_not_mem_polyGB_three :
    ((X - Polynomial.C (1 / 2 : ℝ)) ^ 2) ∉ polyGB 3 := by
  rw [mem_polyGB_iff]; rintro ⟨_, hgb⟩; have h2 := hgb 2
  have hc := congrFun bernsteinCoeff_X_sub_half_sq; have hc1 := hc 1; have hc2 := hc 2
  simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat] at hc1 hc2 h2
  norm_num at hc1 hc2
  rw [show scalarGBChoice 3 ((X - Polynomial.C (1 / 2 : ℝ)) ^ 2) 2 = 0 by
    rw [scalarGBChoice_of_interior (by omega) le_rfl]; norm_num [hc1, posPart_eq_zero]] at h2
  linarith
/-- One binary subdivision step at $x = 1/2$ certifies $(X - 1/2)^2$ in $\mathcal{NB}_3$. -/
theorem subdivCertifies_polyNB_three_X_sub_half_sq :
    subdivCertifies (polyNB 3) 1 ((X - Polynomial.C (1 / 2 : ℝ)) ^ 2) := by
  rw [subdivCertifies_succ]; right; rw [subdivCertifies_zero, subdivCertifies_zero]
  have hp_eq : (X - Polynomial.C (1 / 2 : ℝ)) ^ 2 = Polynomial.C (1 / 4 : ℝ) * (1 - 2 * X) ^ 2 :=
    Polynomial.funext fun x ↦ by simp; ring
  have hmem {q : ℝ[X]} {w : Fin 4 → ℝ}
      (hq : q = ∑ i : Fin 4, w i • bernsteinPolynomial ℝ 3 i.1) (hw : ∀ i, 0 ≤ w i) :
      q ∈ polyNB 3 := mem_polyNB_iff.mpr ⟨hq ▸ Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (bernsteinPolynomial_mem_degreeLE 3 i.1),
        fun i ↦ by rw [bernsteinCoeff_unique hq i]; exact hw i⟩
  refine ⟨hmem (w := ![1 / 4, 1 / 12, 0, 0]) ?_ (fun i ↦ by fin_cases i <;> norm_num),
    hmem (w := ![0, 0, 1 / 12, 1 / 4]) ?_ (fun i ↦ by fin_cases i <;> norm_num)⟩
  · rw [hp_eq, subdivLeft_def, Polynomial.mul_comp, Polynomial.C_comp, ← subdivLeft_def,
      subdivLeft_one_sub_two_X_sq]; exact eq_sum_cubic_bernstein fun x ↦ by simp; ring
  · rw [hp_eq, subdivRight_def, Polynomial.mul_comp, Polynomial.C_comp, ← subdivRight_def,
      subdivRight_one_sub_two_X_sq]; exact eq_sum_cubic_bernstein fun x ↦ by simp; ring
end Papers.arxiv_2309_10675
