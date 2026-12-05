module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Chakrabarti, Isaac Cinzori, Ishani
   Gaidhane, Jonathan Gregory, Mary Wright, "Bergman kernels of monomial polyhedra",
   arXiv:2308.05834, https://arxiv.org/abs/2308.05834, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127723. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05834.SpecialDomains

import Papers.arxiv_2308_05834.BinomialIrreducibility

/-!
# Park–Zhang Generalized Hartogs Triangles

Geometric realization, upper-bidiagonal defining matrix, determinant, unit row greatest common
divisors, denominator factorization, and recursive Park–Zhang numerator identities for the
generalized Hartogs triangles $\mathcal{G}_p$ in Section 5.6 of
Chakrabarti–Cinzori–Gaidhane–Gregory–Wright.

## Main declarations

* `genHartogsTriangle`, `genHartogsProd`, `genHartogsDual`, `genHartogsPairGcd`,
  `genHartogsMatrix`, `parkZhangLcm`, `parkZhangBound`, `parkZhangSeq`, `parkZhangWeight`.
* `prod_genHartogsDual_eq`, `genHartogsDual_div_gcd_left`, `genHartogsDual_div_gcd_right`.
* `monomialPolyhedron_genHartogsMatrix`, `det_genHartogsMatrix`, `rowGcd_genHartogsMatrix`,
  `isMonomialPolyhedronMatrix_genHartogsMatrix`,
  `aeval_monomialDenominatorPoly_genHartogsMatrix`, `parkZhang_coeff_eq`,
  `sum_parkZhangWeight_eq_aeval_monomialNumeratorPoly`.

## Source correspondence

* Proposition 5.24, Eqs. (5.25), (5.26), (5.27): generalized Hartogs triangles $\mathcal{G}_p$
  and Park–Zhang numerator/denominator identities.
-/

public section

open Complex Filter Function Metric Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_05834

private lemma pow_eq_mul_pow_pred {R : Type*} [Monoid R] (x : R) {n : ℕ} (hn : 0 < n) :
    x ^ n = x * x ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
private lemma vecPow_eq_pow_single {n : ℕ} (t : EuclideanSpace ℂ (Fin n)) {v : Fin n → ℕ}
    (j : Fin n) (h : ∀ m : Fin n, m ≠ j → v m = 0) : vecPow t v = t j ^ v j := by
  rw [vecPow_def, Finset.prod_eq_single j]
  · intro m _ hmj; rw [h m hmj, pow_zero]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim
private lemma adjugate_eq_of_mul_eq_det {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) (hmul : B * A = B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    Matrix.adjugate B = A := by
  have hadj : B.det • A = B.det • Matrix.adjugate B := by
    calc B.det • A = (B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) * A := by
            rw [Matrix.smul_mul, Matrix.one_mul]
      _ = Matrix.adjugate B * (B * A) := by rw [← Matrix.adjugate_mul, Matrix.mul_assoc]
      _ = B.det • Matrix.adjugate B := by rw [hmul, Matrix.mul_smul, Matrix.mul_one]
  ext r c; have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M r c) hadj
  simp only [Matrix.smul_apply, smul_eq_mul] at hentry; exact (mul_left_cancel₀ hdet hentry).symm

/-! ### 5. Park–Zhang generalized Hartogs triangles $\mathcal{G}_p$ -/
section ParkZhangHartogs
/-- The Park–Zhang *Generalized Hartogs Triangle* $\mathcal{G}_p$. -/
def genHartogsTriangle {n : ℕ} [NeZero n] (p : Fin n → ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | (∀ j : Fin n, (hj : j.1 + 1 < n) → ‖z j‖ ^ p j < ‖z ⟨j.1 + 1, hj⟩‖ ^ p ⟨j.1 + 1, hj⟩) ∧
    ‖z ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩‖ ^
      p ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < 1}
theorem genHartogsTriangle_def {n : ℕ} [NeZero n] (p : Fin n → ℕ) : genHartogsTriangle p =
    {z | (∀ j : Fin n, (hj : j.1 + 1 < n) → ‖z j‖ ^ p j < ‖z ⟨j.1 + 1, hj⟩‖ ^ p ⟨j.1 + 1, hj⟩) ∧
      ‖z ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩‖ ^
        p ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < 1} := by rfl
@[simp, grind =] theorem mem_genHartogsTriangle_iff {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    {z : EuclideanSpace ℂ (Fin n)} : z ∈ genHartogsTriangle p ↔
      (∀ j : Fin n, (hj : j.1 + 1 < n) → ‖z j‖ ^ p j < ‖z ⟨j.1 + 1, hj⟩‖ ^ p ⟨j.1 + 1, hj⟩) ∧
        ‖z ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩‖ ^
          p ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < 1 := by rfl
/-- Total exponent product $P = \prod_{j=1}^n p_j$. -/
def genHartogsProd {n : ℕ} (p : Fin n → ℕ) : ℕ := ∏ j : Fin n, p j
theorem genHartogsProd_def {n : ℕ} (p : Fin n → ℕ) : genHartogsProd p = ∏ j : Fin n, p j := by rfl
/-- Complementary exponent product $p_j' = P / p_j$. -/
def genHartogsDual {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : ℕ := genHartogsProd p / p j
theorem genHartogsDual_def {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    genHartogsDual p j = genHartogsProd p / p j := by rfl
/-- Consecutive greatest common divisor $d_j = \gcd(p_j, p_{j+1})$ with $d_{n-1} = p_{n-1}$. -/
def genHartogsPairGcd {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : ℕ :=
  if h : j.1 + 1 < n then Nat.gcd (p j) (p ⟨j.1 + 1, h⟩) else p j
theorem genHartogsPairGcd_def {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : genHartogsPairGcd p j =
    if h : j.1 + 1 < n then Nat.gcd (p j) (p ⟨j.1 + 1, h⟩) else p j := by rfl
/-- Upper-bidiagonal defining matrix $B \in \mathbb{Z}^{n \times n}$ of $\mathcal{G}_p$. -/
def genHartogsMatrix {n : ℕ} (p : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k ↦ if j = k then ((p j / genHartogsPairGcd p j : ℕ) : ℤ)
    else if k.1 = j.1 + 1 then -((p k / genHartogsPairGcd p j : ℕ) : ℤ) else 0
theorem genHartogsMatrix_def {n : ℕ} (p : Fin n → ℕ) : genHartogsMatrix p =
    Matrix.of fun j k ↦ if j = k then ((p j / genHartogsPairGcd p j : ℕ) : ℤ)
      else if k.1 = j.1 + 1 then -((p k / genHartogsPairGcd p j : ℕ) : ℤ) else 0 := by rfl
@[simp, grind =]
theorem genHartogsMatrix_apply {n : ℕ} (p : Fin n → ℕ) (j k : Fin n) : genHartogsMatrix p j k =
    if j = k then ((p j / genHartogsPairGcd p j : ℕ) : ℤ)
    else if k.1 = j.1 + 1 then -((p k / genHartogsPairGcd p j : ℕ) : ℤ) else 0 := by rfl
/-- Consecutive dual least common multiple $m_{j, j+1} = \mathrm{lcm}(p_j', p_{j+1}')$. -/
def parkZhangLcm {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : ℕ :=
  if h : j.1 + 1 < n then Nat.lcm (genHartogsDual p j) (genHartogsDual p ⟨j.1 + 1, h⟩)
  else genHartogsDual p j
theorem parkZhangLcm_def {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : parkZhangLcm p j =
    if h : j.1 + 1 < n then Nat.lcm (genHartogsDual p j) (genHartogsDual p ⟨j.1 + 1, h⟩)
    else genHartogsDual p j := by rfl
/-- Summation upper bound $N_j \in \mathbb{Z}$ for $\alpha_j$ in the Park–Zhang numerator sum. -/
def parkZhangBound {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : ℤ := if h : 0 < j.1 then
    ⌊(2 * (parkZhangLcm p ⟨j.1 - 1, (Nat.sub_lt h zero_lt_one).trans j.2⟩ : ℚ) +
        2 * (parkZhangLcm p j : ℚ) - (genHartogsDual p j : ℚ) - 2) / (genHartogsDual p j : ℚ)⌋
  else ⌊(2 * (parkZhangLcm p j : ℚ) - 1 - (genHartogsDual p j : ℚ)) / (genHartogsDual p j : ℚ)⌋
theorem parkZhangBound_def {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : parkZhangBound p j =
    if h : 0 < j.1 then
      ⌊(2 * (parkZhangLcm p ⟨j.1 - 1, (Nat.sub_lt h zero_lt_one).trans j.2⟩ : ℚ) +
          2 * (parkZhangLcm p j : ℚ) - (genHartogsDual p j : ℚ) - 2) / (genHartogsDual p j : ℚ)⌋
    else
      ⌊(2 * (parkZhangLcm p j : ℚ) - 1 - (genHartogsDual p j : ℚ)) / (genHartogsDual p j : ℚ)⌋ := by
  rfl
/-- Recursive integer sequence $P_j(\alpha)$ in the Park–Zhang formula. -/
def parkZhangSeq {n : ℕ} (p : Fin n → ℕ) (α : Fin n → ℕ) (j : Fin n) : ℤ := if h : 0 < j.1 then
    2 * (parkZhangLcm p j : ℤ) - (genHartogsDual p j : ℤ) - (genHartogsDual p j : ℤ) * (α j : ℤ) +
      parkZhangSeq p α ⟨j.1 - 1, (Nat.sub_lt h zero_lt_one).trans j.2⟩
  else 2 * (parkZhangLcm p j : ℤ) - (genHartogsDual p j : ℤ) + 1 -
    (genHartogsDual p j : ℤ) * (α j : ℤ)
termination_by j.1
theorem parkZhangSeq_def {n : ℕ} (p : Fin n → ℕ) (α : Fin n → ℕ) (j : Fin n) :
    parkZhangSeq p α j = if h : 0 < j.1 then
      2 * (parkZhangLcm p j : ℤ) - (genHartogsDual p j : ℤ) -
        (genHartogsDual p j : ℤ) * (α j : ℤ) +
        parkZhangSeq p α ⟨j.1 - 1, (Nat.sub_lt h zero_lt_one).trans j.2⟩
    else 2 * (parkZhangLcm p j : ℤ) - (genHartogsDual p j : ℤ) + 1 -
      (genHartogsDual p j : ℤ) * (α j : ℤ) := by rw [parkZhangSeq]
/-- Piecewise-linear tent weight $\nu(P_j)$ in the Park–Zhang Bergman kernel formula. -/
def parkZhangWeight {n : ℕ} (p : Fin n → ℕ) (j : Fin n) (val : ℤ) : ℤ :=
  if 2 ≤ val ∧ val ≤ (parkZhangLcm p j : ℤ) + 1 then val - 1
  else if (parkZhangLcm p j : ℤ) + 2 ≤ val ∧ val ≤ 2 * (parkZhangLcm p j : ℤ) then
    2 * (parkZhangLcm p j : ℤ) - val + 1 else 0
theorem parkZhangWeight_def {n : ℕ} (p : Fin n → ℕ) (j : Fin n) (val : ℤ) :
    parkZhangWeight p j val = if 2 ≤ val ∧ val ≤ (parkZhangLcm p j : ℤ) + 1 then val - 1
      else if (parkZhangLcm p j : ℤ) + 2 ≤ val ∧ val ≤ 2 * (parkZhangLcm p j : ℤ) then
        2 * (parkZhangLcm p j : ℤ) - val + 1 else 0 := by rfl
private lemma parkZhangWeight_eq_triangleWeight {n : ℕ} (p : Fin n → ℕ) (j : Fin n) (val : ℤ) :
    parkZhangWeight p j val = triangleWeight (parkZhangLcm p j : ℤ) (val - 2) := by
  rw [parkZhangWeight_def, triangleWeight_def]; split_ifs <;> omega
private lemma genHartogsPairGcd_dvd_left {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    genHartogsPairGcd p j ∣ p j := by
  rw [genHartogsPairGcd_def]; split_ifs with h
  · exact Nat.gcd_dvd_left _ _
  · exact dvd_rfl
private lemma genHartogsPairGcd_dvd_succ {n : ℕ} (p : Fin n → ℕ) {j : Fin n} (hj : j.1 + 1 < n) :
    genHartogsPairGcd p j ∣ p ⟨j.1 + 1, hj⟩ := by
  rw [genHartogsPairGcd_def]; simp [hj, Nat.gcd_dvd_right]
private lemma genHartogsProd_pos {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j) :
    0 < genHartogsProd p := Finset.prod_pos fun j _ ↦ hp_pos j
private lemma genHartogsDual_mul_eq {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    genHartogsDual p j * p j = genHartogsProd p :=
  Nat.div_mul_cancel (Finset.dvd_prod_of_mem p (Finset.mem_univ j))
private lemma genHartogsDual_pos {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j) (j : Fin n) :
    0 < genHartogsDual p j := by
  have hmul := genHartogsDual_mul_eq p j; have hP := genHartogsProd_pos hp_pos
  by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul; omega
/-- When all $p_j > 0$ and $n \ge 1$, $\prod_{j=1}^n p_j' = P^{n - 1}$. -/
theorem prod_genHartogsDual_eq {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j) :
    ∏ j : Fin n, genHartogsDual p j = genHartogsProd p ^ (n - 1) := by
  apply Nat.mul_right_cancel (genHartogsProd_pos hp_pos)
  calc (∏ j : Fin n, genHartogsDual p j) * genHartogsProd p
      = ∏ j : Fin n, (genHartogsDual p j * p j) := by
          rw [genHartogsProd_def, ← Finset.prod_mul_distrib]
    _ = genHartogsProd p ^ n := by simp [genHartogsDual_mul_eq]
    _ = genHartogsProd p ^ (n - 1) * genHartogsProd p := by
          rw [pow_eq_mul_pow_pred _ (NeZero.pos n), mul_comm]
private lemma genHartogsPairGcd_pos {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j) (j : Fin n) :
    0 < genHartogsPairGcd p j := by
  rw [genHartogsPairGcd_def]; split_ifs with h
  · exact Nat.gcd_pos_of_pos_left _ (hp_pos j)
  · exact hp_pos j
private lemma parkZhangLcm_eq_div {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    parkZhangLcm p j = genHartogsProd p / genHartogsPairGcd p j := by
  rw [parkZhangLcm_def, genHartogsPairGcd_def]; split_ifs with hj
  · exact Nat.div_lcm_eq_div_gcd (Finset.dvd_prod_of_mem p (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem p (Finset.mem_univ (⟨j.1 + 1, hj⟩ : Fin n)))
  · rfl
private lemma parkZhangLcm_mul_pairGcd {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    parkZhangLcm p j * genHartogsPairGcd p j = genHartogsProd p := by
  rw [parkZhangLcm_eq_div]; exact Nat.div_mul_cancel
    ((genHartogsPairGcd_dvd_left p j).trans (Finset.dvd_prod_of_mem p (Finset.mem_univ j)))
private lemma genHartogsDual_pair_factor {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ i, 0 < p i)
    {j : Fin n} (hj : j.1 + 1 < n) :
    0 < (∏ i ∈ (Finset.univ.erase j).erase ⟨j.1 + 1, hj⟩, p i) ∧ genHartogsDual p j =
        p ⟨j.1 + 1, hj⟩ * ∏ i ∈ (Finset.univ.erase j).erase ⟨j.1 + 1, hj⟩, p i ∧
      genHartogsDual p ⟨j.1 + 1, hj⟩ =
        p j * ∏ i ∈ (Finset.univ.erase j).erase ⟨j.1 + 1, hj⟩, p i := by
  let k : Fin n := ⟨j.1 + 1, hj⟩; let R : ℕ := ∏ i ∈ (Finset.univ.erase j).erase k, p i
  have hkj : k ≠ j := fun heq ↦ by have h := congrArg Fin.val heq; dsimp [k] at h; omega
  have hP : genHartogsProd p = p j * p k * R := by
    rw [genHartogsProd_def, ← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) p
        (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩), mul_assoc]
  refine ⟨Finset.prod_pos fun i _ ↦ hp_pos i, ?_, ?_⟩
  · rw [genHartogsDual_def, hP, mul_assoc]; exact Nat.mul_div_right (p k * R) (hp_pos j)
  · rw [genHartogsDual_def, hP, show p j * p k * R = p k * (p j * R) by ring]
    exact Nat.mul_div_right (p j * R) (hp_pos k)
/-- Dual-exponent ratio identity $p_j' / \gcd(p_j', p_{j+1}') = p_{j+1} / d_j$. -/
theorem genHartogsDual_div_gcd_left {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ i, 0 < p i)
    {j : Fin n} (hj : j.1 + 1 < n) :
    genHartogsDual p j / Nat.gcd (genHartogsDual p j) (genHartogsDual p ⟨j.1 + 1, hj⟩) =
      p ⟨j.1 + 1, hj⟩ / genHartogsPairGcd p j := by
  obtain ⟨hR_pos, hpj', hpk'⟩ := genHartogsDual_pair_factor hp_pos hj
  rw [hpj', hpk', Nat.gcd_mul_right, Nat.gcd_comm, genHartogsPairGcd_def]
  simp [hj, Nat.mul_div_mul_right _ _ hR_pos]
/-- Dual-exponent ratio identity $p_{j+1}' / \gcd(p_j', p_{j+1}') = p_j / d_j$. -/
theorem genHartogsDual_div_gcd_right {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ i, 0 < p i)
    {j : Fin n} (hj : j.1 + 1 < n) :
    genHartogsDual p ⟨j.1 + 1, hj⟩ /
        Nat.gcd (genHartogsDual p j) (genHartogsDual p ⟨j.1 + 1, hj⟩) =
      p j / genHartogsPairGcd p j := by
  obtain ⟨hR_pos, hpj', hpk'⟩ := genHartogsDual_pair_factor hp_pos hj
  rw [hpj', hpk', Nat.gcd_mul_right, Nat.gcd_comm, genHartogsPairGcd_def]
  simp [hj, Nat.mul_div_mul_right _ _ hR_pos]
private lemma parkZhangBound_nonneg {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ i, 0 < p i) (j : Fin n) :
    0 ≤ parkZhangBound p j := by
  have hpj'_pos : (0 : ℚ) < (genHartogsDual p j : ℚ) :=
    Nat.cast_pos.mpr (genHartogsDual_pos hp_pos j)
  have hpj'_one : (1 : ℚ) ≤ (genHartogsDual p j : ℚ) :=
    Nat.one_le_cast.mpr (genHartogsDual_pos hp_pos j)
  have hm_curr : (genHartogsDual p j : ℚ) ≤ (parkZhangLcm p j : ℚ) := by
    refine Nat.cast_le.mpr ?_; rw [parkZhangLcm_def]; split_ifs with hj
    · exact Nat.le_of_dvd
        (Nat.lcm_pos (genHartogsDual_pos hp_pos j) (genHartogsDual_pos hp_pos ⟨j.1 + 1, hj⟩))
        (Nat.dvd_lcm_left _ _)
    · exact le_rfl
  rw [parkZhangBound_def]; split_ifs with hj
  · let j_prev : Fin n := ⟨j.1 - 1, (Nat.sub_lt hj zero_lt_one).trans j.2⟩
    have hj_succ : j_prev.1 + 1 < n := by dsimp [j_prev]; omega
    have hm_prev : (genHartogsDual p j : ℚ) ≤ (parkZhangLcm p j_prev : ℚ) := by
      refine Nat.cast_le.mpr ?_
      have hidx : (⟨j_prev.1 + 1, hj_succ⟩ : Fin n) = j := Fin.ext (by dsimp [j_prev]; omega)
      rw [parkZhangLcm_def]; simp only [hj_succ, ↓reduceDIte, hidx]; exact Nat.le_of_dvd
        (Nat.lcm_pos (genHartogsDual_pos hp_pos j_prev) (genHartogsDual_pos hp_pos j))
        (Nat.dvd_lcm_right _ _)
    exact Int.floor_nonneg.mpr (div_nonneg (by linarith) hpj'_pos.le)
  · exact Int.floor_nonneg.mpr (div_nonneg (by linarith) hpj'_pos.le)
private lemma fin_Iic_zero {n : ℕ} (h0 : 0 < n) : Finset.Iic (⟨0, h0⟩ : Fin n) = {⟨0, h0⟩} := by
  ext m; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega
private lemma parkZhangSeq_eq_closedForm {n : ℕ} (p : Fin n → ℕ) (α : Fin n → ℕ) (j : Fin n) :
    parkZhangSeq p α j = -(∑ i ∈ Finset.Iic j, (genHartogsDual p i : ℤ) * (α i : ℤ)) +
      2 * (∑ i ∈ Finset.Iic j, ((genHartogsProd p / genHartogsPairGcd p i : ℕ) : ℤ)) -
      (∑ i ∈ Finset.Iic j, (genHartogsDual p i : ℤ)) + 1 := by
  simp_rw [← parkZhangLcm_eq_div p]; obtain ⟨jv, hjv⟩ := j; induction jv with
  | zero => rw [parkZhangSeq_def, fin_Iic_zero hjv]; simp; ring
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt hjv
    have hpos : 0 < (⟨k + 1, hjv⟩ : Fin n).1 := Nat.succ_pos k
    have hprev : (⟨(⟨k + 1, hjv⟩ : Fin n).1 - 1,
        (Nat.sub_lt hpos zero_lt_one).trans hjv⟩ : Fin n) = ⟨k, hk_lt⟩ := Fin.ext (by simp)
    have hIic : Finset.Iic (⟨k + 1, hjv⟩ : Fin n) =
        insert (⟨k + 1, hjv⟩ : Fin n) (Finset.Iic (⟨k, hk_lt⟩ : Fin n)) := by
      ext m; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
    have hnot : (⟨k + 1, hjv⟩ : Fin n) ∉ Finset.Iic (⟨k, hk_lt⟩ : Fin n) := by
      rw [Finset.mem_Iic, Fin.le_def]; dsimp; omega
    rw [parkZhangSeq_def]; simp only [hpos, ↓reduceDIte, hprev]
    rw [ih hk_lt, hIic, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot]
    ring
private lemma matrixNegPart_genHartogsMatrix {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    matrixNegPart (genHartogsMatrix p) i j =
      if j.1 = i.1 + 1 then p j / genHartogsPairGcd p i else 0 := by
  rw [matrixNegPart_apply, genHartogsMatrix_apply]; by_cases hij : i = j
  · subst j; have hval : ¬ (i.1 = i.1 + 1) := by omega
    simp only [↓reduceIte, hval]; rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _))]; rfl
  · by_cases hval : j.1 = i.1 + 1
    · simp only [hij, ↓reduceIte, hval, neg_neg]
      rw [max_eq_left (Nat.cast_nonneg _), Int.natAbs_natCast]
    · simp [hij, hval]
private lemma matrixPosPart_genHartogsMatrix {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    matrixPosPart (genHartogsMatrix p) i j = if i = j then p i / genHartogsPairGcd p i else 0 := by
  rw [matrixPosPart_apply, genHartogsMatrix_apply]; by_cases hij : i = j
  · subst j; simp only [↓reduceIte]; rw [max_eq_left (Nat.cast_nonneg _), Int.natAbs_natCast]
  · by_cases hval : j.1 = i.1 + 1
    · simp only [hij, ↓reduceIte, hval]; rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _))]; rfl
    · simp [hij, hval]
/-- For positive exponents $p_j > 0$, `monomialPolyhedron (genHartogsMatrix p)` is
`genHartogsTriangle p`. -/
theorem monomialPolyhedron_genHartogsMatrix {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp_pos : ∀ j, 0 < p j) : monomialPolyhedron (genHartogsMatrix p) = genHartogsTriangle p := by
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hrow_step (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (hj : j.1 + 1 < n) :
      (∏ k : Fin n, ‖z k‖ ^ (genHartogsMatrix p j k)) = (‖z j‖ ^ (p j / genHartogsPairGcd p j)) *
        (‖z ⟨j.1 + 1, hj⟩‖ ^ (p ⟨j.1 + 1, hj⟩ / genHartogsPairGcd p j))⁻¹ := by
    let j' : Fin n := ⟨j.1 + 1, hj⟩
    have hjj' : j' ≠ j := fun heq ↦ by have h := congrArg Fin.val heq; dsimp [j'] at h; omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hjj', Finset.mem_univ j'⟩)]
    have hrest : (∏ k ∈ (Finset.univ.erase j).erase j', ‖z k‖ ^ (genHartogsMatrix p j k)) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have h1 : j ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
        have h2 : ¬ (k.1 = j.1 + 1) := fun hv ↦ Finset.ne_of_mem_erase hk (Fin.ext hv)
        simp [genHartogsMatrix_apply, h1, h2]
    rw [hrest, mul_one, show genHartogsMatrix p j j = ((p j / genHartogsPairGcd p j : ℕ) : ℤ) by
      simp, show genHartogsMatrix p j j' = -((p j' / genHartogsPairGcd p j : ℕ) : ℤ) by
      simp [genHartogsMatrix_apply, hjj'.symm, j'], zpow_natCast, zpow_neg, zpow_natCast]
  have hrow_last (z : EuclideanSpace ℂ (Fin n)) :
      (∏ k : Fin n, ‖z k‖ ^ (genHartogsMatrix p j_last k)) = ‖z j_last‖ := by
    rw [Finset.prod_eq_single j_last]
    · have hnot : ¬ (j_last.1 + 1 < n) := by dsimp [j_last]; omega
      simp [genHartogsMatrix_apply, genHartogsPairGcd_def, hnot, Nat.div_self (hp_pos j_last)]
    · intro k _ hk_ne
      have hval : ¬ (k.1 = j_last.1 + 1) := by
        have := k.2; dsimp [j_last]; have := NeZero.pos n; omega
      simp [genHartogsMatrix_apply, hk_ne.symm, hval]
    · intro hmem; exact (hmem (Finset.mem_univ j_last)).elim
  ext z; rw [mem_monomialPolyhedron_iff, mem_genHartogsTriangle_iff]; constructor
  · rintro ⟨hz_ne, hz_prod⟩; refine ⟨fun j hj ↦ ?_, ?_⟩
    · let j' : Fin n := ⟨j.1 + 1, hj⟩
      have hq_pos : 0 < p j' / genHartogsPairGcd p j :=
        Nat.div_pos (Nat.le_of_dvd (hp_pos j') (genHartogsPairGcd_dvd_succ p hj))
          (genHartogsPairGcd_pos hp_pos j)
      have hentry_neg : genHartogsMatrix p j j' < 0 := by
        have hneq : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega
        have hv : j'.1 = j.1 + 1 := rfl
        rw [genHartogsMatrix_apply]; simp only [hneq, ↓reduceIte, hv]; omega
      have hzj'_pos : 0 < ‖z j'‖ := norm_pos_iff.mpr (hz_ne j j' hentry_neg)
      have hstep := hz_prod j; rw [hrow_step z j hj] at hstep
      have hpow_lt := pow_lt_pow_left₀
        (by simpa using (mul_inv_lt_iff₀ (pow_pos hzj'_pos _)).mp hstep)
        (pow_nonneg (norm_nonneg _) _) (genHartogsPairGcd_pos hp_pos j).ne'
      rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel (genHartogsPairGcd_dvd_left p j),
        Nat.div_mul_cancel (genHartogsPairGcd_dvd_succ p hj)] at hpow_lt
    · have hlast := hz_prod j_last; rw [hrow_last z] at hlast
      exact pow_lt_one₀ (norm_nonneg _) hlast (hp_pos j_last).ne'
  · rintro ⟨hchain, hlast⟩; refine ⟨fun j k hneg ↦ ?_, fun j ↦ ?_⟩
    · rw [genHartogsMatrix_apply] at hneg; split_ifs at hneg with hjk hsucc
      · exact (not_lt_of_ge (Nat.cast_nonneg _) hneg).elim
      · have hj : j.1 + 1 < n := hsucc ▸ k.2; have hk_eq : k = ⟨j.1 + 1, hj⟩ := Fin.ext hsucc
        have hlt := hk_eq ▸ hchain j hj
        intro hzk; rw [hzk, norm_zero, zero_pow (hp_pos k).ne'] at hlt
        linarith [pow_nonneg (norm_nonneg (z j)) (p j)]
      · omega
    · by_cases hj : j.1 + 1 < n
      · let j' : Fin n := ⟨j.1 + 1, hj⟩; have hlt := hchain j hj
        have hpos_j' : 0 < ‖z j'‖ ^ p j' := lt_of_le_of_lt (pow_nonneg (norm_nonneg _) _) hlt
        have hzj'_pos : 0 < ‖z j'‖ := by
          by_contra hle
          rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), zero_pow (hp_pos j').ne'] at hpos_j'
          exact lt_irrefl 0 hpos_j'
        rw [← Nat.div_mul_cancel (genHartogsPairGcd_dvd_left p j),
          ← Nat.div_mul_cancel (genHartogsPairGcd_dvd_succ p hj), pow_mul, pow_mul] at hlt
        have hlt_div :=
          lt_of_pow_lt_pow_left₀ (genHartogsPairGcd p j) (pow_nonneg (norm_nonneg _) _) hlt
        rw [hrow_step z j hj]
        exact (mul_inv_lt_iff₀ (pow_pos hzj'_pos _)).mpr (by simpa using hlt_div)
      · have hj_eq : j = j_last := Fin.ext (by dsimp [j_last]; have := j.2; omega)
        rw [hj_eq, hrow_last z]
        exact lt_of_pow_lt_pow_left₀ (p j_last) zero_le_one (by simpa using hlast)
/-- Determinant identity $\Lambda \det B = P$ for `genHartogsMatrix p`. -/
theorem det_genHartogsMatrix {n : ℕ} (p : Fin n → ℕ) :
    ((∏ j : Fin n, genHartogsPairGcd p j : ℕ) : ℤ) * (genHartogsMatrix p).det =
      (genHartogsProd p : ℤ) := by
  have htri : (genHartogsMatrix p).IsUpperTriangular := fun i j hji ↦ by
    change j < i at hji; simp [genHartogsMatrix_apply, hji.ne',
      show ¬ (j.1 = i.1 + 1) by have := Fin.lt_def.mp hji; omega]
  rw [Matrix.det_of_isUpperTriangular htri, show (∏ j : Fin n, genHartogsMatrix p j j) =
      ((∏ j : Fin n, (p j / genHartogsPairGcd p j) : ℕ) : ℤ) by
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp [genHartogsMatrix_apply],
    ← Nat.cast_mul, ← Finset.prod_mul_distrib, genHartogsProd_def]
  exact congrArg Nat.cast
    (Finset.prod_congr rfl fun j _ ↦ Nat.mul_div_cancel' (genHartogsPairGcd_dvd_left p j))
private lemma det_genHartogsMatrix_pos {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j) :
    0 < (genHartogsMatrix p).det := by
  have hP_pos : (0 : ℤ) < (genHartogsProd p : ℤ) := Nat.cast_pos.mpr (genHartogsProd_pos hp_pos)
  rw [← det_genHartogsMatrix p] at hP_pos; exact pos_of_mul_pos_right hP_pos
    (Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ genHartogsPairGcd_pos hp_pos j)).le
/-- When all $p_j > 0$, every row of `genHartogsMatrix p` has coprime entries. -/
theorem rowGcd_genHartogsMatrix {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j) (j : Fin n) :
    rowGcd (genHartogsMatrix p) j = 1 := by
  rw [rowGcd_def]; let g := Finset.univ.gcd fun k : Fin n ↦ (genHartogsMatrix p j k).natAbs
  have hd1 : g ∣ (genHartogsMatrix p j j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
  by_cases hj : j.1 + 1 < n
  · let j' : Fin n := ⟨j.1 + 1, hj⟩
    have hneq : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega
    have hv : j'.1 = j.1 + 1 := rfl
    have hd2 : g ∣ (genHartogsMatrix p j j').natAbs := Finset.gcd_dvd (Finset.mem_univ j')
    rw [genHartogsMatrix_apply] at hd1; simp only [↓reduceIte, Int.natAbs_natCast] at hd1
    rw [genHartogsMatrix_apply] at hd2
    simp only [hneq, ↓reduceIte, hv, Int.natAbs_neg, Int.natAbs_natCast] at hd2
    have hmul1 := Nat.mul_dvd_mul_right hd1 (genHartogsPairGcd p j)
    rw [Nat.div_mul_cancel (genHartogsPairGcd_dvd_left p j)] at hmul1
    have hmul2 := Nat.mul_dvd_mul_right hd2 (genHartogsPairGcd p j)
    rw [Nat.div_mul_cancel (genHartogsPairGcd_dvd_succ p hj)] at hmul2
    have hdvd_d : g * genHartogsPairGcd p j ∣ genHartogsPairGcd p j := by
      have hd_eq : genHartogsPairGcd p j = Nat.gcd (p j) (p j') := by
        rw [genHartogsPairGcd_def]; simp [hj, j']
      conv_rhs => rw [hd_eq]
      exact Nat.dvd_gcd hmul1 hmul2
    have hd_pos := genHartogsPairGcd_pos hp_pos j
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun hg0 ↦ by
      rw [hg0, zero_mul, zero_dvd_iff] at hdvd_d; exact hd_pos.ne' hdvd_d
    have hle := Nat.le_of_dvd hd_pos hdvd_d; nlinarith
  · rw [genHartogsMatrix_apply, genHartogsPairGcd_def] at hd1
    simp only [↓reduceIte, hj, ↓reduceDIte, Nat.div_self (hp_pos j), Nat.cast_one,
      Int.natAbs_one] at hd1
    exact Nat.dvd_one.mp hd1
/-- When all $p_j > 0$, `genHartogsMatrix p` defines a bounded monomial polyhedron. -/
theorem isMonomialPolyhedronMatrix_genHartogsMatrix {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp_pos : ∀ j, 0 < p j) : IsMonomialPolyhedronMatrix (genHartogsMatrix p) := by
  refine isMonomialPolyhedronMatrix_of_nonempty_of_subset_unitPolydisc ?_ ?_
  · rw [monomialPolyhedron_genHartogsMatrix hp_pos]
    let z₀ : EuclideanSpace ℂ (Fin n) :=
      WithLp.toLp 2 fun j ↦ (((1 / 2 : ℝ) ^ ((n - j.1) * genHartogsDual p j) : ℝ) : ℂ)
    have hnorm_pow (j : Fin n) : ‖z₀ j‖ ^ p j = (1 / 2 : ℝ) ^ ((n - j.1) * genHartogsProd p) := by
      have hn : ‖z₀ j‖ = (1 / 2 : ℝ) ^ ((n - j.1) * genHartogsDual p j) := by
        change ‖(((1 / 2 : ℝ) ^ ((n - j.1) * genHartogsDual p j) : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hn, ← pow_mul, mul_assoc, genHartogsDual_mul_eq]
    have hP_pos := genHartogsProd_pos hp_pos
    refine ⟨z₀, fun j hj ↦ ?_, ?_⟩
    · rw [hnorm_pow j, hnorm_pow ⟨j.1 + 1, hj⟩]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (Nat.mul_lt_mul_of_pos_right (by dsimp; omega) hP_pos)
    · rw [hnorm_pow]; change (1 / 2 : ℝ) ^ ((n - (n - 1)) * genHartogsProd p) < 1
      have hn := NeZero.pos n; rw [show n - (n - 1) = 1 by omega, one_mul]
      exact pow_lt_one₀ (by norm_num) (by norm_num) hP_pos.ne'
  · rw [monomialPolyhedron_genHartogsMatrix hp_pos]
    intro z hz; rw [mem_genHartogsTriangle_iff] at hz; rw [mem_unitPolydisc_iff]
    have hall : ∀ m : ℕ, ∀ j : Fin n, n - 1 - j.1 = m → ‖z j‖ ^ p j < 1 := fun m ↦ by
      induction m with
      | zero =>
        intro j hm; by_cases hj : j.1 + 1 < n
        · omega
        · have hj_eq : j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
            Fin.ext (by dsimp; have := j.2; omega)
          rw [hj_eq]; exact hz.2
      | succ m ih =>
        intro j hm; have hj : j.1 + 1 < n := by have := j.2; omega
        exact (hz.1 j hj).trans (ih ⟨j.1 + 1, hj⟩ (by dsimp; omega))
    exact fun j ↦ lt_of_pow_lt_pow_left₀ (p j) zero_le_one (by simpa using hall _ j rfl)
/-- Denominator polynomial identity for `genHartogsMatrix p`. -/
theorem aeval_monomialDenominatorPoly_genHartogsMatrix {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp_pos : ∀ j, 0 < p j) (t : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.aeval t (monomialDenominatorPoly (genHartogsMatrix p)) =
      (1 - t ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) ^ 2 * ∏ j : Fin (n - 1),
        (t ⟨j.1, Nat.lt_of_lt_pred j.2⟩ ^
            (genHartogsDual p ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ /
              Nat.gcd (genHartogsDual p ⟨j.1, Nat.lt_of_lt_pred j.2⟩)
                (genHartogsDual p ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) -
          t ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ^
            (genHartogsDual p ⟨j.1, Nat.lt_of_lt_pred j.2⟩ /
              Nat.gcd (genHartogsDual p ⟨j.1, Nat.lt_of_lt_pred j.2⟩)
                (genHartogsDual p ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) ^ 2 := by
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  rw [aeval_monomialDenominatorPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j_last)]
  congr 1
  · congr 2
    · rw [vecPow_def]
      refine Finset.prod_eq_one
        (f := fun k ↦ t k ^ matrixNegPart (genHartogsMatrix p) j_last k) fun k _ ↦ ?_
      rw [matrixNegPart_genHartogsMatrix]
      simp [show ¬ (k.1 = j_last.1 + 1) by have := k.2; dsimp [j_last]; have := NeZero.pos n; omega]
    · rw [vecPow_eq_pow_single t j_last fun k hk ↦ by
          rw [matrixPosPart_genHartogsMatrix]; simp [hk.symm],
        matrixPosPart_genHartogsMatrix]
      simp [genHartogsPairGcd_def, show ¬ (j_last.1 + 1 < n) by dsimp [j_last]; omega,
        Nat.div_self (hp_pos j_last), j_last]
  · refine (Finset.prod_bij (fun (j : Fin (n - 1)) _ ↦ (⟨j.1, Nat.lt_of_lt_pred j.2⟩ : Fin n))
      (fun j _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j_last] at this; omega, Finset.mem_univ _⟩)
      (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun i hi ↦ ⟨⟨i.1, by
        have hval : i.1 ≠ n - 1 := fun hv ↦ Finset.ne_of_mem_erase hi (Fin.ext hv)
        have := i.2; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)).symm
    let i : Fin n := ⟨j.1, Nat.lt_of_lt_pred j.2⟩; have hi : i.1 + 1 < n := Nat.add_lt_of_lt_sub j.2
    let i' : Fin n := ⟨j.1 + 1, hi⟩
    rw [genHartogsDual_div_gcd_right hp_pos hi, genHartogsDual_div_gcd_left hp_pos hi]
    have hneg_i : vecPow t (matrixNegPart (genHartogsMatrix p) i) =
        t i' ^ (p i' / genHartogsPairGcd p i) := by
      rw [vecPow_eq_pow_single t i' fun k hk ↦ by
          rw [matrixNegPart_genHartogsMatrix]
          simp [show ¬ (k.1 = i.1 + 1) from fun hv ↦ hk (Fin.ext hv)],
        matrixNegPart_genHartogsMatrix]; simp [i, i']
    have hpos_i : vecPow t (matrixPosPart (genHartogsMatrix p) i) =
        t i ^ (p i / genHartogsPairGcd p i) := by
      rw [vecPow_eq_pow_single t i fun k hk ↦ by
          rw [matrixPosPart_genHartogsMatrix]; simp [hk.symm],
        matrixPosPart_genHartogsMatrix]; simp
    change (t i ^ (p i / genHartogsPairGcd p i) - t i' ^ (p i' / genHartogsPairGcd p i)) ^ 2 =
      (vecPow t (matrixNegPart (genHartogsMatrix p) i) -
        vecPow t (matrixPosPart (genHartogsMatrix p) i)) ^ 2
    rw [hneg_i, hpos_i]; ring
private lemma prod_erase_pairGcd_dvd_genHartogsDual {n : ℕ} {p : Fin n → ℕ}
    (hp_pos : ∀ m, 0 < p m) {i j : Fin n} (hij : i ≤ j) :
    (∏ m ∈ Finset.univ.erase j, genHartogsPairGcd p m) ∣ genHartogsDual p i := by
  classical
  rw [genHartogsDual_def, genHartogsProd_def,
    ← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i), Nat.mul_div_right _ (hp_pos i)]
  let φ : Fin n → Fin n := fun m ↦
    if hm : i.1 ≤ m.1 ∧ m.1 < j.1 then ⟨m.1 + 1, (Nat.succ_le_of_lt hm.2).trans_lt j.2⟩ else m
  have hφ_dvd (m : Fin n) : genHartogsPairGcd p m ∣ p (φ m) := by
    dsimp only [φ]; split_ifs with hm
    · exact genHartogsPairGcd_dvd_succ p ((Nat.succ_le_of_lt hm.2).trans_lt j.2)
    · exact genHartogsPairGcd_dvd_left p m
  have hφ_inj : InjOn φ (Finset.univ.erase j) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    have h1 : m₁.1 ≠ j.1 := fun hv ↦ Finset.ne_of_mem_erase hm₁ (Fin.ext hv)
    have h2 : m₂.1 ≠ j.1 := fun hv ↦ Finset.ne_of_mem_erase hm₂ (Fin.ext hv)
    have hv := congrArg Fin.val heq; dsimp only [φ] at hv; split_ifs at hv
    · change m₁.1 + 1 = m₂.1 + 1 at hv; exact Fin.ext (by omega)
    · change m₁.1 + 1 = m₂.1 at hv; exact Fin.ext (by omega)
    · change m₁.1 = m₂.1 + 1 at hv; exact Fin.ext (by omega)
    · exact Fin.ext hv
  have hφ_sub : (Finset.univ.erase j).image φ ⊆ Finset.univ.erase i := fun k hk ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    have hmj : m.1 ≠ j.1 := fun hv ↦ Finset.ne_of_mem_erase hm (Fin.ext hv)
    have hij_val : i.1 ≤ j.1 := Fin.le_def.mp hij
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
    have hv := congrArg Fin.val heq; dsimp only [φ] at hv; split_ifs at hv
    · change m.1 + 1 = i.1 at hv; omega
    · omega
  have hdvd1 := Finset.prod_dvd_prod_of_dvd _ _ fun m (_ : m ∈ Finset.univ.erase j) ↦ hφ_dvd m
  rw [← Finset.prod_image hφ_inj] at hdvd1
  exact hdvd1.trans (dvd_of_mul_left_eq _ (Finset.prod_sdiff hφ_sub))
private lemma adjugate_genHartogsMatrix {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ m, 0 < p m) :
    Matrix.adjugate (genHartogsMatrix p) = Matrix.of fun i j ↦ if i ≤ j then
      ((genHartogsDual p i / (∏ m ∈ Finset.univ.erase j, genHartogsPairGcd p m) : ℕ) : ℤ)
      else 0 := by
  let d' : Fin n → ℕ := fun j ↦ ∏ m ∈ Finset.univ.erase j, genHartogsPairGcd p m
  let Λ : ℕ := ∏ m : Fin n, genHartogsPairGcd p m
  have hd'_pos (j : Fin n) : 0 < d' j := Finset.prod_pos fun m _ ↦ genHartogsPairGcd_pos hp_pos m
  have hdd' (j : Fin n) : genHartogsPairGcd p j * d' j = Λ :=
    Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)
  have hscale (r c x : Fin n) (hx : genHartogsPairGcd p r ∣ p x) (hxc : x ≤ c) :
      ((genHartogsPairGcd p r : ℤ) * (d' c : ℤ)) *
        (((p x / genHartogsPairGcd p r : ℕ) : ℤ) * ((genHartogsDual p x / d' c : ℕ) : ℤ)) =
        (genHartogsProd p : ℤ) := by
    have hnat : (genHartogsPairGcd p r * d' c) *
        ((p x / genHartogsPairGcd p r) * (genHartogsDual p x / d' c)) = genHartogsProd p := by
      calc (genHartogsPairGcd p r * d' c) *
            ((p x / genHartogsPairGcd p r) * (genHartogsDual p x / d' c))
          = ((p x / genHartogsPairGcd p r) * genHartogsPairGcd p r) *
              ((genHartogsDual p x / d' c) * d' c) := by ring
        _ = genHartogsProd p := by
              rw [Nat.div_mul_cancel hx,
                Nat.div_mul_cancel (prod_erase_pairGcd_dvd_genHartogsDual hp_pos hxc),
                mul_comm, genHartogsDual_mul_eq]
    exact_mod_cast hnat
  refine adjugate_eq_of_mul_eq_det (det_genHartogsMatrix_pos hp_pos).ne' ?_; ext r c
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (genHartogsPairGcd_pos hp_pos r).ne')
    (Nat.cast_ne_zero.mpr (hd'_pos c).ne'))
  have hrhs : ((genHartogsPairGcd p r : ℤ) * (d' c : ℤ)) *
      ((genHartogsMatrix p).det • (1 : Matrix (Fin n) (Fin n) ℤ)) r c =
      if r = c then (genHartogsProd p : ℤ) else 0 := by
    by_cases hrc : r = c
    · subst c; simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
      have hdd'_z : (genHartogsPairGcd p r : ℤ) * (d' r : ℤ) = (Λ : ℤ) := by exact_mod_cast hdd' r
      rw [hdd'_z, det_genHartogsMatrix p]
    · simp [hrc]
  rw [hrhs, Matrix.mul_apply]; by_cases hr : r.1 + 1 < n
  · let r' : Fin n := ⟨r.1 + 1, hr⟩
    have hrr' : r' ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp [r'] at this; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase (Finset.univ.erase r) _
        (Finset.mem_erase.mpr ⟨hrr', Finset.mem_univ r'⟩)]
    have hrest : (∑ k ∈ (Finset.univ.erase r).erase r', genHartogsMatrix p r k *
        (Matrix.of (fun i j ↦ if i ≤ j then ((genHartogsDual p i / d' j : ℕ) : ℤ) else 0)) k c) =
        0 := Finset.sum_eq_zero fun k hk ↦ by
      have h1 : r ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
      have h2 : ¬ (k.1 = r.1 + 1) := fun hv ↦ Finset.ne_of_mem_erase hk (Fin.ext hv)
      simp [genHartogsMatrix_apply, h1, h2]
    rw [hrest, add_zero, mul_add, Matrix.of_apply, Matrix.of_apply,
      show genHartogsMatrix p r r = ((p r / genHartogsPairGcd p r : ℕ) : ℤ) by simp,
      show genHartogsMatrix p r r' = -((p r' / genHartogsPairGcd p r : ℕ) : ℤ) by
        simp [genHartogsMatrix_apply, hrr'.symm, r']]
    rcases lt_trichotomy c r with hlt | hcr | hgt
    · have h1 : ¬ r ≤ c := not_le.mpr hlt
      have h2 : ¬ r' ≤ c := by rw [Fin.le_def]; have := Fin.lt_def.mp hlt; dsimp [r']; omega
      simp [h1, h2, hlt.ne']
    · subst c; have h2 : ¬ r' ≤ r := by rw [Fin.le_def]; dsimp [r']; omega
      simp only [le_refl, ↓reduceIte, h2, mul_zero, add_zero]
      exact hscale r r r (genHartogsPairGcd_dvd_left p r) (le_refl r)
    · have h1 : r ≤ c := hgt.le
      have h2 : r' ≤ c := by rw [Fin.le_def]; have := Fin.lt_def.mp hgt; dsimp [r']; omega
      simp only [h1, h2, ↓reduceIte, hgt.ne, neg_mul, mul_neg]
      rw [hscale r c r (genHartogsPairGcd_dvd_left p r) h1,
        hscale r c r' (genHartogsPairGcd_dvd_succ p hr) h2, add_neg_cancel]
  · rw [Finset.sum_eq_single r]
    · simp only [Matrix.of_apply, show genHartogsMatrix p r r =
        ((p r / genHartogsPairGcd p r : ℕ) : ℤ) by simp]
      by_cases hrc : r = c
      · subst c; simp only [le_refl, ↓reduceIte]
        exact hscale r r r (genHartogsPairGcd_dvd_left p r) (le_refl r)
      · have hnot : ¬ r ≤ c := by
          rw [Fin.le_def]; have := r.2; have := c.2
          have hne_v : r.1 ≠ c.1 := fun hv ↦ hrc (Fin.ext hv); omega
        simp [hnot, hrc]
    · intro k _ hkr
      simp [genHartogsMatrix_apply, Ne.symm hkr, show ¬ (k.1 = r.1 + 1) by have := k.2; omega]
    · intro hmem; exact (hmem (Finset.mem_univ r)).elim
private lemma sum_colNeg_genHartogsMatrix {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j)
    (j : Fin n) : (∑ k ∈ Finset.Iic j,
      (∑ i : Fin n, (matrixNegPart (genHartogsMatrix p) i k : ℤ)) * (genHartogsDual p k : ℤ)) =
      ∑ i ∈ Finset.Iio j, ((genHartogsProd p / genHartogsPairGcd p i : ℕ) : ℤ) := by
  let colNeg : Fin n → ℤ := fun k ↦ ∑ i : Fin n, (matrixNegPart (genHartogsMatrix p) i k : ℤ)
  have hcol_neg (k : Fin n) : colNeg k = if hk : 0 < k.1 then
      ((p k / genHartogsPairGcd p ⟨k.1 - 1, (Nat.sub_lt hk zero_lt_one).trans k.2⟩ : ℕ) : ℤ)
      else 0 := by
    dsimp only [colNeg]; split_ifs with hk
    · let i₀ : Fin n := ⟨k.1 - 1, (Nat.sub_lt hk zero_lt_one).trans k.2⟩
      rw [Finset.sum_eq_single i₀]
      · have hv : k.1 = i₀.1 + 1 := by dsimp [i₀]; omega
        rw [matrixNegPart_genHartogsMatrix]; split_ifs; rfl
      · intro i _ hi_ne; rw [matrixNegPart_genHartogsMatrix]
        simp [show ¬ (k.1 = i.1 + 1) from fun hv ↦ hi_ne (Fin.ext (by dsimp [i₀]; omega))]
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [matrixNegPart_genHartogsMatrix]; simp [show ¬ (k.1 = i.1 + 1) by omega]
  change (∑ k ∈ Finset.Iic j, colNeg k * (genHartogsDual p k : ℤ)) = _
  obtain ⟨jv, hjv⟩ := j; induction jv with
  | zero =>
    have hIio : Finset.Iio (⟨0, hjv⟩ : Fin n) = ∅ := Finset.eq_empty_of_forall_notMem fun m hm ↦
      Nat.not_lt_zero m.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hm))
    rw [fin_Iic_zero hjv, hIio, Finset.sum_singleton, hcol_neg]; simp
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_lt hjv
    have hIic : Finset.Iic (⟨m + 1, hjv⟩ : Fin n) =
        insert (⟨m + 1, hjv⟩ : Fin n) (Finset.Iic (⟨m, hm_lt⟩ : Fin n)) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
    have hIio : Finset.Iio (⟨m + 1, hjv⟩ : Fin n) =
        insert (⟨m, hm_lt⟩ : Fin n) (Finset.Iio (⟨m, hm_lt⟩ : Fin n)) := by
      ext x; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
    have hnot1 : (⟨m + 1, hjv⟩ : Fin n) ∉ Finset.Iic (⟨m, hm_lt⟩ : Fin n) := by
      rw [Finset.mem_Iic, Fin.le_def]; dsimp; omega
    rw [hIic, hIio, Finset.sum_insert hnot1, Finset.sum_insert Finset.notMem_Iio_self, ih hm_lt]
    congr 1; have hpos : 0 < (⟨m + 1, hjv⟩ : Fin n).1 := Nat.succ_pos m
    rw [hcol_neg]; simp only [hpos, ↓reduceDIte]; have hprev : (⟨(⟨m + 1, hjv⟩ : Fin n).1 - 1,
        (Nat.sub_lt hpos zero_lt_one).trans hjv⟩ : Fin n) = ⟨m, hm_lt⟩ := Fin.ext (by simp)
    rw [hprev]; have hdvd_succ : genHartogsPairGcd p ⟨m, hm_lt⟩ ∣ p ⟨m + 1, hjv⟩ :=
      genHartogsPairGcd_dvd_succ p (j := ⟨m, hm_lt⟩) hjv
    have hnat : (p ⟨m + 1, hjv⟩ / genHartogsPairGcd p ⟨m, hm_lt⟩) *
        genHartogsDual p ⟨m + 1, hjv⟩ = genHartogsProd p / genHartogsPairGcd p ⟨m, hm_lt⟩ := by
      apply Nat.mul_right_cancel (genHartogsPairGcd_pos hp_pos ⟨m, hm_lt⟩)
      calc (p ⟨m + 1, hjv⟩ / genHartogsPairGcd p ⟨m, hm_lt⟩) *
            genHartogsDual p ⟨m + 1, hjv⟩ * genHartogsPairGcd p ⟨m, hm_lt⟩
          = ((p ⟨m + 1, hjv⟩ / genHartogsPairGcd p ⟨m, hm_lt⟩) *
              genHartogsPairGcd p ⟨m, hm_lt⟩) * genHartogsDual p ⟨m + 1, hjv⟩ := by ring
        _ = genHartogsProd p := by
              rw [Nat.div_mul_cancel hdvd_succ, mul_comm, genHartogsDual_mul_eq]
        _ = (genHartogsProd p / genHartogsPairGcd p ⟨m, hm_lt⟩) *
              genHartogsPairGcd p ⟨m, hm_lt⟩ := by
              rw [← parkZhangLcm_eq_div p ⟨m, hm_lt⟩, parkZhangLcm_mul_pairGcd p ⟨m, hm_lt⟩]
    exact_mod_cast hnat
/-- Coefficient identity $\Lambda^{n - 1} C_B(\alpha) = \prod_j \nu(P_j)$. -/
theorem parkZhang_coeff_eq {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j)
    (α : Fin n → ℕ) : ((∏ j : Fin n, genHartogsPairGcd p j : ℕ) : ℤ) ^ (n - 1) *
      monomialKernelCoeff (genHartogsMatrix p) (fun i ↦ (α i : ℤ)) =
      ∏ j : Fin n, parkZhangWeight p j (parkZhangSeq p α j) := by
  let d' : Fin n → ℕ := fun j ↦ ∏ m ∈ Finset.univ.erase j, genHartogsPairGcd p m
  let Λ : ℕ := ∏ m : Fin n, genHartogsPairGcd p m
  let colNeg : Fin n → ℤ := fun k ↦ ∑ i : Fin n, (matrixNegPart (genHartogsMatrix p) i k : ℤ)
  have hd'_pos (j : Fin n) : 0 < d' j := Finset.prod_pos fun m _ ↦ genHartogsPairGcd_pos hp_pos m
  have hdd' (j : Fin n) : genHartogsPairGcd p j * d' j = Λ :=
    Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)
  have hadj := adjugate_genHartogsMatrix hp_pos
  have hfac (j : Fin n) : parkZhangWeight p j (parkZhangSeq p α j) =
      (d' j : ℤ) * triangleWeight (genHartogsMatrix p).det
        ((∑ k : Fin n, ((α k : ℤ) - 2 * colNeg k + 1) *
          Matrix.adjugate (genHartogsMatrix p) k j) - 1) := by
    let Qj : ℤ := ∑ k : Fin n,
      ((α k : ℤ) - 2 * colNeg k + 1) * Matrix.adjugate (genHartogsMatrix p) k j
    let Sj : ℤ := (∑ i ∈ Finset.Iic j, (genHartogsDual p i : ℤ) * (α i : ℤ)) -
      2 * (∑ i ∈ Finset.Iio j, ((genHartogsProd p / genHartogsPairGcd p i : ℕ) : ℤ)) +
      (∑ i ∈ Finset.Iic j, (genHartogsDual p i : ℤ))
    have hSj_eq : (d' j : ℤ) * Qj = Sj := by
      have hQj : Qj = ∑ k ∈ Finset.Iic j,
          ((α k : ℤ) - 2 * colNeg k + 1) * ((genHartogsDual p k / d' j : ℕ) : ℤ) := by
        dsimp only [Qj]; rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic j))]
        · exact Finset.sum_congr rfl fun k hk ↦ by rw [hadj]; simp [d', Finset.mem_Iic.mp hk]
        · intro k _ hnot; rw [hadj]; simp [show ¬ k ≤ j from fun h ↦ hnot (Finset.mem_Iic.mpr h)]
      rw [hQj, Finset.mul_sum]; have hterm (k : Fin n) (hk : k ∈ Finset.Iic j) :
          (d' j : ℤ) * (((α k : ℤ) - 2 * colNeg k + 1) * ((genHartogsDual p k / d' j : ℕ) : ℤ)) =
            (genHartogsDual p k : ℤ) * (α k : ℤ) - 2 * (colNeg k * (genHartogsDual p k : ℤ)) +
              (genHartogsDual p k : ℤ) := by
        have hmul_pk' : (d' j : ℤ) * ((genHartogsDual p k / d' j : ℕ) : ℤ) =
            (genHartogsDual p k : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel'
            (prod_erase_pairGcd_dvd_genHartogsDual hp_pos (Finset.mem_Iic.mp hk))
        calc (d' j : ℤ) * (((α k : ℤ) - 2 * colNeg k + 1) * ((genHartogsDual p k / d' j : ℕ) : ℤ))
            = ((α k : ℤ) - 2 * colNeg k + 1) *
                ((d' j : ℤ) * ((genHartogsDual p k / d' j : ℕ) : ℤ)) := by ring
          _ = (genHartogsDual p k : ℤ) * (α k : ℤ) - 2 * (colNeg k * (genHartogsDual p k : ℤ)) +
                (genHartogsDual p k : ℤ) := by rw [hmul_pk']; ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Sj, colNeg, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_colNeg_genHartogsMatrix hp_pos j]
    have hm_pos : 1 ≤ (parkZhangLcm p j : ℤ) := Nat.one_le_cast.mpr <| by
      by_contra h0; have hm0 := parkZhangLcm_mul_pairGcd p j
      rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hm0
      exact (genHartogsProd_pos hp_pos).ne' hm0.symm
    have hPj_rel : parkZhangSeq p α j - 2 = 2 * (parkZhangLcm p j : ℤ) - 2 - (Sj - 1) := by
      have hIic : Finset.Iic j = insert j (Finset.Iio j) := by ext m; simp [le_iff_eq_or_lt]
      have hsplit : (∑ i ∈ Finset.Iic j, ((genHartogsProd p / genHartogsPairGcd p i : ℕ) : ℤ)) =
          ((genHartogsProd p / genHartogsPairGcd p j : ℕ) : ℤ) +
            ∑ i ∈ Finset.Iio j, ((genHartogsProd p / genHartogsPairGcd p i : ℕ) : ℤ) := by
        rw [hIic, Finset.sum_insert Finset.notMem_Iio_self]
      rw [parkZhangSeq_eq_closedForm p α j, hsplit, parkZhangLcm_eq_div p j]; dsimp only [Sj]; ring
    have hm_det : (parkZhangLcm p j : ℤ) = (genHartogsMatrix p).det * (d' j : ℤ) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (genHartogsPairGcd_pos hp_pos j).ne')
      have h1 : (genHartogsPairGcd p j : ℤ) * (parkZhangLcm p j : ℤ) = (genHartogsProd p : ℤ) := by
        rw [mul_comm]; exact_mod_cast parkZhangLcm_mul_pairGcd p j
      have hdd'_int : (genHartogsPairGcd p j : ℤ) * (d' j : ℤ) = (Λ : ℤ) := by
        exact_mod_cast hdd' j
      exact h1.trans (by
        rw [show (genHartogsPairGcd p j : ℤ) * ((genHartogsMatrix p).det * (d' j : ℤ)) =
          ((genHartogsPairGcd p j : ℤ) * (d' j : ℤ)) * (genHartogsMatrix p).det by ring,
          hdd'_int, det_genHartogsMatrix p])
    rw [parkZhangWeight_eq_triangleWeight, hPj_rel, triangleWeight_two_mul_sub_two_sub hm_pos,
      ← hSj_eq, hm_det, show (d' j : ℤ) * Qj - 1 = (d' j : ℤ) * ((Qj - 1) + 1) - 1 by ring]
    exact triangleWeight_mul (det_genHartogsMatrix_pos hp_pos)
      (Nat.one_le_cast.mpr (hd'_pos j)) (Qj - 1)
  have hprod_d' : ∏ j : Fin n, d' j = Λ ^ (n - 1) := by
    apply Nat.mul_left_cancel (Finset.prod_pos fun m _ ↦ genHartogsPairGcd_pos hp_pos m)
    calc Λ * ∏ j : Fin n, d' j
        = ∏ j : Fin n, (genHartogsPairGcd p j * d' j) := Finset.prod_mul_distrib.symm
      _ = Λ ^ n := by simp [hdd']
      _ = Λ * Λ ^ (n - 1) := pow_eq_mul_pow_pred Λ (NeZero.pos n)
  simp_rw [hfac, Finset.prod_mul_distrib]
  have hcast_d' : (∏ j : Fin n, (d' j : ℤ)) = ((Λ : ℤ) ^ (n - 1)) := by exact_mod_cast hprod_d'
  rw [hcast_d', monomialKernelCoeff_def]
private lemma mem_parkZhangBox_of_prod_ne_zero {n : ℕ} {p : Fin n → ℕ} (hp_pos : ∀ i, 0 < p i)
    {α : Fin n → ℕ} (hne : (∏ j : Fin n, parkZhangWeight p j (parkZhangSeq p α j)) ≠ 0) :
    α ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.range ((parkZhangBound p j).toNat + 1)) := by
  have hfac (j : Fin n) :
      2 ≤ parkZhangSeq p α j ∧ parkZhangSeq p α j ≤ 2 * (parkZhangLcm p j : ℤ) := by
    have hj_ne := (Finset.prod_ne_zero_iff.mp hne) j (Finset.mem_univ j)
    rw [parkZhangWeight_def] at hj_ne; split_ifs at hj_ne with h1 h2
    · exact ⟨h1.1, by omega⟩
    · exact ⟨by omega, h2.2⟩
    · exact (hj_ne rfl).elim
  refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_
  have hbound_nn := parkZhangBound_nonneg hp_pos j
  suffices hle : (α j : ℤ) ≤ parkZhangBound p j by omega
  have hpj'_q : (0 : ℚ) < (genHartogsDual p j : ℚ) :=
    Nat.cast_pos.mpr (genHartogsDual_pos hp_pos j)
  rw [parkZhangBound_def]; split_ifs with hj
  · let j_prev : Fin n := ⟨j.1 - 1, (Nat.sub_lt hj zero_lt_one).trans j.2⟩
    have hrec := parkZhangSeq_def p α j; simp only [hj, ↓reduceDIte] at hrec
    have hlo := (hfac j).1; have hhi_prev := (hfac j_prev).2
    have hmul_le : (genHartogsDual p j : ℤ) * (α j : ℤ) ≤
        2 * (parkZhangLcm p j_prev : ℤ) + 2 * (parkZhangLcm p j : ℤ) -
          (genHartogsDual p j : ℤ) - 2 := by dsimp only [j_prev] at hhi_prev ⊢; linarith
    refine Int.le_floor.mpr ?_; rw [le_div_iff₀ hpj'_q, mul_comm]; exact_mod_cast hmul_le
  · have hrec := parkZhangSeq_def p α j; simp only [hj, ↓reduceDIte] at hrec
    have hlo := (hfac j).1
    have hmul_le : (genHartogsDual p j : ℤ) * (α j : ℤ) ≤
        2 * (parkZhangLcm p j : ℤ) - 1 - (genHartogsDual p j : ℤ) := by linarith
    refine Int.le_floor.mpr ?_; rw [le_div_iff₀ hpj'_q, mul_comm]; exact_mod_cast hmul_le
/-- Finite-box numerator sum identity equating the Park–Zhang sum over $0 \le \alpha_j \le N_j$
with $\Lambda^{n - 1}$ times the evaluation of `monomialNumeratorPoly (genHartogsMatrix p)`. -/
theorem sum_parkZhangWeight_eq_aeval_monomialNumeratorPoly {n : ℕ} [NeZero n]
    {p : Fin n → ℕ} (hp_pos : ∀ j, 0 < p j) (t : EuclideanSpace ℂ (Fin n)) :
    (∑ α ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.range ((parkZhangBound p j).toNat + 1)),
      (∏ j : Fin n, (parkZhangWeight p j (parkZhangSeq p α j) : ℂ)) * vecPow t α) =
      ((∏ j : Fin n, genHartogsPairGcd p j : ℕ) : ℂ) ^ (n - 1) *
        MvPolynomial.aeval t (monomialNumeratorPoly (genHartogsMatrix p)) := by
  have hhas1 : HasSum (fun α : Fin n → ℕ ↦
      (∏ j : Fin n, (parkZhangWeight p j (parkZhangSeq p α j) : ℂ)) * vecPow t α)
      (((∏ j : Fin n, genHartogsPairGcd p j : ℕ) : ℂ) ^ (n - 1) *
        MvPolynomial.aeval t (monomialNumeratorPoly (genHartogsMatrix p))) := by
    refine ((hasSum_monomialKernelCoeff_nat (det_genHartogsMatrix_pos hp_pos) t).mul_left
      (((∏ j : Fin n, genHartogsPairGcd p j : ℕ) : ℂ) ^ (n - 1))).congr_fun fun α ↦ ?_
    have hcoeff : ((∏ j : Fin n, genHartogsPairGcd p j : ℕ) : ℂ) ^ (n - 1) *
        (monomialKernelCoeff (genHartogsMatrix p) (fun i ↦ (α i : ℤ)) : ℂ) =
        ∏ j : Fin n, (parkZhangWeight p j (parkZhangSeq p α j) : ℂ) := by
      exact_mod_cast parkZhang_coeff_eq hp_pos α
    rw [← mul_assoc, hcoeff]
  have hhas2 : HasSum (fun α : Fin n → ℕ ↦
      (∏ j : Fin n, (parkZhangWeight p j (parkZhangSeq p α j) : ℂ)) * vecPow t α)
      (∑ α ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.range ((parkZhangBound p j).toNat + 1)),
        (∏ j : Fin n, (parkZhangWeight p j (parkZhangSeq p α j) : ℂ)) * vecPow t α) :=
    hasSum_sum_of_ne_finset_zero fun α hnotMem ↦ by
      have hzero : (∏ j : Fin n, parkZhangWeight p j (parkZhangSeq p α j)) = 0 := by
        by_contra hne; exact hnotMem (mem_parkZhangBox_of_prod_ne_zero hp_pos hne)
      have hzero_c : (∏ j : Fin n, (parkZhangWeight p j (parkZhangSeq p α j) : ℂ)) = 0 := by
        exact_mod_cast hzero
      rw [hzero_c, zero_mul]
  exact hhas2.unique hhas1

end ParkZhangHartogs

end Papers.arxiv_2308_05834
