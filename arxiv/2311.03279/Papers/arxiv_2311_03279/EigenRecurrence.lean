module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He and Lisa Wang,
   "A representation for the Expected Signature of Brownian motion up to the first exit time of
   the planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03279.EigenBasis

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Spectral Recurrence, Generating Series, and Explicit Coefficient Representation

Formalizes the complex spectral decomposition $a_n^\beta = \rho^\beta(a_n) \in V^\beta$ of any
Frobenius coefficient sequence $(a_n)_{n=0}^\infty$ on $T((\mathbb{R}^2))$, proving the
spectral recurrence, support and parity vanishing, scaled-coefficient recurrence, generating series
identity, and explicit diagonal representation.

## Main declarations
- `Papers.arxiv_2311_03279.IsFrobeniusCoeffSeq`, `Papers.arxiv_2311_03279.IsParitySymmetricSeq`,
  `Papers.arxiv_2311_03279.eigenCoeff`, `Papers.arxiv_2311_03279.sum_eigenCoeff_level`,
  `Papers.arxiv_2311_03279.summable_coeff_eigenCoeff`,
  `Papers.arxiv_2311_03279.tsum_coeff_eigenCoeff`.
- `Papers.arxiv_2311_03279.IsEigenRecurrenceSeq`,
  `Papers.arxiv_2311_03279.eigenCoeff_zero_of_ne_zero`,
  `Papers.arxiv_2311_03279.eigenCoeff_one_of_sq_ne_one`,
  `Papers.arxiv_2311_03279.eigenCoeff_recurrence`,
  `Papers.arxiv_2311_03279.eigenRecurrence_eq_zero_of_lt_abs`,
  `Papers.arxiv_2311_03279.eigenCoeff_eq_zero_of_lt_abs`,
  `Papers.arxiv_2311_03279.eigenCoeff_eq_zero_of_odd`.
- `Papers.arxiv_2311_03279.uKernel`, `Papers.arxiv_2311_03279.uKernelInv`,
  `Papers.arxiv_2311_03279.uKernelW`, `Papers.arxiv_2311_03279.uKernelInvW`,
  `Papers.arxiv_2311_03279.scaledCoeff`, `Papers.arxiv_2311_03279.eq_scaledCoeff_of_abs_le`,
  `Papers.arxiv_2311_03279.scaledCoeff_recurrence`.
- `Papers.arxiv_2311_03279.genSeriesB`, `Papers.arxiv_2311_03279.genPosDiagB`,
  `Papers.arxiv_2311_03279.genNegDiagB`, `Papers.arxiv_2311_03279.genSeriesB_eq`,
  `Papers.arxiv_2311_03279.stepFactor`, `Papers.arxiv_2311_03279.scaledCoeff_eq_sum_diag`,
  `Papers.arxiv_2311_03279.scaledCoeff_eigenCoeff_eq_sum_diag`.

## Source correspondence
- `main.tex` (`arXiv:2311.03279v1`, Section 3):
  - Lemma 3.4: `IsFrobeniusCoeffSeq`.
  - Spectral decomposition (Lemma 3.6): `eigenCoeff`,
    `homogeneousProj_eigenCoeff_eq_zero_of_lt`, `homogeneousProj_eigenCoeff_eq_zero_of_abs_gt`,
    `sum_eigenCoeff_level`, `summable_coeff_eigenCoeff`, `tsum_coeff_eigenCoeff`.
  - Lemma 3.6: `IsEigenRecurrenceSeq`, `eigenCoeff_zero_of_ne_zero`,
    `eigenCoeff_one_of_sq_ne_one`, `eigenCoeff_recurrence`, `isEigenRecurrenceSeq_eigenCoeff`.
  - Corollary 3.7, Lemma 3.8: `eigenRecurrence_eq_zero_of_lt_abs`,
    `eigenCoeff_eq_zero_of_lt_abs`, `IsParitySymmetricSeq`, `eigenCoeff_eq_zero_of_odd`.
  - Lemma 3.9, Lemma 3.12: `uKernel`, `uKernelInv`, `uKernelW`, `uKernelInvW`, `scaledCoeff`,
    `scaledCoeff_recurrence`, `genSeriesB`, `genSeriesB_eq`, `stepFactor`,
    `scaledCoeff_eq_sum_diag`.
-/

@[expose] public section
noncomputable section
open TauCeti

namespace Papers.arxiv_2311_03279

private lemma coeff_sub_c (w : FreeMonoid (Fin 2)) (a b : ComplexTensorSeries) :
    WordSeries.coeff w (a - b) = WordSeries.coeff w a - WordSeries.coeff w b := by
  rw [sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg, ← sub_eq_add_neg]

private lemma coeff_sum_finset {α : Type*} (s : Finset α)
    (f : α → ComplexTensorSeries) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, WordSeries.coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, WordSeries.coeff_add, ih]

private lemma ofRealSeries_smul (r : ℝ) (x : RealTensorSeries) :
    ofRealSeries (r • x) = (r : ℂ) • ofRealSeries x := by
  ext w; rw [coeff_ofRealSeries, WordSeries.coeff_smul, WordSeries.coeff_smul, coeff_ofRealSeries,
    smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

private lemma smul_eq_zero_right {c : ℂ} {x : ComplexTensorSeries} (hc : c ≠ 0)
    (h : c • x = 0) : x = 0 := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (fun y : ComplexTensorSeries ↦ c⁻¹ • y) h

private lemma lt_abs_of_not_mem_Icc {N : ℕ} {β : ℤ} (h : β ∉ Finset.Icc (-(N : ℤ)) N) :
    (N : ℤ) < |β| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at h; rw [lt_abs]
  rcases h with h1 | h2 <;> [right; left] <;> omega

private lemma natAbs_le_of_mem_Icc {N : ℕ} {β : ℤ} (h : β ∈ Finset.Icc (-(N : ℤ)) N) :
    β.natAbs ≤ N := by
  have := abs_le.mpr (Finset.mem_Icc.mp h); rw [Int.abs_eq_natAbs] at this; omega

private lemma mem_Icc_of_natAbs_le {N : ℕ} {β : ℤ} (h : β.natAbs ≤ N) :
    β ∈ Finset.Icc (-(N : ℤ)) N :=
  Finset.mem_Icc.mpr (abs_le.mp (by rw [Int.abs_eq_natAbs]; omega))

private lemma mem_mulAntidiagonal_len {u : FreeMonoid (Fin 2)}
    {p : FreeMonoid (Fin 2) × FreeMonoid (Fin 2)} (hp : p ∈ Finset.mulAntidiagonal u) :
    p.1.toList.length + p.2.toList.length = u.toList.length := by
  simpa [FreeMonoid.toList_mul, List.length_append] using
    congrArg (fun x : FreeMonoid (Fin 2) ↦ x.toList.length) (Finset.mem_mulAntidiagonal.mp hp)

private lemma even_natAbs_sub (β : ℤ) : Even ((β.natAbs : ℤ) - β) := by
  rcases le_or_gt 0 β with hβ | hβ
  · rw [Int.natAbs_of_nonneg hβ, sub_self]; exact ⟨0, rfl⟩
  · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hβ)]; exact ⟨-β, by ring⟩

private lemma coeff_basis1_eq_zero_of_length_ne_one (c₁ c₂ : ℂ) (u : FreeMonoid (Fin 2))
    (hu : u.toList.length ≠ 1) : WordSeries.coeff u (c₁ • e1C + c₂ • e2C) = 0 := by
  classical
  have hne : ∀ j : Fin 2, u ≠ FreeMonoid.of j := fun j heq ↦ hu (by rw [heq]; rfl)
  simp [e1C_def, e2C_def, hne 0, hne 1]

private lemma coeff_v1_eq_zero_of_length_ne_one (u : FreeMonoid (Fin 2))
    (hu : u.toList.length ≠ 1) : WordSeries.coeff u v1 = 0 := by
  simpa [v1_def] using coeff_basis1_eq_zero_of_length_ne_one Complex.I 1 u hu

private lemma coeff_v2_eq_zero_of_length_ne_one (u : FreeMonoid (Fin 2))
    (hu : u.toList.length ≠ 1) : WordSeries.coeff u v2 = 0 := by
  simpa [v2_def] using coeff_basis1_eq_zero_of_length_ne_one (-Complex.I) 1 u hu

private lemma coeff_qTensor_eq_zero_of_length_ne_two (u : FreeMonoid (Fin 2))
    (hu : u.toList.length ≠ 2) : WordSeries.coeff u qTensor = 0 := by
  rw [qTensor_def, WordSeries.coeff_smul, WordSeries.coeff_add, WordSeries.coeff_mul,
    WordSeries.coeff_mul]
  have hz : ∀ a b : ComplexTensorSeries, (∀ x, x.toList.length ≠ 1 → WordSeries.coeff x a = 0) →
      (∀ x, x.toList.length ≠ 1 → WordSeries.coeff x b = 0) →
      ∑ p ∈ Finset.mulAntidiagonal u, WordSeries.coeff p.1 a * WordSeries.coeff p.2 b = 0 :=
    fun a b ha hb ↦ Finset.sum_eq_zero fun p hp ↦ by
      have hl := mem_mulAntidiagonal_len hp
      by_cases h1 : p.1.toList.length = 1; · rw [hb p.2 (by omega), mul_zero]
      · rw [ha p.1 h1, zero_mul]
  simp [hz v1 v2 coeff_v1_eq_zero_of_length_ne_one coeff_v2_eq_zero_of_length_ne_one,
    hz v2 v1 coeff_v2_eq_zero_of_length_ne_one coeff_v1_eq_zero_of_length_ne_one]

private lemma scaleSeries_X (w : ℂ) (j : Fin 2) :
    scaleSeries w (WordSeries.X j : ComplexTensorSeries) = w • WordSeries.X j := by
  classical
  ext u; rw [coeff_scaleSeries, WordSeries.coeff_smul, WordSeries.coeff_X, smul_eq_mul]
  by_cases hu : u = FreeMonoid.of j <;> simp [hu]

private lemma scaleSeries_v1 (w : ℂ) : scaleSeries w v1 = w • v1 := by
  rw [v1_def, map_add, map_smul, e1C_def, e2C_def, scaleSeries_X, scaleSeries_X]
  simp only [smul_add, smul_comm w Complex.I]

private lemma scaleSeries_v2 (w : ℂ) : scaleSeries w v2 = w • v2 := by
  rw [v2_def, map_add, map_smul, e1C_def, e2C_def, scaleSeries_X, scaleSeries_X]
  simp only [smul_add, smul_comm w (-Complex.I)]

private lemma scaleSeries_qTensor (w : ℂ) : scaleSeries w qTensor = (w ^ 2) • qTensor := by
  rw [qTensor_def, map_smul, map_add, map_mul, map_mul, scaleSeries_v1, scaleSeries_v2]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]; congr 1; ring

private lemma eq_coeff_of_sum_pow_eq {K : ℕ} {c₁ c₂ : ℕ → ℂ}
    (h : ∀ w : ℂ, ∑ m ∈ Finset.range K, c₁ m * w ^ m = ∑ m ∈ Finset.range K, c₂ m * w ^ m)
    {n : ℕ} (hn : n < K) : c₁ n = c₂ n := by
  let p₁ : Polynomial ℂ := ∑ m ∈ Finset.range K, Polynomial.monomial m (c₁ m)
  let p₂ : Polynomial ℂ := ∑ m ∈ Finset.range K, Polynomial.monomial m (c₂ m)
  have hp : p₁ = p₂ := Polynomial.funext fun w ↦ by
    simpa only [p₁, p₂, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using h w
  have hcn := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) hp
  have hsum : ∀ c : ℕ → ℂ, (∑ m ∈ Finset.range K, Polynomial.monomial m (c m)).coeff n = c n :=
    fun c ↦ by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [Polynomial.coeff_monomial, hmn.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
  simpa only [p₁, p₂, hsum] using hcn

/-! ### 1. Frobenius Coefficient System, Parity Symmetry, and Spectral Components -/

/-- Predicate characterizing a sequence $(a_n)_{n=0}^\infty$ in $T((\mathbb{R}^2))$ satisfying the
degree-vanishing condition and Frobenius recurrence equations of the polar Lyons–Ni ODE. -/
def IsFrobeniusCoeffSeq (a : ℕ → RealTensorSeries) : Prop :=
  (∀ i n : ℕ, i < n → WordSeries.homogeneousProj ℝ (Fin 2) i (a n) = 0) ∧
    rotDeriv ℝ (rotDeriv ℝ (a 0)) = 0 ∧
    a 1 + rotDeriv ℝ (rotDeriv ℝ (a 1)) = -(2 : ℝ) • (e2R * rotDeriv ℝ (a 0)) ∧
    ∀ n : ℕ, 2 ≤ n → ((n : ℝ) ^ 2) • a n + rotDeriv ℝ (rotDeriv ℝ (a n)) =
      -isoTensorR * a (n - 2) -
        (2 : ℝ) • (((n : ℝ) - 1) • (e1R * a (n - 1)) + e2R * rotDeriv ℝ (a (n - 1)))

theorem isFrobeniusCoeffSeq_def (a : ℕ → RealTensorSeries) : IsFrobeniusCoeffSeq a =
    ((∀ i n : ℕ, i < n → WordSeries.homogeneousProj ℝ (Fin 2) i (a n) = 0) ∧
      rotDeriv ℝ (rotDeriv ℝ (a 0)) = 0 ∧
      a 1 + rotDeriv ℝ (rotDeriv ℝ (a 1)) = -(2 : ℝ) • (e2R * rotDeriv ℝ (a 0)) ∧
      ∀ n : ℕ, 2 ≤ n → ((n : ℝ) ^ 2) • a n + rotDeriv ℝ (rotDeriv ℝ (a n)) =
        -isoTensorR * a (n - 2) -
          (2 : ℝ) • (((n : ℝ) - 1) • (e1R * a (n - 1)) + e2R * rotDeriv ℝ (a (n - 1)))) := rfl

@[simp, grind =] theorem isFrobeniusCoeffSeq_iff (a : ℕ → RealTensorSeries) :
    IsFrobeniusCoeffSeq a ↔
      (∀ i n : ℕ, i < n → WordSeries.homogeneousProj ℝ (Fin 2) i (a n) = 0) ∧
      rotDeriv ℝ (rotDeriv ℝ (a 0)) = 0 ∧
      a 1 + rotDeriv ℝ (rotDeriv ℝ (a 1)) = -(2 : ℝ) • (e2R * rotDeriv ℝ (a 0)) ∧
      ∀ n : ℕ, 2 ≤ n → ((n : ℝ) ^ 2) • a n + rotDeriv ℝ (rotDeriv ℝ (a n)) =
        -isoTensorR * a (n - 2) -
          (2 : ℝ) • (((n : ℝ) - 1) • (e1R * a (n - 1)) + e2R * rotDeriv ℝ (a (n - 1))) :=
  Iff.rfl

/-- Predicate characterizing a sequence $(a_n)_{n=0}^\infty$ in $T((\mathbb{R}^2))$ satisfying the
central-inversion parity symmetry $\mathbf{A}[a_n] = (-1)^n a_n$ for $A = -I_2$. -/
def IsParitySymmetricSeq (a : ℕ → RealTensorSeries) : Prop :=
  ∀ n : ℕ, tensorExtend (-1 : Matrix (Fin 2) (Fin 2) ℝ) (a n) = ((-1 : ℝ) ^ n) • a n

theorem isParitySymmetricSeq_def (a : ℕ → RealTensorSeries) : IsParitySymmetricSeq a =
    (∀ n : ℕ, tensorExtend (-1 : Matrix (Fin 2) (Fin 2) ℝ) (a n) = ((-1 : ℝ) ^ n) • a n) := rfl

@[simp, grind =] theorem isParitySymmetricSeq_iff (a : ℕ → RealTensorSeries) :
    IsParitySymmetricSeq a ↔
      ∀ n : ℕ, tensorExtend (-1 : Matrix (Fin 2) (Fin 2) ℝ) (a n) = ((-1 : ℝ) ^ n) • a n :=
  Iff.rfl

/-- The $\beta\mathrm{i}$-eigenspace component $a_n^\beta = \rho^\beta(a_n) \in V^\beta$ of the
complexified Frobenius coefficient $a_n$. -/
def eigenCoeff (a : ℕ → RealTensorSeries) (n : ℕ) (β : ℤ) : ComplexTensorSeries :=
  eigProj β (ofRealSeries (a n))

theorem eigenCoeff_def (a : ℕ → RealTensorSeries) (n : ℕ) (β : ℤ) :
    eigenCoeff a n β = eigProj β (ofRealSeries (a n)) := rfl

@[simp] theorem eigProj_eigenCoeff (a : ℕ → RealTensorSeries) (n : ℕ) (α β : ℤ) :
    eigProj α (eigenCoeff a n β) = if α = β then eigenCoeff a n β else 0 := by
  rw [eigenCoeff_def, eigProj_eigProj]

/-- First-order eigenvalue equation $f(a_n^\beta) = \beta\mathrm{i}\, a_n^\beta$. -/
theorem rotDeriv_eigenCoeff (a : ℕ → RealTensorSeries) (n : ℕ) (β : ℤ) :
    rotDeriv ℂ (eigenCoeff a n β) = ((β : ℂ) * Complex.I) • eigenCoeff a n β :=
  rotDeriv_eigProj β (ofRealSeries (a n))

/-- Second-order eigenvalue equation $f^2(a_n^\beta) = -\beta^2 a_n^\beta$. -/
theorem rotDeriv_sq_eigenCoeff (a : ℕ → RealTensorSeries) (n : ℕ) (β : ℤ) :
    rotDeriv ℂ (rotDeriv ℂ (eigenCoeff a n β)) = (-((β : ℂ) ^ 2)) • eigenCoeff a n β :=
  rotDeriv_sq_eigProj β (ofRealSeries (a n))

/-- Under `IsFrobeniusCoeffSeq a`, every spectral component $a_n^\beta$ vanishes in homogeneous
degrees $i < n$. -/
theorem homogeneousProj_eigenCoeff_eq_zero_of_lt {a : ℕ → RealTensorSeries}
    (ha : IsFrobeniusCoeffSeq a) {i n : ℕ} (h : i < n) (β : ℤ) :
    WordSeries.homogeneousProj ℂ (Fin 2) i (eigenCoeff a n β) = 0 := by
  rw [eigenCoeff_def, ← levelEigProj_def, levelEigProj_comm, ← ofRealSeries_homogeneousProj,
    ha.1 i n h, map_zero, map_zero]

/-- At homogeneous degree $N$, every spectral component $a_n^\beta$ with $|\beta| > N$ vanishes. -/
theorem homogeneousProj_eigenCoeff_eq_zero_of_abs_gt (a : ℕ → RealTensorSeries) (n : ℕ)
    {N : ℕ} {β : ℤ} (h : (N : ℤ) < |β|) :
    WordSeries.homogeneousProj ℂ (Fin 2) N (eigenCoeff a n β) = 0 :=
  levelEigProj_eq_zero_of_lt_abs h (ofRealSeries (a n))

/-- Levelwise finite spectral decomposition $\rho_N[a_n] = \sum_{\beta = -N}^{N} \rho_N[a_n^\beta]$.
-/
theorem sum_eigenCoeff_level (a : ℕ → RealTensorSeries) (N n : ℕ) :
    ∑ β ∈ Finset.Icc (-(N : ℤ)) N, WordSeries.homogeneousProj ℂ (Fin 2) N (eigenCoeff a n β) =
      WordSeries.homogeneousProj ℂ (Fin 2) N (ofRealSeries (a n)) :=
  sum_levelEigProj_eq_homogeneousProj N (ofRealSeries (a n))

private lemma coeff_eigenCoeff_eq_zero_of_abs_gt (a : ℕ → RealTensorSeries) (n : ℕ)
    {w : FreeMonoid (Fin 2)} {β : ℤ} (h : (w.toList.length : ℤ) < |β|) :
    WordSeries.coeff w (eigenCoeff a n β) = 0 := by
  have hp := congrArg (WordSeries.coeff w) (homogeneousProj_eigenCoeff_eq_zero_of_abs_gt a n h)
  rwa [WordSeries.coeff_homogeneousProj, ite_eq_left rfl, WordSeries.coeff_zero] at hp

/-- For each word $w$, the spectral coefficients of `eigenCoeff a n β` have finite support and are
summable over $\beta \in \mathbb{Z}$. -/
theorem summable_coeff_eigenCoeff (a : ℕ → RealTensorSeries) (n : ℕ) (w : FreeMonoid (Fin 2)) :
    Summable fun β : ℤ ↦ WordSeries.coeff w (eigenCoeff a n β) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(w.toList.length : ℤ)) w.toList.length)
    fun _ hβ ↦ coeff_eigenCoeff_eq_zero_of_abs_gt a n (lt_abs_of_not_mem_Icc hβ)

/-- Coordinatewise infinite spectral expansion
$\sum_{\beta \in \mathbb{Z}} \mathrm{coeff}_w(a_n^\beta) = \mathrm{coeff}_w(a_n)$. -/
theorem tsum_coeff_eigenCoeff (a : ℕ → RealTensorSeries) (n : ℕ) (w : FreeMonoid (Fin 2)) :
    (∑' β : ℤ, WordSeries.coeff w (eigenCoeff a n β)) =
      WordSeries.coeff w (ofRealSeries (a n)) := by
  rw [tsum_eq_sum (s := Finset.Icc (-(w.toList.length : ℤ)) w.toList.length)
    (fun _ hβ ↦ coeff_eigenCoeff_eq_zero_of_abs_gt a n (lt_abs_of_not_mem_Icc hβ))]
  have hlevel := congrArg (WordSeries.coeff w) (sum_eigenCoeff_level a w.toList.length n)
  rw [coeff_sum_finset, WordSeries.coeff_homogeneousProj, ite_eq_left rfl] at hlevel
  exact (Finset.sum_congr rfl fun _ _ ↦ by
    rw [WordSeries.coeff_homogeneousProj, ite_eq_left rfl]).symm.trans hlevel

/-! ### 2. Spectral Recurrence, Support Bounds, and Parity Vanishing -/

/-- Spectral projection commutes with `rotDeriv ℂ` as multiplication by $\beta\mathrm{i}$. -/
theorem eigProj_rotDeriv (β : ℤ) (a : ComplexTensorSeries) :
    eigProj β (rotDeriv ℂ a) = ((β : ℂ) * Complex.I) • eigProj β a := by
  refine ext_homogeneousProj fun i ↦ ?_
  rw [← levelEigProj_def, levelEigProj_comm, rotDeriv_homogeneousProj,
    ← sum_levelEigProj_eq_homogeneousProj i a, map_sum, map_sum, map_smul, ← levelEigProj_def]
  have hterm : ∀ γ : ℤ, eigProj β (rotDeriv ℂ (levelEigProj i γ a)) =
      if β = γ then ((γ : ℂ) * Complex.I) • levelEigProj i γ a else 0 := fun γ ↦ by
    rw [levelEigProj_def, ← rotDeriv_homogeneousProj, rotDeriv_eigProj, map_smul, map_smul,
      ← levelEigProj_comm, levelEigProj_def, eigProj_eigProj]; split_ifs <;> simp
  simp_rw [hterm]
  by_cases hmem : β ∈ Finset.Icc (-(i : ℤ)) i
  · rw [Finset.sum_eq_single β (fun _ _ hγ ↦ ite_eq_right (Ne.symm hγ))
      (fun hnot ↦ (hnot hmem).elim), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right (fun h : β = γ ↦ hmem (h ▸ hγ)),
      levelEigProj_eq_zero_of_lt_abs (lt_abs_of_not_mem_Icc hmem), smul_zero]

/-- Second-order commutation identity $\rho^\beta(f^2(a)) = -\beta^2 \rho^\beta(a)$. -/
theorem eigProj_rotDeriv_sq (β : ℤ) (a : ComplexTensorSeries) :
    eigProj β (rotDeriv ℂ (rotDeriv ℂ a)) = (-((β : ℂ) ^ 2)) • eigProj β a := by
  rw [eigProj_rotDeriv, eigProj_rotDeriv, smul_smul]; congr 1
  linear_combination ((β : ℂ) ^ 2) * Complex.I_sq

/-- If $y \in V^k$ (i.e., $\rho^k(y) = y$), then $\rho^\beta(x \otimes y) =
\rho^{\beta - k}(x) \otimes y$ for every $x \in T((\mathbb{C}^2))$ and $\beta \in \mathbb{Z}$. -/
theorem eigProj_mul_of_eigProj_eq {k : ℤ} {y : ComplexTensorSeries} (hy : eigProj k y = y)
    (β : ℤ) (x : ComplexTensorSeries) : eigProj β (x * y) = eigProj (β - k) x * y := by
  refine ext_homogeneousProj fun N ↦ ?_
  rw [← levelEigProj_def, levelEigProj_mul_eq_sum, homogeneousProj_mul_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprojY : ∀ γ : ℤ, levelEigProj (N - j) (β - γ) y =
      if γ = β - k then WordSeries.homogeneousProj ℂ (Fin 2) (N - j) y else 0 := fun γ ↦ by
    rw [levelEigProj_def, ← hy, eigProj_eigProj]
    by_cases hγ : γ = β - k <;> simp [hγ, hy, show β - γ = k ↔ γ = β - k by omega]
  simp_rw [hprojY, mul_ite, mul_zero]
  by_cases hmem : β - k ∈ Finset.Icc (-(j : ℤ)) j
  · rw [Finset.sum_eq_single (β - k) (fun _ _ hγ ↦ ite_eq_right hγ)
      (fun hnot ↦ (hnot hmem).elim), ite_eq_left rfl, levelEigProj_def]
  · rw [Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right (fun h : γ = β - k ↦ hmem (h ▸ hγ)),
      ← levelEigProj_def, levelEigProj_eq_zero_of_lt_abs (lt_abs_of_not_mem_Icc hmem), zero_mul]

/-- Predicate characterizing a doubly indexed family $(A_n^\beta)_{n \in \mathbb{N}, \beta \in
\mathbb{Z}}$ in $T((\mathbb{C}^2))$ satisfying the spectral recurrence system. -/
def IsEigenRecurrenceSeq (A : ℕ → ℤ → ComplexTensorSeries) : Prop :=
  (∀ β : ℤ, β ≠ 0 → A 0 β = 0) ∧ (∀ β : ℤ, β ^ 2 ≠ 1 → A 1 β = 0) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ β : ℤ, ((n : ℂ) ^ 2 - (β : ℂ) ^ 2) • A n β =
      -qTensor * A (n - 2) β + (((n : ℂ) - (β : ℂ)) * Complex.I) • (v1 * A (n - 1) (β - 1)) -
        (((n : ℂ) + (β : ℂ)) * Complex.I) • (v2 * A (n - 1) (β + 1))

theorem isEigenRecurrenceSeq_def (A : ℕ → ℤ → ComplexTensorSeries) : IsEigenRecurrenceSeq A =
    ((∀ β : ℤ, β ≠ 0 → A 0 β = 0) ∧ (∀ β : ℤ, β ^ 2 ≠ 1 → A 1 β = 0) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ β : ℤ, ((n : ℂ) ^ 2 - (β : ℂ) ^ 2) • A n β =
        -qTensor * A (n - 2) β + (((n : ℂ) - (β : ℂ)) * Complex.I) • (v1 * A (n - 1) (β - 1)) -
          (((n : ℂ) + (β : ℂ)) * Complex.I) • (v2 * A (n - 1) (β + 1))) := rfl

@[simp, grind =] theorem isEigenRecurrenceSeq_iff (A : ℕ → ℤ → ComplexTensorSeries) :
    IsEigenRecurrenceSeq A ↔ (∀ β : ℤ, β ≠ 0 → A 0 β = 0) ∧ (∀ β : ℤ, β ^ 2 ≠ 1 → A 1 β = 0) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ β : ℤ, ((n : ℂ) ^ 2 - (β : ℂ) ^ 2) • A n β =
        -qTensor * A (n - 2) β + (((n : ℂ) - (β : ℂ)) * Complex.I) • (v1 * A (n - 1) (β - 1)) -
          (((n : ℂ) + (β : ℂ)) * Complex.I) • (v2 * A (n - 1) (β + 1)) := Iff.rfl

/-- Under `IsFrobeniusCoeffSeq a`, the zeroth spectral component $a_0^\beta$ vanishes for every
$\beta \neq 0$. -/
theorem eigenCoeff_zero_of_ne_zero {a : ℕ → RealTensorSeries} (ha : IsFrobeniusCoeffSeq a)
    {β : ℤ} (hβ : β ≠ 0) : eigenCoeff a 0 β = 0 := by
  have h0 := congrArg (fun x : RealTensorSeries ↦ eigProj β (ofRealSeries x)) ha.2.1
  rw [← rotDeriv_ofReal, ← rotDeriv_ofReal, eigProj_rotDeriv_sq, map_zero, map_zero] at h0
  exact smul_eq_zero_right (neg_ne_zero.mpr (pow_ne_zero 2 (Int.cast_ne_zero.mpr hβ))) h0

/-- Under `IsFrobeniusCoeffSeq a`, the first spectral component $a_1^\beta$ vanishes whenever
$\beta^2 \neq 1$. -/
theorem eigenCoeff_one_of_sq_ne_one {a : ℕ → RealTensorSeries} (ha : IsFrobeniusCoeffSeq a)
    {β : ℤ} (hβ : β ^ 2 ≠ 1) : eigenCoeff a 1 β = 0 := by
  have h1 := congrArg (fun x : RealTensorSeries ↦ eigProj β (ofRealSeries x)) ha.2.2.1
  have hrhs0 : ∀ γ : ℤ, eigProj γ (rotDeriv ℂ (ofRealSeries (a 0))) = 0 := fun γ ↦ by
    rw [eigProj_rotDeriv]; by_cases hγ : γ = 0; · simp [hγ]
    · rw [← eigenCoeff_def, eigenCoeff_zero_of_ne_zero ha hγ, smul_zero]
  have hrhs : eigProj β (ofRealSeries (-(2 : ℝ) • (e2R * rotDeriv ℝ (a 0)))) = 0 := by
    rw [ofRealSeries_smul, map_mul, ofRealSeries_e2R, ← rotDeriv_ofReal, e2C_eq_v1_v2,
      smul_mul_assoc, add_mul, map_smul, map_smul, map_add, eigProj_v1_mul, eigProj_v2_mul,
      hrhs0, hrhs0]; simp
  rw [hrhs, map_add, map_add, ← rotDeriv_ofReal, ← rotDeriv_ofReal, eigProj_rotDeriv_sq,
    ← eigenCoeff_def] at h1
  have hc : (1 : ℂ) - (β : ℂ) ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - (β : ℂ) ^ 2 = ((1 - β ^ 2 : ℤ) : ℂ) by push_cast; ring]
    exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hβ))
  exact smul_eq_zero_right hc (by rw [sub_smul, one_smul, sub_eq_add_neg, ← neg_smul]; exact h1)

/-- Spectral recurrence for $a_n^\beta$ ($n \ge 2$) derived from `IsFrobeniusCoeffSeq a`. -/
theorem eigenCoeff_recurrence {a : ℕ → RealTensorSeries} (ha : IsFrobeniusCoeffSeq a)
    {n : ℕ} (hn : 2 ≤ n) (β : ℤ) :
    ((n : ℂ) ^ 2 - (β : ℂ) ^ 2) • eigenCoeff a n β = -qTensor * eigenCoeff a (n - 2) β +
      (((n : ℂ) - (β : ℂ)) * Complex.I) • (v1 * eigenCoeff a (n - 1) (β - 1)) -
      (((n : ℂ) + (β : ℂ)) * Complex.I) • (v2 * eigenCoeff a (n - 1) (β + 1)) := by
  have heq := congrArg (fun x : RealTensorSeries ↦ eigProj β (ofRealSeries x)) (ha.2.2.2 n hn)
  have hlhs : eigProj β (ofRealSeries (((n : ℝ) ^ 2) • a n + rotDeriv ℝ (rotDeriv ℝ (a n)))) =
      ((n : ℂ) ^ 2 - (β : ℂ) ^ 2) • eigenCoeff a n β := by
    rw [map_add, ofRealSeries_smul, ← rotDeriv_ofReal, ← rotDeriv_ofReal, map_add, map_smul,
      eigProj_rotDeriv_sq, ← eigenCoeff_def, sub_smul, sub_eq_add_neg, ← neg_smul]; simp
  have hq : eigProj β (ofRealSeries (-isoTensorR * a (n - 2))) =
      -qTensor * eigenCoeff a (n - 2) β := by
    rw [map_mul, map_neg, ofRealSeries_isoTensorR, isoTensorC_eq_qTensor, neg_mul, map_neg,
      eigProj_qTensor_mul, ← eigenCoeff_def, neg_mul]
  set x : ComplexTensorSeries := ofRealSeries (a (n - 1))
  have hof : ofRealSeries
      ((2 : ℝ) • (((n : ℝ) - 1) • (e1R * a (n - 1)) + e2R * rotDeriv ℝ (a (n - 1)))) =
      (-(((n : ℂ) - 1) * Complex.I)) • (v1 * x - v2 * x) +
        (v1 * rotDeriv ℂ x + v2 * rotDeriv ℂ x) := by
    rw [ofRealSeries_smul, map_add, ofRealSeries_smul, map_mul, map_mul, ofRealSeries_e1R,
      ofRealSeries_e2R, ← rotDeriv_ofReal, e1C_eq_v1_v2, e2C_eq_v1_v2]
    simp only [smul_mul_assoc, sub_mul, add_mul, smul_add, smul_smul, x]; push_cast; congr 1
    · congr 1; ring
    · rw [show ((2 : ℂ) * ((1 : ℂ) / 2)) = 1 by ring, one_smul, one_smul]
  have hlin : eigProj β (ofRealSeries ((2 : ℝ) •
        (((n : ℝ) - 1) • (e1R * a (n - 1)) + e2R * rotDeriv ℝ (a (n - 1))))) =
      (-(((n : ℂ) - (β : ℂ)) * Complex.I)) • (v1 * eigenCoeff a (n - 1) (β - 1)) +
        (((n : ℂ) + (β : ℂ)) * Complex.I) • (v2 * eigenCoeff a (n - 1) (β + 1)) := by
    rw [hof, map_add, map_smul, map_sub, map_add, eigProj_v1_mul, eigProj_v2_mul, eigProj_v1_mul,
      eigProj_v2_mul, eigProj_rotDeriv, eigProj_rotDeriv, mul_smul_comm, mul_smul_comm,
      ← eigenCoeff_def, ← eigenCoeff_def,
      show (((β - 1 : ℤ) : ℂ) * Complex.I) = (((β : ℂ) - 1) * Complex.I) by push_cast; ring,
      show (((β + 1 : ℤ) : ℂ) * Complex.I) = (((β : ℂ) + 1) * Complex.I) by push_cast; ring]
    ext w; simp only [WordSeries.coeff_add, coeff_sub_c, WordSeries.coeff_smul, smul_eq_mul]; ring
  rw [hlhs, map_sub, map_sub, hq, hlin] at heq; rw [heq]
  ext w; simp only [WordSeries.coeff_add, coeff_sub_c, WordSeries.coeff_smul, smul_eq_mul]; ring

/-- The spectral components `eigenCoeff a` of any Frobenius coefficient sequence satisfy
`IsEigenRecurrenceSeq`. -/
theorem isEigenRecurrenceSeq_eigenCoeff {a : ℕ → RealTensorSeries} (ha : IsFrobeniusCoeffSeq a) :
    IsEigenRecurrenceSeq (eigenCoeff a) :=
  ⟨fun _ hβ ↦ eigenCoeff_zero_of_ne_zero ha hβ, fun _ hβ ↦ eigenCoeff_one_of_sq_ne_one ha hβ,
    fun _ hn β ↦ eigenCoeff_recurrence ha hn β⟩

private lemma eigenRecurrence_step_eq_zero {A : ℕ → ℤ → ComplexTensorSeries}
    (hA : IsEigenRecurrenceSeq A) {m : ℕ} {β : ℤ} (hc : (((m + 2 : ℕ) : ℤ) ^ 2 - β ^ 2) ≠ 0)
    (h0 : A m β = 0) (hm : A (m + 1) (β - 1) = 0) (hp : A (m + 1) (β + 1) = 0) :
    A (m + 2) β = 0 := by
  have hrec := hA.2.2 (m + 2) (by omega) β
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, h0, hm, hp, mul_zero,
    smul_zero, add_zero, sub_zero] at hrec
  refine smul_eq_zero_right ?_ hrec
  rw [show (((m + 2 : ℕ) : ℂ) ^ 2 - (β : ℂ) ^ 2) =
    ((((m + 2 : ℕ) : ℤ) ^ 2 - β ^ 2 : ℤ) : ℂ) by push_cast; ring]
  exact Int.cast_ne_zero.mpr hc

/-- Any sequence satisfying `IsEigenRecurrenceSeq` vanishes whenever $n < |\beta|$. -/
theorem eigenRecurrence_eq_zero_of_lt_abs {A : ℕ → ℤ → ComplexTensorSeries}
    (hA : IsEigenRecurrenceSeq A) : ∀ {n : ℕ} {β : ℤ}, (n : ℤ) < |β| → A n β = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β hlt; match n with
    | 0 => exact hA.1 β (fun h0 ↦ by simp [h0] at hlt)
    | 1 =>
      exact hA.2.1 β fun h1 ↦ by
        have : |β| ^ 2 = 1 := by simpa [sq_abs] using h1
        have : (1 : ℤ) < |β| := hlt; nlinarith [sq_nonneg (|β| - 1)]
    | m + 2 =>
      refine eigenRecurrence_step_eq_zero hA ?_ (ih m (by omega) (by omega))
        (ih (m + 1) (by omega) (by rw [lt_abs] at hlt ⊢; rcases hlt with h | h <;>
          [left; right] <;> omega))
        (ih (m + 1) (by omega) (by rw [lt_abs] at hlt ⊢; rcases hlt with h | h <;>
          [left; right] <;> omega))
      have hsq : (((m + 2 : ℕ) : ℤ) ^ 2) < |β| ^ 2 := by nlinarith
      rw [sq_abs] at hsq; omega

/-- Under `IsFrobeniusCoeffSeq a`, every spectral component $a_n^\beta$ vanishes whenever
$n < |\beta|$. -/
theorem eigenCoeff_eq_zero_of_lt_abs {a : ℕ → RealTensorSeries} (ha : IsFrobeniusCoeffSeq a)
    {n : ℕ} {β : ℤ} (hlt : (n : ℤ) < |β|) : eigenCoeff a n β = 0 :=
  eigenRecurrence_eq_zero_of_lt_abs (isEigenRecurrenceSeq_eigenCoeff ha) hlt

/-- Any sequence satisfying `IsEigenRecurrenceSeq` vanishes whenever $n - \beta$ is not even. -/
theorem eigenRecurrence_eq_zero_of_not_even {A : ℕ → ℤ → ComplexTensorSeries}
    (hA : IsEigenRecurrenceSeq A) : ∀ {n : ℕ} {β : ℤ}, ¬ Even ((n : ℤ) - β) → A n β = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β hodd; match n with
    | 0 => exact hA.1 β fun h0 ↦ hodd (by rw [h0, Nat.cast_zero, sub_zero]; exact ⟨0, rfl⟩)
    | 1 =>
      exact hA.2.1 β fun h1 ↦ by
        rcases sq_eq_one_iff.mp h1 with rfl | rfl <;> [exact hodd ⟨0, by norm_num⟩;
          exact hodd ⟨1, by norm_num⟩]
    | m + 2 =>
      refine eigenRecurrence_step_eq_zero hA (fun h0 ↦ ?_)
        (ih m (by omega) (fun ⟨k, hk⟩ ↦ hodd ⟨k + 1, by push_cast; omega⟩))
        (ih (m + 1) (by omega) (fun ⟨k, hk⟩ ↦ hodd ⟨k, by push_cast at hk ⊢; omega⟩))
        (ih (m + 1) (by omega) (fun ⟨k, hk⟩ ↦ hodd ⟨k + 1, by push_cast at hk ⊢; omega⟩))
      rcases mul_eq_zero.mp (show (((m + 2 : ℕ) : ℤ) - β) * (((m + 2 : ℕ) : ℤ) + β) = 0 by
        linarith) with _ | _ <;> [exact hodd ⟨0, by omega⟩; exact hodd ⟨(m + 2 : ℕ), by omega⟩]

/-- Under central-inversion parity symmetry `IsParitySymmetricSeq a`, $a_n^\beta = 0$ whenever
$n - \beta$ is not even. -/
theorem eigenCoeff_eq_zero_of_not_even {a : ℕ → RealTensorSeries}
    (hp : IsParitySymmetricSeq a) {n : ℕ} {β : ℤ} (hodd : ¬ Even ((n : ℤ) - β)) :
    eigenCoeff a n β = 0 := by
  have h1 : scaleSeries (-1 : ℂ) (eigenCoeff a n β) = ((-1 : ℂ) ^ β.natAbs) • eigenCoeff a n β := by
    rw [scaleSeries_def, neg_one_smul, eigenCoeff_def, tensorExtend_neg_one_eigProj]
  have hscale_ofReal : scaleSeries (-1 : ℂ) (ofRealSeries (a n)) =
      ((-1 : ℂ) ^ n) • ofRealSeries (a n) := by
    ext w; have hneg := congrArg (WordSeries.coeff w) (hp n)
    rw [tensorExtend_neg_one_coeff, WordSeries.coeff_smul, smul_eq_mul] at hneg
    simpa [coeff_scaleSeries, coeff_ofRealSeries, WordSeries.coeff_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_pow] using congrArg Complex.ofReal hneg
  have h2 : scaleSeries (-1 : ℂ) (eigenCoeff a n β) = ((-1 : ℂ) ^ n) • eigenCoeff a n β := by
    rw [eigenCoeff_def, scaleSeries_eigProj, hscale_ofReal, map_smul]
  have hpar : ¬ (Even n ↔ Even β.natAbs) := by
    rw [← Int.even_natCast, Int.natAbs_even, ← Int.even_sub]; exact hodd
  have hsign : (-1 : ℂ) ^ β.natAbs = -((-1 : ℂ) ^ n) := by
    by_cases hn : Even n
    · rw [hn.neg_one_pow,
        (Nat.not_even_iff_odd.mp fun hb ↦ hpar ⟨fun _ ↦ hb, fun _ ↦ hn⟩).neg_one_pow]
    · have hβ : Even β.natAbs := by
        by_contra hb; exact hpar ⟨fun h ↦ (hn h).elim, fun h ↦ (hb h).elim⟩
      rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow, hβ.neg_one_pow, neg_neg]
  have heq : -((-1 : ℂ) ^ n) • eigenCoeff a n β = ((-1 : ℂ) ^ n) • eigenCoeff a n β := by
    simpa [hsign] using h1.symm.trans h2
  have hsum : ((2 : ℂ) * (-1 : ℂ) ^ n) • eigenCoeff a n β = 0 := by
    rw [show (2 : ℂ) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ n - -((-1 : ℂ) ^ n) by ring, sub_smul, heq,
      sub_self]
  exact smul_eq_zero_right (mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num))) hsum

/-- Under central-inversion parity symmetry `IsParitySymmetricSeq a`, $a_n^\beta = 0$ whenever
$n - \beta$ is odd. -/
theorem eigenCoeff_eq_zero_of_odd {a : ℕ → RealTensorSeries}
    (hp : IsParitySymmetricSeq a) {n : ℕ} {β : ℤ} (hodd : Odd ((n : ℤ) - β)) :
    eigenCoeff a n β = 0 :=
  eigenCoeff_eq_zero_of_not_even hp (Int.not_even_iff_odd.mpr hodd)

/-! ### 3. Inversion Kernel, Scaled Coefficients, and Simplified Recurrence -/

/-- The invertible tensor series kernel $u = \mathbf{1} - \mathrm{i}(v_1 + v_2) - q$. -/
def uKernel : ComplexTensorSeries := 1 - Complex.I • (v1 + v2) - qTensor

theorem uKernel_def : uKernel = 1 - Complex.I • (v1 + v2) - qTensor := rfl

/-- The perturbation $1 - u = \mathrm{i}(v_1 + v_2) + q$ has vanishing constant coefficient. -/
theorem constantCoeff_one_sub_uKernel : WordSeries.constantCoeff (1 - uKernel) = 0 := by
  rw [uKernel_def, show (1 : ComplexTensorSeries) - (1 - Complex.I • (v1 + v2) - qTensor) =
      Complex.I • (v1 + v2) + qTensor by abel, WordSeries.constantCoeff_apply,
    WordSeries.coeff_add, WordSeries.coeff_smul, WordSeries.coeff_add,
    coeff_v1_eq_zero_of_length_ne_one 1 (by simp), coeff_v2_eq_zero_of_length_ne_one 1 (by simp),
    coeff_qTensor_eq_zero_of_length_ne_two 1 (by simp)]
  simp

/-- Formal inverse $u^{-1} = (\mathbf{1} - \mathrm{i}(v_1 + v_2) - q)^{-1}$ in
$T((\mathbb{C}^2))$. -/
def uKernelInv : ComplexTensorSeries := oneSubInv (1 - uKernel)

theorem uKernelInv_def : uKernelInv = oneSubInv (1 - uKernel) := rfl

@[simp] theorem uKernel_mul_uKernelInv : uKernel * uKernelInv = 1 := by
  simpa [sub_sub_cancel, ← uKernelInv_def] using one_sub_mul_oneSubInv constantCoeff_one_sub_uKernel

@[simp] theorem uKernelInv_mul_uKernel : uKernelInv * uKernel = 1 := by
  simpa [sub_sub_cancel, ← uKernelInv_def] using oneSubInv_mul_one_sub constantCoeff_one_sub_uKernel

/-- Parameterized kernel $u(w) = \mathbf{1} - \mathrm{i}w(v_1 + v_2) - w^2 q$ obtained by
degree scaling `uKernel` by $w \in \mathbb{C}$. -/
def uKernelW (w : ℂ) : ComplexTensorSeries := scaleSeries w uKernel

theorem uKernelW_def (w : ℂ) : uKernelW w = scaleSeries w uKernel := rfl

/-- Explicit expansion $u(w) = \mathbf{1} - \mathrm{i}w(v_1 + v_2) - w^2 q$. -/
theorem uKernelW_eq (w : ℂ) :
    uKernelW w = 1 - (Complex.I * w) • (v1 + v2) - (w ^ 2) • qTensor := by
  rw [uKernelW_def, uKernel_def, map_sub, map_sub, map_one, map_smul, map_add,
    scaleSeries_v1, scaleSeries_v2, scaleSeries_qTensor, ← smul_add, smul_smul]

/-- The perturbation $1 - u(w)$ has vanishing constant coefficient for every $w \in \mathbb{C}$. -/
theorem constantCoeff_one_sub_uKernelW (w : ℂ) : WordSeries.constantCoeff (1 - uKernelW w) = 0 := by
  rw [uKernelW_def, ← map_one (scaleSeries w), ← map_sub, WordSeries.constantCoeff_apply,
    coeff_scaleSeries, FreeMonoid.toList_one, List.length_nil, pow_zero, one_mul,
    ← WordSeries.constantCoeff_apply, constantCoeff_one_sub_uKernel]

/-- Formal inverse $u(w)^{-1}$ of the parameterized kernel $u(w)$. -/
def uKernelInvW (w : ℂ) : ComplexTensorSeries := oneSubInv (1 - uKernelW w)

theorem uKernelInvW_def (w : ℂ) : uKernelInvW w = oneSubInv (1 - uKernelW w) := rfl

@[simp] theorem uKernelW_mul_uKernelInvW (w : ℂ) : uKernelW w * uKernelInvW w = 1 := by
  simpa [sub_sub_cancel, ← uKernelInvW_def] using
    one_sub_mul_oneSubInv (constantCoeff_one_sub_uKernelW w)

@[simp] theorem uKernelInvW_mul_uKernelW (w : ℂ) : uKernelInvW w * uKernelW w = 1 := by
  simpa [sub_sub_cancel, ← uKernelInvW_def] using
    oneSubInv_mul_one_sub (constantCoeff_one_sub_uKernelW w)

/-- The inverse kernel $u(w)^{-1}$ is the degree-$w$ scaling of $u^{-1}$. -/
theorem uKernelInvW_eq_scaleSeries (w : ℂ) : uKernelInvW w = scaleSeries w uKernelInv := by
  rw [uKernelInvW_def, uKernelInv_def, scaleSeries_oneSubInv, map_sub, map_one, ← uKernelW_def]

/-- Rescaled spectral coefficients $b_n^\beta$ inverting
$a_n^\beta = \frac{(-1)^{(n-\beta)/2}}{((n-\beta)/2)!((n+\beta)/2)! 2^n} b_n^\beta$ on the
support $|\beta| \le n$, $n - \beta$ even, and vanishing outside it. -/
def scaledCoeff (A : ℕ → ℤ → ComplexTensorSeries) (n : ℕ) (β : ℤ) : ComplexTensorSeries :=
  if (n : ℤ) < |β| ∨ ¬ Even ((n : ℤ) - β) then 0
  else ((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) * ((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
    ((((n : ℤ) + β).toNat / 2).factorial : ℂ) * (2 : ℂ) ^ n) • A n β

theorem scaledCoeff_def (A : ℕ → ℤ → ComplexTensorSeries) (n : ℕ) (β : ℤ) :
    scaledCoeff A n β = if (n : ℤ) < |β| ∨ ¬ Even ((n : ℤ) - β) then 0
      else ((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) * ((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
        ((((n : ℤ) + β).toNat / 2).factorial : ℂ) * (2 : ℂ) ^ n) • A n β := rfl

private lemma scaledCoeff_of_even_le (A : ℕ → ℤ → ComplexTensorSeries) {n : ℕ} {β : ℤ}
    (h1 : |β| ≤ (n : ℤ)) (h2 : Even ((n : ℤ) - β)) :
    scaledCoeff A n β =
      ((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) * ((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
        ((((n : ℤ) + β).toNat / 2).factorial : ℂ) * (2 : ℂ) ^ n) • A n β := by
  rw [scaledCoeff_def, ite_eq_right (not_or.mpr ⟨not_lt.mpr h1, not_not.mpr h2⟩)]

/-- `scaledCoeff A n β` vanishes whenever $n < |\beta|$. -/
theorem scaledCoeff_eq_zero_of_lt_abs (A : ℕ → ℤ → ComplexTensorSeries) {n : ℕ} {β : ℤ}
    (hlt : (n : ℤ) < |β|) : scaledCoeff A n β = 0 := by
  rw [scaledCoeff_def, ite_eq_left (Or.inl hlt)]

/-- `scaledCoeff A n β` vanishes whenever $n - \beta$ is not even. -/
theorem scaledCoeff_eq_zero_of_not_even (A : ℕ → ℤ → ComplexTensorSeries) {n : ℕ} {β : ℤ}
    (hodd : ¬ Even ((n : ℤ) - β)) : scaledCoeff A n β = 0 := by
  rw [scaledCoeff_def, ite_eq_left (Or.inr hodd)]

/-- Formula for the diagonal scaled coefficient $b_{|\beta|}^\beta$. -/
theorem scaledCoeff_natAbs (A : ℕ → ℤ → ComplexTensorSeries) (β : ℤ) :
    scaledCoeff A β.natAbs β =
      ((-1 : ℂ) ^ (((β.natAbs : ℤ) - β).toNat / 2) *
        ((β.natAbs.factorial : ℂ) * (2 : ℂ) ^ β.natAbs)) • A β.natAbs β := by
  rw [scaledCoeff_of_even_le A (by rw [Int.abs_eq_natAbs]) (even_natAbs_sub β)]; congr 1
  rcases le_or_gt 0 β with hβ | hβ
  · rw [show ((β.natAbs : ℤ) - β).toNat / 2 = 0 by rw [Int.natAbs_of_nonneg hβ]; simp,
      show ((β.natAbs : ℤ) + β).toNat / 2 = β.natAbs by rw [Int.natAbs_of_nonneg hβ]; omega,
      Nat.factorial_zero, Nat.cast_one, mul_one, mul_assoc]
  · have hneg : (β.natAbs : ℤ) = -β := Int.ofNat_natAbs_of_nonpos (le_of_lt hβ)
    rw [show ((β.natAbs : ℤ) - β).toNat / 2 = β.natAbs by omega,
      show ((β.natAbs : ℤ) + β).toNat / 2 = 0 by rw [hneg, neg_add_cancel]; simp,
      Nat.factorial_zero, Nat.cast_one, mul_one, mul_assoc]

/-- Recovery of $A_n^\beta$ from $b_n^\beta$ for $n \ge |\beta|$ whenever $A_n^\beta$ vanishes
for odd $n - \beta$. -/
theorem eq_scaledCoeff_of_abs_le {A : ℕ → ℤ → ComplexTensorSeries}
    (hodd : ∀ (n : ℕ) (β : ℤ), ¬ Even ((n : ℤ) - β) → A n β = 0)
    {n : ℕ} {β : ℤ} (habs : |β| ≤ (n : ℤ)) :
    A n β = (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
        (((((n : ℤ) - β).toNat / 2).factorial : ℂ) * ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
      (1 / (2 : ℂ) ^ n)) • scaledCoeff A n β := by
  by_cases hev : Even ((n : ℤ) - β)
  · rw [scaledCoeff_of_even_le A habs hev, smul_smul]
    set m := ((n : ℤ) - β).toNat / 2; set p := ((n : ℤ) + β).toNat / 2
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hp : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hsc : ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * (p.factorial : ℂ)) * (1 / (2 : ℂ) ^ n)) *
        ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (p.factorial : ℂ) * (2 : ℂ) ^ n) = 1 := by
      field_simp [hm, hp, h2]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsc, one_smul]
  · rw [hodd n β hev, scaledCoeff_eq_zero_of_not_even A hev, smul_zero]

/-- Recovery of `eigenCoeff a n β` from `scaledCoeff (eigenCoeff a) n β` for $n \ge |\beta|$
under `IsFrobeniusCoeffSeq a`. -/
theorem eigenCoeff_eq_scaledCoeff {a : ℕ → RealTensorSeries} (ha : IsFrobeniusCoeffSeq a)
    {n : ℕ} {β : ℤ} (habs : |β| ≤ (n : ℤ)) :
    eigenCoeff a n β = (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
        (((((n : ℤ) - β).toNat / 2).factorial : ℂ) * ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
      (1 / (2 : ℂ) ^ n)) • scaledCoeff (eigenCoeff a) n β :=
  eq_scaledCoeff_of_abs_le
    (fun _ _ h ↦ eigenRecurrence_eq_zero_of_not_even (isEigenRecurrenceSeq_eigenCoeff ha) h) habs

/-- Spectral projection preserves `scaledCoeff` whenever $A_n^\beta \in V^\beta$. -/
theorem eigProj_scaledCoeff {A : ℕ → ℤ → ComplexTensorSeries}
    (heig : ∀ n β, eigProj β (A n β) = A n β) (n : ℕ) (α β : ℤ) :
    eigProj α (scaledCoeff A n β) = if α = β then scaledCoeff A n β else 0 := by
  rw [scaledCoeff_def]; by_cases hcond : (n : ℤ) < |β| ∨ ¬ Even ((n : ℤ) - β)
  · rw [ite_eq_left hcond]; split_ifs <;> simp
  · rw [ite_eq_right hcond]; by_cases hαβ : α = β
    · subst hαβ; rw [ite_eq_left rfl, map_smul, heig]
    · rw [ite_eq_right hαβ, map_smul, ← heig n β, eigProj_eigProj, ite_eq_right hαβ, smul_zero]

/-- Degree vanishing propagates from $A_n^\beta$ to `scaledCoeff A n β`. -/
theorem homogeneousProj_scaledCoeff_eq_zero_of_lt {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    {i n : ℕ} (h : i < n) (β : ℤ) :
    WordSeries.homogeneousProj ℂ (Fin 2) i (scaledCoeff A n β) = 0 := by
  rw [scaledCoeff_def]; split_ifs
  · exact map_zero _
  · rw [map_smul, hdeg i n β h, smul_zero]

/-- Constant-coefficient recurrence for the rescaled coefficients $b_n^\beta$ when
$n \ge |\beta| + 2$. -/
theorem scaledCoeff_recurrence {A : ℕ → ℤ → ComplexTensorSeries}
    (hA : IsEigenRecurrenceSeq A) {n : ℕ} {β : ℤ} (h : |β| + 2 ≤ (n : ℤ)) :
    scaledCoeff A n β = qTensor * scaledCoeff A (n - 2) β +
      Complex.I • (v1 * scaledCoeff A (n - 1) (β - 1)) +
      Complex.I • (v2 * scaledCoeff A (n - 1) (β + 1)) := by
  have hn2 : 2 ≤ n := by have := abs_nonneg β; omega
  by_cases hev : Even ((n : ℤ) - β)
  · obtain ⟨k, hk⟩ := hev; have hβb := abs_le.mp (show |β| ≤ (n : ℤ) - 2 by omega)
    set m' := ((n : ℤ) - β).toNat / 2 - 1; set p' := ((n : ℤ) + β).toNat / 2 - 1
    have hsub : (n : ℂ) - (β : ℂ) = 2 * ((m' : ℂ) + 1) := by
      exact_mod_cast (show (n : ℤ) - β = 2 * ((m' : ℤ) + 1) by omega)
    have hadd : (n : ℂ) + (β : ℂ) = 2 * ((p' : ℂ) + 1) := by
      exact_mod_cast (show (n : ℤ) + β = 2 * ((p' : ℤ) + 1) by omega)
    have hpn : (2 : ℂ) ^ n = 4 * (2 : ℂ) ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      ring
    have hpn1 : (2 : ℂ) ^ (n - 1) = 2 * (2 : ℂ) ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_add]
      ring
    let C : ℂ := (-1 : ℂ) ^ (m' + 1) * (m'.factorial : ℂ) * (p'.factorial : ℂ) * (2 : ℂ) ^ (n - 2)
    have hlhs : scaledCoeff A n β = C • (((n : ℂ) ^ 2 - (β : ℂ) ^ 2) • A n β) := by
      rw [scaledCoeff_of_even_le A (by rw [abs_le]; omega) ⟨k, hk⟩, smul_smul]; congr 1
      rw [show ((n : ℤ) - β).toNat / 2 = m' + 1 by omega,
        show ((n : ℤ) + β).toNat / 2 = p' + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        hpn, show (n : ℂ) ^ 2 - (β : ℂ) ^ 2 = ((n : ℂ) - (β : ℂ)) * ((n : ℂ) + (β : ℂ)) by ring,
        hsub, hadd]
      push_cast; ring
    rw [hlhs, hA.2.2 n hn2 β,
      scaledCoeff_of_even_le A (by rw [abs_le]; omega) ⟨m', by omega⟩,
      scaledCoeff_of_even_le A (by rw [abs_le]; omega) ⟨m' + 1, by omega⟩,
      scaledCoeff_of_even_le A (by rw [abs_le]; omega) ⟨m', by omega⟩,
      show (((n - 2 : ℕ) : ℤ) - β).toNat / 2 = m' by omega,
      show (((n - 2 : ℕ) : ℤ) + β).toNat / 2 = p' by omega,
      show (((n - 1 : ℕ) : ℤ) - (β - 1)).toNat / 2 = m' + 1 by omega,
      show (((n - 1 : ℕ) : ℤ) + (β - 1)).toNat / 2 = p' by omega,
      show (((n - 1 : ℕ) : ℤ) - (β + 1)).toNat / 2 = m' by omega,
      show (((n - 1 : ℕ) : ℤ) + (β + 1)).toNat / 2 = p' + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, hpn1, hsub, hadd]
    simp only [smul_sub, smul_add, smul_smul, mul_smul_comm, neg_mul, smul_neg]
    rw [← neg_smul, show -C = (-1 : ℂ) ^ m' * (m'.factorial : ℂ) * (p'.factorial : ℂ) *
        (2 : ℂ) ^ (n - 2) by simp only [C, pow_succ]; ring,
      show C * (2 * ((m' : ℂ) + 1) * Complex.I) = Complex.I * ((-1 : ℂ) ^ (m' + 1) *
        (((m' + 1) * m'.factorial : ℕ) : ℂ) * (p'.factorial : ℂ) * (2 * (2 : ℂ) ^ (n - 2))) by
        simp only [C]; push_cast; ring, sub_eq_add_neg, ← neg_smul,
      show -(C * (2 * ((p' : ℂ) + 1) * Complex.I)) = Complex.I * ((-1 : ℂ) ^ m' *
        (m'.factorial : ℂ) * (((p' + 1) * p'.factorial : ℕ) : ℂ) * (2 * (2 : ℂ) ^ (n - 2))) by
        simp only [C, pow_succ]; push_cast; ring]
  · rw [scaledCoeff_eq_zero_of_not_even A hev,
      scaledCoeff_eq_zero_of_not_even A (fun ⟨k, hk⟩ ↦ hev ⟨k + 1, by omega⟩),
      scaledCoeff_eq_zero_of_not_even A (fun ⟨k, hk⟩ ↦ hev ⟨k, by omega⟩),
      scaledCoeff_eq_zero_of_not_even A (fun ⟨k, hk⟩ ↦ hev ⟨k + 1, by omega⟩)]; simp

/-! ### 4. Generating Series Identity and Explicit Representation of $b_n^\beta$ -/

/-- Formal generating series $\sum_{\beta \in \mathbb{Z}} \sum_{n \ge |\beta|} B(n, \beta) w^n$
realized levelwise on each word $v$ by the finite truncation $|\beta| \le n \le |v|$. -/
def genSeriesB (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ) : ComplexTensorSeries :=
  WordSeries.mk fun v ↦ ∑ β ∈ Finset.Icc (-(v.toList.length : ℤ)) (v.toList.length : ℤ),
    ∑ n ∈ Finset.Icc β.natAbs v.toList.length, WordSeries.coeff v (B n β) * w ^ n

/-- Positive-diagonal generating series $\sum_{\beta=1}^\infty B(\beta, \beta) w^\beta$ realized
levelwise on each word $v$ by the finite truncation $1 \le \beta \le |v|$. -/
def genPosDiagB (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ) : ComplexTensorSeries :=
  WordSeries.mk fun v ↦
    ∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length, WordSeries.coeff v (B β (β : ℤ)) * w ^ β

/-- Negative-diagonal generating series $\sum_{\beta=1}^\infty B(\beta, -\beta) w^\beta$ realized
levelwise on each word $v$ by the finite truncation $1 \le \beta \le |v|$. -/
def genNegDiagB (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ) : ComplexTensorSeries :=
  WordSeries.mk fun v ↦
    ∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length, WordSeries.coeff v (B β (-(β : ℤ))) * w ^ β

theorem genSeriesB_def (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ) :
    genSeriesB B w = WordSeries.mk fun v ↦
      ∑ β ∈ Finset.Icc (-(v.toList.length : ℤ)) (v.toList.length : ℤ),
        ∑ n ∈ Finset.Icc β.natAbs v.toList.length, WordSeries.coeff v (B n β) * w ^ n := rfl

theorem genPosDiagB_def (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ) :
    genPosDiagB B w = WordSeries.mk fun v ↦
      ∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length, WordSeries.coeff v (B β (β : ℤ)) * w ^ β := rfl

theorem genNegDiagB_def (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ) :
    genNegDiagB B w = WordSeries.mk fun v ↦
      ∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length, WordSeries.coeff v (B β (-(β : ℤ))) * w ^ β := rfl

@[simp] theorem coeff_genSeriesB (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ)
    (v : FreeMonoid (Fin 2)) : WordSeries.coeff v (genSeriesB B w) =
      ∑ β ∈ Finset.Icc (-(v.toList.length : ℤ)) (v.toList.length : ℤ),
        ∑ n ∈ Finset.Icc β.natAbs v.toList.length, WordSeries.coeff v (B n β) * w ^ n := by
  rw [genSeriesB_def, WordSeries.coeff_mk]

@[simp] theorem coeff_genPosDiagB (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ)
    (v : FreeMonoid (Fin 2)) : WordSeries.coeff v (genPosDiagB B w) =
      ∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length, WordSeries.coeff v (B β (β : ℤ)) * w ^ β := by
  rw [genPosDiagB_def, WordSeries.coeff_mk]

@[simp] theorem coeff_genNegDiagB (B : ℕ → ℤ → ComplexTensorSeries) (w : ℂ)
    (v : FreeMonoid (Fin 2)) : WordSeries.coeff v (genNegDiagB B w) =
      ∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length, WordSeries.coeff v (B β (-(β : ℤ))) * w ^ β := by
  rw [genNegDiagB_def, WordSeries.coeff_mk]

/-- Degree-$i$ homogeneous projection of `genSeriesB B w`. -/
theorem homogeneousProj_genSeriesB (B : ℕ → ℤ → ComplexTensorSeries) (i : ℕ) (w : ℂ) :
    WordSeries.homogeneousProj ℂ (Fin 2) i (genSeriesB B w) =
      ∑ β ∈ Finset.Icc (-(i : ℤ)) i, ∑ n ∈ Finset.Icc β.natAbs i,
        w ^ n • WordSeries.homogeneousProj ℂ (Fin 2) i (B n β) := by
  ext v; rw [WordSeries.coeff_homogeneousProj, coeff_genSeriesB, coeff_sum_finset]
  simp_rw [coeff_sum_finset, WordSeries.coeff_smul, WordSeries.coeff_homogeneousProj, smul_eq_mul]
  by_cases hv : v.toList.length = i
  · subst hv; simp [mul_comm]
  · simp [hv]

private lemma homogeneousProj_genDiag_aux (g : ℕ → ComplexTensorSeries) (i : ℕ) (w : ℂ) :
    WordSeries.homogeneousProj ℂ (Fin 2) i
        (WordSeries.mk fun v ↦ ∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length,
          WordSeries.coeff v (g β) * w ^ β) =
      ∑ β ∈ Finset.Icc (1 : ℕ) i, w ^ β • WordSeries.homogeneousProj ℂ (Fin 2) i (g β) := by
  ext v; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_mk, coeff_sum_finset]
  simp_rw [WordSeries.coeff_smul, WordSeries.coeff_homogeneousProj, smul_eq_mul]
  by_cases hv : v.toList.length = i
  · subst hv; simp [mul_comm]
  · simp [hv]

/-- Degree-$i$ homogeneous projection of `genPosDiagB B w`. -/
theorem homogeneousProj_genPosDiagB (B : ℕ → ℤ → ComplexTensorSeries) (i : ℕ) (w : ℂ) :
    WordSeries.homogeneousProj ℂ (Fin 2) i (genPosDiagB B w) =
      ∑ β ∈ Finset.Icc (1 : ℕ) i, w ^ β • WordSeries.homogeneousProj ℂ (Fin 2) i (B β (β : ℤ)) :=
  homogeneousProj_genDiag_aux (fun β ↦ B β (β : ℤ)) i w

/-- Degree-$i$ homogeneous projection of `genNegDiagB B w`. -/
theorem homogeneousProj_genNegDiagB (B : ℕ → ℤ → ComplexTensorSeries) (i : ℕ) (w : ℂ) :
    WordSeries.homogeneousProj ℂ (Fin 2) i (genNegDiagB B w) =
      ∑ β ∈ Finset.Icc (1 : ℕ) i,
        w ^ β • WordSeries.homogeneousProj ℂ (Fin 2) i (B β (-(β : ℤ))) :=
  homogeneousProj_genDiag_aux (fun β ↦ B β (-(β : ℤ))) i w

private lemma coeff_scaledCoeff_eq_zero_of_length_lt {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    {v : FreeMonoid (Fin 2)} {n : ℕ} (h : v.toList.length < n) (β : ℤ) :
    WordSeries.coeff v (scaledCoeff A n β) = 0 := by
  have hp := congrArg (WordSeries.coeff v) (homogeneousProj_scaledCoeff_eq_zero_of_lt hdeg h β)
  rwa [WordSeries.coeff_homogeneousProj, ite_eq_left rfl, WordSeries.coeff_zero] at hp

private lemma coeff_scaledCoeff_eq_zero_of_not_mem_Icc {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    {v : FreeMonoid (Fin 2)} {β : ℤ} {n : ℕ} (hn : n ∉ Finset.Icc β.natAbs v.toList.length) :
    WordSeries.coeff v (scaledCoeff A n β) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hlt | hgt
  · rw [scaledCoeff_eq_zero_of_lt_abs A (by rw [Int.abs_eq_natAbs]; omega), WordSeries.coeff_zero]
  · exact coeff_scaledCoeff_eq_zero_of_length_lt hdeg hgt β

private lemma tsum_coeff_scaledCoeff_eq_zero_of_not_mem {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    {v : FreeMonoid (Fin 2)} {β : ℤ}
    (hβ : β ∉ Finset.Icc (-(v.toList.length : ℤ)) v.toList.length) (w : ℂ) :
    (∑' n : ℕ, WordSeries.coeff v (scaledCoeff A n β) * w ^ n) = 0 := by
  have hlt := lt_abs_of_not_mem_Icc hβ
  refine (tsum_eq_sum (s := ∅) fun n _ ↦ ?_).trans Finset.sum_empty
  by_cases hn : (n : ℤ) < |β|
  · rw [scaledCoeff_eq_zero_of_lt_abs A hn, WordSeries.coeff_zero, zero_mul]
  · rw [coeff_scaledCoeff_eq_zero_of_length_lt hdeg (by omega) β, zero_mul]

/-- Under degree vanishing, the $n$-series for `scaledCoeff A n β` at a fixed word $v$ has finite
support and is summable over $n \in \mathbb{N}$. -/
theorem summable_coeff_scaledCoeff_mul_pow {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (β : ℤ) (w : ℂ) (v : FreeMonoid (Fin 2)) :
    Summable fun n : ℕ ↦ WordSeries.coeff v (scaledCoeff A n β) * w ^ n :=
  summable_of_ne_finset_zero (s := Finset.Icc β.natAbs v.toList.length) fun _ hn ↦ by
    rw [coeff_scaledCoeff_eq_zero_of_not_mem_Icc hdeg hn, zero_mul]

/-- Under degree vanishing, the outer $\beta$-series of inner `tsum`s for `scaledCoeff A` at a
fixed word $v$ is summable over $\beta \in \mathbb{Z}$. -/
theorem summable_tsum_coeff_scaledCoeff_mul_pow {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (w : ℂ) (v : FreeMonoid (Fin 2)) :
    Summable fun β : ℤ ↦ ∑' n : ℕ, WordSeries.coeff v (scaledCoeff A n β) * w ^ n :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(v.toList.length : ℤ)) v.toList.length)
    fun _ hβ ↦ tsum_coeff_scaledCoeff_eq_zero_of_not_mem hdeg hβ w

/-- Coordinatewise infinite-sum identification of `genSeriesB (scaledCoeff A) w`. -/
theorem coeff_genSeriesB_eq_tsum {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (w : ℂ) (v : FreeMonoid (Fin 2)) :
    WordSeries.coeff v (genSeriesB (scaledCoeff A) w) =
      ∑' β : ℤ, ∑' n : ℕ, WordSeries.coeff v (scaledCoeff A n β) * w ^ n := by
  symm; rw [tsum_eq_sum (s := Finset.Icc (-(v.toList.length : ℤ)) v.toList.length)
    (fun _ hβ ↦ tsum_coeff_scaledCoeff_eq_zero_of_not_mem hdeg hβ w), coeff_genSeriesB]
  exact Finset.sum_congr rfl fun β _ ↦ tsum_eq_sum fun _ hn ↦ by
    rw [coeff_scaledCoeff_eq_zero_of_not_mem_Icc hdeg hn, zero_mul]

private lemma summable_diag_aux {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (sgn : ℕ → ℤ) (w : ℂ) (v : FreeMonoid (Fin 2)) :
    Summable fun β : ℕ ↦ WordSeries.coeff v (scaledCoeff A (β + 1) (sgn (β + 1))) * w ^ (β + 1) :=
  summable_of_ne_finset_zero (s := Finset.range v.toList.length) fun _ hβ ↦ by
    rw [Finset.mem_range, not_lt] at hβ
    rw [coeff_scaledCoeff_eq_zero_of_length_lt hdeg (by omega), zero_mul]

private lemma coeff_genDiag_eq_tsum_aux {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (sgn : ℕ → ℤ) (w : ℂ) (v : FreeMonoid (Fin 2)) :
    (∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length,
        WordSeries.coeff v (scaledCoeff A β (sgn β)) * w ^ β) =
      ∑' β : ℕ, WordSeries.coeff v (scaledCoeff A (β + 1) (sgn (β + 1))) * w ^ (β + 1) := by
  symm; rw [tsum_eq_sum (s := Finset.range v.toList.length) fun β hβ ↦ by
    rw [Finset.mem_range, not_lt] at hβ
    rw [coeff_scaledCoeff_eq_zero_of_length_lt hdeg (by omega), zero_mul]]
  exact Finset.sum_nbij' (· + 1) (· - 1)
    (fun _ h ↦ by rw [Finset.mem_range] at h; rw [Finset.mem_Icc]; omega)
    (fun _ h ↦ by rw [Finset.mem_Icc] at h; rw [Finset.mem_range]; omega)
    (fun _ _ ↦ by omega) (fun _ h ↦ by rw [Finset.mem_Icc] at h; omega) (fun _ _ ↦ rfl)

/-- Under degree vanishing, the positive-diagonal generating series is coordinatewise summable. -/
theorem summable_coeff_posDiag_scaledCoeff {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (w : ℂ) (v : FreeMonoid (Fin 2)) :
    Summable fun β : ℕ ↦
      WordSeries.coeff v (scaledCoeff A (β + 1) ((β + 1 : ℕ) : ℤ)) * w ^ (β + 1) :=
  summable_diag_aux hdeg (fun k ↦ (k : ℤ)) w v

/-- Coordinatewise infinite-sum identification of `genPosDiagB (scaledCoeff A) w`. -/
theorem coeff_genPosDiagB_eq_tsum {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (w : ℂ) (v : FreeMonoid (Fin 2)) :
    WordSeries.coeff v (genPosDiagB (scaledCoeff A) w) =
      ∑' β : ℕ, WordSeries.coeff v (scaledCoeff A (β + 1) ((β + 1 : ℕ) : ℤ)) * w ^ (β + 1) := by
  rw [coeff_genPosDiagB]; exact coeff_genDiag_eq_tsum_aux hdeg (fun k ↦ (k : ℤ)) w v

/-- Under degree vanishing, the negative-diagonal generating series is coordinatewise summable. -/
theorem summable_coeff_negDiag_scaledCoeff {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (w : ℂ) (v : FreeMonoid (Fin 2)) :
    Summable fun β : ℕ ↦
      WordSeries.coeff v (scaledCoeff A (β + 1) (-((β + 1 : ℕ) : ℤ))) * w ^ (β + 1) :=
  summable_diag_aux hdeg (fun k ↦ -(k : ℤ)) w v

/-- Coordinatewise infinite-sum identification of `genNegDiagB (scaledCoeff A) w`. -/
theorem coeff_genNegDiagB_eq_tsum {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (w : ℂ) (v : FreeMonoid (Fin 2)) :
    WordSeries.coeff v (genNegDiagB (scaledCoeff A) w) =
      ∑' β : ℕ, WordSeries.coeff v (scaledCoeff A (β + 1) (-((β + 1 : ℕ) : ℤ))) * w ^ (β + 1) := by
  rw [coeff_genNegDiagB]; exact coeff_genDiag_eq_tsum_aux hdeg (fun k ↦ -(k : ℤ)) w v

private lemma sum_triangle_swap (L : ℕ) (F : ℕ → ℤ → ℂ) :
    ∑ β ∈ Finset.Icc (-(L : ℤ)) L, ∑ n ∈ Finset.Icc β.natAbs L, F n β =
      ∑ n ∈ Finset.range (L + 1), ∑ β ∈ Finset.Icc (-(n : ℤ)) n, F n β := by
  have h1 : ∀ β ∈ Finset.Icc (-(L : ℤ)) L, ∑ n ∈ Finset.Icc β.natAbs L, F n β =
      ∑ n ∈ Finset.range (L + 1), if β.natAbs ≤ n then F n β else 0 := fun β _ ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnL := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext β; simp only [Finset.mem_Icc, Finset.mem_filter]
  exact ⟨fun ⟨_, hle⟩ ↦ abs_le.mp (by rw [Int.abs_eq_natAbs]; omega), fun h ↦ by
    have habs := abs_le.mpr h; rw [Int.abs_eq_natAbs] at habs; omega⟩

private lemma genDiagB_eq_mk_range (g : ℕ → ComplexTensorSeries) (w : ℂ) :
    (WordSeries.mk fun v ↦ ∑ β ∈ Finset.Icc (1 : ℕ) v.toList.length,
        WordSeries.coeff v (g β) * w ^ β) =
      WordSeries.mk fun v ↦ ∑ n ∈ Finset.range (v.toList.length + 1),
        WordSeries.coeff v (if 1 ≤ n then g n else 0) * w ^ n := by
  ext v; rw [WordSeries.coeff_mk, WordSeries.coeff_mk, Finset.sum_range_succ',
    ite_eq_right (by omega), WordSeries.coeff_zero, zero_mul, add_zero]
  exact Finset.sum_nbij' (· - 1) (· + 1)
    (fun _ h ↦ by rw [Finset.mem_Icc] at h; rw [Finset.mem_range]; omega)
    (fun _ h ↦ by rw [Finset.mem_range] at h; rw [Finset.mem_Icc]; omega)
    (fun _ h ↦ by rw [Finset.mem_Icc] at h; omega) (fun _ _ ↦ by omega)
    (fun β h ↦ by rw [Finset.mem_Icc] at h; rw [ite_eq_left (by omega), Nat.sub_add_cancel h.1])

private lemma coeff_mul_mk_range {d : ℕ} {X : ComplexTensorSeries}
    (hX : ∀ u, u.toList.length ≠ d → WordSeries.coeff u X = 0)
    (f : ℕ → ComplexTensorSeries) (w : ℂ) (v : FreeMonoid (Fin 2)) :
    WordSeries.coeff v (X * WordSeries.mk fun u ↦ ∑ n ∈ Finset.range (u.toList.length + 1),
        WordSeries.coeff u (f n) * w ^ n) =
      ∑ m ∈ Finset.range (v.toList.length + 1),
        (if d ≤ m then WordSeries.coeff v (X * f (m - d)) else 0) * w ^ (m - d) := by
  set L := v.toList.length
  have hrhs : ∑ m ∈ Finset.range (L + 1),
      (if d ≤ m then WordSeries.coeff v (X * f (m - d)) else 0) * w ^ (m - d) =
      if d ≤ L then
        ∑ j ∈ Finset.range (L - d + 1), WordSeries.coeff v (X * f j) * w ^ j else 0 := by
    by_cases hdL : d ≤ L
    · rw [ite_eq_left hdL, show ∑ m ∈ Finset.range (L + 1),
          (if d ≤ m then WordSeries.coeff v (X * f (m - d)) else 0) * w ^ (m - d) =
          ∑ m ∈ (Finset.range (L + 1)).filter (d ≤ ·),
            WordSeries.coeff v (X * f (m - d)) * w ^ (m - d) by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
      exact Finset.sum_nbij' (· - d) (· + d)
        (fun _ hm ↦ by rw [Finset.mem_filter, Finset.mem_range] at hm; rw [Finset.mem_range]; omega)
        (fun _ hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]; omega)
        (fun _ hm ↦ by rw [Finset.mem_filter] at hm; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
    · rw [ite_eq_right hdL]; exact Finset.sum_eq_zero fun m hm ↦ by
        have hmL := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        rw [ite_eq_right (by omega), zero_mul]
  rw [WordSeries.coeff_mul, hrhs]; by_cases hdL : d ≤ L
  · rw [ite_eq_left hdL, Finset.sum_congr rfl fun p hp ↦ ?_, Finset.sum_comm]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, ← WordSeries.coeff_mul]
    · have hlen := mem_mulAntidiagonal_len hp; by_cases h1 : p.1.toList.length = d
      · rw [WordSeries.coeff_mk, show p.2.toList.length = L - d by omega, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [hX p.1 h1, zero_mul]; exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
  · rw [ite_eq_right hdL]; exact Finset.sum_eq_zero fun p hp ↦ by
      have hlen := mem_mulAntidiagonal_len hp; rw [hX p.1 (by omega), zero_mul]

private lemma sum_scaledCoeff_recurrence {A : ℕ → ℤ → ComplexTensorSeries}
    (hA : IsEigenRecurrenceSeq A) {n : ℕ} (hn : 2 ≤ n) :
    let B := scaledCoeff A; let D := fun k : ℕ ↦ ∑ β ∈ Finset.Icc (-(k : ℤ)) k, B k β
    D n - Complex.I • ((v1 + v2) * D (n - 1)) - qTensor * D (n - 2) =
      (B n (n : ℤ) - Complex.I • (v1 * B (n - 1) ((n - 1 : ℕ) : ℤ))) +
        (B n (-(n : ℤ)) - Complex.I • (v2 * B (n - 1) (-((n - 1 : ℕ) : ℤ)))) := by
  intro B D; have hodd : ∀ (m : ℕ) (γ : ℤ), ¬ Even ((m : ℤ) - γ) → B m γ = 0 :=
    fun _ _ h ↦ scaledCoeff_eq_zero_of_not_even A h
  have hsplit_n : D n = B n n + B n (-n) +
      ∑ β ∈ Finset.Icc (-((n - 2 : ℕ) : ℤ)) (n - 2 : ℕ), B n β := by
    have hs := (Finset.sum_sdiff (Finset.Icc_subset_Icc
      (show -(n : ℤ) ≤ -((n - 2 : ℕ) : ℤ) by omega) (show ((n - 2 : ℕ) : ℤ) ≤ n by omega))
      (f := B n)).symm
    have hd : Finset.Icc (-(n : ℤ)) n \ Finset.Icc (-((n - 2 : ℕ) : ℤ)) (n - 2 : ℕ) =
        {(n : ℤ), -(n : ℤ), (n : ℤ) - 1, -((n : ℤ) - 1)} := by
      ext β; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [hd, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton,
      hodd n ((n : ℤ) - 1) (fun ⟨k, hk⟩ ↦ by omega),
      hodd n (-((n : ℤ) - 1)) (fun ⟨k, hk⟩ ↦ by omega), add_zero, add_zero] at hs
    rw [show D n = ∑ β ∈ Finset.Icc (-(n : ℤ)) n, B n β from rfl, hs, add_comm]
  have hmid : ∑ β ∈ Finset.Icc (-((n - 2 : ℕ) : ℤ)) (n - 2 : ℕ), B n β = qTensor * D (n - 2) +
      Complex.I • (v1 * ∑ β ∈ Finset.Icc (-((n - 2 : ℕ) : ℤ)) (n - 2 : ℕ), B (n - 1) (β - 1)) +
      Complex.I • (v2 * ∑ β ∈ Finset.Icc (-((n - 2 : ℕ) : ℤ)) (n - 2 : ℕ), B (n - 1) (β + 1)) := by
    have hrec : ∀ β ∈ Finset.Icc (-((n - 2 : ℕ) : ℤ)) (n - 2 : ℕ), B n β = qTensor * B (n - 2) β +
        Complex.I • (v1 * B (n - 1) (β - 1)) + Complex.I • (v2 * B (n - 1) (β + 1)) := fun _ hβ ↦ by
      rw [Finset.mem_Icc] at hβ
      exact scaledCoeff_recurrence hA (by rw [← le_sub_iff_add_le, abs_le]; omega)
    rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, ← Finset.smul_sum, ← Finset.mul_sum]; rfl
  have hsh : ∀ (s b₀ b₁ : ℤ), (s = -1 ∧ b₀ = (n - 1 : ℕ) ∧ b₁ = b₀ - 1) ∨
      (s = 1 ∧ b₀ = -((n - 1 : ℕ) : ℤ) ∧ b₁ = b₀ + 1) →
      ∑ β ∈ Finset.Icc (-((n - 2 : ℕ) : ℤ)) (n - 2 : ℕ), B (n - 1) (β + s) =
        D (n - 1) - B (n - 1) b₀ := fun s b₀ b₁ hcfg ↦ by
    have hs := (Finset.sum_sdiff (s₁ := {b₀, b₁})
      (s₂ := Finset.Icc (-((n - 1 : ℕ) : ℤ)) (n - 1 : ℕ)) (f := B (n - 1))
      (fun γ hγ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hγ; simp; omega)).symm
    have ho : B (n - 1) b₁ = 0 := hodd (n - 1) b₁ (fun ⟨k, hk⟩ ↦ by omega)
    rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton, ho, add_zero] at hs
    have hbij : ∑ β ∈ Finset.Icc (-((n - 2 : ℕ) : ℤ)) (n - 2 : ℕ), B (n - 1) (β + s) =
        ∑ γ ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) (n - 1 : ℕ) \ {b₀, b₁}, B (n - 1) γ :=
      Finset.sum_nbij' (· + s) (· - s)
        (fun β h ↦ by rw [Finset.mem_Icc] at h; simp [Finset.mem_sdiff]; omega)
        (fun γ h ↦ by simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton] at h ⊢; omega)
        (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
    rw [hbij]; exact eq_sub_of_add_eq (hs.trans (by rw [add_comm])).symm
  have h1 := hsh (-1) (n - 1 : ℕ) ((n - 1 : ℕ) - 1) (Or.inl ⟨rfl, rfl, rfl⟩)
  have h2 := hsh 1 (-((n - 1 : ℕ) : ℤ)) (-((n - 1 : ℕ) : ℤ) + 1) (Or.inr ⟨rfl, rfl, rfl⟩)
  simp only [← sub_eq_add_neg] at h1
  rw [hsplit_n, hmid, h1, h2, mul_sub, mul_sub, smul_sub, smul_sub, add_mul, smul_add]; abel

private lemma mul_pow_sum_shift (K d : ℕ) (w : ℂ) (g : ℕ → ℂ) :
    w ^ d * ∑ m ∈ Finset.range (K + 1), (if d ≤ m then g (m - d) else 0) * w ^ (m - d) =
      ∑ m ∈ Finset.range (K + 1), (if d ≤ m then g (m - d) else 0) * w ^ m := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · rw [← mul_assoc, mul_comm (w ^ d), mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
  · ring

/-- Generating series identity for `scaledCoeff A` under `IsEigenRecurrenceSeq A`. -/
theorem genSeriesB_eq {A : ℕ → ℤ → ComplexTensorSeries} (hA : IsEigenRecurrenceSeq A) (w : ℂ) :
    genSeriesB (scaledCoeff A) w =
      uKernelInvW w *
        ((1 - (Complex.I * w) • v1) * genPosDiagB (scaledCoeff A) w +
          (1 - (Complex.I * w) • v2) * genNegDiagB (scaledCoeff A) w +
          (1 - (Complex.I * w) • v1 - (Complex.I * w) • v2) * scaledCoeff A 0 0) := by
  rw [uKernelInvW_def]; refine eq_oneSubInv_mul_of_mul_eq (constantCoeff_one_sub_uKernelW w) ?_
  rw [sub_sub_cancel]; set B := scaledCoeff A
  set D : ℕ → ComplexTensorSeries := fun k ↦ ∑ β ∈ Finset.Icc (-(k : ℤ)) k, B k β
  set P : ℕ → ComplexTensorSeries := fun k ↦ if 1 ≤ k then B k (k : ℤ) else 0
  set Q : ℕ → ComplexTensorSeries := fun k ↦ if 1 ≤ k then B k (-(k : ℤ)) else 0
  have hv12 : ∀ u : FreeMonoid (Fin 2), u.toList.length ≠ 1 → WordSeries.coeff u (v1 + v2) = 0 :=
    fun u hu ↦ by rw [WordSeries.coeff_add, coeff_v1_eq_zero_of_length_ne_one u hu,
      coeff_v2_eq_zero_of_length_ne_one u hu, add_zero]
  have hgen : genSeriesB B w = WordSeries.mk fun v ↦
      ∑ n ∈ Finset.range (v.toList.length + 1), WordSeries.coeff v (D n) * w ^ n := by
    ext v; rw [coeff_genSeriesB, WordSeries.coeff_mk, sum_triangle_swap]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_sum_finset, Finset.sum_mul]
  ext v; rw [uKernelW_eq]
  simp only [sub_mul, add_mul, one_mul, smul_mul_assoc, WordSeries.coeff_add, coeff_sub_c,
    WordSeries.coeff_smul, smul_eq_mul]
  rw [hgen, genPosDiagB_def, genDiagB_eq_mk_range (fun β ↦ B β (β : ℤ)) w,
    genNegDiagB_def, genDiagB_eq_mk_range (fun β ↦ B β (-(β : ℤ))) w,
    show WordSeries.coeff v (v1 * (WordSeries.mk fun u ↦ ∑ n ∈ Finset.range (u.toList.length + 1),
        WordSeries.coeff u (D n) * w ^ n)) +
      WordSeries.coeff v (v2 * (WordSeries.mk fun u ↦ ∑ n ∈ Finset.range (u.toList.length + 1),
        WordSeries.coeff u (D n) * w ^ n)) =
      WordSeries.coeff v ((v1 + v2) * (WordSeries.mk fun u ↦
        ∑ n ∈ Finset.range (u.toList.length + 1), WordSeries.coeff u (D n) * w ^ n)) by
      rw [add_mul, WordSeries.coeff_add],
    coeff_mul_mk_range hv12 D w v, coeff_mul_mk_range coeff_qTensor_eq_zero_of_length_ne_two D w v,
    coeff_mul_mk_range coeff_v1_eq_zero_of_length_ne_one P w v,
    coeff_mul_mk_range coeff_v2_eq_zero_of_length_ne_one Q w v,
    WordSeries.coeff_mk, WordSeries.coeff_mk, WordSeries.coeff_mk]
  have hsh1 : ∀ (X : ComplexTensorSeries) (f : ℕ → ComplexTensorSeries),
      (Complex.I * w) * ∑ m ∈ Finset.range (v.toList.length + 1),
        (if 1 ≤ m then WordSeries.coeff v (X * f (m - 1)) else 0) * w ^ (m - 1) =
      ∑ m ∈ Finset.range (v.toList.length + 1),
        (if 1 ≤ m then Complex.I * WordSeries.coeff v (X * f (m - 1)) else 0) * w ^ m :=
    fun X f ↦ by
      have h1 := mul_pow_sum_shift v.toList.length 1 w (fun k ↦ WordSeries.coeff v (X * f k))
      rw [pow_one] at h1; rw [mul_assoc, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> ring
  have hL2 := mul_pow_sum_shift v.toList.length 2 w (fun k ↦ WordSeries.coeff v (qTensor * D k))
  have hB0 : WordSeries.coeff v (B 0 0) - Complex.I * w * WordSeries.coeff v (v1 * B 0 0) -
      Complex.I * w * WordSeries.coeff v (v2 * B 0 0) =
      ∑ m ∈ Finset.range (v.toList.length + 1),
        (if m = 0 then WordSeries.coeff v (B 0 0)
        else if m = 1 then -(Complex.I * WordSeries.coeff v ((v1 + v2) * B 0 0)) else 0) *
          w ^ m := by
    cases hlen : v.toList.length with
    | zero =>
      have hv0 : ∀ X : ComplexTensorSeries,
          (∀ u, u.toList.length ≠ 1 → WordSeries.coeff u X = 0) →
          WordSeries.coeff v (X * B 0 0) = 0 := fun X hX ↦ by
        rw [WordSeries.coeff_mul]; exact Finset.sum_eq_zero fun p hp ↦ by
          have hl := mem_mulAntidiagonal_len hp; rw [hX p.1 (by omega), zero_mul]
      rw [hv0 v1 coeff_v1_eq_zero_of_length_ne_one, hv0 v2 coeff_v2_eq_zero_of_length_ne_one,
        Finset.sum_range_one]; simp
    | succ L' =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ _)),
        ← Finset.add_sum_erase _ _ (show 1 ∈ (Finset.range (L' + 1 + 1)).erase 0 by
          rw [Finset.mem_erase, Finset.mem_range]; omega),
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hx; simp [hx.1, hx.2.1],
        add_zero, ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_left rfl,
        pow_zero, pow_one, mul_one, add_mul, WordSeries.coeff_add]; ring
  rw [hsh1 (v1 + v2) D, hsh1 v1 P, hsh1 v2 Q, hL2, hB0, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  match m with
  | 0 => simp [D]
  | 1 =>
    have hD1 : D 1 = B 1 1 + B 1 (-1) := by
      have ho : B 1 0 = 0 := scaledCoeff_eq_zero_of_not_even A (fun ⟨k, hk⟩ ↦ by omega)
      simp [D, show Finset.Icc (-(1 : ℤ)) 1 = {1, 0, -1} by decide, ho]
    simp [D, P, Q, hD1]; ring
  | k + 2 =>
    have hrec := congrArg (WordSeries.coeff v)
      (sum_scaledCoeff_recurrence hA (n := k + 2) (by omega))
    simp only [coeff_sub_c, WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul] at hrec
    simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, show 1 ≤ k + 2 - 1 by omega,
      ite_true, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ite_false, P, Q, zero_mul,
      add_zero]
    linear_combination hrec * w ^ (k + 2)

/-- Generating series identity specialized to the spectral coefficients `eigenCoeff a` of a
Frobenius coefficient sequence. -/
theorem genSeriesB_scaledCoeff_eigenCoeff {a : ℕ → RealTensorSeries}
    (ha : IsFrobeniusCoeffSeq a) (w : ℂ) :
    genSeriesB (scaledCoeff (eigenCoeff a)) w =
      uKernelInvW w *
        ((1 - (Complex.I * w) • v1) * genPosDiagB (scaledCoeff (eigenCoeff a)) w +
          (1 - (Complex.I * w) • v2) * genNegDiagB (scaledCoeff (eigenCoeff a)) w +
          (1 - (Complex.I * w) • v1 - (Complex.I * w) • v2) *
            scaledCoeff (eigenCoeff a) 0 0) :=
  genSeriesB_eq (isEigenRecurrenceSeq_eigenCoeff ha) w

/-- Diagonal step factor $q + \mathrm{i} v_2 \mathbf{1}_{\{k \ge 1\}} +
\mathrm{i} v_1 \mathbf{1}_{\{k \le -1\}}$ appearing in the explicit formula for $b_n^\beta$. -/
def stepFactor (k : ℤ) : ComplexTensorSeries :=
  qTensor + (if 1 ≤ k then Complex.I • v2 else 0) + (if k ≤ -1 then Complex.I • v1 else 0)

theorem stepFactor_def (k : ℤ) : stepFactor k =
    qTensor + (if 1 ≤ k then Complex.I • v2 else 0) + (if k ≤ -1 then Complex.I • v1 else 0) := rfl

/-- Inverse-shift identity $u^{-1}(\mathbf{1} - \mathrm{i}v_1) = \mathbf{1} +
u^{-1}\,\mathrm{stepFactor}(k)$ for every $k \ge 1$. -/
theorem uKernelInv_mul_one_sub_I_v1 {k : ℤ} (hk : 1 ≤ k) :
    uKernelInv * (1 - Complex.I • v1) = 1 + uKernelInv * stepFactor k := by
  rw [show (1 : ComplexTensorSeries) - Complex.I • v1 = uKernel + stepFactor k by
    rw [uKernel_def, stepFactor_def, ite_eq_left hk, ite_eq_right (by omega), add_zero, smul_add]
    abel, mul_add, uKernelInv_mul_uKernel]

/-- Inverse-shift identity $u^{-1}(\mathbf{1} - \mathrm{i}v_2) = \mathbf{1} +
u^{-1}\,\mathrm{stepFactor}(k)$ for every $k \le -1$. -/
theorem uKernelInv_mul_one_sub_I_v2 {k : ℤ} (hk : k ≤ -1) :
    uKernelInv * (1 - Complex.I • v2) = 1 + uKernelInv * stepFactor k := by
  rw [show (1 : ComplexTensorSeries) - Complex.I • v2 = uKernel + stepFactor k by
    rw [uKernel_def, stepFactor_def, ite_eq_right (by omega), ite_eq_left hk, add_zero, smul_add]
    abel, mul_add, uKernelInv_mul_uKernel]

/-- Inverse-shift identity $u^{-1}(\mathbf{1} - \mathrm{i}v_1 - \mathrm{i}v_2) = \mathbf{1} +
u^{-1}\,\mathrm{stepFactor}(0)$. -/
theorem uKernelInv_mul_one_sub_I_v1_sub_I_v2 :
    uKernelInv * (1 - Complex.I • v1 - Complex.I • v2) = 1 + uKernelInv * stepFactor 0 := by
  rw [show (1 : ComplexTensorSeries) - Complex.I • v1 - Complex.I • v2 = uKernel + stepFactor 0 by
    rw [uKernel_def, stepFactor_def, ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero, add_zero, smul_add]; abel, mul_add, uKernelInv_mul_uKernel]

private lemma coeff_eq_of_eq_on_le_len {X Y₁ Y₂ : ComplexTensorSeries} {v : FreeMonoid (Fin 2)}
    (h : ∀ u : FreeMonoid (Fin 2), u.toList.length ≤ v.toList.length →
      WordSeries.coeff u Y₁ = WordSeries.coeff u Y₂) :
    WordSeries.coeff v (X * Y₁) = WordSeries.coeff v (X * Y₂) := by
  rw [WordSeries.coeff_mul, WordSeries.coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlen := mem_mulAntidiagonal_len hp; rw [h p.2 (by omega)]

private lemma coeff_scaleSeries_mul_eq_sum (X Y : ComplexTensorSeries) (w : ℂ)
    (v : FreeMonoid (Fin 2)) {M : ℕ} (hM : v.toList.length ≤ M) :
    WordSeries.coeff v (scaleSeries w X * Y) =
      ∑ j ∈ Finset.range (M + 1),
        WordSeries.coeff v (WordSeries.homogeneousProj ℂ (Fin 2) j X * Y) * w ^ j := by
  have hL : WordSeries.coeff v (scaleSeries w X * Y) = WordSeries.coeff v
      ((∑ j ∈ Finset.range (M + 1), w ^ j • WordSeries.homogeneousProj ℂ (Fin 2) j X) * Y) := by
    rw [WordSeries.coeff_mul, WordSeries.coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlen := mem_mulAntidiagonal_len hp
    rw [show WordSeries.coeff p.1 (scaleSeries w X) = WordSeries.coeff p.1
        (∑ j ∈ Finset.range (M + 1), w ^ j • WordSeries.homogeneousProj ℂ (Fin 2) j X) by
      rw [coeff_scaleSeries, coeff_sum_finset]
      simp_rw [WordSeries.coeff_smul, WordSeries.coeff_homogeneousProj, smul_eq_mul]
      rw [Finset.sum_eq_single p.1.toList.length (fun _ _ hj ↦ by simp [Ne.symm hj])
        (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim), ite_eq_left rfl]]
  rw [hL, Finset.sum_mul, coeff_sum_finset]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [smul_mul_assoc, WordSeries.coeff_smul, smul_eq_mul, mul_comm]

private lemma sum_Icc_diag_split {M : ℕ} (w : ℂ) (B : ℕ → ℤ → ComplexTensorSeries) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        w ^ k.natAbs • (scaleSeries w (1 + uKernelInv * stepFactor k) * B k.natAbs k) =
      (uKernelInvW w * (1 - (Complex.I * w) • v1)) *
        (∑ k ∈ Finset.Icc (1 : ℕ) M, w ^ k • B k (k : ℤ)) +
      (uKernelInvW w * (1 - (Complex.I * w) • v2)) *
        (∑ k ∈ Finset.Icc (1 : ℕ) M, w ^ k • B k (-(k : ℤ))) +
      (uKernelInvW w * (1 - (Complex.I * w) • v1 - (Complex.I * w) • v2)) * B 0 0 := by
  have hs : ∀ (k : ℤ), scaleSeries w (1 + uKernelInv * stepFactor k) = uKernelInvW w *
      (1 - (if 1 ≤ k then (Complex.I * w) • v1 else if k ≤ -1 then (Complex.I * w) • v2
        else (Complex.I * w) • v1 + (Complex.I * w) • v2)) := fun k ↦ by
    rw [uKernelInvW_eq_scaleSeries]
    by_cases h1 : 1 ≤ k
    · rw [← uKernelInv_mul_one_sub_I_v1 h1, ite_eq_left h1, map_mul, map_sub, map_one,
        map_smul, scaleSeries_v1, smul_smul]
    · by_cases h2 : k ≤ -1
      · rw [← uKernelInv_mul_one_sub_I_v2 h2, ite_eq_right h1, ite_eq_left h2, map_mul,
          map_sub, map_one, map_smul, scaleSeries_v2, smul_smul]
      · have hk0 : k = 0 := by omega
        subst hk0; rw [← uKernelInv_mul_one_sub_I_v1_sub_I_v2, ite_eq_right h1, ite_eq_right h2,
          sub_add_eq_sub_sub, map_mul, map_sub, map_sub, map_one, map_smul, map_smul,
          scaleSeries_v1, scaleSeries_v2, smul_smul, smul_smul]
  have hpart : Finset.Icc (-(M : ℤ)) M =
      insert (0 : ℤ) ((Finset.Icc (1 : ℕ) M).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Icc (1 : ℕ) M).image (fun k : ℕ ↦ -(k : ℤ))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨_, _⟩ ↦ ?_, fun h ↦ by rcases h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega⟩
    rcases lt_trichotomy k 0 with _ | rfl | _
    · exact Or.inr (Or.inr ⟨k.natAbs, ⟨by omega, by omega⟩, by omega⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k.natAbs, ⟨by omega, by omega⟩, by omega⟩)
  have hdisj : Disjoint ((Finset.Icc (1 : ℕ) M).image (fun k : ℕ ↦ (k : ℤ)))
      ((Finset.Icc (1 : ℕ) M).image (fun k : ℕ ↦ -(k : ℤ))) := by
    rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_image] at h1 h2
    obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, hab⟩ := h2; rw [Finset.mem_Icc] at ha hb; omega
  have h0not : (0 : ℤ) ∉ (Finset.Icc (1 : ℕ) M).image (fun k : ℕ ↦ (k : ℤ)) ∪
      (Finset.Icc (1 : ℕ) M).image (fun k : ℕ ↦ -(k : ℤ)) := by
    simp [Finset.mem_Icc]
  rw [hpart, Finset.sum_insert h0not, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have h0 : w ^ (0 : ℤ).natAbs • (scaleSeries w (1 + uKernelInv * stepFactor 0) *
      B (0 : ℤ).natAbs 0) =
      (uKernelInvW w * (1 - (Complex.I * w) • v1 - (Complex.I * w) • v2)) * B 0 0 := by
    rw [hs 0]; simp [sub_add_eq_sub_sub]
  have hp : ∑ k ∈ Finset.Icc (1 : ℕ) M, w ^ (k : ℤ).natAbs •
      (scaleSeries w (1 + uKernelInv * stepFactor k) * B (k : ℤ).natAbs k) =
      (uKernelInvW w * (1 - (Complex.I * w) • v1)) *
        (∑ k ∈ Finset.Icc (1 : ℕ) M, w ^ k • B k (k : ℤ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    rw [Int.natAbs_natCast, hs (k : ℤ), ite_eq_left (by omega), mul_smul_comm]
  have hn : ∑ k ∈ Finset.Icc (1 : ℕ) M, w ^ (-(k : ℤ)).natAbs •
      (scaleSeries w (1 + uKernelInv * stepFactor (-k)) * B (-(k : ℤ)).natAbs (-k)) =
      (uKernelInvW w * (1 - (Complex.I * w) • v2)) *
        (∑ k ∈ Finset.Icc (1 : ℕ) M, w ^ k • B k (-(k : ℤ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    rw [Int.natAbs_neg, Int.natAbs_natCast, hs (-(k : ℤ)), ite_eq_right (by omega),
      ite_eq_left (by omega), mul_smul_comm]
  rw [h0, hp, hn]; abel

private lemma sum_Icc_levelEigProj_one (B : ℕ → ℤ → ComplexTensorSeries) (n : ℕ) (β : ℤ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, levelEigProj (n - k.natAbs) (β - k) 1 * B k.natAbs k =
      if n = β.natAbs then B β.natAbs β else 0 := by
  have h1 : ∀ k ∈ Finset.Icc (-(n : ℤ)) n, levelEigProj (n - k.natAbs) (β - k) 1 * B k.natAbs k =
      if n = β.natAbs ∧ k = β then B β.natAbs β else 0 := fun k hk ↦ by
    have hkn := natAbs_le_of_mem_Icc hk; rw [levelEigProj_def, eigProj_one]
    by_cases hβk : β - k = 0
    · have hkβ : k = β := by omega
      subst hkβ; simp [homogeneousProj_one, show n - k.natAbs = 0 ↔ n = k.natAbs by omega]
    · simp [hβk, show ¬ (n = β.natAbs ∧ k = β) by omega]
  rw [Finset.sum_congr rfl h1]; by_cases hne : n = β.natAbs
  · rw [ite_eq_left hne, Finset.sum_eq_single β (fun _ _ hk ↦ ite_eq_right (fun h ↦ hk h.2))
      (fun hnot ↦ (hnot (mem_Icc_of_natAbs_le (by omega))).elim), ite_eq_left ⟨hne, rfl⟩]
  · rw [ite_eq_right hne]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (fun h ↦ hne h.1)

private lemma coeff_eigProj_genSeriesB_trunc {A : ℕ → ℤ → ComplexTensorSeries}
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (heig : ∀ n β, eigProj β (A n β) = A n β) (v : FreeMonoid (Fin 2)) (β : ℤ) {M : ℕ}
    (hLM : v.toList.length ≤ M) (hβM : β.natAbs ≤ M) (w : ℂ) :
    WordSeries.coeff v (eigProj β (genSeriesB (scaledCoeff A) w)) =
      ∑ m ∈ Finset.range (2 * M + 1),
        (if m ≤ M then WordSeries.coeff v (scaledCoeff A m β) else 0) * w ^ m := by
  set B := scaledCoeff A; set L := v.toList.length
  have hzero : ∀ (m : ℕ) (γ : ℤ), (m : ℤ) < |γ| ∨ L < m →
      w ^ m • WordSeries.homogeneousProj ℂ (Fin 2) L (B m γ) = 0 := fun m γ h ↦ by
    rcases h with hlt | hgt
    · rw [show B m γ = 0 from scaledCoeff_eq_zero_of_lt_abs A hlt, map_zero, smul_zero]
    · rw [homogeneousProj_scaledCoeff_eq_zero_of_lt hdeg hgt γ, smul_zero]
  have hfin : WordSeries.homogeneousProj ℂ (Fin 2) L (genSeriesB B w) =
      WordSeries.homogeneousProj ℂ (Fin 2) L
        (∑ γ ∈ Finset.Icc (-(M : ℤ)) M, ∑ m ∈ Finset.range (M + 1), w ^ m • B m γ) := by
    rw [homogeneousProj_genSeriesB, map_sum]
    have hinner : ∀ γ ∈ Finset.Icc (-(L : ℤ)) L,
        ∑ m ∈ Finset.Icc γ.natAbs L, w ^ m • WordSeries.homogeneousProj ℂ (Fin 2) L (B m γ) =
          WordSeries.homogeneousProj ℂ (Fin 2) L (∑ m ∈ Finset.range (M + 1), w ^ m • B m γ) :=
      fun γ _ ↦ by
        rw [map_sum]; simp_rw [map_smul]
        refine Finset.sum_subset (fun _ hm ↦ Finset.mem_range.mpr (by
          rw [Finset.mem_Icc] at hm; omega)) fun m hm hnot ↦ ?_
        rw [Finset.mem_range] at hm; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
        refine hzero m γ ?_; rcases hnot with h1 | h2
        · left; rw [Int.abs_eq_natAbs]; omega
        · right; omega
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun γ _ hnot ↦ ?_
    have hlt := lt_abs_of_not_mem_Icc hnot; rw [map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_; rw [map_smul]
    by_cases hm : (m : ℤ) < |γ|; · exact hzero m γ (Or.inl hm)
    · exact hzero m γ (Or.inr (by omega))
  have hsum : eigProj β (∑ γ ∈ Finset.Icc (-(M : ℤ)) M, ∑ m ∈ Finset.range (M + 1), w ^ m • B m γ) =
      ∑ m ∈ Finset.range (M + 1), w ^ m • B m β := by
    rw [map_sum, Finset.sum_eq_single β]
    · rw [map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_smul, eigProj_scaledCoeff heig, ite_eq_left rfl]
    · intro γ _ hγ; rw [map_sum]; refine Finset.sum_eq_zero fun _ _ ↦ by
        rw [map_smul, eigProj_scaledCoeff heig, ite_eq_right (Ne.symm hγ), smul_zero]
    · exact fun hnot ↦ (hnot (mem_Icc_of_natAbs_le hβM)).elim
  rw [show WordSeries.coeff v (eigProj β (genSeriesB B w)) =
      WordSeries.coeff v (levelEigProj L β (genSeriesB B w)) by
    rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left rfl],
    levelEigProj_comm, hfin, ← levelEigProj_comm, levelEigProj_def,
    WordSeries.coeff_homogeneousProj, ite_eq_left rfl, hsum, coeff_sum_finset]
  simp_rw [WordSeries.coeff_smul, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.range_mono (show M + 1 ≤ 2 * M + 1 by omega))
    fun m hm hnot ↦ by rw [Finset.mem_range] at hm hnot; rw [ite_eq_right (by omega), zero_mul]]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [Finset.mem_range] at hm; rw [ite_eq_left (by omega), mul_comm]

/-- Explicit representation of every scaled coefficient $b_n^\beta$ in terms of the diagonal
coefficients $b_{|k|}^k$ ($|k| \le n$), holding for all $n \in \mathbb{N}$ and
$\beta \in \mathbb{Z}$. -/
theorem scaledCoeff_eq_sum_diag {A : ℕ → ℤ → ComplexTensorSeries}
    (hA : IsEigenRecurrenceSeq A)
    (hdeg : ∀ i n β, i < n → WordSeries.homogeneousProj ℂ (Fin 2) i (A n β) = 0)
    (heig : ∀ n β, eigProj β (A n β) = A n β) (n : ℕ) (β : ℤ) :
    scaledCoeff A n β =
      (if n = β.natAbs then scaledCoeff A β.natAbs β else 0) +
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) *
            scaledCoeff A k.natAbs k := by
  set B := scaledCoeff A; ext v; set L := v.toList.length; set M := max L (max n β.natAbs)
  have hLM : L ≤ M := le_max_left _ _
  have hnM : n ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβM : β.natAbs ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpoly : ∀ w : ℂ, ∑ m ∈ Finset.range (2 * M + 1),
        (if m ≤ M then WordSeries.coeff v (B m β) else 0) * w ^ m =
      ∑ m ∈ Finset.range (2 * M + 1), (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        if k.natAbs ≤ m ∧ m - k.natAbs ≤ M then
          WordSeries.coeff v
            (levelEigProj (m - k.natAbs) (β - k) (1 + uKernelInv * stepFactor k) * B k.natAbs k)
        else 0) * w ^ m := fun w ↦ by
    rw [← coeff_eigProj_genSeriesB_trunc hdeg heig v β hLM hβM w,
      congrArg (fun X ↦ WordSeries.coeff v (eigProj β X)) (genSeriesB_eq hA w)]
    let Rfin : ComplexTensorSeries := ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      w ^ k.natAbs • (scaleSeries w (1 + uKernelInv * stepFactor k) * B k.natAbs k)
    have hdiag_trunc : ∀ (u : FreeMonoid (Fin 2)) (sgn : ℕ → ℤ), u.toList.length ≤ M →
        ∀ y, y.toList.length ≤ u.toList.length →
          WordSeries.coeff y (WordSeries.mk fun z ↦
            ∑ k ∈ Finset.Icc (1 : ℕ) z.toList.length, WordSeries.coeff z (B k (sgn k)) * w ^ k) =
          WordSeries.coeff y (∑ k ∈ Finset.Icc (1 : ℕ) M, w ^ k • B k (sgn k)) :=
      fun u sgn huM y hy ↦ by
        rw [WordSeries.coeff_mk, coeff_sum_finset]
        simp_rw [WordSeries.coeff_smul, smul_eq_mul, mul_comm (w ^ _)]
        refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun k hk hnot ↦ ?_
        rw [Finset.mem_Icc] at hk; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
        rw [coeff_scaledCoeff_eq_zero_of_length_lt hdeg (by omega), zero_mul]
    have hR_eq : WordSeries.homogeneousProj ℂ (Fin 2) L
        (uKernelInvW w * ((1 - (Complex.I * w) • v1) * genPosDiagB B w +
          (1 - (Complex.I * w) • v2) * genNegDiagB B w +
          (1 - (Complex.I * w) • v1 - (Complex.I * w) • v2) * B 0 0)) =
        WordSeries.homogeneousProj ℂ (Fin 2) L Rfin := by
      ext u; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj]
      by_cases hu : u.toList.length = L
      · rw [ite_eq_left hu, ite_eq_left hu, show Rfin = _ from sum_Icc_diag_split w B,
          mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, WordSeries.coeff_add,
          WordSeries.coeff_add, WordSeries.coeff_add, WordSeries.coeff_add]
        congr 1; congr 1
        · exact coeff_eq_of_eq_on_le_len (hdiag_trunc u (fun k ↦ (k : ℤ)) (by omega))
        · exact coeff_eq_of_eq_on_le_len (hdiag_trunc u (fun k ↦ -(k : ℤ)) (by omega))
      · rw [ite_eq_right hu, ite_eq_right hu]
    have hc := congrArg (fun X ↦ WordSeries.coeff v (eigProj β X)) hR_eq
    rw [← levelEigProj_comm, ← levelEigProj_comm, levelEigProj_def, levelEigProj_def,
      WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj,
      ite_eq_left rfl, ite_eq_left rfl] at hc
    rw [hc]; simp only [Rfin, map_sum, map_smul, coeff_sum_finset, WordSeries.coeff_smul,
      smul_eq_mul]
    have hterm : ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
        w ^ k.natAbs * WordSeries.coeff v
            (eigProj β (scaleSeries w (1 + uKernelInv * stepFactor k) * B k.natAbs k)) =
        ∑ m ∈ Finset.range (2 * M + 1), (if k.natAbs ≤ m ∧ m - k.natAbs ≤ M then
          WordSeries.coeff v
            (levelEigProj (m - k.natAbs) (β - k) (1 + uKernelInv * stepFactor k) * B k.natAbs k)
          else 0) * w ^ m := fun k hk ↦ by
      have hkM := natAbs_le_of_mem_Icc hk
      rw [eigProj_mul_of_eigProj_eq (by simpa using eigProj_scaledCoeff heig k.natAbs k k),
        ← scaleSeries_eigProj, coeff_scaleSeries_mul_eq_sum _ _ w v hLM, Finset.mul_sum]; symm
      rw [show ∑ m ∈ Finset.range (2 * M + 1), (if k.natAbs ≤ m ∧ m - k.natAbs ≤ M then
            WordSeries.coeff v
              (levelEigProj (m - k.natAbs) (β - k) (1 + uKernelInv * stepFactor k) * B k.natAbs k)
            else 0) * w ^ m =
          ∑ m ∈ (Finset.range (2 * M + 1)).filter (fun m ↦ k.natAbs ≤ m ∧ m - k.natAbs ≤ M),
            WordSeries.coeff v (levelEigProj (m - k.natAbs) (β - k)
              (1 + uKernelInv * stepFactor k) * B k.natAbs k) * w ^ m by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
      exact Finset.sum_nbij' (· - k.natAbs) (· + k.natAbs)
        (fun _ hm ↦ by rw [Finset.mem_filter] at hm; rw [Finset.mem_range]; omega)
        (fun _ hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]; omega)
        (fun _ hm ↦ by rw [Finset.mem_filter] at hm; omega) (fun _ _ ↦ by omega)
        (fun m hm ↦ by
          rw [Finset.mem_filter] at hm; rw [levelEigProj_def]
          have hpow : w ^ k.natAbs * w ^ (m - k.natAbs) = w ^ m := by
            rw [← pow_add, Nat.add_sub_of_le hm.2.1]
          linear_combination WordSeries.coeff v (WordSeries.homogeneousProj ℂ (Fin 2)
            (m - k.natAbs) (eigProj (β - k) (1 + uKernelInv * stepFactor k)) * B k.natAbs k) *
            hpow.symm)
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hcoeff := eq_coeff_of_sum_pow_eq hpoly (n := n) (by omega)
  rw [ite_eq_left hnM] at hcoeff; rw [hcoeff]
  have hrhs_simp : ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        (if k.natAbs ≤ n ∧ n - k.natAbs ≤ M then
          WordSeries.coeff v
            (levelEigProj (n - k.natAbs) (β - k) (1 + uKernelInv * stepFactor k) * B k.natAbs k)
        else 0) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, WordSeries.coeff v
        (levelEigProj (n - k.natAbs) (β - k) (1 + uKernelInv * stepFactor k) * B k.natAbs k) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨_, hkn, _⟩ ↦ abs_le.mp (by rw [Int.abs_eq_natAbs]; omega),
      fun hk ↦ ⟨Finset.mem_Icc.mp (mem_Icc_of_natAbs_le (le_trans (natAbs_le_of_mem_Icc
        (Finset.mem_Icc.mpr hk)) hnM)), natAbs_le_of_mem_Icc (Finset.mem_Icc.mpr hk), by omega⟩⟩
  rw [hrhs_simp, show ∑ k ∈ Finset.Icc (-(n : ℤ)) n, WordSeries.coeff v
        (levelEigProj (n - k.natAbs) (β - k) (1 + uKernelInv * stepFactor k) * B k.natAbs k) =
      WordSeries.coeff v (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        levelEigProj (n - k.natAbs) (β - k) 1 * B k.natAbs k) +
      WordSeries.coeff v (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * B k.natAbs k) by
      rw [coeff_sum_finset, coeff_sum_finset, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, add_mul, WordSeries.coeff_add],
    sum_Icc_levelEigProj_one B n β, ← WordSeries.coeff_add]

/-- Explicit diagonal representation specialized to the spectral coefficients `eigenCoeff a` of a
Frobenius coefficient sequence. -/
theorem scaledCoeff_eigenCoeff_eq_sum_diag {a : ℕ → RealTensorSeries}
    (ha : IsFrobeniusCoeffSeq a) (n : ℕ) (β : ℤ) :
    scaledCoeff (eigenCoeff a) n β =
      (if n = β.natAbs then scaledCoeff (eigenCoeff a) β.natAbs β else 0) +
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) *
            scaledCoeff (eigenCoeff a) k.natAbs k :=
  scaledCoeff_eq_sum_diag (isEigenRecurrenceSeq_eigenCoeff ha)
    (fun _ _ β h ↦ homogeneousProj_eigenCoeff_eq_zero_of_lt ha h β)
    (fun n β ↦ by simp) n β

end Papers.arxiv_2311_03279
