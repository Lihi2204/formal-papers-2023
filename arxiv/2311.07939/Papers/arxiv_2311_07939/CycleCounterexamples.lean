module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.Defs
public import Papers.arxiv_2311_07939.SystemMatrix

import PaperLib.Combinatorics.Digraph.WeightedLaplacian
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Directed-Cycle Spectral Counterexamples to Lemma 1 and Eq. (24)

Formalizes compiling counterexamples on admissible strongly connected weight-balanced directed
cycles documenting exact spectral discrepancies in `main_dsvm2.tex`
(`arXiv:2311.07939`):

* `Papers.«arxiv-2311.07939».halfDirectedCycle3`,
  `Papers.«arxiv-2311.07939».halfDirectedCycle3_isAdmissible`,
  `Papers.«arxiv-2311.07939».directedCycle3_nonreal_outer_product_counterexample`: counterexample to
  the non-zero-eigenvalue real-valuedness claim in Lemma 1 (`\label{lem_laplacian}`) on the
  admissible directed `3`-cycle `½ • directedCycle3`.
* `Papers.«arxiv-2311.07939».halfDirectedCycle12`,
  `Papers.«arxiv-2311.07939».halfDirectedCycle12_isAdmissible`,
  `Papers.«arxiv-2311.07939».directedCycle12_alphabar_instability_counterexample`: counterexample to
  the explicit step-size bound `0 < α < ᾱ` in Eq. (24) (`\label{eq_alphabar}`) on the admissible
  directed `12`-cycle with `W = A` and `H = I`.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Lemma 1 (`\label{lem_laplacian}`): `halfDirectedCycle3`, `halfDirectedCycle3_isAdmissible`,
    `directedCycle3_nonreal_outer_product_counterexample`.
  * Section III.C Eq. (24) (`\label{eq_alphabar}`): `halfDirectedCycle12`,
    `halfDirectedCycle12_isAdmissible`, `directedCycle12_alphabar_instability_counterexample`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Kronecker Matrix

namespace Papers.arxiv_2311_07939

section DirectedCycle3

/-- Scaled directed `3`-cycle weight matrix `½ • directedCycle3`, which satisfies Assumption 2
(`IsAdmissibleWeightMatrix`: nonnegative, loopless, out-weights `1/2 < 1`, weight-balanced,
strongly connected). -/
noncomputable def halfDirectedCycle3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ)⁻¹ • directedCycle3

theorem halfDirectedCycle3_def :
    halfDirectedCycle3 = (2 : ℝ)⁻¹ • directedCycle3 := rfl

theorem halfDirectedCycle3_not_isSymm : ¬ halfDirectedCycle3.IsSymm := by
  intro hsym
  have h01 : halfDirectedCycle3 1 0 = halfDirectedCycle3 0 1 := hsym.apply 0 1
  simp [halfDirectedCycle3] at h01

theorem halfDirectedCycle3_isAdmissible : IsAdmissibleWeightMatrix halfDirectedCycle3 := by
  have h3 := directedCycle3_properties
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact mul_nonneg (by positivity) (h3.1 i j)
  · intro i; fin_cases i <;> simp [halfDirectedCycle3]
  · intro i
    rw [outWeight_def, Fin.sum_univ_three]
    fin_cases i <;> simp [halfDirectedCycle3] <;> norm_num
  · intro i
    rw [outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp [halfDirectedCycle3]
  · intro i j
    have h01 : halfDirectedCycle3.supportDigraph.Adj 0 1 := by simp [halfDirectedCycle3]
    have h12 : halfDirectedCycle3.supportDigraph.Adj 1 2 := by simp [halfDirectedCycle3]
    have h20 : halfDirectedCycle3.supportDigraph.Adj 2 0 := by simp [halfDirectedCycle3]
    fin_cases i <;> fin_cases j
    exacts [.refl, .single h01, .tail (.single h01) h12, .tail (.single h12) h20, .refl,
      .single h12, .single h20, .tail (.single h20) h01, .refl]

/-- **Counterexample to the non-zero-eigenvalue real-valuedness claim in Lemma 1
(`\label{lem_laplacian}`)**: for the admissible strongly connected weight-balanced `3`-cycle
`halfDirectedCycle3`, the non-zero complex eigenvalue `λ = (ω - 1)/2` (with `ω = e^{2πi/3}`)
has normalized right and left eigenvectors `v, u` satisfying `u ⬝ᵥ v = 1` whose rank-one outer
product `R = vecMulVec v u` has strictly non-zero imaginary part `(R 0 1).im ≠ 0`. -/
theorem directedCycle3_nonreal_outer_product_counterexample :
    IsAdmissibleWeightMatrix halfDirectedCycle3 ∧
      ∃ (lam : ℂ) (v u : Fin 3 → ℂ),
        lam ≠ 0 ∧
        ((negOutLaplacian halfDirectedCycle3).map Complex.ofReal) *ᵥ v = lam • v ∧
        u ᵥ* ((negOutLaplacian halfDirectedCycle3).map Complex.ofReal) = lam • u ∧
        u ⬝ᵥ v = 1 ∧
        (vecMulVec v u 0 1).im ≠ 0 := by
  refine ⟨halfDirectedCycle3_isAdmissible, ?_⟩
  set ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hω_sq : ω * ω = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
    apply Complex.ext
    · simp only [ω, Complex.mul_re]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · simp only [ω, Complex.mul_im]; ring
  have hω_cube : ω * (ω * ω) = 1 := by
    rw [hω_sq]
    apply Complex.ext
    · simp only [ω, Complex.mul_re, Complex.one_re]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · simp only [ω, Complex.mul_im, Complex.one_im]; ring
  set lam : ℂ := (ω - 1) / 2
  set v : Fin 3 → ℂ := ![1, ω, ω * ω]
  set u : Fin 3 → ℂ := ![(1 : ℂ) / 3, (ω * ω) / 3, ω / 3]
  have hW_entry : ∀ i j : Fin 3,
      ((negOutLaplacian halfDirectedCycle3).map Complex.ofReal) i j =
        if j = i + 1 then (1 / 2 : ℂ) else if i = j then -(1 / 2 : ℂ) else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [halfDirectedCycle3, negOutLaplacian_apply, outWeight_def]
  refine ⟨lam, v, u, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have him := congrArg Complex.im h0
    simp [lam, ω] at him
  · ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, hW_entry]
    fin_cases i
    · simp [v, lam]; ring
    · simp [v, lam]; ring
    · simp [v, lam]; linear_combination -(1 / 2 : ℂ) * hω_cube
  · ext j
    simp only [vecMul, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, hW_entry]
    fin_cases j
    · simp [u, lam]; ring
    · simp [u, lam]; linear_combination -(1 / 6 : ℂ) * hω_cube
    · simp [u, lam]; ring
  · simp only [dotProduct, Fin.sum_univ_three, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (2 / 3 : ℂ) * hω_cube
  · simp only [vecMulVec_apply, v, u, Matrix.cons_val_zero, Matrix.cons_val_one, hω_sq]
    simp only [one_mul, Complex.div_ofNat_im]
    have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    intro h0
    have : Real.sqrt 3 = 0 := by linarith
    exact hsqrt this

end DirectedCycle3

section DirectedCycle12

private lemma fin12_ne_add_one (i : Fin 12) : i ≠ i + 1 := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one] at h1
  omega

/-- Directed `12`-cycle weight matrix with uniform link weight `1/2`: satisfies Assumption 2
(`IsAdmissibleWeightMatrix`: nonnegative, loopless, out-weights `1/2 < 1`, weight-balanced,
strongly connected). -/
noncomputable def halfDirectedCycle12 : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then (1 / 2 : ℝ) else 0

theorem halfDirectedCycle12_isAdmissible : IsAdmissibleWeightMatrix halfDirectedCycle12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; simp only [halfDirectedCycle12, Matrix.of_apply]; split_ifs <;> norm_num
  · intro i; simp only [halfDirectedCycle12, Matrix.of_apply, fin12_ne_add_one i, ↓reduceIte]
  · intro i
    rw [Matrix.outWeight_def]
    have hsum : (∑ j : Fin 12, halfDirectedCycle12 i j) = (1 / 2 : ℝ) := by
      simp [halfDirectedCycle12, Finset.sum_ite_eq']
    rw [hsum]; norm_num
  · intro i
    rw [Matrix.outWeight_def, Matrix.inWeight_def]
    have h1 : (∑ j : Fin 12, halfDirectedCycle12 i j) = (1 / 2 : ℝ) := by
      simp [halfDirectedCycle12, Finset.sum_ite_eq']
    have h2 : (∑ j : Fin 12, halfDirectedCycle12 j i) = (1 / 2 : ℝ) := by
      have heq : ∀ j : Fin 12, (i = j + 1) ↔ (j = i - 1) := fun j ↦ by
        constructor
        · intro h; rw [h]; abel
        · intro h; rw [h]; abel
      simp [halfDirectedCycle12, heq, Finset.sum_ite_eq']
    rw [h1, h2]
  · intro i j
    have hstep : ∀ k : Fin 12, halfDirectedCycle12.supportDigraph.Adj k (k + 1) := fun k ↦ by
      simp [halfDirectedCycle12]
    have hpow : ∀ d : ℕ, ∀ k : Fin 12,
        Relation.ReflTransGen halfDirectedCycle12.supportDigraph.Adj k (k + Fin.ofNat 12 d) := by
      intro d
      induction d with
      | zero => intro k; simpa using Relation.ReflTransGen.refl
      | succ d ih =>
        intro k
        have hadd : k + Fin.ofNat 12 (d + 1) = (k + Fin.ofNat 12 d) + 1 := by
          ext; simp [Fin.val_add, Nat.add_assoc]
        rw [hadd]
        exact (ih k).tail (hstep _)
    have hj : j = i + Fin.ofNat 12 (j - i).val := by
      ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_sub]
      omega
    rw [hj]
    exact hpow (j - i).val i

/-- **Counterexample to the explicit step-size bound Eq. (24) (`\label{eq_alphabar}`)**:
On the admissible weight-balanced strongly connected directed `12`-cycle
`W = A = halfDirectedCycle12` with `m = 1` and homogeneous quadratic cost `f_i(x) = x² / 2`
(`H_i = 1`, `γ = 1`), the smallest nonzero `|Re(λ)|` of `W̄` is
`ᾱ = (1 - √3/2) / 2 ≈ 0.066987`. Yet for `α = 3 / 50 = 0.06`, which strictly satisfies
`0 < α < ᾱ`, the system matrix `M(α)` has a complex eigenvalue `λ` with strictly positive real
part `λ.re > 0`. -/
theorem directedCycle12_alphabar_instability_counterexample :
    IsAdmissibleWeightMatrix halfDirectedCycle12 ∧
      (∀ z : ℂ, ((negOutLaplacian halfDirectedCycle12).map Complex.ofReal).charpoly.IsRoot z →
        z ≠ 0 → (1 - Real.sqrt 3 / 2) / 2 ≤ |z.re|) ∧
      (0 : ℝ) < (3 / 50 : ℝ) ∧
      (3 / 50 : ℝ) < (1 - Real.sqrt 3 / 2) / 2 ∧
      ∃ lam : ℂ,
        ((systemMatrix halfDirectedCycle12 halfDirectedCycle12
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (3 / 50 : ℝ)).map Complex.ofReal).charpoly.IsRoot lam ∧
        0 < lam.re := by
  set W := halfDirectedCycle12
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 44 / 25 := by nlinarith
  have halpha_lt : (3 / 50 : ℝ) < (1 - Real.sqrt 3 / 2) / 2 := by linarith
  set ζ : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩
  have hζ_norm : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by dsimp [ζ]; nlinarith
  have hζ2 : ζ ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
    apply Complex.ext <;> simp only [sq, ζ, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hζ3 : ζ ^ 3 = ⟨0, 1⟩ := by
    rw [show ζ ^ 3 = ζ ^ 2 * ζ by ring, hζ2]
    apply Complex.ext <;> simp only [ζ, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hζ6 : ζ ^ 6 = -1 := by
    rw [show ζ ^ 6 = (ζ ^ 3) ^ 2 by ring, hζ3]
    apply Complex.ext <;> simp [sq]
  have hζ12 : ζ ^ 12 = 1 := by
    calc ζ ^ 12 = (ζ ^ 6) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hζ6]
      _ = 1 := by norm_num
  set μ : ℂ := (ζ - 1) / 2
  set v : Fin 12 → ℂ := fun i ↦ ζ ^ i.val
  have hv_ne : v ≠ 0 := by
    intro h0; have := congrFun h0 0; simp [v] at this
  have hW_row : ∀ i j : Fin 12,
      ((negOutLaplacian W).map Complex.ofReal) i j =
        if j = i + 1 then (1 / 2 : ℂ) else if i = j then -(1 / 2 : ℂ) else 0 := by
    intro i j
    have hne : i ≠ i + 1 := fin12_ne_add_one i
    have hout : W.outWeight i = 1 / 2 := by
      rw [Matrix.outWeight_def]; simp [W, halfDirectedCycle12, Finset.sum_ite_eq']
    rw [Matrix.map_apply, negOutLaplacian_apply]
    by_cases h1 : j = i + 1
    · subst h1
      simp only [hne, ↓reduceIte, sub_zero]
      simp [W, halfDirectedCycle12]
    · by_cases h2 : i = j
      · subst h2
        have h0 : W i i = 0 := by simp [W, halfDirectedCycle12, hne]
        simp only [h1, ↓reduceIte, hout, h0, zero_sub]
        norm_num
      · simp [W, halfDirectedCycle12, h1, h2]
  have hv_eig : ((negOutLaplacian W).map Complex.ofReal) *ᵥ v = μ • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hW_row]
    have hsum : (∑ j : Fin 12,
        (if j = i + 1 then (1 / 2 : ℂ) else if i = j then -(1 / 2 : ℂ) else 0) * v j) =
        (1 / 2 : ℂ) * v (i + 1) - (1 / 2 : ℂ) * v i := by
      have hne : i ≠ i + 1 := fin12_ne_add_one i
      rw [Finset.sum_eq_add (i + 1) i hne.symm]
      · simp [hne]; ring
      · intro j _ ⟨hj1, hj2⟩; simp [hj1, Ne.symm hj2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hv_succ : v (i + 1) = ζ * v i := by
      dsimp [v]
      by_cases hi11 : i.val = 11
      · have hval : (i + 1).val = 0 := by
          have := i.isLt
          simp only [Fin.val_add, Fin.val_one]
          omega
        rw [hval, hi11, pow_zero, ← pow_succ', hζ12]
      · have hval : (i + 1).val = i.val + 1 := by
          have := i.isLt
          simp only [Fin.val_add, Fin.val_one]
          omega
        rw [hval, pow_succ']
    rw [hv_succ]; dsimp [μ]; ring
  have hgap : ∀ z : ℂ, ((negOutLaplacian W).map Complex.ofReal).charpoly.IsRoot z →
      z ≠ 0 → (1 - Real.sqrt 3 / 2) / 2 ≤ |z.re| := by
    intro z hz hz_ne
    have hdet : (z • 1 - (negOutLaplacian W).map Complex.ofReal).det = 0 := by
      have h0 := (Matrix.eval_charpoly ((negOutLaplacian W).map Complex.ofReal) z).symm.trans hz
      have hsc : Matrix.scalar (Fin 12) z = z • (1 : Matrix (Fin 12) (Fin 12) ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rwa [hsc] at h0
    obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hw_eq
    have hrec : ∀ i : Fin 12, w (i + 1) = (2 * z + 1) * w i := by
      intro i
      have hi := congrFun hw_eq i
      have hne : i ≠ i + 1 := fin12_ne_add_one i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
        dotProduct, hW_row] at hi
      have hsum : (∑ j : Fin 12,
          (if j = i + 1 then (1 / 2 : ℂ) else if i = j then -(1 / 2 : ℂ) else 0) * w j) =
          (1 / 2 : ℂ) * w (i + 1) - (1 / 2 : ℂ) * w i := by
        rw [Finset.sum_eq_add (i + 1) i hne.symm]
        · simp [hne]; ring
        · intro j _ ⟨hj1, hj2⟩; simp [hj1, Ne.symm hj2]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hi
      linear_combination -2 * hi
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    have hpow : ∀ d : ℕ, w (i₀ + Fin.ofNat 12 d) = (2 * z + 1) ^ d * w i₀ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hadd : i₀ + Fin.ofNat 12 (d + 1) = (i₀ + Fin.ofNat 12 d) + 1 := by
          ext; simp [Fin.val_add, Nat.add_assoc]
        rw [hadd, hrec, ih, pow_succ']; ring
    have h12 : (2 * z + 1) ^ 12 = 1 := by
      have h := hpow 12
      have h0 : Fin.ofNat 12 12 = 0 := by ext; simp
      rw [h0, add_zero] at h
      have h' : ((2 * z + 1) ^ 12 - 1) * w i₀ = 0 := by linear_combination h.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hi₀)
    set ξ : ℂ := 2 * z + 1
    have hξ_ne1 : ξ ≠ 1 := fun h ↦ hz_ne (by linear_combination (1 / 2 : ℂ) * h)
    have hξ_norm : ‖ξ‖ = 1 := by
      have hpow_norm : ‖ξ‖ ^ 12 = 1 := by rw [← norm_pow, h12, norm_one]
      have hnn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
      nlinarith [pow_nonneg hnn 2, pow_nonneg hnn 4, pow_nonneg hnn 6,
        show ‖ξ‖ ^ 12 - 1 = (‖ξ‖ - 1) * (‖ξ‖ + 1) * (‖ξ‖ ^ 2 + 1) *
          (‖ξ‖ ^ 4 + ‖ξ‖ ^ 2 + 1) * (‖ξ‖ ^ 4 - ‖ξ‖ ^ 2 + 1) by ring,
        show (0 : ℝ) < (‖ξ‖ + 1) * (‖ξ‖ ^ 2 + 1) * (‖ξ‖ ^ 4 + ‖ξ‖ ^ 2 + 1) *
          (‖ξ‖ ^ 4 - ‖ξ‖ ^ 2 + 1) by
          have h4 : 0 < ‖ξ‖ ^ 4 - ‖ξ‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1 / 2)]
          positivity]
    have hcs : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq ξ
      rw [Complex.normSq_apply, hξ_norm, one_pow] at h; linarith
    have hξ6_sq : (ξ ^ 6) ^ 2 = 1 := by rw [← pow_mul]; exact h12
    have hξ6_pm : ξ ^ 6 = 1 ∨ ξ ^ 6 = -1 := by
      have h : (ξ ^ 6 - 1) * (ξ ^ 6 + 1) = 0 := by linear_combination hξ6_sq
      rcases mul_eq_zero.mp h with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hre6' : (ξ ^ 6).re = 32 * ξ.re ^ 6 - 48 * ξ.re ^ 4 + 18 * ξ.re ^ 2 - 1 := by
      have him2 : ξ.im ^ 2 = 1 - ξ.re ^ 2 := by linarith
      have hre2 : (ξ ^ 2).re = 2 * ξ.re ^ 2 - 1 := by
        simp only [sq, Complex.mul_re]; linarith
      have him2_2 : (ξ ^ 2).im = 2 * ξ.re * ξ.im := by
        simp only [sq, Complex.mul_im]; ring
      have hre3 : (ξ ^ 3).re = 4 * ξ.re ^ 3 - 3 * ξ.re := by
        rw [show ξ ^ 3 = ξ ^ 2 * ξ by ring, Complex.mul_re, hre2, him2_2, mul_assoc, ← sq, him2]
        ring
      have hre6_from_3 : (ξ ^ 6).re = 2 * (ξ ^ 3).re ^ 2 - 1 := by
        have hnorm3 : (ξ ^ 3).re ^ 2 + (ξ ^ 3).im ^ 2 = 1 := by
          have h := Complex.normSq_eq_norm_sq (ξ ^ 3)
          rw [Complex.normSq_apply, norm_pow, hξ_norm, one_pow, one_pow] at h; linarith
        rw [show ξ ^ 6 = (ξ ^ 3) * (ξ ^ 3) by ring, Complex.mul_re]
        linarith
      rw [hre6_from_3, hre3]; ring
    have hc_le : ξ.re ≤ Real.sqrt 3 / 2 := by
      have hc_ne1 : ξ.re ≠ 1 := by
        intro hc1
        have hs0 : ξ.im = 0 := by nlinarith [sq_nonneg ξ.im]
        exact hξ_ne1 (Complex.ext hc1 hs0)
      rcases hξ6_pm with h6 | h6
      · have hre1 : (ξ ^ 6).re = 1 := by rw [h6]; simp
        rw [hre6'] at hre1
        have hfac : 2 * (ξ.re - 1) * (ξ.re + 1) * (2 * ξ.re - 1) ^ 2 * (2 * ξ.re + 1) ^ 2 = 0 := by
          linarith
        have hcases : ξ.re = -1 ∨ ξ.re = 1 / 2 ∨ ξ.re = -1 / 2 := by
          have h1 : ξ.re - 1 ≠ 0 := sub_ne_zero.mpr hc_ne1
          rcases mul_eq_zero.mp hfac with h | h
          · rcases mul_eq_zero.mp h with h | h
            · rcases mul_eq_zero.mp h with h | h
              · rcases mul_eq_zero.mp h with h | h
                · norm_num at h
                · exact absurd h h1
              · left; linarith
            · right; left; have := sq_eq_zero_iff.mp h; linarith
          · right; right; have := sq_eq_zero_iff.mp h; linarith
        rcases hcases with hc | hc | hc <;> rw [hc] <;> nlinarith
      · have hre_m1 : (ξ ^ 6).re = -1 := by rw [h6]; simp
        rw [hre6'] at hre_m1
        have hfac : 2 * ξ.re ^ 2 * (4 * ξ.re ^ 2 - 3) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h | h
        · rcases mul_eq_zero.mp h with h | h
          · norm_num at h
          · have hc0 : ξ.re = 0 := sq_eq_zero_iff.mp h
            rw [hc0]; positivity
        · have hsq : 4 * ξ.re ^ 2 - 3 = 0 := sq_eq_zero_iff.mp h
          nlinarith
    have hz_re_eq : z.re = (ξ.re - 1) / 2 := by
      have h : ξ.re = 2 * z.re + 1 := by simp [ξ]
      linarith
    rw [hz_re_eq, abs_of_nonpos (by linarith)]
    linarith
  set α : ℝ := 3 / 50
  set Δ : ℂ := ((α : ℂ) - 2 * μ) ^ 2 - 4 * μ ^ 2
  have hΔ_eq : Δ = (α : ℂ) ^ 2 - 4 * (α : ℂ) * μ := by dsimp [Δ]; ring
  have hΔ_re : Δ.re = 309 / 2500 - 3 * Real.sqrt 3 / 50 := by
    rw [hΔ_eq]
    simp [μ, ζ, α, sq]
    ring
  have hΔ_im : Δ.im = -(3 / 50 : ℝ) := by
    rw [hΔ_eq]
    simp [μ, ζ, α, sq]
    ring
  set a : ℝ := Real.sqrt ((‖Δ‖ + Δ.re) / 2)
  set b : ℝ := -Real.sqrt ((‖Δ‖ - Δ.re) / 2)
  set s : ℂ := ⟨a, b⟩
  have hnorm_ge : |Δ.re| ≤ ‖Δ‖ := Complex.abs_re_le_norm Δ
  have hnorm_sq : ‖Δ‖ ^ 2 = Δ.re ^ 2 + Δ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have ha_sq : a ^ 2 = (‖Δ‖ + Δ.re) / 2 := Real.sq_sqrt (by linarith [neg_le_abs Δ.re])
  have hb_sq : b ^ 2 = (‖Δ‖ - Δ.re) / 2 := by
    change (-Real.sqrt ((‖Δ‖ - Δ.re) / 2)) ^ 2 = _
    rw [neg_sq]; exact Real.sq_sqrt (by linarith [le_abs_self Δ.re])
  have hs_sq : s ^ 2 = Δ := by
    apply Complex.ext
    · simp only [sq, s, Complex.mul_re]
      linarith [ha_sq, hb_sq]
    · simp only [sq, s, Complex.mul_im]
      have hab : a * (-b) = 3 / 50 / 2 := by
        change Real.sqrt ((‖Δ‖ + Δ.re) / 2) * (- -Real.sqrt ((‖Δ‖ - Δ.re) / 2)) = _
        rw [neg_neg, ← Real.sqrt_mul (by linarith [neg_le_abs Δ.re])]
        have hprod : (‖Δ‖ + Δ.re) / 2 * ((‖Δ‖ - Δ.re) / 2) = (3 / 100 : ℝ) ^ 2 := by
          have : (‖Δ‖ + Δ.re) * (‖Δ‖ - Δ.re) = Δ.im ^ 2 := by linarith [hnorm_sq]
          rw [hΔ_im] at this
          linarith
        rw [hprod, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hΔ_im]; linarith
  set lam : ℂ := (2 * μ - (α : ℂ) + s) / 2
  have hμ_re : μ.re = (Real.sqrt 3 / 2 - 1) / 2 := by
    simp [μ, ζ]
  have hlam_re : lam.re = (2 * μ.re - α + a) / 2 := by
    simp [lam, s]
  have hquad_lam : (lam - μ) ^ 2 + (α : ℂ) * lam = 0 := by
    have h1 : (2 * lam - (2 * μ - (α : ℂ))) ^ 2 = Δ := by
      have : 2 * lam - (2 * μ - (α : ℂ)) = s := by
        change 2 * ((2 * μ - (α : ℂ) + s) / 2) - (2 * μ - (α : ℂ)) = s; ring
      rw [this, hs_sq]
    have hΔ_def : Δ = ((α : ℂ) - 2 * μ) ^ 2 - 4 * μ ^ 2 := rfl
    rw [hΔ_def] at h1
    linear_combination (1 / 4 : ℂ) * h1
  have hlam_re_pos : 0 < lam.re := by
    have hlo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by nlinarith
    have hhi : Real.sqrt 3 < (1733 / 1000 : ℝ) := by nlinarith
    have hΔre_lo : (196 / 10000 : ℝ) < Δ.re := by rw [hΔ_re]; linarith
    have hΔre_sq_lo : (196 / 10000 : ℝ) ^ 2 < Δ.re ^ 2 := by
      have hpos : (0 : ℝ) ≤ 196 / 10000 := by norm_num
      exact pow_lt_pow_left₀ hΔre_lo hpos two_ne_zero
    have hnorm_sq_lo : (63 / 1000 : ℝ) ^ 2 < Δ.re ^ 2 + Δ.im ^ 2 := by
      rw [hΔ_im]
      have hnum : (63 / 1000 : ℝ) ^ 2 < (196 / 10000 : ℝ) ^ 2 + (-(3 / 50 : ℝ)) ^ 2 := by norm_num
      have hadd : (196 / 10000 : ℝ) ^ 2 + (-(3 / 50 : ℝ)) ^ 2 < Δ.re ^ 2 + (-(3 / 50 : ℝ)) ^ 2 := by
        gcongr
      exact hnum.trans hadd
    have hnorm_lo : (63 / 1000 : ℝ) < ‖Δ‖ := by
      have hsq : (63 / 1000 : ℝ) ^ 2 < ‖Δ‖ ^ 2 := hnorm_sq ▸ hnorm_sq_lo
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg Δ) hsq
    have ha_sq_lo : (413 / 10000 : ℝ) < a ^ 2 := by
      rw [ha_sq]
      linarith [hΔre_lo, hnorm_lo]
    have htgt : 53 / 50 - Real.sqrt 3 / 2 < a := by
      have hpos_t : 0 < 53 / 50 - Real.sqrt 3 / 2 := by linarith [hhi]
      have h1 : 53 / 50 - Real.sqrt 3 / 2 < 194 / 1000 := by linarith [hlo]
      have h2 : (194 / 1000 : ℝ) ^ 2 < 413 / 10000 := by norm_num
      have h3 : (53 / 50 - Real.sqrt 3 / 2) ^ 2 < (194 / 1000 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h1 hpos_t.le two_ne_zero
      have hsq_t : (53 / 50 - Real.sqrt 3 / 2) ^ 2 < a ^ 2 := lt_trans h3 (lt_trans h2 ha_sq_lo)
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq_t
    linarith [hμ_re, hlam_re, htgt]
  have hlam_root : ((systemMatrix W W (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) α).map
      Complex.ofReal).charpoly.IsRoot lam := by
    have h1 : (hessianBlockDiag (fun _ : Fin 12 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))).map
        Complex.ofReal = 1 := by
      ext ⟨a1, b1⟩ ⟨c1, d1⟩
      fin_cases b1; fin_cases d1
      by_cases h : a1 = c1 <;> simp [hessianBlockDiag_apply, Matrix.one_apply, h]
    rw [Polynomial.IsRoot, eval_charpoly_systemMatrix, h1]
    set w : Fin 12 × Fin 1 → ℂ := fun p ↦ v p.1
    set MW : Matrix (Fin 12 × Fin 1) (Fin 12 × Fin 1) ℂ :=
      (negOutLaplacian W ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, ?_, ?_⟩
    · intro h0
      exact hv_ne (funext fun i ↦ congrFun h0 (i, (0 : Fin 1)))
    · have hWv : MW *ᵥ w = μ • w := by
        ext ⟨u, j⟩
        fin_cases j
        have hu := congrFun hv_eig u
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [MW, w, Fin.sum_univ_one, Matrix.map_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Pi.smul_apply, smul_eq_mul]
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hu
      have hsub1 : (lam • (1 : Matrix (Fin 12 × Fin 1) (Fin 12 × Fin 1) ℂ) - MW) *ᵥ w =
          (lam - μ) • w := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hWv, ← sub_smul]
      have hmul : ((lam • 1 - MW) * (lam • 1 - MW) + ((α : ℂ) * lam) • 1) *ᵥ w =
          ((lam - μ) ^ 2 + (α : ℂ) * lam) • w := by
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hsub1, Matrix.mulVec_smul, hsub1,
          smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul, sq]
      rw [hmul, hquad_lam, zero_smul]
  exact ⟨halfDirectedCycle12_isAdmissible, hgap, by norm_num, halpha_lt, lam, hlam_root,
    hlam_re_pos⟩

/-- **Counterexample to discrete-time step-size selection in Algorithm 1 / Eq. (35)
(`\label{eq_Tbound_d}`)**: choosing `α = 3/50 ∈ (0, ᾱ)` according to Eq. (24) on
`W = A = halfDirectedCycle12` with `H = I` (`γ = 1`) produces an eigenvalue `1 + η * lam` of
`M_d(η, α) = I + η M(α)` with `‖1 + η * lam‖ > 1` for **every** positive sampling step `η > 0`
(in particular for every `η > 0` satisfying Eq. (35)). -/
theorem directedCycle12_discrete_eta_bound_counterexample :
    IsAdmissibleWeightMatrix halfDirectedCycle12 ∧
      (0 : ℝ) < (3 / 50 : ℝ) ∧
      (3 / 50 : ℝ) < (1 - Real.sqrt 3 / 2) / 2 ∧
      ∀ (η : ℝ), 0 < η →
        ∃ μ : ℂ,
          ((eulerSystemMatrix halfDirectedCycle12 halfDirectedCycle12
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) η (3 / 50 : ℝ)).map
              Complex.ofReal).charpoly.IsRoot μ ∧
          1 < ‖μ‖ := by
  obtain ⟨hadm, _, hα_pos, hα_lt, lam, hlam_root, hlam_re⟩ :=
    directedCycle12_alphabar_instability_counterexample
  refine ⟨hadm, hα_pos, hα_lt, fun η hη ↦ ⟨1 + (η : ℂ) * lam, ?_, ?_⟩⟩
  · have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have hsc : ∀ c : ℂ, Matrix.scalar ((Fin 12 × Fin 1) ⊕ (Fin 12 × Fin 1)) c =
        c • (1 : Matrix ((Fin 12 × Fin 1) ⊕ (Fin 12 × Fin 1))
          ((Fin 12 × Fin 1) ⊕ (Fin 12 × Fin 1)) ℂ) := fun c ↦ by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc]
    have hmat : (1 + (η : ℂ) * lam) • 1 -
        (eulerSystemMatrix halfDirectedCycle12 halfDirectedCycle12
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) η (3 / 50 : ℝ)).map Complex.ofReal =
        (η : ℂ) • (lam • 1 - (systemMatrix halfDirectedCycle12 halfDirectedCycle12
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (3 / 50 : ℝ)).map Complex.ofReal) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, eulerSystemMatrix_def,
        Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
        ring
      · simp [hij]
    rw [hmat, Matrix.det_smul]
    have h0 := (Matrix.eval_charpoly _ lam).symm.trans hlam_root
    rw [hsc] at h0
    rw [h0, mul_zero]
  · have hre : 1 < (1 + (η : ℂ) * lam).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [mul_pos hη hlam_re]
    exact hre.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))

end DirectedCycle12

section DiscreteAlphabarEtaCounterexample

/-- **Counterexample to the discrete-time `α η` step-size bound Eq. (31)
(`\label{eq_alphabar_eta}`)**: on the admissible symmetric `2`-node network `W = A` with
off-diagonal link weight `1/2` (`w̄_max = 1/2`), `H = I` (`γ = 1`), sampling step
`η = 3/2 ∈ (0, 1 / w̄_max)`, and `α = 1/6`:
1. The non-unit eigenvalue of `P_w = I + η W̄` is `-1/2`, so `λ_max = |-1/2| = 1/2` and the RHS of
   Eq. (31) is `(1 - λ_max) / γ = 1/2`;
2. `0 < α * η = 1/4 < 1/2`, strictly satisfying Eq. (31) (as well as `0 < α < ᾱ = 1` of Eq. (24));
3. Yet `M_d(η, α) = I + η M(α)` has the real eigenvalue `μ = -5/4` with `‖μ‖ = 5/4 > 1` strictly
   outside the closed unit disk. -/
theorem twoNode_discrete_alphabar_eta_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
    let η : ℝ := 3 / 2
    let α : ℝ := 1 / 6
    IsAdmissibleWeightMatrix W ∧
      W.IsSymm ∧
      0 < η ∧ η * maxNegOutLaplacianDiag W < 1 ∧
      (∀ z : ℂ, ((eulerConsensusMatrix W η).map Complex.ofReal).charpoly.IsRoot z →
        z = 1 ∨ z = -(1 / 2 : ℂ)) ∧
      0 < α * η ∧ α * η < (1 - (1 / 2 : ℝ)) / 1 ∧
      ((eulerSystemMatrix W W (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) η α).map
        Complex.ofReal).charpoly.IsRoot (-(5 / 4 : ℂ)) ∧
      1 < ‖(-(5 / 4 : ℂ))‖ := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
  set η : ℝ := 3 / 2
  set α : ℝ := 1 / 6
  have hW_symm : W.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hW_adm : IsAdmissibleWeightMatrix W := by
    refine ⟨?_, ?_, ?_, hW_symm.isWeightBalanced, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [W]
    · intro i; fin_cases i <;> simp [W]
    · intro i; rw [Matrix.outWeight_def, Fin.sum_univ_two]; fin_cases i <;> simp [W] <;> norm_num
    · have h01 : W.supportDigraph.Adj 0 1 := by simp [W]
      have h10 : W.supportDigraph.Adj 1 0 := by simp [W]
      intro i j; fin_cases i <;> fin_cases j
      exacts [.refl, .single h01, .single h10, .refl]
  have hwmax : maxNegOutLaplacianDiag W = 1 / 2 := by
    apply le_antisymm
    · rw [maxNegOutLaplacianDiag_def]
      simp only [Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> simp [negOutLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_two, W]
    · have h0 := abs_negOutLaplacian_diag_le_max W 0
      have hval : |negOutLaplacian W 0 0| = 1 / 2 := by
        simp [negOutLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_two, W]
      linarith
  have heuler_roots : ∀ z : ℂ,
      ((eulerConsensusMatrix W η).map Complex.ofReal).charpoly.IsRoot z →
        z = 1 ∨ z = -(1 / 2 : ℂ) := by
    intro z hz
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two] at hz
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      eulerConsensusMatrix_apply, negOutLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_two,
      W, η, Fin.isValue] at hz
    norm_num at hz
    have hfac : (z - 1) * (z + 1 / 2) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (by linear_combination h2)
  have hroot_sys : ((systemMatrix W W (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) α).map
      Complex.ofReal).charpoly.IsRoot (-(3 / 2 : ℂ)) := by
    rw [Polynomial.IsRoot, eval_charpoly_systemMatrix]
    set v : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 0 then 1 else -1
    have hv_ne : v ≠ 0 := by intro h0; have := congrFun h0 (0, 0); simp [v] at this
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
    have h1 : (hessianBlockDiag (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))).map
        Complex.ofReal = 1 := by
      ext ⟨a1, b1⟩ ⟨c1, d1⟩
      fin_cases b1; fin_cases d1
      by_cases h : a1 = c1 <;> simp [hessianBlockDiag_apply, Matrix.one_apply, h]
    rw [h1]
    set MW : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
      (negOutLaplacian W ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal
    have hWv : MW *ᵥ v = (-1 : ℂ) • v := by
      ext ⟨i, k⟩
      fin_cases k
      fin_cases i <;>
        simp [MW, v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, negOutLaplacian_apply, Matrix.outWeight_def, W] <;> norm_num
    have hsub : ((-(3 / 2 : ℂ)) • 1 - MW) *ᵥ v = (-(1 / 2 : ℂ)) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hWv, ← sub_smul]
      norm_num
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_smul, hsub, smul_smul,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul]
    have hcoef : (-(1 / 2 : ℂ)) * (-(1 / 2 : ℂ)) + (α : ℂ) * (-(3 / 2 : ℂ)) = 0 := by
      dsimp [α]; norm_num
    rw [hcoef, zero_smul]
  have hroot_md : ((eulerSystemMatrix W W (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) η α).map
      Complex.ofReal).charpoly.IsRoot (-(5 / 4 : ℂ)) := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have hsc : ∀ c : ℂ, Matrix.scalar ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) c =
        c • (1 : Matrix ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1))
          ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℂ) := fun c ↦ by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc]
    have hmat : (-(5 / 4 : ℂ)) • 1 -
        (eulerSystemMatrix W W (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) η α).map Complex.ofReal =
        (η : ℂ) • ((-(3 / 2 : ℂ)) • 1 -
          (systemMatrix W W (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) α).map Complex.ofReal) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, eulerSystemMatrix_def,
        Matrix.add_apply, Matrix.one_apply, smul_eq_mul, η]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
        norm_num
        ring
      · simp [hij]
    rw [hmat, Matrix.det_smul]
    have h0 := (Matrix.eval_charpoly _ (-(3 / 2 : ℂ))).symm.trans hroot_sys
    rw [hsc] at h0
    rw [h0, mul_zero]
  refine ⟨hW_adm, hW_symm, by dsimp [η]; norm_num, by rw [hwmax]; dsimp [η]; norm_num,
    heuler_roots, by dsimp [α, η]; norm_num, by dsimp [α, η]; norm_num, hroot_md, ?_⟩
  norm_num

end DiscreteAlphabarEtaCounterexample

end Papers.arxiv_2311_07939
