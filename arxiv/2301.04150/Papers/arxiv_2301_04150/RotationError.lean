module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohdai Kuroiwa, Yuya O. Nakagawa,
   "Averaging gate approximation error and performance of Unitary Coupled Cluster ansatz in
   Pre-FTQC Era", arXiv:2301.04150, https://arxiv.org/abs/2301.04150, DOI:
   https://doi.org/10.22331/q-2025-07-21-1800. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2301_04150.Notation

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Single-Qubit Unitary Noise Decomposition and Singular-Value Bounds

Formalizes the first part of Section 4 (`\label{sec:average_SK}`, `main.tex:203-264`) of
Kuroiwa and Nakagawa (`arXiv:2301.04150`):

- Factorization of any single-qubit unitary `W ∈ U(2)` as `e^{i α} R_n(φ)` with
  `α, φ ∈ (-π, π]` and unit axis `n ∈ ℝ³`.
- Exact expansion of `(I - e^{i α} R_n(φ)) (I - e^{i α} R_n(φ))ᴴ` and its eigenvalues
  `2 (1 - cos(φ/2 ± α))`.
- Exact singular-value condition `‖I - e^{i α} R_n(φ)‖ ≤ ε ↔ 1 - cos(φ/2 ± α) ≤ ε²/2`.
- Sharp characterization of the angle box `|φ/2 ± α| ≤ arccos(1 - ε²/2)` for `0 ≤ ε < √2` on
  `(-π, π]²`, together with the sharp boundary counterexample at `ε = √2, α = φ = π`.

## Main definitions

- `errorAngle`: `δ(ε) = arccos(1 - ε² / 2)`.

## Main results

- `exists_phase_rotGate_eq`: every `W ∈ U(2)` factors as `e^{i α} R_n(φ)` with `α, φ ∈ (-π, π]`.
- `norm_sub_rzGate_eq_norm_one_sub`: unitary invariance `‖U - R_z(θ)‖ = ‖I - U R_z(θ)ᴴ‖`.
- `one_sub_phase_rotGate_mul_conjTranspose`: positive matrix formula (`main.tex:220-228`).
- `l2_opNorm_one_sub_phase_rotGate_sq` and `l2_opNorm_one_sub_phase_rotGate_le_iff`: singular-value
  conditions.
- `phase_angle_domain_iff_of_lt_sqrt_two` and `phase_angle_domain_counterexample`: sharp angle-box
  equivalence and boundary counterexample (`main.tex:241-251`).
-/

public section

namespace Papers.arxiv_2301_04150

open scoped Matrix Matrix.Norms.L2Operator

/-- Every single-qubit unitary matrix `W ∈ U(2)` can be written as `e^{i α} R_n(φ)` with
`α, φ ∈ (-π, π]` and unit axis `n ∈ ℝ³` (`main.tex:209-211`). -/
theorem exists_phase_rotGate_eq {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (α φ : ℝ) (n : Fin 3 → ℝ),
      α ∈ Set.Ioc (-Real.pi) Real.pi ∧
      φ ∈ Set.Ioc (-Real.pi) Real.pi ∧
      n ⬝ᵥ n = 1 ∧
      W = Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ := by
  have hWW : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  have hdet_mul : star W.det * W.det = 1 := by
    have h := congrArg Matrix.det hWW
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
    exact h
  have hdet_norm : ‖W.det‖ = 1 := by
    have hsq : ‖W.det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hdet_mul
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      linarith
    nlinarith [norm_nonneg W.det]
  set γ : ℝ := Complex.arg W.det
  have hγ_lo : -Real.pi < γ := Complex.neg_pi_lt_arg W.det
  have hγ_hi : γ ≤ Real.pi := Complex.arg_le_pi W.det
  have hdet_eq : W.det = Complex.exp (Complex.I * (γ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I W.det
    rw [hdet_norm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  let α₀ : ℝ := γ / 2
  have hα₀_lo : -(Real.pi / 2) < α₀ := by dsimp only [α₀]; linarith
  have hα₀_hi : α₀ ≤ Real.pi / 2 := by dsimp only [α₀]; linarith
  let V : Matrix (Fin 2) (Fin 2) ℂ := Complex.exp (-(Complex.I * (α₀ : ℂ))) • W
  have hW_eq : W = Complex.exp (Complex.I * (α₀ : ℂ)) • V := by
    simp only [V, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    dsimp only [V]
    rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, hWW]
    have hconj : star (Complex.exp (-(Complex.I * (α₀ : ℂ)))) =
        Complex.exp (Complex.I * (α₀ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_I]
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  have hV_det : V.det = 1 := by
    dsimp only [V]
    rw [Matrix.det_smul, Fintype.card_fin, hdet_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hzero : (2 : ℕ) * (-(Complex.I * (α₀ : ℂ))) + Complex.I * (γ : ℂ) = 0 := by
      dsimp only [α₀]
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  have hV_eq : ∃ (α : ℝ) (V' : Matrix (Fin 2) (Fin 2) ℂ),
      α ∈ Set.Ioc (-Real.pi) Real.pi ∧
      V' ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      V'.det = 1 ∧
      0 ≤ (V' 0 0).re ∧
      W = Complex.exp (Complex.I * (α : ℂ)) • V' := by
    have hpi : 0 < Real.pi := Real.pi_pos
    by_cases hc : 0 ≤ (V 0 0).re
    · refine ⟨α₀, V, ⟨by linarith, by linarith⟩, hV_unit, hV_det, hc, hW_eq⟩
    · push Not at hc
      have hneg_unit : (-V) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
          neg_mul_neg]
        exact (Matrix.mem_unitaryGroup_iff').mp hV_unit
      have hneg_det : (-V).det = 1 := by
        rw [Matrix.det_neg, Fintype.card_fin]; simpa using hV_det
      have hneg_re : 0 ≤ ((-V) 0 0).re := by simp; linarith
      by_cases hpos : 0 < α₀
      · refine ⟨α₀ - Real.pi, -V, ⟨by linarith, by linarith⟩, hneg_unit, hneg_det, hneg_re, ?_⟩
        rw [hW_eq, smul_neg, ← neg_smul]
        congr 1
        have hexp : Complex.exp (Complex.I * ((α₀ - Real.pi : ℝ) : ℂ)) =
            -Complex.exp (Complex.I * (α₀ : ℂ)) := by
          have h1 : Complex.I * ((α₀ - Real.pi : ℝ) : ℂ) =
              Complex.I * (α₀ : ℂ) - (Real.pi : ℂ) * Complex.I := by push_cast; ring
          rw [h1, Complex.exp_sub, Complex.exp_pi_mul_I]
          ring
        rw [hexp, neg_neg]
      · refine ⟨α₀ + Real.pi, -V, ⟨by linarith, by linarith⟩, hneg_unit, hneg_det, hneg_re, ?_⟩
        rw [hW_eq, smul_neg, ← neg_smul]
        congr 1
        have hexp : Complex.exp (Complex.I * ((α₀ + Real.pi : ℝ) : ℂ)) =
            -Complex.exp (Complex.I * (α₀ : ℂ)) := by
          have h1 : Complex.I * ((α₀ + Real.pi : ℝ) : ℂ) =
              Complex.I * (α₀ : ℂ) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
          rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]
          ring
        rw [hexp, neg_neg]
  obtain ⟨α, V', hα, hV'u, hV'det, hV're, hWV'⟩ := hV_eq
  have hV'adj : V'ᴴ = V'.adjugate := by
    have hmul : V'.adjugate * V' = 1 := by
      rw [Matrix.adjugate_mul, hV'det, one_smul]
    have hu : V' * V'ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV'u
    calc
      V'ᴴ = 1 * V'ᴴ := (Matrix.one_mul _).symm
      _ = (V'.adjugate * V') * V'ᴴ := by rw [hmul]
      _ = V'.adjugate * (V' * V'ᴴ) := Matrix.mul_assoc _ _ _
      _ = V'.adjugate := by rw [hu, Matrix.mul_one]
  have h11 : V' 1 1 = star (V' 0 0) := by
    have h := congrFun (congrFun hV'adj 0) 0
    simpa [Matrix.adjugate_fin_two] using h.symm
  have h10 : V' 1 0 = -star (V' 0 1) := by
    have h := congrFun (congrFun hV'adj 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    calc
      V' 1 0 = star (star (V' 1 0)) := (star_star _).symm
      _ = star (-V' 0 1) := by rw [h]
      _ = -star (V' 0 1) := star_neg _
  set c : ℝ := (V' 0 0).re
  set z : ℝ := -(V' 0 0).im
  set x : ℝ := -(V' 0 1).im
  set y : ℝ := -(V' 0 1).re
  have hV00 : V' 0 0 = (c : ℂ) - Complex.I * (z : ℂ) := by
    apply Complex.ext <;> simp [c, z]
  have hV01 : V' 0 1 = -Complex.I * ((x : ℂ) - Complex.I * (y : ℂ)) := by
    apply Complex.ext <;> simp [x, y]
  have hV10 : V' 1 0 = -Complex.I * ((x : ℂ) + Complex.I * (y : ℂ)) := by
    rw [h10, hV01]
    apply Complex.ext <;> simp
  have hV11 : V' 1 1 = (c : ℂ) + Complex.I * (z : ℂ) := by
    rw [h11, hV00]
    apply Complex.ext <;> simp
  have hsum_sq : c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have hdet2 : V' 0 0 * V' 1 1 - V' 0 1 * V' 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hV'det
    have hsimp : V' 0 0 * V' 1 1 - V' 0 1 * V' 1 0 =
        ((c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 : ℝ) : ℂ) := by
      rw [hV00, hV11, hV01, hV10]
      push_cast
      ring_nf
      rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
      ring
    rw [hsimp] at hdet2
    exact_mod_cast hdet2
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  set φ : ℝ := 2 * Real.arccos c
  have hφ_half : φ / 2 = Real.arccos c := by dsimp only [φ]; ring
  have hφ_mem : φ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h0 : 0 ≤ Real.arccos c := Real.arccos_nonneg c
    have hhalf : Real.arccos c ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hV're
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos : Real.cos (φ / 2) = c := by
    rw [hφ_half]
    exact Real.cos_arccos (by linarith) hc_le
  have hsin : Real.sin (φ / 2) = Real.sqrt (1 - c ^ 2) := by
    rw [hφ_half]
    exact Real.sin_arccos c
  set r : ℝ := Real.sqrt (1 - c ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])]
    linarith
  by_cases hr : r = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    refine ⟨α, φ, ![0, 0, 1], hα, hφ_mem, by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    rw [hWV']
    congr 1
    rw [rotGate_eq_matrix (by simp [dotProduct, Fin.sum_univ_three]), hcos, hsin]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hV00, hV01, hV10, hV11, hx, hy, hz, hr]
  · let n : Fin 3 → ℝ := ![x / r, y / r, z / r]
    have hn : n ⬝ᵥ n = 1 := by
      simp only [n, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      field_simp [hr]
      linarith
    refine ⟨α, φ, n, hα, hφ_mem, hn, ?_⟩
    rw [hWV']
    congr 1
    rw [rotGate_eq_matrix hn, hcos, hsin]
    have hrxC : ((x / r : ℝ) : ℂ) * (r : ℂ) = (x : ℂ) := by
      exact_mod_cast div_mul_cancel₀ x hr
    have hryC : ((y / r : ℝ) : ℂ) * (r : ℂ) = (y : ℂ) := by
      exact_mod_cast div_mul_cancel₀ y hr
    have hrzC : ((z / r : ℝ) : ℂ) * (r : ℂ) = (z : ℂ) := by
      exact_mod_cast div_mul_cancel₀ z hr
    ext i j
    fin_cases i <;> fin_cases j
    · change V' 0 0 = (c : ℂ) - Complex.I * ((z / r : ℝ) : ℂ) * (r : ℂ)
      rw [hV00, mul_assoc, hrzC]
    · change V' 0 1 = -Complex.I * (((x / r : ℝ) : ℂ) - Complex.I * ((y / r : ℝ) : ℂ)) * (r : ℂ)
      rw [hV01]
      linear_combination -Complex.I * hrxC.symm + Complex.I ^ 2 * hryC.symm
    · change V' 1 0 = -Complex.I * (((x / r : ℝ) : ℂ) + Complex.I * ((y / r : ℝ) : ℂ)) * (r : ℂ)
      rw [hV10]
      linear_combination -Complex.I * hrxC.symm - Complex.I ^ 2 * hryC.symm
    · change V' 1 1 = (c : ℂ) + Complex.I * ((z / r : ℝ) : ℂ) * (r : ℂ)
      rw [hV11, mul_assoc, hrzC]

/-- Unitary invariance of the single-qubit gate approximation error:
`‖U - R_z(θ)‖ = ‖I - U R_z(θ)ᴴ‖` (`main.tex:212-215`). -/
theorem norm_sub_rzGate_eq_norm_one_sub (U : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    ‖U - rzGate θ‖ = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - U * (rzGate θ)ᴴ‖ := by
  have hRz : rzGate θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := rzGate_mem_unitaryGroup θ
  have hRz' : (rzGate θ)ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hRz
  have hRz_mul : rzGate θ * (rzGate θ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hRz
  have hmul : (U - rzGate θ) * (rzGate θ)ᴴ = U * (rzGate θ)ᴴ - 1 := by
    rw [sub_mul, hRz_mul]
  calc
    ‖U - rzGate θ‖ = ‖(U - rzGate θ) * (rzGate θ)ᴴ‖ :=
        (l2_opNorm_mul_unitary (U - rzGate θ) hRz').symm
    _ = ‖U * (rzGate θ)ᴴ - 1‖ := by rw [hmul]
    _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - U * (rzGate θ)ᴴ‖ := norm_sub_rev _ _

/-- Exact expansion of `(I - e^{i α} R_n(φ)) (I - e^{i α} R_n(φ))ᴴ` (`main.tex:220-228`). -/
theorem one_sub_phase_rotGate_mul_conjTranspose {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (α φ : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ)ᴴ =
      (2 : ℂ) • (((1 - Real.cos α * Real.cos (φ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((Real.sin α * Real.sin (φ / 2) : ℝ) : ℂ) • TauCeti.pauli n) := by
  have hR_unit : rotGate n φ * (rotGate n φ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (rotGate_mem_unitaryGroup n φ)
  have hstar_exp : star (Complex.exp (Complex.I * (α : ℂ))) =
      Complex.exp (-(Complex.I * (α : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I]
  have hprod_exp : Complex.exp (Complex.I * (α : ℂ)) *
      Complex.exp (-(Complex.I * (α : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hR : rotGate n φ = (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n := rotGate_eq_cos_sub_sin hn φ
  have hRh : (rotGate n φ)ᴴ = (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n := by
    rw [rotGate_conjTranspose, rotGate_eq_cos_sub_sin hn]
    simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
      sub_neg_eq_add]
  have hsum_exp : Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (-(Complex.I * (α : ℂ))) =
      2 * (Real.cos α : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  have hdiff_exp : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (-(Complex.I * (α : ℂ))) =
      2 * Complex.I * (Real.sin α : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination (Complex.exp (Complex.I * (α : ℂ)) -
      Complex.exp (-(Complex.I * (α : ℂ)))) * hi
  have hcomb : Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ +
      Complex.exp (-(Complex.I * (α : ℂ))) • (rotGate n φ)ᴴ =
      (2 * (Real.cos α : ℂ) * (Real.cos (φ / 2) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (2 * (Real.sin α : ℂ) * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n := by
    rw [hRh, hR, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : (Complex.exp (Complex.I * (α : ℂ)) * (Real.cos (φ / 2) : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.exp (-(Complex.I * (α : ℂ))) * (Real.cos (φ / 2) : ℂ)) • 1 =
        (2 * (Real.cos α : ℂ) * (Real.cos (φ / 2) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← add_smul, ← add_mul, hsum_exp]
    have h2 : (Complex.exp (-(Complex.I * (α : ℂ))) * (Complex.I * (Real.sin (φ / 2) : ℂ))) •
          TauCeti.pauli n -
        (Complex.exp (Complex.I * (α : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ))) •
          TauCeti.pauli n =
        (2 * (Real.sin α : ℂ) * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n := by
      rw [← sub_smul]
      congr 1
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        Complex.exp (-(Complex.I * (α : ℂ))) * (Complex.I * (Real.sin (φ / 2) : ℂ)) -
          Complex.exp (Complex.I * (α : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ))
          = -(Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (-(Complex.I * (α : ℂ)))) *
              (Complex.I * (Real.sin (φ / 2) : ℂ)) := by ring
        _ = -(2 * Complex.I * (Real.sin α : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ)) := by
              rw [hdiff_exp]
        _ = -2 * Complex.I ^ 2 * (Real.sin α : ℂ) * (Real.sin (φ / 2) : ℂ) := by ring
        _ = 2 * (Real.sin α : ℂ) * (Real.sin (φ / 2) : ℂ) := by rw [hi]; ring
    calc
      (Complex.exp (Complex.I * (α : ℂ)) * (Real.cos (φ / 2) : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.exp (Complex.I * (α : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ))) •
          TauCeti.pauli n +
        ((Complex.exp (-(Complex.I * (α : ℂ))) * (Real.cos (φ / 2) : ℂ)) • 1 +
          (Complex.exp (-(Complex.I * (α : ℂ))) * (Complex.I * (Real.sin (φ / 2) : ℂ))) •
            TauCeti.pauli n)
        = ((Complex.exp (Complex.I * (α : ℂ)) * (Real.cos (φ / 2) : ℂ)) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.exp (-(Complex.I * (α : ℂ))) * (Real.cos (φ / 2) : ℂ)) • 1) +
          ((Complex.exp (-(Complex.I * (α : ℂ))) * (Complex.I * (Real.sin (φ / 2) : ℂ))) •
            TauCeti.pauli n -
          (Complex.exp (Complex.I * (α : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ))) •
            TauCeti.pauli n) := by abel
      _ = _ := by rw [h1, h2]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hstar_exp]
  calc
    (1 - Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ) *
        (1 - Complex.exp (-(Complex.I * (α : ℂ))) • (rotGate n φ)ᴴ)
      = 1 - Complex.exp (-(Complex.I * (α : ℂ))) • (rotGate n φ)ᴴ -
          Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ +
          (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-(Complex.I * (α : ℂ)))) •
            (rotGate n φ * (rotGate n φ)ᴴ) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
          smul_smul, mul_comm (Complex.exp (-(Complex.I * (α : ℂ))))]
        abel
    _ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ +
            Complex.exp (-(Complex.I * (α : ℂ))) • (rotGate n φ)ᴴ) := by
        rw [hprod_exp, hR_unit, one_smul, two_smul]
        abel
    _ = (2 : ℂ) • (((1 - Real.cos α * Real.cos (φ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          ((Real.sin α * Real.sin (φ / 2) : ℝ) : ℂ) • TauCeti.pauli n) := by
        rw [hcomb, smul_sub, smul_smul, smul_smul]
        have h1 : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (2 * (Real.cos α : ℂ) * (Real.cos (φ / 2) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
            (2 * ((1 - Real.cos α * Real.cos (φ / 2) : ℝ) : ℂ)) •
              (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [← sub_smul]
          congr 1
          push_cast
          ring
        have h2 : (2 * ((Real.sin α * Real.sin (φ / 2) : ℝ) : ℂ)) • TauCeti.pauli n =
            (2 * (Real.sin α : ℂ) * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n := by
          congr 1
          push_cast
          ring
        rw [h2, ← h1]
        abel

/-- Exact squared operator norm of `I - e^{i α} R_n(φ)`:
`‖I - e^{i α} R_n(φ)‖² = max (2 (1 - cos(φ/2 + α))) (2 (1 - cos(φ/2 - α)))`
(`main.tex:230-233`). -/
theorem l2_opNorm_one_sub_phase_rotGate_sq {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (α φ : ℝ) :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ‖ ^ 2 =
      max (2 * (1 - Real.cos (φ / 2 + α))) (2 * (1 - Real.cos (φ / 2 - α))) := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := 1 - Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ
  set P : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli n
  have hP2 : P * P = 1 := by
    rw [TauCeti.pauli_mul_self, hn, Complex.ofReal_one, one_smul]
  have hPH : Pᴴ = P := TauCeti.isHermitian_pauli n
  set Qp : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 + P)
  set Qm : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 - P)
  have hQp_plus_Qm : Qp + Qm = 1 := by
    simp only [Qp, Qm, ← smul_add]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) + P + (1 - P) = (2 : ℂ) • 1 := by
      rw [two_smul]; abel
    rw [h1, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hQp_H : Qpᴴ = Qp := by
    simp only [Qp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hPH, star_inv₀, star_ofNat]
  have hQm_H : Qmᴴ = Qm := by
    simp only [Qm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hPH, star_inv₀, star_ofNat]
  have hQp_sq : Qp * Qp = Qp := by
    simp only [Qp, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hP2]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) + P + (P + 1) = (2 : ℂ) • (1 + P) := by
      rw [two_smul]; abel
    rw [h1, smul_smul]; congr 1; ring
  have hQm_sq : Qm * Qm = Qm := by
    simp only [Qm, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hP2]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) - P - (P - 1) = (2 : ℂ) • (1 - P) := by
      rw [two_smul]; abel
    rw [h1, smul_smul]; congr 1; ring
  have hQpQm : Qp * Qm = 0 := by
    simp only [Qp, Qm, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hP2]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) + P - (P + 1) = 0 := by abel
    rw [h1, smul_zero]
  set lamM : ℝ := 2 * (1 - Real.cos (φ / 2 - α))
  set lamP : ℝ := 2 * (1 - Real.cos (φ / 2 + α))
  have hAA : Aᴴ * A = (lamM : ℂ) • Qp + (lamP : ℂ) • Qm := by
    have hcomm : Aᴴ * A = A * Aᴴ := by
      have hR : rotGate n φ * (rotGate n φ)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (rotGate_mem_unitaryGroup n φ)
      have hR' : (rotGate n φ)ᴴ * rotGate n φ = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (rotGate_mem_unitaryGroup n φ)
      have hstar_exp : star (Complex.exp (Complex.I * (α : ℂ))) =
          Complex.exp (-(Complex.I * (α : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
      simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        hstar_exp, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_smul, hR, hR', mul_comm (Complex.exp (-(Complex.I * (α : ℂ))))]
      abel
    rw [hcomm, one_sub_phase_rotGate_mul_conjTranspose hn α φ]
    simp only [Qp, Qm, smul_add, smul_sub, smul_smul, lamM, lamP]
    have h1 : ((2 * (1 - Real.cos (φ / 2 - α)) : ℝ) : ℂ) * (2⁻¹ : ℂ) +
        ((2 * (1 - Real.cos (φ / 2 + α)) : ℝ) : ℂ) * (2⁻¹ : ℂ) =
        (2 : ℂ) * ((1 - Real.cos α * Real.cos (φ / 2) : ℝ) : ℂ) := by
      have htrig : Real.cos (φ / 2 - α) + Real.cos (φ / 2 + α) =
          2 * Real.cos α * Real.cos (φ / 2) := by
        rw [Real.cos_sub, Real.cos_add]; ring
      have hreal : (2 * (1 - Real.cos (φ / 2 - α))) * (2⁻¹ : ℝ) +
          (2 * (1 - Real.cos (φ / 2 + α))) * (2⁻¹ : ℝ) =
          2 * (1 - Real.cos α * Real.cos (φ / 2)) := by linarith
      have hc := congrArg (fun t : ℝ => (t : ℂ)) hreal
      simpa using hc
    have h2 : ((2 * (1 - Real.cos (φ / 2 - α)) : ℝ) : ℂ) * (2⁻¹ : ℂ) -
        ((2 * (1 - Real.cos (φ / 2 + α)) : ℝ) : ℂ) * (2⁻¹ : ℂ) =
        -((2 : ℂ) * ((Real.sin α * Real.sin (φ / 2) : ℝ) : ℂ)) := by
      have htrig : Real.cos (φ / 2 - α) - Real.cos (φ / 2 + α) =
          2 * Real.sin α * Real.sin (φ / 2) := by
        rw [Real.cos_sub, Real.cos_add]; ring
      have hreal : (2 * (1 - Real.cos (φ / 2 - α))) * (2⁻¹ : ℝ) -
          (2 * (1 - Real.cos (φ / 2 + α))) * (2⁻¹ : ℝ) =
          -(2 * (Real.sin α * Real.sin (φ / 2))) := by linarith
      have hc := congrArg (fun t : ℝ => (t : ℂ)) hreal
      simpa using hc
    have hcomb_1 :
        (((2 * (1 - Real.cos (φ / 2 - α)) : ℝ) : ℂ) * (2⁻¹ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (((2 * (1 - Real.cos (φ / 2 + α)) : ℝ) : ℂ) * (2⁻¹ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        ((2 : ℂ) * ((1 - Real.cos α * Real.cos (φ / 2) : ℝ) : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← add_smul, h1]
    have hcomb_P :
        (((2 * (1 - Real.cos (φ / 2 - α)) : ℝ) : ℂ) * (2⁻¹ : ℂ)) • P -
        (((2 * (1 - Real.cos (φ / 2 + α)) : ℝ) : ℂ) * (2⁻¹ : ℂ)) • P =
        -(((2 : ℂ) * ((Real.sin α * Real.sin (φ / 2) : ℝ) : ℂ)) • P) := by
      rw [← sub_smul, h2, neg_smul]
    calc
      ((2 : ℂ) * ((1 - Real.cos α * Real.cos (φ / 2) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          ((2 : ℂ) * ((Real.sin α * Real.sin (φ / 2) : ℝ) : ℂ)) • P
        = ((((2 * (1 - Real.cos (φ / 2 - α)) : ℝ) : ℂ) * (2⁻¹ : ℂ)) •
              (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (((2 * (1 - Real.cos (φ / 2 + α)) : ℝ) : ℂ) * (2⁻¹ : ℂ)) •
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((((2 * (1 - Real.cos (φ / 2 - α)) : ℝ) : ℂ) * (2⁻¹ : ℂ)) • P -
            (((2 * (1 - Real.cos (φ / 2 + α)) : ℝ) : ℂ) * (2⁻¹ : ℂ)) • P) := by
          rw [hcomb_1, hcomb_P, ← sub_eq_add_neg]
      _ = _ := by abel
  have hmul_lin : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
    intro M N v
    change Matrix.toLpLin 2 2 (M * N) v = (Matrix.toLpLin 2 2 M).comp (Matrix.toLpLin 2 2 N) v
    rw [Matrix.toLpLin_mul_same]
  have hquad : ∀ v : EuclideanSpace ℂ (Fin 2),
      ‖A.toEuclideanLin v‖ ^ 2 =
        lamM * ‖Qp.toEuclideanLin v‖ ^ 2 + lamP * ‖Qm.toEuclideanLin v‖ ^ 2 := by
    intro v
    have hinner : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        (inner ℂ v ((Mᴴ * M).toEuclideanLin v)).re = ‖M.toEuclideanLin v‖ ^ 2 := by
      intro M
      have h1 : inner ℂ v ((Mᴴ * M).toEuclideanLin v) =
          inner ℂ (M.toEuclideanLin v) (M.toEuclideanLin v) := by
        rw [hmul_lin, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        exact LinearMap.adjoint_inner_right _ _ _
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hQp_id : Qp = Qpᴴ * Qp := by rw [hQp_H, hQp_sq]
    have hQm_id : Qm = Qmᴴ * Qm := by rw [hQm_H, hQm_sq]
    have hsum_in : (inner ℂ v ((Aᴴ * A).toEuclideanLin v)).re =
        ((lamM : ℂ) * inner ℂ v (Qp.toEuclideanLin v)).re +
        ((lamP : ℂ) * inner ℂ v (Qm.toEuclideanLin v)).re := by
      have hL : (Aᴴ * A).toEuclideanLin v =
          (lamM : ℂ) • Qp.toEuclideanLin v + (lamP : ℂ) • Qm.toEuclideanLin v := by
        rw [hAA, map_add, LinearMap.add_apply,
          LinearEquiv.map_smul Matrix.toEuclideanLin (lamM : ℂ) Qp,
          LinearEquiv.map_smul Matrix.toEuclideanLin (lamP : ℂ) Qm,
          LinearMap.smul_apply, LinearMap.smul_apply]
      rw [hL, inner_add_right, Complex.add_re, inner_smul_right, inner_smul_right]
    rw [← hinner A, hsum_in]
    have hre1 : ((lamM : ℂ) * inner ℂ v (Qp.toEuclideanLin v)).re =
        lamM * (inner ℂ v ((Qpᴴ * Qp).toEuclideanLin v)).re := by
      rw [← hQp_id]; simp [Complex.mul_re]
    have hre2 : ((lamP : ℂ) * inner ℂ v (Qm.toEuclideanLin v)).re =
        lamP * (inner ℂ v ((Qmᴴ * Qm).toEuclideanLin v)).re := by
      rw [← hQm_id]; simp [Complex.mul_re]
    rw [hre1, hre2, hinner Qp, hinner Qm]
  have hnorm_sum : ∀ v : EuclideanSpace ℂ (Fin 2),
      ‖Qp.toEuclideanLin v‖ ^ 2 + ‖Qm.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have hsum : Qp.toEuclideanLin v + Qm.toEuclideanLin v = v := by
      rw [← LinearMap.add_apply, ← map_add, hQp_plus_Qm]
      simp
    have horth : inner ℂ (Qp.toEuclideanLin v) (Qm.toEuclideanLin v) = 0 := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hQp_H, ← hmul_lin, hQpQm, map_zero, LinearMap.zero_apply, inner_zero_right]
    have hpyth := norm_add_sq (𝕜 := ℂ) (Qp.toEuclideanLin v) (Qm.toEuclideanLin v)
    rw [hsum, horth] at hpyth
    simp only [map_zero, mul_zero, add_zero] at hpyth
    linarith
  have hQp_ne : ∃ v : EuclideanSpace ℂ (Fin 2), Qp.toEuclideanLin v ≠ 0 := by
    have htr : Qp.trace = 1 := by
      simp [Qp, P, TauCeti.trace_pauli, Matrix.trace_one]
    have hne : Qp ≠ 0 := by intro h0; rw [h0, Matrix.trace_zero] at htr; exact zero_ne_one htr
    obtain ⟨i, j, hij⟩ : ∃ i j, Qp i j ≠ 0 := by
      by_contra h; push Not at h; exact hne (Matrix.ext h)
    refine ⟨WithLp.toLp 2 (Pi.single j (1 : ℂ)), fun h0 => hij ?_⟩
    have h := congrArg (fun u : EuclideanSpace ℂ (Fin 2) => u.ofLp i) h0
    have hval : (Qp.toEuclideanLin (WithLp.toLp 2 (Pi.single j (1 : ℂ)))).ofLp i = Qp i j := by
      change (Qp *ᵥ Pi.single j (1 : ℂ)) i = Qp i j
      simp [Matrix.mulVec_single]
    rw [hval] at h
    exact h
  have hQm_ne : ∃ v : EuclideanSpace ℂ (Fin 2), Qm.toEuclideanLin v ≠ 0 := by
    have htr : Qm.trace = 1 := by
      simp [Qm, P, TauCeti.trace_pauli, Matrix.trace_one]
    have hne : Qm ≠ 0 := by intro h0; rw [h0, Matrix.trace_zero] at htr; exact zero_ne_one htr
    obtain ⟨i, j, hij⟩ : ∃ i j, Qm i j ≠ 0 := by
      by_contra h; push Not at h; exact hne (Matrix.ext h)
    refine ⟨WithLp.toLp 2 (Pi.single j (1 : ℂ)), fun h0 => hij ?_⟩
    have h := congrArg (fun u : EuclideanSpace ℂ (Fin 2) => u.ofLp i) h0
    have hval : (Qm.toEuclideanLin (WithLp.toLp 2 (Pi.single j (1 : ℂ)))).ofLp i = Qm i j := by
      change (Qm *ᵥ Pi.single j (1 : ℂ)) i = Qm i j
      simp [Matrix.mulVec_single]
    rw [hval] at h
    exact h
  apply le_antisymm
  · obtain ⟨v, hv1, _, hvA⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self A
    rw [← hvA, hquad v]
    have hns := hnorm_sum v
    rw [hv1, one_pow] at hns
    calc
      lamM * ‖Qp.toEuclideanLin v‖ ^ 2 + lamP * ‖Qm.toEuclideanLin v‖ ^ 2
        ≤ max lamP lamM * ‖Qp.toEuclideanLin v‖ ^ 2 +
            max lamP lamM * ‖Qm.toEuclideanLin v‖ ^ 2 := by
          gcongr
          · exact le_max_right lamP lamM
          · exact le_max_left lamP lamM
      _ = max lamP lamM * (‖Qp.toEuclideanLin v‖ ^ 2 + ‖Qm.toEuclideanLin v‖ ^ 2) := by ring
      _ = max lamP lamM := by rw [hns, mul_one]
  · refine max_le ?_ ?_
    · obtain ⟨v0, hv0⟩ := hQm_ne
      set w : EuclideanSpace ℂ (Fin 2) := Qm.toEuclideanLin v0
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hv0
      have hQpw : Qp.toEuclideanLin w = 0 := by
        rw [← hmul_lin, hQpQm, map_zero, LinearMap.zero_apply]
      have hQmw : Qm.toEuclideanLin w = w := by
        rw [← hmul_lin, hQm_sq]
      have hAw : ‖A.toEuclideanLin w‖ ^ 2 = lamP * ‖w‖ ^ 2 := by
        rw [hquad w, hQpw, hQmw, norm_zero]
        ring
      have hle : ‖A.toEuclideanLin w‖ ≤ ‖A‖ * ‖w‖ := Matrix.l2_opNorm_mulVec A w
      have hsq : lamP * ‖w‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖w‖ ^ 2 := by
        rw [← hAw, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      exact le_of_mul_le_mul_right hsq (sq_pos_of_pos hw_norm_pos)
    · obtain ⟨v0, hv0⟩ := hQp_ne
      set w : EuclideanSpace ℂ (Fin 2) := Qp.toEuclideanLin v0
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hv0
      have hQmQp : Qm * Qp = 0 := by
        have h := congrArg Matrix.conjTranspose hQpQm
        simpa [Matrix.conjTranspose_mul, hQp_H, hQm_H] using h
      have hQmw : Qm.toEuclideanLin w = 0 := by
        rw [← hmul_lin, hQmQp, map_zero, LinearMap.zero_apply]
      have hQpw : Qp.toEuclideanLin w = w := by
        rw [← hmul_lin, hQp_sq]
      have hAw : ‖A.toEuclideanLin w‖ ^ 2 = lamM * ‖w‖ ^ 2 := by
        rw [hquad w, hQpw, hQmw, norm_zero]
        ring
      have hle : ‖A.toEuclideanLin w‖ ≤ ‖A‖ * ‖w‖ := Matrix.l2_opNorm_mulVec A w
      have hsq : lamM * ‖w‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖w‖ ^ 2 := by
        rw [← hAw, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      exact le_of_mul_le_mul_right hsq (sq_pos_of_pos hw_norm_pos)

/-- Operator-norm error bound characterized by the two trigonometric inequalities
(`\label{eq:condition1}`, `main.tex:235-240`). -/
theorem l2_opNorm_one_sub_phase_rotGate_le_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (α φ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ‖ ≤ ε ↔
      1 - Real.cos (φ / 2 + α) ≤ ε ^ 2 / 2 ∧ 1 - Real.cos (φ / 2 - α) ≤ ε ^ 2 / 2 := by
  have hsq : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ‖ ≤ ε ↔
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.exp (Complex.I * (α : ℂ)) • rotGate n φ‖ ^ 2 ≤ ε ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hε).symm
  rw [hsq, l2_opNorm_one_sub_phase_rotGate_sq hn α φ, max_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The error angle `δ(ε) := arccos(1 - ε² / 2)` (`main.tex:241`). -/
noncomputable def errorAngle (ε : ℝ) : ℝ :=
  Real.arccos (1 - ε ^ 2 / 2)

/-- `errorAngle ε` is always nonnegative. -/
theorem errorAngle_nonneg (ε : ℝ) : 0 ≤ errorAngle ε :=
  Real.arccos_nonneg _

/-- `errorAngle ε ≤ π` for all `ε`. -/
theorem errorAngle_le_pi (ε : ℝ) : errorAngle ε ≤ Real.pi :=
  Real.arccos_le_pi _

/-- For `ε² ≤ 2`, `errorAngle ε ≤ π / 2`. -/
theorem errorAngle_le_pi_div_two {ε : ℝ} (hε : ε ^ 2 ≤ 2) : errorAngle ε ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (by linarith)

/-- `errorAngle 0 = 0`. -/
@[simp]
theorem errorAngle_zero : errorAngle 0 = 0 := by
  simp [errorAngle]

/-- `errorAngle` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_errorAngle : Continuous errorAngle :=
  Real.continuous_arccos.comp (continuous_const.sub ((continuous_pow 2).div_const 2))

/-- For `0 ≤ ε ≤ 2`, `1 - cos (errorAngle ε) = ε² / 2`. -/
theorem one_sub_cos_errorAngle {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    1 - Real.cos (errorAngle ε) = ε ^ 2 / 2 := by
  unfold errorAngle
  rw [Real.cos_arccos (by nlinarith) (by nlinarith)]
  ring

/-- For `0 ≤ ε ≤ 2`, the angle box `|φ/2 ± α| ≤ errorAngle ε` always implies the singular-value
conditions (`main.tex:235-251`). -/
theorem phase_angle_domain_imp {ε α φ : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (hplus : |φ / 2 + α| ≤ errorAngle ε) (hminus : |φ / 2 - α| ≤ errorAngle ε) :
    1 - Real.cos (φ / 2 + α) ≤ ε ^ 2 / 2 ∧ 1 - Real.cos (φ / 2 - α) ≤ ε ^ 2 / 2 := by
  have hδ_le : errorAngle ε ≤ Real.pi := Real.arccos_le_pi _
  have hcos_eq : Real.cos (errorAngle ε) = 1 - ε ^ 2 / 2 := by
    linarith [one_sub_cos_errorAngle hε0 hε2]
  have hstep : ∀ x : ℝ, |x| ≤ errorAngle ε → 1 - Real.cos x ≤ ε ^ 2 / 2 := by
    intro x hx
    have hcos : Real.cos (errorAngle ε) ≤ Real.cos |x| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, le_trans hx hδ_le⟩
        ⟨Real.arccos_nonneg _, hδ_le⟩ hx
    rw [Real.cos_abs, hcos_eq] at hcos
    linarith
  exact ⟨hstep _ hplus, hstep _ hminus⟩

/-- Sharp characterization (`main.tex:243-251`): for `0 ≤ ε < √2` and `α, φ ∈ (-π, π]`,
Eqs.– are equivalent to
`|φ/2 ± α| ≤ errorAngle ε` (equivalently `-2δ - 2α ≤ φ ≤ 2δ - 2α` and
`-2δ + 2α ≤ φ ≤ 2δ + 2α`). -/
theorem phase_angle_domain_iff_of_lt_sqrt_two {ε α φ : ℝ} (hε0 : 0 ≤ ε) (hε : ε < Real.sqrt 2)
    (hα : α ∈ Set.Ioc (-Real.pi) Real.pi) (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (1 - Real.cos (φ / 2 + α) ≤ ε ^ 2 / 2 ∧ 1 - Real.cos (φ / 2 - α) ≤ ε ^ 2 / 2) ↔
      |φ / 2 + α| ≤ errorAngle ε ∧ |φ / 2 - α| ≤ errorAngle ε := by
  have hε_sq : ε ^ 2 < 2 := by
    have h := mul_self_lt_mul_self hε0 hε
    rwa [← sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hε2 : ε ≤ 2 := by nlinarith
  have hδ_lt : errorAngle ε < Real.pi / 2 := by
    unfold errorAngle
    rw [Real.arccos_lt_pi_div_two]
    linarith
  have hδ_nonneg : 0 ≤ errorAngle ε := Real.arccos_nonneg _
  have hcos_eq : Real.cos (errorAngle ε) = 1 - ε ^ 2 / 2 := by
    linarith [one_sub_cos_errorAngle hε0 hε2]
  constructor
  · intro ⟨h1, h2⟩
    have hbound : ∀ x : ℝ, |x| ≤ 3 * Real.pi / 2 → 1 - Real.cos x ≤ ε ^ 2 / 2 →
        |x| ≤ errorAngle ε := by
      intro x hx hcx
      have hcos_ge : Real.cos (errorAngle ε) ≤ Real.cos |x| := by
        rw [Real.cos_abs, hcos_eq]; linarith
      by_cases hle : |x| ≤ Real.pi
      · by_contra hgt
        push Not at hgt
        have hlt : Real.cos |x| < Real.cos (errorAngle ε) :=
          Real.strictAntiOn_cos ⟨hδ_nonneg, by linarith⟩ ⟨abs_nonneg x, hle⟩ hgt
        linarith
      · push Not at hle
        have hcos_neg : Real.cos |x| ≤ 0 := by
          have h1' : Real.cos |x| = -Real.cos (|x| - Real.pi) := by
            rw [Real.cos_sub_pi]; ring
          have h2' : 0 ≤ Real.cos (|x| - Real.pi) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          linarith
        have hcos_pos : 0 < Real.cos (errorAngle ε) := by
          rw [hcos_eq]; linarith
        linarith
    refine ⟨hbound _ ?_ h1, hbound _ ?_ h2⟩
    · rw [abs_le]; constructor <;> linarith [hα.1, hα.2, hφ.1, hφ.2]
    · rw [abs_le]; constructor <;> linarith [hα.1, hα.2, hφ.1, hφ.2]
  · intro ⟨h1, h2⟩
    exact phase_angle_domain_imp hε0 hε2 h1 h2

/-- Counterexample showing the threshold `ε < √2` in `phase_angle_domain_iff_of_lt_sqrt_two` is
sharp: at `ε = √2`, `α = π`, `φ = π` (both in `(-π, π]`), Eqs. and hold, while `|φ/2 + α| = 3π/2
> π/2 = errorAngle (√2)`. -/
theorem phase_angle_domain_counterexample :
    let ε := Real.sqrt 2
    let α := Real.pi
    let φ := Real.pi
    α ∈ Set.Ioc (-Real.pi) Real.pi ∧
    φ ∈ Set.Ioc (-Real.pi) Real.pi ∧
    1 - Real.cos (φ / 2 + α) ≤ ε ^ 2 / 2 ∧
    1 - Real.cos (φ / 2 - α) ≤ ε ^ 2 / 2 ∧
    errorAngle ε < |φ / 2 + α| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hcos1 : Real.cos (Real.pi / 2 + Real.pi) = 0 := by
    rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hcos2 : Real.cos (Real.pi / 2 - Real.pi) = 0 := by
    have h : Real.pi / 2 - Real.pi = -(Real.pi / 2) := by ring
    rw [h, Real.cos_neg, Real.cos_pi_div_two]
  have herr : errorAngle (Real.sqrt 2) = Real.pi / 2 := by
    simp [errorAngle, hsq, Real.arccos_zero]
  refine ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩, ?_, ?_, ?_⟩
  · rw [hcos1, hsq]; norm_num
  · rw [hcos2, hsq]; norm_num
  · rw [herr, abs_of_pos (by linarith)]
    linarith

end Papers.arxiv_2301_04150
