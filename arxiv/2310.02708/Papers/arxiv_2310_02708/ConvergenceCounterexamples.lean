module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Matteo Nerini,
   Marco Di Renzo, Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Mutual Coupling: Modeling and Optimization", arXiv:2310.02708 (v1),
   https://arxiv.org/abs/2310.02708v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02708.Algorithm

/-!
# Case 1 Monotonicity Counterexamples (Section III.C.3, `README.md#formalization-notes`)

Formalizes concrete, strictly passive, mutually coupled BD-RIS counterexamples refuting the
unconditional fixed-`δ` monotonicity claim in Section III.C.3 (`FINAL_VERSION.tex`,
lines 389–390) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_02708.surrogateGain_not_monotone_for_small_delta`: for a fixed strictly
  passive coupled `2 × 2` matrix `Z_II` and every `0 < δ ≤ 1/4`, there exist valid `(z_RT, Z_I0)`
  satisfying `(1 : ℝ) * δ * ‖(Z_II + Z_I0)⁻¹‖_∞ < 1` with `C^1 < C^0`.
- `Papers.arxiv_2310_02708.surrogateGain_algo_not_monotone_for_small_delta`: same counterexample
  for the literal Algorithm S1–S6 trajectory `bdRisAlgoZ` (`C^2 < C^1`, since `Ω^0 = 0`).
- `Papers.arxiv_2310_02708.iterCoeffA_sq_not_monotone_concrete`: concrete `δ = 1/100`
  counterexample with `Z_I0 = 0` and `(1 : ℝ) * δ * ‖(Z_II + Z_I0)⁻¹‖_∞ = 1/50 < 1` showing strict
  decrease of the true channel gain `‖a^1‖ ^ 2 < ‖a^0‖ ^ 2`.
- `Papers.arxiv_2310_02708.iterCoeffA_sq_algo_not_monotone_concrete`: literal Algorithm S1–S6
  corollary (`‖a^2‖ ^ 2 < ‖a^1‖ ^ 2`).

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2310.02708v1`): Section III.C.3 (`lines 386–390`).

## Formalization Notes

- Documents the Case 1 monotonicity discrepancy in Section III.C.3 (`FINAL_VERSION.tex`,
  lines 389–390); see `README.md#formalization-notes` and `Convergence.lean` for repairs.
-/

public section

namespace Papers.arxiv_2310_02708

open Matrix
open scoped Matrix.Norms.Operator

/-! ### 1. Counterexamples for Fixed-`δ` Surrogate and True-Gain Monotonicity -/

section Counterexamples

private lemma sum_fin_two_one {α : Type*} [AddCommMonoid α] (f : Fin (2 * 1) → α) :
    ∑ i : Fin (2 * 1), f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma sum_fin_one_one {α : Type*} [AddCommMonoid α]
    (f : Fin (1 * (1 + 1) / 2) → α) :
    ∑ k : Fin (1 * (1 + 1) / 2), f k = f 0 :=
  Fin.sum_univ_one f

private lemma matrix_fin_two_one_ext {A B : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  revert i j
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩

private lemma vec_fin_two_one_ext {u v : Fin (2 * 1) → ℂ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

private lemma circulant2_inv (a b : ℂ) (hd : a ^ 2 - b ^ 2 ≠ 0) :
    (Matrix.of (fun i j : Fin (2 * 1) ↦ if i = j then a else b))⁻¹ =
      (a ^ 2 - b ^ 2)⁻¹ • Matrix.of fun i j : Fin (2 * 1) ↦ if i = j then a else -b := by
  refine Matrix.inv_eq_right_inv ?_
  refine matrix_fin_two_one_ext ?_ ?_ ?_ ?_
  · simp only [Matrix.mul_apply, sum_fin_two_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      show ((0 : Fin (2 * 1)) = 1) ↔ False by decide,
      show ((1 : Fin (2 * 1)) = 0) ↔ False by decide]
    field_simp [hd]
    ring
  · simp only [Matrix.mul_apply, sum_fin_two_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      show ((0 : Fin (2 * 1)) = 1) ↔ False by decide]
    field_simp [hd]
    ring
  · simp only [Matrix.mul_apply, sum_fin_two_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      show ((1 : Fin (2 * 1)) = 0) ↔ False by decide]
    field_simp [hd]
    ring
  · simp only [Matrix.mul_apply, sum_fin_two_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      show ((0 : Fin (2 * 1)) = 1) ↔ False by decide,
      show ((1 : Fin (2 * 1)) = 0) ↔ False by decide]
    field_simp [hd]
    ring

private noncomputable def ceZII : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℂ) else (1 / 2 : ℂ)

private noncomputable def ceZRI : Fin (2 * 1) → ℂ := fun i ↦ if i = 0 then (1 / 2 : ℂ) else 1

private noncomputable def ceZIT : Fin (2 * 1) → ℂ := fun i ↦ if i = 0 then (1 : ℂ) else (1 / 2 : ℂ)

private lemma isStrictlyPassive_ceZII : IsStrictlyPassive ceZII := by
  rw [isStrictlyPassive_iff]
  intro x hx
  have hre :
      (star x ⬝ᵥ (ceZII *ᵥ x)).re =
        (1 / 2 : ℝ) * (Complex.normSq (x 0) + Complex.normSq (x 1) +
          Complex.normSq (x 0 + x 1)) := by
    simp only [ceZII, dotProduct, Matrix.mulVec, sum_fin_two_one, Matrix.of_apply, ↓reduceIte,
      show ((0 : Fin (2 * 1)) = 1) ↔ False by decide,
      show ((1 : Fin (2 * 1)) = 0) ↔ False by decide]
    simp only [Complex.add_re, Complex.mul_re, Complex.normSq_apply, Complex.add_im]
    norm_num
    ring
  rw [hre]
  have hpos : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [h0, h1])
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
  linarith [Complex.normSq_nonneg (x 0 + x 1)]

private lemma ceZII_offDiag_ne_zero : ceZII 0 1 ≠ 0 := by
  simp [ceZII]

private lemma exp_I_arg_I_mul {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (Complex.I * ↑(Complex.arg (Complex.I * w) - Complex.arg w)) = Complex.I := by
  have hIw : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
  have h1 :
      Complex.exp (Complex.I * ↑(Complex.arg (Complex.I * w))) =
        (Complex.I * w) / (‖Complex.I * w‖ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.I * w)
    rw [mul_comm ↑(Complex.arg (Complex.I * w)) Complex.I] at h
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hIw)) (by
      rw [mul_comm, h])
  have h2 : Complex.exp (Complex.I * ↑(Complex.arg w)) = w / (‖w‖ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [mul_comm ↑(Complex.arg w) Complex.I] at h
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)) (by
      rw [mul_comm, h])
  rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, h1, h2, norm_mul, Complex.norm_I, one_mul]
  have hw0 : (w : ℂ) ≠ 0 := hw
  have hnw0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  field_simp [hw0, hnw0]

private lemma exp_I_arg_one_sub_neg_I_real {r : ℝ} (hr : 0 < r) :
    Complex.exp (Complex.I * ↑(Complex.arg (1 : ℂ) - Complex.arg (-Complex.I * (r : ℂ)))) =
      Complex.I := by
  have harg1 : Complex.arg (1 : ℂ) = 0 := Complex.arg_one
  have hne : -Complex.I * (r : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hr.ne')
  have h2 :
      Complex.exp (Complex.I * ↑(Complex.arg (-Complex.I * (r : ℂ)))) =
        (-Complex.I * (r : ℂ)) / (‖-Complex.I * (r : ℂ)‖ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * (r : ℂ))
    rw [mul_comm ↑(Complex.arg (-Complex.I * (r : ℂ))) Complex.I] at h
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)) (by
      rw [mul_comm, h])
  rw [harg1, zero_sub, Complex.ofReal_neg, mul_neg, Complex.exp_neg, h2, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [hr0]
  rw [Complex.I_sq]

private lemma iterEP_two_one_apply (z_RI : Fin (2 * 1) → ℂ)
    (Z_II Z_I : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) (z_IT : Fin (2 * 1) → ℂ) (g : Fin 2) :
    iterEP z_RI Z_II Z_I z_IT g 0 =
      iterVecC Z_II Z_I z_IT (groupEquiv 2 1 (0, g)) *
        iterVecB z_RI Z_II Z_I (groupEquiv 2 1 (0, g)) := by
  have hp : (finProdFinEquiv.symm (0 : Fin (1 * 1))) = (0, 0) :=
    finProdFinEquiv.injective (Fin.ext (by simp))
  rw [iterEP_def, vecMul, dotProduct, Fin.sum_univ_one]
  simp only [iterVecEFlat_apply, duplicationMatrix_apply, hp, symTriIndex_def, Fin.val_zero,
    le_refl, ↓reduceIte, mul_one, groupSlice_apply]

/-- Case 1 counterexample (`FINAL_VERSION.tex`, lines 389–390; `README.md#formalization-notes`):
for a fixed strictly passive coupled `2 × 2` RIS mutual-coupling impedance `Z_II` and fixed
channel vectors `z_RI, z_IT`, and for **every** small step size `0 < δ ≤ 1/4` (even satisfying
`Mbar * δ * ‖(Z_II + Z_I^0)⁻¹‖_∞ < 1`), the surrogate sequence `C^l` can strictly decrease
(`C^1 < C^0`). -/
theorem surrogateGain_not_monotone_for_small_delta :
    ∃ (Z_II : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ)
      (z_RI z_IT : Fin (2 * 1) → ℂ),
      IsStrictlyPassive Z_II ∧
      Z_II 0 1 ≠ 0 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
        ∃ (z_RT : ℂ) (Z_I0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ),
          IsGroupBDRISImpedance Z_I0 ∧
          (1 : ℝ) * δ * ‖(Z_II + Z_I0)⁻¹‖ < 1 ∧
          surrogateGain 2 1 z_RT z_RI Z_II
              (bdRisIterSeq 2 1 z_RT z_RI Z_II Z_I0 z_IT δ 1) z_IT δ <
            surrogateGain 2 1 z_RT z_RI Z_II
              (bdRisIterSeq 2 1 z_RT z_RI Z_II Z_I0 z_IT δ 0) z_IT δ := by
  refine ⟨ceZII, ceZRI, ceZIT, isStrictlyPassive_ceZII, ceZII_offDiag_ne_zero, fun δ hδ0 hδ1 ↦ ?_⟩
  let d₀ : ℂ := (1 - Complex.I * (δ : ℂ)) ^ 2 - (1 / 4 : ℂ)
  have hd₀_im : d₀.im = -2 * δ := by
    simp only [d₀, sq]
    norm_num
    ring
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [hd₀_im, Complex.zero_im] at him
    linarith
  let A₀_inv : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
    d₀⁻¹ • Matrix.of fun i j ↦ if i = j then 1 - Complex.I * (δ : ℂ) else -(1 / 2 : ℂ)
  let Z_I0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
    Matrix.diagonal fun _ ↦ Complex.I * ((-δ : ℝ) : ℂ)
  have hZ_I0 : IsGroupBDRISImpedance Z_I0 := isGroupBDRISImpedance_diagonal 2 1 (fun _ ↦ -δ)
  have hsum_eq : ceZII + Z_I0 =
      Matrix.of fun i j : Fin (2 * 1) ↦ if i = j then 1 - Complex.I * (δ : ℂ) else (1 / 2 : ℂ) := by
    ext i j
    simp only [ceZII, Z_I0, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Complex.ofReal_neg, mul_neg]
    split_ifs <;> ring
  have hA₀_inv : (ceZII + Z_I0)⁻¹ = A₀_inv := by
    have hquarter : (1 / 2 : ℂ) ^ 2 = (1 / 4 : ℂ) := by norm_num
    have hdet₀ : (1 - Complex.I * (δ : ℂ)) ^ 2 - (1 / 2 : ℂ) ^ 2 ≠ 0 := by rwa [hquarter]
    rw [hsum_eq, circulant2_inv (1 - Complex.I * (δ : ℂ)) (1 / 2 : ℂ) hdet₀, hquarter]
  let u : ℂ := (1 - Complex.I * (δ : ℂ)) * d₀⁻¹
  let v : ℂ := -(1 / 2 : ℂ) * d₀⁻¹
  have hv_ne : v ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero hd₀_ne)
  let w₀ : ℂ := (Complex.I * (δ : ℂ) * v) * (1 + Complex.I * (δ : ℂ) * u)
  have hu_eq : 1 + Complex.I * (δ : ℂ) * u = ((3 / 4 : ℂ) - Complex.I * (δ : ℂ)) * d₀⁻¹ := by
    dsimp only [u]
    field_simp [hd₀_ne]
    dsimp only [d₀]
    ring
  have h1u_ne : 1 + Complex.I * (δ : ℂ) * u ≠ 0 := by
    rw [hu_eq]
    refine mul_ne_zero ?_ (inv_ne_zero hd₀_ne)
    intro h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  have hw₀_ne : w₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ0.ne'))
      hv_ne) h1u_ne
  let z_RT : ℂ := Complex.I * w₀ + ceZRI ⬝ᵥ (A₀_inv *ᵥ ceZIT)
  refine ⟨z_RT, Z_I0, hZ_I0, ?_, ?_⟩
  · have hnorm_d₀ : 3 / 4 ≤ ‖d₀‖ := by
      have hd₀_sq : 9 / 16 ≤ Complex.normSq d₀ := by
        have hre : d₀.re = 3 / 4 - δ ^ 2 := by
          simp only [d₀, sq]; norm_num; ring
        rw [Complex.normSq_apply, hre, hd₀_im]
        nlinarith [sq_nonneg δ]
      rw [Complex.norm_def]
      calc
        (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (Complex.normSq d₀) := Real.sqrt_le_sqrt (by linarith)
    have hA₀_norm : ‖(ceZII + Z_I0)⁻¹‖ ≤ 7 / 3 := by
      rw [hA₀_inv]
      let B : NNReal := ⟨7 / 3, by norm_num⟩
      change (‖A₀_inv‖₊ : ℝ) ≤ (B : ℝ)
      rw [Matrix.linfty_opNNNorm_def, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      have hrow : ∀ r : Fin (2 * 1), ∑ c : Fin (2 * 1), ‖A₀_inv r c‖ =
          (‖1 - Complex.I * (δ : ℂ)‖ + 1 / 2) / ‖d₀‖ := by
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp only [A₀_inv, sum_fin_two_one, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
            ↓reduceIte, show ((0 : Fin (2 * 1)) = 1) ↔ False by decide, norm_mul, norm_inv]
          norm_num [div_eq_mul_inv]
          ring
        · simp only [A₀_inv, sum_fin_two_one, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
            ↓reduceIte, show ((1 : Fin (2 * 1)) = 0) ↔ False by decide, norm_mul, norm_inv]
          norm_num [div_eq_mul_inv]
          ring
      rw [show (∑ c : Fin (2 * 1), ((‖A₀_inv i c‖₊ : ℝ))) = ∑ c, ‖A₀_inv i c‖ from rfl, hrow i]
      have hnum : ‖1 - Complex.I * (δ : ℂ)‖ ≤ 5 / 4 := by
        calc
          ‖1 - Complex.I * (δ : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (δ : ℂ)‖ := norm_sub_le _ _
          _ = 1 + δ := by simp [Real.norm_of_nonneg hδ0.le]
          _ ≤ 5 / 4 := by linarith
      change (‖1 - Complex.I * (δ : ℂ)‖ + 1 / 2) / ‖d₀‖ ≤ (7 / 3 : ℝ)
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hnorm_d₀)]
      nlinarith
    calc
      (1 : ℝ) * δ * ‖(ceZII + Z_I0)⁻¹‖ ≤ 1 * (1 / 4) * (7 / 3) := by gcongr
      _ < 1 := by norm_num
  · have hbd0 : ceZRI ᵥ* A₀_inv = fun i : Fin (2 * 1) ↦
        if i = 0 then Complex.I * (δ : ℂ) * v else 1 + Complex.I * (δ : ℂ) * u := by
      refine vec_fin_two_one_ext ?_ ?_
      · simp only [vecMul, dotProduct, sum_fin_two_one, ceZRI, A₀_inv, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, ↓reduceIte,
          show ((1 : Fin (2 * 1)) = 0) ↔ False by decide, v]
        field_simp [hd₀_ne]
        ring
      · simp only [vecMul, dotProduct, sum_fin_two_one, ceZRI, A₀_inv, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, ↓reduceIte,
          show ((0 : Fin (2 * 1)) = 1) ↔ False by decide,
          show ((1 : Fin (2 * 1)) = 0) ↔ False by decide, u]
        field_simp [hd₀_ne]
        dsimp only [d₀]
        ring
    have hc0 : A₀_inv *ᵥ ceZIT = fun i : Fin (2 * 1) ↦
        if i = 0 then 1 + Complex.I * (δ : ℂ) * u else Complex.I * (δ : ℂ) * v := by
      refine vec_fin_two_one_ext ?_ ?_
      · simp only [Matrix.mulVec, dotProduct, sum_fin_two_one, ceZIT, A₀_inv, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, ↓reduceIte,
          show ((0 : Fin (2 * 1)) = 1) ↔ False by decide,
          show ((1 : Fin (2 * 1)) = 0) ↔ False by decide, u]
        field_simp [hd₀_ne]
        dsimp only [d₀]
        ring
      · simp only [Matrix.mulVec, dotProduct, sum_fin_two_one, ceZIT, A₀_inv, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, ↓reduceIte,
          show ((1 : Fin (2 * 1)) = 0) ↔ False by decide, v]
        field_simp [hd₀_ne]
        ring
    have hg0 : groupEquiv 2 1 (0, 0) = 0 := Fin.ext (by norm_num [groupEquiv_val])
    have hg1 : groupEquiv 2 1 (0, 1) = 1 := Fin.ext (by norm_num [groupEquiv_val])
    have he0 : ∀ g : Fin 2, iterEP ceZRI ceZII Z_I0 ceZIT g 0 = w₀ := fun g ↦ by
      rw [iterEP_two_one_apply, iterVecB_def, iterVecC_def, hA₀_inv, hbd0, hc0]
      fin_cases g
      · simp [hg0, w₀, mul_comm]
      · simp [hg1, w₀]
    have ha0 : iterCoeffA z_RT ceZRI ceZII Z_I0 ceZIT = Complex.I * w₀ := by
      rw [iterCoeffA_def, hA₀_inv]
      dsimp only [z_RT]
      ring
    have hopt0 : ∀ g : Fin 2,
        optOmegaVec δ (iterCoeffA z_RT ceZRI ceZII Z_I0 ceZIT)
          (iterEP ceZRI ceZII Z_I0 ceZIT g) 0 = (δ : ℂ) * Complex.I := fun g ↦ by
      rw [optOmegaVec_apply, ha0, he0 g, exp_I_arg_I_mul hw₀_ne]
    have hopt0_sub : ∀ (g : Fin 2) (k : Fin (1 * (1 + 1) / 2)),
        optOmegaVec δ (iterCoeffA z_RT ceZRI ceZII Z_I0 ceZIT)
          (iterEP ceZRI ceZII Z_I0 ceZIT g) k = (δ : ℂ) * Complex.I := fun g k ↦ by
      have hk : k = 0 := Fin.ext (by omega)
      rw [hk, hopt0 g]
    have hgs : ∀ r : Fin (2 * 1), ((groupEquiv 2 1).symm r).2 = r := fun r ↦
      Fin.ext (by rw [groupEquiv_symm_snd_val, Nat.div_one])
    have hOm0 : optOmegaMatrix 2 1 z_RT ceZRI ceZII Z_I0 ceZIT δ =
        Matrix.diagonal fun _ ↦ (δ : ℂ) * Complex.I := by
      ext i j
      rw [optOmegaMatrix_def, bdRisImpedance_apply, hgs i, hgs j, Matrix.diagonal_apply]
      split_ifs with hij
      · rw [reconstructSymmBlock_apply, hopt0_sub]
      · rfl
    have hZ1 : bdRisIterSeq 2 1 z_RT ceZRI ceZII Z_I0 ceZIT δ 1 = 0 := by
      rw [bdRisIterSeq_succ, bdRisIterSeq_zero, hOm0, bdRisUpdate_def]
      ext i j
      simp only [Z_I0, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, Matrix.zero_apply]
      split_ifs <;> simp [Complex.mul_im]
    have hC0 : surrogateGain 2 1 z_RT ceZRI ceZII Z_I0 ceZIT δ =
        Complex.normSq ((δ : ℂ) * v) *
          Complex.normSq (((1 + 2 * δ : ℝ) : ℂ) * (1 + Complex.I * (δ : ℂ) * u)) := by
      rw [surrogateGain_eq_norm_sq_iterEP]
      have hsum :
          ∑ g : Fin 2, iterEP ceZRI ceZII Z_I0 ceZIT g ⬝ᵥ
              (fun k ↦ ((optOmegaVec δ (iterCoeffA z_RT ceZRI ceZII Z_I0 ceZIT)
                (iterEP ceZRI ceZII Z_I0 ceZIT g) k).im : ℂ)) =
            2 * (δ : ℂ) * w₀ := by
        rw [Fin.sum_univ_two]
        simp only [dotProduct, sum_fin_one_one, hopt0 0, hopt0 1, he0 0, he0 1]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero]
        ring
      rw [hsum, ha0]
      have hfac :
          Complex.I * w₀ + Complex.I * (2 * (δ : ℂ) * w₀) =
            -((δ : ℂ) * v * (((1 + 2 * δ : ℝ) : ℂ) * (1 + Complex.I * (δ : ℂ) * u))) := by
        have hI3 : (Complex.I ^ 3 : ℂ) = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        dsimp only [w₀]
        push_cast
        ring_nf
        rw [Complex.I_sq, hI3]
        ring
      rw [hfac, Complex.sq_norm, Complex.normSq_neg, Complex.normSq_mul]
    let ceZII_inv : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.of fun i j ↦ if i = j then (4 / 3 : ℂ) else -(2 / 3 : ℂ)
    have hceZII_inv : ceZII⁻¹ = ceZII_inv := by
      rw [ceZII, circulant2_inv (1 : ℂ) (1 / 2 : ℂ) (by norm_num)]
      refine matrix_fin_two_one_ext ?_ ?_ ?_ ?_ <;>
        simp [ceZII_inv] <;> norm_num
    have hbd1 : iterVecB ceZRI ceZII 0 = fun i : Fin (2 * 1) ↦ if i = 0 then (0 : ℂ) else 1 := by
      rw [iterVecB_def, add_zero, hceZII_inv]
      refine vec_fin_two_one_ext ?_ ?_ <;>
        simp [vecMul, dotProduct, ceZRI, ceZII_inv] <;> norm_num
    have hc1 : iterVecC ceZII 0 ceZIT = fun i : Fin (2 * 1) ↦ if i = 0 then (1 : ℂ) else 0 := by
      rw [iterVecC_def, add_zero, hceZII_inv]
      refine vec_fin_two_one_ext ?_ ?_ <;>
        simp [Matrix.mulVec, dotProduct, ceZIT, ceZII_inv] <;> norm_num
    have he1 : ∀ g : Fin 2, iterEP ceZRI ceZII 0 ceZIT g 0 = 0 := fun g ↦ by
      rw [iterEP_two_one_apply, hbd1, hc1]
      fin_cases g
      · simp [hg0]
      · simp [hg1]
    have ha1 : iterCoeffA z_RT ceZRI ceZII 0 ceZIT =
        -((δ : ℂ) * v) * ((1 + Complex.I * (δ : ℂ) * u) + (δ : ℂ)) := by
      rw [iterCoeffA_def, add_zero, hceZII_inv]
      have hdot0 : ceZRI ⬝ᵥ (A₀_inv *ᵥ ceZIT) =
          (1 / 2 : ℂ) - (δ : ℂ) ^ 2 * v := by
        have hv1 : ceZRI ⬝ᵥ (A₀_inv *ᵥ ceZIT) = (ceZRI ᵥ* A₀_inv) ⬝ᵥ ceZIT :=
          Matrix.dotProduct_mulVec ceZRI A₀_inv ceZIT
        rw [hv1, hbd0]
        simp only [dotProduct, sum_fin_two_one, ceZIT, ↓reduceIte,
          show ((1 : Fin (2 * 1)) = 0) ↔ False by decide, u, v]
        field_simp [hd₀_ne]
        dsimp only [d₀]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hdot1 : ceZRI ⬝ᵥ (ceZII_inv *ᵥ ceZIT) = (1 / 2 : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, sum_fin_two_one, ceZRI, ceZII_inv, ceZIT,
          ↓reduceIte, show ((1 : Fin (2 * 1)) = 0) ↔ False by decide]
        norm_num
      dsimp only [z_RT]
      rw [hdot0, hdot1]
      dsimp only [w₀]
      rw [show Complex.I * (Complex.I * (δ : ℂ) * v * (1 + Complex.I * (δ : ℂ) * u)) =
          -((δ : ℂ) * v) * (1 + Complex.I * (δ : ℂ) * u) by
        calc Complex.I * (Complex.I * (δ : ℂ) * v * (1 + Complex.I * (δ : ℂ) * u))
            = (Complex.I * Complex.I) * ((δ : ℂ) * v) * (1 + Complex.I * (δ : ℂ) * u) := by ring
          _ = -((δ : ℂ) * v) * (1 + Complex.I * (δ : ℂ) * u) := by rw [Complex.I_mul_I]; ring]
      ring
    have hC1 : surrogateGain 2 1 z_RT ceZRI ceZII 0 ceZIT δ =
        Complex.normSq ((δ : ℂ) * v) *
          Complex.normSq ((1 + Complex.I * (δ : ℂ) * u) + (δ : ℂ)) := by
      rw [surrogateGain_eq_norm_sq_iterEP]
      have hsum :
          ∑ g : Fin 2, iterEP ceZRI ceZII 0 ceZIT g ⬝ᵥ
              (fun k ↦ ((optOmegaVec δ (iterCoeffA z_RT ceZRI ceZII 0 ceZIT)
                (iterEP ceZRI ceZII 0 ceZIT g) k).im : ℂ)) = 0 := by
        rw [Fin.sum_univ_two]
        simp [dotProduct, he1 0, he1 1]
      rw [hsum, mul_zero, add_zero, ha1, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_neg]
    rw [hZ1, bdRisIterSeq_zero, hC1, hC0]
    have hdv_pos : 0 < Complex.normSq ((δ : ℂ) * v) :=
      Complex.normSq_pos.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ0.ne') hv_ne)
    refine mul_lt_mul_of_pos_left ?_ hdv_pos
    have hd0_pos : 0 < Complex.normSq d₀ := Complex.normSq_pos.mpr hd₀_ne
    rw [← mul_lt_mul_iff_right₀ hd0_pos, ← Complex.normSq_mul, ← Complex.normSq_mul]
    have hlhs : ((1 + Complex.I * (δ : ℂ) * u) + (δ : ℂ)) * d₀ =
        ((3 / 4 : ℂ) - Complex.I * (δ : ℂ)) + (δ : ℂ) * d₀ := by
      rw [add_mul, hu_eq, mul_assoc, inv_mul_cancel₀ hd₀_ne, mul_one]
    have hrhs : (((1 + 2 * δ : ℝ) : ℂ) * (1 + Complex.I * (δ : ℂ) * u)) * d₀ =
        ((1 + 2 * δ : ℝ) : ℂ) * ((3 / 4 : ℂ) - Complex.I * (δ : ℂ)) := by
      rw [mul_assoc, hu_eq, mul_assoc, inv_mul_cancel₀ hd₀_ne, mul_one]
    rw [mul_comm d₀ _, hlhs, mul_comm d₀ _, hrhs]
    have hL_eval :
        Complex.normSq (((3 / 4 : ℂ) - Complex.I * (δ : ℂ)) + (δ : ℂ) * d₀) =
          (3 / 4 + 3 / 4 * δ - δ ^ 3) ^ 2 + (δ + 2 * δ ^ 2) ^ 2 := by
      have hre : (((3 / 4 : ℂ) - Complex.I * (δ : ℂ)) + (δ : ℂ) * d₀).re =
          3 / 4 + 3 / 4 * δ - δ ^ 3 := by
        simp only [d₀, sq]; norm_num; ring
      have him : (((3 / 4 : ℂ) - Complex.I * (δ : ℂ)) + (δ : ℂ) * d₀).im =
          -(δ + 2 * δ ^ 2) := by
        simp only [d₀, sq]; norm_num; ring
      rw [Complex.normSq_apply, hre, him]
      ring
    have hR_eval :
        Complex.normSq (((1 + 2 * δ : ℝ) : ℂ) * ((3 / 4 : ℂ) - Complex.I * (δ : ℂ))) =
          (1 + 2 * δ) ^ 2 * (9 / 16 + δ ^ 2) := by
      rw [Complex.normSq_mul]
      have h1 : Complex.normSq ((1 + 2 * δ : ℝ) : ℂ) = (1 + 2 * δ) ^ 2 := by
        simp [Complex.normSq_apply, sq]
      have h2 : Complex.normSq ((3 / 4 : ℂ) - Complex.I * (δ : ℂ)) = 9 / 16 + δ ^ 2 := by
        simp [Complex.normSq_apply]; norm_num; ring
      rw [h1, h2]
    rw [hL_eval, hR_eval]
    have hpow : δ ^ 6 < 1 / 4 * δ ^ 2 := by
      have hd2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
      have hd4 : δ ^ 4 ≤ 1 / 256 := by nlinarith
      have hd2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
      nlinarith
    nlinarith [sq_nonneg δ, sq_nonneg (δ ^ 2)]

/-- Literal Algorithm S1–S6 corollary (`bdRisAlgoZ` with `Ω^0 = 0`): for every `0 < δ ≤ 1/4`,
`C^2 < C^1` can occur under all strict-passivity and step-size assumptions. -/
theorem surrogateGain_algo_not_monotone_for_small_delta :
    ∃ (Z_II : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ)
      (z_RI z_IT : Fin (2 * 1) → ℂ),
      IsStrictlyPassive Z_II ∧
      Z_II 0 1 ≠ 0 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
        ∃ (z_RT : ℂ) (Z_I0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ),
          IsGroupBDRISImpedance Z_I0 ∧
          (1 : ℝ) * δ * ‖(Z_II + Z_I0)⁻¹‖ < 1 ∧
          surrogateGain 2 1 z_RT z_RI Z_II
              (bdRisAlgoZ 2 1 z_RT z_RI Z_II Z_I0 z_IT δ 2) z_IT δ <
            surrogateGain 2 1 z_RT z_RI Z_II
              (bdRisAlgoZ 2 1 z_RT z_RI Z_II Z_I0 z_IT δ 1) z_IT δ := by
  obtain ⟨Z_II, z_RI, z_IT, hII, hOff, hfor⟩ := surrogateGain_not_monotone_for_small_delta
  refine ⟨Z_II, z_RI, z_IT, hII, hOff, fun δ hδ0 hδ1 ↦ ?_⟩
  obtain ⟨z_RT, Z_I0, hI0, hsmall, hlt⟩ := hfor δ hδ0 hδ1
  refine ⟨z_RT, Z_I0, hI0, hsmall, ?_⟩
  simpa only [bdRisAlgoZ_succ_eq_bdRisIterSeq] using hlt

/-- Concrete fixed-`δ = 1/100` counterexample showing that even the true channel gain
`|a^l|^2 = |z_{RT} - z_{RI} (Z_{II} + Z_I^l)^{-1} z_{IT}|^2` can strictly decrease
(`|a^1|^2 < |a^0|^2`) when the first-order sensitivity `e_g^0 P` is small relative to `δ`,
satisfying `IsStrictlyPassive Z_II`, `IsGroupBDRISImpedance Z_I0`, and
`Mbar * δ * ‖(Z_II + Z_I0)⁻¹‖_∞ < 1`. -/
theorem iterCoeffA_sq_not_monotone_concrete :
    let δ : ℝ := 1 / 100
    let eps : ℝ := 1 / 10000
    let Z_II : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.of fun i j ↦ if i = j then (1 : ℂ) else (1 / 2 : ℂ)
    let b₀ : Fin (2 * 1) → ℂ := fun i ↦ if i = 0 then -Complex.I * (eps : ℂ) else 1
    let c₀ : Fin (2 * 1) → ℂ := fun i ↦ if i = 0 then 1 else -Complex.I * (eps : ℂ)
    let z_RI : Fin (2 * 1) → ℂ := b₀ ᵥ* Z_II
    let z_IT : Fin (2 * 1) → ℂ := Z_II *ᵥ c₀
    let z_RT : ℂ := 1 + z_RI ⬝ᵥ c₀
    let Z_I0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := 0
    IsStrictlyPassive Z_II ∧
      Z_II 0 1 ≠ 0 ∧
      IsGroupBDRISImpedance Z_I0 ∧
      (1 : ℝ) * δ * ‖(Z_II + Z_I0)⁻¹‖ < 1 ∧
      ‖iterCoeffA z_RT z_RI Z_II (bdRisIterSeq 2 1 z_RT z_RI Z_II Z_I0 z_IT δ 1) z_IT‖ ^ 2 <
        ‖iterCoeffA z_RT z_RI Z_II (bdRisIterSeq 2 1 z_RT z_RI Z_II Z_I0 z_IT δ 0) z_IT‖ ^ 2 := by
  intro δ eps Z_II b₀ c₀ z_RI z_IT z_RT Z_I0
  change IsStrictlyPassive ceZII ∧
      ceZII 0 1 ≠ 0 ∧
      IsGroupBDRISImpedance Z_I0 ∧
      (1 : ℝ) * δ * ‖(ceZII + Z_I0)⁻¹‖ < 1 ∧
      ‖iterCoeffA z_RT z_RI ceZII (bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1) z_IT‖ ^ 2 <
        ‖iterCoeffA z_RT z_RI ceZII (bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 0) z_IT‖ ^ 2
  have hZ0 : IsGroupBDRISImpedance Z_I0 := by
    rw [show Z_I0 = Matrix.diagonal fun _ ↦ Complex.I * ((0 : ℝ) : ℂ) by ext i j; simp [Z_I0]]
    exact isGroupBDRISImpedance_diagonal 2 1 (fun _ ↦ 0)
  let ceZII_inv : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
    Matrix.of fun i j ↦ if i = j then (4 / 3 : ℂ) else -(2 / 3 : ℂ)
  have hceZII_inv : ceZII⁻¹ = ceZII_inv := by
    rw [ceZII, circulant2_inv (1 : ℂ) (1 / 2 : ℂ) (by norm_num)]
    refine matrix_fin_two_one_ext ?_ ?_ ?_ ?_ <;>
      simp [ceZII_inv] <;> norm_num
  have hceZII_inv_left : ceZII_inv * ceZII = 1 := by
    rw [← hceZII_inv]
    exact Matrix.nonsing_inv_mul ceZII ((ceZII.isUnit_iff_isUnit_det).mp
      (isUnit_of_isStrictlyPassive isStrictlyPassive_ceZII))
  have hceZII_inv_right : ceZII * ceZII_inv = 1 := by
    rw [← hceZII_inv]
    exact Matrix.mul_nonsing_inv ceZII ((ceZII.isUnit_iff_isUnit_det).mp
      (isUnit_of_isStrictlyPassive isStrictlyPassive_ceZII))
  have hsmall : (1 : ℝ) * δ * ‖(ceZII + Z_I0)⁻¹‖ < 1 := by
    have hnorm : ‖(ceZII + Z_I0)⁻¹‖ = 2 := by
      rw [show Z_I0 = 0 from rfl, add_zero, hceZII_inv, ← coe_nnNorm, Matrix.linfty_opNNNorm_def]
      have hrow : ∀ i : Fin (2 * 1), ∑ j : Fin (2 * 1), ‖ceZII_inv i j‖₊ = (2 : NNReal) := by
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp only [ceZII_inv, sum_fin_two_one, Matrix.of_apply, ↓reduceIte,
            show ((0 : Fin (2 * 1)) = 1) ↔ False by decide]
          exact NNReal.coe_injective (by norm_num)
        · simp only [ceZII_inv, sum_fin_two_one, Matrix.of_apply, ↓reduceIte,
            show ((1 : Fin (2 * 1)) = 0) ↔ False by decide]
          exact NNReal.coe_injective (by norm_num)
      have hsup : Finset.univ.sup (fun i : Fin (2 * 1) ↦ ∑ j : Fin (2 * 1), ‖ceZII_inv i j‖₊) =
          (2 : NNReal) := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ (hrow i).le) ?_
        rw [← hrow 0]
        exact Finset.le_sup (f := fun i ↦ ∑ j : Fin (2 * 1), ‖ceZII_inv i j‖₊) (Finset.mem_univ 0)
      rw [hsup]
      norm_num
    rw [hnorm]
    norm_num [δ]
  refine ⟨isStrictlyPassive_ceZII, ceZII_offDiag_ne_zero, hZ0, hsmall, ?_⟩
  have hb0_eq : iterVecB z_RI ceZII 0 = b₀ := by
    rw [iterVecB_def, add_zero, hceZII_inv, show z_RI = b₀ ᵥ* ceZII from rfl]
    rw [Matrix.vecMul_vecMul, hceZII_inv_right, Matrix.vecMul_one]
  have hc0_eq : iterVecC ceZII 0 z_IT = c₀ := by
    rw [iterVecC_def, add_zero, hceZII_inv, show z_IT = ceZII *ᵥ c₀ from rfl]
    rw [Matrix.mulVec_mulVec, hceZII_inv_left, Matrix.one_mulVec]
  have ha0 : iterCoeffA z_RT z_RI ceZII 0 z_IT = 1 := by
    rw [iterCoeffA_def, add_zero, hceZII_inv]
    have hmul : ceZII_inv *ᵥ z_IT = c₀ := by
      rw [show z_IT = ceZII *ᵥ c₀ from rfl, Matrix.mulVec_mulVec, hceZII_inv_left,
        Matrix.one_mulVec]
    rw [hmul, show z_RT = 1 + z_RI ⬝ᵥ c₀ from rfl]
    ring
  have hg0 : groupEquiv 2 1 (0, 0) = 0 := Fin.ext (by norm_num [groupEquiv_val])
  have hg1 : groupEquiv 2 1 (0, 1) = 1 := Fin.ext (by norm_num [groupEquiv_val])
  have he0 : ∀ g : Fin 2, iterEP z_RI ceZII 0 z_IT g 0 = -Complex.I * (eps : ℂ) := fun g ↦ by
    rw [iterEP_two_one_apply, hb0_eq, hc0_eq]
    fin_cases g
    · simp [hg0, b₀, c₀]
    · simp [hg1, b₀, c₀]
  have hopt0 : ∀ g : Fin 2,
      optOmegaVec δ (iterCoeffA z_RT z_RI ceZII 0 z_IT)
        (iterEP z_RI ceZII 0 z_IT g) 0 = (δ : ℂ) * Complex.I := fun g ↦ by
    rw [optOmegaVec_apply, ha0, he0 g, exp_I_arg_one_sub_neg_I_real (by norm_num [eps])]
  have hopt0_sub : ∀ (g : Fin 2) (k : Fin (1 * (1 + 1) / 2)),
      optOmegaVec δ (iterCoeffA z_RT z_RI ceZII 0 z_IT)
        (iterEP z_RI ceZII 0 z_IT g) k = (δ : ℂ) * Complex.I := fun g k ↦ by
    have hk : k = 0 := Fin.ext (by omega)
    rw [hk, hopt0 g]
  have hgs : ∀ r : Fin (2 * 1), ((groupEquiv 2 1).symm r).2 = r := fun r ↦
    Fin.ext (by rw [groupEquiv_symm_snd_val, Nat.div_one])
  have hOm0 : optOmegaMatrix 2 1 z_RT z_RI ceZII Z_I0 z_IT δ =
      Matrix.diagonal fun _ ↦ (δ : ℂ) * Complex.I := by
    ext i j
    rw [optOmegaMatrix_def, bdRisImpedance_apply, hgs i, hgs j, Matrix.diagonal_apply]
    split_ifs with hij
    · rw [reconstructSymmBlock_apply, hopt0_sub]
    · rfl
  have hZ1 : bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1 =
      Matrix.diagonal fun _ ↦ Complex.I * (δ : ℂ) := by
    rw [bdRisIterSeq_succ, bdRisIterSeq_zero, show Z_I0 = 0 from rfl, bdRisUpdate_def,
      show optOmegaMatrix 2 1 z_RT z_RI ceZII 0 z_IT δ =
        Matrix.diagonal fun _ ↦ (δ : ℂ) * Complex.I from hOm0, zero_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [Complex.mul_im]
  let d₁ : ℂ := (1 + Complex.I * (δ : ℂ)) ^ 2 - (1 / 4 : ℂ)
  have hd₁_val : d₁ = (3 / 4 - 1 / 10000 : ℂ) + Complex.I * (1 / 50 : ℂ) := by
    apply Complex.ext <;> simp [d₁, δ, sq] <;> norm_num
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [hd₁_val] at hre
    norm_num at hre
  let B₁ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 + Complex.I * (δ : ℂ) else -(1 / 2 : ℂ)
  let A₁_inv : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := d₁⁻¹ • B₁
  have hsum1_eq : ceZII + bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1 =
      Matrix.of fun i j : Fin (2 * 1) ↦
        if i = j then 1 + Complex.I * (δ : ℂ) else (1 / 2 : ℂ) := by
    rw [hZ1]
    ext i j
    simp only [ceZII, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hA₁_inv : (ceZII + bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1)⁻¹ = A₁_inv := by
    have hquarter : (1 / 2 : ℂ) ^ 2 = (1 / 4 : ℂ) := by norm_num
    have hdet₁ : (1 + Complex.I * (δ : ℂ)) ^ 2 - (1 / 2 : ℂ) ^ 2 ≠ 0 := by rwa [hquarter]
    rw [hsum1_eq, circulant2_inv (1 + Complex.I * (δ : ℂ)) (1 / 2 : ℂ) hdet₁, hquarter]
  let num₁ : ℂ :=
    (1499703000001 / 2000000000000 : ℂ) + Complex.I * (1000001 / 50000000 : ℂ)
  have hmul_num : d₁ * iterCoeffA z_RT z_RI ceZII
      (bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1) z_IT = num₁ := by
    have hcoeff : d₁ * iterCoeffA z_RT z_RI ceZII
        (bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1) z_IT =
        d₁ * z_RT - z_RI ⬝ᵥ (B₁ *ᵥ z_IT) := by
      rw [iterCoeffA_def, hA₁_inv]
      dsimp only [A₁_inv]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hd₁_ne, one_mul]
    rw [hcoeff]
    apply Complex.ext
    · simp only [d₁, z_RT, z_RI, z_IT, B₁, b₀, c₀, Z_II, num₁, vecMul, dotProduct, Matrix.mulVec,
        Matrix.of_apply, sum_fin_two_one, ↓reduceIte,
        show ((0 : Fin (2 * 1)) = 1) ↔ False by decide,
        show ((1 : Fin (2 * 1)) = 0) ↔ False by decide,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
        Complex.ofReal_re, Complex.I_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.neg_im, Complex.one_im, Complex.ofReal_im, Complex.I_im, sq, δ, eps]
      norm_num
    · simp only [d₁, z_RT, z_RI, z_IT, B₁, b₀, c₀, Z_II, num₁, vecMul, dotProduct, Matrix.mulVec,
        Matrix.of_apply, sum_fin_two_one, ↓reduceIte,
        show ((0 : Fin (2 * 1)) = 1) ↔ False by decide,
        show ((1 : Fin (2 * 1)) = 0) ↔ False by decide,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
        Complex.ofReal_re, Complex.I_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.neg_im, Complex.one_im, Complex.ofReal_im, Complex.I_im, sq, δ, eps]
      norm_num
  have ha1_val :
      iterCoeffA z_RT z_RI ceZII (bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1) z_IT =
        (3 / 4 - 1 / 10000 + Complex.I * (1 / 50))⁻¹ * num₁ := by
    calc
      iterCoeffA z_RT z_RI ceZII (bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1) z_IT
        = d₁⁻¹ * (d₁ * iterCoeffA z_RT z_RI ceZII
            (bdRisIterSeq 2 1 z_RT z_RI ceZII Z_I0 z_IT δ 1) z_IT) :=
          (inv_mul_cancel_left₀ hd₁_ne _).symm
      _ = (3 / 4 - 1 / 10000 + Complex.I * (1 / 50))⁻¹ * num₁ := by
          rw [hmul_num, hd₁_val]
  rw [bdRisIterSeq_zero, show Z_I0 = 0 from rfl, ha0, norm_one, one_pow, ha1_val, norm_mul,
    norm_inv, mul_pow, inv_pow, ← div_eq_inv_mul, div_lt_one]
  · rw [Complex.sq_norm, Complex.sq_norm]
    have hre1 : num₁.re = 1499703000001 / 2000000000000 := by dsimp only [num₁]; norm_num
    have him1 : num₁.im = 1000001 / 50000000 := by dsimp only [num₁]; norm_num
    have hre2 : ((3 / 4 - 1 / 10000 + Complex.I * (1 / 50) : ℂ)).re = 3 / 4 - 1 / 10000 := by
      norm_num
    have him2 : ((3 / 4 - 1 / 10000 + Complex.I * (1 / 50) : ℂ)).im = 1 / 50 := by norm_num
    rw [Complex.normSq_apply, hre1, him1, Complex.normSq_apply, hre2, him2]
    norm_num
  · have hne : ((3 / 4 - 1 / 10000 : ℂ) + Complex.I * (1 / 50)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      norm_num at hre
    exact pow_pos (norm_pos_iff.mpr hne) 2

/-- Literal Algorithm S1–S6 corollary (`bdRisAlgoZ` with `Ω^0 = 0`) of
`iterCoeffA_sq_not_monotone_concrete`, showing `‖a^2‖ ^ 2 < ‖a^1‖ ^ 2`. -/
theorem iterCoeffA_sq_algo_not_monotone_concrete :
    let δ : ℝ := 1 / 100
    let eps : ℝ := 1 / 10000
    let Z_II : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.of fun i j ↦ if i = j then (1 : ℂ) else (1 / 2 : ℂ)
    let b₀ : Fin (2 * 1) → ℂ := fun i ↦ if i = 0 then -Complex.I * (eps : ℂ) else 1
    let c₀ : Fin (2 * 1) → ℂ := fun i ↦ if i = 0 then 1 else -Complex.I * (eps : ℂ)
    let z_RI : Fin (2 * 1) → ℂ := b₀ ᵥ* Z_II
    let z_IT : Fin (2 * 1) → ℂ := Z_II *ᵥ c₀
    let z_RT : ℂ := 1 + z_RI ⬝ᵥ c₀
    let Z_I0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := 0
    IsStrictlyPassive Z_II ∧
      Z_II 0 1 ≠ 0 ∧
      IsGroupBDRISImpedance Z_I0 ∧
      (1 : ℝ) * δ * ‖(Z_II + Z_I0)⁻¹‖ < 1 ∧
      ‖iterCoeffA z_RT z_RI Z_II (bdRisAlgoZ 2 1 z_RT z_RI Z_II Z_I0 z_IT δ 2) z_IT‖ ^ 2 <
        ‖iterCoeffA z_RT z_RI Z_II (bdRisAlgoZ 2 1 z_RT z_RI Z_II Z_I0 z_IT δ 1) z_IT‖ ^ 2 := by
  simpa only [bdRisAlgoZ_succ_eq_bdRisIterSeq] using iterCoeffA_sq_not_monotone_concrete

end Counterexamples

end Papers.arxiv_2310_02708
