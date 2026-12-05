module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19979.ABFPresentation

/-!
# Reduced Alexander-Burau-Fox Module of Wheel Graph Diagrams

Formalizes Theorem 3.3, Lemma 3.15, and the
unimodular `SL₂(ℤ[T;T⁻¹])` reduction of `A_n` (Section 3.3) of Christiana, Guo, and Przytycki
(`arXiv:2310.19979`):
- Unimodular reduction of `abfMatrix t tInv n` for odd `n = 2k + 1` and even `n = 2k` (`1 ≤ k`)
  via `chebS_pair_sl2_reduce`, `chebS_consecutive_sum_pair_sl2_reduce`, and Proposition 3.16,
- Main structure theorem `M_n^{Red}(D(W_n)) ≃ ℤ[t^{±1}]/(S_{k-1}+S_k) ⊕ ℤ[t^{±1}]/(S_{k-1}+S_k)`
  (`n = 2k + 1`) and `ℤ[t^{±1}]/(S_{k-1}) ⊕ ℤ[t^{±1}]/((3-t-t^{-1})S_{k-1})` (`n = 2k`),
- Counterexample on `D_2 = wheelDiagram 2` to the sum-all-generators quotient of Definition 3.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.PDCode TauCeti.OrientedPDCode LaurentPolynomial Matrix

section ABFDiagonalization

variable {R : Type*} [CommRing R] (t tInv : R)

/-- Unimodular reduction of `abfMatrix t tInv (2 * k + 1)` to diagonal form
`diag(-g_{2k+1}, -g_{2k+1})` (Section 3.3 and Proposition 3.16 (1)). -/
theorem exists_gl2_abfMatrix_odd (ht : t * tInv = 1) (k : ℕ) :
    ∃ U V : Matrix (Fin 2) (Fin 2) R,
      IsUnit U.det ∧ IsUnit V.det ∧
        U * abfMatrix t tInv (2 * k + 1) * V =
          !![-abfG t tInv (2 * (k : ℤ) + 1), 0; 0, -abfG t tInv (2 * (k : ℤ) + 1)] := by
  let W1 : Matrix (Fin 2) (Fin 2) R := !![1, 0; 1, 1]
  let W2 : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -t]
  let C : Matrix (Fin 2) (Fin 2) R :=
    ((chebStepSL2 (abfZ t tInv) ^ k : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R)
  let V : Matrix (Fin 2) (Fin 2) R := W1 * W2 * C
  have hdetW1 : W1.det = 1 := by simp [W1, Matrix.det_fin_two]
  have hdetW2 : W2.det = -t := by simp [W2, Matrix.det_fin_two]
  have hdetC : C.det = 1 := Matrix.SpecialLinearGroup.det_coe _
  have hdetV : V.det = -t := by
    simp [V, Matrix.det_mul, hdetW1, hdetW2, hdetC]
  have hV : IsUnit V.det := by
    rw [hdetV]
    exact IsUnit.of_mul_eq_one (-tInv) (by linear_combination ht)
  let M : Matrix (Fin 2) (Fin 2) R := abfReducedMatrix t tInv (2 * (k : ℤ) + 1) * V
  have hrow0 : M 0 = ![1, 0] := by
    have h0' : abfReducedMatrix t tInv (2 * (k : ℤ) + 1) 0 ᵥ* (W1 * W2) =
        ![abfS t tInv k, abfS t tInv ((k : ℤ) - 1)] := by
      have hg2 : abfG t tInv (2 * (k : ℤ) + 1 + 1) = abfS t tInv k := by
        have h := abfG_two_mul t tInv ((k : ℤ) + 1)
        rw [show 2 * (k : ℤ) + 1 + 1 = 2 * ((k : ℤ) + 1) by ring, h]
        congr 1; ring
      have hg0 : abfG t tInv (2 * (k : ℤ) + 1 - 1) = abfS t tInv ((k : ℤ) - 1) := by
        have h := abfG_two_mul t tInv (k : ℤ)
        rw [show 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) by ring, h]
      ext j
      fin_cases j
      · simp [abfReducedMatrix_def, W1, W2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hg2]
      · simp only [Fin.mk_one, Fin.isValue, abfReducedMatrix_def, W1, W2, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hg0, mul_zero, add_zero, zero_mul, Matrix.mul_apply]
        linear_combination abfS t tInv ((k : ℤ) - 1) * ht
    have hmul0 : M 0 = (abfReducedMatrix t tInv (2 * (k : ℤ) + 1) 0 ᵥ* (W1 * W2)) ᵥ* C := by
      ext j
      simp [M, V, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    rw [hmul0, h0']
    exact chebS_pair_sl2_reduce (abfZ t tInv) k
  have hm00 : M 0 0 = 1 := congrFun hrow0 0
  have hm01 : M 0 1 = 0 := congrFun hrow0 1
  have hm11 : M 1 1 = -t := by
    have hdetM : M.det = -t := by
      rw [Matrix.det_mul, det_abfReducedMatrix_odd t tInv ht (k : ℤ), hdetV, one_mul]
    rw [Matrix.det_fin_two, hm00, hm01] at hdetM
    linear_combination hdetM
  let U : Matrix (Fin 2) (Fin 2) R := !![1, 0; tInv * M 1 0, -tInv]
  have hdetU : U.det = -tInv := by simp [U, Matrix.det_fin_two]
  have hU : IsUnit U.det := by
    rw [hdetU]
    exact IsUnit.of_mul_eq_one (-t) (by linear_combination ht)
  refine ⟨U, V, hU, hV, ?_⟩
  have hcast : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; ring
  have hfac := neg_abfG_smul_abfReducedMatrix t tInv ht (n := 2 * k + 1) (by omega)
  rw [hcast] at hfac
  rw [← hfac, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc U]
  change (-abfG t tInv (2 * (k : ℤ) + 1)) • (U * M) = _
  dsimp only [U]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hm00, hm01, hm11]
  linear_combination abfG t tInv (2 * (k : ℤ) + 1) * ht

/-- Unimodular reduction of `abfMatrix t tInv (2 * k)` (`1 ≤ k`) to diagonal form
`diag(-g_{2k}, -(3 - t - t⁻¹) * g_{2k})` (Section 3.3 and Proposition 3.16 (2)). -/
theorem exists_gl2_abfMatrix_even (ht : t * tInv = 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ U V : Matrix (Fin 2) (Fin 2) R,
      IsUnit U.det ∧ IsUnit V.det ∧
        U * abfMatrix t tInv (2 * k) * V =
          !![-abfG t tInv (2 * (k : ℤ)), 0;
             0, -(3 - t - tInv) * abfG t tInv (2 * (k : ℤ))] := by
  let W1 : Matrix (Fin 2) (Fin 2) R := !![1, 0; 1, 1]
  let W2 : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -t]
  let C : Matrix (Fin 2) (Fin 2) R :=
    ((chebStepSL2 (abfZ t tInv) ^ (k - 1) : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R)
  let W3 : Matrix (Fin 2) (Fin 2) R := !![0, -1; 1, abfZ t tInv + 1]
  let V : Matrix (Fin 2) (Fin 2) R := W1 * W2 * C * W3
  have hdetW1 : W1.det = 1 := by simp [W1, Matrix.det_fin_two]
  have hdetW2 : W2.det = -t := by simp [W2, Matrix.det_fin_two]
  have hdetC : C.det = 1 := Matrix.SpecialLinearGroup.det_coe _
  have hdetW3 : W3.det = 1 := by simp [W3, Matrix.det_fin_two]
  have hdetV : V.det = -t := by
    simp [V, Matrix.det_mul, hdetW1, hdetW2, hdetC, hdetW3]
  have hV : IsUnit V.det := by
    rw [hdetV]
    exact IsUnit.of_mul_eq_one (-tInv) (by linear_combination ht)
  let M : Matrix (Fin 2) (Fin 2) R := abfReducedMatrix t tInv (2 * (k : ℤ)) * V
  have hrow0 : M 0 = ![1, 0] := by
    have h0' : abfReducedMatrix t tInv (2 * (k : ℤ)) 0 ᵥ* (W1 * W2) =
        ![abfS t tInv k + abfS t tInv ((k : ℤ) - 1),
          abfS t tInv ((k : ℤ) - 1) + abfS t tInv ((k : ℤ) - 2)] := by
      have hg_p1 : abfG t tInv (2 * (k : ℤ) + 1) = abfS t tInv ((k : ℤ) - 1) + abfS t tInv k :=
        abfG_two_mul_add_one t tInv (k : ℤ)
      have hg_m1 : abfG t tInv (2 * (k : ℤ) - 1) =
          abfS t tInv ((k : ℤ) - 2) + abfS t tInv ((k : ℤ) - 1) := by
        have h := abfG_two_mul_add_one t tInv ((k : ℤ) - 1)
        rw [show 2 * (k : ℤ) - 1 = 2 * ((k : ℤ) - 1) + 1 by ring, h]
        congr 1; congr 1; ring
      ext j
      fin_cases j
      · simp [abfReducedMatrix_def, W1, W2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hg_p1]
        ring
      · simp only [Fin.mk_one, Fin.isValue, abfReducedMatrix_def, W1, W2, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hg_m1, mul_zero, add_zero, zero_mul, Matrix.mul_apply]
        linear_combination (abfS t tInv ((k : ℤ) - 2) + abfS t tInv ((k : ℤ) - 1)) * ht
    have h0'' : (abfReducedMatrix t tInv (2 * (k : ℤ)) 0 ᵥ* (W1 * W2)) ᵥ* C =
        ![abfZ t tInv + 1, 1] := by
      rw [h0']
      exact chebS_consecutive_sum_pair_sl2_reduce (abfZ t tInv) hk
    have hmul0 : M 0 =
        ((abfReducedMatrix t tInv (2 * (k : ℤ)) 0 ᵥ* (W1 * W2)) ᵥ* C) ᵥ* W3 := by
      ext j
      simp [M, V, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    rw [hmul0, h0'']
    ext j
    fin_cases j <;> simp [W3, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hm00 : M 0 0 = 1 := congrFun hrow0 0
  have hm01 : M 0 1 = 0 := congrFun hrow0 1
  have hm11 : M 1 1 = (3 - t - tInv) * (-t) := by
    have hdetM : M.det = (3 - t - tInv) * (-t) := by
      rw [Matrix.det_mul, det_abfReducedMatrix_even t tInv ht (k : ℤ), hdetV]
    rw [Matrix.det_fin_two, hm00, hm01] at hdetM
    linear_combination hdetM
  let U : Matrix (Fin 2) (Fin 2) R := !![1, 0; tInv * M 1 0, -tInv]
  have hdetU : U.det = -tInv := by simp [U, Matrix.det_fin_two]
  have hU : IsUnit U.det := by
    rw [hdetU]
    exact IsUnit.of_mul_eq_one (-t) (by linear_combination ht)
  refine ⟨U, V, hU, hV, ?_⟩
  have hcast : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
  have hfac := neg_abfG_smul_abfReducedMatrix t tInv ht (n := 2 * k) (by omega)
  rw [hcast] at hfac
  rw [← hfac, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc U]
  change (-abfG t tInv (2 * (k : ℤ))) • (U * M) = _
  dsimp only [U]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hm00, hm01, hm11]
  linear_combination (abfG t tInv (2 * (k : ℤ)) * (-3 + t + tInv)) * ht

end ABFDiagonalization

section MainABFTheorems

/-- Structure of `M_{2k+1}^{Red}(D(W_{2k+1}))` for odd `n = 2k + 1` (Theorem 3.3, odd case). -/
theorem reducedABFModule_wheelDiagram_odd (k : ℕ) :
    Nonempty
      (ReducedABFModule (wheelDiagram (2 * k + 1)) (wheelBaseGen (by omega)) ≃ₗ[ℤ[T;T⁻¹]]
        (ℤ[T;T⁻¹] ⧸
            Ideal.span ({abfS (T 1) (T (-1)) ((k : ℤ) - 1) + abfS (T 1) (T (-1)) k} :
              Set ℤ[T;T⁻¹])) ×
          (ℤ[T;T⁻¹] ⧸
            Ideal.span ({abfS (T 1) (T (-1)) ((k : ℤ) - 1) + abfS (T 1) (T (-1)) k} :
              Set ℤ[T;T⁻¹]))) := by
  have htt : (T (1 : ℤ) : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl2_abfMatrix_odd (T 1) (T (-1)) htt k
  let e1 := reducedAbfWheelEquivCokernel (n := 2 * k + 1) (by omega)
  let e2 := Submodule.quotEquivOfEq
    (matRowSpaceR (abfMatrix (T 1) (T (-1)) (2 * k + 1)))
    (matRowSpaceR (U * abfMatrix (T 1) (T (-1)) (2 * k + 1)))
    (matRowSpaceR_mul_left_eq hU).symm
  let e3 := cokernelEquivMulRightR (M := U * abfMatrix (T 1) (T (-1)) (2 * k + 1)) hV
  let e4 := Submodule.quotEquivOfEq
    (matRowSpaceR (U * abfMatrix (T 1) (T (-1)) (2 * k + 1) * V))
    (matRowSpaceR (!![-abfG (T 1) (T (-1)) (2 * (k : ℤ) + 1), 0;
      0, -abfG (T 1) (T (-1)) (2 * (k : ℤ) + 1)] : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]))
    (congrArg matRowSpaceR hUV)
  let d : ℤ[T;T⁻¹] := abfG (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) (2 * (k : ℤ) + 1)
  let e5 := diagonalCokernelEquivR (-d) (-d)
  have hideal : Ideal.span ({-d} : Set ℤ[T;T⁻¹]) =
      Ideal.span ({abfS (T 1) (T (-1)) ((k : ℤ) - 1) + abfS (T 1) (T (-1)) k} : Set ℤ[T;T⁻¹]) := by
    rw [Ideal.span_singleton_neg (α := ℤ[T;T⁻¹])]
    dsimp only [d]
    rw [abfG_two_mul_add_one]
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (hideal ▸ e5))))⟩

/-- Structure of `M_{2k}^{Red}(D(W_{2k}))` for even `n = 2k` with `1 ≤ k`
(Theorem 3.3, even case). -/
theorem reducedABFModule_wheelDiagram_even {k : ℕ} (hk : 1 ≤ k) :
    Nonempty
      (ReducedABFModule (wheelDiagram (2 * k)) (wheelBaseGen (by omega)) ≃ₗ[ℤ[T;T⁻¹]]
        (ℤ[T;T⁻¹] ⧸
            Ideal.span ({abfS (T 1) (T (-1)) ((k : ℤ) - 1)} : Set ℤ[T;T⁻¹])) ×
          (ℤ[T;T⁻¹] ⧸
            Ideal.span ({(3 - T 1 - T (-1)) * abfS (T 1) (T (-1)) ((k : ℤ) - 1)} :
              Set ℤ[T;T⁻¹]))) := by
  have htt : (T (1 : ℤ) : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl2_abfMatrix_even (T 1) (T (-1)) htt hk
  let e1 := reducedAbfWheelEquivCokernel (n := 2 * k) (by omega)
  let e2 := Submodule.quotEquivOfEq
    (matRowSpaceR (abfMatrix (T 1) (T (-1)) (2 * k)))
    (matRowSpaceR (U * abfMatrix (T 1) (T (-1)) (2 * k)))
    (matRowSpaceR_mul_left_eq hU).symm
  let e3 := cokernelEquivMulRightR (M := U * abfMatrix (T 1) (T (-1)) (2 * k)) hV
  let e4 := Submodule.quotEquivOfEq
    (matRowSpaceR (U * abfMatrix (T 1) (T (-1)) (2 * k) * V))
    (matRowSpaceR (!![-abfG (T 1) (T (-1)) (2 * (k : ℤ)), 0;
      0, -(3 - T 1 - T (-1)) * abfG (T 1) (T (-1)) (2 * (k : ℤ))] :
      Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]))
    (congrArg matRowSpaceR hUV)
  let d : ℤ[T;T⁻¹] := abfG (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) (2 * (k : ℤ))
  let e5 := diagonalCokernelEquivR (-d) (-(3 - T 1 - T (-1)) * d)
  have hd : d = abfS (T 1) (T (-1)) ((k : ℤ) - 1) :=
    abfG_two_mul (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) (k : ℤ)
  have hi1 : Ideal.span ({-d} : Set ℤ[T;T⁻¹]) =
      Ideal.span ({abfS (T 1) (T (-1)) ((k : ℤ) - 1)} : Set ℤ[T;T⁻¹]) := by
    rw [Ideal.span_singleton_neg (α := ℤ[T;T⁻¹]), hd]
  have hi2 : Ideal.span ({-(3 - T 1 - T (-1)) * d} : Set ℤ[T;T⁻¹]) =
      Ideal.span ({(3 - T 1 - T (-1)) * abfS (T 1) (T (-1)) ((k : ℤ) - 1)} : Set ℤ[T;T⁻¹]) := by
    have hneg : -(3 - T 1 - T (-1)) * d = -((3 - T 1 - T (-1)) * d) := by ring
    rw [hneg, Ideal.span_singleton_neg (α := ℤ[T;T⁻¹]), hd]
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (hi1 ▸ hi2 ▸ e5))))⟩

/-- Main structure theorem for the reduced Alexander-Burau-Fox module `M_n^{Red}(D(W_n))` of
wheel graph diagrams (`1 ≤ n`, Theorem 3.3). -/
theorem reducedABFModule_wheelDiagram {n : ℕ} (hn : 1 ≤ n) :
    if n % 2 = 1 then
      Nonempty
        (ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) ≃ₗ[ℤ[T;T⁻¹]]
          (ℤ[T;T⁻¹] ⧸
              Ideal.span ({(abfS (T 1) (T (-1)) (((n / 2 : ℕ) : ℤ) - 1) +
                abfS (T 1) (T (-1)) (n / 2 : ℕ))} : Set ℤ[T;T⁻¹])) ×
            (ℤ[T;T⁻¹] ⧸
              Ideal.span ({(abfS (T 1) (T (-1)) (((n / 2 : ℕ) : ℤ) - 1) +
                abfS (T 1) (T (-1)) (n / 2 : ℕ))} : Set ℤ[T;T⁻¹])))
    else
      Nonempty
        (ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) ≃ₗ[ℤ[T;T⁻¹]]
          (ℤ[T;T⁻¹] ⧸
              Ideal.span ({(abfS (T 1) (T (-1)) (((n / 2 : ℕ) : ℤ) - 1))} : Set ℤ[T;T⁻¹])) ×
            (ℤ[T;T⁻¹] ⧸
              Ideal.span ({((3 - T 1 - T (-1)) *
                abfS (T 1) (T (-1)) (((n / 2 : ℕ) : ℤ) - 1))} : Set ℤ[T;T⁻¹]))) := by
  split_ifs with hodd
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    exact reducedABFModule_wheelDiagram_odd k
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
    exact reducedABFModule_wheelDiagram_even (by omega)

/-- Counterexample to the sum-all-generators formulation in Definition 3.2 on
`D_2 = wheelDiagram 2`: `sumZeroReducedABFModule (wheelDiagram 2)` surjects onto `ZMod 16`, whereas
`ReducedABFModule (wheelDiagram 2) (wheelBaseGen _)` is annihilated by `3 - T - T⁻¹` (`= 5` at
`T = -1`), so it admits no `ℤ[T;T⁻¹]`-linear surjection onto `ZMod 16`. -/
theorem sumZeroReducedABFModule_wheelDiagram_two_not_equiv_reduced :
    ¬ Nonempty
      (sumZeroReducedABFModule (wheelDiagram 2) ≃ₗ[ℤ[T;T⁻¹]]
        ReducedABFModule (wheelDiagram 2) (wheelBaseGen (by omega))) := by
  rintro ⟨e⟩
  let S_all : Submodule ℤ[T;T⁻¹] (wheelDiagram 2).AlexanderModule :=
    Submodule.span ℤ[T;T⁻¹]
      ({∑ g : ABFGen (wheelDiagram 2), (wheelDiagram 2).alexanderGenerator g} :
        Set (wheelDiagram 2).AlexanderModule)
  let instMod16 : Module ℤ[T;T⁻¹] (ZMod 16) := Module.compHom (ZMod 16) evalNegOne
  let mk16 : ℤ →+* ZMod 16 := Int.castRingHom (ZMod 16)
  let aug16 : (wheelDiagram 2).AlexanderModule →ₗ[ℤ[T;T⁻¹]] ZMod 16 :=
    { toFun := fun x ↦ mk16 (evalNegOne ((wheelDiagram 2).alexanderAugmentation x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun p x ↦ by
        change mk16 (evalNegOne ((wheelDiagram 2).alexanderAugmentation (p • x))) =
          evalNegOne p • mk16 (evalNegOne ((wheelDiagram 2).alexanderAugmentation x))
        rw [map_smul, smul_eq_mul, map_mul, map_mul, zsmul_eq_mul]
        simp [mk16] }
  let qAug16 : sumZeroReducedABFModule (wheelDiagram 2) →ₗ[ℤ[T;T⁻¹]] ZMod 16 :=
    S_all.liftQ aug16 ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      rw [LinearMap.mem_ker]
      change mk16 (evalNegOne ((wheelDiagram 2).alexanderAugmentation
        (∑ g : ABFGen (wheelDiagram 2), (wheelDiagram 2).alexanderGenerator g))) = 0
      rw [alexanderAugmentation_sum_all_wheelDiagram_two, map_ofNat]
      decide))
  have hsurj : Function.Surjective qAug16 := by
    intro c
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    let g0 : ABFGen (wheelDiagram 2) := wheelBaseGen (by omega)
    refine ⟨S_all.mkQ ((m : ℤ[T;T⁻¹]) • (wheelDiagram 2).alexanderGenerator g0), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, map_smul]
    change evalNegOne (m : ℤ[T;T⁻¹]) •
      mk16 (evalNegOne ((wheelDiagram 2).alexanderAugmentation
        ((wheelDiagram 2).alexanderGenerator g0))) = _
    rw [alexanderAugmentation_alexanderGenerator]
    simp [evalNegOne_def, mk16]
  obtain ⟨eCyc⟩ := reducedABFModule_wheelDiagram_even (k := 1) (by omega)
  let R2 := (ℤ[T;T⁻¹] ⧸
      Ideal.span ({(abfS (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) ((1 : ℤ) - 1))} : Set ℤ[T;T⁻¹])) ×
    (ℤ[T;T⁻¹] ⧸
      Ideal.span ({((3 - T (1 : ℤ) - T (-1)) *
        abfS (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) ((1 : ℤ) - 1))} : Set ℤ[T;T⁻¹]))
  have hs0 : abfS (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) ((1 : ℤ) - 1) = 1 := by
    simp [abfS_def]
  have hann : ∀ x : R2, ((3 - T (1 : ℤ) - T (-1)) : ℤ[T;T⁻¹]) • x = 0 := by
    rintro ⟨a, b⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Prod.ext ?_ ?_
    · change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hs0]
      exact one_dvd _
    · change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hs0, mul_one]
      exact dvd_mul_right _ _
  let ψ : R2 →ₗ[ℤ[T;T⁻¹]] ZMod 16 :=
    qAug16.comp (eCyc.symm.trans e.symm).toLinearMap
  have hψ_surj : Function.Surjective ψ :=
    hsurj.comp (eCyc.symm.trans e.symm).surjective
  obtain ⟨x, hx⟩ := hψ_surj (1 : ZMod 16)
  have h0 : ψ (((3 - T (1 : ℤ) - T (-1)) : ℤ[T;T⁻¹]) • x) = 0 := by
    rw [hann x, map_zero]
  rw [map_smul, hx] at h0
  change evalNegOne (3 - T 1 - T (-1)) • (1 : ZMod 16) = 0 at h0
  have hev : evalNegOne (3 - T 1 - T (-1)) = 5 := by
    rw [map_sub, map_sub, map_ofNat, evalNegOne_T_one, evalNegOne_T_neg_one]
    ring
  rw [hev] at h0
  revert h0
  decide

end MainABFTheorems

end Papers.arxiv_2310_19979
