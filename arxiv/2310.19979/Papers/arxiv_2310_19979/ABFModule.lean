module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979v2,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19979.ABFPresentation

/-!
# Reduced Alexander-Burau-Fox Module of Wheel Graph Diagrams

Formalizes Theorem 3.3, Lemma 3.15, and the unimodular `SL₂(ℤ[T;T⁻¹])` reduction of `A_n`
(Section 3.3) of Christiana, Guo, and Przytycki (`arXiv:2310.19979v2`):
- Unimodular reduction of `abfMatrix t tInv n` for odd `n = 2k + 1` and even `n = 2k` (`k : ℕ`)
  via `chebS_pair_sl2_reduce`, `chebS_consecutive_sum_pair_sl2_reduce`, and Proposition 3.16,
- Main structure theorem `M_n^{Red}(D(W_n)) ≃ ℤ[t^{±1}]/(S_{k-1}+S_k) ⊕ ℤ[t^{±1}]/(S_{k-1}+S_k)`
  (`n = 2k + 1`) and `ℤ[t^{±1}]/(S_{k-1}) ⊕ ℤ[t^{±1}]/((3-t-t^{-1})S_{k-1})` (`n = 2k`) for all
  `n : ℕ` and arbitrary base generator,
- Counterexample on `D_2 = wheelDiagram 2` to the literal 4-arc sum-zero quotient of
  Definition 3.2.
-/

public section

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
    simpa only [abfS_def] using chebS_pair_sl2_reduce (abfZ t tInv) k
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
  have hfac := neg_abfG_smul_abfReducedMatrix t tInv ht (n := 2 * k + 1)
  rw [hcast] at hfac
  rw [← hfac, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc U]
  change (-abfG t tInv (2 * (k : ℤ) + 1)) • (U * M) = _
  dsimp only [U]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hm00, hm01, hm11]
  linear_combination abfG t tInv (2 * (k : ℤ) + 1) * ht

/-- Unimodular reduction of `abfMatrix t tInv (2 * k)` (`k : ℕ`) to diagonal form
`diag(-g_{2k}, -(3 - t - t⁻¹) * g_{2k})` (Section 3.3 and Proposition 3.16 (2)). -/
theorem exists_gl2_abfMatrix_even (ht : t * tInv = 1) (k : ℕ) :
    ∃ U V : Matrix (Fin 2) (Fin 2) R,
      IsUnit U.det ∧ IsUnit V.det ∧
        U * abfMatrix t tInv (2 * k) * V =
          !![-abfG t tInv (2 * (k : ℤ)), 0;
             0, -(3 - t - tInv) * abfG t tInv (2 * (k : ℤ))] := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, 1, by simp, by simp, ?_⟩
    have hg0 : abfG t tInv 0 = 0 := by
      simpa [abfS_def, chebS_neg_one] using abfG_two_mul t tInv 0
    rw [Nat.mul_zero, abfMatrix_def, abfPa_zero, abfPc_zero, abfQa_zero, abfQc_zero,
      Nat.cast_zero, mul_zero, hg0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · let W1 : Matrix (Fin 2) (Fin 2) R := !![1, 0; 1, 1]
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
        · simp only [Fin.mk_one, Fin.isValue, abfReducedMatrix_def, W1, W2, Matrix.vecMul,
            dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, hg_m1, mul_zero, add_zero, zero_mul,
            Matrix.mul_apply]
          linear_combination (abfS t tInv ((k : ℤ) - 2) + abfS t tInv ((k : ℤ) - 1)) * ht
      have h0'' : (abfReducedMatrix t tInv (2 * (k : ℤ)) 0 ᵥ* (W1 * W2)) ᵥ* C =
          ![abfZ t tInv + 1, 1] := by
        rw [h0']
        simpa only [abfS_def] using chebS_consecutive_sum_pair_sl2_reduce (abfZ t tInv) hk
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
    have hfac := neg_abfG_smul_abfReducedMatrix t tInv ht (n := 2 * k)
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

/-- Structure of `M_0^{Red}(D(W_0))` (`3` crossingless circle components), yielding
`ℤ[T;T⁻¹] × ℤ[T;T⁻¹]` for any choice of base generator. -/
theorem reducedABFModule_wheelDiagram_zero (base : ABFGen (wheelDiagram 0)) :
    Nonempty
      (ReducedABFModule (wheelDiagram 0) base ≃ₗ[ℤ[T;T⁻¹]]
        (ℤ[T;T⁻¹] ⧸
            Ideal.span ({abfS (T 1) (T (-1)) (-1)} : Set ℤ[T;T⁻¹])) ×
          (ℤ[T;T⁻¹] ⧸
            Ideal.span ({(3 - T 1 - T (-1)) * abfS (T 1) (T (-1)) (-1)} : Set ℤ[T;T⁻¹]))) := by
  have hc : (wheelDiagram 0).crossinglessComponentCount = 3 :=
    crossinglessComponentCount_wheelDiagram_zero
  let c0 : Fin (wheelDiagram 0).crossinglessComponentCount := ⟨0, by omega⟩
  let c1 : Fin (wheelDiagram 0).crossinglessComponentCount := ⟨1, by omega⟩
  let c2 : Fin (wheelDiagram 0).crossinglessComponentCount := ⟨2, by omega⟩
  let v : ABFGen (wheelDiagram 0) → ℤ[T;T⁻¹] × ℤ[T;T⁻¹]
    | .inl h => Fin.elim0 (by rw [length_wheelBraidWord] at h; exact h)
    | .inr c => if c.1 = 1 then (1, 0) else if c.1 = 2 then (0, 1) else (0, 0)
  let f0 : (wheelDiagram 0).AlexanderModule →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] × ℤ[T;T⁻¹] :=
    (wheelDiagram 0).alexanderLift v
      (fun h ↦ Fin.elim0 (by rw [length_wheelBraidWord] at h; exact h))
      (fun i _ ↦ Fin.elim0 (by rw [length_wheelBraidWord] at i; exact i))
  let S0 : Submodule ℤ[T;T⁻¹] (wheelDiagram 0).AlexanderModule :=
    Submodule.span ℤ[T;T⁻¹] {(wheelDiagram 0).alexanderGenerator (.inr c0)}
  let fwd : ReducedABFModule (wheelDiagram 0) (.inr c0) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] × ℤ[T;T⁻¹] :=
    S0.liftQ f0 ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      rw [LinearMap.mem_ker]
      dsimp only [f0]
      rw [OrientedPDCode.alexanderLift_alexanderGenerator]
      simp [v, c0]))
  let qmk : (wheelDiagram 0).AlexanderModule →ₗ[ℤ[T;T⁻¹]]
      ReducedABFModule (wheelDiagram 0) (.inr c0) := S0.mkQ
  let bwd : ℤ[T;T⁻¹] × ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]] ReducedABFModule (wheelDiagram 0) (.inr c0) :=
    { toFun := fun p ↦
        p.1 • qmk ((wheelDiagram 0).alexanderGenerator (.inr c1)) +
          p.2 • qmk ((wheelDiagram 0).alexanderGenerator (.inr c2))
      map_add' := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun r x ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, mul_smul,
          RingHom.id_apply] }
  have hleft : Function.LeftInverse bwd fwd := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      have hlin : (bwd.comp fwd).comp qmk = qmk := by
        ext g
        rcases g with h | ⟨idx, hidx⟩
        · exact Fin.elim0 (by rw [length_wheelBraidWord] at h; exact h)
        · have h3 : idx < 3 := hc ▸ hidx
          interval_cases idx
          · have hc0' : (⟨0, hidx⟩ : Fin (wheelDiagram 0).crossinglessComponentCount) = c0 := rfl
            have hq0 : qmk ((wheelDiagram 0).alexanderGenerator (.inr c0)) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span rfl)
            rw [hc0']
            change bwd (fwd (qmk ((wheelDiagram 0).alexanderGenerator (.inr c0)))) =
              qmk ((wheelDiagram 0).alexanderGenerator (.inr c0))
            rw [hq0, map_zero, map_zero]
          · have hc1' : (⟨1, hidx⟩ : Fin (wheelDiagram 0).crossinglessComponentCount) = c1 := rfl
            rw [hc1']
            change bwd (f0 ((wheelDiagram 0).alexanderGenerator (.inr c1))) =
              qmk ((wheelDiagram 0).alexanderGenerator (.inr c1))
            dsimp only [f0]
            rw [OrientedPDCode.alexanderLift_alexanderGenerator]
            simp only [v, ↓reduceIte, c1, bwd, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
              zero_smul, add_zero]
          · have hc2' : (⟨2, hidx⟩ : Fin (wheelDiagram 0).crossinglessComponentCount) = c2 := rfl
            rw [hc2']
            change bwd (f0 ((wheelDiagram 0).alexanderGenerator (.inr c2))) =
              qmk ((wheelDiagram 0).alexanderGenerator (.inr c2))
            dsimp only [f0]
            rw [OrientedPDCode.alexanderLift_alexanderGenerator]
            have hv2 : v (.inr c2) = (0, 1) := by simp [v, c2]
            rw [hv2]
            change (0 : ℤ[T;T⁻¹]) • qmk ((wheelDiagram 0).alexanderGenerator (.inr c1)) +
              (1 : ℤ[T;T⁻¹]) • qmk ((wheelDiagram 0).alexanderGenerator (.inr c2)) =
              qmk ((wheelDiagram 0).alexanderGenerator (.inr c2))
            simp only [zero_smul, one_smul, zero_add]
      exact LinearMap.congr_fun hlin y
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨a, b⟩
    change fwd (a • qmk ((wheelDiagram 0).alexanderGenerator (.inr c1)) +
      b • qmk ((wheelDiagram 0).alexanderGenerator (.inr c2))) = (a, b)
    rw [map_add, map_smul, map_smul]
    have hf1 : fwd (qmk ((wheelDiagram 0).alexanderGenerator (.inr c1))) = (1, 0) := by
      change f0 ((wheelDiagram 0).alexanderGenerator (.inr c1)) = (1, 0)
      dsimp only [f0]
      rw [OrientedPDCode.alexanderLift_alexanderGenerator]
      simp [v, c1]
    have hf2 : fwd (qmk ((wheelDiagram 0).alexanderGenerator (.inr c2))) = (0, 1) := by
      change f0 ((wheelDiagram 0).alexanderGenerator (.inr c2)) = (0, 1)
      dsimp only [f0]
      rw [OrientedPDCode.alexanderLift_alexanderGenerator]
      simp [v, c2]
    rw [hf1, hf2]
    ext <;> simp
  let e0 : ReducedABFModule (wheelDiagram 0) (.inr c0) ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] × ℤ[T;T⁻¹] :=
    LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)
  have hsneg : abfS (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) (-1) = 0 := by simp [abfS_def]
  have hid1 : Ideal.span ({abfS (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) (-1)} : Set ℤ[T;T⁻¹]) = ⊥ := by
    rw [hsneg, Ideal.span_singleton_zero]
  have hid2 :
      Ideal.span ({(3 - T 1 - T (-1)) * abfS (T 1) (T (-1)) (-1)} : Set ℤ[T;T⁻¹]) = ⊥ := by
    rw [hsneg, mul_zero, Ideal.span_singleton_zero]
  let e1 : (ℤ[T;T⁻¹] ⧸ (⊥ : Ideal ℤ[T;T⁻¹])) ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
    Submodule.quotEquivOfEqBot ⊥ rfl
  let eProd : (ℤ[T;T⁻¹] × ℤ[T;T⁻¹]) ≃ₗ[ℤ[T;T⁻¹]]
      (ℤ[T;T⁻¹] ⧸ Ideal.span ({abfS (T 1) (T (-1)) (-1)} : Set ℤ[T;T⁻¹])) ×
        (ℤ[T;T⁻¹] ⧸
          Ideal.span ({(3 - T 1 - T (-1)) * abfS (T 1) (T (-1)) (-1)} : Set ℤ[T;T⁻¹])) :=
    (e1.symm.prodCongr e1.symm).trans
      ((Submodule.quotEquivOfEq _ _ hid1.symm).prodCongr (Submodule.quotEquivOfEq _ _ hid2.symm))
  exact ⟨(reducedABFModuleEquivOfBase _ base (.inr c0)).trans (e0.trans eProd)⟩

/-- Structure of `M_{2k+1}^{Red}(D(W_{2k+1}))` for odd `n = 2k + 1` (Theorem 3.3, odd case),
independent of the chosen base generator. -/
theorem reducedABFModule_wheelDiagram_odd (k : ℕ) (base : ABFGen (wheelDiagram (2 * k + 1))) :
    Nonempty
      (ReducedABFModule (wheelDiagram (2 * k + 1)) base ≃ₗ[ℤ[T;T⁻¹]]
        (ℤ[T;T⁻¹] ⧸
            Ideal.span ({abfS (T 1) (T (-1)) ((k : ℤ) - 1) + abfS (T 1) (T (-1)) k} :
              Set ℤ[T;T⁻¹])) ×
          (ℤ[T;T⁻¹] ⧸
            Ideal.span ({abfS (T 1) (T (-1)) ((k : ℤ) - 1) + abfS (T 1) (T (-1)) k} :
              Set ℤ[T;T⁻¹]))) := by
  have htt : (T (1 : ℤ) : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl2_abfMatrix_odd (T 1) (T (-1)) htt k
  let e0 := reducedABFModuleEquivOfBase _ base (wheelBaseGen (by omega))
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
  exact ⟨e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (hideal ▸ e5)))))⟩

/-- Structure of `M_{2k}^{Red}(D(W_{2k}))` for even `n = 2k` (`k : ℕ`, Theorem 3.3, even case),
independent of the chosen base generator. -/
theorem reducedABFModule_wheelDiagram_even (k : ℕ) (base : ABFGen (wheelDiagram (2 * k))) :
    Nonempty
      (ReducedABFModule (wheelDiagram (2 * k)) base ≃ₗ[ℤ[T;T⁻¹]]
        (ℤ[T;T⁻¹] ⧸
            Ideal.span ({abfS (T 1) (T (-1)) ((k : ℤ) - 1)} : Set ℤ[T;T⁻¹])) ×
          (ℤ[T;T⁻¹] ⧸
            Ideal.span ({(3 - T 1 - T (-1)) * abfS (T 1) (T (-1)) ((k : ℤ) - 1)} :
              Set ℤ[T;T⁻¹]))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using reducedABFModule_wheelDiagram_zero base
  · have htt : (T (1 : ℤ) : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
    obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl2_abfMatrix_even (T 1) (T (-1)) htt k
    let e0 := reducedABFModuleEquivOfBase _ base (wheelBaseGen (by omega))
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
    exact ⟨e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (hi1 ▸ hi2 ▸ e5)))))⟩

/-- Main structure theorem for the reduced Alexander-Burau-Fox module `M_n^{Red}(D(W_n))` of
wheel graph diagrams for all `n : ℕ` and arbitrary base generator (Theorem 3.3). -/
theorem reducedABFModule_wheelDiagram (n : ℕ) (base : ABFGen (wheelDiagram n)) :
    if n % 2 = 1 then
      Nonempty
        (ReducedABFModule (wheelDiagram n) base ≃ₗ[ℤ[T;T⁻¹]]
          (ℤ[T;T⁻¹] ⧸
              Ideal.span ({(abfS (T 1) (T (-1)) (((n / 2 : ℕ) : ℤ) - 1) +
                abfS (T 1) (T (-1)) (n / 2 : ℕ))} : Set ℤ[T;T⁻¹])) ×
            (ℤ[T;T⁻¹] ⧸
              Ideal.span ({(abfS (T 1) (T (-1)) (((n / 2 : ℕ) : ℤ) - 1) +
                abfS (T 1) (T (-1)) (n / 2 : ℕ))} : Set ℤ[T;T⁻¹])))
    else
      Nonempty
        (ReducedABFModule (wheelDiagram n) base ≃ₗ[ℤ[T;T⁻¹]]
          (ℤ[T;T⁻¹] ⧸
              Ideal.span ({(abfS (T 1) (T (-1)) (((n / 2 : ℕ) : ℤ) - 1))} : Set ℤ[T;T⁻¹])) ×
            (ℤ[T;T⁻¹] ⧸
              Ideal.span ({((3 - T 1 - T (-1)) *
                abfS (T 1) (T (-1)) (((n / 2 : ℕ) : ℤ) - 1))} : Set ℤ[T;T⁻¹]))) := by
  split_ifs with hodd
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    exact reducedABFModule_wheelDiagram_odd k base
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
    exact reducedABFModule_wheelDiagram_even k base

/-- The augmentation of the sum of the `4` distinct arc generators of `wheelDiagram 2` is `4`. -/
theorem alexanderAugmentation_sum_arcs_wheelDiagram_two :
    (wheelDiagram 2).alexanderAugmentation
      (∑ a : PDArc (wheelDiagram 2).toPDCode, alexanderArcGenerator (wheelDiagram 2) a) = 4 := by
  rw [map_sum]
  have h1 : ∀ a : PDArc (wheelDiagram 2).toPDCode,
      (wheelDiagram 2).alexanderAugmentation (alexanderArcGenerator (wheelDiagram 2) a) = 1 := by
    intro a
    induction a using Quotient.inductionOn with
    | _ g =>
      change (wheelDiagram 2).alexanderAugmentation
        (alexanderArcGenerator (wheelDiagram 2) (pdArcMk _ g)) = 1
      rw [alexanderArcGenerator_pdArcMk, (wheelDiagram 2).alexanderAugmentation_alexanderGenerator]
  simp only [h1, Finset.sum_const, Finset.card_univ, card_pdArc_wheelDiagram_two, nsmul_eq_mul,
    mul_one, Nat.cast_ofNat]

/-- Counterexample to the literal sum-of-all-arcs formulation in Definition 3.2 on
`D_2 = wheelDiagram 2` (`4` distinct arcs): `sumZeroReducedABFModule (wheelDiagram 2)` surjects
onto `ZMod 4` (at `T = -1`), whereas `ReducedABFModule (wheelDiagram 2) (wheelBaseGen _)` is
annihilated by `3 - T - T⁻¹` (`= 5` at `T = -1`, which equals `1 ≠ 0` in `ZMod 4`). -/
theorem sumZeroReducedABFModule_wheelDiagram_two_not_equiv_reduced :
    ¬ Nonempty
      (sumZeroReducedABFModule (wheelDiagram 2) ≃ₗ[ℤ[T;T⁻¹]]
        ReducedABFModule (wheelDiagram 2) (wheelBaseGen (by omega))) := by
  rintro ⟨e⟩
  let S_all : Submodule ℤ[T;T⁻¹] (wheelDiagram 2).AlexanderModule :=
    Submodule.span ℤ[T;T⁻¹]
      ({∑ a : PDArc (wheelDiagram 2).toPDCode, alexanderArcGenerator (wheelDiagram 2) a} :
        Set (wheelDiagram 2).AlexanderModule)
  let instMod4 : Module ℤ[T;T⁻¹] (ZMod 4) := Module.compHom (ZMod 4) evalNegOne
  let mk4 : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  let aug4 : (wheelDiagram 2).AlexanderModule →ₗ[ℤ[T;T⁻¹]] ZMod 4 :=
    { toFun := fun x ↦ mk4 (evalNegOne ((wheelDiagram 2).alexanderAugmentation x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun p x ↦ by
        change mk4 (evalNegOne ((wheelDiagram 2).alexanderAugmentation (p • x))) =
          evalNegOne p • mk4 (evalNegOne ((wheelDiagram 2).alexanderAugmentation x))
        rw [map_smul, smul_eq_mul, map_mul, map_mul, zsmul_eq_mul]
        simp [mk4] }
  let qAug4 : sumZeroReducedABFModule (wheelDiagram 2) →ₗ[ℤ[T;T⁻¹]] ZMod 4 :=
    S_all.liftQ aug4 ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      rw [LinearMap.mem_ker]
      change mk4 (evalNegOne ((wheelDiagram 2).alexanderAugmentation
        (∑ a : PDArc (wheelDiagram 2).toPDCode, alexanderArcGenerator (wheelDiagram 2) a))) = 0
      rw [alexanderAugmentation_sum_arcs_wheelDiagram_two, map_ofNat]
      decide))
  have hsurj : Function.Surjective qAug4 := by
    intro c
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    let g0 : ABFGen (wheelDiagram 2) := wheelBaseGen (by omega)
    refine ⟨S_all.mkQ ((m : ℤ[T;T⁻¹]) • (wheelDiagram 2).alexanderGenerator g0), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, map_smul]
    change evalNegOne (m : ℤ[T;T⁻¹]) •
      mk4 (evalNegOne ((wheelDiagram 2).alexanderAugmentation
        ((wheelDiagram 2).alexanderGenerator g0))) = _
    rw [alexanderAugmentation_alexanderGenerator]
    simp [evalNegOne_def, mk4]
  obtain ⟨eCyc⟩ := reducedABFModule_wheelDiagram_even 1 (wheelBaseGen (by omega))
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
  let ψ : R2 →ₗ[ℤ[T;T⁻¹]] ZMod 4 :=
    qAug4.comp (eCyc.symm.trans e.symm).toLinearMap
  have hψ_surj : Function.Surjective ψ :=
    hsurj.comp (eCyc.symm.trans e.symm).surjective
  obtain ⟨x, hx⟩ := hψ_surj (1 : ZMod 4)
  have h0 : ψ (((3 - T (1 : ℤ) - T (-1)) : ℤ[T;T⁻¹]) • x) = 0 := by
    rw [hann x, map_zero]
  rw [map_smul, hx] at h0
  change evalNegOne (3 - T 1 - T (-1)) • (1 : ZMod 4) = 0 at h0
  have hev : evalNegOne (3 - T 1 - T (-1)) = 5 := by
    rw [map_sub, map_sub, map_ofNat, evalNegOne_T_one, evalNegOne_T_neg_one]
    ring
  rw [hev] at h0
  revert h0
  decide

end MainABFTheorems

end Papers.arxiv_2310_19979
