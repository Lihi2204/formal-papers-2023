module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14807.GroupFHopf
public import Papers.arxiv_2312_14807.ZXSpiders

/-!
# Qubit Hopf Algebras, K/D-Rules, and ZX Circuit Simplifications (`arXiv:2312.14807v1`)

This module formalizes Section 4.2 (`QU-comp.tex`, ll. 1344–1576) of *The Geometry of Quantum
Computing* building on `Papers.arxiv-2312.14807.ZXSpiders`:

1. **Corollary 4.1 (`\label{prop-un}`), B-rules, Propositions 4.2 (`\label{PropHopfAlg}`) and 4.3**:
   red and green $F$-algebra structures on `QubitSpace`, explicit 8-operation isomorphism onto
   `MonoidAlgebra ℂ (Multiplicative (ZMod 2))`, diagrammatic **B-rules** (`b_rule_delta_unit`,
   `b_rule_counit_mul`, `b_rule_comul_mul`, `b_rule_antipode`), unnormalized Hopf algebra
   structures at $\lozenge = \sqrt{2}$ (`qubitRedGreenUnnormalizedHopf`,
   `qubitGreenRedUnnormalizedHopf`), and `IsUnnormalizedFHopfAlgebra` / rescaled `IsFHopfAlgebra`
   (plus counterexample to normalized `IsFBialgebra` at $\lozenge = 1$ and $\lozenge^{-2} S$
   antipode rescaling).
2. **K-rules, D-rules, and circuit simplifications (Figures 7–8)**: general $m$-wire $\pi$-copy
   rules, 2-term and 3-term phase inversion with exact $e^{i\alpha}$ scalar and $\alpha = \pi/2$
   counterexample, **D-rules** (`epsilon.pdf`), and repaired circuit simplifications for Figure 7
   (`\label{fig:ZX-comp1}`) and Figure 8 (`\label{ex2}`).

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), §4.2 (`ll. 1344–1576`):
  Corollary 4.1 (`\label{prop-un}`), **B-rules**, Proposition 4.2 (`\label{PropHopfAlg}`),
  Proposition 4.3, **K-rules**, **D-rules**, Figure 7 (`\label{fig:ZX-comp1}`), and Figure 8
  (`\label{ex2}`). See `README.md#formalization-notes` for normalization and convention notes.
-/

public section

namespace Papers.arxiv_2312_14807

open scoped TensorProduct BigOperators LinearAlgebra.Projectivization

/-! ### Section 4.2: Hopf and Frobenius Algebra Structures (`Cor. 4.1`, `Prop. 4.2`, `Prop. 4.3`) -/

section QubitHopfAndFrobenius

/-- Green `AlgCoalgData ℂ QubitSpace` induced by phase-0 $Z$-spiders. -/
noncomputable def qubitGreenData : AlgCoalgData ℂ QubitSpace where
  mul := qubitEquivNQubit1.symm.toLinearMap ∘ₗ zSpider 2 1 0 ∘ₗ qubitTensorEquivNQubit2.toLinearMap
  unit := qubitEquivNQubit1.symm.toLinearMap ∘ₗ zSpider 0 1 0 ∘ₗ
    nQubit0EquivComplex.symm.toLinearMap
  comul :=
    qubitTensorEquivNQubit2.symm.toLinearMap ∘ₗ zSpider 1 2 0 ∘ₗ qubitEquivNQubit1.toLinearMap
  counit := nQubit0EquivComplex.toLinearMap ∘ₗ zSpider 1 0 0 ∘ₗ qubitEquivNQubit1.toLinearMap

/-- Red `AlgCoalgData ℂ QubitSpace` induced by phase-0 $X$-spiders. -/
noncomputable def qubitRedData : AlgCoalgData ℂ QubitSpace where
  mul := qubitEquivNQubit1.symm.toLinearMap ∘ₗ xSpider 2 1 0 ∘ₗ qubitTensorEquivNQubit2.toLinearMap
  unit := qubitEquivNQubit1.symm.toLinearMap ∘ₗ xSpider 0 1 0 ∘ₗ
    nQubit0EquivComplex.symm.toLinearMap
  comul :=
    qubitTensorEquivNQubit2.symm.toLinearMap ∘ₗ xSpider 1 2 0 ∘ₗ qubitEquivNQubit1.toLinearMap
  counit := nQubit0EquivComplex.toLinearMap ∘ₗ xSpider 1 0 0 ∘ₗ qubitEquivNQubit1.toLinearMap

@[simp] lemma qubitGreenData_mul_00 : qubitGreenData.mul (ket0 ⊗ₜ[ℂ] ket0) = ket0 := by
  rw [qubitGreenData]; simp [zSpider_allZeroVec (by decide : 1 ≤ 2)]
@[simp] lemma qubitGreenData_mul_11 : qubitGreenData.mul (ket1 ⊗ₜ[ℂ] ket1) = ket1 := by
  rw [qubitGreenData]; simp [zSpider_allOneVec (by decide : 1 ≤ 2)]
@[simp] lemma qubitGreenData_mul_01 : qubitGreenData.mul (ket0 ⊗ₜ[ℂ] ket1) = 0 := by
  rw [qubitGreenData]; simp [allZero_ne_allOne (le_refl 1), (allZero_ne_allOne (le_refl 1)).symm]
@[simp] lemma qubitGreenData_mul_10 : qubitGreenData.mul (ket1 ⊗ₜ[ℂ] ket0) = 0 := by
  rw [qubitGreenData]; simp [allZero_ne_allOne (le_refl 1), (allZero_ne_allOne (le_refl 1)).symm]
@[simp] lemma qubitGreenData_unit_one : qubitGreenData.unit 1 = ket0 + ket1 := by
  simp [qubitGreenData]
@[simp] lemma qubitGreenData_comul_ket0 : qubitGreenData.comul ket0 = ket0 ⊗ₜ[ℂ] ket0 := by
  rw [qubitGreenData]; simp [zSpider_allZeroVec (le_refl 1)]
@[simp] lemma qubitGreenData_comul_ket1 : qubitGreenData.comul ket1 = ket1 ⊗ₜ[ℂ] ket1 := by
  rw [qubitGreenData]; simp [zSpider_allOneVec (le_refl 1)]
@[simp] lemma qubitGreenData_counit_ket0 : qubitGreenData.counit ket0 = 1 := by
  simp [qubitGreenData, (allZero_ne_allOne (le_refl 1)).symm]
@[simp] lemma qubitGreenData_counit_ket1 : qubitGreenData.counit ket1 = 1 := by
  simp [qubitGreenData, allZero_ne_allOne (le_refl 1)]

/-- Explicit $\mathbb{C}$-linear isomorphism $\mathcal{H} \simeq_{\mathbb{C}}
\mathbb{C}[\mathbb{Z}_2]$ sending $|0\rangle \mapsto e_0$ and $|1\rangle \mapsto e_1$. -/
noncomputable def qubitEquivZMod2Alg :
    QubitSpace ≃ₗ[ℂ] MonoidAlgebra ℂ (Multiplicative (ZMod 2)) where
  toFun v := v 0 • MonoidAlgebra.single 1 1 +
    v 1 • MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1
  invFun f := f.coeff 1 • ket0 + f.coeff (Multiplicative.ofAdd 1) • ket1
  left_inv v := by
    conv_rhs => rw [qubit_eq_ket0_add_ket1 v]
    have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
    simp [MonoidAlgebra.coeff_single, hne, hne.symm]
  right_inv f := by
    ext g; have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    rcases (by decide : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1) g with
      rfl | rfl <;> simp [h10, h10.symm]
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_add]
@[simp] lemma qubitEquivZMod2Alg_ket0 : qubitEquivZMod2Alg ket0 = MonoidAlgebra.single 1 1 := by
  simp [qubitEquivZMod2Alg]
@[simp] lemma qubitEquivZMod2Alg_ket1 :
    qubitEquivZMod2Alg ket1 = MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1 := by
  simp [qubitEquivZMod2Alg]

@[simp] lemma qubitRedData_unit_one : qubitRedData.unit 1 = zxDiamond • ket0 := by
  simpa [qubitRedData] using fig6_red_unit.1.trans fig6_red_unit.2
@[simp] lemma qubitRedData_counit_ket0 : qubitRedData.counit ket0 = zxDiamond := by
  simpa [qubitRedData] using
    (fig6_red_counit ket0).1.trans ((fig6_red_counit ket0).2.trans (by simp))
@[simp] lemma qubitRedData_counit_ket1 : qubitRedData.counit ket1 = 0 := by
  simpa [qubitRedData] using
    (fig6_red_counit ket1).1.trans ((fig6_red_counit ket1).2.trans (by simp))

private lemma qubitRedData_mul_pp : qubitRedData.mul (ketPlus ⊗ₜ[ℂ] ketPlus) = ketPlus := by
  rw [qubitRedData]; simp [-xSpider_apply, xSpider_allPlusVec (by decide : 1 ≤ 2)]
private lemma qubitRedData_mul_mm : qubitRedData.mul (ketMinus ⊗ₜ[ℂ] ketMinus) = ketMinus := by
  rw [qubitRedData]; simp [-xSpider_apply, xSpider_allMinusVec (by decide : 1 ≤ 2)]
private lemma qubitRedData_mul_pm : qubitRedData.mul (ketPlus ⊗ₜ[ℂ] ketMinus) = 0 := by
  change qubitEquivNQubit1.symm
    (xSpider 2 1 0 (qubitTensorEquivNQubit2 (ketPlus ⊗ₜ[ℂ] ketMinus))) = 0
  rw [← c_rule_color_change 2 1 0, LinearMap.comp_apply, LinearMap.comp_apply,
    qubitTensorEquivNQubit2_tmul, qubitEquivNQubit1_ketPlus, qubitEquivNQubit1_ketMinus,
    hadamardNQubit_add 1 1, tensorNQubitMap_vec]
  simp [allZero_ne_allOne (le_refl 1), (allZero_ne_allOne (le_refl 1)).symm]
private lemma qubitRedData_mul_mp : qubitRedData.mul (ketMinus ⊗ₜ[ℂ] ketPlus) = 0 := by
  change qubitEquivNQubit1.symm
    (xSpider 2 1 0 (qubitTensorEquivNQubit2 (ketMinus ⊗ₜ[ℂ] ketPlus))) = 0
  rw [← c_rule_color_change 2 1 0, LinearMap.comp_apply, LinearMap.comp_apply,
    qubitTensorEquivNQubit2_tmul, qubitEquivNQubit1_ketMinus, qubitEquivNQubit1_ketPlus,
    hadamardNQubit_add 1 1, tensorNQubitMap_vec]
  simp [allZero_ne_allOne (le_refl 1), (allZero_ne_allOne (le_refl 1)).symm]

private lemma ket0_eq_plus_minus : ket0 = zxDiamond⁻¹ • (ketPlus + ketMinus) := by
  rw [fig6_red_unit.2, smul_smul, inv_mul_zxDiamond, one_smul]
private lemma ket1_eq_plus_minus : ket1 = zxDiamond⁻¹ • (ketPlus - ketMinus) := by
  rw [ketPlus_sub_ketMinus, smul_smul, inv_mul_zxDiamond, one_smul]

@[simp] lemma qubitRedData_mul_00 : qubitRedData.mul (ket0 ⊗ₜ[ℂ] ket0) = zxDiamond⁻¹ • ket0 := by
  conv_lhs => rw [ket0_eq_plus_minus]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, qubitRedData_mul_pp,
    qubitRedData_mul_pm, qubitRedData_mul_mp, qubitRedData_mul_mm, add_zero, zero_add]
  rw [fig6_red_unit.2, smul_smul, smul_smul, mul_assoc, inv_mul_zxDiamond, mul_one]

@[simp] lemma qubitRedData_mul_01 : qubitRedData.mul (ket0 ⊗ₜ[ℂ] ket1) = zxDiamond⁻¹ • ket1 := by
  conv_lhs => rw [ket0_eq_plus_minus, ket1_eq_plus_minus]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul]
  simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_neg,
    map_add, map_neg, qubitRedData_mul_pp, qubitRedData_mul_pm, qubitRedData_mul_mp,
    qubitRedData_mul_mm, add_zero, zero_add]
  rw [← sub_eq_add_neg, ketPlus_sub_ketMinus, smul_smul, smul_smul, mul_assoc, inv_mul_zxDiamond,
    mul_one]

@[simp] lemma qubitRedData_mul_10 : qubitRedData.mul (ket1 ⊗ₜ[ℂ] ket0) = zxDiamond⁻¹ • ket1 := by
  conv_lhs => rw [ket1_eq_plus_minus, ket0_eq_plus_minus]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul]
  simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.neg_tmul,
    map_add, map_neg, qubitRedData_mul_pp, qubitRedData_mul_pm, qubitRedData_mul_mp,
    qubitRedData_mul_mm, add_zero, zero_add, neg_zero]
  rw [← sub_eq_add_neg, ketPlus_sub_ketMinus, smul_smul, smul_smul, mul_assoc, inv_mul_zxDiamond,
    mul_one]

@[simp] lemma qubitRedData_mul_11 : qubitRedData.mul (ket1 ⊗ₜ[ℂ] ket1) = zxDiamond⁻¹ • ket0 := by
  conv_lhs => rw [ket1_eq_plus_minus]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul]
  simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, map_add, map_neg, qubitRedData_mul_pp, qubitRedData_mul_pm,
    qubitRedData_mul_mp, qubitRedData_mul_mm, add_zero, zero_add, neg_zero, neg_neg]
  rw [fig6_red_unit.2, smul_smul, smul_smul, mul_assoc, inv_mul_zxDiamond, mul_one]

private lemma qubitRedData_comul_plus : qubitRedData.comul ketPlus = ketPlus ⊗ₜ[ℂ] ketPlus := by
  apply qubitTensorEquivNQubit2.injective; rw [qubitRedData]
  simp [-xSpider_apply, xSpider_allPlusVec (le_refl 1)]
private lemma qubitRedData_comul_minus : qubitRedData.comul ketMinus = ketMinus ⊗ₜ[ℂ] ketMinus := by
  apply qubitTensorEquivNQubit2.injective; rw [qubitRedData]
  simp [-xSpider_apply, xSpider_allMinusVec (le_refl 1)]

@[simp] lemma qubitRedData_comul_ket0 :
    qubitRedData.comul ket0 = zxDiamond⁻¹ • (ket0 ⊗ₜ[ℂ] ket0 + ket1 ⊗ₜ[ℂ] ket1) := by
  conv_lhs => rw [ket0_eq_plus_minus]
  rw [map_smul, map_add, qubitRedData_comul_plus, qubitRedData_comul_minus,
    ketPlus_eq_zxDiamond_inv, ketMinus_eq_zxDiamond_inv]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add]
  have hab : (ket0 + ket1) ⊗ₜ[ℂ] (ket0 + ket1) + (ket0 - ket1) ⊗ₜ[ℂ] (ket0 - ket1) =
      (2 : ℂ) • (ket0 ⊗ₜ[ℂ] ket0 + ket1 ⊗ₜ[ℂ] ket1) := by
    rw [two_smul]; simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]; abel
  rw [hab, ← zxDiamond_mul_self, smul_smul, smul_smul, smul_smul]; congr 1; simp [mul_assoc]

@[simp] lemma qubitRedData_comul_ket1 :
    qubitRedData.comul ket1 = zxDiamond⁻¹ • (ket0 ⊗ₜ[ℂ] ket1 + ket1 ⊗ₜ[ℂ] ket0) := by
  conv_lhs => rw [ket1_eq_plus_minus]
  rw [map_smul, map_sub, qubitRedData_comul_plus, qubitRedData_comul_minus,
    ketPlus_eq_zxDiamond_inv, ketMinus_eq_zxDiamond_inv]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_sub]
  have hab : (ket0 + ket1) ⊗ₜ[ℂ] (ket0 + ket1) - (ket0 - ket1) ⊗ₜ[ℂ] (ket0 - ket1) =
      (2 : ℂ) • (ket0 ⊗ₜ[ℂ] ket1 + ket1 ⊗ₜ[ℂ] ket0) := by
    rw [two_smul]; simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]; abel
  rw [hab, ← zxDiamond_mul_self, smul_smul, smul_smul, smul_smul]; congr 1; simp [mul_assoc]

/-- Intertwining of `(qubitRedData.rescale zxDiamond)` and `qubitGreenData` with
`(groupRedData ℂ (Multiplicative (ZMod 2)), groupGreenData ℂ (Multiplicative (ZMod 2)))` along
`qubitEquivZMod2Alg`, preserving all eight operations and the trivial antipode. -/
theorem qubitRescaled_equiv_groupZMod2 :
    let e := qubitEquivZMod2Alg
    let R' := qubitRedData.rescale zxDiamond
    (e.toLinearMap ∘ₗ R'.mul =
        (groupRedData ℂ (Multiplicative (ZMod 2))).mul ∘ₗ
          TensorProduct.map e.toLinearMap e.toLinearMap) ∧
      (e.toLinearMap ∘ₗ R'.unit = (groupRedData ℂ (Multiplicative (ZMod 2))).unit) ∧
      (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ R'.comul =
        (groupRedData ℂ (Multiplicative (ZMod 2))).comul ∘ₗ e.toLinearMap) ∧
      (R'.counit = (groupRedData ℂ (Multiplicative (ZMod 2))).counit ∘ₗ e.toLinearMap) ∧
      (e.toLinearMap ∘ₗ qubitGreenData.mul =
        (groupGreenData ℂ (Multiplicative (ZMod 2))).mul ∘ₗ
          TensorProduct.map e.toLinearMap e.toLinearMap) ∧
      (e.toLinearMap ∘ₗ qubitGreenData.unit =
        (groupGreenData ℂ (Multiplicative (ZMod 2))).unit) ∧
      (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ qubitGreenData.comul =
        (groupGreenData ℂ (Multiplicative (ZMod 2))).comul ∘ₗ e.toLinearMap) ∧
      (qubitGreenData.counit =
        (groupGreenData ℂ (Multiplicative (ZMod 2))).counit ∘ₗ e.toLinearMap) ∧
      (e.toLinearMap ∘ₗ (LinearMap.id : QubitSpace →ₗ[ℂ] QubitSpace) =
        groupAntipode ℂ (Multiplicative (ZMod 2)) ∘ₗ e.toLinearMap) := by
  intro e R'
  have hsumG : ∀ {M : Type} [AddCommMonoid M] (f : Multiplicative (ZMod 2) → M),
      (∑ g : Multiplicative (ZMod 2), f g) = f 1 + f (Multiplicative.ofAdd (1 : ZMod 2)) :=
    fun f ↦ (Equiv.sum_comp Multiplicative.ofAdd f).symm.trans (Fin.sum_univ_two _)
  have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have hsq1 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have hinv1 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_ <;> simp [R', e, smul_smul, hsq1]
  · refine LinearMap.ext fun c ↦ ?_
    rw [show c = c • (1 : ℂ) by simp, map_smul, map_smul]; simp [R', e, smul_smul]
  · refine qubit_hom_ext ?_ ?_
    · simp only [R', e, AlgCoalgData.rescale_comul, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, LinearMap.smul_apply, qubitRedData_comul_ket0, smul_add, smul_smul,
        zxDiamond_mul_inv, one_smul, map_add, TensorProduct.map_tmul, qubitEquivZMod2Alg_ket0,
        qubitEquivZMod2Alg_ket1, groupRedData_comul_single]
      rw [hsumG]; simp [hinv1]
    · simp only [R', e, AlgCoalgData.rescale_comul, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, LinearMap.smul_apply, qubitRedData_comul_ket1, smul_add, smul_smul,
        zxDiamond_mul_inv, one_smul, map_add, TensorProduct.map_tmul, qubitEquivZMod2Alg_ket0,
        qubitEquivZMod2Alg_ket1, groupRedData_comul_single]
      rw [hsumG]; simp [hinv1, hsq1]
  · exact qubit_hom_ext (by simp [R', e])
      (by simp [R', e, groupRedData_counit_single_of_ne_one ℂ h10])
  · exact qubit_tensor_hom_ext (by simp [e])
      (by simp [e, groupGreenData_mul_single_of_ne ℂ h10.symm])
      (by simp [e, groupGreenData_mul_single_of_ne ℂ h10]) (by simp [e])
  · refine LinearMap.ext fun c ↦ ?_
    rw [show c = c • (1 : ℂ) by simp, map_smul, map_smul]; simp [e, hsumG]
  · exact qubit_hom_ext (by simp [e]) (by simp [e])
  · exact qubit_hom_ext (by simp [e]) (by simp [e])
  · exact qubit_hom_ext (by simp [e]) (by simp [e, hinv1])

/-- Green spider structure on $\mathcal{H}$ forms an $F$-algebra. -/
theorem qubitGreenData_isFAlgebra : IsFAlgebra qubitGreenData where
  isAlg :=
    { mul_assoc := fun x y z ↦ by
        rw [qubit_eq_ket0_add_ket1 x, qubit_eq_ket0_add_ket1 y, qubit_eq_ket0_add_ket1 z]
        simp [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul, mul_assoc]
      one_mul := fun x ↦ by
        rw [qubit_eq_ket0_add_ket1 x]
        simp [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
      mul_one := fun x ↦ by
        rw [qubit_eq_ket0_add_ket1 x]
        simp [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul'] }
  isCoalg :=
    { coassoc := qubit_hom_ext (by simp [LinearEquiv.coe_coe]) (by simp [LinearEquiv.coe_coe])
      counit_left := qubit_hom_ext (by simp) (by simp)
      counit_right := qubit_hom_ext (by simp) (by simp) }
  frobenius_left := by refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_ <;> simp [LinearEquiv.coe_coe]
  frobenius_right := by refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_ <;> simp [LinearEquiv.coe_coe]

/-- Red spider structure on $\mathcal{H}$ forms an $F$-algebra. -/
theorem qubitRedData_isFAlgebra : IsFAlgebra qubitRedData := by
  have hResc : IsFAlgebra (qubitRedData.rescale zxDiamond) :=
    { isAlg :=
        { mul_assoc := fun x y z ↦ by
            rw [qubit_eq_ket0_add_ket1 x, qubit_eq_ket0_add_ket1 y, qubit_eq_ket0_add_ket1 z]
            simp only [AlgCoalgData.rescale_mul, LinearMap.smul_apply, TensorProduct.add_tmul,
              TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
              map_add, map_smul, qubitRedData_mul_00, qubitRedData_mul_01, qubitRedData_mul_10,
              qubitRedData_mul_11, smul_add, smul_smul, zxDiamond_mul_inv, mul_one]
            ext b; fin_cases b <;> (simp; ring)
          one_mul := fun x ↦ by
            rw [qubit_eq_ket0_add_ket1 x]
            simp [TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_smul]
          mul_one := fun x ↦ by
            rw [qubit_eq_ket0_add_ket1 x]
            simp [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', smul_smul] }
      isCoalg :=
        { coassoc := by
            refine qubit_hom_ext ?_ ?_ <;>
              (simp only [AlgCoalgData.rescale_comul, LinearMap.coe_comp, Function.comp_apply,
                LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
                qubitRedData_comul_ket0, qubitRedData_comul_ket1, map_add, LinearMap.rTensor_tmul,
                LinearMap.lTensor_tmul, smul_add, smul_smul, zxDiamond_mul_inv, one_smul,
                TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
                TensorProduct.tmul_smul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]; abel)
          counit_left := qubit_hom_ext
            (by simp [LinearMap.rTensor_smul, TensorProduct.smul_tmul', smul_smul])
            (by simp [LinearMap.rTensor_smul, TensorProduct.smul_tmul', smul_smul])
          counit_right := qubit_hom_ext
            (by simp [LinearMap.lTensor_smul, ← TensorProduct.tmul_smul, smul_smul])
            (by simp [LinearMap.lTensor_smul, ← TensorProduct.tmul_smul, smul_smul]) }
      frobenius_left := by
        refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_ <;>
          simp only [AlgCoalgData.rescale_mul, AlgCoalgData.rescale_comul, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_smul,
            LinearMap.rTensor_smul, LinearMap.smul_apply, LinearEquiv.coe_coe,
            TensorProduct.assoc_tmul, map_add, qubitRedData_comul_ket0, qubitRedData_comul_ket1,
            qubitRedData_mul_00, qubitRedData_mul_01, qubitRedData_mul_10, qubitRedData_mul_11,
            LinearMap.lTensor_tmul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
            TensorProduct.tmul_smul, smul_add, smul_smul, zxDiamond_mul_inv, one_smul]
      frobenius_right := by
        (refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_ <;>
          simp only [AlgCoalgData.rescale_mul, AlgCoalgData.rescale_comul, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_smul,
            LinearMap.lTensor_smul, LinearMap.smul_apply, LinearEquiv.coe_coe,
            TensorProduct.assoc_symm_tmul, map_add, qubitRedData_comul_ket0,
            qubitRedData_comul_ket1, qubitRedData_mul_00, qubitRedData_mul_01, qubitRedData_mul_10,
            qubitRedData_mul_11, LinearMap.rTensor_tmul, TensorProduct.tmul_add,
            ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul,
            zxDiamond_mul_inv, one_smul]); all_goals abel }
  have hInv : (qubitRedData.rescale zxDiamond).rescale zxDiamond⁻¹ = qubitRedData :=
    algCoalgData_ext (by simp [smul_smul]) (by simp [smul_smul])
      (by simp [smul_smul]) (by simp [smul_smul])
  exact hInv ▸ hResc.rescale (inv_ne_zero zxDiamond_ne_zero)

/-- Associative unital algebra and coassociative counital coalgebra axioms for both
`qubitRedData` and `qubitGreenData`. -/
theorem qubit_red_green_alg_coalg :
    IsAssocUnitalAlg qubitRedData.mul qubitRedData.unit ∧
      IsAssocUnitalAlg qubitGreenData.mul qubitGreenData.unit ∧
      IsCoassocCounitalCoalg qubitRedData.comul qubitRedData.counit ∧
      IsCoassocCounitalCoalg qubitGreenData.comul qubitGreenData.counit :=
  ⟨qubitRedData_isFAlgebra.isAlg, qubitGreenData_isFAlgebra.isAlg,
   qubitRedData_isFAlgebra.isCoalg, qubitGreenData_isFAlgebra.isCoalg⟩

/-- `Fact` instance equipping `WithAlgCoalg qubitRedData` with `Ring` and `Algebra ℂ`. -/
instance instFactQubitRedAlg : Fact (IsAssocUnitalAlg qubitRedData.mul qubitRedData.unit) :=
  ⟨qubitRedData_isFAlgebra.isAlg⟩
/-- `Fact` instance equipping `WithAlgCoalg qubitRedData` with `Coalgebra ℂ`. -/
instance instFactQubitRedCoalg :
    Fact (IsCoassocCounitalCoalg qubitRedData.comul qubitRedData.counit) :=
  ⟨qubitRedData_isFAlgebra.isCoalg⟩
/-- `Fact` instance equipping `WithAlgCoalg qubitGreenData` with `Ring` and `Algebra ℂ`. -/
instance instFactQubitGreenAlg : Fact (IsAssocUnitalAlg qubitGreenData.mul qubitGreenData.unit) :=
  ⟨qubitGreenData_isFAlgebra.isAlg⟩
/-- `Fact` instance equipping `WithAlgCoalg qubitGreenData` with `Coalgebra ℂ`. -/
instance instFactQubitGreenCoalg :
    Fact (IsCoassocCounitalCoalg qubitGreenData.comul qubitGreenData.counit) :=
  ⟨qubitGreenData_isFAlgebra.isCoalg⟩

/-- Same-color `qubitGreenData` is not an unnormalized bialgebra for any scalar $d \in \mathbb{C}$.
-/
theorem qubitGreenData_not_unnormalizedBialgebra (d : ℂ) :
    ¬ IsUnnormalizedBialgebra qubitGreenData d := fun hB ↦ by
  let v01 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  have hv0 : v01 ≠ fun _ ↦ 0 := fun h ↦ by simpa [v01] using congrFun h 1
  have hv1 : v01 ≠ fun _ ↦ 1 := fun h ↦ by simpa [v01] using congrFun h 0
  have hl : splitLeft (n₁ := 1) (n₂ := 1) v01 = fun _ ↦ 0 := by
    ext i; rw [splitLeft_apply, Fin.eq_zero i]; rfl
  have hr : splitRight (n₁ := 1) (n₂ := 1) v01 = fun _ ↦ 1 := by
    ext i; rw [splitRight_apply, Fin.eq_zero i]; rfl
  have h := congrArg (fun t ↦ qubitTensorEquivNQubit2 t v01) hB.comul_unit
  simp [TensorProduct.add_tmul, TensorProduct.tmul_add, hv0, hv1, hl, hr,
    allZero_ne_allOne (le_refl 1), (allZero_ne_allOne (le_refl 1)).symm] at h

/-- Same-color `qubitRedData` is not an unnormalized bialgebra for any scalar $d \in \mathbb{C}$. -/
theorem qubitRedData_not_unnormalizedBialgebra (d : ℂ) :
    ¬ IsUnnormalizedBialgebra qubitRedData d := fun hB ↦ by
  have hd : d = 2 := by simpa [zxDiamond_mul_self, eq_comm] using hB.counit_unit
  subst hd
  have h := congrArg (fun t ↦ qubitTensorEquivNQubit2 t (fun _ : Fin 2 ↦ (1 : Fin 2)))
    hB.comul_unit
  simp [smul_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, zxDiamond_mul_self] at h

/-- First diagrammatic **B-rule**: $\Delta_{\mathrm{green}}(\eta_{\mathrm{red}}(1)) =
\lozenge^{-1}(\eta_{\mathrm{red}}(1) \otimes \eta_{\mathrm{red}}(1))$. -/
theorem b_rule_delta_unit : qubitGreenData.comul (qubitRedData.unit 1) =
    zxDiamond⁻¹ • (qubitRedData.unit 1 ⊗ₜ[ℂ] qubitRedData.unit 1) := by
  simp [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

/-- Second diagrammatic **B-rule**: $\varepsilon_{\mathrm{green}}(m_{\mathrm{red}}(x \otimes y)) =
\lozenge^{-1} \varepsilon_{\mathrm{green}}(x) \varepsilon_{\mathrm{green}}(y)$. -/
theorem b_rule_counit_mul (x y : QubitSpace) :
    qubitGreenData.counit (qubitRedData.mul (x ⊗ₜ[ℂ] y)) =
      zxDiamond⁻¹ * (qubitGreenData.counit x * qubitGreenData.counit y) := by
  let L : QubitSpace ⊗[ℂ] QubitSpace →ₗ[ℂ] ℂ := qubitGreenData.counit ∘ₗ qubitRedData.mul
  let R : QubitSpace ⊗[ℂ] QubitSpace →ₗ[ℂ] ℂ := zxDiamond⁻¹ •
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map qubitGreenData.counit qubitGreenData.counit)
  have hLR : L = R := qubit_tensor_hom_ext (by simp [L, R]) (by simp [L, R]) (by simp [L, R])
    (by simp [L, R])
  simpa [L, R] using congr($hLR (x ⊗ₜ[ℂ] y))

/-- Third diagrammatic **B-rule** (`delta_algebra.pdf`):
$\Delta_{\mathrm{green}}(m_{\mathrm{red}}(x \otimes y)) =
\lozenge (m_{\mathrm{red}} \otimes m_{\mathrm{red}})(\tau(\Delta_{\mathrm{green}}(x) \otimes
\Delta_{\mathrm{green}}(y)))$. -/
theorem b_rule_comul_mul (x y : QubitSpace) :
    qubitGreenData.comul (qubitRedData.mul (x ⊗ₜ[ℂ] y)) =
      zxDiamond • TensorProduct.map qubitRedData.mul qubitRedData.mul
        (TensorProduct.tensorTensorTensorComm ℂ QubitSpace QubitSpace QubitSpace QubitSpace
          (qubitGreenData.comul x ⊗ₜ[ℂ] qubitGreenData.comul y)) := by
  let L := qubitGreenData.comul ∘ₗ qubitRedData.mul
  let R := zxDiamond • (TensorProduct.map qubitRedData.mul qubitRedData.mul ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _).toLinearMap ∘ₗ
    TensorProduct.map qubitGreenData.comul qubitGreenData.comul)
  have hLR : L = R := by
    refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_ <;>
      simp [L, R, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  simpa [L, R] using congr($hLR (x ⊗ₜ[ℂ] y))

/-- Fourth diagrammatic **B-rule** (`antipode.pdf`): the closed-loop scalar $\bigcirc = \lozenge^2$
times $m_{\mathrm{red}} \circ \Delta_{\mathrm{green}}$ equals $\eta_{\mathrm{red}} \circ
\varepsilon_{\mathrm{green}}$ (trivial antipode $S = \mathrm{id}$). -/
theorem b_rule_antipode (x : QubitSpace) :
    (zxDiamond ^ 2) • qubitRedData.mul (qubitGreenData.comul x) =
      qubitRedData.unit (qubitGreenData.counit x) := by
  let L := (zxDiamond ^ 2) • (qubitRedData.mul ∘ₗ qubitGreenData.comul)
  let R := qubitRedData.unit ∘ₗ qubitGreenData.counit
  have hLR : L = R := by refine qubit_hom_ext ?_ ?_ <;> simp [L, R, sq, smul_smul]
  simpa [L, R] using congr($hLR x)

/-- Dual fourth diagrammatic **B-rule** (`antipode.pdf` with colors swapped):
$\lozenge^2 (m_{\mathrm{green}} \circ \Delta_{\mathrm{red}}) = \eta_{\mathrm{green}} \circ
\varepsilon_{\mathrm{red}}$. -/
theorem b_rule_antipode_dual (x : QubitSpace) :
    (zxDiamond ^ 2) • qubitGreenData.mul (qubitRedData.comul x) =
      qubitGreenData.unit (qubitRedData.counit x) := by
  let L := (zxDiamond ^ 2) • (qubitGreenData.mul ∘ₗ qubitRedData.comul)
  let R := qubitGreenData.unit ∘ₗ qubitRedData.counit
  have h1 : qubitGreenData.unit zxDiamond = zxDiamond • qubitGreenData.unit 1 := by
    conv_lhs => rw [← mul_one zxDiamond, ← smul_eq_mul, map_smul]
  have hLR : L = R :=
    qubit_hom_ext (by simp [L, R, h1, sq, smul_add, smul_smul]) (by simp [L, R])
  simpa [L, R] using congr($hLR x)

/-- Unnormalized Hopf algebra structure on $(\mathcal{H}, m_{\mathrm{red}}, \eta_{\mathrm{red}},
\Delta_{\mathrm{green}}, \varepsilon_{\mathrm{green}})$ with $\lozenge = \sqrt{2}$ and `S = id`. -/
noncomputable def qubitRedGreenUnnormalizedHopf : UnnormalizedHopfAlgebra ℂ QubitSpace where
  toAlgCoalgData := mixAlgCoalg qubitRedData qubitGreenData
  diamond := zxDiamond
  antipode := LinearMap.id
  isUnnormalizedBialg :=
    { diamond_ne_zero := zxDiamond_ne_zero
      isAlg := by simpa using qubitRedData_isFAlgebra.isAlg
      isCoalg := by simpa using qubitGreenData_isFAlgebra.isCoalg
      comul_unit := by simp [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
      comul_mul := fun x y ↦ by simpa using b_rule_comul_mul x y
      counit_unit := by simp
      counit_mul := fun x y ↦ by simp [b_rule_counit_mul] }
  antipode_left x := by simpa [sq] using b_rule_antipode x
  antipode_right x := by simpa [sq] using b_rule_antipode x

/-- Dual unnormalized Hopf algebra structure on $(\mathcal{H}, m_{\mathrm{green}},
\eta_{\mathrm{green}}, \Delta_{\mathrm{red}}, \varepsilon_{\mathrm{red}})$ with `S = id`. -/
noncomputable def qubitGreenRedUnnormalizedHopf : UnnormalizedHopfAlgebra ℂ QubitSpace where
  toAlgCoalgData := mixAlgCoalg qubitGreenData qubitRedData
  diamond := zxDiamond
  antipode := LinearMap.id
  isUnnormalizedBialg :=
    { diamond_ne_zero := zxDiamond_ne_zero
      isAlg := by simpa using qubitGreenData_isFAlgebra.isAlg
      isCoalg := by simpa using qubitRedData_isFAlgebra.isCoalg
      comul_unit := by
        simp [smul_add, smul_smul, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
      comul_mul := fun x y ↦ by
        let L := qubitRedData.comul ∘ₗ qubitGreenData.mul
        let R := zxDiamond • (TensorProduct.map qubitGreenData.mul qubitGreenData.mul ∘ₗ
          (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map qubitRedData.comul qubitRedData.comul)
        have hLR : L = R := by
          refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_ <;> simp [L, R, TensorProduct.add_tmul,
            TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add,
            smul_smul]
        simpa [L, R] using congr($hLR (x ⊗ₜ[ℂ] y))
      counit_unit := by simp
      counit_mul := fun x y ↦ by
        let L := zxDiamond • (qubitRedData.counit ∘ₗ qubitGreenData.mul)
        let R := LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map qubitRedData.counit qubitRedData.counit
        have hLR : L = R := by
          refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_ <;> simp [L, R, zxDiamond_mul_self]
        simpa [L, R] using congr($hLR (x ⊗ₜ[ℂ] y)) }
  antipode_left x := by simpa [sq] using b_rule_antipode_dual x
  antipode_right x := by simpa [sq] using b_rule_antipode_dual x

/-- Instantiation of the $\lozenge^{-2} S$ counterexample on `qubitRedGreenUnnormalizedHopf`. -/
theorem qubitRedGreen_antipode_inv_sq_counterexample :
    let H := qubitRedGreenUnnormalizedHopf
    H.normalize.mul ((((H.diamond ^ 2)⁻¹ • H.antipode).rTensor QubitSpace)
        (H.normalize.comul (H.unit 1))) ≠
      H.normalize.unit (H.normalize.counit (H.unit 1)) := by
  refine antipode_inv_sq_rescaling_ne qubitRedGreenUnnormalizedHopf
    (by change zxDiamond ^ 2 ≠ 1; rw [zxDiamond_sq]; norm_num) ?_
  change (mixAlgCoalg qubitRedData qubitGreenData).unit 1 ≠ 0
  simp only [mixAlgCoalg_unit, qubitRedData_unit_one]
  intro h0; simpa [zxDiamond_ne_zero] using congrArg (fun v : QubitSpace ↦ v 0) h0

/-- Unnormalized $F$-Hopf algebra structure on `(qubitRedData, qubitGreenData)` at `zxDiamond`. -/
theorem qubitRedGreen_isUnnormalizedFHopfAlgebra :
    IsUnnormalizedFHopfAlgebra qubitRedData qubitGreenData zxDiamond LinearMap.id LinearMap.id where
  red_isFAlg := qubitRedData_isFAlgebra
  green_isFAlg := qubitGreenData_isFAlgebra
  redGreen_isBialg := qubitRedGreenUnnormalizedHopf.isUnnormalizedBialg
  greenRed_isBialg := qubitGreenRedUnnormalizedHopf.isUnnormalizedBialg
  redGreen_antipode_left x := by simpa [sq] using b_rule_antipode x
  redGreen_antipode_right x := by simpa [sq] using b_rule_antipode x
  greenRed_antipode_left x := by simpa [sq] using b_rule_antipode_dual x
  greenRed_antipode_right x := by simpa [sq] using b_rule_antipode_dual x

/-- Counterexample showing `(qubitRedData, qubitGreenData)` is not a normalized `IsFBialgebra`. -/
theorem qubitRedGreen_not_normalized_bialgebra : ¬ IsFBialgebra qubitRedData qubitGreenData := by
  intro hF
  have hc := hF.redGreen_isBialg.counit_unit
  simp only [mixAlgCoalg_counit, mixAlgCoalg_unit, qubitRedData_unit_one, map_smul,
    qubitGreenData_counit_ket0, smul_eq_mul, mul_one] at hc
  have hsq := congrArg (fun z : ℂ ↦ z ^ 2) hc
  simp only [zxDiamond_sq, one_pow] at hsq; norm_num at hsq

/-- Normalized $F$-Hopf algebra structure on $\mathcal{H}$ via `qubitRedData.rescale zxDiamond`. -/
theorem qubitRescaled_isFHopfAlgebra :
    IsFHopfAlgebra (qubitRedData.rescale zxDiamond) qubitGreenData LinearMap.id LinearMap.id :=
  qubitRedGreen_isUnnormalizedFHopfAlgebra.rescaleRed_isFHopfAlgebra

end QubitHopfAndFrobenius

/-! ### Section 4.2: K-Rules, D-Rules, and Circuit Simplification Examples (`Fig. 7`, `Fig. 8`) -/

section KRulesDRulesAndExamples

private lemma exp_I_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I
private lemma zSpider_pi_allPlus1 : zSpider 1 1 Real.pi (allPlusVec 1) = allMinusVec 1 := by
  rw [← qubitEquivNQubit1_ketPlus, ketPlus_eq_zxDiamond_inv, map_smul, map_add, map_smul, map_add,
    qubitEquivNQubit1_ket0, qubitEquivNQubit1_ket1, zSpider_allZeroVec (le_refl 1),
    zSpider_allOneVec (le_refl 1), exp_I_pi, neg_one_smul, ← sub_eq_add_neg,
    ← qubitEquivNQubit1_ket0, ← qubitEquivNQubit1_ket1, ← map_sub, ← map_smul,
    ← ketMinus_eq_zxDiamond_inv, qubitEquivNQubit1_ketMinus]
private lemma zSpider_pi_allMinus1 : zSpider 1 1 Real.pi (allMinusVec 1) = allPlusVec 1 := by
  rw [← qubitEquivNQubit1_ketMinus, ketMinus_eq_zxDiamond_inv, map_smul, map_sub, map_smul, map_sub,
    qubitEquivNQubit1_ket0, qubitEquivNQubit1_ket1, zSpider_allZeroVec (le_refl 1),
    zSpider_allOneVec (le_refl 1), exp_I_pi, neg_one_smul, sub_neg_eq_add,
    ← qubitEquivNQubit1_ket0, ← qubitEquivNQubit1_ket1, ← map_add, ← map_smul,
    ← ketPlus_eq_zxDiamond_inv, qubitEquivNQubit1_ketPlus]
private lemma xSpider_pi_allZero1 : xSpider 1 1 Real.pi (allZeroVec 1) = allOneVec 1 := by
  rw [← c_rule_color_change 1 1 Real.pi]; simp [-zSpider_apply, zSpider_pi_allPlus1]
private lemma xSpider_pi_allOne1 : xSpider 1 1 Real.pi (allOneVec 1) = allZeroVec 1 := by
  rw [← c_rule_color_change 1 1 Real.pi]; simp [-zSpider_apply, zSpider_pi_allMinus1]

/-- At phase $\pi$, the red phase gate $X_\pi$ coincides with the Pauli $X$ gate. -/
theorem qubitXPhase_pi : qubitXPhase Real.pi = Matrix.toEuclideanLin pauliX := by
  rw [← fig6_red_phase]
  refine qubit_hom_ext ?_ ?_
  · ext b
    fin_cases b <;>
      simp [-xSpider_apply, xSpider_pi_allZero1, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  · ext b
    fin_cases b <;>
      simp [-xSpider_apply, xSpider_pi_allOne1, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The $m$-fold tensor power $M^{\otimes m} : \mathcal{H}_m \to \mathcal{H}_m$ of a
single-qubit matrix $M \in M_2(\mathbb{C})$. -/
noncomputable def tensorPowMat (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    NQubitSpace m →ₗ[ℂ] NQubitSpace m where
  toFun v :=
    WithLp.toLp 2 fun y ↦ ∑ x : Fin m → Fin 2, (∏ i : Fin m, M (y i) (x i)) * v x
  map_add' _ _ := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext y; simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma tensorPowMat_apply (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : NQubitSpace m) (y : Fin m → Fin 2) :
    tensorPowMat m M v y =
      ∑ x : Fin m → Fin 2, (∏ i : Fin m, M (y i) (x i)) * v x := by rfl

/-- The $0$-fold tensor power of any $2 \times 2$ matrix acts as the identity on $\mathcal{H}_0$.
-/
theorem tensorPowMat_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : tensorPowMat 0 M = LinearMap.id := by
  ext v y
  rw [tensorPowMat_apply, Finset.sum_eq_single y]
  · simp
  · intro x _ hx; exact False.elim (hx (Subsingleton.elim x y))
  · intro hy; exact False.elim (hy (Finset.mem_univ y))

/-- Multiplicativity of tensor powers: $M^{\otimes(m_1 + m_2)} = M^{\otimes m_1} \otimes
M^{\otimes m_2}$. -/
theorem tensorPowMat_add (m₁ m₂ : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPowMat (m₁ + m₂) M = tensorNQubitMap (tensorPowMat m₁ M) (tensorPowMat m₂ M) := by
  refine nQubit_hom_ext fun x ↦ ?_
  rw [nQubitBasis_eq_tensor x, tensorNQubitMap_vec, ← nQubitBasis_eq_tensor]; ext y
  simp only [tensorPowMat_apply, nQubitBasis_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tensorNQubitVec_apply,
    splitLeft_apply, splitRight_apply]
  exact Fin.prod_univ_add fun i ↦ M (y i) (x i)

@[simp] lemma tensorPowMat_one_pauliZ : tensorPowMat 1 pauliZ = zSpider 1 1 Real.pi := by
  refine nQubit1_hom_ext ?_ ?_
  · rw [zSpider_allZeroVec (le_refl 1)]; ext y
    have hsum : (∑ x : Fin 1 → Fin 2, (∏ i : Fin 1, pauliZ (y i) (x i)) * allZeroVec 1 x) =
        pauliZ (y 0) 0 := by
      rw [Finset.sum_eq_single (fun _ ↦ 0)]
      · simp
      · intro x _ hx; simp [allZeroVec_apply, hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [tensorPowMat_apply, hsum, allZeroVec_apply]
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    generalize hb : y 0 = b; rw [hy, hb]; fin_cases b
    · simp
    · simp [(allZero_ne_allOne (le_refl 1)).symm]
  · rw [zSpider_allOneVec (le_refl 1), exp_I_pi]; ext y
    have hsum : (∑ x : Fin 1 → Fin 2, (∏ i : Fin 1, pauliZ (y i) (x i)) * allOneVec 1 x) =
        pauliZ (y 0) 1 := by
      rw [Finset.sum_eq_single (fun _ ↦ 1)]
      · simp
      · intro x _ hx; simp [allOneVec_apply, hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [tensorPowMat_apply, hsum, PiLp.smul_apply, smul_eq_mul, allOneVec_apply]
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    generalize hb : y 0 = b; rw [hy, hb]; fin_cases b
    · simp [allZero_ne_allOne (le_refl 1)]
    · simp

@[simp] lemma tensorPowMat_one_pauliX : tensorPowMat 1 pauliX = xSpider 1 1 Real.pi := by
  refine nQubit1_hom_ext ?_ ?_
  · rw [xSpider_pi_allZero1]; ext y
    have hsum : (∑ x : Fin 1 → Fin 2, (∏ i : Fin 1, pauliX (y i) (x i)) * allZeroVec 1 x) =
        pauliX (y 0) 0 := by
      rw [Finset.sum_eq_single (fun _ ↦ 0)]
      · simp
      · intro x _ hx; simp [allZeroVec_apply, hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [tensorPowMat_apply, hsum, allOneVec_apply]
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    generalize hb : y 0 = b; rw [hy, hb]; fin_cases b
    · simp [allZero_ne_allOne (le_refl 1)]
    · simp
  · rw [xSpider_pi_allOne1]; ext y
    have hsum : (∑ x : Fin 1 → Fin 2, (∏ i : Fin 1, pauliX (y i) (x i)) * allOneVec 1 x) =
        pauliX (y 0) 1 := by
      rw [Finset.sum_eq_single (fun _ ↦ 1)]
      · simp
      · intro x _ hx; simp [allOneVec_apply, hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [tensorPowMat_apply, hsum, allZeroVec_apply]
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    generalize hb : y 0 = b; rw [hy, hb]; fin_cases b
    · simp
    · simp [(allZero_ne_allOne (le_refl 1)).symm]

@[simp] lemma tensorPowMat_two_pauliZ :
    tensorPowMat 2 pauliZ = tensorNQubitMap (zSpider 1 1 Real.pi) (zSpider 1 1 Real.pi) := by
  change tensorPowMat (1 + 1) pauliZ = _
  rw [tensorPowMat_add, tensorPowMat_one_pauliZ]

@[simp] lemma tensorPowMat_two_pauliX :
    tensorPowMat 2 pauliX = tensorNQubitMap (xSpider 1 1 Real.pi) (xSpider 1 1 Real.pi) := by
  change tensorPowMat (1 + 1) pauliX = _
  rw [tensorPowMat_add, tensorPowMat_one_pauliX]

private lemma prod_pauliZ_eq_ite {m : ℕ} (y x : Fin m → Fin 2) :
    (∏ i : Fin m, pauliZ (y i) (x i)) =
      if x = y then (-1 : ℂ) ^ (∑ i : Fin m, (y i).val) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    have hpt : ∀ i : Fin m, pauliZ (x i) (x i) = (-1 : ℂ) ^ (x i).val := fun i ↦ by
      generalize x i = b; fin_cases b <;> simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp_rw [hpt]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (x i).val) (-1 : ℂ)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have hz : pauliZ (y i) (x i) = 0 := by
      generalize y i = a at hi ⊢; generalize x i = b at hi ⊢
      fin_cases a <;> fin_cases b <;> simp at hi ⊢
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

private lemma tensorPowMat_pauliZ_allPlus (m : ℕ) :
    tensorPowMat m pauliZ (allPlusVec m) = allMinusVec m := by
  ext y
  rw [tensorPowMat_apply]
  have h1 : ∀ x : Fin m → Fin 2, allPlusVec m x = ((Real.sqrt 2 : ℂ)⁻¹) ^ m := fun x ↦ by
    simp [allPlusVec_def]
  simp only [h1, prod_pauliZ_eq_ite, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [allMinusVec_def]; simp [mul_comm]

private lemma tensorPowMat_pauliZ_allMinus (m : ℕ) :
    tensorPowMat m pauliZ (allMinusVec m) = allPlusVec m := by
  ext y
  rw [tensorPowMat_apply]
  have h1 : ∀ x : Fin m → Fin 2,
      allMinusVec m x = ((Real.sqrt 2 : ℂ)⁻¹) ^ m * (-1 : ℂ) ^ (∑ i : Fin m, (x i).val) :=
    fun x ↦ by simp [allMinusVec_def]
  simp only [h1, prod_pauliZ_eq_ite, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have hsq : (-1 : ℂ) ^ (∑ i : Fin m, (y i).val) *
      (((Real.sqrt 2 : ℂ)⁻¹) ^ m * (-1 : ℂ) ^ (∑ i : Fin m, (y i).val)) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ m := by
    calc _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ m *
          ((-1 : ℂ) ^ (∑ i : Fin m, (y i).val) * (-1 : ℂ) ^ (∑ i : Fin m, (y i).val)) := by ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ m * ((-1 : ℂ) * (-1 : ℂ)) ^ (∑ i : Fin m, (y i).val) := by
          rw [← mul_pow]
      _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ m := by norm_num
  rw [hsq, allPlusVec_def]; simp

private lemma tensorPowMat_pauliX_allZero (m : ℕ) :
    tensorPowMat m pauliX (allZeroVec m) = allOneVec m := by
  ext y
  rw [tensorPowMat_apply]
  have hsum :
      (∑ x : Fin m → Fin 2, (∏ i : Fin m, pauliX (y i) (x i)) * allZeroVec m x) =
        ∏ i : Fin m, pauliX (y i) 0 := by
    rw [Finset.sum_eq_single (fun _ ↦ 0)]
    · simp [allZeroVec_apply]
    · intro x _ hx; simp [allZeroVec_apply, hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum, allOneVec_apply]
  by_cases hy : y = fun _ ↦ 1
  · subst hy; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hz : pauliX (y i) 0 = 0 := by
      generalize y i = b at hi ⊢; fin_cases b <;> simp at hi ⊢
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

private lemma tensorPowMat_pauliX_allOne (m : ℕ) :
    tensorPowMat m pauliX (allOneVec m) = allZeroVec m := by
  ext y
  rw [tensorPowMat_apply]
  have hsum :
      (∑ x : Fin m → Fin 2, (∏ i : Fin m, pauliX (y i) (x i)) * allOneVec m x) =
        ∏ i : Fin m, pauliX (y i) 1 := by
    rw [Finset.sum_eq_single (fun _ ↦ 1)]
    · simp [allOneVec_apply]
    · intro x _ hx; simp [allOneVec_apply, hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum, allZeroVec_apply]
  by_cases hy : y = fun _ ↦ 0
  · subst hy; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hz : pauliX (y i) 1 = 0 := by
      generalize y i = b at hi ⊢; fin_cases b <;> simp at hi ⊢
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

/-- General $m$-wire $\pi$-copying **K-rule** (`greenred_pi.pdf`, left): pushing $Z_1^1(\pi)$
through $X_1^m(0)$ yields $Z_\pi^{\otimes m} \circ X_1^m(0)$. -/
theorem k_rule_pi_copy_green_general (m : ℕ) :
    xSpider 1 m 0 ∘ₗ zSpider 1 1 Real.pi = tensorPowMat m pauliZ ∘ₗ xSpider 1 m 0 := by
  have hxMinus : xSpider 1 m 0 (allMinusVec 1) = allMinusVec m := by
    simpa [-xSpider_apply] using xSpider_allMinusVec (le_refl 1) m 0
  refine nQubit1_hadamard_hom_ext ?_ ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, zSpider_pi_allPlus1, hxMinus,
      xSpider_allPlusVec (le_refl 1), tensorPowMat_pauliZ_allPlus]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, zSpider_pi_allMinus1,
      xSpider_allPlusVec (le_refl 1), hxMinus, tensorPowMat_pauliZ_allMinus]

/-- General $m$-wire dual $\pi$-copying **K-rule** (`greenred_pi.pdf`, right): pushing
$X_1^1(\pi)$ through $Z_1^m(0)$ yields $X_\pi^{\otimes m} \circ Z_1^m(0)$. -/
theorem k_rule_pi_copy_red_general (m : ℕ) :
    zSpider 1 m 0 ∘ₗ xSpider 1 1 Real.pi = tensorPowMat m pauliX ∘ₗ zSpider 1 m 0 := by
  have hzOne : zSpider 1 m 0 (allOneVec 1) = allOneVec m := by
    simpa [-zSpider_apply] using zSpider_allOneVec (le_refl 1) m 0
  refine nQubit1_hom_ext ?_ ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, xSpider_pi_allZero1, hzOne,
      zSpider_allZeroVec (le_refl 1), tensorPowMat_pauliX_allZero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, xSpider_pi_allOne1,
      zSpider_allZeroVec (le_refl 1), hzOne, tensorPowMat_pauliX_allOne]

/-- Exact $\pi$-copying **K-rule**: pushing $Z_1^1(\pi)$ through $X_1^2(0)$ copies $Z_1^1(\pi)$. -/
theorem k_rule_pi_copy_green :
    xSpider 1 2 0 ∘ₗ zSpider 1 1 Real.pi =
      tensorNQubitMap (zSpider 1 1 Real.pi) (zSpider 1 1 Real.pi) ∘ₗ xSpider 1 2 0 := by
  simpa [tensorPowMat_two_pauliZ] using k_rule_pi_copy_green_general 2

/-- Dual exact $\pi$-copying **K-rule**: pushing $X_1^1(\pi)$ through $Z_1^2(0)$ copies
$X_1^1(\pi)$. -/
theorem k_rule_pi_copy_red :
    zSpider 1 2 0 ∘ₗ xSpider 1 1 Real.pi =
      tensorNQubitMap (xSpider 1 1 Real.pi) (xSpider 1 1 Real.pi) ∘ₗ zSpider 1 2 0 := by
  simpa [tensorPowMat_two_pauliX] using k_rule_pi_copy_red_general 2

/-- Two-term phase-inversion **K-rule** (`greenred_pialpha.pdf`, left):
$X_1^1(\alpha) Z_1^1(\pi) = e^{i\alpha} Z_1^1(\pi) X_1^1(-\alpha)$. -/
theorem k_rule_phase_inv_red_two (α : ℝ) :
    xSpider 1 1 α ∘ₗ zSpider 1 1 Real.pi =
      Complex.exp (Complex.I * α) • (zSpider 1 1 Real.pi ∘ₗ xSpider 1 1 (-α)) := by
  refine nQubit1_hadamard_hom_ext ?_ ?_
  · rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, zSpider_pi_allPlus1,
      xSpider_allMinusVec (le_refl 1), xSpider_allPlusVec (le_refl 1), zSpider_pi_allPlus1]
  · rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, zSpider_pi_allMinus1,
      xSpider_allPlusVec (le_refl 1), xSpider_allMinusVec (le_refl 1), map_smul,
      zSpider_pi_allMinus1, smul_smul, Complex.ofReal_neg, mul_neg, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_smul]

/-- Two-term dual phase-inversion **K-rule** (`greenred_pialpha.pdf`, right):
$Z_1^1(\alpha) X_1^1(\pi) = e^{i\alpha} X_1^1(\pi) Z_1^1(-\alpha)$. -/
theorem k_rule_phase_inv_green_two (α : ℝ) :
    zSpider 1 1 α ∘ₗ xSpider 1 1 Real.pi =
      Complex.exp (Complex.I * α) • (xSpider 1 1 Real.pi ∘ₗ zSpider 1 1 (-α)) := by
  refine nQubit1_hom_ext ?_ ?_
  · rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, xSpider_pi_allZero1,
      zSpider_allOneVec (le_refl 1), zSpider_allZeroVec (le_refl 1), xSpider_pi_allZero1]
  · rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, xSpider_pi_allOne1,
      zSpider_allZeroVec (le_refl 1), zSpider_allOneVec (le_refl 1), map_smul, xSpider_pi_allOne1,
      smul_smul, Complex.ofReal_neg, mul_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_smul]

/-- Dual phase-inversion **K-rule**: $X_1^1(\pi) Z_1^1(\alpha) X_1^1(\pi) =
e^{i\alpha} Z_1^1(-\alpha)$. -/
theorem k_rule_phase_inv_green (α : ℝ) :
    xSpider 1 1 Real.pi ∘ₗ zSpider 1 1 α ∘ₗ xSpider 1 1 Real.pi =
      Complex.exp (Complex.I * α) • zSpider 1 1 (-α) :=
  nQubit1_hom_ext
    (by simp [-zSpider_apply, -xSpider_apply, xSpider_pi_allZero1, xSpider_pi_allOne1,
          zSpider_allZeroVec (le_refl 1), zSpider_allOneVec (le_refl 1)])
    (by simp [-zSpider_apply, -xSpider_apply, xSpider_pi_allZero1, xSpider_pi_allOne1,
          zSpider_allZeroVec (le_refl 1), zSpider_allOneVec (le_refl 1), smul_smul,
          ← Complex.exp_add])
/-- Phase-inversion **K-rule**: $Z_1^1(\pi) X_1^1(\alpha) Z_1^1(\pi) =
e^{i\alpha} X_1^1(-\alpha)$. -/
theorem k_rule_phase_inv_red (α : ℝ) :
    zSpider 1 1 Real.pi ∘ₗ xSpider 1 1 α ∘ₗ zSpider 1 1 Real.pi =
      Complex.exp (Complex.I * α) • xSpider 1 1 (-α) := by
  rw [← c_rule_color_change_symm 1 1 Real.pi, ← c_rule_color_change 1 1 α,
    ← c_rule_color_change 1 1 (-α)]
  ext v : 1; have hv := congr($(k_rule_phase_inv_green α) (hadamardNQubit 1 v))
  simpa [LinearMap.coe_comp, Function.comp_apply, map_smul] using congrArg (hadamardNQubit 1) hv
/-- Injectivity of the single-qubit green phase gate $Z_\alpha$. -/
lemma qubitZPhase_injective (α : ℝ) : Function.Injective (qubitZPhase α) := by
  have hc : qubitZPhase (-α) ∘ₗ qubitZPhase α = LinearMap.id := by
    rw [← fig6_green_phase (-α), ← fig6_green_phase α]; ext w : 1
    simpa [add_neg_cancel] using congrArg qubitEquivNQubit1.symm
      congr($(s_rule_green_comp (n := 1) (m := 1) (le_refl 1) α (-α)) (qubitEquivNQubit1 w))
  exact Function.LeftInverse.injective (g := qubitZPhase (-α)) fun w ↦ by simpa using congr($hc w)
/-- Injectivity of the single-qubit red phase gate $X_\alpha$. -/
lemma qubitXPhase_injective (α : ℝ) : Function.Injective (qubitXPhase α) := by
  have hc : qubitXPhase (-α) ∘ₗ qubitXPhase α = LinearMap.id := by
    rw [← fig6_red_phase (-α), ← fig6_red_phase α]; ext w : 1
    simpa [add_neg_cancel] using congrArg qubitEquivNQubit1.symm
      congr($(s_rule_red_comp (n := 1) (m := 1) (le_refl 1) α (-α)) (qubitEquivNQubit1 w))
  exact Function.LeftInverse.injective (g := qubitXPhase (-α)) fun w ↦ by simpa using congr($hc w)

/-- Projective two-term **K-rule**: $X_\alpha Z_\pi$ and $Z_\pi X_{-\alpha}$ agree on rays. -/
theorem k_rule_phase_inv_red_two_projective (α : ℝ) (p : ℙ ℂ QubitSpace) :
    Projectivization.map (qubitXPhase α ∘ₗ qubitZPhase Real.pi)
        ((qubitXPhase_injective α).comp (qubitZPhase_injective Real.pi)) p =
      Projectivization.map (qubitZPhase Real.pi ∘ₗ qubitXPhase (-α))
        ((qubitZPhase_injective Real.pi).comp (qubitXPhase_injective (-α))) p := by
  induction p using Projectivization.ind with
  | h v _ =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨Complex.exp (Complex.I * α), ?_⟩
    simp only [← fig6_green_phase, ← fig6_red_phase]
    have hk := congr($(k_rule_phase_inv_red_two α) (qubitEquivNQubit1 v))
    simpa [LinearMap.coe_comp, Function.comp_apply, map_smul] using
      congrArg qubitEquivNQubit1.symm hk.symm

/-- Projective two-term dual **K-rule**: $Z_\alpha X_\pi$ and $X_\pi Z_{-\alpha}$ agree on
rays. -/
theorem k_rule_phase_inv_green_two_projective (α : ℝ) (p : ℙ ℂ QubitSpace) :
    Projectivization.map (qubitZPhase α ∘ₗ qubitXPhase Real.pi)
        ((qubitZPhase_injective α).comp (qubitXPhase_injective Real.pi)) p =
      Projectivization.map (qubitXPhase Real.pi ∘ₗ qubitZPhase (-α))
        ((qubitXPhase_injective Real.pi).comp (qubitZPhase_injective (-α))) p := by
  induction p using Projectivization.ind with
  | h v _ =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨Complex.exp (Complex.I * α), ?_⟩
    simp only [← fig6_green_phase, ← fig6_red_phase]
    have hk := congr($(k_rule_phase_inv_green_two α) (qubitEquivNQubit1 v))
    simpa [LinearMap.coe_comp, Function.comp_apply, map_smul] using
      congrArg qubitEquivNQubit1.symm hk.symm

/-- Projective **K-rule**: $Z_\pi X_\alpha Z_\pi$ and $X_{-\alpha}$ agree on rays. -/
theorem k_rule_phase_inv_projective (α : ℝ) (p : ℙ ℂ QubitSpace) :
    Projectivization.map (qubitZPhase Real.pi ∘ₗ qubitXPhase α ∘ₗ qubitZPhase Real.pi)
        ((qubitZPhase_injective Real.pi).comp
          ((qubitXPhase_injective α).comp (qubitZPhase_injective Real.pi))) p =
      Projectivization.map (qubitXPhase (-α)) (qubitXPhase_injective (-α)) p := by
  induction p using Projectivization.ind with
  | h v _ =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨Complex.exp (Complex.I * α), ?_⟩
    simp only [← fig6_green_phase, ← fig6_red_phase]
    have hk := congr($(k_rule_phase_inv_red α) (qubitEquivNQubit1 v))
    simpa [LinearMap.coe_comp, Function.comp_apply, map_smul] using
      congrArg qubitEquivNQubit1.symm hk.symm

/-- Counterexample at $\alpha = \frac{\pi}{2}$ refuting unit-scalar operator equality in the
two-term **(K)** rules (`greenred_pialpha.pdf`). -/
theorem k_rule_phase_inv_two_pi_div_two_counterexample :
    xSpider 1 1 (Real.pi / 2) ∘ₗ zSpider 1 1 Real.pi ≠
      zSpider 1 1 Real.pi ∘ₗ xSpider 1 1 (-(Real.pi / 2)) ∧
    zSpider 1 1 (Real.pi / 2) ∘ₗ xSpider 1 1 Real.pi ≠
      xSpider 1 1 Real.pi ∘ₗ zSpider 1 1 (-(Real.pi / 2)) := by
  constructor
  · rw [k_rule_phase_inv_red_two]; intro hEq
    have hv0 := congrArg (fun w : NQubitSpace 1 ↦ w (fun _ ↦ 0)) congr($hEq (allPlusVec 1))
    simp only [LinearMap.smul_apply, LinearMap.comp_apply,
      xSpider_allPlusVec (le_refl 1), zSpider_pi_allPlus1, PiLp.smul_apply, smul_eq_mul] at hv0
    have hm0 : allMinusVec 1 (fun _ ↦ 0) ≠ 0 := by
      rw [← qubitEquivNQubit1_ketMinus, qubitEquivNQubit1_apply, ketMinus_eq_zxDiamond_inv]
      simp [zxDiamond_ne_zero]
    have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2)) = 1 :=
      mul_right_cancel₀ hm0 (hv0.trans (one_mul _).symm)
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at hexp
    simpa using congrArg Complex.im hexp
  · rw [k_rule_phase_inv_green_two]; intro hEq
    have hv0 := congrArg (fun w : NQubitSpace 1 ↦ w (fun _ ↦ 1)) congr($hEq (allZeroVec 1))
    simp only [LinearMap.smul_apply, LinearMap.comp_apply,
      zSpider_allZeroVec (le_refl 1), xSpider_pi_allZero1, PiLp.smul_apply, smul_eq_mul] at hv0
    have ho0 : allOneVec 1 (fun _ ↦ 1) ≠ 0 := by simp [allOneVec_apply]
    have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2)) = 1 :=
      mul_right_cancel₀ ho0 (hv0.trans (one_mul _).symm)
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at hexp
    simpa using congrArg Complex.im hexp

/-- Counterexample at $\alpha = \frac{\pi}{2}$ refuting unit-scalar operator equality in **(K)**. -/
theorem k_rule_phase_inv_pi_div_two_counterexample :
    zSpider 1 1 Real.pi ∘ₗ xSpider 1 1 (Real.pi / 2) ∘ₗ zSpider 1 1 Real.pi ≠
      xSpider 1 1 (-(Real.pi / 2)) := by
  rw [k_rule_phase_inv_red]; intro hEq
  have hv0 := congrArg (fun w : NQubitSpace 1 ↦ w (fun _ ↦ 0)) congr($hEq (allPlusVec 1))
  simp only [LinearMap.smul_apply, xSpider_allPlusVec (le_refl 1), PiLp.smul_apply,
    smul_eq_mul] at hv0
  have hp0 : allPlusVec 1 (fun _ ↦ 0) ≠ 0 := by
    rw [← qubitEquivNQubit1_ketPlus, qubitEquivNQubit1_apply, ketPlus_eq_zxDiamond_inv]
    simp [zxDiamond_ne_zero]
  have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2)) = 1 :=
    mul_right_cancel₀ hp0 (hv0.trans (one_mul _).symm)
  rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at hexp
  simpa using congrArg Complex.im hexp

/-- First **D-rule** (`epsilon.pdf`, left): green unit $Z_0^1(0)$ into red counit $X_1^0(0)$
produces scalar $\lozenge = \sqrt{2}$. -/
theorem d_rule_green_red_loop :
    (xSpider 1 0 0 ∘ₗ zSpider 0 1 0) (allZeroVec 0) = zxDiamond • allZeroVec 0 := by
  apply nQubit0EquivComplex.injective
  have h1 : zSpider 0 1 0 (allZeroVec 0) = qubitEquivNQubit1 (zxDiamond • ketPlus) := by
    rw [← fig6_green_unit.2, ← fig6_green_unit.1, LinearIsometryEquiv.apply_symm_apply]
  rw [LinearMap.comp_apply, h1, map_smul, map_smul, map_smul, (fig6_red_counit ketPlus).1,
    (fig6_red_counit ketPlus).2]
  simp [inner_ket0_left, ketPlus_eq_zxDiamond_inv]

/-- Dual single-wire **D-rule**: red unit $X_0^1(0)$ into green counit $Z_1^0(0)$ produces scalar
$\lozenge = \sqrt{2}$. -/
theorem d_rule_red_green_loop :
    (zSpider 1 0 0 ∘ₗ xSpider 0 1 0) (allZeroVec 0) = zxDiamond • allZeroVec 0 := by
  apply nQubit0EquivComplex.injective
  have h1 : xSpider 0 1 0 (allZeroVec 0) = qubitEquivNQubit1 (zxDiamond • ket0) := by
    rw [← fig6_red_unit.2, ← fig6_red_unit.1, LinearIsometryEquiv.apply_symm_apply]
  rw [LinearMap.comp_apply, h1, map_smul, map_smul, map_smul, (fig6_green_counit ket0).1]
  simp [inner_add_left]

/-- Closed green vertex $Z_0^0(0)$ acts as scalar $\lozenge^2 = 2$. -/
theorem d_rule_green_empty : zSpider 0 0 0 (allZeroVec 0) = (zxDiamond ^ 2) • allZeroVec 0 := by
  rw [zxDiamond_sq, zSpider_apply, allOneVec_zero]; simp [two_smul]

/-- Closed red vertex $X_0^0(0)$ acts as scalar $\lozenge^2 = 2$. -/
theorem d_rule_red_empty : xSpider 0 0 0 (allZeroVec 0) = (zxDiamond ^ 2) • allZeroVec 0 := by
  rw [zxDiamond_sq, xSpider_apply, allPlusVec_zero, allMinusVec_zero]; simp [two_smul]

/-- Second **D-rule** (`epsilon.pdf`, middle): two-wire green loop $Z_2^0(0) \circ Z_0^2(0)$
acts as scalar $\lozenge^2 = 2$. -/
theorem d_rule_green_two_wire_loop :
    (zSpider 2 0 0 ∘ₗ zSpider 0 2 0) (allZeroVec 0) = (zxDiamond ^ 2) • allZeroVec 0 := by
  rw [s_rule_green_comp (by decide : 1 ≤ 2), add_zero, d_rule_green_empty]

/-- Third **D-rule** (`epsilon.pdf`, right): two-wire red loop $X_2^0(0) \circ X_0^2(0)$ acts as
scalar $\lozenge^2 = 2$. -/
theorem d_rule_red_two_wire_loop :
    (xSpider 2 0 0 ∘ₗ xSpider 0 2 0) (allZeroVec 0) = (zxDiamond ^ 2) • allZeroVec 0 := by
  rw [s_rule_red_comp (by decide : 1 ≤ 2), add_zero, d_rule_red_empty]

/-- Circuit simplification via **(C)** followed by **(S)** reducing the two-wire Hadamard-spider
gadget to the 1-qubit identity wire. -/
theorem fig8_circuit_simplification :
    hadamardNQubit 1 ∘ₗ zSpider 2 1 0 ∘ₗ
        tensorNQubitMap (hadamardNQubit 1 ∘ₗ xSpider 0 1 0) (hadamardNQubit 1) =
      xSpider 2 1 0 ∘ₗ
        tensorNQubitMap (xSpider 0 1 0) (LinearMap.id : NQubitSpace 1 →ₗ[ℂ] NQubitSpace 1) ∧
      xSpider 2 1 0 ∘ₗ
        tensorNQubitMap (xSpider 0 1 0) (LinearMap.id : NQubitSpace 1 →ₗ[ℂ] NQubitSpace 1) =
      LinearMap.id := by
  constructor
  · have htensor : tensorNQubitMap (hadamardNQubit 1 ∘ₗ xSpider 0 1 0) (hadamardNQubit 1) =
        hadamardNQubit 2 ∘ₗ tensorNQubitMap (xSpider 0 1 0) LinearMap.id := by
      rw [hadamardNQubit_add 1 1, tensorNQubitMap_comp, LinearMap.comp_id]
    rw [htensor, ← c_rule_color_change 2 1 0]; rfl
  · ext w : 1
    have hw : (w : NQubitSpace (0 + 1)) = tensorNQubitVec (allZeroVec 0) w := by
      ext x; simp [show splitLeft (n₁ := 0) (n₂ := 1) x = fun _ ↦ 0 from Subsingleton.elim _ _,
        show splitRight (n₁ := 0) (n₂ := 1) x = x from
          funext fun i ↦ by rw [splitRight_apply]; exact congrArg x (Fin.ext (by simp))]
    have hu : xSpider 0 1 0 (allZeroVec 0) = qubitEquivNQubit1 (qubitRedData.unit 1) := by
      rw [qubitRedData]; simp
    have hm : xSpider 2 1 0 (qubitTensorEquivNQubit2
        (qubitRedData.unit 1 ⊗ₜ[ℂ] qubitEquivNQubit1.symm w)) =
        qubitEquivNQubit1 (qubitRedData.mul
          (qubitRedData.unit 1 ⊗ₜ[ℂ] qubitEquivNQubit1.symm w)) := by rw [qubitRedData]; simp
    conv_lhs => rw [LinearMap.comp_apply, hw, tensorNQubitMap_vec, LinearMap.id_apply, hu,
      ← qubitEquivNQubit1.apply_symm_apply w, ← qubitTensorEquivNQubit2_tmul, hm,
      qubitRedData_isFAlgebra.isAlg.one_mul]
    simp

/-- Repaired circuit simplification via **(K)** followed by **(S)** (`X_1^1(α) ∘ Z_1^1(π)`). -/
theorem fig7_circuit_simplification (α : ℝ) :
    xSpider 2 1 α ∘ₗ tensorNQubitMap (zSpider 1 1 Real.pi) (zSpider 1 1 Real.pi) ∘ₗ
        xSpider 1 2 0 =
      xSpider 2 1 α ∘ₗ xSpider 1 2 0 ∘ₗ zSpider 1 1 Real.pi ∧
      xSpider 2 1 α ∘ₗ xSpider 1 2 0 ∘ₗ zSpider 1 1 Real.pi =
      xSpider 1 1 α ∘ₗ zSpider 1 1 Real.pi :=
  ⟨by rw [← k_rule_pi_copy_green],
   by rw [← LinearMap.comp_assoc, s_rule_red_comp (by decide : 1 ≤ 2) 0 α, zero_add]⟩

/-- Literal verification that the color-swapped intermediate and final two-qubit ZX diagrams
coincide, together with a counterexample on $|+\rangle$ refuting equality with the initial
circuit. -/
theorem fig7_color_swapped_rhs_counterexample (α : ℝ) :
    xSpider 2 1 α ∘ₗ tensorNQubitMap (xSpider 1 1 0) (xSpider 1 1 0) ∘ₗ
        zSpider 1 2 Real.pi =
      xSpider 2 1 α ∘ₗ zSpider 1 2 Real.pi ∧
    xSpider 2 1 α ∘ₗ zSpider 1 2 Real.pi ≠
      xSpider 2 1 α ∘ₗ tensorNQubitMap (zSpider 1 1 Real.pi) (zSpider 1 1 Real.pi) ∘ₗ
        xSpider 1 2 0 := by
  refine ⟨by rw [s_rule_red_id, tensorNQubitMap_id, LinearMap.id_comp], ?_⟩
  intro hEq
  rw [fig7_circuit_simplification α |>.1, fig7_circuit_simplification α |>.2] at hEq
  have hv := congr($hEq (allPlusVec 1))
  have hLHS : (xSpider 2 1 α ∘ₗ zSpider 1 2 Real.pi) (allPlusVec 1) = 0 := by
    rw [← c_rule_color_change 2 1 α]; simp only [LinearMap.coe_comp, Function.comp_apply]
    have hz : zSpider 1 2 Real.pi (allPlusVec 1) =
        zxDiamond⁻¹ • (allZeroVec 2 - allOneVec 2) := by
      rw [← qubitEquivNQubit1_ketPlus, ketPlus_eq_zxDiamond_inv, map_smul, map_add, map_smul,
        map_add, qubitEquivNQubit1_ket0, qubitEquivNQubit1_ket1, zSpider_allZeroVec (le_refl 1),
        zSpider_allOneVec (le_refl 1), exp_I_pi, neg_one_smul, sub_eq_add_neg]
    rw [hz, map_smul, map_sub, hadamardNQubit_allZeroVec, hadamardNQubit_allOneVec, map_smul]
    simp [zSpider_apply, show (allPlusVec 2 - allMinusVec 2) (fun _ ↦ 0) = 0 by
      simp [allPlusVec_def, allMinusVec_def],
      show (allPlusVec 2 - allMinusVec 2) (fun _ ↦ 1) = 0 by
      simp [allPlusVec_def, allMinusVec_def]]
  have hRHS : (xSpider 1 1 α ∘ₗ zSpider 1 1 Real.pi) (allPlusVec 1) =
      Complex.exp (Complex.I * α) • allMinusVec 1 := by
    rw [LinearMap.comp_apply, zSpider_pi_allPlus1, xSpider_allMinusVec (le_refl 1)]
  rw [hLHS, hRHS] at hv
  have hv0 := congrArg (fun w : NQubitSpace 1 ↦ w (fun _ ↦ 0)) hv.symm
  have hm0 : allMinusVec 1 (fun _ ↦ 0) ≠ 0 := by
    rw [← qubitEquivNQubit1_ketMinus, qubitEquivNQubit1_apply, ketMinus_eq_zxDiamond_inv]
    simp [zxDiamond_ne_zero]
  simp only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_eq_zero] at hv0
  exact hv0.elim (Complex.exp_ne_zero _) hm0

end KRulesDRulesAndExamples

end Papers.arxiv_2312_14807

end
