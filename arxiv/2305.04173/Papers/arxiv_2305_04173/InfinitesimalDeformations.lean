module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v3, https://arxiv.org/abs/2305.04173v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04173.BraidedAlgebra
public import Papers.arxiv_2305_04173.TruncatedSeries
public import Papers.arxiv_2305_04173.Cohomology2

/-!
# Infinitesimal Deformations of Braided Algebras and Cohomological Classification

This module formalizes infinitesimal deformations of associative, Yang–Baxter, $\mathrm{YI}$,
$\mathrm{IY}$, and braided algebras over $\mathbb{k}[\![\hbar]\!]/(\hbar^2)$ and proves their
classification by the second Yang–Baxter Hochschild cohomology group $H^2_{\mathrm{YBH}}(V, V)$
(Sections 3.1 and 3.4 of Masahico Saito and Emanuele Zappala, *Yang-Baxter Hochschild Cohomology*,
`arXiv:2305.04173v3`), under standard Lean axioms:

1. **Base-change extensionality and tensor-leg compatibility on `DeformMod k V n`**:
   pure-tensor extensionality (`ext1_deformMod`, `ext2_deformMod`, `ext3_deformMod`), three-fold
   base-change maps (`distribBaseChange3`, `baseChangeTrilinear`, `baseChangeThreeToTwo`,
   `baseChangeThreeEnd`), and commutation of `leg12`, `leg23`, `mul12`, `mul23` with
   `baseChangeTensorEnd` and `baseChangeBilinear` for arbitrary truncation order $n \in \mathbb{N}$.
2. **Componentwise infinitesimal deformation characterizations**:
   `infDeformMul` ($\mu + \hbar \psi$), `infDeformYB` ($R + \hbar \varphi$), ideal-inclusion
   equivalences ($\mathrm{Im}(\tilde\mu - \mu) \subseteq \hbar \tilde V$ and
   $\mathrm{Im}(\tilde R - R) \subseteq \hbar \tilde V^{\otimes 2}$), and iff characterizations
   `isAssociativeMul_infDeform_iff` (Section 3.1), `isYangBaxter_infDeform_iff` (Remark 3.5),
   `isYICond_infDeform_iff`, and `isIYCond_infDeform_iff`.
3. **Infinitesimal deformations and 2-cocycles** (Definition 3.4, Lemma 3.6, Remark 3.7):
   `InfDeformation`, `YIInfDeformation`, `IYInfDeformation`, `infDeformationOfCocycle`,
   `cocycleOfInfDeformation`, `infDeformationEquivCocycles`, `isYBHTwoCocycle_iff_infDeformation`,
   and the $\mathrm{YI}$ and $\mathrm{IY}$ analogs.
4. **Classification theorem** (Theorem 3.8):
   `InfDeformationHom`, `InfDeformationEquiv`, `InfDeformationSetoid`, `InfDeformationClass`,
   and the canonical bijection
   `infDeformationClassEquivH2YBH : InfDeformationClass A ≃ H2YBH A.mul A.yb`
   sending the trivial deformation class to $0$.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 3.1 (lines 565–595): `isAssociativeMul_infDeform_iff`
- `YBHoch_arXiv_v3.tex`, Section 3.4:
  - Definition 3.4: `InfDeformation`, `YIInfDeformation`,
    `IYInfDeformation`, `InfDeformationHom`, `InfDeformationEquiv`,
    `deformBilinearEquiv_zero_eq_iff_sub_mem_hbar`, `deformTensorEndEquiv_zero_eq_iff_sub_mem_hbar`
  - Remark 3.5 (lines 845–865): `isYangBaxter_infDeform_iff`
  - Lemma 3.6: `isYICond_infDeform_iff`, `isIYCond_infDeform_iff`,
    `infDeformationOfCocycle`, `cocycleOfInfDeformation`, `isYBHTwoCocycle_iff_infDeformation`
  - Remark 3.7 (lines 900–904): `yiInfDeformationOfCocycle`, `isYICocycle_iff_yiInfDeformation`,
    `iyInfDeformationOfCocycle`, `isIYCocycle_iff_iyInfDeformation`
  - Theorem 3.8: `InfDeformationSetoid`, `InfDeformationClass`,
    `infDeformationClassEquivH2YBH`

## Formalization Notes

- In the proof of Lemma 3.6 (`YBHoch_arXiv_v3.tex`, lines 878–897), the subscript labels
  $\delta^2_{\mathrm{YI}}$ and $\delta^2_{\mathrm{IY}}$ follow the swapped convention of
  Section 3.3 (documented in `Cohomology2.lean`). Here `d2YI` and `d2IY` match Equations
  `\eqref{eqn:YI}` and `\eqref{eqn:IY}` consistently.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section DeformModTensorLegs

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Extensionality for `TruncSeries k n`-linear maps out of `DeformMod k V n` on basis-like
generators `1 ⊗ₜ[k] x`. -/
theorem ext1_deformMod {n : ℕ} [AddCommMonoid W] [Module (TruncSeries k n) W]
    {f g : DeformMod k V n →ₗ[TruncSeries k n] W}
    (h : ∀ x : V, f ((1 : TruncSeries k n) ⊗ₜ[k] x) = g ((1 : TruncSeries k n) ⊗ₜ[k] x)) :
    f = g := by
  refine LinearMap.ext fun u ↦ ?_
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r x =>
    have hr : r ⊗ₜ[k] x = r • ((1 : TruncSeries k n) ⊗ₜ[k] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, h x]

/-- Extensionality for `TruncSeries k n`-linear maps out of
`T2 (TruncSeries k n) (DeformMod k V n)` on pure generators `(1 ⊗ₜ[k] x) ⊗ₜ (1 ⊗ₜ[k] y)`. -/
theorem ext2_deformMod {n : ℕ} [AddCommMonoid W] [Module (TruncSeries k n) W]
    {f g : T2 (TruncSeries k n) (DeformMod k V n) →ₗ[TruncSeries k n] W}
    (h : ∀ x y : V,
      f (((1 : TruncSeries k n) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k n] ((1 : TruncSeries k n) ⊗ₜ[k] y)) =
      g (((1 : TruncSeries k n) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k n] ((1 : TruncSeries k n) ⊗ₜ[k] y))) :
    f = g := by
  apply TensorProduct.ext'
  intro u v
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul r x =>
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul s y =>
      have hr : r ⊗ₜ[k] x = r • ((1 : TruncSeries k n) ⊗ₜ[k] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hs : s ⊗ₜ[k] y = s • ((1 : TruncSeries k n) ⊗ₜ[k] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, hs, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      simp only [map_smul, h x y]

/-- Extensionality for `TruncSeries k n`-linear maps out of
`T3 (TruncSeries k n) (DeformMod k V n)` on pure generators
`((1 ⊗ₜ[k] x) ⊗ₜ (1 ⊗ₜ[k] y)) ⊗ₜ (1 ⊗ₜ[k] z)`. -/
theorem ext3_deformMod {n : ℕ} [AddCommMonoid W] [Module (TruncSeries k n) W]
    {f g : T3 (TruncSeries k n) (DeformMod k V n) →ₗ[TruncSeries k n] W}
    (h : ∀ x y z : V,
      f ((((1 : TruncSeries k n) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k n]
          ((1 : TruncSeries k n) ⊗ₜ[k] y)) ⊗ₜ[TruncSeries k n]
          ((1 : TruncSeries k n) ⊗ₜ[k] z)) =
      g ((((1 : TruncSeries k n) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k n]
          ((1 : TruncSeries k n) ⊗ₜ[k] y)) ⊗ₜ[TruncSeries k n]
          ((1 : TruncSeries k n) ⊗ₜ[k] z))) :
    f = g := by
  apply TensorProduct.ext_threefold
  intro u v w
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul r x =>
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, ha, hb]
    | tmul s y =>
      induction w using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul t z =>
        have hr : r ⊗ₜ[k] x = r • ((1 : TruncSeries k n) ⊗ₜ[k] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hs : s ⊗ₜ[k] y = s • ((1 : TruncSeries k n) ⊗ₜ[k] y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have ht : t ⊗ₜ[k] z = t • ((1 : TruncSeries k n) ⊗ₜ[k] z) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hr, hs, ht, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
        simp only [map_smul, h x y z]

variable (k V) in
/-- Canonical `TruncSeries k n`-linear equivalence identifying `TruncSeries k n ⊗[k] T3 k V` with
`T3 (TruncSeries k n) (DeformMod k V n)`. -/
noncomputable def distribBaseChange3 (n : ℕ) :
    TruncSeries k n ⊗[k] T3 k V ≃ₗ[TruncSeries k n] T3 (TruncSeries k n) (DeformMod k V n) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) (V ⊗[k] V) V).trans
    (LinearEquiv.rTensor (DeformMod k V n)
      (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V))

@[simp]
theorem distribBaseChange3_one_tmul {n : ℕ} (x y z : V) :
    distribBaseChange3 k V n ((1 : TruncSeries k n) ⊗ₜ[k] ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      (((1 : TruncSeries k n) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k n]
        ((1 : TruncSeries k n) ⊗ₜ[k] y)) ⊗ₜ[TruncSeries k n]
        ((1 : TruncSeries k n) ⊗ₜ[k] z) := by
  simp [distribBaseChange3]

@[simp]
theorem distribBaseChange3_symm_one_tmul {n : ℕ} (x y z : V) :
    (distribBaseChange3 k V n).symm
      ((((1 : TruncSeries k n) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k n]
        ((1 : TruncSeries k n) ⊗ₜ[k] y)) ⊗ₜ[TruncSeries k n]
        ((1 : TruncSeries k n) ⊗ₜ[k] z)) =
      (1 : TruncSeries k n) ⊗ₜ[k] ((x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
  rw [← distribBaseChange3_one_tmul, LinearEquiv.symm_apply_apply]

/-- Base change of a `3`-to-`1` map `T3 k V →ₗ[k] V` to `DeformMod k V n`. -/
noncomputable def baseChangeTrilinear {n : ℕ} (γ : T3 k V →ₗ[k] V) :
    T3 (TruncSeries k n) (DeformMod k V n) →ₗ[TruncSeries k n] DeformMod k V n :=
  (γ.baseChange (TruncSeries k n)).comp (distribBaseChange3 k V n).symm.toLinearMap

/-- Base change of a `3`-to-`2` map `T3 k V →ₗ[k] T2 k V` to `DeformMod k V n`. -/
noncomputable def baseChangeThreeToTwo {n : ℕ} (α : T3 k V →ₗ[k] T2 k V) :
    T3 (TruncSeries k n) (DeformMod k V n) →ₗ[TruncSeries k n]
      T2 (TruncSeries k n) (DeformMod k V n) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V).toLinearMap.comp
    ((α.baseChange (TruncSeries k n)).comp (distribBaseChange3 k V n).symm.toLinearMap)

/-- Base change of a `3`-to-`3` endomorphism `T3 k V →ₗ[k] T3 k V` to `DeformMod k V n`. -/
noncomputable def baseChangeThreeEnd {n : ℕ} (β : T3 k V →ₗ[k] T3 k V) :
    T3 (TruncSeries k n) (DeformMod k V n) →ₗ[TruncSeries k n]
      T3 (TruncSeries k n) (DeformMod k V n) :=
  (distribBaseChange3 k V n).toLinearMap.comp
    ((β.baseChange (TruncSeries k n)).comp (distribBaseChange3 k V n).symm.toLinearMap)

@[simp]
theorem baseChangeTrilinear_add {n : ℕ} (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    baseChangeTrilinear (n := n) (γ₁ + γ₂) =
      baseChangeTrilinear γ₁ + baseChangeTrilinear γ₂ := by
  simp [baseChangeTrilinear, LinearMap.add_comp]

@[simp]
theorem baseChangeThreeToTwo_add {n : ℕ} (α₁ α₂ : T3 k V →ₗ[k] T2 k V) :
    baseChangeThreeToTwo (n := n) (α₁ + α₂) =
      baseChangeThreeToTwo α₁ + baseChangeThreeToTwo α₂ := by
  simp [baseChangeThreeToTwo, LinearMap.add_comp, LinearMap.comp_add]

@[simp]
theorem baseChangeThreeEnd_add {n : ℕ} (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    baseChangeThreeEnd (n := n) (β₁ + β₂) =
      baseChangeThreeEnd β₁ + baseChangeThreeEnd β₂ := by
  simp [baseChangeThreeEnd, LinearMap.add_comp, LinearMap.comp_add]

theorem baseChangeThreeEnd_comp {n : ℕ} (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    baseChangeThreeEnd (n := n) (β₁ ∘ₗ β₂) =
      baseChangeThreeEnd β₁ ∘ₗ baseChangeThreeEnd β₂ := by
  ext x
  simp [baseChangeThreeEnd, LinearMap.baseChange_comp]

theorem baseChangeThreeToTwo_comp_baseChangeThreeEnd {n : ℕ}
    (α : T3 k V →ₗ[k] T2 k V) (β : T3 k V →ₗ[k] T3 k V) :
    baseChangeThreeToTwo (n := n) (α ∘ₗ β) =
      baseChangeThreeToTwo α ∘ₗ baseChangeThreeEnd β := by
  ext x
  simp [baseChangeThreeToTwo, baseChangeThreeEnd, LinearMap.baseChange_comp]

theorem baseChangeTensorEnd_comp_baseChangeThreeToTwo {n : ℕ}
    (R : T2 k V →ₗ[k] T2 k V) (α : T3 k V →ₗ[k] T2 k V) :
    baseChangeTensorEnd (n := n) R ∘ₗ baseChangeThreeToTwo α =
      baseChangeThreeToTwo (R ∘ₗ α) := by
  apply ext3_deformMod
  intro x y z
  simp only [LinearMap.comp_apply, baseChangeThreeToTwo, LinearEquiv.coe_coe,
    distribBaseChange3_symm_one_tmul, LinearMap.baseChange_tmul]
  induction α ((x ⊗ₜ[k] y) ⊗ₜ[k] z) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

theorem baseChangeBilinear_comp_baseChangeThreeToTwo {n : ℕ}
    (μ : T2 k V →ₗ[k] V) (α : T3 k V →ₗ[k] T2 k V) :
    baseChangeBilinear (n := n) μ ∘ₗ baseChangeThreeToTwo α =
      baseChangeTrilinear (μ ∘ₗ α) := by
  apply ext3_deformMod
  intro x y z
  simp only [LinearMap.comp_apply, baseChangeThreeToTwo, baseChangeTrilinear, LinearEquiv.coe_coe,
    distribBaseChange3_symm_one_tmul, LinearMap.baseChange_tmul]
  induction α ((x ⊗ₜ[k] y) ⊗ₜ[k] z) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

/-- Base-change compatibility of `leg12` with `baseChangeTensorEnd`. -/
@[simp]
theorem leg12_baseChangeTensorEnd {n : ℕ} (R : T2 k V →ₗ[k] T2 k V) :
    leg12 (baseChangeTensorEnd (n := n) R) = baseChangeThreeEnd (leg12 R) := by
  apply ext3_deformMod
  intro x y z
  simp only [leg12_tmul, baseChangeTensorEnd_tmul, one_mul, baseChangeThreeEnd,
    LinearMap.comp_apply, LinearEquiv.coe_coe, distribBaseChange3_symm_one_tmul,
    LinearMap.baseChange_tmul]
  induction R (x ⊗ₜ[k] y) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]

/-- Base-change compatibility of `leg23` with `baseChangeTensorEnd`. -/
@[simp]
theorem leg23_baseChangeTensorEnd {n : ℕ} (R : T2 k V →ₗ[k] T2 k V) :
    leg23 (baseChangeTensorEnd (n := n) R) = baseChangeThreeEnd (leg23 R) := by
  apply ext3_deformMod
  intro x y z
  simp only [leg23_tmul, baseChangeTensorEnd_tmul, one_mul, baseChangeThreeEnd,
    LinearMap.comp_apply, LinearEquiv.coe_coe, distribBaseChange3_symm_one_tmul,
    LinearMap.baseChange_tmul]
  induction R (y ⊗ₜ[k] z) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

/-- Base-change compatibility of `mul12` with `baseChangeBilinear`. -/
@[simp]
theorem mul12_baseChangeBilinear {n : ℕ} (μ : T2 k V →ₗ[k] V) :
    mul12 (baseChangeBilinear (n := n) μ) = baseChangeThreeToTwo (mul12 μ) := by
  apply ext3_deformMod
  intro x y z
  simp [baseChangeThreeToTwo]

/-- Base-change compatibility of `mul23` with `baseChangeBilinear`. -/
@[simp]
theorem mul23_baseChangeBilinear {n : ℕ} (μ : T2 k V →ₗ[k] V) :
    mul23 (baseChangeBilinear (n := n) μ) = baseChangeThreeToTwo (mul23 μ) := by
  apply ext3_deformMod
  intro x y z
  simp [baseChangeThreeToTwo]

/-- Compatibility of `TensorProduct.map` with `LinearMap.baseChange` on `DeformMod k V n`. -/
theorem tensorMap_baseChange {n : ℕ} (f g : V →ₗ[k] V) :
    TensorProduct.map (f.baseChange (TruncSeries k n)) (g.baseChange (TruncSeries k n)) =
      baseChangeTensorEnd (n := n) (TensorProduct.map f g) := by
  apply ext2_deformMod
  intro x y
  simp

/-- Compatibility of `LinearMap.baseChange` with `baseChangeBilinear` on `DeformMod k V n`. -/
theorem baseChange_comp_baseChangeBilinear {n : ℕ} (f : V →ₗ[k] V) (μ : T2 k V →ₗ[k] V) :
    f.baseChange (TruncSeries k n) ∘ₗ baseChangeBilinear (n := n) μ =
      baseChangeBilinear (n := n) (f ∘ₗ μ) := by
  apply ext2_deformMod
  intro x y
  simp

end DeformModTensorLegs

section FirstOrderCalculus

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- In `TruncSeries k 1`, the square of `hbar k 1` vanishes. -/
@[simp]
theorem hbar_one_mul_hbar_one : hbar k 1 * hbar k 1 = 0 := by
  rw [← sq]
  exact hbar_pow_succ

private theorem comp_add_hbar_smul {M₁ M₂ M₃ : Type*}
    [AddCommMonoid M₁] [Module (TruncSeries k 1) M₁]
    [AddCommMonoid M₂] [Module (TruncSeries k 1) M₂]
    [AddCommMonoid M₃] [Module (TruncSeries k 1) M₃]
    (A₀ A₁ : M₂ →ₗ[TruncSeries k 1] M₃) (B₀ B₁ : M₁ →ₗ[TruncSeries k 1] M₂) :
    (A₀ + hbar k 1 • A₁) ∘ₗ (B₀ + hbar k 1 • B₁) =
      A₀ ∘ₗ B₀ + hbar k 1 • (A₀ ∘ₗ B₁ + A₁ ∘ₗ B₀) := by
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, hbar_one_mul_hbar_one, zero_smul, add_zero, smul_add]
  ac_rfl

private theorem comp3_add_hbar_smul {M₁ M₂ M₃ M₄ : Type*}
    [AddCommMonoid M₁] [Module (TruncSeries k 1) M₁]
    [AddCommMonoid M₂] [Module (TruncSeries k 1) M₂]
    [AddCommMonoid M₃] [Module (TruncSeries k 1) M₃]
    [AddCommMonoid M₄] [Module (TruncSeries k 1) M₄]
    (A₀ A₁ : M₃ →ₗ[TruncSeries k 1] M₄)
    (B₀ B₁ : M₂ →ₗ[TruncSeries k 1] M₃)
    (C₀ C₁ : M₁ →ₗ[TruncSeries k 1] M₂) :
    (A₀ + hbar k 1 • A₁) ∘ₗ (B₀ + hbar k 1 • B₁) ∘ₗ (C₀ + hbar k 1 • C₁) =
      A₀ ∘ₗ B₀ ∘ₗ C₀ +
        hbar k 1 • (A₀ ∘ₗ B₀ ∘ₗ C₁ + A₀ ∘ₗ B₁ ∘ₗ C₀ + A₁ ∘ₗ B₀ ∘ₗ C₀) := by
  rw [comp_add_hbar_smul, comp_add_hbar_smul]
  simp only [LinearMap.comp_add, smul_add]

private theorem deformHomEquiv_one_hbar_smul {U W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (f : U →ₗ[k] W) (i : Fin 2) :
    deformHomEquiv 1 (hbar k 1 • f.baseChange (TruncSeries k 1)) i =
      if (i : ℕ) = 1 then f else 0 := by
  ext u
  simp only [deformHomEquiv_apply_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, deformModEquiv_tmul, coeff_hbar]
  split_ifs <;> simp

private theorem baseChange_add_hbar_smul_eq_iff {U W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (F₀ F₁ G₀ G₁ : U →ₗ[k] W) :
    F₀.baseChange (TruncSeries k 1) + hbar k 1 • F₁.baseChange (TruncSeries k 1) =
      G₀.baseChange (TruncSeries k 1) + hbar k 1 • G₁.baseChange (TruncSeries k 1) ↔
        F₀ = G₀ ∧ F₁ = G₁ := by
  constructor
  · intro h
    have h0 := congr_arg (fun H ↦ deformHomEquiv 1 H 0) h
    have h1 := congr_arg (fun H ↦ deformHomEquiv 1 H 1) h
    exact ⟨by simpa [Pi.add_apply, deformHomEquiv_one_hbar_smul] using h0,
      by simpa [Pi.add_apply, deformHomEquiv_one_hbar_smul] using h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem baseChangeTrilinear_add_hbar_smul_eq_iff
    (F₀ F₁ G₀ G₁ : T3 k V →ₗ[k] V) :
    baseChangeTrilinear (n := 1) F₀ + hbar k 1 • baseChangeTrilinear (n := 1) F₁ =
      baseChangeTrilinear (n := 1) G₀ + hbar k 1 • baseChangeTrilinear (n := 1) G₁ ↔
        F₀ = G₀ ∧ F₁ = G₁ := by
  rw [← baseChange_add_hbar_smul_eq_iff]
  constructor
  · intro h
    refine LinearMap.ext fun x ↦ ?_
    simpa [baseChangeTrilinear] using LinearMap.congr_fun h (distribBaseChange3 k V 1 x)
  · intro h
    have h' := congr_arg (· ∘ₗ (distribBaseChange3 k V 1).symm.toLinearMap) h
    simpa only [baseChangeTrilinear, LinearMap.add_comp, LinearMap.smul_comp] using h'

private theorem baseChangeThreeToTwo_add_hbar_smul_eq_iff
    (F₀ F₁ G₀ G₁ : T3 k V →ₗ[k] T2 k V) :
    baseChangeThreeToTwo (n := 1) F₀ + hbar k 1 • baseChangeThreeToTwo (n := 1) F₁ =
      baseChangeThreeToTwo (n := 1) G₀ + hbar k 1 • baseChangeThreeToTwo (n := 1) G₁ ↔
        F₀ = G₀ ∧ F₁ = G₁ := by
  rw [← baseChange_add_hbar_smul_eq_iff]
  let e₂ := TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k 1) V V
  let e₃ := distribBaseChange3 k V 1
  constructor
  · intro h
    refine LinearMap.ext fun x ↦ e₂.injective ?_
    simpa [baseChangeThreeToTwo, e₂, e₃] using LinearMap.congr_fun h (e₃ x)
  · intro h
    have h' := congr_arg (fun H ↦ e₂.toLinearMap ∘ₗ H ∘ₗ e₃.symm.toLinearMap) h
    simpa only [baseChangeThreeToTwo, e₂, e₃, LinearMap.comp_add, LinearMap.add_comp,
      LinearMap.comp_smul, LinearMap.smul_comp] using h'

private theorem baseChangeThreeEnd_add_hbar_smul_eq_iff
    (F₀ F₁ G₀ G₁ : T3 k V →ₗ[k] T3 k V) :
    baseChangeThreeEnd (n := 1) F₀ + hbar k 1 • baseChangeThreeEnd (n := 1) F₁ =
      baseChangeThreeEnd (n := 1) G₀ + hbar k 1 • baseChangeThreeEnd (n := 1) G₁ ↔
        F₀ = G₀ ∧ F₁ = G₁ := by
  rw [← baseChange_add_hbar_smul_eq_iff]
  let e₃ := distribBaseChange3 k V 1
  constructor
  · intro h
    refine LinearMap.ext fun x ↦ e₃.injective ?_
    simpa [baseChangeThreeEnd, e₃] using LinearMap.congr_fun h (e₃ x)
  · intro h
    have h' := congr_arg (fun H ↦ e₃.toLinearMap ∘ₗ H ∘ₗ e₃.symm.toLinearMap) h
    simpa only [baseChangeThreeEnd, e₃, LinearMap.comp_add, LinearMap.add_comp,
      LinearMap.comp_smul, LinearMap.smul_comp] using h'

/-- First-order deformed multiplication $\tilde\mu = \mu + \hbar \psi$ on `DeformMod k V 1`. -/
noncomputable def infDeformMul (μ ψ : T2 k V →ₗ[k] V) :
    T2 (TruncSeries k 1) (DeformMod k V 1) →ₗ[TruncSeries k 1] DeformMod k V 1 :=
  baseChangeBilinear μ + hbar k 1 • baseChangeBilinear ψ

/-- First-order deformed Yang–Baxter operator $\tilde R = R + \hbar \varphi$ on
`DeformMod k V 1`. -/
noncomputable def infDeformYB (R φ : T2 k V →ₗ[k] T2 k V) :
    T2 (TruncSeries k 1) (DeformMod k V 1) →ₗ[TruncSeries k 1]
      T2 (TruncSeries k 1) (DeformMod k V 1) :=
  baseChangeTensorEnd R + hbar k 1 • baseChangeTensorEnd φ

@[simp]
theorem infDeformMul_zero_right (μ : T2 k V →ₗ[k] V) :
    infDeformMul μ 0 = baseChangeBilinear μ := by
  simp [infDeformMul]

@[simp]
theorem infDeformYB_zero_right (R : T2 k V →ₗ[k] T2 k V) :
    infDeformYB R 0 = baseChangeTensorEnd R := by
  simp [infDeformYB]

@[simp]
theorem deformBilinearEquiv_infDeformMul_zero (μ ψ : T2 k V →ₗ[k] V) :
    deformBilinearEquiv (infDeformMul μ ψ) 0 = μ := by
  simp [infDeformMul]

@[simp]
theorem deformBilinearEquiv_infDeformMul_one (μ ψ : T2 k V →ₗ[k] V) :
    deformBilinearEquiv (infDeformMul μ ψ) 1 = ψ := by
  simp [infDeformMul]

@[simp]
theorem deformTensorEndEquiv_infDeformYB_zero (R φ : T2 k V →ₗ[k] T2 k V) :
    deformTensorEndEquiv (infDeformYB R φ) 0 = R := by
  simp [infDeformYB]

@[simp]
theorem deformTensorEndEquiv_infDeformYB_one (R φ : T2 k V →ₗ[k] T2 k V) :
    deformTensorEndEquiv (infDeformYB R φ) 1 = φ := by
  simp [infDeformYB]

theorem infDeformMul_eq_iff (μ₁ ψ₁ μ₂ ψ₂ : T2 k V →ₗ[k] V) :
    infDeformMul μ₁ ψ₁ = infDeformMul μ₂ ψ₂ ↔ μ₁ = μ₂ ∧ ψ₁ = ψ₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun M ↦ deformBilinearEquiv M 0) h,
      by simpa using congr_arg (fun M ↦ deformBilinearEquiv M 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem infDeformYB_eq_iff (R₁ φ₁ R₂ φ₂ : T2 k V →ₗ[k] T2 k V) :
    infDeformYB R₁ φ₁ = infDeformYB R₂ φ₂ ↔ R₁ = R₂ ∧ φ₁ = φ₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun Φ ↦ deformTensorEndEquiv Φ 0) h,
      by simpa using congr_arg (fun Φ ↦ deformTensorEndEquiv Φ 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Composition of first-order deformed multiplication and Yang–Baxter operator:
$(\mu + \hbar \psi) \circ (R + \hbar \varphi) =
\mu \circ R + \hbar (\mu \circ \varphi + \psi \circ R)$ in `DeformMod k V 1`. -/
theorem infDeformMul_comp_infDeformYB (μ ψ : T2 k V →ₗ[k] V) (R φ : T2 k V →ₗ[k] T2 k V) :
    infDeformMul μ ψ ∘ₗ infDeformYB R φ = infDeformMul (μ ∘ₗ R) (μ ∘ₗ φ + ψ ∘ₗ R) := by
  rw [infDeformMul, infDeformYB, comp_add_hbar_smul,
    baseChangeBilinear_comp_baseChangeTensorEnd,
    baseChangeBilinear_comp_baseChangeTensorEnd,
    baseChangeBilinear_comp_baseChangeTensorEnd,
    ← baseChangeBilinear_add]
  rfl

/-- An element of `DeformMod k V 1` has vanishing degree-zero component if and only if it lies
in $\hbar \cdot \mathrm{DeformMod}\,k\,V\,1$. -/
theorem deformModEquiv_zero_eq_zero_iff_exists_hbar_smul {U : Type*}
    [AddCommGroup U] [Module k U] (x : DeformMod k U 1) :
    deformModEquiv k U 1 x 0 = 0 ↔ ∃ w : DeformMod k U 1, x = hbar k 1 • w := by
  constructor
  · intro hx
    refine ⟨(1 : TruncSeries k 1) ⊗ₜ[k] deformModEquiv k U 1 x 1, ?_⟩
    conv_lhs => rw [deformMod_eq_sum x, Fin.sum_univ_two]
    rw [Fin.val_zero, pow_zero, hx, TensorProduct.tmul_zero, zero_add, Fin.val_one, pow_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rintro ⟨w, rfl⟩
    have hw := deformMod_eq_sum w
    rw [Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one] at hw
    rw [hw, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      smul_eq_mul, hbar_one_mul_hbar_one, TensorProduct.zero_tmul, add_zero]
    simp

/-- Equivalence between degree-zero compatibility `deformBilinearEquiv M 0 = μ` and existence
of a first-order Hochschild perturbation `M = infDeformMul μ ψ`. -/
theorem deformBilinearEquiv_zero_eq_iff_exists_infDeformMul
    (M : T2 (TruncSeries k 1) (DeformMod k V 1) →ₗ[TruncSeries k 1] DeformMod k V 1)
    (μ : T2 k V →ₗ[k] V) :
    deformBilinearEquiv M 0 = μ ↔ ∃ ψ : T2 k V →ₗ[k] V, M = infDeformMul μ ψ := by
  constructor
  · intro h0
    refine ⟨deformBilinearEquiv M 1, ?_⟩
    have hM := (deformBilinearEquiv (k := k) (V := V) (n := 1)).symm_apply_apply M
    rw [deformBilinearEquiv_symm_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, h0] at hM
    exact hM.symm
  · rintro ⟨ψ, rfl⟩
    exact deformBilinearEquiv_infDeformMul_zero μ ψ

/-- Equivalence between `deformBilinearEquiv M 0 = μ` and the ideal-inclusion condition
$\mathrm{Im}(M - \mu) \subseteq \hbar \tilde V$ of Definition 3.4. -/
theorem deformBilinearEquiv_zero_eq_iff_sub_mem_hbar
    (M : T2 (TruncSeries k 1) (DeformMod k V 1) →ₗ[TruncSeries k 1] DeformMod k V 1)
    (μ : T2 k V →ₗ[k] V) :
    deformBilinearEquiv M 0 = μ ↔
      ∀ z : T2 (TruncSeries k 1) (DeformMod k V 1),
        ∃ w : DeformMod k V 1, (M - baseChangeBilinear (n := 1) μ) z = hbar k 1 • w := by
  rw [deformBilinearEquiv_zero_eq_iff_exists_infDeformMul]
  constructor
  · rintro ⟨ψ, rfl⟩ z
    exact ⟨baseChangeBilinear (n := 1) ψ z, by simp [infDeformMul]⟩
  · intro h
    refine ⟨deformBilinearEquiv M 1, ?_⟩
    have h0 : deformBilinearEquiv M 0 = μ := by
      rw [← sub_eq_zero]
      apply ext2
      intro u v
      have hsub : (deformBilinearEquiv M 0 - μ) (u ⊗ₜ[k] v) =
          deformModEquiv k V 1 ((M - baseChangeBilinear (n := 1) μ)
            (((1 : TruncSeries k 1) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k 1]
              ((1 : TruncSeries k 1) ⊗ₜ[k] v))) 0 := by
        have hμ : deformBilinearEquiv (baseChangeBilinear (n := 1) μ) 0 = μ := by simp
        conv_lhs => rw [← hμ]
        rw [← Pi.sub_apply (deformBilinearEquiv M)
          (deformBilinearEquiv (baseChangeBilinear (n := 1) μ)) 0, ← map_sub,
          deformBilinearEquiv_apply_tmul]
      rw [hsub, LinearMap.zero_apply, deformModEquiv_zero_eq_zero_iff_exists_hbar_smul]
      exact h _
    have hM := (deformBilinearEquiv (k := k) (V := V) (n := 1)).symm_apply_apply M
    rw [deformBilinearEquiv_symm_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, h0] at hM
    exact hM.symm

/-- Equivalence between degree-zero compatibility `deformTensorEndEquiv R' 0 = R` and existence
of a first-order Yang–Baxter perturbation `R' = infDeformYB R φ`. -/
theorem deformTensorEndEquiv_zero_eq_iff_exists_infDeformYB
    (R' : T2 (TruncSeries k 1) (DeformMod k V 1) →ₗ[TruncSeries k 1]
      T2 (TruncSeries k 1) (DeformMod k V 1))
    (R : T2 k V →ₗ[k] T2 k V) :
    deformTensorEndEquiv R' 0 = R ↔ ∃ φ : T2 k V →ₗ[k] T2 k V, R' = infDeformYB R φ := by
  constructor
  · intro h0
    refine ⟨deformTensorEndEquiv R' 1, ?_⟩
    have hR := (deformTensorEndEquiv (k := k) (V := V) (n := 1)).symm_apply_apply R'
    rw [deformTensorEndEquiv_symm_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, h0] at hR
    exact hR.symm
  · rintro ⟨φ, rfl⟩
    exact deformTensorEndEquiv_infDeformYB_zero R φ

/-- Equivalence between `deformTensorEndEquiv R' 0 = R` and the ideal-inclusion condition
$\mathrm{Im}(R' - R) \subseteq \hbar \tilde V^{\otimes 2}$ of Definition 3.4. -/
theorem deformTensorEndEquiv_zero_eq_iff_sub_mem_hbar
    (R' : T2 (TruncSeries k 1) (DeformMod k V 1) →ₗ[TruncSeries k 1]
      T2 (TruncSeries k 1) (DeformMod k V 1))
    (R : T2 k V →ₗ[k] T2 k V) :
    deformTensorEndEquiv R' 0 = R ↔
      ∀ z : T2 (TruncSeries k 1) (DeformMod k V 1),
        ∃ w : T2 (TruncSeries k 1) (DeformMod k V 1),
          R' z = baseChangeTensorEnd (n := 1) R z + hbar k 1 • w := by
  rw [deformTensorEndEquiv_zero_eq_iff_exists_infDeformYB]
  constructor
  · rintro ⟨φ, rfl⟩ z
    exact ⟨baseChangeTensorEnd (n := 1) φ z, rfl⟩
  · intro h
    refine ⟨deformTensorEndEquiv R' 1, ?_⟩
    have h0 : deformTensorEndEquiv R' 0 = R := by
      apply ext2
      intro u v
      let e₂ := TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k 1) V V
      obtain ⟨w, hw⟩ :=
        h (((1 : TruncSeries k 1) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k 1] ((1 : TruncSeries k 1) ⊗ₜ[k] v))
      have hw0 : deformModEquiv k (V ⊗[k] V) 1 (hbar k 1 • e₂.symm w) 0 = 0 :=
        (deformModEquiv_zero_eq_zero_iff_exists_hbar_smul _).mpr ⟨e₂.symm w, rfl⟩
      have hR0 : deformModEquiv k (V ⊗[k] V) 1
          (e₂.symm (baseChangeTensorEnd (n := 1) R
            (((1 : TruncSeries k 1) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k 1]
              ((1 : TruncSeries k 1) ⊗ₜ[k] v)))) 0 = R (u ⊗ₜ[k] v) := by
        simp [e₂]
      rw [deformTensorEndEquiv_apply_tmul]
      change deformModEquiv k (V ⊗[k] V) 1 (e₂.symm _) 0 = R (u ⊗ₜ[k] v)
      rw [hw, map_add, map_smul, map_add, Pi.add_apply, hR0, hw0, add_zero]
    have hR := (deformTensorEndEquiv (k := k) (V := V) (n := 1)).symm_apply_apply R'
    rw [deformTensorEndEquiv_symm_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, h0] at hR
    exact hR.symm

/-- Equivalence between `deformEndEquiv F 0 = LinearMap.id` and `F = id + ħ f` on
`DeformMod k V 1`. -/
theorem deformEndEquiv_zero_eq_id_iff_exists
    (F : DeformMod k V 1 →ₗ[TruncSeries k 1] DeformMod k V 1) :
    deformEndEquiv F 0 = LinearMap.id ↔
      ∃ f : V →ₗ[k] V, F = LinearMap.id + hbar k 1 • f.baseChange (TruncSeries k 1) := by
  have hid : (LinearMap.id : V →ₗ[k] V).baseChange (TruncSeries k 1) = LinearMap.id := by
    apply ext1_deformMod
    intro x
    simp
  constructor
  · intro h0
    refine ⟨deformEndEquiv F 1, ?_⟩
    have hF := (deformEndEquiv (k := k) (V := V)).symm_apply_apply F
    rw [deformEndEquiv_symm_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, h0, hid] at hF
    exact hF.symm
  · rintro ⟨f, rfl⟩
    rw [← hid, map_add, Pi.add_apply, deformEndEquiv_baseChange, deformEndEquiv_hbar_smul]
    simp

/-- Section 3.1: for an associative multiplication $\mu$, the first-order perturbation
$\mu + \hbar \psi$ is associative if and only if $\delta^2_{\mathrm{H}}(\psi) = 0$. -/
theorem isAssociativeMul_infDeform_iff {μ : T2 k V →ₗ[k] V} (hμ : IsAssociativeMul μ)
    (ψ : T2 k V →ₗ[k] V) :
    IsAssociativeMul (infDeformMul μ ψ) ↔ d2H μ ψ = 0 := by
  rw [isAssociativeMul_iff, infDeformMul, mul12_add, mul12_smul, mul12_baseChangeBilinear,
    mul12_baseChangeBilinear, mul23_add, mul23_smul, mul23_baseChangeBilinear,
    mul23_baseChangeBilinear, comp_add_hbar_smul, comp_add_hbar_smul]
  simp only [baseChangeBilinear_comp_baseChangeThreeToTwo, ← baseChangeTrilinear_add]
  rw [baseChangeTrilinear_add_hbar_smul_eq_iff, d2H_def]
  constructor
  · rintro ⟨_, h1⟩
    rw [h1]
    abel
  · intro h
    refine ⟨hμ, ?_⟩
    have h' : μ ∘ₗ mul12 ψ + ψ ∘ₗ mul12 μ - (μ ∘ₗ mul23 ψ + ψ ∘ₗ mul23 μ) = 0 := by
      rw [← h]
      abel
    exact sub_eq_zero.mp h'

/-- Remark 3.5: for a Yang–Baxter operator $R$, the first-order perturbation $R + \hbar \varphi$
satisfies the Yang–Baxter equation if and only if $\delta^2_{\mathrm{YB}}(\varphi) = 0$. -/
theorem isYangBaxter_infDeform_iff {R : T2 k V →ₗ[k] T2 k V} (hR : IsYangBaxter R)
    (φ : T2 k V →ₗ[k] T2 k V) :
    IsYangBaxter (infDeformYB R φ) ↔ d2YB R φ = 0 := by
  rw [isYangBaxter_iff, infDeformYB, leg12_add, leg12_smul, leg12_baseChangeTensorEnd,
    leg12_baseChangeTensorEnd, leg23_add, leg23_smul, leg23_baseChangeTensorEnd,
    leg23_baseChangeTensorEnd, comp3_add_hbar_smul, comp3_add_hbar_smul]
  simp only [← baseChangeThreeEnd_comp, ← baseChangeThreeEnd_add]
  rw [baseChangeThreeEnd_add_hbar_smul_eq_iff, d2YB_def]
  constructor
  · rintro ⟨_, h1⟩
    rw [h1]
    abel
  · intro h
    refine ⟨hR, ?_⟩
    have h' : (leg12 R ∘ₗ leg23 R ∘ₗ leg12 φ + leg12 R ∘ₗ leg23 φ ∘ₗ leg12 R +
        leg12 φ ∘ₗ leg23 R ∘ₗ leg12 R) -
        (leg23 R ∘ₗ leg12 R ∘ₗ leg23 φ + leg23 R ∘ₗ leg12 φ ∘ₗ leg23 R +
          leg23 φ ∘ₗ leg12 R ∘ₗ leg23 R) = 0 := by
      rw [← h]
      abel
    exact sub_eq_zero.mp h'

/-- First-order characterization of the $\mathrm{YI}$ compatibility condition: for $(\mu, R)$
satisfying `IsYICond μ R`, the deformed pair $(\mu + \hbar \psi, R + \hbar \varphi)$ satisfies
`IsYICond` if and only if $\delta^2_{\mathrm{YI}}(\varphi, \psi) = 0$. -/
theorem isYICond_infDeform_iff {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hYI : IsYICond μ R) (φ : T2 k V →ₗ[k] T2 k V) (ψ : T2 k V →ₗ[k] V) :
    IsYICond (infDeformMul μ ψ) (infDeformYB R φ) ↔ d2YI μ R ⟨φ, ψ⟩ = 0 := by
  rw [isYICond_iff, infDeformMul, infDeformYB, mul12_add, mul12_smul, mul12_baseChangeBilinear,
    mul12_baseChangeBilinear, mul23_add, mul23_smul, mul23_baseChangeBilinear,
    mul23_baseChangeBilinear, leg12_add, leg12_smul, leg12_baseChangeTensorEnd,
    leg12_baseChangeTensorEnd, leg23_add, leg23_smul, leg23_baseChangeTensorEnd,
    leg23_baseChangeTensorEnd, comp3_add_hbar_smul, comp_add_hbar_smul]
  simp only [← baseChangeThreeEnd_comp, ← baseChangeThreeToTwo_comp_baseChangeThreeEnd,
    baseChangeTensorEnd_comp_baseChangeThreeToTwo, ← baseChangeThreeToTwo_add]
  rw [baseChangeThreeToTwo_add_hbar_smul_eq_iff, d2YI_mk]
  constructor
  · rintro ⟨_, h1⟩
    have h2 : mul12 ψ ∘ₗ leg23 R ∘ₗ leg12 R + mul12 μ ∘ₗ leg23 φ ∘ₗ leg12 R +
        mul12 μ ∘ₗ leg23 R ∘ₗ leg12 φ = R ∘ₗ mul23 ψ + φ ∘ₗ mul23 μ := by
      rw [← h1]
      abel
    rw [sub_sub, sub_eq_zero]
    exact h2
  · intro h
    refine ⟨hYI, ?_⟩
    have h' : (mul12 μ ∘ₗ leg23 R ∘ₗ leg12 φ + mul12 μ ∘ₗ leg23 φ ∘ₗ leg12 R +
        mul12 ψ ∘ₗ leg23 R ∘ₗ leg12 R) - (R ∘ₗ mul23 ψ + φ ∘ₗ mul23 μ) = 0 := by
      rw [← h]
      abel
    exact sub_eq_zero.mp h'

/-- First-order characterization of the $\mathrm{IY}$ compatibility condition: for $(\mu, R)$
satisfying `IsIYCond μ R`, the deformed pair $(\mu + \hbar \psi, R + \hbar \varphi)$ satisfies
`IsIYCond` if and only if $\delta^2_{\mathrm{IY}}(\varphi, \psi) = 0$. -/
theorem isIYCond_infDeform_iff {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hIY : IsIYCond μ R) (φ : T2 k V →ₗ[k] T2 k V) (ψ : T2 k V →ₗ[k] V) :
    IsIYCond (infDeformMul μ ψ) (infDeformYB R φ) ↔ d2IY μ R ⟨φ, ψ⟩ = 0 := by
  rw [isIYCond_iff, infDeformMul, infDeformYB, mul12_add, mul12_smul, mul12_baseChangeBilinear,
    mul12_baseChangeBilinear, mul23_add, mul23_smul, mul23_baseChangeBilinear,
    mul23_baseChangeBilinear, leg12_add, leg12_smul, leg12_baseChangeTensorEnd,
    leg12_baseChangeTensorEnd, leg23_add, leg23_smul, leg23_baseChangeTensorEnd,
    leg23_baseChangeTensorEnd, comp3_add_hbar_smul, comp_add_hbar_smul]
  simp only [← baseChangeThreeEnd_comp, ← baseChangeThreeToTwo_comp_baseChangeThreeEnd,
    baseChangeTensorEnd_comp_baseChangeThreeToTwo, ← baseChangeThreeToTwo_add]
  rw [baseChangeThreeToTwo_add_hbar_smul_eq_iff, d2IY_mk]
  constructor
  · rintro ⟨_, h1⟩
    have h2 : mul23 ψ ∘ₗ leg12 R ∘ₗ leg23 R + mul23 μ ∘ₗ leg12 φ ∘ₗ leg23 R +
        mul23 μ ∘ₗ leg12 R ∘ₗ leg23 φ = R ∘ₗ mul12 ψ + φ ∘ₗ mul12 μ := by
      rw [← h1]
      abel
    rw [sub_sub, sub_eq_zero]
    exact h2
  · intro h
    refine ⟨hIY, ?_⟩
    have h' : (mul23 μ ∘ₗ leg12 R ∘ₗ leg23 φ + mul23 μ ∘ₗ leg12 φ ∘ₗ leg23 R +
        mul23 ψ ∘ₗ leg12 R ∘ₗ leg23 R) - (R ∘ₗ mul12 ψ + φ ∘ₗ mul12 μ) = 0 := by
      rw [← h]
      abel
    exact sub_eq_zero.mp h'

end FirstOrderCalculus

section InfinitesimalDeformations

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Definition 3.4: an infinitesimal deformation of a braided algebra $A = (V, \mu, R)$ over
`TruncSeries k 1` on `DeformMod k V 1`. -/
structure InfDeformation (A : BraidedAlgebra k V) where
  /-- The deformed braided algebra structure on `DeformMod k V 1`. -/
  toBraidedAlgebra : BraidedAlgebra (TruncSeries k 1) (DeformMod k V 1)
  /-- Degree-zero multiplication coincides with `A.mul`. -/
  mul_zero : deformBilinearEquiv toBraidedAlgebra.mul 0 = A.mul
  /-- Degree-zero Yang–Baxter operator coincides with `A.yb`. -/
  yb_zero : deformTensorEndEquiv toBraidedAlgebra.yb 0 = A.yb

/-- Remark 3.7: an infinitesimal deformation of a $\mathrm{YI}$-algebra $A = (V, \mu, R)$. -/
structure YIInfDeformation (A : YIAlgebra k V) where
  /-- The deformed $\mathrm{YI}$-algebra structure on `DeformMod k V 1`. -/
  toYIAlgebra : YIAlgebra (TruncSeries k 1) (DeformMod k V 1)
  /-- Degree-zero multiplication coincides with `A.mul`. -/
  mul_zero : deformBilinearEquiv toYIAlgebra.mul 0 = A.mul
  /-- Degree-zero Yang–Baxter operator coincides with `A.yb`. -/
  yb_zero : deformTensorEndEquiv toYIAlgebra.yb 0 = A.yb

/-- Remark 3.7: an infinitesimal deformation of an $\mathrm{IY}$-algebra $A = (V, \mu, R)$. -/
structure IYInfDeformation (A : IYAlgebra k V) where
  /-- The deformed $\mathrm{IY}$-algebra structure on `DeformMod k V 1`. -/
  toIYAlgebra : IYAlgebra (TruncSeries k 1) (DeformMod k V 1)
  /-- Degree-zero multiplication coincides with `A.mul`. -/
  mul_zero : deformBilinearEquiv toIYAlgebra.mul 0 = A.mul
  /-- Degree-zero Yang–Baxter operator coincides with `A.yb`. -/
  yb_zero : deformTensorEndEquiv toIYAlgebra.yb 0 = A.yb

@[ext]
theorem InfDeformation.ext {A : BraidedAlgebra k V} {D₁ D₂ : InfDeformation A}
    (hmul : D₁.toBraidedAlgebra.mul = D₂.toBraidedAlgebra.mul)
    (hyb : D₁.toBraidedAlgebra.yb = D₂.toBraidedAlgebra.yb) : D₁ = D₂ := by
  have hybInv : D₁.toBraidedAlgebra.ybInv = D₂.toBraidedAlgebra.ybInv := by
    calc D₁.toBraidedAlgebra.ybInv
        = D₁.toBraidedAlgebra.ybInv ∘ₗ LinearMap.id := (LinearMap.comp_id _).symm
      _ = D₁.toBraidedAlgebra.ybInv ∘ₗ (D₂.toBraidedAlgebra.yb ∘ₗ D₂.toBraidedAlgebra.ybInv) := by
          rw [D₂.toBraidedAlgebra.yb_comp_ybInv]
      _ = (D₁.toBraidedAlgebra.ybInv ∘ₗ D₁.toBraidedAlgebra.yb) ∘ₗ D₂.toBraidedAlgebra.ybInv := by
          rw [← hyb, LinearMap.comp_assoc]
      _ = D₂.toBraidedAlgebra.ybInv := by
          rw [D₁.toBraidedAlgebra.ybInv_comp_yb, LinearMap.id_comp]
  cases D₁
  cases D₂
  congr
  exact BraidedAlgebra.ext hmul hyb hybInv

@[ext]
theorem YIInfDeformation.ext {A : YIAlgebra k V} {D₁ D₂ : YIInfDeformation A}
    (hmul : D₁.toYIAlgebra.mul = D₂.toYIAlgebra.mul)
    (hyb : D₁.toYIAlgebra.yb = D₂.toYIAlgebra.yb) : D₁ = D₂ := by
  have hybInv : D₁.toYIAlgebra.ybInv = D₂.toYIAlgebra.ybInv := by
    calc D₁.toYIAlgebra.ybInv
        = D₁.toYIAlgebra.ybInv ∘ₗ (D₂.toYIAlgebra.yb ∘ₗ D₂.toYIAlgebra.ybInv) := by
          rw [D₂.toYIAlgebra.yb_comp_ybInv, LinearMap.comp_id]
      _ = (D₁.toYIAlgebra.ybInv ∘ₗ D₁.toYIAlgebra.yb) ∘ₗ D₂.toYIAlgebra.ybInv := by
          rw [← hyb, LinearMap.comp_assoc]
      _ = D₂.toYIAlgebra.ybInv := by
          rw [D₁.toYIAlgebra.ybInv_comp_yb, LinearMap.id_comp]
  cases D₁
  cases D₂
  congr
  exact YIAlgebra.ext hmul hyb hybInv

@[ext]
theorem IYInfDeformation.ext {A : IYAlgebra k V} {D₁ D₂ : IYInfDeformation A}
    (hmul : D₁.toIYAlgebra.mul = D₂.toIYAlgebra.mul)
    (hyb : D₁.toIYAlgebra.yb = D₂.toIYAlgebra.yb) : D₁ = D₂ := by
  have hybInv : D₁.toIYAlgebra.ybInv = D₂.toIYAlgebra.ybInv := by
    calc D₁.toIYAlgebra.ybInv
        = D₁.toIYAlgebra.ybInv ∘ₗ (D₂.toIYAlgebra.yb ∘ₗ D₂.toIYAlgebra.ybInv) := by
          rw [D₂.toIYAlgebra.yb_comp_ybInv, LinearMap.comp_id]
      _ = (D₁.toIYAlgebra.ybInv ∘ₗ D₁.toIYAlgebra.yb) ∘ₗ D₂.toIYAlgebra.ybInv := by
          rw [← hyb, LinearMap.comp_assoc]
      _ = D₂.toIYAlgebra.ybInv := by
          rw [D₁.toIYAlgebra.ybInv_comp_yb, LinearMap.id_comp]
  cases D₁
  cases D₂
  congr
  exact IYAlgebra.ext hmul hyb hybInv

/-- Lemma 3.6 (forward construction): build an `InfDeformation A` from a Yang–Baxter Hochschild
2-cocycle $c = (\varphi, \psi)$. -/
noncomputable def infDeformationOfCocycle (A : BraidedAlgebra k V) (c : YBHTwoCochain k V)
    (hc : IsYBHTwoCocycle A.mul A.yb c) : InfDeformation A := by
  rw [isYBHTwoCocycle_iff_components] at hc
  let RAut := deformTensorAutOfEquiv A.ybEquiv ![c.yb]
  have hRAut : RAut.toLinearMap = infDeformYB A.yb c.yb :=
    deformTensorAutOfEquiv_one_toLinearMap A.ybEquiv c.yb
  refine
    { toBraidedAlgebra :=
        { mul := infDeformMul A.mul c.mul
          yb := infDeformYB A.yb c.yb
          ybInv := RAut.symm.toLinearMap
          yb_comp_ybInv := by rw [← hRAut]; exact RAut.comp_symm
          ybInv_comp_yb := by rw [← hRAut]; exact RAut.symm_comp
          mul_assoc := (isAssociativeMul_infDeform_iff A.mul_assoc c.mul).mpr hc.2.2.2
          yb_eq := (isYangBaxter_infDeform_iff A.yb_eq c.yb).mpr hc.1
          yi_cond := (isYICond_infDeform_iff A.yi_cond c.yb c.mul).mpr hc.2.1
          iy_cond := (isIYCond_infDeform_iff A.iy_cond c.yb c.mul).mpr hc.2.2.1 }
      mul_zero := deformBilinearEquiv_infDeformMul_zero A.mul c.mul
      yb_zero := deformTensorEndEquiv_infDeformYB_zero A.yb c.yb }

@[simp]
theorem infDeformationOfCocycle_mul (A : BraidedAlgebra k V) (c : YBHTwoCochain k V)
    (hc : IsYBHTwoCocycle A.mul A.yb c) :
    (infDeformationOfCocycle A c hc).toBraidedAlgebra.mul = infDeformMul A.mul c.mul :=
  rfl

@[simp]
theorem infDeformationOfCocycle_yb (A : BraidedAlgebra k V) (c : YBHTwoCochain k V)
    (hc : IsYBHTwoCocycle A.mul A.yb c) :
    (infDeformationOfCocycle A c hc).toBraidedAlgebra.yb = infDeformYB A.yb c.yb :=
  rfl

/-- Underlying first-order 2-cochain $(\varphi, \psi)$ of an infinitesimal deformation $D$. -/
noncomputable def cochainOfInfDeformation (A : BraidedAlgebra k V) (D : InfDeformation A) :
    YBHTwoCochain k V :=
  ⟨deformTensorEndEquiv D.toBraidedAlgebra.yb 1, deformBilinearEquiv D.toBraidedAlgebra.mul 1⟩

@[simp]
theorem cochainOfInfDeformation_yb (A : BraidedAlgebra k V) (D : InfDeformation A) :
    (cochainOfInfDeformation A D).yb = deformTensorEndEquiv D.toBraidedAlgebra.yb 1 :=
  rfl

@[simp]
theorem cochainOfInfDeformation_mul (A : BraidedAlgebra k V) (D : InfDeformation A) :
    (cochainOfInfDeformation A D).mul = deformBilinearEquiv D.toBraidedAlgebra.mul 1 :=
  rfl

theorem InfDeformation.mul_eq_infDeformMul (A : BraidedAlgebra k V) (D : InfDeformation A) :
    D.toBraidedAlgebra.mul = infDeformMul A.mul (cochainOfInfDeformation A D).mul := by
  have hM := (deformBilinearEquiv (k := k) (V := V) (n := 1)).symm_apply_apply
    D.toBraidedAlgebra.mul
  rw [deformBilinearEquiv_symm_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, D.mul_zero] at hM
  exact hM.symm

theorem InfDeformation.yb_eq_infDeformYB (A : BraidedAlgebra k V) (D : InfDeformation A) :
    D.toBraidedAlgebra.yb = infDeformYB A.yb (cochainOfInfDeformation A D).yb := by
  have hR := (deformTensorEndEquiv (k := k) (V := V) (n := 1)).symm_apply_apply
    D.toBraidedAlgebra.yb
  rw [deformTensorEndEquiv_symm_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, D.yb_zero] at hR
  exact hR.symm

/-- Lemma 3.6 (converse): the degree-one components of any infinitesimal deformation of $A$
form a Yang–Baxter Hochschild 2-cocycle. -/
theorem isYBHTwoCocycle_cochainOfInfDeformation (A : BraidedAlgebra k V) (D : InfDeformation A) :
    IsYBHTwoCocycle A.mul A.yb (cochainOfInfDeformation A D) := by
  rw [isYBHTwoCocycle_iff_components]
  have hmul := D.mul_eq_infDeformMul A
  have hyb := D.yb_eq_infDeformYB A
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isYangBaxter_infDeform_iff A.yb_eq _).mp (hyb ▸ D.toBraidedAlgebra.yb_eq)
  · exact (isYICond_infDeform_iff A.yi_cond _ _).mp
      (hmul ▸ hyb ▸ D.toBraidedAlgebra.yi_cond)
  · exact (isIYCond_infDeform_iff A.iy_cond _ _).mp
      (hmul ▸ hyb ▸ D.toBraidedAlgebra.iy_cond)
  · exact (isAssociativeMul_infDeform_iff A.mul_assoc _).mp
      (hmul ▸ D.toBraidedAlgebra.mul_assoc)

/-- Extract the Yang–Baxter Hochschild 2-cocycle subtype element associated to an infinitesimal
deformation. -/
noncomputable def cocycleOfInfDeformation (A : BraidedAlgebra k V) (D : InfDeformation A) :
    ybhTwoCocycles A.mul A.yb :=
  ⟨cochainOfInfDeformation A D, isYBHTwoCocycle_cochainOfInfDeformation A D⟩

@[simp]
theorem coe_cocycleOfInfDeformation (A : BraidedAlgebra k V) (D : InfDeformation A) :
    (cocycleOfInfDeformation A D : YBHTwoCochain k V) = cochainOfInfDeformation A D :=
  rfl

/-- Canonical bijection between infinitesimal deformations of $A$ and Yang–Baxter Hochschild
2-cocycles $Z^2_{\mathrm{YBH}}(V, V)$. -/
noncomputable def infDeformationEquivCocycles (A : BraidedAlgebra k V) :
    InfDeformation A ≃ ybhTwoCocycles A.mul A.yb where
  toFun := cocycleOfInfDeformation A
  invFun c := infDeformationOfCocycle A c.1 ((mem_ybhTwoCocycles_iff A.mul A.yb c.1).mp c.2)
  left_inv D := by
    apply InfDeformation.ext
    · exact (D.mul_eq_infDeformMul A).symm
    · exact (D.yb_eq_infDeformYB A).symm
  right_inv c := by
    dsimp only
    apply Subtype.ext
    apply YBHTwoCochain.ext <;> simp

/-- Lemma 3.6: $(\mu + \hbar \psi, R + \hbar \varphi)$ defines an
infinitesimal braided algebra deformation of $A = (V, \mu, R)$ if and only if
$\delta^2_{\mathrm{YBH}}(\varphi, \psi) = 0$. -/
theorem isYBHTwoCocycle_iff_infDeformation (A : BraidedAlgebra k V) (c : YBHTwoCochain k V) :
    IsYBHTwoCocycle A.mul A.yb c ↔
      ∃ D : InfDeformation A,
        D.toBraidedAlgebra.mul = infDeformMul A.mul c.mul ∧
          D.toBraidedAlgebra.yb = infDeformYB A.yb c.yb := by
  constructor
  · intro hc
    exact ⟨infDeformationOfCocycle A c hc, rfl, rfl⟩
  · rintro ⟨D, hmul, hyb⟩
    have hc : cochainOfInfDeformation A D = c := by
      apply YBHTwoCochain.ext <;> simp [hmul, hyb]
    rw [← hc]
    exact isYBHTwoCocycle_cochainOfInfDeformation A D

/-- The trivial (undeformed) infinitesimal deformation of $A$, obtained by base change. -/
noncomputable def trivialInfDeformation (A : BraidedAlgebra k V) : InfDeformation A :=
  infDeformationOfCocycle A 0 ((isYBHTwoCocycle_iff A.mul A.yb 0).mpr (map_zero (d2YBH A.mul A.yb)))

@[simp]
theorem trivialInfDeformation_mul (A : BraidedAlgebra k V) :
    (trivialInfDeformation A).toBraidedAlgebra.mul = baseChangeBilinear A.mul := by
  simp [trivialInfDeformation]

@[simp]
theorem trivialInfDeformation_yb (A : BraidedAlgebra k V) :
    (trivialInfDeformation A).toBraidedAlgebra.yb = baseChangeTensorEnd A.yb := by
  simp [trivialInfDeformation]

@[simp]
theorem cocycleOfInfDeformation_trivial (A : BraidedAlgebra k V) :
    cocycleOfInfDeformation A (trivialInfDeformation A) = 0 := by
  apply Subtype.ext
  apply YBHTwoCochain.ext <;> simp [trivialInfDeformation]

/-- Remark 3.7 ($\mathrm{YI}$ construction): build a `YIInfDeformation A` from a 2-cochain $c$
satisfying $\delta^2_{\mathrm{YB}}(\varphi) = 0$, $\delta^2_{\mathrm{YI}}(\varphi, \psi) = 0$,
and $\delta^2_{\mathrm{H}}(\psi) = 0$. -/
noncomputable def yiInfDeformationOfCocycle (A : YIAlgebra k V) (c : YBHTwoCochain k V)
    (hYB : d2YB A.yb c.yb = 0) (hYI : d2YI A.mul A.yb c = 0) (hH : d2H A.mul c.mul = 0) :
    YIInfDeformation A := by
  let REquiv : T2 k V ≃ₗ[k] T2 k V :=
    LinearEquiv.ofLinearMap A.yb A.ybInv A.yb_comp_ybInv A.ybInv_comp_yb
  let RAut := deformTensorAutOfEquiv REquiv ![c.yb]
  have hRAut : RAut.toLinearMap = infDeformYB A.yb c.yb :=
    deformTensorAutOfEquiv_one_toLinearMap REquiv c.yb
  refine
    { toYIAlgebra :=
        { mul := infDeformMul A.mul c.mul
          yb := infDeformYB A.yb c.yb
          ybInv := RAut.symm.toLinearMap
          yb_comp_ybInv := by rw [← hRAut]; exact RAut.comp_symm
          ybInv_comp_yb := by rw [← hRAut]; exact RAut.symm_comp
          mul_assoc := (isAssociativeMul_infDeform_iff A.mul_assoc c.mul).mpr hH
          yb_eq := (isYangBaxter_infDeform_iff A.yb_eq c.yb).mpr hYB
          yi_cond := (isYICond_infDeform_iff A.yi_cond c.yb c.mul).mpr hYI }
      mul_zero := deformBilinearEquiv_infDeformMul_zero A.mul c.mul
      yb_zero := deformTensorEndEquiv_infDeformYB_zero A.yb c.yb }

/-- Remark 3.7 ($\mathrm{YI}$ characterization): $(\mu + \hbar \psi, R + \hbar \varphi)$ defines
an infinitesimal $\mathrm{YI}$-algebra deformation of $A$ if and only if
$\delta^2_{\mathrm{YB}}(\varphi) = 0$, $\delta^2_{\mathrm{YI}}(\varphi, \psi) = 0$, and
$\delta^2_{\mathrm{H}}(\psi) = 0$. -/
theorem isYICocycle_iff_yiInfDeformation (A : YIAlgebra k V) (c : YBHTwoCochain k V) :
    (d2YB A.yb c.yb = 0 ∧ d2YI A.mul A.yb c = 0 ∧ d2H A.mul c.mul = 0) ↔
      ∃ D : YIInfDeformation A,
        D.toYIAlgebra.mul = infDeformMul A.mul c.mul ∧
          D.toYIAlgebra.yb = infDeformYB A.yb c.yb := by
  constructor
  · rintro ⟨hYB, hYI, hH⟩
    exact ⟨yiInfDeformationOfCocycle A c hYB hYI hH, rfl, rfl⟩
  · rintro ⟨D, hmul, hyb⟩
    exact ⟨(isYangBaxter_infDeform_iff A.yb_eq c.yb).mp (hyb ▸ D.toYIAlgebra.yb_eq),
      (isYICond_infDeform_iff A.yi_cond c.yb c.mul).mp (hmul ▸ hyb ▸ D.toYIAlgebra.yi_cond),
      (isAssociativeMul_infDeform_iff A.mul_assoc c.mul).mp (hmul ▸ D.toYIAlgebra.mul_assoc)⟩

/-- Remark 3.7 ($\mathrm{IY}$ construction): build an `IYInfDeformation A` from a 2-cochain $c$
satisfying $\delta^2_{\mathrm{YB}}(\varphi) = 0$, $\delta^2_{\mathrm{IY}}(\varphi, \psi) = 0$,
and $\delta^2_{\mathrm{H}}(\psi) = 0$. -/
noncomputable def iyInfDeformationOfCocycle (A : IYAlgebra k V) (c : YBHTwoCochain k V)
    (hYB : d2YB A.yb c.yb = 0) (hIY : d2IY A.mul A.yb c = 0) (hH : d2H A.mul c.mul = 0) :
    IYInfDeformation A := by
  let REquiv : T2 k V ≃ₗ[k] T2 k V :=
    LinearEquiv.ofLinearMap A.yb A.ybInv A.yb_comp_ybInv A.ybInv_comp_yb
  let RAut := deformTensorAutOfEquiv REquiv ![c.yb]
  have hRAut : RAut.toLinearMap = infDeformYB A.yb c.yb :=
    deformTensorAutOfEquiv_one_toLinearMap REquiv c.yb
  refine
    { toIYAlgebra :=
        { mul := infDeformMul A.mul c.mul
          yb := infDeformYB A.yb c.yb
          ybInv := RAut.symm.toLinearMap
          yb_comp_ybInv := by rw [← hRAut]; exact RAut.comp_symm
          ybInv_comp_yb := by rw [← hRAut]; exact RAut.symm_comp
          mul_assoc := (isAssociativeMul_infDeform_iff A.mul_assoc c.mul).mpr hH
          yb_eq := (isYangBaxter_infDeform_iff A.yb_eq c.yb).mpr hYB
          iy_cond := (isIYCond_infDeform_iff A.iy_cond c.yb c.mul).mpr hIY }
      mul_zero := deformBilinearEquiv_infDeformMul_zero A.mul c.mul
      yb_zero := deformTensorEndEquiv_infDeformYB_zero A.yb c.yb }

/-- Remark 3.7 ($\mathrm{IY}$ characterization): $(\mu + \hbar \psi, R + \hbar \varphi)$ defines
an infinitesimal $\mathrm{IY}$-algebra deformation of $A$ if and only if
$\delta^2_{\mathrm{YB}}(\varphi) = 0$, $\delta^2_{\mathrm{IY}}(\varphi, \psi) = 0$, and
$\delta^2_{\mathrm{H}}(\psi) = 0$. -/
theorem isIYCocycle_iff_iyInfDeformation (A : IYAlgebra k V) (c : YBHTwoCochain k V) :
    (d2YB A.yb c.yb = 0 ∧ d2IY A.mul A.yb c = 0 ∧ d2H A.mul c.mul = 0) ↔
      ∃ D : IYInfDeformation A,
        D.toIYAlgebra.mul = infDeformMul A.mul c.mul ∧
          D.toIYAlgebra.yb = infDeformYB A.yb c.yb := by
  constructor
  · rintro ⟨hYB, hIY, hH⟩
    exact ⟨iyInfDeformationOfCocycle A c hYB hIY hH, rfl, rfl⟩
  · rintro ⟨D, hmul, hyb⟩
    exact ⟨(isYangBaxter_infDeform_iff A.yb_eq c.yb).mp (hyb ▸ D.toIYAlgebra.yb_eq),
      (isIYCond_infDeform_iff A.iy_cond c.yb c.mul).mp (hmul ▸ hyb ▸ D.toIYAlgebra.iy_cond),
      (isAssociativeMul_infDeform_iff A.mul_assoc c.mul).mp (hmul ▸ D.toIYAlgebra.mul_assoc)⟩

end InfinitesimalDeformations

section ClassificationTheorem

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Definition 3.4: a homomorphism of infinitesimal deformations $D_1 \to D_2$ of $A$, i.e., a
braided algebra homomorphism over `TruncSeries k 1` whose degree-zero component is
$\mathbb{1}_V$. -/
structure InfDeformationHom {A : BraidedAlgebra k V} (D₁ D₂ : InfDeformation A)
    extends BraidedAlgHom D₁.toBraidedAlgebra D₂.toBraidedAlgebra where
  /-- Degree-zero reduction on $V$ is the identity map. -/
  zero_eq_id : deformEndEquiv toLinearMap 0 = LinearMap.id

/-- Definition 3.4: an isomorphism (equivalence) of infinitesimal deformations $D_1 \simeq D_2$
of $A$, i.e., a braided algebra isomorphism over `TruncSeries k 1` whose degree-zero component is
$\mathbb{1}_V$. -/
structure InfDeformationEquiv {A : BraidedAlgebra k V} (D₁ D₂ : InfDeformation A)
    extends BraidedAlgEquiv D₁.toBraidedAlgebra D₂.toBraidedAlgebra where
  /-- Degree-zero reduction on $V$ is the identity map. -/
  zero_eq_id : deformEndEquiv toLinearEquiv.toLinearMap 0 = LinearMap.id

namespace InfDeformationEquiv

variable {A : BraidedAlgebra k V} {D₁ D₂ D₃ : InfDeformation A}

/-- Identity isomorphism of an infinitesimal deformation. -/
noncomputable def refl (D : InfDeformation A) : InfDeformationEquiv D D where
  toBraidedAlgEquiv := BraidedAlgEquiv.refl D.toBraidedAlgebra
  zero_eq_id := by
    rw [deformEndEquiv_zero_eq_id_iff_exists]
    exact ⟨0, by ext x; simp⟩

/-- Inverse of an isomorphism of infinitesimal deformations. -/
noncomputable def symm (e : InfDeformationEquiv D₁ D₂) : InfDeformationEquiv D₂ D₁ where
  toBraidedAlgEquiv := e.toBraidedAlgEquiv.symm
  zero_eq_id := by
    obtain ⟨f, hf⟩ := (deformEndEquiv_zero_eq_id_iff_exists e.toLinearEquiv.toLinearMap).mp
      e.zero_eq_id
    have hAut : e.toLinearEquiv = deformAutOfEquiv (LinearEquiv.refl k V) ![f] := by
      apply LinearEquiv.toLinearMap_injective
      rw [hf, toLinearMap_deformAutOfEquiv, Fin.sum_univ_one, Fin.val_zero, pow_one]
      have hid : (LinearEquiv.refl k V).toLinearMap.baseChange (TruncSeries k 1) =
          LinearMap.id := by
        apply ext1_deformMod
        intro x
        simp
      rw [hid]
      rfl
    rw [deformEndEquiv_zero_eq_id_iff_exists]
    refine ⟨-f, ?_⟩
    change e.toLinearEquiv.symm.toLinearMap = _
    rw [hAut, deformAutOfEquiv_one_symm_toLinearMap, LinearMap.baseChange_neg]
    apply ext1_deformMod
    intro x
    simp [sub_eq_add_neg]

/-- Composition of isomorphisms of infinitesimal deformations. -/
noncomputable def trans (e₁ : InfDeformationEquiv D₁ D₂) (e₂ : InfDeformationEquiv D₂ D₃) :
    InfDeformationEquiv D₁ D₃ where
  toBraidedAlgEquiv := e₁.toBraidedAlgEquiv.trans e₂.toBraidedAlgEquiv
  zero_eq_id := by
    obtain ⟨f₁, hf₁⟩ := (deformEndEquiv_zero_eq_id_iff_exists e₁.toLinearEquiv.toLinearMap).mp
      e₁.zero_eq_id
    obtain ⟨f₂, hf₂⟩ := (deformEndEquiv_zero_eq_id_iff_exists e₂.toLinearEquiv.toLinearMap).mp
      e₂.zero_eq_id
    rw [deformEndEquiv_zero_eq_id_iff_exists]
    refine ⟨f₁ + f₂, ?_⟩
    have hcomp : (e₁.toBraidedAlgEquiv.trans e₂.toBraidedAlgEquiv).toLinearEquiv.toLinearMap =
        e₂.toLinearEquiv.toLinearMap ∘ₗ e₁.toLinearEquiv.toLinearMap := rfl
    rw [hcomp, hf₁, hf₂, comp_add_hbar_smul, LinearMap.baseChange_add]
    apply ext1_deformMod
    intro x
    simp

end InfDeformationEquiv

/-- Every homomorphism of infinitesimal deformations is automatically invertible and upgrades to
an isomorphism of infinitesimal deformations. -/
noncomputable def InfDeformationHom.toEquiv {A : BraidedAlgebra k V} {D₁ D₂ : InfDeformation A}
    (φ : InfDeformationHom D₁ D₂) : InfDeformationEquiv D₁ D₂ :=
  have hbij : Function.Bijective φ.toBraidedAlgHom := by
    obtain ⟨f, hf⟩ := (deformEndEquiv_zero_eq_id_iff_exists φ.toLinearMap).mp φ.zero_eq_id
    let aut := deformAutOfEquiv (LinearEquiv.refl k V) ![f]
    have haut : φ.toLinearMap = aut.toLinearMap := by
      rw [hf, toLinearMap_deformAutOfEquiv, Fin.sum_univ_one, Fin.val_zero, pow_one]
      have hid : (LinearEquiv.refl k V).toLinearMap.baseChange (TruncSeries k 1) =
          LinearMap.id := by
        apply ext1_deformMod
        intro x
        simp
      rw [hid]
      rfl
    change Function.Bijective φ.toLinearMap
    rw [haut]
    exact aut.bijective
  { toBraidedAlgEquiv := BraidedAlgEquiv.ofBijective φ.toBraidedAlgHom hbij
    zero_eq_id := φ.zero_eq_id }

/-- Equivalence relation on `InfDeformation A` given by existence of an `InfDeformationEquiv`. -/
def InfDeformation.Rel {A : BraidedAlgebra k V} (D₁ D₂ : InfDeformation A) : Prop :=
  Nonempty (InfDeformationEquiv D₁ D₂)

theorem InfDeformation.equivalence_rel (A : BraidedAlgebra k V) :
    Equivalence (@InfDeformation.Rel k V _ _ _ A) where
  refl D := ⟨InfDeformationEquiv.refl D⟩
  symm := fun ⟨e⟩ ↦ ⟨InfDeformationEquiv.symm e⟩
  trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨InfDeformationEquiv.trans e₁ e₂⟩

/-- Setoid of infinitesimal deformations of $A$ up to equivalence. -/
def InfDeformationSetoid (A : BraidedAlgebra k V) : Setoid (InfDeformation A) where
  r := InfDeformation.Rel
  iseqv := InfDeformation.equivalence_rel A

/-- Set of equivalence classes of infinitesimal deformations of $A$. -/
def InfDeformationClass (A : BraidedAlgebra k V) : Type _ :=
  Quotient (InfDeformationSetoid A)

private theorem tensorMap_id_add_hbar_baseChange (f : V →ₗ[k] V) :
    TensorProduct.map
      (LinearMap.id + hbar k 1 • f.baseChange (TruncSeries k 1))
      (LinearMap.id + hbar k 1 • f.baseChange (TruncSeries k 1)) =
      baseChangeTensorEnd LinearMap.id +
        hbar k 1 • baseChangeTensorEnd (f.rTensor V + f.lTensor V) := by
  have hid : (LinearMap.id : V →ₗ[k] V).baseChange (TruncSeries k 1) = LinearMap.id := by
    apply ext1_deformMod
    intro x
    simp
  conv_lhs => rw [← hid]
  rw [TensorProduct.map_add_left, TensorProduct.map_add_right, TensorProduct.map_add_right,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_smul_right,
    TensorProduct.map_smul_left, smul_smul, hbar_one_mul_hbar_one, zero_smul, add_zero,
    tensorMap_baseChange, tensorMap_baseChange, tensorMap_baseChange, TensorProduct.map_id,
    add_assoc, ← smul_add, ← baseChangeTensorEnd_add]
  congr 3
  apply ext2
  intro u v
  simp [add_comm]

/-- Characterization of when $\mathbb{1} + \hbar f$ is an isomorphism between two infinitesimal
deformations: it holds if and only if $\delta^1_{\mathrm{YBH}}(f) = c_1 - c_2$. -/
theorem id_add_hbar_isHom_iff (A : BraidedAlgebra k V) (D₁ D₂ : InfDeformation A)
    (f : C1YBH k V) :
    (let F : DeformMod k V 1 →ₗ[TruncSeries k 1] DeformMod k V 1 :=
        LinearMap.id + hbar k 1 • f.baseChange (TruncSeries k 1);
      F ∘ₗ D₁.toBraidedAlgebra.mul = D₂.toBraidedAlgebra.mul ∘ₗ TensorProduct.map F F ∧
        TensorProduct.map F F ∘ₗ D₁.toBraidedAlgebra.yb =
          D₂.toBraidedAlgebra.yb ∘ₗ TensorProduct.map F F) ↔
      d1YBH A.mul A.yb f = cochainOfInfDeformation A D₁ - cochainOfInfDeformation A D₂ := by
  have hid : (LinearMap.id : V →ₗ[k] V).baseChange (TruncSeries k 1) = LinearMap.id := by
    apply ext1_deformMod
    intro x
    simp
  dsimp only
  rw [D₁.mul_eq_infDeformMul A, D₂.mul_eq_infDeformMul A,
    D₁.yb_eq_infDeformYB A, D₂.yb_eq_infDeformYB A,
    tensorMap_id_add_hbar_baseChange]
  set c₁ := cochainOfInfDeformation A D₁
  set c₂ := cochainOfInfDeformation A D₂
  have hmul_eq :
      (LinearMap.id + hbar k 1 • f.baseChange (TruncSeries k 1)) ∘ₗ infDeformMul A.mul c₁.mul =
        infDeformMul A.mul (c₁.mul + f ∘ₗ A.mul) := by
    conv_lhs => rw [← hid]
    rw [infDeformMul, comp_add_hbar_smul, baseChange_comp_baseChangeBilinear,
      baseChange_comp_baseChangeBilinear, baseChange_comp_baseChangeBilinear, LinearMap.id_comp,
      LinearMap.id_comp, ← baseChangeBilinear_add]
    rfl
  have hmul_rhs :
      infDeformMul A.mul c₂.mul ∘ₗ
        (baseChangeTensorEnd LinearMap.id +
          hbar k 1 • baseChangeTensorEnd (f.rTensor V + f.lTensor V)) =
        infDeformMul A.mul (A.mul ∘ₗ (f.rTensor V + f.lTensor V) + c₂.mul) := by
    change infDeformMul A.mul c₂.mul ∘ₗ infDeformYB LinearMap.id (f.rTensor V + f.lTensor V) = _
    rw [infDeformMul_comp_infDeformYB, LinearMap.comp_id, LinearMap.comp_id]
  have hyb_lhs :
      (baseChangeTensorEnd LinearMap.id +
        hbar k 1 • baseChangeTensorEnd (f.rTensor V + f.lTensor V)) ∘ₗ
          infDeformYB A.yb c₁.yb =
        infDeformYB A.yb (c₁.yb + (f.rTensor V + f.lTensor V) ∘ₗ A.yb) := by
    rw [infDeformYB, comp_add_hbar_smul, ← baseChangeTensorEnd_comp, ← baseChangeTensorEnd_comp,
      ← baseChangeTensorEnd_comp, LinearMap.id_comp, LinearMap.id_comp,
      ← baseChangeTensorEnd_add]
    rfl
  have hyb_rhs :
      infDeformYB A.yb c₂.yb ∘ₗ
        (baseChangeTensorEnd LinearMap.id +
          hbar k 1 • baseChangeTensorEnd (f.rTensor V + f.lTensor V)) =
        infDeformYB A.yb (A.yb ∘ₗ (f.rTensor V + f.lTensor V) + c₂.yb) := by
    rw [infDeformYB, comp_add_hbar_smul, ← baseChangeTensorEnd_comp, ← baseChangeTensorEnd_comp,
      ← baseChangeTensorEnd_comp, LinearMap.comp_id, LinearMap.comp_id,
      ← baseChangeTensorEnd_add]
    rfl
  rw [hmul_eq, hmul_rhs, hyb_lhs, hyb_rhs, infDeformMul_eq_iff, infDeformYB_eq_iff,
    YBHTwoCochain.ext_iff, d1YBH_yb, d1YBH_mul, YBHTwoCochain.sub_yb, YBHTwoCochain.sub_mul,
    d1YB_def, d1H_def]
  simp only [LinearMap.comp_add, LinearMap.add_comp]
  constructor
  · rintro ⟨⟨_, hm⟩, ⟨_, hy⟩⟩
    refine ⟨?_, ?_⟩
    · rw [eq_sub_of_add_eq hy]
      abel
    · rw [eq_sub_of_add_eq hm]
      abel
  · rintro ⟨hy, hm⟩
    refine ⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · rw [sub_eq_iff_eq_add.mp hm.symm]
      abel
    · rw [sub_eq_iff_eq_add.mp hy.symm]
      abel

/-- Two infinitesimal deformations of $A$ are equivalent if and only if their associated
Yang–Baxter Hochschild 2-cocycles differ by a 2-coboundary $\delta^1_{\mathrm{YBH}}(f)$. -/
theorem infDeformation_rel_iff_coboundary (A : BraidedAlgebra k V) (D₁ D₂ : InfDeformation A) :
    InfDeformation.Rel D₁ D₂ ↔
      H2YBH.mk (cocycleOfInfDeformation A D₁) = H2YBH.mk (cocycleOfInfDeformation A D₂) := by
  rw [H2YBH.mk_eq_mk_iff, coe_cocycleOfInfDeformation, coe_cocycleOfInfDeformation]
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := (deformEndEquiv_zero_eq_id_iff_exists e.toLinearEquiv.toLinearMap).mp
      e.zero_eq_id
    refine ⟨f, (id_add_hbar_isHom_iff A D₁ D₂ f).mp ?_⟩
    rw [← hf]
    exact ⟨e.map_mul', e.map_yb'⟩
  · rintro ⟨f, hf⟩
    obtain ⟨hmul, hyb⟩ := (id_add_hbar_isHom_iff A D₁ D₂ f).mpr hf
    let φ : InfDeformationHom D₁ D₂ :=
      { toLinearMap := LinearMap.id + hbar k 1 • f.baseChange (TruncSeries k 1)
        map_mul' := hmul
        map_yb' := hyb
        zero_eq_id := (deformEndEquiv_zero_eq_id_iff_exists _).mpr ⟨f, rfl⟩ }
    exact ⟨φ.toEquiv⟩

/-- Theorem 3.8: equivalence classes of infinitesimal deformations
of a braided algebra $A = (V, \mu, R)$ are in canonical bijection with the second Yang–Baxter
Hochschild cohomology group $H^2_{\mathrm{YBH}}(V, V)$. -/
noncomputable def infDeformationClassEquivH2YBH (A : BraidedAlgebra k V) :
    InfDeformationClass A ≃ H2YBH A.mul A.yb where
  toFun := Quotient.lift (fun D ↦ H2YBH.mk (cocycleOfInfDeformation A D)) fun D₁ D₂ h ↦
    (infDeformation_rel_iff_coboundary A D₁ D₂).mp h
  invFun := Quotient.lift
    (fun c : ybhTwoCocycles A.mul A.yb ↦
      Quotient.mk (InfDeformationSetoid A)
        (infDeformationOfCocycle A c.1 ((mem_ybhTwoCocycles_iff A.mul A.yb c.1).mp c.2)))
    fun c₁ c₂ h ↦ by
      apply Quotient.sound
      change InfDeformation.Rel _ _
      rw [infDeformation_rel_iff_coboundary]
      have hc₁ : cocycleOfInfDeformation A
          (infDeformationOfCocycle A c₁.1 ((mem_ybhTwoCocycles_iff A.mul A.yb c₁.1).mp c₁.2)) =
          c₁ :=
        (infDeformationEquivCocycles A).right_inv c₁
      have hc₂ : cocycleOfInfDeformation A
          (infDeformationOfCocycle A c₂.1 ((mem_ybhTwoCocycles_iff A.mul A.yb c₂.1).mp c₂.2)) =
          c₂ :=
        (infDeformationEquivCocycles A).right_inv c₂
      rw [hc₁, hc₂]
      exact Quotient.sound h
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h D =>
      change Quotient.mk (InfDeformationSetoid A) ((infDeformationEquivCocycles A).symm
        (infDeformationEquivCocycles A D)) = Quotient.mk (InfDeformationSetoid A) D
      rw [(infDeformationEquivCocycles A).symm_apply_apply]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h c =>
      change H2YBH.mk (infDeformationEquivCocycles A ((infDeformationEquivCocycles A).symm c)) =
        H2YBH.mk c
      rw [(infDeformationEquivCocycles A).apply_symm_apply]

@[simp]
theorem infDeformationClassEquivH2YBH_mk (A : BraidedAlgebra k V) (D : InfDeformation A) :
    infDeformationClassEquivH2YBH A (Quotient.mk (InfDeformationSetoid A) D) =
      H2YBH.mk (cocycleOfInfDeformation A D) :=
  rfl

@[simp]
theorem infDeformationClassEquivH2YBH_symm_mk (A : BraidedAlgebra k V)
    (c : ybhTwoCocycles A.mul A.yb) :
    (infDeformationClassEquivH2YBH A).symm (H2YBH.mk c) =
      Quotient.mk (InfDeformationSetoid A)
        (infDeformationOfCocycle A c.1 ((mem_ybhTwoCocycles_iff A.mul A.yb c.1).mp c.2)) :=
  rfl

/-- Basepoint naturality in Theorem 3.8: the class of the trivial deformation maps to $0$ in
$H^2_{\mathrm{YBH}}(V, V)$. -/
theorem infDeformationClassEquivH2YBH_trivial (A : BraidedAlgebra k V) :
    infDeformationClassEquivH2YBH A
      (Quotient.mk (InfDeformationSetoid A) (trivialInfDeformation A)) = 0 := by
  simp

end ClassificationTheorem

end Papers.arxiv_2305_04173
