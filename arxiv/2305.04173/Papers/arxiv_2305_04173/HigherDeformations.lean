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

public import Papers.arxiv_2305_04173.ThirdCohomology

/-!
# Higher-Order Deformations and Obstruction Theory for Braided Algebras

This module formalizes higher-order deformations of braided algebras, obstruction 3-cochains, the
degree-$(n+1)$ extension criterion, the 3-cocycle property of Yang–Baxter Hochschild obstructions,
and vanishing-$H^3_{\mathrm{YBH}}$ integrability (Section 6.3 and Appendix B of Masahico Saito and
Emanuele Zappala, *Yang-Baxter Hochschild Cohomology*, `arXiv:2305.04173v3`), under standard Lean
axioms:

1. **Definition 6.4**: `HigherDeformation A n`, coefficient accessors
   `HigherDeformation.mulCoeff` and `HigherDeformation.ybCoeff`, formal series expansions,
   `ExtendsDeformation`, reduction maps `truncDeformMod` and `truncDeformT2`, and equivalence with
   truncation compatibility modulo $\hbar^{m+1}$ (`extendsDeformation_iff_truncProj`).
2. **Obstruction cochains** ($\Gamma_r$, $\Theta_r$, $\Xi^{\mathrm{YI}}_r$,
   $\Omega^{\mathrm{YI}}_r$, $\Xi^{\mathrm{IY}}_r$, $\Omega^{\mathrm{IY}}_r$, $\Lambda_r$):
   `gammaTriples`, `map_tripleSumSet_eq_gammaTriples`, `thetaYBObstruction`, `xiYIObstruction`,
   `omegaYIObstruction`, `yiObstruction`, `xiIYObstruction`, `omegaIYObstruction`, `iyObstruction`,
   `lambdaHObstruction`, and `ybhObstruction`.
3. **Theorem 6.5**: `extendHigherDeformation` and
   `isHigherDeformation_succ_iff`, characterizing degree-$(n+1)$ extensions by
   $\delta^2_{\mathrm{YBH}}(\varphi_{n+1}, \psi_{n+1}) + \mathrm{Obs}_{n+1} = 0$.
4. **Lemma 6.6 and Appendix B**: `d3YBH_ybhObstruction` for all $n \ge 0$ and
   the quadratic specialization `d3YBH_ybhObstruction_one`.
5. **Corollary 6.7 and non-vacuity**:
   `exists_higher_extension_of_subsingleton_H3YBH`,
   `exists_quadratic_extension_of_subsingleton_H3YBH`, `exists_tower_of_subsingleton_H3YBH`, and
   the genuine non-degenerate witness `subsingleton_H3YBH_flipBraidedAlgebra_self` /
   `exists_nontrivial_tower_flipBraidedAlgebra_self`.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 6.3:
  - Definition 6.4: `HigherDeformation`, `ExtendsDeformation`,
    `extendsDeformation_iff_truncProj`
  - Theorem 6.5: `thetaYBObstruction`, `xiYIObstruction`,
    `omegaYIObstruction`, `yiObstruction`, `xiIYObstruction`, `omegaIYObstruction`,
    `iyObstruction`, `lambdaHObstruction`, `ybhObstruction`, `extendHigherDeformation`,
    `isHigherDeformation_succ_iff`
  - Lemma 6.6 & Appendix B: `d3YBH_ybhObstruction`,
    `d3YBH_ybhObstruction_one`
  - Corollary 6.7: `exists_quadratic_extension_of_subsingleton_H3YBH`,
    `exists_higher_extension_of_subsingleton_H3YBH`, `exists_tower_of_subsingleton_H3YBH`

## Formalization Notes

In `YBHoch_arXiv_v3.tex` (`arXiv:2305.04173v3`), lines 1568–1570 (inside the proof of Theorem 6.5),
the display writes $\delta^2_{\mathrm{IY}}(\phi, \psi) + \Xi^{\mathrm{IY}}_{n+1} -
\Omega^{\mathrm{IY}}_{n+1}$ before concluding $\delta^2_{\mathrm{YI}}(\phi_{n+1}, \psi_{n+1}) +
\Xi^{\mathrm{YI}}_{n+1} - \Omega^{\mathrm{YI}}_{n+1} = 0$ on line 1573; as noted in `Cohomology2`,
`d2YI` and `yiObstruction` consistently match Equation `\eqref{eqn:YI}` and Theorem 6.5's
statement on line 1554.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section HigherDeformationDefs

/-- **Definition 6.4**: a deformation of a braided algebra
$A = (V, \mu, R)$ of order $n$ over `TruncSeries k n` (`k⟦ℏ⟧ / (ℏ^{n+1})`) is a braided algebra
structure on `DeformMod k V n` reducing to $(A.\mathrm{mul}, A.\mathrm{yb})$ in degree $0$. -/
@[ext]
structure HigherDeformation {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (A : BraidedAlgebra k V) (n : ℕ) where
  /-- The deformed braided algebra over `TruncSeries k n`. -/
  toBraidedAlgebra : BraidedAlgebra (TruncSeries k n) (DeformMod k V n)
  /-- Agreement of the degree-$0$ multiplication component with `A.mul`. -/
  mul_zero : deformBilinearEquiv toBraidedAlgebra.mul 0 = A.mul
  /-- Agreement of the degree-$0$ Yang–Baxter component with `A.yb`. -/
  yb_zero : deformTensorEndEquiv toBraidedAlgebra.yb 0 = A.yb

namespace HigherDeformation

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  {A : BraidedAlgebra k V} {n : ℕ}

/-- The degree-$i$ multiplication coefficient $\psi_i : V^{\otimes 2} \to_k V$ of a higher
deformation. -/
noncomputable def mulCoeff (D : HigherDeformation A n) (i : Fin (n + 1)) : C2H k V :=
  deformBilinearEquiv D.toBraidedAlgebra.mul i

/-- The degree-$i$ Yang–Baxter coefficient $\varphi_i : V^{\otimes 2} \to_k V^{\otimes 2}$ of a
higher deformation. -/
noncomputable def ybCoeff (D : HigherDeformation A n) (i : Fin (n + 1)) : C2YB k V :=
  deformTensorEndEquiv D.toBraidedAlgebra.yb i

@[simp] theorem mulCoeff_zero (D : HigherDeformation A n) : D.mulCoeff 0 = A.mul := D.mul_zero

@[simp] theorem ybCoeff_zero (D : HigherDeformation A n) : D.ybCoeff 0 = A.yb := D.yb_zero

theorem mul_eq_deformMulSum (D : HigherDeformation A n) :
    D.toBraidedAlgebra.mul = deformMulSum n D.mulCoeff := by
  rw [deformMulSum_def, ← deformBilinearEquiv_symm_apply]
  exact (deformBilinearEquiv.symm_apply_apply D.toBraidedAlgebra.mul).symm

theorem mul_eq_sum (D : HigherDeformation A n) :
    D.toBraidedAlgebra.mul =
      ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) • baseChangeBilinear (D.mulCoeff i) :=
  D.mul_eq_deformMulSum

theorem yb_eq_deformYBSum (D : HigherDeformation A n) :
    D.toBraidedAlgebra.yb = deformYBSum n D.ybCoeff := by
  rw [deformYBSum_def, ← deformTensorEndEquiv_symm_apply]
  exact (deformTensorEndEquiv.symm_apply_apply D.toBraidedAlgebra.yb).symm

theorem yb_eq_sum (D : HigherDeformation A n) :
    D.toBraidedAlgebra.yb =
      ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) • baseChangeTensorEnd (D.ybCoeff i) :=
  D.yb_eq_deformYBSum

theorem ext_mul_yb {D₁ D₂ : HigherDeformation A n}
    (hmul : D₁.toBraidedAlgebra.mul = D₂.toBraidedAlgebra.mul)
    (hyb : D₁.toBraidedAlgebra.yb = D₂.toBraidedAlgebra.yb) : D₁ = D₂ := by
  ext1
  apply BraidedAlgebra.ext hmul hyb
  calc
    D₁.toBraidedAlgebra.ybInv
        = D₁.toBraidedAlgebra.ybInv ∘ₗ LinearMap.id := (LinearMap.comp_id _).symm
    _ = D₁.toBraidedAlgebra.ybInv ∘ₗ
          (D₂.toBraidedAlgebra.yb ∘ₗ D₂.toBraidedAlgebra.ybInv) := by
          rw [D₂.toBraidedAlgebra.yb_comp_ybInv]
    _ = (D₁.toBraidedAlgebra.ybInv ∘ₗ D₁.toBraidedAlgebra.yb) ∘ₗ
          D₂.toBraidedAlgebra.ybInv := by
          rw [← hyb, LinearMap.comp_assoc]
    _ = D₂.toBraidedAlgebra.ybInv := by
          rw [D₁.toBraidedAlgebra.ybInv_comp_yb, LinearMap.id_comp]

theorem ext_coeffs {D₁ D₂ : HigherDeformation A n}
    (hmul : ∀ i : Fin (n + 1), D₁.mulCoeff i = D₂.mulCoeff i)
    (hyb : ∀ i : Fin (n + 1), D₁.ybCoeff i = D₂.ybCoeff i) : D₁ = D₂ := by
  apply ext_mul_yb
  · rw [D₁.mul_eq_deformMulSum, D₂.mul_eq_deformMulSum, funext hmul]
  · rw [D₁.yb_eq_deformYBSum, D₂.yb_eq_deformYBSum, funext hyb]

/-- The undeformed (trivial) order-$n$ deformation of $A$ with $\mu_n = \mu$ and $R_n = R$. -/
noncomputable def trivial (A : BraidedAlgebra k V) (n : ℕ) : HigherDeformation A n where
  toBraidedAlgebra := {
    mul := baseChangeBilinear A.mul
    yb := baseChangeTensorEnd A.yb
    ybInv := baseChangeTensorEnd A.ybInv
    yb_comp_ybInv := by rw [← baseChangeTensorEnd_comp, A.yb_comp_ybInv, baseChangeTensorEnd_id]
    ybInv_comp_yb := by rw [← baseChangeTensorEnd_comp, A.ybInv_comp_yb, baseChangeTensorEnd_id]
    mul_assoc := by
      rw [mul12_deformBaseChange, mul23_deformBaseChange, ← deformBaseChange_two_one_eq,
        deformBaseChange_comp, deformBaseChange_comp, A.mul_assoc]
    yb_eq := by
      rw [leg12_deformBaseChange, leg23_deformBaseChange,
        deformBaseChange_comp, deformBaseChange_comp, deformBaseChange_comp, deformBaseChange_comp,
        A.yb_eq]
    yi_cond := by
      rw [mul12_deformBaseChange, mul23_deformBaseChange, leg12_deformBaseChange,
        leg23_deformBaseChange, ← deformBaseChange_two_two_eq,
        deformBaseChange_comp, deformBaseChange_comp, deformBaseChange_comp, A.yi_cond]
    iy_cond := by
      rw [mul12_deformBaseChange, mul23_deformBaseChange, leg12_deformBaseChange,
        leg23_deformBaseChange, ← deformBaseChange_two_two_eq,
        deformBaseChange_comp, deformBaseChange_comp, deformBaseChange_comp, A.iy_cond] }
  mul_zero := by simp
  yb_zero := by simp

@[simp] theorem trivial_mulCoeff (A : BraidedAlgebra k V) (n : ℕ) (i : Fin (n + 1)) :
    (trivial A n).mulCoeff i = if (i : ℕ) = 0 then A.mul else 0 := by
  simp [trivial, mulCoeff]

@[simp] theorem trivial_ybCoeff (A : BraidedAlgebra k V) (n : ℕ) (i : Fin (n + 1)) :
    (trivial A n).ybCoeff i = if (i : ℕ) = 0 then A.yb else 0 := by
  simp [trivial, ybCoeff]

end HigherDeformation

section TruncationCompatibility

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {A : BraidedAlgebra k V}

/-- Agreement of an order-$n$ deformation `D_n` with an order-$m$ deformation `D_m` ($m \le n$)
modulo $\hbar^{m+1}$ (Definition 6.4). -/
def ExtendsDeformation {m n : ℕ} (h : m ≤ n)
    (D_m : HigherDeformation A m) (D_n : HigherDeformation A n) : Prop :=
  ∀ i : Fin (m + 1),
    D_n.mulCoeff (Fin.castLE (Nat.add_le_add_right h 1) i) = D_m.mulCoeff i ∧
      D_n.ybCoeff (Fin.castLE (Nat.add_le_add_right h 1) i) = D_m.ybCoeff i

theorem ExtendsDeformation.refl {n : ℕ} (D : HigherDeformation A n) :
    ExtendsDeformation (le_refl n) D D :=
  fun i ↦ ⟨Eq.refl (D.mulCoeff i), Eq.refl (D.ybCoeff i)⟩

theorem ExtendsDeformation.trans {l m n : ℕ} {h₁ : l ≤ m} {h₂ : m ≤ n}
    {D_l : HigherDeformation A l} {D_m : HigherDeformation A m} {D_n : HigherDeformation A n}
    (e₁ : ExtendsDeformation h₁ D_l D_m) (e₂ : ExtendsDeformation h₂ D_m D_n) :
    ExtendsDeformation (h₁.trans h₂) D_l D_n := fun i ↦ by
  have hm := (e₂ (Fin.castLE (Nat.add_le_add_right h₁ 1) i)).1
  have hy := (e₂ (Fin.castLE (Nat.add_le_add_right h₁ 1) i)).2
  exact ⟨hm.trans (e₁ i).1, hy.trans (e₁ i).2⟩

/-- Reduction $k$-linear map `DeformMod k V n →ₗ[k] DeformMod k V m` ($m \le n$) induced by
`truncProj k h`. -/
noncomputable def truncDeformMod {m n : ℕ} (h : m ≤ n) :
    DeformMod k V n →ₗ[k] DeformMod k V m :=
  (truncProjAlgHom k h).toLinearMap.rTensor V

@[simp] theorem truncDeformMod_tmul {m n : ℕ} (h : m ≤ n) (r : TruncSeries k n) (v : V) :
    truncDeformMod h (r ⊗ₜ[k] v) = truncProj k h r ⊗ₜ[k] v := rfl

/-- Reduction $k$-linear map on 2-tensors of deformation modules ($m \le n$). -/
noncomputable def truncDeformT2 {m n : ℕ} (h : m ≤ n) :
    T2 (TruncSeries k n) (DeformMod k V n) →ₗ[k] T2 (TruncSeries k m) (DeformMod k V m) :=
  ((deformT2Equiv k V m).toLinearMap.restrictScalars k) ∘ₗ
    (truncProjAlgHom k h).toLinearMap.rTensor (T2 k V) ∘ₗ
    ((deformT2Equiv k V n).symm.toLinearMap.restrictScalars k)

@[simp] theorem truncDeformT2_tmul {m n : ℕ} (h : m ≤ n) (x y : DeformMod k V n) :
    truncDeformT2 h (x ⊗ₜ[TruncSeries k n] y) =
      truncDeformMod h x ⊗ₜ[TruncSeries k m] truncDeformMod h y := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, TensorProduct.add_tmul, ha, hb]
  | tmul r u =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, ha, hb]
    | tmul s v =>
      have hmove : ∀ (a b : TruncSeries k m),
          ((a * b) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k m] ((1 : TruncSeries k m) ⊗ₜ[k] v) =
            (a ⊗ₜ[k] u) ⊗ₜ[TruncSeries k m] (b ⊗ₜ[k] v) := fun a b ↦ by
        calc
          ((a * b) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k m] ((1 : TruncSeries k m) ⊗ₜ[k] v) =
              (b • (a ⊗ₜ[k] u)) ⊗ₜ[TruncSeries k m] ((1 : TruncSeries k m) ⊗ₜ[k] v) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
          _ = (a ⊗ₜ[k] u) ⊗ₜ[TruncSeries k m] (b ⊗ₜ[k] v) := by
            rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp [truncDeformT2, truncDeformMod, deformT2Equiv_def, map_mul, hmove]

private lemma deformModEquiv_truncDeformMod {U : Type*} [AddCommGroup U] [Module k U]
    {m n : ℕ} (h : m ≤ n) (z : DeformMod k U n) (i : Fin (m + 1)) :
    deformModEquiv k U m (truncDeformMod h z) i =
      deformModEquiv k U n z (Fin.castLE (Nat.add_le_add_right h 1) i) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, ha, hb]
  | tmul r u => simp [truncDeformMod_tmul, coeff_truncProj, Fin.castLE]

/-- Equivalence between coefficientwise agreement (`ExtendsDeformation`) and compatibility with
the quotient ring homomorphism `truncProj k h : TruncSeries k n →+* TruncSeries k m` modulo
$\hbar^{m+1}$ (Definition 6.4). -/
theorem extendsDeformation_iff_truncProj {m n : ℕ} (h : m ≤ n)
    (D_m : HigherDeformation A m) (D_n : HigherDeformation A n) :
    ExtendsDeformation h D_m D_n ↔
      (truncDeformMod h ∘ₗ D_n.toBraidedAlgebra.mul.restrictScalars k =
          D_m.toBraidedAlgebra.mul.restrictScalars k ∘ₗ truncDeformT2 h ∧
        truncDeformT2 h ∘ₗ D_n.toBraidedAlgebra.yb.restrictScalars k =
          D_m.toBraidedAlgebra.yb.restrictScalars k ∘ₗ truncDeformT2 h) := by
  have hsymm : ∀ z : T2 (TruncSeries k n) (DeformMod k V n),
      (deformT2Equiv k V m).symm (truncDeformT2 h z) =
        truncDeformMod h ((deformT2Equiv k V n).symm z) := fun z ↦ by
    simp [truncDeformT2, truncDeformMod]
  constructor
  · intro hext
    have hsplit_mul : ∀ (r s : TruncSeries k n) (u v : V),
        truncDeformMod h
            (D_n.toBraidedAlgebra.mul ((r ⊗ₜ[k] u) ⊗ₜ[TruncSeries k n] (s ⊗ₜ[k] v))) =
          D_m.toBraidedAlgebra.mul
            ((truncProj k h r ⊗ₜ[k] u) ⊗ₜ[TruncSeries k m] (truncProj k h s ⊗ₜ[k] v)) := by
      intro r s u v; apply deformMod_ext; intro i
      rw [deformModEquiv_truncDeformMod, D_n.mul_eq_sum, D_m.mul_eq_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, baseChangeBilinear_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, map_sum, deformModEquiv_tmul, Finset.sum_apply]
      have h1 : ∀ j : Fin (n + 1),
          coeff k n (Fin.castLE (Nat.add_le_add_right h 1) i)
              ((hbar k n ^ (j : ℕ)) * (r * s)) • D_n.mulCoeff j (u ⊗ₜ[k] v) =
            if hj : (j : ℕ) < m + 1 then
              coeff k m i ((hbar k m ^ (j : ℕ)) * (truncProj k h r * truncProj k h s)) •
                D_m.mulCoeff ⟨j, hj⟩ (u ⊗ₜ[k] v)
            else 0 := fun j ↦ by
        split_ifs with hj
        · have hcoeff : coeff k m i ((hbar k m ^ (j : ℕ)) * (truncProj k h r * truncProj k h s)) =
              coeff k n (Fin.castLE (Nat.add_le_add_right h 1) i)
                ((hbar k n ^ (j : ℕ)) * (r * s)) := by
            rw [← map_mul (truncProj k h), ← truncProj_hbar h, ← map_pow, ← map_mul,
              coeff_truncProj]
            rfl
          have hmulj : D_n.mulCoeff j = D_m.mulCoeff ⟨j, hj⟩ := by simpa using (hext ⟨j, hj⟩).1
          rw [hcoeff, hmulj]
        · have hzero : coeff k n (Fin.castLE (Nat.add_le_add_right h 1) i)
              ((hbar k n ^ (j : ℕ)) * (r * s)) = 0 := by
            rw [coeff_mul]; refine Finset.sum_eq_zero fun a _ ↦ ?_
            have ha := a.2; have hi := i.2; simp only [Fin.val_castLE] at ha
            have hne : a.1 ≠ (j : ℕ) := by omega
            simp only [coeff_hbar_pow, hne, ↓reduceIte, zero_mul]
          rw [hzero, zero_smul]
      simp_rw [h1]; symm
      refine Finset.sum_bij_ne_zero (fun a _ _ ↦ Fin.castLE (Nat.add_le_add_right h 1) a)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun a₁ a₂ _ _ _ _ eq ↦ Fin.ext (by simpa using congr_arg Fin.val eq))
        (fun b _ hb ↦ ?_) (fun a _ _ ↦ by simp [a.2])
      by_cases hb' : (b : ℕ) < m + 1
      · exact ⟨⟨b, hb'⟩, Finset.mem_univ _, by simpa [hb'] using hb, by ext; rfl⟩
      · simp [hb'] at hb
    have hsplit_yb : ∀ (r s : TruncSeries k n) (u v : V),
        truncDeformT2 h
            (D_n.toBraidedAlgebra.yb ((r ⊗ₜ[k] u) ⊗ₜ[TruncSeries k n] (s ⊗ₜ[k] v))) =
          D_m.toBraidedAlgebra.yb
            ((truncProj k h r ⊗ₜ[k] u) ⊗ₜ[TruncSeries k m] (truncProj k h s ⊗ₜ[k] v)) := by
      intro r s u v
      apply (deformT2Equiv k V m).symm.injective; apply deformMod_ext; intro i
      rw [hsymm, deformModEquiv_truncDeformMod, D_n.yb_eq_sum, D_m.yb_eq_sum,
        deformT2Equiv_def, deformT2Equiv_def]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, baseChangeTensorEnd_tmul,
        map_sum, map_smul, LinearEquiv.symm_apply_apply, TensorProduct.smul_tmul', smul_eq_mul,
        deformModEquiv_tmul, Finset.sum_apply]
      have h1 : ∀ j : Fin (n + 1),
          coeff k n (Fin.castLE (Nat.add_le_add_right h 1) i)
              ((hbar k n ^ (j : ℕ)) * (r * s)) • D_n.ybCoeff j (u ⊗ₜ[k] v) =
            if hj : (j : ℕ) < m + 1 then
              coeff k m i ((hbar k m ^ (j : ℕ)) * (truncProj k h r * truncProj k h s)) •
                D_m.ybCoeff ⟨j, hj⟩ (u ⊗ₜ[k] v)
            else 0 := fun j ↦ by
        split_ifs with hj
        · have hcoeff : coeff k m i ((hbar k m ^ (j : ℕ)) * (truncProj k h r * truncProj k h s)) =
              coeff k n (Fin.castLE (Nat.add_le_add_right h 1) i)
                ((hbar k n ^ (j : ℕ)) * (r * s)) := by
            rw [← map_mul (truncProj k h), ← truncProj_hbar h, ← map_pow, ← map_mul,
              coeff_truncProj]
            rfl
          have hybj : D_n.ybCoeff j = D_m.ybCoeff ⟨j, hj⟩ := by simpa using (hext ⟨j, hj⟩).2
          rw [hcoeff, hybj]
        · have hzero : coeff k n (Fin.castLE (Nat.add_le_add_right h 1) i)
              ((hbar k n ^ (j : ℕ)) * (r * s)) = 0 := by
            rw [coeff_mul]; refine Finset.sum_eq_zero fun a _ ↦ ?_
            have ha := a.2; have hi := i.2; simp only [Fin.val_castLE] at ha
            have hne : a.1 ≠ (j : ℕ) := by omega
            simp only [coeff_hbar_pow, hne, ↓reduceIte, zero_mul]
          rw [hzero, zero_smul]
      simp_rw [h1]; symm
      refine Finset.sum_bij_ne_zero (fun a _ _ ↦ Fin.castLE (Nat.add_le_add_right h 1) a)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun a₁ a₂ _ _ _ _ eq ↦ Fin.ext (by simpa using congr_arg Fin.val eq))
        (fun b _ hb ↦ ?_) (fun a _ _ ↦ by simp [a.2])
      by_cases hb' : (b : ℕ) < m + 1
      · exact ⟨⟨b, hb'⟩, Finset.mem_univ _, by simpa [hb'] using hb, by ext; rfl⟩
      · simp [hb'] at hb
    constructor
    · apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul x y =>
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
        | tmul r u =>
          induction y using TensorProduct.inductionOn with
          | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
          | tmul s v =>
            simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
              truncDeformT2_tmul, truncDeformMod_tmul]
            exact hsplit_mul r s u v
    · apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul x y =>
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
        | tmul r u =>
          induction y using TensorProduct.inductionOn with
          | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
          | tmul s v =>
            simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
              truncDeformT2_tmul, truncDeformMod_tmul]
            exact hsplit_yb r s u v
  · rintro ⟨hmul, hyb⟩ i
    constructor
    · apply ext2; intro u v
      have hm := LinearMap.congr_fun hmul
        (((1 : TruncSeries k n) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k n] ((1 : TruncSeries k n) ⊗ₜ[k] v))
      have hm' := congr_arg (fun z ↦ deformModEquiv k V m z i) hm
      simpa [HigherDeformation.mulCoeff, deformModEquiv_truncDeformMod] using hm'
    · apply ext2; intro u v
      have hy := LinearMap.congr_fun hyb
        (((1 : TruncSeries k n) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k n] ((1 : TruncSeries k n) ⊗ₜ[k] v))
      have hy' := congr_arg
        (fun z ↦ deformModEquiv k (T2 k V) m ((deformT2Equiv k V m).symm z) i) hy
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, hsymm,
        deformModEquiv_truncDeformMod, truncDeformT2_tmul, truncDeformMod_tmul, map_one] at hy'
      simpa [HigherDeformation.ybCoeff, deformT2Equiv_def] using hy'

end TruncationCompatibility

end HigherDeformationDefs

section HigherObstructionCochains

/-- Triples $(i, j, l) \in \{0, \dots, n\}^3$ summing to $n + 1$, indexing degree-$(n+1)$ cubic
products of lower-order terms. -/
def tripleSumSet (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun t ↦ (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = n + 1

@[simp] theorem mem_tripleSumSet {n : ℕ} {t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)} :
    t ∈ tripleSumSet n ↔ (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = n + 1 := by simp [tripleSumSet]

theorem sum_fin_succ_triple_le {M : Type*} [AddCommMonoid M] {n d : ℕ} (hd : d ≤ n)
    (G : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → M) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
        if d = (i : ℕ) + (j : ℕ) + (l : ℕ) then G i j l else 0) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
        if d = (i : ℕ) + (j : ℕ) + (l : ℕ) then G i.castSucc j.castSucc l.castSucc else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
      if d = (Fin.last (n + 1) : ℕ) + (j : ℕ) + (l : ℕ) then G (Fin.last (n + 1)) j l else 0) =
      0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    split_ifs with h0
    · simp [Fin.val_last] at h0; omega
    · rfl
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) ≤ d
  · have hrew : ∀ (s : ℕ) (a : Fin s) (b : Fin s),
        (d = (i : ℕ) + (a : ℕ) + (b : ℕ)) ↔ (d - (i : ℕ) = (a : ℕ) + (b : ℕ)) :=
      fun _ _ _ ↦ by omega
    simp_rw [Fin.val_castSucc, hrew]
    exact sum_fin_succ_pair_le (by omega : d - (i : ℕ) ≤ n) (G i.castSucc)
  · have h1 : (∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
        if d = (i.castSucc : ℕ) + (j : ℕ) + (l : ℕ) then G i.castSucc j l else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h0
      · simp [Fin.val_castSucc] at h0; omega
      · rfl
    have h2 : (∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
        if d = (i : ℕ) + (j : ℕ) + (l : ℕ) then G i.castSucc j.castSucc l.castSucc else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h0
      · omega
      · rfl
    rw [h1, h2]

theorem sum_fin_succ_triple_eq {M : Type*} [AddCommMonoid M] (n : ℕ)
    (G : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → M) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
        if n + 1 = (i : ℕ) + (j : ℕ) + (l : ℕ) then G i j l else 0) =
      (∑ t ∈ tripleSumSet n, G t.1.castSucc t.2.1.castSucc t.2.2.castSucc) +
        G (Fin.last (n + 1)) 0 0 + G 0 (Fin.last (n + 1)) 0 + G 0 0 (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
      if n + 1 = (Fin.last (n + 1) : ℕ) + (j : ℕ) + (l : ℕ) then G (Fin.last (n + 1)) j l else 0) =
      G (Fin.last (n + 1)) 0 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [Fin.val_last]
      · intro l _ hl
        split_ifs with h0
        · exfalso; apply hl; ext; rw [Fin.val_zero]; simp [Fin.val_last] at h0; omega
        · rfl
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h0
      · exfalso; apply hj; ext; rw [Fin.val_zero]; simp [Fin.val_last] at h0; omega
      · rfl
    · simp
  have hinit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
      if n + 1 = (i.castSucc : ℕ) + (j : ℕ) + (l : ℕ) then G i.castSucc j l else 0) =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
        if n + 1 = (i : ℕ) + (j : ℕ) + (l : ℕ) then G i.castSucc j.castSucc l.castSucc else 0) +
        G 0 (Fin.last (n + 1)) 0 + G 0 0 (Fin.last (n + 1)) := by
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hzero : (∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
        if n + 1 = ((0 : Fin (n + 1)).castSucc : ℕ) + (j : ℕ) + (l : ℕ) then
          G (0 : Fin (n + 1)).castSucc j l else 0) =
        (∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
          if n + 1 = ((0 : Fin (n + 1)) : ℕ) + (j : ℕ) + (l : ℕ) then
            G (0 : Fin (n + 1)).castSucc j.castSucc l.castSucc else 0) +
          G 0 0 (Fin.last (n + 1)) + G 0 (Fin.last (n + 1)) 0 := by
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, Fin.castSucc_zero]
      rw [sum_fin_succ_pair_eq n (G 0), pairSumSet_def, Finset.sum_filter,
        ← Finset.univ_product_univ, Finset.sum_product]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp [eq_comm]
    have hsucc : ∀ i : Fin n,
        (∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
          if n + 1 = (i.succ.castSucc : ℕ) + (j : ℕ) + (l : ℕ) then G i.succ.castSucc j l else 0) =
        ∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
          if n + 1 = (i.succ : ℕ) + (j : ℕ) + (l : ℕ) then
            G i.succ.castSucc j.castSucc l.castSucc else 0 := fun i ↦ by
      have hrew : ∀ (s : ℕ) (a : Fin s) (b : Fin s),
          (n + 1 = (i : ℕ) + 1 + (a : ℕ) + (b : ℕ)) ↔ (n - (i : ℕ) = (a : ℕ) + (b : ℕ)) :=
        fun _ _ _ ↦ by have := i.2; omega
      simp_rw [Fin.val_castSucc, Fin.val_succ, hrew]
      exact sum_fin_succ_pair_le (Nat.sub_le n i) (G i.succ.castSucc)
    rw [hzero, Finset.sum_congr rfl fun i _ ↦ hsucc i]
    abel
  have htriple : (∑ t ∈ tripleSumSet n, G t.1.castSucc t.2.1.castSucc t.2.2.castSucc) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
        if n + 1 = (i : ℕ) + (j : ℕ) + (l : ℕ) then G i.castSucc j.castSucc l.castSucc else 0 := by
    rw [tripleSumSet, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp [eq_comm]
  rw [hlast, hinit, ← htriple]
  abel

/-- The index set $\Gamma_r = \{(i, j, l) \in \mathbb{N}^3 \mid i + j + l = r,\ i, j, l \ne r\}$
of degree-$r$ lower-order obstruction triples (Section 6.3). -/
def gammaTriples (r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Iic r ×ˢ (Finset.Iic r ×ˢ Finset.Iic r)).filter
    fun t ↦ t.1 + t.2.1 + t.2.2 = r ∧ t.1 ≠ r ∧ t.2.1 ≠ r ∧ t.2.2 ≠ r

@[simp] theorem mem_gammaTriples {r : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ gammaTriples r ↔ t.1 + t.2.1 + t.2.2 = r ∧ t.1 ≠ r ∧ t.2.1 ≠ r ∧ t.2.2 ≠ r := by
  simp only [gammaTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
  omega

/-- Embedding of `tripleSumSet n` into $\mathbb{N}^3$, landing bijectively onto
`gammaTriples (n + 1)`. -/
def tripleSumToNat (n : ℕ) :
    (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) ↪ (ℕ × ℕ × ℕ) where
  toFun t := (t.1, t.2.1, t.2.2)
  inj' a b h := by
    rcases a with ⟨a₁, a₂, a₃⟩
    rcases b with ⟨b₁, b₂, b₃⟩
    simp only [Prod.mk.injEq, Fin.val_inj] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

theorem map_tripleSumSet_eq_gammaTriples (n : ℕ) :
    (tripleSumSet n).map (tripleSumToNat n) = gammaTriples (n + 1) := by
  ext ⟨i, j, l⟩
  simp only [Finset.mem_map, mem_tripleSumSet, tripleSumToNat, mem_gammaTriples]
  constructor
  · rintro ⟨⟨a, b, c⟩, hsum, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩
    rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
    exact ⟨hsum, ne_of_lt a.2, ne_of_lt b.2, ne_of_lt c.2⟩
  · rintro ⟨hsum, hi, hj, hl⟩
    refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨l, by omega⟩), hsum, rfl⟩

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Yang–Baxter degree-$(n+1)$ obstruction cochain $\Theta_{n+1}$ (Section 6.3). -/
def thetaYBObstruction (n : ℕ) (φ : Fin (n + 1) → C2YB k V) : C3YB k V :=
  ∑ t ∈ tripleSumSet n,
    (leg12 (φ t.1) ∘ₗ leg23 (φ t.2.1) ∘ₗ leg12 (φ t.2.2) -
      leg23 (φ t.1) ∘ₗ leg12 (φ t.2.1) ∘ₗ leg23 (φ t.2.2))

/-- Mixed $\mathrm{YI}$ cubic obstruction term $\Xi^{\mathrm{YI}}_{n+1}$ (Section 6.3). -/
def xiYIObstruction (n : ℕ) (φ : Fin (n + 1) → C2YB k V) (ψ : Fin (n + 1) → C2H k V) :
    T3 k V →ₗ[k] T2 k V :=
  ∑ t ∈ tripleSumSet n, mul12 (ψ t.1) ∘ₗ leg23 (φ t.2.1) ∘ₗ leg12 (φ t.2.2)

/-- Mixed $\mathrm{YI}$ quadratic obstruction term $\Omega^{\mathrm{YI}}_{n+1}$ (Section 6.3). -/
def omegaYIObstruction (n : ℕ) (φ : Fin (n + 1) → C2YB k V) (ψ : Fin (n + 1) → C2H k V) :
    T3 k V →ₗ[k] T2 k V :=
  ∑ p ∈ pairSumSet n, φ p.1 ∘ₗ mul23 (ψ p.2)

/-- Combined mixed $\mathrm{YI}$ obstruction $\Xi^{\mathrm{YI}}_{n+1} - \Omega^{\mathrm{YI}}_{n+1}$
(Section 6.3). -/
def yiObstruction (n : ℕ) (φ : Fin (n + 1) → C2YB k V) (ψ : Fin (n + 1) → C2H k V) :
    T3 k V →ₗ[k] T2 k V :=
  xiYIObstruction n φ ψ - omegaYIObstruction n φ ψ

/-- Mixed $\mathrm{IY}$ cubic obstruction term $\Xi^{\mathrm{IY}}_{n+1}$ (Section 6.3). -/
def xiIYObstruction (n : ℕ) (φ : Fin (n + 1) → C2YB k V) (ψ : Fin (n + 1) → C2H k V) :
    T3 k V →ₗ[k] T2 k V :=
  ∑ t ∈ tripleSumSet n, mul23 (ψ t.1) ∘ₗ leg12 (φ t.2.1) ∘ₗ leg23 (φ t.2.2)

/-- Mixed $\mathrm{IY}$ quadratic obstruction term $\Omega^{\mathrm{IY}}_{n+1}$ (Section 6.3). -/
def omegaIYObstruction (n : ℕ) (φ : Fin (n + 1) → C2YB k V) (ψ : Fin (n + 1) → C2H k V) :
    T3 k V →ₗ[k] T2 k V :=
  ∑ p ∈ pairSumSet n, φ p.1 ∘ₗ mul12 (ψ p.2)

/-- Combined mixed $\mathrm{IY}$ obstruction $\Xi^{\mathrm{IY}}_{n+1} - \Omega^{\mathrm{IY}}_{n+1}$
(Section 6.3). -/
def iyObstruction (n : ℕ) (φ : Fin (n + 1) → C2YB k V) (ψ : Fin (n + 1) → C2H k V) :
    T3 k V →ₗ[k] T2 k V :=
  xiIYObstruction n φ ψ - omegaIYObstruction n φ ψ

/-- Hochschild degree-$(n+1)$ obstruction cochain $\Lambda_{n+1}$ (Section 6.3). -/
def lambdaHObstruction (n : ℕ) (ψ : Fin (n + 1) → C2H k V) : C3H k V :=
  thetaH n ψ

/-- Bundled Yang–Baxter Hochschild obstruction $3$-cochain
$(\Theta_{n+1}, \Xi^{\mathrm{YI}}_{n+1} - \Omega^{\mathrm{YI}}_{n+1},
\Xi^{\mathrm{IY}}_{n+1} - \Omega^{\mathrm{IY}}_{n+1}, \Lambda_{n+1})$ for coefficient tuples
$(\varphi, \psi)$. -/
def ybhObstructionOfCoeffs (n : ℕ) (φ : Fin (n + 1) → C2YB k V) (ψ : Fin (n + 1) → C2H k V) :
    YBHThreeCochain k V where
  yb := thetaYBObstruction n φ
  yi := yiObstruction n φ ψ
  iy := iyObstruction n φ ψ
  mul := lambdaHObstruction n ψ

/-- Bundled Yang–Baxter Hochschild obstruction $3$-cochain attached to an order-$n$ deformation
`D : HigherDeformation A n` (Section 6.3). -/
noncomputable def ybhObstruction {A : BraidedAlgebra k V} {n : ℕ}
    (D : HigherDeformation A n) : YBHThreeCochain k V :=
  ybhObstructionOfCoeffs n D.ybCoeff D.mulCoeff

@[simp] theorem ybhObstruction_yb {A : BraidedAlgebra k V} {n : ℕ} (D : HigherDeformation A n) :
    (ybhObstruction D).yb = thetaYBObstruction n D.ybCoeff := rfl

@[simp] theorem ybhObstruction_yi {A : BraidedAlgebra k V} {n : ℕ} (D : HigherDeformation A n) :
    (ybhObstruction D).yi = yiObstruction n D.ybCoeff D.mulCoeff := rfl

@[simp] theorem ybhObstruction_iy {A : BraidedAlgebra k V} {n : ℕ} (D : HigherDeformation A n) :
    (ybhObstruction D).iy = iyObstruction n D.ybCoeff D.mulCoeff := rfl

@[simp] theorem ybhObstruction_mul {A : BraidedAlgebra k V} {n : ℕ} (D : HigherDeformation A n) :
    (ybhObstruction D).mul = lambdaHObstruction n D.mulCoeff := rfl

@[simp] theorem ybhObstruction_zero_order {A : BraidedAlgebra k V} (D : HigherDeformation A 0) :
    ybhObstruction D = 0 := by
  have hemp3 : tripleSumSet 0 = ∅ := by
    ext ⟨a, b, c⟩; fin_cases a; fin_cases b; fin_cases c; simp
  have hemp2 : pairSumSet 0 = ∅ := by
    ext ⟨a, b⟩; fin_cases a; fin_cases b; simp
  ext <;> simp [ybhObstruction, ybhObstructionOfCoeffs, thetaYBObstruction, yiObstruction,
    xiYIObstruction, omegaYIObstruction, iyObstruction, xiIYObstruction, omegaIYObstruction,
    lambdaHObstruction, thetaH_def, hemp3, hemp2]

end HigherObstructionCochains

section Theorem65AndLemma66

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  {A : BraidedAlgebra k V} {n : ℕ}

/-- Characterization of the Yang–Baxter equation at order $n + 1$ in terms of
$\delta^2_{\mathrm{YB}}$ and $\Theta_{n+1}$. -/
theorem isYangBaxter_higherDeform_iff {φ : Fin (n + 1) → C2YB k V}
    (hYB : IsYangBaxter (deformYBSum n φ)) (φ_next : C2YB k V) :
    IsYangBaxter (deformYBSum (n + 1) (Fin.lastCases φ_next φ)) ↔
      d2YB (φ 0) φ_next + thetaYBObstruction n φ = 0 := by
  rw [← ybDefect_eq_zero_iff] at hYB ⊢
  rw [deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT3Equiv k V n)] at hYB
  rw [deformMap_eq_zero_iff (deformT3Equiv k V (n + 1)) (deformT3Equiv k V (n + 1))]
  have hlow : ∀ r : Fin (n + 1),
      deformMapCoeff (deformT3Equiv k V (n + 1)) (deformT3Equiv k V (n + 1))
        (ybDefect (deformYBSum (n + 1) (Fin.lastCases φ_next φ))) r.castSucc = 0 := by
    intro r
    rw [deformMapCoeff_ybDefect]
    have hr : (r.castSucc : ℕ) ≤ n := Nat.lt_succ_iff.mp r.2
    rw [sum_fin_succ_triple_le hr]
    simpa [deformMapCoeff_ybDefect] using hYB r
  have htop :
      deformMapCoeff (deformT3Equiv k V (n + 1)) (deformT3Equiv k V (n + 1))
        (ybDefect (deformYBSum (n + 1) (Fin.lastCases φ_next φ))) (Fin.last (n + 1)) =
      d2YB (φ 0) φ_next + thetaYBObstruction n φ := by
    rw [deformMapCoeff_ybDefect]
    change (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
        if n + 1 = (i : ℕ) + (j : ℕ) + (l : ℕ) then _ else 0) = _
    rw [sum_fin_succ_triple_eq n]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    simp only [Fin.lastCases_castSucc, h0, Fin.lastCases_last]
    rw [d2YB_def, thetaYBObstruction]
    abel
  constructor
  · intro h
    simpa [htop] using h (Fin.last (n + 1))
  · intro h r
    refine Fin.lastCases ?_ ?_ r
    · rw [htop, h]
    · exact hlow

/-- Characterization of the $\mathrm{YI}$ compatibility condition at order $n + 1$ in terms of
$\delta^2_{\mathrm{YI}}$ and $\Xi^{\mathrm{YI}}_{n+1} - \Omega^{\mathrm{YI}}_{n+1}$. -/
theorem isYICond_higherDeform_iff {φ : Fin (n + 1) → C2YB k V} {ψ : Fin (n + 1) → C2H k V}
    (hYI : IsYICond (deformMulSum n ψ) (deformYBSum n φ)) (c_next : YBHTwoCochain k V) :
    IsYICond (deformMulSum (n + 1) (Fin.lastCases c_next.mul ψ))
        (deformYBSum (n + 1) (Fin.lastCases c_next.yb φ)) ↔
      d2YI (ψ 0) (φ 0) c_next + yiObstruction n φ ψ = 0 := by
  rw [← yiDefect_eq_zero_iff] at hYI ⊢
  rw [deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT2Equiv k V n)] at hYI
  rw [deformMap_eq_zero_iff (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))]
  have hlow : ∀ r : Fin (n + 1),
      deformMapCoeff (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))
        (yiDefect (deformMulSum (n + 1) (Fin.lastCases c_next.mul ψ))
          (deformYBSum (n + 1) (Fin.lastCases c_next.yb φ))) r.castSucc = 0 := by
    intro r
    rw [deformMapCoeff_yiDefect]
    have hr : (r.castSucc : ℕ) ≤ n := Nat.lt_succ_iff.mp r.2
    rw [sum_fin_succ_triple_le hr, sum_fin_succ_pair_le hr]
    simpa [deformMapCoeff_yiDefect] using hYI r
  have htop :
      deformMapCoeff (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))
        (yiDefect (deformMulSum (n + 1) (Fin.lastCases c_next.mul ψ))
          (deformYBSum (n + 1) (Fin.lastCases c_next.yb φ))) (Fin.last (n + 1)) =
      d2YI (ψ 0) (φ 0) c_next + yiObstruction n φ ψ := by
    rw [deformMapCoeff_yiDefect]
    change (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
          if n + 1 = (i : ℕ) + (j : ℕ) + (l : ℕ) then _ else 0) -
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          if n + 1 = (i : ℕ) + (j : ℕ) then _ else 0) = _
    rw [sum_fin_succ_triple_eq n, sum_fin_succ_pair_eq n]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    simp only [Fin.lastCases_castSucc, h0, Fin.lastCases_last]
    rw [d2YI_def, yiObstruction, xiYIObstruction, omegaYIObstruction]
    abel
  constructor
  · intro h
    simpa [htop] using h (Fin.last (n + 1))
  · intro h r
    refine Fin.lastCases ?_ ?_ r
    · rw [htop, h]
    · exact hlow

/-- Characterization of the $\mathrm{IY}$ compatibility condition at order $n + 1$ in terms of
$\delta^2_{\mathrm{IY}}$ and $\Xi^{\mathrm{IY}}_{n+1} - \Omega^{\mathrm{IY}}_{n+1}$. -/
theorem isIYCond_higherDeform_iff {φ : Fin (n + 1) → C2YB k V} {ψ : Fin (n + 1) → C2H k V}
    (hIY : IsIYCond (deformMulSum n ψ) (deformYBSum n φ)) (c_next : YBHTwoCochain k V) :
    IsIYCond (deformMulSum (n + 1) (Fin.lastCases c_next.mul ψ))
        (deformYBSum (n + 1) (Fin.lastCases c_next.yb φ)) ↔
      d2IY (ψ 0) (φ 0) c_next + iyObstruction n φ ψ = 0 := by
  rw [← iyDefect_eq_zero_iff] at hIY ⊢
  rw [deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT2Equiv k V n)] at hIY
  rw [deformMap_eq_zero_iff (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))]
  have hlow : ∀ r : Fin (n + 1),
      deformMapCoeff (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))
        (iyDefect (deformMulSum (n + 1) (Fin.lastCases c_next.mul ψ))
          (deformYBSum (n + 1) (Fin.lastCases c_next.yb φ))) r.castSucc = 0 := by
    intro r
    rw [deformMapCoeff_iyDefect]
    have hr : (r.castSucc : ℕ) ≤ n := Nat.lt_succ_iff.mp r.2
    rw [sum_fin_succ_triple_le hr, sum_fin_succ_pair_le hr]
    simpa [deformMapCoeff_iyDefect] using hIY r
  have htop :
      deformMapCoeff (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))
        (iyDefect (deformMulSum (n + 1) (Fin.lastCases c_next.mul ψ))
          (deformYBSum (n + 1) (Fin.lastCases c_next.yb φ))) (Fin.last (n + 1)) =
      d2IY (ψ 0) (φ 0) c_next + iyObstruction n φ ψ := by
    rw [deformMapCoeff_iyDefect]
    change (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
          if n + 1 = (i : ℕ) + (j : ℕ) + (l : ℕ) then _ else 0) -
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          if n + 1 = (i : ℕ) + (j : ℕ) then _ else 0) = _
    rw [sum_fin_succ_triple_eq n, sum_fin_succ_pair_eq n]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    simp only [Fin.lastCases_castSucc, h0, Fin.lastCases_last]
    rw [d2IY_def, iyObstruction, xiIYObstruction, omegaIYObstruction]
    abel
  constructor
  · intro h
    simpa [htop] using h (Fin.last (n + 1))
  · intro h r
    refine Fin.lastCases ?_ ?_ r
    · rw [htop, h]
    · exact hlow

/-- Construct the order-$(n+1)$ deformation extending `D : HigherDeformation A n` by a
degree-$(n+1)$ cochain `c_next` satisfying
$\delta^2_{\mathrm{YBH}}(c_{\mathrm{next}}) + \mathrm{Obs}(D) = 0$ (Theorem 6.5). -/
noncomputable def extendHigherDeformation (D : HigherDeformation A n) (c_next : YBHTwoCochain k V)
    (hc : d2YBH A.mul A.yb c_next + ybhObstruction D = 0) :
    HigherDeformation A (n + 1) := by
  let ψ' : Fin (n + 2) → C2H k V := Fin.lastCases c_next.mul D.mulCoeff
  let φ' : Fin (n + 2) → C2YB k V := Fin.lastCases c_next.yb D.ybCoeff
  let M' := deformMulSum (n + 1) ψ'
  let B' := deformYBSum (n + 1) φ'
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hB0 : deformTensorEndEquiv B' 0 = A.yb := by
    have heq : B' = deformTensorEndEquiv.symm φ' := by simp [B', deformYBSum_def]
    rw [heq, LinearEquiv.apply_symm_apply]
    dsimp only [φ']
    rw [h0, Fin.lastCases_castSucc]
    exact D.ybCoeff_zero
  let aut := deformTensorAutOfZeroEquiv B' A.ybEquiv
  have haut : aut.toLinearMap = B' := toLinearMap_deformTensorAutOfZeroEquiv B' A.ybEquiv hB0
  have hM0 : deformBilinearEquiv M' 0 = A.mul := by
    have heq : M' = deformBilinearEquiv.symm ψ' := by simp [M', deformMulSum_def]
    rw [heq, LinearEquiv.apply_symm_apply]
    dsimp only [ψ']
    rw [h0, Fin.lastCases_castSucc]
    exact D.mulCoeff_zero
  have hAssocD : IsAssociativeMul (deformMulSum n D.mulCoeff) := by
    rw [← D.mul_eq_deformMulSum]; exact D.toBraidedAlgebra.mul_assoc
  have hYBD : IsYangBaxter (deformYBSum n D.ybCoeff) := by
    rw [← D.yb_eq_deformYBSum]; exact D.toBraidedAlgebra.yb_eq
  have hYID : IsYICond (deformMulSum n D.mulCoeff) (deformYBSum n D.ybCoeff) := by
    rw [← D.mul_eq_deformMulSum, ← D.yb_eq_deformYBSum]; exact D.toBraidedAlgebra.yi_cond
  have hIYD : IsIYCond (deformMulSum n D.mulCoeff) (deformYBSum n D.ybCoeff) := by
    rw [← D.mul_eq_deformMulSum, ← D.yb_eq_deformYBSum]; exact D.toBraidedAlgebra.iy_cond
  refine ⟨{
    mul := M'
    yb := B'
    ybInv := aut.symm.toLinearMap
    yb_comp_ybInv := by rw [← haut]; exact aut.comp_symm
    ybInv_comp_yb := by rw [← haut]; exact aut.symm_comp
    mul_assoc := (isAssociativeMul_higherDeform_iff hAssocD c_next.mul).mpr (by
      simpa [lambdaHObstruction] using congr_arg YBHThreeCochain.mul hc)
    yb_eq := (isYangBaxter_higherDeform_iff hYBD c_next.yb).mpr (by
      simpa using congr_arg YBHThreeCochain.yb hc)
    yi_cond := (isYICond_higherDeform_iff hYID c_next).mpr (by
      simpa using congr_arg YBHThreeCochain.yi hc)
    iy_cond := (isIYCond_higherDeform_iff hIYD c_next).mpr (by
      simpa using congr_arg YBHThreeCochain.iy hc) }, hM0, hB0⟩

@[simp] theorem extendHigherDeformation_mulCoeff (D : HigherDeformation A n)
    (c_next : YBHTwoCochain k V) (hc : d2YBH A.mul A.yb c_next + ybhObstruction D = 0)
    (i : Fin (n + 2)) :
    (extendHigherDeformation D c_next hc).mulCoeff i =
      Fin.lastCases c_next.mul D.mulCoeff i := by
  change deformBilinearEquiv (deformMulSum (n + 1) (Fin.lastCases c_next.mul D.mulCoeff)) i = _
  have heq : deformMulSum (n + 1) (Fin.lastCases c_next.mul D.mulCoeff) =
      deformBilinearEquiv.symm (Fin.lastCases c_next.mul D.mulCoeff) := by
    simp [deformMulSum_def]
  rw [heq, LinearEquiv.apply_symm_apply]

@[simp] theorem extendHigherDeformation_ybCoeff (D : HigherDeformation A n)
    (c_next : YBHTwoCochain k V) (hc : d2YBH A.mul A.yb c_next + ybhObstruction D = 0)
    (i : Fin (n + 2)) :
    (extendHigherDeformation D c_next hc).ybCoeff i =
      Fin.lastCases c_next.yb D.ybCoeff i := by
  change deformTensorEndEquiv (deformYBSum (n + 1) (Fin.lastCases c_next.yb D.ybCoeff)) i = _
  have heq : deformYBSum (n + 1) (Fin.lastCases c_next.yb D.ybCoeff) =
      deformTensorEndEquiv.symm (Fin.lastCases c_next.yb D.ybCoeff) := by
    simp [deformYBSum_def]
  rw [heq, LinearEquiv.apply_symm_apply]

theorem extendsDeformation_extendHigherDeformation (D : HigherDeformation A n)
    (c_next : YBHTwoCochain k V) (hc : d2YBH A.mul A.yb c_next + ybhObstruction D = 0) :
    ExtendsDeformation (Nat.le_succ n) D (extendHigherDeformation D c_next hc) := by
  intro i
  have hcast : Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1) i = i.castSucc := rfl
  rw [hcast, extendHigherDeformation_mulCoeff, extendHigherDeformation_ybCoeff,
    Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  exact ⟨rfl, rfl⟩

/-- **Theorem 6.5**: given an order-$n$ deformation `D` of $A = (V, \mu, R)$
and a degree-$(n+1)$ cochain $c_{\mathrm{next}} = (\varphi_{n+1}, \psi_{n+1})$, `D` extends to an
order-$(n+1)$ deformation with top coefficients $(\varphi_{n+1}, \psi_{n+1})$ if and only if
$\delta^2_{\mathrm{YBH}}(\varphi_{n+1}, \psi_{n+1}) + \mathrm{ybhObstruction}(D) = 0$. -/
theorem isHigherDeformation_succ_iff (D : HigherDeformation A n) (c_next : YBHTwoCochain k V) :
    (∃ D' : HigherDeformation A (n + 1),
        ExtendsDeformation (Nat.le_succ n) D D' ∧
          D'.ybCoeff (Fin.last (n + 1)) = c_next.yb ∧
          D'.mulCoeff (Fin.last (n + 1)) = c_next.mul) ↔
      d2YBH A.mul A.yb c_next + ybhObstruction D = 0 := by
  constructor
  · rintro ⟨D', hext, hyb_last, hmul_last⟩
    have hψ : D'.mulCoeff = Fin.lastCases c_next.mul D.mulCoeff := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.lastCases_last]; exact hmul_last
      · intro j; rw [Fin.lastCases_castSucc]; exact (hext j).1
    have hφ : D'.ybCoeff = Fin.lastCases c_next.yb D.ybCoeff := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.lastCases_last]; exact hyb_last
      · intro j; rw [Fin.lastCases_castSucc]; exact (hext j).2
    have hAssocD : IsAssociativeMul (deformMulSum n D.mulCoeff) := by
      rw [← D.mul_eq_deformMulSum]; exact D.toBraidedAlgebra.mul_assoc
    have hYBD : IsYangBaxter (deformYBSum n D.ybCoeff) := by
      rw [← D.yb_eq_deformYBSum]; exact D.toBraidedAlgebra.yb_eq
    have hYID : IsYICond (deformMulSum n D.mulCoeff) (deformYBSum n D.ybCoeff) := by
      rw [← D.mul_eq_deformMulSum, ← D.yb_eq_deformYBSum]; exact D.toBraidedAlgebra.yi_cond
    have hIYD : IsIYCond (deformMulSum n D.mulCoeff) (deformYBSum n D.ybCoeff) := by
      rw [← D.mul_eq_deformMulSum, ← D.yb_eq_deformYBSum]; exact D.toBraidedAlgebra.iy_cond
    have hAssoc' :
        IsAssociativeMul (deformMulSum (n + 1) (Fin.lastCases c_next.mul D.mulCoeff)) := by
      rw [← hψ, ← D'.mul_eq_deformMulSum]; exact D'.toBraidedAlgebra.mul_assoc
    have hYB' : IsYangBaxter (deformYBSum (n + 1) (Fin.lastCases c_next.yb D.ybCoeff)) := by
      rw [← hφ, ← D'.yb_eq_deformYBSum]; exact D'.toBraidedAlgebra.yb_eq
    have hYI' : IsYICond (deformMulSum (n + 1) (Fin.lastCases c_next.mul D.mulCoeff))
        (deformYBSum (n + 1) (Fin.lastCases c_next.yb D.ybCoeff)) := by
      rw [← hψ, ← hφ, ← D'.mul_eq_deformMulSum, ← D'.yb_eq_deformYBSum]
      exact D'.toBraidedAlgebra.yi_cond
    have hIY' : IsIYCond (deformMulSum (n + 1) (Fin.lastCases c_next.mul D.mulCoeff))
        (deformYBSum (n + 1) (Fin.lastCases c_next.yb D.ybCoeff)) := by
      rw [← hψ, ← hφ, ← D'.mul_eq_deformMulSum, ← D'.yb_eq_deformYBSum]
      exact D'.toBraidedAlgebra.iy_cond
    refine YBHThreeCochain.ext ?_ ?_ ?_ ?_
    · simpa using (isYangBaxter_higherDeform_iff hYBD c_next.yb).mp hYB'
    · simpa using (isYICond_higherDeform_iff hYID c_next).mp hYI'
    · simpa using (isIYCond_higherDeform_iff hIYD c_next).mp hIY'
    · simpa [lambdaHObstruction] using
        (isAssociativeMul_higherDeform_iff hAssocD c_next.mul).mp hAssoc'
  · intro hc
    exact ⟨extendHigherDeformation D c_next hc,
      extendsDeformation_extendHigherDeformation D c_next hc,
      by simp, by simp⟩

private lemma lift_ybDefect_eq_obstruction (D : HigherDeformation A n) :
    ybDefect (deformYBSum (n + 1) D.ybCoeff) =
      (hbar k (n + 1) ^ (n + 1)) •
        deformBaseChange (deformT3Equiv k V (n + 1)) (deformT3Equiv k V (n + 1))
          (thetaYBObstruction n D.ybCoeff) := by
  have hYB : ybDefect (deformYBSum n D.ybCoeff) = 0 := by
    rw [← D.yb_eq_deformYBSum, ybDefect_eq_zero_iff]; exact D.toBraidedAlgebra.yb_eq
  rw [deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT3Equiv k V n)] at hYB
  apply deformMap_ext (deformT3Equiv k V (n + 1)) (deformT3Equiv k V (n + 1))
  intro r
  rw [deformMapCoeff_ybDefect, deformMapCoeff_hbar_pow_smul]
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.val_last, ↓reduceIte, thetaYBObstruction, tripleSumSet, Finset.sum_filter,
      ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    simp [eq_comm]
  · intro i
    simp only [Fin.val_castSucc, ne_of_lt i.2, ↓reduceIte]
    simpa [deformMapCoeff_ybDefect] using hYB i

private lemma lift_yiDefect_eq_obstruction (D : HigherDeformation A n) :
    yiDefect (deformMulSum (n + 1) D.mulCoeff) (deformYBSum (n + 1) D.ybCoeff) =
      (hbar k (n + 1) ^ (n + 1)) •
        deformBaseChange (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))
          (yiObstruction n D.ybCoeff D.mulCoeff) := by
  have hYI : yiDefect (deformMulSum n D.mulCoeff) (deformYBSum n D.ybCoeff) = 0 := by
    rw [← D.mul_eq_deformMulSum, ← D.yb_eq_deformYBSum, yiDefect_eq_zero_iff]
    exact D.toBraidedAlgebra.yi_cond
  rw [deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT2Equiv k V n)] at hYI
  apply deformMap_ext (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))
  intro r
  rw [deformMapCoeff_yiDefect, deformMapCoeff_hbar_pow_smul]
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.val_last, ↓reduceIte, yiObstruction, xiYIObstruction, omegaYIObstruction,
      tripleSumSet, pairSumSet_def, Finset.sum_filter, ← Finset.univ_product_univ,
      Finset.sum_product]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      simp [eq_comm]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [eq_comm]
  · intro i
    simp only [Fin.val_castSucc, ne_of_lt i.2, ↓reduceIte]
    simpa [deformMapCoeff_yiDefect] using hYI i

private lemma lift_iyDefect_eq_obstruction (D : HigherDeformation A n) :
    iyDefect (deformMulSum (n + 1) D.mulCoeff) (deformYBSum (n + 1) D.ybCoeff) =
      (hbar k (n + 1) ^ (n + 1)) •
        deformBaseChange (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))
          (iyObstruction n D.ybCoeff D.mulCoeff) := by
  have hIY : iyDefect (deformMulSum n D.mulCoeff) (deformYBSum n D.ybCoeff) = 0 := by
    rw [← D.mul_eq_deformMulSum, ← D.yb_eq_deformYBSum, iyDefect_eq_zero_iff]
    exact D.toBraidedAlgebra.iy_cond
  rw [deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT2Equiv k V n)] at hIY
  apply deformMap_ext (deformT3Equiv k V (n + 1)) (deformT2Equiv k V (n + 1))
  intro r
  rw [deformMapCoeff_iyDefect, deformMapCoeff_hbar_pow_smul]
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.val_last, ↓reduceIte, iyObstruction, xiIYObstruction, omegaIYObstruction,
      tripleSumSet, pairSumSet_def, Finset.sum_filter, ← Finset.univ_product_univ,
      Finset.sum_product]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      simp [eq_comm]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [eq_comm]
  · intro i
    simp only [Fin.val_castSucc, ne_of_lt i.2, ↓reduceIte]
    simpa [deformMapCoeff_iyDefect] using hIY i

private lemma lift_assocDefect_eq_obstruction (D : HigherDeformation A n) :
    assocDefect (deformMulSum (n + 1) D.mulCoeff) =
      (hbar k (n + 1) ^ (n + 1)) •
        deformBaseChange (deformT3Equiv k V (n + 1)) (deformT1Equiv k V (n + 1))
          (lambdaHObstruction n D.mulCoeff) := by
  have hAssoc : assocDefect (deformMulSum n D.mulCoeff) = 0 := by
    rw [← D.mul_eq_deformMulSum, assocDefect_eq_zero_iff]; exact D.toBraidedAlgebra.mul_assoc
  rw [deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT1Equiv k V n)] at hAssoc
  apply deformMap_ext (deformT3Equiv k V (n + 1)) (deformT1Equiv k V (n + 1))
  intro r
  rw [deformMapCoeff_assocDefect, deformMapCoeff_hbar_pow_smul]
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.val_last, ↓reduceIte, lambdaHObstruction, thetaH_def, pairSumSet_def,
      Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [eq_comm]
  · intro i
    simp only [Fin.val_castSucc, ne_of_lt i.2, ↓reduceIte]
    simpa [deformMapCoeff_assocDefect] using hAssoc i

/-- **Lemma 6.6** (`\label{lem:3cocy}`, proved for all orders $n \ge 0$; diagrammatic quadratic
proof in Appendix B): the Yang–Baxter Hochschild obstruction `ybhObstruction D` of any order-$n$
deformation `D` of $A = (V, \mu, R)$ is a Yang–Baxter Hochschild $3$-cocycle:
$\delta^3_{\mathrm{YBH}}(\mathrm{ybhObstruction}(D)) = 0$. -/
theorem d3YBH_ybhObstruction (D : HigherDeformation A n) :
    d3YBH A.mul A.yb (ybhObstruction D) = 0 := by
  refine YBHFourCochain.ext ?_ (YIFourCochain.ext ?_ ?_ ?_) (IYFourCochain.ext ?_ ?_ ?_) ?_
  · have h0 := d3YB_ybDefect (deformYBSum (n + 1) D.ybCoeff)
    rw [lift_ybDefect_eq_obstruction D, d3YB_smul, deformYBSum_eq_base_add_hbar, D.ybCoeff_zero,
      hbar_pow_smul_d3YB_eq] at h0
    have hc := congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
      (deformT4Equiv k V (n + 1)) F (Fin.last (n + 1))) h0
    simpa using hc
  · have h0 := d3YI1_defect (deformMulSum (n + 1) D.mulCoeff) (deformYBSum (n + 1) D.ybCoeff)
    rw [lift_ybDefect_eq_obstruction D, lift_yiDefect_eq_obstruction D, d3YI1_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar, D.mulCoeff_zero, D.ybCoeff_zero,
      hbar_pow_smul_d3YI1_eq] at h0
    have hc := congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
      (deformT3Equiv k V (n + 1)) F (Fin.last (n + 1))) h0
    simpa using hc
  · have h0 := d3YI2_defect (deformMulSum (n + 1) D.mulCoeff) (deformYBSum (n + 1) D.ybCoeff)
    rw [lift_yiDefect_eq_obstruction D, lift_iyDefect_eq_obstruction D, d3YI2_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar, D.mulCoeff_zero, D.ybCoeff_zero,
      hbar_pow_smul_d3YI2_eq] at h0
    have hc := congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
      (deformT2Equiv k V (n + 1)) F (Fin.last (n + 1))) h0
    simpa using hc
  · have h0 := d3YI3_defect (deformMulSum (n + 1) D.mulCoeff) (deformYBSum (n + 1) D.ybCoeff)
    rw [lift_yiDefect_eq_obstruction D, lift_assocDefect_eq_obstruction D, d3YI3_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar, D.mulCoeff_zero, D.ybCoeff_zero,
      hbar_pow_smul_d3YI3_eq] at h0
    have hc := congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
      (deformT2Equiv k V (n + 1)) F (Fin.last (n + 1))) h0
    simpa using hc
  · have h0 := d3IY1_defect (deformMulSum (n + 1) D.mulCoeff) (deformYBSum (n + 1) D.ybCoeff)
    rw [lift_ybDefect_eq_obstruction D, lift_iyDefect_eq_obstruction D, d3IY1_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar, D.mulCoeff_zero, D.ybCoeff_zero,
      hbar_pow_smul_d3IY1_eq] at h0
    have hc := congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
      (deformT3Equiv k V (n + 1)) F (Fin.last (n + 1))) h0
    simpa using hc
  · have h0 := d3IY2_defect (deformMulSum (n + 1) D.mulCoeff) (deformYBSum (n + 1) D.ybCoeff)
    rw [lift_yiDefect_eq_obstruction D, lift_iyDefect_eq_obstruction D, d3IY2_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar, D.mulCoeff_zero, D.ybCoeff_zero,
      hbar_pow_smul_d3IY2_eq] at h0
    have hc := congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
      (deformT2Equiv k V (n + 1)) F (Fin.last (n + 1))) h0
    simpa using hc
  · have h0 := d3IY3_defect (deformMulSum (n + 1) D.mulCoeff) (deformYBSum (n + 1) D.ybCoeff)
    rw [lift_iyDefect_eq_obstruction D, lift_assocDefect_eq_obstruction D, d3IY3_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar, D.mulCoeff_zero, D.ybCoeff_zero,
      hbar_pow_smul_d3IY3_eq] at h0
    have hc := congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
      (deformT2Equiv k V (n + 1)) F (Fin.last (n + 1))) h0
    simpa using hc
  · have h0 := d3H_assocDefect (deformMulSum (n + 1) D.mulCoeff)
    rw [lift_assocDefect_eq_obstruction D, d3H_smul, deformMulSum_eq_base_add_hbar, D.mulCoeff_zero,
      hbar_pow_smul_d3H_eq] at h0
    have hc := congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
      (deformT1Equiv k V (n + 1)) F (Fin.last (n + 1))) h0
    simpa using hc

theorem isYBHThreeCocycle_ybhObstruction (D : HigherDeformation A n) :
    IsYBHThreeCocycle A.mul A.yb (ybhObstruction D) :=
  d3YBH_ybhObstruction D

/-- Quadratic (`n = 1`) specialization of **Lemma 6.6**: the obstruction
$(\Theta_2, \Xi^{\mathrm{YI}}_2 - \Omega^{\mathrm{YI}}_2,
\Xi^{\mathrm{IY}}_2 - \Omega^{\mathrm{IY}}_2, \Lambda_2)$ to extending an infinitesimal deformation
to a quadratic deformation lies in $\ker \delta^3_{\mathrm{YBH}}$. -/
theorem d3YBH_ybhObstruction_one (D : HigherDeformation A 1) :
    d3YBH A.mul A.yb (ybhObstruction D) = 0 :=
  d3YBH_ybhObstruction D

end Theorem65AndLemma66

section Corollary67

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Order-$1$ (infinitesimal) deformation `HigherDeformation A 1` canonically associated to any
Yang–Baxter Hochschild $2$-cocycle $c \in Z^2_{\mathrm{YBH}}(V, V)$. -/
noncomputable def HigherDeformation.ofTwoCocycle (A : BraidedAlgebra k V)
    {c : YBHTwoCochain k V} (hc : IsYBHTwoCocycle A.mul A.yb c) :
    HigherDeformation A 1 :=
  extendHigherDeformation (HigherDeformation.trivial A 0) c (by
    rw [ybhObstruction_zero_order, add_zero]
    exact hc)

@[simp] theorem HigherDeformation.ofTwoCocycle_ybCoeff_one (A : BraidedAlgebra k V)
    {c : YBHTwoCochain k V} (hc : IsYBHTwoCocycle A.mul A.yb c) :
    (HigherDeformation.ofTwoCocycle A hc).ybCoeff 1 = c.yb := by
  rw [HigherDeformation.ofTwoCocycle, show (1 : Fin 2) = Fin.last 1 from rfl,
    extendHigherDeformation_ybCoeff, Fin.lastCases_last]

@[simp] theorem HigherDeformation.ofTwoCocycle_mulCoeff_one (A : BraidedAlgebra k V)
    {c : YBHTwoCochain k V} (hc : IsYBHTwoCocycle A.mul A.yb c) :
    (HigherDeformation.ofTwoCocycle A hc).mulCoeff 1 = c.mul := by
  rw [HigherDeformation.ofTwoCocycle, show (1 : Fin 2) = Fin.last 1 from rfl,
    extendHigherDeformation_mulCoeff, Fin.lastCases_last]

/-- Higher-order vanishing-$H^3_{\mathrm{YBH}}$ extension theorem: if
$H^3_{\mathrm{YBH}}(V, V) = 0$, every order-$n$ deformation `D` of $A$ extends to an order-$(n+1)$
deformation. -/
theorem exists_higher_extension_of_subsingleton_H3YBH {A : BraidedAlgebra k V} {n : ℕ}
    (D : HigherDeformation A n) [Subsingleton (H3YBH A.mul A.yb)] :
    ∃ D' : HigherDeformation A (n + 1), ExtendsDeformation (Nat.le_succ n) D D' := by
  have hcoc : -ybhObstruction D ∈ ybhThreeCocycles A.mul A.yb := by
    rw [mem_ybhThreeCocycles_iff, isYBHThreeCocycle_def, map_neg, d3YBH_ybhObstruction D, neg_zero]
  have hq : H3YBH.mk ⟨-ybhObstruction D, hcoc⟩ = 0 := Subsingleton.elim _ 0
  rw [H3YBH.mk_eq_zero_iff] at hq
  obtain ⟨c_next, hc⟩ := hq
  have hobs : d2YBH A.mul A.yb c_next + ybhObstruction D = 0 := by
    rw [hc, neg_add_cancel]
  exact ⟨extendHigherDeformation D c_next hobs,
    extendsDeformation_extendHigherDeformation D c_next hobs⟩

/-- **Corollary 6.7**: if $H^3_{\mathrm{YBH}}(V, V) = 0$, every
infinitesimal deformation of $A$ (or equivalently every Yang–Baxter Hochschild $2$-cocycle $c$)
extends to a quadratic (`n = 2`) deformation of $A$. -/
theorem exists_quadratic_extension_of_subsingleton_H3YBH (A : BraidedAlgebra k V)
    [Subsingleton (H3YBH A.mul A.yb)] {c : YBHTwoCochain k V}
    (hc : IsYBHTwoCocycle A.mul A.yb c) :
    ∃ D₂ : HigherDeformation A 2,
      ExtendsDeformation (by decide : 1 ≤ 2) (HigherDeformation.ofTwoCocycle A hc) D₂ :=
  exists_higher_extension_of_subsingleton_H3YBH (HigherDeformation.ofTwoCocycle A hc)

/-- Full formal integrability tower under $H^3_{\mathrm{YBH}}(V, V) = 0$: every Yang–Baxter
Hochschild $2$-cocycle $c$ integrates to a projective tower `D : ∀ n, HigherDeformation A n`
satisfying `D 1 = HigherDeformation.ofTwoCocycle A hc` and `ExtendsDeformation h (D m) (D n)` for
all $m \le n$. -/
theorem exists_tower_of_subsingleton_H3YBH (A : BraidedAlgebra k V)
    [Subsingleton (H3YBH A.mul A.yb)] {c : YBHTwoCochain k V}
    (hc : IsYBHTwoCocycle A.mul A.yb c) :
    ∃ D : ∀ n : ℕ, HigherDeformation A n,
      D 1 = HigherDeformation.ofTwoCocycle A hc ∧
        ∀ {m n : ℕ} (h : m ≤ n), ExtendsDeformation h (D m) (D n) := by
  classical
  let step : ∀ n : ℕ, HigherDeformation A (n + 1) → HigherDeformation A (n + 2) :=
    fun n Dn ↦ Classical.choose (exists_higher_extension_of_subsingleton_H3YBH Dn)
  have hstep : ∀ (n : ℕ) (Dn : HigherDeformation A (n + 1)),
      ExtendsDeformation (Nat.le_succ (n + 1)) Dn (step n Dn) :=
    fun n Dn ↦ Classical.choose_spec (exists_higher_extension_of_subsingleton_H3YBH Dn)
  let tail : ∀ m : ℕ, HigherDeformation A (m + 1) :=
    Nat.rec (HigherDeformation.ofTwoCocycle A hc) step
  let D : ∀ n : ℕ, HigherDeformation A n
    | 0 => HigherDeformation.trivial A 0
    | m + 1 => tail m
  have hsucc : ∀ k : ℕ, ExtendsDeformation (Nat.le_succ k) (D k) (D (k + 1)) := by
    intro k
    cases k with
    | zero =>
      exact extendsDeformation_extendHigherDeformation (HigherDeformation.trivial A 0) c _
    | succ m =>
      exact hstep m (tail m)
  refine ⟨D, rfl, ?_⟩
  intro m n h
  induction h with
  | refl => exact ExtendsDeformation.refl (D m)
  | @step b hmb ih => exact ih.trans (hsucc b)

end Corollary67

section NonVacuityWitness

private lemma tmul_self_ring {k : Type*} [CommRing k] (x y : k) :
    x ⊗ₜ[k] y = (x * y) • ((1 : k) ⊗ₜ[k] (1 : k)) := by
  calc
    x ⊗ₜ[k] y = (x • (1 : k)) ⊗ₜ[k] (y • (1 : k)) := by simp
    _ = (x * y) • ((1 : k) ⊗ₜ[k] (1 : k)) := by
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]

private lemma ext2_self_ring {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W]
    {f g : T2 k k →ₗ[k] W} (h : f ((1 : k) ⊗ₜ[k] (1 : k)) = g ((1 : k) ⊗ₜ[k] (1 : k))) :
    f = g := by
  apply ext2
  intro x y
  rw [tmul_self_ring, map_smul, map_smul, h]

private lemma ext3_self_ring {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W]
    {f g : T3 k k →ₗ[k] W}
    (h : f (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k)) =
      g (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k))) :
    f = g := by
  apply ext3
  intro x y z
  have hxyz : (x ⊗ₜ[k] y) ⊗ₜ[k] z = (x * y * z) • (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k)) := by
    calc
      (x ⊗ₜ[k] y) ⊗ₜ[k] z = ((x * y) • ((1 : k) ⊗ₜ[k] (1 : k))) ⊗ₜ[k] (z • (1 : k)) := by
        rw [tmul_self_ring x y]; simp
      _ = (x * y * z) • (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k)) := by
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm z]
  rw [hxyz, map_smul, map_smul, h]

private lemma eq_mul_smul_e2 {k : Type*} [CommRing k] (u : T2 k k) :
    u = LinearMap.mul' k k u • ((1 : k) ⊗ₜ[k] (1 : k)) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]
  | tmul x y => exact tmul_self_ring x y

private lemma eq_mul3_smul_e3 {k : Type*} [CommRing k] (t : T3 k k) :
    t = LinearMap.mul' k k (mul12 (LinearMap.mul' k k) t) •
      (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k)) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, add_smul, ← ha, ← hb]
  | tmul s z =>
    induction s using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [TensorProduct.add_tmul, map_add, add_smul] at ha hb ⊢
      rw [← ha, ← hb]
    | tmul x y =>
      simp only [mul12_tmul, LinearMap.mul'_apply]
      calc
        (x ⊗ₜ[k] y) ⊗ₜ[k] z = ((x * y) • ((1 : k) ⊗ₜ[k] (1 : k))) ⊗ₜ[k] (z • (1 : k)) := by
          rw [tmul_self_ring x y]; simp
        _ = (x * y * z) • (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k)) := by
          rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm z]

/-- Over any commutative ring $k$, the canonical braided algebra `flipBraidedAlgebra k k` satisfies
$H^3_{\mathrm{YBH}}(k, k) = 0$. -/
scoped instance subsingleton_H3YBH_flipBraidedAlgebra_self (k : Type*) [CommRing k] :
    Subsingleton (H3YBH (flipBraidedAlgebra k k).mul (flipBraidedAlgebra k k).yb) := by
  refine Subsingleton.intro fun q₁ q₂ ↦ ?_
  induction q₁ using Quotient.inductionOn' with | h w₁ =>
  induction q₂ using Quotient.inductionOn' with | h w₂ =>
  suffices hzero : ∀ w : ybhThreeCocycles (flipBraidedAlgebra k k).mul
      (flipBraidedAlgebra k k).yb, H3YBH.mk w = 0 by
    exact (hzero w₁).trans (hzero w₂).symm
  rintro ⟨w, hw⟩
  rw [H3YBH.mk_eq_zero_iff]
  let μ := (flipBraidedAlgebra k k).mul
  let R := (flipBraidedAlgebra k k).yb
  let e2 : T2 k k := (1 : k) ⊗ₜ[k] (1 : k)
  let e3 : T3 k k := e2 ⊗ₜ[k] (1 : k)
  let e4 : T4 k k := e3 ⊗ₜ[k] (1 : k)
  have hμ : μ = LinearMap.mul' k k := rfl
  have hR : R = LinearMap.id := by
    apply ext2_self_ring; simp [R, flipBraidedAlgebra_yb]
  let b : k := LinearMap.mul' k k (mul12 (LinearMap.mul' k k) (w.yb e3))
  let a₁ : k := LinearMap.mul' k k (w.yi e3)
  let a₂ : k := LinearMap.mul' k k (w.iy e3)
  let g : k := w.mul e3
  have hwyb : w.yb = b • LinearMap.id := by
    apply ext3_self_ring
    simpa [b, e3, e2] using eq_mul3_smul_e3 (w.yb e3)
  have hwyi : w.yi = a₁ • mul12 μ := by
    apply ext3_self_ring
    simpa [a₁, hμ, e3, e2] using eq_mul_smul_e2 (w.yi e3)
  have hwiy : w.iy = a₂ • mul12 μ := by
    apply ext3_self_ring
    simpa [a₂, hμ, e3, e2] using eq_mul_smul_e2 (w.iy e3)
  have hwmul : w.mul = g • (μ ∘ₗ mul12 μ) := by
    apply ext3_self_ring
    simp [g, hμ, e3, e2]
  rw [mem_ybhThreeCocycles_iff, isYBHThreeCocycle_def] at hw
  have hyi1 : d3YI1 μ R w.yb w.yi e4 = 0 :=
    congr_arg (fun z ↦ z.yi.yi1 e4) hw
  have hyi2 : d3YI2 μ R w.yi w.iy e4 = 0 :=
    congr_arg (fun z ↦ z.yi.yi2 e4) hw
  have hmul4 : d3H μ w.mul e4 = 0 :=
    congr_arg (fun z ↦ z.mul e4) hw
  have hb0 : b = 0 := by
    rw [hR, hwyb, hwyi, d3YI1_def] at hyi1
    simp only [leg12_id, leg23_id, leg12_4_id, leg23_4_id, leg34_4_id,
      end123_4_smul, end234_4_smul, map12_4_smul, map23_4_smul, map12_4_mul12, map23_4_mul12,
      LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply] at hyi1
    have heval : a₁ • mul23_4 μ e4 + a₁ • mul12_4 μ e4 -
        (b • mul12_4 μ (end123_4 LinearMap.id e4) + b • mul12_4 μ (end234_4 LinearMap.id e4)) +
        (b • mul34_4 μ e4 - (a₁ • mul23_4 μ e4 + a₁ • mul12_4 μ e4)) = (-b) • e3 := by
      have hm12 : mul12_4 μ e4 = e3 := by simp [e4, e3, e2, hμ]
      have hm23 : mul23_4 μ e4 = e3 := by simp [e4, e3, e2, hμ]
      have hm34 : mul34_4 μ e4 = e3 := by simp [e4, e3, e2, hμ]
      have hid1 : end123_4 (LinearMap.id : T3 k k →ₗ[k] T3 k k) e4 = e4 := by simp [e4, e3, e2]
      have hid2 : end234_4 (LinearMap.id : T3 k k →ₗ[k] T3 k k) e4 = e4 := by simp [e4, e3, e2]
      rw [hid1, hid2, hm12, hm23, hm34, neg_smul]
      abel
    rw [heval] at hyi1
    have hscalar := congr_arg (fun t ↦ LinearMap.mul' k k (mul12 (LinearMap.mul' k k) t)) hyi1
    simp only [map_smul, map_zero, e3, e2, mul12_tmul, LinearMap.mul'_apply, mul_one,
      smul_eq_mul, neg_eq_zero] at hscalar
    exact hscalar
  have ha12 : a₁ = a₂ := by
    rw [hR, hwyi, hwiy, d3YI2_def] at hyi2
    simp only [leg12_id, leg23_id, leg12_4_id, leg23_4_id, leg34_4_id,
      map12_4_smul, map23_4_smul, map12_4_mul12, map23_4_mul12,
      LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply] at hyi2
    have heval : (a₁ • mul23 μ (mul12_4 μ e4) + a₁ • mul23 μ (mul23_4 μ e4) +
        a₂ • mul12 μ (mul34_4 μ e4)) -
        (a₂ • mul12 μ (mul23_4 μ e4) + a₂ • mul12 μ (mul12_4 μ e4) +
        a₁ • mul12 μ (mul12_4 μ e4)) = (a₁ - a₂) • e2 := by
      have h1 : mul12 μ (mul12_4 μ e4) = e2 := by simp [e4, e3, e2, hμ]
      have h2 : mul12 μ (mul23_4 μ e4) = e2 := by simp [e4, e3, e2, hμ]
      have h3 : mul12 μ (mul34_4 μ e4) = e2 := by simp [e4, e3, e2, hμ]
      have h4 : mul23 μ (mul12_4 μ e4) = e2 := by simp [e4, e3, e2, hμ]
      have h5 : mul23 μ (mul23_4 μ e4) = e2 := by simp [e4, e3, e2, hμ]
      rw [h1, h2, h3, h4, h5, sub_smul]
      abel
    rw [heval] at hyi2
    have hscalar := congr_arg (LinearMap.mul' k k) hyi2
    simp only [map_smul, map_zero, e2, LinearMap.mul'_apply, mul_one, smul_eq_mul,
      sub_eq_zero] at hscalar
    exact hscalar
  have hg0 : g = 0 := by
    rw [hwmul, d3H_smul] at hmul4
    simpa [e4, e3, e2, hμ] using hmul4
  have hmul12_eq_23 : mul12 μ = mul23 μ := by
    apply ext3_self_ring
    simp [hμ]
  change ∃ c : YBHTwoCochain k k, d2YBH μ R c = w
  refine ⟨⟨a₁ • LinearMap.id, 0⟩, ?_⟩
  refine YBHThreeCochain.ext ?_ ?_ ?_ ?_
  · rw [d2YBH_yb, hR, d2YB_def, hwyb, hb0, zero_smul]
    simp only [leg12_id, leg23_id, leg12_smul, leg23_smul, LinearMap.comp_smul, LinearMap.comp_id]
    abel
  · rw [d2YBH_yi, d2YI_mk, hR, hwyi, hmul12_eq_23]
    simp only [mul12_zero, mul23_zero, leg12_id, leg23_id, leg12_smul, leg23_smul,
      LinearMap.comp_zero, LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, zero_add, sub_zero]
    rw [add_sub_cancel_right]
  · rw [d2YBH_iy, d2IY_mk, hR, hwiy, ← ha12, ← hmul12_eq_23]
    simp only [mul12_zero, mul23_zero, leg12_id, leg23_id, leg12_smul, leg23_smul,
      LinearMap.comp_zero, LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, zero_add, sub_zero]
    rw [add_sub_cancel_right]
  · rw [d2YBH_mul]
    dsimp only
    rw [map_zero, hwmul, hg0, zero_smul]

/-- Non-vacuity witness for **Theorem 6.5**, **Lemma 6.6**, and **Corollary 6.7**: over any
nontrivial commutative ring $k$, the nonzero Yang–Baxter Hochschild $2$-cocycle
$c = (0, \mu)$ on `flipBraidedAlgebra k k` integrates to a full compatible formal deformation
tower `D : ∀ n : ℕ, HigherDeformation (flipBraidedAlgebra k k) n` whose first-order deformation is
non-trivial (`(D 1).mulCoeff 1 ≠ 0`). -/
theorem exists_nontrivial_tower_flipBraidedAlgebra_self (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ (c : YBHTwoCochain k k) (hc : IsYBHTwoCocycle (flipBraidedAlgebra k k).mul
        (flipBraidedAlgebra k k).yb c)
      (D : ∀ n : ℕ, HigherDeformation (flipBraidedAlgebra k k) n),
      (D 1).mulCoeff 1 ≠ 0 ∧
        D 1 = HigherDeformation.ofTwoCocycle (flipBraidedAlgebra k k) hc ∧
        ∀ {m n : ℕ} (h : m ≤ n), ExtendsDeformation h (D m) (D n) := by
  let A := flipBraidedAlgebra k k
  let c : YBHTwoCochain k k := ⟨0, A.mul⟩
  have hR : A.yb = LinearMap.id := by
    apply ext2_self_ring; simp [A, flipBraidedAlgebra_yb]
  have hmul12_eq_23 : mul12 A.mul = mul23 A.mul := by
    apply ext3_self_ring; simp [A, flipBraidedAlgebra_mul]
  have hc : IsYBHTwoCocycle A.mul A.yb c := by
    change d2YBH A.mul A.yb c = 0
    refine YBHThreeCochain.ext ?_ ?_ ?_ ?_
    · simp [c]
    · rw [d2YBH_yi, YBHThreeCochain.zero_yi, show c = ⟨0, A.mul⟩ from rfl, d2YI_mk, hR,
        hmul12_eq_23]
      simp only [leg12_id, leg23_id, leg12_zero, leg23_zero, LinearMap.comp_id, LinearMap.id_comp,
        LinearMap.comp_zero, LinearMap.zero_comp, add_zero, sub_self]
    · rw [d2YBH_iy, YBHThreeCochain.zero_iy, show c = ⟨0, A.mul⟩ from rfl, d2IY_mk, hR,
        hmul12_eq_23]
      simp only [leg12_id, leg23_id, leg12_zero, leg23_zero, LinearMap.comp_id, LinearMap.id_comp,
        LinearMap.comp_zero, LinearMap.zero_comp, add_zero, sub_self]
    · rw [d2YBH_mul, YBHThreeCochain.zero_mul, show c.mul = A.mul from rfl, d2H_def, hmul12_eq_23]
      abel
  obtain ⟨D, hD1, htower⟩ := exists_tower_of_subsingleton_H3YBH A hc
  have hne : (D 1).mulCoeff 1 ≠ 0 := by
    rw [hD1, HigherDeformation.ofTwoCocycle_mulCoeff_one]
    intro h0
    have heval := LinearMap.congr_fun h0 ((1 : k) ⊗ₜ[k] (1 : k))
    simp [c, A, flipBraidedAlgebra_mul] at heval
  exact ⟨c, hc, D, hne, hD1, htower⟩

end NonVacuityWitness

end Papers.arxiv_2305_04173
