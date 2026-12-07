module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Damadi, Golnaz Moharrer, Mostafa
   Cham, "The Backpropagation algorithm for a math student", arXiv:2301.09977 (v3),
   https://arxiv.org/abs/2301.09977v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.JacobianHessian.Matrices
public import PaperLib.InformationTheory.Entropy.CrossEntropyLoss
public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Diagonal

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Activation Functions, Loss Functions, and Layer Gradients

This module formalizes the activation functions, loss functions, activation Jacobians, and
output-layer / single-layer gradient formulas of `arXiv:2301.09977v3` directly on canonical
`Mathlib` and `PaperLib` carriers (`Real.sigmoid`, `InformationTheory.softmax`,
`Optimization.binaryCrossEntropy`, `InformationTheory.crossEntropy`, `InformationTheory.seLoss`,
`InformationTheory.vecSeLoss`, `NeuralNetwork.multidimAct`, `NeuralNetwork.relu`,
`CalculusMatrix.euclideanJacobianMat`, and `gradient`):

1. **Univariate and vector activation functions (Appendix B)**: recalls the exponential-ratio
   identity `sigmoid_eq_exp_div` and derivative formula `deriv_sigmoid_eq` for `Real.sigmoid`,
   recalls simplex sum and interval
   bounds (`sum_softmax`, `softmax_pos`, `softmax_le_one`, `softmax_lt_one`,
   `softmax_mem_Ioo_of_three_le`) for `InformationTheory.softmax`, and derives its exact `c × c`
   Euclidean Jacobian matrix (`differentiableAt_softmax_euclid`, `jacobian_softmax`).
2. **Coordinatewise multidimensional activations and ReLU Jacobian (Subsection 3.4)**: proves
   Fréchet differentiability (`differentiableAt_elemAct`, `differentiableAt_elemAct_relu`) and
   the diagonal Euclidean Jacobian formula (`jacobian_elemAct`) for `NeuralNetwork.multidimAct`,
   specializing to the `0`/`1` diagonal indicator matrix for `NeuralNetwork.relu`
   (`jacobian_elemAct_relu`) and row-filtering under left multiplication
   (`jacobian_elemAct_relu_mul`).
3. **Loss functions (Appendix C)**:
   recalls nonnegativity and convexity of `Optimization.binaryCrossEntropy` (`bceLoss_nonneg`,
   `convexOn_bceLoss`), nonnegativity of `InformationTheory.crossEntropy` composed with
   `InformationTheory.softmax` (`ceLoss_softmax_nonneg`), nonnegativity of
   `InformationTheory.seLoss` (`seLoss_nonneg`), and the squared Euclidean norm identity
   `vecSeLoss_eq_norm_sq` for `InformationTheory.vecSeLoss`.
4. **Activation–loss combinations and one-layer network gradients (Table 1, Table 2, Appendix D)**:
   proves differentiability and exact output-layer and affine-parameter gradients for Sigmoid + BCE
   (`differentiableAt_bceLoss_sigmoid`, `deriv_bceLoss_sigmoid`, `gradient_bceLoss_sigmoid_inner`,
   `gradient_bceLoss_sigmoid_affine`), Softmax + CE (`differentiableAt_ceLoss_softmax`,
   `gradient_ceLoss_softmax`, `gradient_ceLoss_softmax_oneHot`,
   `gradient_ceLoss_softmax_oneHot_of_three_le`), and Identity + SE (`gradient_seLoss_inner`,
   `gradient_seLoss_affine`, `differentiableAt_vecSeLoss`, `gradient_vecSeLoss`), and specializes
   them to all four one-layer models of Table 2 in both inner-product and expanded coordinate
   forms, together with a concrete non-degenerate witness `exists_activation_loss_gradient_witness`.

## Source correspondence

From `IJCNN2023_conference.tex` (`arXiv:2301.09977v3`), proved
under standard Lean axioms:

- Subsection 3.4 (`Jacobian of activation functions`, lines 937–1002): `differentiableAt_elemAct`,
  `differentiableAt_elemAct_relu`, `jacobian_elemAct`, `jacobian_elemAct_relu`,
  `jacobian_elemAct_relu_mul`.
- Table 1 (`\label{tab:activaionllosscombination}`,
  `tables/last-layer_activation_and_loss_combination.tex`): `differentiableAt_bceLoss_sigmoid`,
  `deriv_bceLoss_sigmoid`, `differentiableAt_ceLoss_softmax`, `gradient_ceLoss_softmax`,
  `vecSeLoss_eq_norm_sq`, `differentiableAt_vecSeLoss`, `gradient_vecSeLoss`.
- Table 2 (`\label{tab:onelayernetworks}`, `tables/one_layer_networks.tex`):
  `gradient_simpleLinearRegression`, `gradient_simpleLinearRegression_inner`,
  `gradient_simpleBinaryClassifier`, `gradient_simpleBinaryClassifier_inner`,
  `gradient_multipleLinearRegression`, `gradient_multipleLinearRegression_inner`,
  `gradient_logisticRegression`, `gradient_logisticRegression_inner`.
- Appendix B (`\label{def:sigmoid}`, `definitions/sigmoid_function.tex`): `sigmoid_eq_exp_div`,
  `deriv_sigmoid_eq`.
- Appendix B (`\label{def:softmax}`, `definitions/softmax_function.tex`): `sum_softmax`,
  `softmax_pos`, `softmax_le_one`, `softmax_lt_one`, `softmax_mem_Ioo_of_three_le`,
  `differentiableAt_softmax_euclid`, `jacobian_softmax`.
- Appendix C (`\label{def:BCE}`, lines 1090–1112):
  `bceLoss_nonneg`, `convexOn_bceLoss`, `ceLoss_softmax_nonneg`, `seLoss_nonneg`,
  `vecSeLoss_eq_norm_sq`.
- Appendix D.1 (`\label{subappend:gradBCE}`, lines 1121–1314): `gradient_bceLoss_sigmoid_inner`,
  `gradient_bceLoss_sigmoid_affine`.
- Appendix D.2 (`\label{subappend:gradCE}`, lines 1318–1418): `gradient_ceLoss_softmax`,
  `gradient_ceLoss_softmax_oneHot`, `gradient_ceLoss_softmax_oneHot_of_three_le`.
- Appendix D.3 (`\label{subappend:gradMSE}`, lines 1421–1460): `gradient_seLoss_inner`,
  `gradient_seLoss_affine`.

## Source notes

- In `IJCNN2023_conference.tex:1319`, the statement writes
  $\mathbf{z} \in \mathbb{R}^n$ while taking $\bm{\sigma}(\mathbf{z}) \in \mathbb{R}^c$;
  `differentiableAt_ceLoss_softmax` and `gradient_ceLoss_softmax` use the matching dimension
  `z : EuclideanSpace ℝ (Fin c)`.
- In `definitions/softmax_function.tex:2` and `definitions/cross_entropy_loss.tex:2`, softmax and
  cross-entropy are stated for multi-class $c \ge 3$; the theorems below hold for all
  `[NeZero c]`, with explicit `3 ≤ c` corollaries (`softmax_mem_Ioo_of_three_le`,
  `gradient_ceLoss_softmax_oneHot_of_three_le`).
- In `tables/one_layer_networks.tex:142,158,215,238`, the predictions and gradients for the
  Simple Binary Classifier and Logistic Regression write $\sigma(\bm{\theta}^\top\mathbf{x})$
  where $\bm{\theta}=[\mathbf{w}^\top, b]^\top$ has dimension $n+1$ and $\mathbf{x}$ has dimension
  $n$, denoting the augmented inner product $\langle \bm{\theta}, [\mathbf{x}^\top, 1]^\top \rangle
  = \mathbf{w}^\top\mathbf{x}+b$; both the inner-product and expanded-sum forms are formalized.
-/

public section

namespace Papers.arxiv_2301_09977

open scoped Gradient Matrix InnerProductSpace
open PaperLib

/-! ### Private Euclidean Calculus Bridges -/

section PrivateBridges

private lemma gradient_ofLp_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∇ f x).ofLp j = fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
  have hinner :
      ⟪∇ f x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f x))
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [← hinner, PiLp.inner_apply]
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma fderiv_comp_equiv_single {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x.ofLp) (j : Fin n) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦ g u.ofLp) x
        (EuclideanSpace.single j (1 : ℝ)) =
      fderiv ℝ g x.ofLp (Pi.single j (1 : ℝ)) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hfun : (fun u : EuclideanSpace ℝ (Fin n) ↦ g u.ofLp) = g ∘ e := rfl
  have hg' : DifferentiableAt ℝ g (e x) := hg
  rw [hfun, fderiv_comp x hg' e.differentiableAt, e.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1

private lemma hasGradientAt_comp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v θ : E) {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' ⟪θ, v⟫_ℝ) :
    HasGradientAt (fun t : E ↦ g ⟪t, v⟫_ℝ) (g' • v) θ := by
  have hlin : HasFDerivAt (fun t : E ↦ ⟪t, v⟫_ℝ) (InnerProductSpace.toDual ℝ E v) θ := by
    have heq : (fun t : E ↦ ⟪t, v⟫_ℝ) = fun t : E ↦ (InnerProductSpace.toDual ℝ E v) t := by
      ext t
      simpa using real_inner_comm v t
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E v).hasFDerivAt
  have hcomp : HasFDerivAt (fun t : E ↦ g ⟪t, v⟫_ℝ) (g' • InnerProductSpace.toDual ℝ E v) θ :=
    hg.comp_hasFDerivAt θ hlin
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa [map_smul] using hcomp

private lemma inner_append_one_eq {d : ℕ} (t : EuclideanSpace ℝ (Fin (d + 1))) (x : Fin d → ℝ) :
    ⟪t, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ =
      (∑ j : Fin d, t.ofLp (Fin.castAdd 1 j) * x j) + t.ofLp (Fin.natAdd d (0 : Fin 1)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [Fin.append_left, Fin.append_right, RCLike.inner_apply, conj_trivial, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma inner_append_w_b_eq {d : ℕ} (w x : Fin d → ℝ) (b : ℝ) :
    ⟪WithLp.toLp 2 (Fin.append w (fun _ : Fin 1 ↦ b)),
        WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ =
      (∑ j : Fin d, w j * x j) + b := by
  rw [inner_append_one_eq]
  simp [Fin.append_left, Fin.append_right]

end PrivateBridges

/-! ### Appendix B: Sigmoid and Softmax Activation Functions -/

section SigmoidAndSoftmax

/-- Exponential-ratio identity for the logistic sigmoid:
`Real.sigmoid x = Real.exp x / (1 + Real.exp x)`. -/
theorem sigmoid_eq_exp_div (x : ℝ) :
    Real.sigmoid x = Real.exp x / (1 + Real.exp x) :=
  InformationTheory.sigmoid_eq_exp_div x

/-- Derivative of the univariate logistic sigmoid:
`deriv Real.sigmoid x = Real.sigmoid x * (1 - Real.sigmoid x)`. -/
theorem deriv_sigmoid_eq (x : ℝ) :
    deriv Real.sigmoid x = Real.sigmoid x * (1 - Real.sigmoid x) :=
  InformationTheory.deriv_sigmoid_eq x

/-- The components of `InformationTheory.softmax z` sum to `1` whenever `c ≥ 1`. -/
theorem sum_softmax {c : ℕ} [NeZero c] (z : Fin c → ℝ) :
    ∑ i : Fin c, InformationTheory.softmax z i = 1 :=
  InformationTheory.sum_softmax z

/-- Every component of `InformationTheory.softmax z` is strictly positive whenever `c ≥ 1`. -/
theorem softmax_pos {c : ℕ} [NeZero c] (z : Fin c → ℝ) (i : Fin c) :
    0 < InformationTheory.softmax z i :=
  InformationTheory.softmax_pos z i

/-- Every component of `InformationTheory.softmax z` is at most `1`. -/
theorem softmax_le_one {c : ℕ} (z : Fin c → ℝ) (i : Fin c) :
    InformationTheory.softmax z i ≤ 1 :=
  InformationTheory.softmax_le_one z i

/-- Every component of `InformationTheory.softmax z` is strictly less than `1` whenever `1 < c`. -/
theorem softmax_lt_one {c : ℕ} (hc : 1 < c) (z : Fin c → ℝ) (i : Fin c) :
    InformationTheory.softmax z i < 1 := by
  let j : Fin c := if i.val = 0 then ⟨1, hc⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hi0 : i.val = 0 <;> simp [j, hi0] at hv
  have hle :
      Real.exp (z i) + Real.exp (z j) ≤ ∑ k : Fin c, Real.exp (z k) :=
    Finset.add_le_sum (fun k _ ↦ Real.exp_nonneg (z k))
      (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hlt : Real.exp (z i) < ∑ k : Fin c, Real.exp (z k) :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (Real.exp_pos (z j))) hle
  rw [InformationTheory.softmax_apply]
  exact (div_lt_one (lt_trans (Real.exp_pos _) hlt)).mpr hlt

/-- For multi-class classification (`3 ≤ c`), every component of `InformationTheory.softmax z` lies
in the open unit interval `(0, 1)`. -/
theorem softmax_mem_Ioo_of_three_le {c : ℕ} (hc : 3 ≤ c) (z : Fin c → ℝ) (i : Fin c) :
    InformationTheory.softmax z i ∈ Set.Ioo (0 : ℝ) 1 := by
  have : NeZero c := ⟨by omega⟩
  exact ⟨softmax_pos z i, softmax_lt_one (by omega) z i⟩

private lemma hasFDerivAt_exp_pi {c : ℕ} (z : Fin c → ℝ) (i : Fin c) :
    HasFDerivAt (fun u : Fin c → ℝ ↦ Real.exp (u i))
      ((Real.exp (z i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) i) z :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) i).hasFDerivAt (x := z)).exp

private lemma hasFDerivAt_sum_exp_pi {c : ℕ} (z : Fin c → ℝ) :
    HasFDerivAt (fun u : Fin c → ℝ ↦ ∑ k : Fin c, Real.exp (u k))
      (∑ k : Fin c,
        (Real.exp (z k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) k) z :=
  HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_exp_pi z k

private lemma hasFDerivAt_softmax_coord {c : ℕ} (z : Fin c → ℝ) (i : Fin c) :
    HasFDerivAt (fun u : Fin c → ℝ ↦ InformationTheory.softmax u i)
      ((Real.exp (z i)) •
          (-((∑ k : Fin c, Real.exp (z k)) ^ 2)⁻¹ •
            (∑ k : Fin c,
              (Real.exp (z k)) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) k)) +
        (∑ k : Fin c, Real.exp (z k))⁻¹ •
          ((Real.exp (z i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) i)) z := by
  have hS : (∑ k : Fin c, Real.exp (z k)) ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos (z k)) ⟨i, Finset.mem_univ i⟩).ne'
  have hmul :
      (fun u : Fin c → ℝ ↦ InformationTheory.softmax u i) =
        fun u ↦ Real.exp (u i) * (∑ k : Fin c, Real.exp (u k))⁻¹ := by
    ext u
    rw [InformationTheory.softmax_apply, div_eq_mul_inv]
  rw [hmul]
  exact (hasFDerivAt_exp_pi z i).mul
    ((hasDerivAt_inv hS).comp_hasFDerivAt z (hasFDerivAt_sum_exp_pi z))

private lemma hasFDerivAt_softmax_pi {c : ℕ} (z : Fin c → ℝ) :
    HasFDerivAt (InformationTheory.softmax : (Fin c → ℝ) → (Fin c → ℝ))
      (ContinuousLinearMap.pi fun i : Fin c ↦
        (Real.exp (z i)) •
            (-((∑ k : Fin c, Real.exp (z k)) ^ 2)⁻¹ •
              (∑ k : Fin c,
                (Real.exp (z k)) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) k)) +
          (∑ k : Fin c, Real.exp (z k))⁻¹ •
            ((Real.exp (z i)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) i)) z :=
  hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_softmax_coord z i

/-- The Euclidean softmax map `u ↦ WithLp.toLp 2 (InformationTheory.softmax u.ofLp)` is Fréchet
differentiable everywhere on `EuclideanSpace ℝ (Fin c)`. -/
theorem differentiableAt_softmax_euclid {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) :
    DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin c) ↦ WithLp.toLp 2 (InformationTheory.softmax u.ofLp)) z := by
  let e : EuclideanSpace ℝ (Fin c) ≃L[ℝ] (Fin c → ℝ) := EuclideanSpace.equiv (Fin c) ℝ
  have hfun :
      (fun u : EuclideanSpace ℝ (Fin c) ↦ WithLp.toLp 2 (InformationTheory.softmax u.ofLp)) =
        e.symm ∘ InformationTheory.softmax ∘ e := rfl
  rw [hfun]
  exact e.symm.differentiableAt.comp z
    ((hasFDerivAt_softmax_pi z.ofLp).differentiableAt.comp z e.differentiableAt)

/-- Jacobian matrix of `InformationTheory.softmax` on `EuclideanSpace ℝ (Fin c)`:
`J_z σ(z)_{i, j} = σ(z)_i (δ_{i, j} - σ(z)_j)`. -/
theorem jacobian_softmax {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) (i j : Fin c) :
    CalculusMatrix.euclideanJacobianMat
        (fun u : EuclideanSpace ℝ (Fin c) ↦ WithLp.toLp 2 (InformationTheory.softmax u.ofLp))
        z i j =
      InformationTheory.softmax z.ofLp i *
        ((if i = j then 1 else 0) - InformationTheory.softmax z.ofLp j) := by
  rw [CalculusMatrix.euclideanJacobianMat_eq_jacobianMat, CalculusMatrix.jacobianMat_apply]
  have hfun :
      (fun y : Fin c → ℝ ↦ (WithLp.toLp 2 (InformationTheory.softmax y)).ofLp) =
        InformationTheory.softmax := rfl
  rw [hfun, (hasFDerivAt_softmax_pi z.ofLp).fderiv]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  have hsum_single :
      (∑ k : Fin c, Real.exp (z.ofLp k) * (if k = j then (1 : ℝ) else 0)) =
        Real.exp (z.ofLp j) := by
    simp [mul_ite]
  rw [hsum_single]
  set S : ℝ := ∑ k : Fin c, Real.exp (z.ofLp k)
  have hS : S ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos (z.ofLp k)) ⟨i, Finset.mem_univ i⟩).ne'
  rw [InformationTheory.softmax_apply, InformationTheory.softmax_apply]
  change Real.exp (z.ofLp i) * (-(S ^ 2)⁻¹ * Real.exp (z.ofLp j)) +
      S⁻¹ * (Real.exp (z.ofLp i) * if i = j then 1 else 0) =
    Real.exp (z.ofLp i) / S * ((if i = j then 1 else 0) - Real.exp (z.ofLp j) / S)
  field_simp [hS]
  ring

end SigmoidAndSoftmax

/-! ### Subsection 3.4: Coordinatewise Activation Jacobian and ReLU Sparsity -/

section ElemActivationJacobian

private lemma hasFDerivAt_multidimAct_pi {d : ℕ} {f : ℝ → ℝ} {z : Fin d → ℝ}
    (hf : ∀ i : Fin d, DifferentiableAt ℝ f (z i)) :
    HasFDerivAt (NeuralNetwork.multidimAct f)
      (ContinuousLinearMap.pi fun i : Fin d ↦
        (deriv f (z i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) z := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hcomp :
      (fun u : Fin d → ℝ ↦ NeuralNetwork.multidimAct f u i) =
        f ∘ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i := rfl
  rw [hcomp]
  exact (hf i).hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt

/-- Coordinatewise activation `NeuralNetwork.multidimAct f` lifted to `EuclideanSpace ℝ (Fin d)`
is Fréchet differentiable at `z` whenever `f` is differentiable at each coordinate `z.ofLp i`. -/
theorem differentiableAt_elemAct {d : ℕ} {f : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin d, DifferentiableAt ℝ f (z.ofLp i)) :
    DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (NeuralNetwork.multidimAct f u.ofLp))
      z := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hfun :
      (fun u : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (NeuralNetwork.multidimAct f u.ofLp)) =
        e.symm ∘ NeuralNetwork.multidimAct f ∘ e := rfl
  rw [hfun]
  exact e.symm.differentiableAt.comp z
    ((hasFDerivAt_multidimAct_pi hf).differentiableAt.comp z e.differentiableAt)

/-- If `f : ℝ → ℝ` is differentiable at every coordinate `z.ofLp i`, then the Euclidean Jacobian
matrix of coordinatewise activation `NeuralNetwork.multidimAct f` at `z` is the diagonal matrix
with diagonal entries `deriv f (z.ofLp i)`. -/
theorem jacobian_elemAct {d : ℕ} {f : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin d, DifferentiableAt ℝ f (z.ofLp i)) :
    CalculusMatrix.euclideanJacobianMat
        (fun u : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (NeuralNetwork.multidimAct f u.ofLp))
        z =
      Matrix.diagonal (fun i ↦ deriv f (z.ofLp i)) := by
  rw [CalculusMatrix.euclideanJacobianMat_eq_jacobianMat]
  have hfun :
      (fun y : Fin d → ℝ ↦ (WithLp.toLp 2 (NeuralNetwork.multidimAct f y)).ofLp) =
        NeuralNetwork.multidimAct f := rfl
  rw [hfun]
  ext i j
  rw [CalculusMatrix.jacobianMat_apply, (hasFDerivAt_multidimAct_pi hf).fderiv,
    Matrix.diagonal_apply]
  simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp

private lemma hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt NeuralNetwork.relu 1 x := by
  have hev : NeuralNetwork.relu =ᶠ[nhds x] id := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact NeuralNetwork.relu_eq_self_of_nonneg (le_of_lt hy)
  exact (hasDerivAt_id x).congr_of_eventuallyEq hev

private lemma hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt NeuralNetwork.relu 0 x := by
  have hev : NeuralNetwork.relu =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact NeuralNetwork.relu_eq_zero_of_nonpos (le_of_lt hy)
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_relu_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt NeuralNetwork.relu (if 0 < x then (1 : ℝ) else 0) x := by
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    exact hasDerivAt_relu_of_neg hneg
  · exact absurd hzero hx
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact hasDerivAt_relu_of_pos hpos

/-- Coordinatewise ReLU `NeuralNetwork.multidimAct NeuralNetwork.relu` lifted to
`EuclideanSpace ℝ (Fin d)` is Fréchet differentiable at any `z` with nonzero coordinates. -/
theorem differentiableAt_elemAct_relu {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ i : Fin d, z.ofLp i ≠ 0) :
    DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu u.ofLp)) z :=
  differentiableAt_elemAct fun i ↦ (hasDerivAt_relu_of_ne_zero (hz i)).differentiableAt

/-- Away from zero coordinates (`∀ i, z.ofLp i ≠ 0`), the Euclidean Jacobian matrix of
coordinatewise ReLU is the diagonal `0`/`1` indicator matrix with `1` on strictly positive entries
and `0` on strictly negative entries. -/
theorem jacobian_elemAct_relu {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ i : Fin d, z.ofLp i ≠ 0) :
    CalculusMatrix.euclideanJacobianMat
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu u.ofLp)) z =
      Matrix.diagonal (fun i ↦ if 0 < z.ofLp i then (1 : ℝ) else 0) := by
  rw [jacobian_elemAct (fun i ↦ (hasDerivAt_relu_of_ne_zero (hz i)).differentiableAt)]
  congr 1
  ext i
  exact (hasDerivAt_relu_of_ne_zero (hz i)).deriv

/-- Left-multiplying any matrix `W` by the ReLU activation Jacobian at `z` retains rows where
`0 < z.ofLp i` and zeros out rows where `z.ofLp i < 0`. -/
theorem jacobian_elemAct_relu_mul {d m : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ i : Fin d, z.ofLp i ≠ 0) (W : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin m) :
    (CalculusMatrix.euclideanJacobianMat
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu u.ofLp)) z * W) i j =
      if 0 < z.ofLp i then W i j else 0 := by
  rw [jacobian_elemAct_relu hz, Matrix.diagonal_mul]
  split_ifs <;> simp

end ElemActivationJacobian

/-! ### Appendix C: Loss Functions (`def:BCE`, `def:CE`, `def:SE`) -/

section LossProperties

/-- Binary cross-entropy `Optimization.binaryCrossEntropy` is nonnegative for `y ∈ [0, 1]` and
`yHat ∈ (0, 1)`. -/
theorem bceLoss_nonneg {y yHat : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hp0 : 0 < yHat) (hp1 : yHat < 1) : 0 ≤ Optimization.binaryCrossEntropy y yHat :=
  Optimization.binaryCrossEntropy_nonneg_of_mem ⟨hy0, hy1⟩ ⟨hp0, hp1⟩

/-- For any target `y ∈ [0, 1]`, binary cross-entropy
`yHat ↦ Optimization.binaryCrossEntropy y yHat` is convex on the open interval `(0, 1)`. -/
theorem convexOn_bceLoss {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (Optimization.binaryCrossEntropy y) :=
  Optimization.convexOn_binaryCrossEntropy hy0 hy1

/-- For any nonnegative target vector `y`, categorical cross-entropy
`InformationTheory.crossEntropy` evaluated at `InformationTheory.softmax z.ofLp` is nonnegative. -/
theorem ceLoss_softmax_nonneg {c : ℕ} [NeZero c] {y : EuclideanSpace ℝ (Fin c)}
    (hy : ∀ i : Fin c, 0 ≤ y.ofLp i) (z : EuclideanSpace ℝ (Fin c)) :
    0 ≤ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp) :=
  InformationTheory.crossEntropy_softmax_nonneg hy z.ofLp

/-- Scalar squared error `InformationTheory.seLoss` is everywhere nonnegative. -/
theorem seLoss_nonneg (y yHat : ℝ) : 0 ≤ InformationTheory.seLoss y yHat :=
  InformationTheory.seLoss_nonneg y yHat

/-- Vector squared error `InformationTheory.vecSeLoss` equals the squared Euclidean norm
`‖y - yHat‖ ^ 2`. -/
theorem vecSeLoss_eq_norm_sq {m : ℕ} (y yHat : EuclideanSpace ℝ (Fin m)) :
    InformationTheory.vecSeLoss y.ofLp yHat.ofLp = ‖y - yHat‖ ^ 2 := by
  rw [InformationTheory.vecSeLoss_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

end LossProperties

/-! ### Table 1 and Appendix D: Activation–Loss Gradients -/

section ActivationLossGradients

/-- Binary cross-entropy `Optimization.binaryCrossEntropy` composed with `Real.sigmoid` is
differentiable everywhere on `ℝ`. -/
theorem differentiableAt_bceLoss_sigmoid (y z : ℝ) :
    DifferentiableAt ℝ (fun t ↦ Optimization.binaryCrossEntropy y (Real.sigmoid t)) z :=
  Optimization.differentiableAt_binaryCrossEntropy_sigmoid y z

/-- Derivative of binary cross-entropy `Optimization.binaryCrossEntropy` composed with
`Real.sigmoid`: `d/dz BCE(y, σ(z)) = -(y - σ(z))`. -/
theorem deriv_bceLoss_sigmoid (y z : ℝ) :
    deriv (fun t ↦ Optimization.binaryCrossEntropy y (Real.sigmoid t)) z =
      -(y - Real.sigmoid z) :=
  Optimization.deriv_binaryCrossEntropy_sigmoid y z

/-- Inner-product form of the single-layer Sigmoid + BCE parameter gradient:
`∇_θ BCE(y, σ(⟨θ, [xᵀ, 1]ᵀ⟩)) = -(y - σ(⟨θ, [xᵀ, 1]ᵀ⟩)) [xᵀ, 1]ᵀ`. -/
theorem gradient_bceLoss_sigmoid_inner {d : ℕ} (x : Fin d → ℝ) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    ∇ (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Optimization.binaryCrossEntropy y
          (Real.sigmoid ⟪t, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ)) θ =
      -(y - Real.sigmoid ⟪θ, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ) •
        WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  (hasGradientAt_comp_inner (WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))) θ
    (Optimization.hasDerivAt_binaryCrossEntropy_sigmoid y _)).gradient

/-- Expanded coordinate form of the single-layer Sigmoid + BCE parameter gradient for
`θ = [wᵀ, b]ᵀ` and preactivation `wᵀ x + b`:
`∇_θ BCE(y, σ(wᵀ x + b)) = -(y - σ(wᵀ x + b)) [xᵀ, 1]ᵀ`. -/
theorem gradient_bceLoss_sigmoid_affine {d : ℕ} (x : Fin d → ℝ) (y : ℝ) (w : Fin d → ℝ) (b : ℝ) :
    (∇ (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Optimization.binaryCrossEntropy y (Real.sigmoid
          ((∑ j : Fin d, t.ofLp (Fin.castAdd 1 j) * x j) +
            t.ofLp (Fin.natAdd d (0 : Fin 1)))))
      (WithLp.toLp 2 (Fin.append w (fun _ : Fin 1 ↦ b)))).ofLp =
      -(y - Real.sigmoid ((∑ j : Fin d, w j * x j) + b)) •
        Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  have hbase :=
    congrArg WithLp.ofLp
      (gradient_bceLoss_sigmoid_inner x y (WithLp.toLp 2 (Fin.append w (fun _ : Fin 1 ↦ b))))
  have hfn :
      (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Optimization.binaryCrossEntropy y
          (Real.sigmoid ⟪t, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ)) =
      (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Optimization.binaryCrossEntropy y (Real.sigmoid
          ((∑ j : Fin d, t.ofLp (Fin.castAdd 1 j) * x j) +
            t.ofLp (Fin.natAdd d (0 : Fin 1))))) := by
    ext t
    rw [inner_append_one_eq]
  rw [hfn, inner_append_w_b_eq] at hbase
  simpa using hbase

/-- Categorical cross-entropy `InformationTheory.crossEntropy` composed with
`InformationTheory.softmax` is Fréchet differentiable at every logit vector
`z : EuclideanSpace ℝ (Fin c)` when `∑ i, y_i = 1`. -/
theorem differentiableAt_ceLoss_softmax {c : ℕ} [NeZero c]
    (y z : EuclideanSpace ℝ (Fin c)) (hy : ∑ i : Fin c, y.ofLp i = 1) :
    DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin c) ↦
        InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax u.ofLp)) z :=
  (InformationTheory.differentiableAt_crossEntropy_softmax y.ofLp z.ofLp hy).comp z
    (EuclideanSpace.equiv (Fin c) ℝ).differentiableAt

/-- When the target distribution `y` satisfies `∑ i, y_i = 1`, the Euclidean gradient of
`InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp)` with respect to the
logits `z` is `-(y - softmax z)`. -/
theorem gradient_ceLoss_softmax {c : ℕ} [NeZero c] (y z : EuclideanSpace ℝ (Fin c))
    (hy : ∑ i : Fin c, y.ofLp i = 1) :
    (∇ (fun u : EuclideanSpace ℝ (Fin c) ↦
        InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax u.ofLp)) z).ofLp =
      -(y.ofLp - InformationTheory.softmax z.ofLp) := by
  ext j
  rw [gradient_ofLp_apply,
    fderiv_comp_equiv_single
      (InformationTheory.differentiableAt_crossEntropy_softmax y.ofLp z.ofLp hy) j,
    InformationTheory.fderiv_crossEntropy_softmax_apply y.ofLp z.ofLp hy j]
  rfl

/-- For a one-hot target vector `y = EuclideanSpace.single j 1`, the Euclidean gradient of
categorical cross-entropy `InformationTheory.crossEntropy` composed with softmax is
`-(e_j - softmax z)`. -/
theorem gradient_ceLoss_softmax_oneHot {c : ℕ} [NeZero c] (j : Fin c)
    (z : EuclideanSpace ℝ (Fin c)) :
    (∇ (fun u : EuclideanSpace ℝ (Fin c) ↦
        InformationTheory.crossEntropy (EuclideanSpace.single j (1 : ℝ)).ofLp
          (InformationTheory.softmax u.ofLp)) z).ofLp =
      -((EuclideanSpace.single j (1 : ℝ)).ofLp - InformationTheory.softmax z.ofLp) := by
  refine gradient_ceLoss_softmax (EuclideanSpace.single j (1 : ℝ)) z ?_
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Multi-class (`3 ≤ c`) specialization of `gradient_ceLoss_softmax_oneHot` for a one-hot target
vector `e_j`. -/
theorem gradient_ceLoss_softmax_oneHot_of_three_le {c : ℕ} (hc : 3 ≤ c) (j : Fin c)
    (z : EuclideanSpace ℝ (Fin c)) :
    (∇ (fun u : EuclideanSpace ℝ (Fin c) ↦
        InformationTheory.crossEntropy (EuclideanSpace.single j (1 : ℝ)).ofLp
          (InformationTheory.softmax u.ofLp)) z).ofLp =
      -((EuclideanSpace.single j (1 : ℝ)).ofLp - InformationTheory.softmax z.ofLp) := by
  have : NeZero c := ⟨by omega⟩
  exact gradient_ceLoss_softmax_oneHot j z

private lemma hasDerivAt_seLoss (y s : ℝ) :
    HasDerivAt (fun t ↦ InformationTheory.seLoss y t) (-2 * (y - s)) s := by
  have hsub : HasDerivAt (fun t ↦ y - t) (-1) s := (hasDerivAt_id s).const_sub y
  have hpow := hsub.pow 2
  convert hpow using 1
  · ext t; simp
  · ring

/-- Inner-product form of the single-layer linear predictor squared-error parameter gradient:
`∇_θ SE(y, ⟨θ, [xᵀ, 1]ᵀ⟩) = -2 (y - ⟨θ, [xᵀ, 1]ᵀ⟩) [xᵀ, 1]ᵀ`. -/
theorem gradient_seLoss_inner {d : ℕ} (x : Fin d → ℝ) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    ∇ (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
        InformationTheory.seLoss y
          ⟪t, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ) θ =
      (-2 * (y - ⟪θ, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ)) •
        WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  (hasGradientAt_comp_inner (WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))) θ
    (hasDerivAt_seLoss y _)).gradient

/-- Expanded coordinate form of the single-layer linear predictor squared-error parameter gradient
for `θ = [wᵀ, b]ᵀ`:
`∇_θ SE(y, wᵀ x + b) = -2 (y - (wᵀ x + b)) [xᵀ, 1]ᵀ`. -/
theorem gradient_seLoss_affine {d : ℕ} (x : Fin d → ℝ) (y : ℝ) (w : Fin d → ℝ) (b : ℝ) :
    (∇ (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
        InformationTheory.seLoss y ((∑ j : Fin d, t.ofLp (Fin.castAdd 1 j) * x j) +
          t.ofLp (Fin.natAdd d (0 : Fin 1))))
      (WithLp.toLp 2 (Fin.append w (fun _ : Fin 1 ↦ b)))).ofLp =
      (-2 * (y - ((∑ j : Fin d, w j * x j) + b))) • Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  have hbase :=
    congrArg WithLp.ofLp
      (gradient_seLoss_inner x y (WithLp.toLp 2 (Fin.append w (fun _ : Fin 1 ↦ b))))
  have hfn :
      (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
        InformationTheory.seLoss y
          ⟪t, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ) =
      (fun t : EuclideanSpace ℝ (Fin (d + 1)) ↦
        InformationTheory.seLoss y ((∑ j : Fin d, t.ofLp (Fin.castAdd 1 j) * x j) +
          t.ofLp (Fin.natAdd d (0 : Fin 1)))) := by
    ext t
    rw [inner_append_one_eq]
  rw [hfn, inner_append_w_b_eq] at hbase
  simpa using hbase

/-- Vector squared error `u ↦ InformationTheory.vecSeLoss y.ofLp u.ofLp` is Fréchet
differentiable everywhere on `EuclideanSpace ℝ (Fin m)`. -/
theorem differentiableAt_vecSeLoss {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin m) ↦ InformationTheory.vecSeLoss y.ofLp u.ofLp) z :=
  (InformationTheory.differentiableAt_vecSeLoss y.ofLp z.ofLp).comp z
    (EuclideanSpace.equiv (Fin m) ℝ).differentiableAt

/-- For `InformationTheory.vecSeLoss y.ofLp z.ofLp = ∑ i, (y_i - z_i)^2`, the Euclidean gradient
with respect to `z` is `-2 (y - z)`. -/
theorem gradient_vecSeLoss {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    (∇ (fun u : EuclideanSpace ℝ (Fin m) ↦ InformationTheory.vecSeLoss y.ofLp u.ofLp) z).ofLp =
      (-2 : ℝ) • (y.ofLp - z.ofLp) := by
  ext j
  rw [gradient_ofLp_apply,
    fderiv_comp_equiv_single (InformationTheory.differentiableAt_vecSeLoss y.ofLp z.ofLp) j,
    InformationTheory.fderiv_vecSeLoss_apply y.ofLp z.ofLp j]
  rfl

end ActivationLossGradients

/-! ### Table 2: One-Layer Network Gradient Specializations (`tab:onelayernetworks`) -/

section OneLayerNetworks

/-- Simple Linear Regression (inner-product form): for scalar input `x : ℝ`, parameter vector
`θ : EuclideanSpace ℝ (Fin 2)`, prediction `ŷ = ⟨θ, [x, 1]ᵀ⟩`, and squared-error loss,
`∇_θ ℓ(y, ŷ) = -2 (y - ŷ) [x, 1]ᵀ`. -/
theorem gradient_simpleLinearRegression_inner (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun t : EuclideanSpace ℝ (Fin 2) ↦
        InformationTheory.seLoss y ⟪t, WithLp.toLp 2 ![x, (1 : ℝ)]⟫_ℝ) θ =
      (-2 * (y - ⟪θ, WithLp.toLp 2 ![x, (1 : ℝ)]⟫_ℝ)) • WithLp.toLp 2 ![x, (1 : ℝ)] :=
  (hasGradientAt_comp_inner (WithLp.toLp 2 ![x, (1 : ℝ)]) θ (hasDerivAt_seLoss y _)).gradient

/-- Simple Linear Regression (expanded coordinate form): for scalar input `x : ℝ`, parameters
`θ = [w, b]ᵀ ∈ ℝ²`, prediction `ŷ = w * x + b`, and squared-error loss,
`∇_θ ℓ(y, ŷ) = -2 (y - (w * x + b)) [x, 1]ᵀ`. -/
theorem gradient_simpleLinearRegression (x y w b : ℝ) :
    (∇ (fun t : EuclideanSpace ℝ (Fin 2) ↦
        InformationTheory.seLoss y (t.ofLp 0 * x + t.ofLp 1))
      (WithLp.toLp 2 ![w, b])).ofLp =
      (-2 * (y - (w * x + b))) • ![x, 1] := by
  have hbase := gradient_seLoss_affine (fun _ : Fin 1 ↦ x) y (fun _ : Fin 1 ↦ w) b
  have hθ :
      WithLp.toLp 2 (Fin.append (fun _ : Fin 1 ↦ w) (fun _ : Fin 1 ↦ b)) =
        (WithLp.toLp 2 ![w, b] : EuclideanSpace ℝ (Fin 2)) := by
    congr 1
    ext k
    fin_cases k <;> rfl
  have hx : Fin.append (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ (1 : ℝ)) = ![x, 1] := by
    ext k
    fin_cases k <;> rfl
  have hfn :
      (fun t : EuclideanSpace ℝ (Fin 2) ↦
        InformationTheory.seLoss y ((∑ j : Fin 1, t.ofLp (Fin.castAdd 1 j) * x) +
          t.ofLp (Fin.natAdd 1 (0 : Fin 1)))) =
      (fun t : EuclideanSpace ℝ (Fin 2) ↦
        InformationTheory.seLoss y (t.ofLp 0 * x + t.ofLp 1)) := by
    ext t
    simp
  rw [hθ, hx, hfn, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hbase
  exact hbase

/-- Simple Binary Classifier (inner-product form): for two-dimensional input `x : Fin 2 → ℝ`,
parameters `θ : EuclideanSpace ℝ (Fin 3)`, prediction `ŷ = σ(⟨θ, [xᵀ, 1]ᵀ⟩)`, and BCE loss,
`∇_θ ℓ(y, ŷ) = -(y - ŷ) [xᵀ, 1]ᵀ`. -/
theorem gradient_simpleBinaryClassifier_inner (x : Fin 2 → ℝ) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun t : EuclideanSpace ℝ (Fin 3) ↦
        Optimization.binaryCrossEntropy y
          (Real.sigmoid ⟪t, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ)) θ =
      -(y - Real.sigmoid ⟪θ, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ) •
        WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  gradient_bceLoss_sigmoid_inner x y θ

/-- Simple Binary Classifier (expanded coordinate form): for two-dimensional input `x : Fin 2 → ℝ`,
parameters `θ = [w₀, w₁, b]ᵀ ∈ ℝ³`, prediction `ŷ = σ(w₀ x₀ + w₁ x₁ + b)`, and BCE loss,
`∇_θ ℓ(y, ŷ) = -(y - σ(w₀ x₀ + w₁ x₁ + b)) [xᵀ, 1]ᵀ`. -/
theorem gradient_simpleBinaryClassifier (x : Fin 2 → ℝ) (y : ℝ) (w : Fin 2 → ℝ) (b : ℝ) :
    (∇ (fun t : EuclideanSpace ℝ (Fin 3) ↦
        Optimization.binaryCrossEntropy y
          (Real.sigmoid ((t.ofLp 0 * x 0 + t.ofLp 1 * x 1) + t.ofLp 2)))
      (WithLp.toLp 2 (Fin.append w (fun _ : Fin 1 ↦ b)))).ofLp =
      -(y - Real.sigmoid ((w 0 * x 0 + w 1 * x 1) + b)) •
        Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  have hbase := gradient_bceLoss_sigmoid_affine x y w b
  have hfn :
      (fun t : EuclideanSpace ℝ (Fin 3) ↦
        Optimization.binaryCrossEntropy y (Real.sigmoid
          ((∑ j : Fin 2, t.ofLp (Fin.castAdd 1 j) * x j) +
            t.ofLp (Fin.natAdd 2 (0 : Fin 1))))) =
      (fun t : EuclideanSpace ℝ (Fin 3) ↦
        Optimization.binaryCrossEntropy y
          (Real.sigmoid ((t.ofLp 0 * x 0 + t.ofLp 1 * x 1) + t.ofLp 2))) := by
    ext t
    simp [Fin.sum_univ_two]
  rw [hfn, Fin.sum_univ_two] at hbase
  exact hbase

/-- Multiple Linear Regression (inner-product form): for `n`-dimensional input `x : Fin n → ℝ`,
parameters `θ : EuclideanSpace ℝ (Fin (n + 1))`, prediction `ŷ = ⟨θ, [xᵀ, 1]ᵀ⟩`, and squared-error
loss, `∇_θ ℓ(y, ŷ) = -2 (y - ŷ) [xᵀ, 1]ᵀ`. -/
theorem gradient_multipleLinearRegression_inner {n : ℕ} (x : Fin n → ℝ) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∇ (fun t : EuclideanSpace ℝ (Fin (n + 1)) ↦
        InformationTheory.seLoss y
          ⟪t, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ) θ =
      (-2 * (y - ⟪θ, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ)) •
        WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  gradient_seLoss_inner x y θ

/-- Multiple Linear Regression (expanded coordinate form): for `n`-dimensional input
`x : Fin n → ℝ`, parameters `θ = [wᵀ, b]ᵀ ∈ ℝ^{n+1}`, prediction `ŷ = wᵀ x + b`, and
squared-error loss, `∇_θ ℓ(y, ŷ) = -2 (y - (wᵀ x + b)) [xᵀ, 1]ᵀ`. -/
theorem gradient_multipleLinearRegression {n : ℕ} (x : Fin n → ℝ) (y : ℝ) (w : Fin n → ℝ) (b : ℝ) :
    (∇ (fun t : EuclideanSpace ℝ (Fin (n + 1)) ↦
        InformationTheory.seLoss y ((∑ j : Fin n, t.ofLp (Fin.castAdd 1 j) * x j) +
          t.ofLp (Fin.natAdd n (0 : Fin 1))))
      (WithLp.toLp 2 (Fin.append w (fun _ : Fin 1 ↦ b)))).ofLp =
      (-2 * (y - ((∑ j : Fin n, w j * x j) + b))) • Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)) :=
  gradient_seLoss_affine x y w b

/-- Logistic Regression (inner-product form): for `n`-dimensional input `x : Fin n → ℝ`,
parameters `θ : EuclideanSpace ℝ (Fin (n + 1))`, prediction `ŷ = σ(⟨θ, [xᵀ, 1]ᵀ⟩)`, and BCE loss,
`∇_θ ℓ(y, ŷ) = -(y - ŷ) [xᵀ, 1]ᵀ`. -/
theorem gradient_logisticRegression_inner {n : ℕ} (x : Fin n → ℝ) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∇ (fun t : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Optimization.binaryCrossEntropy y
          (Real.sigmoid ⟪t, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ)) θ =
      -(y - Real.sigmoid ⟪θ, WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)))⟫_ℝ) •
        WithLp.toLp 2 (Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  gradient_bceLoss_sigmoid_inner x y θ

/-- Logistic Regression (expanded coordinate form): for `n`-dimensional input `x : Fin n → ℝ`,
parameters `θ = [wᵀ, b]ᵀ ∈ ℝ^{n+1}`, prediction `ŷ = σ(wᵀ x + b)`, and BCE loss,
`∇_θ ℓ(y, ŷ) = -(y - σ(wᵀ x + b)) [xᵀ, 1]ᵀ`. -/
theorem gradient_logisticRegression {n : ℕ} (x : Fin n → ℝ) (y : ℝ) (w : Fin n → ℝ) (b : ℝ) :
    (∇ (fun t : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Optimization.binaryCrossEntropy y (Real.sigmoid
          ((∑ j : Fin n, t.ofLp (Fin.castAdd 1 j) * x j) +
            t.ofLp (Fin.natAdd n (0 : Fin 1)))))
      (WithLp.toLp 2 (Fin.append w (fun _ : Fin 1 ↦ b)))).ofLp =
      -(y - Real.sigmoid ((∑ j : Fin n, w j * x j) + b)) •
        Fin.append x (fun _ : Fin 1 ↦ (1 : ℝ)) :=
  gradient_bceLoss_sigmoid_affine x y w b

end OneLayerNetworks

/-! ### Non-Degenerate Joint Witness -/

section Witness

/-- Non-degenerate joint witness on `c = 3` with mixed positive and negative pre-activations
`z = (1, -2, 3)` and one-hot target `e₁`, simultaneously witnessing BCE convexity on `(0, 1)`,
nonnegativity and exact gradient of one-hot Softmax + Cross-Entropy, and the diagonal `0`/`1`
ReLU Jacobian matrix. -/
theorem exists_activation_loss_gradient_witness :
    ∃ (yBce : ℝ) (j : Fin 3) (z : EuclideanSpace ℝ (Fin 3)),
      (0 ≤ yBce ∧ yBce ≤ 1) ∧
      (∀ i : Fin 3, z.ofLp i ≠ 0) ∧
      (0 < z.ofLp 0 ∧ z.ofLp 1 < 0 ∧ 0 < z.ofLp 2) ∧
      ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (Optimization.binaryCrossEntropy yBce) ∧
      0 ≤ InformationTheory.crossEntropy (EuclideanSpace.single j (1 : ℝ)).ofLp
        (InformationTheory.softmax z.ofLp) ∧
      (∇ (fun u : EuclideanSpace ℝ (Fin 3) ↦
          InformationTheory.crossEntropy (EuclideanSpace.single j (1 : ℝ)).ofLp
            (InformationTheory.softmax u.ofLp)) z).ofLp =
        -((EuclideanSpace.single j (1 : ℝ)).ofLp - InformationTheory.softmax z.ofLp) ∧
      CalculusMatrix.euclideanJacobianMat
          (fun u : EuclideanSpace ℝ (Fin 3) ↦
            WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu u.ofLp)) z =
        Matrix.diagonal ![1, 0, 1] := by
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -2, 3]
  have hz : ∀ i : Fin 3, z.ofLp i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [z]
  have hsigns : 0 < z.ofLp 0 ∧ z.ofLp 1 < 0 ∧ 0 < z.ofLp 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [z]
  have hy_nonneg : ∀ i : Fin 3, 0 ≤ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)).ofLp i := by
    intro i
    simp [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> norm_num
  have hrelu :
      CalculusMatrix.euclideanJacobianMat
          (fun u : EuclideanSpace ℝ (Fin 3) ↦
            WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu u.ofLp)) z =
        Matrix.diagonal ![1, 0, 1] := by
    rw [jacobian_elemAct_relu hz]
    congr 1
    ext i
    fin_cases i <;> norm_num [z]
  refine ⟨1 / 2, 1, z, ⟨by norm_num, by norm_num⟩, hz, hsigns,
    convexOn_bceLoss (by norm_num) (by norm_num),
    ceLoss_softmax_nonneg hy_nonneg z,
    gradient_ceLoss_softmax_oneHot_of_three_le (le_refl 3) 1 z,
    hrelu⟩

end Witness

end Papers.arxiv_2301_09977
