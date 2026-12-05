module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MaxEnt.Gibbs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2306_00010.SimplicialMapNN

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Softmax, Cross-Entropy Gradient, SGD Training, Explainability, and Representative Sets

Formalizes the optimization, explainability, and subsampling results of Sections 3, 4, 5, and 7 of
Paluzo-Hidalgo, Gutiérrez-Naranjo, and Gonzalez-Diaz (`arXiv:2306.00010v1`):

- The $\mathrm{softmax}$ map on $\mathbb{R}^k$ (`softmax`, realized via `Finset.softmax`),
  positivity, partition of unity, continuity, and invariance of the maximizing index set
  (`argmaxSet_softmax`).
- Categorical cross-entropy loss `crossEntropyLoss` (realized via `InformationTheory.crossEntropy`),
  one-hot reduction (`crossEntropyLoss_oneHotVec`), non-negativity
  (`crossEntropyLoss_nonneg_of_isProbDist`, `smnnLoss_nonneg`), and SMNN training loss `smnnLoss`.
- **Theorem 1**: exact partial derivative
  $\partial \mathcal{L}(\varphi_U, \varphi, v) / \partial p_j^t = (s_j - y_j)\xi_t(v)$
  (`hasDerivAt_smnnLoss_entry`) and full Fréchet derivative (`hasFDerivAt_smnnLoss`).
- Stochastic gradient descent parameter updates (`sgdStep`, `sgdEpoch`), epoch composition and
  sparsity (`sgdEpoch_nil`, `sgdEpoch_cons`, `sgdEpoch_append`,
  `sgdEpoch_eq_of_forall_feature_eq_zero`), sparse support updates
  (`sgdStep_eq_of_feature_eq_zero`), directional descent for general step sizes $\eta$
  (`sgdStep_directional_deriv_nonpos_of_nonneg`, `sgdStep_directional_deriv_neg_of_pos`,
  `sgdStep_directional_deriv_nonpos`, `sgdStep_directional_deriv_neg`), and small-step strict
  cross-entropy loss decrease (`exists_sgdStep_loss_lt`).
- Vertex contribution decomposition $p_j^t \cdot \xi_t(x)$ for instance-based explainability
  (`vertexContribution`, `mulVec_eq_sum_vertexContribution`).
- $\varepsilon$-representative support subsets (`IsEpsRepresentative`).

## Main declarations

- `Papers.arxiv_2306_00010.softmax`, `Papers.arxiv_2306_00010.softmax_pos`,
  `Papers.arxiv_2306_00010.sum_softmax_eq_one`, `Papers.arxiv_2306_00010.continuous_softmax`
- `Papers.arxiv_2306_00010.argmaxSet`, `Papers.arxiv_2306_00010.argmaxSet_softmax`
- `Papers.arxiv_2306_00010.crossEntropyLoss`, `Papers.arxiv_2306_00010.crossEntropyLoss_def`,
  `Papers.arxiv_2306_00010.crossEntropyLoss_oneHotVec`,
  `Papers.arxiv_2306_00010.crossEntropyLoss_nonneg_of_isProbDist`,
  `Papers.arxiv_2306_00010.smnnLoss`, `Papers.arxiv_2306_00010.smnnLoss_nonneg`
- `Papers.arxiv_2306_00010.hasDerivAt_smnnLoss_entry`,
  `Papers.arxiv_2306_00010.hasFDerivAt_smnnLoss`
- `Papers.arxiv_2306_00010.sgdStep`, `Papers.arxiv_2306_00010.sgdEpoch`,
  `Papers.arxiv_2306_00010.sgdEpoch_nil`, `Papers.arxiv_2306_00010.sgdEpoch_cons`,
  `Papers.arxiv_2306_00010.sgdEpoch_append`,
  `Papers.arxiv_2306_00010.sgdEpoch_eq_of_forall_feature_eq_zero`,
  `Papers.arxiv_2306_00010.sgdStep_eq_of_feature_eq_zero`,
  `Papers.arxiv_2306_00010.sgdStep_directional_deriv_nonpos_of_nonneg`,
  `Papers.arxiv_2306_00010.sgdStep_directional_deriv_neg_of_pos`,
  `Papers.arxiv_2306_00010.sgdStep_directional_deriv_nonpos`,
  `Papers.arxiv_2306_00010.sgdStep_directional_deriv_neg`,
  `Papers.arxiv_2306_00010.exists_sgdStep_loss_lt`
- `Papers.arxiv_2306_00010.vertexContribution`,
  `Papers.arxiv_2306_00010.mulVec_eq_sum_vertexContribution`,
  `Papers.arxiv_2306_00010.mulVec_eq_sum_support_vertexContribution`
- `Papers.arxiv_2306_00010.IsEpsRepresentative`

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`):
  - Section `\ref{sec:unknown}`: `softmax`, `argmaxSet`, `argmaxSet_softmax`, `crossEntropyLoss`,
    `crossEntropyLoss_def`, `crossEntropyLoss_oneHotVec`,
    `crossEntropyLoss_nonneg_of_isProbDist`.
  - Section `\ref{sec:train}`, Theorem `\ref{th:1}` and Algorithm `\ref{algo:SMNN_train}`:
    `smnnLoss`, `smnnLoss_nonneg`, `hasDerivAt_smnnLoss_entry`, `hasFDerivAt_smnnLoss`, `sgdStep`,
    `sgdEpoch`, `sgdEpoch_nil`, `sgdEpoch_cons`, `sgdEpoch_append`,
    `sgdEpoch_eq_of_forall_feature_eq_zero`, `sgdStep_eq_of_feature_eq_zero`,
    `sgdStep_directional_deriv_nonpos_of_nonneg`, `sgdStep_directional_deriv_neg_of_pos`,
    `sgdStep_directional_deriv_nonpos`, `sgdStep_directional_deriv_neg`, `exists_sgdStep_loss_lt`.
  - Section `\ref{sec:Explain}`: `vertexContribution`, `mulVec_eq_sum_vertexContribution`,
    `mulVec_eq_sum_support_vertexContribution`.
  - Section `\ref{sec:experiments}`: `IsEpsRepresentative`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00010

open Finset Set
open scoped BigOperators

section SoftmaxAndArgmax

variable {k : ℕ}

/-- The $\mathrm{softmax}$ function on $\mathbb{R}^k$, mapping logits $z = (z_1, \dots, z_k)$
to categorical probabilities $e^{z_j} / \sum_{h=1}^k e^{z_h}$ (Section 3), defined as
`Finset.univ.softmax z`. -/
noncomputable abbrev softmax (z : Fin k → ℝ) : Fin k → ℝ :=
  Finset.univ.softmax z

/-- Coordinate evaluation of `softmax`. -/
theorem softmax_apply (z : Fin k → ℝ) (j : Fin k) :
    softmax z j = Real.exp (z j) / ∑ h : Fin k, Real.exp (z h) :=
  Finset.softmax_apply Finset.univ z j

/-- Every coordinate of `softmax z` is strictly positive when $k \ge 1$. -/
theorem softmax_pos [NeZero k] (z : Fin k → ℝ) (j : Fin k) :
    0 < softmax z j :=
  Finset.softmax_pos Finset.univ_nonempty z j

/-- Every coordinate of `softmax z` is non-negative. -/
theorem softmax_nonneg (z : Fin k → ℝ) (j : Fin k) :
    0 ≤ softmax z j :=
  Finset.softmax_nonneg Finset.univ z j

/-- The coordinates of `softmax z` sum to `1` whenever $k \ge 1$. -/
theorem sum_softmax_eq_one [NeZero k] (z : Fin k → ℝ) :
    ∑ j : Fin k, softmax z j = 1 :=
  Finset.sum_softmax Finset.univ_nonempty z

/-- Logarithm of a `softmax` coordinate:
$\log(\mathrm{softmax}(z)_j) = z_j - \log\big(\sum_h e^{z_h}\big)$. -/
theorem log_softmax_eq [NeZero k] (z : Fin k → ℝ) (j : Fin k) :
    Real.log (softmax z j) = z j - Real.log (∑ h : Fin k, Real.exp (z h)) := by
  rw [Finset.log_softmax Finset.univ_nonempty z j, Finset.logSumExp_def]

/-- Continuity of `softmax` on $\mathbb{R}^k$ when $k \ge 1$. -/
theorem continuous_softmax [NeZero k] :
    Continuous (softmax : (Fin k → ℝ) → (Fin k → ℝ)) := by
  refine continuous_pi fun j ↦ Continuous.div ?_ ?_ fun z ↦
    (Finset.sum_exp_pos Finset.univ_nonempty z).ne'
  · exact Real.continuous_exp.comp (continuous_apply j)
  · classical
    refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact (Real.continuous_exp.comp (continuous_apply a)).add ih

/-- The set of maximizing indices $\arg\max_{j} y_j = \{j \mid \forall h,\ y_h \le y_j\}$. -/
def argmaxSet {ι : Type*} (y : ι → ℝ) : Set ι :=
  {j | ∀ h, y h ≤ y j}

/-- Membership characterization of `argmaxSet`. -/
theorem argmaxSet_iff {ι : Type*} (y : ι → ℝ) (j : ι) :
    j ∈ argmaxSet y ↔ ∀ h, y h ≤ y j := Iff.rfl

/-- Since $\exp$ is strictly increasing and $\sum_h e^{z_h} > 0$, $\mathrm{softmax}$
preserves the exact set of maximizing indices: $\arg\max \mathrm{softmax}(z) = \arg\max z$
(Lemma 2). -/
theorem argmaxSet_softmax [NeZero k] (z : Fin k → ℝ) :
    argmaxSet (softmax z) = argmaxSet z := by
  have hden : 0 < ∑ l : Fin k, Real.exp (z l) := Finset.sum_exp_pos Finset.univ_nonempty z
  ext j
  simp only [argmaxSet, Set.mem_ofPred_eq, softmax_apply]
  refine ⟨fun hj h ↦ ?_, fun hj h ↦ ?_⟩
  · have hdiv := hj h
    rw [div_le_div_iff_of_pos_right hden, Real.exp_le_exp] at hdiv
    exact hdiv
  · rw [div_le_div_iff_of_pos_right hden, Real.exp_le_exp]
    exact hj h

end SoftmaxAndArgmax

section CrossEntropyAndGradient

variable {k m : ℕ}

/-- Categorical cross-entropy loss $\mathcal{L}(y, s) = -\sum_{h=1}^k y_h \log(s_h)$
(Section 3, eq. after Lemma 2), realized via `InformationTheory.crossEntropy`. -/
noncomputable abbrev crossEntropyLoss (y s : Fin k → ℝ) : ℝ :=
  PaperLib.InformationTheory.crossEntropy y s

/-- Definitional unfolding of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def (y s : Fin k → ℝ) :
    crossEntropyLoss y s = - ∑ h : Fin k, y h * Real.log (s h) :=
  PaperLib.InformationTheory.crossEntropy_def y s

/-- Cross-entropy against a one-hot basis vector `oneHotVec j` reduces to `-Real.log (s j)`. -/
theorem crossEntropyLoss_oneHotVec (j : Fin k) (s : Fin k → ℝ) :
    crossEntropyLoss (oneHotVec j) s = - Real.log (s j) := by
  rw [crossEntropyLoss_def]
  have h1 : ∀ h : Fin k, (oneHotVec j : Fin k → ℝ) h * Real.log (s h) =
      if h = j then Real.log (s h) else 0 := by
    intro h
    have hval : (oneHotVec j : Fin k → ℝ) h = if h = j then 1 else 0 :=
      oneHotVec_apply j h
    rw [hval, ite_mul, one_mul, zero_mul]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Categorical cross-entropy between discrete probability distributions `y` and `s` is
non-negative whenever `y` vanishes where `s` vanishes. -/
theorem crossEntropyLoss_nonneg_of_isProbDist {y s : Fin k → ℝ}
    (hy : ProbabilityTheory.IsProbDist y) (hs : ProbabilityTheory.IsProbDist s)
    (hsupp : ∀ h : Fin k, s h = 0 → y h = 0) :
    0 ≤ crossEntropyLoss y s :=
  (PaperLib.InformationTheory.discreteEntropy_nonneg hy).trans
    (PaperLib.InformationTheory.discreteEntropy_le_crossEntropy hy hs hsupp)

/-- Cross-entropy loss of an SMNN with weight matrix $P \in \mathbb{R}^{k \times m}$ on a point
with barycentric feature vector $\xi \in \mathbb{R}^m$ and target distribution $y \in \mathbb{R}^k$:
$\mathcal{L}(P, \xi, y) = -\sum_{h=1}^k y_h \log(\mathrm{softmax}(P \xi)_h)$. -/
noncomputable def smnnLoss (P : Matrix (Fin k) (Fin m) ℝ) (ξ : Fin m → ℝ) (y : Fin k → ℝ) : ℝ :=
  crossEntropyLoss y (softmax (P.mulVec ξ))

/-- For any target discrete probability distribution `y`, the SMNN cross-entropy loss
`smnnLoss P ξ y` is non-negative. -/
theorem smnnLoss_nonneg [NeZero k] (P : Matrix (Fin k) (Fin m) ℝ) (ξ : Fin m → ℝ)
    {y : Fin k → ℝ} (hy : ProbabilityTheory.IsProbDist y) :
    0 ≤ smnnLoss P ξ y :=
  crossEntropyLoss_nonneg_of_isProbDist hy
    (PaperLib.InformationTheory.isProbDist_univ_softmax (P.mulVec ξ))
    fun h hh ↦ absurd hh (softmax_pos (P.mulVec ξ) h).ne'

private lemma hasDerivAt_log_sum_exp [NeZero k] (z : Fin k → ℝ) (j : Fin k) :
    HasDerivAt (fun r ↦ Real.log (∑ l : Fin k, Real.exp (Function.update z j (z j + r) l)))
      (softmax z j) 0 := by
  have hsum_deriv :
      HasDerivAt (fun r ↦ ∑ l : Fin k, Real.exp (Function.update z j (z j + r) l))
        (Real.exp (z j)) 0 := by
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin k)),
        HasDerivAt (fun r ↦ Real.exp (Function.update z j (z j + r) l))
          (if l = j then Real.exp (z j) else 0) 0 := by
      intro l _
      by_cases hlj : l = j
      · subst hlj
        have h1 : HasDerivAt (fun r : ℝ ↦ z l + r) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add (z l)
        have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (z l + r)) (Real.exp (z l + 0) * 1) 0 :=
          (Real.hasDerivAt_exp (z l + 0)).comp 0 h1
        simpa [Function.update_self] using h2
      · have hconst : (fun r ↦ Real.exp (Function.update z j (z j + r) l)) =
            fun _ ↦ Real.exp (z l) := by
          ext r; simp [Function.update_of_ne hlj]
        rw [hconst]
        simpa [hlj] using hasDerivAt_const (0 : ℝ) (Real.exp (z l))
    convert HasDerivAt.sum hterm using 1
    · ext r; simp
    · simp
  have hpos : ∑ l : Fin k, Real.exp (Function.update z j (z j + 0) l) ≠ 0 := by
    simpa using (Finset.sum_exp_pos Finset.univ_nonempty z).ne'
  have hlog := hsum_deriv.log hpos
  simpa [softmax_apply, div_eq_mul_inv, mul_comm] using hlog

/-- Derivative of $\log(\mathrm{softmax}(z)_h)$ with respect to the $j$-th logit $z_j$:
$\frac{\partial \log(s_h)}{\partial z_j} = \delta_{hj} - s_j$ (Section 4, proof of Theorem 1). -/
theorem hasDerivAt_log_softmax [NeZero k] (z : Fin k → ℝ) (h j : Fin k) :
    HasDerivAt (fun r ↦ Real.log (softmax (Function.update z j (z j + r)) h))
      ((if h = j then (1 : ℝ) else 0) - softmax z j) 0 := by
  have heq : (fun r ↦ Real.log (softmax (Function.update z j (z j + r)) h)) =
      fun r ↦ Function.update z j (z j + r) h -
        Real.log (∑ l : Fin k, Real.exp (Function.update z j (z j + r) l)) := by
    ext r; exact log_softmax_eq _ h
  rw [heq]
  have hlin : HasDerivAt (fun r ↦ Function.update z j (z j + r) h)
      (if h = j then (1 : ℝ) else 0) 0 := by
    by_cases hhj : h = j
    · subst hhj
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z h)
    · have hconst : (fun r ↦ Function.update z j (z j + r) h) = fun _ ↦ z h := by
        ext r; simp [Function.update_of_ne hhj]
      rw [hconst]
      simpa [hhj] using hasDerivAt_const (0 : ℝ) (z h)
  exact hlin.sub (hasDerivAt_log_sum_exp z j)

/-- Perturbing entry `(j, t)` of `P` by `r` shifts `(P.mulVec ξ) h` by `r * ξ t` when `h = j`
and leaves it unchanged when `h ≠ j`. -/
theorem mulVec_add_single_eq (P : Matrix (Fin k) (Fin m) ℝ) (ξ : Fin m → ℝ)
    (j : Fin k) (t : Fin m) (r : ℝ) :
    (P + Matrix.single j t r).mulVec ξ =
      Function.update (P.mulVec ξ) j ((P.mulVec ξ) j + r * ξ t) := by
  classical
  ext h
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.single_apply]
  by_cases hhj : h = j
  · subst hhj
    rw [Function.update_self]
    have hsum : ∑ l : Fin m, (P h l + if h = h ∧ t = l then r else 0) * ξ l =
        (∑ l : Fin m, P h l * ξ l) + ∑ l : Fin m, (if l = t then r * ξ l else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hlt : l = t
      · subst hlt; simp [add_mul]
      · simp [hlt, Ne.symm hlt]
    rw [hsum]
    simp
  · rw [Function.update_of_ne hhj]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Ne.symm hhj]

/-- **Theorem 1**: For any target probability vector $y = (y_1, \dots, y_k)$
with $\sum_{h=1}^k y_h = 1$ (in particular any one-hot label vector $\varphi^{(0)}(v) \in W^k$),
the partial derivative of the categorical cross-entropy loss $\mathcal{L}(\varphi_U, \varphi, v)$
with respect to the weight parameter $p_j^t$ is $(s_j - y_j)\xi_t(v)$, where
$s = \mathrm{softmax}(P \cdot \xi(v))$. -/
theorem hasDerivAt_smnnLoss_entry [NeZero k] (P : Matrix (Fin k) (Fin m) ℝ)
    (ξ : Fin m → ℝ) {y : Fin k → ℝ} (hy : ∑ h : Fin k, y h = 1)
    (j : Fin k) (t : Fin m) :
    HasDerivAt (fun r ↦ smnnLoss (P + Matrix.single j t r) ξ y)
      ((softmax (P.mulVec ξ) j - y j) * ξ t) 0 := by
  set z := P.mulVec ξ
  set s := softmax z
  have hfn : (fun r ↦ smnnLoss (P + Matrix.single j t r) ξ y) =
      fun r ↦ - ∑ h : Fin k, y h * Real.log (softmax (Function.update z j (z j + r * ξ t)) h) := by
    ext r
    simp only [smnnLoss, crossEntropyLoss_def, mulVec_add_single_eq, z]
  rw [hfn]
  have hterms : ∀ h ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun r ↦ y h * Real.log (softmax (Function.update z j (z j + r * ξ t)) h))
        (y h * (((if h = j then (1 : ℝ) else 0) - s j) * ξ t)) 0 := by
    intro h _
    have hlin : HasDerivAt (fun r : ℝ ↦ r * ξ t) (ξ t) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ξ t)
    have hlog0 : HasDerivAt (fun u ↦ Real.log (softmax (Function.update z j (z j + u)) h))
        ((if h = j then (1 : ℝ) else 0) - s j) ((0 : ℝ) * ξ t) := by
      simpa [zero_mul] using hasDerivAt_log_softmax z h j
    exact (hlog0.comp (0 : ℝ) hlin).const_mul (y h)
  have hsum := (HasDerivAt.sum hterms).neg
  have hsum_fn : (- ∑ h : Fin k,
      fun r ↦ y h * Real.log (softmax (Function.update z j (z j + r * ξ t)) h)) =
      fun r ↦ - ∑ h : Fin k, y h * Real.log (softmax (Function.update z j (z j + r * ξ t)) h) := by
    ext r; simp
  rw [hsum_fn] at hsum
  convert hsum using 1
  have halg : ∑ h : Fin k, y h * (((if h = j then (1 : ℝ) else 0) - s j) * ξ t) =
      ξ t * ((∑ h : Fin k, y h * (if h = j then (1 : ℝ) else 0)) -
        s j * ∑ h : Fin k, y h) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  rw [halg, hy]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Total Fréchet differential of `W ↦ smnnLoss (Matrix.of W) ξ y` at `W : Fin k → Fin m → ℝ`
as a continuous linear map `(Fin k → Fin m → ℝ) →L[ℝ] ℝ`. -/
noncomputable def smnnLossFDeriv (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ) : (Fin k → Fin m → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        ∑ j : Fin k, ∑ t : Fin m, (softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t * H j t
      map_add' := fun H₁ H₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c H ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        ring }

@[simp]
theorem smnnLossFDeriv_apply (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ) (H : Fin k → Fin m → ℝ) :
    smnnLossFDeriv W ξ y H =
      ∑ j : Fin k, ∑ t : Fin m, (softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t * H j t :=
  rfl

/-- Full Fréchet differentiability of `W ↦ smnnLoss (Matrix.of W) ξ y` on `Fin k → Fin m → ℝ`
(Theorem 1 in coordinate-free form). -/
theorem hasFDerivAt_smnnLoss [NeZero k] (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) {y : Fin k → ℝ} (hy : ∑ h : Fin k, y h = 1) :
    HasFDerivAt (fun Q : Fin k → Fin m → ℝ ↦ smnnLoss (Matrix.of Q) ξ y)
      (smnnLossFDeriv W ξ y) W := by
  let mulVecCLM : (Fin k → Fin m → ℝ) →L[ℝ] (Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H ↦ (Matrix.of H).mulVec ξ
        map_add' := fun H₁ H₂ ↦ by
          ext j; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c H ↦ by
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          ring }
  have hz : HasFDerivAt (fun Q : Fin k → Fin m → ℝ ↦ (Matrix.of Q).mulVec ξ) mulVecCLM W :=
    mulVecCLM.hasFDerivAt
  let z₀ := (Matrix.of W).mulVec ξ
  have hexpsum : HasFDerivAt (fun z : Fin k → ℝ ↦ ∑ l : Fin k, Real.exp (z l))
      (∑ l : Fin k, (Real.exp (z₀ l)) • (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ)) z₀ := by
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin k)),
        HasFDerivAt (fun z : Fin k → ℝ ↦ Real.exp (z l))
          ((Real.exp (z₀ l)) • (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ)) z₀ := by
      intro l _
      have hproj : HasFDerivAt (fun z : Fin k → ℝ ↦ z l)
          (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ) z₀ :=
        (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt
      exact (Real.hasDerivAt_exp (z₀ l)).comp_hasFDerivAt z₀ hproj
    have hsum_fn : (∑ l : Fin k, fun z : Fin k → ℝ ↦ Real.exp (z l)) =
        fun z ↦ ∑ l : Fin k, Real.exp (z l) := by
      ext z; simp
    rw [← hsum_fn]
    exact HasFDerivAt.sum h1
  have hlogsum := hexpsum.log (Finset.sum_exp_pos Finset.univ_nonempty z₀).ne'
  have hcomp := hlogsum.comp W hz
  let linLossCLM : (Fin k → Fin m → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H ↦ ∑ h : Fin k, y h * ((Matrix.of H).mulVec ξ) h
        map_add' := fun H₁ H₂ ↦ by
          simp [Matrix.mulVec, dotProduct, mul_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c H ↦ by
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          ring }
  have hlin : HasFDerivAt
      (fun Q : Fin k → Fin m → ℝ ↦ ∑ h : Fin k, y h * ((Matrix.of Q).mulVec ξ) h)
      linLossCLM W :=
    linLossCLM.hasFDerivAt
  have hfn : (fun Q : Fin k → Fin m → ℝ ↦ smnnLoss (Matrix.of Q) ξ y) =
      fun Q ↦ Real.log (∑ l : Fin k, Real.exp (((Matrix.of Q).mulVec ξ) l)) -
        ∑ h : Fin k, y h * ((Matrix.of Q).mulVec ξ) h := by
    ext Q
    simp only [smnnLoss, crossEntropyLoss_def, log_softmax_eq, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hy, one_mul, neg_sub]
  rw [hfn]
  refine (hcomp.sub hlin).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [smnnLossFDeriv_apply, sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    mulVecCLM, linLossCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul, softmax_apply, z₀, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h1 : (∑ h : Fin k, Real.exp (∑ t : Fin m, W h t * ξ t))⁻¹ *
      ∑ j : Fin k, Real.exp (∑ t : Fin m, W j t * ξ t) * ∑ t : Fin m, H j t * ξ t =
      ∑ j : Fin k, ∑ t : Fin m,
        (Real.exp (∑ t' : Fin m, W j t' * ξ t') /
          ∑ h : Fin k, Real.exp (∑ t' : Fin m, W h t' * ξ t')) * ξ t * H j t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have h2 : ∑ j : Fin k, y j * ∑ t : Fin m, H j t * ξ t =
      ∑ j : Fin k, ∑ t : Fin m, y j * ξ t * H j t := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

end CrossEntropyAndGradient

section SGDTraining

variable {k m : ℕ}

/-- Single-sample Stochastic Gradient Descent (SGD) update of the SMNN weight matrix
$p_j^t \leftarrow p_j^t - \eta (s_j - y_j) \xi_t(v)$ with step size $\eta$
(Section 4, Algorithm 2 `\label{algo:SMNN_train}`). -/
noncomputable def sgdStep (η : ℝ) (P : Matrix (Fin k) (Fin m) ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun j t ↦ P j t - η * (softmax (P.mulVec ξ) j - y j) * ξ t

/-- One training epoch iterating `sgdStep` over a sequence of training pairs `(ξ(v), y(v))`
(Section 4, Algorithm 2). -/
noncomputable def sgdEpoch (η : ℝ) (P : Matrix (Fin k) (Fin m) ℝ)
    (samples : List ((Fin m → ℝ) × (Fin k → ℝ))) : Matrix (Fin k) (Fin m) ℝ :=
  samples.foldl (fun Q sample ↦ sgdStep η Q sample.1 sample.2) P

/-- Running `sgdEpoch` over an empty sample list leaves the weight matrix unchanged. -/
@[simp]
theorem sgdEpoch_nil (η : ℝ) (P : Matrix (Fin k) (Fin m) ℝ) :
    sgdEpoch η P [] = P :=
  rfl

/-- Unfolding `sgdEpoch` over a nonempty sample list `sample :: samples`. -/
@[simp]
theorem sgdEpoch_cons (η : ℝ) (P : Matrix (Fin k) (Fin m) ℝ)
    (sample : (Fin m → ℝ) × (Fin k → ℝ))
    (samples : List ((Fin m → ℝ) × (Fin k → ℝ))) :
    sgdEpoch η P (sample :: samples) =
      sgdEpoch η (sgdStep η P sample.1 sample.2) samples :=
  rfl

/-- Concatenating two sample lists composes their `sgdEpoch` updates sequentially. -/
theorem sgdEpoch_append (η : ℝ) (P : Matrix (Fin k) (Fin m) ℝ)
    (samples₁ samples₂ : List ((Fin m → ℝ) × (Fin k → ℝ))) :
    sgdEpoch η P (samples₁ ++ samples₂) =
      sgdEpoch η (sgdEpoch η P samples₁) samples₂ := by
  simp only [sgdEpoch, List.foldl_append]

/-- **Support sparsity of SGD updates**: if vertex `u^t` does not belong to the simplex
containing `v` (so `ξ t = 0`), then column `t` of the weight matrix is unchanged by `sgdStep`. -/
theorem sgdStep_eq_of_feature_eq_zero (η : ℝ) (P : Matrix (Fin k) (Fin m) ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ) (j : Fin k) {t : Fin m} (ht : ξ t = 0) :
    sgdStep η P ξ y j t = P j t := by
  simp [sgdStep, ht]

/-- **Support sparsity across a training epoch**: if vertex `u^t` does not belong to the active
simplex of any training sample (`sample.1 t = 0` for all `sample ∈ samples`), then column `t` of
the weight matrix is unchanged throughout `sgdEpoch`. -/
theorem sgdEpoch_eq_of_forall_feature_eq_zero (η : ℝ) (P : Matrix (Fin k) (Fin m) ℝ)
    (samples : List ((Fin m → ℝ) × (Fin k → ℝ))) (j : Fin k) {t : Fin m}
    (ht : ∀ sample ∈ samples, sample.1 t = 0) :
    sgdEpoch η P samples j t = P j t := by
  induction samples generalizing P with
  | nil => rfl
  | cons sample rest ih =>
    rw [sgdEpoch_cons, ih (sgdStep η P sample.1 sample.2)
      (fun s hs ↦ ht s (List.mem_cons_of_mem sample hs)),
      sgdStep_eq_of_feature_eq_zero η P sample.1 sample.2 j
        (ht sample List.mem_cons_self)]

private lemma sgdStep_fderiv_eq_neg_mul_sum_sq (η : ℝ) (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ) :
    smnnLossFDeriv W ξ y (fun j t ↦ sgdStep η (Matrix.of W) ξ y j t - W j t) =
      - (η * ∑ j : Fin k, ∑ t : Fin m,
        ((softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t) ^ 2) := by
  rw [smnnLossFDeriv_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [sgdStep, Matrix.of_apply]
  ring

/-- **Gradient descent directional non-positivity for arbitrary step size $\eta \ge 0$**
(Algorithm 2 `\label{algo:SMNN_train}`): the directional derivative of `smnnLoss · ξ y` at `W`
along the `η`-step SGD displacement is $-\eta \sum_{j,t} ((s_j - y_j)\xi_t)^2 \le 0$. -/
theorem sgdStep_directional_deriv_nonpos_of_nonneg (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    smnnLossFDeriv W ξ y (fun j t ↦ sgdStep η (Matrix.of W) ξ y j t - W j t) ≤ 0 := by
  rw [sgdStep_fderiv_eq_neg_mul_sum_sq]
  exact neg_nonpos.mpr (mul_nonneg hη
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _))

/-- **Strict directional descent for arbitrary step size $\eta > 0$**
(Algorithm 2 `\label{algo:SMNN_train}`): whenever `η > 0` and the gradient
`((s_j - y_j) * ξ t)` is nonzero, the directional derivative along the `η`-step SGD displacement
is strictly negative. -/
theorem sgdStep_directional_deriv_neg_of_pos (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ) {η : ℝ} (hη : 0 < η)
    (hne : ∃ (j : Fin k) (t : Fin m),
      (softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t ≠ 0) :
    smnnLossFDeriv W ξ y (fun j t ↦ sgdStep η (Matrix.of W) ξ y j t - W j t) < 0 := by
  rw [sgdStep_fderiv_eq_neg_mul_sum_sq, Left.neg_neg_iff]
  obtain ⟨j₀, t₀, hjt⟩ := hne
  exact mul_pos hη (Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun t _ ↦ sq_nonneg _)
      ⟨t₀, Finset.mem_univ t₀, sq_pos_of_ne_zero hjt⟩⟩)

/-- **Gradient descent directional non-positivity**: the directional derivative of
`smnnLoss · ξ y` at `W` along the unit-step SGD displacement is
$-\sum_{j,t} ((s_j - y_j)\xi_t)^2 \le 0$. -/
theorem sgdStep_directional_deriv_nonpos (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ) :
    smnnLossFDeriv W ξ y (fun j t ↦ sgdStep 1 (Matrix.of W) ξ y j t - W j t) ≤ 0 :=
  sgdStep_directional_deriv_nonpos_of_nonneg W ξ y zero_le_one

/-- Strict directional descent whenever the gradient `((s_j - y_j) * ξ t)` is nonzero. -/
theorem sgdStep_directional_deriv_neg (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) (y : Fin k → ℝ)
    (hne : ∃ (j : Fin k) (t : Fin m),
      (softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t ≠ 0) :
    smnnLossFDeriv W ξ y (fun j t ↦ sgdStep 1 (Matrix.of W) ξ y j t - W j t) < 0 :=
  sgdStep_directional_deriv_neg_of_pos W ξ y zero_lt_one hne

/-- **Small-step SGD loss decrease (Section 4, `main.tex:603-604`)**:
whenever the gradient `((s_j - y_j) * ξ t)` is nonzero and `∑ h, y h = 1`, there exists `η₀ > 0`
such that every SGD step with step size `η ∈ (0, η₀)` strictly decreases `smnnLoss`. -/
theorem exists_sgdStep_loss_lt [NeZero k] (W : Fin k → Fin m → ℝ)
    (ξ : Fin m → ℝ) {y : Fin k → ℝ} (hy : ∑ h : Fin k, y h = 1)
    (hne : ∃ (j : Fin k) (t : Fin m),
      (softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t ≠ 0) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Set.Ioo 0 η₀,
      smnnLoss (sgdStep η (Matrix.of W) ξ y) ξ y < smnnLoss (Matrix.of W) ξ y := by
  let D : Fin k → Fin m → ℝ := fun j t ↦ (softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t
  let g : ℝ → ℝ := fun η ↦ smnnLoss (sgdStep η (Matrix.of W) ξ y) ξ y
  have hmat : ∀ η : ℝ, sgdStep η (Matrix.of W) ξ y = Matrix.of (W - η • D) := by
    intro η
    ext j t
    change W j t - η * (softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t = W j t - η * D j t
    dsimp only [D]
    ring
  have hpath : HasDerivAt (fun η : ℝ ↦ W - η • D) (-D) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const D).const_sub W
    rwa [one_smul] at h
  have hcomp : HasDerivAt g (smnnLossFDeriv W ξ y (-D)) 0 := by
    have hg_eq : g = (fun Q : Fin k → Fin m → ℝ ↦ smnnLoss (Matrix.of Q) ξ y) ∘
        (fun η : ℝ ↦ W - η • D) := by
      ext η
      dsimp only [g, Function.comp_apply]
      rw [hmat]
    rw [hg_eq]
    exact (hasFDerivAt_smnnLoss W ξ hy).comp_hasDerivAt_of_eq 0 hpath (by simp)
  set g' := smnnLossFDeriv W ξ y (-D)
  have hg'_neg : g' < 0 := by
    have hdir : (-D : Fin k → Fin m → ℝ) =
        fun j t ↦ sgdStep 1 (Matrix.of W) ξ y j t - W j t := by
      ext j t
      change -D j t = W j t - 1 * (softmax ((Matrix.of W).mulVec ξ) j - y j) * ξ t - W j t
      dsimp only [D]
      ring
    dsimp only [g']
    rw [hdir]
    exact sgdStep_directional_deriv_neg W ξ y hne
  have hg0 : g 0 = smnnLoss (Matrix.of W) ξ y := by
    dsimp only [g]
    rw [hmat 0, zero_smul, sub_zero]
  have hev := Metric.mem_nhdsWithin_iff.mp
    (hcomp.tendsto_slope_zero_right.eventually_lt tendsto_const_nhds hg'_neg)
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := hev
  refine ⟨η₀, hη₀_pos, fun η hη ↦ ?_⟩
  have hball : η ∈ Metric.ball (0 : ℝ) η₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]
    exact hη.2
  have hmem : η⁻¹ • (g (0 + η) - g 0) < 0 := hη₀_sub ⟨hball, hη.1⟩
  rw [zero_add, smul_eq_mul] at hmem
  have hdiff : g η - g 0 < 0 := by
    have hmul := mul_neg_of_pos_of_neg hη.1 hmem
    rwa [← mul_assoc, mul_inv_cancel₀ hη.1.ne', one_mul] at hmul
  change g η < smnnLoss (Matrix.of W) ξ y
  linarith [hg0]

end SGDTraining

section ExplainabilityAndSubsampling

variable {k m n : ℕ}

/-- Instance-based explainability contribution $p_j^t \cdot \xi_t(x)$ of support vertex $u^t$
to class $j$ on input $x$ (Section 5 `\label{sec:Explain}`). -/
def vertexContribution (P : Matrix (Fin k) (Fin m) ℝ)
    (ξ : Fin m → ℝ) (j : Fin k) (t : Fin m) : ℝ :=
  P j t * ξ t

/-- Evaluation equation for `vertexContribution`. -/
theorem vertexContribution_apply (P : Matrix (Fin k) (Fin m) ℝ)
    (ξ : Fin m → ℝ) (j : Fin k) (t : Fin m) :
    vertexContribution P ξ j t = P j t * ξ t := rfl

/-- Exact decomposition of the $j$-th pre-softmax logit as the sum of vertex contributions
(Section 5). -/
theorem mulVec_eq_sum_vertexContribution (P : Matrix (Fin k) (Fin m) ℝ)
    (ξ : Fin m → ℝ) (j : Fin k) :
    (P.mulVec ξ) j = ∑ t : Fin m, vertexContribution P ξ j t := by
  simp [Matrix.mulVec, dotProduct, vertexContribution]

/-- Restriction of the logit decomposition to the support vertices `S` of the simplex containing
`x` (vertices `t` outside `S` satisfy `ξ t = 0` and contribute `0`). -/
theorem mulVec_eq_sum_support_vertexContribution (P : Matrix (Fin k) (Fin m) ℝ)
    (ξ : Fin m → ℝ) (S : Finset (Fin m)) (hS : ∀ t, t ∉ S → ξ t = 0) (j : Fin k) :
    (P.mulVec ξ) j = ∑ t ∈ S, vertexContribution P ξ j t := by
  rw [mulVec_eq_sum_vertexContribution]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ ?_
  simp [vertexContribution, hS t ht]

/-- A subset `U ⊆ V` is $\varepsilon$-representative of `V` if every `v ∈ V` lies within Euclidean
distance strictly less than $\varepsilon$ of some `u ∈ U` (Section 7 `\label{sec:experiments}`). -/
def IsEpsRepresentative (ε : ℝ) (U V : Finset (Euc n)) : Prop :=
  U ⊆ V ∧ ∀ v ∈ V, ∃ u ∈ U, dist u v < ε

/-- Every finite dataset `V` is $\varepsilon$-representative of itself for any $\varepsilon > 0$. -/
theorem isEpsRepresentative_self {ε : ℝ} (hε : 0 < ε) (V : Finset (Euc n)) :
    IsEpsRepresentative ε V V :=
  ⟨Finset.Subset.refl V, fun v hv ↦ ⟨v, hv, by simpa using hε⟩⟩

/-- Enlarging $\varepsilon$ preserves $\varepsilon$-representativeness. -/
theorem IsEpsRepresentative.mono_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {U V : Finset (Euc n)}
    (h : IsEpsRepresentative ε₁ U V) : IsEpsRepresentative ε₂ U V :=
  ⟨h.1, fun v hv ↦ let ⟨u, hu, hd⟩ := h.2 v hv; ⟨u, hu, hd.trans_le hε⟩⟩

/-- Enlarging the support subset `U ⊆ U' ⊆ V` preserves $\varepsilon$-representativeness. -/
theorem IsEpsRepresentative.mono_subset {ε : ℝ} {U U' V : Finset (Euc n)}
    (h : IsEpsRepresentative ε U V) (hUU' : U ⊆ U') (hU'V : U' ⊆ V) :
    IsEpsRepresentative ε U' V :=
  ⟨hU'V, fun v hv ↦ let ⟨u, hu, hd⟩ := h.2 v hv; ⟨u, hUU' hu, hd⟩⟩

end ExplainabilityAndSubsampling

end Papers.arxiv_2306_00010
