module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Papers.arxiv_2301_00787.GreensInversion
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Phase Space, Variational Derivatives, and Fundamental Poisson Brackets

Formalizes the 10-field Hamilton-Jacobi phase space `(h_{00}, h_{0i}, h_{ij}, K_{ij}, ψ_{ij};`
`π^{00}, π^{0i}, π^{ij}, P^{ij}, Λ^{ij})` on 3D spatial Schwartz slices, the `L²` pairing and
symmetric tensor smearing kernels, Gateaux variational derivatives, and the fundamental Poisson
brackets with the `{K_{ij}, P^{kl}}` erratum repair.

## Main declarations

- `ip3`, `sym3`, `symKron3`: 3D `L²` pairing, symmetrization, and symmetric Kronecker kernel.
- `PhasePoint`, `IsSymmPhase`, `phasePairing`, `HasVarDerivAt`, `poissonBracketGrad`: canonical
  10-field phase space, Gateaux derivative, and fundamental Poisson bracket.
- `smearH00`..`smearLambda`, `gradSmearH00`..`gradSmearLambda`, `hasVarDerivAt_smear*`: smeared
  coordinate functionals and their variational gradients.
- `pb_h00_pi00`, `pb_h0_pi0`, `pb_h_pi`, `pb_K_pi_eq_zero`, `pb_K_P`, `pb_psi_Lambda`: fundamental
  Poisson brackets of the extended phase space.

## Source correspondence & errata

`arXiv:2301.00787v1`, Section II, lines 140-148 (`\eqref{FPB}`): fundamental Poisson brackets.
The printed bracket `{K_{ij}, π^{kl}}` is corrected to `{K_{ij}, P^{kl}}` (`pb_K_pi_eq_zero`,
`pb_K_P`).
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section SchwartzL2Pairing3D

/-- Contraction of `eta3` on the left index against a vector. -/
theorem sum_eta3_mul_left (i : Fin 3) (g : Fin 3 → ℝ) :
    (∑ k : Fin 3, eta3 i k * g k) = g i := by simp [eta3_def, ite_mul]

/-- Contraction of `eta3` on the right index against a vector. -/
theorem sum_eta3_mul_right (i : Fin 3) (g : Fin 3 → ℝ) :
    (∑ k : Fin 3, eta3 k i * g k) = g i := by
  simp_rw [eta3_symm _ i]; exact sum_eta3_mul_left i g

/-- Spatial `L²` inner product of two 3D real Schwartz functions. -/
def ip3 (f g : 𝓢(Space3, ℝ)) : ℝ := ∫ x : Space3, f x * g x
/-- Definitional equation for `ip3`. -/
theorem ip3_def (f g : 𝓢(Space3, ℝ)) : ip3 f g = ∫ x : Space3, f x * g x := by rw [ip3]
/-- Commutativity of `ip3`. -/
theorem ip3_comm (f g : 𝓢(Space3, ℝ)) : ip3 f g = ip3 g f := by simp only [ip3_def, mul_comm]
/-- Left zero annihilation for `ip3`. -/
@[simp] theorem ip3_zero_left (g : 𝓢(Space3, ℝ)) : ip3 0 g = 0 := by simp [ip3_def]
/-- Right zero annihilation for `ip3`. -/
@[simp] theorem ip3_zero_right (f : 𝓢(Space3, ℝ)) : ip3 f 0 = 0 := by simp [ip3_def]
/-- Left additivity of `ip3`. -/
theorem ip3_add_left (f₁ f₂ g : 𝓢(Space3, ℝ)) : ip3 (f₁ + f₂) g = ip3 f₁ g + ip3 f₂ g := by
  simp only [ip3_def, add_apply, add_mul]
  exact MeasureTheory.integral_add (integrable_schwartz3_mul f₁ g) (integrable_schwartz3_mul f₂ g)
/-- Right additivity of `ip3`. -/
theorem ip3_add_right (f g₁ g₂ : 𝓢(Space3, ℝ)) : ip3 f (g₁ + g₂) = ip3 f g₁ + ip3 f g₂ := by
  rw [ip3_comm, ip3_add_left, ip3_comm g₁ f, ip3_comm g₂ f]
/-- Left negation of `ip3`. -/
theorem ip3_neg_left (f g : 𝓢(Space3, ℝ)) : ip3 (-f) g = -ip3 f g := by
  simp only [ip3_def, neg_apply, neg_mul, MeasureTheory.integral_neg]
/-- Right negation of `ip3`. -/
theorem ip3_neg_right (f g : 𝓢(Space3, ℝ)) : ip3 f (-g) = -ip3 f g := by
  rw [ip3_comm, ip3_neg_left, ip3_comm g f]
/-- Left subtraction of `ip3`. -/
theorem ip3_sub_left (f₁ f₂ g : 𝓢(Space3, ℝ)) : ip3 (f₁ - f₂) g = ip3 f₁ g - ip3 f₂ g := by
  rw [sub_eq_add_neg, ip3_add_left, ip3_neg_left, ← sub_eq_add_neg]
/-- Right subtraction of `ip3`. -/
theorem ip3_sub_right (f g₁ g₂ : 𝓢(Space3, ℝ)) : ip3 f (g₁ - g₂) = ip3 f g₁ - ip3 f g₂ := by
  rw [ip3_comm, ip3_sub_left, ip3_comm g₁ f, ip3_comm g₂ f]
/-- Left homogeneity of `ip3`. -/
theorem ip3_smul_left (c : ℝ) (f g : 𝓢(Space3, ℝ)) : ip3 (c • f) g = c * ip3 f g := by
  simp only [ip3_def, smul_apply, smul_eq_mul, mul_assoc, MeasureTheory.integral_const_mul]
/-- Right homogeneity of `ip3`. -/
theorem ip3_smul_right (c : ℝ) (f g : 𝓢(Space3, ℝ)) : ip3 f (c • g) = c * ip3 f g := by
  rw [ip3_comm, ip3_smul_left, ip3_comm g f]
/-- Left finite-sum linearity of `ip3`. -/
theorem ip3_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Space3, ℝ)) (g : 𝓢(Space3, ℝ)) :
    ip3 (∑ i ∈ s, f i) g = ∑ i ∈ s, ip3 (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, ip3_add_left, ih, Finset.sum_insert ha]
/-- Right finite-sum linearity of `ip3`. -/
theorem ip3_sum_right {ι : Type*} (s : Finset ι) (f : 𝓢(Space3, ℝ)) (g : ι → 𝓢(Space3, ℝ)) :
    ip3 f (∑ i ∈ s, g i) = ∑ i ∈ s, ip3 f (g i) := by
  rw [ip3_comm, ip3_sum_left]; exact Finset.sum_congr rfl fun i _ ↦ ip3_comm (g i) f
/-- Spatial integration by parts shifting `sd3 i` from right to left. -/
theorem ip3_sd3_right (i : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    ip3 f (sd3 i g) = -ip3 (sd3 i f) g := integral_mul_sd3_eq_neg f g i
/-- Spatial integration by parts shifting `sd3 i` from left to right. -/
theorem ip3_sd3_left (i : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    ip3 (sd3 i f) g = -ip3 f (sd3 i g) := by rw [ip3_sd3_right, neg_neg]
/-- Swapping two spatial coordinate derivatives across `ip3`. -/
theorem ip3_sd3_sd3_swap (i j : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    ip3 (sd3 i f) (sd3 j g) = ip3 (sd3 j f) (sd3 i g) := by
  rw [ip3_sd3_left, sd3_comm i j, ip3_sd3_right, neg_neg]
/-- Self-adjointness of `slap3` under `ip3`. -/
theorem ip3_slap3_right (f g : 𝓢(Space3, ℝ)) : ip3 f (slap3 g) = ip3 (slap3 f) g :=
  integral_mul_slap3_eq_left f g
/-- Gradient-squared identity for `ip3 f (slap3 g)`. -/
theorem ip3_slap3_eq_neg_sum (f g : 𝓢(Space3, ℝ)) :
    ip3 f (slap3 g) = -∑ k : Fin 3, ip3 (sd3 k f) (sd3 k g) := by
  rw [slap3_eq_sum_sd3, ip3_sum_right, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ ip3_sd3_right k f (sd3 k g)

/-- Self-adjointness of `tensorCurlSym` under `ip3` on symmetric spatial tensors. -/
theorem ip3_tensorCurlSym_right {f g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (hg : ∀ i j, g i j = g j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (f i j) (tensorCurlSym g i j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 (tensorCurlSym f i j) (g i j) := by
  have hsplit : ∀ A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ),
      (∑ i, ∑ j, ip3 (A i j) (tensorCurlSym B i j)) =
        (∑ i, ∑ j, ∑ k, ∑ m, eps3 i k m * ip3 (A i j) (sd3 m (B k j))) +
        ∑ i, ∑ j, ∑ k, ∑ m, eps3 j k m * ip3 (A i j) (sd3 m (B k i)) := fun A B ↦ by
    simp_rw [tensorCurlSym_def, ip3_sum_right, ip3_add_right, ip3_smul_right,
      Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, ∑ k, ∑ m, eps3 i k m * ip3 (f i j) (sd3 m (g k j))) =
      ∑ i, ∑ j, ∑ k, ∑ m, eps3 i k m * ip3 (g i j) (sd3 m (f k j)) := by
    have ht : ∀ i j k m, eps3 i k m * ip3 (f i j) (sd3 m (g k j)) =
        eps3 k i m * ip3 (g k j) (sd3 m (f i j)) := fun i j k m ↦ by
      rw [ip3_sd3_right, ip3_comm (sd3 m (f i j)), eps3_swap_fst_snd i k m]; ring
    simp_rw [ht]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have h2 : (∑ i, ∑ j, ∑ k, ∑ m, eps3 j k m * ip3 (f i j) (sd3 m (g k i))) =
      ∑ i, ∑ j, ∑ k, ∑ m, eps3 j k m * ip3 (g i j) (sd3 m (f k i)) := by
    have ht : ∀ i j k m, eps3 j k m * ip3 (f i j) (sd3 m (g k i)) =
        eps3 k j m * ip3 (g i k) (sd3 m (f j i)) := fun i j k m ↦ by
      rw [ip3_sd3_right, ip3_comm (sd3 m (f i j)), eps3_swap_fst_snd j k m, hf i j, hg k i]; ring
    simp_rw [ht]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hsplit f g]; simp_rw [ip3_comm (tensorCurlSym f _ _)]; rw [hsplit g f, h1, h2]

/-- Symmetrization of `M` inside the `ricci3` pairing when `h` is symmetric. -/
theorem ip3_ricci3_symm {h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (hh : ∀ i j, h i j = h j i)
    (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (M i j) (ricci3 h i j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 ((1 / 2 : ℝ) • (M i j + M j i)) (ricci3 h i j) := by
  simp_rw [ip3_smul_left, ip3_add_left, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, ip3 (M j i) (ricci3 h i j)) = ∑ i, ∑ j, ip3 (M i j) (ricci3 h i j) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [ricci3_symm hh j i])
  rw [hswap]; ring

/-- Dual operator identity for `ip3 φ (ricciScalar3 h)`. -/
theorem ip3_ricciScalar3_eq (φ : 𝓢(Space3, ℝ)) (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    ip3 φ (ricciScalar3 h) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 (sd3 i (sd3 j φ) - eta3 i j • slap3 φ) (h i j) := by
  rw [ricciScalar3_def, ip3_sub_right, ip3_sum_right, ip3_sum_right]
  have h1 : (∑ i, ip3 φ (∑ j, sd3 i (sd3 j (h i j)))) =
      ∑ i, ∑ j, ip3 (sd3 i (sd3 j φ)) (h i j) := Finset.sum_congr rfl fun i _ ↦ by
    rw [ip3_sum_right]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ip3_sd3_right, ip3_sd3_right, neg_neg, sd3_comm j i]
  have h2 : (∑ i, ip3 φ (slap3 (h i i))) = ∑ i, ∑ j, ip3 (eta3 i j • slap3 φ) (h i j) := by
    simp_rw [ip3_smul_left, sum_eta3_mul_left, ip3_slap3_right]
  simp_rw [ip3_sub_left, Finset.sum_sub_distrib, h1, h2]

/-- Self-adjointness of the 3D linearized Einstein bilinear form `R_{ij} - (1/2) η_{ij} R`
on symmetric spatial Schwartz tensors. -/
theorem ip3_einstein3_symm {h₁ h₂ : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (h₁s : ∀ i j, h₁ i j = h₁ j i) (h₂s : ∀ i j, h₂ i j = h₂ j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (h₁ i j) (ricci3 h₂ i j) -
      (1 / 2 : ℝ) * ip3 (symTensorTrace3 h₁) (ricciScalar3 h₂)) =
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (h₂ i j) (ricci3 h₁ i j) -
      (1 / 2 : ℝ) * ip3 (symTensorTrace3 h₂) (ricciScalar3 h₁)) := by
  have hexp : ∀ A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ),
      (∀ i j, A i j = A j i) → (∀ i j, B i j = B j i) →
      (∑ i, ∑ j, ip3 (A i j) (ricci3 B i j) -
        (1 / 2 : ℝ) * ip3 (symTensorTrace3 A) (ricciScalar3 B)) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ip3 (sd3 k (A i j)) (sd3 k (B i j))) -
        ∑ j, ip3 (∑ i, sd3 i (A i j)) (∑ k, sd3 k (B k j)) -
        (1 / 2 : ℝ) * ip3 (∑ i, ∑ j, sd3 i (sd3 j (A i j))) (symTensorTrace3 B) -
        (1 / 2 : ℝ) * ip3 (symTensorTrace3 A) (∑ i, ∑ j, sd3 i (sd3 j (B i j))) +
        (1 / 2 : ℝ) * ip3 (symTensorTrace3 A) (slap3 (symTensorTrace3 B)) := by
    intro A B hAs hBs
    have s1 : (∑ i, ∑ j, ∑ k, ip3 (A i j) (sd3 i (sd3 k (B j k)))) =
        -∑ j, ip3 (∑ i, sd3 i (A i j)) (∑ k, sd3 k (B k j)) := by
      have ht : ∀ i j k, ip3 (A i j) (sd3 i (sd3 k (B j k))) =
          -ip3 (sd3 i (A i j)) (sd3 k (B k j)) := fun i j k ↦ by rw [ip3_sd3_right, hBs j k]
      simp_rw [ht, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [← ip3_sum_right, ← ip3_sum_left])
    have s2 : (∑ i, ∑ j, ∑ k, ip3 (A i j) (sd3 j (sd3 k (B i k)))) =
        -∑ j, ip3 (∑ i, sd3 i (A i j)) (∑ k, sd3 k (B k j)) := by
      rw [Finset.sum_comm, ← s1]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ by rw [hAs i j]
    have s3 : (∑ i, ∑ j, ∑ k, ip3 (A i j) (sd3 i (sd3 j (B k k)))) =
        ip3 (∑ i, ∑ j, sd3 i (sd3 j (A i j))) (symTensorTrace3 B) := by
      have hi : ∀ i j, (∑ k, ip3 (A i j) (sd3 i (sd3 j (B k k)))) =
          ip3 (sd3 i (sd3 j (A i j))) (symTensorTrace3 B) := fun i j ↦ by
        simp_rw [ip3_sd3_right, neg_neg, sd3_comm j i, ← ip3_sum_right, ← symTensorTrace3_def]
      simp_rw [hi, ← ip3_sum_left]
    have s4 : (∑ i, ∑ j, ip3 (A i j) (slap3 (B i j))) =
        -∑ i, ∑ j, ∑ k, ip3 (sd3 k (A i j)) (sd3 k (B i j)) := by
      simp_rw [ip3_slap3_eq_neg_sum, Finset.sum_neg_distrib]
    have hlhs : (∑ i, ∑ j, ip3 (A i j) (ricci3 B i j)) = (1 / 2 : ℝ) *
        ((∑ i, ∑ j, ∑ k, ip3 (A i j) (sd3 i (sd3 k (B j k)))) +
          (∑ i, ∑ j, ∑ k, ip3 (A i j) (sd3 j (sd3 k (B i k)))) -
          (∑ i, ∑ j, ∑ k, ip3 (A i j) (sd3 i (sd3 j (B k k)))) -
          ∑ i, ∑ j, ip3 (A i j) (slap3 (B i j))) := by
      simp_rw [ricci3_def, ip3_smul_right, ip3_sub_right, ip3_add_right, ip3_sum_right,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hSc : ip3 (symTensorTrace3 A) (ricciScalar3 B) =
        ip3 (symTensorTrace3 A) (∑ i, ∑ j, sd3 i (sd3 j (B i j))) -
          ip3 (symTensorTrace3 A) (slap3 (symTensorTrace3 B)) := by
      rw [ricciScalar3_def, ip3_sub_right, symTensorTrace3_def (f := B), map_sum]
    rw [hlhs, s1, s2, s3, s4, hSc]; ring
  rw [hexp h₁ h₂ h₁s h₂s, hexp h₂ h₁ h₂s h₁s]
  simp_rw [ip3_comm (sd3 _ (h₁ _ _)), ip3_comm (∑ i, sd3 i (h₁ i _))]
  rw [ip3_comm (symTensorTrace3 h₁), ip3_comm (symTensorTrace3 h₂), ip3_slap3_right,
    ip3_comm (slap3 (symTensorTrace3 h₁))]; ring

/-- Symmetrization `(1/2)(M_{ij} + M_{ji})` of a `3 × 3` Schwartz tensor field. -/
def sym3 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  (1 / 2 : ℝ) • (M i j + M j i)
/-- Definitional equation for `sym3`. -/
theorem sym3_def (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    sym3 M i j = (1 / 2 : ℝ) • (M i j + M j i) := by rw [sym3]
/-- Pointwise evaluation of `sym3`. -/
@[simp] theorem sym3_apply (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) (x : Space3) :
    sym3 M i j x = (1 / 2 : ℝ) * (M i j x + M j i x) := by
  rw [sym3_def]; simp only [smul_apply, smul_eq_mul, add_apply]
/-- Symmetry of `sym3 M` in its tensor indices. -/
theorem sym3_symm (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    sym3 M i j = sym3 M j i := by simp only [sym3_def, add_comm]
/-- On symmetric tensors, `sym3` acts as the identity. -/
theorem sym3_eq_self {M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (hM : ∀ i j, M i j = M j i)
    (i j : Fin 3) : sym3 M i j = M i j := by
  rw [sym3_def, hM j i, ← two_smul ℝ, smul_smul]; norm_num
/-- Zero preservation for `sym3`. -/
@[simp] theorem sym3_zero (i j : Fin 3) : sym3 0 i j = 0 := by simp [sym3_def]
/-- Additivity of `sym3`. -/
theorem sym3_add (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    sym3 (M + N) i j = sym3 M i j + sym3 N i j := by
  simp only [sym3_def, Pi.add_apply, ← smul_add]; congr 1; abel
/-- Negation compatibility of `sym3`. -/
theorem sym3_neg (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    sym3 (-M) i j = -sym3 M i j := by
  simp only [sym3_def, Pi.neg_apply, ← smul_neg]; congr 1; abel
/-- Scalar homogeneity of `sym3`. -/
theorem sym3_smul (c : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    sym3 (c • M) i j = c • sym3 M i j := by
  simp only [sym3_def, Pi.smul_apply, ← smul_add, smul_comm c (1 / 2 : ℝ)]
/-- Idempotence of `sym3`. -/
@[simp] theorem sym3_sym3 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    sym3 (sym3 M) i j = sym3 M i j := sym3_eq_self (sym3_symm M) i j
/-- Left absorption of `sym3` in a contraction with a symmetric tensor. -/
theorem sum_ip3_sym3_left {M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (hN : ∀ i j, N i j = N j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (sym3 M i j) (N i j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 (M i j) (N i j) := by
  simp_rw [sym3_def, ip3_smul_left, ip3_add_left, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs : (∑ i, ∑ j, ip3 (M j i) (N i j)) = ∑ i, ∑ j, ip3 (M i j) (N i j) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hN j i])
  rw [hs]; ring
/-- Right absorption of `sym3` in a contraction with a symmetric tensor. -/
theorem sum_ip3_sym3_right {M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (hM : ∀ i j, M i j = M j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (M i j) (sym3 N i j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 (M i j) (N i j) := by
  simp_rw [ip3_comm (M _ _)]; exact sum_ip3_sym3_left hM

/-- Symmetric Kronecker delta smearing kernel `(1/2)(δ_{ia} δ_{jb} + δ_{ib} δ_{ja}) • φ`. -/
def symKron3 (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  ((1 / 2 : ℝ) * (eta3 i a * eta3 j b + eta3 i b * eta3 j a)) • φ
/-- Definitional equation for `symKron3`. -/
theorem symKron3_def (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    symKron3 a b φ i j = ((1 / 2 : ℝ) * (eta3 i a * eta3 j b + eta3 i b * eta3 j a)) • φ := by
  rw [symKron3]
/-- Pointwise evaluation of `symKron3`. -/
@[simp] theorem symKron3_apply (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) (x : Space3) :
    symKron3 a b φ i j x = (1 / 2 : ℝ) * (eta3 i a * eta3 j b + eta3 i b * eta3 j a) * φ x := by
  rw [symKron3_def]; simp only [smul_apply, smul_eq_mul]
/-- Symmetry of `symKron3 a b φ` in its `(i, j)` indices. -/
theorem symKron3_symm (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    symKron3 a b φ i j = symKron3 a b φ j i := by
  simp only [symKron3_def, eta3_symm i a, eta3_symm j b, eta3_symm i b, eta3_symm j a]
  congr 1; ring
/-- Fixed-point property of `sym3` on `symKron3`. -/
@[simp] theorem sym3_symKron3 (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    sym3 (symKron3 a b φ) i j = symKron3 a b φ i j := sym3_eq_self (symKron3_symm a b φ) i j
/-- Contraction of `symKron3 a b φ` against an arbitrary tensor `M` equals
`ip3 φ (sym3 M a b)`. -/
theorem sum_ip3_symKron3 (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (symKron3 a b φ i j) (M i j)) = ip3 φ (sym3 M a b) := by
  simp only [symKron3_def, ip3_smul_left, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, sum_eta3_mul_right, sym3_def, ip3_smul_right, ip3_add_right]
/-- Contraction of `symKron3 a b φ` against a symmetric tensor `M`. -/
theorem sum_ip3_symKron3_symm (a b : Fin 3) (φ : 𝓢(Space3, ℝ))
    {M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (hM : ∀ i j, M i j = M j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (symKron3 a b φ i j) (M i j)) = ip3 φ (M a b) := by
  rw [sum_ip3_symKron3, sym3_eq_self hM]
/-- Contraction of two symmetric Kronecker smearing kernels. -/
theorem sum_ip3_symKron3_symKron3 (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (symKron3 a b φ i j) (symKron3 c d ψ i j)) =
      (1 / 2 : ℝ) * (eta3 a c * eta3 b d + eta3 a d * eta3 b c) * ip3 φ ψ := by
  rw [sum_ip3_symKron3_symm a b φ (symKron3_symm c d ψ), symKron3_def, ip3_smul_right]

end SchwartzL2Pairing3D

section PhaseSpaceAndBrackets

/-- Ten-field Hamilton-Jacobi phase point `(h_{00}, h_{0i}, h_{ij}, K_{ij}, ψ_{ij};
π^{00}, π^{0i}, π^{ij}, P^{ij}, Λ^{ij})` on `Space3`. -/
@[ext] structure PhasePoint where
  /-- Lapse perturbation `h_{00}`. -/ h00 : 𝓢(Space3, ℝ)
  /-- Shift perturbation `h_{0i}`. -/ h0 : Fin 3 → 𝓢(Space3, ℝ)
  /-- Spatial metric perturbation `h_{ij}`. -/ h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)
  /-- Auxiliary extrinsic curvature `K_{ij}`. -/ K : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)
  /-- Lagrange multiplier `ψ_{ij}`. -/ psi : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)
  /-- Canonical momentum `π^{00}` conjugate to `h_{00}`. -/ pi00 : 𝓢(Space3, ℝ)
  /-- Canonical momentum `π^{0i}` conjugate to `h_{0i}`. -/ pi0 : Fin 3 → 𝓢(Space3, ℝ)
  /-- Canonical momentum `π^{ij}` conjugate to `h_{ij}`. -/ pi : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)
  /-- Canonical momentum `P^{ij}` conjugate to `K_{ij}`. -/ P : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)
  /-- Canonical momentum `Λ^{ij}` conjugate to `ψ_{ij}`. -/ Lambda : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)

namespace PhasePoint

/-- Componentwise `AddCommGroup` structure on `PhasePoint`. -/
instance instAddCommGroup : AddCommGroup PhasePoint where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  add a b := ⟨a.h00 + b.h00, a.h0 + b.h0, a.h + b.h, a.K + b.K, a.psi + b.psi,
    a.pi00 + b.pi00, a.pi0 + b.pi0, a.pi + b.pi, a.P + b.P, a.Lambda + b.Lambda⟩
  neg a := ⟨-a.h00, -a.h0, -a.h, -a.K, -a.psi, -a.pi00, -a.pi0, -a.pi, -a.P, -a.Lambda⟩
  sub a b := ⟨a.h00 - b.h00, a.h0 - b.h0, a.h - b.h, a.K - b.K, a.psi - b.psi,
    a.pi00 - b.pi00, a.pi0 - b.pi0, a.pi - b.pi, a.P - b.P, a.Lambda - b.Lambda⟩
  nsmul := @nsmulRec PhasePoint ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
    ⟨fun a b ↦ ⟨a.h00 + b.h00, a.h0 + b.h0, a.h + b.h, a.K + b.K, a.psi + b.psi,
      a.pi00 + b.pi00, a.pi0 + b.pi0, a.pi + b.pi, a.P + b.P, a.Lambda + b.Lambda⟩⟩
  zsmul := @zsmulRec PhasePoint ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
    ⟨fun a b ↦ ⟨a.h00 + b.h00, a.h0 + b.h0, a.h + b.h, a.K + b.K, a.psi + b.psi,
      a.pi00 + b.pi00, a.pi0 + b.pi0, a.pi + b.pi, a.P + b.P, a.Lambda + b.Lambda⟩⟩
    ⟨fun a ↦ ⟨-a.h00, -a.h0, -a.h, -a.K, -a.psi, -a.pi00, -a.pi0, -a.pi, -a.P, -a.Lambda⟩⟩
    (@nsmulRec PhasePoint ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
      ⟨fun a b ↦ ⟨a.h00 + b.h00, a.h0 + b.h0, a.h + b.h, a.K + b.K, a.psi + b.psi,
        a.pi00 + b.pi00, a.pi0 + b.pi0, a.pi + b.pi, a.P + b.P, a.Lambda + b.Lambda⟩⟩)
  add_assoc _ _ _ := by apply PhasePoint.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply PhasePoint.ext <;> exact zero_add _
  add_zero _ := by apply PhasePoint.ext <;> exact add_zero _
  neg_add_cancel _ := by apply PhasePoint.ext <;> exact neg_add_cancel _
  add_comm _ _ := by apply PhasePoint.ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by apply PhasePoint.ext <;> exact sub_eq_add_neg _ _

/-- Componentwise `ℝ`-vector space structure on `PhasePoint`. -/
instance instModule : Module ℝ PhasePoint where
  smul c a := ⟨c • a.h00, c • a.h0, c • a.h, c • a.K, c • a.psi,
    c • a.pi00, c • a.pi0, c • a.pi, c • a.P, c • a.Lambda⟩
  one_smul _ := by apply PhasePoint.ext <;> exact one_smul _ _
  mul_smul _ _ _ := by apply PhasePoint.ext <;> exact mul_smul _ _ _
  smul_zero _ := by apply PhasePoint.ext <;> exact smul_zero _
  smul_add _ _ _ := by apply PhasePoint.ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by apply PhasePoint.ext <;> exact add_smul _ _ _
  zero_smul _ := by apply PhasePoint.ext <;> exact zero_smul _ _

@[simp] theorem zero_h00 : (0 : PhasePoint).h00 = 0 := rfl
@[simp] theorem zero_h0 : (0 : PhasePoint).h0 = 0 := rfl
@[simp] theorem zero_h : (0 : PhasePoint).h = 0 := rfl
@[simp] theorem zero_K : (0 : PhasePoint).K = 0 := rfl
@[simp] theorem zero_psi : (0 : PhasePoint).psi = 0 := rfl
@[simp] theorem zero_pi00 : (0 : PhasePoint).pi00 = 0 := rfl
@[simp] theorem zero_pi0 : (0 : PhasePoint).pi0 = 0 := rfl
@[simp] theorem zero_pi : (0 : PhasePoint).pi = 0 := rfl
@[simp] theorem zero_P : (0 : PhasePoint).P = 0 := rfl
@[simp] theorem zero_Lambda : (0 : PhasePoint).Lambda = 0 := rfl
@[simp] theorem add_h00 (a b : PhasePoint) : (a + b).h00 = a.h00 + b.h00 := rfl
@[simp] theorem add_h0 (a b : PhasePoint) : (a + b).h0 = a.h0 + b.h0 := rfl
@[simp] theorem add_h (a b : PhasePoint) : (a + b).h = a.h + b.h := rfl
@[simp] theorem add_K (a b : PhasePoint) : (a + b).K = a.K + b.K := rfl
@[simp] theorem add_psi (a b : PhasePoint) : (a + b).psi = a.psi + b.psi := rfl
@[simp] theorem add_pi00 (a b : PhasePoint) : (a + b).pi00 = a.pi00 + b.pi00 := rfl
@[simp] theorem add_pi0 (a b : PhasePoint) : (a + b).pi0 = a.pi0 + b.pi0 := rfl
@[simp] theorem add_pi (a b : PhasePoint) : (a + b).pi = a.pi + b.pi := rfl
@[simp] theorem add_P (a b : PhasePoint) : (a + b).P = a.P + b.P := rfl
@[simp] theorem add_Lambda (a b : PhasePoint) : (a + b).Lambda = a.Lambda + b.Lambda := rfl
@[simp] theorem neg_h00 (a : PhasePoint) : (-a).h00 = -a.h00 := rfl
@[simp] theorem neg_h0 (a : PhasePoint) : (-a).h0 = -a.h0 := rfl
@[simp] theorem neg_h (a : PhasePoint) : (-a).h = -a.h := rfl
@[simp] theorem neg_K (a : PhasePoint) : (-a).K = -a.K := rfl
@[simp] theorem neg_psi (a : PhasePoint) : (-a).psi = -a.psi := rfl
@[simp] theorem neg_pi00 (a : PhasePoint) : (-a).pi00 = -a.pi00 := rfl
@[simp] theorem neg_pi0 (a : PhasePoint) : (-a).pi0 = -a.pi0 := rfl
@[simp] theorem neg_pi (a : PhasePoint) : (-a).pi = -a.pi := rfl
@[simp] theorem neg_P (a : PhasePoint) : (-a).P = -a.P := rfl
@[simp] theorem neg_Lambda (a : PhasePoint) : (-a).Lambda = -a.Lambda := rfl
@[simp] theorem sub_h00 (a b : PhasePoint) : (a - b).h00 = a.h00 - b.h00 := rfl
@[simp] theorem sub_h0 (a b : PhasePoint) : (a - b).h0 = a.h0 - b.h0 := rfl
@[simp] theorem sub_h (a b : PhasePoint) : (a - b).h = a.h - b.h := rfl
@[simp] theorem sub_K (a b : PhasePoint) : (a - b).K = a.K - b.K := rfl
@[simp] theorem sub_psi (a b : PhasePoint) : (a - b).psi = a.psi - b.psi := rfl
@[simp] theorem sub_pi00 (a b : PhasePoint) : (a - b).pi00 = a.pi00 - b.pi00 := rfl
@[simp] theorem sub_pi0 (a b : PhasePoint) : (a - b).pi0 = a.pi0 - b.pi0 := rfl
@[simp] theorem sub_pi (a b : PhasePoint) : (a - b).pi = a.pi - b.pi := rfl
@[simp] theorem sub_P (a b : PhasePoint) : (a - b).P = a.P - b.P := rfl
@[simp] theorem sub_Lambda (a b : PhasePoint) : (a - b).Lambda = a.Lambda - b.Lambda := rfl
@[simp] theorem smul_h00 (c : ℝ) (a : PhasePoint) : (c • a).h00 = c • a.h00 := rfl
@[simp] theorem smul_h0 (c : ℝ) (a : PhasePoint) : (c • a).h0 = c • a.h0 := rfl
@[simp] theorem smul_h (c : ℝ) (a : PhasePoint) : (c • a).h = c • a.h := rfl
@[simp] theorem smul_K (c : ℝ) (a : PhasePoint) : (c • a).K = c • a.K := rfl
@[simp] theorem smul_psi (c : ℝ) (a : PhasePoint) : (c • a).psi = c • a.psi := rfl
@[simp] theorem smul_pi00 (c : ℝ) (a : PhasePoint) : (c • a).pi00 = c • a.pi00 := rfl
@[simp] theorem smul_pi0 (c : ℝ) (a : PhasePoint) : (c • a).pi0 = c • a.pi0 := rfl
@[simp] theorem smul_pi (c : ℝ) (a : PhasePoint) : (c • a).pi = c • a.pi := rfl
@[simp] theorem smul_P (c : ℝ) (a : PhasePoint) : (c • a).P = c • a.P := rfl
@[simp] theorem smul_Lambda (c : ℝ) (a : PhasePoint) : (c • a).Lambda = c • a.Lambda := rfl

end PhasePoint

/-- Predicate requiring symmetry `(i, j) ↔ (j, i)` for all spatial tensor components of `z`. -/
def IsSymmPhase (z : PhasePoint) : Prop :=
  (∀ i j, z.h i j = z.h j i) ∧ (∀ i j, z.K i j = z.K j i) ∧
    (∀ i j, z.psi i j = z.psi j i) ∧ (∀ i j, z.pi i j = z.pi j i) ∧
    (∀ i j, z.P i j = z.P j i) ∧ (∀ i j, z.Lambda i j = z.Lambda j i)

/-- Equivalence expanding `IsSymmPhase z` into its six tensor symmetry conditions. -/
theorem isSymmPhase_iff (z : PhasePoint) :
    IsSymmPhase z ↔
      (∀ i j, z.h i j = z.h j i) ∧ (∀ i j, z.K i j = z.K j i) ∧
        (∀ i j, z.psi i j = z.psi j i) ∧ (∀ i j, z.pi i j = z.pi j i) ∧
        (∀ i j, z.P i j = z.P j i) ∧ (∀ i j, z.Lambda i j = z.Lambda j i) := Iff.rfl

/-- Symmetry of the zero phase point. -/
theorem isSymmPhase_zero : IsSymmPhase 0 :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Symmetry is preserved under addition of phase points. -/
theorem IsSymmPhase.add {z₁ z₂ : PhasePoint} (h₁ : IsSymmPhase z₁) (h₂ : IsSymmPhase z₂) :
    IsSymmPhase (z₁ + z₂) :=
  ⟨fun i j ↦ by simp [h₁.1 i j, h₂.1 i j], fun i j ↦ by simp [h₁.2.1 i j, h₂.2.1 i j],
    fun i j ↦ by simp [h₁.2.2.1 i j, h₂.2.2.1 i j],
    fun i j ↦ by simp [h₁.2.2.2.1 i j, h₂.2.2.2.1 i j],
    fun i j ↦ by simp [h₁.2.2.2.2.1 i j, h₂.2.2.2.2.1 i j],
    fun i j ↦ by simp [h₁.2.2.2.2.2 i j, h₂.2.2.2.2.2 i j]⟩
/-- Symmetry is preserved under scalar multiplication of phase points. -/
theorem IsSymmPhase.smul (c : ℝ) {z : PhasePoint} (hz : IsSymmPhase z) : IsSymmPhase (c • z) :=
  ⟨fun i j ↦ by simp [hz.1 i j], fun i j ↦ by simp [hz.2.1 i j],
    fun i j ↦ by simp [hz.2.2.1 i j], fun i j ↦ by simp [hz.2.2.2.1 i j],
    fun i j ↦ by simp [hz.2.2.2.2.1 i j], fun i j ↦ by simp [hz.2.2.2.2.2 i j]⟩
/-- Symmetry is preserved under negation of phase points. -/
theorem IsSymmPhase.neg {z : PhasePoint} (hz : IsSymmPhase z) : IsSymmPhase (-z) := by
  simpa using hz.smul (-1)
/-- Symmetry is preserved under subtraction of phase points. -/
theorem IsSymmPhase.sub {z₁ z₂ : PhasePoint} (h₁ : IsSymmPhase z₁) (h₂ : IsSymmPhase z₂) :
    IsSymmPhase (z₁ - z₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Canonical `L²` pairing between functional gradient `g` and variation `δz` on `PhasePoint`. -/
def phasePairing (g δz : PhasePoint) : ℝ :=
  ip3 g.h00 δz.h00 + (∑ i, ip3 (g.h0 i) (δz.h0 i)) + (∑ i, ∑ j, ip3 (g.h i j) (δz.h i j)) +
    (∑ i, ∑ j, ip3 (g.K i j) (δz.K i j)) + (∑ i, ∑ j, ip3 (g.psi i j) (δz.psi i j)) +
    ip3 g.pi00 δz.pi00 + (∑ i, ip3 (g.pi0 i) (δz.pi0 i)) +
    (∑ i, ∑ j, ip3 (g.pi i j) (δz.pi i j)) + (∑ i, ∑ j, ip3 (g.P i j) (δz.P i j)) +
    (∑ i, ∑ j, ip3 (g.Lambda i j) (δz.Lambda i j))
/-- Definitional expansion of `phasePairing`. -/
theorem phasePairing_def (g δz : PhasePoint) :
    phasePairing g δz =
      ip3 g.h00 δz.h00 + (∑ i, ip3 (g.h0 i) (δz.h0 i)) + (∑ i, ∑ j, ip3 (g.h i j) (δz.h i j)) +
        (∑ i, ∑ j, ip3 (g.K i j) (δz.K i j)) + (∑ i, ∑ j, ip3 (g.psi i j) (δz.psi i j)) +
        ip3 g.pi00 δz.pi00 + (∑ i, ip3 (g.pi0 i) (δz.pi0 i)) +
        (∑ i, ∑ j, ip3 (g.pi i j) (δz.pi i j)) + (∑ i, ∑ j, ip3 (g.P i j) (δz.P i j)) +
        (∑ i, ∑ j, ip3 (g.Lambda i j) (δz.Lambda i j)) := by rw [phasePairing]
/-- Left zero annihilation for `phasePairing`. -/
@[simp] theorem phasePairing_zero_left (δz : PhasePoint) : phasePairing 0 δz = 0 := by
  simp [phasePairing_def]
/-- Right zero annihilation for `phasePairing`. -/
@[simp] theorem phasePairing_zero_right (g : PhasePoint) : phasePairing g 0 = 0 := by
  simp [phasePairing_def]
/-- Left additivity of `phasePairing`. -/
theorem phasePairing_add_left (g₁ g₂ δz : PhasePoint) :
    phasePairing (g₁ + g₂) δz = phasePairing g₁ δz + phasePairing g₂ δz := by
  simp [phasePairing_def, ip3_add_left, Finset.sum_add_distrib]; ring
/-- Right additivity of `phasePairing`. -/
theorem phasePairing_add_right (g δz₁ δz₂ : PhasePoint) :
    phasePairing g (δz₁ + δz₂) = phasePairing g δz₁ + phasePairing g δz₂ := by
  simp [phasePairing_def, ip3_add_right, Finset.sum_add_distrib]; ring
/-- Left scalar homogeneity of `phasePairing`. -/
theorem phasePairing_smul_left (c : ℝ) (g δz : PhasePoint) :
    phasePairing (c • g) δz = c * phasePairing g δz := by
  simp [phasePairing_def, ip3_smul_left, ← Finset.mul_sum]; ring
/-- Right scalar homogeneity of `phasePairing`. -/
theorem phasePairing_smul_right (c : ℝ) (g δz : PhasePoint) :
    phasePairing g (c • δz) = c * phasePairing g δz := by
  simp [phasePairing_def, ip3_smul_right, ← Finset.mul_sum]; ring
/-- Left negation of `phasePairing`. -/
theorem phasePairing_neg_left (g δz : PhasePoint) :
    phasePairing (-g) δz = -phasePairing g δz := by
  rw [← neg_one_smul ℝ g, phasePairing_smul_left]; ring
/-- Right negation of `phasePairing`. -/
theorem phasePairing_neg_right (g δz : PhasePoint) :
    phasePairing g (-δz) = -phasePairing g δz := by
  rw [← neg_one_smul ℝ δz, phasePairing_smul_right]; ring
/-- Left subtraction of `phasePairing`. -/
theorem phasePairing_sub_left (g₁ g₂ δz : PhasePoint) :
    phasePairing (g₁ - g₂) δz = phasePairing g₁ δz - phasePairing g₂ δz := by
  rw [sub_eq_add_neg g₁ g₂, phasePairing_add_left, phasePairing_neg_left, ← sub_eq_add_neg]
/-- Right subtraction of `phasePairing`. -/
theorem phasePairing_sub_right (g δz₁ δz₂ : PhasePoint) :
    phasePairing g (δz₁ - δz₂) = phasePairing g δz₁ - phasePairing g δz₂ := by
  rw [sub_eq_add_neg δz₁ δz₂, phasePairing_add_right, phasePairing_neg_right, ← sub_eq_add_neg]

/-- Gateaux variational derivative of a phase-space functional `F` at `z` along symmetric
directions `δz`. -/
def HasVarDerivAt (F : PhasePoint → ℝ) (grad : PhasePoint → PhasePoint) (z : PhasePoint) : Prop :=
  ∀ δz : PhasePoint, IsSymmPhase δz →
    HasDerivAt (fun ε : ℝ ↦ F (z + ε • δz)) (phasePairing (grad z) δz) 0
/-- Equivalence unfolding `HasVarDerivAt`. -/
theorem hasVarDerivAt_iff (F : PhasePoint → ℝ) (grad : PhasePoint → PhasePoint) (z : PhasePoint) :
    HasVarDerivAt F grad z ↔ ∀ δz : PhasePoint, IsSymmPhase δz →
      HasDerivAt (fun ε : ℝ ↦ F (z + ε • δz)) (phasePairing (grad z) δz) 0 := Iff.rfl

/-- Derivative at zero of a scalar quadratic polynomial `a + ε * b + ε ^ 2 * c`. -/
theorem hasVarDerivAt_quadratic_zero (a b c : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a + ε * b + ε ^ 2 * c) b 0 := by
  have hd := ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)
  convert hd using 1 <;> [ext ε; norm_num]; simp only [Pi.add_apply, id_eq]

/-- Variational derivative helper for affine functionals on `PhasePoint`. -/
theorem hasVarDerivAt_of_linear (F : PhasePoint → ℝ) (g z : PhasePoint)
    (hlin : ∀ δz : PhasePoint, IsSymmPhase δz →
      (∀ ε : ℝ, F (z + ε • δz) = F z + ε * F δz) ∧ F δz = phasePairing g δz) :
    HasVarDerivAt F (fun _ ↦ g) z := fun δz hδz ↦ by
  rcases hlin δz hδz with ⟨haff, hpair⟩
  have hfun : (fun ε : ℝ ↦ F (z + ε • δz)) = fun ε : ℝ ↦ F z + ε * phasePairing g δz := by
    ext ε; rw [haff ε, hpair]
  rw [hfun]
  have hd := (hasDerivAt_const (0 : ℝ) (F z)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (phasePairing g δz))
  convert hd using 1 <;> [ext ε; skip] <;> simp

private lemma hasVarDerivAt_ip3_comp (φ : 𝓢(Space3, ℝ)) {sel : PhasePoint → 𝓢(Space3, ℝ)}
    (hlin : ∀ z δz (ε : ℝ), sel (z + ε • δz) = sel z + ε • sel δz) (g : PhasePoint)
    (hpair : ∀ δz, IsSymmPhase δz → ip3 φ (sel δz) = phasePairing g δz) (z : PhasePoint) :
    HasVarDerivAt (fun w ↦ ip3 φ (sel w)) (fun _ ↦ g) z :=
  hasVarDerivAt_of_linear _ g z fun δz hδz ↦
    ⟨fun ε ↦ by simp [hlin, ip3_add_right, ip3_smul_right], hpair δz hδz⟩

/-- Fundamental Poisson bracket `{F, G}` evaluated on variational gradients `gf`, `gg`. -/
def poissonBracketGrad (gf gg : PhasePoint) : ℝ :=
  ip3 gf.h00 gg.pi00 - ip3 gf.pi00 gg.h00 +
    (1 / 2 : ℝ) * ∑ i, (ip3 (gf.h0 i) (gg.pi0 i) - ip3 (gf.pi0 i) (gg.h0 i)) +
    ∑ i, ∑ j, (ip3 (sym3 gf.h i j) (sym3 gg.pi i j) - ip3 (sym3 gf.pi i j) (sym3 gg.h i j)) +
    ∑ i, ∑ j, (ip3 (sym3 gf.K i j) (sym3 gg.P i j) - ip3 (sym3 gf.P i j) (sym3 gg.K i j)) +
    ∑ i, ∑ j,
      (ip3 (sym3 gf.psi i j) (sym3 gg.Lambda i j) - ip3 (sym3 gf.Lambda i j) (sym3 gg.psi i j))
/-- Definitional expansion of `poissonBracketGrad`. -/
theorem poissonBracketGrad_def (gf gg : PhasePoint) :
    poissonBracketGrad gf gg =
      ip3 gf.h00 gg.pi00 - ip3 gf.pi00 gg.h00 +
        (1 / 2 : ℝ) * ∑ i, (ip3 (gf.h0 i) (gg.pi0 i) - ip3 (gf.pi0 i) (gg.h0 i)) +
        ∑ i, ∑ j, (ip3 (sym3 gf.h i j) (sym3 gg.pi i j) - ip3 (sym3 gf.pi i j) (sym3 gg.h i j)) +
        ∑ i, ∑ j, (ip3 (sym3 gf.K i j) (sym3 gg.P i j) - ip3 (sym3 gf.P i j) (sym3 gg.K i j)) +
        ∑ i, ∑ j, (ip3 (sym3 gf.psi i j) (sym3 gg.Lambda i j) -
          ip3 (sym3 gf.Lambda i j) (sym3 gg.psi i j)) := by rw [poissonBracketGrad]
/-- Antisymmetry of `poissonBracketGrad`. -/
theorem poissonBracketGrad_antisymm (gf gg : PhasePoint) :
    poissonBracketGrad gf gg = -poissonBracketGrad gg gf := by
  simp only [poissonBracketGrad_def, ip3_comm gf.h00, ip3_comm gf.pi00, ip3_comm (gf.h0 _),
    ip3_comm (gf.pi0 _), ip3_comm (sym3 gf.h _ _), ip3_comm (sym3 gf.pi _ _),
    ip3_comm (sym3 gf.K _ _), ip3_comm (sym3 gf.P _ _), ip3_comm (sym3 gf.psi _ _),
    ip3_comm (sym3 gf.Lambda _ _), Finset.sum_sub_distrib]; ring
/-- Left zero annihilation for `poissonBracketGrad`. -/
@[simp] theorem poissonBracketGrad_zero_left (gg : PhasePoint) : poissonBracketGrad 0 gg = 0 := by
  simp [poissonBracketGrad_def]
/-- Right zero annihilation for `poissonBracketGrad`. -/
@[simp] theorem poissonBracketGrad_zero_right (gf : PhasePoint) : poissonBracketGrad gf 0 = 0 := by
  rw [poissonBracketGrad_antisymm, poissonBracketGrad_zero_left, neg_zero]
/-- Left additivity of `poissonBracketGrad`. -/
theorem poissonBracketGrad_add_left (gf₁ gf₂ gg : PhasePoint) :
    poissonBracketGrad (gf₁ + gf₂) gg = poissonBracketGrad gf₁ gg + poissonBracketGrad gf₂ gg := by
  simp [poissonBracketGrad_def, sym3_add, ip3_add_left, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]; ring
/-- Right additivity of `poissonBracketGrad`. -/
theorem poissonBracketGrad_add_right (gf gg₁ gg₂ : PhasePoint) :
    poissonBracketGrad gf (gg₁ + gg₂) = poissonBracketGrad gf gg₁ + poissonBracketGrad gf gg₂ := by
  rw [poissonBracketGrad_antisymm, poissonBracketGrad_add_left,
    poissonBracketGrad_antisymm gg₁ gf, poissonBracketGrad_antisymm gg₂ gf]; ring
/-- Left scalar homogeneity of `poissonBracketGrad`. -/
theorem poissonBracketGrad_smul_left (c : ℝ) (gf gg : PhasePoint) :
    poissonBracketGrad (c • gf) gg = c * poissonBracketGrad gf gg := by
  simp [poissonBracketGrad_def, sym3_smul, ip3_smul_left, Finset.sum_sub_distrib,
    ← Finset.mul_sum]; ring
/-- Right scalar homogeneity of `poissonBracketGrad`. -/
theorem poissonBracketGrad_smul_right (c : ℝ) (gf gg : PhasePoint) :
    poissonBracketGrad gf (c • gg) = c * poissonBracketGrad gf gg := by
  rw [poissonBracketGrad_antisymm, poissonBracketGrad_smul_left,
    poissonBracketGrad_antisymm gg gf]; ring
/-- Left negation of `poissonBracketGrad`. -/
theorem poissonBracketGrad_neg_left (gf gg : PhasePoint) :
    poissonBracketGrad (-gf) gg = -poissonBracketGrad gf gg := by
  rw [← neg_one_smul ℝ gf, poissonBracketGrad_smul_left]; ring
/-- Right negation of `poissonBracketGrad`. -/
theorem poissonBracketGrad_neg_right (gf gg : PhasePoint) :
    poissonBracketGrad gf (-gg) = -poissonBracketGrad gf gg := by
  rw [← neg_one_smul ℝ gg, poissonBracketGrad_smul_right]; ring
/-- Left subtraction of `poissonBracketGrad`. -/
theorem poissonBracketGrad_sub_left (gf₁ gf₂ gg : PhasePoint) :
    poissonBracketGrad (gf₁ - gf₂) gg = poissonBracketGrad gf₁ gg - poissonBracketGrad gf₂ gg := by
  rw [sub_eq_add_neg gf₁ gf₂, poissonBracketGrad_add_left, poissonBracketGrad_neg_left,
    ← sub_eq_add_neg]
/-- Right subtraction of `poissonBracketGrad`. -/
theorem poissonBracketGrad_sub_right (gf gg₁ gg₂ : PhasePoint) :
    poissonBracketGrad gf (gg₁ - gg₂) = poissonBracketGrad gf gg₁ - poissonBracketGrad gf gg₂ := by
  rw [sub_eq_add_neg gg₁ gg₂, poissonBracketGrad_add_right, poissonBracketGrad_neg_right,
    ← sub_eq_add_neg]

/-- Smeared coordinate functional `∫ φ h_{00}`. -/
def smearH00 (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ z.h00
/-- Smeared momentum functional `∫ φ π^{00}`. -/
def smearPi00 (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ z.pi00
/-- Smeared shift functional `∫ φ h_{0a}`. -/
def smearH0 (a : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (z.h0 a)
/-- Smeared shift-momentum functional `∫ φ π^{0a}`. -/
def smearPi0 (a : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (z.pi0 a)
/-- Smeared spatial metric functional `∫ φ h_{ab}`. -/
def smearH (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (z.h a b)
/-- Smeared spatial momentum functional `∫ φ π^{ab}`. -/
def smearPi (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (z.pi a b)
/-- Smeared extrinsic curvature functional `∫ φ K_{ab}`. -/
def smearK (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (z.K a b)
/-- Smeared curvature-momentum functional `∫ φ P^{ab}`. -/
def smearP (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (z.P a b)
/-- Smeared multiplier functional `∫ φ ψ_{ab}`. -/
def smearPsi (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (z.psi a b)
/-- Smeared multiplier-momentum functional `∫ φ Λ^{ab}`. -/
def smearLambda (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ip3 φ (z.Lambda a b)

/-- Variational gradient of `smearH00 φ`. -/
def gradSmearH00 (φ : 𝓢(Space3, ℝ)) : PhasePoint := ⟨φ, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- Variational gradient of `smearPi00 φ`. -/
def gradSmearPi00 (φ : 𝓢(Space3, ℝ)) : PhasePoint := ⟨0, 0, 0, 0, 0, φ, 0, 0, 0, 0⟩
/-- Variational gradient of `smearH0 a φ`. -/
def gradSmearH0 (a : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, fun i ↦ eta3 i a • φ, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- Variational gradient of `smearPi0 a φ`. -/
def gradSmearPi0 (a : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, 0, 0, fun i ↦ eta3 i a • φ, 0, 0, 0⟩
/-- Variational gradient of `smearH a b φ`. -/
def gradSmearH (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, symKron3 a b φ, 0, 0, 0, 0, 0, 0, 0⟩
/-- Variational gradient of `smearPi a b φ`. -/
def gradSmearPi (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, 0, 0, 0, symKron3 a b φ, 0, 0⟩
/-- Variational gradient of `smearK a b φ`. -/
def gradSmearK (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, symKron3 a b φ, 0, 0, 0, 0, 0, 0⟩
/-- Variational gradient of `smearP a b φ`. -/
def gradSmearP (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, symKron3 a b φ, 0⟩
/-- Variational gradient of `smearPsi a b φ`. -/
def gradSmearPsi (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, symKron3 a b φ, 0, 0, 0, 0, 0⟩
/-- Variational gradient of `smearLambda a b φ`. -/
def gradSmearLambda (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhasePoint :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, symKron3 a b φ⟩

/-- Definitional equation for `gradSmearH00`. -/
theorem gradSmearH00_def (φ : 𝓢(Space3, ℝ)) :
    gradSmearH00 φ = ⟨φ, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by rw [gradSmearH00]
/-- Definitional equation for `gradSmearPi00`. -/
theorem gradSmearPi00_def (φ : 𝓢(Space3, ℝ)) :
    gradSmearPi00 φ = ⟨0, 0, 0, 0, 0, φ, 0, 0, 0, 0⟩ := by rw [gradSmearPi00]
/-- Definitional equation for `gradSmearH0`. -/
theorem gradSmearH0_def (a : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradSmearH0 a φ = ⟨0, fun i ↦ eta3 i a • φ, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by rw [gradSmearH0]
/-- Definitional equation for `gradSmearPi0`. -/
theorem gradSmearPi0_def (a : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradSmearPi0 a φ = ⟨0, 0, 0, 0, 0, 0, fun i ↦ eta3 i a • φ, 0, 0, 0⟩ := by rw [gradSmearPi0]
/-- Definitional equation for `gradSmearH`. -/
theorem gradSmearH_def (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradSmearH a b φ = ⟨0, 0, symKron3 a b φ, 0, 0, 0, 0, 0, 0, 0⟩ := by rw [gradSmearH]
/-- Definitional equation for `gradSmearPi`. -/
theorem gradSmearPi_def (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradSmearPi a b φ = ⟨0, 0, 0, 0, 0, 0, 0, symKron3 a b φ, 0, 0⟩ := by rw [gradSmearPi]
/-- Definitional equation for `gradSmearK`. -/
theorem gradSmearK_def (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradSmearK a b φ = ⟨0, 0, 0, symKron3 a b φ, 0, 0, 0, 0, 0, 0⟩ := by rw [gradSmearK]
/-- Definitional equation for `gradSmearP`. -/
theorem gradSmearP_def (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradSmearP a b φ = ⟨0, 0, 0, 0, 0, 0, 0, 0, symKron3 a b φ, 0⟩ := by rw [gradSmearP]
/-- Definitional equation for `gradSmearPsi`. -/
theorem gradSmearPsi_def (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradSmearPsi a b φ = ⟨0, 0, 0, 0, symKron3 a b φ, 0, 0, 0, 0, 0⟩ := by rw [gradSmearPsi]
/-- Definitional equation for `gradSmearLambda`. -/
theorem gradSmearLambda_def (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradSmearLambda a b φ = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, symKron3 a b φ⟩ := by rw [gradSmearLambda]

/-- Gateaux variational derivative of `smearH00 φ`. -/
theorem hasVarDerivAt_smearH00 (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearH00 φ) (fun _ ↦ gradSmearH00 φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _
    (fun _ _ ↦ by simp [phasePairing_def, gradSmearH00_def]) z
/-- Gateaux variational derivative of `smearPi00 φ`. -/
theorem hasVarDerivAt_smearPi00 (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearPi00 φ) (fun _ ↦ gradSmearPi00 φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _
    (fun _ _ ↦ by simp [phasePairing_def, gradSmearPi00_def]) z
/-- Gateaux variational derivative of `smearH0 a φ`. -/
theorem hasVarDerivAt_smearH0 (a : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearH0 a φ) (fun _ ↦ gradSmearH0 a φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _
    (fun _ _ ↦ by simp [phasePairing_def, gradSmearH0_def, ip3_smul_left, sum_eta3_mul_right]) z
/-- Gateaux variational derivative of `smearPi0 a φ`. -/
theorem hasVarDerivAt_smearPi0 (a : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearPi0 a φ) (fun _ ↦ gradSmearPi0 a φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _
    (fun _ _ ↦ by simp [phasePairing_def, gradSmearPi0_def, ip3_smul_left, sum_eta3_mul_right]) z
/-- Gateaux variational derivative of `smearH a b φ`. -/
theorem hasVarDerivAt_smearH (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearH a b φ) (fun _ ↦ gradSmearH a b φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _
    (fun _ hδz ↦ by simp [phasePairing_def, gradSmearH_def, sum_ip3_symKron3_symm a b φ hδz.1]) z
/-- Gateaux variational derivative of `smearPi a b φ`. -/
theorem hasVarDerivAt_smearPi (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearPi a b φ) (fun _ ↦ gradSmearPi a b φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _ (fun _ hδz ↦ by
    simp [phasePairing_def, gradSmearPi_def, sum_ip3_symKron3_symm a b φ hδz.2.2.2.1]) z
/-- Gateaux variational derivative of `smearK a b φ`. -/
theorem hasVarDerivAt_smearK (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearK a b φ) (fun _ ↦ gradSmearK a b φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _ (fun _ hδz ↦ by
    simp [phasePairing_def, gradSmearK_def, sum_ip3_symKron3_symm a b φ hδz.2.1]) z
/-- Gateaux variational derivative of `smearP a b φ`. -/
theorem hasVarDerivAt_smearP (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearP a b φ) (fun _ ↦ gradSmearP a b φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _ (fun _ hδz ↦ by
    simp [phasePairing_def, gradSmearP_def, sum_ip3_symKron3_symm a b φ hδz.2.2.2.2.1]) z
/-- Gateaux variational derivative of `smearPsi a b φ`. -/
theorem hasVarDerivAt_smearPsi (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearPsi a b φ) (fun _ ↦ gradSmearPsi a b φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _ (fun _ hδz ↦ by
    simp [phasePairing_def, gradSmearPsi_def, sum_ip3_symKron3_symm a b φ hδz.2.2.1]) z
/-- Gateaux variational derivative of `smearLambda a b φ`. -/
theorem hasVarDerivAt_smearLambda (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (smearLambda a b φ) (fun _ ↦ gradSmearLambda a b φ) z :=
  hasVarDerivAt_ip3_comp φ (fun _ _ _ ↦ rfl) _ (fun _ hδz ↦ by
    simp [phasePairing_def, gradSmearLambda_def, sum_ip3_symKron3_symm a b φ hδz.2.2.2.2.2]) z

/-- Fundamental Poisson bracket `{h_{00}, π^{00}} = δ³(x - y)`. -/
theorem pb_h00_pi00 (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradSmearH00 φ) (gradSmearPi00 ψ) = ip3 φ ψ := by
  simp [poissonBracketGrad_def, gradSmearH00_def, gradSmearPi00_def]
/-- Fundamental Poisson bracket `{h_{0a}, π^{0b}} = (1/2) δ_a^b δ³(x - y)`. -/
theorem pb_h0_pi0 (a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradSmearH0 a φ) (gradSmearPi0 b ψ) = (1 / 2 : ℝ) * eta3 a b * ip3 φ ψ := by
  have hsum : poissonBracketGrad (gradSmearH0 a φ) (gradSmearPi0 b ψ) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, eta3 i b * (eta3 i a * ip3 φ ψ) := by
    simp [poissonBracketGrad_def, gradSmearH0_def, gradSmearPi0_def, ip3_smul_left, ip3_smul_right]
  rw [hsum, sum_eta3_mul_right b fun i ↦ eta3 i a * ip3 φ ψ, eta3_symm b a, mul_assoc]
/-- Fundamental Poisson bracket
`{h_{ab}, π^{cd}} = (1/2)(δ_a^c δ_b^d + δ_b^c δ_a^d) δ³(x - y)`. -/
theorem pb_h_pi (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradSmearH a b φ) (gradSmearPi c d ψ) =
      (1 / 2 : ℝ) * (eta3 a c * eta3 b d + eta3 a d * eta3 b c) * ip3 φ ψ := by
  simp [poissonBracketGrad_def, gradSmearH_def, gradSmearPi_def, sum_ip3_symKron3_symKron3]
/-- Vanishing Poisson bracket `{K_{ab}, π^{cd}} = 0` correcting the printed `{K, π}` erratum. -/
theorem pb_K_pi_eq_zero (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradSmearK a b φ) (gradSmearPi c d ψ) = 0 := by
  simp [poissonBracketGrad_def, gradSmearK_def, gradSmearPi_def]
/-- Fundamental Poisson bracket
`{K_{ab}, P^{cd}} = (1/2)(δ_a^c δ_b^d + δ_b^c δ_a^d) δ³(x - y)`. -/
theorem pb_K_P (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradSmearK a b φ) (gradSmearP c d ψ) =
      (1 / 2 : ℝ) * (eta3 a c * eta3 b d + eta3 a d * eta3 b c) * ip3 φ ψ := by
  simp [poissonBracketGrad_def, gradSmearK_def, gradSmearP_def, sum_ip3_symKron3_symKron3]
/-- Fundamental Poisson bracket
`{ψ_{ab}, Λ^{cd}} = (1/2)(δ_a^c δ_b^d + δ_b^c δ_a^d) δ³(x - y)`. -/
theorem pb_psi_Lambda (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradSmearPsi a b φ) (gradSmearLambda c d ψ) =
      (1 / 2 : ℝ) * (eta3 a c * eta3 b d + eta3 a d * eta3 b c) * ip3 φ ψ := by
  simp [poissonBracketGrad_def, gradSmearPsi_def, gradSmearLambda_def, sum_ip3_symKron3_symKron3]

end PhaseSpaceAndBrackets

end

end Papers.arxiv_2301_00787

end
