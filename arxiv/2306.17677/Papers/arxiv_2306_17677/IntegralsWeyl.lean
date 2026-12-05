module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dunkl symplectic algebra
   in generalized Calogero models", arXiv:2306.17677 (v1), https://arxiv.org/abs/2306.17677,
   DOI: https://doi.org/10.1088/1751-8121/adaf85. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17677.ConformalSubalgebra
public import Papers.arxiv_2306_17677.DeformedHarmonics
public import Papers.arxiv_2306_17677.WeylOrdering

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotated Conformal Algebra, Liouville Multiplets, Weyl Order, and Product Integrals

Formalizes Section 4 of `arXiv:2306.17677v1` (`L1235–1557`, Eqs. `\eqref{K'}`–`\eqref{Isym}`
and Sec 4.5): the rotated `sl(2, ℝ)` conformal basis `K'_1, K'_2, K'_3, K'_+, K'_-`, exact
`exp(θ ad_{K_1})` conjugation via closed-form `HasDerivAt` ODE and `HasSum` BCH Taylor series,
Liouville multiplet descendants `I_{n,l}` and Weyl-ordered expansions, product-multiplet higher
integrals `I^{n_1,n_2}_{n_1+n_2-2k}`, and the `I^{1,1}_0` Dunkl angular momentum singlet,
together with sharp repairs and standard-axiom disproofs of the seven localized discrepancies at
L1259, L1377, L1420, L1428, L1500, L1525–1527, and L1551–1553.

## Source correspondence

- `main.tex`, Section 4 (`L1235–1557`).
-/

noncomputable section
public section
namespace Papers.arxiv_2306_17677

section PrivateHelpers
variable (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
private lemma charZero_K : CharZero K := ⟨fun _ _ h ↦
  Nat.cast_injective ((RingHom.injective (algebraMap ℝ K)) (by simpa using h))⟩
private lemma natCast_ne_zero_K {n : ℕ} (hn : n ≠ 0) : (n : K) ≠ 0 :=
  have := charZero_K K; Nat.cast_ne_zero.mpr hn
private lemma two_ne_zero_K : (2 : K) ≠ 0 := natCast_ne_zero_K K (by decide)
private lemma half_mul_two_K : (1 / 2 : K) * 2 = 1 := one_div_mul_cancel (two_ne_zero_K K)
private lemma two_mul_half_K : (2 : K) * (1 / 2 : K) = 1 := mul_one_div_cancel (two_ne_zero_K K)
variable {K}
private lemma algebraMap_hasDerivAt {f : ℝ → ℝ} {f' θ : ℝ} (hf : HasDerivAt f f' θ) :
    HasDerivAt (fun t ↦ algebraMap ℝ K (f t)) (algebraMap ℝ K f') θ := by
  simpa [Function.comp_def, Algebra.smul_def] using
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : K)).hasFDerivAt.comp_hasDerivAt θ hf
private lemma hasSum_algebraMap {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) :
    HasSum (fun n ↦ algebraMap ℝ K (f n)) (algebraMap ℝ K a) := by
  simpa [Algebra.smul_def] using ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : K)).hasSum hf
private def shiftConfigPt (N : ℕ) (c : ℝ) : configOpens N :=
  ⟨fun m ↦ (m : ℝ) + c, mem_configSpace_iff.mpr fun _ _ h ↦
    Fin.ext (Nat.cast_injective (add_right_cancel h))⟩
private lemma shiftConfigPt_apply (N : ℕ) (c : ℝ) (m : Fin N) :
    (shiftConfigPt N c : Fin N → ℝ) m = (m : ℝ) + c := rfl
private lemma eval_at_shift {N : ℕ} {A B : ConfigOp N K} (h : A = B) (f : SmoothConfigFun N K)
    (c : ℝ) : A f (shiftConfigPt N c) = B f (shiftConfigPt N c) :=
  congrArg (· (shiftConfigPt N c)) (DFunLike.congr_fun h f)
variable {A : Type*} [Ring A]
private lemma ring_add_lie (x y z : A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_add (x y z : A) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_sub_lie (x y z : A) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_sub (x y z : A) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_neg_lie (x y : A) : ⁅-x, y⁆ = -⁅x, y⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_neg (x y : A) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_self (x : A) : ⁅x, x⁆ = 0 := by simp only [Ring.lie_def, sub_self]
private lemma ring_lie_skew (x y : A) : -⁅y, x⁆ = ⁅x, y⁆ := by simp only [Ring.lie_def]; abel
private lemma ring_lie_zero (x : A) : ⁅x, (0 : A)⁆ = 0 := by simp [Ring.lie_def]
private lemma ring_zero_lie (x : A) : ⁅(0 : A), x⁆ = 0 := by simp [Ring.lie_def]
private lemma ring_mul_lie (x y z : A) : ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_mul (x y z : A) : ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_sq (x y : A) :
    ⁅x ^ 2, y⁆ = x * ⁅x, y⁆ + ⁅x, y⁆ * x := by rw [pow_two, ring_mul_lie]
private lemma ring_lie_jacobi (x y z : A) : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_jacobi' (x y z : A) : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma sum_lie {ι : Type*} (s : Finset ι) (f : ι → A) (b : A) :
    ⁅∑ i ∈ s, f i, b⁆ = ∑ i ∈ s, ⁅f i, b⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
private lemma lie_sum {ι : Type*} (a : A) (s : Finset ι) (f : ι → A) :
    ⁅a, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, f i⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
private lemma cast_add_one_mul_choose {R : Type*} [Semiring R] (a b : ℕ) :
    ((a + 1 : ℕ) : R) * (a.choose b : R) = ((a + 1).choose (b + 1) : R) * ((b + 1 : ℕ) : R) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
variable {N : ℕ}
private lemma op_smul_lie (c : K) (x y : ConfigOp N K) : ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma op_lie_smul (c : K) (x y : ConfigOp N K) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
private lemma partialDerivOp_one (i : Fin N) :
    partialDerivOp (N := N) (K := K) i (1 : SmoothConfigFun N K) = 0 := by
  simpa using partialDerivOp_const (N := N) (1 : K) i
private lemma partialDerivOp_comm_coordMulOp (i j : Fin N) :
    ⁅partialDerivOp (N := N) (K := K) i, coordMulOp K j⁆ = if i = j then 1 else 0 := by
  ext f; rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    coordMulOp_apply, partialDerivOp_mul, partialDerivOp_coordFun]; split_ifs <;> simp
private lemma mulOp_rSqFun : mulOp (rSqFun (N := N) K) = ∑ i : Fin N, coordMulOp K i ^ 2 := by
  rw [rSqFun_def]; ext f x; simp [mulOp_apply, Finset.sum_mul, pow_two, mul_assoc]
private lemma sum_exchangeMat_antiComm_equivariant (g : K) (X : Fin N → ConfigOp N K)
    (hX : ∀ a b c, swapOp K a b * X c = X (Equiv.swap a b c) * swapOp K a b) (i : Fin N) :
    ∑ j, (exchangeMat K g i j * X j + X j * exchangeMat K g i j) = (2 : K) • X i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMat_self,
    show ∑ j ∈ Finset.univ.erase i, (exchangeMat K g i j * X j + X j * exchangeMat K g i j) =
        -(g • ∑ j ∈ Finset.univ.erase i, (X i + X j) * swapOp K i j) by
      rw [← neg_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [exchangeMat_of_ne g (Ne.symm (Finset.mem_erase.mp hj).1), smul_mul_assoc,
          mul_smul_comm, hX, Equiv.swap_apply_right, ← smul_add, add_mul],
    add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum, add_assoc (X i), add_left_comm (g • _), ← add_assoc (X i), ← smul_add,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ by
      rw [hX, Equiv.swap_apply_left, ← add_mul, add_comm (X k)],
    ← two_smul K, add_assoc, add_neg_cancel, add_zero]
end PrivateHelpers

section RotatedConformalBasis
variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
/-- First rotated Lorentz generator `K'_1 = K_1` (Eq. `\eqref{K'}`). -/
def rotK1 (g : K) : ConfigOp N K := conformalK1 K g
/-- Second rotated Lorentz generator `K'_2 = -K_3` (Eq. `\eqref{K'23}`). -/
def rotK2 (g : K) : ConfigOp N K := -conformalK3 K g
/-- Third rotated Lorentz generator `K'_3 = K_2` (Eq. `\eqref{K'23}`). -/
def rotK3 (g : K) : ConfigOp N K := conformalK2 K g
/-- Rotated raising generator `K'_+ = K'_1 + K'_2` (Eq. `\eqref{K'pm}`). -/
def rotKPlus (g : K) : ConfigOp N K := rotK1 K g + rotK2 K g
/-- Rotated lowering generator `K'_- = K'_1 - K'_2` (Eq. `\eqref{K'pm}`). -/
def rotKMinus (g : K) : ConfigOp N K := rotK1 K g - rotK2 K g
variable {K}
theorem rotK1_def (g : K) : rotK1 (N := N) K g = conformalK1 K g := by rfl
@[simp] theorem rotK1_apply (g : K) (f : SmoothConfigFun N K) :
    rotK1 (N := N) K g f = conformalK1 K g f := by rfl
theorem rotK2_def (g : K) : rotK2 (N := N) K g = -conformalK3 K g := by rfl
@[simp] theorem rotK2_apply (g : K) (f : SmoothConfigFun N K) :
    rotK2 (N := N) K g f = -((1 / 2 : K) • calogeroHam K g f) := by simp [rotK2_def]
theorem rotK3_def (g : K) : rotK3 (N := N) K g = conformalK2 K g := by rfl
@[simp] theorem rotK3_apply (g : K) (f : SmoothConfigFun N K) :
    rotK3 (N := N) K g f = conformalK2 K g f := by rfl
theorem rotKPlus_def (g : K) : rotKPlus (N := N) K g = rotK1 K g + rotK2 K g := by rfl
@[simp] theorem rotKPlus_apply (g : K) (f : SmoothConfigFun N K) :
    rotKPlus (N := N) K g f = conformalK1 K g f - (1 / 2 : K) • calogeroHam K g f := by
  simp [rotKPlus_def, sub_eq_add_neg]
theorem rotKMinus_def (g : K) : rotKMinus (N := N) K g = rotK1 K g - rotK2 K g := by rfl
@[simp] theorem rotKMinus_apply (g : K) (f : SmoothConfigFun N K) :
    rotKMinus (N := N) K g f = conformalK1 K g f + (1 / 2 : K) • calogeroHam K g f := by
  simp [rotKMinus_def]
/-- Explicit Dunkl form `K'_+ = \frac{1}{2} \sum_i \nabla_i^2` (Eq. `\eqref{K'pm}`). -/
theorem rotKPlus_eq_dunklSq (g : K) : rotKPlus (N := N) K g =
    (1 / 2 : K) • ∑ i : Fin N, dunklOp K g i ^ 2 := by
  rw [rotKPlus_def, rotK1_def, rotK2_def, ← sub_eq_add_neg, conformalK1_sub_conformalK3]
/-- Free-Hamiltonian relation `K'_+ = -H_0` (Eq. `\eqref{K'pm}`). -/
theorem rotKPlus_eq_neg_calogeroFreeHam (g : K) : rotKPlus (N := N) K g =
    -calogeroFreeHam K g := by rw [rotKPlus_eq_dunklSq, calogeroFreeHam_def, neg_smul, neg_neg]
/-- Explicit radial form `K'_- = \frac{1}{2} r^2` (Eq. `\eqref{K'pm}`). -/
theorem rotKMinus_eq_rSq (g : K) : rotKMinus (N := N) K g = (1 / 2 : K) • mulOp (rSqFun K) :=
  by rw [rotKMinus_def, rotK1_def, rotK2_def, sub_neg_eq_add, conformalK1_add_conformalK3]
/-- Radial form `K'_3 = -\frac{1}{2} r \partial_r - \frac{N}{4}` (Eq. `\eqref{K'23}`). -/
theorem rotK3_eq_radial (g : K) : rotK3 (N := N) K g =
    -(1 / 2 : K) • radialDerivOp K - ((N : K) / 4) • 1 := by rw [rotK3_def, conformalK2_eq_radial]
/-- Explicit radial differential form `-2 K'_3 = r \partial_r + \frac{N}{2}` (L1297). -/
theorem neg_two_smul_rotK3_eq_radial (g : K) :
    -(2 : K) • rotK3 (N := N) K g = radialDerivOp K + ((N : K) / 2) • 1 := by
  have := charZero_K K
  rw [rotK3_eq_radial, smul_sub, smul_smul, smul_smul,
    show -(2 : K) * -(1 / 2 : K) = 1 by ring, one_smul,
    show -(2 : K) * ((N : K) / 4) = -((N : K) / 2) by field_simp; ring,
    neg_smul, sub_neg_eq_add]
private lemma rotK3_one (g : K) : rotK3 (N := N) K g 1 = -((N : K) / 4) • 1 := by
  rw [rotK3_eq_radial]; simp [show radialDerivOp (N := N) K 1 = 0 from by
    simpa using radialDerivOp_const (N := N) (1 : K), neg_smul]
theorem rotK1_comm_rotK2 (g : K) : ⁅rotK1 (N := N) K g, rotK2 (N := N) K g⁆ = rotK3 K g := by
  rw [rotK1_def, rotK2_def, rotK3_def, ring_lie_neg, ring_lie_skew, conformalK3_comm_conformalK1]
theorem rotK2_comm_rotK3 (g : K) : ⁅rotK2 (N := N) K g, rotK3 (N := N) K g⁆ = -rotK1 K g := by
  rw [rotK2_def, rotK3_def, rotK1_def, ring_neg_lie, ← ring_lie_skew,
    conformalK2_comm_conformalK3, neg_neg]
theorem rotK3_comm_rotK1 (g : K) : ⁅rotK3 (N := N) K g, rotK1 (N := N) K g⁆ = rotK2 K g := by
  rw [rotK3_def, rotK1_def, rotK2_def, ← ring_lie_skew, conformalK1_comm_conformalK2]
theorem rotKMinus_comm_rotKPlus (g : K) :
    ⁅rotKMinus (N := N) K g, rotKPlus (N := N) K g⁆ = (2 : K) • rotK3 K g := by
  rw [rotKMinus_def, rotKPlus_def, ring_sub_lie, ring_lie_add, ring_lie_add, ring_lie_self,
    ring_lie_self, ← ring_lie_skew (rotK2 (N := N) K g), rotK1_comm_rotK2, two_smul]; abel
theorem rotK3_comm_rotKPlus (g : K) : ⁅rotK3 (N := N) K g, rotKPlus (N := N) K g⁆ =
    rotKPlus K g := by rw [rotKPlus_def, ring_lie_add, rotK3_comm_rotK1,
  ← ring_lie_skew (rotK3 (N := N) K g), rotK2_comm_rotK3, neg_neg, add_comm]
theorem rotK3_comm_rotKMinus (g : K) : ⁅rotK3 (N := N) K g, rotKMinus (N := N) K g⁆ =
    -rotKMinus K g := by rw [rotKMinus_def, ring_lie_sub, rotK3_comm_rotK1,
  ← ring_lie_skew (rotK3 (N := N) K g), rotK2_comm_rotK3, neg_neg]; abel
theorem rotK3_ne_zero (hN : 1 ≤ N) (g : K) : rotK3 (N := N) K g ≠ 0 := by
  intro h0; have hv := eval_at_shift h0 1 0; rw [rotK3_one] at hv; simp at hv
  exact hv.elim (natCast_ne_zero_K K (by omega)) (natCast_ne_zero_K K (by decide))
theorem conformalK2_ne_zero (hN : 1 ≤ N) (g : K) :
    conformalK2 (N := N) K g ≠ 0 := rotK3_ne_zero hN g
theorem conformalK3_ne_zero (hN : 1 ≤ N) (g : K) : conformalK3 (N := N) K g ≠ 0 := fun h0 ↦
  calogeroHam_ne_zero (N := N) (K := K) hN g <| by
    rw [← one_smul K (calogeroHam K g), ← two_mul_half_K K, ← smul_smul, ← conformalK3_def, h0,
      smul_zero]
section Sl2Triple
attribute [local instance 100] LieRing.ofAssociativeRing
/-- The rotated operators `(2 K'_3, K'_+, -K'_-)` form an `sl_2` triple for `1 ≤ N`. -/
theorem rotK_isSl2Triple (hN : 1 ≤ N) (g : K) :
    IsSl2Triple ((2 : K) • rotK3 (N := N) K g) (rotKPlus K g) (-rotKMinus K g) where
  h_ne_zero h0 := rotK3_ne_zero hN g ((smul_eq_zero.mp h0).resolve_left (two_ne_zero_K K))
  lie_e_f := by rw [ring_lie_neg, ring_lie_skew, rotKMinus_comm_rotKPlus]
  lie_h_e_nsmul := by rw [op_smul_lie, rotK3_comm_rotKPlus, ← Nat.cast_smul_eq_nsmul K]; norm_num
  lie_h_f_nsmul := by
    rw [op_smul_lie, ring_lie_neg, rotK3_comm_rotKMinus, neg_neg, smul_neg, neg_neg,
      ← Nat.cast_smul_eq_nsmul K]; norm_num
theorem rotKPlus_ne_zero (hN : 1 ≤ N) (g : K) :
    rotKPlus (N := N) K g ≠ 0 := (rotK_isSl2Triple hN g).e_ne_zero
theorem rotKMinus_ne_zero (hN : 1 ≤ N) (g : K) :
    rotKMinus (N := N) K g ≠ 0 := neg_ne_zero.mp (rotK_isSl2Triple hN g).f_ne_zero
theorem calogeroFreeHam_ne_zero (hN : 1 ≤ N) (g : K) : calogeroFreeHam (N := N) K g ≠ 0 :=
  fun h0 ↦ rotKPlus_ne_zero hN g (by rw [rotKPlus_eq_neg_calogeroFreeHam, h0, neg_zero])
end Sl2Triple
theorem preservesTestSupport_rotK1 (g : ℂ) : PreservesTestSupport (rotK1 (N := N) ℂ g) :=
  preservesTestSupport_conformalK1 g
theorem preservesTestSupport_rotK2 (g : ℂ) : PreservesTestSupport (rotK2 (N := N) ℂ g) :=
  rotK2_def g ▸ preservesTestSupport_neg (preservesTestSupport_conformalK3 g)
theorem preservesTestSupport_rotK3 (g : ℂ) : PreservesTestSupport (rotK3 (N := N) ℂ g) :=
  preservesTestSupport_conformalK2 g
theorem preservesTestSupport_rotKPlus (g : ℂ) : PreservesTestSupport (rotKPlus (N := N) ℂ g) :=
  rotKPlus_def g ▸ preservesTestSupport_add (preservesTestSupport_rotK1 g)
    (preservesTestSupport_rotK2 g)
theorem preservesTestSupport_rotKMinus (g : ℂ) : PreservesTestSupport (rotKMinus (N := N) ℂ g) :=
  rotKMinus_def g ▸ preservesTestSupport_sub (preservesTestSupport_rotK1 g)
    (preservesTestSupport_rotK2 g)
theorem isFormalAdjoint_rotK1 (g : ℝ) : IsFormalAdjoint (rotK1 (N := N) ℂ (g : ℂ))
    (rotK1 ℂ (g : ℂ)) := isFormalAdjoint_conformalK1 g
theorem isFormalAdjoint_rotK2 (g : ℝ) : IsFormalAdjoint (rotK2 (N := N) ℂ (g : ℂ))
    (rotK2 ℂ (g : ℂ)) := rotK2_def (g : ℂ) ▸ isFormalAdjoint_neg (isFormalAdjoint_conformalK3 g)
theorem isFormalAdjoint_rotK3 (g : ℝ) : IsFormalAdjoint (rotK3 (N := N) ℂ (g : ℂ))
    (-rotK3 ℂ (g : ℂ)) := isFormalAdjoint_conformalK2 g
/-- Both `K'_+` and `K'_-` are formally self-adjoint (L1286). -/
theorem isFormalAdjoint_rotKPlus (g : ℝ) : IsFormalAdjoint (rotKPlus (N := N) ℂ (g : ℂ))
    (rotKPlus ℂ (g : ℂ)) := rotKPlus_def (g : ℂ) ▸
  isFormalAdjoint_add (isFormalAdjoint_rotK1 g) (isFormalAdjoint_rotK2 g)
/-- Both `K'_+` and `K'_-` are formally self-adjoint (L1286). -/
theorem isFormalAdjoint_rotKMinus (g : ℝ) : IsFormalAdjoint (rotKMinus (N := N) ℂ (g : ℂ))
    (rotKMinus ℂ (g : ℂ)) := rotKMinus_def (g : ℂ) ▸
  isFormalAdjoint_sub (isFormalAdjoint_rotK1 g) (isFormalAdjoint_rotK2 g)
/-- Conformal Casimir in the rotated basis `K'_1^2 - K'_2^2 - K'_3^2`. -/
theorem conformalCasimir_eq_rot (g : K) : conformalCasimir (N := N) K g =
    rotK1 K g ^ 2 - rotK2 K g ^ 2 - rotK3 K g ^ 2 := by
  rw [conformalCasimir_def, rotK1_def, rotK2_def, rotK3_def, neg_sq]; abel
/-- Anticommutator form `K^2 = \frac{1}{2}(K'_+ K'_- + K'_- K'_+) - K'_3^2`. -/
theorem conformalCasimir_eq_rot_anticomm (g : K) : conformalCasimir (N := N) K g =
    (1 / 2 : K) • (rotKPlus K g * rotKMinus K g + rotKMinus K g * rotKPlus K g) -
      rotK3 K g ^ 2 := by
  rw [rotKPlus_def, rotKMinus_def, conformalCasimir_eq_rot, show (rotK1 (N := N) K g +
      rotK2 K g) * (rotK1 K g - rotK2 K g) + (rotK1 K g - rotK2 K g) * (rotK1 K g + rotK2 K g) =
    (2 : K) • (rotK1 K g ^ 2 - rotK2 K g ^ 2) by simp only [pow_two, two_smul]; noncomm_ring,
    smul_smul, half_mul_two_K, one_smul]
/-- Annihilation of the Vandermonde ground state `\nabla_i \phi = 0` (L1301). -/
theorem dunklOp_vandermondeFun (g : ℝ) (i : Fin N) :
    dunklOp K (algebraMap ℝ K g) i (vandermondeFun g K) = 0 := by
  have h1 := dunklOp_mul_vandermondeFun_apply (N := N) (K := K) g i 1
  rw [mul_one, shiftedDunklOp_apply, partialDerivOp_one] at h1
  simpa only [show ∀ j : Fin N, swapOp K i j (1 : SmoothConfigFun N K) = 1 from fun j ↦ by
    ext x; simp, sub_self, mul_zero, Finset.sum_const_zero, smul_zero, add_zero] using h1
theorem rotKPlus_comm_dunklOp (g : K) (i : Fin N) :
    ⁅rotKPlus (N := N) K g, dunklOp K g i⁆ = 0 := by
  rw [rotKPlus_eq_dunklSq, op_smul_lie, sum_lie, Finset.sum_eq_zero fun j _ ↦ by
    rw [ring_lie_sq, Ring.lie_def, dunklOp_mul_comm j i, sub_self, mul_zero, zero_mul, add_zero],
    smul_zero]
theorem rotKPlus_comm_coordMulOp (g : K) (i : Fin N) :
    ⁅rotKPlus (N := N) K g, coordMulOp K i⁆ = dunklOp K g i := by
  rw [rotKPlus_eq_dunklSq, op_smul_lie, sum_lie]
  simp_rw [ring_lie_sq, dunklOp_comm_coordMulOp, exchangeMat_symm, add_comm (dunklOp K g _ * _)]
  rw [sum_exchangeMat_antiComm_equivariant g (dunklOp K g)
    (fun a b c ↦ swapOp_mul_dunklOp a b g c) i, smul_smul, half_mul_two_K, one_smul]
theorem rotKMinus_comm_dunklOp (g : K) (i : Fin N) :
    ⁅rotKMinus (N := N) K g, dunklOp K g i⁆ = -coordMulOp K i := by
  rw [rotKMinus_eq_rSq, mulOp_rSqFun, op_smul_lie, sum_lie]
  simp_rw [ring_lie_sq, ← ring_lie_skew (coordMulOp K _), dunklOp_comm_coordMulOp,
    mul_neg, neg_mul, ← neg_add, add_comm (coordMulOp K _ * _), Finset.sum_neg_distrib,
    sum_exchangeMat_antiComm_equivariant g (coordMulOp K)
      (fun a b c ↦ by ext f x; simp [mul_apply_eq_comp]) i, smul_neg, smul_smul,
    half_mul_two_K, one_smul]
theorem rotKMinus_comm_coordMulOp (g : K) (i : Fin N) :
    ⁅rotKMinus (N := N) K g, coordMulOp K i⁆ = 0 := by
  rw [rotKMinus_eq_rSq, mulOp_rSqFun, op_smul_lie, sum_lie, Finset.sum_eq_zero fun j _ ↦ by
    rw [ring_lie_sq, Ring.lie_def, coordMulOp_comm K j i, sub_self, mul_zero, zero_mul,
      add_zero], smul_zero]
theorem rotK3_comm_coordMulOp (g : K) (i : Fin N) :
    ⁅rotK3 (N := N) K g, coordMulOp K i⁆ = -(1 / 2 : K) • coordMulOp K i :=
  smul_right_injective _ (two_ne_zero_K K) <| by
    have hj := ring_lie_jacobi (rotKMinus (N := N) K g) (rotKPlus K g) (coordMulOp K i)
    rw [rotKMinus_comm_rotKPlus, rotKPlus_comm_coordMulOp, rotKMinus_comm_coordMulOp,
      rotKMinus_comm_dunklOp, op_smul_lie, ring_lie_zero, sub_zero] at hj
    dsimp only; rw [hj, smul_smul, mul_neg, two_mul_half_K, neg_one_smul]
theorem rotK3_comm_dunklOp (g : K) (i : Fin N) :
    ⁅rotK3 (N := N) K g, dunklOp K g i⁆ = (1 / 2 : K) • dunklOp K g i :=
  smul_right_injective _ (two_ne_zero_K K) <| by
    have hj := ring_lie_jacobi (rotKMinus (N := N) K g) (rotKPlus K g) (dunklOp K g i)
    rw [rotKMinus_comm_rotKPlus, rotKPlus_comm_dunklOp, rotKMinus_comm_dunklOp, ring_lie_zero,
      ring_lie_neg, rotKPlus_comm_coordMulOp, zero_sub, neg_neg, op_smul_lie] at hj
    dsimp only; rw [hj, smul_smul, two_mul_half_K, one_smul]
private lemma two_smul_conformalK1 (g : K) : (2 : K) • conformalK1 (N := N) K g =
    rotKPlus K g + rotKMinus K g := by rw [rotKPlus_def, rotKMinus_def, rotK1_def, two_smul]; abel
theorem conformalK1_comm_coordMulOp (g : K) (i : Fin N) :
    ⁅conformalK1 (N := N) K g, coordMulOp K i⁆ = (1 / 2 : K) • dunklOp K g i :=
  smul_right_injective _ (two_ne_zero_K K) <| by
    dsimp only; rw [← op_smul_lie, two_smul_conformalK1, ring_add_lie, rotKPlus_comm_coordMulOp,
      rotKMinus_comm_coordMulOp, add_zero, smul_smul, two_mul_half_K, one_smul]
theorem conformalK1_comm_dunklOp (g : K) (i : Fin N) :
    ⁅conformalK1 (N := N) K g, dunklOp K g i⁆ = -(1 / 2 : K) • coordMulOp K i :=
  smul_right_injective _ (two_ne_zero_K K) <| by
    dsimp only; rw [← op_smul_lie, two_smul_conformalK1, ring_add_lie, rotKPlus_comm_dunklOp,
      rotKMinus_comm_dunklOp, zero_add, smul_smul, mul_neg, two_mul_half_K, neg_one_smul]
theorem conformalK1_comm_annihilOp (g : K) (i : Fin N) :
    ⁅conformalK1 (N := N) K g, annihilOp K g i⁆ = -(1 / 2 : K) • createOp K g i := by
  rw [annihilOp_def, createOp_def, op_lie_smul, ring_lie_add, conformalK1_comm_coordMulOp,
    conformalK1_comm_dunklOp]; simp only [smul_add, smul_sub, smul_smul, neg_mul, neg_smul,
    smul_neg, mul_comm (algebraMap ℝ K _) (1 / 2 : K)]; abel
theorem conformalK1_comm_createOp (g : K) (i : Fin N) :
    ⁅conformalK1 (N := N) K g, createOp K g i⁆ = (1 / 2 : K) • annihilOp K g i := by
  rw [createOp_def, annihilOp_def, op_lie_smul, ring_lie_sub, conformalK1_comm_coordMulOp,
    conformalK1_comm_dunklOp]; simp only [smul_sub, smul_add, smul_smul, smul_neg, neg_smul,
    mul_comm (algebraMap ℝ K _) (1 / 2 : K)]; abel

section ExpAdK1Conjugation
/-- Adjoint derivation `ad(A)(X) = [A, X]` on `ConfigOp N K`. -/
def adOp (A : ConfigOp N K) : ConfigOp N K →ₗ[K] ConfigOp N K where
  toFun X := ⁅A, X⁆; map_add' := ring_lie_add A
  map_smul' c X := by simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub,
    RingHom.id_apply]
theorem adOp_def (A : ConfigOp N K) :
    (adOp (N := N) (K := K) A : _ → _) = fun X ↦ ⁅A, X⁆ := by rfl
@[simp] theorem adOp_apply (A X : ConfigOp N K) : adOp (N := N) (K := K) A X = ⁅A, X⁆ := by rfl
private lemma adOp_comm (A B : ConfigOp N K) : ⁅adOp A, adOp B⁆ = adOp ⁅A, B⁆ := LinearMap.ext
  fun X ↦ by simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, adOp_apply] using
    (ring_lie_jacobi A B X).symm
private lemma adOp_add (A B : ConfigOp N K) : adOp (A + B) = adOp A + adOp B :=
  LinearMap.ext (ring_add_lie A B)
private lemma adOp_sub (A B : ConfigOp N K) : adOp (A - B) = adOp A - adOp B :=
  LinearMap.ext (ring_sub_lie A B)
private lemma adOp_neg (A : ConfigOp N K) : adOp (-A) = -adOp A := LinearMap.ext (ring_neg_lie A)
/-- Iterated adjoint action `(ad_{K_1})^n(X)` (Eq. `\eqref{K'}`). -/
def adK1Pow (g : K) (n : ℕ) (X : ConfigOp N K) : ConfigOp N K :=
  ((adOp (conformalK1 (N := N) K g))^[n]) X
theorem adK1Pow_def (g : K) (n : ℕ) (X : ConfigOp N K) :
    adK1Pow (N := N) (K := K) g n X = ((adOp (conformalK1 (N := N) K g))^[n]) X := by rfl
@[simp] theorem adK1Pow_apply (g : K) (n : ℕ) (X : ConfigOp N K) (f : SmoothConfigFun N K) :
    adK1Pow g n X f = (((adOp (conformalK1 (N := N) K g))^[n]) X) f := by rfl
@[simp] theorem adK1Pow_zero (g : K) (X : ConfigOp N K) : adK1Pow g 0 X = X := by rfl
theorem adK1Pow_succ (g : K) (n : ℕ) (X : ConfigOp N K) : adK1Pow g (n + 1) X =
    ⁅conformalK1 (N := N) K g, adK1Pow g n X⁆ := by
  rw [adK1Pow_def, Function.iterate_succ_apply', adOp_apply, ← adK1Pow_def]
/-- Closed-form `exp(θ ad_{K_1})(X)` for operators with `ad_{K_1}^3 X = -ad_{K_1} X`. -/
def expAdK1Three (g : K) (θ : ℝ) (X : ConfigOp N K) : ConfigOp N K :=
  X + algebraMap ℝ K (Real.sin θ) • ⁅conformalK1 (N := N) K g, X⁆ +
    algebraMap ℝ K (1 - Real.cos θ) • ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆
theorem expAdK1Three_def (g : K) (θ : ℝ) (X : ConfigOp N K) : expAdK1Three g θ X =
    X + algebraMap ℝ K (Real.sin θ) • ⁅conformalK1 (N := N) K g, X⁆ + algebraMap ℝ K
      (1 - Real.cos θ) • ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆ := by rfl
@[simp] theorem expAdK1Three_apply (g : K) (θ : ℝ) (X : ConfigOp N K) (f : SmoothConfigFun N K) :
    expAdK1Three g θ X f = X f + algebraMap ℝ K (Real.sin θ) • ⁅conformalK1 (N := N) K g, X⁆ f
      + algebraMap ℝ K (1 - Real.cos θ) •
        ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆ f := by rfl
@[simp] theorem expAdK1Three_zero (g : K) (X : ConfigOp N K) :
    expAdK1Three g 0 X = X := by simp [expAdK1Three_def]
private lemma expAdK1Three_smul (g : K) (θ : ℝ) (c : K) (X : ConfigOp N K) :
    expAdK1Three g θ (c • X) = c • expAdK1Three g θ X := by
  simp only [expAdK1Three_def, op_lie_smul, smul_add, smul_comm c]
/-- Closed-form `exp(θ ad_{K_1})(X)` for operators with `ad_{K_1}^2 X = -(1/4) X`. -/
def expAdK1Half (g : K) (θ : ℝ) (X : ConfigOp N K) : ConfigOp N K :=
  algebraMap ℝ K (Real.cos (θ / 2)) • X +
    algebraMap ℝ K (2 * Real.sin (θ / 2)) • ⁅conformalK1 (N := N) K g, X⁆
theorem expAdK1Half_def (g : K) (θ : ℝ) (X : ConfigOp N K) : expAdK1Half g θ X =
    algebraMap ℝ K (Real.cos (θ / 2)) • X +
      algebraMap ℝ K (2 * Real.sin (θ / 2)) • ⁅conformalK1 (N := N) K g, X⁆ := by rfl
@[simp] theorem expAdK1Half_apply (g : K) (θ : ℝ) (X : ConfigOp N K) (f : SmoothConfigFun N K) :
    expAdK1Half g θ X f = algebraMap ℝ K (Real.cos (θ / 2)) • X f +
      algebraMap ℝ K (2 * Real.sin (θ / 2)) • ⁅conformalK1 (N := N) K g, X⁆ f := by rfl
@[simp] theorem expAdK1Half_zero (g : K) (X : ConfigOp N K) :
    expAdK1Half g 0 X = X := by simp [expAdK1Half_def]
/-- Differential characterization `\frac{d}{d\theta} expAdK1Three(\theta, X) = [K_1, \cdot]`. -/
theorem expAdK1Three_hasDerivAt (g : K) (θ : ℝ) {X : ConfigOp N K}
    (had3 : ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g,
        ⁅conformalK1 (N := N) K g, X⁆⁆⁆ = -⁅conformalK1 (N := N) K g, X⁆)
    (f : SmoothConfigFun N K) (x : configSpace N) : HasDerivAt (fun t : ℝ ↦
      expAdK1Three g t X f x) (⁅conformalK1 (N := N) K g, expAdK1Three g θ X⁆ f x) θ := by
  change HasDerivAt (fun t : ℝ ↦ expAdK1Three g t X f (⟨x.1, x.2⟩ : configOpens N))
    (⁅conformalK1 (N := N) K g, expAdK1Three g θ X⁆ f (⟨x.1, x.2⟩ : configOpens N)) θ
  generalize (⟨x.1, x.2⟩ : configOpens N) = x'
  have hc := algebraMap_hasDerivAt (K := K) ((Real.hasDerivAt_cos θ).const_sub 1)
  rw [neg_neg] at hc; convert ((hasDerivAt_const θ (X f x')).add ((algebraMap_hasDerivAt (K := K)
    (Real.hasDerivAt_sin θ)).mul_const (⁅conformalK1 (N := N) K g, X⁆ f x'))).add (hc.mul_const
    (⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆ f x')) using 1
  · ext t; simp [Algebra.smul_def]
  · simp [expAdK1Three_def, ring_lie_add, ← IsScalarTower.algebraMap_smul K, op_lie_smul,
      had3]
    ring
/-- Differential characterization `\frac{d}{d\theta} expAdK1Half(\theta, X) = [K_1, \cdot]`. -/
theorem expAdK1Half_hasDerivAt (g : K) (θ : ℝ) {X : ConfigOp N K}
    (had2 : ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆ = -(1 / 4 : K) • X)
    (f : SmoothConfigFun N K) (x : configSpace N) : HasDerivAt (fun t : ℝ ↦
      expAdK1Half g t X f x) (⁅conformalK1 (N := N) K g, expAdK1Half g θ X⁆ f x) θ := by
  change HasDerivAt (fun t : ℝ ↦ expAdK1Half g t X f (⟨x.1, x.2⟩ : configOpens N))
    (⁅conformalK1 (N := N) K g, expAdK1Half g θ X⁆ f (⟨x.1, x.2⟩ : configOpens N)) θ
  generalize (⟨x.1, x.2⟩ : configOpens N) = x'
  convert ((algebraMap_hasDerivAt (K := K) ((Real.hasDerivAt_cos (θ / 2)).comp θ
    ((hasDerivAt_id θ).div_const 2))).mul_const (X f x')).add ((algebraMap_hasDerivAt (K := K)
    (((Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).const_mul
    2)).mul_const (⁅conformalK1 (N := N) K g, X⁆ f x')) using 1
  · ext t; simp [Algebra.smul_def]
  · have := charZero_K K
    simp [expAdK1Half_def, ring_lie_add, ← IsScalarTower.algebraMap_smul K, op_lie_smul, had2,
      map_ofNat]
    field_simp; ring
private lemma adK1Pow_three_spec (g : K) {X : ConfigOp N K}
    (had3 : ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g,
        ⁅conformalK1 (N := N) K g, X⁆⁆⁆ = -⁅conformalK1 (N := N) K g, X⁆) :
    ∀ k : ℕ, adK1Pow g (2 * k + 1) X = algebraMap ℝ K ((-1 : ℝ) ^ k) •
        ⁅conformalK1 (N := N) K g, X⁆ ∧ adK1Pow g (2 * k + 2) X =
      algebraMap ℝ K ((-1 : ℝ) ^ k) • ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆
  | 0 => by simp [adK1Pow_succ]
  | k + 1 =>
    have h1 : _ := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, adK1Pow_succ,
        (adK1Pow_three_spec g had3 k).2, op_lie_smul, had3, smul_neg, ← neg_smul, ← map_neg,
        pow_succ, mul_neg_one]
    ⟨h1, by rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, adK1Pow_succ, h1,
      op_lie_smul]⟩
private lemma adK1Pow_half_spec (g : K) {X : ConfigOp N K}
    (had2 : ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆ = -(1 / 4 : K) • X) :
    ∀ k : ℕ, adK1Pow g (2 * k) X = algebraMap ℝ K ((-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k)) • X ∧
      adK1Pow g (2 * k + 1) X = algebraMap ℝ K (2 * (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k + 1)) •
        ⁅conformalK1 (N := N) K g, X⁆
  | 0 => ⟨by simp, by simp [adK1Pow_succ]⟩
  | k + 1 =>
    have h0 : _ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, adK1Pow_succ,
        (adK1Pow_half_spec g had2 k).2, op_lie_smul, had2, smul_smul,
        show -(1 / 4 : K) = algebraMap ℝ K (-(1 / 4 : ℝ)) by simp [map_ofNat], ← map_mul]
      congr 2; rw [pow_succ (-1 : ℝ), pow_succ (1 / 2 : ℝ)]; ring
    ⟨h0, by rw [adK1Pow_succ, h0, op_lie_smul]; congr 2; rw [pow_succ (1 / 2 : ℝ)]; ring⟩
private lemma expAd_term_mul (θ : ℝ) (n : ℕ) (r : ℝ) (Y : ConfigOp N K)
    (f : SmoothConfigFun N K) (x : configOpens N) {X : ConfigOp N K}
    (h : X = algebraMap ℝ K r • Y) : (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) • X) f x =
      algebraMap ℝ K (r * (θ ^ n / (Nat.factorial n : ℝ))) * Y f x := by
  rw [h, smul_smul, ← map_mul, mul_comm _ r, LinearMap.smul_apply, smul_apply, smul_eq_mul]
/-- Exact BCH Taylor series characterization of `expAdK1Three`. -/
theorem expAdK1Three_hasSum (g : K) (θ : ℝ) {X : ConfigOp N K}
    (had3 : ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g,
        ⁅conformalK1 (N := N) K g, X⁆⁆⁆ = -⁅conformalK1 (N := N) K g, X⁆)
    (f : SmoothConfigFun N K) (x : configSpace N) : HasSum (fun n : ℕ ↦
      (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) • adK1Pow g n X) f x)
      (expAdK1Three g θ X f x) := by
  change HasSum (fun n : ℕ ↦
      (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) • adK1Pow g n X) f
        (⟨x.1, x.2⟩ : configOpens N))
    (expAdK1Three g θ X f (⟨x.1, x.2⟩ : configOpens N))
  generalize (⟨x.1, x.2⟩ : configOpens N) = x'
  let F : ℕ → K := fun n ↦ (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) • adK1Pow g n X) f x'
  let C1 := ⁅conformalK1 (N := N) K g, X⁆; let C2 := ⁅conformalK1 (N := N) K g, C1⁆
  have hcos : HasSum (fun k ↦ F (2 * (k + 1))) (algebraMap ℝ K (1 - Real.cos θ) * C2 f x') :=
    ((hasSum_algebraMap (K := K) (a := 1 - Real.cos θ) (by
      simpa [Finset.range_one, pow_succ, mul_neg, neg_mul, neg_div, mul_add] using
        ((hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (-1 : ℝ) ^ n * θ ^ (2 * n) /
          (Nat.factorial (2 * n) : ℝ))).mpr (Real.hasSum_cos θ)).neg)).mul_right _).congr_fun
      fun k ↦ by
        simp only [F, show 2 * (k + 1) = 2 * k + 2 by omega]
        rw [expAd_term_mul _ _ _ C2 f x' (adK1Pow_three_spec g had3 k).2]
        congr 2; ring
  have heven : HasSum (fun k ↦ F (2 * k)) (X f x' + algebraMap ℝ K (1 - Real.cos θ) * C2 f x') :=
    (hasSum_nat_add_iff' 1).mp <| by simpa [F, Finset.sum_range_one] using hcos
  have hodd : HasSum (fun k ↦ F (2 * k + 1)) (algebraMap ℝ K (Real.sin θ) * C1 f x') :=
    ((hasSum_algebraMap (K := K) (Real.hasSum_sin θ)).mul_right _).congr_fun fun k ↦ by
      simp only [F]
      rw [expAd_term_mul _ _ _ C1 f x' (adK1Pow_three_spec g had3 k).1]
      congr 2; ring
  convert HasSum.even_add_odd heven hodd using 1
  simp [expAdK1Three_apply, C1, C2]; simp only [Algebra.smul_def]; abel
/-- Exact BCH Taylor series characterization of `expAdK1Half`. -/
theorem expAdK1Half_hasSum (g : K) (θ : ℝ) {X : ConfigOp N K}
    (had2 : ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆ = -(1 / 4 : K) • X)
    (f : SmoothConfigFun N K) (x : configSpace N) : HasSum (fun n : ℕ ↦
      (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) • adK1Pow g n X) f x)
      (expAdK1Half g θ X f x) := by
  change HasSum (fun n : ℕ ↦
      (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) • adK1Pow g n X) f
        (⟨x.1, x.2⟩ : configOpens N))
    (expAdK1Half g θ X f (⟨x.1, x.2⟩ : configOpens N))
  generalize (⟨x.1, x.2⟩ : configOpens N) = x'
  let F : ℕ → K := fun n ↦ (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) • adK1Pow g n X) f x'
  convert HasSum.even_add_odd (f := F)
    (((hasSum_algebraMap (K := K) (Real.hasSum_cos (θ / 2))).mul_right (X f x')).congr_fun
      fun k ↦ by
        simp only [F]
        rw [expAd_term_mul _ _ _ X f x' (adK1Pow_half_spec g had2 k).1]
        congr 2; simp only [div_pow, one_pow]; ring)
    (((hasSum_algebraMap (K := K) ((Real.hasSum_sin (θ / 2)).mul_left 2)).mul_right
      (⁅conformalK1 (N := N) K g, X⁆ f x')).congr_fun fun k ↦ by
        simp only [F]
        rw [expAd_term_mul _ _ _ _ f x' (adK1Pow_half_spec g had2 k).2]
        congr 2; simp only [div_pow, one_pow]; ring) using 1
  simp [expAdK1Half_apply]; simp only [Algebra.smul_def]
theorem expAdK1Three_conformalK1 (g : K) (θ : ℝ) :
    expAdK1Three (N := N) g θ (conformalK1 K g) = conformalK1 K g := by
  simp [expAdK1Three_def, ring_lie_self, ring_lie_zero]
theorem expAdK1Three_conformalK2 (g : K) (θ : ℝ) : expAdK1Three (N := N) g θ (conformalK2 K g) =
    algebraMap ℝ K (Real.cos θ) • conformalK2 K g +
      algebraMap ℝ K (Real.sin θ) • conformalK3 K g := by
  rw [expAdK1Three_def, conformalK1_comm_conformalK2, ← ring_lie_skew (conformalK1 (N := N) K g),
    conformalK3_comm_conformalK1, map_sub, map_one, sub_smul, one_smul, smul_neg]; abel
theorem expAdK1Three_conformalK3 (g : K) (θ : ℝ) : expAdK1Three (N := N) g θ (conformalK3 K g) =
    algebraMap ℝ K (Real.cos θ) • conformalK3 K g -
      algebraMap ℝ K (Real.sin θ) • conformalK2 K g := by
  rw [expAdK1Three_def, ← ring_lie_skew (conformalK1 (N := N) K g), conformalK3_comm_conformalK1,
    ring_lie_neg, conformalK1_comm_conformalK2, smul_neg, map_sub, map_one, sub_smul, one_smul,
    smul_neg]; abel
theorem expAdK1Three_conformalKPlus (g : K) (θ : ℝ) :
    expAdK1Three (N := N) g θ (conformalKPlus K g) = conformalK1 K g +
      algebraMap ℝ K (Real.cos θ) • conformalK2 K g +
        algebraMap ℝ K (Real.sin θ) • conformalK3 K g := by
  rw [conformalKPlus_eq_add, expAdK1Three_def, ring_lie_add, ring_lie_self, zero_add,
    add_assoc (conformalK1 K g), add_assoc (conformalK1 K g),
    ← expAdK1Three_def (X := conformalK2 K g), expAdK1Three_conformalK2, ← add_assoc]
theorem expAdK1Three_conformalKMinus (g : K) (θ : ℝ) :
    expAdK1Three (N := N) g θ (conformalKMinus K g) = conformalK1 K g -
      algebraMap ℝ K (Real.cos θ) • conformalK2 K g -
        algebraMap ℝ K (Real.sin θ) • conformalK3 K g := by
  rw [conformalKMinus_eq_sub, expAdK1Three_def, ring_lie_sub, ring_lie_self, zero_sub,
    ring_lie_neg, smul_neg, smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_sub, sub_sub,
    ← add_assoc, ← expAdK1Three_def (X := conformalK2 K g), expAdK1Three_conformalK2,
    sub_add_eq_sub_sub]
theorem expAdK1Half_annihilOp (g : K) (θ : ℝ) (i : Fin N) :
    expAdK1Half (N := N) g θ (annihilOp K g i) =
      algebraMap ℝ K (Real.cos (θ / 2)) • annihilOp K g i -
        algebraMap ℝ K (Real.sin (θ / 2)) • createOp K g i := by
  rw [expAdK1Half_def, conformalK1_comm_annihilOp, map_mul, map_ofNat, smul_smul, mul_neg,
    mul_right_comm, two_mul_half_K, one_mul, neg_smul, sub_eq_add_neg]
theorem expAdK1Half_createOp (g : K) (θ : ℝ) (i : Fin N) :
    expAdK1Half (N := N) g θ (createOp K g i) =
      algebraMap ℝ K (Real.cos (θ / 2)) • createOp K g i +
        algebraMap ℝ K (Real.sin (θ / 2)) • annihilOp K g i := by
  rw [expAdK1Half_def, conformalK1_comm_createOp, map_mul, map_ofNat, smul_smul, mul_right_comm,
    two_mul_half_K, one_mul]
private lemma conformalK1_comm_conformalK3 (g : K) :
    ⁅conformalK1 (N := N) K g, conformalK3 (N := N) K g⁆ = -conformalK2 K g := by
  rw [← ring_lie_skew, conformalK3_comm_conformalK1]
theorem ad_conformalK1_cube_conformalK2 (g : K) :
    ⁅conformalK1 (N := N) K g,
        ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, conformalK2 (N := N) K g⁆⁆⁆ =
      -⁅conformalK1 (N := N) K g, conformalK2 (N := N) K g⁆ := by
  rw [conformalK1_comm_conformalK2, conformalK1_comm_conformalK3, ring_lie_neg,
    conformalK1_comm_conformalK2]
theorem ad_conformalK1_cube_conformalK3 (g : K) :
    ⁅conformalK1 (N := N) K g,
        ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, conformalK3 (N := N) K g⁆⁆⁆ =
      -⁅conformalK1 (N := N) K g, conformalK3 (N := N) K g⁆ := by
  rw [conformalK1_comm_conformalK3, ring_lie_neg, conformalK1_comm_conformalK2, ring_lie_neg,
    conformalK1_comm_conformalK3, neg_neg]
theorem ad_conformalK1_cube_conformalKPlus (g : K) :
    ⁅conformalK1 (N := N) K g,
        ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, conformalKPlus (N := N) K g⁆⁆⁆ =
      -⁅conformalK1 (N := N) K g, conformalKPlus (N := N) K g⁆ := by
  have h1 : ⁅conformalK1 (N := N) K g, conformalKPlus (N := N) K g⁆ = conformalK3 K g := by
    rw [conformalKPlus_eq_add, ring_lie_add, ring_lie_self, zero_add, conformalK1_comm_conformalK2]
  rw [h1, conformalK1_comm_conformalK3, ring_lie_neg, conformalK1_comm_conformalK2]
theorem ad_conformalK1_cube_conformalKMinus (g : K) :
    ⁅conformalK1 (N := N) K g,
        ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, conformalKMinus (N := N) K g⁆⁆⁆ =
      -⁅conformalK1 (N := N) K g, conformalKMinus (N := N) K g⁆ := by
  have h1 : ⁅conformalK1 (N := N) K g, conformalKMinus (N := N) K g⁆ = -conformalK3 K g := by
    rw [conformalKMinus_eq_sub, ring_lie_sub, ring_lie_self, zero_sub,
      conformalK1_comm_conformalK2]
  rw [h1, ring_lie_neg, conformalK1_comm_conformalK3, neg_neg, conformalK1_comm_conformalK2,
    neg_neg]
theorem ad_conformalK1_sq_annihilOp (g : K) (i : Fin N) :
    ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, annihilOp K g i⁆⁆ =
      -(1 / 4 : K) • annihilOp K g i := by
  rw [conformalK1_comm_annihilOp, op_lie_smul, conformalK1_comm_createOp, smul_smul]
  congr 1; have := charZero_K K; norm_num
theorem ad_conformalK1_sq_createOp (g : K) (i : Fin N) :
    ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, createOp K g i⁆⁆ =
      -(1 / 4 : K) • createOp K g i := by
  rw [conformalK1_comm_createOp, op_lie_smul, conformalK1_comm_annihilOp, smul_smul]
  congr 1; have := charZero_K K; norm_num
theorem expAdK1Three_hasSum_conformalK2 (g : K) (θ : ℝ) (f : SmoothConfigFun N K)
    (x : configSpace N) : HasSum (fun n : ℕ ↦ (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) •
      adK1Pow g n (conformalK2 K g)) f x) (expAdK1Three g θ (conformalK2 K g) f x) :=
  expAdK1Three_hasSum g θ (ad_conformalK1_cube_conformalK2 g) f x
theorem expAdK1Three_hasSum_conformalK3 (g : K) (θ : ℝ) (f : SmoothConfigFun N K)
    (x : configSpace N) : HasSum (fun n : ℕ ↦ (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) •
      adK1Pow g n (conformalK3 K g)) f x) (expAdK1Three g θ (conformalK3 K g) f x) :=
  expAdK1Three_hasSum g θ (ad_conformalK1_cube_conformalK3 g) f x
theorem expAdK1Half_hasSum_annihilOp (g : K) (θ : ℝ) (i : Fin N) (f : SmoothConfigFun N K)
    (x : configSpace N) : HasSum (fun n : ℕ ↦ (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) •
      adK1Pow g n (annihilOp K g i)) f x) (expAdK1Half g θ (annihilOp K g i) f x) :=
  expAdK1Half_hasSum g θ (ad_conformalK1_sq_annihilOp g i) f x
theorem expAdK1Half_hasSum_createOp (g : K) (θ : ℝ) (i : Fin N) (f : SmoothConfigFun N K)
    (x : configSpace N) : HasSum (fun n : ℕ ↦ (algebraMap ℝ K (θ ^ n / (Nat.factorial n : ℝ)) •
      adK1Pow g n (createOp K g i)) f x) (expAdK1Half g θ (createOp K g i) f x) :=
  expAdK1Half_hasSum g θ (ad_conformalK1_sq_createOp g i) f x
private lemma calogeroHam_eq_two_smul_K3 (g : K) : calogeroHam (N := N) K g =
    (2 : K) • conformalK3 K g := by rw [conformalK3_def, smul_smul, two_mul_half_K, one_smul]
/-- Under `\theta = -\pi/2`, `(K_1, K_2, K_3, K_+, K_-)` map to `(K'_1, K'_2, K'_3, K'_+, K'_-)`.
-/
theorem expAdK1Three_neg_pi_div_two (g : K) :
    expAdK1Three (N := N) g (-Real.pi / 2) (conformalK1 K g) = rotK1 K g ∧
    expAdK1Three (N := N) g (-Real.pi / 2) (conformalK2 K g) = rotK2 K g ∧
    expAdK1Three (N := N) g (-Real.pi / 2) (conformalK3 K g) = rotK3 K g ∧
    expAdK1Three (N := N) g (-Real.pi / 2) (conformalKPlus K g) = rotKPlus K g ∧
    expAdK1Three (N := N) g (-Real.pi / 2) (conformalKMinus K g) = rotKMinus K g := by
  simp [expAdK1Three_conformalK1, expAdK1Three_conformalK2, expAdK1Three_conformalK3,
    expAdK1Three_conformalKPlus, expAdK1Three_conformalKMinus, neg_div, rotKPlus_def,
    rotKMinus_def, rotK1_def, rotK2_def, rotK3_def, sub_eq_add_neg]
theorem expAdK1Three_neg_pi_div_two_calogeroHam (g : K) :
    expAdK1Three (N := N) g (-Real.pi / 2) (calogeroHam K g) = (2 : K) • rotK3 K g := by
  rw [calogeroHam_eq_two_smul_K3, expAdK1Three_smul, (expAdK1Three_neg_pi_div_two g).2.2.1]
private lemma pi_div_four_ladder (g : K) (i : Fin N) :
    let r := algebraMap ℝ K (Real.sqrt 2 / 2)
    r • annihilOp K g i + r • createOp K g i = coordMulOp K i ∧
    r • annihilOp K g i - r • createOp K g i = dunklOp K g i := by
  dsimp only; rw [annihilOp_def, createOp_def, smul_smul, smul_smul,
    show algebraMap ℝ K (Real.sqrt 2 / 2) * algebraMap ℝ K (Real.sqrt 2)⁻¹ = (1 / 2 : K) by
      rw [← map_mul, div_mul_eq_mul_div, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two),
        map_div₀, map_one, map_ofNat]]
  exact ⟨by rw [← smul_add, add_add_sub_cancel, ← two_smul K, smul_smul, half_mul_two_K,
      one_smul],
    by rw [← smul_sub, add_sub_sub_cancel, ← two_smul K, smul_smul, half_mul_two_K, one_smul]⟩
theorem expAdK1Half_neg_pi_div_two_annihilOp (g : K) (i : Fin N) :
    expAdK1Half (N := N) g (-Real.pi / 2) (annihilOp K g i) = coordMulOp K i := by
  rw [expAdK1Half_annihilOp, show (-Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg,
    Real.sin_neg, map_neg, neg_smul, sub_neg_eq_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact (pi_div_four_ladder g i).1
theorem expAdK1Half_neg_pi_div_two_createOp (g : K) (i : Fin N) :
    expAdK1Half (N := N) g (-Real.pi / 2) (createOp K g i) = -dunklOp K g i := by
  rw [expAdK1Half_createOp, show (-Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg,
    Real.sin_neg, map_neg, neg_smul, ← sub_eq_add_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
    ← neg_sub, (pi_div_four_ladder g i).2]
/-- Under literal L1259 `\theta = +\pi/2`, `(a_i, a_i^+, H)` map to `(\nabla_i, x_i, -2 K'_3)`
(L1290–1297). -/
theorem expAdK1Half_pi_div_two_ladder (g : K) (i : Fin N) :
    expAdK1Half (N := N) g (Real.pi / 2) (annihilOp K g i) = dunklOp K g i ∧
    expAdK1Half (N := N) g (Real.pi / 2) (createOp K g i) = coordMulOp K i := by
  rw [expAdK1Half_annihilOp, expAdK1Half_createOp, show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨(pi_div_four_ladder g i).2, by rw [add_comm]; exact (pi_div_four_ladder g i).1⟩
theorem expAdK1Three_pi_div_two_calogeroHam (g : K) :
    expAdK1Three (N := N) g (Real.pi / 2) (calogeroHam K g) = -(2 : K) • rotK3 K g := by
  rw [calogeroHam_eq_two_smul_K3, expAdK1Three_smul, expAdK1Three_conformalK3,
    Real.cos_pi_div_two, Real.sin_pi_div_two, map_zero, map_one, zero_smul, zero_sub, one_smul,
    smul_neg, neg_smul, rotK3_def]
/-- Explicit radial image of `H` under `\theta = \pi / 2`:
`exp((\pi/2) ad_{K_1})(H) = r \partial_r + \frac{N}{2}` (L1297). -/
theorem expAdK1Three_pi_div_two_calogeroHam_eq_radial (g : K) :
    expAdK1Three (N := N) g (Real.pi / 2) (calogeroHam K g) =
      radialDerivOp K + ((N : K) / 2) • 1 := by
  rw [expAdK1Three_pi_div_two_calogeroHam, neg_two_smul_rotK3_eq_radial]
/-- Standard-axiom disproof showing literal L1259 sign `e^{+(\pi/2) K_1} \cdot e^{-(\pi/2) K_1}`
produces `+K_3 \ne K'_2`, `-K_2 \ne K'_3`, `K'_- \ne K'_+`, and `K'_+ \ne K'_-` for `1 ≤ N`. -/
theorem erratum_L1259_rot_sign_disproof (hN : 1 ≤ N) (g : K) :
    expAdK1Three (N := N) g (Real.pi / 2) (conformalK2 K g) ≠ rotK2 K g ∧
    expAdK1Three (N := N) g (Real.pi / 2) (conformalK3 K g) ≠ rotK3 K g ∧
    expAdK1Three (N := N) g (Real.pi / 2) (conformalKPlus K g) ≠ rotKPlus K g ∧
    expAdK1Three (N := N) g (Real.pi / 2) (conformalKMinus K g) ≠ rotKMinus K g := by
  simp only [expAdK1Three_conformalK2, expAdK1Three_conformalK3, expAdK1Three_conformalKPlus,
    expAdK1Three_conformalKMinus, Real.cos_pi_div_two, Real.sin_pi_div_two, map_zero, map_one,
    zero_smul, one_smul, zero_add, add_zero, neg_zero, neg_neg, rotKPlus_def, rotKMinus_def,
    rotK1_def, rotK2_def, rotK3_def, sub_eq_add_neg]
  have hne : ∀ {X : ConfigOp N K}, X ≠ 0 → X ≠ -X := fun hX h ↦ hX ((smul_eq_zero.mp
    (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (two_ne_zero_K K))
  exact ⟨hne (conformalK3_ne_zero hN g), fun h ↦ hne (conformalK2_ne_zero hN g) h.symm,
    fun h ↦ hne (conformalK3_ne_zero hN g) (add_left_cancel h),
    fun h ↦ hne (conformalK3_ne_zero hN g) (add_left_cancel h).symm⟩
end ExpAdK1Conjugation
end RotatedConformalBasis

section LiouvilleMultipletsAndWeyl
variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
/-- Liouville integral of motion `I_n = \sum_{i=1}^N \nabla_i^n` (Eq. `\eqref{In}`). -/
def liouvilleInt (g : K) (n : ℕ) : ConfigOp N K := ∑ i : Fin N, dunklOp K g i ^ n
/-- Conformal multiplet descendant `I_{n,l} = (\hat K'_-)^l I_n` (Eq. `\eqref{Inl}`). -/
def liouvilleDesc (g : K) (n l : ℕ) : ConfigOp N K :=
  ((fun X : ConfigOp N K ↦ ⁅rotKMinus (N := N) K g, X⁆)^[l]) (liouvilleInt K g n)
/-- Adjoint conformal Casimir `\hat K^2 = \hat K_1^2 - \hat K_2^2 - \hat K_3^2`
on `ConfigOp N K` (Eq. `\eqref{K'sq}`). -/
def adConformalCasimir (g : K) : ConfigOp N K →ₗ[K] ConfigOp N K :=
  adOp (conformalK1 (N := N) K g) ^ 2 - adOp (conformalK2 (N := N) K g) ^ 2 -
    adOp (conformalK3 (N := N) K g) ^ 2
variable {K}
theorem liouvilleInt_def (g : K) (n : ℕ) :
    liouvilleInt (N := N) K g n = ∑ i : Fin N, dunklOp K g i ^ n := by rfl
@[simp] theorem liouvilleInt_apply (g : K) (n : ℕ) (f : SmoothConfigFun N K) :
    liouvilleInt (N := N) K g n f = ∑ i : Fin N, (dunklOp K g i ^ n) f := by
  simp [liouvilleInt_def]
theorem liouvilleDesc_def (g : K) (n l : ℕ) : liouvilleDesc (N := N) K g n l =
    ((fun X : ConfigOp N K ↦ ⁅rotKMinus (N := N) K g, X⁆)^[l]) (liouvilleInt K g n) := by rfl
@[simp] theorem liouvilleDesc_apply (g : K) (n l : ℕ) (f : SmoothConfigFun N K) :
    liouvilleDesc (N := N) K g n l f = (((fun X : ConfigOp N K ↦
      ⁅rotKMinus (N := N) K g, X⁆)^[l]) (liouvilleInt K g n)) f := by rfl
@[simp] theorem liouvilleDesc_zero (g : K) (n : ℕ) :
    liouvilleDesc (N := N) K g n 0 = liouvilleInt K g n := by simp [liouvilleDesc_def]
theorem liouvilleDesc_succ (g : K) (n l : ℕ) :
    liouvilleDesc (N := N) K g n (l + 1) = ⁅rotKMinus (N := N) K g, liouvilleDesc K g n l⁆ := by
  rw [liouvilleDesc_def, Function.iterate_succ_apply', ← liouvilleDesc_def]
theorem adConformalCasimir_def (g : K) : adConformalCasimir (N := N) K g =
    adOp (conformalK1 (N := N) K g) ^ 2 - adOp (conformalK2 (N := N) K g) ^ 2 -
      adOp (conformalK3 (N := N) K g) ^ 2 := by rfl
@[simp] theorem adConformalCasimir_apply (g : K) (X : ConfigOp N K) :
    adConformalCasimir (N := N) K g X =
      ⁅conformalK1 (N := N) K g, ⁅conformalK1 (N := N) K g, X⁆⁆ -
        ⁅conformalK2 (N := N) K g, ⁅conformalK2 (N := N) K g, X⁆⁆ -
        ⁅conformalK3 (N := N) K g, ⁅conformalK3 (N := N) K g, X⁆⁆ := by
  simp [adConformalCasimir_def, pow_two]
private lemma lie_pow_of_eq_zero {A : Type*} [Ring A] {H Y : A} (h : ⁅H, Y⁆ = 0) :
    ∀ n : ℕ, ⁅H, Y ^ n⁆ = 0
  | 0 => by simp [Ring.lie_def]
  | n + 1 => by rw [pow_succ', ring_lie_mul, lie_pow_of_eq_zero h n, h]; noncomm_ring
private lemma lie_pow_of_smul {K' A : Type*} [CommRing K'] [Ring A] [Algebra K' A]
    {H Y : A} {c : K'} (h : ⁅H, Y⁆ = c • Y) : ∀ n : ℕ, ⁅H, Y ^ n⁆ = ((n : K') * c) • Y ^ n
  | 0 => by simp [Ring.lie_def]
  | n + 1 => by
    rw [pow_succ', ring_lie_mul, lie_pow_of_smul h n, h, smul_mul_assoc, mul_smul_comm,
      ← pow_succ', ← add_smul, Nat.cast_add, Nat.cast_one]; congr 1; ring
theorem rotKPlus_comm_liouvilleInt (g : K) (n : ℕ) :
    ⁅rotKPlus (N := N) K g, liouvilleInt (N := N) K g n⁆ = 0 := by
  rw [liouvilleInt_def, lie_sum]
  exact Finset.sum_eq_zero fun i _ ↦ lie_pow_of_eq_zero (rotKPlus_comm_dunklOp g i) n
theorem calogeroFreeHam_comm_liouvilleInt (g : K) (n : ℕ) :
    ⁅calogeroFreeHam (N := N) K g, liouvilleInt (N := N) K g n⁆ = 0 := by
  rw [← neg_neg (calogeroFreeHam (N := N) K g), ← rotKPlus_eq_neg_calogeroFreeHam, ring_neg_lie,
    rotKPlus_comm_liouvilleInt, neg_zero]
theorem rotK3_comm_liouvilleInt (g : K) (n : ℕ) :
    ⁅rotK3 (N := N) K g, liouvilleInt (N := N) K g n⁆ = ((n : K) / 2) • liouvilleInt K g n := by
  rw [liouvilleInt_def, lie_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lie_pow_of_smul (rotK3_comm_dunklOp g i), mul_one_div]
theorem rotK3_comm_liouvilleDesc (g : K) (n l : ℕ) :
    ⁅rotK3 (N := N) K g, liouvilleDesc (N := N) K g n l⁆ =
      ((n : K) / 2 - (l : K)) • liouvilleDesc K g n l := by induction l with
  | zero => simpa using rotK3_comm_liouvilleInt g n
  | succ l ih =>
    rw [liouvilleDesc_succ, ring_lie_jacobi', rotK3_comm_rotKMinus, ring_neg_lie, ih, op_lie_smul,
      ← liouvilleDesc_succ, Nat.cast_add, Nat.cast_one]; simp only [sub_smul, add_smul, one_smul]
    abel
private lemma rotKPlus_comm_rotKMinus (g : K) :
    ⁅rotKPlus (N := N) K g, rotKMinus (N := N) K g⁆ = -(2 : K) • rotK3 K g := by
  rw [← ring_lie_skew (rotKPlus (N := N) K g) (rotKMinus K g), rotKMinus_comm_rotKPlus, neg_smul]
/-- Raising action `\hat K'_+ I_{n,l} = -l(n-l+1) I_{n,l-1}` for `l ≤ n` (Eq. `\eqref{HInl}`). -/
theorem rotKPlus_comm_liouvilleDesc (g : K) {n l : ℕ} (hln : l ≤ n) :
    ⁅rotKPlus (N := N) K g, liouvilleDesc (N := N) K g n l⁆ =
      -(((l * (n - l + 1) : ℕ) : K)) • liouvilleDesc K g n (l - 1) := by
  induction l with
  | zero => simp [rotKPlus_comm_liouvilleInt]
  | succ l ih =>
    rw [liouvilleDesc_succ, ring_lie_jacobi', rotKPlus_comm_rotKMinus, op_smul_lie,
      rotK3_comm_liouvilleDesc, smul_smul, ih (Nat.le_of_succ_le hln), op_lie_smul,
      ← liouvilleDesc_succ]
    rcases l with _ | l'
    · simp [mul_div_cancel₀ _ (two_ne_zero_K K), Nat.sub_add_cancel hln]
    · rw [Nat.add_sub_cancel, ← add_smul]; congr 1
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : l' + 1 ≤ n),
        Nat.cast_sub hln]; field_simp [two_ne_zero_K K]; ring
/-- Free-Hamiltonian action `[H_0, I_{n,l}] = l(n-l+1) I_{n,l-1}` for `l ≤ n`
(Eq. `\eqref{HInl}`). -/
theorem calogeroFreeHam_comm_liouvilleDesc (g : K) {n l : ℕ} (hln : l ≤ n) :
    ⁅calogeroFreeHam (N := N) K g, liouvilleDesc (N := N) K g n l⁆ =
      (((l * (n - l + 1) : ℕ) : K)) • liouvilleDesc K g n (l - 1) := by
  rw [← neg_neg (calogeroFreeHam (N := N) K g), ← rotKPlus_eq_neg_calogeroFreeHam, ring_neg_lie,
    rotKPlus_comm_liouvilleDesc g hln, neg_smul, neg_neg]
private lemma liouvilleDesc_eq_sum_iterate (g : K) (n : ℕ) : ∀ l, liouvilleDesc (N := N) K g n l =
    ∑ i : Fin N, ((adOp (rotKMinus (N := N) K g))^[l]) (dunklOp K g i ^ n)
  | 0 => by simp [liouvilleInt_def]
  | l + 1 => by
    rw [liouvilleDesc_succ, liouvilleDesc_eq_sum_iterate g n l, lie_sum]
    simp only [Function.iterate_succ_apply', adOp_apply]
theorem liouvilleDesc_eq_zero_of_lt (g : K) {n l : ℕ} (hnl : n < l) :
    liouvilleDesc (N := N) K g n l = 0 := by
  rw [liouvilleDesc_eq_sum_iterate]; exact Finset.sum_eq_zero fun i _ ↦
    iterate_deriv_pow_eq_zero_of_lt (adOp (rotKMinus K g)) (fun x y ↦ ring_lie_mul _ x y)
      (rotKMinus_comm_dunklOp g i) (rotKMinus_comm_coordMulOp g i) hnl
theorem rotKPlus_comm_liouvilleDesc_of_lt (g : K) {n l : ℕ} (hnl : n < l) :
    ⁅rotKPlus (N := N) K g, liouvilleDesc (N := N) K g n l⁆ = 0 := by
  rw [liouvilleDesc_eq_zero_of_lt g hnl, ring_lie_zero]
theorem liouvilleInt_zero (g : K) : liouvilleInt (N := N) K g 0 = (N : K) • (1 : ConfigOp N K) :=
  by simp [liouvilleInt_def, Nat.cast_smul_eq_nsmul]
theorem liouvilleInt_one (g : K) : liouvilleInt (N := N) K g 1 = ∑ i : Fin N, dunklOp K g i := by
  simp [liouvilleInt_def]
theorem liouvilleDesc_one_one (g : K) :
    liouvilleDesc (N := N) K g 1 1 = -∑ i : Fin N, coordMulOp K i := by
  rw [liouvilleDesc_succ, liouvilleDesc_zero, liouvilleInt_one, lie_sum]
  simp [rotKMinus_comm_dunklOp]
theorem liouvilleInt_two (g : K) : liouvilleInt (N := N) K g 2 = (2 : K) • rotKPlus K g := by
  rw [liouvilleInt_def, rotKPlus_eq_dunklSq, smul_smul, two_mul_half_K, one_smul]
theorem liouvilleDesc_two_one (g : K) : liouvilleDesc (N := N) K g 2 1 = (4 : K) • rotK3 K g := by
  rw [liouvilleDesc_succ, liouvilleDesc_zero, liouvilleInt_two, op_lie_smul,
    rotKMinus_comm_rotKPlus, smul_smul]; norm_num
theorem liouvilleDesc_two_one_radial (g : K) :
    liouvilleDesc (N := N) K g 2 1 = -(2 : K) • radialDerivOp K - (N : K) • 1 := by
  have := charZero_K K; rw [liouvilleDesc_two_one, rotK3_eq_radial, smul_sub, smul_smul,
    smul_smul]; congr 2 <;> [norm_num; field_simp]
theorem liouvilleDesc_two_two (g : K) :
    liouvilleDesc (N := N) K g 2 2 = (4 : K) • rotKMinus K g := by
  rw [liouvilleDesc_succ, liouvilleDesc_two_one, op_lie_smul, ← ring_lie_skew,
    rotK3_comm_rotKMinus, neg_neg]
theorem liouvilleDesc_two_two_rSq (g : K) :
    liouvilleDesc (N := N) K g 2 2 = (2 : K) • mulOp (rSqFun K) := by
  have := charZero_K K; rw [liouvilleDesc_two_two, rotKMinus_eq_rSq, smul_smul]; norm_num
theorem adConformalCasimir_eq_rot (g : K) : adConformalCasimir (N := N) K g =
    adOp (rotK1 K g) ^ 2 - adOp (rotK2 K g) ^ 2 - adOp (rotK3 K g) ^ 2 := by
  rw [adConformalCasimir_def, rotK1_def, rotK2_def, rotK3_def, adOp_neg, neg_sq]; abel
theorem adConformalCasimir_eq_anticomm (g : K) : adConformalCasimir (N := N) K g =
    (1 / 2 : K) • (adOp (rotKPlus K g) * adOp (rotKMinus K g) +
      adOp (rotKMinus K g) * adOp (rotKPlus K g)) - adOp (rotK3 K g) ^ 2 := by
  rw [rotKPlus_def, rotKMinus_def, adOp_add, adOp_sub,
    adConformalCasimir_eq_rot, show (adOp (rotK1 (N := N) K g) + adOp (rotK2 K g)) *
      (adOp (rotK1 K g) - adOp (rotK2 K g)) + (adOp (rotK1 K g) - adOp (rotK2 K g)) *
      (adOp (rotK1 K g) + adOp (rotK2 K g)) = (2 : K) • (adOp (rotK1 K g) ^ 2 -
      adOp (rotK2 K g) ^ 2) by simp only [pow_two, two_smul]; noncomm_ring, smul_smul,
    half_mul_two_K, one_smul]
theorem adConformalCasimir_comm_adOp_rotKMinus (g : K) :
    ⁅adConformalCasimir (N := N) K g, adOp (rotKMinus (N := N) K g)⁆ = 0 := by
  let a1 := adOp (rotK1 (N := N) K g); let a2 := adOp (rotK2 (N := N) K g)
  let a3 := adOp (rotK3 (N := N) K g)
  have h12 : ⁅a1, a2⁆ = a3 := by rw [adOp_comm, rotK1_comm_rotK2]
  have hc1 : ⁅adConformalCasimir (N := N) K g, a1⁆ = 0 := by
    rw [adConformalCasimir_eq_rot, ring_sub_lie, ring_sub_lie, ring_lie_sq, ring_lie_sq,
      ring_lie_sq, ring_lie_self, mul_zero, zero_mul, add_zero, zero_sub, ← ring_lie_skew a2,
      h12, adOp_comm, rotK3_comm_rotK1]; simp only [neg_mul, mul_neg]; abel
  have hc2 : ⁅adConformalCasimir (N := N) K g, a2⁆ = 0 := by
    rw [adConformalCasimir_eq_rot, ring_sub_lie, ring_sub_lie, ring_lie_sq, ring_lie_sq,
      ring_lie_sq, ring_lie_self, mul_zero, zero_mul, add_zero, sub_zero, h12,
      ← ring_lie_skew a3, adOp_comm, rotK2_comm_rotK3, adOp_neg, neg_neg]; abel
  rw [rotKMinus_def, adOp_sub, ring_lie_sub, hc1, hc2, sub_self]
/-- Exact Casimir eigenvalue `\hat K^2 I_{n,l} = -s'(s'+1) I_{n,l}` with `s' = n / 2`
(sharp repair of `\eqref{K'sq}`). -/
theorem adConformalCasimir_liouvilleDesc (g : K) (n l : ℕ) :
    adConformalCasimir (N := N) K g (liouvilleDesc K g n l) =
      -((n : K) / 2 * ((n : K) / 2 + 1)) • liouvilleDesc K g n l := by
  induction l with
  | zero =>
    simp only [liouvilleDesc_zero, adConformalCasimir_eq_anticomm, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, pow_two, adOp_apply]
    rw [rotKPlus_comm_liouvilleInt, ring_lie_zero, add_zero, ring_lie_jacobi',
      rotKPlus_comm_rotKMinus, op_smul_lie, rotK3_comm_liouvilleInt, rotKPlus_comm_liouvilleInt,
      ring_lie_zero, add_zero, op_lie_smul, rotK3_comm_liouvilleInt]
    simp_rw [smul_smul]; rw [← sub_smul]; congr 1; field_simp [two_ne_zero_K K]; ring
  | succ l ih =>
    rw [liouvilleDesc_succ, ← adOp_apply (rotKMinus K g), ← mul_apply_eq_comp
      (adConformalCasimir K g), sub_eq_zero.mp ((Ring.lie_def _ _).symm.trans
      (adConformalCasimir_comm_adOp_rotKMinus g)), mul_apply_eq_comp, adOp_apply, ih,
      op_lie_smul]; rfl
theorem adConformalCasimir_liouvilleDesc_div_four (g : K) (n l : ℕ) :
    adConformalCasimir (N := N) K g (liouvilleDesc K g n l) =
      -(((n * (n + 2) : ℕ) : K) / 4) • liouvilleDesc K g n l := by
  have := charZero_K K
  rw [adConformalCasimir_liouvilleDesc]; congr 2; push_cast; field_simp; ring
/-- Standard-axiom disproof showing the literal L1377 formula `-\frac{1}{4} n (n + 1)` fails at
`n = 2, l = 0` for all `1 ≤ N` (correct factor is `n (n + 2)`). -/
theorem erratum_L1377_casimir_disproof (hN : 1 ≤ N) (g : K) :
    adConformalCasimir (N := N) K g (liouvilleInt K g 2) ≠
      -((1 / 4 : K) * 2 * (2 + 1)) • liouvilleInt K g 2 := by
  intro heq; rw [← liouvilleDesc_zero (N := N) g 2, adConformalCasimir_liouvilleDesc,
    liouvilleDesc_zero, liouvilleInt_two, ← sub_eq_zero, ← sub_smul, smul_smul] at heq
  exact rotKPlus_ne_zero hN g ((smul_eq_zero.mp heq).resolve_left (by
    have := charZero_K K; norm_num))
/-- Weyl-ordered expression for `I_{n,l}` when `l ≤ n` (Eq. `\eqref{IW}`). -/
theorem liouvilleDesc_eq_weylProd (g : K) {n l : ℕ} (hln : l ≤ n) :
    liouvilleDesc (N := N) K g n l =
      (-1 : K) ^ l • ((Nat.factorial n / Nat.factorial (n - l) : ℕ) : K) •
        ∑ i : Fin N, weylProd (R := K) (coordMulOp K i) (dunklOp K g i) l (n - l) := by
  have := charZero_K K; rw [liouvilleDesc_eq_sum_iterate, ← Nat.descFactorial_eq_div hln,
    Finset.smul_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦
    iterate_deriv_pow_eq_weylProd (adOp (rotKMinus K g)) (fun x y ↦ ring_lie_mul _ x y)
      (rotKMinus_comm_dunklOp g i) (rotKMinus_comm_coordMulOp g i) hln
/-- First descendant `I_{n,1}` in explicit sum form (Eq. `\eqref{I1}`). -/
theorem liouvilleDesc_one_eq_sum (g : K) (n : ℕ) : liouvilleDesc (N := N) K g n 1 =
    -∑ i : Fin N, ∑ k ∈ Finset.range n,
      dunklOp K g i ^ k * coordMulOp K i * dunklOp K g i ^ (n - 1 - k) := by
  rw [liouvilleDesc_succ, liouvilleDesc_zero, liouvilleInt_def, lie_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa using deriv_pow_eq_sum (adOp (rotKMinus (N := N) K g)) (fun x y ↦ ring_lie_mul _ x y)
      (rotKMinus_comm_dunklOp g i) n
/-- Sharp top descendant `I_{n,n} = (-1)^n n! \sum_i x_i^n` (repairing L1420 `x_i` to `x_i^n`). -/
theorem liouvilleDesc_self (g : K) (n : ℕ) : liouvilleDesc (N := N) K g n n =
    (-1 : K) ^ n • (Nat.factorial n : K) • ∑ i : Fin N, coordMulOp K i ^ n := by
  have := charZero_K K; rw [liouvilleDesc_eq_sum_iterate, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ iterate_deriv_pow_self (adOp (rotKMinus (N := N) K g))
    (fun x y ↦ ring_lie_mul _ x y) (rotKMinus_comm_dunklOp g i) (rotKMinus_comm_coordMulOp g i) n
/-- Standard-axiom disproof showing the literal L1420 formula `I_{n,n} = (-1)^n n! \sum_i x_i`
fails at `n = 2` for all `1 ≤ N`. -/
theorem erratum_L1420_Inn_disproof (hN : 1 ≤ N) (g : K) : liouvilleDesc (N := N) K g 2 2 ≠
      ((-1 : K) ^ 2 * (Nat.factorial 2 : K)) • ∑ i : Fin N, coordMulOp K i := by
  intro heq; have hv := eval_at_shift heq 1 2; rw [liouvilleDesc_two_two_rSq] at hv
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, mulOp_apply, mul_one, coordMulOp_apply,
    smul_apply, sum_apply, rSqFun_apply, coordFun_apply,
    shiftConfigPt_apply, Nat.factorial_two, Nat.cast_ofNat, neg_sq, one_pow, one_mul,
    ← map_pow, ← map_sum] at hv
  exact (Finset.sum_lt_sum (fun m _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    ⟨⟨0, hN⟩, Finset.mem_univ _, by norm_num⟩).ne'
    (RingHom.injective (algebraMap ℝ K) (smul_right_injective K (two_ne_zero_K K) hv))
/-- Sharp generating polynomial
`\sum_{l=0}^n \frac{v^l}{l!} I_{n,l} = \sum_i (\nabla_i - v x_i)^n` (repairing L1428). -/
theorem liouvilleGenPoly_eq (g v : K) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), (v ^ l / (Nat.factorial l : K)) • liouvilleDesc K g n l =
      ∑ i : Fin N, (dunklOp K g i - v • coordMulOp K i) ^ n := by
  have := charZero_K K
  rw [Finset.sum_congr rfl fun l hl ↦ show (v ^ l / (Nat.factorial l : K)) •
      liouvilleDesc (N := N) K g n l = ∑ i : Fin N, (Nat.choose n l : K) • (-v) ^ l •
        weylProd (R := K) (dunklOp K g i) (coordMulOp K i) (n - l) l by
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [liouvilleDesc_eq_weylProd g hln, smul_smul, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [weylProd_comm, smul_smul, ← Nat.descFactorial_eq_div hln,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; congr 1
      field_simp [natCast_ne_zero_K K (Nat.factorial_ne_zero l)]; rw [neg_pow]; ring,
    Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [sub_eq_add_neg, ← neg_smul, add_smul_pow_eq_sum_weylProd]
private lemma sum_coordMulOp_ne_zero (hN : 1 ≤ N) :
    (∑ j : Fin N, coordMulOp (N := N) K j) ≠ 0 := by
  intro hX0; have hv := eval_at_shift hX0 1 1
  simp only [LinearMap.sum_apply, coordMulOp_apply, mul_one, sum_apply,
    coordFun_apply, shiftConfigPt_apply, LinearMap.zero_apply, zero_apply,
    ← map_sum] at hv
  exact (Finset.sum_pos (fun m _ ↦ by positivity) ⟨⟨0, hN⟩, Finset.mem_univ _⟩).ne'
    (RingHom.injective (algebraMap ℝ K) (hv.trans (map_zero _).symm))
/-- Standard-axiom disproof showing the literal L1428 generating formula
`\sum_{l=0}^n (-v)^l I_{n,l} = \sum_i (\nabla_i - v x_i)^n` fails at `n = 1, v = 1`
for all `1 ≤ N`. -/
theorem erratum_L1428_generating_disproof (hN : 1 ≤ N) (g : K) :
    ∑ l ∈ Finset.range 2, (-1 : K) ^ l • liouvilleDesc (N := N) K g 1 l ≠
      ∑ i : Fin N, (dunklOp K g i - (1 : K) • coordMulOp K i) ^ 1 := by
  intro heq; rw [Finset.sum_range_succ, Finset.sum_range_one] at heq
  simp only [pow_zero, pow_one, one_smul, neg_one_smul, liouvilleDesc_zero, liouvilleInt_one,
    liouvilleDesc_one_one, neg_neg, Finset.sum_sub_distrib] at heq
  rw [eq_sub_iff_add_eq, add_assoc, ← two_smul K] at heq
  exact sum_coordMulOp_ne_zero hN ((smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left
    (two_ne_zero_K K))
end LiouvilleMultipletsAndWeyl

section ProductMultipletsAndAngMom
variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
/-- Operator anticommutator `\{A, B\} = A B + B A` (Eq. `\eqref{Isym}`). -/
def antiCommOp (A B : ConfigOp N K) : ConfigOp N K := A * B + B * A
theorem antiCommOp_def (A B : ConfigOp N K) : antiCommOp A B = A * B + B * A := by rfl
@[simp] theorem antiCommOp_apply (A B : ConfigOp N K) (f : SmoothConfigFun N K) :
    antiCommOp A B f = A (B f) + B (A f) := by simp [antiCommOp_def, mul_apply_eq_comp]
theorem antiCommOp_symm (A B : ConfigOp N K) :
    antiCommOp B A = antiCommOp A B := by simp only [antiCommOp_def, add_comm]
theorem lie_antiCommOp (X A B : ConfigOp N K) : ⁅X, antiCommOp A B⁆ =
    antiCommOp ⁅X, A⁆ B + antiCommOp A ⁅X, B⁆ := by
  simp only [antiCommOp_def, ring_lie_add, ring_lie_mul]; abel
private lemma antiCommOp_lie (A B Y : ConfigOp N K) : ⁅antiCommOp A B, Y⁆ =
    antiCommOp ⁅A, Y⁆ B + antiCommOp A ⁅B, Y⁆ := by
  simp only [antiCommOp_def, ring_add_lie, ring_mul_lie]; abel
private lemma antiCommOp_lie_of_left {A B Y : ConfigOp N K} (hA : ⁅A, Y⁆ = 0) :
    ⁅antiCommOp A B, Y⁆ = antiCommOp A ⁅B, Y⁆ := by rw [antiCommOp_lie, hA, antiCommOp_def]; simp
private lemma antiCommOp_neg_left (A B : ConfigOp N K) :
    antiCommOp (-A) B = -antiCommOp A B := by simp only [antiCommOp_def, neg_mul, mul_neg]; abel
private lemma antiCommOp_smul_left (c : K) (A B : ConfigOp N K) : antiCommOp (c • A) B =
    c • antiCommOp A B := by simp only [antiCommOp_def, smul_mul_assoc, mul_smul_comm, smul_add]
private lemma antiCommOp_smul_right (c : K) (A B : ConfigOp N K) : antiCommOp A (c • B) =
    c • antiCommOp A B := by rw [antiCommOp_symm, antiCommOp_smul_left, antiCommOp_symm]
variable (K)
/-- Product-multiplet conserved integral `I^{n_1, n_2}_{n_1 + n_2 - 2k}` (Sec 4.4, L1491).
Uses `Nat.choose (n1 + l - k) l` so terms with `n1 < k` vanish cleanly under `ℕ`-subtraction. -/
def prodMultipletIntegral (g : K) (n1 n2 k : ℕ) : ConfigOp N K :=
  ∑ l ∈ Finset.range (k + 1), ((-1 : K) ^ l / 2 * (Nat.choose (n1 + l - k) l : K) *
    (Nat.choose (n2 - l) (k - l) : K)) •
      antiCommOp (liouvilleDesc K g n1 (k - l)) (liouvilleDesc K g n2 l)
variable {K}
theorem prodMultipletIntegral_def (g : K) (n1 n2 k : ℕ) :
    prodMultipletIntegral (N := N) K g n1 n2 k = ∑ l ∈ Finset.range (k + 1), ((-1 : K) ^ l / 2 *
      (Nat.choose (n1 + l - k) l : K) * (Nat.choose (n2 - l) (k - l) : K)) •
        antiCommOp (liouvilleDesc K g n1 (k - l)) (liouvilleDesc K g n2 l) := by rfl
theorem prodMultipletIntegral_apply (g : K) (n1 n2 k : ℕ) (f : SmoothConfigFun N K) :
    prodMultipletIntegral (N := N) K g n1 n2 k f = ∑ l ∈ Finset.range (k + 1), ((-1 : K) ^ l / 2 *
      (Nat.choose (n1 + l - k) l : K) * (Nat.choose (n2 - l) (k - l) : K)) •
        antiCommOp (liouvilleDesc K g n1 (k - l)) (liouvilleDesc K g n2 l) f := by
  simp [prodMultipletIntegral_def]
theorem prodMultipletIntegral_eq_of_le (g : K) {n1 n2 k : ℕ} (hk : k ≤ n1) :
    prodMultipletIntegral (N := N) K g n1 n2 k = ∑ l ∈ Finset.range (k + 1), ((-1 : K) ^ l / 2 *
      (Nat.choose (n1 - k + l) l : K) * (Nat.choose (n2 - l) (k - l) : K)) •
        antiCommOp (liouvilleDesc K g n1 (k - l)) (liouvilleDesc K g n2 l) :=
  Finset.sum_congr rfl fun l _ ↦ by rw [Nat.sub_add_comm hk]
/-- Vanishing of `prodMultipletIntegral` outside the Clebsch–Gordan range `min n1 n2 < k`. -/
theorem prodMultipletIntegral_eq_zero_of_lt (g : K) {n1 n2 k : ℕ} (hk : min n1 n2 < k) :
    prodMultipletIntegral (N := N) K g n1 n2 k = 0 := by
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hlk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rcases min_lt_iff.mp hk with hk1 | hk2 <;> [
    (if h1 : n1 < k - l then simp [liouvilleDesc_eq_zero_of_lt g h1, antiCommOp_def]
      else simp [Nat.choose_eq_zero_of_lt (by omega : n1 + l - k < l)]);
    (if h2 : n2 < l then simp [liouvilleDesc_eq_zero_of_lt g h2, antiCommOp_def]
      else simp [Nat.choose_eq_zero_of_lt (by omega : n2 - l < k - l)])]
/-- Highest-weight invariance `[K'_+, I^{n_1,n_2}_{n_1+n_2-2k}] = 0` (Sec 4.4, L1496). -/
theorem rotKPlus_comm_prodMultipletIntegral (g : K) (n1 n2 k : ℕ) :
    ⁅rotKPlus (N := N) K g, prodMultipletIntegral (N := N) K g n1 n2 k⁆ = 0 := by
  by_cases hk : min n1 n2 < k; · rw [prodMultipletIntegral_eq_zero_of_lt g hk, ring_lie_zero]
  rw [prodMultipletIntegral_eq_of_le g ((not_lt.mp hk).trans (min_le_left _ _)), lie_sum]
  simp_rw [op_lie_smul, lie_antiCommOp, smul_add]
  rcases k with _ | m; · simp [rotKPlus_comm_liouvilleInt, antiCommOp_def]
  let c (l : ℕ) : K := (-1 : K) ^ l / 2 * ((n1 - (m + 1) + l).choose l : K) *
    ((n2 - l).choose (m + 1 - l) : K)
  let A (l : ℕ) := c l • antiCommOp
    ⁅rotKPlus (N := N) K g, liouvilleDesc (N := N) K g n1 (m + 1 - l)⁆ (liouvilleDesc K g n2 l)
  let B (l : ℕ) := c l • antiCommOp (liouvilleDesc (N := N) K g n1 (m + 1 - l))
    ⁅rotKPlus (N := N) K g, liouvilleDesc (N := N) K g n2 l⁆
  change ∑ l ∈ Finset.range (m + 2), (A l + B l) = 0
  rw [Finset.sum_add_distrib, Finset.sum_range_succ A, Finset.sum_range_succ' B,
    show A (m + 1) = 0 by simp [A, rotKPlus_comm_liouvilleInt, antiCommOp_def],
    show B 0 = 0 by simp [B, rotKPlus_comm_liouvilleInt, antiCommOp_def], add_zero, add_zero,
    ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun l hl ↦ ?_
  obtain ⟨hk1, hk2⟩ := le_min_iff.mp (not_lt.mp hk)
  have hlm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl); dsimp only [A, B]
  rw [rotKPlus_comm_liouvilleDesc g (by omega), rotKPlus_comm_liouvilleDesc g (by omega),
    show m + 1 - l - 1 = m - l by omega, show m + 1 - (l + 1) = m - l by omega,
    Nat.add_sub_cancel, antiCommOp_smul_left, antiCommOp_smul_right, smul_smul, smul_smul,
    ← add_smul, show c l * -↑((m + 1 - l) * (n1 - (m + 1 - l) + 1)) +
      c (l + 1) * -↑((l + 1) * (n2 - (l + 1) + 1)) = 0 by
    dsimp only [c]; rw [Nat.cast_mul, Nat.cast_mul, pow_succ, mul_neg_one,
      show m + 1 - (l + 1) = m - l by omega, show n1 - (m + 1 - l) + 1 = n1 - (m + 1) + l + 1
        by omega, show n1 - (m + 1) + (l + 1) = n1 - (m + 1) + l + 1 by omega,
      show n2 - l = n2 - (l + 1) + 1 by omega, show m + 1 - l = m - l + 1 by omega]
    linear_combination -((-1 : K) ^ l / 2) * ↑(m - l + 1) * ↑((n2 - (l + 1) + 1).choose
      (m - l + 1)) * cast_add_one_mul_choose (R := K) (n1 - (m + 1) + l) l +
      ((-1 : K) ^ l / 2) * ↑(l + 1) * ↑((n1 - (m + 1) + l + 1).choose (l + 1)) *
      cast_add_one_mul_choose (R := K) (n2 - (l + 1)) (m - l), zero_smul]
theorem calogeroFreeHam_comm_prodMultipletIntegral (g : K) (n1 n2 k : ℕ) :
    ⁅calogeroFreeHam (N := N) K g, prodMultipletIntegral (N := N) K g n1 n2 k⁆ = 0 := by
  rw [← neg_neg (calogeroFreeHam (N := N) K g), ← rotKPlus_eq_neg_calogeroFreeHam, ring_neg_lie,
    rotKPlus_comm_prodMultipletIntegral, neg_zero]
/-- Cartan weight `[K'_3, I^{n_1,n_2}_{n_1+n_2-2k}] = (n_1/2 + n_2/2 - k) I^{n_1,n_2}_{...}`
(L1503). -/
theorem rotK3_comm_prodMultipletIntegral (g : K) (n1 n2 k : ℕ) :
    ⁅rotK3 (N := N) K g, prodMultipletIntegral (N := N) K g n1 n2 k⁆ =
      ((n1 : K) / 2 + (n2 : K) / 2 - (k : K)) • prodMultipletIntegral K g n1 n2 k := by
  rw [prodMultipletIntegral_def, lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ by
    rw [op_lie_smul, lie_antiCommOp, rotK3_comm_liouvilleDesc, rotK3_comm_liouvilleDesc,
      antiCommOp_smul_left, antiCommOp_smul_right, ← add_smul, smul_comm]; congr 2
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]; ring
private lemma sum_coordMulOp_comm_rotKPlus (g : K) : ⁅rotKPlus (N := N) K g,
    ∑ j : Fin N, coordMulOp K j⁆ = liouvilleInt K g 1 := by
  rw [lie_sum, liouvilleInt_one]; simp_rw [rotKPlus_comm_coordMulOp]
private lemma sum_coordMulOp_comm_rotK3 (g : K) : ⁅rotK3 (N := N) K g,
    ∑ j : Fin N, coordMulOp K j⁆ = -(1 / 2 : K) • ∑ j : Fin N, coordMulOp K j := by
  rw [lie_sum, Finset.smul_sum]; simp_rw [rotK3_comm_coordMulOp]
private lemma liouvilleInt_one_comm_sum_coordMulOp (g : K) : ⁅liouvilleInt (N := N) K g 1,
    ∑ j : Fin N, coordMulOp K j⁆ = (N : K) • (1 : ConfigOp N K) := by
  rw [liouvilleInt_one, sum_dunklOp, sum_lie]
  simp_rw [lie_sum, partialDerivOp_comm_coordMulOp]; simp [← Nat.cast_smul_eq_nsmul K]
theorem prodMultipletIntegral_two_two_two (g : K) :
    prodMultipletIntegral (N := N) K g 2 2 2 = (16 : K) • conformalCasimir K g := by
  have := charZero_K K
  rw [prodMultipletIntegral_eq_of_le g (le_refl 2), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Nat.choose_self, Nat.cast_one, pow_zero,
    pow_one, mul_one, liouvilleDesc_zero, liouvilleDesc_two_two, liouvilleDesc_two_one,
    liouvilleInt_two, antiCommOp_smul_left, antiCommOp_smul_right, smul_smul,
    antiCommOp_symm (rotKMinus (N := N) K g) (rotKPlus (N := N) K g)]
  rw [conformalCasimir_eq_rot_anticomm, pow_two (rotK3 (N := N) K g), smul_sub, smul_smul,
    antiCommOp_def, antiCommOp_def, ← two_smul K, smul_smul, add_comm
      (rotKMinus (N := N) K g * rotKPlus K g), add_right_comm _ _ (((-1 : K) ^ 2 / 2 *
      (4 * 2)) • _), ← add_smul, sub_eq_add_neg, ← neg_smul]; congr 1 <;> congr 1 <;> norm_num
/-- Nonvanishing of `conformalCasimir K g` for all `1 ≤ N` and all `g : K`. -/
theorem conformalCasimir_ne_zero (hN : 1 ≤ N) (g : K) : conformalCasimir (N := N) K g ≠ 0 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · intro h0
    have hd0 : dunklOp (N := 1) K g 0 1 = 0 := by rw [dunklOp_apply, partialDerivOp_one]; simp
    have hp1 : rotKPlus (N := 1) K g 1 = 0 := by
      simp only [rotKPlus_eq_dunklSq, LinearMap.smul_apply, pow_two, mul_apply_eq_comp,
        Fin.sum_univ_one, hd0, map_zero, smul_zero]
    have hv := eval_at_shift h0 1 0
    rw [conformalCasimir_eq_rot_anticomm, pow_two,
      sub_eq_iff_eq_add.mp (rotKPlus_comm_rotKMinus (N := 1) g)] at hv
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      mul_apply_eq_comp, hp1, map_zero, add_zero, rotK3_one, Nat.cast_one, map_smul,
      LinearMap.zero_apply] at hv
    have := charZero_K K; simp at hv; norm_num at hv
  · intro h0; let X : ConfigOp N K := ∑ j : Fin N, coordMulOp K j
    let i0 : Fin N := ⟨0, by omega⟩; have hX : ⁅rotKMinus (N := N) K g, X⁆ = 0 := by
      rw [lie_sum]; exact Finset.sum_eq_zero fun j _ ↦ rotKMinus_comm_coordMulOp g j
    have h1 : ⁅conformalCasimir (N := N) K g, X⁆ = (1 / 2 : K) • antiCommOp
        (liouvilleInt K g 1) (rotKMinus K g) + (1 / 2 : K) • antiCommOp (rotK3 K g) X := by
      rw [conformalCasimir_eq_rot_anticomm, ring_sub_lie, op_smul_lie, ← antiCommOp_def,
        antiCommOp_lie, sum_coordMulOp_comm_rotKPlus, hX, ring_lie_sq, sum_coordMulOp_comm_rotK3,
        ← antiCommOp_def, antiCommOp_smul_right, show antiCommOp (rotKPlus (N := N) K g) 0 = 0
          by simp [antiCommOp_def], add_zero, neg_smul, sub_neg_eq_add]
    have hI0 : ⁅liouvilleInt (N := N) K g 1, coordMulOp K i0⁆ = 1 := by
      simp [liouvilleInt_one, sum_dunklOp, sum_lie, partialDerivOp_comm_coordMulOp]
    have hXx0 : ⁅X, coordMulOp K i0⁆ = 0 := by
      rw [sum_lie]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Ring.lie_def, coordMulOp_comm, sub_self]
    have h2 : ⁅⁅conformalCasimir (N := N) K g, X⁆, coordMulOp K i0⁆ =
        (1 / 2 : K) • (mulOp (rSqFun K) - coordMulOp K i0 * X) := by
      rw [h1, ring_add_lie, op_smul_lie, op_smul_lie, antiCommOp_lie, antiCommOp_lie, hI0,
        rotKMinus_comm_coordMulOp, rotK3_comm_coordMulOp, hXx0, rotKMinus_eq_rSq,
        antiCommOp_smul_left, antiCommOp_smul_right, neg_smul]
      simp only [antiCommOp_def, mul_zero, zero_mul, one_mul, mul_one,
        sub_eq_zero.mp ((Ring.lie_def X _).symm.trans hXx0), ← two_smul K, smul_smul,
        half_mul_two_K, one_smul, smul_zero, add_zero, sub_eq_add_neg]; rw [← smul_add]
    rw [h0, ring_zero_lie, ring_zero_lie] at h2
    have hv := eval_at_shift ((smul_eq_zero.mp h2.symm).resolve_left
      (by simp [two_ne_zero_K K])) 1 0
    simp only [LinearMap.zero_apply, zero_apply, LinearMap.sub_apply, mulOp_apply,
      mul_one, mul_apply_eq_comp, coordMulOp_apply, sub_apply,
      mul_apply, coordFun_apply, shiftConfigPt_apply, i0, CharP.cast_eq_zero,
      add_zero, map_zero, zero_mul, sub_zero, rSqFun_apply, ← map_pow, ← map_sum] at hv
    exact (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨1, hN2⟩, Finset.mem_univ _, by norm_num⟩).ne'
      (RingHom.injective (algebraMap ℝ K) (hv.trans (map_zero _).symm))
/-- Standard-axiom disproof showing the L1500 index bound `0 ≤ k ≤ |n_1 - n_2|` is both too
narrow (`n_1 = n_2 = 2, k = 2` is nonzero and `H_0`-invariant) and too wide (`n_1 = 1, n_2 = 4,
k = 3` vanishes with negative weight). -/
theorem erratum_L1500_range_disproof (hN : 1 ≤ N) (g : K) : (Int.natAbs ((2 : ℤ) - 2) < 2 ∧
      ⁅rotKPlus (N := N) K g, prodMultipletIntegral (N := N) K g 2 2 2⁆ = 0 ∧
      prodMultipletIntegral (N := N) K g 2 2 2 ≠ 0) ∧
    (3 ≤ Int.natAbs ((1 : ℤ) - 4) ∧ ((1 : ℝ) / 2 + 4 / 2 - 3 < 0) ∧
      prodMultipletIntegral (N := N) K g 1 4 3 = 0) :=
  ⟨⟨by decide, rotKPlus_comm_prodMultipletIntegral g 2 2 2, fun h0 ↦ conformalCasimir_ne_zero hN g
      ((smul_eq_zero.mp (by rwa [prodMultipletIntegral_two_two_two] at h0)).resolve_left
        (natCast_ne_zero_K K (by decide)))⟩,
    ⟨by decide, by norm_num, prodMultipletIntegral_eq_zero_of_lt g (by decide)⟩⟩
theorem prodMultipletIntegral_one (g : K) {n1 n2 : ℕ} (hn1 : 1 ≤ n1) :
    prodMultipletIntegral (N := N) K g n1 n2 1 =
      ((n2 : K) / 2) • antiCommOp (liouvilleDesc K g n1 1) (liouvilleInt K g n2) -
        ((n1 : K) / 2) • antiCommOp (liouvilleInt K g n1) (liouvilleDesc K g n2 1) := by
  rw [prodMultipletIntegral_eq_of_le g hn1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero,
    pow_one, mul_one, Nat.sub_self, liouvilleDesc_zero, Nat.sub_add_cancel hn1, sub_eq_add_neg]
  congr 2 <;> [ring; (rw [← neg_smul]; congr 1; ring)]
/-- Sharp product-multiplet formula for `I^{n,2}_n` (`n ≥ 1`), repairing the missing factor of `2`
in all three expressions of L1525–1527. -/
theorem prodMultipletIntegral_two_right (g : K) {n : ℕ} (hn : 1 ≤ n) :
    prodMultipletIntegral (N := N) K g n 2 1 =
      (2 : K) • antiCommOp (liouvilleDesc K g n 1) (rotKPlus K g) -
        ((2 * n : ℕ) : K) • antiCommOp (liouvilleInt K g n) (rotK3 K g) ∧
    prodMultipletIntegral (N := N) K g n 2 1 =
      (4 : K) • ⁅conformalCasimir (N := N) K g, liouvilleInt (N := N) K g n⁆ := by
  have := charZero_K K; have h1 := prodMultipletIntegral_one (N := N) (n2 := 2) g hn
  rw [liouvilleInt_two, liouvilleDesc_two_one, antiCommOp_smul_right, antiCommOp_smul_right,
    smul_smul, smul_smul, Nat.cast_ofNat, div_self (two_ne_zero_K K), one_mul,
    show (n : K) / 2 * 4 = ((2 * n : ℕ) : K) by push_cast; field_simp; ring] at h1
  refine ⟨h1, h1.trans (Eq.symm ?_)⟩
  rw [conformalCasimir_eq_rot_anticomm, ring_sub_lie, op_smul_lie, ← antiCommOp_def,
    antiCommOp_lie_of_left (rotKPlus_comm_liouvilleInt g n), ring_lie_sq, rotK3_comm_liouvilleInt,
    ← liouvilleDesc_zero (N := N) (K := K) g n, ← liouvilleDesc_succ,
    antiCommOp_symm (rotKPlus K g), mul_smul_comm, smul_mul_assoc, ← smul_add, ← antiCommOp_def,
    antiCommOp_symm (rotK3 K g), Nat.zero_add, smul_sub, smul_smul, smul_smul]
  congr 2 <;> [norm_num; (push_cast; field_simp; ring)]
/-- Sharp angular-Hamiltonian commutator form `I^{n,2}_n = -[H_\Omega, I_n]` over `ℂ`
(L1527). -/
theorem prodMultipletIntegral_two_right_angular (g : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    prodMultipletIntegral (N := N) ℂ g n 2 1 =
      -⁅angularCalogeroHam (N := N) g, liouvilleInt (N := N) ℂ g n⁆ := by
  rw [(prodMultipletIntegral_two_right g hn).2, angularCalogeroHam_eq_conformalCasimir,
    ring_sub_lie, op_smul_lie, op_smul_lie, show ⁅(1 : ConfigOp N ℂ), liouvilleInt ℂ g n⁆ = 0
      from by simp [Ring.lie_def], smul_zero, sub_zero, neg_smul, neg_neg]
/-- Standard-axiom disproof showing all three literal equalities in L1525–1527 fail at
`n = 1` for all `2 ≤ N` and all `g : ℂ`. -/
theorem erratum_L1525_1527_disproof (hN : 2 ≤ N) (g : ℂ) :
    prodMultipletIntegral (N := N) ℂ g 1 2 1 ≠ antiCommOp (liouvilleDesc ℂ g 1 1) (rotKPlus ℂ g) -
        (2 : ℂ) • antiCommOp (liouvilleInt ℂ g 1) (rotK3 ℂ g) ∧
    prodMultipletIntegral (N := N) ℂ g 1 2 1 ≠
      (2 : ℂ) • ⁅conformalCasimir (N := N) ℂ g, liouvilleInt (N := N) ℂ g 1⁆ ∧
    prodMultipletIntegral (N := N) ℂ g 1 2 1 ≠
      -(1 / 2 : ℂ) • ⁅angularCalogeroHam (N := N) g, liouvilleInt (N := N) ℂ g 1⁆ := by
  let X : ConfigOp N ℂ := ∑ j : Fin N, coordMulOp ℂ j; let I1 := liouvilleInt (N := N) ℂ g 1
  obtain ⟨hs1, hs2⟩ := prodMultipletIntegral_two_right (N := N) (K := ℂ) g (le_refl 1)
  have hs3 := prodMultipletIntegral_two_right_angular (N := N) g (le_refl 1)
  simp only [mul_one, Nat.cast_ofNat] at hs1
  have hAC_ne : antiCommOp (liouvilleDesc (N := N) ℂ g 1 1) (rotKPlus ℂ g) ≠ 0 := fun h0 ↦ by
    have h2 : ⁅⁅antiCommOp (-X) (rotKPlus ℂ g), X⁆, X⁆ = 0 := by
      rw [← liouvilleDesc_one_one (N := N) (K := ℂ) g, h0, ring_zero_lie, ring_zero_lie]
    rw [antiCommOp_neg_left, ring_neg_lie, ring_neg_lie, antiCommOp_lie_of_left (ring_lie_self X),
      sum_coordMulOp_comm_rotKPlus, antiCommOp_lie_of_left (ring_lie_self X),
      liouvilleInt_one_comm_sum_coordMulOp, antiCommOp_smul_right, antiCommOp_def, one_mul,
      mul_one, ← two_smul ℂ, neg_eq_zero] at h2
    exact sum_coordMulOp_ne_zero (by omega) ((smul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left
      (natCast_ne_zero_K ℂ (by omega)))).resolve_left (two_ne_zero_K ℂ))
  have hI12_ne : prodMultipletIntegral (N := N) ℂ g 1 2 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (⁅·, X⁆) h0; have hI1_one : I1 1 = 0 := by
      dsimp only [I1]; rw [liouvilleInt_one, sum_dunklOp, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ partialDerivOp_one i
    have hIX : I1 * X = X * I1 + (N : ℂ) • 1 := by
      rw [← liouvilleInt_one_comm_sum_coordMulOp (N := N) (K := ℂ) g, Ring.lie_def]; noncomm_ring
    rw [ring_zero_lie, hs1, ring_sub_lie, op_smul_lie, op_smul_lie, liouvilleDesc_one_one,
      antiCommOp_neg_left, ring_neg_lie, antiCommOp_lie_of_left (ring_lie_self X),
      sum_coordMulOp_comm_rotKPlus, antiCommOp_lie, liouvilleInt_one_comm_sum_coordMulOp,
      sum_coordMulOp_comm_rotK3, antiCommOp_smul_left, antiCommOp_smul_right, antiCommOp_symm I1,
      antiCommOp_symm X I1, antiCommOp_def, antiCommOp_def, one_mul, mul_one, hIX] at hc
    have hv := eval_at_shift hc 1 0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.add_apply, one_apply_eq_self, LinearMap.zero_apply, mul_apply_eq_comp, hI1_one,
      rotK3_one, map_zero, smul_neg, neg_smul, smul_add, one_div, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, smul_inv_smul₀, sub_apply,
      neg_apply, smul_apply, one_apply,
      add_apply, zero_apply] at hv
    exact (by nlinarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN] :
      (0 : ℝ) < (N : ℝ) ^ 2 - (N : ℝ)).ne' (Complex.ofReal_injective (by
        simpa using (show ((N : ℂ) ^ 2 - (N : ℂ)) = 0 by linear_combination hv)))
  refine ⟨fun h ↦ hAC_ne ?_, fun h ↦ hI12_ne ?_, fun h ↦ hI12_ne ?_⟩
  · rw [hs1, two_smul] at h; simpa [sub_eq_add_neg, add_assoc] using sub_eq_zero.mpr h
  · rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul, ← h] at hs2; exact add_eq_left.mp hs2.symm
  · have h' := congrArg ((2 : ℂ) • ·) h; rw [smul_smul, show (2 : ℂ) * -(1 / 2 : ℂ) = -1 by
      norm_num, neg_one_smul, ← hs3, two_smul] at h'; exact add_eq_left.mp h'

section ComponentDoubletAndSinglet
variable (K)
/-- Component doublet highest-weight state `I_1^{(i)} = \nabla_i` (Sec 4.5, L1543). -/
def componentDoubletTop (g : K) (i : Fin N) : ConfigOp N K := dunklOp K g i
/-- Component doublet descendant `I_{1,1}^{(i)} = [K'_-, \nabla_i]` (Sec 4.5, L1543). -/
def componentDoubletBottom (g : K) (i : Fin N) : ConfigOp N K :=
  ⁅rotKMinus (N := N) K g, dunklOp K g i⁆
/-- Component singlet `I_0^{1,1}(i, j) = \frac{1}{2}\{I_{1,1}^{(i)}, I_1^{(j)}\} -
\frac{1}{2}\{I_1^{(i)}, I_{1,1}^{(j)}\}` (Sec 4.5, L1551). -/
def componentSinglet (g : K) (i j : Fin N) : ConfigOp N K :=
  (1 / 2 : K) • antiCommOp (componentDoubletBottom K g i) (componentDoubletTop K g j) -
    (1 / 2 : K) • antiCommOp (componentDoubletTop K g i) (componentDoubletBottom K g j)
variable {K}
theorem componentDoubletTop_def (g : K) (i : Fin N) :
    componentDoubletTop (N := N) K g i = dunklOp K g i := by rfl
theorem componentDoubletTop_apply (g : K) (i : Fin N) (f : SmoothConfigFun N K) :
    componentDoubletTop (N := N) K g i f = dunklOp K g i f := by rfl
theorem componentDoubletBottom_def (g : K) (i : Fin N) :
    componentDoubletBottom (N := N) K g i = ⁅rotKMinus (N := N) K g, dunklOp K g i⁆ := by rfl
@[simp] theorem componentDoubletBottom_apply (g : K) (i : Fin N) (f : SmoothConfigFun N K) :
    componentDoubletBottom (N := N) K g i f = ⁅rotKMinus (N := N) K g, dunklOp K g i⁆ f := by rfl
theorem componentSinglet_def (g : K) (i j : Fin N) : componentSinglet (N := N) K g i j =
    (1 / 2 : K) • antiCommOp (componentDoubletBottom K g i) (componentDoubletTop K g j) -
      (1 / 2 : K) • antiCommOp (componentDoubletTop K g i) (componentDoubletBottom K g j) := by
  rfl
theorem componentSinglet_apply (g : K) (i j : Fin N) (f : SmoothConfigFun N K) :
    componentSinglet (N := N) K g i j f = (1 / 2 : K) • antiCommOp
      (componentDoubletBottom K g i) (componentDoubletTop K g j) f -
      (1 / 2 : K) • antiCommOp (componentDoubletTop K g i) (componentDoubletBottom K g j) f := by
  simp [componentSinglet_def]
theorem componentDoubletBottom_eq (g : K) (i : Fin N) :
    componentDoubletBottom (N := N) K g i = -coordMulOp K i := rotKMinus_comm_dunklOp g i
theorem rotKPlus_comm_componentDoubletTop (g : K) (i : Fin N) :
    ⁅rotKPlus (N := N) K g, componentDoubletTop K g i⁆ = 0 := rotKPlus_comm_dunklOp g i
theorem rotKPlus_comm_componentDoubletBottom (g : K) (i : Fin N) :
    ⁅rotKPlus (N := N) K g, componentDoubletBottom K g i⁆ = -componentDoubletTop K g i := by
  rw [componentDoubletBottom_eq, ring_lie_neg, rotKPlus_comm_coordMulOp, componentDoubletTop_def]
theorem rotK3_comm_componentDoubletTop (g : K) (i : Fin N) : ⁅rotK3 (N := N) K g,
    componentDoubletTop K g i⁆ = (1 / 2 : K) • componentDoubletTop K g i := rotK3_comm_dunklOp g i
theorem rotK3_comm_componentDoubletBottom (g : K) (i : Fin N) : ⁅rotK3 (N := N) K g,
    componentDoubletBottom K g i⁆ = -(1 / 2 : K) • componentDoubletBottom K g i := by
  rw [componentDoubletBottom_eq, ring_lie_neg, rotK3_comm_coordMulOp, smul_neg]
theorem componentSinglet_eq_coord_dunkl (g : K) (i j : Fin N) : componentSinglet (N := N) K g i j
    = coordMulOp K j * dunklOp K g i - coordMulOp K i * dunklOp K g j := by
  rw [componentSinglet_def]; simp_rw [componentDoubletBottom_eq, componentDoubletTop_def]
  rw [← smul_sub, show antiCommOp (-coordMulOp K i) (dunklOp K g j) - antiCommOp
      (dunklOp K g i) (-coordMulOp K j) = (2 : K) • (coordMulOp K j * dunklOp K g i -
      coordMulOp K i * dunklOp K g j) + (⁅dunklOp K g i, coordMulOp K j⁆ -
      ⁅dunklOp K g j, coordMulOp K i⁆) from by
        simp only [antiCommOp_def, Ring.lie_def, two_smul]; noncomm_ring,
    dunklOp_comm_coordMulOp, dunklOp_comm_coordMulOp, exchangeMat_symm, sub_self, add_zero,
    smul_smul, half_mul_two_K, one_smul]
/-- Sharp singlet identity `I^{1,1}_0 = +\imath L_{ij}` (repairing the L1553 sign). -/
theorem componentSinglet_eq_dunklAngMom (g : ℂ) (i j : Fin N) :
    componentSinglet (N := N) ℂ g i j = Complex.I • dunklAngMom g i j := by
  rw [componentSinglet_eq_coord_dunkl, dunklAngMom_eq_coord_dunkl, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_sub]
/-- Conservation of the component singlet `[H_0, I^{1,1}_0(i, j)] = 0` (L1555–1556). -/
theorem calogeroFreeHam_comm_componentSinglet (g : K) (i j : Fin N) :
    ⁅calogeroFreeHam (N := N) K g, componentSinglet (N := N) K g i j⁆ = 0 := by
  rw [← neg_neg (calogeroFreeHam (N := N) K g), ← rotKPlus_eq_neg_calogeroFreeHam, ring_neg_lie,
    componentSinglet_def, ring_lie_sub, op_lie_smul, op_lie_smul, lie_antiCommOp, lie_antiCommOp]
  simp_rw [rotKPlus_comm_componentDoubletTop, rotKPlus_comm_componentDoubletBottom,
    antiCommOp_def, mul_zero, zero_mul, zero_add, add_zero, neg_mul, mul_neg]
  abel
/-- Conservation of Dunkl angular momentum under the free Calogero-Moser Hamiltonian:
`[H_0, L_{ij}] = 0` (Sec 4.5, L1555–1556). -/
theorem calogeroFreeHam_comm_dunklAngMom (g : ℂ) (i j : Fin N) :
    ⁅calogeroFreeHam (N := N) ℂ g, dunklAngMom g i j⁆ = 0 := by
  have h := calogeroFreeHam_comm_componentSinglet (N := N) (K := ℂ) g i j
  rw [componentSinglet_eq_dunklAngMom, op_lie_smul] at h
  exact (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
/-- Standard-axiom disproof showing the literal L1551–1553 sign `I^{1,1}_0 = -\imath L_{ij}`
fails at `i = 0, j = 1` for all `2 ≤ N` and all `g : ℂ`. -/
theorem erratum_L1551_singlet_sign_disproof (hN : 2 ≤ N) (g : ℂ) :
    let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, hN⟩
    componentSinglet (N := N) ℂ g i0 i1 ≠ -Complex.I • dunklAngMom g i0 i1 := by
  intro i0 i1 heq
  rw [componentSinglet_eq_dunklAngMom, neg_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at heq
  have h0 := (smul_eq_zero.mp heq).resolve_left (two_ne_zero_K ℂ)
  rw [← componentSinglet_eq_dunklAngMom, componentSinglet_eq_coord_dunkl] at h0
  have hc := congrArg (⁅·, ∑ j : Fin N, coordMulOp (N := N) ℂ j⁆) h0
  rw [ring_zero_lie, ring_sub_lie, ring_mul_lie, ring_mul_lie] at hc
  simp_rw [lie_sum, show ∀ a b : Fin N, ⁅coordMulOp (N := N) ℂ a, coordMulOp ℂ b⁆ = 0 from
    fun a b ↦ by rw [Ring.lie_def, coordMulOp_comm, sub_self], dunklOp_comm_coordMulOp,
    sum_exchangeMat_row, Finset.sum_const_zero, zero_mul, add_zero, mul_one] at hc
  have hv := eval_at_shift hc 1 0
  simp only [LinearMap.sub_apply, coordMulOp_apply, mul_one, LinearMap.zero_apply,
    sub_apply, zero_apply, coordFun_apply, shiftConfigPt_apply,
    Nat.cast_one, Nat.cast_zero, zero_add, map_zero, i0, i1] at hv
  norm_num at hv
end ComponentDoubletAndSinglet
end ProductMultipletsAndAngMom
end Papers.arxiv_2306_17677
