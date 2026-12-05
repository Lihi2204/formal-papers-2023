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

public import Papers.arxiv_2306_17677.SymplecticAlgebra
public import Mathlib.Algebra.Lie.Sl2

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conformal `sl(2, ℝ) ≅ so(1, 2)` Subalgebra and Casimir Identity

Formalizes Section 2.4 of `arXiv:2306.17677v1` (L712–809, Eqs. `\eqref{Kpm3}`–`\eqref{cas-ang}`
and L804–808): the conformal `sl(2, ℝ)` generators `K_\pm, K_3` and `so(1, 2)` basis
`K_1, K_2, K_3`, power-sum and radial expressions, `IsSl2Triple` certification for `1 ≤ N`,
sharp repair and standard-axiom disproof of the L735 identity `\sum_i S_{ii}^2 = N - 2S`,
formal `L^2` adjoints, commutativity with Dunkl angular momentum `L_{ij}`, the Casimir identity
`H_\Omega = -4 K^2 - (N/4 - 1) N`, and the mixed Weyl-conformal commutation relations.

## Main declarations

- `conformalKPlus`, `conformalKMinus`, `conformalK3`, `conformalK1`, `conformalK2`,
  `conformalK`, `conformalKRaised`, `conformalCasimir`, `leviCivita3`: conformal `sl(2, ℝ)` /
  `so(1, 2)` generators and Casimir element.
- `conformalK1_eq_radial`, `conformalK2_eq_radial`, `conformalK3_eq_sum_sympE`: radial and
  symplectic realizations.
- `conformalKMinus_comm_conformalKPlus`, `conformalK_comm_so12`, `calogeroHam_ne_zero`,
  `conformalK_isSl2Triple`: `sl(2, ℝ) ≅ so(1, 2)` Lie algebra and `IsSl2Triple` structure.
- `sum_exchangeMat_self_sq`, `sum_exchangeMat_self_sq_add_offdiag`,
  `erratum_L735_sum_exchangeMat_sq_disproof`: L735 sharp identity and disproof.
- `angularCalogeroHam_eq_conformalCasimir`, `conformalK_comm_dunklAngMom`: Casimir-angular
  Hamiltonian identity and angular-momentum invariance.

## Source correspondence

- `main.tex`, Section 2.4 (L712–809).

## Formalization notes

- `main.tex:734-736` (L735): literal `\sum_i S_{ii}^2 = N - 2S` is refuted in
  `erratum_L735_sum_exchangeMat_sq_disproof`; sharp repairs are proved in `sum_exchangeMat_self_sq`
  and `sum_exchangeMat_self_sq_add_offdiag`.
-/

noncomputable section

public section

namespace Papers.arxiv_2306_17677

section PrivateHelpers

section ScalarAndLie
private lemma natCast_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    {n : ℕ} (hn : n ≠ 0) : (n : K) ≠ 0 :=
  fun h ↦ hn (Nat.cast_injective ((RingHom.injective (algebraMap ℝ K)) (by simpa using h)))
private lemma two_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (2 : K) ≠ 0 := by simpa using natCast_ne_zero_K K (by decide : 2 ≠ 0)
private lemma four_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (4 : K) ≠ 0 := by simpa using natCast_ne_zero_K K (by decide : 4 ≠ 0)
private lemma half_mul_half_K (K : Type*) [NormedField K] :
    (1 / 2 : K) * (1 / 2 : K) = 1 / 4 := by
  rw [one_div_mul_one_div, show (2 : K) * 2 = 4 by norm_num]
private lemma half_mul_two_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (1 / 2 : K) * 2 = 1 := one_div_mul_cancel (two_ne_zero_K K)
private lemma two_mul_half_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (2 : K) * (1 / 2 : K) = 1 := mul_one_div_cancel (two_ne_zero_K K)

section OpLie
variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma op_smul_lie (c : K) (x y : ConfigOp N K) : ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  simp [Ring.lie_def, smul_sub]
private lemma op_lie_smul (c : K) (x y : ConfigOp N K) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  simp [Ring.lie_def, smul_sub]
private lemma op_neg_mul (x y : ConfigOp N K) : (-x) * y = -(x * y) := by ext f; simp
private lemma op_mul_neg (x y : ConfigOp N K) : x * (-y) = -(x * y) := by ext f; simp
private lemma two_smul_K (x : ConfigOp N K) : (2 : K) • x = x + x := by
  rw [← one_add_one_eq_two, add_smul, one_smul]
end OpLie

variable {A : Type*} [Ring A]
private lemma ring_add_lie (x y z : A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_add (x y z : A) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_sub_lie (x y z : A) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_sub (x y z : A) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_neg (x y : A) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_self (x : A) : ⁅x, x⁆ = 0 := by simp [Ring.lie_def]
private lemma ring_lie_skew (x y : A) : -⁅y, x⁆ = ⁅x, y⁆ := by simp only [Ring.lie_def]; abel
private lemma ring_lie_one (x : A) : ⁅(1 : A), x⁆ = 0 := by simp [Ring.lie_def]
private lemma ring_mul_lie (x y z : A) : ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_mul (x y z : A) : ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_sq (x y : A) : ⁅x ^ 2, y⁆ = x * ⁅x, y⁆ + ⁅x, y⁆ * x := by
  rw [pow_two, ring_mul_lie]
private lemma sum_lie {ι : Type*} (s : Finset ι) (f : ι → A) (b : A) :
    ⁅∑ i ∈ s, f i, b⁆ = ∑ i ∈ s, ⁅f i, b⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
private lemma lie_sum {ι : Type*} (a : A) (s : Finset ι) (f : ι → A) :
    ⁅a, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, f i⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
end ScalarAndLie

section OpHelpers
variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma coordMulOp_eq_mulOp (i : Fin N) :
    coordMulOp K i = mulOp (coordFun K i) := by ext f x; simp
private lemma invDiffMulOp_eq_mulOp (i j : Fin N) :
    invDiffMulOp K i j = mulOp (invDiffFun K i j) := by ext f x; simp
private lemma mulOp_sub (φ ψ : SmoothConfigFun N K) :
    mulOp (φ - ψ) = mulOp φ - mulOp ψ := by ext f x; simp [sub_mul]
private lemma mulOp_sum {ι : Type*} (s : Finset ι) (f : ι → SmoothConfigFun N K) :
    mulOp (∑ i ∈ s, f i) = ∑ i ∈ s, mulOp (f i) := by ext g x; simp [mulOp_apply, Finset.sum_mul]
private lemma mulOp_rSqFun :
    mulOp (rSqFun (N := N) K) = ∑ i : Fin N, coordMulOp K i ^ 2 := by
  rw [rSqFun_def, mulOp_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_two, coordMulOp_eq_mulOp, mulOp_mul]
private lemma algebraMap_inv_sqrt_two_sq :
    algebraMap ℝ K (Real.sqrt 2)⁻¹ * algebraMap ℝ K (Real.sqrt 2)⁻¹ = (1 / 2 : K) := by
  rw [← map_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div, map_inv₀, map_ofNat]
private lemma sum_erase_eq_ite {M : Type*} [AddCommMonoid M] (s : Finset (Fin N))
    (i : Fin N) (hi : i ∈ s) (f : Fin N → M) :
    ∑ j ∈ s.erase i, f j = ∑ j ∈ s, if j = i then 0 else f j := by
  rw [← Finset.add_sum_erase s (fun j ↦ if j = i then 0 else f j) hi]
  simpa using Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
private lemma sum_erase_eq_sum_pairs {M : Type*} [AddCommMonoid M] (F : Fin N → Fin N → M) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2), F p.1 p.2 +
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
          F p.2 p.1 := by
  have hr (i : Fin N) : ∑ j ∈ Finset.univ.erase i, F i j =
      (∑ j : Fin N, if i < j then F i j else 0) + ∑ j : Fin N, if j < i then F i j else 0 := by
    rw [← Finset.sum_add_distrib, sum_erase_eq_ite Finset.univ i (Finset.mem_univ i)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rcases lt_trichotomy i j with h | rfl | h <;>
        [simp [h, h.ne', h.asymm]; simp; simp [h, h.ne, h.asymm]]
  simp_rw [hr, Finset.sum_add_distrib, Finset.sum_filter, ← Finset.univ_product_univ,
    Finset.sum_product]; congr 1; exact Finset.sum_comm
private lemma sum_coordMulOp_mul_dunklOp (g : K) :
    ∑ i : Fin N, coordMulOp K i * dunklOp K g i = radialDerivOp K + exchangeSum K g := by
  have heq : ∑ i : Fin N, coordMulOp K i *
      (∑ j ∈ Finset.univ.erase i, invDiffMulOp K i j * swapOp K i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        swapOp K p.1 p.2 := by
    simp_rw [Finset.mul_sum]
    rw [sum_erase_eq_sum_pairs (fun i j ↦ coordMulOp K i * (invDiffMulOp K i j * swapOp K i j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [swapOp_comm K p.2 p.1, invDiffMulOp_swap K p.1 p.2, op_neg_mul, op_mul_neg,
      ← sub_eq_add_neg, ← mul_assoc, ← mul_assoc, ← sub_mul, coordMulOp_eq_mulOp,
      coordMulOp_eq_mulOp, invDiffMulOp_eq_mulOp, ← mulOp_mul, ← mulOp_mul, ← mulOp_sub,
      ← sub_mul, coord_sub_mul_invDiffFun K hlt.ne, mulOp_one, one_mul]
  simp_rw [dunklOp_def, mul_sub, mul_smul_comm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [← radialDerivOp_def, heq, exchangeSum_eq, sub_eq_add_neg, ← neg_smul]
private lemma dunklOp_comm_rSqFun (g : K) (i : Fin N) :
    ⁅dunklOp K g i, mulOp (rSqFun (N := N) K)⁆ = (2 : K) • coordMulOp K i := by
  ext f
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, mulOp_apply,
    mulOp_apply, dunklOp_apply, dunklOp_apply, partialDerivOp_mul, partialDerivOp_rSqFun,
    LinearMap.smul_apply, coordMulOp_apply]
  have hswap : ∑ j ∈ Finset.univ.erase i, invDiffFun K i j * swapOp K i j (rSqFun K * f) =
      rSqFun K * ∑ j ∈ Finset.univ.erase i, invDiffFun K i j * swapOp K i j f := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [swapOp_mul_apply, swapOp_rSqFun]; ring
  rw [hswap, mul_sub, smul_mul_assoc, mul_smul_comm, add_sub_assoc, add_sub_cancel_right]
private lemma dunklAngMom_comm_rSqFun (g : ℂ) (i j : Fin N) :
    ⁅dunklAngMom g i j, mulOp (rSqFun (N := N) ℂ)⁆ = 0 := by
  have hc (a : Fin N) : ⁅coordMulOp ℂ a, mulOp (rSqFun (N := N) ℂ)⁆ = 0 := by
    rw [Ring.lie_def, mulOp_rSqFun, Finset.mul_sum, Finset.sum_mul, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [pow_two, ← mul_assoc, coordMulOp_comm ℂ a k, mul_assoc, coordMulOp_comm ℂ a k,
        ← mul_assoc]
  have hl (a b : Fin N) : ⁅coordMulOp ℂ a * dunklOp ℂ g b, mulOp (rSqFun (N := N) ℂ)⁆ =
      (2 : ℂ) • (coordMulOp ℂ a * coordMulOp ℂ b) := by
    rw [ring_mul_lie, hc a, zero_mul, add_zero, dunklOp_comm_rSqFun, mul_smul_comm]
  rw [dunklAngMom_eq_coord_dunkl, op_smul_lie, ring_sub_lie, hl i j, hl j i,
    coordMulOp_comm ℂ j i, sub_self, smul_zero]
private lemma radialDerivOp_comm_coordMulOp (i : Fin N) :
    ⁅radialDerivOp (N := N) K, coordMulOp K i⁆ = coordMulOp K i := by
  ext f x
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, radialDerivOp_apply,
    coordMulOp_apply, sub_apply, mul_apply, partialDerivOp_mul,
    partialDerivOp_coordFun, mul_add, Finset.sum_add_distrib, add_apply,
    sum_apply, mul_ite, mul_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sub_eq_iff_eq_add, Finset.mul_sum]; congr 2; ext j; ring
private lemma radialDerivOp_comm_invDiffMulOp (i j : Fin N) :
    ⁅radialDerivOp (N := N) K, invDiffMulOp K i j⁆ = -invDiffMulOp K i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp [Ring.lie_def]
  ext f
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, invDiffMulOp_apply,
    invDiffMulOp_apply, LinearMap.neg_apply, invDiffMulOp_apply, radialDerivOp_mul]
  have hr : radialDerivOp K (invDiffFun K i j) = -invDiffFun K i j := by
    simp_rw [radialDerivOp_apply, partialDerivOp_invDiffFun _ i j hij]
    rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij
      fun k _ hk ↦ by simp [hk.1, hk.2]]
    simp only [↓reduceIte, hij.symm, neg_one_smul, one_smul, mul_neg]
    rw [← neg_mul, ← add_mul, neg_add_eq_sub, ← neg_sub (coordFun K i), neg_mul, pow_two,
      ← mul_assoc, coord_sub_mul_invDiffFun K hij, one_mul]
  rw [hr, neg_mul, add_sub_cancel_right]
private lemma radialDerivOp_comm_dunklOp (g : K) (i : Fin N) :
    ⁅radialDerivOp (N := N) K, dunklOp K g i⁆ = -dunklOp K g i := by
  have hpi : ⁅radialDerivOp (N := N) K, partialDerivOp (N := N) (K := K) i⁆ =
      -partialDerivOp i := by
    refine LinearMap.ext fun f ↦ ?_
    have hcomm (j : Fin N) : partialDerivOp j (partialDerivOp i f) =
        partialDerivOp i (partialDerivOp j f) := partialDerivOp_comm_apply j i f
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      radialDerivOp_apply, radialDerivOp_apply, map_sum, LinearMap.neg_apply]
    simp only [partialDerivOp_mul, partialDerivOp_coordFun, hcomm, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    abel
  have hex (j : Fin N) : ⁅radialDerivOp (N := N) K, invDiffMulOp K i j * swapOp K i j⁆ =
      -(invDiffMulOp K i j * swapOp K i j) := by
    rw [ring_lie_mul, radialDerivOp_comm_invDiffMulOp (N := N) (K := K),
      Ring.lie_def (radialDerivOp K), ← swapOp_radialDerivOp, sub_self, mul_zero, add_zero,
      op_neg_mul]
  rw [dunklOp_def, ring_lie_sub, op_lie_smul, lie_sum, hpi]
  simp_rw [hex, Finset.sum_neg_distrib, smul_neg]
  abel
private lemma dunklAngMom_comm_radialDerivOp (g : ℂ) (i j : Fin N) :
    ⁅dunklAngMom g i j, radialDerivOp (N := N) ℂ⁆ = 0 := by
  have hl (a b : Fin N) : ⁅coordMulOp ℂ a * dunklOp ℂ g b, radialDerivOp (N := N) ℂ⁆ = 0 := by
    rw [ring_mul_lie, ← ring_lie_skew, radialDerivOp_comm_dunklOp, ← ring_lie_skew,
      radialDerivOp_comm_coordMulOp, neg_neg, op_neg_mul, add_neg_cancel]
  rw [dunklAngMom_eq_coord_dunkl, op_smul_lie, ring_sub_lie, hl i j, hl j i, sub_self, smul_zero]
end OpHelpers

end PrivateHelpers

section ConformalGenerators

/-- Three-dimensional Levi-Civita symbol `\varepsilon_{\alpha\beta\gamma}` on `Fin 3`,
equal to `+1` for even permutations, `-1` for odd permutations, and `0` on repeated indices. -/
def leviCivita3 (α β γ : Fin 3) : ℤ :=
  Int.sign (((α : ℤ) - β) * ((β : ℤ) - γ) * ((γ : ℤ) - α))
theorem leviCivita3_def (α β γ : Fin 3) : leviCivita3 α β γ =
    Int.sign (((α : ℤ) - β) * ((β : ℤ) - γ) * ((γ : ℤ) - α)) := by rfl
@[simp] theorem leviCivita3_012 : leviCivita3 0 1 2 = 1 := by decide
theorem leviCivita3_eq_zero_12 {α β γ : Fin 3} (h : α = β) : leviCivita3 α β γ = 0 := by
  subst h; simp [leviCivita3_def]
theorem leviCivita3_swap_12 (α β γ : Fin 3) : leviCivita3 β α γ = -leviCivita3 α β γ := by
  rw [leviCivita3_def, leviCivita3_def, ← Int.sign_neg]; congr 1; ring
theorem leviCivita3_cycle (α β γ : Fin 3) : leviCivita3 β γ α = leviCivita3 α β γ := by
  rw [leviCivita3_def, leviCivita3_def]; congr 1; ring
private lemma leviCivita3_eq_zero_13 {α β γ : Fin 3} (h : α = γ) : leviCivita3 α β γ = 0 := by
  rw [← leviCivita3_cycle, ← leviCivita3_cycle]; exact leviCivita3_eq_zero_12 h.symm
private lemma leviCivita3_eq_zero_23 {α β γ : Fin 3} (h : β = γ) : leviCivita3 α β γ = 0 := by
  rw [← leviCivita3_cycle]; exact leviCivita3_eq_zero_12 h

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

/-- Conformal raising generator `K_+ = \frac{1}{2} \sum_i F_{ii}^+`. -/
def conformalKPlus (g : K) : ConfigOp N K :=
  (1 / 2 : K) • ∑ i : Fin N, sympFPlus K g i i
/-- Conformal lowering generator `K_- = \frac{1}{2} \sum_i F_{ii}`. -/
def conformalKMinus (g : K) : ConfigOp N K :=
  (1 / 2 : K) • ∑ i : Fin N, sympF K g i i
/-- Conformal Cartan generator `K_3 = \frac{1}{2} H`. -/
def conformalK3 (g : K) : ConfigOp N K :=
  (1 / 2 : K) • calogeroHam (N := N) K g
/-- First noncompact Lorentz generator `K_1 = \frac{1}{2}(K_+ + K_-)`. -/
def conformalK1 (g : K) : ConfigOp N K :=
  (1 / 2 : K) • (conformalKPlus K g + conformalKMinus K g)
/-- Second noncompact Lorentz generator `K_2 = \frac{1}{2}(K_+ - K_-)`. -/
def conformalK2 (g : K) : ConfigOp N K :=
  (1 / 2 : K) • (conformalKPlus K g - conformalKMinus K g)
/-- Minkowski-indexed conformal `so(1, 2)` generators `K_\alpha` (`\alpha = 0, 1, 2` for
`K_1, K_2, K_3`). -/
def conformalK (g : K) (α : Fin 3) : ConfigOp N K :=
  if α = 0 then conformalK1 K g else if α = 1 then conformalK2 K g else conformalK3 K g
/-- Minkowski-raised conformal `so(1, 2)` generators `K^\alpha = \gamma^{\alpha\beta} K_\beta`
with metric `\gamma = \mathrm{diag}(1, -1, -1)`. -/
def conformalKRaised (g : K) (α : Fin 3) : ConfigOp N K :=
  (if α = 0 then (1 : K) else -1) • conformalK K g α
/-- Conformal Casimir element `K^2 = K_1^2 - K_2^2 - K_3^2`. -/
def conformalCasimir (g : K) : ConfigOp N K :=
  conformalK1 K g ^ 2 - conformalK2 K g ^ 2 - conformalK3 K g ^ 2

variable {K}

theorem conformalKPlus_def (g : K) :
    conformalKPlus (N := N) K g = (1 / 2 : K) • ∑ i : Fin N, sympFPlus K g i i := by rfl
@[simp] theorem conformalKPlus_apply (g : K) (f : SmoothConfigFun N K) :
    conformalKPlus (N := N) K g f = (1 / 2 : K) • ∑ i : Fin N, sympFPlus K g i i f := by
  rw [conformalKPlus_def, LinearMap.smul_apply, LinearMap.sum_apply]
theorem conformalKMinus_def (g : K) :
    conformalKMinus (N := N) K g = (1 / 2 : K) • ∑ i : Fin N, sympF K g i i := by rfl
@[simp] theorem conformalKMinus_apply (g : K) (f : SmoothConfigFun N K) :
    conformalKMinus (N := N) K g f = (1 / 2 : K) • ∑ i : Fin N, sympF K g i i f := by
  rw [conformalKMinus_def, LinearMap.smul_apply, LinearMap.sum_apply]
theorem conformalK3_def (g : K) :
    conformalK3 (N := N) K g = (1 / 2 : K) • calogeroHam (N := N) K g := by rfl
@[simp] theorem conformalK3_apply (g : K) (f : SmoothConfigFun N K) :
    conformalK3 (N := N) K g f = (1 / 2 : K) • calogeroHam (N := N) K g f := by
  rw [conformalK3_def, LinearMap.smul_apply]
theorem conformalK1_def (g : K) : conformalK1 (N := N) K g =
    (1 / 2 : K) • (conformalKPlus K g + conformalKMinus K g) := by rfl
theorem conformalK1_apply (g : K) (f : SmoothConfigFun N K) : conformalK1 (N := N) K g f =
    (1 / 2 : K) • (conformalKPlus K g f + conformalKMinus K g f) := by
  rw [conformalK1_def, LinearMap.smul_apply, LinearMap.add_apply]
theorem conformalK2_def (g : K) : conformalK2 (N := N) K g =
    (1 / 2 : K) • (conformalKPlus K g - conformalKMinus K g) := by rfl
theorem conformalK2_apply (g : K) (f : SmoothConfigFun N K) : conformalK2 (N := N) K g f =
    (1 / 2 : K) • (conformalKPlus K g f - conformalKMinus K g f) := by
  rw [conformalK2_def, LinearMap.smul_apply, LinearMap.sub_apply]
theorem conformalK_def (g : K) (α : Fin 3) : conformalK (N := N) K g α =
    if α = 0 then conformalK1 K g else if α = 1 then conformalK2 K g else conformalK3 K g := by
  rfl
theorem conformalK_apply (g : K) (α : Fin 3) (f : SmoothConfigFun N K) :
    conformalK (N := N) K g α f = (if α = 0 then conformalK1 K g
      else if α = 1 then conformalK2 K g else conformalK3 K g) f := by rw [conformalK_def]
@[simp] theorem conformalK_zero (g : K) : conformalK (N := N) K g 0 = conformalK1 K g := by
  simp [conformalK_def]
@[simp] theorem conformalK_one (g : K) : conformalK (N := N) K g 1 = conformalK2 K g := by
  simp [conformalK_def]
@[simp] theorem conformalK_two (g : K) : conformalK (N := N) K g 2 = conformalK3 K g := by
  simp [conformalK_def]
theorem conformalKRaised_def (g : K) (α : Fin 3) : conformalKRaised (N := N) K g α =
    (if α = 0 then (1 : K) else -1) • conformalK K g α := by rfl
theorem conformalKRaised_apply (g : K) (α : Fin 3) (f : SmoothConfigFun N K) :
    conformalKRaised (N := N) K g α f =
      (if α = 0 then (1 : K) else -1) • conformalK K g α f := by
  rw [conformalKRaised_def, LinearMap.smul_apply]
@[simp] theorem conformalKRaised_zero (g : K) :
    conformalKRaised (N := N) K g 0 = conformalK1 K g := by simp [conformalKRaised_def]
@[simp] theorem conformalKRaised_one (g : K) :
    conformalKRaised (N := N) K g 1 = -conformalK2 K g := by
  rw [conformalKRaised_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), conformalK_one]
  exact neg_one_smul K (conformalK2 K g)
@[simp] theorem conformalKRaised_two (g : K) :
    conformalKRaised (N := N) K g 2 = -conformalK3 K g := by
  rw [conformalKRaised_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), conformalK_two]
  exact neg_one_smul K (conformalK3 K g)
theorem conformalCasimir_def (g : K) : conformalCasimir (N := N) K g =
    conformalK1 K g ^ 2 - conformalK2 K g ^ 2 - conformalK3 K g ^ 2 := by rfl
theorem conformalCasimir_apply (g : K) (f : SmoothConfigFun N K) :
    conformalCasimir (N := N) K g f =
      ((conformalK1 K g ^ 2 - conformalK2 K g ^ 2 - conformalK3 K g ^ 2 : ConfigOp N K) f) := by
  rw [conformalCasimir_def]

end ConformalGenerators

section PowerSumAndRadialIdentities

variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

theorem conformalKPlus_eq_powerSumCreate (g : K) :
    conformalKPlus (N := N) K g = (1 / 2 : K) • powerSumCreate K g 2 := by
  rw [conformalKPlus_def, powerSumCreate_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_two, sympFPlus_def]

theorem conformalKMinus_eq_powerSumAnnihil (g : K) :
    conformalKMinus (N := N) K g = (1 / 2 : K) • powerSumAnnihil K g 2 := by
  rw [conformalKMinus_def, powerSumAnnihil_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_two, sympF_def]

/-- Symplectic realization of `K_3`. -/
theorem conformalK3_eq_sum_sympE (g : K) :
    conformalK3 (N := N) K g = (1 / 2 : K) • ∑ i : Fin N, sympE K g i i -
      (1 / 2 : K) • exchangeSum K g + ((N : K) / 4) • 1 := by
  rw [conformalK3_def, calogeroHam_eq_sum_create_mul_annihil]; simp_rw [← sympE_def]
  rw [smul_sub, smul_add, smul_smul, show (1 / 2 : K) * ((N : K) / 2) = (N : K) / 4 by
    field_simp [two_ne_zero_K K, four_ne_zero_K K]; ring]
  abel

/-- Recovery of `K_+ = K_1 + K_2`. -/
theorem conformalKPlus_eq_add (g : K) :
    conformalKPlus (N := N) K g = conformalK1 K g + conformalK2 K g := by
  rw [conformalK1_def, conformalK2_def, smul_add, smul_sub,
    show ((1 / 2 : K) • conformalKPlus (N := N) K g + (1 / 2 : K) • conformalKMinus K g) +
        ((1 / 2 : K) • conformalKPlus K g - (1 / 2 : K) • conformalKMinus K g) =
      ((1 / 2 : K) + 1 / 2) • conformalKPlus K g by rw [add_smul]; abel,
    ← two_mul, two_mul_half_K, one_smul]

/-- Recovery of `K_- = K_1 - K_2`. -/
theorem conformalKMinus_eq_sub (g : K) :
    conformalKMinus (N := N) K g = conformalK1 K g - conformalK2 K g := by
  rw [conformalK1_def, conformalK2_def, smul_add, smul_sub,
    show ((1 / 2 : K) • conformalKPlus (N := N) K g + (1 / 2 : K) • conformalKMinus K g) -
        ((1 / 2 : K) • conformalKPlus K g - (1 / 2 : K) • conformalKMinus K g) =
      ((1 / 2 : K) + 1 / 2) • conformalKMinus K g by rw [add_smul]; abel,
    ← two_mul, two_mul_half_K, one_smul]

theorem conformalK1_eq_rSq_add_dunkl (g : K) : conformalK1 (N := N) K g =
    (1 / 4 : K) • (mulOp (rSqFun K) + ∑ i : Fin N, dunklOp K g i ^ 2) := by
  have hsum (i : Fin N) : sympFPlus K g i i + sympF K g i i =
      coordMulOp K i ^ 2 + dunklOp K g i ^ 2 := by
    rw [sympFPlus_def, sympF_def, createOp_def, annihilOp_def, smul_mul_assoc, mul_smul_comm,
      smul_smul, algebraMap_inv_sqrt_two_sq, smul_mul_assoc, mul_smul_comm, smul_smul,
      algebraMap_inv_sqrt_two_sq]
    refine smul_right_injective _ (two_ne_zero_K K) ?_; dsimp only
    simp only [smul_add, smul_smul, two_mul_half_K, one_smul]
    simp only [pow_two, mul_sub, sub_mul, mul_add, add_mul, two_smul_K]; abel
  rw [conformalK1_def, conformalKPlus_def, conformalKMinus_def, ← smul_add,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hsum i, Finset.sum_add_distrib,
    ← mulOp_rSqFun, smul_smul, half_mul_half_K]

/-- Radial representation `K_1 = \frac{1}{2}(r^2 - H)`. -/
theorem conformalK1_eq_radial (g : K) : conformalK1 (N := N) K g =
    (1 / 2 : K) • (mulOp (rSqFun K) - calogeroHam (N := N) K g) := by
  rw [conformalK1_eq_rSq_add_dunkl, calogeroHam_def, ← mulOp_rSqFun]
  refine smul_right_injective _ (four_ne_zero_K K) ?_; dsimp only
  simp only [smul_add, smul_sub, smul_smul]
  rw [mul_one_div_cancel (four_ne_zero_K K), half_mul_half_K,
    mul_one_div_cancel (four_ne_zero_K K),
    show (4 : K) * (1 / 2 : K) = 2 by field_simp [two_ne_zero_K K]; norm_num,
    one_smul, two_smul_K]
  abel

theorem conformalK1_add_conformalK3 (g : K) :
    conformalK1 (N := N) K g + conformalK3 K g = (1 / 2 : K) • mulOp (rSqFun K) := by
  rw [conformalK1_eq_radial, conformalK3_def, ← smul_add, sub_add_cancel]

theorem conformalK1_sub_conformalK3 (g : K) : conformalK1 (N := N) K g - conformalK3 K g =
    (1 / 2 : K) • ∑ i : Fin N, dunklOp K g i ^ 2 := by
  rw [conformalK1_eq_radial, conformalK3_def]; refine smul_right_injective _ (two_ne_zero_K K) ?_
  dsimp only
  simp only [smul_sub, smul_smul, two_mul_half_K, one_smul]
  rw [sub_sub, ← two_smul_K, calogeroHam_def, ← mulOp_rSqFun, smul_smul, two_mul_half_K,
    one_smul, sub_sub_cancel]

/-- Radial representation `K_2 = -\frac{1}{2} r\partial_r - \frac{N}{4}`. -/
theorem conformalK2_eq_radial (g : K) :
    conformalK2 (N := N) K g = -(1 / 2 : K) • radialDerivOp K - ((N : K) / 4) • 1 := by
  have hdiff (i : Fin N) : sympFPlus K g i i - sympF K g i i =
      -((2 : K) • (coordMulOp K i * dunklOp K g i) + exchangeMat K g i i) := by
    have hc := dunklOp_comm_coordMulOp (K := K) (g := g) i i; rw [Ring.lie_def] at hc
    rw [sympFPlus_def, sympF_def, createOp_def, annihilOp_def, smul_mul_assoc, mul_smul_comm,
      smul_smul, algebraMap_inv_sqrt_two_sq, smul_mul_assoc, mul_smul_comm, smul_smul,
      algebraMap_inv_sqrt_two_sq]
    refine smul_right_injective _ (two_ne_zero_K K) ?_; dsimp only
    simp only [smul_sub, smul_neg, smul_add, smul_smul, two_mul_half_K, one_smul]
    simp only [mul_sub, sub_mul, mul_add, add_mul]
    rw [sub_eq_iff_eq_add.mp hc, ← smul_smul (2 : K) 2]
    simp only [two_smul_K]; abel
  refine smul_right_injective _ (four_ne_zero_K K) ?_; dsimp only
  rw [conformalK2_def, conformalKPlus_def, conformalKMinus_def]
  simp only [smul_sub, smul_smul, half_mul_half_K, mul_one_div_cancel (four_ne_zero_K K),
    one_smul]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hdiff i, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, ← Finset.smul_sum, sum_coordMulOp_mul_dunklOp, sum_exchangeMat_self,
    smul_add, mul_neg, show (4 : K) * (1 / 2 : K) = 2 by field_simp [two_ne_zero_K K]; norm_num,
    show (4 : K) * ((N : K) / 4) = N by field_simp [four_ne_zero_K K], neg_smul, two_smul_K]
  abel

end PowerSumAndRadialIdentities

section ErratumL735AndLieAlgebra

variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- Sharp identity for `\sum_i S_{ii}^2`, retaining the `g^2 N(N-1)` and three-particle
transposition terms in addition to `N - 4S`. -/
theorem sum_exchangeMat_self_sq (g : K) :
    ∑ i : Fin N, exchangeMat K g i i ^ 2 =
      (N : K) • (1 : ConfigOp N K) + (g ^ 2 * (N : K) * ((N : K) - 1)) • 1 -
        (4 : K) • exchangeSum K g +
        (g ^ 2) • ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
          ∑ l ∈ (Finset.univ.erase i).erase k, swapOp K i k * swapOp K i l := by
  let T (i : Fin N) : ConfigOp N K := ∑ k ∈ Finset.univ.erase i, swapOp K i k
  have hsq (i : Fin N) : exchangeMat K g i i ^ 2 = (1 : ConfigOp N K) +
      (2 : K) • (exchangeMat K g i i - 1) + (g ^ 2) • (((N : K) - 1) • (1 : ConfigOp N K) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          swapOp K i k * swapOp K i l) := by
    have hTT : T i * T i = ((N : K) - 1) • (1 : ConfigOp N K) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          swapOp K i k * swapOp K i l := by
      dsimp only [T]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun k hk ↦ (Finset.add_sum_erase _ _ hk).symm,
        Finset.sum_add_distrib]
      congr 1
      simp_rw [swapOp_sq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin, ← Nat.cast_smul_eq_nsmul K, Nat.cast_sub (Fin.pos i), Nat.cast_one]
    rw [pow_two, exchangeMat_self, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_two, hTT, two_smul_K]; abel
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul K, ← Finset.smul_sum, sum_exchangeMat_self]
  simp only [smul_sub, smul_add, smul_smul]
  rw [show (2 : K) * 2 = 4 by norm_num, ← mul_assoc (g ^ 2) (N : K)]
  abel

/-- Exact row-sum identity `\sum_i S_{ii}^2 + \sum_i \sum_{k \ne i} S_{ii} S_{ik} = N - 2S`. -/
theorem sum_exchangeMat_self_sq_add_offdiag (g : K) :
    ∑ i : Fin N, exchangeMat K g i i ^ 2 +
        ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, exchangeMat K g i i * exchangeMat K g i k =
      (N : K) • 1 - (2 : K) • exchangeSum K g := by
  rw [← Finset.sum_add_distrib, ← sum_exchangeMat_self (N := N) g]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_two, ← Finset.mul_sum, ← mul_add,
    Finset.add_sum_erase _ _ (Finset.mem_univ i), sum_exchangeMat_row, mul_one]

variable (K) in
/-- Standard-axiom disproof showing the identity `\sum_i S_{ii}^2 = N - 2S`
fails at `N = 2` for every nonzero coupling `g`. -/
theorem erratum_L735_sum_exchangeMat_sq_disproof {g : K} (hg : g ≠ 0) :
    ∑ i : Fin 2, exchangeMat K g i i ^ 2 ≠
      (2 : K) • (1 : ConfigOp 2 K) - (2 : K) • exchangeSum (N := 2) K g := by
  intro heq; rw [sum_exchangeMat_self_sq] at heq
  have htr : ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i,
      ∑ l ∈ (Finset.univ.erase i).erase k, swapOp K i k * swapOp K i l = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    have hcard : ((Finset.univ.erase i).erase k).card = 0 := by
      rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
  have hS : exchangeSum (N := 2) K g = -g • swapOp K 0 1 := by
    rw [exchangeSum_eq]
    have hp : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2) = {(0, 1)} := by
      decide
    rw [hp, Finset.sum_singleton]
  rw [htr, smul_zero, add_zero, hS, Nat.cast_ofNat,
    show g ^ 2 * (2 : K) * ((2 : K) - 1) = 2 * g ^ 2 by ring] at heq
  have hdiff : (2 * g ^ 2) • (1 : ConfigOp 2 K) + (2 * g) • swapOp K 0 1 = 0 := by
    rw [neg_smul g (swapOp K 0 1), smul_neg, smul_neg, sub_neg_eq_add, sub_neg_eq_add,
      smul_smul, smul_smul] at heq
    rw [← sub_eq_zero.mpr heq, show (4 : K) * g = 2 * g + 2 * g by ring, add_smul]; abel
  let x0 : configOpens 2 := ⟨fun m ↦ (m : ℝ), mem_configSpace_iff.mpr fun _ _ h ↦
    Fin.ext (Nat.cast_injective h)⟩
  have hev := congrArg (fun φ : SmoothConfigFun 2 K ↦ φ x0)
    (congrFun (congrArg DFunLike.coe hdiff) (coordFun K 0))
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, swapOp_coordFun,
    Equiv.swap_apply_left, add_apply, smul_apply, smul_eq_mul, coordFun_apply,
    show x0.1 0 = 0 by simp [x0], show x0.1 1 = 1 by simp [x0], map_zero, map_one, mul_zero,
    mul_one, zero_add, LinearMap.zero_apply, zero_apply] at hev
  exact mul_ne_zero (two_ne_zero_K K) hg hev

/-- Conformal commutator `[K_-, K_+] = 2 K_3`, derived from the symplectic coincident/pair
commutators and `sum_exchangeMat_self_sq_add_offdiag`. -/
theorem conformalKMinus_comm_conformalKPlus (g : K) :
    ⁅conformalKMinus (N := N) K g, conformalKPlus (N := N) K g⁆ = (2 : K) • conformalK3 K g := by
  have hsum : ∑ i : Fin N, ∑ k : Fin N, ⁅sympF K g i i, sympFPlus K g k k⁆ =
      (4 : K) • calogeroHam (N := N) K g := by
    have hdiag (i : Fin N) : ⁅sympF K g i i, sympFPlus K g i i⁆ +
        ∑ k ∈ Finset.univ.erase i, ⁅sympF K g i i, sympFPlus K g k k⁆ =
        (4 : K) • sympE K g i i + exchangeMat K g i i + exchangeMat K g i i ^ 2 +
          ∑ k ∈ Finset.univ.erase i, exchangeMat K g i i * exchangeMat K g i k := by
      rw [sympF_self_comm_sympFPlus_self_diag]
      have hoff : ∑ k ∈ Finset.univ.erase i, ⁅sympF K g i i, sympFPlus K g k k⁆ =
          ∑ k ∈ Finset.univ.erase i,
            (sympE K g i i + sympE K g k k + sympE K g i k + sympE K g k i) *
              exchangeMat K g i k +
          ∑ k ∈ Finset.univ.erase i, exchangeMat K g i i * exchangeMat K g i k +
          (((N : K) - 1) * g ^ 2) • (1 : ConfigOp N K) := by
        rw [Finset.sum_congr rfl fun k hk ↦
            sympF_self_comm_sympFPlus_self g (Finset.mem_erase.mp hk).1.symm,
          Finset.sum_add_distrib]
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          ← Nat.cast_smul_eq_nsmul K, Nat.cast_sub (Fin.pos i), Nat.cast_one, smul_smul, pow_two]
        abel
      rw [hoff]; abel
    rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i],
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
      add_assoc ((4 : K) • ∑ x, sympE K g x x + ∑ x, exchangeMat K g x x),
      sum_exchangeMat_self_sq_add_offdiag, sum_exchangeMat_self,
      calogeroHam_eq_sum_create_mul_annihil]
    simp_rw [← sympE_def]
    rw [smul_sub, smul_add, smul_smul,
      show (4 : K) * ((N : K) / 2) = (N : K) + N by field_simp [two_ne_zero_K K]; ring,
      add_smul,
      show (4 : K) • exchangeSum K g = (2 : K) • exchangeSum K g + (2 : K) • exchangeSum K g by
        rw [← add_smul]; norm_num]
    abel
  rw [conformalKMinus_def, conformalKPlus_def, conformalK3_def, op_smul_lie, op_lie_smul,
    smul_smul, sum_lie]
  simp_rw [lie_sum]
  rw [hsum, smul_smul, smul_smul, mul_assoc,
    show (1 / 2 : K) * 4 = 2 by field_simp [two_ne_zero_K K]; norm_num, mul_comm (1 / 2 : K) 2]

/-- Conformal commutator `[K_3, K_+] = K_+`. -/
theorem conformalK3_comm_conformalKPlus (g : K) :
    ⁅conformalK3 (N := N) K g, conformalKPlus (N := N) K g⁆ = conformalKPlus K g := by
  rw [conformalK3_def, conformalKPlus_def, op_smul_lie, op_lie_smul, smul_smul, lie_sum]
  simp_rw [calogeroHam_comm_sympFPlus, ← Finset.smul_sum, smul_smul]
  rw [mul_assoc, half_mul_two_K, mul_one]

/-- Conformal commutator `[K_3, K_-] = -K_-`. -/
theorem conformalK3_comm_conformalKMinus (g : K) :
    ⁅conformalK3 (N := N) K g, conformalKMinus (N := N) K g⁆ = -conformalKMinus K g := by
  rw [conformalK3_def, conformalKMinus_def, op_smul_lie, op_lie_smul, smul_smul, lie_sum]
  simp_rw [calogeroHam_comm_sympF, ← Finset.smul_sum, smul_smul]
  rw [mul_neg, mul_assoc, half_mul_two_K, mul_one, neg_smul]

theorem conformalK1_comm_conformalK2 (g : K) :
    ⁅conformalK1 (N := N) K g, conformalK2 (N := N) K g⁆ = conformalK3 K g := by
  rw [conformalK1_def, conformalK2_def, op_smul_lie, op_lie_smul, smul_smul, ring_add_lie,
    ring_lie_sub, ring_lie_sub, ring_lie_self, ring_lie_self, zero_sub, sub_zero,
    ring_lie_skew (conformalKMinus K g), conformalKMinus_comm_conformalKPlus,
    ← two_smul K, smul_smul, smul_smul,
    show (1 / 2 : K) * (1 / 2) * 2 * 2 = 1 by field_simp [two_ne_zero_K K],
    one_smul]

theorem conformalK2_comm_conformalK3 (g : K) :
    ⁅conformalK2 (N := N) K g, conformalK3 (N := N) K g⁆ = -conformalK1 K g := by
  rw [← ring_lie_skew, conformalK2_def, op_lie_smul, ring_lie_sub,
    conformalK3_comm_conformalKPlus, conformalK3_comm_conformalKMinus, sub_neg_eq_add,
    ← conformalK1_def]

theorem conformalK3_comm_conformalK1 (g : K) :
    ⁅conformalK3 (N := N) K g, conformalK1 (N := N) K g⁆ = conformalK2 K g := by
  rw [conformalK1_def, op_lie_smul, ring_lie_add, conformalK3_comm_conformalKPlus,
    conformalK3_comm_conformalKMinus, ← sub_eq_add_neg, ← conformalK2_def]

/-- Covariant `so(1, 2)` Lie bracket `[K_\alpha, K_\beta] = -\varepsilon_{\alpha\beta\gamma}
K^\gamma`. -/
theorem conformalK_comm_so12 (g : K) (α β : Fin 3) :
    ⁅conformalK (N := N) K g α, conformalK (N := N) K g β⁆ =
      -∑ γ : Fin 3, (leviCivita3 α β γ : K) • conformalKRaised K g γ := by
  have h120 : leviCivita3 1 2 0 = 1 := by rw [leviCivita3_cycle, leviCivita3_012]
  have h201 : leviCivita3 2 0 1 = 1 := by rw [leviCivita3_cycle, h120]
  have hdiag (x : Fin 3) : ⁅conformalK (N := N) K g x, conformalK (N := N) K g x⁆ =
      -∑ γ : Fin 3, (leviCivita3 x x γ : K) • conformalKRaised K g γ := by
    rw [ring_lie_self]; simp [leviCivita3_eq_zero_12 rfl]
  have h01 : ⁅conformalK (N := N) K g 0, conformalK (N := N) K g 1⁆ =
      -∑ γ : Fin 3, (leviCivita3 0 1 γ : K) • conformalKRaised K g γ := by
    rw [Fin.sum_univ_three, conformalK_zero, conformalK_one, conformalK1_comm_conformalK2,
      leviCivita3_eq_zero_13 rfl, leviCivita3_eq_zero_23 rfl, leviCivita3_012,
      conformalKRaised_two]
    simp
  have h12 : ⁅conformalK (N := N) K g 1, conformalK (N := N) K g 2⁆ =
      -∑ γ : Fin 3, (leviCivita3 1 2 γ : K) • conformalKRaised K g γ := by
    rw [Fin.sum_univ_three, conformalK_one, conformalK_two, conformalK2_comm_conformalK3,
      leviCivita3_eq_zero_13 rfl, leviCivita3_eq_zero_23 rfl, h120, conformalKRaised_zero]
    simp
  have h20 : ⁅conformalK (N := N) K g 2, conformalK (N := N) K g 0⁆ =
      -∑ γ : Fin 3, (leviCivita3 2 0 γ : K) • conformalKRaised K g γ := by
    rw [Fin.sum_univ_three, conformalK_two, conformalK_zero, conformalK3_comm_conformalK1,
      leviCivita3_eq_zero_13 rfl, leviCivita3_eq_zero_23 rfl, h201, conformalKRaised_one]
    simp
  have hskew {x y : Fin 3} (h : ⁅conformalK (N := N) K g x, conformalK (N := N) K g y⁆ =
      -∑ γ : Fin 3, (leviCivita3 x y γ : K) • conformalKRaised K g γ) :
      ⁅conformalK (N := N) K g y, conformalK (N := N) K g x⁆ =
        -∑ γ : Fin 3, (leviCivita3 y x γ : K) • conformalKRaised K g γ := by
    rw [← ring_lie_skew, h, neg_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [leviCivita3_swap_12, Int.cast_neg]
    exact neg_smul (leviCivita3 y x γ : K) (conformalKRaised K g γ)
  fin_cases α <;> fin_cases β <;>
    first | exact hdiag _ | exact h01 | exact h12 | exact h20 |
      exact hskew h01 | exact hskew h12 | exact hskew h20

/-- Nonvanishing of `calogeroHam` for `1 ≤ N`, needed for `IsSl2Triple.h_ne_zero`. -/
theorem calogeroHam_ne_zero (hN : 1 ≤ N) (g : K) :
    calogeroHam (N := N) K g ≠ 0 := by
  intro h0
  have hlie : ∑ i : Fin N, createOp K g i = 0 := by
    have h : ⁅calogeroHam (N := N) K g, ∑ i : Fin N, createOp K g i⁆ = 0 := by
      rw [h0, Ring.lie_def, zero_mul, mul_zero, sub_self]
    rw [lie_sum] at h; simpa [calogeroHam_comm_createOp] using h
  have h1 := congrFun (congrArg DFunLike.coe hlie) (1 : SmoothConfigFun N K)
  have hd : ∑ i : Fin N, dunklOp K g i (1 : SmoothConfigFun N K) = 0 := by
    have hs := congrFun (congrArg DFunLike.coe (sum_dunklOp (N := N) (K := K) g)) 1
    simp only [LinearMap.sum_apply] at hs; rw [hs]
    exact Finset.sum_eq_zero fun i _ ↦ by simpa using partialDerivOp_const (N := N) (1 : K) i
  simp only [LinearMap.sum_apply, createOp_apply, mul_one, ← Finset.smul_sum,
    Finset.sum_sub_distrib, hd, sub_zero, LinearMap.zero_apply] at h1
  let x0 : configOpens N := ⟨fun m ↦ (m : ℝ) + 1, mem_configSpace_iff.mpr fun _ _ h ↦
    Fin.ext (Nat.cast_injective (add_right_cancel h))⟩
  have hx := congrArg (fun φ : SmoothConfigFun N K ↦ φ x0) h1
  simp only [smul_apply, smul_eq_mul, sum_apply, coordFun_apply,
    show ∀ m : Fin N, x0.1 m = (m : ℝ) + 1 from fun _ ↦ rfl, ← map_sum, ← map_mul,
    zero_apply] at hx
  have hpos : 0 < ∑ m : Fin N, ((m : ℝ) + 1) :=
    Finset.sum_pos (fun m _ ↦ by positivity) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsqrt : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact mul_ne_zero hsqrt hpos.ne'
    ((RingHom.injective (algebraMap ℝ K)) (hx.trans (map_zero _).symm))

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The conformal operators `(2 K_3, K_+, -K_-)` form an `sl_2` triple for `1 ≤ N`. -/
theorem conformalK_isSl2Triple (hN : 1 ≤ N) (g : K) :
    IsSl2Triple ((2 : K) • conformalK3 (N := N) K g) (conformalKPlus K g)
      (-conformalKMinus K g) where
  h_ne_zero := by
    rw [conformalK3_def, smul_smul, two_mul_half_K, one_smul]; exact calogeroHam_ne_zero hN g
  lie_e_f := by rw [ring_lie_neg, ring_lie_skew, conformalKMinus_comm_conformalKPlus]
  lie_h_e_nsmul := by
    rw [op_smul_lie, conformalK3_comm_conformalKPlus, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]
  lie_h_f_nsmul := by
    rw [op_smul_lie, ring_lie_neg, conformalK3_comm_conformalKMinus, neg_neg, smul_neg, neg_neg,
      ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]

end ErratumL735AndLieAlgebra

section AdjointsAngularMomentumCasimirWeyl

variable {N : ℕ}

theorem preservesTestSupport_conformalKPlus (g : ℂ) :
    PreservesTestSupport (conformalKPlus (N := N) ℂ g) := conformalKPlus_def g ▸
  preservesTestSupport_smul _ (preservesTestSupport_sum _ _ fun i _ ↦
    preservesTestSupport_sympFPlus g i i)
theorem preservesTestSupport_conformalKMinus (g : ℂ) :
    PreservesTestSupport (conformalKMinus (N := N) ℂ g) := conformalKMinus_def g ▸
  preservesTestSupport_smul _ (preservesTestSupport_sum _ _ fun i _ ↦
    preservesTestSupport_sympF g i i)
theorem preservesTestSupport_conformalK3 (g : ℂ) :
    PreservesTestSupport (conformalK3 (N := N) ℂ g) := conformalK3_def g ▸
  preservesTestSupport_smul _ (preservesTestSupport_calogeroHam g)
theorem preservesTestSupport_conformalK1 (g : ℂ) :
    PreservesTestSupport (conformalK1 (N := N) ℂ g) := conformalK1_def g ▸
  preservesTestSupport_smul _ (preservesTestSupport_add
    (preservesTestSupport_conformalKPlus g) (preservesTestSupport_conformalKMinus g))
theorem preservesTestSupport_conformalK2 (g : ℂ) :
    PreservesTestSupport (conformalK2 (N := N) ℂ g) := conformalK2_def g ▸
  preservesTestSupport_smul _ (preservesTestSupport_sub
    (preservesTestSupport_conformalKPlus g) (preservesTestSupport_conformalKMinus g))

theorem isFormalAdjoint_conformalKPlus_conformalKMinus (g : ℝ) :
    IsFormalAdjoint (conformalKPlus (N := N) ℂ (g : ℂ)) (conformalKMinus (N := N) ℂ (g : ℂ)) := by
  rw [conformalKPlus_def, conformalKMinus_def]
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simpa [hs] using isFormalAdjoint_smul (1 / 2 : ℂ) (isFormalAdjoint_sum Finset.univ _ _ fun i _ ↦
    isFormalAdjoint_sympFPlus_sympF g i i)
theorem isFormalAdjoint_conformalKMinus_conformalKPlus (g : ℝ) :
    IsFormalAdjoint (conformalKMinus (N := N) ℂ (g : ℂ)) (conformalKPlus (N := N) ℂ (g : ℂ)) :=
  isFormalAdjoint_symm (isFormalAdjoint_conformalKPlus_conformalKMinus g)
theorem isFormalAdjoint_conformalK1 (g : ℝ) :
    IsFormalAdjoint (conformalK1 (N := N) ℂ (g : ℂ)) (conformalK1 (N := N) ℂ (g : ℂ)) := by
  rw [conformalK1_def]; have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simpa [hs] using isFormalAdjoint_smul (1 / 2 : ℂ)
    (isFormalAdjoint_add_adjoint (isFormalAdjoint_conformalKPlus_conformalKMinus g))
theorem isFormalAdjoint_conformalK2 (g : ℝ) :
    IsFormalAdjoint (conformalK2 (N := N) ℂ (g : ℂ)) (-conformalK2 (N := N) ℂ (g : ℂ)) := by
  rw [conformalK2_def]; have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hadj := isFormalAdjoint_smul (N := N) (1 / 2 : ℂ) (isFormalAdjoint_sub (N := N)
    (isFormalAdjoint_conformalKPlus_conformalKMinus (N := N) g)
    (isFormalAdjoint_conformalKMinus_conformalKPlus (N := N) g))
  rwa [hs, show conformalKMinus (N := N) ℂ (g : ℂ) - conformalKPlus ℂ (g : ℂ) =
      -(conformalKPlus ℂ (g : ℂ) - conformalKMinus ℂ (g : ℂ)) by abel,
    smul_neg] at hadj
theorem isFormalAdjoint_conformalK3 (g : ℝ) :
    IsFormalAdjoint (conformalK3 (N := N) ℂ (g : ℂ)) (conformalK3 (N := N) ℂ (g : ℂ)) := by
  rw [conformalK3_def]; have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simpa [hs] using isFormalAdjoint_smul (1 / 2 : ℂ) (isFormalAdjoint_calogeroHam (N := N) g)

theorem conformalK3_comm_dunklAngMom (g : ℂ) (i j : Fin N) :
    ⁅conformalK3 (N := N) ℂ g, dunklAngMom g i j⁆ = 0 := by
  rw [conformalK3_def, op_smul_lie, calogeroHam_comm_dunklAngMom, smul_zero]
theorem conformalK1_comm_dunklAngMom (g : ℂ) (i j : Fin N) :
    ⁅conformalK1 (N := N) ℂ g, dunklAngMom g i j⁆ = 0 := by
  rw [conformalK1_eq_radial, op_smul_lie, ring_sub_lie, ← ring_lie_skew,
    dunklAngMom_comm_rSqFun, neg_zero, calogeroHam_comm_dunklAngMom, sub_self, smul_zero]
theorem conformalK2_comm_dunklAngMom (g : ℂ) (i j : Fin N) :
    ⁅conformalK2 (N := N) ℂ g, dunklAngMom g i j⁆ = 0 := by
  rw [conformalK2_eq_radial, ring_sub_lie, op_smul_lie, op_smul_lie, ring_lie_one, smul_zero,
    sub_zero, ← ring_lie_skew, dunklAngMom_comm_radialDerivOp, neg_zero, smul_zero]
theorem conformalKPlus_comm_dunklAngMom (g : ℂ) (i j : Fin N) :
    ⁅conformalKPlus (N := N) ℂ g, dunklAngMom g i j⁆ = 0 := by
  rw [conformalKPlus_eq_add, ring_add_lie, conformalK1_comm_dunklAngMom,
    conformalK2_comm_dunklAngMom, add_zero]
theorem conformalKMinus_comm_dunklAngMom (g : ℂ) (i j : Fin N) :
    ⁅conformalKMinus (N := N) ℂ g, dunklAngMom g i j⁆ = 0 := by
  rw [conformalKMinus_eq_sub, ring_sub_lie, conformalK1_comm_dunklAngMom,
    conformalK2_comm_dunklAngMom, sub_self]
theorem conformalK_comm_dunklAngMom (g : ℂ) (α : Fin 3) (i j : Fin N) :
    ⁅conformalK (N := N) ℂ g α, dunklAngMom g i j⁆ = 0 := by
  fin_cases α
  · exact conformalK1_comm_dunklAngMom g i j
  · exact conformalK2_comm_dunklAngMom g i j
  · exact conformalK3_comm_dunklAngMom g i j

section CasimirAndWeyl
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- Minkowski inner-product form `K^2 = \sum_\alpha K^\alpha K_\alpha` of the conformal Casimir.
-/
theorem conformalCasimir_eq_minkowski (g : K) :
    conformalCasimir (N := N) K g = ∑ α : Fin 3, conformalKRaised K g α * conformalK K g α := by
  rw [Fin.sum_univ_three, conformalK_zero, conformalK_one, conformalK_two, conformalKRaised_zero,
    conformalKRaised_one, conformalKRaised_two, op_neg_mul, op_neg_mul, ← pow_two, ← pow_two,
    ← pow_two, conformalCasimir_def]
  abel

/-- Raising-lowering anticommutator form of the conformal Casimir. -/
theorem conformalCasimir_eq_anticomm (g : K) : conformalCasimir (N := N) K g =
    (1 / 2 : K) • (conformalKPlus K g * conformalKMinus K g +
      conformalKMinus K g * conformalKPlus K g) - conformalK3 K g ^ 2 := by
  rw [conformalKPlus_eq_add, conformalKMinus_eq_sub, conformalCasimir_def,
    show (conformalK1 (N := N) K g + conformalK2 K g) * (conformalK1 K g - conformalK2 K g) +
        (conformalK1 K g - conformalK2 K g) * (conformalK1 K g + conformalK2 K g) =
      (2 : K) • (conformalK1 K g ^ 2 - conformalK2 K g ^ 2) by
      simp only [pow_two, mul_sub, sub_mul, add_mul, mul_add, two_smul_K]; abel,
    smul_smul, half_mul_two_K, one_smul]

theorem conformalCasimir_comm_conformalK1 (g : K) :
    ⁅conformalCasimir (N := N) K g, conformalK1 (N := N) K g⁆ = 0 := by
  rw [conformalCasimir_def, ring_sub_lie, ring_sub_lie, ring_lie_sq, ring_lie_sq, ring_lie_sq,
    ring_lie_self, mul_zero, zero_mul, add_zero, zero_sub, ← ring_lie_skew (conformalK2 K g),
    conformalK1_comm_conformalK2, conformalK3_comm_conformalK1]
  simp only [op_mul_neg, op_neg_mul]; abel
theorem conformalCasimir_comm_conformalK2 (g : K) :
    ⁅conformalCasimir (N := N) K g, conformalK2 (N := N) K g⁆ = 0 := by
  rw [conformalCasimir_def, ring_sub_lie, ring_sub_lie, ring_lie_sq, ring_lie_sq, ring_lie_sq,
    ring_lie_self, mul_zero, zero_mul, add_zero, sub_zero, conformalK1_comm_conformalK2,
    ← ring_lie_skew (conformalK3 K g), conformalK2_comm_conformalK3, neg_neg]
  abel
theorem conformalCasimir_comm_conformalK3 (g : K) :
    ⁅conformalCasimir (N := N) K g, conformalK3 (N := N) K g⁆ = 0 := by
  rw [conformalCasimir_def, ring_sub_lie, ring_sub_lie, ring_lie_sq, ring_lie_sq, ring_lie_sq,
    ring_lie_self, mul_zero, zero_mul, add_zero, sub_zero, ← ring_lie_skew (conformalK1 K g),
    conformalK3_comm_conformalK1, conformalK2_comm_conformalK3]
  simp only [op_mul_neg, op_neg_mul]; abel
theorem conformalCasimir_comm_conformalKPlus (g : K) :
    ⁅conformalCasimir (N := N) K g, conformalKPlus (N := N) K g⁆ = 0 := by
  rw [conformalKPlus_eq_add, ring_lie_add, conformalCasimir_comm_conformalK1,
    conformalCasimir_comm_conformalK2, add_zero]
theorem conformalCasimir_comm_conformalKMinus (g : K) :
    ⁅conformalCasimir (N := N) K g, conformalKMinus (N := N) K g⁆ = 0 := by
  rw [conformalKMinus_eq_sub, ring_lie_sub, conformalCasimir_comm_conformalK1,
    conformalCasimir_comm_conformalK2, sub_self]

/-- Angular Calogero Hamiltonian expressed via the conformal Casimir:
`H_\Omega = -4 K^2 - (N/4 - 1) N`. -/
theorem angularCalogeroHam_eq_conformalCasimir (g : ℂ) : angularCalogeroHam (N := N) g =
    -(4 : ℂ) • conformalCasimir ℂ g - (((N : ℂ) / 4 - 1) * (N : ℂ)) • 1 := by
  let K1 := conformalK1 (N := N) ℂ g
  let K2 := conformalK2 (N := N) ℂ g
  let K3 := conformalK3 (N := N) ℂ g
  have hRL : -(mulOp (rSqFun (N := N) ℂ) * ∑ i : Fin N, dunklOp ℂ g i ^ 2) =
      -(4 : ℂ) • (K1 ^ 2 - K3 ^ 2) - (4 : ℂ) • K2 := by
    have hprod : (K1 + K3) * (K1 - K3) = (1 / 4 : ℂ) •
        (mulOp (rSqFun (N := N) ℂ) * ∑ i : Fin N, dunklOp ℂ g i ^ 2) := by
      rw [conformalK1_add_conformalK3, conformalK1_sub_conformalK3, smul_mul_assoc, mul_smul_comm,
        smul_smul, half_mul_half_K]
    have hcomm : (K1 + K3) * (K1 - K3) = K1 ^ 2 - K3 ^ 2 + K2 := by
      have h13 : K3 * K1 = K1 * K3 + K2 := sub_eq_iff_eq_add'.mp
        ((Ring.lie_def K3 K1).symm.trans (conformalK3_comm_conformalK1 g))
      rw [pow_two, pow_two, mul_sub, add_mul, add_mul, h13]; abel
    rw [hcomm] at hprod
    have h4 := congrArg ((4 : ℂ) • ·) hprod
    rw [smul_smul, show (4 : ℂ) * (1 / 4 : ℂ) = 1 by norm_num, one_smul] at h4
    rw [← h4, smul_add, neg_smul (4 : ℂ) (K1 ^ 2 - K3 ^ 2)]; abel
  have hD : radialDerivOp (N := N) ℂ * (radialDerivOp ℂ + ((N : ℂ) - 2) • 1) =
      (4 : ℂ) • K2 ^ 2 + (4 : ℂ) • K2 - (((N : ℂ) / 4 - 1) * (N : ℂ)) • 1 := by
    have hD_eq : radialDerivOp (N := N) ℂ = (-2 : ℂ) • K2 - ((N : ℂ) / 2) • 1 := by
      have h2 : (2 : ℂ) • K2 = -radialDerivOp (N := N) ℂ - ((N : ℂ) / 2) • 1 := by
        have h := congrArg ((2 : ℂ) • ·) (conformalK2_eq_radial (N := N) (K := ℂ) g)
        rw [smul_sub, smul_smul, smul_smul, show (2 : ℂ) * -(1 / 2 : ℂ) = -1 by norm_num,
          show (2 : ℂ) * ((N : ℂ) / 4) = (N : ℂ) / 2 by ring, neg_one_smul] at h
        exact h
      have h3 := congrArg (fun X : ConfigOp N ℂ ↦ -X - ((N : ℂ) / 2) • 1) h2
      rw [show (-2 : ℂ) • K2 = -((2 : ℂ) • K2) from neg_smul 2 K2, h3]; abel
    have hD_rhs : radialDerivOp (N := N) ℂ + ((N : ℂ) - 2) • 1 =
        (-2 : ℂ) • K2 + ((N : ℂ) / 2 - 2) • 1 := by
      rw [hD_eq, sub_eq_add_neg, add_assoc,
        show -(((N : ℂ) / 2) • (1 : ConfigOp N ℂ)) = (-((N : ℂ) / 2)) • 1 from
          (neg_smul _ _).symm,
        ← add_smul, show -((N : ℂ) / 2) + ((N : ℂ) - 2) = (N : ℂ) / 2 - 2 by ring]
    rw [hD_rhs, hD_eq, sub_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
    rw [← pow_two K2, show (-2 : ℂ) * (-2 : ℂ) = 4 by norm_num,
      show ((N : ℂ) / 2 - 2) * (-2 : ℂ) = -(N : ℂ) + 4 by ring,
      show (-2 : ℂ) * ((N : ℂ) / 2) = -(N : ℂ) by ring,
      show ((N : ℂ) / 2 - 2) * ((N : ℂ) / 2) = ((N : ℂ) / 4 - 1) * (N : ℂ) by ring,
      add_smul, neg_smul (N : ℂ)]
    abel
  rw [angularCalogeroHam_eq_radial, op_neg_mul, hRL, hD, conformalCasimir_def]
  simp only [smul_sub, neg_smul]; dsimp only [K1, K2, K3]; abel

theorem comAnnihilOp_comm_conformalKPlus (g : K) :
    ⁅comAnnihilOp (N := N) K g, conformalKPlus (N := N) K g⁆ = comCreateOp K g := by
  rw [comAnnihilOp_def, conformalKPlus_eq_powerSumCreate, comCreateOp_def, ← powerSumAnnihil_one,
    op_smul_lie, op_lie_smul, smul_smul, powerSumAnnihil_one_comm_powerSumCreate
      (by decide : 1 ≤ 2), show 2 - 1 = 1 by decide, powerSumCreate_one, Nat.cast_ofNat,
    smul_smul, mul_assoc, half_mul_two_K, mul_one]

theorem comCreateOp_comm_conformalKMinus (g : K) :
    ⁅comCreateOp (N := N) K g, conformalKMinus (N := N) K g⁆ = -comAnnihilOp K g := by
  rw [comCreateOp_def, conformalKMinus_eq_powerSumAnnihil, powerSumAnnihil_def, comAnnihilOp_def,
    op_smul_lie, op_lie_smul, smul_smul, lie_sum]
  have h1 (i : Fin N) : ⁅∑ j : Fin N, createOp K g j, annihilOp K g i⁆ = -1 := by
    rw [sum_lie]
    simp_rw [← ring_lie_skew _ (annihilOp K g i), annihilOp_comm_createOp]
    rw [Finset.sum_neg_distrib, sum_exchangeMat_row]
  have h2 (i : Fin N) : ⁅∑ j : Fin N, createOp K g j, annihilOp K g i ^ 2⁆ =
      (-2 : K) • annihilOp K g i := by
    rw [pow_two, ring_lie_mul, h1, op_neg_mul, op_mul_neg, one_mul, mul_one,
      neg_smul (2 : K) (annihilOp K g i), two_smul_K, neg_add]
  simp_rw [h2, ← Finset.smul_sum, smul_smul, mul_neg, mul_assoc, half_mul_two_K, mul_one]
  rw [neg_smul (algebraMap ℝ K (Real.sqrt N)⁻¹)]

theorem comAnnihilOp_comm_conformalKMinus (g : K) :
    ⁅comAnnihilOp (N := N) K g, conformalKMinus (N := N) K g⁆ = 0 := by
  rw [comAnnihilOp_def, conformalKMinus_def, op_smul_lie, op_lie_smul, sum_lie]
  simp_rw [lie_sum, sympF_def, ring_lie_mul, annihilOp_comm_annihilOp, zero_mul, mul_zero,
    add_zero, Finset.sum_const_zero, smul_zero]

theorem comCreateOp_comm_conformalKPlus (g : K) :
    ⁅comCreateOp (N := N) K g, conformalKPlus (N := N) K g⁆ = 0 := by
  rw [comCreateOp_def, conformalKPlus_def, op_smul_lie, op_lie_smul, sum_lie]
  simp_rw [lie_sum, sympFPlus_def, ring_lie_mul, createOp_comm_createOp, zero_mul, mul_zero,
    add_zero, Finset.sum_const_zero, smul_zero]

theorem conformalK3_comm_comCreateOp (g : K) :
    ⁅conformalK3 (N := N) K g, comCreateOp (N := N) K g⁆ = (1 / 2 : K) • comCreateOp K g := by
  rw [conformalK3_def, comCreateOp_def, op_smul_lie, op_lie_smul, lie_sum]
  simp_rw [calogeroHam_comm_createOp]

theorem conformalK3_comm_comAnnihilOp (g : K) :
    ⁅conformalK3 (N := N) K g, comAnnihilOp (N := N) K g⁆ = -(1 / 2 : K) • comAnnihilOp K g := by
  rw [conformalK3_def, comAnnihilOp_def, op_smul_lie, op_lie_smul, lie_sum]
  simp_rw [calogeroHam_comm_annihilOp, Finset.sum_neg_distrib, smul_neg]
  exact (neg_smul _ _).symm

end CasimirAndWeyl

end AdjointsAngularMomentumCasimirWeyl

end Papers.arxiv_2306_17677
