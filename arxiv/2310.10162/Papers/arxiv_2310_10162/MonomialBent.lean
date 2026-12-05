module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandr Polujan, Enes Pasalic, Sadmir Kudin, Fengrong Zhang, "Bent functions satisfying the dual
bent condition and permutations with the ($\mathcal{A}_m$) property", arXiv:2310.10162,
https://arxiv.org/abs/2310.10162. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2310.10162/README.md. -/

public import PaperLib.Combinatorics.BooleanFunction.MonomialLinearStructure
public import Papers.arxiv_2310_10162.OutsideMM

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit Bent Functions Outside $\mathcal{M}^{\#}$ from Permutation Monomials

This module formalizes Section 4 of Polujan, Pasalic, Kudin, and Zhang, *Bent functions
satisfying the dual bent condition and permutations with the $(\mathcal{A}_m)$ property*
(`arXiv:2310.10162v1`), inside `namespace Papers.«arxiv-2310.10162»` under standard Lean axioms:

1. **Monomial $(\mathcal{A}_m)$ involutions** (Theorem 4.1,
   [Mesnager 2015]): `Papers.«arxiv-2310.10162».monomialInvolution`,
   `Papers.«arxiv-2310.10162».monomialInvolution_symm`, and
   `Papers.«arxiv-2310.10162».hasAmProperty_monomialInvolution`.
2. **Dual bent condition for monomial Maiorana–McFarland functions**
   (Proposition 4):
   `Papers.«arxiv-2310.10162».isBentZMod2_concat4_monomialInvolution`.
3. **Linear structures of quadratic trace monomials** (Theorem 4.2,
   [Charpin and Kyureghyan 2010, Theorem 5]): paper exports wrapping
   `PaperLib.Combinatorics.BooleanFunction.MonomialLinearStructure` together with the repaired
   biconditional `Papers.«arxiv-2310.10162».trace_monomial_quad_has_nonzero_linearStructure_iff`.
4. **Bent 4-concatenations from nonlinear permutation monomials outside $\mathcal{M}^{\#}$**
   (Theorem 4.3):
   `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_monomialInvolution`, covering both
   `3 ≤ d.popcount` (via repaired Theorem 3.1 and
   `BooleanFunction.trace_monomial_no_nonzero_linearStructure_of_popcount_ge_three`) and
   `d.popcount = 2` (via Theorem 1.2, `BooleanFunction.popcount_eq_two_iff_two_pow_mul_add_one`,
   and bilinear-derivative analysis).

## Main declarations

- `Papers.«arxiv-2310.10162».monomialInvolution`, `monomialInvolution_symm`,
  `hasAmProperty_monomialInvolution`: Theorem 4.1.
- `Papers.«arxiv-2310.10162».isBentZMod2_concat4_monomialInvolution`: Proposition 4.
- `Papers.«arxiv-2310.10162».trace_monomial_quad_linearStructure_iff_pow_eq_one`,
  `trace_monomial_quad_linearSpace_eq_zero_of_not_pow`,
  `trace_monomial_quad_half_no_nonzero_linearStructure`,
  `trace_monomial_quad_linearSpace_eq_mul_subfield`,
  `trace_monomial_quad_has_nonzero_linearStructure_iff`: Theorem 4.2.
- `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_monomialInvolution`: Theorem 4.3.

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex`
(`arXiv:2310.10162v1`):

- Section 4, Theorem 4.1 ([Mesnager 2015]):
  `monomialInvolution`, `hasAmProperty_monomialInvolution`.
- Section 4.1, Proposition 4:
  `isBentZMod2_concat4_monomialInvolution`.
- Section 4.2, Theorem 4.2 ([Charpin and Kyureghyan 2010, Theorem 5]):
  `trace_monomial_quad_*` exports (see `README.md` `## Formalization Notes` and
  `theorem43_counterexample_gf16` in `InversionAndErrata`).
- Section 4.2, Theorem 4.3:
  `not_mem_mmCompletedClass_concat4_monomialInvolution`.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

/-! ### 1. Monomial Involution Permutations and the $(\mathcal{A}_m)$ Property -/

section MonomialInvolution

/-- Monomial involution permutation $\pi(y) = \alpha y^d$ on a finite field $F$ of cardinality
$2^m$ whenever $d^2 \equiv 1 \pmod{2^m - 1}$, $\alpha \ne 0$, and $\alpha^{d+1} = 1$. -/
def monomialInvolution {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ m) {d : ℕ} (hd : d ^ 2 % (2 ^ m - 1) = 1)
    {α : F} (_hα : α ≠ 0) (hαd : α ^ (d + 1) = 1) : Equiv.Perm F := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    have hcard1 : Fintype.card F = 1 := by simpa using hcard
    have := Fintype.one_lt_card (α := F)
    omega
  have hInvol : ∀ y : F, α * (α * y ^ d) ^ d = y := by
    intro y
    rw [mul_pow, ← mul_assoc, ← pow_succ', hαd, one_mul, ← pow_mul, ← sq]
    by_cases hy0 : y = 0
    · subst hy0
      have hd2_pos : d ^ 2 ≠ 0 := by
        intro h0; rw [h0, Nat.zero_mod] at hd; omega
      exact zero_pow hd2_pos
    · have hy_pow : y ^ (2 ^ m - 1) = 1 := by
        rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one y hy0
      have hdiv := Nat.div_add_mod (d ^ 2) (2 ^ m - 1)
      rw [hd] at hdiv
      rw [← hdiv, pow_add, pow_mul, hy_pow, one_pow, one_mul, pow_one]
  exact
    { toFun := fun y ↦ α * y ^ d
      invFun := fun y ↦ α * y ^ d
      left_inv := hInvol
      right_inv := hInvol }

@[simp, grind =]
lemma monomialInvolution_apply {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ m) {d : ℕ} (hd : d ^ 2 % (2 ^ m - 1) = 1)
    {α : F} (hα : α ≠ 0) (hαd : α ^ (d + 1) = 1) (y : F) :
    monomialInvolution hcard hd hα hαd y = α * y ^ d := by rfl

@[simp, grind =]
lemma monomialInvolution_symm {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ m) {d : ℕ} (hd : d ^ 2 % (2 ^ m - 1) = 1)
    {α : F} (hα : α ≠ 0) (hαd : α ^ (d + 1) = 1) :
    (monomialInvolution hcard hd hα hαd).symm = monomialInvolution hcard hd hα hαd := by rfl

/-- If $F$ is a finite field of cardinality $2^m$ ($m \ge 3$), $d^2 \equiv 1 \pmod{2^m - 1}$, and
$\alpha_1, \alpha_2, \alpha_3 \in F^\times$ satisfy $\alpha_i^{d+1} = 1$ ($i = 1, 2, 3$) and
$\alpha_4^{d+1} = 1$ with $\alpha_4 = \alpha_1 + \alpha_2 + \alpha_3 \ne 0$, then the monomial
involutions $\pi_i(y) = \alpha_i y^d$ ($i = 1, 2, 3$) satisfy the $(\mathcal{A}_m)$ property,
with $\pi_4(y) = \alpha_4 y^d$ also an involution. -/
theorem hasAmProperty_monomialInvolution {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ m) {d : ℕ} (hd : d ^ 2 % (2 ^ m - 1) = 1)
    {α₁ α₂ α₃ : F} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hα₃ : α₃ ≠ 0)
    (hα₄ : α₁ + α₂ + α₃ ≠ 0)
    (hα₁d : α₁ ^ (d + 1) = 1) (hα₂d : α₂ ^ (d + 1) = 1)
    (hα₃d : α₃ ^ (d + 1) = 1) (hα₄d : (α₁ + α₂ + α₃) ^ (d + 1) = 1) :
    HasAmProperty (monomialInvolution hcard hd hα₁ hα₁d)
      (monomialInvolution hcard hd hα₂ hα₂d)
      (monomialInvolution hcard hd hα₃ hα₃d) := by
  refine ⟨monomialInvolution hcard hd hα₄ hα₄d, fun y ↦ ?_, fun x ↦ ?_⟩
  · simp only [monomialInvolution_apply]; ring
  · simp only [monomialInvolution_symm, monomialInvolution_apply]; ring

end MonomialInvolution

/-! ### 2. Concatenating Maiorana–McFarland Functions from Monomial Involutions -/

section MonomialConcat

/-- For monomial involutions $\pi_i(y) = \alpha_i y^d$ ($i = 1, 2, 3, 4$,
$\alpha_4 = \alpha_1 + \alpha_2 + \alpha_3$) on $F \cong \mathbb{F}_{2^m}$, any permutation
$\sigma$ of $\{1, 2, 3, 4\}$ (encoded via `Equiv.Perm (Fin 4)` acting on the quadruple
$(\alpha_1, \alpha_2, \alpha_3, \alpha_4)$), and any $k \in \mathbb{N}$, defining
$\beta_1 = \alpha_{\sigma(1)} / \alpha_1^k$, $\beta_2 = \alpha_{\sigma(2)} / \alpha_2^k$,
$\beta_3 = \alpha_{\sigma(3)} / \alpha_3^k$, $\beta_4 = \alpha_{\sigma(0)} / \alpha_4^k$,
$h_i(y) = \mathrm{Tr}(\beta_i y^k)$ ($i = 1, 2, 3$), and $h_4(y) = \mathrm{Tr}(\beta_4 y^k) + 1$
satisfies $\sum_{i=1}^4 h_i(\pi_i^{-1}(y)) = 1$ for all $y \in F$, so the 4-concatenation
$f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in \mathcal{B}_{2m+2}$ is bent. -/
theorem isBentZMod2_concat4_monomialInvolution {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (hcard : Fintype.card F = 2 ^ m) {d : ℕ} (hd : d ^ 2 % (2 ^ m - 1) = 1)
    {α₁ α₂ α₃ : F} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hα₃ : α₃ ≠ 0)
    (hα₄ : α₁ + α₂ + α₃ ≠ 0)
    (hα₁d : α₁ ^ (d + 1) = 1) (hα₂d : α₂ ^ (d + 1) = 1)
    (hα₃d : α₃ ^ (d + 1) = 1) (hα₄d : (α₁ + α₂ + α₃) ^ (d + 1) = 1)
    (σ : Equiv.Perm (Fin 4)) (k : ℕ) :
    let α : Fin 4 → F := ![α₁, α₂, α₃, α₁ + α₂ + α₃]
    let π₁ := monomialInvolution hcard hd hα₁ hα₁d
    let π₂ := monomialInvolution hcard hd hα₂ hα₂d
    let π₃ := monomialInvolution hcard hd hα₃ hα₃d
    let π₄ := monomialInvolution hcard hd hα₄ hα₄d
    let h₁ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 1) / α₁ ^ k) * y ^ k)
    let h₂ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 2) / α₂ ^ k) * y ^ k)
    let h₃ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 3) / α₃ ^ k) * y ^ k)
    let h₄ : F → ZMod 2 :=
      fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 0) / (α₁ + α₂ + α₃) ^ k) * y ^ k) + 1
    (∀ y : F, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (π₄.symm y) = 1) ∧
      IsBentZMod2 (n := 2 * (m + 1))
        (concat4 (maioranaMcFarlandField B π₁ h₁) (maioranaMcFarlandField B π₂ h₂)
          (maioranaMcFarlandField B π₃ h₃) (maioranaMcFarlandField B π₄ h₄)) := by
  dsimp only
  set α : Fin 4 → F := ![α₁, α₂, α₃, α₁ + α₂ + α₃]
  set π₁ := monomialInvolution hcard hd hα₁ hα₁d
  set π₂ := monomialInvolution hcard hd hα₂ hα₂d
  set π₃ := monomialInvolution hcard hd hα₃ hα₃d
  set π₄ := monomialInvolution hcard hd hα₄ hα₄d
  set h₁ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 1) / α₁ ^ k) * y ^ k)
  set h₂ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 2) / α₂ ^ k) * y ^ k)
  set h₃ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 3) / α₃ ^ k) * y ^ k)
  set h₄ : F → ZMod 2 :=
    fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 0) / (α₁ + α₂ + α₃) ^ k) * y ^ k) + 1
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hsum_α : ∑ i : Fin 4, α (σ i) = 0 := by
    rw [Equiv.sum_comp σ α, Fin.sum_univ_four]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h' : ∀ a b c : F, a + b + c + (a + b + c) = (a + a) + (b + b) + (c + c) :=
      fun _ _ _ ↦ by ring
    rw [h']
    simp [CharTwo.add_self_eq_zero]
  have hsum_h : ∀ y : F,
      h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (π₄.symm y) = 1 := by
    intro y
    have hterm : ∀ (c a : F), a ≠ 0 → (c / a ^ k) * (a * y ^ d) ^ k = c * (y ^ d) ^ k :=
      fun c a ha ↦ by rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k ha)]
    simp only [h₁, h₂, h₃, h₄, π₁, π₂, π₃, π₄, monomialInvolution_symm,
      monomialInvolution_apply]
    rw [hterm _ α₁ hα₁, hterm _ α₂ hα₂, hterm _ α₃ hα₃, hterm _ _ hα₄]
    have hre : ∀ (p₁ p₂ p₃ p₄ : ZMod 2), p₁ + p₂ + p₃ + (p₄ + 1) = (p₄ + p₁ + p₂ + p₃) + 1 :=
      fun _ _ _ _ ↦ by ring
    rw [hre, ← map_add, ← map_add, ← map_add]
    have hfac :
        α (σ 0) * (y ^ d) ^ k + α (σ 1) * (y ^ d) ^ k + α (σ 2) * (y ^ d) ^ k +
            α (σ 3) * (y ^ d) ^ k = (∑ i : Fin 4, α (σ i)) * (y ^ d) ^ k := by
      rw [Fin.sum_univ_four]; ring
    rw [hfac, hsum_α, zero_mul, map_zero, zero_add]
  refine ⟨hsum_h, ?_⟩
  have hAm := hasAmProperty_monomialInvolution hcard hd hα₁ hα₂ hα₃ hα₄ hα₁d hα₂d hα₃d hα₄d
  have hpi4_eq : hAm.pi4 = π₄ := by
    ext y; rw [hAm.pi4_apply]; simp only [π₄, monomialInvolution_apply]; ring
  let s : F → ZMod 2 := h₁ + h₂ + h₃ + h₄
  have hs_eq : h₁ + h₂ + h₃ + s = h₄ := by
    ext y; simp only [s, Pi.add_apply]
    linear_combination (h₁ y + h₂ y + h₃ y) * (by decide : (2 : ZMod 2) = 0)
  have hres := isBentZMod2_concat4_maioranaMcFarlandField_of_sum_eq_one B hAm h₁ h₂ h₃ s
    (fun x ↦ by rw [hs_eq, hpi4_eq]; exact hsum_h x)
  dsimp only at hres
  have hf4_eq :
      (fun z ↦ maioranaMcFarlandField B π₁ h₁ z + maioranaMcFarlandField B π₂ h₂ z +
          maioranaMcFarlandField B π₃ h₃ z +
          s (B.equivFun.symm ((equalBlockEquiv m).symm z).2)) =
        maioranaMcFarlandField B π₄ h₄ := by
    ext z
    set x := B.equivFun.symm ((equalBlockEquiv m).symm z).1
    set y := B.equivFun.symm ((equalBlockEquiv m).symm z).2
    have hs_y : h₁ y + h₂ y + h₃ y + s y = h₄ y := by
      simpa only [Pi.add_apply] using congrFun hs_eq y
    simp only [maioranaMcFarlandField_def, π₁, π₂, π₃, π₄, monomialInvolution_apply]
    rw [← hs_y, show x * ((α₁ + α₂ + α₃) * y ^ d) =
        x * (α₁ * y ^ d) + x * (α₂ * y ^ d) + x * (α₃ * y ^ d) by ring, map_add, map_add]
    ring
  rw [← hf4_eq]
  exact hres.2.2

end MonomialConcat

/-! ### 3. Linear Structures of Quadratic Trace Monomials (Theorem 4.2) -/

section MonomialQuadLinearStructure

/-- Algebraic root criterion for nonzero linear structures of quadratic trace monomials
(Theorem 4.2, [Charpin and Kyureghyan 2010, Theorem 5]): for
$s = 2^j (2^i + 1)$ with $j < m$ and $\delta, \alpha \ne 0$ over a finite field $F$ of cardinality
$2^m$, $\alpha$ is a nonzero linear structure of
$x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ if and only if
$(\delta^{2^{m-j}} \alpha^{2^i + 1})^{2^i - 1} + 1 = 0$. -/
theorem trace_monomial_quad_linearStructure_iff_pow_eq_one {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hjm : j < m)
    {δ : F} (hδ : δ ≠ 0) {α : F} (hα : α ≠ 0) :
    IsLinearStructure (fun x : F ↦
        Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1)))) α ↔
      (δ ^ (2 ^ (m - j)) * α ^ (2 ^ i + 1)) ^ (2 ^ i - 1) + 1 = 0 := by
  rw [isLinearStructure_iff, and_iff_right hα, isConstDerivDir_iff]
  simp_rw [firstDeriv_apply]
  exact BooleanFunction.trace_monomial_quad_linearStructure_iff_pow_eq_one hcard hjm hδ hα

/-- Non-power obstruction for quadratic trace monomials (Theorem 4.2,
[Charpin and Kyureghyan 2010, Theorem 5]): if $s = 2^j (2^i + 1)$ with $1 \le i$, $j < m$, and
$\delta \ne 0$ is not a $(2^i + 1)$-th power in $F$, then the linear space $\Lambda$ of
$x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ equals $\{0\}$. -/
theorem trace_monomial_quad_linearSpace_eq_zero_of_not_pow {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hi0 : 1 ≤ i) (hjm : j < m)
    {δ : F} (hδ : δ ≠ 0) (hnotpow : ¬ ∃ β : F, δ = β ^ (2 ^ i + 1)) :
    HasNoNonzeroLinearStructures
      (fun x : F ↦ Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1)))) := by
  rw [hasNoNonzeroLinearStructures_iff]
  intro α hα0 hCD
  rw [isConstDerivDir_iff] at hCD
  simp_rw [firstDeriv_apply] at hCD
  exact BooleanFunction.trace_monomial_quad_linearSpace_eq_zero_of_not_pow
    hcard hi0 hjm hδ hnotpow hα0 hCD

/-- Half-degree obstruction for quadratic trace monomials (Theorem 4.2,
[Charpin and Kyureghyan 2010, Theorem 5]): when $s = 2^j (2^i + 1)$ with $2i = m$ and $j < m$,
any nonzero trace monomial $x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ has linear
space $\Lambda = \{0\}$. -/
theorem trace_monomial_quad_half_no_nonzero_linearStructure {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hi : 2 * i = m) (hjm : j < m)
    {δ : F} (hnonzero : ∃ x : F, Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1))) ≠ 0) :
    HasNoNonzeroLinearStructures
      (fun x : F ↦ Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1)))) := by
  rw [hasNoNonzeroLinearStructures_iff]
  intro α hα0 hCD
  rw [isConstDerivDir_iff] at hCD
  simp_rw [firstDeriv_apply] at hCD
  exact BooleanFunction.trace_monomial_quad_half_no_nonzero_linearStructure
    hcard hi hjm hnonzero hα0 hCD

/-- Power-coset linear-space formula for quadratic trace monomials
(Theorem 4.2, [Charpin and Kyureghyan 2010, Theorem 5]): when
$\delta = \beta^{2^j (2^i + 1)}$ with $\beta \ne 0$ and $j < m$, $\alpha \in F$ belongs to the
linear space $\Lambda$ of $x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^{2^j (2^i + 1)})$
(`IsConstDerivDir`, including $\alpha = 0$) if and only if $\beta \alpha \in \mathbb{F}_{2^\sigma}$,
i.e., $(\beta \alpha)^{2^\sigma} = \beta \alpha$ where $\sigma = \gcd(m, 2i)$. -/
theorem trace_monomial_quad_linearSpace_eq_mul_subfield {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hjm : j < m)
    {β : F} (hβ : β ≠ 0) (α : F) :
    IsConstDerivDir (fun x : F ↦
        Algebra.trace (ZMod 2) F
          (β ^ (2 ^ j * (2 ^ i + 1)) * x ^ (2 ^ j * (2 ^ i + 1)))) α ↔
      (β * α) ^ (2 ^ Nat.gcd m (2 * i)) = β * α := by
  rw [isConstDerivDir_iff]
  simp_rw [firstDeriv_apply]
  exact BooleanFunction.trace_monomial_quad_linearSpace_eq_mul_subfield hcard hjm hβ α

/-- Repaired biconditional characterization of nonzero linear structures for quadratic trace
monomials (Theorem 4.2, [Charpin and Kyureghyan 2010, Theorem 5]): for
$s = 2^j (2^i + 1)$ with $1 \le i$ and $j < m$, a nonzero trace monomial
$f(x) = \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ over $|F| = 2^m$ admits a nonzero linear
structure if and only if $2i \ne m$ and $\delta$ is a $(2^i + 1)$-th power in $F$.

The first sentence of Theorem 4.2 omits the $(2^i + 1)$-th power condition
on $\delta$, which is needed whenever $\delta$ is a non-$(2^i + 1)$-th power (see `README.md`
`## Formalization Notes` and `theorem43_counterexample_gf16` in `InversionAndErrata`). -/
theorem trace_monomial_quad_has_nonzero_linearStructure_iff {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hi1 : 1 ≤ i) (hjm : j < m)
    {δ : F} (hnonzero : ∃ x : F, Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1))) ≠ 0) :
    (∃ α : F, IsLinearStructure
        (fun x : F ↦ Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1)))) α) ↔
      2 * i ≠ m ∧ ∃ β : F, δ = β ^ (2 ^ i + 1) := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    rcases hnonzero with ⟨x, hx⟩
    simp at hx
  constructor
  · rintro ⟨α, hα, hCD⟩
    refine ⟨fun h2i ↦ hasNoNonzeroLinearStructures_iff.mp
      (Papers.arxiv_2310_10162.trace_monomial_quad_half_no_nonzero_linearStructure
        hcard h2i hjm hnonzero) α hα hCD, ?_⟩
    by_contra hnotpow
    exact hasNoNonzeroLinearStructures_iff.mp
      (Papers.arxiv_2310_10162.trace_monomial_quad_linearSpace_eq_zero_of_not_pow
        hcard hi1 hjm hδ hnotpow) α hα hCD
  · rintro ⟨_, β, hβ⟩
    have hfrob_m : β ^ (2 ^ m) = β := by rw [← hcard]; exact FiniteField.pow_card β
    set γ : F := β ^ (2 ^ (m - j))
    have hδγ : δ = γ ^ (2 ^ j * (2 ^ i + 1)) := by
      dsimp only [γ]
      rw [← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjm.le, pow_mul, hfrob_m, hβ]
    have hγ0 : γ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (mul_ne_zero (Nat.two_pow_pos j).ne' (Nat.succ_ne_zero _))] at hδγ
      exact hδ hδγ
    refine ⟨γ⁻¹, inv_ne_zero hγ0, ?_⟩
    rw [hδγ, Papers.arxiv_2310_10162.trace_monomial_quad_linearSpace_eq_mul_subfield
      hcard hjm hγ0 γ⁻¹, mul_inv_cancel₀ hγ0, one_pow]

end MonomialQuadLinearStructure

/-! ### 4. Nonlinear Monomial Bent 4-Concatenations Outside $\mathcal{M}^{\#}$ -/

section OutsideMMMonomial

private lemma trace_monomial_nonzero {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m)
    {d : ℕ} (hd : d ^ 2 % (2 ^ m - 1) = 1) {c : F} (hc : c ≠ 0) :
    ∃ x : F, Algebra.trace (ZMod 2) F (c * x ^ d) ≠ 0 := by
  have hm_pos : 0 < m := by
    by_contra hm0; have hm0' : m = 0 := by omega
    subst hm0'
    have h1 : Fintype.card F = 1 := by simpa using hcard
    have := Fintype.one_lt_card (α := F); omega
  have hsurj : Function.Surjective (fun x : F ↦ x ^ d) := by
    intro y
    refine ⟨y ^ d, ?_⟩
    dsimp only
    rw [← pow_mul, ← sq]
    by_cases hy0 : y = 0
    · subst hy0
      have hd2_pos : d ^ 2 ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hd; omega
      exact zero_pow hd2_pos
    · have hy_pow : y ^ (2 ^ m - 1) = 1 := by
        rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one y hy0
      have hdiv := Nat.div_add_mod (d ^ 2) (2 ^ m - 1)
      rw [hd] at hdiv
      rw [← hdiv, pow_add, pow_mul, hy_pow, one_pow, one_mul, pow_one]
  obtain ⟨y, hy⟩ := trace_zmod2_nondegenerate hc
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, hy⟩

private lemma quad_pow_add_expand {F : Type*} [Field F] [CharP F 2] (j i : ℕ) (y w : F) :
    (y + w) ^ (2 ^ j * (2 ^ i + 1)) =
      y ^ (2 ^ j * (2 ^ i + 1)) + w ^ (2 ^ j * (2 ^ i + 1)) +
        y ^ (2 ^ (j + i)) * w ^ (2 ^ j) + y ^ (2 ^ j) * w ^ (2 ^ (j + i)) := by
  have h1 : (y ^ (2 ^ j)) ^ (2 ^ i) = y ^ (2 ^ (j + i)) := by rw [← pow_mul, ← pow_add]
  have h2 : (w ^ (2 ^ j)) ^ (2 ^ i) = w ^ (2 ^ (j + i)) := by rw [← pow_mul, ← pow_add]
  have h3 : (y ^ (2 ^ j) + w ^ (2 ^ j)) ^ (2 ^ i + 1) =
      ((y ^ (2 ^ j)) ^ (2 ^ i) + (w ^ (2 ^ j)) ^ (2 ^ i)) * (y ^ (2 ^ j) + w ^ (2 ^ j)) := by
    rw [pow_succ, add_pow_char_pow _ _ 2 i]
  have h4 : y ^ (2 ^ j * (2 ^ i + 1)) = y ^ (2 ^ (j + i)) * y ^ (2 ^ j) := by
    rw [mul_add, mul_one, ← pow_add 2 j i, pow_add]
  have h5 : w ^ (2 ^ j * (2 ^ i + 1)) = w ^ (2 ^ (j + i)) * w ^ (2 ^ j) := by
    rw [mul_add, mul_one, ← pow_add 2 j i, pow_add]
  rw [pow_mul, add_pow_char_pow y w 2 j, h3, h1, h2, h4, h5]
  ring

private lemma quad_deriv_x_diff {m : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [CharP F 2] (B : Module.Basis (Fin m) (ZMod 2) F) (hcard : Fintype.card F = 2 ^ m)
    {j i : ℕ} (hdsq : (2 ^ j * (2 ^ i + 1)) ^ 2 % (2 ^ m - 1) = 1)
    {c : F} (hc : c ≠ 0) (hcd : c ^ (2 ^ j * (2 ^ i + 1) + 1) = 1)
    (g : F → ZMod 2) (u : Fin (2 * m) → ZMod 2) (x x₀ y₀ : F) :
    let u₂ : F := B.equivFun.symm ((equalBlockEquiv m).symm u).2
    firstDeriv u (maioranaMcFarlandField B (monomialInvolution hcard hdsq hc hcd) g)
        (equalBlockEquiv m (B.equivFun (x₀ + x), B.equivFun y₀)) +
      firstDeriv u (maioranaMcFarlandField B (monomialInvolution hcard hdsq hc hcd) g)
        (equalBlockEquiv m (B.equivFun x₀, B.equivFun y₀)) =
      Algebra.trace (ZMod 2) F (x * (c * (u₂ ^ (2 ^ j * (2 ^ i + 1)) +
        y₀ ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) + y₀ ^ (2 ^ j) * u₂ ^ (2 ^ (j + i))))) := by
  dsimp only
  set u₁ : F := B.equivFun.symm ((equalBlockEquiv m).symm u).1
  set u₂ : F := B.equivFun.symm ((equalBlockEquiv m).symm u).2
  have h2z : (2 : ZMod 2) = 0 := rfl
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  set d := 2 ^ j * (2 ^ i + 1)
  simp only [firstDeriv_apply, maioranaMcFarlandField_def, monomialInvolution_apply,
    map_add, LinearEquiv.symm_apply_apply, Prod.fst_add, Prod.snd_add]
  have harg :
      (x₀ + x + u₁) * (c * (y₀ + u₂) ^ d) + (x₀ + x) * (c * y₀ ^ d) +
        ((x₀ + u₁) * (c * (y₀ + u₂) ^ d) + x₀ * (c * y₀ ^ d)) =
      x * (c * (u₂ ^ d + y₀ ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) +
        y₀ ^ (2 ^ j) * u₂ ^ (2 ^ (j + i)))) := by
    rw [show d = 2 ^ j * (2 ^ i + 1) from rfl, quad_pow_add_expand j i y₀ u₂]
    linear_combination ((x₀ + u₁) * (c * (y₀ ^ d + u₂ ^ d +
      y₀ ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) + y₀ ^ (2 ^ j) * u₂ ^ (2 ^ (j + i)))) +
      (x₀ + x) * (c * y₀ ^ d)) * h2F
  have htr := congrArg (Algebra.trace (ZMod 2) F) harg
  simp only [map_add] at htr
  change (Algebra.trace (ZMod 2) F ((x₀ + x + u₁) * (c * (y₀ + u₂) ^ d)) + g (y₀ + u₂) +
      (Algebra.trace (ZMod 2) F ((x₀ + x) * (c * y₀ ^ d)) + g y₀)) +
    (Algebra.trace (ZMod 2) F ((x₀ + u₁) * (c * (y₀ + u₂) ^ d)) + g (y₀ + u₂) +
      (Algebra.trace (ZMod 2) F (x₀ * (c * y₀ ^ d)) + g y₀)) = _
  linear_combination htr + (g (y₀ + u₂) + g y₀) * h2z

private lemma quad_pair_cross_deriv_ne_zero {m : ℕ} (hm : 3 ≤ m)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (B : Module.Basis (Fin m) (ZMod 2) F) (hcard : Fintype.card F = 2 ^ m)
    {j i : ℕ} (hi1 : 1 ≤ i) (hji : j + i < m)
    (hdsq : (2 ^ j * (2 ^ i + 1)) ^ 2 % (2 ^ m - 1) = 1)
    (hP1_one : HasPropertyP1 (fun y : F ↦ y ^ (2 ^ j * (2 ^ i + 1))))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (had : a ^ (2 ^ j * (2 ^ i + 1) + 1) = 1) (hbd : b ^ (2 ^ j * (2 ^ i + 1) + 1) = 1)
    (g₁ g₂ : F → ZMod 2) (u v : Fin (2 * m) → ZMod 2) (hu0 : u ≠ 0) :
    ∃ z : Fin (2 * m) → ZMod 2,
      firstDeriv u (maioranaMcFarlandField B (monomialInvolution hcard hdsq ha had) g₁) z +
      firstDeriv u (maioranaMcFarlandField B (monomialInvolution hcard hdsq hb hbd) g₂)
        (z + v) ≠ 0 := by
  have h2z : (2 : ZMod 2) = 0 := rfl
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hne_add : ∀ {p q : F}, p ≠ q → p + q ≠ 0 :=
    fun hpq h0 ↦ hpq (CharTwo.add_eq_zero.mp h0)
  set u₁ : F := B.equivFun.symm ((equalBlockEquiv m).symm u).1
  set u₂ : F := B.equivFun.symm ((equalBlockEquiv m).symm u).2
  set v₁ : F := B.equivFun.symm ((equalBlockEquiv m).symm v).1
  set v₂ : F := B.equivFun.symm ((equalBlockEquiv m).symm v).2
  by_cases hu₂ : u₂ = 0
  · -- Subcase A: u₂ = 0, so u₁ ≠ 0.
    have hu₁ : u₁ ≠ 0 := by
      intro h1; apply hu0; apply (equalBlockEquiv m).symm.injective
      rw [map_zero]
      refine Prod.ext ?_ ?_
      · have := congrArg B.equivFun h1; rwa [LinearEquiv.apply_symm_apply, map_zero] at this
      · have := congrArg B.equivFun hu₂; rwa [LinearEquiv.apply_symm_apply, map_zero] at this
    by_contra! hall0
    have heval_zero : ∀ y : F,
        Algebra.trace (ZMod 2) F (u₁ * a * y ^ (2 ^ j * (2 ^ i + 1))) +
          Algebra.trace (ZMod 2) F (u₁ * b * (y + v₂) ^ (2 ^ j * (2 ^ i + 1))) = 0 := by
      intro y
      have h0 := hall0 (equalBlockEquiv m (0, B.equivFun y))
      simp only [firstDeriv_apply, maioranaMcFarlandField_def, monomialInvolution_apply,
        map_add, LinearEquiv.symm_apply_apply, Prod.fst_add, Prod.snd_add, zero_add] at h0
      have hu₂_zero : ((equalBlockEquiv m).symm u).2 = 0 := by
        have := congrArg B.equivFun hu₂
        rwa [LinearEquiv.apply_symm_apply, map_zero] at this
      simp only [hu₂_zero, add_zero, map_zero, zero_mul, zero_add] at h0
      have h1 :
          (Algebra.trace (ZMod 2) F (u₁ * (a * y ^ (2 ^ j * (2 ^ i + 1)))) + g₁ y + g₁ y) +
          (Algebra.trace (ZMod 2) F ((v₁ + u₁) * (b * (y + v₂) ^ (2 ^ j * (2 ^ i + 1)))) +
              g₂ (y + v₂) +
            (Algebra.trace (ZMod 2) F (v₁ * (b * (y + v₂) ^ (2 ^ j * (2 ^ i + 1)))) +
              g₂ (y + v₂))) = 0 := by
        simpa only [u₁, v₁, v₂] using h0
      rw [add_mul, map_add] at h1
      simpa only [mul_assoc] using (show _ = (0 : ZMod 2) by
        linear_combination h1 - (g₁ y + g₂ (y + v₂) +
          Algebra.trace (ZMod 2) F (v₁ * (b * (y + v₂) ^ (2 ^ j * (2 ^ i + 1))))) * h2z)
    set δ : F := u₁ * (a + b)
    have hδ : δ ≠ 0 := mul_ne_zero hu₁ (hne_add hab)
    have hall_LS : ∀ w : F, ∃ c : ZMod 2, ∀ y : F,
        Algebra.trace (ZMod 2) F (δ * (y + w) ^ (2 ^ j * (2 ^ i + 1))) +
          Algebra.trace (ZMod 2) F (δ * y ^ (2 ^ j * (2 ^ i + 1))) = c := by
      intro w
      have haff : ∀ y : F,
          Algebra.trace (ZMod 2) F (δ * y ^ (2 ^ j * (2 ^ i + 1))) =
            Algebra.trace (ZMod 2) F (u₁ * b * v₂ ^ (2 ^ j * (2 ^ i + 1))) +
            Algebra.trace (ZMod 2) F (u₁ * b * (y ^ (2 ^ (j + i)) * v₂ ^ (2 ^ j) +
              y ^ (2 ^ j) * v₂ ^ (2 ^ (j + i)))) := by
        intro y
        have h0 := heval_zero y
        rw [quad_pow_add_expand j i y v₂] at h0
        have hsum :
            u₁ * a * y ^ (2 ^ j * (2 ^ i + 1)) +
              u₁ * b * (y ^ (2 ^ j * (2 ^ i + 1)) + v₂ ^ (2 ^ j * (2 ^ i + 1)) +
                y ^ (2 ^ (j + i)) * v₂ ^ (2 ^ j) + y ^ (2 ^ j) * v₂ ^ (2 ^ (j + i))) =
              δ * y ^ (2 ^ j * (2 ^ i + 1)) +
              (u₁ * b * v₂ ^ (2 ^ j * (2 ^ i + 1)) +
                u₁ * b * (y ^ (2 ^ (j + i)) * v₂ ^ (2 ^ j) +
                  y ^ (2 ^ j) * v₂ ^ (2 ^ (j + i)))) := by
          dsimp only [δ]; ring
        rw [← map_add, hsum, map_add, map_add] at h0
        linear_combination h0 - (Algebra.trace (ZMod 2) F (u₁ * b * v₂ ^ (2 ^ j * (2 ^ i + 1))) +
          Algebra.trace (ZMod 2) F (u₁ * b * (y ^ (2 ^ (j + i)) * v₂ ^ (2 ^ j) +
            y ^ (2 ^ j) * v₂ ^ (2 ^ (j + i))))) * h2z
      refine ⟨Algebra.trace (ZMod 2) F (u₁ * b * (w ^ (2 ^ (j + i)) * v₂ ^ (2 ^ j) +
          w ^ (2 ^ j) * v₂ ^ (2 ^ (j + i)))), fun y ↦ ?_⟩
      rw [haff (y + w), haff y, add_pow_char_pow y w 2 (j + i), add_pow_char_pow y w 2 j]
      have hlin :
          Algebra.trace (ZMod 2) F (u₁ * b * ((y ^ (2 ^ (j + i)) + w ^ (2 ^ (j + i))) *
              v₂ ^ (2 ^ j) + (y ^ (2 ^ j) + w ^ (2 ^ j)) * v₂ ^ (2 ^ (j + i)))) =
            Algebra.trace (ZMod 2) F (u₁ * b * (y ^ (2 ^ (j + i)) * v₂ ^ (2 ^ j) +
              y ^ (2 ^ j) * v₂ ^ (2 ^ (j + i)))) +
            Algebra.trace (ZMod 2) F (u₁ * b * (w ^ (2 ^ (j + i)) * v₂ ^ (2 ^ j) +
              w ^ (2 ^ j) * v₂ ^ (2 ^ (j + i)))) := by
        rw [← map_add]; congr 1; ring
      linear_combination hlin + (Algebra.trace (ZMod 2) F (u₁ * b * v₂ ^ (2 ^ j * (2 ^ i + 1))) +
        Algebra.trace (ZMod 2) F (u₁ * b * (y ^ (2 ^ (j + i)) * v₂ ^ (2 ^ j) +
          y ^ (2 ^ j) * v₂ ^ (2 ^ (j + i))))) * h2z
    have hjm : j < m := by omega
    by_cases h2i : 2 * i = m
    · exact BooleanFunction.trace_monomial_quad_half_no_nonzero_linearStructure hcard h2i hjm
        (trace_monomial_nonzero hcard hdsq hδ) one_ne_zero (hall_LS 1)
    · by_cases hpow : ∃ β : F, δ = β ^ (2 ^ j * (2 ^ i + 1))
      · rcases hpow with ⟨β, hβeq⟩
        have hβ0 : β ≠ 0 := by
          rintro rfl; rw [zero_pow (by positivity)] at hβeq; exact hδ hβeq
        have hσ_lt : Nat.gcd m (2 * i) < m := by
          have hle : Nat.gcd m (2 * i) ≤ m := Nat.gcd_le_left _ (by omega)
          by_contra! hge
          have heq : Nat.gcd m (2 * i) = m := le_antisymm hle hge
          have hdvd : m ∣ 2 * i := heq ▸ Nat.gcd_dvd_right m (2 * i)
          rcases hdvd with ⟨q, hq⟩
          have hq_pos : 0 < q := by
            by_contra h0; have : q = 0 := by omega
            rw [this, mul_zero] at hq; omega
          have hq_lt2 : q < 2 := by
            by_contra h2; have : 2 ≤ q := by omega
            have : 2 * m ≤ m * q := by nlinarith
            omega
          have hq1 : q = 1 := by omega
          rw [hq1, mul_one] at hq
          exact h2i hq
        have hall_roots : ∀ z : F, z ^ (2 ^ Nat.gcd m (2 * i)) = z := by
          intro z
          have hLS := hall_LS (β⁻¹ * z)
          rw [hβeq] at hLS
          have h1 := (BooleanFunction.trace_monomial_quad_linearSpace_eq_mul_subfield
            hcard hjm hβ0 (β⁻¹ * z)).mp hLS
          simpa [← mul_assoc, mul_inv_cancel₀ hβ0] using h1
        let σ := Nat.gcd m (2 * i)
        let P : Polynomial F := Polynomial.X ^ (2 ^ σ) - Polynomial.X
        have hgt1 : 1 < 2 ^ σ := by
          have hpos : 1 ≤ σ := Nat.pos_of_ne_zero (by
            intro h0; have := Nat.gcd_eq_zero_iff.mp h0; omega)
          have : 2 ^ 1 ≤ 2 ^ σ := Nat.pow_le_pow_right (by decide) hpos
          omega
        have hP_ne : P ≠ 0 := by
          intro hP0
          have hlc := congrArg (fun Q : Polynomial F ↦ Q.coeff (2 ^ σ)) hP0
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_zero, ↓reduceIte] at hlc
          have hne : (1 : ℕ) ≠ 2 ^ σ := by omega
          simp only [hne, ↓reduceIte, sub_zero] at hlc
          exact one_ne_zero hlc
        have hP_natDeg : P.natDegree ≤ 2 ^ σ := by
          calc P.natDegree
              ≤ max (Polynomial.X ^ (2 ^ σ) : Polynomial F).natDegree
                  (Polynomial.X : Polynomial F).natDegree := Polynomial.natDegree_sub_le _ _
            _ ≤ max (2 ^ σ) 1 := by
                exact max_le_max (Polynomial.natDegree_X_pow_le _) Polynomial.natDegree_X_le
            _ = 2 ^ σ := max_eq_left hgt1.le
        have hsub : (Finset.univ : Finset F).val ⊆ P.roots := by
          intro z _
          rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
          exact hall_roots z
        have hcard_le : Fintype.card F ≤ P.natDegree := by
          calc Fintype.card F = (Finset.univ : Finset F).val.card := rfl
            _ ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
            _ ≤ P.natDegree := Polynomial.card_roots' P
        have hlt_pow : 2 ^ σ < 2 ^ m := Nat.pow_lt_pow_right (by decide) hσ_lt
        omega
      · have hnotpow : ¬ ∃ β : F, δ = β ^ (2 ^ i + 1) := by
          rintro ⟨β, hβ⟩
          apply hpow
          refine ⟨β ^ (2 ^ (m - j)), ?_⟩
          have hexp : 2 ^ (m - j) * (2 ^ j * (2 ^ i + 1)) = 2 ^ m * (2 ^ i + 1) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjm.le]
          rw [← pow_mul, hexp, pow_mul]
          have hfrob_m : β ^ (2 ^ m) = β := by rw [← hcard]; exact FiniteField.pow_card β
          rw [hfrob_m, hβ]
        exact BooleanFunction.trace_monomial_quad_linearSpace_eq_zero_of_not_pow
          hcard hi1 hjm hδ hnotpow one_ne_zero (hall_LS 1)
  · -- Subcase B: u₂ ≠ 0.
    have hex_w : ∃ w : F, w ≠ 0 ∧ w ≠ u₂ := by
      classical
      have hcard_lt : ({(0 : F), u₂} : Finset F).card < (Finset.univ : Finset F).card := by
        calc ({(0 : F), u₂} : Finset F).card ≤ 2 := Finset.card_le_two
          _ < 2 ^ m := by
              have : 8 ≤ 2 ^ m := by
                calc 8 = 2 ^ 3 := by norm_num
                  _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
              omega
          _ = (Finset.univ : Finset F).card := by rw [Finset.card_univ, hcard]
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw.1, hw.2⟩
    rcases hex_w with ⟨w, hw0, hwu⟩
    have hsd_const : ∀ y : F,
        secondDeriv u₂ w (fun z : F ↦ z ^ (2 ^ j * (2 ^ i + 1))) y =
          w ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) + w ^ (2 ^ j) * u₂ ^ (2 ^ (j + i)) := by
      intro y
      rw [secondDeriv_apply, add_right_comm y w u₂, quad_pow_add_expand j i (y + u₂) w,
        quad_pow_add_expand j i y u₂, quad_pow_add_expand j i y w,
        add_pow_char_pow y u₂ 2 (j + i), add_pow_char_pow y u₂ 2 j]
      set d := 2 ^ j * (2 ^ i + 1)
      linear_combination (2 * y ^ d + u₂ ^ d + w ^ d + y ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) +
        y ^ (2 ^ j) * u₂ ^ (2 ^ (j + i)) + y ^ (2 ^ (j + i)) * w ^ (2 ^ j) +
        y ^ (2 ^ j) * w ^ (2 ^ (j + i))) * h2F
    have hbil_ne :
        (a + b) * (w ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) +
          w ^ (2 ^ j) * u₂ ^ (2 ^ (j + i))) ≠ 0 := by
      refine mul_ne_zero (hne_add hab) ?_
      obtain ⟨y₀, hy₀⟩ := hP1_one u₂ w hu₂ hw0 hwu.symm
      rwa [← hsd_const y₀]
    obtain ⟨x, hx⟩ := trace_zmod2_nondegenerate hbil_ne
    let Ffun : F → F → ZMod 2 := fun x' y' ↦
      firstDeriv u (maioranaMcFarlandField B (monomialInvolution hcard hdsq ha had) g₁)
          (equalBlockEquiv m (B.equivFun x', B.equivFun y')) +
        firstDeriv u (maioranaMcFarlandField B (monomialInvolution hcard hdsq hb hbd) g₂)
          (equalBlockEquiv m (B.equivFun x', B.equivFun y') + v)
    have hF_diff_x : ∀ y' : F,
        Ffun x y' + Ffun 0 y' =
          Algebra.trace (ZMod 2) F (x * (a * (u₂ ^ (2 ^ j * (2 ^ i + 1)) +
              y' ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) + y' ^ (2 ^ j) * u₂ ^ (2 ^ (j + i))) +
            b * (u₂ ^ (2 ^ j * (2 ^ i + 1)) +
              (y' + v₂) ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) +
              (y' + v₂) ^ (2 ^ j) * u₂ ^ (2 ^ (j + i))))) := by
      intro y'
      have h1 := quad_deriv_x_diff B hcard hdsq ha had g₁ u x 0 y'
      have h2 := quad_deriv_x_diff B hcard hdsq hb hbd g₂ u x v₁ (y' + v₂)
      dsimp only at h1 h2
      have hv_add : ∀ x' : F,
          equalBlockEquiv m (B.equivFun x', B.equivFun y') + v =
            equalBlockEquiv m (B.equivFun (v₁ + x'), B.equivFun (y' + v₂)) := fun x' ↦ by
        apply (equalBlockEquiv m).symm.injective
        simp only [map_add, LinearEquiv.symm_apply_apply]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, v₁, LinearEquiv.apply_symm_apply, add_comm]
        · simp only [Prod.snd_add, v₂, LinearEquiv.apply_symm_apply]
      dsimp only [Ffun]
      rw [hv_add x, hv_add 0, add_zero v₁]
      have hre : ∀ p₁ p₂ q₁ q₂ : ZMod 2, (p₁ + p₂) + (q₁ + q₂) = (p₁ + q₁) + (p₂ + q₂) :=
        fun _ _ _ _ ↦ by ring
      rw [hre]
      rw [show (0 : F) + x = x from zero_add x] at h1
      rw [h1, h2, ← map_add, ← mul_add]
    have h4sum : (Ffun x w + Ffun 0 w) + (Ffun x 0 + Ffun 0 0) ≠ 0 := by
      rw [hF_diff_x w, hF_diff_x 0, ← map_add, add_pow_char_pow w v₂ 2 (j + i),
        add_pow_char_pow w v₂ 2 j, zero_pow (Nat.two_pow_pos _).ne',
        zero_pow (Nat.two_pow_pos _).ne', zero_add, zero_mul, zero_mul, add_zero, add_zero]
      set d := 2 ^ j * (2 ^ i + 1)
      have hsimp :
          x * (a * (u₂ ^ d + w ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) +
                w ^ (2 ^ j) * u₂ ^ (2 ^ (j + i))) +
              b * (u₂ ^ d + (w ^ (2 ^ (j + i)) + v₂ ^ (2 ^ (j + i))) * u₂ ^ (2 ^ j) +
                (w ^ (2 ^ j) + v₂ ^ (2 ^ j)) * u₂ ^ (2 ^ (j + i)))) +
          x * (a * u₂ ^ d + b * (u₂ ^ d + v₂ ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) +
              v₂ ^ (2 ^ j) * u₂ ^ (2 ^ (j + i)))) =
          (a + b) * (w ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) +
            w ^ (2 ^ j) * u₂ ^ (2 ^ (j + i))) * x := by
        linear_combination (x * (a * u₂ ^ d + b * (u₂ ^ d +
          v₂ ^ (2 ^ (j + i)) * u₂ ^ (2 ^ j) + v₂ ^ (2 ^ j) * u₂ ^ (2 ^ (j + i))))) * h2F
      rwa [hsimp]
    by_contra! hall0
    apply h4sum
    simp only [Ffun, hall0, add_zero]

/-- For any $m \ge 3$, any exponent $1 \le d \le 2^m - 2$ with $d^2 \equiv 1 \pmod{2^m - 1}$ and
`1 < d.popcount`, and pairwise distinct $\alpha_1, \alpha_2, \alpha_3 \in F^\times$
satisfying $\alpha_i^{d+1} = 1$ ($i = 1, 2, 3, 4$, $\alpha_4 = \alpha_1 + \alpha_2 + \alpha_3
\ne 0$) such that $\pi_1(y) = \alpha_1 y^d$ satisfies `Papers.«arxiv-2310.10162».HasPropertyP1`,
the bent 4-concatenation $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in
\mathcal{B}_{2m+2}$ from `isBentZMod2_concat4_monomialInvolution` is bent and outside
$\mathcal{M}^{\#}$. -/
theorem not_mem_mmCompletedClass_concat4_monomialInvolution {m : ℕ} (hm : 3 ≤ m) {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (hcard : Fintype.card F = 2 ^ m) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ m - 2)
    (hdsq : d ^ 2 % (2 ^ m - 1) = 1) (hwt : 1 < d.popcount)
    {α₁ α₂ α₃ : F} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hα₃ : α₃ ≠ 0)
    (hα₄ : α₁ + α₂ + α₃ ≠ 0)
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hα₁d : α₁ ^ (d + 1) = 1) (hα₂d : α₂ ^ (d + 1) = 1)
    (hα₃d : α₃ ^ (d + 1) = 1) (hα₄d : (α₁ + α₂ + α₃) ^ (d + 1) = 1)
    (hP1 : HasPropertyP1 (fun y : F ↦ α₁ * y ^ d))
    (σ : Equiv.Perm (Fin 4)) (k : ℕ) :
    let α : Fin 4 → F := ![α₁, α₂, α₃, α₁ + α₂ + α₃]
    let π₁ := monomialInvolution hcard hdsq hα₁ hα₁d
    let π₂ := monomialInvolution hcard hdsq hα₂ hα₂d
    let π₃ := monomialInvolution hcard hdsq hα₃ hα₃d
    let π₄ := monomialInvolution hcard hdsq hα₄ hα₄d
    let h₁ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 1) / α₁ ^ k) * y ^ k)
    let h₂ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 2) / α₂ ^ k) * y ^ k)
    let h₃ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 3) / α₃ ^ k) * y ^ k)
    let h₄ : F → ZMod 2 :=
      fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 0) / (α₁ + α₂ + α₃) ^ k) * y ^ k) + 1
    let f := concat4 (maioranaMcFarlandField B π₁ h₁) (maioranaMcFarlandField B π₂ h₂)
      (maioranaMcFarlandField B π₃ h₃) (maioranaMcFarlandField B π₄ h₄)
    IsBentZMod2 (n := 2 * (m + 1)) f ∧ f ∉ mmCompletedClass (m + 1) := by
  dsimp only
  set α : Fin 4 → F := ![α₁, α₂, α₃, α₁ + α₂ + α₃]
  set π₁ := monomialInvolution hcard hdsq hα₁ hα₁d
  set π₂ := monomialInvolution hcard hdsq hα₂ hα₂d
  set π₃ := monomialInvolution hcard hdsq hα₃ hα₃d
  set π₄ := monomialInvolution hcard hdsq hα₄ hα₄d
  set h₁ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 1) / α₁ ^ k) * y ^ k)
  set h₂ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 2) / α₂ ^ k) * y ^ k)
  set h₃ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 3) / α₃ ^ k) * y ^ k)
  set h₄ : F → ZMod 2 :=
    fun y ↦ Algebra.trace (ZMod 2) F ((α (σ 0) / (α₁ + α₂ + α₃) ^ k) * y ^ k) + 1
  set f₁ := maioranaMcFarlandField B π₁ h₁
  set f₂ := maioranaMcFarlandField B π₂ h₂
  set f₃ := maioranaMcFarlandField B π₃ h₃
  set f₄ := maioranaMcFarlandField B π₄ h₄
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hconcat := isBentZMod2_concat4_monomialInvolution B hcard hdsq hα₁ hα₂ hα₃ hα₄
    hα₁d hα₂d hα₃d hα₄d σ k
  dsimp only at hconcat
  have hfbent : IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) := hconcat.2
  refine ⟨hfbent, ?_⟩
  have hP1_scale : ∀ c : F, c ≠ 0 → HasPropertyP1 (fun y : F ↦ c * y ^ d) := by
    intro c hc v w hv hw hvw
    obtain ⟨y, hy⟩ := hP1 v w hv hw hvw
    refine ⟨y, fun h0 ↦ hy ?_⟩
    have hfac : ∀ a : F, secondDeriv v w (fun z : F ↦ a * z ^ d) y =
        a * secondDeriv v w (fun z : F ↦ z ^ d) y := fun a ↦ by
      simp only [secondDeriv_apply]; ring
    rw [hfac c] at h0
    have hz : secondDeriv v w (fun z : F ↦ z ^ d) y = 0 :=
      (mul_eq_zero.mp h0).resolve_left hc
    rw [hfac α₁, hz, mul_zero]
  have hne_add : ∀ {p q : F}, p ≠ q → p + q ≠ 0 :=
    fun hpq h0 ↦ hpq (CharTwo.add_eq_zero.mp h0)
  by_cases hwt3 : 3 ≤ d.popcount
  · -- Case 1: wt₂(d) ≥ 3
    have hAm := hasAmProperty_monomialInvolution hcard hdsq hα₁ hα₂ hα₃ hα₄ hα₁d hα₂d hα₃d hα₄d
    have hpi4_eq : hAm.pi4 = π₄ := by
      ext y; rw [hAm.pi4_apply]; simp only [π₄, monomialInvolution_apply]; ring
    have h13_perm : (π₁ : F → F) ≠ π₃ := fun h ↦ h13 (by
      have := congrFun h 1
      simpa [π₁, π₃, monomialInvolution_apply] using this)
    have h23_perm : (π₂ : F → F) ≠ π₃ := fun h ↦ h23 (by
      have := congrFun h 1
      simpa [π₂, π₃, monomialInvolution_apply] using this)
    have h12_eq : (fun y : F ↦ π₁ y + π₂ y) = (fun y : F ↦ (α₁ + α₂) * y ^ d) := by
      ext y; simp only [π₁, π₂, monomialInvolution_apply]; ring
    have hP1_12 : HasPropertyP1 (fun y : F ↦ π₁ y + π₂ y) := by
      rw [h12_eq]; exact hP1_scale (α₁ + α₂) (hne_add h12)
    have hNoLS_12 : HasNoComponentLinearStructureField (fun y : F ↦ π₁ y + π₂ y) := by
      rw [h12_eq, hasNoComponentLinearStructureField_iff]
      intro c hc
      rw [hasNoNonzeroLinearStructures_iff]
      intro a ha0 hCD
      have hc12 : c * (α₁ + α₂) ≠ 0 := mul_ne_zero hc (hne_add h12)
      have hnz := trace_monomial_nonzero hcard hdsq hc12
      apply BooleanFunction.trace_monomial_no_nonzero_linearStructure_of_popcount_ge_three
        hcard hd1 hd2 hwt3 hnz ha0
      rw [isConstDerivDir_iff] at hCD
      rcases hCD with ⟨e, he⟩
      exact ⟨e, fun x ↦ by simpa only [firstDeriv_apply, mul_assoc] using he x⟩
    let s : F → ZMod 2 := h₁ + h₂ + h₃ + h₄
    have hs_eq : h₁ + h₂ + h₃ + s = h₄ := by
      ext y; simp only [s, Pi.add_apply]
      linear_combination (h₁ y + h₂ y + h₃ y) * (by decide : (2 : ZMod 2) = 0)
    have hres := not_mem_mmCompletedClass_concat4_maioranaMcFarlandField hm B hAm h13_perm h23_perm
      hP1_12 hNoLS_12 h₁ h₂ h₃ s (fun x ↦ by rw [hs_eq, hpi4_eq]; exact hconcat.1 x)
    dsimp only at hres
    have hf4_eq :
        (fun z ↦ f₁ z + f₂ z + f₃ z +
          s (B.equivFun.symm ((equalBlockEquiv m).symm z).2)) = f₄ := by
      ext z
      set x := B.equivFun.symm ((equalBlockEquiv m).symm z).1
      set y := B.equivFun.symm ((equalBlockEquiv m).symm z).2
      have hs_y : h₁ y + h₂ y + h₃ y + s y = h₄ y := by
        simpa only [Pi.add_apply] using congrFun hs_eq y
      simp only [f₁, f₂, f₃, f₄, maioranaMcFarlandField_def, π₁, π₂, π₃, π₄,
        monomialInvolution_apply]
      rw [← hs_y, show x * ((α₁ + α₂ + α₃) * y ^ d) =
          x * (α₁ * y ^ d) + x * (α₂ * y ^ d) + x * (α₃ * y ^ d) by ring, map_add, map_add]
      ring
    rw [← hf4_eq]
    exact hres.2
  · -- Case 2: wt₂(d) = 2
    have hwt2 : d.popcount = 2 := by omega
    have hd_lt : d < 2 ^ m := by
      have : 2 ≤ 2 ^ m := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m)
      omega
    obtain ⟨j, i, hi1, hji, rfl⟩ :=
      (BooleanFunction.popcount_eq_two_iff_two_pow_mul_add_one hd_lt).mp hwt2
    have hP1_one : HasPropertyP1 (fun y : F ↦ y ^ (2 ^ j * (2 ^ i + 1))) := by
      have h := hP1_scale 1 one_ne_zero
      simpa only [one_mul] using h
    apply not_mem_mmCompletedClass_concat4_of_common_subspace_cond
      (isBentZMod2_maioranaMcFarlandField B π₁ h₁) hfbent
    intro V hVdim _ _ _ _ v
    have hV_pos : 0 < Module.finrank (ZMod 2) V := by omega
    obtain ⟨u, hu_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hV_pos
    have hu0 : (u : Fin (2 * m) → ZMod 2) ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
    refine ⟨⟨u.1, u.2, Or.inl (quad_pair_cross_deriv_ne_zero hm B hcard hi1 hji hdsq hP1_one
        hα₁ hα₂ h12 hα₁d hα₂d h₁ h₂ u.1 v hu0)⟩,
      ⟨u.1, u.2, Or.inl (quad_pair_cross_deriv_ne_zero hm B hcard hi1 hji hdsq hP1_one
        hα₁ hα₃ h13 hα₁d hα₃d h₁ h₃ u.1 v hu0)⟩,
      ⟨u.1, u.2, Or.inl (quad_pair_cross_deriv_ne_zero hm B hcard hi1 hji hdsq hP1_one
        hα₂ hα₃ h23 hα₂d hα₃d h₂ h₃ u.1 v hu0)⟩⟩

end OutsideMMMonomial

end Papers.arxiv_2310_10162
