module

public import Papers.arxiv_2302_00403.BlockAlgebra
public import Papers.arxiv_2302_00403.Preliminaries

/-!
# Transposed Poisson Structures on Block Lie Algebras ($g = 0$)

This module formalizes the $g = 0$ regime of Block Lie algebras `BlockLie g f hf hgf` over a
characteristic-zero field `F` under standard Lean axioms:

1. Vanishing of all nonzero-degree homogeneous $\frac{1}{2}$-derivations when `g = 0` and `f` is
   non-degenerate, and constancy of the nonzero-index scalar coefficients of any degree-`0`
   $\frac{1}{2}$-derivation.
2. Construction of the distinguished degree-`0` $\frac{1}{2}$-derivation
   `Papers.arxiv_2302_00403.BlockAlg.alphaZero` and the complete description
   `Δ(L) = span_F {id, alphaZero}` without finite-dimensionality assumptions on `A`.
3. Classification of transposed Poisson structures on `BlockLie g f hf hgf` for `g = 0`: every
   transposed Poisson multiplication is a scalar multiple `l • stdZeroMul` (equivalently, every
   transposed Poisson algebra structure is `l • stdZeroMul` with `l ≠ 0`, isomorphic to
   `stdZeroMul` via a Lie automorphism), and `stdZeroMul` is simultaneously a usual Poisson
   multiplication arising by extension by zero from `span {u 0}`.
4. Concrete specialization to `BAlg ℚ 0`, standing-hypothesis non-vacuity checks, and compiling
   counterexamples for the two source statement discrepancies in `arXiv:2302.00403`.

## Main declarations

All declarations live in `Papers.arxiv_2302_00403.BlockAlg`:

* `alphaZero`, `alphaZero_def`, `alphaZero_u_zero`, `alphaZero_u_of_ne_zero`,
  `isDeltaDerivation_alphaZero`.
* `eq_zero_of_isDeltaDerivation_of_g_eq_zero_of_ne_zero`,
  `gradeCoeff_zero_eq_of_isDeltaDerivation_of_g_eq_zero`,
  `not_forall_apply_u_eq_of_isDeltaDerivation_BAlg_zero`,
  `deltaDerivationSubmodule_eq_span_id_alphaZero_of_g_eq_zero`.
* `stdZeroMul`, `stdZeroMul_def`, `stdZeroMul_u_u`, `stdZeroMul_apply`, `stdZeroMul_ne_zero`,
  `isTransposedPoissonMul_stdZeroMul`, `isPoissonMul_stdZeroMul`.
* `isTransposedPoissonMul_iff_exists_smul_stdZeroMul_of_g_eq_zero`,
  `isTransposedPoissonAlgebra_iff_exists_smul_stdZeroMul_of_g_eq_zero`,
  `exists_lieEquiv_conjMul_stdZeroMul_of_g_eq_zero`,
  `nonempty_transposedPoissonEquiv_stdZeroMul_of_g_eq_zero`,
  `isTransposedPoissonAlgebra_BAlg_zero_iff`, `exists_isTransposedPoissonAlgebra_BAlg_zero`,
  `bAlg_zero_standing_nonvacuity`, `stdZeroMul_ne_two_smul_BAlg_zero`.

## Source correspondence

From `main.tex` (, Subsection `g = 0`):
* : `eq_zero_of_isDeltaDerivation_of_g_eq_zero_of_ne_zero`.
* : `gradeCoeff_zero_eq_of_isDeltaDerivation_of_g_eq_zero` (sharp repaired
  statement) and `not_forall_apply_u_eq_of_isDeltaDerivation_BAlg_zero` (counterexample to the
  literal printed conclusion).
* : `alphaZero`, `isDeltaDerivation_alphaZero`.
* : `deltaDerivationSubmodule_eq_span_id_alphaZero_of_g_eq_zero`.
* , Theorem B(i), and the `\mathcal{B}(0)` remark:
  `stdZeroMul`, `isTransposedPoissonMul_stdZeroMul`, `isPoissonMul_stdZeroMul`,
  `isTransposedPoissonMul_iff_exists_smul_stdZeroMul_of_g_eq_zero`,
  `isTransposedPoissonAlgebra_iff_exists_smul_stdZeroMul_of_g_eq_zero`,
  `exists_lieEquiv_conjMul_stdZeroMul_of_g_eq_zero`,
  `nonempty_transposedPoissonEquiv_stdZeroMul_of_g_eq_zero`,
  `isTransposedPoissonAlgebra_BAlg_zero_iff`, `exists_isTransposedPoissonAlgebra_BAlg_zero`,
  `bAlg_zero_standing_nonvacuity`, `stdZeroMul_ne_two_smul_BAlg_zero`.

## Source notes

Two statement discrepancies in `arXiv:2302.00403` (Section 3.2.1 and Theorem B(i)):
1.  prints $\varphi_0(x) = \varphi_0(y)$ for all $x, y \ne 0$ in the
   statement, whereas the proof proves equality of the scalar coefficients $d_0(x) = d_0(y)$
   (`Papers.arxiv_2302_00403.BlockAlg.gradeCoeff_zero_eq_of_isDeltaDerivation_of_g_eq_zero`). On
   `BAlg ℚ 0`, `LinearMap.id` is a degree-`0` `2⁻¹`-derivation mapping `u (1, 0)` and `u (0, 1)` to
   distinct basis elements
   (`Papers.arxiv_2302_00403.BlockAlg.not_forall_apply_u_eq_of_isDeltaDerivation_BAlg_zero`).
2.  (and Theorem B(i)) states uniqueness of the nonzero transposed
   Poisson multiplication $u_0 \cdot u_0 = u_0$ without explicitly saying "up to isomorphism" in
   the statement, whereas the proof constructs the rescaling isomorphism to $u_0 \cdot u_0 = u_0$.
   Indeed, `stdZeroMul` and `(2 : ℚ) • stdZeroMul` are distinct transposed Poisson algebra
   structures on `BAlg ℚ 0` that are isomorphic via a Lie automorphism
   (`Papers.arxiv_2302_00403.BlockAlg.stdZeroMul_ne_two_smul_BAlg_zero`).
-/

public section

namespace Papers.arxiv_2302_00403

namespace BlockAlg

open LieAlgebra LieAlgebra.BlockLie Prelim

/-! ### 1. The $\frac{1}{2}$-Derivation $\alpha$ and Homogeneous $\frac{1}{2}$-Derivations -/

section AlphaZero

variable {F A : Type*} [CommRing F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- The linear endomorphism `α` of `BlockLie g f hf hgf` sending `u 0` to `u 0` and `u a` to `0`
for all `a ≠ 0`. -/
noncomputable def alphaZero : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
  let _ := Classical.propDecidable
  (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun a ↦
    if a = 0 then u 0 else 0

/-- Definitional unfolding of `Papers.arxiv_2302_00403.BlockAlg.alphaZero`. -/
theorem alphaZero_def :
    (alphaZero : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) =
      let _ := Classical.propDecidable
      (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun a ↦
        if a = 0 then u 0 else 0 := by rw [alphaZero]

/-- Evaluation of `Papers.arxiv_2302_00403.BlockAlg.alphaZero` at `u 0`. -/
@[simp, grind =]
theorem alphaZero_u_zero :
    (alphaZero : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (u (0 : A)) = u 0 := by
  rw [alphaZero_def, ← basis_apply (0 : A), Module.Basis.constr_basis]
  simp

/-- Evaluation of `Papers.arxiv_2302_00403.BlockAlg.alphaZero` at `u a` for `a ≠ 0`. -/
@[simp, grind =]
theorem alphaZero_u_of_ne_zero {a : A} (ha : a ≠ 0) :
    (alphaZero : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (u a) = 0 := by
  rw [alphaZero_def, ← basis_apply a, Module.Basis.constr_basis]
  simp [ha]

end AlphaZero

section AlphaHalfDerivation

variable {F A : Type*} [Field F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- When `g = 0` and `f` is non-degenerate, `Papers.arxiv_2302_00403.BlockAlg.alphaZero` is a
`2⁻¹`-derivation of `BlockLie g f hf hgf`. -/
theorem isDeltaDerivation_alphaZero (hg : g = 0) (hfnd : IsNondegenerate f) :
    LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹)
      (alphaZero : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) := by
  classical
  have hrange : ∀ z : BlockLie g f hf hgf,
      alphaZero z ∈ LieAlgebra.center F (BlockLie g f hf hgf) := by
    have hsub : LinearMap.range
        (alphaZero : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) ≤
        (LieAlgebra.center F (BlockLie g f hf hgf)).toSubmodule := by
      rw [center_toSubmodule_eq_of_g_eq_zero hg hfnd, LinearMap.range_le_iff_comap,
        ← top_le_iff]
      intro z _
      rw [← (basis : Module.Basis A F (BlockLie g f hf hgf)).linearCombination_repr z,
        Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
      simp only [basis_apply, Submodule.mem_comap]
      by_cases ha : a = 0
      · subst ha; rw [alphaZero_u_zero]; exact Submodule.subset_span rfl
      · rw [alphaZero_u_of_ne_zero ha]; exact Submodule.zero_mem _
    intro z
    rw [← LieSubmodule.mem_toSubmodule]
    exact hsub ⟨z, rfl⟩
  have hker : (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule ≤
      LinearMap.ker (alphaZero : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) := by
    rw [derivedSeries_one_toSubmodule_eq_of_g_eq_zero hg hfnd, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact alphaZero_u_of_ne_zero ha
  rw [LieAlgebra.isDeltaDerivation_iff]
  intro x y
  have hx : ⁅alphaZero x, y⁆ = 0 := by
    have hmem := hrange x
    change alphaZero x ∈ LieModule.maxTrivSubmodule F _ _ at hmem
    rw [LieModule.mem_maxTrivSubmodule] at hmem
    rw [← lie_skew, hmem y, neg_zero]
  have hy : ⁅x, alphaZero y⁆ = 0 := by
    have hmem := hrange y
    change alphaZero y ∈ LieModule.maxTrivSubmodule F _ _ at hmem
    rw [LieModule.mem_maxTrivSubmodule] at hmem
    exact hmem x
  have hxy : ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨x, y, rfl⟩
  have hlhs : alphaZero ⁅x, y⁆ = 0 := hker hxy
  rw [hlhs, hx, hy, add_zero, smul_zero]

end AlphaHalfDerivation

section HomogeneousCharZero

variable {F A : Type*} [Field F] [CharZero F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- When `g = 0`, `f` is non-degenerate, and `char F = 0`, every degree-`a` homogeneous
`2⁻¹`-derivation with `a ≠ 0` vanishes identically along with its coefficient function `d`. -/
theorem eq_zero_of_isDeltaDerivation_of_g_eq_zero_of_ne_zero
    (hg : g = 0) (hfnd : IsNondegenerate f)
    {a : A} (ha : a ≠ 0)
    {φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} {d : A → F}
    (hφ : ∀ b : A, φ (u b) = d b • u (a + b))
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ) :
    φ = 0 ∧ ∀ b : A, d b = 0 := by
  have hcoeff : ∀ x y : A,
      2 * f x y * d (x + y) = f (a + x) y * d x + f x (a + y) * d y := by
    have h0 := (isDeltaDerivation_inv_two_iff_coeff two_ne_zero hφ).mp hΔ
    intro x y
    have hxy := h0 x y
    have hg1 : g (x - y) = 0 := by rw [hg]; rfl
    have hg2 : g (a + x - y) = 0 := by rw [hg]; rfl
    have hg3 : g (x - a - y) = 0 := by rw [hg]; rfl
    rwa [hg1, hg2, hg3, add_zero, add_zero, add_zero] at hxy
  have hneg : ∀ x : A, f a x ≠ 0 → d (-x) = -d x := by
    intro x hfax
    have h0 := hcoeff x (-x)
    have h1 : f x (-x) = 0 := by simp [hf x]
    have h2 : f (a + x) (-x) = -f a x := by
      simp [map_add, map_neg, hf x]
    have h3 : f x (a - x) = -f a x := by
      rw [map_sub, apply_comm_neg_of_apply_self hf x a, hf x, sub_zero]
    rw [h1, mul_zero, zero_mul, h2, ← sub_eq_add_neg, h3] at h0
    have hsum : -f a x * (d x + d (-x)) = 0 := by
      calc -f a x * (d x + d (-x)) = -f a x * d x + -f a x * d (-x) := by ring
        _ = 0 := h0.symm
    have hd : d x + d (-x) = 0 := (mul_eq_zero.mp hsum).resolve_left (neg_ne_zero.mpr hfax)
    exact eq_neg_of_add_eq_zero_right hd
  have hshift : ∀ x : A, f a x ≠ 0 → d (a + x) = 2 * d x := by
    intro x hfax
    have h0 := hcoeff (a + x) (-a)
    have hax1 : a + x + -a = x := by abel
    have hax2 : a + (a + x) = a + a + x := by abel
    have hf1 : f (a + x) (-a) = f a x := by
      rw [map_add, AddMonoidHom.add_apply, map_neg, hf a, neg_zero, zero_add, map_neg,
        apply_comm_neg_of_apply_self hf x a, neg_neg]
    have hf2 : f (a + (a + x)) (-a) = f a x := by
      rw [hax2, map_add, AddMonoidHom.add_apply, map_add, AddMonoidHom.add_apply, map_neg,
        hf a, neg_zero, add_zero, zero_add, map_neg, apply_comm_neg_of_apply_self hf x a,
        neg_neg]
    have hf3 : f (a + x) (a + -a) = 0 := by rw [add_neg_cancel, map_zero]
    rw [hf1, hf2, hf3, zero_mul, add_zero, hax1] at h0
    have hdiff : f a x * (2 * d x - d (a + x)) = 0 := by
      calc f a x * (2 * d x - d (a + x)) = 2 * f a x * d x - f a x * d (a + x) := by ring
        _ = 0 := sub_eq_zero.mpr h0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfax)).symm
  have hthree : ∀ x : A, f a x ≠ 0 → 3 * d x = 2 * d a := by
    intro x hfax
    have h0 := hcoeff x a
    have hf1 : f (a + x) a = f x a := by simp [hf a]
    have hf2 : f x (a + a) = 2 * f x a := by
      rw [map_add, two_mul]
    rw [add_comm x a, hshift x hfax, hf1, hf2] at h0
    have hfxa : f x a ≠ 0 := by
      rw [apply_comm_neg_of_apply_self hf x a]
      exact neg_ne_zero.mpr hfax
    have hdiff : f x a * (3 * d x - 2 * d a) = 0 := by
      calc f x a * (3 * d x - 2 * d a)
          = 2 * f x a * (2 * d x) - (f x a * d x + 2 * f x a * d a) := by ring
        _ = 0 := sub_eq_zero.mpr h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfxa)
  have hd_ne : ∀ x : A, f a x ≠ 0 → d x = 0 := by
    intro x hfax
    have hfax' : f a (-x) ≠ 0 := by
      rw [map_neg]
      exact neg_ne_zero.mpr hfax
    have h1 := hthree x hfax
    have h2 := hthree (-x) hfax'
    have h3 : (3 : F) * (d x - d (-x)) = 0 := by
      calc (3 : F) * (d x - d (-x)) = 3 * d x - 3 * d (-x) := by ring
        _ = 2 * d a - 2 * d a := by rw [h1, h2]
        _ = 0 := sub_self _
    have h3ne : (3 : F) ≠ 0 := by norm_num
    have hpos : d (-x) = d x := (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h3ne)).symm
    have hneg' := hneg x hfax
    have h2d : (2 : F) * d x = 0 := by
      calc (2 : F) * d x = d x + d x := by ring
        _ = d x + d (-x) := by rw [hpos]
        _ = 0 := by rw [hneg', add_neg_cancel]
    exact (mul_eq_zero.mp h2d).resolve_left two_ne_zero
  have hd_ne_neg : ∀ x : A, x ≠ -a → d x = 0 := by
    intro x hx
    by_cases hfax : f a x = 0
    · have hax : a + x ≠ 0 := fun h ↦ hx (eq_neg_of_add_eq_zero_right h)
      obtain ⟨y, hfaxy, hfay⟩ := exists_apply_ne_zero_and_apply_ne_zero
        (hfnd.apply_ne_zero hax) (hfnd.apply_ne_zero ha)
      have hfaxy' : f a (x + y) ≠ 0 := by
        rw [map_add, hfax, zero_add]
        exact hfay
      have hdy : d y = 0 := hd_ne y hfay
      have hdxy : d (x + y) = 0 := hd_ne (x + y) hfaxy'
      have h0 := hcoeff x y
      rw [hdxy, hdy, mul_zero, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hfaxy
    · exact hd_ne x hfax
  have hd_neg_a : d (-a) = 0 := by
    obtain ⟨x, hfax⟩ := hfnd.exists_apply_ne_zero ha
    have h0 := hcoeff x (-a - x)
    have hsum : x + (-a - x) = -a := by abel
    have hf1 : f (a + x) (-a - x) = 0 := by
      have heq : -a - x = -(a + x) := by abel
      rw [heq, map_neg, hf (a + x), neg_zero]
    have hf2 : f x (a + (-a - x)) = 0 := by
      have heq : a + (-a - x) = -x := by abel
      rw [heq, map_neg, hf x, neg_zero]
    have hf3 : f x (-a - x) = f a x := by
      rw [map_sub, map_neg, hf x, sub_zero, apply_comm_neg_of_apply_self hf x a, neg_neg]
    rw [hsum, hf1, hf2, zero_mul, zero_mul, add_zero, hf3] at h0
    have hprod : (2 * f a x) * d (-a) = 0 := h0
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero hfax)
  have hd : ∀ b : A, d b = 0 := fun b ↦ by
    by_cases hb : b = -a
    · exact hb ▸ hd_neg_a
    · exact hd_ne_neg b hb
  refine ⟨linearMap_ext_u fun b ↦ ?_, hd⟩
  rw [hφ b, hd b, zero_smul, LinearMap.zero_apply]

/-- Sharp repaired form of : when `g = 0`, `f` is non-degenerate, and
`char F = 0`, any degree-`0` homogeneous `2⁻¹`-derivation `φ` with `φ (u b) = d b • u b` has
constant scalar coefficient `d x = d y` across all nonzero indices `x, y : A`. -/
theorem gradeCoeff_zero_eq_of_isDeltaDerivation_of_g_eq_zero
    (hg : g = 0) (hfnd : IsNondegenerate f)
    {φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} {d : A → F}
    (hφ : ∀ b : A, φ (u b) = d b • u b)
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ) :
    ∀ x y : A, x ≠ 0 → y ≠ 0 → d x = d y := by
  have hcoeff : ∀ x y : A, 2 * f x y * d (x + y) = f x y * d x + f x y * d y := by
    have hφ' : ∀ b : A, φ (u b) = d b • u (0 + b) := fun b ↦ by rw [zero_add]; exact hφ b
    have h0 := (isDeltaDerivation_inv_two_iff_coeff (a := 0) two_ne_zero hφ').mp hΔ
    intro x y
    have hxy := h0 x y
    have hg1 : g (x - y) = 0 := by rw [hg]; rfl
    have hg2 : g (0 + x - y) = 0 := by rw [hg]; rfl
    have hg3 : g (x - 0 - y) = 0 := by rw [hg]; rfl
    rwa [hg1, hg2, hg3, add_zero, add_zero, add_zero, zero_add, zero_add] at hxy
  have htwo : ∀ x y : A, f x y ≠ 0 → 2 * d (x + y) = d x + d y := by
    intro x y hfxy
    have h0 := hcoeff x y
    have hdiff : f x y * (2 * d (x + y) - (d x + d y)) = 0 := by
      calc f x y * (2 * d (x + y) - (d x + d y))
          = 2 * f x y * d (x + y) - (f x y * d x + f x y * d y) := by ring
        _ = 0 := sub_eq_zero.mpr h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfxy)
  have hthree : ∀ x y : A, f x y ≠ 0 → 3 * d x = d y + 2 * d (-y) := by
    intro x y hfxy
    have hfxy' : f (x + y) (-y) ≠ 0 := by
      rw [map_add, AddMonoidHom.add_apply, map_neg, map_neg, hf y, neg_zero, add_zero]
      exact neg_ne_zero.mpr hfxy
    have h1 := htwo x y hfxy
    have h2 := htwo (x + y) (-y) hfxy'
    rw [add_assoc, add_neg_cancel, add_zero] at h2
    calc 3 * d x = 2 * (2 * d x) - d x := by ring
      _ = 2 * (d (x + y) + d (-y)) - d x := by rw [h2]
      _ = 2 * d (x + y) + 2 * d (-y) - d x := by ring
      _ = (d x + d y) + 2 * d (-y) - d x := by rw [h1]
      _ = d y + 2 * d (-y) := by ring
  have heq_of_f : ∀ x y : A, f x y ≠ 0 → d x = d y := by
    intro x y hfxy
    have hfxy_neg : f x (-y) ≠ 0 := by
      rw [map_neg]
      exact neg_ne_zero.mpr hfxy
    have h1 := hthree x y hfxy
    have h2 := hthree x (-y) hfxy_neg
    rw [neg_neg] at h2
    have hdiff : d y - d (-y) = 0 := by
      calc d y - d (-y) = (d (-y) + 2 * d y) - (d y + 2 * d (-y)) := by ring
        _ = 3 * d x - 3 * d x := by rw [← h2, ← h1]
        _ = 0 := sub_self _
    have hneg : d (-y) = d y := (sub_eq_zero.mp hdiff).symm
    have h3 : (3 : F) * (d x - d y) = 0 := by
      calc (3 : F) * (d x - d y) = 3 * d x - 3 * d y := by ring
        _ = (d y + 2 * d (-y)) - 3 * d y := by rw [h1]
        _ = 0 := by rw [hneg]; ring
    have h3ne : (3 : F) ≠ 0 := by norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h3ne)
  intro x y hx hy
  obtain ⟨z, hfxz, hfyz⟩ := exists_apply_ne_zero_and_apply_ne_zero
    (hfnd.apply_ne_zero hx) (hfnd.apply_ne_zero hy)
  exact (heq_of_f x z hfxz).trans (heq_of_f y z hfyz).symm

/-- Complete description of the $\frac{1}{2}$-derivation space `Δ(L)` when `g = 0`, `f` is
non-degenerate, and `char F = 0`: `deltaDerivationSubmodule F L 2⁻¹ = span {id, alphaZero}`. -/
theorem deltaDerivationSubmodule_eq_span_id_alphaZero_of_g_eq_zero
    (hg : g = 0) (hfnd : IsNondegenerate f) :
    LieAlgebra.deltaDerivationSubmodule F (BlockLie g f hf hgf) ((2 : F)⁻¹) =
      Submodule.span F
        {(LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf), alphaZero} := by
  classical
  refine le_antisymm ?_ ?_
  · intro φ hφ
    rw [LieAlgebra.mem_deltaDerivationSubmodule_iff] at hφ
    have hcomp := isDeltaDerivation_iff_forall_homogComponent.mp hφ
    have hzero_off : ∀ a : A, a ≠ 0 → ∀ b : A, gradeCoeff φ a b = 0 := fun a ha ↦
      (eq_zero_of_isDeltaDerivation_of_g_eq_zero_of_ne_zero hg hfnd ha
        (homogComponent_u φ a) (hcomp a)).2
    have hdeg0 : ∀ b : A, φ (u b) = gradeCoeff φ 0 b • u b := fun b ↦ by
      apply ext_coeff
      intro c
      by_cases hcb : c = b
      · subst hcb
        simp [gradeCoeff_apply]
      · have hcsub : c - b ≠ 0 := sub_ne_zero.mpr hcb
        have hcoord : toFinsuppEquiv (φ (u b)) c = gradeCoeff φ (c - b) b := by
          rw [gradeCoeff_apply, sub_add_cancel]
        rw [hcoord, hzero_off (c - b) hcsub b]
        simp [Ne.symm hcb]
    have hconst := gradeCoeff_zero_eq_of_isDeltaDerivation_of_g_eq_zero hg hfnd hdeg0 hφ
    rw [Submodule.mem_span_pair]
    by_cases hA : ∃ x₀ : A, x₀ ≠ 0
    · obtain ⟨x₀, hx₀⟩ := hA
      refine ⟨gradeCoeff φ 0 x₀, gradeCoeff φ 0 0 - gradeCoeff φ 0 x₀, linearMap_ext_u fun b ↦ ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      by_cases hb : b = 0
      · subst hb
        rw [alphaZero_u_zero, ← add_smul, add_sub_cancel, hdeg0 0]
      · rw [alphaZero_u_of_ne_zero hb, smul_zero, add_zero, hdeg0 b, hconst b x₀ hb hx₀]
    · refine ⟨gradeCoeff φ 0 0, 0, linearMap_ext_u fun b ↦ ?_⟩
      have hb0 : b = 0 := by
        by_contra hb
        exact hA ⟨b, hb⟩
      subst hb0
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, zero_smul, add_zero, hdeg0 0]
  · rw [Submodule.span_le]
    intro φ hφ
    simp only [SetLike.mem_coe, LieAlgebra.mem_deltaDerivationSubmodule_iff]
    rcases hφ with rfl | rfl
    · simpa only [one_smul] using Prelim.isDeltaDerivation_inv_two_smul_id
        (L := BlockLie g f hf hgf) two_ne_zero (1 : F)
    · exact isDeltaDerivation_alphaZero hg hfnd

end HomogeneousCharZero

/-- Compiling counterexample refuting the literal printed conclusion `\varphi_0(x) = \varphi_0(y)`
of  on `BAlg ℚ 0`, which satisfies all standing assumptions (`CharZero ℚ`,
`Nontrivial (ℤ × ℤ)`, `blockG_rat_zero`, and `isNondegenerate_blockF ℚ`). -/
theorem not_forall_apply_u_eq_of_isDeltaDerivation_BAlg_zero :
    ¬∀ (φ : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) (d : ℤ × ℤ → ℚ),
      (∀ b : ℤ × ℤ, φ (u b) = d b • u b) →
      LieAlgebra.IsDeltaDerivation ((2 : ℚ)⁻¹) φ →
      ∀ x y : ℤ × ℤ, x ≠ 0 → y ≠ 0 → φ (u x) = φ (u y) := by
  intro h
  have hdeg : ∀ b : ℤ × ℤ, (LinearMap.id : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) (u b) = (1 : ℚ) • u b :=
    fun b ↦ by simp
  have hΔ : LieAlgebra.IsDeltaDerivation ((2 : ℚ)⁻¹)
      (LinearMap.id : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) := by
    simpa using Prelim.isDeltaDerivation_inv_two_smul_id (L := BAlg ℚ 0) (by norm_num) (1 : ℚ)
  have h10 : ((1 : ℤ), (0 : ℤ)) ≠ 0 := by simp
  have h01 : ((0 : ℤ), (1 : ℤ)) ≠ 0 := by simp
  have heq := h LinearMap.id (fun _ ↦ 1) hdeg hΔ (1, 0) (0, 1) h10 h01
  simp only [LinearMap.id_apply] at heq
  have hinj := u_injective (g := blockG (0 : ℚ)) (f := blockF ℚ) (hf := blockF_self ℚ)
    (hgf := blockB_lieCond 0) heq
  simp at hinj

/-! ### 2. Classification of Transposed Poisson Structures (`g = 0`) -/

section StdZeroMul

variable {F A : Type*} [CommRing F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- The standard nonzero transposed Poisson multiplication on `BlockLie g f hf hgf` for `g = 0`,
defined on basis vectors by `u 0 ↦ u 0 ↦ u 0` and all other pairs `(u a, u b) ↦ 0`. -/
noncomputable def stdZeroMul :
    BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
  let _ := Classical.propDecidable
  (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun a ↦
    (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun b ↦
      if a = 0 ∧ b = 0 then u 0 else 0

/-- Definitional unfolding of `Papers.arxiv_2302_00403.BlockAlg.stdZeroMul`. -/
theorem stdZeroMul_def :
    (stdZeroMul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) =
      let _ := Classical.propDecidable
      (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun a ↦
        (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun b ↦
          if a = 0 ∧ b = 0 then u 0 else 0 := by rw [stdZeroMul]

/-- Evaluation of `Papers.arxiv_2302_00403.BlockAlg.stdZeroMul` on basis vectors `u a` and
`u b`. -/
@[simp, grind =]
theorem stdZeroMul_u_u (a b : A) [Decidable (a = 0 ∧ b = 0)] :
    (stdZeroMul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf)
      (u a) (u b) = if a = 0 ∧ b = 0 then u 0 else 0 := by
  rw [stdZeroMul_def, ← basis_apply a, Module.Basis.constr_basis,
    ← basis_apply b, Module.Basis.constr_basis]
  by_cases h : a = 0 ∧ b = 0 <;> simp [h]

/-- Coordinate evaluation of `Papers.arxiv_2302_00403.BlockAlg.stdZeroMul` on arbitrary
elements `x, y`. -/
theorem stdZeroMul_apply (x y : BlockLie g f hf hgf) :
    stdZeroMul x y = (toFinsuppEquiv x 0 * toFinsuppEquiv y 0) • u (0 : A) := by
  classical
  let lhs : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
    stdZeroMul
  let rhs : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
    LinearMap.mk₂ F (fun x' y' ↦ (toFinsuppEquiv x' 0 * toFinsuppEquiv y' 0) • u (0 : A))
      (fun _ _ _ ↦ by simp [add_mul, add_smul])
      (fun _ _ _ ↦ by simp [mul_assoc, smul_smul])
      (fun _ _ _ ↦ by simp [mul_add, add_smul])
      (fun _ _ _ ↦ by simp [mul_left_comm, smul_smul])
  have heq : lhs = rhs := linearMap_ext_u fun a ↦ linearMap_ext_u fun b ↦ by
    simp only [lhs, rhs, LinearMap.mk₂_apply, stdZeroMul_u_u, toFinsuppEquiv_u]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp
    · simp [ha, hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]
    · simp [ha, Ne.symm ha]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

/-- Over any nontrivial commutative ring `F`, `Papers.arxiv_2302_00403.BlockAlg.stdZeroMul` is
nonzero. -/
theorem stdZeroMul_ne_zero [Nontrivial F] :
    (stdZeroMul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) ≠ 0 := by
  classical
  intro h
  have h0 := DFunLike.congr_fun (DFunLike.congr_fun h (u (0 : A))) (u (0 : A))
  simp only [stdZeroMul_u_u, and_self, ↓reduceIte, LinearMap.zero_apply] at h0
  exact u_ne_zero (F := F) (g := g) (f := f) (hf := hf) (hgf := hgf) (0 : A) h0

end StdZeroMul

section ExtensionAndPoisson

variable {F A : Type*} [Field F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

private lemma isCompl_span_u_zero_derivedSeries_one
    (hg : g = 0) (hfnd : IsNondegenerate f) :
    IsCompl (Submodule.span F {(u (0 : A) : BlockLie g f hf hgf)})
      (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule := by
  rw [derivedSeries_one_toSubmodule_eq_of_g_eq_zero hg hfnd]
  have hset : ({(u (0 : A) : BlockLie g f hf hgf)} : Set (BlockLie g f hf hgf)) =
      (u : A → BlockLie g f hf hgf) '' {a | a = 0} := by
    ext; simp
  refine ⟨Submodule.disjoint_def.mpr fun x hxV hxD ↦ ?_,
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · rw [hset, mem_span_u_iff] at hxV
    rw [mem_span_u_iff] at hxD
    apply ext_coeff
    intro a
    rw [map_zero, Finsupp.zero_apply]
    by_contra ha
    exact hxD a ha (hxV a ha)
  · refine Submodule.mem_sup.mpr ⟨toFinsuppEquiv x 0 • u (0 : A),
      Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      x - toFinsuppEquiv x 0 • u (0 : A), ?_, add_sub_cancel _ x⟩
    rw [mem_span_u_iff]
    intro a ha
    by_contra ha0
    simp only [Set.mem_ofPred_eq, not_not] at ha0
    subst ha0
    apply ha
    simp

private noncomputable def stdZeroStar (hg : g = 0) (hfnd : IsNondegenerate f) :
    Submodule.span F {(u (0 : A) : BlockLie g f hf hgf)} →ₗ[F]
      Submodule.span F {(u (0 : A) : BlockLie g f hf hgf)} →ₗ[F]
      LieAlgebra.center F (BlockLie g f hf hgf) :=
  have hz : (u (0 : A) : BlockLie g f hf hgf) ∈ LieAlgebra.center F (BlockLie g f hf hgf) := by
    rw [← LieSubmodule.mem_toSubmodule, center_toSubmodule_eq_of_g_eq_zero hg hfnd]
    exact Submodule.subset_span rfl
  LinearMap.mk₂ F
    (fun x y ↦ ⟨(toFinsuppEquiv x.1 0 * toFinsuppEquiv y.1 0) • u (0 : A),
      Submodule.smul_mem _ _ hz⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp [add_mul, add_smul]))
    (fun _ _ _ ↦ Subtype.ext (by simp [mul_assoc, smul_smul]))
    (fun _ _ _ ↦ Subtype.ext (by simp [mul_add, add_smul]))
    (fun _ _ _ ↦ Subtype.ext (by simp [mul_left_comm, smul_smul]))

private lemma stdZeroMul_eq_extensionByZero (hg : g = 0) (hfnd : IsNondegenerate f) :
    (stdZeroMul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) =
      LieAlgebra.extensionByZero
        (isCompl_span_u_zero_derivedSeries_one hg hfnd) (stdZeroStar hg hfnd) := by
  classical
  refine linearMap_ext_u fun a ↦ linearMap_ext_u fun b ↦ ?_
  let V : Submodule F (BlockLie g f hf hgf) :=
    Submodule.span F {(u (0 : A) : BlockLie g f hf hgf)}
  let hV := isCompl_span_u_zero_derivedSeries_one
    (F := F) (A := A) (hf := hf) (hgf := hgf) hg hfnd
  have hu0 : (u (0 : A) : BlockLie g f hf hgf) ∈ V := Submodule.subset_span rfl
  let v0 : V := ⟨u (0 : A), hu0⟩
  have hud : ∀ c : A, c ≠ 0 →
      (u c : BlockLie g f hf hgf) ∈ LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1 := by
    intro c hc
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_one_toSubmodule_eq_of_g_eq_zero hg hfnd]
    exact Submodule.subset_span ⟨c, hc, rfl⟩
  have h0d : (0 : BlockLie g f hf hgf) ∈
      LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1 := Submodule.zero_mem _
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb
    have h := LieAlgebra.extensionByZero_apply hV (stdZeroStar hg hfnd) v0 v0
    change LieAlgebra.extensionByZero hV (stdZeroStar hg hfnd)
        (u (0 : A) : BlockLie g f hf hgf) (u (0 : A) : BlockLie g f hf hgf) = _ at h
    rw [h]
    simp [stdZeroStar, v0]
  · subst ha
    have h := LieAlgebra.extensionByZero_add_apply hV (stdZeroStar hg hfnd) v0 0
      h0d (hud b hb)
    simp only [ZeroMemClass.coe_zero, zero_add, add_zero] at h
    change LieAlgebra.extensionByZero hV (stdZeroStar hg hfnd)
        (u (0 : A) : BlockLie g f hf hgf) (u b : BlockLie g f hf hgf) = _ at h
    rw [h]
    simp [stdZeroStar, hb]
  · subst hb
    have h := LieAlgebra.extensionByZero_add_apply hV (stdZeroStar hg hfnd) 0 v0
      (hud a ha) h0d
    simp only [ZeroMemClass.coe_zero, zero_add, add_zero] at h
    change LieAlgebra.extensionByZero hV (stdZeroStar hg hfnd)
        (u a : BlockLie g f hf hgf) (u (0 : A) : BlockLie g f hf hgf) = _ at h
    rw [h]
    simp [stdZeroStar, ha]
  · have h := LieAlgebra.extensionByZero_add_apply hV (stdZeroStar hg hfnd) 0 0
      (hud a ha) (hud b hb)
    simp only [ZeroMemClass.coe_zero, zero_add] at h
    rw [h]
    simp [stdZeroStar, ha]

private lemma isAssociative_stdZeroMul :
    ∀ x y z : BlockLie g f hf hgf,
      stdZeroMul (stdZeroMul x y) z = stdZeroMul x (stdZeroMul y z) := by
  intro x y z
  simp only [stdZeroMul_apply, LinearMap.smul_apply, map_smul, toFinsuppEquiv_u,
    Finsupp.single_eq_same, one_mul, smul_smul]
  congr 1
  ring

/-- When `g = 0` and `f` is non-degenerate over a field `F`,
`Papers.arxiv_2302_00403.BlockAlg.stdZeroMul` defines a transposed Poisson multiplication on
`BlockLie g f hf hgf`. -/
theorem isTransposedPoissonMul_stdZeroMul (hg : g = 0) (hfnd : IsNondegenerate f) :
    LieAlgebra.IsTransposedPoissonMul
      (stdZeroMul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) := by
  rw [stdZeroMul_eq_extensionByZero hg hfnd]
  refine LieAlgebra.isTransposedPoissonMul_extensionByZero
    (isCompl_span_u_zero_derivedSeries_one hg hfnd) (stdZeroStar hg hfnd)
    (fun x y ↦ Subtype.ext (by simp [stdZeroStar, mul_comm])) fun u v w ↦ ?_
  rw [← stdZeroMul_eq_extensionByZero hg hfnd]
  have huv : ((stdZeroStar hg hfnd u v : LieAlgebra.center F (BlockLie g f hf hgf)) :
      BlockLie g f hf hgf) =
      stdZeroMul (u : BlockLie g f hf hgf) (v : BlockLie g f hf hgf) := by
    simp [stdZeroStar, stdZeroMul_apply]
  have hvw : ((stdZeroStar hg hfnd v w : LieAlgebra.center F (BlockLie g f hf hgf)) :
      BlockLie g f hf hgf) =
      stdZeroMul (v : BlockLie g f hf hgf) (w : BlockLie g f hf hgf) := by
    simp [stdZeroStar, stdZeroMul_apply]
  rw [huv, hvw]
  exact isAssociative_stdZeroMul _ _ _

/-- When `g = 0` and `f` is non-degenerate over a field `F`,
`Papers.arxiv_2302_00403.BlockAlg.stdZeroMul` also defines a usual Poisson multiplication on
`BlockLie g f hf hgf`. -/
theorem isPoissonMul_stdZeroMul (hg : g = 0) (hfnd : IsNondegenerate f) :
    LieAlgebra.IsPoissonMul
      (stdZeroMul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) := by
  rw [stdZeroMul_eq_extensionByZero hg hfnd]
  refine LieAlgebra.isPoissonMul_extensionByZero
    (isCompl_span_u_zero_derivedSeries_one hg hfnd) (stdZeroStar hg hfnd)
    (fun x y ↦ Subtype.ext (by simp [stdZeroStar, mul_comm])) fun u v w ↦ ?_
  rw [← stdZeroMul_eq_extensionByZero hg hfnd]
  have huv : ((stdZeroStar hg hfnd u v : LieAlgebra.center F (BlockLie g f hf hgf)) :
      BlockLie g f hf hgf) =
      stdZeroMul (u : BlockLie g f hf hgf) (v : BlockLie g f hf hgf) := by
    simp [stdZeroStar, stdZeroMul_apply]
  have hvw : ((stdZeroStar hg hfnd v w : LieAlgebra.center F (BlockLie g f hf hgf)) :
      BlockLie g f hf hgf) =
      stdZeroMul (v : BlockLie g f hf hgf) (w : BlockLie g f hf hgf) := by
    simp [stdZeroStar, stdZeroMul_apply]
  rw [huv, hvw]
  exact isAssociative_stdZeroMul _ _ _

end ExtensionAndPoisson

section ClassificationCharZero

variable {F A : Type*} [Field F] [CharZero F] [AddCommGroup A] [Nontrivial A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- Classification of transposed Poisson structures on `BlockLie g f hf hgf` when `g = 0`, `f` is
non-degenerate, `char F = 0`, and `A` is nontrivial: `mul` is a transposed Poisson multiplication
iff `mul = l • stdZeroMul` for some `l : F`. -/
theorem isTransposedPoissonMul_iff_exists_smul_stdZeroMul_of_g_eq_zero
    (hg : g = 0) (hfnd : IsNondegenerate f)
    {mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} :
    LieAlgebra.IsTransposedPoissonMul mul ↔ ∃ l : F, mul = l • stdZeroMul := by
  classical
  constructor
  · intro hmul
    obtain ⟨hcomm, _, hΔ⟩ :=
      (Prelim.isTransposedPoissonMul_iff_forall_isDeltaDerivation two_ne_zero).mp hmul
    have hspan := deltaDerivationSubmodule_eq_span_id_alphaZero_of_g_eq_zero
      (hf := hf) (hgf := hgf) hg hfnd
    have hkl : ∀ a : A, ∃ k l : F,
        k • (LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) +
          l • alphaZero = mul (u a) := fun a ↦ by
      have hmem : mul (u a) ∈ Submodule.span F
          {(LinearMap.id : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf), alphaZero} := by
        rw [← hspan, LieAlgebra.mem_deltaDerivationSubmodule_iff]
        exact hΔ (u a)
      exact Submodule.mem_span_pair.mp hmem
    choose k l hkl using hkl
    have hmul_zero : ∀ a : A, mul (u a) (u (0 : A)) = (k a + l a) • u 0 := fun a ↦ by
      rw [← hkl a, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, alphaZero_u_zero, ← add_smul]
    have hmul_ne : ∀ a b : A, b ≠ 0 → mul (u a) (u b) = k a • u b := fun a b hb ↦ by
      rw [← hkl a, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, alphaZero_u_of_ne_zero hb, smul_zero, add_zero]
    have hinf : Infinite A := hfnd.infinite
    have hk_ne : ∀ a : A, a ≠ 0 → k a = 0 := by
      intro a ha
      obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({0, a} : Finset A)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      have heq : k a • (u b : BlockLie g f hf hgf) = k b • (u a : BlockLie g f hf hgf) := by
        rw [← hmul_ne a b hb.1, ← hmul_ne b a ha, hcomm (u a) (u b)]
      have hcoord := congrArg (fun z : BlockLie g f hf hgf ↦ toFinsuppEquiv z b) heq
      simp only [map_smul, toFinsuppEquiv_u, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
      rwa [Finsupp.single_eq_of_ne hb.2, mul_zero] at hcoord
    have hkl_ne : ∀ a : A, a ≠ 0 → k 0 = 0 ∧ l a = 0 := by
      intro a ha
      have heq : (k a + l a) • (u (0 : A) : BlockLie g f hf hgf) =
          k 0 • (u a : BlockLie g f hf hgf) := by
        rw [← hmul_zero a, ← hmul_ne 0 a ha, hcomm (u a) (u 0)]
      rw [hk_ne a ha, zero_add] at heq
      have h0 := congrArg (fun z : BlockLie g f hf hgf ↦ toFinsuppEquiv z 0) heq
      have ha' := congrArg (fun z : BlockLie g f hf hgf ↦ toFinsuppEquiv z a) heq
      simp only [map_smul, toFinsuppEquiv_u, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at h0 ha'
      rw [Finsupp.single_eq_of_ne (Ne.symm ha), mul_zero] at h0
      rw [Finsupp.single_eq_of_ne ha, mul_zero] at ha'
      exact ⟨ha'.symm, h0⟩
    obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
    have hk0 : k 0 = 0 := (hkl_ne a₀ ha₀).1
    refine ⟨l 0, linearMap_ext_u fun a ↦ linearMap_ext_u fun b ↦ ?_⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb
      simp [hmul_zero 0, hk0]
    · subst ha
      simp [hb, hmul_ne 0 b hb, hk0]
    · subst hb
      simp [ha, hmul_zero a, hk_ne a ha, (hkl_ne a ha).2]
    · simp [ha, hmul_ne a b hb, hk_ne a ha]
  · rintro ⟨l, rfl⟩
    exact (isTransposedPoissonMul_stdZeroMul hg hfnd).smul l

/-- Classification of transposed Poisson algebra structures on `BlockLie g f hf hgf` when `g = 0`,
`f` is non-degenerate, `char F = 0`, and `A` is nontrivial: `mul` defines a transposed Poisson
algebra iff `mul = l • stdZeroMul` for some `l ≠ 0`. -/
theorem isTransposedPoissonAlgebra_iff_exists_smul_stdZeroMul_of_g_eq_zero
    (hg : g = 0) (hfnd : IsNondegenerate f)
    {mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf} :
    LieAlgebra.IsTransposedPoissonAlgebra mul ↔ ∃ l : F, l ≠ 0 ∧ mul = l • stdZeroMul := by
  rw [Prelim.isTransposedPoissonAlgebra_iff_not_isLieAbelian,
    isTransposedPoissonMul_iff_exists_smul_stdZeroMul_of_g_eq_zero hg hfnd]
  constructor
  · rintro ⟨hne, _, l, rfl⟩
    refine ⟨l, fun hl ↦ hne (by subst hl; simp), rfl⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun h0 ↦ stdZeroMul_ne_zero (F := F) (A := A) (g := g) (f := f) (hf := hf)
      (hgf := hgf) ?_, not_isLieAbelian hfnd, l, rfl⟩
    have hinv := congrArg (fun m ↦ l⁻¹ • m) h0
    simpa [smul_smul, inv_mul_cancel₀ hl] using hinv

end ClassificationCharZero

section ScaleZero

variable {F A : Type*} [Field F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

private noncomputable def scaleZeroLin (c : F) :
    BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
  let _ := Classical.propDecidable
  (basis : Module.Basis A F (BlockLie g f hf hgf)).constr F fun a ↦
    if a = 0 then c • u 0 else u a

private lemma scaleZeroLin_u_zero (c : F) :
    (scaleZeroLin c : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (u (0 : A)) = c • u 0 := by
  let _ := Classical.propDecidable
  rw [scaleZeroLin, ← basis_apply (0 : A), Module.Basis.constr_basis]
  simp

private lemma scaleZeroLin_u_of_ne_zero (c : F) {a : A} (ha : a ≠ 0) :
    (scaleZeroLin c : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (u a) = u a := by
  let _ := Classical.propDecidable
  rw [scaleZeroLin, ← basis_apply a, Module.Basis.constr_basis]
  simp [ha]

private noncomputable def scaleZeroLieEquiv (hg : g = 0) {c : F} (hc : c ≠ 0) :
    BlockLie g f hf hgf ≃ₗ⁅F⁆ BlockLie g f hf hgf :=
  have hleft : ∀ x : BlockLie g f hf hgf, scaleZeroLin c⁻¹ (scaleZeroLin c x) = x := by
    have hcomp :
        (scaleZeroLin c⁻¹ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf).comp
          (scaleZeroLin c) = LinearMap.id := linearMap_ext_u fun a ↦ by
      by_cases ha : a = 0
      · subst ha
        simp [scaleZeroLin_u_zero, smul_smul, mul_inv_cancel₀ hc]
      · simp [scaleZeroLin_u_of_ne_zero _ ha]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  have hright : ∀ x : BlockLie g f hf hgf, scaleZeroLin c (scaleZeroLin c⁻¹ x) = x := by
    have hcomp :
        (scaleZeroLin c : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf).comp
          (scaleZeroLin c⁻¹) = LinearMap.id := linearMap_ext_u fun a ↦ by
      by_cases ha : a = 0
      · subst ha
        simp [scaleZeroLin_u_zero, smul_smul, inv_mul_cancel₀ hc]
      · simp [scaleZeroLin_u_of_ne_zero _ ha]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  have hlie_u : ∀ a b : A,
      (scaleZeroLin c : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf)
        ⁅(u a : BlockLie g f hf hgf), (u b : BlockLie g f hf hgf)⁆ =
      ⁅(scaleZeroLin c : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (u a),
        (scaleZeroLin c : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) (u b)⁆ := by
    intro a b
    have hg0 : ∀ z : A, g z = 0 := fun z ↦ by rw [hg]; rfl
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp
    · subst ha
      simp [scaleZeroLin_u_zero, scaleZeroLin_u_of_ne_zero _ hb, hg0 (-b)]
    · subst hb
      simp [scaleZeroLin_u_zero, scaleZeroLin_u_of_ne_zero _ ha, hg0 a]
    · rw [scaleZeroLin_u_of_ne_zero _ ha, scaleZeroLin_u_of_ne_zero _ hb, lie_u_u,
        hg0 (a - b), add_zero, map_smul]
      by_cases hab : a + b = 0
      · have hba : b = -a := eq_neg_of_add_eq_zero_right hab
        subst hba
        simp [hf a]
      · rw [scaleZeroLin_u_of_ne_zero _ hab]
  { toLinearMap := scaleZeroLin c
    invFun := scaleZeroLin c⁻¹
    left_inv := hleft
    right_inv := hright
    map_lie' := fun {x y} ↦ by
      have hq : ∀ b : A, ∀ x' : BlockLie g f hf hgf,
          scaleZeroLin c ⁅x', (u b : BlockLie g f hf hgf)⁆ =
            ⁅scaleZeroLin c x', scaleZeroLin c (u b)⁆ := fun b ↦ by
        let L1 : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
          { toFun := fun x' ↦ scaleZeroLin c ⁅x', (u b : BlockLie g f hf hgf)⁆
            map_add' := fun _ _ ↦ by simp [add_lie]
            map_smul' := fun _ _ ↦ by simp [smul_lie] }
        let R1 : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
          { toFun := fun x' ↦ ⁅scaleZeroLin c x', scaleZeroLin c (u b)⁆
            map_add' := fun _ _ ↦ by simp [add_lie]
            map_smul' := fun _ _ ↦ by simp [smul_lie] }
        exact fun x' ↦ DFunLike.congr_fun
          (linearMap_ext_u (φ₁ := L1) (φ₂ := R1) fun a ↦ hlie_u a b) x'
      let L2 : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
        { toFun := fun y' ↦ scaleZeroLin c ⁅x, y'⁆
          map_add' := fun _ _ ↦ by simp [lie_add]
          map_smul' := fun _ _ ↦ by simp [lie_smul] }
      let R2 : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
        { toFun := fun y' ↦ ⁅scaleZeroLin c x, scaleZeroLin c y'⁆
          map_add' := fun _ _ ↦ by simp [lie_add]
          map_smul' := fun _ _ ↦ by simp [lie_smul] }
      exact DFunLike.congr_fun
        (linearMap_ext_u (φ₁ := L2) (φ₂ := R2) fun b ↦ hq b x) y }

end ScaleZero

section ConjMulCharZero

variable {F A : Type*} [Field F] [CharZero F] [AddCommGroup A] [Nontrivial A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- Uniqueness up to isomorphism in : every nonzero transposed Poisson
multiplication `mul` on `BlockLie g f hf hgf` (`g = 0`, `f` non-degenerate, `char F = 0`,
`Nontrivial A`) is conjugate to `stdZeroMul` via the Lie automorphism `u 0 ↦ l⁻¹ • u 0` and
`u a ↦ u a` (`a ≠ 0`). -/
theorem exists_lieEquiv_conjMul_stdZeroMul_of_g_eq_zero
    (hg : g = 0) (hfnd : IsNondegenerate f)
    {mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) (hne : mul ≠ 0) :
    ∃ e : BlockLie g f hf hgf ≃ₗ⁅F⁆ BlockLie g f hf hgf,
      LieAlgebra.conjMul e stdZeroMul = mul := by
  classical
  obtain ⟨l, hl, rfl⟩ :=
    (isTransposedPoissonAlgebra_iff_exists_smul_stdZeroMul_of_g_eq_zero hg hfnd).mp
      (Prelim.isTransposedPoissonAlgebra_iff_not_isLieAbelian.mpr
        ⟨hne, not_isLieAbelian hfnd, hmul⟩)
  refine ⟨scaleZeroLieEquiv hg (inv_ne_zero hl), ?_⟩
  refine linearMap_ext_u fun a ↦ linearMap_ext_u fun b ↦ ?_
  rw [LieAlgebra.conjMul_apply]
  change scaleZeroLin l⁻¹ (stdZeroMul (scaleZeroLin (l⁻¹)⁻¹ (u a)) (scaleZeroLin (l⁻¹)⁻¹ (u b))) =
    l • stdZeroMul (u a) (u b)
  rw [inv_inv]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb
    simp only [scaleZeroLin_u_zero, LinearMap.smul_apply, stdZeroMul_apply, map_smul,
      toFinsuppEquiv_u, Finsupp.single_eq_same, mul_one, smul_smul]
    congr 1
    field_simp
  · subst ha
    simp [scaleZeroLin_u_zero, scaleZeroLin_u_of_ne_zero _ hb, stdZeroMul_apply,
      Ne.symm hb]
  · subst hb
    simp [scaleZeroLin_u_zero, scaleZeroLin_u_of_ne_zero _ ha, stdZeroMul_apply,
      Ne.symm ha]
  · simp [scaleZeroLin_u_of_ne_zero _ ha, scaleZeroLin_u_of_ne_zero _ hb,
      stdZeroMul_apply, Ne.symm ha]

/-- Uniqueness up to transposed Poisson equivalence in : every
nonzero transposed Poisson multiplication `mul` on `BlockLie g f hf hgf` (`g = 0`, `f`
non-degenerate, `char F = 0`, `Nontrivial A`) is equivalent to `stdZeroMul`. -/
theorem nonempty_transposedPoissonEquiv_stdZeroMul_of_g_eq_zero
    (hg : g = 0) (hfnd : IsNondegenerate f)
    {mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) (hne : mul ≠ 0) :
    Nonempty (LieAlgebra.TransposedPoissonEquiv
      (stdZeroMul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf)
      mul) := by
  obtain ⟨e, he⟩ := exists_lieEquiv_conjMul_stdZeroMul_of_g_eq_zero hg hfnd hmul hne
  exact ⟨LieAlgebra.transposedPoissonEquivOfConjMul e he⟩

end ConjMulCharZero

section ConcreteBAlgZero

/-- Classification of transposed Poisson algebra structures on the concrete Block Lie algebra
`BAlg ℚ 0`. -/
theorem isTransposedPoissonAlgebra_BAlg_zero_iff
    {mul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0} :
    LieAlgebra.IsTransposedPoissonAlgebra mul ↔
      ∃ l : ℚ, l ≠ 0 ∧ mul = l • (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) :=
  isTransposedPoissonAlgebra_iff_exists_smul_stdZeroMul_of_g_eq_zero
    blockG_rat_zero (isNondegenerate_blockF ℚ)

/-- Non-vacuity witness on `BAlg ℚ 0`: `BAlg ℚ 0` admits a genuine transposed Poisson algebra
structure (given by `Papers.arxiv_2302_00403.BlockAlg.stdZeroMul`). -/
theorem exists_isTransposedPoissonAlgebra_BAlg_zero :
    ∃ mul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0,
      LieAlgebra.IsTransposedPoissonAlgebra mul :=
  ⟨stdZeroMul,
    isTransposedPoissonAlgebra_BAlg_zero_iff.mpr ⟨1, one_ne_zero, (one_smul ℚ _).symm⟩⟩

/-- Standing-hypothesis non-vacuity check on `BAlg ℚ 0`: `ℤ × ℤ` is nontrivial,
`blockG (0 : ℚ) = 0`, `blockF ℚ` is non-degenerate, and `alphaZero` is a `2⁻¹`-derivation of
`BAlg ℚ 0`. -/
theorem bAlg_zero_standing_nonvacuity :
    Nontrivial (ℤ × ℤ) ∧
      blockG (0 : ℚ) = 0 ∧
      IsNondegenerate (blockF ℚ) ∧
      LieAlgebra.IsDeltaDerivation ((2 : ℚ)⁻¹)
        (alphaZero : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) :=
  ⟨inferInstance, blockG_rat_zero, isNondegenerate_blockF ℚ,
    isDeltaDerivation_alphaZero blockG_rat_zero (isNondegenerate_blockF ℚ)⟩

/-- Compiling counterexample to literal uniqueness (without "up to isomorphism") in
 and Theorem B(i): on `BAlg ℚ 0`, both `stdZeroMul` and
`(2 : ℚ) • stdZeroMul` are genuine transposed Poisson algebra multiplications, they are unequal as
bilinear multiplications, and they are equivalent via a transposed Poisson isomorphism. -/
theorem stdZeroMul_ne_two_smul_BAlg_zero :
    LieAlgebra.IsTransposedPoissonAlgebra
        (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) ∧
      LieAlgebra.IsTransposedPoissonAlgebra
        ((2 : ℚ) • (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0)) ∧
      (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) ≠ (2 : ℚ) • stdZeroMul ∧
      Nonempty (LieAlgebra.TransposedPoissonEquiv
        (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0)
        ((2 : ℚ) • (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0))) := by
  have h1 : LieAlgebra.IsTransposedPoissonAlgebra
      (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) :=
    isTransposedPoissonAlgebra_BAlg_zero_iff.mpr ⟨1, one_ne_zero, (one_smul ℚ _).symm⟩
  have h2 : LieAlgebra.IsTransposedPoissonAlgebra
      ((2 : ℚ) • (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0)) :=
    isTransposedPoissonAlgebra_BAlg_zero_iff.mpr ⟨2, by norm_num, rfl⟩
  have hne : (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) ≠ (2 : ℚ) • stdZeroMul := by
    intro heq
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun heq (u (0 : ℤ × ℤ))) (u (0 : ℤ × ℤ))
    simp only [stdZeroMul_u_u, LinearMap.smul_apply, and_self, ↓reduceIte] at h0
    have hc := congrArg (fun z : BAlg ℚ 0 ↦ toFinsuppEquiv z 0) h0
    simp only [toFinsuppEquiv_u, Finsupp.single_eq_same, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, mul_one] at hc
    norm_num at hc
  exact ⟨h1, h2, hne, nonempty_transposedPoissonEquiv_stdZeroMul_of_g_eq_zero
    blockG_rat_zero (isNondegenerate_blockF ℚ) h2.isTransposedPoissonMul h2.mul_ne_zero⟩

end ConcreteBAlgZero

end BlockAlg

end Papers.arxiv_2302_00403
