module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2310_02015.PEP.SlaterDuality
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# PEP Proof Structures: Algorithm Extensions, GFOM, Backtracking, and `Fin 2` Witness

Formalization of Section 4.2 of Baptiste Goujaud, Aymeric
Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in First-Order Optimization*
(`arXiv:2310.02015`, `arxiv_version.tex`), together with an
explicit strictly feasible `Fin 2` strong-duality witness.

## Main declarations

- `Papers.arxiv_2310_02015.pep_extension_to_grouped_algorithm`:
  relaxing individual algorithm constraints to their dual-weighted aggregation.
- `Papers.arxiv_2310_02015.gfom_orthogonality`,
  `Papers.arxiv_2310_02015.gfom_grouped_sum_eq_zero_of_explicit_update`,
  `Papers.arxiv_2310_02015.gfom_grouped_inner_eq_zero_of_explicit_update`:
  Greedy First-Order Method orthogonality constraints and explicit linear update
  annihilation of grouped GFOM multipliers.
- `Papers.arxiv_2310_02015.pep_extension_to_broader_class`:
  dropping inactive (`lamF k = 0`) function-class constraints.
- `Papers.arxiv_2310_02015.pep_backtracking_surrogate`:
  online backtracking line-search guarantee for any surrogate parameter validating active
  constraints.
- `Papers.arxiv_2310_02015.exists_slater_strong_duality_witness_fin_two`:
  explicit `Fin 2` PEP instance satisfying `PepHasPrimalSlater` and zero duality gap at `2`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2310.02015`, Section 4.2):

- Extension to broader sets of algorithms, Eq. `(9)`:
  `pep_extension_to_grouped_algorithm`, `gfom_orthogonality`,
  `gfom_grouped_sum_eq_zero_of_explicit_update`,
  `gfom_grouped_inner_eq_zero_of_explicit_update`.
- Extension to broader classes of functions: `pep_extension_to_broader_class`.
- Fewer class constraints / online backtracking (lines 408–423): `pep_backtracking_surrogate`.
- Concrete Slater strong-duality witness: `exists_slater_strong_duality_witness_fin_two`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Understanding proofs with PEPs: grouping, GFOM, broader classes, and backtracking -/

section ProofStructures

/-- **Extension to broader sets of algorithms**: a dual PEP certificate `(τ, lamF, lamA)` remains
valid for any `(F, G)` with `G ∈ ProperCone.psdCone n` satisfying the initialization, class
constraints, and solely the dual-weighted aggregated algorithm inequality. -/
theorem pep_extension_to_grouped_algorithm {p n κ ι : Type*}
    [Fintype p] [Fintype n] [Fintype κ] [Fintype ι]
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} {F : EuclideanSpace ℝ p} {G : Matrix.SymmFrobenius n}
    {τ : ℝ} {lamF : κ → ℝ} {lamA : ι → ℝ}
    (hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA)
    (hG : G ∈ ProperCone.psdCone n)
    (hI : pepEval vI MI F G ≤ Rsq)
    (hF : ∀ k, pepEval (vF k) (MF k) F G ≤ 0)
    (hA_agg : ∑ l, lamA l * pepEval (vA l) (MA l) F G ≤ 0) :
    pepEval vP MP F G ≤ τ * Rsq := by
  have hgen := pep_generic_proof_le hdual F hG
  rw [pepDualFeasible_iff] at hdual
  have hF_sum : ∑ k, lamF k * pepEval (vF k) (MF k) F G ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hdual.2.1 k) (hF k)
  have hI_le : τ * pepEval vI MI F G ≤ τ * Rsq := mul_le_mul_of_nonneg_left hI hdual.1
  linarith

/-- **GFOM orthogonality**: if `f` has gradient `g` on a real inner product space `E` and each
iterate `x (t + 1)` minimizes `f` over `x 0 + span {g (x 0), ..., g (x t)}`, then at every step
`t`, `g (x t)` is orthogonal to all prior gradients `g (x s)` (`s < t`) and to all displacement
vectors `x s - x 0` (`s ≤ t`). -/
theorem gfom_orthogonality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {x : ℕ → E}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hspan : ∀ t, x (t + 1) - x 0 ∈
      Submodule.span ℝ (Set.range fun s : Fin (t + 1) ↦ g (x s)))
    (hmin : ∀ t, IsMinOn f
      {y | y - x 0 ∈ Submodule.span ℝ (Set.range fun s : Fin (t + 1) ↦ g (x s))}
      (x (t + 1))) :
    ∀ t, (∀ s < t, ⟪g (x t), g (x s)⟫ = 0) ∧ (∀ s ≤ t, ⟪g (x t), x s - x 0⟫ = 0) := by
  have hortho : ∀ t u, u ∈ Submodule.span ℝ (Set.range fun s : Fin (t + 1) ↦ g (x s)) →
      ⟪g (x (t + 1)), u⟫ = 0 := by
    intro t u hu
    let V : Submodule ℝ E := Submodule.span ℝ (Set.range fun s : Fin (t + 1) ↦ g (x s))
    let φ : ℝ → E := fun r ↦ x (t + 1) + r • u
    have hφ0 : φ 0 = x (t + 1) := by simp [φ]
    have hloc : IsLocalMin (f ∘ φ) 0 := by
      refine Filter.Eventually.of_forall fun r ↦ ?_
      change f (φ 0) ≤ f (φ r)
      rw [hφ0]
      refine hmin t ?_
      change φ r - x 0 ∈ V
      have hsub : φ r - x 0 = (x (t + 1) - x 0) + r • u := by dsimp [φ]; abel
      rw [hsub]
      exact V.add_mem (hspan t) (V.smul_mem r hu)
    have hderiv_φ : HasDerivAt φ u 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ x (t + 1) + r • u) ((1 : ℝ) • u) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (x (t + 1))
      simpa only [one_smul] using h1
    have hderiv_comp : HasDerivAt (f ∘ φ) ⟪g (x (t + 1)), u⟫ 0 := by
      have hcomp := (hf (x (t + 1))).comp_hasDerivAt_of_eq 0 hderiv_φ hφ0.symm
      simpa only [innerSL_apply_apply] using hcomp
    exact hloc.hasDerivAt_eq_zero hderiv_comp
  intro t
  cases t with
  | zero =>
    refine ⟨fun s hs ↦ absurd hs (Nat.not_lt_zero s), fun s hs ↦ ?_⟩
    rw [Nat.eq_zero_of_le_zero hs, sub_self, inner_zero_right]
  | succ k =>
    refine ⟨fun s hs ↦ hortho k (g (x s)) (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩), fun s hs ↦ ?_⟩
    cases s with
    | zero => rw [sub_self, inner_zero_right]
    | succ m =>
      refine hortho k (x (m + 1) - x 0) ?_
      refine Submodule.span_mono ?_ (hspan m)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hs⟩, rfl⟩

/-- When `γ t t ≠ 0`, an explicit linear first-order update with step coefficients
`-γ t s / γ t t` and `-β t s / γ t t` annihilates the grouped GFOM vector
`∑ s < t, β t s • g s + ∑ s ≤ t, γ t s • (x s - x 0)`. -/
theorem gfom_grouped_sum_eq_zero_of_explicit_update {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x g : ℕ → E} {β γ : ℕ → ℕ → ℝ} {t : ℕ} (hγ : γ t t ≠ 0)
    (hx : x t = x 0 - ∑ s ∈ Finset.range t,
      ((γ t s / γ t t) • (x s - x 0) + (β t s / γ t t) • g s)) :
    ∑ s ∈ Finset.range t, β t s • g s + ∑ s ∈ Finset.range (t + 1), γ t s • (x s - x 0) = 0 := by
  have hsub : x t - x 0 = -∑ s ∈ Finset.range t,
      ((γ t s / γ t t) • (x s - x 0) + (β t s / γ t t) • g s) := by
    rw [hx, sub_sub_cancel_left]
  have hscale : γ t t • (x t - x 0) =
      -(∑ s ∈ Finset.range t, γ t s • (x s - x 0) + ∑ s ∈ Finset.range t, β t s • g s) := by
    rw [hsub, smul_neg, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hγ, mul_div_cancel₀ _ hγ]
  rw [Finset.sum_range_succ, hscale]
  abel

/-- Explicit linear update annihilation of the grouped GFOM inner-product constraint: when
`γ t t ≠ 0` and `x t` follows the explicit update induced by `(β, γ)`, the grouped inner product
`⟪g t, ∑ s < t, β t s • g s + ∑ s ≤ t, γ t s • (x s - x 0)⟫` vanishes. -/
theorem gfom_grouped_inner_eq_zero_of_explicit_update {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x g : ℕ → E} {β γ : ℕ → ℕ → ℝ} {t : ℕ} (hγ : γ t t ≠ 0)
    (hx : x t = x 0 - ∑ s ∈ Finset.range t,
      ((γ t s / γ t t) • (x s - x 0) + (β t s / γ t t) • g s)) :
    ⟪g t, ∑ s ∈ Finset.range t, β t s • g s +
      ∑ s ∈ Finset.range (t + 1), γ t s • (x s - x 0)⟫ = 0 := by
  rw [gfom_grouped_sum_eq_zero_of_explicit_update hγ hx, inner_zero_right]

/-- **Extension to broader classes of functions**: any class constraint whose dual multiplier
`lamF k` vanishes can be dropped without affecting the PEP worst-case guarantee
`pepEval vP MP F G ≤ τ * Rsq`. -/
theorem pep_extension_to_broader_class {p n κ ι : Type*}
    [Fintype p] [Fintype n] [Fintype κ] [Fintype ι]
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} {F : EuclideanSpace ℝ p} {G : Matrix.SymmFrobenius n}
    {τ : ℝ} {lamF : κ → ℝ} {lamA : ι → ℝ}
    (hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA)
    (hG : G ∈ ProperCone.psdCone n)
    (hI : pepEval vI MI F G ≤ Rsq)
    (hF_active : ∀ k, lamF k ≠ 0 → pepEval (vF k) (MF k) F G ≤ 0)
    (hA : ∀ l, pepEval (vA l) (MA l) F G ≤ 0) :
    pepEval vP MP F G ≤ τ * Rsq := by
  have hgen := pep_generic_proof_le hdual F hG
  rw [pepDualFeasible_iff] at hdual
  have hF_sum : ∑ k, lamF k * pepEval (vF k) (MF k) F G ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rcases eq_or_ne (lamF k) 0 with hk | hk
    · simp [hk]
    · exact mul_nonpos_of_nonneg_of_nonpos (hdual.2.1 k) (hF_active k hk)
  have hA_sum : ∑ l, lamA l * pepEval (vA l) (MA l) F G ≤ 0 :=
    Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hdual.2.2.1 l) (hA l)
  have hI_le : τ * pepEval vI MI F G ≤ τ * Rsq := mul_le_mul_of_nonneg_left hI hdual.1
  linarith

/-- **Online backtracking surrogate guarantee**: for a family of PEP constraints and dual
certificates parametrized by `L ∈ S`, if a surrogate parameter `Lhat ∈ S` validates every class
and algorithm constraint with nonzero dual multiplier at `(F, G)` (`G ∈ ProperCone.psdCone n`),
then the surrogate performance guarantee `pepEval (vP Lhat) (MP Lhat) F G ≤ τ Lhat *
pepEval (vI Lhat) (MI Lhat) F G` holds. -/
theorem pep_backtracking_surrogate {p n κ ι : Type*}
    [Fintype p] [Fintype n] [Fintype κ] [Fintype ι]
    {S : Set ℝ}
    {vP vI : ℝ → EuclideanSpace ℝ p} {MP MI : ℝ → Matrix.SymmFrobenius n}
    {vF : ℝ → κ → EuclideanSpace ℝ p} {MF : ℝ → κ → Matrix.SymmFrobenius n}
    {vA : ℝ → ι → EuclideanSpace ℝ p} {MA : ℝ → ι → Matrix.SymmFrobenius n}
    {τ : ℝ → ℝ} {lamF : ℝ → κ → ℝ} {lamA : ℝ → ι → ℝ}
    (hdual : ∀ L ∈ S, pepDualFeasible (vP L) (MP L) (vI L) (MI L)
      (vF L) (MF L) (vA L) (MA L) (τ L) (lamF L) (lamA L))
    {F : EuclideanSpace ℝ p} {G : Matrix.SymmFrobenius n}
    (hG : G ∈ ProperCone.psdCone n)
    {Lhat : ℝ} (hLhat : Lhat ∈ S)
    (hF_active : ∀ k, lamF Lhat k ≠ 0 → pepEval (vF Lhat k) (MF Lhat k) F G ≤ 0)
    (hA_active : ∀ l, lamA Lhat l ≠ 0 → pepEval (vA Lhat l) (MA Lhat l) F G ≤ 0) :
    pepEval (vP Lhat) (MP Lhat) F G ≤ τ Lhat * pepEval (vI Lhat) (MI Lhat) F G := by
  have hd := hdual Lhat hLhat
  have hgen := pep_generic_proof_le hd F hG
  rw [pepDualFeasible_iff] at hd
  have hF_sum : ∑ k, lamF Lhat k * pepEval (vF Lhat k) (MF Lhat k) F G ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rcases eq_or_ne (lamF Lhat k) 0 with hk | hk
    · simp [hk]
    · exact mul_nonpos_of_nonneg_of_nonpos (hd.2.1 k) (hF_active k hk)
  have hA_sum : ∑ l, lamA Lhat l * pepEval (vA Lhat l) (MA Lhat l) F G ≤ 0 := by
    refine Finset.sum_nonpos fun l _ ↦ ?_
    rcases eq_or_ne (lamA Lhat l) 0 with hl | hl
    · simp [hl]
    · exact mul_nonpos_of_nonneg_of_nonpos (hd.2.2.1 l) (hA_active l hl)
  linarith

end ProofStructures

/-! ### Concrete `Fin 2` intended-domain witness -/

section ConcreteWitness

/-- Concrete nontrivial `Fin 2` PEP instance with coupled `F ∈ ℝ²`, `G ∈ 𝕊²`, nonzero class and
algorithm constraints, a strict primal Slater point with `G₀ = I₂ ≻ 0`, and strictly positive
optimal dual multipliers `(τ, lamF, lamA) = (1, 1, 1)` attaining zero duality gap
`pepPrimalOptVal = pepDualOptVal = 2`. -/
theorem exists_slater_strong_duality_witness_fin_two :
    let vP : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let MP : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 1
    let vI : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let MI : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let vF : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[-1, 1]
    let MF : Fin 1 → Matrix.SymmFrobenius (Fin 2) :=
      fun _ ↦ (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1
    let vA : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 1]
    let MA : Fin 1 → Matrix.SymmFrobenius (Fin 2) :=
      fun _ ↦ (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1
    let Rsq : ℝ := 2
    PepHasPrimalSlater vI MI vF MF vA MA Rsq ∧
      pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq = (2 : EReal) ∧
      pepDualOptVal vP MP vI MI vF MF vA MA Rsq = (2 : EReal) := by
  intro vP MP vI MI vF MF vA MA Rsq
  let I₂ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
  have hI₂_pd : I₂.toMatrix.PosDef := by
    have hgram : gramSymm (EuclideanSpace.basisFun (Fin 2) ℝ) = I₂ := by
      ext i j
      rw [toMatrix_gramSymm, Matrix.gram_apply]
      simp only [I₂, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply,
        EuclideanSpace.basisFun_apply]
      rw [PiLp.inner_apply]
      fin_cases i <;> fin_cases j <;> simp
    rw [← hgram, posDef_toMatrix_gramSymm_iff_linearIndependent]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  have hSlater : PepHasPrimalSlater vI MI vF MF vA MA Rsq := by
    rw [pepHasPrimalSlater_iff]
    refine ⟨!₂[0, -2], I₂, hI₂_pd, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [pepEval_def, vI, MI, I₂, Matrix.SymmFrobenius.inner_symmSingle_self_right,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply_eq, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Rsq]
      norm_num
    · simp only [pepEval_def, vF, MF, I₂, inner_smul_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_right, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        Matrix.one_apply_eq, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [pepEval_def, vA, MA, I₂, inner_smul_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_right, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        Matrix.one_apply_eq, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  let Fstar : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  let Gstar : Matrix.SymmFrobenius (Fin 2) :=
    (2 : ℝ) • Matrix.SymmFrobenius.outerSelf (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))
  have hGstar_psd : Gstar ∈ ProperCone.psdCone (Fin 2) :=
    (ProperCone.psdCone (Fin 2)).smul_mem (ProperCone.outerSelf_mem_psdCone !₂[1, 1]) (by norm_num)
  have hP_feas : pepPrimalFeasible vI MI vF MF vA MA Rsq Fstar Gstar := by
    rw [pepPrimalFeasible_iff]
    refine ⟨hGstar_psd, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [pepEval_def, vI, MI, Fstar, Gstar, Rsq,
        Matrix.SymmFrobenius.inner_symmSingle_self_right, map_smul, Matrix.smul_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num
    · simp only [pepEval_def, vF, MF, Fstar, Gstar, inner_smul_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_right, map_smul, Matrix.smul_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num
    · simp only [pepEval_def, vA, MA, Fstar, Gstar, inner_smul_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_right, map_smul, Matrix.smul_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num
  have hP_val : pepEval vP MP Fstar Gstar = 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [pepEval_def, vP, MP, Fstar, Gstar,
      Matrix.SymmFrobenius.inner_symmSingle_right_of_ne h01, map_smul, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hD_feas : pepDualFeasible vP MP vI MI vF MF vA MA 1 (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [pepDualFeasible_iff]
    refine ⟨by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [vP, vI, vF, vA]; norm_num
    · have hS_eq : -(MP - (1 : ℝ) • MI - ∑ k : Fin 1, (1 : ℝ) • MF k -
          ∑ l : Fin 1, (1 : ℝ) • MA l) =
          Matrix.SymmFrobenius.outerSelf (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [MP, MI, MF, MA, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
      rw [hS_eq]
      exact ProperCone.outerSelf_mem_psdCone !₂[1, -1]
  have hle_P : (2 : EReal) ≤ pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq := by
    have h := le_pepPrimalOptVal_of_feasible (vP := vP) (MP := MP) hP_feas
    rw [hP_val] at h
    exact_mod_cast h
  have hD_le : pepDualOptVal vP MP vI MI vF MF vA MA Rsq ≤ (2 : EReal) := by
    have h := pepDualOptVal_le_of_feasible (Rsq := Rsq) hD_feas
    have htwo : ((1 : ℝ) * Rsq : EReal) = (2 : EReal) := by
      simp [Rsq]
      rfl
    rwa [htwo] at h
  have hweak := pepPrimalOptVal_le_pepDualOptVal vP MP vI MI vF MF vA MA Rsq
  refine ⟨hSlater, le_antisymm (hweak.trans hD_le) hle_P, le_antisymm hD_le (hle_P.trans hweak)⟩

/-- Concrete `Fin 2` PEP instance with an affine equality constraint `F₀ = 0` encoded as two
opposite inequalities (`pepEval !₂[1, 0] 0 F G ≤ 0` and `pepEval !₂[-1, 0] 0 F G ≤ 0`), so no
strict affine interior exists, yet the refined Slater condition `PepHasPrimalSlater` (`G₀ = I₂ ≻ 0`
with non-strict affine feasibility) holds and achieves zero duality gap
`pepPrimalOptVal = pepDualOptVal`. -/
theorem exists_slater_tight_eq_strong_duality_witness_fin_two :
    let vP : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let MP : Matrix.SymmFrobenius (Fin 2) := 0
    let vI : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let MI : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let vF : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 1]
    let MF : Fin 1 → Matrix.SymmFrobenius (Fin 2) :=
      fun _ ↦ -(Matrix.SymmFrobenius.symmSingle 1 1)
    let vA : Fin 2 → EuclideanSpace ℝ (Fin 2)
      | 0 => !₂[1, 0]
      | 1 => !₂[-1, 0]
    let MA : Fin 2 → Matrix.SymmFrobenius (Fin 2) := fun _ ↦ 0
    let Rsq : ℝ := 1
    (¬ ∃ F G, pepEval vI MI F G < Rsq ∧
        (∀ k, pepEval (vF k) (MF k) F G < 0) ∧ (∀ l, pepEval (vA l) (MA l) F G < 0)) ∧
      PepHasPrimalSlater vI MI vF MF vA MA Rsq ∧
      pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq =
        pepDualOptVal vP MP vI MI vF MF vA MA Rsq := by
  intro vP MP vI MI vF MF vA MA Rsq
  let I₂ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
  have hI₂_pd : I₂.toMatrix.PosDef := by
    have hgram : gramSymm (EuclideanSpace.basisFun (Fin 2) ℝ) = I₂ := by
      ext i j
      rw [toMatrix_gramSymm, Matrix.gram_apply]
      simp only [I₂, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply,
        EuclideanSpace.basisFun_apply]
      rw [PiLp.inner_apply]
      fin_cases i <;> fin_cases j <;> simp
    rw [← hgram, posDef_toMatrix_gramSymm_iff_linearIndependent]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  have hno_strict : ¬ ∃ F G, pepEval vI MI F G < Rsq ∧
      (∀ k, pepEval (vF k) (MF k) F G < 0) ∧ (∀ l, pepEval (vA l) (MA l) F G < 0) := by
    rintro ⟨F, G, -, -, hA⟩
    have h0 := hA 0
    have h1 := hA 1
    simp only [pepEval_def, vA, MA, inner_zero_right, add_zero, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    linarith
  have hSlater : PepHasPrimalSlater vI MI vF MF vA MA Rsq := by
    rw [pepHasPrimalSlater_iff]
    refine ⟨!₂[0, 1], I₂, hI₂_pd, ?_, fun _ ↦ ?_, fun l ↦ ?_⟩
    · simp only [pepEval_def, vI, MI, I₂,
        Matrix.SymmFrobenius.inner_symmSingle_self_right,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply_eq, Rsq,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [pepEval_def, vF, MF, I₂, inner_neg_right,
        Matrix.SymmFrobenius.inner_symmSingle_self_right,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply_eq, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    · fin_cases l <;>
        simp [pepEval_def, vA, MA, PiLp.inner_apply, Fin.sum_univ_two]
  exact ⟨hno_strict, hSlater, pepPrimalOptVal_eq_pepDualOptVal_of_slater hSlater⟩

end ConcreteWitness

end Papers.arxiv_2310_02015
