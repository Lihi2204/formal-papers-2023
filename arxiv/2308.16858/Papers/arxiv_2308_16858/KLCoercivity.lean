module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.OMinimalKL
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2308_16858.ProblemFormulation

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# O-Minimal KL Property, Coercivity, Uniqueness, and Theorem 1 Counterexamples

This module establishes the variational-analytic properties of `svmObjective` needed for global
convergence in Benfenati et al., *Majorization-Minimization for sparse SVMs* (`arXiv:2308.16858v1`),
under standard Lean axioms:

1. **$\mathbb{R}_{\mathrm{an},\exp}$ definability and Kurdyka–Łojasiewicz (KL) property**:
   `svmObjective` is definable in `Real.anExpOMinimalStructure` and satisfies
   `VariationalAnalysis.IsSubdiffKLFun` for the hyperbolic, Welsh, and zero potentials.
2. **Coercivity and 1-class counterexample**: when `φ ≥ 0` and `η > 0` (or when `φ` is the
   hyperbolic potential with `((0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η))` and `0 < δ`) and both
   label classes `y kPos = 1` and `y kNeg = -1` are nonempty, `svmObjective` tends to `atTop` along
   `cocompact`. Without both classes nonempty, coercivity and uniqueness fail.
3. **Strict convexity in `w`, stationarity, global uniqueness, and Theorem 1 refutation**:
   with hyperbolic potential and `((0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η))`, `0 < δ`, and both
   classes nonempty, `svmObjective` has a unique global minimizer (characterized by `svmGrad = 0`
   for any convex differentiable `φ` with `0 ≤ η`), even though `svmObjective` literally fails
   `StrongConvexOn` in the augmented vector `(w, β)` on separable datasets (constant in `β` on
   an interior margin interval). An explicit Welsh counterexample exhibits distinct stationary
   points including a non-minimizer.

## Main declarations

- **$\mathbb{R}_{\mathrm{an},\exp}$ definability & KL**:
  `isDefinableFun_svmObjective_of_isDefinableFun`, `isDefinableFun_svmObjective_hyperbolic`,
  `isDefinableFun_svmObjective_welsh`, `isDefinableFun_svmObjective_zero`,
  `isSubdiffKLFun_svmObjective_hyperbolic`, `isSubdiffKLFun_svmObjective_welsh`,
  `isSubdiffKLFun_svmObjective_zero`.
- **Coercivity & 1-class witness**: `continuous_svmObjective`,
  `tendsto_cocompact_svmObjective_of_pos_eta`, `tendsto_cocompact_svmObjective_hyperbolic`,
  `tendsto_cocompact_svmObjective_welsh`, `tendsto_cocompact_svmObjective_zero`,
  `exists_isMinOn_of_tendsto_cocompact`,
  `exists_not_tendsto_cocompact_and_not_unique_min_one_class`.
- **Strict `w`-convexity, uniqueness & counterexamples**: `strictConvexOn_hyperbolicPotential`,
  `strictConvexOn_regFunctional_hyperbolic`, `isMinOn_svmObjective_iff_svmGrad_eq_zero`,
  `exists_unique_isMinOn_svmObjective_hyperbolic`, `not_strongConvexOn_svmObjective_hyperbolic`,
  `exists_stationary_not_global_min_welsh`.

## Source correspondence

- Section 4.2.3, Theorem 1 (KL property): `isSubdiffKLFun_svmObjective_hyperbolic`,
  `isSubdiffKLFun_svmObjective_welsh`, `isSubdiffKLFun_svmObjective_zero`.
- Section 4.2.3, Theorem 1 (unique minimizer for hyperbolic potential):
  `tendsto_cocompact_svmObjective_hyperbolic`, `strictConvexOn_regFunctional_hyperbolic`,
  `isMinOn_svmObjective_iff_svmGrad_eq_zero`, `exists_unique_isMinOn_svmObjective_hyperbolic`.
- Section 4.2.3, Theorem 1 (nonconvex Welsh witness): `exists_stationary_not_global_min_welsh`.

## Mathematical notes

- Section 4.2.3, Theorem 1: The claim that `Φ` is strongly convex in `θ = (w, β)` when `η > 0`
  and `φ` is the hyperbolic potential is false even on linearly separable two-class datasets with
  all parameters strictly positive, because `dataFidelity` vanishes identically on strictly
  correctly classified regions and `extRegFunctional` does not depend on the bias `β`
  (`not_strongConvexOn_svmObjective_hyperbolic`). Moreover, coercivity and global uniqueness
  require both label classes to be nonempty
  (`exists_not_tendsto_cocompact_and_not_unique_min_one_class`).
-/

public section

open Filter Real.OMinimalStructure Set VariationalAnalysis
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2308_16858

/-! ### 1. O-Minimal Definability and Subdifferential KL Property -/

section DefinabilityAndKL

private lemma isDefinableFun_finset_sum {D : Real.OMinimalStructure} {ι : Type*}
    {n : ℕ} {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDefinableFun.const hU 0
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun z _ ↦ by
      simp [Finset.sum_insert ha]

private lemma isDefinableFun_hyperbolicPotential_1d (D : Real.OMinimalStructure) (lam δ : ℝ) :
    D.IsDefinableFun Set.univ (fun u : Fin 1 → ℝ ↦ hyperbolicPotential lam δ (u 0)) := by
  have hU := IsDefinable.univ D 1
  let P : MvPolynomial (Fin 1) ℝ := (MvPolynomial.X 0) ^ 2 + MvPolynomial.C (δ ^ 2)
  have hpoly : D.IsDefinableFun Set.univ (fun u : Fin 1 → ℝ ↦ (u 0) ^ 2 + δ ^ 2) :=
    (IsDefinableFun.of_mvPolynomial D hU P).congr fun u _ ↦ by simp [P]
  have hsqrt := hpoly.sqrt fun u _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ((IsDefinableFun.const hU lam).mul hsqrt).congr fun u _ ↦ by
    rw [hyperbolicPotential_def]

private lemma isDefinableFun_welshPotential_1d (lam δ : ℝ) :
    Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      (fun u : Fin 1 → ℝ ↦ welshPotential lam δ (u 0)) := by
  have hU := IsDefinable.univ Real.anExpOMinimalStructure 1
  let P : MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.C (-(1 / (2 * δ ^ 2))) * (MvPolynomial.X 0) ^ 2
  have harg : Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      (fun u : Fin 1 → ℝ ↦ -((u 0) ^ 2) / (2 * δ ^ 2)) :=
    (IsDefinableFun.of_mvPolynomial Real.anExpOMinimalStructure hU P).congr fun u _ ↦ by
      simp only [P, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
  have hexp_base : Real.anExpOMinimalStructure.IsDefinableFun Set.univ Real.expUnaryFun :=
    Real.isExpansion_exp_anExpOMinimalStructure Real.expUnaryFun_mem_expFunctionFamily
  have hexp : Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      (fun u : Fin 1 → ℝ ↦ Real.exp (-((u 0) ^ 2) / (2 * δ ^ 2))) :=
    (hexp_base.comp_map (f := fun u : Fin 1 → ℝ ↦ ![-((u 0) ^ 2) / (2 * δ ^ 2)])
      ⟨hU, fun i ↦ by fin_cases i; exact harg⟩ (fun _ _ ↦ trivial)).congr fun u _ ↦ by
      simp [Real.expUnaryFun_apply]
  exact ((IsDefinableFun.const hU lam).mul ((IsDefinableFun.const hU 1).sub hexp)).congr
    fun u _ ↦ by rw [welshPotential_def]

private lemma isDefinableFun_zero_1d (D : Real.OMinimalStructure) :
    D.IsDefinableFun Set.univ (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) :=
  IsDefinableFun.const (IsDefinable.univ D 1) 0

/-- If `u ↦ φ (u 0)` is definable on `Set.univ` in a geometric o-minimal structure `D`, then the
coordinate pullback of `svmObjective x y φ η` along `(WithLp.linearEquiv 2 ℝ _).symm` is
definable on `Set.univ` in `D`. -/
theorem isDefinableFun_svmObjective_of_isDefinableFun {D : Real.OMinimalStructure} {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {φ : ℝ → ℝ} (η : ℝ)
    (hφ : D.IsDefinableFun Set.univ (fun u : Fin 1 → ℝ ↦ φ (u 0))) :
    D.IsDefinableFun Set.univ
      ((svmObjective x y φ η) ∘
        (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearEquiv) := by
  have hU := IsDefinable.univ D (N + 1)
  let e := (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hdata : D.IsDefinableFun Set.univ (fun z : Fin (N + 1) → ℝ ↦
      ∑ k : Fin K, sqHingeLoss (y k * (⟪thetaW (e z), x k⟫_ℝ + thetaBeta (e z)))) := by
    refine isDefinableFun_finset_sum hU Finset.univ fun k _ ↦ ?_
    let Pk : MvPolynomial (Fin (N + 1)) ℝ :=
      MvPolynomial.C (y k) *
        ((∑ i : Fin N, MvPolynomial.C (x k i) * MvPolynomial.X i.castSucc) +
          MvPolynomial.X (Fin.last N))
    have hlin : D.IsDefinableFun Set.univ
        (fun z : Fin (N + 1) → ℝ ↦ y k * (⟪thetaW (e z), x k⟫_ℝ + thetaBeta (e z))) := by
      refine (IsDefinableFun.of_mvPolynomial D hU Pk).congr fun z _ ↦ ?_
      have hinner : ⟪thetaW (e z), x k⟫_ℝ = ∑ i : Fin N, x k i * z i.castSucc := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hwi : thetaW (e z) i = z i.castSucc := rfl
        rw [hwi]
      have hbeta : thetaBeta (e z) = z (Fin.last N) := rfl
      simp only [Pk, map_mul, map_add, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
        hinner, hbeta]
    have hhinge : D.IsDefinableFun Set.univ
        (fun z : Fin (N + 1) → ℝ ↦ hingeLoss (y k * (⟪thetaW (e z), x k⟫_ℝ + thetaBeta (e z)))) :=
      (((IsDefinableFun.const hU 1).sub hlin).sup (IsDefinableFun.const hU 0)).congr
        fun z _ ↦ by rw [hingeLoss_def]
    exact (hhinge.mul hhinge).congr fun z _ ↦ by rw [sqHingeLoss_def, sq]
  have hpot : D.IsDefinableFun Set.univ
      (fun z : Fin (N + 1) → ℝ ↦ ∑ i : Fin N, φ (thetaW (e z) i)) := by
    refine isDefinableFun_finset_sum hU Finset.univ fun i _ ↦ ?_
    exact (hφ.comp_map (f := fun z : Fin (N + 1) → ℝ ↦ ![z i.castSucc])
      ⟨hU, fun j ↦ by fin_cases j; exact IsDefinableFun.proj hU i.castSucc⟩
      (fun _ _ ↦ trivial)).congr fun z _ ↦ rfl
  let Pquad : MvPolynomial (Fin (N + 1)) ℝ :=
    MvPolynomial.C (η / 2) * ∑ i : Fin N, (MvPolynomial.X i.castSucc) ^ 2
  have hquad : D.IsDefinableFun Set.univ
      (fun z : Fin (N + 1) → ℝ ↦ (η / 2) * ‖thetaW (e z)‖ ^ 2) := by
    refine (IsDefinableFun.of_mvPolynomial D hU Pquad).congr fun z _ ↦ ?_
    have hnorm : ‖thetaW (e z)‖ ^ 2 = ∑ i : Fin N, (z i.castSucc) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwi : thetaW (e z) i = z i.castSucc := rfl
      rw [hwi, Real.norm_eq_abs, sq_abs]
    simp only [Pquad, map_mul, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hnorm]
  exact (hdata.add (hpot.add hquad)).congr fun z _ ↦ by
    change _ = svmObjective x y φ η (e z)
    rw [svmObjective_eq, regFunctional_def]

/-- `svmObjective` with the hyperbolic potential is globally definable in
`Real.anExpOMinimalStructure`. -/
theorem isDefinableFun_svmObjective_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (lam δ η : ℝ) :
    Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      ((svmObjective x y (hyperbolicPotential lam δ) η) ∘
        (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearEquiv) :=
  isDefinableFun_svmObjective_of_isDefinableFun x y η
    (isDefinableFun_hyperbolicPotential_1d Real.anExpOMinimalStructure lam δ)

/-- `svmObjective` with the Welsh potential is globally definable in
`Real.anExpOMinimalStructure`. -/
theorem isDefinableFun_svmObjective_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (lam δ η : ℝ) :
    Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      ((svmObjective x y (welshPotential lam δ) η) ∘
        (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearEquiv) :=
  isDefinableFun_svmObjective_of_isDefinableFun x y η (isDefinableFun_welshPotential_1d lam δ)

/-- `svmObjective` with the zero potential is globally definable in
`Real.anExpOMinimalStructure`. -/
theorem isDefinableFun_svmObjective_zero {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (η : ℝ) :
    Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      ((svmObjective x y (0 : ℝ → ℝ) η) ∘
        (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearEquiv) :=
  isDefinableFun_svmObjective_of_isDefinableFun x y η
    (isDefinableFun_zero_1d Real.anExpOMinimalStructure)

/-- For any `δ ≠ 0` and `lam, η : ℝ`, `svmObjective` with `hyperbolicPotential lam δ` satisfies
the subdifferential Kurdyka–Łojasiewicz property (`IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_svmObjective_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (lam : ℝ) {δ : ℝ} (_ : δ ≠ 0)
    (η : ℝ) :
    IsSubdiffKLFun (fun θ : EuclideanSpace ℝ (Fin (N + 1)) ↦
      (svmObjective x y (hyperbolicPotential lam δ) η θ : EReal)) :=
  isSubdiffKLFun_of_isAnExpDefinableEReal_comp
    (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearEquiv
    (isDefinableEReal_coe (isDefinableFun_svmObjective_hyperbolic x y lam δ η))

/-- For any `δ ≠ 0` and `lam, η : ℝ`, `svmObjective` with `welshPotential lam δ` satisfies the
subdifferential Kurdyka–Łojasiewicz property (`IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_svmObjective_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (lam : ℝ) {δ : ℝ} (_ : δ ≠ 0)
    (η : ℝ) :
    IsSubdiffKLFun (fun θ : EuclideanSpace ℝ (Fin (N + 1)) ↦
      (svmObjective x y (welshPotential lam δ) η θ : EReal)) :=
  isSubdiffKLFun_of_isAnExpDefinableEReal_comp
    (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearEquiv
    (isDefinableEReal_coe (isDefinableFun_svmObjective_welsh x y lam δ η))

/-- For any `η : ℝ`, `svmObjective` with zero potential satisfies the subdifferential
Kurdyka–Łojasiewicz property (`IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_svmObjective_zero {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (η : ℝ) :
    IsSubdiffKLFun (fun θ : EuclideanSpace ℝ (Fin (N + 1)) ↦
      (svmObjective x y (0 : ℝ → ℝ) η θ : EReal)) :=
  isSubdiffKLFun_of_isAnExpDefinableEReal_comp
    (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toContinuousLinearEquiv
    (isDefinableEReal_coe (isDefinableFun_svmObjective_zero x y η))

end DefinabilityAndKL

/-! ### 2. Coercivity, Global Existence, and One-Class Counterexamples -/

section Coercivity

/-- Continuity of `svmObjective x y φ η` whenever `φ : ℝ → ℝ` is continuous. -/
theorem continuous_svmObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (η : ℝ) :
    Continuous (svmObjective x y φ η) := by
  have hclm : Continuous (designMatrixCLM x y) := (designMatrixCLM x y).continuous
  have hsq : Continuous sqHingeLoss := by
    rw [show sqHingeLoss = fun v ↦ (max (1 - v) 0) ^ 2 from
      funext fun v ↦ by rw [sqHingeLoss_def, hingeLoss_def]]
    exact (((continuous_const.sub continuous_id).max continuous_const).pow 2)
  have hdata : Continuous (fun θ ↦ dataFidelity (designMatrixCLM x y θ)) := by
    have hdata_eq : (fun θ ↦ dataFidelity (designMatrixCLM x y θ)) =
        (fun v : EuclideanSpace ℝ (Fin K) ↦ ∑ k : Fin K, sqHingeLoss (v k)) ∘
          designMatrixCLM x y :=
      funext fun θ ↦ dataFidelity_def _
    have hsum : Continuous
        (fun v : EuclideanSpace ℝ (Fin K) ↦ ∑ k : Fin K, sqHingeLoss (v k)) :=
      continuous_finsetSum Finset.univ fun k _ ↦ hsq.comp (PiLp.continuous_apply 2 _ k)
    rw [hdata_eq]
    exact hsum.comp hclm
  have hreg : Continuous (extRegFunctional φ η (N := N)) := by
    have hreg_eq : (extRegFunctional φ η (N := N)) =
        (fun w : EuclideanSpace ℝ (Fin N) ↦
          (∑ i : Fin N, φ (w i)) + (η / 2) * ‖w‖ ^ 2) ∘ thetaW :=
      funext fun θ ↦ by
        simp only [Function.comp_def, extRegFunctional_def, regFunctional_def]
    have hw : Continuous (thetaW (N := N)) := (thetaWCLM N).continuous
    have hpot : Continuous (fun w : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, φ (w i)) :=
      continuous_finsetSum Finset.univ fun i _ ↦ hφ.comp (PiLp.continuous_apply 2 _ i)
    have hquad : Continuous (fun w : EuclideanSpace ℝ (Fin N) ↦ (η / 2) * ‖w‖ ^ 2) :=
      continuous_const.mul (continuous_norm.pow 2)
    rw [hreg_eq]
    exact (hpot.add hquad).comp hw
  rw [show svmObjective x y φ η =
      fun θ ↦ dataFidelity (designMatrixCLM x y θ) + extRegFunctional φ η θ from
    funext (svmObjective_def x y φ η)]
  exact hdata.add hreg

private lemma norm_le_of_thetaW_norm_le_of_sqHingeLoss_le {K N : ℕ}
    {x : Fin K → EuclideanSpace ℝ (Fin N)} {y : Fin K → ℝ} {M₀ Rw : ℝ}
    (hRw : 0 ≤ Rw) {kPos kNeg : Fin K} (hpos : y kPos = 1) (hneg : y kNeg = -1)
    {θ : EuclideanSpace ℝ (Fin (N + 1))} (hw : ‖thetaW θ‖ ≤ Rw)
    (hspos : sqHingeLoss (y kPos * (⟪thetaW θ, x kPos⟫_ℝ + thetaBeta θ)) ≤ M₀)
    (hsneg : sqHingeLoss (y kNeg * (⟪thetaW θ, x kNeg⟫_ℝ + thetaBeta θ)) ≤ M₀) :
    ‖θ‖ ≤ Real.sqrt (Rw ^ 2 + (1 + Rw * max ‖x kPos‖ ‖x kNeg‖ + Real.sqrt M₀) ^ 2) := by
  rw [hpos, one_mul, sqHingeLoss_def] at hspos
  rw [hneg, neg_one_mul, sqHingeLoss_def] at hsneg
  have h1 : 1 - (⟪thetaW θ, x kPos⟫_ℝ + thetaBeta θ) ≤ Real.sqrt M₀ :=
    (sub_le_hingeLoss _).trans (Real.le_sqrt_of_sq_le hspos)
  have h2 : 1 + (⟪thetaW θ, x kNeg⟫_ℝ + thetaBeta θ) ≤ Real.sqrt M₀ := by
    have := (sub_le_hingeLoss (-(⟪thetaW θ, x kNeg⟫_ℝ + thetaBeta θ))).trans
      (Real.le_sqrt_of_sq_le hsneg)
    linarith
  have hip : ⟪thetaW θ, x kPos⟫_ℝ ≤ Rw * max ‖x kPos‖ ‖x kNeg‖ := by
    calc ⟪thetaW θ, x kPos⟫_ℝ ≤ |⟪thetaW θ, x kPos⟫_ℝ| := le_abs_self _
      _ ≤ ‖thetaW θ‖ * ‖x kPos‖ := abs_real_inner_le_norm _ _
      _ ≤ Rw * max ‖x kPos‖ ‖x kNeg‖ :=
          mul_le_mul hw (le_max_left _ _) (norm_nonneg _) hRw
  have hin : -⟪thetaW θ, x kNeg⟫_ℝ ≤ Rw * max ‖x kPos‖ ‖x kNeg‖ := by
    calc -⟪thetaW θ, x kNeg⟫_ℝ ≤ |⟪thetaW θ, x kNeg⟫_ℝ| := neg_le_abs _
      _ ≤ ‖thetaW θ‖ * ‖x kNeg‖ := abs_real_inner_le_norm _ _
      _ ≤ Rw * max ‖x kPos‖ ‖x kNeg‖ :=
          mul_le_mul hw (le_max_right _ _) (norm_nonneg _) hRw
  have hbeta_abs : |thetaBeta θ| ≤ 1 + Rw * max ‖x kPos‖ ‖x kNeg‖ + Real.sqrt M₀ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : ‖θ‖ ^ 2 ≤ Rw ^ 2 + (1 + Rw * max ‖x kPos‖ ‖x kNeg‖ + Real.sqrt M₀) ^ 2 := by
    rw [norm_sq_eq_thetaW_add_thetaBeta]
    have hw_sq : ‖thetaW θ‖ ^ 2 ≤ Rw ^ 2 := by nlinarith [norm_nonneg (thetaW θ)]
    have hb_sq : (thetaBeta θ) ^ 2 ≤ (1 + Rw * max ‖x kPos‖ ‖x kNeg‖ + Real.sqrt M₀) ^ 2 := by
      have habs_nn : 0 ≤ 1 + Rw * max ‖x kPos‖ ‖x kNeg‖ + Real.sqrt M₀ := by positivity
      rw [← sq_abs (thetaBeta θ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hbeta_abs 2
    exact add_le_add hw_sq hb_sq
  exact Real.le_sqrt_of_sq_le hsq

private lemma tendsto_cocompact_svmObjective_of_bound {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {φ : ℝ → ℝ} (η : ℝ)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (hreg_nn : ∀ w : EuclideanSpace ℝ (Fin N), 0 ≤ regFunctional φ η w)
    (hw_bound : ∀ M₀ : ℝ, 0 ≤ M₀ → ∃ Rw : ℝ, 0 ≤ Rw ∧
      ∀ w : EuclideanSpace ℝ (Fin N), regFunctional φ η w ≤ M₀ → ‖w‖ ≤ Rw) :
    Tendsto (svmObjective x y φ η) (cocompact (EuclideanSpace ℝ (Fin (N + 1)))) atTop := by
  obtain ⟨kPos, hkPos⟩ := hpos
  obtain ⟨kNeg, hkNeg⟩ := hneg
  rw [tendsto_atTop]
  intro M
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  obtain ⟨Rw, hRw, hRw_le⟩ := hw_bound M₀ hM₀
  let R : ℝ := Real.sqrt (Rw ^ 2 + (1 + Rw * max ‖x kPos‖ ‖x kNeg‖ + Real.sqrt M₀) ^ 2)
  have hmem : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R)ᶜ ∈
      cocompact (EuclideanSpace ℝ (Fin (N + 1))) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R).compl_mem_cocompact
  filter_upwards [hmem] with θ hθ
  by_contra hlt
  push Not at hlt
  have hle : svmObjective x y φ η θ ≤ M₀ := hlt.le.trans (le_max_left M 0)
  rw [svmObjective_eq] at hle
  have hdata_nn : 0 ≤ ∑ k : Fin K, sqHingeLoss (y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ)) :=
    Finset.sum_nonneg fun _ _ ↦ sqHingeLoss_nonneg _
  have hreg_le : regFunctional φ η (thetaW θ) ≤ M₀ := by linarith
  have hdata_le : ∑ k : Fin K, sqHingeLoss (y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ)) ≤ M₀ := by
    linarith [hreg_nn (thetaW θ)]
  have hspos : sqHingeLoss (y kPos * (⟪thetaW θ, x kPos⟫_ℝ + thetaBeta θ)) ≤ M₀ :=
    (Finset.single_le_sum
      (f := fun k ↦ sqHingeLoss (y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ)))
      (fun k _ ↦ sqHingeLoss_nonneg _) (Finset.mem_univ kPos)).trans hdata_le
  have hsneg : sqHingeLoss (y kNeg * (⟪thetaW θ, x kNeg⟫_ℝ + thetaBeta θ)) ≤ M₀ :=
    (Finset.single_le_sum
      (f := fun k ↦ sqHingeLoss (y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ)))
      (fun k _ ↦ sqHingeLoss_nonneg _) (Finset.mem_univ kNeg)).trans hdata_le
  have hnorm_le := norm_le_of_thetaW_norm_le_of_sqHingeLoss_le hRw hkPos hkNeg
    (hRw_le (thetaW θ) hreg_le) hspos hsneg
  exact hθ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le)

/-- Coercivity of `svmObjective` when `φ ≥ 0`, `η > 0`, and both label classes are nonempty. -/
theorem tendsto_cocompact_svmObjective_of_pos_eta {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ w : ℝ, 0 ≤ φ w) {η : ℝ} (hη : 0 < η)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    Tendsto (svmObjective x y φ η) (cocompact (EuclideanSpace ℝ (Fin (N + 1)))) atTop := by
  refine tendsto_cocompact_svmObjective_of_bound x y η hpos hneg ?_ ?_
  · intro w
    rw [regFunctional_def]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hφ (w i)) (by positivity)
  · intro M₀ hM₀
    refine ⟨Real.sqrt (2 * M₀ / η), Real.sqrt_nonneg _, fun w hw ↦ ?_⟩
    have hpot_nn : 0 ≤ ∑ i : Fin N, φ (w i) := Finset.sum_nonneg fun i _ ↦ hφ (w i)
    rw [regFunctional_def] at hw
    have hquad : (η / 2) * ‖w‖ ^ 2 ≤ M₀ := by linarith
    have hsq : ‖w‖ ^ 2 ≤ 2 * M₀ / η := by
      rw [le_div_iff₀ hη]; linarith
    exact Real.le_sqrt_of_sq_le hsq

private lemma norm_le_sum_abs {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    ‖w‖ ≤ ∑ i : Fin N, |w i| := by
  have hsum_nn : 0 ≤ ∑ i : Fin N, |w i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖w‖ ^ 2 ≤ (∑ i : Fin N, |w i|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, sq (∑ i : Fin N, |w i|), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, ← sq_abs (w i), sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i)) (abs_nonneg (w i))
  exact le_trans (Real.le_sqrt_of_sq_le hsq) (by rw [Real.sqrt_sq hsum_nn])

/-- Coercivity of `svmObjective` with the hyperbolic potential under the sharp condition
`(0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)`, `0 < δ`, and both label classes nonempty. -/
theorem tendsto_cocompact_svmObjective_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (_hδ : 0 < δ)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    Tendsto (svmObjective x y (hyperbolicPotential lam δ) η)
      (cocompact (EuclideanSpace ℝ (Fin (N + 1)))) atTop := by
  rcases hpar with ⟨hlam, hη⟩ | ⟨hlam, hη⟩
  · refine tendsto_cocompact_svmObjective_of_bound x y η hpos hneg ?_ ?_
    · intro w
      have hpot_nn : 0 ≤ ∑ i : Fin N, hyperbolicPotential lam δ (w i) :=
        Finset.sum_nonneg fun i _ ↦ by
          rw [hyperbolicPotential_def]; exact mul_nonneg hlam.le (Real.sqrt_nonneg _)
      rw [regFunctional_def]
      exact add_nonneg hpot_nn (mul_nonneg (div_nonneg hη zero_le_two) (sq_nonneg _))
    · intro M₀ hM₀
      refine ⟨M₀ / lam, div_nonneg hM₀ hlam.le, fun w hw ↦ ?_⟩
      have hquad_nn : 0 ≤ (η / 2) * ‖w‖ ^ 2 := mul_nonneg (div_nonneg hη zero_le_two) (sq_nonneg _)
      have hsum_le : ∑ i : Fin N, hyperbolicPotential lam δ (w i) ≤ M₀ := by
        rw [regFunctional_def] at hw; linarith
      have habs_le : lam * ∑ i : Fin N, |w i| ≤ M₀ := by
        calc lam * ∑ i : Fin N, |w i|
            = ∑ i : Fin N, lam * |w i| := by rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin N, hyperbolicPotential lam δ (w i) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [hyperbolicPotential_def, ← Real.sqrt_sq_eq_abs (w i)]
              exact mul_le_mul_of_nonneg_left
                (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))) hlam.le
          _ ≤ M₀ := hsum_le
      have hnorm : lam * ‖w‖ ≤ M₀ :=
        (mul_le_mul_of_nonneg_left (norm_le_sum_abs w) hlam.le).trans habs_le
      exact (le_div_iff₀ hlam).mpr (by linarith)
  · refine tendsto_cocompact_svmObjective_of_pos_eta x y (φ := hyperbolicPotential lam δ)
      (fun w ↦ by rw [hyperbolicPotential_def]; exact mul_nonneg hlam (Real.sqrt_nonneg _))
      hη hpos hneg

/-- Coercivity of `svmObjective` with the Welsh potential when `0 ≤ lam`, `0 < δ`, `0 < η`, and
both label classes are nonempty. -/
theorem tendsto_cocompact_svmObjective_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η : ℝ}
    (hlam : 0 ≤ lam) (_ : 0 < δ) (hη : 0 < η)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    Tendsto (svmObjective x y (welshPotential lam δ) η)
      (cocompact (EuclideanSpace ℝ (Fin (N + 1)))) atTop := by
  refine tendsto_cocompact_svmObjective_of_pos_eta x y (fun w ↦ ?_) hη hpos hneg
  rw [welshPotential_def]
  have hexp : Real.exp (-(w ^ 2) / (2 * δ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w))
      (by positivity))
  exact mul_nonneg hlam (sub_nonneg.mpr hexp)

/-- Coercivity of `svmObjective` with zero potential (`L²` SVM) when `0 < η` and both label
classes are nonempty. -/
theorem tendsto_cocompact_svmObjective_zero {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {η : ℝ} (hη : 0 < η)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    Tendsto (svmObjective x y (0 : ℝ → ℝ) η)
      (cocompact (EuclideanSpace ℝ (Fin (N + 1)))) atTop :=
  tendsto_cocompact_svmObjective_of_pos_eta x y (fun _ ↦ le_rfl) hη hpos hneg

/-- Any continuous coercive functional on a proper normed additive group attains a global minimum
on `Set.univ`. -/
theorem exists_isMinOn_of_tendsto_cocompact {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_coer : Tendsto f (cocompact E) atTop) :
    ∃ θStar : E, IsMinOn f Set.univ θStar := by
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (tendsto_atTop.mp hf_coer (f 0)) (0 : E)
  let R' : ℝ := max R 0
  have hne : (Metric.closedBall (0 : E) R').Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  obtain ⟨θStar, _, hmin⟩ :=
    (isCompact_closedBall (0 : E) R').exists_isMinOn hne hf_cont.continuousOn
  refine ⟨θStar, fun θ _ ↦ ?_⟩
  by_cases hmem : θ ∈ Metric.closedBall (0 : E) R'
  · exact hmin hmem
  · have hθR : θ ∈ (Metric.closedBall (0 : E) R)ᶜ := fun hc ↦
      hmem (Metric.closedBall_subset_closedBall (le_max_left R 0) hc)
    exact (hmin (Metric.mem_closedBall_self (le_max_right R 0))).trans (hR hθR)

/-- One-class counterexample: when only class `+1` is present (`K = 1, N = 1, x = 0, y = 1`),
`svmObjective` with `hyperbolicPotential 1 1` and `η = 1` is constant with minimum value `1` on
all `(0, β)` with `β ≥ 1`, hence fails coercivity and has distinct global minimizers `(0, 1)` and
`(0, 2)`. -/
theorem exists_not_tendsto_cocompact_and_not_unique_min_one_class :
    ∃ (x : Fin 1 → EuclideanSpace ℝ (Fin 1)) (y : Fin 1 → ℝ)
      (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)),
      (∀ k, y k = 1) ∧
      ¬ Tendsto (svmObjective x y (hyperbolicPotential 1 1) 1)
          (cocompact (EuclideanSpace ℝ (Fin 2))) atTop ∧
      (∀ β : ℝ, 1 ≤ β →
        svmObjective x y (hyperbolicPotential 1 1) 1 (WithLp.toLp 2 ![0, β]) = 1) ∧
      θ₁ ≠ θ₂ ∧
      IsMinOn (svmObjective x y (hyperbolicPotential 1 1) 1) Set.univ θ₁ ∧
      IsMinOn (svmObjective x y (hyperbolicPotential 1 1) 1) Set.univ θ₂ := by
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := 0
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := svmObjective x y (hyperbolicPotential 1 1) 1
  have hval : ∀ β : ℝ, 1 ≤ β → Φ (WithLp.toLp 2 ![0, β]) = 1 := by
    intro β hβ
    have hw : thetaW (WithLp.toLp 2 ![0, β]) = 0 := by ext i; fin_cases i; simp
    have hb : thetaBeta (WithLp.toLp 2 ![0, β]) = β := by simp [thetaBeta_def]
    rw [show Φ (WithLp.toLp 2 ![0, β]) = svmObjective x y (hyperbolicPotential 1 1) 1
      (WithLp.toLp 2 ![0, β]) from rfl, svmObjective_eq, hw, hb]
    simp [x, y, sqHingeLoss_of_one_le hβ]
  have hlb : ∀ θ : EuclideanSpace ℝ (Fin 2), 1 ≤ Φ θ := by
    intro θ
    rw [show Φ θ = svmObjective x y (hyperbolicPotential 1 1) 1 θ from rfl, svmObjective_eq,
      regFunctional_def]
    have h1 : 0 ≤ ∑ k : Fin 1, sqHingeLoss (y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ)) :=
      Finset.sum_nonneg fun _ _ ↦ sqHingeLoss_nonneg _
    have h2 : 1 ≤ ∑ i : Fin 1, hyperbolicPotential 1 1 (thetaW θ i) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hyperbolicPotential_def, one_mul, one_pow]
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (thetaW θ 0)])
    have h3 : 0 ≤ ((1 : ℝ) / 2) * ‖thetaW θ‖ ^ 2 := by positivity
    linarith
  refine ⟨x, y, WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 2], fun _ ↦ rfl, ?_, hval, ?_, ?_, ?_⟩
  · intro hcoer
    obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
      (tendsto_atTop.mp hcoer 2) (0 : EuclideanSpace ℝ (Fin 2))
    let β : ℝ := max 1 (|R| + 1)
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, β]
    have hβ1 : 1 ≤ β := le_max_left _ _
    have hnorm : R < ‖θ‖ := by
      have hsq : ‖θ‖ ^ 2 = β ^ 2 := by
        simp [θ, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hnorm_eq : ‖θ‖ = β := by
        rw [← Real.sqrt_sq (norm_nonneg θ), hsq, Real.sqrt_sq (by linarith)]
      rw [hnorm_eq]
      exact lt_of_le_of_lt (le_abs_self R) (lt_of_lt_of_le (lt_add_one |R|) (le_max_right _ _))
    have hθC : θ ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ := fun hc ↦ by
      have hle : ‖θ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hc
      linarith
    have hge2 : 2 ≤ Φ θ := hR hθC
    rw [hval β hβ1] at hge2
    linarith
  · intro heq
    have h0 : (WithLp.toLp 2 ![0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 =
        (WithLp.toLp 2 ![0, (2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 := congr_fun (congr_arg _ heq) 1
    simp at h0
  · intro θ _
    change Φ (WithLp.toLp 2 ![0, 1]) ≤ Φ θ
    rw [hval 1 le_rfl]
    exact hlb θ
  · intro θ _
    change Φ (WithLp.toLp 2 ![0, 2]) ≤ Φ θ
    rw [hval 2 (by norm_num)]
    exact hlb θ

end Coercivity

/-! ### 3. Strict w-Convexity, Uniqueness, and Theorem 1 Counterexamples -/

section UniquenessAndCounterexamples

/-- For `lam > 0` and `δ > 0`, `hyperbolicPotential lam δ` is strictly convex on `ℝ`. -/
theorem strictConvexOn_hyperbolicPotential {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    StrictConvexOn ℝ Set.univ (hyperbolicPotential lam δ) := by
  refine StrictMono.strictConvexOn_univ_of_deriv
    ((contDiff_hyperbolicPotential lam hδ.ne').continuous) ?_
  refine strictMono_of_deriv_pos fun w ↦ ?_
  rw [(hasDerivAt_deriv_hyperbolicPotential lam hδ.ne' w).deriv]
  positivity

/-- Under `(0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)` and `0 < δ`, the feature-weight regularizer
`regFunctional (hyperbolicPotential lam δ) η` is strictly convex on `EuclideanSpace ℝ (Fin N)`. -/
theorem strictConvexOn_regFunctional_hyperbolic {N : ℕ} {lam δ η : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) :
    StrictConvexOn ℝ Set.univ (regFunctional (hyperbolicPotential lam δ) η (N := N)) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ i₀ : Fin N, w₁ i₀ ≠ w₂ i₀ := by
    by_contra hall
    push Not at hall
    exact hne (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hlam_nn : 0 ≤ lam := hpar.elim (fun h ↦ h.1.le) And.left
  have hη_nn : 0 ≤ η := hpar.elim And.right (fun h ↦ h.2.le)
  have hconv_hyp := convexOn_hyperbolicPotential hlam_nn hδ
  have hsq_le : ∀ x y : ℝ, (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := fun x y ↦ by
    have hb_eq : b = 1 - a := by linarith
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [hb_eq]; ring
    nlinarith [mul_nonneg ha.le hb.le, sq_nonneg (x - y)]
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      hyperbolicPotential lam δ ((a • w₁ + b • w₂) i) + (η / 2) * ((a • w₁ + b • w₂) i) ^ 2 ≤
        a * (hyperbolicPotential lam δ (w₁ i) + (η / 2) * (w₁ i) ^ 2) +
          b * (hyperbolicPotential lam δ (w₂ i) + (η / 2) * (w₂ i) ^ 2) := fun i _ ↦ by
    have hhi := @hconv_hyp.2 (w₁ i) trivial (w₂ i) trivial a b ha.le hb.le hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hhi ⊢
    nlinarith [hsq_le (w₁ i) (w₂ i), div_nonneg hη_nn zero_le_two]
  have hterm_lt :
      hyperbolicPotential lam δ ((a • w₁ + b • w₂) i₀) + (η / 2) * ((a • w₁ + b • w₂) i₀) ^ 2 <
        a * (hyperbolicPotential lam δ (w₁ i₀) + (η / 2) * (w₁ i₀) ^ 2) +
          b * (hyperbolicPotential lam δ (w₂ i₀) + (η / 2) * (w₂ i₀) ^ 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hpar with ⟨hlam, _⟩ | ⟨_, hη⟩
    · have hlt := @(strictConvexOn_hyperbolicPotential hlam hδ).2
        (w₁ i₀) trivial (w₂ i₀) trivial hi₀ a b ha hb hab
      simp only [smul_eq_mul] at hlt
      nlinarith [hsq_le (w₁ i₀) (w₂ i₀), div_nonneg hη_nn zero_le_two]
    · have hhi := @hconv_hyp.2 (w₁ i₀) trivial (w₂ i₀) trivial a b ha.le hb.le hab
      simp only [smul_eq_mul] at hhi
      have hdiff_ne : w₁ i₀ - w₂ i₀ ≠ 0 := sub_ne_zero.mpr hi₀
      have hb_eq : b = 1 - a := by linarith
      have hid : a * (w₁ i₀) ^ 2 + b * (w₂ i₀) ^ 2 - (a * w₁ i₀ + b * w₂ i₀) ^ 2 =
          a * b * (w₁ i₀ - w₂ i₀) ^ 2 := by rw [hb_eq]; ring
      have hsq_lt : (a * w₁ i₀ + b * w₂ i₀) ^ 2 < a * (w₁ i₀) ^ 2 + b * (w₂ i₀) ^ 2 := by
        have hpos_diff : 0 < a * b * (w₁ i₀ - w₂ i₀) ^ 2 := by positivity
        linarith
      nlinarith [div_pos hη zero_lt_two]
  rw [regFunctional_eq_sum, regFunctional_eq_sum, regFunctional_eq_sum]
  calc
    ∑ i : Fin N,
        (hyperbolicPotential lam δ ((a • w₁ + b • w₂) i) + (η / 2) * ((a • w₁ + b • w₂) i) ^ 2)
      < ∑ i : Fin N,
          (a * (hyperbolicPotential lam δ (w₁ i) + (η / 2) * (w₁ i) ^ 2) +
            b * (hyperbolicPotential lam δ (w₂ i) + (η / 2) * (w₂ i) ^ 2)) :=
        Finset.sum_lt_sum hterm_le ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
    _ = a • ∑ i : Fin N, (hyperbolicPotential lam δ (w₁ i) + (η / 2) * (w₁ i) ^ 2) +
          b • ∑ i : Fin N, (hyperbolicPotential lam δ (w₂ i) + (η / 2) * (w₂ i) ^ 2) := by
        simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- First-order global optimality characterization for convex differentiable potentials `φ` with
`0 ≤ η`: `θStar` minimizes `svmObjective x y φ η` on `Set.univ` iff `svmGrad x y φ η θStar = 0`. -/
theorem isMinOn_svmObjective_iff_svmGrad_eq_zero {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_diff : Differentiable ℝ φ)
    {η : ℝ} (hη : 0 ≤ η) (θStar : EuclideanSpace ℝ (Fin (N + 1))) :
    IsMinOn (svmObjective x y φ η) Set.univ θStar ↔ svmGrad x y φ η θStar = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (svmObjective x y φ η) θStar := hmin.isLocalMin Filter.univ_mem
    have hf0 := hloc.hasFDerivAt_eq_zero
      (hasGradientAt_svmObjective x y hφ_diff η θStar).hasFDerivAt
    have hinner : ⟪svmGrad x y φ η θStar, svmGrad x y φ η θStar⟫_ℝ = 0 := by
      have happ := DFunLike.congr_fun hf0 (svmGrad x y φ η θStar)
      simpa [InnerProductSpace.toDual_apply_apply] using happ
    exact inner_self_eq_zero.mp hinner
  · intro hgrad θ _
    let Φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := svmObjective x y φ η
    let γ : ℝ → EuclideanSpace ℝ (Fin (N + 1)) := fun t ↦ θStar + t • (θ - θStar)
    let g : ℝ → ℝ := Φ ∘ γ
    have hΦ_conv : ConvexOn ℝ Set.univ Φ := convexOn_svmObjective x y hφ_conv hη
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
      have hcomb : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
        simp only [γ, smul_eq_mul]
        calc θStar + (a * t₁ + b * t₂) • (θ - θStar)
            = (a + b) • θStar + (a • (t₁ • (θ - θStar)) + b • (t₂ • (θ - θStar))) := by
              rw [hab, one_smul, add_smul, mul_smul, mul_smul]
          _ = a • (θStar + t₁ • (θ - θStar)) + b • (θStar + t₂ • (θ - θStar)) := by
              rw [add_smul, smul_add, smul_add]; abel
      dsimp only [g, Function.comp_def]
      rw [hcomb]
      exact @hΦ_conv.2 (γ t₁) trivial (γ t₂) trivial a b ha hb hab
    have hγ_deriv : HasDerivAt γ (θ - θStar) 0 := by
      have hid := (hasDerivAt_id (0 : ℝ)).smul_const (θ - θStar)
      simpa [γ] using (hasDerivAt_const (0 : ℝ) θStar).fun_add hid
    have hg_deriv : HasDerivAt g 0 0 := by
      have hfd0 := (hasGradientAt_svmObjective x y hφ_diff η θStar).hasFDerivAt
      have hfd : HasFDerivAt Φ
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) (svmGrad x y φ η θStar))
          (γ 0) := by
        simpa [Φ, γ] using hfd0
      have hcomp := hfd.comp_hasDerivAt 0 hγ_deriv
      simpa [g, hgrad, InnerProductSpace.toDual_apply_apply] using hcomp
    have hslope_lim : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 0) :=
      (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
        (nhdsWithin_mono (s := Set.Ioi 0) 0 fun _ (ht : 0 < _) ↦ ht.ne')
    have hslope_le : ∀ᶠ t in 𝓝[>] 0, slope g 0 t ≤ g 1 - g 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hconv_t := @hg_conv.2 (1 : ℝ) trivial (0 : ℝ) trivial t (1 - t)
        ht0.le (by linarith) (by ring)
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hconv_t
      rw [slope_def_field, sub_zero, div_le_iff₀ ht0]
      linarith
    have hdiff_nn : 0 ≤ g 1 - g 0 := le_of_tendsto hslope_lim hslope_le
    have hle : g 0 ≤ g 1 := by linarith
    simpa [g, γ, Φ] using hle

private lemma sqHingeLoss_midpoint_eq_iff {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂) :
    sqHingeLoss ((s₁ + s₂) / 2) = (sqHingeLoss s₁ + sqHingeLoss s₂) / 2 ↔ 1 ≤ s₁ ∧ 1 ≤ s₂ := by
  constructor
  · intro heq
    have hcase : ∀ a b : ℝ, a < 1 → a ≠ b →
        sqHingeLoss ((a + b) / 2) < (sqHingeLoss a + sqHingeLoss b) / 2 := by
      intro a b ha hne_ab
      by_cases hb : b < 1
      · have hm : (a + b) / 2 < 1 := by linarith
        rw [sqHingeLoss_of_le_one hm.le, sqHingeLoss_of_le_one ha.le, sqHingeLoss_of_le_one hb.le]
        have hpos : 0 < (a - b) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne_ab)
        linarith
      · push Not at hb
        rw [sqHingeLoss_of_le_one ha.le, sqHingeLoss_of_one_le hb, add_zero]
        by_cases hm : 1 ≤ (a + b) / 2
        · rw [sqHingeLoss_of_one_le hm]
          have hpos : 0 < (1 - a) ^ 2 := sq_pos_iff.mpr (by linarith)
          linarith
        · push Not at hm
          rw [sqHingeLoss_of_le_one hm.le]
          have h1 : 0 < 1 - (a + b) / 2 := by linarith
          have h2 : 1 - (a + b) / 2 ≤ (1 - a) / 2 := by linarith
          have hsq : (1 - (a + b) / 2) ^ 2 ≤ ((1 - a) / 2) ^ 2 := by nlinarith
          have hpos : 0 < (1 - a) ^ 2 := sq_pos_iff.mpr (by linarith)
          linarith
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact (hcase s₁ s₂ (lt_of_not_ge h1) hne).ne heq
    · have := hcase s₂ s₁ (lt_of_not_ge h2) hne.symm
      rw [add_comm s₂ s₁, add_comm (sqHingeLoss s₂)] at this
      exact this.ne heq
  · rintro ⟨h1, h2⟩
    have hm : 1 ≤ (s₁ + s₂) / 2 := by linarith
    rw [sqHingeLoss_of_one_le h1, sqHingeLoss_of_one_le h2, sqHingeLoss_of_one_le hm]
    ring

/-- Under the sharp condition `(0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)`, `0 < δ`, and both label
classes nonempty (`(∃ kPos, y kPos = 1) ∧ (∃ kNeg, y kNeg = -1)`), `svmObjective` with the
hyperbolic potential admits a unique global minimizer on `EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem exists_unique_isMinOn_svmObjective_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    ∃! θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar := by
  let Φ := svmObjective x y (hyperbolicPotential lam δ) η
  have hcoer := tendsto_cocompact_svmObjective_hyperbolic x y hpar hδ hpos hneg
  have hcont := continuous_svmObjective x y (contDiff_hyperbolicPotential lam hδ.ne').continuous η
  obtain ⟨θ₀, hmin₀⟩ := exists_isMinOn_of_tendsto_cocompact hcont hcoer
  refine ⟨θ₀, hmin₀, fun θ₁ hmin₁ ↦ ?_⟩
  symm
  have hlam_nn : 0 ≤ lam := hpar.elim (fun h ↦ h.1.le) And.left
  have hη_nn : 0 ≤ η := hpar.elim And.right (fun h ↦ h.2.le)
  let θMid : EuclideanSpace ℝ (Fin (N + 1)) := (1 / 2 : ℝ) • θ₀ + (1 / 2 : ℝ) • θ₁
  have hval_eq : Φ θ₀ = Φ θ₁ := le_antisymm (hmin₀ trivial) (hmin₁ trivial)
  have hw_eq : thetaW θ₀ = thetaW θ₁ := by
    by_contra hw_ne
    have hw_mid : thetaW θMid = (1 / 2 : ℝ) • thetaW θ₀ + (1 / 2 : ℝ) • thetaW θ₁ := by
      ext i; simp [θMid]
    have hreg_lt : extRegFunctional (hyperbolicPotential lam δ) η θMid <
        (1 / 2 : ℝ) * extRegFunctional (hyperbolicPotential lam δ) η θ₀ +
          (1 / 2 : ℝ) * extRegFunctional (hyperbolicPotential lam δ) η θ₁ := by
      rw [extRegFunctional_def, extRegFunctional_def, extRegFunctional_def, hw_mid]
      simpa only [smul_eq_mul] using
        @(strictConvexOn_regFunctional_hyperbolic hpar hδ).2 (thetaW θ₀) trivial (thetaW θ₁)
          trivial hw_ne (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hdata_le : dataFidelity (designMatrixCLM x y θMid) ≤
        (1 / 2 : ℝ) * dataFidelity (designMatrixCLM x y θ₀) +
          (1 / 2 : ℝ) * dataFidelity (designMatrixCLM x y θ₁) := by
      have hlin : designMatrixCLM x y θMid =
          (1 / 2 : ℝ) • designMatrixCLM x y θ₀ + (1 / 2 : ℝ) • designMatrixCLM x y θ₁ := by
        simp [θMid, map_add, map_smul]
      rw [hlin]
      simpa only [smul_eq_mul] using
        @convexOn_dataFidelity.2 (designMatrixCLM x y θ₀) trivial (designMatrixCLM x y θ₁) trivial
          (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hΦ_lt : Φ θMid < (1 / 2 : ℝ) * Φ θ₀ + (1 / 2 : ℝ) * Φ θ₁ := by
      dsimp only [Φ]
      rw [svmObjective_def, svmObjective_def, svmObjective_def]
      linarith
    have hle₀ : Φ θ₀ ≤ Φ θMid := hmin₀ trivial
    linarith
  have hbeta_eq : thetaBeta θ₀ = thetaBeta θ₁ := by
    by_contra hbeta_ne
    have hw_mid : thetaW θMid = thetaW θ₀ := by
      ext i
      have hi : thetaW θ₀ i = thetaW θ₁ i := congr_arg (fun w ↦ w i) hw_eq
      simp only [thetaW_apply] at hi
      simp [θMid]
      linarith
    have hreg_eq : extRegFunctional (hyperbolicPotential lam δ) η θMid =
        (1 / 2 : ℝ) * extRegFunctional (hyperbolicPotential lam δ) η θ₀ +
          (1 / 2 : ℝ) * extRegFunctional (hyperbolicPotential lam δ) η θ₁ := by
      simp only [extRegFunctional_def, hw_mid, hw_eq]
      ring
    have hΦ_mid_le : Φ θMid ≤ (1 / 2 : ℝ) * Φ θ₀ + (1 / 2 : ℝ) * Φ θ₁ := by
      simpa only [θMid, smul_eq_mul] using
        @(convexOn_svmObjective x y (convexOn_hyperbolicPotential hlam_nn hδ) hη_nn).2
          θ₀ trivial θ₁ trivial (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hΦ_mid_eq : Φ θMid = (1 / 2 : ℝ) * Φ θ₀ + (1 / 2 : ℝ) * Φ θ₁ := by
      have hmid_ge : Φ θ₀ ≤ Φ θMid := hmin₀ (Set.mem_univ θMid)
      exact le_antisymm hΦ_mid_le (by linarith)
    have hdata_eq : dataFidelity (designMatrixCLM x y θMid) =
        (1 / 2 : ℝ) * dataFidelity (designMatrixCLM x y θ₀) +
          (1 / 2 : ℝ) * dataFidelity (designMatrixCLM x y θ₁) := by
      have h0 : Φ θ₀ = dataFidelity (designMatrixCLM x y θ₀) +
          extRegFunctional (hyperbolicPotential lam δ) η θ₀ := svmObjective_def _ _ _ _ _
      have h1 : Φ θ₁ = dataFidelity (designMatrixCLM x y θ₁) +
          extRegFunctional (hyperbolicPotential lam δ) η θ₁ := svmObjective_def _ _ _ _ _
      have hm : Φ θMid = dataFidelity (designMatrixCLM x y θMid) +
          extRegFunctional (hyperbolicPotential lam δ) η θMid := svmObjective_def _ _ _ _ _
      linarith
    have hterm_le : ∀ k : Fin K,
        sqHingeLoss (designMatrixCLM x y θMid k) ≤
          (sqHingeLoss (designMatrixCLM x y θ₀ k) +
            sqHingeLoss (designMatrixCLM x y θ₁ k)) / 2 := by
      intro k
      have hk_mid : designMatrixCLM x y θMid k =
          (1 / 2 : ℝ) * designMatrixCLM x y θ₀ k + (1 / 2 : ℝ) * designMatrixCLM x y θ₁ k := by
        simp [θMid, map_add, map_smul]
      rw [hk_mid]
      have hconv := @convexOn_sqHingeLoss.2 (designMatrixCLM x y θ₀ k) trivial
        (designMatrixCLM x y θ₁ k) trivial (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hconv
      linarith
    have hterm_eq : ∀ k : Fin K,
        sqHingeLoss ((designMatrixCLM x y θ₀ k + designMatrixCLM x y θ₁ k) / 2) =
          (sqHingeLoss (designMatrixCLM x y θ₀ k) +
            sqHingeLoss (designMatrixCLM x y θ₁ k)) / 2 := by
      have hsum_eq : ∑ k : Fin K, sqHingeLoss (designMatrixCLM x y θMid k) =
          ∑ k : Fin K, (sqHingeLoss (designMatrixCLM x y θ₀ k) +
            sqHingeLoss (designMatrixCLM x y θ₁ k)) / 2 := by
        simp only [dataFidelity_def] at hdata_eq
        rw [hdata_eq]
        simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      intro k
      by_contra hne_k
      have hk_lt : sqHingeLoss (designMatrixCLM x y θMid k) <
          (sqHingeLoss (designMatrixCLM x y θ₀ k) +
            sqHingeLoss (designMatrixCLM x y θ₁ k)) / 2 :=
        lt_of_le_of_ne (hterm_le k) (by
          simpa only [show designMatrixCLM x y θMid k =
            (designMatrixCLM x y θ₀ k + designMatrixCLM x y θ₁ k) / 2 by
              simp [θMid, map_add, map_smul]; ring] using hne_k)
      have hlt_sum := Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨k, Finset.mem_univ k, hk_lt⟩
      linarith
    have hge1 : ∀ k : Fin K, y k ≠ 0 →
        1 ≤ designMatrixCLM x y θ₀ k ∧ 1 ≤ designMatrixCLM x y θ₁ k ∧
          1 < designMatrixCLM x y θMid k := by
      intro k hyk
      have hne_s : designMatrixCLM x y θ₀ k ≠ designMatrixCLM x y θ₁ k := by
        simp only [designMatrixCLM_apply, hw_eq]
        intro heq
        have hsum_eq := mul_left_cancel₀ hyk heq
        exact hbeta_ne (by linarith)
      have h12 := (sqHingeLoss_midpoint_eq_iff hne_s).mp (hterm_eq k)
      have hm_eq : designMatrixCLM x y θMid k =
          (designMatrixCLM x y θ₀ k + designMatrixCLM x y θ₁ k) / 2 := by
        simp [θMid, map_add, map_smul]; ring
      refine ⟨h12.1, h12.2, ?_⟩
      rw [hm_eq]
      rcases eq_or_lt_of_le h12.1 with heq1 | hlt1
      · have hlt2 : 1 < designMatrixCLM x y θ₁ k :=
          lt_of_le_of_ne h12.2 (fun h ↦ hne_s (heq1.symm.trans h))
        linarith
      · linarith
    obtain ⟨kPos, hkPos⟩ := hpos
    obtain ⟨kNeg, hkNeg⟩ := hneg
    by_cases hw0 : thetaW θ₀ = 0
    · have hpos1 := (hge1 kPos (by rw [hkPos]; norm_num)).1
      have hneg1 := (hge1 kNeg (by rw [hkNeg]; norm_num)).1
      simp only [designMatrixCLM_apply, hkPos, hkNeg, hw0, inner_zero_left, zero_add, one_mul,
        neg_one_mul] at hpos1 hneg1
      linarith
    · let S : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ y k ≠ 0)
      have hSne : S.Nonempty := ⟨kPos, Finset.mem_filter.mpr ⟨Finset.mem_univ kPos, by
        rw [hkPos]; norm_num⟩⟩
      let m : ℝ := S.sup' hSne (fun k ↦ 1 / designMatrixCLM x y θMid k)
      have hm_lt : m < 1 := by
        rw [Finset.sup'_lt_iff]
        intro k hk
        have hyk : y k ≠ 0 := (Finset.mem_filter.mp hk).2
        have hm1 : 1 < designMatrixCLM x y θMid k := (hge1 k hyk).2.2
        exact (div_lt_one (by linarith)).mpr hm1
      have hm_pos : 0 < m := by
        have hm1 : 1 < designMatrixCLM x y θMid kPos :=
          (hge1 kPos (by rw [hkPos]; norm_num)).2.2
        exact lt_of_lt_of_le (div_pos zero_lt_one (by linarith))
          (Finset.le_sup' (fun k ↦ 1 / designMatrixCLM x y θMid k) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ kPos, by rw [hkPos]; norm_num⟩))
      let c : ℝ := (1 + m) / 2
      have hc_pos : 0 < c := by dsimp [c]; linarith
      have hc_lt : c < 1 := by dsimp [c]; linarith
      have hdata_c : dataFidelity (designMatrixCLM x y (c • θMid)) =
          dataFidelity (designMatrixCLM x y θMid) := by
        simp only [dataFidelity_def, map_smul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hyk : y k = 0
        · simp [designMatrixCLM_apply, hyk]
        · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hyk⟩
          have hm_le : 1 / designMatrixCLM x y θMid k ≤ m :=
            Finset.le_sup' (fun j ↦ 1 / designMatrixCLM x y θMid j) hkS
          have hmid_pos : 0 < designMatrixCLM x y θMid k := by linarith [(hge1 k hyk).2.2]
          have hc_ge : 1 ≤ c * designMatrixCLM x y θMid k := by
            have hle_c : 1 / designMatrixCLM x y θMid k ≤ c := by dsimp [c]; linarith
            exact (div_le_iff₀ hmid_pos).mp hle_c
          have hmid_ge : 1 ≤ designMatrixCLM x y θMid k := (hge1 k hyk).2.2.le
          simp only [PiLp.smul_apply, smul_eq_mul]
          rw [sqHingeLoss_of_one_le hc_ge, sqHingeLoss_of_one_le hmid_ge]
      have hreg_c : extRegFunctional (hyperbolicPotential lam δ) η (c • θMid) <
          extRegFunctional (hyperbolicPotential lam δ) η θMid := by
        have hw_c : thetaW (c • θMid) = c • thetaW θMid := by ext i; simp
        rw [extRegFunctional_def, extRegFunctional_def, hw_c, regFunctional_eq_sum,
          regFunctional_eq_sum]
        have hw_mid_ne : thetaW θMid ≠ 0 := by rw [hw_mid]; exact hw0
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, thetaW θMid i₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hw_mid_ne (by ext i; exact hall i)
        have hle_i : ∀ i : Fin N,
            hyperbolicPotential lam δ ((c • thetaW θMid) i) +
                (η / 2) * ((c • thetaW θMid) i) ^ 2 ≤
              hyperbolicPotential lam δ (thetaW θMid i) + (η / 2) * (thetaW θMid i) ^ 2 := by
          intro i
          simp only [PiLp.smul_apply, smul_eq_mul, hyperbolicPotential_def]
          have hsq : (c * thetaW θMid i) ^ 2 ≤ (thetaW θMid i) ^ 2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
          have hsqrt : lam * Real.sqrt ((c * thetaW θMid i) ^ 2 + δ ^ 2) ≤
              lam * Real.sqrt ((thetaW θMid i) ^ 2 + δ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hlam_nn
          nlinarith [div_nonneg hη_nn zero_le_two]
        have hlt_i₀ :
            hyperbolicPotential lam δ ((c • thetaW θMid) i₀) +
                (η / 2) * ((c • thetaW θMid) i₀) ^ 2 <
              hyperbolicPotential lam δ (thetaW θMid i₀) + (η / 2) * (thetaW θMid i₀) ^ 2 := by
          simp only [PiLp.smul_apply, smul_eq_mul, hyperbolicPotential_def]
          have hsq_pos : 0 < (thetaW θMid i₀) ^ 2 := sq_pos_iff.mpr hi₀
          have hc2_lt : c ^ 2 < 1 := by nlinarith
          have hsq_lt : (c * thetaW θMid i₀) ^ 2 < (thetaW θMid i₀) ^ 2 := by
            rw [mul_pow]; nlinarith
          rcases hpar with ⟨hlam, _⟩ | ⟨_, hη⟩
          · have hsqrt_lt : Real.sqrt ((c * thetaW θMid i₀) ^ 2 + δ ^ 2) <
                Real.sqrt ((thetaW θMid i₀) ^ 2 + δ ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) (by linarith)
            have hpot_lt := mul_lt_mul_of_pos_left hsqrt_lt hlam
            nlinarith [div_nonneg hη_nn zero_le_two]
          · have hsqrt_le : lam * Real.sqrt ((c * thetaW θMid i₀) ^ 2 + δ ^ 2) ≤
                lam * Real.sqrt ((thetaW θMid i₀) ^ 2 + δ ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hlam_nn
            have hquad_lt : (η / 2) * (c * thetaW θMid i₀) ^ 2 <
                (η / 2) * (thetaW θMid i₀) ^ 2 :=
              mul_lt_mul_of_pos_left hsq_lt (div_pos hη zero_lt_two)
            linarith
        exact Finset.sum_lt_sum (fun i _ ↦ hle_i i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
      have hΦ_lt : Φ (c • θMid) < Φ θMid := by
        dsimp only [Φ]
        rw [svmObjective_def, svmObjective_def, hdata_c]
        linarith [hreg_c]
      have hmin_mid : Φ θ₀ ≤ Φ (c • θMid) := hmin₀ trivial
      linarith
  ext j
  induction j using Fin.lastCases with
  | last => exact hbeta_eq
  | cast i => exact congr_arg (fun w ↦ w i) hw_eq

/-- Refutation of literal strong convexity in `θ = (w, β)`: even on a linearly separable two-class
dataset (`x 0 = !₂[1], x 1 = !₂[-1], y 0 = 1, y 1 = -1`) with `lam = δ = η = 1`, `svmObjective` is
constant in `β` on `|β| ≤ 1 / 2` at `w = !₂[2]`, and therefore fails `StrongConvexOn Set.univ c`
for every `c > 0`. -/
theorem not_strongConvexOn_svmObjective_hyperbolic :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (y : Fin 2 → ℝ),
      (∀ k, y k ∈ ({-1, 1} : Set ℝ)) ∧
      (∃ kPos, y kPos = 1) ∧
      (∃ kNeg, y kNeg = -1) ∧
      (∀ β : ℝ, |β| ≤ 1 / 2 →
        svmObjective x y (hyperbolicPotential 1 1) 1 (WithLp.toLp 2 ![2, β]) =
          svmObjective x y (hyperbolicPotential 1 1) 1 (WithLp.toLp 2 ![2, 0])) ∧
      (∀ c : ℝ, 0 < c →
        ¬ StrongConvexOn Set.univ c (svmObjective x y (hyperbolicPotential 1 1) 1)) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  let y : Fin 2 → ℝ := ![1, -1]
  have hflat : ∀ β : ℝ, |β| ≤ 1 / 2 →
      svmObjective x y (hyperbolicPotential 1 1) 1 (WithLp.toLp 2 ![2, β]) =
        svmObjective x y (hyperbolicPotential 1 1) 1 (WithLp.toLp 2 ![2, 0]) := by
    intro β hβ
    obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hβ
    have hw_eq : ∀ b : ℝ, thetaW (WithLp.toLp 2 ![2, b]) = WithLp.toLp 2 ![2] := fun b ↦ by
      ext i; fin_cases i; simp
    have hb_eq : ∀ b : ℝ, thetaBeta (WithLp.toLp 2 ![2, b]) = b := fun b ↦ by
      simp [thetaBeta_def]
    have hdata_zero : ∀ b : ℝ, |b| ≤ 1 / 2 →
        ∑ k : Fin 2, sqHingeLoss (y k *
          (⟪thetaW (WithLp.toLp 2 ![2, b]), x k⟫_ℝ + thetaBeta (WithLp.toLp 2 ![2, b]))) = 0 := by
      intro b hb
      obtain ⟨h1, h2⟩ := abs_le.mp hb
      rw [Fin.sum_univ_two, hw_eq, hb_eq]
      have h0_ge : 1 ≤ y 0 * (⟪(WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)), x 0⟫_ℝ + b) := by
        simp [x, y, PiLp.inner_apply]; linarith
      have h1_ge : 1 ≤ y 1 * (⟪(WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)), x 1⟫_ℝ + b) := by
        simp [x, y, PiLp.inner_apply]; linarith
      rw [sqHingeLoss_of_one_le h0_ge, sqHingeLoss_of_one_le h1_ge, add_zero]
    rw [svmObjective_eq, svmObjective_eq, hdata_zero β hβ,
      hdata_zero 0 (by norm_num), zero_add, zero_add, hw_eq, hw_eq]
  refine ⟨x, y, fun k ↦ by fin_cases k <;> simp [y], ⟨0, rfl⟩, ⟨1, rfl⟩, hflat, ?_⟩
  intro c hc hstrong
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1 / 2]
  let θ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1 / 2]
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hmid : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ = θ₀ := by
    ext i; fin_cases i <;> simp [θ₁, θ₂, θ₀] <;> norm_num
  have hnorm_sq : ‖θ₁ - θ₂‖ ^ 2 = 1 := by
    simp [θ₁, θ₂, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num
  have hineq := @hstrong.2 θ₁ trivial θ₂ trivial (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hineq
  rw [hmid, hnorm_sq] at hineq
  have hv₁ : svmObjective x y (hyperbolicPotential 1 1) 1 θ₁ =
      svmObjective x y (hyperbolicPotential 1 1) 1 θ₀ :=
    hflat (-1 / 2) (by norm_num)
  have hv₂ : svmObjective x y (hyperbolicPotential 1 1) 1 θ₂ =
      svmObjective x y (hyperbolicPotential 1 1) 1 θ₀ :=
    hflat (1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  rw [hv₁, hv₂] at hineq
  linarith

/-- Nonconvex Welsh witness: on a symmetric two-class 1D dataset (`K = 2, N = 1`) with strictly
positive parameters `lam = 2, δ = 1/6, η = 1/2`, `svmObjective` admits two distinct stationary
points `θ₁ ≠ θ₂` (`svmGrad ... = 0`), of which `θ₁` fails to be a global minimizer. -/
theorem exists_stationary_not_global_min_welsh :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (y : Fin 2 → ℝ) (lam δ η : ℝ)
      (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)),
      (∀ k, y k ∈ ({-1, 1} : Set ℝ)) ∧
      (∃ kPos, y kPos = 1) ∧
      (∃ kNeg, y kNeg = -1) ∧
      0 < lam ∧ 0 < δ ∧ 0 < η ∧
      θ₁ ≠ θ₂ ∧
      svmGrad x y (welshPotential lam δ) η θ₁ = 0 ∧
      svmGrad x y (welshPotential lam δ) η θ₂ = 0 ∧
      ¬ IsMinOn (svmObjective x y (welshPotential lam δ) η) Set.univ θ₁ := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  let y : Fin 2 → ℝ := ![1, -1]
  let lam : ℝ := 2
  let δ : ℝ := 1 / 6
  let η : ℝ := 1 / 2
  let φ : ℝ → ℝ := welshPotential lam δ
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := svmObjective x y φ η
  let g : ℝ → ℝ := fun w ↦ Φ (WithLp.toLp 2 ![w, 0])
  let g' : ℝ → ℝ := fun w ↦
    -4 * hingeLoss w + lam * (w / δ ^ 2) * Real.exp (-(w ^ 2) / (2 * δ ^ 2)) + η * w
  have hφ_diff : Differentiable ℝ φ := fun w ↦
    (hasDerivAt_welshPotential lam (by norm_num : δ ≠ 0) w).differentiableAt
  have hγ_deriv : ∀ w : ℝ, HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![t, (0 : ℝ)])
      (WithLp.toLp 2 ![1, (0 : ℝ)]) w := fun w ↦ by
    have hmap : (fun t : ℝ ↦ (WithLp.toLp 2 ![t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) =
        fun t : ℝ ↦ t • (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
      ext t i; fin_cases i <;> simp
    rw [hmap]
    simpa using (hasDerivAt_id w).smul_const (WithLp.toLp 2 ![1, (0 : ℝ)] :
      EuclideanSpace ℝ (Fin 2))
  have hgrad_zero : ∀ w : ℝ, svmGrad x y φ η (WithLp.toLp 2 ![w, 0]) (Fin.last 1) = 0 := by
    intro w
    rw [svmGrad_apply_last, Fin.sum_univ_two]
    have hm0 : designMatrixCLM x y (WithLp.toLp 2 ![w, 0]) 0 = w := by
      simp [designMatrixCLM_apply, x, y, PiLp.inner_apply, thetaW_apply, thetaBeta_def]
    have hm1 : designMatrixCLM x y (WithLp.toLp 2 ![w, 0]) 1 = w := by
      simp [designMatrixCLM_apply, x, y, PiLp.inner_apply, thetaW_apply, thetaBeta_def]
    simp [y, hm0, hm1]
  have hgrad_fst : ∀ w : ℝ, svmGrad x y φ η (WithLp.toLp 2 ![w, 0]) 0 = g' w := by
    intro w
    change svmGrad x y φ η (WithLp.toLp 2 ![w, 0]) (0 : Fin 1).castSucc = g' w
    rw [svmGrad_apply_castSucc, Fin.sum_univ_two]
    have hm0 : designMatrixCLM x y (WithLp.toLp 2 ![w, 0]) 0 = w := by
      simp [designMatrixCLM_apply, x, y, PiLp.inner_apply, thetaW_apply, thetaBeta_def]
    have hm1 : designMatrixCLM x y (WithLp.toLp 2 ![w, 0]) 1 = w := by
      simp [designMatrixCLM_apply, x, y, PiLp.inner_apply, thetaW_apply, thetaBeta_def]
    have hdφ : deriv φ w = lam * (w / δ ^ 2) * Real.exp (-(w ^ 2) / (2 * δ ^ 2)) :=
      deriv_welshPotential lam (by norm_num : δ ≠ 0) w
    have hdg0 : dataFidelityGrad (designMatrixCLM x y (WithLp.toLp 2 ![w, 0])) 0 =
        -2 * hingeLoss w := by
      rw [dataFidelityGrad_apply_eq, hm0]
    have hdg1 : dataFidelityGrad (designMatrixCLM x y (WithLp.toLp 2 ![w, 0])) 1 =
        -2 * hingeLoss w := by
      rw [dataFidelityGrad_apply_eq, hm1]
    have hw0 : thetaW (WithLp.toLp 2 ![w, (0 : ℝ)]) 0 = w := rfl
    rw [hw0, hdg0, hdg1, hdφ]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
    dsimp only [g', lam, δ, η]
    ring
  have hg_deriv : ∀ w : ℝ, HasDerivAt g (g' w) w := by
    intro w
    have hcomp := (hasGradientAt_svmObjective x y hφ_diff η
      (WithLp.toLp 2 ![w, 0])).hasFDerivAt.comp_hasDerivAt w (hγ_deriv w)
    refine hcomp.congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    have hlast : svmGrad x y φ η (WithLp.toLp 2 ![w, 0]) (Fin.last 1) = 0 := hgrad_zero w
    have h0 : svmGrad x y φ η (WithLp.toLp 2 ![w, 0]) 0 = g' w := hgrad_fst w
    change (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 *
        svmGrad x y φ η (WithLp.toLp 2 ![w, 0]) 0 +
      (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 *
        svmGrad x y φ η (WithLp.toLp 2 ![w, 0]) (Fin.last 1) = g' w
    rw [h0, hlast]
    simp
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun w ↦ (hg_deriv w).continuousAt
  have hg'_1_6 : 0 < g' (1 / 6) := by
    have hexp12 : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hlt : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [hsq]; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    have hexp_neg : 1 / 2 < Real.exp (-1 / 2) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, ← one_div,
        lt_div_iff₀ (Real.exp_pos (1 / 2))]
      linarith
    have heval : g' (1 / 6) = -13 / 4 + 12 * Real.exp (-1 / 2) := by
      dsimp [g', lam, δ, η]
      rw [hingeLoss_of_le_one (by norm_num)]
      have hexp_arg : -((1 / 6 : ℝ) ^ 2) / (2 * (1 / 6) ^ 2) = -1 / 2 := by norm_num
      rw [hexp_arg]
      ring
    rw [heval]; linarith
  have hg'_1_2 : g' (1 / 2) < 0 := by
    have hexp1 : 2 < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp12 : 3 / 2 < Real.exp (1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hexp92 : 24 < Real.exp (9 / 2) := by
      have hdecomp : Real.exp (9 / 2) = (Real.exp 1) ^ 4 * Real.exp (1 / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
      have hexp1_sq : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      have hpow : (16 : ℝ) < (Real.exp 1) ^ 4 := by
        have : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
        nlinarith
      rw [hdecomp]
      nlinarith [Real.exp_pos (1 / 2)]
    have hexp_neg : Real.exp (-9 / 2) < 1 / 24 := by
      rw [show (-9 / 2 : ℝ) = -(9 / 2) by ring, Real.exp_neg, ← one_div,
        div_lt_iff₀ (Real.exp_pos (9 / 2))]
      linarith
    have heval : g' (1 / 2) = -7 / 4 + 36 * Real.exp (-9 / 2) := by
      dsimp [g', lam, δ, η]
      rw [hingeLoss_of_le_one (by norm_num)]
      have hexp_arg : -((1 / 2 : ℝ) ^ 2) / (2 * (1 / 6) ^ 2) = -9 / 2 := by norm_num
      rw [hexp_arg]
      ring
    rw [heval]; linarith
  have hg'_1 : 0 < g' 1 := by
    have heval : g' 1 = 72 * Real.exp (-18) + 1 / 2 := by
      dsimp [g', lam, δ, η]
      rw [hingeLoss_one]
      have hexp_arg : -((1 : ℝ) ^ 2) / (2 * (1 / 6) ^ 2) = -18 := by norm_num
      rw [hexp_arg]
      ring
    rw [heval]
    have hexp_pos : 0 < Real.exp (-18) := Real.exp_pos _
    linarith
  obtain ⟨w₁, hw₁_mem, hmax₁⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2))
      hg_cont.continuousOn
  have hw₁_ne_left : w₁ ≠ 1 / 6 := by
    intro heq
    have hlt := hasDerivAt_iff_tendsto_slope.mp (hg_deriv (1 / 6))
    have hpos_ev : ∀ᶠ t in 𝓝[>] (1 / 6 : ℝ), g (1 / 6) < g t := by
      have hball := hlt.mono_left (nhdsWithin_mono (s := Set.Ioi (1 / 6)) (1 / 6)
        fun _ (ht : 1 / 6 < _) ↦ ht.ne')
      have hgt := Ioo_mem_nhdsGT (by norm_num : (1 / 6 : ℝ) < 1 / 2)
      filter_upwards [hball (Ioi_mem_nhds hg'_1_6), hgt] with t ht_slope ⟨ht_lo, _⟩
      simp only [Set.mem_preimage, Set.mem_Ioi, slope_def_field] at ht_slope
      rw [lt_div_iff₀ (by linarith)] at ht_slope
      linarith
    have hgt := Ioo_mem_nhdsGT (by norm_num : (1 / 6 : ℝ) < 1 / 2)
    obtain ⟨t, ht_lt, ht_in⟩ := (hpos_ev.and hgt).exists
    have hle : g t ≤ g w₁ := hmax₁ ⟨ht_in.1.le, ht_in.2.le⟩
    rw [heq] at hle
    linarith
  have hw₁_ne_right : w₁ ≠ 1 / 2 := by
    intro heq
    have hlt := hasDerivAt_iff_tendsto_slope.mp (hg_deriv (1 / 2))
    have hpos_ev : ∀ᶠ t in 𝓝[<] (1 / 2 : ℝ), g (1 / 2) < g t := by
      have hball := hlt.mono_left (nhdsWithin_mono (s := Set.Iio (1 / 2)) (1 / 2)
        fun _ (ht : _ < 1 / 2) ↦ ht.ne)
      have hlt_nhds := Ioo_mem_nhdsLT (by norm_num : (1 / 6 : ℝ) < 1 / 2)
      filter_upwards [hball (Iio_mem_nhds hg'_1_2), hlt_nhds] with t ht_slope ⟨_, ht_hi⟩
      simp only [Set.mem_preimage, Set.mem_Iio, slope_def_field] at ht_slope
      have hneg_t : t - 1 / 2 < 0 := by linarith
      have hmul : 0 < (g t - g (1 / 2)) / (t - 1 / 2) * (t - 1 / 2) :=
        mul_pos_of_neg_of_neg ht_slope hneg_t
      rw [div_mul_cancel₀ _ hneg_t.ne] at hmul
      linarith
    have hlt_nhds := Ioo_mem_nhdsLT (by norm_num : (1 / 6 : ℝ) < 1 / 2)
    obtain ⟨t, ht_lt, ht_in⟩ := (hpos_ev.and hlt_nhds).exists
    have hle : g t ≤ g w₁ := hmax₁ ⟨ht_in.1.le, ht_in.2.le⟩
    rw [heq] at hle
    linarith
  have hw₁_Ioo : w₁ ∈ Set.Ioo (1 / 6 : ℝ) (1 / 2) :=
    ⟨lt_of_le_of_ne hw₁_mem.1 hw₁_ne_left.symm, lt_of_le_of_ne hw₁_mem.2 hw₁_ne_right⟩
  have hg'_w₁ : g' w₁ = 0 :=
    (hmax₁.isLocalMax
      (mem_of_superset (isOpen_Ioo.mem_nhds hw₁_Ioo) Set.Ioo_subset_Icc_self)).hasDerivAt_eq_zero
      (hg_deriv w₁)
  obtain ⟨w₂, hw₂_mem, hmin₂⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1))
      hg_cont.continuousOn
  have hw₂_ne_left : w₂ ≠ 1 / 2 := by
    intro heq
    have hlt := hasDerivAt_iff_tendsto_slope.mp (hg_deriv (1 / 2))
    have hneg_ev : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), g t < g (1 / 2) := by
      have hball := hlt.mono_left (nhdsWithin_mono (s := Set.Ioi (1 / 2)) (1 / 2)
        fun _ (ht : 1 / 2 < _) ↦ ht.ne')
      have hgt := Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)
      filter_upwards [hball (Iio_mem_nhds hg'_1_2), hgt] with t ht_slope ⟨ht_lo, _⟩
      simp only [Set.mem_preimage, Set.mem_Iio, slope_def_field] at ht_slope
      rw [div_lt_iff₀ (by linarith)] at ht_slope
      linarith
    have hgt := Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨t, ht_lt, ht_in⟩ := (hneg_ev.and hgt).exists
    have hle : g w₂ ≤ g t := hmin₂ ⟨ht_in.1.le, ht_in.2.le⟩
    rw [heq] at hle
    linarith
  have hw₂_ne_right : w₂ ≠ 1 := by
    intro heq
    have hlt := hasDerivAt_iff_tendsto_slope.mp (hg_deriv 1)
    have hneg_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), g t < g 1 := by
      have hball := hlt.mono_left (nhdsWithin_mono (s := Set.Iio 1) 1
        fun _ (ht : _ < 1) ↦ ht.ne)
      have hlt_nhds := Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
      filter_upwards [hball (Ioi_mem_nhds hg'_1), hlt_nhds] with t ht_slope ⟨_, ht_hi⟩
      simp only [Set.mem_preimage, Set.mem_Ioi, slope_def_field] at ht_slope
      have hneg_t : t - 1 < 0 := by linarith
      have hmul : (g t - g 1) / (t - 1) * (t - 1) < 0 := mul_neg_of_pos_of_neg ht_slope hneg_t
      rw [div_mul_cancel₀ _ hneg_t.ne] at hmul
      linarith
    have hlt_nhds := Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨t, ht_lt, ht_in⟩ := (hneg_ev.and hlt_nhds).exists
    have hle : g w₂ ≤ g t := hmin₂ ⟨ht_in.1.le, ht_in.2.le⟩
    rw [heq] at hle
    linarith
  have hw₂_Ioo : w₂ ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hw₂_mem.1 hw₂_ne_left.symm, lt_of_le_of_ne hw₂_mem.2 hw₂_ne_right⟩
  have hg'_w₂ : g' w₂ = 0 :=
    (hmin₂.isLocalMin
      (mem_of_superset (isOpen_Ioo.mem_nhds hw₂_Ioo) Set.Ioo_subset_Icc_self)).hasDerivAt_eq_zero
      (hg_deriv w₂)
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w₁, 0]
  let θ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w₂, 0]
  have hθ_ne : θ₁ ≠ θ₂ := by
    intro heq
    have h0 : θ₁ 0 = θ₂ 0 := congr_fun (congr_arg _ heq) 0
    simp [θ₁, θ₂] at h0
    linarith [hw₁_Ioo.2, hw₂_Ioo.1]
  have hstat₁ : svmGrad x y (welshPotential lam δ) η θ₁ = 0 := by
    ext j
    induction j using Fin.lastCases with
    | last => exact hgrad_zero w₁
    | cast i => fin_cases i; exact (hgrad_fst w₁).trans hg'_w₁
  have hstat₂ : svmGrad x y (welshPotential lam δ) η θ₂ = 0 := by
    ext j
    induction j using Fin.lastCases with
    | last => exact hgrad_zero w₂
    | cast i => fin_cases i; exact (hgrad_fst w₂).trans hg'_w₂
  have hnot_min : ¬ IsMinOn (svmObjective x y (welshPotential lam δ) η) Set.univ θ₁ := by
    intro hmin
    have hg0 : g 0 = 2 := by
      have hw0 : thetaW (WithLp.toLp 2 ![0, (0 : ℝ)]) = 0 := by ext i; fin_cases i; simp
      dsimp [g, Φ, x, y, φ, lam, δ, η]
      rw [svmObjective_eq, Fin.sum_univ_two, hw0]
      simp [thetaBeta_def]
      norm_num
    have hg16 : 2 < g (1 / 6) := by
      have hexp12 : 3 / 2 < Real.exp (1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      have hexp_neg : Real.exp (-1 / 2) < 2 / 3 := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, ← one_div,
          div_lt_iff₀ (Real.exp_pos (1 / 2))]
        linarith
      dsimp [g, Φ, x, y, φ, lam, δ, η]
      rw [svmObjective_eq, Fin.sum_univ_two]
      have hval0 : thetaW (WithLp.toLp 2 ![1 / 6, (0 : ℝ)]) 0 = 1 / 6 := rfl
      have hnorm : ‖thetaW (WithLp.toLp 2 ![1 / 6, (0 : ℝ)])‖ ^ 2 = (1 / 6) ^ 2 := by
        simp [PiLp.norm_sq_eq_of_L2]
      have hreg : regFunctional (welshPotential 2 (1 / 6)) (1 / 2)
          (thetaW (WithLp.toLp 2 ![1 / 6, (0 : ℝ)])) =
          2 * (1 - Real.exp (-1 / 2)) + 1 / 144 := by
        rw [regFunctional_def, hnorm]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hval0,
          welshPotential_def]
        have heq : -((1 / 6 : ℝ) ^ 2) / (2 * (1 / 6) ^ 2) = -1 / 2 := by norm_num
        rw [heq]
        ring
      have hm0 : y 0 * (⟪thetaW (WithLp.toLp 2 ![1 / 6, (0 : ℝ)]), x 0⟫_ℝ +
          thetaBeta (WithLp.toLp 2 ![1 / 6, (0 : ℝ)])) = 1 / 6 := by
        simp [x, y, PiLp.inner_apply, thetaBeta_def]
      have hm1 : y 1 * (⟪thetaW (WithLp.toLp 2 ![1 / 6, (0 : ℝ)]), x 1⟫_ℝ +
          thetaBeta (WithLp.toLp 2 ![1 / 6, (0 : ℝ)])) = 1 / 6 := by
        simp [x, y, PiLp.inner_apply, thetaBeta_def]
      have hdata :
          sqHingeLoss (y 0 * (⟪thetaW (WithLp.toLp 2 ![1 / 6, (0 : ℝ)]), x 0⟫_ℝ +
            thetaBeta (WithLp.toLp 2 ![1 / 6, (0 : ℝ)]))) +
          sqHingeLoss (y 1 * (⟪thetaW (WithLp.toLp 2 ![1 / 6, (0 : ℝ)]), x 1⟫_ℝ +
            thetaBeta (WithLp.toLp 2 ![1 / 6, (0 : ℝ)]))) = 25 / 18 := by
        rw [hm0, hm1, sqHingeLoss_of_le_one (by norm_num : (1 / 6 : ℝ) ≤ 1)]
        norm_num
      rw [hdata, hreg]
      linarith
    have hle0 : g w₁ ≤ g 0 := hmin trivial
    have hle16 : g (1 / 6) ≤ g w₁ := hmax₁ ⟨le_rfl, by norm_num⟩
    linarith
  refine ⟨x, y, lam, δ, η, θ₁, θ₂, fun k ↦ by fin_cases k <;> simp [y],
    ⟨0, rfl⟩, ⟨1, rfl⟩, by norm_num, by norm_num, by norm_num, hθ_ne, hstat₁, hstat₂, hnot_min⟩

end UniquenessAndCounterexamples

end Papers.arxiv_2308_16858
