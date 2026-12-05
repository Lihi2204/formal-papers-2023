module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Maschke, Jonas Kirchhoff, "Port
   maps of Irreversible Port Hamiltonian Systems", arXiv:2302.09026v1,
   https://arxiv.org/abs/2302.09026v1. Original paper copyright (c) 2023 Bernhard Maschke, Jonas
   Kirchhoff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_09026.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Irreversible Interface Port Maps, Environment Embedding, and Thermodynamic Balances

In Lean under standard Lean axioms, formalization of Sections 3.2 and 3.3 of `arXiv:2302.09026v1`
(*Port maps of Irreversible Port Hamiltonian Systems* by Bernhard Maschke and Jonas Kirchhoff):
environment-embedding derivation of nonlinear irreversible interface port maps on
$\mathbb{R}^{n+m}$, reversible port-map factorization, compartment-sum entropy specialization,
extended skew-symmetric operator matrix representation, impedance energy balance, internal-plus-port
entropy balance, Second-Law equilibria, and a global witness on $\mathbb{R}^2 \times \mathbb{R}$.

## Main declarations & source correspondence

From `PortMapIPHS_arxiv.tex` (`arXiv:2302.09026v1`):
- Section 3.2: `interfaceDrivingBracket_eq`,
  `grad_totalPortHamiltonian_fst`, `grad_totalPortHamiltonian_snd`, `grad_totalPortEntropy_fst`,
  `grad_totalPortEntropy_snd`, `joinStateEnv`, `splitStateEnv`, `reindexedInterfaceMatrix`,
  `reindexedInterfaceMatrix_transpose_eq_neg`, `isPoissonOperatorField_reindexedInterfaceMatrix`,
  `iphsPoissonBracket_reindexedInterfaceMatrix_eq`, `splitStateEnv_iphsInternalDrift_interface`,
  `hasDerivAt_totalPortHamiltonian_eq_zero`, `hasDerivAt_totalPortEntropy_eq_portEntropyProduction`,
  `irreversiblePortMap_eq_smul_portBundle`, `irreversiblePortMap_eq_smul_losslessPort`,
  `exists_irreversiblePortMap_nonAffine_and_inputDependentOutput`, `totalPortEntropy_ones`,
  `interfaceDrivingBracket_ones`.
- Section 3.3: `portIPHSOperatorMatrix_transpose_eq_neg`,
  `IrreversiblePortHamiltonianOn.operatorMatrix_skew`, `portIPHSOperatorMatrix_mulVec_elim`,
  `IrreversiblePortHamiltonianOn.operatorMatrix_mulVec_elim`,
  `IrreversiblePortHamiltonianOn.dotProduct_grad_H_drift`,
  `IrreversiblePortHamiltonianOn.hasDerivAt_energy_balance`,
  `IrreversiblePortHamiltonianOn.dotProduct_grad_S_drift_sub_entropy_supply`,
  `IrreversiblePortHamiltonianOn.hasDerivAt_entropy_balance`,
  `IrreversiblePortHamiltonianOn.totalEntropyProd_nonneg`,
  `IrreversiblePortHamiltonianOn.totalEntropyProd_eq_zero_iff`,
  `IrreversiblePortHamiltonianOn.drift_and_output_eq_zero_of_totalEntropyProd_eq_zero`,
  `canonicalIrreversiblePortHamiltonian`,
  `exists_canonicalIrreversiblePortHamiltonian_pos_entropyProd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09026

open Dynamics
open scoped Matrix

/-! ### Section 3.2: Environment embedding and irreversible port-map restriction -/

section EnvironmentEmbedding

variable {n m : ℕ}

private lemma hasDerivAt_comp_eq_dotProduct_grad {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    {x : ℝ → Fin d → ℝ} {v : Fin d → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (F ∘ x) (dotProduct (grad F (x t)) v) t := by
  rw [← fderiv_apply_eq_dotProduct_grad F (x t) v]
  exact hF.hasFDerivAt.comp_hasDerivAt t hx

private lemma hasDerivAt_separable_linear {F : (Fin n → ℝ) → ℝ} (c : Fin m → ℝ)
    {x : ℝ → Fin n → ℝ} {ξ : ℝ → Fin m → ℝ} {vx : Fin n → ℝ} {vξ : Fin m → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x t)) (hx : HasDerivAt x vx t) (hξ : HasDerivAt ξ vξ t) :
    HasDerivAt (fun s ↦ separableObservable F (linearPortPotential c) (x s, ξ s))
      (dotProduct (grad F (x t)) vx + dotProduct c vξ) t := by
  have h1 := hasDerivAt_comp_eq_dotProduct_grad hF hx
  have h2 : HasDerivAt (fun s ↦ linearPortPotential c (ξ s)) (dotProduct c vξ) t := by
    simpa only [Function.comp_def, grad_linearPortPotential] using
      hasDerivAt_comp_eq_dotProduct_grad (differentiable_linearPortPotential c (ξ t)) hξ
  rw [show (fun s ↦ separableObservable F (linearPortPotential c) (x s, ξ s)) =
      fun s ↦ F (x s) + linearPortPotential c (ξ s) from
    funext fun s ↦ separableObservable_apply F (linearPortPotential c) (x s, ξ s)]
  exact h1.add h2

private lemma dotProduct_sumElim {a c : Fin n → ℝ} {b d : Fin m → ℝ} :
    dotProduct (Sum.elim a b) (Sum.elim c d) = dotProduct a c + dotProduct b d := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private lemma interfacePortMatrix_mulVec_sumElim (g : Matrix (Fin n) (Fin m) ℝ)
    (α : Fin n → ℝ) (u : Fin m → ℝ) :
    (interfacePortMatrix g).mulVec (Sum.elim α u) =
      Sum.elim (g.mulVec u) (-g.transpose.mulVec α) := by
  ext (i | k)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, interfacePortMatrix_inl_inl,
      interfacePortMatrix_inl_inr, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
      zero_add]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, interfacePortMatrix_inr_inl,
      interfacePortMatrix_inr_inr, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
      add_zero, Pi.neg_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]

/-- Expansion of `interfaceDrivingBracket g S H τ u x` via
`Dynamics.dotProduct_interfacePortMatrix_mulVec_elim`. -/
theorem interfaceDrivingBracket_eq (g : Matrix (Fin n) (Fin m) ℝ) (S H : (Fin n → ℝ) → ℝ)
    (τ u : Fin m → ℝ) (x : Fin n → ℝ) :
    interfaceDrivingBracket g S H τ u x =
      dotProduct (g.transpose.mulVec (grad S x)) u -
        dotProduct τ (g.transpose.mulVec (grad H x)) := by
  rw [interfaceDrivingBracket_def, dotProduct_interfacePortMatrix_mulVec_elim]

/-- Partial gradient of `totalPortHamiltonian H u` with respect to `x` is `grad H x`. -/
theorem grad_totalPortHamiltonian_fst (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    grad (fun y ↦ totalPortHamiltonian H u (y, ξ)) x = grad H x := by
  have h : (fun y ↦ totalPortHamiltonian H u (y, ξ)) =
      fun y ↦ separableObservable H (linearPortPotential u) (y, ξ) :=
    funext fun y ↦ totalPortHamiltonian_def H u (y, ξ)
  rw [h, grad_separableObservable_fst]

/-- Partial gradient of `totalPortHamiltonian H u` with respect to `ξ` is `u`. -/
theorem grad_totalPortHamiltonian_snd (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    grad (fun η ↦ totalPortHamiltonian H u (x, η)) ξ = u := by
  have h : (fun η ↦ totalPortHamiltonian H u (x, η)) =
      fun η ↦ separableObservable H (linearPortPotential u) (x, η) :=
    funext fun η ↦ totalPortHamiltonian_def H u (x, η)
  rw [h, grad_separableObservable_snd, grad_linearPortPotential]

/-- Partial gradient of `totalPortEntropy S τ` with respect to `x` is `grad S x`. -/
theorem grad_totalPortEntropy_fst (S : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    grad (fun y ↦ totalPortEntropy S τ (y, ξ)) x = grad S x := by
  have h : (fun y ↦ totalPortEntropy S τ (y, ξ)) =
      fun y ↦ separableObservable S (linearPortPotential τ) (y, ξ) :=
    funext fun y ↦ totalPortEntropy_def S τ (y, ξ)
  rw [h, grad_separableObservable_fst]

/-- Partial gradient of `totalPortEntropy S τ` with respect to `ξ` is `τ`. -/
theorem grad_totalPortEntropy_snd (S : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    grad (fun η ↦ totalPortEntropy S τ (x, η)) ξ = τ := by
  have h : (fun η ↦ totalPortEntropy S τ (x, η)) =
      fun η ↦ separableObservable S (linearPortPotential τ) (x, η) :=
    funext fun η ↦ totalPortEntropy_def S τ (x, η)
  rw [h, grad_separableObservable_snd, grad_linearPortPotential]

/-- Join `x : Fin n → ℝ` and `ξ : Fin m → ℝ` into `Fin (n + m) → ℝ` via `finSumFinEquiv`. -/
def joinStateEnv (x : Fin n → ℝ) (ξ : Fin m → ℝ) : Fin (n + m) → ℝ :=
  Sum.elim x ξ ∘ finSumFinEquiv.symm
/-- Definitional expansion of `joinStateEnv`. -/
theorem joinStateEnv_def (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    joinStateEnv x ξ = Sum.elim x ξ ∘ finSumFinEquiv.symm := by rfl
/-- Evaluating `joinStateEnv x ξ` at `finSumFinEquiv (Sum.inl i)` recovers `x i`. -/
theorem joinStateEnv_apply_inl (x : Fin n → ℝ) (ξ : Fin m → ℝ) (i : Fin n) :
    joinStateEnv x ξ (finSumFinEquiv (Sum.inl i)) = x i := by
  simp only [joinStateEnv, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
/-- Evaluating `joinStateEnv x ξ` at `finSumFinEquiv (Sum.inr k)` recovers `ξ k`. -/
theorem joinStateEnv_apply_inr (x : Fin n → ℝ) (ξ : Fin m → ℝ) (k : Fin m) :
    joinStateEnv x ξ (finSumFinEquiv (Sum.inr k)) = ξ k := by
  simp only [joinStateEnv, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
@[simp, grind =] theorem joinStateEnv_apply_castAdd (x : Fin n → ℝ) (ξ : Fin m → ℝ) (i : Fin n) :
    joinStateEnv x ξ (Fin.castAdd m i) = x i := by
  rw [← finSumFinEquiv_apply_left]; exact joinStateEnv_apply_inl x ξ i
@[simp, grind =] theorem joinStateEnv_apply_natAdd (x : Fin n → ℝ) (ξ : Fin m → ℝ) (k : Fin m) :
    joinStateEnv x ξ (Fin.natAdd n k) = ξ k := by
  rw [← finSumFinEquiv_apply_right]; exact joinStateEnv_apply_inr x ξ k

/-- Split `z : Fin (n + m) → ℝ` into its state and environment components via `finSumFinEquiv`. -/
def splitStateEnv (z : Fin (n + m) → ℝ) : (Fin n → ℝ) × (Fin m → ℝ) :=
  (fun i ↦ z (finSumFinEquiv (Sum.inl i)), fun k ↦ z (finSumFinEquiv (Sum.inr k)))
/-- Definitional expansion of `splitStateEnv`. -/
theorem splitStateEnv_def (z : Fin (n + m) → ℝ) :
    splitStateEnv z =
      (fun i ↦ z (finSumFinEquiv (Sum.inl i)), fun k ↦ z (finSumFinEquiv (Sum.inr k))) := by rfl
@[simp, grind =] theorem splitStateEnv_fst (z : Fin (n + m) → ℝ) (i : Fin n) :
    (splitStateEnv z).1 i = z (finSumFinEquiv (Sum.inl i)) := by rfl
@[simp, grind =] theorem splitStateEnv_snd (z : Fin (n + m) → ℝ) (k : Fin m) :
    (splitStateEnv z).2 k = z (finSumFinEquiv (Sum.inr k)) := by rfl
@[simp, grind =] theorem splitStateEnv_joinStateEnv (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    splitStateEnv (joinStateEnv x ξ) = (x, ξ) := by
  ext i <;> simp only [splitStateEnv_fst, splitStateEnv_snd,
    joinStateEnv_apply_inl, joinStateEnv_apply_inr]
@[simp, grind =] theorem joinStateEnv_splitStateEnv (z : Fin (n + m) → ℝ) :
    joinStateEnv (splitStateEnv z).1 (splitStateEnv z).2 = z := by
  ext p; obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective p
  rcases q with i | k <;> simp only [joinStateEnv_apply_inl, joinStateEnv_apply_inr,
    splitStateEnv_fst, splitStateEnv_snd]

/-- Reindexed $(n + m) \times (n + m)$ anti-diagonal Poisson matrix on `Fin (n + m)` induced by
`Dynamics.interfacePortMatrix g` along `finSumFinEquiv`. -/
noncomputable def reindexedInterfaceMatrix (g : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (interfacePortMatrix g)
/-- Definitional expansion of `reindexedInterfaceMatrix`. -/
theorem reindexedInterfaceMatrix_def (g : Matrix (Fin n) (Fin m) ℝ) :
    reindexedInterfaceMatrix g =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (interfacePortMatrix g) := by rfl
@[simp, grind =] theorem reindexedInterfaceMatrix_apply (g : Matrix (Fin n) (Fin m) ℝ)
    (p q : Fin (n + m)) :
    reindexedInterfaceMatrix g p q =
      interfacePortMatrix g (finSumFinEquiv.symm p) (finSumFinEquiv.symm q) := by rfl

/-- Skew-symmetry of `reindexedInterfaceMatrix g`. -/
theorem reindexedInterfaceMatrix_transpose_eq_neg (g : Matrix (Fin n) (Fin m) ℝ) :
    (reindexedInterfaceMatrix g).transpose = -reindexedInterfaceMatrix g := by
  ext p q; simpa only [Matrix.transpose_apply, Matrix.neg_apply, reindexedInterfaceMatrix_apply]
    using congrFun (congrFun (interfacePortMatrix_transpose g) (finSumFinEquiv.symm p))
      (finSumFinEquiv.symm q)

/-- `fun _ ↦ reindexedInterfaceMatrix g` is a genuine `IsPoissonOperatorField`. -/
theorem isPoissonOperatorField_reindexedInterfaceMatrix (g : Matrix (Fin n) (Fin m) ℝ) :
    IsPoissonOperatorField (fun _ : Fin (n + m) → ℝ ↦ reindexedInterfaceMatrix g) := by
  rw [show (fun _ : Fin (n + m) → ℝ ↦ reindexedInterfaceMatrix g) =
      fun _ ↦ Matrix.reindex finSumFinEquiv finSumFinEquiv (interfacePortMatrix g) from
    funext fun _ ↦ reindexedInterfaceMatrix_def g]
  exact isPoissonOperatorField_const_interfacePortMatrix g

private noncomputable def splitFstCLM (n m : ℕ) : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) where
  toFun z i := z (finSumFinEquiv (Sum.inl i)); map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (finSumFinEquiv (Sum.inl i))

private noncomputable def splitSndCLM (n m : ℕ) : (Fin (n + m) → ℝ) →L[ℝ] (Fin m → ℝ) where
  toFun z k := z (finSumFinEquiv (Sum.inr k)); map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_pi fun k ↦ continuous_apply (finSumFinEquiv (Sum.inr k))

/-- Gradient of `separableObservable F Fc ∘ splitStateEnv` at `joinStateEnv x ξ` when `F` is
differentiable at `x` and `Fc` is differentiable at `ξ`. -/
theorem grad_separableObservable_comp_splitStateEnv
    {F : (Fin n → ℝ) → ℝ} {Fc : (Fin m → ℝ) → ℝ} {x : Fin n → ℝ} {ξ : Fin m → ℝ}
    (hF : DifferentiableAt ℝ F x) (hFc : DifferentiableAt ℝ Fc ξ) :
    grad (separableObservable F Fc ∘ splitStateEnv) (joinStateEnv x ξ) =
      Sum.elim (grad F x) (grad Fc ξ) ∘ finSumFinEquiv.symm := by
  let z₀ := joinStateEnv x ξ; let π₁ := splitFstCLM n m; let π₂ := splitSndCLM n m
  have hz₁ : π₁ z₀ = x := by ext i; exact joinStateEnv_apply_inl x ξ i
  have hz₂ : π₂ z₀ = ξ := by ext k; exact joinStateEnv_apply_inr x ξ k
  have hf1 : HasFDerivAt (fun z ↦ F (π₁ z)) ((fderiv ℝ F x).comp π₁) z₀ := by
    have h := (by rwa [hz₁] : DifferentiableAt ℝ F (π₁ z₀)).hasFDerivAt.comp z₀ π₁.hasFDerivAt
    rwa [hz₁] at h
  have hf2 : HasFDerivAt (fun z ↦ Fc (π₂ z)) ((fderiv ℝ Fc ξ).comp π₂) z₀ := by
    have h := (by rwa [hz₂] : DifferentiableAt ℝ Fc (π₂ z₀)).hasFDerivAt.comp z₀ π₂.hasFDerivAt
    rwa [hz₂] at h
  have hfderiv : fderiv ℝ (separableObservable F Fc ∘ splitStateEnv) z₀ =
      (fderiv ℝ F x).comp π₁ + (fderiv ℝ Fc ξ).comp π₂ := by
    rw [show separableObservable F Fc ∘ splitStateEnv = fun z ↦ F (π₁ z) + Fc (π₂ z) from
      funext fun z ↦ by simp only [Function.comp_apply, separableObservable_apply,
        splitStateEnv_def, π₁, π₂, splitFstCLM, splitSndCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk]]
    exact (hf1.add hf2).fderiv
  ext p; obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective p
  rcases q with i | k
  · have hs1 : π₁ (Pi.single (finSumFinEquiv (Sum.inl i)) 1) = Pi.single i 1 := by
      ext j; simp only [π₁, splitFstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
    have hs2 : π₂ (Pi.single (finSumFinEquiv (Sum.inl i)) 1) = 0 := by
      ext l; simp only [π₂, splitSndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte,
        Pi.zero_apply]
    rw [grad_apply, partialDeriv_apply, hfderiv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hs1, hs2, map_zero, add_zero, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, grad_apply, partialDeriv_apply]
  · have hs1 : π₁ (Pi.single (finSumFinEquiv (Sum.inr k)) 1) = 0 := by
      ext j; simp only [π₁, splitFstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte,
        Pi.zero_apply]
    have hs2 : π₂ (Pi.single (finSumFinEquiv (Sum.inr k)) 1) = Pi.single k 1 := by
      ext l; simp only [π₂, splitSndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
    rw [grad_apply, partialDeriv_apply, hfderiv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hs1, hs2, map_zero, zero_add, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inr, grad_apply, partialDeriv_apply]

/-- Gradient of `totalPortHamiltonian H u ∘ splitStateEnv` at `joinStateEnv x ξ`. -/
theorem grad_totalPortHamiltonian_comp_splitStateEnv {H : (Fin n → ℝ) → ℝ} (u : Fin m → ℝ)
    {x : Fin n → ℝ} (ξ : Fin m → ℝ) (hH : DifferentiableAt ℝ H x) :
    grad (totalPortHamiltonian H u ∘ splitStateEnv) (joinStateEnv x ξ) =
      Sum.elim (grad H x) u ∘ finSumFinEquiv.symm := by
  rw [show totalPortHamiltonian H u ∘ splitStateEnv =
      separableObservable H (linearPortPotential u) ∘ splitStateEnv from
    funext fun z ↦ totalPortHamiltonian_def H u (splitStateEnv z),
    grad_separableObservable_comp_splitStateEnv hH (differentiable_linearPortPotential u ξ),
    grad_linearPortPotential]

/-- Gradient of `totalPortEntropy S τ ∘ splitStateEnv` at `joinStateEnv x ξ`. -/
theorem grad_totalPortEntropy_comp_splitStateEnv {S : (Fin n → ℝ) → ℝ} (τ : Fin m → ℝ)
    {x : Fin n → ℝ} (ξ : Fin m → ℝ) (hS : DifferentiableAt ℝ S x) :
    grad (totalPortEntropy S τ ∘ splitStateEnv) (joinStateEnv x ξ) =
      Sum.elim (grad S x) τ ∘ finSumFinEquiv.symm := by
  rw [show totalPortEntropy S τ ∘ splitStateEnv =
      separableObservable S (linearPortPotential τ) ∘ splitStateEnv from
    funext fun z ↦ totalPortEntropy_def S τ (splitStateEnv z),
    grad_separableObservable_comp_splitStateEnv hS (differentiable_linearPortPotential τ ξ),
    grad_linearPortPotential]

private lemma reindexedInterfaceMatrix_mulVec_comp (g : Matrix (Fin n) (Fin m) ℝ)
    (a : Fin n ⊕ Fin m → ℝ) :
    (reindexedInterfaceMatrix g).mulVec (a ∘ finSumFinEquiv.symm) =
      (interfacePortMatrix g).mulVec a ∘ finSumFinEquiv.symm := by
  ext p; rw [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun q ↦ by
    rw [reindexedInterfaceMatrix_apply, Function.comp_apply]

/-- The lifted $(n + m)$-dimensional Poisson bracket with respect to `reindexedInterfaceMatrix g`
evaluates to `interfaceDrivingBracket g S H τ u x`. -/
theorem iphsPoissonBracket_reindexedInterfaceMatrix_eq (g : Matrix (Fin n) (Fin m) ℝ)
    {S H : (Fin n → ℝ) → ℝ} (τ u : Fin m → ℝ) {x : Fin n → ℝ} (ξ : Fin m → ℝ)
    (hS : DifferentiableAt ℝ S x) (hH : DifferentiableAt ℝ H x) :
    iphsPoissonBracket (reindexedInterfaceMatrix g)
      (totalPortEntropy S τ ∘ splitStateEnv) (totalPortHamiltonian H u ∘ splitStateEnv)
      (joinStateEnv x ξ) = interfaceDrivingBracket g S H τ u x := by
  rw [iphsPoissonBracket_apply, grad_totalPortEntropy_comp_splitStateEnv τ ξ hS,
    grad_totalPortHamiltonian_comp_splitStateEnv u ξ hH, reindexedInterfaceMatrix_mulVec_comp,
    dotProduct]
  have hsum : (∑ p : Fin (n + m),
      (Sum.elim (grad S x) τ ∘ finSumFinEquiv.symm) p *
        ((interfacePortMatrix g).mulVec (Sum.elim (grad H x) u) ∘ finSumFinEquiv.symm) p) =
      dotProduct (Sum.elim (grad S x) τ)
        ((interfacePortMatrix g).mulVec (Sum.elim (grad H x) u)) :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl
  rw [hsum, ← interfaceDrivingBracket_def]

/-- Environment-embedding restriction theorem: splitting the extended $(n + m)$-dimensional IPHS
internal drift under `reindexedInterfaceMatrix g` and linear environment potentials recovers
`(irreversiblePortInput, -irreversiblePortOutput)` independently of `ξ`. -/
theorem splitStateEnv_iphsInternalDrift_interface (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) {S H : (Fin n → ℝ) → ℝ}
    (τ u : Fin m → ℝ) {x : Fin n → ℝ} (ξ : Fin m → ℝ)
    (hS : DifferentiableAt ℝ S x) (hH : DifferentiableAt ℝ H x) :
    splitStateEnv (iphsInternalDrift (reindexedInterfaceMatrix g)
      (fun z p ↦ γPort (splitStateEnv z).1 (fun i ↦ p (finSumFinEquiv (Sum.inl i)))
        (fun k ↦ p (finSumFinEquiv (Sum.inr k))))
      (totalPortEntropy S τ ∘ splitStateEnv) (totalPortHamiltonian H u ∘ splitStateEnv)
      (joinStateEnv x ξ)) =
      (irreversiblePortInput g γPort S H τ x u, -irreversiblePortOutput g γPort S H τ x u) := by
  rw [iphsInternalDrift_def, grad_totalPortHamiltonian_comp_splitStateEnv u ξ hH,
    iphsPoissonBracket_reindexedInterfaceMatrix_eq g τ u ξ hS hH,
    reindexedInterfaceMatrix_mulVec_comp, interfacePortMatrix_mulVec_sumElim]
  have hγ : γPort (splitStateEnv (joinStateEnv x ξ)).1
      (fun i ↦ (Sum.elim (grad H x) u ∘ finSumFinEquiv.symm) (finSumFinEquiv (Sum.inl i)))
      (fun k ↦ (Sum.elim (grad H x) u ∘ finSumFinEquiv.symm) (finSumFinEquiv (Sum.inr k))) =
      γPort x (grad H x) u := by
    simp only [splitStateEnv_joinStateEnv, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr]
  rw [hγ]; ext i
  · simp only [splitStateEnv_fst, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, irreversiblePortInput_apply]
  · simp only [splitStateEnv_snd, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inr, Pi.neg_apply, irreversiblePortOutput_apply]; ring

/-- Conservation of `totalPortHamiltonian H u (x s, ξ s)` along a joint trajectory of
`(irreversiblePortInput, -irreversiblePortOutput)`. -/
theorem hasDerivAt_totalPortHamiltonian_eq_zero {g : Matrix (Fin n) (Fin m) ℝ}
    {γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {S H : (Fin n → ℝ) → ℝ}
    {τ u : Fin m → ℝ} {x : ℝ → Fin n → ℝ} {ξ : ℝ → Fin m → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x t))
    (hx : HasDerivAt x (irreversiblePortInput g γPort S H τ (x t) u) t)
    (hξ : HasDerivAt ξ (-irreversiblePortOutput g γPort S H τ (x t) u) t) :
    HasDerivAt (fun s ↦ totalPortHamiltonian H u (x s, ξ s)) 0 t := by
  have hsum : dotProduct (grad H (x t)) (irreversiblePortInput g γPort S H τ (x t) u) +
      dotProduct u (-irreversiblePortOutput g γPort S H τ (x t) u) = 0 := by
    rw [irreversiblePortInput_def, irreversiblePortOutput_def, dotProduct_neg, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, dotProduct_comm u (grad H (x t) ᵥ* g), add_neg_cancel]
  rw [show (fun s ↦ totalPortHamiltonian H u (x s, ξ s)) =
      fun s ↦ separableObservable H (linearPortPotential u) (x s, ξ s) from
    funext fun s ↦ totalPortHamiltonian_def H u (x s, ξ s), ← hsum]
  exact hasDerivAt_separable_linear u hH hx hξ

/-- Derivative corollary for conservation of `totalPortHamiltonian H u (x s, ξ s)`. -/
theorem deriv_totalPortHamiltonian_eq_zero {g : Matrix (Fin n) (Fin m) ℝ}
    {γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {S H : (Fin n → ℝ) → ℝ}
    {τ u : Fin m → ℝ} {x : ℝ → Fin n → ℝ} {ξ : ℝ → Fin m → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x t))
    (hx : HasDerivAt x (irreversiblePortInput g γPort S H τ (x t) u) t)
    (hξ : HasDerivAt ξ (-irreversiblePortOutput g γPort S H τ (x t) u) t) :
    deriv (fun s ↦ totalPortHamiltonian H u (x s, ξ s)) t = 0 :=
  (hasDerivAt_totalPortHamiltonian_eq_zero hH hx hξ).deriv

/-- Entropy growth law `(d/dt) S_tot(x(t), ξ(t)) = portEntropyProduction` along a joint
`(x, ξ)` trajectory of `(irreversiblePortInput, -irreversiblePortOutput)`. -/
theorem hasDerivAt_totalPortEntropy_eq_portEntropyProduction {g : Matrix (Fin n) (Fin m) ℝ}
    {γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {S H : (Fin n → ℝ) → ℝ}
    {τ u : Fin m → ℝ} {x : ℝ → Fin n → ℝ} {ξ : ℝ → Fin m → ℝ} {t : ℝ}
    (hS : DifferentiableAt ℝ S (x t))
    (hx : HasDerivAt x (irreversiblePortInput g γPort S H τ (x t) u) t)
    (hξ : HasDerivAt ξ (-irreversiblePortOutput g γPort S H τ (x t) u) t) :
    HasDerivAt (fun s ↦ totalPortEntropy S τ (x s, ξ s))
      (portEntropyProduction g γPort S H τ (x t) u) t := by
  have hs : dotProduct (grad S (x t)) (g.mulVec u) =
      dotProduct (g.transpose.mulVec (grad S (x t))) u := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hsum : dotProduct (grad S (x t)) (irreversiblePortInput g γPort S H τ (x t) u) +
      dotProduct τ (-irreversiblePortOutput g γPort S H τ (x t) u) =
      portEntropyProduction g γPort S H τ (x t) u := by
    rw [irreversiblePortInput_def, irreversiblePortOutput_def, portEntropyProduction_def,
      dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hs,
      interfaceDrivingBracket_eq]; ring
  rw [show (fun s ↦ totalPortEntropy S τ (x s, ξ s)) =
      fun s ↦ separableObservable S (linearPortPotential τ) (x s, ξ s) from
    funext fun s ↦ totalPortEntropy_def S τ (x s, ξ s), ← hsum]
  exact hasDerivAt_separable_linear τ hS hx hξ

/-- Derivative corollary for total entropy growth `(d/dt) S_tot = portEntropyProduction`. -/
theorem deriv_totalPortEntropy_eq_portEntropyProduction {g : Matrix (Fin n) (Fin m) ℝ}
    {γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {S H : (Fin n → ℝ) → ℝ}
    {τ u : Fin m → ℝ} {x : ℝ → Fin n → ℝ} {ξ : ℝ → Fin m → ℝ} {t : ℝ}
    (hS : DifferentiableAt ℝ S (x t))
    (hx : HasDerivAt x (irreversiblePortInput g γPort S H τ (x t) u) t)
    (hξ : HasDerivAt ξ (-irreversiblePortOutput g γPort S H τ (x t) u) t) :
    deriv (fun s ↦ totalPortEntropy S τ (x s, ξ s)) t =
      portEntropyProduction g γPort S H τ (x t) u :=
  (hasDerivAt_totalPortEntropy_eq_portEntropyProduction hS hx hξ).deriv

/-- Factorization of the irreversible interface port map through `Dynamics.portBundleLinearMap 0 g`
multiplied by `γ_port * {S_tot, H_tot}_{J_port}`. -/
theorem irreversiblePortMap_eq_smul_portBundle (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (irreversiblePortInput g γPort S H τ x u, irreversiblePortOutput g γPort S H τ x u) =
      (γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x) •
        portBundleLinearMap 0 g (grad H x, u) := by
  rw [irreversiblePortInput_def, irreversiblePortOutput_def, portBundleLinearMap_apply,
    Matrix.zero_mulVec, zero_add, Prod.smul_mk]

/-- Factorization through `Dynamics.losslessPortDrift 0 (fun _ ↦ g) H x u` and
`Dynamics.portOutput (fun _ ↦ g) H x`. -/
theorem irreversiblePortMap_eq_smul_losslessPort (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (irreversiblePortInput g γPort S H τ x u, irreversiblePortOutput g γPort S H τ x u) =
      (γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x) •
        (losslessPortDrift 0 (fun _ ↦ g) H x u, portOutput (fun _ ↦ g) H x) := by
  rw [irreversiblePortMap_eq_smul_portBundle,
    ← portBundleLinearMap_grad 0 (fun _ ↦ g) H x u, Pi.zero_apply]

/-- Smooth strictly-positive witness showing the irreversible port input map can be non-affine
in `u` while the conjugate port output depends nontrivially on `u`. -/
theorem exists_irreversiblePortMap_nonAffine_and_inputDependentOutput :
    ∃ (g : Matrix (Fin 1) (Fin 1) ℝ) (γPort : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (S H : (Fin 1 → ℝ) → ℝ) (τ : Fin 1 → ℝ) (x u₁ u₂ : Fin 1 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) S ∧ ContDiff ℝ (⊤ : ℕ∞) H ∧ (∀ y p v, 0 < γPort y p v) ∧
      irreversiblePortInput g γPort S H τ x 0 +
        irreversiblePortInput g γPort S H τ x ((2 : ℝ) • u₂) ≠
        (2 : ℝ) • irreversiblePortInput g γPort S H τ x u₂ ∧
      (¬ ∃ (b : Fin 1 → ℝ) (L : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)),
        ∀ v, irreversiblePortInput g γPort S H τ x v = L v + b) ∧
      irreversiblePortOutput g γPort S H τ x u₁ ≠
        irreversiblePortOutput g γPort S H τ x u₂ := by
  let g : Matrix (Fin 1) (Fin 1) ℝ := 1
  let γPort : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ _ ↦ 1
  let S : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0; let H : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
  let τ : Fin 1 → ℝ := 0; let x : Fin 1 → ℝ := 0; let u₁ : Fin 1 → ℝ := 0
  let u₂ : Fin 1 → ℝ := fun _ ↦ 1
  have hin : ∀ v, irreversiblePortInput g γPort S H τ x v 0 = v 0 ^ 2 := fun v ↦ by
    simp only [irreversiblePortInput_apply, interfaceDrivingBracket_eq, g, γPort, S, H, τ,
      grad_coord, Matrix.transpose_one, Matrix.one_mulVec, Pi.zero_apply, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.single_eq_same]; ring
  have hnonlin : irreversiblePortInput g γPort S H τ x 0 +
      irreversiblePortInput g γPort S H τ x ((2 : ℝ) • u₂) ≠
      (2 : ℝ) • irreversiblePortInput g γPort S H τ x u₂ := fun heq ↦ by
    have h0 := congrFun heq 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hin, Pi.zero_apply, u₂] at h0
    norm_num at h0
  refine ⟨g, γPort, S, H, τ, x, u₁, u₂, contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0,
    contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0, fun _ _ _ ↦ zero_lt_one, hnonlin, ?_, ?_⟩
  · rintro ⟨b, L, haff⟩
    have h0 : irreversiblePortInput g γPort S H τ x 0 = b := by simpa using haff 0
    have h2u : irreversiblePortInput g γPort S H τ x ((2 : ℝ) • u₂) = (2 : ℝ) • L u₂ + b := by
      simpa only [map_smul] using haff ((2 : ℝ) • u₂)
    exact hnonlin (by rw [h0, h2u, haff u₂, smul_add]; module)
  · intro heq; have h0 := congrFun heq 0
    simp only [irreversiblePortOutput_apply, interfaceDrivingBracket_eq, g, γPort, S, H, τ,
      u₁, u₂, grad_coord, Matrix.transpose_one, Matrix.one_mulVec, Pi.zero_apply, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.single_eq_same] at h0
    norm_num at h0

/-- Compartment-sum specialization of `totalPortEntropy` at `τ = fun _ ↦ 1`. -/
theorem totalPortEntropy_ones (S : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    totalPortEntropy S (fun _ ↦ 1) (x, ξ) = S x + ∑ k : Fin m, ξ k := by
  rw [totalPortEntropy_apply]; simp only [dotProduct, one_mul]

/-- Compartment-sum specialization of `interfaceDrivingBracket` at `τ = fun _ ↦ 1`. -/
theorem interfaceDrivingBracket_ones (g : Matrix (Fin n) (Fin m) ℝ)
    (S H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    interfaceDrivingBracket g S H (fun _ ↦ 1) u x =
      dotProduct (g.transpose.mulVec (grad S x)) u -
        ∑ k : Fin m, (g.transpose.mulVec (grad H x)) k := by
  rw [interfaceDrivingBracket_eq]; simp only [dotProduct, one_mul]

end EnvironmentEmbedding

/-! ### Section 3.3: Block-matrix formulation, energy/entropy balances, and Second Law -/

section IrreversibleInterfaceSystems

variable {n m : ℕ} {U : Set (Fin m → ℝ)}

private lemma fromBlocks_diag_transpose (J : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks J (0 : Matrix (Fin n) (Fin m) ℝ) 0
      (0 : Matrix (Fin m) (Fin m) ℝ)).transpose =
      Matrix.fromBlocks J.transpose (0 : Matrix (Fin n) (Fin m) ℝ) 0
        (0 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
    Matrix.transpose_zero]

private lemma fromBlocks_diag_mulVec (J : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → ℝ) (u : Fin m → ℝ) :
    (Matrix.fromBlocks J (0 : Matrix (Fin n) (Fin m) ℝ) 0
      (0 : Matrix (Fin m) (Fin m) ℝ)).mulVec (Sum.elim α u) = Sum.elim (J.mulVec α) 0 := by
  ext (i | k) <;> simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, Pi.zero_apply]

/-- Skew-symmetry of `portIPHSOperatorMatrix` whenever `J` is skew-symmetric. -/
theorem portIPHSOperatorMatrix_transpose_eq_neg {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.transpose = -J) (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (portIPHSOperatorMatrix J γ g γPort S H τ x u).transpose =
      -portIPHSOperatorMatrix J γ g γPort S H τ x u := by
  rw [portIPHSOperatorMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, fromBlocks_diag_transpose, hJ, interfacePortMatrix_transpose]
  ext (i | k) (j | l) <;> simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, interfacePortMatrix_inl_inl,
    interfacePortMatrix_inl_inr, interfacePortMatrix_inr_inl, interfacePortMatrix_inr_inr] <;>
    ring

/-- Block-matrix action generating `(portIPHSDrift, -irreversiblePortOutput)`. -/
theorem portIPHSOperatorMatrix_mulVec_elim (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (portIPHSOperatorMatrix J γ g γPort S H τ x u).mulVec (Sum.elim (grad H x) u) =
      Sum.elim (portIPHSDrift J γ g γPort S H τ x u)
        (-irreversiblePortOutput g γPort S H τ x u) := by
  rw [portIPHSOperatorMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    fromBlocks_diag_mulVec, interfacePortMatrix_mulVec_sumElim]
  ext (i | k)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, portIPHSDrift_apply,
      iphsPoissonBracket_apply]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, Pi.zero_apply, mul_zero,
      zero_add, Pi.neg_apply, irreversiblePortOutput_apply]; ring

namespace IrreversiblePortHamiltonianOn

variable (P : IrreversiblePortHamiltonianOn n m U)

/-- Skew-symmetry of `P.operatorMatrix x u` for any `IrreversiblePortHamiltonianOn`. -/
theorem operatorMatrix_skew (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (P.operatorMatrix x u).transpose = -P.operatorMatrix x u := by
  rw [operatorMatrix_def]
  exact portIPHSOperatorMatrix_transpose_eq_neg P.skew_J P.γ P.g P.γPort P.S P.H P.τ x u

/-- Bundled block-matrix equation generating `(P.drift x u, -P.output x u)`. -/
theorem operatorMatrix_mulVec_elim (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (P.operatorMatrix x u).mulVec (Sum.elim (grad P.H x) u) =
      Sum.elim (P.drift x u) (-P.output x u) := by
  rw [operatorMatrix_def, drift_def, output_def]
  exact portIPHSOperatorMatrix_mulVec_elim P.J P.γ P.g P.γPort P.S P.H P.τ x u

/-- Alternating pairing of `Sum.elim (grad P.H x) u` against `P.operatorMatrix x u`. -/
theorem dotProduct_elim_grad_H_operatorMatrix (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (Sum.elim (grad P.H x) u)
      ((P.operatorMatrix x u).mulVec (Sum.elim (grad P.H x) u)) = 0 :=
  dotProduct_mulVec_self_of_transpose_eq_neg (P.operatorMatrix_skew x u) (Sum.elim (grad P.H x) u)

/-- Lossless impedance energy-balance pairing `∇H(x) · P.drift x u - P.output x u · u = 0`. -/
theorem dotProduct_grad_H_drift_sub_supply (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (grad P.H x) (P.drift x u) - dotProduct (P.output x u) u = 0 := by
  have h0 := P.dotProduct_elim_grad_H_operatorMatrix x u
  rw [P.operatorMatrix_mulVec_elim, dotProduct_sumElim, dotProduct_neg,
    dotProduct_comm u (P.output x u), ← sub_eq_add_neg] at h0; exact h0

/-- Pointwise power balance `∇H(x) · P.drift x u = P.output x u · u`. -/
theorem dotProduct_grad_H_drift (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (grad P.H x) (P.drift x u) = dotProduct (P.output x u) u :=
  sub_eq_zero.mp (P.dotProduct_grad_H_drift_sub_supply x u)

/-- Trajectory energy balance `(d/dt)(P.H ∘ x)(t) = P.output (x t) (u t) · u(t)`. -/
theorem hasDerivAt_energy_balance {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.H ∘ x) (dotProduct (P.output (x t) (u t)) (u t)) t := by
  rw [← P.dotProduct_grad_H_drift (x t) (u t)]
  exact hasDerivAt_comp_eq_dotProduct_grad ((P.smooth_H.differentiable (by simp)) (x t)) hx

/-- Trajectory energy-balance equation `deriv (P.H ∘ x) t - P.output (x t) (u t) · u(t) = 0`. -/
theorem deriv_H_sub_supply_eq_zero {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    deriv (P.H ∘ x) t - dotProduct (P.output (x t) (u t)) (u t) = 0 := by
  rw [(P.hasDerivAt_energy_balance hx).deriv, sub_self]

/-- Left-multiplying `P.operatorMatrix x u *ᵥ Sum.elim (grad P.H x) u` by
`Sum.elim (grad P.S x) P.τ` yields `P.internalEntropyProd x + P.portEntropyProd x u`. -/
theorem dotProduct_elim_grad_S_operatorMatrix (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (Sum.elim (grad P.S x) P.τ)
      ((P.operatorMatrix x u).mulVec (Sum.elim (grad P.H x) u)) =
      P.internalEntropyProd x + P.portEntropyProd x u := by
  rw [operatorMatrix_def, portIPHSOperatorMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, fromBlocks_diag_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_sumElim, dotProduct_zero, add_zero,
    ← iphsPoissonBracket_apply, ← interfaceDrivingBracket_def, internalEntropyProd_def,
    portEntropyProd_def, internalEntropyProduction_def, portEntropyProduction_def]; ring

/-- Pointwise entropy balance pairing `∇S(x) · P.drift x u - P.τ · P.output x u`. -/
theorem dotProduct_grad_S_drift_sub_entropy_supply (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (grad P.S x) (P.drift x u) - dotProduct P.τ (P.output x u) =
      P.internalEntropyProd x + P.portEntropyProd x u := by
  have h := P.dotProduct_elim_grad_S_operatorMatrix x u
  rw [P.operatorMatrix_mulVec_elim, dotProduct_sumElim, dotProduct_neg, ← sub_eq_add_neg] at h
  exact h

/-- Trajectory entropy balance `(d/dt)(P.S ∘ x)(t) = σ_int + σ_port + P.τ · P.output`. -/
theorem hasDerivAt_entropy_balance {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.S ∘ x) (P.internalEntropyProd (x t) + P.portEntropyProd (x t) (u t) +
        dotProduct P.τ (P.output (x t) (u t))) t := by
  rw [← sub_eq_iff_eq_add.mp (P.dotProduct_grad_S_drift_sub_entropy_supply (x t) (u t))]
  exact hasDerivAt_comp_eq_dotProduct_grad ((P.smooth_S.differentiable (by simp)) (x t)) hx

/-- Trajectory entropy-balance equation `deriv (P.S ∘ x) t - P.τ · P.output = σ_int + σ_port`. -/
theorem deriv_S_sub_entropy_supply_eq {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    deriv (P.S ∘ x) t - dotProduct P.τ (P.output (x t) (u t)) =
      P.internalEntropyProd (x t) + P.portEntropyProd (x t) (u t) := by
  rw [(P.hasDerivAt_entropy_balance hx).deriv]; ring

/-- Second-Law nonnegativity of internal entropy production `0 ≤ P.internalEntropyProd x`. -/
theorem internalEntropyProd_nonneg (x : Fin n → ℝ) : 0 ≤ P.internalEntropyProd x := by
  rw [internalEntropyProd_apply]; exact mul_nonneg (P.pos_γ x).le (sq_nonneg _)

/-- Second-Law nonnegativity of `P.portEntropyProd x u` for admissible inputs `u ∈ U`. -/
theorem portEntropyProd_nonneg {x : Fin n → ℝ} {u : Fin m → ℝ} (hu : u ∈ U) :
    0 ≤ P.portEntropyProd x u := by
  rw [portEntropyProd_apply]; exact mul_nonneg (P.pos_γPort x u hu).le (sq_nonneg _)

/-- Second-Law nonnegativity of total entropy production for admissible inputs `u ∈ U`. -/
theorem totalEntropyProd_nonneg {x : Fin n → ℝ} {u : Fin m → ℝ} (hu : u ∈ U) :
    0 ≤ P.internalEntropyProd x + P.portEntropyProd x u :=
  add_nonneg (P.internalEntropyProd_nonneg x) (P.portEntropyProd_nonneg hu)

/-- Port equilibrium characterization for admissible inputs `u ∈ U`. -/
theorem portEntropyProd_eq_zero_iff {x : Fin n → ℝ} {u : Fin m → ℝ} (hu : u ∈ U) :
    P.portEntropyProd x u = 0 ↔ interfaceDrivingBracket P.g P.S P.H P.τ u x = 0 := by
  rw [portEntropyProd_apply, mul_eq_zero, sq_eq_zero_iff]
  exact or_iff_right (P.pos_γPort x u hu).ne'

/-- Joint equilibrium characterization for admissible inputs `u ∈ U`. -/
theorem totalEntropyProd_eq_zero_iff {x : Fin n → ℝ} {u : Fin m → ℝ} (hu : u ∈ U) :
    P.internalEntropyProd x + P.portEntropyProd x u = 0 ↔
      iphsPoissonBracket P.J P.S P.H x = 0 ∧ interfaceDrivingBracket P.g P.S P.H P.τ u x = 0 := by
  rw [add_eq_zero_iff_of_nonneg (P.internalEntropyProd_nonneg x) (P.portEntropyProd_nonneg hu),
    P.portEntropyProd_eq_zero_iff hu, internalEntropyProd_apply, mul_eq_zero, sq_eq_zero_iff,
    iphsPoissonBracket_apply]
  exact and_congr_left fun _ ↦ or_iff_right (P.pos_γ x).ne'

/-- Vanishing of `P.drift x u` and `P.output x u` at zero total entropy production. -/
theorem drift_and_output_eq_zero_of_totalEntropyProd_eq_zero {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hu : u ∈ U) (h : P.internalEntropyProd x + P.portEntropyProd x u = 0) :
    P.drift x u = 0 ∧ P.output x u = 0 := by
  obtain ⟨hint, hport⟩ := (P.totalEntropyProd_eq_zero_iff hu).mp h
  rw [iphsPoissonBracket_apply] at hint
  refine ⟨?_, ?_⟩
  · ext i; rw [drift_apply, hint, hport, Pi.zero_apply]; ring
  · ext k; rw [output_apply, hport, Pi.zero_apply]; ring

end IrreversiblePortHamiltonianOn

namespace IrreversiblePortHamiltonian

variable (P : IrreversiblePortHamiltonian n m)

/-- Unconditional trajectory energy balance on `IrreversiblePortHamiltonian n m`. -/
theorem hasDerivAt_energy_balance {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.H ∘ x) (dotProduct (P.output (x t) (u t)) (u t)) t :=
  IrreversiblePortHamiltonianOn.hasDerivAt_energy_balance P hx

/-- Unconditional trajectory energy-balance difference on `IrreversiblePortHamiltonian n m`. -/
theorem deriv_H_sub_supply_eq_zero {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    deriv (P.H ∘ x) t - dotProduct (P.output (x t) (u t)) (u t) = 0 :=
  IrreversiblePortHamiltonianOn.deriv_H_sub_supply_eq_zero P hx

/-- Unconditional trajectory entropy balance on `IrreversiblePortHamiltonian n m`. -/
theorem hasDerivAt_entropy_balance {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.S ∘ x) (P.internalEntropyProd (x t) + P.portEntropyProd (x t) (u t) +
        dotProduct P.τ (P.output (x t) (u t))) t :=
  IrreversiblePortHamiltonianOn.hasDerivAt_entropy_balance P hx

/-- Unconditional trajectory entropy-balance difference on `IrreversiblePortHamiltonian n m`. -/
theorem deriv_S_sub_entropy_supply_eq {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    deriv (P.S ∘ x) t - dotProduct P.τ (P.output (x t) (u t)) =
      P.internalEntropyProd (x t) + P.portEntropyProd (x t) (u t) :=
  IrreversiblePortHamiltonianOn.deriv_S_sub_entropy_supply_eq P hx

/-- Unconditional Second-Law nonnegativity of `P.portEntropyProd x u`. -/
theorem portEntropyProd_nonneg (x : Fin n → ℝ) (u : Fin m → ℝ) : 0 ≤ P.portEntropyProd x u :=
  IrreversiblePortHamiltonianOn.portEntropyProd_nonneg P (Set.mem_univ u)

/-- Unconditional Second-Law nonnegativity of total entropy production. -/
theorem totalEntropyProd_nonneg (x : Fin n → ℝ) (u : Fin m → ℝ) :
    0 ≤ P.internalEntropyProd x + P.portEntropyProd x u :=
  IrreversiblePortHamiltonianOn.totalEntropyProd_nonneg P (Set.mem_univ u)

/-- Unconditional port equilibrium characterization on `IrreversiblePortHamiltonian n m`. -/
theorem portEntropyProd_eq_zero_iff (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.portEntropyProd x u = 0 ↔ interfaceDrivingBracket P.g P.S P.H P.τ u x = 0 :=
  IrreversiblePortHamiltonianOn.portEntropyProd_eq_zero_iff P (Set.mem_univ u)

/-- Unconditional joint equilibrium characterization on `IrreversiblePortHamiltonian n m`. -/
theorem totalEntropyProd_eq_zero_iff (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.internalEntropyProd x + P.portEntropyProd x u = 0 ↔
      iphsPoissonBracket P.J P.S P.H x = 0 ∧ interfaceDrivingBracket P.g P.S P.H P.τ u x = 0 :=
  IrreversiblePortHamiltonianOn.totalEntropyProd_eq_zero_iff P (Set.mem_univ u)

/-- Unconditional vanishing of `P.drift x u` and `P.output x u` at zero entropy production. -/
theorem drift_and_output_eq_zero_of_totalEntropyProd_eq_zero {x : Fin n → ℝ} {u : Fin m → ℝ}
    (h : P.internalEntropyProd x + P.portEntropyProd x u = 0) :
    P.drift x u = 0 ∧ P.output x u = 0 :=
  IrreversiblePortHamiltonianOn.drift_and_output_eq_zero_of_totalEntropyProd_eq_zero P
    (Set.mem_univ u) h

end IrreversiblePortHamiltonian

end IrreversibleInterfaceSystems

/-! ### Global unrestricted witness on `(Fin 2 → ℝ) × (Fin 1 → ℝ)` -/

section Witness

/-- Global unrestricted (`U = Set.univ`) `IrreversiblePortHamiltonian 2 1` witness with quadratic
Hamiltonian, linear entropy, symplectic matrix `stdSymplecticMatrix2D`, unit constitutive
multipliers, coordinate-1 port coupling, and compartment-sum `τ = 1`. -/
noncomputable def canonicalIrreversiblePortHamiltonian : IrreversiblePortHamiltonian 2 1 where
  H x := (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
  S x := x 0 + x 1
  J := stdSymplecticMatrix2D
  γ _ _ := 1
  g := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  τ _ := 1
  γPort _ _ _ := 1
  smooth_H := contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2))
  smooth_S :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  skew_J := stdSymplecticMatrix2D_transpose
  smooth_γ := contDiff_const
  pos_γ _ := zero_lt_one
  pos_γPort _ _ _ := zero_lt_one

@[simp, grind =] theorem canonicalIrreversiblePortHamiltonian_H (x : Fin 2 → ℝ) :
    canonicalIrreversiblePortHamiltonian.H x = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by rfl
@[simp, grind =] theorem canonicalIrreversiblePortHamiltonian_S (x : Fin 2 → ℝ) :
    canonicalIrreversiblePortHamiltonian.S x = x 0 + x 1 := by rfl
@[simp, grind =] theorem canonicalIrreversiblePortHamiltonian_J :
    canonicalIrreversiblePortHamiltonian.J = stdSymplecticMatrix2D := by rfl
@[simp, grind =] theorem canonicalIrreversiblePortHamiltonian_γ (x p : Fin 2 → ℝ) :
    canonicalIrreversiblePortHamiltonian.γ x p = 1 := by rfl
@[simp, grind =] theorem canonicalIrreversiblePortHamiltonian_g_apply (i : Fin 2) (k : Fin 1) :
    canonicalIrreversiblePortHamiltonian.g i k = if i = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem canonicalIrreversiblePortHamiltonian_τ (k : Fin 1) :
    canonicalIrreversiblePortHamiltonian.τ k = 1 := by rfl
@[simp, grind =] theorem canonicalIrreversiblePortHamiltonian_γPort (x p : Fin 2 → ℝ)
    (u : Fin 1 → ℝ) : canonicalIrreversiblePortHamiltonian.γPort x p u = 1 := by rfl

/-- Coordinate gradient of `canonicalIrreversiblePortHamiltonian.H` is the identity `x ↦ x`. -/
@[simp, grind =] theorem grad_canonicalIrreversiblePortHamiltonian_H (x : Fin 2 → ℝ) :
    grad canonicalIrreversiblePortHamiltonian.H x = x := by
  have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) 1 x).differentiableAt
  ext i
  rw [grad_apply, show canonicalIrreversiblePortHamiltonian.H =
      fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y 0 * y 0 + y 1 * y 1) from
      funext fun y ↦ by rw [canonicalIrreversiblePortHamiltonian_H, sq, sq],
    partialDeriv_const_mul, partialDeriv_add i (h0.fun_mul h0) (h1.fun_mul h1),
    partialDeriv_mul i h0 h0, partialDeriv_mul i h1 h1]
  by_cases hi : i = 0
  · subst hi; rw [partialDeriv_coord_self 0 x, partialDeriv_coord_of_ne (by decide) x]; ring
  · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
    subst hi1; rw [partialDeriv_coord_of_ne (by decide) x, partialDeriv_coord_self 1 x]; ring

/-- Coordinate gradient of `canonicalIrreversiblePortHamiltonian.S` is the all-ones vector. -/
@[simp, grind =] theorem grad_canonicalIrreversiblePortHamiltonian_S (x : Fin 2 → ℝ) :
    grad canonicalIrreversiblePortHamiltonian.S x = fun _ ↦ 1 := by
  have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) 1 x).differentiableAt
  rw [show canonicalIrreversiblePortHamiltonian.S = fun y : Fin 2 → ℝ ↦ y 0 + y 1 from
      funext canonicalIrreversiblePortHamiltonian_S, grad_add h0 h1, grad_coord, grad_coord]
  ext i; fin_cases i <;> simp

/-- Joint non-vacuity witness: on `canonicalIrreversiblePortHamiltonian`, there exist `x` and `u`
with strictly positive internal and interface port entropy production simultaneously. -/
theorem exists_canonicalIrreversiblePortHamiltonian_pos_entropyProd :
    ∃ (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      0 < canonicalIrreversiblePortHamiltonian.internalEntropyProd x ∧
      0 < canonicalIrreversiblePortHamiltonian.portEntropyProd x u := by
  refine ⟨Pi.single 0 1, fun _ ↦ 1, ?_, ?_⟩
  · rw [IrreversiblePortHamiltonianOn.internalEntropyProd_apply,
      canonicalIrreversiblePortHamiltonian_γ, canonicalIrreversiblePortHamiltonian_J,
      grad_canonicalIrreversiblePortHamiltonian_S, grad_canonicalIrreversiblePortHamiltonian_H]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, stdSymplecticMatrix2D_apply]
  · rw [IrreversiblePortHamiltonianOn.portEntropyProd_apply,
      canonicalIrreversiblePortHamiltonian_γPort, interfaceDrivingBracket_eq,
      grad_canonicalIrreversiblePortHamiltonian_S, grad_canonicalIrreversiblePortHamiltonian_H]
    simp [dotProduct, Matrix.mulVec]

end Witness

end Papers.arxiv_2302_09026
