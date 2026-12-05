module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Faria Martins, Frank W Nijhoff, Daniel
   Riccombeni, "The Darboux-KP system as an integrable Chern-Simons multiform theory in infinite
   dimensional space", arXiv:2305.03182 (v1), https://arxiv.org/abs/2305.03182. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2305_03182.MiwaSpace
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Darboux-KP System, Smooth Lagrangian 3-Form Closure, and KP $\tau$-Function Realizations

Section 1 of `arXiv:2305.03182v1` on `MiwaSpace ι`: `IsDarbouxKPSolution`,
smooth $\ell^\infty$ Lagrangian 3-form `darbouxKPLagrangian3Form` and 3-chain action
`darbouxKPAction`, double-zero identity `darbouxKPExtDerivComp_eq_doubleZero` and closure
`extDeriv_darbouxKPLagrangian3Form_eq_zero`, discrete and continuous KP $\tau$-function
realizations and Miwa time map identities, and the smooth witness `expDarbouxField` on
`MiwaSpace ℤ`. Source discrepancies: in `\eqref{eq:Beqs}`, "whenever $p_j, p_j, p_k$ are
different" is
formalized with pairwise distinctness $i \neq j$, $j \neq k$, $i \neq k$.
-/

public section

open ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace Papers.arxiv_2305_03182

section DarbouxSystem
variable {ι : Type*}

/-- Darboux curvature residual $F_{abc}(x) = \partial_{\xi_a} B_{bc}(x) - B_{ba}(x) B_{ac}(x)$. -/
noncomputable def darbouxResidual (B : ι → ι → MiwaSpace ι → ℝ) (a b c : ι) (x : MiwaSpace ι) : ℝ :=
  partialXi a (B b c) x - B b a x * B a c x
/-- Unfolding identity for `darbouxResidual`. -/
theorem darbouxResidual_def (B : ι → ι → MiwaSpace ι → ℝ) (a b c : ι) (x : MiwaSpace ι) :
    darbouxResidual B a b c x = partialXi a (B b c) x - B b a x * B a c x := by rfl
/-- Generalized Darboux-KP system (`\eqref{eq:Beqs}`). -/
def IsDarbouxKPSolution (B : ι → ι → MiwaSpace ι → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (B i j)) ∧ ∀ (x : MiwaSpace ι) {i j k : ι}, i ≠ j → j ≠ k → i ≠ k →
    partialXi k (B i j) x = B i k x * B k j x
/-- Unfolding equivalence for `IsDarbouxKPSolution`. -/
@[simp] theorem isDarbouxKPSolution_iff (B : ι → ι → MiwaSpace ι → ℝ) :
    IsDarbouxKPSolution B ↔ (∀ i j, ContDiff ℝ ∞ (B i j)) ∧ ∀ (x : MiwaSpace ι) {i j k : ι},
      i ≠ j → j ≠ k → i ≠ k → partialXi k (B i j) x = B i k x * B k j x := by rfl
/-- Each entry of a Darboux-KP solution is $C^\infty$. -/
theorem IsDarbouxKPSolution.contDiff {B : ι → ι → MiwaSpace ι → ℝ} (hB : IsDarbouxKPSolution B)
    (i j : ι) : ContDiff ℝ ∞ (B i j) := hB.1 i j
/-- Vanishing of $F_{kij}(x) = 0$ on pairwise distinct indices for a Darboux-KP solution. -/
theorem IsDarbouxKPSolution.darbouxResidual_eq_zero {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsDarbouxKPSolution B) (x : MiwaSpace ι) {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : darbouxResidual B k i j x = 0 := sub_eq_zero.mpr (hB.2 x hij hjk hik)

/-- Lagrangian 3-form component $\mathcal{L}_{pqr}(x)$ (`\eqref{eq:Lagr}`). -/
noncomputable def darbouxKPLagrangianComp (B : ι → ι → MiwaSpace ι → ℝ) (p q r : ι)
    (x : MiwaSpace ι) : ℝ :=
  (1 / 2 : ℝ) * (B r q x * partialXi p (B q r) x - B q r x * partialXi p (B r q) x) +
    (1 / 2 : ℝ) * (B q p x * partialXi r (B p q) x - B p q x * partialXi r (B q p) x) +
    (1 / 2 : ℝ) * (B p r x * partialXi q (B r p) x - B r p x * partialXi q (B p r) x) +
    B r p x * B p q x * B q r x - B r q x * B q p x * B p r x
/-- Unfolding identity for `darbouxKPLagrangianComp`. -/
theorem darbouxKPLagrangianComp_def (B : ι → ι → MiwaSpace ι → ℝ) (p q r : ι) (x : MiwaSpace ι) :
    darbouxKPLagrangianComp B p q r x =
      (1 / 2 : ℝ) * (B r q x * partialXi p (B q r) x - B q r x * partialXi p (B r q) x) +
        (1 / 2 : ℝ) * (B q p x * partialXi r (B p q) x - B p q x * partialXi r (B q p) x) +
        (1 / 2 : ℝ) * (B p r x * partialXi q (B r p) x - B r p x * partialXi q (B p r) x) +
        B r p x * B p q x * B q r x - B r q x * B q p x * B p r x := by rfl
/-- Antisymmetry of $\mathcal{L}_{pqr}(x)$ under swapping the first two indices. -/
theorem darbouxKPLagrangianComp_swap_12 (B : ι → ι → MiwaSpace ι → ℝ) (p q r : ι)
    (x : MiwaSpace ι) : darbouxKPLagrangianComp B q p r x = -darbouxKPLagrangianComp B p q r x := by
  simp only [darbouxKPLagrangianComp]; ring
/-- Antisymmetry of $\mathcal{L}_{pqr}(x)$ under swapping the last two indices. -/
theorem darbouxKPLagrangianComp_swap_23 (B : ι → ι → MiwaSpace ι → ℝ) (p q r : ι)
    (x : MiwaSpace ι) : darbouxKPLagrangianComp B p r q x = -darbouxKPLagrangianComp B p q r x := by
  simp only [darbouxKPLagrangianComp]; ring
/-- Antisymmetry of $\mathcal{L}_{pqr}(x)$ under swapping the outer indices. -/
theorem darbouxKPLagrangianComp_swap_13 (B : ι → ι → MiwaSpace ι → ℝ) (p q r : ι)
    (x : MiwaSpace ι) : darbouxKPLagrangianComp B r q p x = -darbouxKPLagrangianComp B p q r x := by
  simp only [darbouxKPLagrangianComp]; ring
/-- Vanishing of $\mathcal{L}_{pqr}(x)$ whenever two indices coincide. -/
theorem darbouxKPLagrangianComp_eq_zero_of_eq (B : ι → ι → MiwaSpace ι → ℝ) {p q r : ι}
    (h : p = q ∨ q = r ∨ p = r) (x : MiwaSpace ι) : darbouxKPLagrangianComp B p q r x = 0 := by
  rcases h with rfl | rfl | rfl <;> simp only [darbouxKPLagrangianComp] <;> ring
/-- Total $S_3$-antisymmetry of `darbouxKPLagrangianComp`. -/
theorem darbouxKPLagrangianComp_perm (B : ι → ι → MiwaSpace ι → ℝ) (σ : Equiv.Perm (Fin 3))
    (idx : Fin 3 → ι) (x : MiwaSpace ι) :
    darbouxKPLagrangianComp B (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) x =
      (Equiv.Perm.sign σ : ℝ) * darbouxKPLagrangianComp B (idx 0) (idx 1) (idx 2) x := by
  rcases (Equiv.Perm.decomposeFin' (n := 1)).symm.surjective σ with ⟨⟨a, τ⟩, rfl⟩
  rcases (Equiv.Perm.decomposeFin' (n := 0)).symm.surjective τ with
    ⟨⟨b, (ρ : Equiv.Perm (Fin 1))⟩, rfl⟩
  rw [Subsingleton.elim ρ 1]; simp only [Equiv.Perm.decomposeFin'_symm]
  let π := Equiv.Perm.decomposeFin'Symm a (Equiv.Perm.decomposeFin'Symm b 1)
  have h0 : π 0 = a := Equiv.Perm.decomposeFin'Symm_zero a _
  have h1 : π 1 = a.succAbove b := (Equiv.Perm.decomposeFin'Symm_succ a _ 0).trans
    (congr_arg a.succAbove (Equiv.Perm.decomposeFin'Symm_zero b 1))
  have h2 : π 2 = a.succAbove (b.succAbove 0) := (Equiv.Perm.decomposeFin'Symm_succ a _ 1).trans
    (congr_arg a.succAbove (Equiv.Perm.decomposeFin'Symm_succ b 1 0))
  change darbouxKPLagrangianComp B (idx (π 0)) (idx (π 1)) (idx (π 2)) x =
    (Equiv.Perm.sign π : ℝ) * _
  rw [h0, h1, h2, Equiv.Perm.sign_decomposeFin'Symm, Equiv.Perm.sign_decomposeFin'Symm, map_one]
  fin_cases a <;> fin_cases b <;>
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] <;>
    norm_num [Fin.succAbove, Fin.lt_def, Fin.ext_iff] <;>
    simp only [darbouxKPLagrangianComp] <;> ring

/-- Smooth $\ell^\infty$ lift of the Darboux-KP Lagrangian components. -/
noncomputable def darbouxKPLagrangianLp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : BoundedFamily (Fin 3 → ι) :=
  let b (a c : Fin 3) :=
    boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx a, idx c)) (hB.lpLift x)
  let db (a u v : Fin 3) :=
    boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx a, idx u, idx v)) (hB.partialLpLift x)
  (1 / 2 : ℝ) • (b 2 1 * db 0 1 2 - b 1 2 * db 0 2 1) +
    (1 / 2 : ℝ) • (b 1 0 * db 2 0 1 - b 0 1 * db 2 1 0) +
    (1 / 2 : ℝ) • (b 0 2 * db 1 2 0 - b 2 0 * db 1 0 2) +
    b 2 0 * b 0 1 * b 1 2 - b 2 1 * b 1 0 * b 0 2
/-- Coordinate evaluation of `darbouxKPLagrangianLp B hB x`. -/
@[simp] theorem darbouxKPLagrangianLp_apply (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) (idx : Fin 3 → ι) :
    darbouxKPLagrangianLp B hB x idx = darbouxKPLagrangianComp B (idx 0) (idx 1) (idx 2) x := by
  simp only [darbouxKPLagrangianLp, darbouxKPLagrangianComp_def, lp.coeFn_add, lp.coeFn_sub,
    lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply, hB.lpLift_apply, hB.partialLpLift_apply]
/-- Smoothness of `darbouxKPLagrangianLp B hB`. -/
theorem contDiff_darbouxKPLagrangianLp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ (darbouxKPLagrangianLp B hB) := by
  have hb (a c : Fin 3) :=
    (boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx a, idx c))).contDiff.comp
      hB.contDiff_lpLift
  have hdb (a u v : Fin 3) := (boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦
    (idx a, idx u, idx v))).contDiff.comp hB.contDiff_partialLpLift
  unfold darbouxKPLagrangianLp
  exact ((((((hb 2 1).mul (hdb 0 1 2)).sub ((hb 1 2).mul (hdb 0 2 1))).const_smul (1 / 2 : ℝ)).add
    ((((hb 1 0).mul (hdb 2 0 1)).sub ((hb 0 1).mul (hdb 2 1 0))).const_smul (1 / 2 : ℝ))).add
    ((((hb 0 2).mul (hdb 1 2 0)).sub ((hb 2 0).mul (hdb 1 0 2))).const_smul (1 / 2 : ℝ))).add
    (((hb 2 0).mul (hb 0 1)).mul (hb 1 2)) |>.sub (((hb 2 1).mul (hb 1 0)).mul (hb 0 2))

/-- Smooth Lagrangian differential 3-form $\mathsf{L}$ (`\eqref{eq:gen3form}`) on `MiwaSpace ι`. -/
noncomputable def darbouxKPLagrangian3Form (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin 3]→L[ℝ] ℝ :=
  miwaSeriesCLM 3 (darbouxKPLagrangianLp B hB x)
/-- Unfolding identity for `darbouxKPLagrangian3Form`. -/
theorem darbouxKPLagrangian3Form_def (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) :
    darbouxKPLagrangian3Form B hB x = miwaSeriesCLM 3 (darbouxKPLagrangianLp B hB x) := by rfl
/-- $C^\infty$ smoothness of `darbouxKPLagrangian3Form B hB` on `MiwaSpace ι`. -/
theorem contDiff_darbouxKPLagrangian3Form (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ (darbouxKPLagrangian3Form B hB) :=
  (miwaSeriesCLM 3).contDiff.comp (contDiff_darbouxKPLagrangianLp B hB)
/-- Finite-index triple coordinate wedge sum expansion `\eqref{eq:gen3form}`. -/
theorem darbouxKPLagrangian3Form_eq_sum [Fintype ι] (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) :
    darbouxKPLagrangian3Form B hB x = ∑ p : ι, ∑ q : ι, ∑ r : ι,
      darbouxKPLagrangianComp B p q r x • dXiWedge 3 ![p, q, r] x := by
  rw [darbouxKPLagrangian3Form_def, miwaSeriesCLM_eq_sum_dXiWedge 3 _ x]
  let e3 : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    { toFun := fun t ↦ ![t.1, t.2.1, t.2.2], invFun := fun idx ↦ (idx 0, idx 1, idx 2)
      left_inv := fun _ ↦ rfl, right_inv := fun idx ↦ by ext m; fin_cases m <;> rfl }
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  change darbouxKPLagrangianLp B hB x ![p, q, r] • dXiWedge 3 ![p, q, r] x = _
  rw [darbouxKPLagrangianLp_apply]; rfl
/-- Basis evaluation of `darbouxKPLagrangian3Form B hB x` yields $6\,\mathcal{L}_{pqr}(x)$. -/
theorem darbouxKPLagrangian3Form_basis (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) (p q r : ι) :
    darbouxKPLagrangian3Form B hB x ![miwaBasisVec p, miwaBasisVec q, miwaBasisVec r] =
      6 * darbouxKPLagrangianComp B p q r x := by
  have hvec : (![miwaBasisVec p, miwaBasisVec q, miwaBasisVec r] : Fin 3 → MiwaSpace ι) =
      fun m ↦ miwaBasisVec (![p, q, r] m) := by ext m i; fin_cases m <;> rfl
  rw [darbouxKPLagrangian3Form_def, hvec, miwaSeriesCLM_basis_of_antisymm _
    (fun σ idx ↦ by simp [darbouxKPLagrangianComp_perm])]; norm_num [Nat.factorial]

/-- Darboux-KP 3-form action $\mathsf{S}[\mathbf{B}; \mathcal{V}] = \int_{\mathcal{V}} \mathsf{L}$
(`\eqref{eq:action}`) over a smooth singular 3-chain `c` in `MiwaSpace ι`. -/
noncomputable def darbouxKPAction (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) 3 →₀ ℝ) : ℝ :=
  TauCeti.chainIntegral c (darbouxKPLagrangian3Form B hB)
/-- Unfolding identity for `darbouxKPAction`. -/
theorem darbouxKPAction_def (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) 3 →₀ ℝ) :
    darbouxKPAction B hB c = TauCeti.chainIntegral c (darbouxKPLagrangian3Form B hB) := by rfl
/-- `darbouxKPAction` vanishes on the zero 3-chain. -/
@[simp] theorem darbouxKPAction_zero_chain (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : darbouxKPAction B hB 0 = 0 :=
  TauCeti.chainIntegral_zero (I := 𝓘(ℝ, MiwaSpace ι)) (darbouxKPLagrangian3Form B hB)
/-- Linearity of `darbouxKPAction` under 3-chain addition. -/
@[simp] theorem darbouxKPAction_add_chain (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (c₁ c₂ : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) 3 →₀ ℝ) :
    darbouxKPAction B hB (c₁ + c₂) = darbouxKPAction B hB c₁ + darbouxKPAction B hB c₂ :=
  TauCeti.chainIntegral_add (I := 𝓘(ℝ, MiwaSpace ι)) c₁ c₂ (darbouxKPLagrangian3Form B hB)
/-- Linearity of `darbouxKPAction` under real scalar multiplication of 3-chains. -/
@[simp] theorem darbouxKPAction_smul_chain (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (a : ℝ)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) 3 →₀ ℝ) :
    darbouxKPAction B hB (a • c) = a * darbouxKPAction B hB c :=
  TauCeti.chainIntegral_smul (I := 𝓘(ℝ, MiwaSpace ι)) a c (darbouxKPLagrangian3Form B hB)

/-- Explicit 4-form exterior derivative component $\mathcal{A}_{pqrs}(x)$. -/
noncomputable def darbouxKPExtDerivComp (B : ι → ι → MiwaSpace ι → ℝ) (p q r s : ι)
    (x : MiwaSpace ι) : ℝ :=
  partialXi p (darbouxKPLagrangianComp B q r s) x -
    partialXi q (darbouxKPLagrangianComp B p r s) x +
    partialXi r (darbouxKPLagrangianComp B p q s) x -
    partialXi s (darbouxKPLagrangianComp B p q r) x
/-- Unfolding identity for `darbouxKPExtDerivComp`. -/
theorem darbouxKPExtDerivComp_def (B : ι → ι → MiwaSpace ι → ℝ) (p q r s : ι) (x : MiwaSpace ι) :
    darbouxKPExtDerivComp B p q r s x = partialXi p (darbouxKPLagrangianComp B q r s) x -
      partialXi q (darbouxKPLagrangianComp B p r s) x +
      partialXi r (darbouxKPLagrangianComp B p q s) x -
      partialXi s (darbouxKPLagrangianComp B p q r) x := by rfl
/-- Antisymmetry of $\mathcal{A}_{pqrs}(x)$ under swapping the first two indices. -/
theorem darbouxKPExtDerivComp_swap_12 (B : ι → ι → MiwaSpace ι → ℝ) (p q r s : ι)
    (x : MiwaSpace ι) :
    darbouxKPExtDerivComp B q p r s x = -darbouxKPExtDerivComp B p q r s x := by
  simp only [darbouxKPExtDerivComp, funext (darbouxKPLagrangianComp_swap_12 B p q s),
    funext (darbouxKPLagrangianComp_swap_12 B p q r), partialXi_neg]; ring
/-- Antisymmetry of $\mathcal{A}_{pqrs}(x)$ under swapping the middle two indices. -/
theorem darbouxKPExtDerivComp_swap_23 (B : ι → ι → MiwaSpace ι → ℝ) (p q r s : ι)
    (x : MiwaSpace ι) :
    darbouxKPExtDerivComp B p r q s x = -darbouxKPExtDerivComp B p q r s x := by
  simp only [darbouxKPExtDerivComp, funext (darbouxKPLagrangianComp_swap_12 B q r s),
    funext (darbouxKPLagrangianComp_swap_23 B p q r), partialXi_neg]; ring
/-- Antisymmetry of $\mathcal{A}_{pqrs}(x)$ under swapping the last two indices. -/
theorem darbouxKPExtDerivComp_swap_34 (B : ι → ι → MiwaSpace ι → ℝ) (p q r s : ι)
    (x : MiwaSpace ι) :
    darbouxKPExtDerivComp B p q s r x = -darbouxKPExtDerivComp B p q r s x := by
  simp only [darbouxKPExtDerivComp, funext (darbouxKPLagrangianComp_swap_23 B q r s),
    funext (darbouxKPLagrangianComp_swap_23 B p r s),
    funext (darbouxKPLagrangianComp_swap_23 B p s q), partialXi_neg]; ring
/-- Vanishing of $\mathcal{A}_{pqrs}(x)$ whenever any two indices coincide. -/
theorem darbouxKPExtDerivComp_eq_zero_of_eq (B : ι → ι → MiwaSpace ι → ℝ) {p q r s : ι}
    (h : p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s) (x : MiwaSpace ι) :
    darbouxKPExtDerivComp B p q r s x = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · linarith [darbouxKPExtDerivComp_swap_12 B p p r s x]
  · linarith [darbouxKPExtDerivComp_swap_23 B p p q s x, darbouxKPExtDerivComp_swap_12 B p p q s x]
  · linarith [darbouxKPExtDerivComp_swap_34 B p q p r x, darbouxKPExtDerivComp_swap_23 B p p q r x,
      darbouxKPExtDerivComp_swap_12 B p p q r x]
  · linarith [darbouxKPExtDerivComp_swap_23 B p q q s x]
  · linarith [darbouxKPExtDerivComp_swap_34 B p q q r x, darbouxKPExtDerivComp_swap_23 B p q q r x]
  · linarith [darbouxKPExtDerivComp_swap_34 B p q r r x]

private lemma differentiableAt_partialXi {f : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : ContDiffAt ℝ 2 f x) (b : ι) : DifferentiableAt ℝ (partialXi b f) x := by
  rw [show partialXi b f = (ContinuousLinearMap.apply ℝ ℝ (miwaBasisVec b)) ∘ fderiv ℝ f
    from funext (partialXi_def b f)]
  exact ((ContinuousLinearMap.apply ℝ ℝ (miwaBasisVec b)).differentiableAt).comp x
    ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
private lemma partialXi_half_comm_pair {f g : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (a b : ι) :
    partialXi a (fun y ↦ (1 / 2 : ℝ) * (g y * partialXi b f y - f y * partialXi b g y)) x =
      (1 / 2 : ℝ) * (partialXi a g x * partialXi b f x + g x * partialXi a (partialXi b f) x -
        partialXi a f x * partialXi b g x - f x * partialXi a (partialXi b g) x) := by
  have hdf := hf.differentiableAt (by norm_num); have hdg := hg.differentiableAt (by norm_num)
  have hdpf := differentiableAt_partialXi hf b; have hdpg := differentiableAt_partialXi hg b
  rw [partialXi_smul ((hdg.fun_mul hdpf).fun_sub (hdf.fun_mul hdpg)),
    partialXi_sub (hdg.fun_mul hdpf) (hdf.fun_mul hdpg),
    partialXi_mul hdg hdpf, partialXi_mul hdf hdpg]; ring
private lemma partialXi_triple_mul {f g h : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x)
    (a : ι) : partialXi a (fun y ↦ f y * g y * h y) x =
      (partialXi a f x * g x + f x * partialXi a g x) * h x + f x * g x * partialXi a h x := by
  rw [partialXi_mul (hf.fun_mul hg) hh, partialXi_mul hf hg]
private lemma partialXi_darbouxKPLagrangianComp {B : ι → ι → MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hB : ∀ i j, ContDiffAt ℝ 2 (B i j) x) (a b c d : ι) :
    partialXi a (darbouxKPLagrangianComp B b c d) x =
      (1 / 2 : ℝ) * (partialXi a (B d c) x * partialXi b (B c d) x + B d c x *
        partialXi a (partialXi b (B c d)) x - partialXi a (B c d) x * partialXi b (B d c) x -
        B c d x * partialXi a (partialXi b (B d c)) x) +
      (1 / 2 : ℝ) * (partialXi a (B c b) x * partialXi d (B b c) x + B c b x *
        partialXi a (partialXi d (B b c)) x - partialXi a (B b c) x * partialXi d (B c b) x -
        B b c x * partialXi a (partialXi d (B c b)) x) +
      (1 / 2 : ℝ) * (partialXi a (B b d) x * partialXi c (B d b) x + B b d x *
        partialXi a (partialXi c (B d b)) x - partialXi a (B d b) x * partialXi c (B b d) x -
        B d b x * partialXi a (partialXi c (B b d)) x) +
      ((partialXi a (B d b) x * B b c x + B d b x * partialXi a (B b c) x) * B c d x +
        B d b x * B b c x * partialXi a (B c d) x) -
      ((partialXi a (B d c) x * B c b x + B d c x * partialXi a (B c b) x) * B b d x +
        B d c x * B c b x * partialXi a (B b d) x) := by
  have hd (u v) : DifferentiableAt ℝ (B u v) x := (hB u v).differentiableAt (by norm_num)
  have hdp (u v w) := differentiableAt_partialXi (hB v w) u
  let f1 (y) := (1 / 2 : ℝ) * (B d c y * partialXi b (B c d) y - B c d y * partialXi b (B d c) y)
  let f2 (y) := (1 / 2 : ℝ) * (B c b y * partialXi d (B b c) y - B b c y * partialXi d (B c b) y)
  let f3 (y) := (1 / 2 : ℝ) * (B b d y * partialXi c (B d b) y - B d b y * partialXi c (B b d) y)
  let f4 (y) := B d b y * B b c y * B c d y; let f5 (y) := B d c y * B c b y * B b d y
  have hd1 : DifferentiableAt ℝ f1 x :=
    (((hd d c).fun_mul (hdp b c d)).fun_sub ((hd c d).fun_mul (hdp b d c))).const_mul _
  have hd2 : DifferentiableAt ℝ f2 x :=
    (((hd c b).fun_mul (hdp d b c)).fun_sub ((hd b c).fun_mul (hdp d c b))).const_mul _
  have hd3 : DifferentiableAt ℝ f3 x :=
    (((hd b d).fun_mul (hdp c d b)).fun_sub ((hd d b).fun_mul (hdp c b d))).const_mul _
  have hd4 : DifferentiableAt ℝ f4 x := ((hd d b).fun_mul (hd b c)).fun_mul (hd c d)
  have hd5 : DifferentiableAt ℝ f5 x := ((hd d c).fun_mul (hd c b)).fun_mul (hd b d)
  change partialXi a (fun y ↦ (((f1 y + f2 y) + f3 y) + f4 y) - f5 y) x = _
  rw [partialXi_sub (((hd1.fun_add hd2).fun_add hd3).fun_add hd4) hd5,
    partialXi_add ((hd1.fun_add hd2).fun_add hd3) hd4,
    partialXi_add (hd1.fun_add hd2) hd3, partialXi_add hd1 hd2,
    partialXi_half_comm_pair (hB c d) (hB d c) a b, partialXi_half_comm_pair (hB b c) (hB c b) a d,
    partialXi_half_comm_pair (hB d b) (hB b d) a c,
    partialXi_triple_mul (hd d b) (hd b c) (hd c d) a,
    partialXi_triple_mul (hd d c) (hd c b) (hd b d) a]

private lemma sum_perm_fin4_sign (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * g (σ 0) (σ 1) (σ 2) (σ 3) =
      g 0 1 2 3 - g 0 1 3 2 - g 0 2 1 3 + g 0 2 3 1 + g 0 3 1 2 - g 0 3 2 1 -
      g 1 0 2 3 + g 1 0 3 2 + g 1 2 0 3 - g 1 2 3 0 - g 1 3 0 2 + g 1 3 2 0 +
      g 2 0 1 3 - g 2 0 3 1 - g 2 1 0 3 + g 2 1 3 0 + g 2 3 0 1 - g 2 3 1 0 -
      g 3 0 1 2 + g 3 0 2 1 + g 3 1 0 2 - g 3 1 2 0 - g 3 2 0 1 + g 3 2 1 0 := by
  have h4 (f : Equiv.Perm (Fin 4) → ℝ) : ∑ σ : Equiv.Perm (Fin 4), f σ =
      ∑ a : Fin 4, ∑ b : Fin 3, ∑ c : Fin 2, f (Equiv.Perm.decomposeFin'Symm a
        (Equiv.Perm.decomposeFin'Symm b (Equiv.Perm.decomposeFin'Symm c 1))) := by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [Equiv.Perm.decomposeFin'_symm]
  have heval (a : Fin 4) (b : Fin 3) (c : Fin 2) :
      let σ := Equiv.Perm.decomposeFin'Symm a
        (Equiv.Perm.decomposeFin'Symm b (Equiv.Perm.decomposeFin'Symm c 1))
      (Equiv.Perm.sign σ : ℝ) * g (σ 0) (σ 1) (σ 2) (σ 3) =
        (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val * (-1 : ℝ) ^ c.val *
          g a (a.succAbove b) (a.succAbove (b.succAbove c))
            (a.succAbove (b.succAbove (c.succAbove 0))) := by
    intro σ
    have h1 : σ 1 = a.succAbove b := (Equiv.Perm.decomposeFin'Symm_succ a _ 0).trans
      (congr_arg a.succAbove (Equiv.Perm.decomposeFin'Symm_zero b _))
    have h2 : σ 2 = a.succAbove (b.succAbove c) := (Equiv.Perm.decomposeFin'Symm_succ a _ 1).trans
      (congr_arg a.succAbove ((Equiv.Perm.decomposeFin'Symm_succ b _ 0).trans
        (congr_arg b.succAbove (Equiv.Perm.decomposeFin'Symm_zero c 1))))
    have h3 : σ 3 = a.succAbove (b.succAbove (c.succAbove 0)) :=
      (Equiv.Perm.decomposeFin'Symm_succ a _ 2).trans (congr_arg a.succAbove
        ((Equiv.Perm.decomposeFin'Symm_succ b _ 1).trans
          (congr_arg b.succAbove (Equiv.Perm.decomposeFin'Symm_succ c 1 0))))
    rw [Equiv.Perm.decomposeFin'Symm_zero a _, h1, h2, h3, Equiv.Perm.sign_decomposeFin'Symm,
      Equiv.Perm.sign_decomposeFin'Symm, Equiv.Perm.sign_decomposeFin'Symm, map_one]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
  rw [h4]; simp_rw [heval]; simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.ext_iff]; ring

/-- Off-shell double-zero factorization of $\mathcal{A}_{pqrs}(x)$ in terms of $F_{abc}(x)$. -/
theorem darbouxKPExtDerivComp_eq_doubleZero {B : ι → ι → MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hB : ∀ i j, ContDiffAt ℝ 2 (B i j) x) (p q r s : ι) :
    darbouxKPExtDerivComp B p q r s x = (1 / 2 : ℝ) * ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℝ) *
        darbouxResidual B (![p, q, r, s] (σ 0)) (![p, q, r, s] (σ 3)) (![p, q, r, s] (σ 2)) x *
        darbouxResidual B (![p, q, r, s] (σ 1)) (![p, q, r, s] (σ 2)) (![p, q, r, s] (σ 3)) x := by
  simp only [darbouxKPExtDerivComp, partialXi_darbouxKPLagrangianComp hB]
  have hc (a b u v) := partialXi_comm (hB u v) a b
  rw [hc p q r s, hc p q s r, hc p r s q, hc p r q s, hc p s q r, hc p s r q,
    hc q r s p, hc q r p s, hc q s p r, hc q s r p, hc r s p q, hc r s q p]
  simp_rw [mul_assoc ((Equiv.Perm.sign _ : ℝ))]
  rw [sum_perm_fin4_sign (fun i₀ i₁ i₂ i₃ ↦
    darbouxResidual B (![p, q, r, s] i₀) (![p, q, r, s] i₃) (![p, q, r, s] i₂) x *
      darbouxResidual B (![p, q, r, s] i₁) (![p, q, r, s] i₂) (![p, q, r, s] i₃) x)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    show (![p, q, r, s] : Fin 4 → ι) 2 = r from rfl,
    show (![p, q, r, s] : Fin 4 → ι) 3 = s from rfl, darbouxResidual]; ring

/-- Vanishing of $\mathcal{A}_{pqrs}(x) = 0$ on any Darboux-KP solution `B`. -/
theorem darbouxKPExtDerivComp_eq_zero_of_isDarbouxKPSolution {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsDarbouxKPSolution B) (p q r s : ι) (x : MiwaSpace ι) :
    darbouxKPExtDerivComp B p q r s x = 0 := by
  by_cases h : p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s
  · exact darbouxKPExtDerivComp_eq_zero_of_eq B h x
  · push Not at h; rcases h with ⟨hpq, hpr, hps, hqr, hqs, hrs⟩
    rw [darbouxKPExtDerivComp_eq_doubleZero
      (fun i j ↦ ((hB.contDiff i j).of_le (by simp)).contDiffAt)]
    have hinj : Function.Injective ![p, q, r, s] := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
    have hzero (σ : Equiv.Perm (Fin 4)) : darbouxResidual B (![p, q, r, s] (σ 0))
        (![p, q, r, s] (σ 3)) (![p, q, r, s] (σ 2)) x = 0 :=
      hB.darbouxResidual_eq_zero x (fun h32 ↦ absurd (σ.injective (hinj h32)) (by decide))
        (fun h20 ↦ absurd (σ.injective (hinj h20)) (by decide))
        (fun h30 ↦ absurd (σ.injective (hinj h30)) (by decide))
    simp [hzero]

private lemma partialXi_lagr_row6 (B : ι → ι → MiwaSpace ι → ℝ) (i u v w : ι) (x : MiwaSpace ι) :
    partialXi i (darbouxKPLagrangianComp B u v w) x -
      partialXi i (darbouxKPLagrangianComp B u w v) x -
      partialXi i (darbouxKPLagrangianComp B v u w) x +
      partialXi i (darbouxKPLagrangianComp B v w u) x +
      partialXi i (darbouxKPLagrangianComp B w u v) x -
      partialXi i (darbouxKPLagrangianComp B w v u) x =
      6 * partialXi i (darbouxKPLagrangianComp B u v w) x := by
  have h12 (a b c) : partialXi i (darbouxKPLagrangianComp B b a c) x =
      -partialXi i (darbouxKPLagrangianComp B a b c) x := by
    rw [funext (darbouxKPLagrangianComp_swap_12 B a b c), partialXi_neg]
  have h23 (a b c) : partialXi i (darbouxKPLagrangianComp B a c b) x =
      -partialXi i (darbouxKPLagrangianComp B a b c) x := by
    rw [funext (darbouxKPLagrangianComp_swap_23 B a b c), partialXi_neg]
  linarith [h23 u v w, h12 u v w, h23 v u w, h12 u w v, h23 w u v]

/-- Unconditional exterior derivative closure $\mathrm{d}\mathsf{L} = 0$ on any uniformly smooth
Darboux-KP solution `B`. -/
theorem extDeriv_darbouxKPLagrangian3Form_eq_zero {B : ι → ι → MiwaSpace ι → ℝ}
    (hSol : IsDarbouxKPSolution B) (hB : IsUniformlySmoothField B) :
    extDeriv (darbouxKPLagrangian3Form B hB) = 0 := by
  ext x : 1
  have hT : DifferentiableAt ℝ (darbouxKPLagrangianLp B hB) x :=
    ((contDiff_darbouxKPLagrangianLp B hB).differentiable (by simp)).differentiableAt
  change extDeriv (fun y ↦ miwaSeriesCLM 3 (darbouxKPLagrangianLp B hB y)) x = 0
  rw [extDeriv_miwaSeriesCLM hT]
  refine miwaSeriesCLM_eq_zero_of_antisymm_eq_zero _ fun idx ↦ ?_
  have hu (τ : Equiv.Perm (Fin 4)) :
      (boundedFamilyPrecompCLM (fun idx' : Fin 4 → ι ↦ (idx' 0, fun m : Fin 3 ↦ idx' m.succ))
        (miwaPartialLiftCLM (fderiv ℝ (darbouxKPLagrangianLp B hB) x))) (idx ∘ τ) =
      partialXi (idx (τ 0)) (darbouxKPLagrangianComp B (idx (τ 1)) (idx (τ 2)) (idx (τ 3))) x := by
    rw [boundedFamilyPrecompCLM_apply, miwaPartialLiftCLM_fderiv_apply hT]
    simp only [Function.comp_apply, darbouxKPLagrangianLp_apply]; rfl
  simp_rw [hu]
  rw [sum_perm_fin4_sign fun a b c d ↦
    partialXi (idx a) (darbouxKPLagrangianComp B (idx b) (idx c) (idx d)) x]
  have hA := darbouxKPExtDerivComp_eq_zero_of_isDarbouxKPSolution hSol
    (idx 0) (idx 1) (idx 2) (idx 3) x
  unfold darbouxKPExtDerivComp at hA
  linarith [partialXi_lagr_row6 B (idx 0) (idx 1) (idx 2) (idx 3) x,
    partialXi_lagr_row6 B (idx 1) (idx 0) (idx 2) (idx 3) x,
    partialXi_lagr_row6 B (idx 2) (idx 0) (idx 1) (idx 3) x,
    partialXi_lagr_row6 B (idx 3) (idx 0) (idx 1) (idx 2) x, hA]
end DarbouxSystem

section KPTauRealization
variable {ι : Type*}

/-- Discrete $\mathfrak{gl}(\infty)$ vertex-operator prefactor (Section 1, line 272). -/
noncomputable def kpDiscreteVertexPrefactor [DecidableEq ι] (p : ι → ℝ) (n : ι →₀ ℤ)
    (i j : ι) : ℝ :=
  (n.prod fun l m ↦ if l = j then 1 else (p l - p j) ^ m) /
    (n.prod fun l m ↦ if l = i then 1 else (p l - p i) ^ m)
/-- Unfolding identity for `kpDiscreteVertexPrefactor`. -/
theorem kpDiscreteVertexPrefactor_def [DecidableEq ι] (p : ι → ℝ) (n : ι →₀ ℤ) (i j : ι) :
    kpDiscreteVertexPrefactor p n i j =
      (n.prod fun l m ↦ if l = j then 1 else (p l - p j) ^ m) /
        (n.prod fun l m ↦ if l = i then 1 else (p l - p i) ^ m) := by rfl
/-- Elementary forward lattice shift $n \mapsto n + e_i$ in `n_i`. -/
noncomputable def kpDiscreteLatticeShift (i : ι) (n : ι →₀ ℤ) : ι →₀ ℤ := n + Finsupp.single i 1
/-- Unfolding identity for `kpDiscreteLatticeShift`. -/
theorem kpDiscreteLatticeShift_def (i : ι) (n : ι →₀ ℤ) :
    kpDiscreteLatticeShift i n = n + Finsupp.single i 1 := by rfl
/-- Elementary inverse lattice shift $n \mapsto n - e_i$ in `n_i`. -/
noncomputable def kpDiscreteLatticeShiftInv (i : ι) (n : ι →₀ ℤ) : ι →₀ ℤ := n - Finsupp.single i 1
/-- Unfolding identity for `kpDiscreteLatticeShiftInv`. -/
theorem kpDiscreteLatticeShiftInv_def (i : ι) (n : ι →₀ ℤ) :
    kpDiscreteLatticeShiftInv i n = n - Finsupp.single i 1 := by rfl
/-- Right-inverse identity for `kpDiscreteLatticeShift` and `kpDiscreteLatticeShiftInv`. -/
@[simp] theorem kpDiscreteLatticeShift_inv (i : ι) (n : ι →₀ ℤ) :
    kpDiscreteLatticeShift i (kpDiscreteLatticeShiftInv i n) = n :=
  sub_add_cancel n (Finsupp.single i 1)
/-- Left-inverse identity for `kpDiscreteLatticeShiftInv` and `kpDiscreteLatticeShift`. -/
@[simp] theorem kpDiscreteLatticeShiftInv_shift (i : ι) (n : ι →₀ ℤ) :
    kpDiscreteLatticeShiftInv i (kpDiscreteLatticeShift i n) = n :=
  add_sub_cancel_right n (Finsupp.single i 1)
/-- Discrete $\mathfrak{gl}(\infty)$ vertex operator $X_{p_i p_j} \tau(n)$ (Section 1, l. 272). -/
noncomputable def kpDiscreteVertexOp [DecidableEq ι] (p : ι → ℝ) (i j : ι)
    (τ : (ι →₀ ℤ) → ℝ) (n : ι →₀ ℤ) : ℝ :=
  kpDiscreteVertexPrefactor p n i j * τ (kpDiscreteLatticeShift j (kpDiscreteLatticeShiftInv i n))
/-- Unfolding identity for `kpDiscreteVertexOp`. -/
theorem kpDiscreteVertexOp_def [DecidableEq ι] (p : ι → ℝ) (i j : ι)
    (τ : (ι →₀ ℤ) → ℝ) (n : ι →₀ ℤ) : kpDiscreteVertexOp p i j τ n =
      kpDiscreteVertexPrefactor p n i j *
        τ (kpDiscreteLatticeShift j (kpDiscreteLatticeShiftInv i n)) := by rfl

/-- Finite-mode Miwa shift $T_p$ on KP hierarchy time variables $(t_0, \dots, t_{N-1})$. -/
noncomputable def miwaShift (N : ℕ) (p : ℝ) (t : Fin N → ℝ) : Fin N → ℝ :=
  fun l ↦ t l - 1 / (((l : ℝ) + 1) * p ^ ((l : ℕ) + 1))
/-- Inverse finite-mode Miwa shift $T_p^{-1}$ on KP hierarchy time variables. -/
noncomputable def miwaShiftInv (N : ℕ) (p : ℝ) (t : Fin N → ℝ) : Fin N → ℝ :=
  fun l ↦ t l + 1 / (((l : ℝ) + 1) * p ^ ((l : ℕ) + 1))
/-- Right-inverse identity $T_p(T_p^{-1}(t)) = t$. -/
@[simp] theorem miwaShift_miwaShiftInv {N : ℕ} {p : ℝ} (t : Fin N → ℝ) :
    miwaShift N p (miwaShiftInv N p t) = t := by ext l; simp [miwaShift, miwaShiftInv]
/-- Left-inverse identity $T_p^{-1}(T_p(t)) = t$. -/
@[simp] theorem miwaShiftInv_miwaShift {N : ℕ} {p : ℝ} (t : Fin N → ℝ) :
    miwaShiftInv N p (miwaShift N p t) = t := by ext l; simp [miwaShift, miwaShiftInv]
/-- Lattice shift operator $(T_p \tau)(t) = \tau(T_p(t))$ on KP $\tau$-functions. -/
noncomputable def miwaShiftOp (N : ℕ) (p : ℝ) (τ : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) : ℝ :=
  τ (miwaShift N p t)
/-- Inverse lattice shift operator $(T_p^{-1} \tau)(t) = \tau(T_p^{-1}(t))$. -/
noncomputable def miwaShiftInvOp (N : ℕ) (p : ℝ) (τ : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) : ℝ :=
  τ (miwaShiftInv N p t)
/-- Vertex operator shift action $(T_{p_j} T_{p_i}^{-1} \tau)(t)$. -/
noncomputable def kpVertexAction (N : ℕ) (p_i p_j : ℝ) (τ : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) : ℝ :=
  miwaShiftOp N p_j (miwaShiftInvOp N p_i τ) t
/-- KP $\tau$-function field realization $B_{ij}(x) = \frac{X_{p_i p_j}\tau}{(p_i - p_j)\tau}$ in
finite mode truncation `N` (Section 1, lines 269, 277–280). -/
noncomputable def kpTauField [DecidableEq ι] (N : ℕ) (p : ι → ℝ)
    (τ : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) (i j : ι) (x : MiwaSpace ι) : ℝ :=
  Real.exp ((x.sum fun l ξ ↦ if l = i then 0 else ξ / (p i - p l)) +
      x.sum fun l ξ ↦ if l = j then 0 else ξ / (p l - p j)) *
    kpVertexAction N (p i) (p j) τ t / ((p i - p j) * τ t)
/-- Unfolding identity for `kpTauField`. -/
theorem kpTauField_def [DecidableEq ι] (N : ℕ) (p : ι → ℝ)
    (τ : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) (i j : ι) (x : MiwaSpace ι) : kpTauField N p τ t i j x =
      Real.exp ((x.sum fun l ξ ↦ if l = i then 0 else ξ / (p i - p l)) +
          x.sum fun l ξ ↦ if l = j then 0 else ξ / (p l - p j)) *
        kpVertexAction N (p i) (p j) τ t / ((p i - p j) * τ t) := by rfl

private noncomputable def miwaTimeCoordCLM (N : ℕ) (p : ι → ℝ)
    (hBdd : ∃ C, ∀ m (l : Fin N), |p m ^ (-((l : ℤ) + 2))| ≤ C) (l : Fin N) :
    MiwaSpace ι →L[ℝ] ℝ :=
  (Finsupp.lsum ℝ fun m : ι ↦ LinearMap.mulRight ℝ (p m ^ (-((l : ℤ) + 2)))).mkContinuous
    (max hBdd.choose 0) fun x ↦ by
      rw [Real.norm_eq_abs, Finsupp.lsum_apply]; simp only [Finsupp.sum, LinearMap.mulRight_apply]
      calc |∑ m ∈ x.support, x m * p m ^ (-((l : ℤ) + 2))|
          ≤ ∑ m ∈ x.support, |x m * p m ^ (-((l : ℤ) + 2))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ x.support, max hBdd.choose 0 * ‖x m‖ := Finset.sum_le_sum fun m _ ↦ by
            rw [abs_mul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((hBdd.choose_spec m l).trans (le_max_left _ _)) (abs_nonneg _)
        _ = max hBdd.choose 0 * ‖x‖ := by
            rw [norm_eq_miwaNorm, miwaNorm_def, Finsupp.sum, Finset.mul_sum]
/-- Affine Miwa time map $t_l(\boldsymbol{\xi}) = t_{0,l} + \sum_{m \in \iota} \xi_m p_m^{-(l+2)}$
(Section 1, line 284). -/
noncomputable def miwaTimeMap (N : ℕ) (p : ι → ℝ)
    (hBdd : ∃ C, ∀ m (l : Fin N), |p m ^ (-((l : ℤ) + 2))| ≤ C)
    (t₀ : Fin N → ℝ) (x : MiwaSpace ι) : Fin N → ℝ := fun l ↦ t₀ l + miwaTimeCoordCLM N p hBdd l x
/-- Coordinate evaluation of `miwaTimeMap`. -/
@[simp] theorem miwaTimeMap_apply (N : ℕ) (p : ι → ℝ)
    (hBdd : ∃ C, ∀ m (l : Fin N), |p m ^ (-((l : ℤ) + 2))| ≤ C)
    (t₀ : Fin N → ℝ) (x : MiwaSpace ι) (l : Fin N) :
    miwaTimeMap N p hBdd t₀ x l = t₀ l + x.sum fun m ξ ↦ ξ * p m ^ (-((l : ℤ) + 2)) := by rfl
/-- Chain-rule Miwa derivative identity (Section 1, line 284). -/
theorem partialXi_comp_miwaTimeMap {N : ℕ} {p : ι → ℝ}
    (hBdd : ∃ C, ∀ m (l : Fin N), |p m ^ (-((l : ℤ) + 2))| ≤ C) (t₀ : Fin N → ℝ)
    {τ : (Fin N → ℝ) → ℝ} {x : MiwaSpace ι} (i : ι)
    (hτ : DifferentiableAt ℝ τ (miwaTimeMap N p hBdd t₀ x)) :
    partialXi i (τ ∘ miwaTimeMap N p hBdd t₀) x = ∑ l : Fin N, p i ^ (-((l : ℤ) + 2)) *
      fderiv ℝ τ (miwaTimeMap N p hBdd t₀ x) (Pi.single l 1) := by
  have hM : HasFDerivAt (miwaTimeMap N p hBdd t₀)
      (ContinuousLinearMap.pi fun l ↦ miwaTimeCoordCLM N p hBdd l) x :=
    hasFDerivAt_pi.mpr fun l ↦ (miwaTimeCoordCLM N p hBdd l).hasFDerivAt.const_add (t₀ l)
  rw [partialXi_def, (hτ.hasFDerivAt.comp x hM).fderiv, ContinuousLinearMap.comp_apply]
  have hvec : (ContinuousLinearMap.pi fun l ↦ miwaTimeCoordCLM N p hBdd l) (miwaBasisVec i) =
      ∑ l : Fin N, p i ^ (-((l : ℤ) + 2)) • Pi.single l (1 : ℝ) := by
    ext l; simp [miwaTimeCoordCLM, miwaBasisVec_def, Finset.sum_apply, Pi.single_apply]
  rw [hvec, _root_.map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]

private lemma hasDerivAt_miwaShift_coord (N : ℕ) (l : Fin N) (s : Fin N → ℝ) {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun q ↦ miwaShift N q s l) (p ^ (-((l : ℤ) + 2))) p := by
  let m : ℕ := (l : ℕ) + 1; have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hmul : HasDerivAt (fun q : ℝ ↦ (m : ℝ) * q ^ m) ((m : ℝ) * ((m : ℝ) * p ^ (m - 1))) p :=
    (by simpa using hasDerivAt_pow m p : HasDerivAt (fun q : ℝ ↦ q ^ m) _ p).const_mul (m : ℝ)
  have hsub := (hasDerivAt_const p (s l)).sub (hmul.inv (mul_ne_zero hm_ne (pow_ne_zero m hp)))
  have hd : p ^ (-((l : ℤ) + 2)) =
      0 - -((m : ℝ) * ((m : ℝ) * p ^ (m - 1))) / ((m : ℝ) * p ^ m) ^ 2 := by
    rw [show m - 1 = (l : ℕ) from Nat.add_sub_cancel _ 1,
      show -((l : ℤ) + 2) = -(((l : ℕ) + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      show p ^ ((l : ℕ) + 2) = p ^ (l : ℕ) * p ^ 2 by ring,
      show p ^ m = p ^ (l : ℕ) * p by simp [m, pow_succ]]; field_simp [hp, hm_ne]; ring
  rw [show (fun q ↦ miwaShift N q s l) = fun q ↦ s l - ((m : ℝ) * q ^ m)⁻¹ by
    ext q; simp [miwaShift, m, one_div], hd]; exact hsub
/-- Differential identity $\left(T_p^{-1} \frac{\mathrm{d}}{\mathrm{d}p} T_p\right)\tau(t) =
\sum_{l=0}^{N-1} p^{-(l+2)} \partial_{t_l}\tau(t)$ (Section 1, lines 284–288). -/
theorem hasDerivAt_miwaShiftOp_miwaShiftInv {N : ℕ} {τ : (Fin N → ℝ) → ℝ} {p : ℝ} (hp : p ≠ 0)
    (t : Fin N → ℝ) (hτ : DifferentiableAt ℝ τ t) :
    HasDerivAt (fun q ↦ miwaShiftOp N q τ (miwaShiftInv N p t))
      (∑ l : Fin N, p ^ (-((l : ℤ) + 2)) * fderiv ℝ τ t (Pi.single l 1)) p := by
  have hpi := hasDerivAt_pi.mpr fun l ↦ hasDerivAt_miwaShift_coord N l (miwaShiftInv N p t) hp
  have hτ' : DifferentiableAt ℝ τ (miwaShift N p (miwaShiftInv N p t)) := by
    simpa only [miwaShift_miwaShiftInv] using hτ
  have hcomp := hτ'.hasFDerivAt.comp_hasDerivAt p hpi; rw [miwaShift_miwaShiftInv] at hcomp
  have hvec : (fun l : Fin N ↦ p ^ (-((l : ℤ) + 2))) =
      ∑ l : Fin N, p ^ (-((l : ℤ) + 2)) • Pi.single l (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  have hd : (∑ l : Fin N, p ^ (-((l : ℤ) + 2)) * fderiv ℝ τ t (Pi.single l 1)) =
      fderiv ℝ τ t (fun l : Fin N ↦ p ^ (-((l : ℤ) + 2))) := by
    rw [hvec, _root_.map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hd]; exact hcomp
/-- Derivative form of `hasDerivAt_miwaShiftOp_miwaShiftInv`. -/
theorem deriv_miwaShiftOp_miwaShiftInv {N : ℕ} {τ : (Fin N → ℝ) → ℝ} {p : ℝ} (hp : p ≠ 0)
    (t : Fin N → ℝ) (hτ : DifferentiableAt ℝ τ t) :
    deriv (fun q ↦ miwaShiftOp N q τ (miwaShiftInv N p t)) p =
      ∑ l : Fin N, p ^ (-((l : ℤ) + 2)) * fderiv ℝ τ t (Pi.single l 1) :=
  (hasDerivAt_miwaShiftOp_miwaShiftInv hp t hτ).deriv
/-- Compatibility identity $\frac{\partial \tau}{\partial \xi_{p_i}} =
\left(T_{p_i}^{-1} \frac{\mathrm{d}}{\mathrm{d}p} T_p\big|_{p = p_i}\right)\tau$ (l. 288). -/
theorem partialXi_comp_miwaTimeMap_eq_miwaShift {N : ℕ} {p : ι → ℝ}
    (hBdd : ∃ C, ∀ m (l : Fin N), |p m ^ (-((l : ℤ) + 2))| ≤ C) (t₀ : Fin N → ℝ)
    {τ : (Fin N → ℝ) → ℝ} {x : MiwaSpace ι} {i : ι} (hp : p i ≠ 0)
    (hτ : DifferentiableAt ℝ τ (miwaTimeMap N p hBdd t₀ x)) :
    partialXi i (τ ∘ miwaTimeMap N p hBdd t₀) x =
      deriv (fun q ↦ miwaShiftOp N q τ (miwaShiftInv N (p i) (miwaTimeMap N p hBdd t₀ x)))
        (p i) :=
  (partialXi_comp_miwaTimeMap hBdd t₀ i hτ).trans
    (deriv_miwaShiftOp_miwaShiftInv hp (miwaTimeMap N p hBdd t₀ x) hτ).symm
end KPTauRealization

section ExpDarbouxWitness

/-- Spectral weight $\frac{1 - \delta_{mi}}{i - m} + \frac{1 - \delta_{mj}}{m - j}$ on `ℤ`. -/
noncomputable def expDarbouxWeight (i j m : ℤ) : ℝ :=
  (if m = i then 0 else ((i : ℝ) - (m : ℝ))⁻¹) + (if m = j then 0 else ((m : ℝ) - (j : ℝ))⁻¹)
/-- Unfolding identity for `expDarbouxWeight`. -/
theorem expDarbouxWeight_def (i j m : ℤ) : expDarbouxWeight i j m =
    (if m = i then 0 else ((i : ℝ) - (m : ℝ))⁻¹) +
      (if m = j then 0 else ((m : ℝ) - (j : ℝ))⁻¹) := by rfl

private lemma abs_int_sub_inv_le_one {a b : ℤ} (hab : a ≠ b) : |((a : ℝ) - (b : ℝ))⁻¹| ≤ 1 := by
  rw [abs_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hab))
private lemma abs_expDarbouxWeight_le (i j m : ℤ) : |expDarbouxWeight i j m| ≤ 2 := by
  have h1 : |if m = i then (0 : ℝ) else ((i : ℝ) - (m : ℝ))⁻¹| ≤ 1 := by
    split_ifs with h; · simp
    · exact abs_int_sub_inv_le_one (Ne.symm h)
  have h2 : |if m = j then (0 : ℝ) else ((m : ℝ) - (j : ℝ))⁻¹| ≤ 1 := by
    split_ifs with h; · simp
    · exact abs_int_sub_inv_le_one h
  exact (abs_add_le _ _).trans (by linarith)
private lemma abs_sum_expDarbouxWeight_le (i j : ℤ) (x : MiwaSpace ℤ) :
    |x.sum fun m ξ ↦ ξ * expDarbouxWeight i j m| ≤ 2 * ‖x‖ := by
  simp only [Finsupp.sum]
  calc |∑ m ∈ x.support, x m * expDarbouxWeight i j m|
      ≤ ∑ m ∈ x.support, |x m * expDarbouxWeight i j m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ x.support, 2 * ‖x m‖ := Finset.sum_le_sum fun m _ ↦ by
        rw [abs_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_expDarbouxWeight_le i j m) (abs_nonneg _)
    _ = 2 * ‖x‖ := by rw [norm_eq_miwaNorm, miwaNorm_def, Finsupp.sum, Finset.mul_sum]

/-- Continuous linear exponent functional for `expDarbouxField i j` on `MiwaSpace ℤ`. -/
noncomputable def expDarbouxLinear (i j : ℤ) : MiwaSpace ℤ →L[ℝ] ℝ :=
  (Finsupp.lsum ℝ fun m : ℤ ↦ LinearMap.mulRight ℝ (expDarbouxWeight i j m)).mkContinuous 2
    fun x ↦ by rw [Real.norm_eq_abs, Finsupp.lsum_apply]; exact abs_sum_expDarbouxWeight_le i j x
/-- Evaluation formula for `expDarbouxLinear`. -/
theorem expDarbouxLinear_apply (i j : ℤ) (x : MiwaSpace ℤ) :
    expDarbouxLinear i j x = x.sum fun m ξ ↦ ξ * expDarbouxWeight i j m := by rfl
private lemma abs_expDarbouxLinear_le (i j : ℤ) (x : MiwaSpace ℤ) :
    |expDarbouxLinear i j x| ≤ 2 * ‖x‖ :=
  abs_sum_expDarbouxWeight_le i j x
private lemma expDarbouxLinear_cocycle (i j k : ℤ) (x : MiwaSpace ℤ) :
    expDarbouxLinear i k x + expDarbouxLinear k j x = expDarbouxLinear i j x := by
  simp only [expDarbouxLinear_apply, ← Finsupp.sum_add]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hw : expDarbouxWeight i k m + expDarbouxWeight k j m = expDarbouxWeight i j m := by
    have hmid : (if m = k then (0 : ℝ) else ((m : ℝ) - (k : ℝ))⁻¹) +
        (if m = k then (0 : ℝ) else ((k : ℝ) - (m : ℝ))⁻¹) = 0 := by
      split_ifs; · simp
      · rw [show (k : ℝ) - (m : ℝ) = -((m : ℝ) - (k : ℝ)) by ring, inv_neg]; ring
    simp only [expDarbouxWeight]; linarith
  dsimp only; rw [← mul_add, hw]

/-- Explicit non-constant smooth Darboux-KP field on `MiwaSpace ℤ` from the vacuum $\tau \equiv 1$
with integer spectral parameters $p_i = i$. -/
noncomputable def expDarbouxField (i j : ℤ) (x : MiwaSpace ℤ) : ℝ :=
  if i = j then Real.exp (x i) else ((i : ℝ) - (j : ℝ))⁻¹ * Real.exp (expDarbouxLinear i j x)
/-- Unfolding identity for `expDarbouxField`. -/
theorem expDarbouxField_def (i j : ℤ) (x : MiwaSpace ℤ) : expDarbouxField i j x =
    if i = j then Real.exp (x i)
    else ((i : ℝ) - (j : ℝ))⁻¹ * Real.exp (expDarbouxLinear i j x) := by rfl
/-- Smoothness of every component of `expDarbouxField`. -/
theorem contDiff_expDarbouxField (i j : ℤ) : ContDiff ℝ ∞ (expDarbouxField i j) := by
  unfold expDarbouxField; split_ifs
  · rw [show (fun x : MiwaSpace ℤ ↦ Real.exp (x i)) = Real.exp ∘ miwaCoordCLM i from
      funext fun _ ↦ by simp]; exact Real.contDiff_exp.comp (miwaCoordCLM i).contDiff
  · exact contDiff_const.mul (Real.contDiff_exp.comp (expDarbouxLinear i j).contDiff)
/-- Partial derivative of `expDarbouxField i j` for `i ≠ j` along `k`. -/
theorem partialXi_expDarbouxField_of_ne {i j : ℤ} (hij : i ≠ j) (k : ℤ) (x : MiwaSpace ℤ) :
    partialXi k (expDarbouxField i j) x = expDarbouxWeight i j k * expDarbouxField i j x := by
  have hfn : expDarbouxField i j =
      fun y ↦ ((i : ℝ) - (j : ℝ))⁻¹ * Real.exp (expDarbouxLinear i j y) :=
    funext fun y ↦ by simp [expDarbouxField, hij]
  have hd : HasFDerivAt (fun y ↦ ((i : ℝ) - (j : ℝ))⁻¹ * Real.exp (expDarbouxLinear i j y))
      (((i : ℝ) - (j : ℝ))⁻¹ • (Real.exp (expDarbouxLinear i j x) • expDarbouxLinear i j)) x := by
    change HasFDerivAt (fun y ↦ ((i : ℝ) - (j : ℝ))⁻¹ * (Real.exp ∘ expDarbouxLinear i j) y) _ x
    exact ((Real.hasDerivAt_exp (expDarbouxLinear i j x)).comp_hasFDerivAt x
      (expDarbouxLinear i j).hasFDerivAt).const_mul _
  rw [partialXi_def, hfn, hd.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, expDarbouxLinear_apply, miwaBasisVec_def,
    Finsupp.sum_single_index, one_mul, zero_mul]; ring
/-- `expDarbouxField` is a genuine solution of the generalized Darboux-KP system
on `MiwaSpace ℤ`. -/
theorem isDarbouxKPSolution_expDarbouxField : IsDarbouxKPSolution expDarbouxField := by
  refine ⟨contDiff_expDarbouxField, fun x {i j k} hij hjk hik ↦ ?_⟩
  rw [partialXi_expDarbouxField_of_ne hij k x]
  have hik' : (i : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik)
  have hkj' : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.symm)
  have hij' : (i : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have hw : expDarbouxWeight i j k =
      ((i : ℝ) - (k : ℝ))⁻¹ * ((k : ℝ) - (j : ℝ))⁻¹ * ((i : ℝ) - (j : ℝ)) := by
    simp only [expDarbouxWeight, hik.symm, hjk.symm, ↓reduceIte]; field_simp [hik', hkj']; ring
  rw [hw]; simp only [expDarbouxField, hij, hik, hjk.symm, ↓reduceIte]
  rw [← expDarbouxLinear_cocycle i j k x, Real.exp_add]; field_simp [hij']

private lemma boundedFamily_exp_apply {α : Type*} (f : BoundedFamily α) (a : α) :
    NormedSpace.exp f a = Real.exp (f a) := by
  let ev : BoundedFamily α →+* ℝ :=
    { toFun := boundedFamilyEvalCLM a, map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [boundedFamily_mul_apply]
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  simpa only [ev, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, boundedFamilyEvalCLM_apply,
    ← Real.exp_eq_exp_ℝ] using NormedSpace.map_exp ev (boundedFamilyEvalCLM a).continuous f
private lemma abs_miwa_coord_le (x : MiwaSpace ℤ) (p : ℤ × ℤ) : |x p.1| ≤ ‖x‖ := by
  classical
  rw [norm_eq_miwaNorm, miwaNorm_def, Finsupp.sum]
  by_cases hp : p.1 ∈ x.support
  · simpa only [Real.norm_eq_abs] using Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) hp
  · rw [Finsupp.notMem_support_iff.mp hp, abs_zero]
    exact Finset.sum_nonneg fun j _ ↦ norm_nonneg (x j)
private noncomputable def expOffCLM : MiwaSpace ℤ →L[ℝ] BoundedFamily (ℤ × ℤ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ boundedFamilyMk (fun p : ℤ × ℤ ↦ expDarbouxLinear p.1 p.2 x) (2 * ‖x‖)
        fun p ↦ abs_expDarbouxLinear_le p.1 p.2 x
      map_add' := fun x y ↦ by
        ext p; simp only [lp.coeFn_add, Pi.add_apply, boundedFamilyMk_apply, map_add]
      map_smul' := fun c x ↦ by
        ext p; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          boundedFamilyMk_apply, map_smul] }
    2 fun x ↦ @norm_boundedFamilyMk_le (ℤ × ℤ) (fun p ↦ expDarbouxLinear p.1 p.2 x) (2 * ‖x‖)
      (mul_nonneg zero_le_two (norm_nonneg x)) (fun p ↦ abs_expDarbouxLinear_le p.1 p.2 x)
private lemma expOffCLM_apply (x : MiwaSpace ℤ) (i j : ℤ) :
    expOffCLM x (i, j) = expDarbouxLinear i j x := by simp [expOffCLM]
private noncomputable def expDiagCLM : MiwaSpace ℤ →L[ℝ] BoundedFamily (ℤ × ℤ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ boundedFamilyMk (fun p : ℤ × ℤ ↦ x p.1) ‖x‖ (abs_miwa_coord_le x)
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    1 fun x ↦ by rw [one_mul]; exact norm_boundedFamilyMk_le (norm_nonneg x) (abs_miwa_coord_le x)
private lemma expDiagCLM_apply (x : MiwaSpace ℤ) (i j : ℤ) :
    expDiagCLM x (i, j) = x i := by simp [expDiagCLM]
private noncomputable def expDiagMask : BoundedFamily (ℤ × ℤ) :=
  boundedFamilyMk (fun p : ℤ × ℤ ↦ if p.1 = p.2 then 1 else 0) 1 fun _ ↦ by split_ifs <;> norm_num
private lemma expDiagMask_apply (i j : ℤ) :
    expDiagMask (i, j) = if i = j then 1 else 0 := by simp [expDiagMask]
private noncomputable def expCauchyMask : BoundedFamily (ℤ × ℤ) :=
  boundedFamilyMk (fun p : ℤ × ℤ ↦ if p.1 = p.2 then 0 else ((p.1 : ℝ) - (p.2 : ℝ))⁻¹) 1 fun p ↦ by
    split_ifs with h; · simp
    · exact abs_int_sub_inv_le_one h
private lemma expCauchyMask_apply (i j : ℤ) :
    expCauchyMask (i, j) = if i = j then 0 else ((i : ℝ) - (j : ℝ))⁻¹ := by simp [expCauchyMask]

/-- `expDarbouxField` is uniformly smooth (`IsUniformlySmoothField`) on `MiwaSpace ℤ`. -/
theorem isUniformlySmoothField_expDarbouxField : IsUniformlySmoothField expDarbouxField := by
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : BoundedFamily (ℤ × ℤ) → BoundedFamily (ℤ × ℤ)) :=
    NormedSpace.contDiff_exp ℝ
  rw [isUniformlySmoothField_iff]
  refine ⟨fun x ↦ expDiagMask * NormedSpace.exp (expDiagCLM x) +
      expCauchyMask * NormedSpace.exp (expOffCLM x),
    (contDiff_const.mul (hexp.comp expDiagCLM.contDiff)).add
      (contDiff_const.mul (hexp.comp expOffCLM.contDiff)), fun x i j ↦ ?_⟩
  simp only [lp.coeFn_add, Pi.add_apply, boundedFamily_mul_apply, boundedFamily_exp_apply,
    expDiagMask_apply, expCauchyMask_apply, expDiagCLM_apply, expOffCLM_apply, expDarbouxField]
  by_cases hij : i = j <;> simp [hij]

/-- Off-diagonal vacuum realization: `kpTauField` on $\tau \equiv 1$ with `Int.cast` equals
`expDarbouxField i j` for `i ≠ j`. -/
theorem kpTauField_vacuum_eq_expDarbouxField (N : ℕ) (t : Fin N → ℝ) {i j : ℤ} (hij : i ≠ j)
    (x : MiwaSpace ℤ) : kpTauField N Int.cast (fun _ ↦ 1) t i j x = expDarbouxField i j x := by
  have hsum : ((x.sum fun l ξ ↦ if l = i then 0 else ξ / ((i : ℝ) - (l : ℝ))) +
      x.sum fun l ξ ↦ if l = j then 0 else ξ / ((l : ℝ) - (j : ℝ))) = expDarbouxLinear i j x := by
    rw [expDarbouxLinear_apply, ← Finsupp.sum_add]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [expDarbouxWeight, mul_add]; congr 1 <;> split_ifs <;> ring
  rw [kpTauField_def, hsum, expDarbouxField_def]
  simp only [hij, ↓reduceIte, kpVertexAction, miwaShiftOp, miwaShiftInvOp, mul_one]; ring
/-- Non-constancy of `expDarbouxField` on `MiwaSpace ℤ`. -/
theorem expDarbouxField_nonconstant :
    expDarbouxField 0 1 (miwaBasisVec 2) ≠ expDarbouxField 0 1 0 := by
  have h1 : expDarbouxField 0 1 (miwaBasisVec 2) = -Real.exp (expDarbouxWeight 0 1 2) := by
    simp [expDarbouxField, expDarbouxLinear_apply, miwaBasisVec_def]
  have h0 : expDarbouxField 0 1 0 = -1 := by simp [expDarbouxField, expDarbouxLinear_apply]
  rw [h1, h0]; intro h
  have hw0 : expDarbouxWeight 0 1 2 = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
  norm_num [expDarbouxWeight] at hw0
/-- Non-vanishing of the quadratic Darboux product $B_{0,1}(0) B_{1,2}(0) \neq 0$. -/
theorem expDarbouxField_darboux_product_nonzero :
    expDarbouxField 0 1 0 * expDarbouxField 1 2 0 ≠ 0 := by
  norm_num [expDarbouxField, expDarbouxLinear_apply]
/-- Non-vanishing of the diagonal curvature residual $F_{0,0,0}(e_0) \neq 0$. -/
theorem expDarbouxField_diagonal_curvature_nonzero :
    darbouxResidual expDarbouxField 0 0 0 (miwaBasisVec 0) ≠ 0 := by
  have hfn : expDarbouxField 0 0 = fun y : MiwaSpace ℤ ↦ Real.exp (miwaCoordCLM 0 y) :=
    funext fun y ↦ by simp [expDarbouxField]
  have hd : HasFDerivAt (expDarbouxField 0 0)
      (Real.exp (miwaCoordCLM 0 (miwaBasisVec 0 : MiwaSpace ℤ)) • miwaCoordCLM 0)
      (miwaBasisVec 0) := by
    rw [hfn]; exact (Real.hasDerivAt_exp _).comp_hasFDerivAt _ (miwaCoordCLM 0).hasFDerivAt
  rw [darbouxResidual_def, partialXi_def, hd.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, miwaCoordCLM_miwaBasisVec_self, mul_one,
    expDarbouxField, ↓reduceIte, miwaBasisVec_apply_self]
  intro h
  rcases mul_eq_zero.mp (show Real.exp 1 * (1 - Real.exp 1) = 0 by linear_combination h) with
    h0 | h2
  · exact (Real.exp_pos 1).ne' h0
  · exact one_ne_zero (Real.exp_injective (by rw [Real.exp_zero]; linarith))
/-- Unconditional smooth exterior closure $\mathrm{d}\mathsf{L} = 0$ on `expDarbouxField`. -/
theorem extDeriv_darbouxKPLagrangian3Form_expDarbouxField :
    extDeriv (darbouxKPLagrangian3Form expDarbouxField isUniformlySmoothField_expDarbouxField) =
      0 :=
  extDeriv_darbouxKPLagrangian3Form_eq_zero isDarbouxKPSolution_expDarbouxField
    isUniformlySmoothField_expDarbouxField
end ExpDarbouxWitness

end Papers.arxiv_2305_03182
