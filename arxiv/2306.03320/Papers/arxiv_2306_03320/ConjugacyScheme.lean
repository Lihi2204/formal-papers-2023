module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2306_03320.TorusCalculus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Conjugacy Scheme and Linearization for High-Order Phase Reduction

Formalization of the uncoupled oscillator embedding, nonlinear conjugacy operator,
diffeomorphism equivariance, and linearized conjugacy operator from Sections 1 and 2 of
`arXiv:2306.03320v1`.

## Main declarations

* `Vec`, `flattenEquiv`, `uncoupledProductVectorField`, `uncoupledTorusEmbedding`, `basiclemma`:
  product coordinates for $m$ uncoupled oscillators, the unperturbed embedding $e_0$, and the
  semi-conjugacy $\partial_\omega e_0 = {\bf F}_0 \circ e_0$.
* `IsSemiConjugate`, `conjugacyOp`, `IsTorusLift`, `torusMapDeriv`, `pullbackVectorField`,
  `conjugacyOp_pullback`: the nonlinear conjugacy operator $\mathfrak{C}(e, {\bf f})$, torus
  lifts, pullback vector fields, and diffeomorphism equivariance.
* `linearizedConjugacyOp`, `torusSecondDeriv_eq_fderiv_torusDeriv`,
  `linearizedConjugacyOp_tangent_kernel`: the linearized conjugacy operator
  $\mathfrak{c}(e, {\bf f})$ and its tangent-flow kernel elements.

## Source correspondence

* Equations `\eqref{F0def}`, `\eqref{unperturbedembedding}`, Lemma `\ref{basiclemma}`:
  `uncoupledProductVectorField`, `uncoupledTorusEmbedding`, `basiclemma`.
* Equation `\eqref{fullconj}`, Remark `\ref{rem:nonunique}`, Remark `\ref{rem:nonunique2}`:
  `conjugacyOp`, `pullbackVectorField`,
  `conjugacyOp_pullback`, `torusSecondDeriv_eq_fderiv_torusDeriv`,
  `linearizedConjugacyOp_tangent_kernel`.
* Equation `\eqref{formulalinearisationCexplicit}` and Remark on $C^{r+1}/C^r$ function spaces:
  `linearizedConjugacyOp`, `contDiff_torusLift_conjugacyOp`,
  `contDiff_torusLift_linearizedConjugacyOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real

namespace Papers.arxiv_2306_03320

/-! ### 1. Canonical Euclidean product carriers and uncoupled oscillators -/

/-- Canonical Euclidean space $\mathbb{R}^n$ modeled as `Fin n → ℝ`. -/
abbrev Vec (n : ℕ) : Type := Fin n → ℝ

/-- The canonical continuous linear equivalence flattening `((j : Fin m) → Vec (d j))` into
`Vec (∑ j, d j)`. -/
@[expose]
noncomputable def flattenEquiv {m : ℕ} (d : Fin m → ℕ) :
    ((j : Fin m) → Vec (d j)) ≃L[ℝ] Vec (∑ j, d j) :=
  let toLin : ((j : Fin m) → Vec (d j)) →ₗ[ℝ] Vec (∑ j, d j) :=
    { toFun := fun x k ↦ x (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invLin : Vec (∑ j, d j) →ₗ[ℝ] ((j : Fin m) → Vec (d j)) :=
    { toFun := fun y j r ↦ y (finSigmaFinEquiv ⟨j, r⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toFun := toLin
    invFun := invLin
    map_add' := toLin.map_add
    map_smul' := toLin.map_smul
    left_inv := fun x ↦ by
      ext j r
      have h : ∀ p : (i : Fin m) × Fin (d i), p = ⟨j, r⟩ → x p.1 p.2 = x j r := by
        rintro p rfl; rfl
      exact h _ (finSigmaFinEquiv.symm_apply_apply ⟨j, r⟩)
    right_inv := fun y ↦ by
      ext k
      change y (finSigmaFinEquiv (finSigmaFinEquiv.symm k)) = y k
      rw [finSigmaFinEquiv.apply_symm_apply]
    continuous_toFun := toLin.continuous_of_finiteDimensional
    continuous_invFun := invLin.continuous_of_finiteDimensional }

@[simp, grind =]
theorem flattenEquiv_apply {m : ℕ} (d : Fin m → ℕ) (x : (j : Fin m) → Vec (d j))
    (k : Fin (∑ j, d j)) :
    flattenEquiv d x k = x (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 := rfl

@[simp, grind =]
theorem flattenEquiv_symm_apply {m : ℕ} (d : Fin m → ℕ) (y : Vec (∑ j, d j))
    (j : Fin m) (r : Fin (d j)) :
    (flattenEquiv d).symm y j r = y (finSigmaFinEquiv ⟨j, r⟩) := rfl

/-- The uncoupled product vector field ${\bf F}_0(x_1, \dots, x_m) = (F_1(x_1), \dots, F_m(x_m))$
on $\mathbb{R}^M$ where $M = \sum_{j=1}^m d_j$. -/
@[expose]
def uncoupledProductVectorField {m : ℕ} (d : Fin m → ℕ)
    (F : (j : Fin m) → Vec (d j) → Vec (d j)) : Vec (∑ j, d j) → Vec (∑ j, d j) :=
  fun x ↦ flattenEquiv d (fun j ↦ F j ((flattenEquiv d).symm x j))

theorem uncoupledProductVectorField_def {m : ℕ} (d : Fin m → ℕ)
    (F : (j : Fin m) → Vec (d j) → Vec (d j)) :
    uncoupledProductVectorField d F =
      fun x ↦ flattenEquiv d (fun j ↦ F j ((flattenEquiv d).symm x j)) := rfl

@[simp, grind =]
theorem uncoupledProductVectorField_apply {m : ℕ} (d : Fin m → ℕ)
    (F : (j : Fin m) → Vec (d j) → Vec (d j)) (x : Vec (∑ j, d j)) :
    uncoupledProductVectorField d F x =
      flattenEquiv d (fun j ↦ F j ((flattenEquiv d).symm x j)) := rfl

/-- Smoothness of each component field `F j` implies smoothness of `uncoupledProductVectorField`. -/
theorem contDiff_uncoupledProductVectorField {m : ℕ} (d : Fin m → ℕ)
    {F : (j : Fin m) → Vec (d j) → Vec (d j)} {n : WithTop ℕ∞}
    (hF : ∀ j, ContDiff ℝ n (F j)) : ContDiff ℝ n (uncoupledProductVectorField d F) :=
  (flattenEquiv d).contDiff.comp (contDiff_pi.2 fun j ↦
    (hF j).comp ((ContinuousLinearMap.proj j).contDiff.comp (flattenEquiv d).symm.contDiff))

/-- Fréchet derivative of `uncoupledProductVectorField`. -/
theorem fderiv_uncoupledProductVectorField {m : ℕ} (d : Fin m → ℕ)
    {F : (j : Fin m) → Vec (d j) → Vec (d j)} {x : Vec (∑ j, d j)}
    (hF : ∀ j, DifferentiableAt ℝ (F j) ((flattenEquiv d).symm x j)) (v : Vec (∑ j, d j)) :
    fderiv ℝ (uncoupledProductVectorField d F) x v =
      flattenEquiv d (fun j ↦ fderiv ℝ (F j) ((flattenEquiv d).symm x j)
        ((flattenEquiv d).symm v j)) := by
  have h1 : HasFDerivAt (fun y : Vec (∑ j, d j) ↦ fun j ↦ F j ((flattenEquiv d).symm y j))
      (ContinuousLinearMap.pi fun j ↦
        (fderiv ℝ (F j) ((flattenEquiv d).symm x j)).comp
          ((ContinuousLinearMap.proj j).comp (flattenEquiv d).symm.toContinuousLinearMap)) x :=
    hasFDerivAt_pi.2 fun j ↦ (hF j).hasFDerivAt.comp x
      (((ContinuousLinearMap.proj j).comp (flattenEquiv d).symm.toContinuousLinearMap).hasFDerivAt)
  have h2 := ((flattenEquiv d).hasFDerivAt.comp x h1).fderiv
  rw [uncoupledProductVectorField_def, show (fun y : Vec (∑ j, d j) ↦
    (flattenEquiv d) (fun j ↦ F j ((flattenEquiv d).symm y j))) =
    ⇑(flattenEquiv d) ∘ (fun y ↦ fun j ↦ F j ((flattenEquiv d).symm y j)) from rfl, h2]
  simp

/-- Lifting a $2\pi$-periodic function via `AddCircle.liftIco (2 * π) 0` recovers the original
function on `(t : AddCircle (2 * π))`. -/
theorem liftIco_twoPi_coe_of_periodic {E : Type*} {g : ℝ → E}
    (hg : Function.Periodic g (2 * Real.pi)) (t : ℝ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    AddCircle.liftIco (2 * Real.pi) 0 g (t : AddCircle (2 * Real.pi)) = g t := by
  intro hfact
  let r : Ico (0 : ℝ) (0 + 2 * Real.pi) := AddCircle.equivIco (2 * Real.pi) 0
    (t : AddCircle (2 * Real.pi))
  have hr_coe : (r.1 : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIco
  rw [show AddCircle.liftIco (2 * Real.pi) 0 g (t : AddCircle (2 * Real.pi)) = g r.1 from by
    rw [← hr_coe, AddCircle.liftIco_coe_apply r.2]]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    (QuotientAddGroup.eq_iff_sub_mem.1 hr_coe.symm)
  rw [zsmul_eq_mul] at hk
  rw [show t = r.1 + (k : ℝ) * (2 * Real.pi) by linarith]
  exact (hg.int_mul k r.1).symm

/-- The unperturbed torus embedding
$e_0(\phi_1, \dots, \phi_m) = (X_1(\omega_1^{-1}\phi_1), \dots, X_m(\omega_m^{-1}\phi_m))$
viewed in `Vec (∑ j, d j)`. -/
@[expose]
noncomputable def uncoupledTorusEmbedding {m : ℕ} (d : Fin m → ℕ) (ω : Vec m)
    (X : (j : Fin m) → ℝ → Vec (d j)) (φ : Torus2Pi m) : Vec (∑ j, d j) :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  flattenEquiv d (fun j ↦ AddCircle.liftIco (2 * Real.pi) 0 (fun t ↦ X j ((ω j)⁻¹ * t)) (φ j))

theorem uncoupledTorusEmbedding_def {m : ℕ} (d : Fin m → ℕ) (ω : Vec m)
    (X : (j : Fin m) → ℝ → Vec (d j)) (φ : Torus2Pi m) :
    uncoupledTorusEmbedding d ω X φ =
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      flattenEquiv d (fun j ↦ AddCircle.liftIco (2 * Real.pi) 0
        (fun t ↦ X j ((ω j)⁻¹ * t)) (φ j)) := rfl

/-- On lifted coordinates `torusCoe x`, `uncoupledTorusEmbedding` evaluates directly to
`flattenEquiv d (fun j ↦ X j ((ω j)⁻¹ * x j))` when each `X j` is $(2\pi/\omega_j)$-periodic. -/
theorem uncoupledTorusEmbedding_torusCoe {m : ℕ} (d : Fin m → ℕ) {ω : Vec m}
    {X : (j : Fin m) → ℝ → Vec (d j)}
    (hω : ∀ j, ω j ≠ 0) (hper : ∀ j, Function.Periodic (X j) (2 * Real.pi / ω j))
    (x : Vec m) :
    uncoupledTorusEmbedding d ω X (torusCoe x) =
      flattenEquiv d (fun j ↦ X j ((ω j)⁻¹ * x j)) := by
  rw [uncoupledTorusEmbedding_def]
  refine congrArg (flattenEquiv d) (funext fun j ↦ ?_)
  have hper' : Function.Periodic (fun t : ℝ ↦ X j ((ω j)⁻¹ * t)) (2 * Real.pi) := fun t ↦ by
    dsimp only
    rw [show (ω j)⁻¹ * (t + 2 * Real.pi) = (ω j)⁻¹ * t + 2 * Real.pi / ω j by field_simp [hω j]]
    exact hper j ((ω j)⁻¹ * t)
  simpa [torusCoe_apply] using liftIco_twoPi_coe_of_periodic hper' (x j)

/-- On lifted coordinates `torusCoe x`, period-$T_j$ orbits with $\omega_j = 2\pi / T_j$ evaluate
directly to `flattenEquiv d (fun j ↦ X j ((ω j)⁻¹ * x j))`. -/
theorem uncoupledTorusEmbedding_torusCoe_of_period {m : ℕ} (d : Fin m → ℕ) {T ω : Vec m}
    {X : (j : Fin m) → ℝ → Vec (d j)} (hT : ∀ j, 0 < T j)
    (hper : ∀ j, Function.Periodic (X j) (T j)) (hω : ∀ j, ω j = 2 * Real.pi / T j)
    (x : Vec m) :
    uncoupledTorusEmbedding d ω X (torusCoe x) =
      flattenEquiv d (fun j ↦ X j ((ω j)⁻¹ * x j)) := by
  refine uncoupledTorusEmbedding_torusCoe d (fun j ↦ ?_) (fun j ↦ ?_) x
  · rw [hω j]; exact div_ne_zero Real.two_pi_pos.ne' (hT j).ne'
  · have hpi : 2 * Real.pi / ω j = T j := by
      rw [hω j]; field_simp [Real.two_pi_pos.ne', (hT j).ne']
    simpa [hpi] using hper j

/-- `uncoupledTorusEmbedding` is smooth on `Torus2Pi m` when each periodic orbit `X j` is smooth.
-/
theorem isSmoothOnTorus_uncoupledTorusEmbedding {m : ℕ} (d : Fin m → ℕ) {T ω : Vec m}
    {X : (j : Fin m) → ℝ → Vec (d j)} (hT : ∀ j, 0 < T j)
    (hper : ∀ j, Function.Periodic (X j) (T j)) (hω : ∀ j, ω j = 2 * Real.pi / T j)
    (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) :
    IsSmoothOnTorus (uncoupledTorusEmbedding d ω X) := by
  rw [isSmoothOnTorus_def, show torusLift (uncoupledTorusEmbedding d ω X) =
    fun x : Vec m ↦ flattenEquiv d (fun j ↦ X j ((ω j)⁻¹ * x j)) from
    funext fun x ↦ uncoupledTorusEmbedding_torusCoe_of_period d hT hper hω x]
  exact (flattenEquiv d).contDiff.comp (contDiff_pi.2 fun j ↦
    (hX j).comp (contDiff_const.mul
      ((ContinuousLinearMap.proj j : Vec m →L[ℝ] ℝ).contDiff.of_le le_top)))

/-- The uncoupled torus embedding $e_0$ semi-conjugates the constant frequency vector field
$\omega$ on `Torus2Pi m` to the uncoupled product vector field ${\bf F}_0$. -/
theorem basiclemma {m : ℕ} (d : Fin m → ℕ) {T ω : Vec m}
    {X : (j : Fin m) → ℝ → Vec (d j)} {F : (j : Fin m) → Vec (d j) → Vec (d j)}
    (hT : ∀ j, 0 < T j) (hper : ∀ j, Function.Periodic (X j) (T j))
    (hode : ∀ j t, HasDerivAt (X j) (F j (X j t)) t)
    (hω : ∀ j, ω j = 2 * Real.pi / T j) (φ : Torus2Pi m) :
    torusDirDeriv ω (uncoupledTorusEmbedding d ω X) φ =
      uncoupledProductVectorField d F (uncoupledTorusEmbedding d ω X φ) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  have hω_ne (j : Fin m) : ω j ≠ 0 := by
    rw [hω j]; exact div_ne_zero Real.two_pi_pos.ne' (hT j).ne'
  have hcurve : (fun s : ℝ ↦ uncoupledTorusEmbedding d ω X (torusCoe x + torusCoe (s • ω))) =
      fun s : ℝ ↦ flattenEquiv d (fun j ↦ X j ((ω j)⁻¹ * (x j + s * ω j))) := funext fun s ↦ by
    rw [← torusCoe_add, uncoupledTorusEmbedding_torusCoe_of_period d hT hper hω]; rfl
  have hderiv : HasDerivAt
      (fun s : ℝ ↦ uncoupledTorusEmbedding d ω X (torusCoe x + torusCoe (s • ω)))
      (uncoupledProductVectorField d F (uncoupledTorusEmbedding d ω X (torusCoe x))) 0 := by
    rw [hcurve, uncoupledProductVectorField_apply,
      uncoupledTorusEmbedding_torusCoe_of_period d hT hper hω, (flattenEquiv d).symm_apply_apply]
    refine (flattenEquiv d).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.2 fun j ↦ ?_)
    have harg : (fun s : ℝ ↦ X j ((ω j)⁻¹ * (x j + s * ω j))) =
        fun s : ℝ ↦ X j ((ω j)⁻¹ * x j + s) := funext fun s ↦ by
      congr 1; field_simp [hω_ne j]
    rw [harg]
    have hlin : HasDerivAt (fun s : ℝ ↦ (ω j)⁻¹ * x j + s) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add ((ω j)⁻¹ * x j)
    have hc := (hode j ((ω j)⁻¹ * x j + 0)).scomp (0 : ℝ) hlin
    simpa [Function.comp_def, one_smul, add_zero] using hc
  exact hderiv.deriv

/-- Curve derivative along the constant flow $\phi_0 + s\omega$ for a smooth map on `Torus2Pi m`. -/
theorem hasDerivAt_torusFlow_of_smooth {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Torus2Pi m → E} (hg : IsSmoothOnTorus g) (ω : Vec m)
    (φ₀ : Torus2Pi m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (φ₀ + torusCoe (s • ω)))
      (torusDirDeriv ω g (φ₀ + torusCoe (t • ω))) t := by
  obtain ⟨x₀, rfl⟩ := surjective_torusCoe φ₀
  rw [show (fun s : ℝ ↦ g (torusCoe x₀ + torusCoe (s • ω))) =
    fun s : ℝ ↦ torusLift g (x₀ + s • ω) from funext fun s ↦ by
    rw [← torusCoe_add, torusLift_apply]]
  have heq' : torusDirDeriv ω g (torusCoe x₀ + torusCoe (t • ω)) =
      fderiv ℝ (torusLift g) (x₀ + t • ω) ω := by
    rw [← torusCoe_add, torusDirDeriv_torusCoe ω (hg.differentiable (by simp) _)]
  rw [heq']
  exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const ω).const_add x₀)

/-- Derivative of a finite $\varepsilon$-polynomial of torus maps commutes with `torusDeriv`. -/
theorem torusDeriv_sum_smul {m M : ℕ} (N : ℕ) (e_coeff : ℕ → Torus2Pi m → Vec M)
    (he : ∀ r ∈ Finset.range N, Differentiable ℝ (torusLift (e_coeff r)))
    (φ : Torus2Pi m) (ε : ℝ) :
    torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range N, ε ^ r • e_coeff r ψ) φ =
      ∑ r ∈ Finset.range N, ε ^ r • torusDeriv (e_coeff r) φ := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [torusDeriv_torusCoe, show torusLift (fun ψ ↦ ∑ r ∈ Finset.range N, ε ^ r • e_coeff r ψ) =
    fun y ↦ ∑ r ∈ Finset.range N, ε ^ r • torusLift (e_coeff r) y from rfl, fderiv_fun_sum]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [fderiv_fun_const_smul (he r ‹_› x), torusDeriv_torusCoe]
  · exact fun r hr ↦ (he r hr x).const_smul (ε ^ r)

/-! ### 2. Conjugacy operator, diffeomorphism equivariance, and linearization -/

/-- A map $e_0 : (\mathbb{R}/2\pi\mathbb{Z})^m \to \mathbb{R}^M$ semi-conjugates the constant
vector field $\omega$ to ${\bf F}_0$ when $\partial_\omega e_0 = {\bf F}_0 \circ e_0$. -/
@[expose]
def IsSemiConjugate {m M : ℕ} (e₀ : Torus2Pi m → Vec M) (ω : Vec m)
    (F₀ : Vec M → Vec M) : Prop :=
  ∀ φ : Torus2Pi m, torusDirDeriv ω e₀ φ = F₀ (e₀ φ)

theorem isSemiConjugate_def {m M : ℕ} (e₀ : Torus2Pi m → Vec M) (ω : Vec m)
    (F₀ : Vec M → Vec M) :
    IsSemiConjugate e₀ ω F₀ ↔ ∀ φ : Torus2Pi m, torusDirDeriv ω e₀ φ = F₀ (e₀ φ) := Iff.rfl

theorem isSemiConjugate_apply {m M : ℕ} {e₀ : Torus2Pi m → Vec M} {ω : Vec m}
    {F₀ : Vec M → Vec M} (h : IsSemiConjugate e₀ ω F₀) (φ : Torus2Pi m) :
    torusDirDeriv ω e₀ φ = F₀ (e₀ φ) := h φ

/-- The nonlinear conjugacy operator
$\mathfrak{C}(e, {\bf f})(\phi) = e'(\phi) \cdot {\bf f}(\phi) - {\bf F}(e(\phi))$. -/
@[expose]
noncomputable def conjugacyOp {m M : ℕ} (F : Vec M → Vec M) (e : Torus2Pi m → Vec M)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) : Vec M :=
  torusDeriv e φ (f φ) - F (e φ)

theorem conjugacyOp_def {m M : ℕ} (F : Vec M → Vec M) (e : Torus2Pi m → Vec M)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) :
    conjugacyOp F e f φ = torusDeriv e φ (f φ) - F (e φ) := rfl

@[simp, grind =]
theorem conjugacyOp_apply {m M : ℕ} (F : Vec M → Vec M) (e : Torus2Pi m → Vec M)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) :
    conjugacyOp F e f φ = torusDeriv e φ (f φ) - F (e φ) := rfl

/-- Regularity of the nonlinear conjugacy operator $\mathfrak{C} : C^{r+1} \times C^r \to C^r$. -/
theorem contDiff_torusLift_conjugacyOp {m M : ℕ} {r : ℕ} {F : Vec M → Vec M}
    {e : Torus2Pi m → Vec M} {f : Torus2Pi m → Vec m}
    (hF : ContDiff ℝ r F) (he : ContDiff ℝ (r + 1) (torusLift e))
    (hf : ContDiff ℝ r (torusLift f)) :
    ContDiff ℝ r (torusLift (conjugacyOp F e f)) := by
  have heq : torusLift (conjugacyOp F e f) =
      fun x ↦ fderiv ℝ (torusLift e) x (torusLift f x) - F (torusLift e x) := funext fun x ↦ by
    simp [torusLift_apply, conjugacyOp_apply, torusDeriv_torusCoe]
  rw [heq]
  have hdf : ContDiff ℝ r (fderiv ℝ (torusLift e)) :=
    ((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := r)).1 he).2.2
  exact (hdf.clm_apply hf).sub (hF.comp (he.of_le (by exact_mod_cast Nat.le_succ r)))

/-- Smoothness of `conjugacyOp F e f` on `Torus2Pi m` for smooth `F, e, f`. -/
theorem isSmoothOnTorus_conjugacyOp {m M : ℕ} {F : Vec M → Vec M}
    {e : Torus2Pi m → Vec M} {f : Torus2Pi m → Vec m}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (he : IsSmoothOnTorus e) (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (conjugacyOp F e f) := by
  have heq : torusLift (conjugacyOp F e f) =
      fun x ↦ fderiv ℝ (torusLift e) x (torusLift f x) - F (torusLift e x) := funext fun x ↦ by
    simp [torusLift_apply, conjugacyOp_apply, torusDeriv_torusCoe]
  rw [isSmoothOnTorus_def, heq]
  exact ((contDiff_infty_iff_fderiv.1 he).2.clm_apply hf).sub (hF.comp he)

/-- Semi-conjugacy of $(e_0, \omega)$ to ${\bf F}_0$ is equivalent to vanishing of
$\mathfrak{C}(e_0, \omega)$ when `torusLift e₀` is differentiable. -/
theorem isSemiConjugate_iff_conjugacyOp_eq_zero {m M : ℕ} {e₀ : Torus2Pi m → Vec M} {ω : Vec m}
    {F₀ : Vec M → Vec M} (he₀ : Differentiable ℝ (torusLift e₀)) :
    IsSemiConjugate e₀ ω F₀ ↔ conjugacyOp F₀ e₀ (fun _ ↦ ω) = 0 := by
  simp [IsSemiConjugate, funext_iff, conjugacyOp_apply,
    torusDirDeriv_eq_torusDeriv_apply ω he₀, sub_eq_zero]

/-- Predicate expressing that `PsiLift : Vec m → Vec m` is a lifted representative of a torus map
`Ψ : Torus2Pi m → Torus2Pi m`. -/
@[expose]
def IsTorusLift {m : ℕ} (PsiLift : Vec m → Vec m) (Ψ : Torus2Pi m → Torus2Pi m) : Prop :=
  ∀ x : Vec m, Ψ (torusCoe x) = torusCoe (PsiLift x)

theorem isTorusLift_def {m : ℕ} (PsiLift : Vec m → Vec m) (Ψ : Torus2Pi m → Torus2Pi m) :
    IsTorusLift PsiLift Ψ ↔ ∀ x : Vec m, Ψ (torusCoe x) = torusCoe (PsiLift x) := Iff.rfl

private theorem continuous_torusCoe_eq_implies_sub_const {m : ℕ} {g₁ g₂ : Vec m → Vec m}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq : ∀ x : Vec m, torusCoe (g₁ x) = torusCoe (g₂ x)) :
    ∃ c : Vec m, ∀ x : Vec m, g₁ x = g₂ x + c := by
  refine ⟨g₁ 0 - g₂ 0, fun x ↦ ?_⟩
  have hconst (i : Fin m) : IsLocallyConstant (fun y : Vec m ↦ g₁ y i - g₂ y i) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro y
    have hcont : ContinuousAt (fun z : Vec m ↦ g₁ z i - g₂ z i) y :=
      (((continuous_apply i).comp hg₁).sub ((continuous_apply i).comp hg₂)).continuousAt
    have hball : ∀ᶠ z in 𝓝 y, |(g₁ z i - g₂ z i) - (g₁ y i - g₂ y i)| < 2 * Real.pi := by
      simpa only [Real.dist_eq] using
        Metric.tendsto_nhds.1 hcont.tendsto (2 * Real.pi) Real.two_pi_pos
    filter_upwards [hball] with z hz
    have hdiff : ((g₁ z i - g₂ z i) - (g₁ y i - g₂ y i) : AddCircle (2 * Real.pi)) = 0 := by
      have hz' : (g₁ z i : AddCircle (2 * Real.pi)) = g₂ z i := congr_fun (heq z) i
      have hy' : (g₁ y i : AddCircle (2 * Real.pi)) = g₂ y i := congr_fun (heq y) i
      change (((g₁ z i - g₂ z i) : ℝ) : AddCircle (2 * Real.pi)) -
          (((g₁ y i - g₂ y i) : ℝ) : AddCircle (2 * Real.pi)) = 0
      simp only [QuotientAddGroup.mk_sub, hz', hy', sub_self]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hdiff)
    rw [zsmul_eq_mul] at hk
    have hkm : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by rw [hk]; exact hz
    have hk_lt : |(k : ℝ)| < 1 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at hkm; nlinarith [Real.two_pi_pos]
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk_lt)
    subst hk0; simp only [Int.cast_zero, zero_mul] at hk; linarith
  ext i; simp only [Pi.add_apply, Pi.sub_apply]
  linarith [(hconst i).apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ 0)]

private theorem fderiv_lift_eq_of_torusCoe_eq {m : ℕ} {Ψ : Torus2Pi m → Torus2Pi m}
    {Ψ₁ Ψ₂ : Vec m → Vec m} (h₁ : Continuous Ψ₁) (h₂ : Continuous Ψ₂)
    (hl₁ : IsTorusLift Ψ₁ Ψ) (hl₂ : IsTorusLift Ψ₂ Ψ) (x : Vec m) :
    fderiv ℝ Ψ₁ x = fderiv ℝ Ψ₂ x := by
  obtain ⟨c, hc⟩ := continuous_torusCoe_eq_implies_sub_const h₁ h₂
    (fun y ↦ (hl₁ y).symm.trans (hl₂ y))
  rw [show Ψ₁ = fun y ↦ Ψ₂ y + c from funext hc, fderiv_add_const]

private theorem fderiv_lift_periodic {m : ℕ} {Ψ : Torus2Pi m → Torus2Pi m}
    {PsiLift : Vec m → Vec m} (hcont : Continuous PsiLift) (hl : IsTorusLift PsiLift Ψ)
    {x y : Vec m} (hxy : torusCoe x = torusCoe y) :
    fderiv ℝ PsiLift x = fderiv ℝ PsiLift y := by
  obtain ⟨k, rfl⟩ := torusCoe_eq_torusCoe_iff.1 hxy
  let s : Vec m := fun i ↦ (k i : ℝ) * (2 * Real.pi)
  have hshift : IsTorusLift (fun z ↦ PsiLift (z + s)) Ψ := fun z ↦ by
    have hzs : torusCoe (z + s) = torusCoe z := (torusCoe_eq_torusCoe_iff.2 ⟨k, rfl⟩).symm
    rw [← hl (z + s), hzs, hl z]
  have heq : fderiv ℝ PsiLift x = fderiv ℝ (fun z ↦ PsiLift (z + s)) x :=
    fderiv_lift_eq_of_torusCoe_eq hcont (hcont.comp (continuous_id.add continuous_const)) hl
      hshift x
  have hcomp : fderiv ℝ (fun z ↦ PsiLift (z + s)) x = fderiv ℝ PsiLift (x + s) :=
    fderiv_comp_add_right s
  exact heq.trans hcomp

private noncomputable def torusPreimage' {m : ℕ} (φ : Torus2Pi m) : Vec m :=
  Classical.choose (surjective_torusCoe φ)

private theorem torusCoe_torusPreimage' {m : ℕ} (φ : Torus2Pi m) :
    torusCoe (torusPreimage' φ) = φ := Classical.choose_spec (surjective_torusCoe φ)

/-- The canonical Fréchet derivative $\Psi'(\phi) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^m)$
of a torus map $\Psi : (\mathbb{R}/2\pi\mathbb{Z})^m \to (\mathbb{R}/2\pi\mathbb{Z})^m$ admitting
a continuous lift. -/
noncomputable def torusMapDeriv {m : ℕ} (Ψ : Torus2Pi m → Torus2Pi m)
    (φ : Torus2Pi m) : Vec m →L[ℝ] Vec m := by
  classical
  exact if h : ∃ PsiLift : Vec m → Vec m, Continuous PsiLift ∧ IsTorusLift PsiLift Ψ then
    fderiv ℝ (Classical.choose h) (torusPreimage' φ)
  else 0

/-- For any continuous lift `PsiLift` of `Ψ`, `torusMapDeriv Ψ (torusCoe x)` equals
`fderiv ℝ PsiLift x`. -/
theorem torusMapDeriv_torusCoe_of_lift {m : ℕ} {Ψ : Torus2Pi m → Torus2Pi m}
    {PsiLift : Vec m → Vec m} (hcont : Continuous PsiLift) (hl : IsTorusLift PsiLift Ψ)
    (x : Vec m) :
    torusMapDeriv Ψ (torusCoe x) = fderiv ℝ PsiLift x := by
  classical
  have hex : ∃ g : Vec m → Vec m, Continuous g ∧ IsTorusLift g Ψ := ⟨PsiLift, hcont, hl⟩
  rw [torusMapDeriv, dite_eq_left_of_eq_true (eq_true hex)]
  have hch := Classical.choose_spec hex
  rw [fderiv_lift_eq_of_torusCoe_eq hch.1 hcont hch.2 hl]
  exact fderiv_lift_periodic hcont hl (torusCoe_torusPreimage' (torusCoe x))

/-- Chain rule on `Torus2Pi m` for precomposition with a $C^1$-lifted torus map `Ψ`. -/
theorem torusDeriv_comp_torusMap {m M : ℕ} {e : Torus2Pi m → Vec M}
    {Ψ : Torus2Pi m → Torus2Pi m} {PsiLift : Vec m → Vec m}
    (he : Differentiable ℝ (torusLift e)) (hΨ : ContDiff ℝ 1 PsiLift)
    (hl : IsTorusLift PsiLift Ψ) (φ : Torus2Pi m) :
    torusDeriv (e ∘ Ψ) φ = (torusDeriv e (Ψ φ)).comp (torusMapDeriv Ψ φ) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  have hlift : torusLift (e ∘ Ψ) = torusLift e ∘ PsiLift := funext fun y ↦ by
    simp [torusLift_apply, hl y]
  rw [torusDeriv_torusCoe, hlift,
    fderiv_comp x (he (PsiLift x)) ((hΨ.differentiable one_ne_zero) x),
    torusMapDeriv_torusCoe_of_lift hΨ.continuous hl x, hl x, torusDeriv_torusCoe]

/-- The pullback vector field
$(\Psi^* {\bf f})(\phi) := (\Psi'(\phi))^{-1} \cdot {\bf f}(\Psi(\phi))$ along a torus map $\Psi$.
-/
@[expose]
noncomputable def pullbackVectorField {m : ℕ} (Ψ : Torus2Pi m → Torus2Pi m)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) : Vec m :=
  Ring.inverse (torusMapDeriv Ψ φ) (f (Ψ φ))

theorem pullbackVectorField_def {m : ℕ} (Ψ : Torus2Pi m → Torus2Pi m)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) :
    pullbackVectorField Ψ f φ = Ring.inverse (torusMapDeriv Ψ φ) (f (Ψ φ)) := rfl

@[simp, grind =]
theorem pullbackVectorField_apply {m : ℕ} (Ψ : Torus2Pi m → Torus2Pi m)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) :
    pullbackVectorField Ψ f φ = Ring.inverse (torusMapDeriv Ψ φ) (f (Ψ φ)) := rfl

/-- Equivariance of the conjugacy operator under pullback by a torus diffeomorphism:
$\mathfrak{C}(e \circ \Psi, \Psi^* {\bf f})(\phi) = \mathfrak{C}(e, {\bf f})(\Psi(\phi))$. -/
theorem conjugacyOp_pullback {m M : ℕ} (F : Vec M → Vec M) {e : Torus2Pi m → Vec M}
    (f : Torus2Pi m → Vec m) {Ψ : Torus2Pi m → Torus2Pi m} {PsiLift : Vec m → Vec m}
    (he : Differentiable ℝ (torusLift e)) (hΨ : ContDiff ℝ 1 PsiLift)
    (hl : IsTorusLift PsiLift Ψ) {φ : Torus2Pi m} (hinv : IsUnit (torusMapDeriv Ψ φ)) :
    conjugacyOp F (e ∘ Ψ) (pullbackVectorField Ψ f) φ = conjugacyOp F e f (Ψ φ) := by
  rw [conjugacyOp_apply, torusDeriv_comp_torusMap he hΨ hl φ,
    ContinuousLinearMap.comp_apply, pullbackVectorField_apply, conjugacyOp_apply]
  have hmul : (torusMapDeriv Ψ φ) (Ring.inverse (torusMapDeriv Ψ φ) (f (Ψ φ))) = f (Ψ φ) := by
    change (torusMapDeriv Ψ φ * Ring.inverse (torusMapDeriv Ψ φ)) (f (Ψ φ)) = f (Ψ φ)
    rw [Ring.mul_inverse_cancel _ hinv]
    exact one_apply_eq_self (f (Ψ φ))
  rw [hmul, Function.comp_apply]

/-- The linearized conjugacy operator at $(e_0, \omega)$:
$\mathfrak{c}(e, {\bf f})(\phi) = \partial_\omega e(\phi) - {\bf F}_0'(e_0(\phi)) \cdot e(\phi)
+ e_0'(\phi) \cdot {\bf f}(\phi)$. -/
@[expose]
noncomputable def linearizedConjugacyOp {m M : ℕ} (F₀ : Vec M → Vec M)
    (e₀ : Torus2Pi m → Vec M) (ω : Vec m) (e : Torus2Pi m → Vec M)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) : Vec M :=
  torusDirDeriv ω e φ - fderiv ℝ F₀ (e₀ φ) (e φ) + torusDeriv e₀ φ (f φ)

theorem linearizedConjugacyOp_def {m M : ℕ} (F₀ : Vec M → Vec M)
    (e₀ : Torus2Pi m → Vec M) (ω : Vec m) (e : Torus2Pi m → Vec M)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) :
    linearizedConjugacyOp F₀ e₀ ω e f φ =
      torusDirDeriv ω e φ - fderiv ℝ F₀ (e₀ φ) (e φ) + torusDeriv e₀ φ (f φ) := rfl

@[simp, grind =]
theorem linearizedConjugacyOp_apply {m M : ℕ} (F₀ : Vec M → Vec M)
    (e₀ : Torus2Pi m → Vec M) (ω : Vec m) (e : Torus2Pi m → Vec M)
    (f : Torus2Pi m → Vec m) (φ : Torus2Pi m) :
    linearizedConjugacyOp F₀ e₀ ω e f φ =
      torusDirDeriv ω e φ - fderiv ℝ F₀ (e₀ φ) (e φ) + torusDeriv e₀ φ (f φ) := rfl

/-- Regularity of the linearized conjugacy operator
$\mathfrak{c} : C^{r+1} \times C^r \to C^r$. -/
theorem contDiff_torusLift_linearizedConjugacyOp {m M : ℕ} {r : ℕ} {F₀ : Vec M → Vec M}
    {e₀ : Torus2Pi m → Vec M} (ω : Vec m) {e : Torus2Pi m → Vec M} {f : Torus2Pi m → Vec m}
    (hF₀ : ContDiff ℝ (r + 1) F₀) (he₀ : ContDiff ℝ (r + 1) (torusLift e₀))
    (he : ContDiff ℝ (r + 1) (torusLift e)) (hf : ContDiff ℝ r (torusLift f)) :
    ContDiff ℝ r (torusLift (linearizedConjugacyOp F₀ e₀ ω e f)) := by
  have heq : torusLift (linearizedConjugacyOp F₀ e₀ ω e f) =
      fun x ↦ fderiv ℝ (torusLift e) x ω -
        fderiv ℝ F₀ (torusLift e₀ x) (torusLift e x) +
        fderiv ℝ (torusLift e₀) x (torusLift f x) := funext fun x ↦ by
    simp [torusLift_apply, linearizedConjugacyOp_apply,
      torusDirDeriv_torusCoe ω (he.differentiable (by simp) x), torusDeriv_torusCoe]
  rw [heq]
  have hdF₀ : ContDiff ℝ r (fderiv ℝ F₀) :=
    ((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := r)).1 hF₀).2.2
  have hde₀ : ContDiff ℝ r (fderiv ℝ (torusLift e₀)) :=
    ((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := r)).1 he₀).2.2
  have hde : ContDiff ℝ r (fderiv ℝ (torusLift e)) :=
    ((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := r)).1 he).2.2
  exact ((hde.clm_apply contDiff_const).sub
    ((hdF₀.comp (he₀.of_le (by exact_mod_cast Nat.le_succ r))).clm_apply
      (he.of_le (by exact_mod_cast Nat.le_succ r)))).add (hde₀.clm_apply hf)

/-- Smoothness of `linearizedConjugacyOp F₀ e₀ ω e f` on `Torus2Pi m`. -/
theorem isSmoothOnTorus_linearizedConjugacyOp {m M : ℕ} {F₀ : Vec M → Vec M}
    {e₀ : Torus2Pi m → Vec M} (ω : Vec m) {e : Torus2Pi m → Vec M} {f : Torus2Pi m → Vec m}
    (hF₀ : ContDiff ℝ (⊤ : ℕ∞) F₀) (he₀ : IsSmoothOnTorus e₀) (he : IsSmoothOnTorus e)
    (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (linearizedConjugacyOp F₀ e₀ ω e f) := by
  have heq : torusLift (linearizedConjugacyOp F₀ e₀ ω e f) =
      fun x ↦ fderiv ℝ (torusLift e) x ω -
        fderiv ℝ F₀ (torusLift e₀ x) (torusLift e x) +
        fderiv ℝ (torusLift e₀) x (torusLift f x) := funext fun x ↦ by
    simp [torusLift_apply, linearizedConjugacyOp_apply,
      torusDirDeriv_torusCoe ω (he.differentiable (by simp) x), torusDeriv_torusCoe]
  rw [isSmoothOnTorus_def, heq]
  exact (((contDiff_infty_iff_fderiv.1 he).2.clm_apply contDiff_const).sub
    (((contDiff_infty_iff_fderiv.1 hF₀).2.comp he₀).clm_apply he)).add
    ((contDiff_infty_iff_fderiv.1 he₀).2.clm_apply hf)

/-- Differentiating $\partial_\omega e_0 = {\bf F}_0 \circ e_0$ in direction $u$ yields
$e_0''(\phi)(\omega, u) = {\bf F}_0'(e_0(\phi)) \cdot e_0'(\phi) \cdot u$. -/
theorem torusSecondDeriv_eq_fderiv_torusDeriv {m M : ℕ} {F₀ : Vec M → Vec M}
    {e₀ : Torus2Pi m → Vec M} {ω : Vec m} (he₀ : ContDiff ℝ 2 (torusLift e₀))
    (hF₀ : Differentiable ℝ F₀) (hconj : IsSemiConjugate e₀ ω F₀)
    (φ : Torus2Pi m) (u : Vec m) :
    torusSecondDeriv e₀ φ ω u = fderiv ℝ F₀ (e₀ φ) (torusDeriv e₀ φ u) := by
  rw [← torusDeriv_torusDirDeriv_apply ω he₀ φ u, show torusDirDeriv ω e₀ = F₀ ∘ e₀ from
    funext hconj]
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [torusDeriv_torusCoe, show torusLift (F₀ ∘ e₀) = F₀ ∘ torusLift e₀ from rfl,
    fderiv_comp x (hF₀ (torusLift e₀ x)) ((he₀.differentiable (by simp)) x),
    ContinuousLinearMap.comp_apply, torusDeriv_torusCoe, torusLift_apply]

/-- Symmetric form of `torusSecondDeriv_eq_fderiv_torusDeriv`:
$e_0''(\phi)(u, \omega) = {\bf F}_0'(e_0(\phi)) \cdot e_0'(\phi) \cdot u$. -/
theorem torusSecondDeriv_comm_eq_fderiv_torusDeriv {m M : ℕ} {F₀ : Vec M → Vec M}
    {e₀ : Torus2Pi m → Vec M} {ω : Vec m} (he₀ : ContDiff ℝ 2 (torusLift e₀))
    (hF₀ : Differentiable ℝ F₀) (hconj : IsSemiConjugate e₀ ω F₀)
    (φ : Torus2Pi m) (u : Vec m) :
    torusSecondDeriv e₀ φ u ω = fderiv ℝ F₀ (e₀ φ) (torusDeriv e₀ φ u) := by
  rw [torusSecondDeriv_symm he₀ φ u ω]
  exact torusSecondDeriv_eq_fderiv_torusDeriv he₀ hF₀ hconj φ u

/-- Every differentiable vector field $X$ on `Torus2Pi m` gives a kernel element
$(e_0' \cdot X, -\partial_\omega X)$ of the linearized conjugacy operator $\mathfrak{c}$. -/
theorem linearizedConjugacyOp_tangent_kernel {m M : ℕ} {F₀ : Vec M → Vec M}
    {e₀ : Torus2Pi m → Vec M} {ω : Vec m} (he₀ : ContDiff ℝ 2 (torusLift e₀))
    (hF₀ : Differentiable ℝ F₀) (hconj : IsSemiConjugate e₀ ω F₀)
    {X : Torus2Pi m → Vec m} (hX : Differentiable ℝ (torusLift X)) (φ : Torus2Pi m) :
    linearizedConjugacyOp F₀ e₀ ω (fun ψ ↦ torusDeriv e₀ ψ (X ψ))
      (fun ψ ↦ -torusDirDeriv ω X ψ) φ = 0 := by
  have hlift : torusLift (torusDeriv e₀) = fderiv ℝ (torusLift e₀) :=
    funext fun x ↦ torusDeriv_torusCoe e₀ x
  have hder : Differentiable ℝ (torusLift (torusDeriv e₀)) := by
    rw [hlift]
    exact ((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1)).1 (he₀.of_le le_rfl)).2.2.differentiable
      one_ne_zero
  have hprod := congrFun (torusDirDeriv_clm_apply ω hder hX) φ
  have hsec : torusDirDeriv ω (torusDeriv e₀) φ = torusSecondDeriv e₀ φ ω := by
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    rw [torusDirDeriv_torusCoe ω (hder x), hlift, torusSecondDeriv_torusCoe]
  rw [linearizedConjugacyOp_apply, hprod, hsec,
    torusSecondDeriv_eq_fderiv_torusDeriv he₀ hF₀ hconj φ (X φ), map_neg]
  abel

end Papers.arxiv_2306_03320

end
