module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2311_15746.NonholonomicEulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Generalized Nonholonomic Hamiltonian Equations and Legendre Duality

Coordinate-based formalization of generalized nonholonomic Hamiltonian equations on
$\mathcal{D}^* \cong \mathbb{R}^{m + k + m}$, restricted velocity-Hessian injectivity,
fiberwise quadratic Legendre inversion, and the repaired Hamiltonian reduction theorem.

## Main declarations

- `IsNonholonomicHamiltonOn`, `qPart`, `pPart`, `joinQP`, `IsNonholonomicHamiltonAutoOn`,
  `velHessianRestricted`, `grad_restrictedLagrangian_strictMono_of_posDef`,
  `grad_restrictedLagrangian_injective_of_posDef`,
  `momentumForm_frameVector_injective_of_posDef`, `existsUnique_legendre_quadratic`,
  `legendreHamiltonian`, `partialDeriv_legendreHamiltonian`,
  `frameDeriv_legendreHamiltonian_general`, `frameDeriv_legendreHamiltonian`,
  `isLagrangeDalembertSolvedOn_iff_isNonholonomicHamiltonOn`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`,
Section 2):
- Proposition 2.2 and Eq. (2.8): `IsNonholonomicHamiltonOn`,
  `grad_restrictedLagrangian_injective_of_posDef`, `existsUnique_legendre_quadratic`,
  `legendreHamiltonian`, repaired in `isLagrangeDalembertSolvedOn_iff_isNonholonomicHamiltonOn`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 2),
Proposition 2.2 (Eq. (2.8)) omits the hypothesis
$\partial L / \partial \dot{q}^{m+j} = 0$. When $\partial L / \partial \dot{q}^{m+j} \neq 0$,
differentiating the Legendre transform along $X_i$ picks up the matching mismatch in $X_i H + X_i L$
(`frameDeriv_legendreHamiltonian_general`). The equivalence holds under
$\forall x\, v\, t\, j,\; \partial L / \partial \dot{q}^{m+j} = 0$
(`isLagrangeDalembertSolvedOn_iff_isNonholonomicHamiltonOn`).
-/

public section

namespace Papers.arxiv_2311_15746

open PaperLib

namespace Nonholonomic

open scoped Matrix Topology

private lemma castAdd_ne_natAdd {m k : ℕ} (i : Fin m) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd m j := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private lemma partialDeriv_eq_deriv_single {n : ℕ} {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) (r : Fin n) :
    Dynamics.partialDeriv r g x =
      deriv (fun τ : ℝ ↦ g (x + τ • (Pi.single r (1 : ℝ) : Fin n → ℝ))) 0 := by
  let e : Fin n → ℝ := Pi.single r (1 : ℝ)
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e) := by simpa using hg.hasFDerivAt
  have hc : HasDerivAt (fun τ : ℝ ↦ g (x + τ • e)) (fderiv ℝ g x e) 0 :=
    hg'.comp_hasDerivAt 0 hline
  rw [Dynamics.partialDeriv_apply, ← hc.deriv]


/-! ### Generalized Hamiltonian equations, Hessian sufficiency, and Legendre duality -/

section GeneralizedHamiltonian

/-- Generalized Hamiltonian equations (Eq. (2.8)) for $H(q, p, t)$ on $\mathcal{D}^*$. -/
def IsNonholonomicHamiltonOn {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (H : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + k) → ℝ) (p : ℝ → Fin m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    (∀ i : Fin m, HasDerivAt (fun τ ↦ q τ (Fin.castAdd k i))
      (Dynamics.partialDeriv i (fun u ↦ H (q t) u t) (p t)) t) ∧
    (∀ i : Fin m, HasDerivAt (fun τ ↦ p τ i)
      (-frameDeriv f (fun x ↦ H x (p t) t) (q t) i) t) ∧
    (∀ j : Fin k, HasDerivAt (fun τ ↦ q τ (Fin.natAdd m j))
      (∑ i : Fin m, f (q t) j i * Dynamics.partialDeriv i (fun u ↦ H (q t) u t) (p t)) t)

theorem isNonholonomicHamiltonOn_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (H : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + k) → ℝ) (p : ℝ → Fin m → ℝ) (s : Set ℝ) :
    IsNonholonomicHamiltonOn f H q p s =
      (∀ t ∈ s,
        (∀ i : Fin m, HasDerivAt (fun τ ↦ q τ (Fin.castAdd k i))
          (Dynamics.partialDeriv i (fun u ↦ H (q t) u t) (p t)) t) ∧
        (∀ i : Fin m, HasDerivAt (fun τ ↦ p τ i)
          (-frameDeriv f (fun x ↦ H x (p t) t) (q t) i) t) ∧
        (∀ j : Fin k, HasDerivAt (fun τ ↦ q τ (Fin.natAdd m j))
          (∑ i : Fin m, f (q t) j i * Dynamics.partialDeriv i (fun u ↦ H (q t) u t) (p t)) t)) :=
  by rfl

@[grind =] theorem isNonholonomicHamiltonOn_iff {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (H : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + k) → ℝ) (p : ℝ → Fin m → ℝ) (s : Set ℝ) :
    IsNonholonomicHamiltonOn f H q p s ↔
      ∀ t ∈ s,
        (∀ i : Fin m, HasDerivAt (fun τ ↦ q τ (Fin.castAdd k i))
          (Dynamics.partialDeriv i (fun u ↦ H (q t) u t) (p t)) t) ∧
        (∀ i : Fin m, HasDerivAt (fun τ ↦ p τ i)
          (-frameDeriv f (fun x ↦ H x (p t) t) (q t) i) t) ∧
        (∀ j : Fin k, HasDerivAt (fun τ ↦ q τ (Fin.natAdd m j))
          (∑ i : Fin m, f (q t) j i * Dynamics.partialDeriv i (fun u ↦ H (q t) u t) (p t)) t) :=
  by rfl

/-- Solutions of `IsNonholonomicHamiltonOn` are differentiable in `q` and satisfy the
nonholonomic velocity constraints. -/
theorem IsNonholonomicHamiltonOn.differentiableAt_and_isConstrainedVelocity {m k : ℕ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ}
    {H : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin (m + k) → ℝ} {p : ℝ → Fin m → ℝ} {s : Set ℝ} {t : ℝ}
    (hH : IsNonholonomicHamiltonOn f H q p s) (ht : t ∈ s) :
    DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) := by
  obtain ⟨hqi, _, hqj⟩ := hH t ht
  have hpi : HasDerivAt q
      (Fin.addCases (fun i ↦ Dynamics.partialDeriv i (fun u ↦ H (q t) u t) (p t))
        (fun j ↦ ∑ i : Fin m, f (q t) j i *
          Dynamics.partialDeriv i (fun u ↦ H (q t) u t) (p t))) t := by
    rw [hasDerivAt_pi]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) <;> [simpa using hqi i; simpa using hqj j]
  refine ⟨hpi.differentiableAt, (isConstrainedVelocity_iff f (q t) (deriv q t)).mpr fun j ↦ ?_⟩
  simp [congrFun hpi.deriv]

/-- Position projection `q : Fin (m + k) → ℝ` of phase coordinates `qp : Fin (m + k + m) → ℝ`. -/
def qPart {m k : ℕ} (qp : Fin (m + k + m) → ℝ) : Fin (m + k) → ℝ := fun r ↦ qp (Fin.castAdd m r)

theorem qPart_def {m k : ℕ} (qp : Fin (m + k + m) → ℝ) :
    qPart qp = fun r ↦ qp (Fin.castAdd m r) := by rfl

@[simp, grind =] theorem qPart_apply {m k : ℕ} (qp : Fin (m + k + m) → ℝ) (r : Fin (m + k)) :
    qPart qp r = qp (Fin.castAdd m r) := by rfl

/-- Momentum projection `p : Fin m → ℝ` of phase coordinates `qp : Fin (m + k + m) → ℝ`. -/
def pPart {m k : ℕ} (qp : Fin (m + k + m) → ℝ) : Fin m → ℝ := fun i ↦ qp (Fin.natAdd (m + k) i)

theorem pPart_def {m k : ℕ} (qp : Fin (m + k + m) → ℝ) :
    pPart qp = fun i ↦ qp (Fin.natAdd (m + k) i) := by rfl

@[simp, grind =] theorem pPart_apply {m k : ℕ} (qp : Fin (m + k + m) → ℝ) (i : Fin m) :
    pPart qp i = qp (Fin.natAdd (m + k) i) := by rfl

/-- Join position `q : Fin (m + k) → ℝ` and momentum `p : Fin m → ℝ` into phase-space
coordinates on $\mathcal{D}^* \cong \mathbb{R}^{m + k + m}$. -/
def joinQP {m k : ℕ} (q : Fin (m + k) → ℝ) (p : Fin m → ℝ) : Fin (m + k + m) → ℝ := Fin.addCases q p

theorem joinQP_def {m k : ℕ} (q : Fin (m + k) → ℝ) (p : Fin m → ℝ) :
    joinQP q p = Fin.addCases q p := by rfl

@[simp, grind =] theorem joinQP_apply {m k : ℕ} (q : Fin (m + k) → ℝ) (p : Fin m → ℝ)
    (r : Fin (m + k + m)) : joinQP q p r = Fin.addCases (motive := fun _ ↦ ℝ) q p r := by rfl

@[simp] theorem qPart_joinQP {m k : ℕ} (q : Fin (m + k) → ℝ) (p : Fin m → ℝ) :
    qPart (joinQP q p) = q := by ext r; simp

@[simp] theorem pPart_joinQP {m k : ℕ} (q : Fin (m + k) → ℝ) (p : Fin m → ℝ) :
    pPart (joinQP q p) = p := by ext i; simp

@[simp] theorem joinQP_qPart_pPart {m k : ℕ} (qp : Fin (m + k + m) → ℝ) :
    joinQP (qPart qp) (pPart qp) = qp := by
  ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;> simp

/-- Autonomous generalized Hamiltonian equations on $\mathcal{D}^*$ (`Fin (m + k + m) → ℝ`). -/
def IsNonholonomicHamiltonAutoOn {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (H : (Fin (m + k + m) → ℝ) → ℝ) (qp : ℝ → Fin (m + k + m) → ℝ) (s : Set ℝ) : Prop :=
  IsNonholonomicHamiltonOn f (fun q p _ ↦ H (joinQP q p))
    (fun τ ↦ qPart (qp τ)) (fun τ ↦ pPart (qp τ)) s

theorem isNonholonomicHamiltonAutoOn_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (H : (Fin (m + k + m) → ℝ) → ℝ) (qp : ℝ → Fin (m + k + m) → ℝ) (s : Set ℝ) :
    IsNonholonomicHamiltonAutoOn f H qp s = IsNonholonomicHamiltonOn f (fun q p _ ↦ H (joinQP q p))
      (fun τ ↦ qPart (qp τ)) (fun τ ↦ pPart (qp τ)) s := by rfl

@[grind =] theorem isNonholonomicHamiltonAutoOn_iff {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (H : (Fin (m + k + m) → ℝ) → ℝ)
    (qp : ℝ → Fin (m + k + m) → ℝ) (s : Set ℝ) :
    IsNonholonomicHamiltonAutoOn f H qp s ↔ IsNonholonomicHamiltonOn f (fun q p _ ↦ H (joinQP q p))
      (fun τ ↦ qPart (qp τ)) (fun τ ↦ pPart (qp τ)) s := by rfl

/-- Velocity Hessian matrix of $L|_{\mathcal{D}}(q, v_{\mathcal{D}}, t)$ with entries
$\frac{\partial^2 L_{\mathcal{D}}}{\partial v_{\mathcal{D}}^i \partial v_{\mathcal{D}}^j}$. -/
noncomputable def velHessianRestricted {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ)
    (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    Dynamics.partialDeriv i (Dynamics.partialDeriv j (fun w ↦ restrictedLagrangian L f q w t)) vD

theorem velHessianRestricted_def {m k : ℕ} (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ)
    (t : ℝ) : velHessianRestricted L f q vD t = Matrix.of fun i j ↦
      Dynamics.partialDeriv i
        (Dynamics.partialDeriv j (fun w ↦ restrictedLagrangian L f q w t)) vD := by rfl

@[simp, grind =] theorem velHessianRestricted_apply {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ)
    (t : ℝ) (i j : Fin m) : velHessianRestricted L f q vD t i j =
      Dynamics.partialDeriv i
        (Dynamics.partialDeriv j (fun w ↦ restrictedLagrangian L f q w t)) vD := by rfl

/-- If the velocity Hessian of $L|_{\mathcal{D}}$ is everywhere positive definite, then
$v_{\mathcal{D}} \mapsto \nabla_{v_{\mathcal{D}}} L_{\mathcal{D}}$ is strictly monotone. -/
theorem grad_restrictedLagrangian_strictMono_of_posDef {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {q : Fin (m + k) → ℝ} {t : ℝ}
    (hg : ContDiff ℝ 2 (fun w ↦ restrictedLagrangian L f q w t))
    (hpos : ∀ w : Fin m → ℝ, (velHessianRestricted L f q w t).PosDef)
    {u w : Fin m → ℝ} (huw : u ≠ w) :
    0 < dotProduct (w - u)
      (Dynamics.grad (fun z ↦ restrictedLagrangian L f q z t) w -
        Dynamics.grad (fun z ↦ restrictedLagrangian L f q z t) u) := by
  let g : (Fin m → ℝ) → ℝ := fun z ↦ restrictedLagrangian L f q z t
  let h : Fin m → ℝ := w - u
  have hne : h ≠ 0 := sub_ne_zero.mpr huw.symm
  let φ : ℝ → ℝ := fun s ↦ dotProduct h (Dynamics.grad g (u + s • h))
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ (dotProduct h ((velHessianRestricted L f q (u + s • h) t).mulVec h)) s := by
    intro s
    have hterm : ∀ i : Fin m,
        HasDerivAt (fun τ : ℝ ↦ h i * Dynamics.partialDeriv i g (u + τ • h))
          (h i * ∑ j : Fin m, velHessianRestricted L f q (u + s • h) t i j * h j) s := by
      intro i
      have hline : HasDerivAt (fun τ : ℝ ↦ u + τ • h) h s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_add u
      have hcomp := (Dynamics.differentiable_partialDeriv hg i (u + s • h)).hasFDerivAt
        |>.comp_hasDerivAt s hline
      have heval : fderiv ℝ (Dynamics.partialDeriv i g) (u + s • h) h =
          ∑ j : Fin m, velHessianRestricted L f q (u + s • h) t i j * h j := by
        rw [Dynamics.fderiv_apply_eq_dotProduct_grad, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Dynamics.grad_apply, velHessianRestricted_apply,
          Dynamics.partialDeriv_comm hg.contDiffAt i j]
      rw [heval] at hcomp; exact hcomp.const_mul (h i)
    simpa only [φ, dotProduct, Dynamics.grad_apply, Matrix.mulVec] using
      HasDerivAt.fun_sum fun i _ ↦ hterm i
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ
    (fun s ↦ dotProduct h ((velHessianRestricted L f q (u + s • h) t).mulVec h))
    zero_lt_one (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hφ_deriv s)
  have hpos_c : 0 < dotProduct h ((velHessianRestricted L f q (u + c • h) t).mulVec h) := by
    simpa [star_trivial] using (hpos (u + c • h)).dotProduct_mulVec_pos hne
  have hdiff_val : φ 1 - φ 0 = dotProduct h (Dynamics.grad g w - Dynamics.grad g u) := by
    have hu1 : u + (1 : ℝ) • h = w := by dsimp [h]; rw [one_smul, add_sub_cancel]
    have hu0 : u + (0 : ℝ) • h = u := by rw [zero_smul, add_zero]
    simp only [φ, hu1, hu0, dotProduct_sub]
  rw [sub_zero, div_one, hdiff_val] at hc; linarith

/-- Positive definiteness of the velocity Hessian on $\mathcal{D}$ implies injectivity of the
Legendre velocity-to-momentum map. -/
theorem grad_restrictedLagrangian_injective_of_posDef {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {q : Fin (m + k) → ℝ} {t : ℝ}
    (hg : ContDiff ℝ 2 (fun w ↦ restrictedLagrangian L f q w t))
    (hpos : ∀ w : Fin m → ℝ, (velHessianRestricted L f q w t).PosDef) :
    Function.Injective (fun w ↦ Dynamics.grad (fun z ↦ restrictedLagrangian L f q z t) w) := by
  intro u w huw; dsimp only at huw; by_contra hne
  have hlt := grad_restrictedLagrangian_strictMono_of_posDef hg hpos hne
  rw [huw, sub_self, dotProduct_zero] at hlt; exact lt_irrefl 0 hlt

/-- Positive definiteness of `velHessianRestricted` implies injectivity of
$v_{\mathcal{D}} \mapsto (i \mapsto P\langle X_i \rangle)$. -/
theorem momentumForm_frameVector_injective_of_posDef {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {q : Fin (m + k) → ℝ} {t : ℝ}
    (hL : ∀ w : Fin m → ℝ, DifferentiableAt ℝ (fun u ↦ L q u t) (distVelocity f q w))
    (hg : ContDiff ℝ 2 (fun w ↦ restrictedLagrangian L f q w t))
    (hpos : ∀ w : Fin m → ℝ, (velHessianRestricted L f q w t).PosDef) :
    Function.Injective
      (fun w (i : Fin m) ↦ momentumForm L q (distVelocity f q w) t (frameVector f i q)) := by
  have heq : (fun w (i : Fin m) ↦ momentumForm L q (distVelocity f q w) t (frameVector f i q)) =
      fun w ↦ Dynamics.grad (fun z ↦ restrictedLagrangian L f q z t) w := funext fun w ↦ funext
    fun i ↦ (partialDeriv_restrictedLagrangian (hL w) i).symm
  rw [heq]; exact grad_restrictedLagrangian_injective_of_posDef hg hpos

private lemma partialDeriv_quadratic {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) (b v : Fin m → ℝ) (c : ℝ) (i : Fin m) :
    Dynamics.partialDeriv i
      (fun w ↦ (1 / 2 : ℝ) * dotProduct w (G.mulVec w) + dotProduct b w + c) v =
      G.mulVec v i + b i := by
  let e : Fin m → ℝ := Pi.single i (1 : ℝ)
  have hsymm : ∀ r l : Fin m, G l r = G r l := fun r l ↦ by
    simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hG r) l
  have hcoord : ∀ r : Fin m, Differentiable ℝ (fun w : Fin m → ℝ ↦ w r) :=
    fun r ↦ differentiable_apply r
  have hdiff : DifferentiableAt ℝ
      (fun w ↦ (1 / 2 : ℝ) * dotProduct w (G.mulVec w) + dotProduct b w + c) v := by
    have hq : DifferentiableAt ℝ (fun w ↦ ∑ r : Fin m, w r * ∑ l : Fin m, G r l * w l) v :=
      DifferentiableAt.fun_sum fun r _ ↦ (hcoord r v).fun_mul
        (DifferentiableAt.fun_sum fun l _ ↦ (hcoord l v).const_mul (G r l))
    simpa only [dotProduct, Matrix.mulVec] using ((hq.const_mul (1 / 2 : ℝ)).fun_add
      (DifferentiableAt.fun_sum fun r _ ↦ (hcoord r v).const_mul (b r))).fun_add
      (differentiableAt_const c)
  have hcoord_line : ∀ r : Fin m, HasDerivAt (fun τ : ℝ ↦ (v + τ • e) r) (e r) 0 := fun r ↦ by
    have heq : (fun τ : ℝ ↦ (v + τ • e) r) = fun τ ↦ v r + τ * e r := funext fun τ ↦ by simp
    rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e r)).const_add (v r)
  have hmul_line : ∀ r : Fin m, HasDerivAt (fun τ : ℝ ↦ G.mulVec (v + τ • e) r) (G r i) 0 :=
    fun r ↦ by
      have hsum := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        (hcoord_line l).const_mul (G r l)
      have hval : (∑ l : Fin m, G r l * e l) = G r i := by simp [e, Pi.single_apply, eq_comm]
      simpa only [Matrix.mulVec, dotProduct, hval] using hsum
  have hquad_line :
      HasDerivAt (fun τ : ℝ ↦ dotProduct (v + τ • e) (G.mulVec (v + τ • e)))
        (2 * G.mulVec v i) 0 := by
    have hterm := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
      (hcoord_line r).fun_mul (hmul_line r)
    have hval : (∑ r : Fin m, (e r * G.mulVec (v + (0 : ℝ) • e) r + (v + (0 : ℝ) • e) r * G r i)) =
        2 * G.mulVec v i := by
      simp only [zero_smul, add_zero, Finset.sum_add_distrib, e, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hcomm : (∑ r : Fin m, v r * G r i) = G.mulVec v i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hsymm r i, mul_comm]
      rw [hcomm]; ring
    simpa only [dotProduct, hval] using hterm
  have hlin_line : HasDerivAt (fun τ : ℝ ↦ dotProduct b (v + τ • e)) (b i) 0 := by
    have hsum := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ (hcoord_line r).const_mul (b r)
    have hval : (∑ r : Fin m, b r * e r) = b i := by simp [e, Pi.single_apply, eq_comm]
    simpa only [dotProduct, hval] using hsum
  have htot := ((hquad_line.const_mul (1 / 2 : ℝ)).fun_add hlin_line).fun_add
    (hasDerivAt_const 0 c)
  have hval : (1 / 2 : ℝ) * (2 * G.mulVec v i) + b i + 0 = G.mulVec v i + b i := by ring
  rw [hval] at htot; rw [partialDeriv_eq_deriv_single hdiff i]; exact htot.deriv

/-- Existence and uniqueness of the Legendre velocity inversion for any fiber-quadratic Lagrangian
on $\mathcal{D}$ with positive-definite metric matrix `G`. -/
theorem existsUnique_legendre_quadratic {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (b p : Fin m → ℝ) (c : ℝ) :
    ∃! vD : Fin m → ℝ,
      Dynamics.grad
        (fun w ↦ (1 / 2 : ℝ) * dotProduct w (G.mulVec w) + dotProduct b w + c) vD = p := by
  have hgrad : ∀ v : Fin m → ℝ,
      Dynamics.grad
        (fun w ↦ (1 / 2 : ℝ) * dotProduct w (G.mulVec w) + dotProduct b w + c) v =
        G.mulVec v + b := fun v ↦ funext fun i ↦ by
    rw [Dynamics.grad_apply]; exact partialDeriv_quadratic hG.1 b v c i
  have hdet : IsUnit G.det := hG.det_pos.ne'.isUnit
  refine ⟨G⁻¹.mulVec (p - b), ?_, ?_⟩
  · dsimp only; rw [hgrad, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet,
      Matrix.one_mulVec, sub_add_cancel]
  · intro v hv; rw [hgrad] at hv
    have hmul : G.mulVec v = p - b := eq_sub_of_add_eq hv
    calc v = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (G⁻¹ * G).mulVec v := by rw [Matrix.nonsing_inv_mul G hdet]
      _ = G⁻¹.mulVec (G.mulVec v) := (Matrix.mulVec_mulVec v G⁻¹ G).symm
      _ = G⁻¹.mulVec (p - b) := by rw [hmul]

/-- Generalized Hamiltonian on $\mathcal{D}^*$ obtained by Legendre transform with velocity
inversion map `vD`:
$H(q, p, t) = p \cdot v_{\mathcal{D}} - L_{\mathcal{D}}(q, v_{\mathcal{D}}, t)$. -/
def legendreHamiltonian {m k : ℕ} (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (vD : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (p : Fin m → ℝ) (t : ℝ) : ℝ :=
  dotProduct p (vD q p t) - restrictedLagrangian L f q (vD q p t) t

theorem legendreHamiltonian_def {m k : ℕ} (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (vD : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (p : Fin m → ℝ) (t : ℝ) : legendreHamiltonian L f vD q p t =
      dotProduct p (vD q p t) - restrictedLagrangian L f q (vD q p t) t := by rfl

@[simp, grind =] theorem legendreHamiltonian_apply {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (vD : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (p : Fin m → ℝ) (t : ℝ) : legendreHamiltonian L f vD q p t =
      dotProduct p (vD q p t) - L q (distVelocity f q (vD q p t)) t := by
  rw [legendreHamiltonian_def, restrictedLagrangian_def]

/-- Momentum partial derivative of the generalized Legendre Hamiltonian:
$\frac{\partial H}{\partial p_i}(q, p, t) = v_{\mathcal{D}}^i(q, p, t)$. -/
theorem partialDeriv_legendreHamiltonian {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ}
    {vD : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ}
    {q : Fin (m + k) → ℝ} {p : Fin m → ℝ} {t : ℝ}
    (hvD : DifferentiableAt ℝ (fun u ↦ vD q u t) p)
    (hL : DifferentiableAt ℝ (fun w ↦ L q w t) (distVelocity f q (vD q p t)))
    (hinv : ∀ r : Fin m,
      momentumForm L q (distVelocity f q (vD q p t)) t (frameVector f r q) = p r)
    (i : Fin m) :
    Dynamics.partialDeriv i (fun u ↦ legendreHamiltonian L f vD q u t) p = vD q p t i := by
  have hvD_comp : ∀ r : Fin m, DifferentiableAt ℝ (fun u ↦ vD q u t r) p :=
    differentiableAt_pi.mp hvD
  have h1 : DifferentiableAt ℝ (fun u ↦ dotProduct u (vD q u t)) p :=
    DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_apply r p).fun_mul (hvD_comp r)
  have hres : DifferentiableAt ℝ (fun w ↦ restrictedLagrangian L f q w t) (vD q p t) := by
    rw [show (fun w ↦ restrictedLagrangian L f q w t) = (fun w ↦ L q w t) ∘ distVelocity f q from
      funext fun w ↦ restrictedLagrangian_def L f q w t]
    exact hL.comp (vD q p t) (hasFDerivAt_distVelocity f q (vD q p t)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun u ↦ restrictedLagrangian L f q (vD q u t) t) p := by
    simpa [Function.comp_def] using hres.comp p hvD
  have hfn : (fun u ↦ legendreHamiltonian L f vD q u t) =
      fun u ↦ dotProduct u (vD q u t) - restrictedLagrangian L f q (vD q u t) t :=
    funext fun u ↦ legendreHamiltonian_def L f vD q u t
  rw [hfn, Dynamics.partialDeriv_sub i h1 h2]
  have hd1 : Dynamics.partialDeriv i (fun u ↦ dotProduct u (vD q u t)) p =
      vD q p t i + ∑ r : Fin m, p r * Dynamics.partialDeriv i (fun u ↦ vD q u t r) p := by
    change Dynamics.partialDeriv i (fun u ↦ ∑ r : Fin m, u r * vD q u t r) p = _
    rw [Dynamics.partialDeriv_finset_sum Finset.univ i
      fun r _ ↦ (differentiableAt_apply r p).fun_mul (hvD_comp r)]
    have hterm : ∀ r : Fin m, Dynamics.partialDeriv i (fun u ↦ u r * vD q u t r) p =
        (if i = r then vD q p t r else 0) +
          p r * Dynamics.partialDeriv i (fun u ↦ vD q u t r) p := fun r ↦ by
      rw [Dynamics.partialDeriv_mul i (differentiableAt_apply r p) (hvD_comp r)]
      by_cases hir : i = r
      · subst hir; simp only [Dynamics.partialDeriv_coord_self, one_mul, ite_true]
      · simp only [Dynamics.partialDeriv_coord_of_ne hir, zero_mul, hir, ite_false]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hd2 : Dynamics.partialDeriv i (fun u ↦ restrictedLagrangian L f q (vD q u t) t) p =
      ∑ r : Fin m, p r * Dynamics.partialDeriv i (fun u ↦ vD q u t r) p := by
    have hcomp := Dynamics.partialDeriv_comp_vec (g := fun w ↦ restrictedLagrangian L f q w t)
      (φ := fun u ↦ vD q u t) hres hvD i
    simpa only [Function.comp_def, partialDeriv_restrictedLagrangian hL, hinv] using hcomp
  rw [hd1, hd2, add_sub_cancel_right]

/-- General frame-derivative formula for `legendreHamiltonian` along $X_i(q)$, including the
explicit dependent-velocity correction term. -/
theorem frameDeriv_legendreHamiltonian_general {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ}
    {vD : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ}
    {q : Fin (m + k) → ℝ} {p : Fin m → ℝ} {t : ℝ}
    (hvD : DifferentiableAt ℝ (fun x ↦ vD x p t) q)
    (hf : ∀ j : Fin k, ∀ r : Fin m, DifferentiableAt ℝ (fun x ↦ f x j r) q)
    (hL : DifferentiableAt ℝ (fun z : (Fin (m + k) → ℝ) × (Fin (m + k) → ℝ) ↦ L z.1 z.2 t)
      (q, distVelocity f q (vD q p t)))
    (hinv : ∀ r : Fin m,
      momentumForm L q (distVelocity f q (vD q p t)) t (frameVector f r q) = p r)
    (i : Fin m) :
    frameDeriv f (fun x ↦ legendreHamiltonian L f vD x p t) q i =
      -frameDeriv f (fun x ↦ L x (distVelocity f q (vD q p t)) t) q i -
        ∑ j : Fin k,
          Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L q u t) (distVelocity f q (vD q p t)) *
            ∑ r : Fin m, vD q p t r * frameDeriv f (fun x ↦ f x j r) q i := by
  let v := frameVector f i q
  let γ : ℝ → Fin (m + k) → ℝ := fun τ ↦ q + τ • v
  let v₀ : Fin (m + k) → ℝ := distVelocity f q (vD q p t)
  let L₂ : (Fin (m + k) → ℝ) × (Fin (m + k) → ℝ) → ℝ := fun z ↦ L z.1 z.2 t
  let dvD : Fin m → ℝ := fun r ↦ frameDeriv f (fun x ↦ vD x p t r) q i
  let dfj : Fin k → ℝ := fun j ↦ ∑ r : Fin m, vD q p t r * frameDeriv f (fun x ↦ f x j r) q i
  let w : Fin (m + k) → ℝ := (∑ r : Fin m, dvD r • frameVector f r q) +
    ∑ j : Fin k, dfj j • Pi.single (Fin.natAdd m j) 1
  have hvD_comp : ∀ r : Fin m, DifferentiableAt ℝ (fun x ↦ vD x p t r) q :=
    differentiableAt_pi.mp hvD
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hγ0 : γ 0 = q := by simp [γ]
  have hvD_line : ∀ r : Fin m, HasDerivAt (fun τ ↦ vD (γ τ) p t r) (dvD r) 0 := fun r ↦ by
    have hr : HasFDerivAt (fun x ↦ vD x p t r) (fderiv ℝ (fun x ↦ vD x p t r) q) (γ 0) := by
      rw [hγ0]; exact (hvD_comp r).hasFDerivAt
    simpa only [dvD, frameDeriv_apply, Function.comp_def] using hr.comp_hasDerivAt 0 hγ
  have hf_line : ∀ j : Fin k, ∀ r : Fin m,
      HasDerivAt (fun τ ↦ f (γ τ) j r) (frameDeriv f (fun x ↦ f x j r) q i) 0 := fun j r ↦ by
    have hr : HasFDerivAt (fun x ↦ f x j r) (fderiv ℝ (fun x ↦ f x j r) q) (γ 0) := by
      rw [hγ0]; exact (hf j r).hasFDerivAt
    simpa only [frameDeriv_apply, Function.comp_def] using hr.comp_hasDerivAt 0 hγ
  have hw : HasDerivAt (fun τ ↦ distVelocity f (γ τ) (vD (γ τ) p t)) w 0 := by
    rw [hasDerivAt_pi]; refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_)
    · have hcast : (fun τ ↦ distVelocity f (γ τ) (vD (γ τ) p t) (Fin.castAdd k r)) =
          fun τ ↦ vD (γ τ) p t r := funext fun τ ↦ distVelocity_castAdd _ _ _ _
      have hw_r : w (Fin.castAdd k r) = dvD r := by
        simp [w, Finset.sum_apply, (castAdd_ne_natAdd _ _).symm, eq_comm]
      rw [hcast, hw_r]; exact hvD_line r
    · have hnat : (fun τ ↦ distVelocity f (γ τ) (vD (γ τ) p t) (Fin.natAdd m j)) =
          fun τ ↦ ∑ r : Fin m, f (γ τ) j r * vD (γ τ) p t r := funext fun τ ↦
        distVelocity_natAdd _ _ _ _
      have hsum := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
        (hf_line j r).fun_mul (hvD_line r)
      have hw_j : w (Fin.natAdd m j) =
          ∑ r : Fin m, (frameDeriv f (fun x ↦ f x j r) q i * vD q p t r + f q j r * dvD r) := by
        simp only [w, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          frameVector_natAdd, Pi.single_apply, Fin.natAdd_inj, mul_ite, mul_one, mul_zero,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dfj]
        rw [add_comm]; congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [hnat, hw_j]; simpa [γ] using hsum
  have hL_γ : HasFDerivAt L₂ (fderiv ℝ L₂ (q, v₀))
      (γ 0, distVelocity f (γ 0) (vD (γ 0) p t)) := by rw [hγ0]; exact hL.hasFDerivAt
  have hL_line : HasDerivAt (fun τ ↦ L (γ τ) (distVelocity f (γ τ) (vD (γ τ) p t)) t)
      (fderiv ℝ L₂ (q, v₀) (v, w)) 0 := by exact hL_γ.comp_hasDerivAt 0 (hγ.prodMk hw)
  have hp_line : HasDerivAt (fun τ ↦ dotProduct p (vD (γ τ) p t)) (∑ r : Fin m, p r * dvD r) 0 :=
    HasDerivAt.fun_sum fun r _ ↦ (hvD_line r).const_mul (p r)
  have hH_line := hp_line.fun_sub hL_line
  have hH_diff : DifferentiableAt ℝ (fun x ↦ legendreHamiltonian L f vD x p t) q := by
    have h1 : DifferentiableAt ℝ (fun x ↦ dotProduct p (vD x p t)) q :=
      DifferentiableAt.fun_sum fun r _ ↦ (hvD_comp r).const_mul (p r)
    have hdist_diff : DifferentiableAt ℝ (fun x ↦ distVelocity f x (vD x p t)) q := by
      rw [differentiableAt_pi]; refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_)
      · simpa [distVelocity_castAdd] using hvD_comp r
      · have hfn : (fun x ↦ distVelocity f x (vD x p t) (Fin.natAdd m j)) =
            fun x ↦ ∑ r : Fin m, f x j r * vD x p t r := funext fun x ↦
          distVelocity_natAdd f x (vD x p t) j
        rw [hfn]; exact DifferentiableAt.fun_sum fun r _ ↦ (hf j r).fun_mul (hvD_comp r)
    have hLx : DifferentiableAt ℝ (fun x ↦ L x (distVelocity f x (vD x p t)) t) q := by
      simpa [Function.comp_def] using hL.comp q (differentiableAt_id.prodMk hdist_diff)
    simpa only [legendreHamiltonian_def, restrictedLagrangian_def] using h1.fun_sub hLx
  have hH_comp : HasDerivAt (fun τ ↦ legendreHamiltonian L f vD (γ τ) p t)
      (frameDeriv f (fun x ↦ legendreHamiltonian L f vD x p t) q i) 0 := by
    have hH_γ : HasFDerivAt (fun x ↦ legendreHamiltonian L f vD x p t)
        (fderiv ℝ (fun x ↦ legendreHamiltonian L f vD x p t) q) (γ 0) := by
      rw [hγ0]; exact hH_diff.hasFDerivAt
    simpa only [frameDeriv_apply, Function.comp_def] using hH_γ.comp_hasDerivAt 0 hγ
  have hLx : fderiv ℝ L₂ (q, v₀) (v, 0) = frameDeriv f (fun x ↦ L x v₀ t) q i := by
    have hmap : HasFDerivAt (fun x : Fin (m + k) → ℝ ↦ (x, v₀))
        ((ContinuousLinearMap.id ℝ (Fin (m + k) → ℝ)).prod (0 : (Fin (m + k) → ℝ) →L[ℝ] _)) q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const v₀ q)
    have hx := (hL.hasFDerivAt.comp q hmap).fderiv
    change fderiv ℝ (fun x ↦ L x v₀ t) q = _ at hx
    simpa [L₂, frameDeriv_apply, ContinuousLinearMap.comp_apply] using
      (congrArg (fun M ↦ M v) hx).symm
  have hLv : fderiv ℝ L₂ (q, v₀) (0, w) = momentumForm L q v₀ t w := by
    have hmap : HasFDerivAt (fun u : Fin (m + k) → ℝ ↦ (q, u))
        ((0 : (Fin (m + k) → ℝ) →L[ℝ] _).prod (ContinuousLinearMap.id ℝ (Fin (m + k) → ℝ))) v₀ :=
      (hasFDerivAt_const q v₀).prodMk (hasFDerivAt_id v₀)
    have hv := (hL.hasFDerivAt.comp v₀ hmap).fderiv
    change fderiv ℝ (fun u ↦ L q u t) v₀ = _ at hv
    simpa [L₂, momentumForm_eq_fderiv, ContinuousLinearMap.comp_apply] using
      (congrArg (fun M ↦ M w) hv).symm
  have hsplit : (v, w) = (v, 0) + (0, w) := by ext <;> simp
  have heval : fderiv ℝ L₂ (q, v₀) (v, w) =
      frameDeriv f (fun x ↦ L x v₀ t) q i + (∑ r : Fin m, p r * dvD r) +
        ∑ j : Fin k, Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L q u t) v₀ * dfj j := by
    rw [hsplit, map_add, hLx, hLv]
    simp only [w, map_add, map_sum, map_smul, smul_eq_mul, hinv, momentumForm_single, v₀]
    have hc1 : (∑ r : Fin m, dvD r * p r) = ∑ r : Fin m, p r * dvD r :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hc2 : (∑ j : Fin k, dfj j * Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L q u t) v₀) =
        ∑ j : Fin k, Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L q u t) v₀ * dfj j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hc1, hc2, add_assoc]
  have hH_line' : HasDerivAt (fun τ ↦ legendreHamiltonian L f vD (γ τ) p t)
      (∑ r : Fin m, p r * dvD r - fderiv ℝ L₂ (q, v₀) (v, w)) 0 := by
    simpa only [legendreHamiltonian_def, restrictedLagrangian_def] using hH_line
  have heq := hH_comp.unique hH_line'; rw [heval] at heq; rw [heq]; simp only [dfj, v₀]; ring

/-- When $\partial L / \partial \dot{q}^{m+j} = 0$, the Legendre Hamiltonian satisfies
$X_i H = -X_i L$. -/
theorem frameDeriv_legendreHamiltonian {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ}
    {vD : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ}
    {q : Fin (m + k) → ℝ} {p : Fin m → ℝ} {t : ℝ}
    (hvD : DifferentiableAt ℝ (fun x ↦ vD x p t) q)
    (hf : ∀ j : Fin k, ∀ r : Fin m, DifferentiableAt ℝ (fun x ↦ f x j r) q)
    (hL : DifferentiableAt ℝ (fun z : (Fin (m + k) → ℝ) × (Fin (m + k) → ℝ) ↦ L z.1 z.2 t)
      (q, distVelocity f q (vD q p t)))
    (hinv : ∀ r : Fin m,
      momentumForm L q (distVelocity f q (vD q p t)) t (frameVector f r q) = p r)
    (hdep : ∀ j : Fin k,
      Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L q u t) (distVelocity f q (vD q p t)) = 0)
    (i : Fin m) :
    frameDeriv f (fun x ↦ legendreHamiltonian L f vD x p t) q i =
      -frameDeriv f (fun x ↦ L x (distVelocity f q (vD q p t)) t) q i := by
  rw [frameDeriv_legendreHamiltonian_general hvD hf hL hinv i]
  simp only [hdep, zero_mul, Finset.sum_const_zero, sub_zero]

/-- Repaired Proposition 2.2: on an open time domain `s`, when
$\partial L / \partial \dot{q}^{m+j} = 0$ and `vD` inverts the fiberwise Legendre map
$v_{\mathcal{D}} \mapsto (P\langle X_i \rangle)_i$, solved Lagrange--d'Alembert equations with
$p_i = P\langle X_i \rangle$ are equivalent to
`IsNonholonomicHamiltonOn f (legendreHamiltonian L f vD) q p s`. -/
theorem isLagrangeDalembertSolvedOn_iff_isNonholonomicHamiltonOn {m k : ℕ}
    {L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ}
    {vD : (Fin (m + k) → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ}
    {q : ℝ → Fin (m + k) → ℝ} {p : ℝ → Fin m → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hdep : ∀ x v t (j : Fin k),
      Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L x u t) v = 0)
    (hf : ∀ t ∈ s, ∀ j : Fin k, ∀ r : Fin m, DifferentiableAt ℝ (fun x ↦ f x j r) (q t))
    (hL : ∀ t ∈ s,
      DifferentiableAt ℝ (fun z : (Fin (m + k) → ℝ) × (Fin (m + k) → ℝ) ↦ L z.1 z.2 t)
        (q t, distVelocity f (q t) (vD (q t) (p t) t)))
    (hvD_q : ∀ t ∈ s, DifferentiableAt ℝ (fun x ↦ vD x (p t) t) (q t))
    (hvD_p : ∀ t ∈ s, DifferentiableAt ℝ (fun u ↦ vD (q t) u t) (p t))
    (hright : ∀ t ∈ s, ∀ r : Fin m,
      momentumForm L (q t) (distVelocity f (q t) (vD (q t) (p t) t)) t (frameVector f r (q t)) =
        p t r)
    (hleft : ∀ t ∈ s, ∀ w : Fin m → ℝ,
      vD (q t) (fun r ↦ momentumForm L (q t) (distVelocity f (q t) w) t (frameVector f r (q t))) t =
        w) :
    ((∃ lam, IsLagrangeDalembertSolvedOn L f lam q s) ∧
        ∀ t ∈ s, ∀ i : Fin m,
          p t i = momentumForm L (q t) (deriv q t) t (frameVector f i (q t))) ↔
      IsNonholonomicHamiltonOn f (legendreHamiltonian L f vD) q p s := by
  have hLv : ∀ t ∈ s,
      DifferentiableAt ℝ (fun w ↦ L (q t) w t) (distVelocity f (q t) (vD (q t) (p t) t)) :=
    fun t ht ↦ (hL t ht).comp (distVelocity f (q t) (vD (q t) (p t) t))
      ((differentiableAt_const (q t)).prodMk differentiableAt_id)
  have hdH_p : ∀ t ∈ s, ∀ i : Fin m,
      Dynamics.partialDeriv i (fun u ↦ legendreHamiltonian L f vD (q t) u t) (p t) =
        vD (q t) (p t) t i := fun t ht i ↦
    partialDeriv_legendreHamiltonian (hvD_p t ht) (hLv t ht) (hright t ht) i
  have hdH_q : ∀ t ∈ s, ∀ i : Fin m,
      frameDeriv f (fun x ↦ legendreHamiltonian L f vD x (p t) t) (q t) i =
        -frameDeriv f (fun x ↦ L x (distVelocity f (q t) (vD (q t) (p t) t)) t) (q t) i :=
    fun t ht i ↦ frameDeriv_legendreHamiltonian (hvD_q t ht) (hf t ht) (hL t ht) (hright t ht)
      (fun j ↦ hdep (q t) (distVelocity f (q t) (vD (q t) (p t) t)) t j) i
  rw [isLagrangeDalembertSolvedOn_iff_eqEulerLagrange hdep, isGeneralizedEulerLagrangeOn_iff]
  constructor
  · rintro ⟨hEL, hp⟩ t ht
    obtain ⟨hqt, hcon, hframe⟩ := hEL t ht
    have hv_eq : distVelocity f (q t) (vD (q t) (p t) t) = deriv q t := by
      have hp_eq : p t = fun r ↦
          momentumForm L (q t) (distVelocity f (q t) (fun l ↦ deriv q t (Fin.castAdd k l))) t
            (frameVector f r (q t)) := funext fun r ↦ by
        rw [hp t ht r, distVelocity_eq_self_of_isConstrainedVelocity hcon]
      rw [hp_eq, hleft t ht, distVelocity_eq_self_of_isConstrainedVelocity hcon]
    have hcomp_q : ∀ r : Fin (m + k), HasDerivAt (fun τ ↦ q τ r) (deriv q t r) t := fun r ↦
      (hasDerivAt_pi.mp hqt.hasDerivAt) r
    have hcast : ∀ i : Fin m, vD (q t) (p t) t i = deriv q t (Fin.castAdd k i) := fun i ↦ by
      simpa [distVelocity_castAdd] using congrFun hv_eq (Fin.castAdd k i)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hdH_p t ht i, hcast i]; exact hcomp_q (Fin.castAdd k i)
    · rw [hdH_q t ht i, hv_eq, neg_neg]
      exact (hframe i).congr_of_eventuallyEq ((hs.eventually_mem ht).mono fun τ hτ ↦ hp τ hτ i)
    · simp_rw [hdH_p t ht, hcast, ← (isConstrainedVelocity_iff _ _ _).mp hcon j]
      exact hcomp_q (Fin.natAdd m j)
  · intro hHam
    have hvel : ∀ t ∈ s, distVelocity f (q t) (vD (q t) (p t) t) = deriv q t := fun t ht ↦ by
      obtain ⟨hqt, hcon⟩ := hHam.differentiableAt_and_isConstrainedVelocity ht
      have hcast : vD (q t) (p t) t = fun i ↦ deriv q t (Fin.castAdd k i) := funext fun i ↦ by
        have hi := ((hasDerivAt_pi.mp hqt.hasDerivAt) (Fin.castAdd k i)).unique ((hHam t ht).1 i)
        rw [← hdH_p t ht i, ← hi]
      rw [hcast, distVelocity_eq_self_of_isConstrainedVelocity hcon]
    have hp : ∀ t ∈ s, ∀ i : Fin m,
        p t i = momentumForm L (q t) (deriv q t) t (frameVector f i (q t)) := fun t ht i ↦ by
      rw [← hvel t ht, hright t ht i]
    refine ⟨fun t ht ↦ ?_, hp⟩
    obtain ⟨hqt, hcon⟩ := hHam.differentiableAt_and_isConstrainedVelocity ht
    refine ⟨hqt, hcon, fun i ↦ ?_⟩
    have hderiv_p := (hHam t ht).2.1 i
    rw [hdH_q t ht i, hvel t ht, neg_neg] at hderiv_p
    exact hderiv_p.congr_of_eventuallyEq ((hs.eventually_mem ht).mono fun τ hτ ↦ (hp τ hτ i).symm)

end GeneralizedHamiltonian

end Nonholonomic

end Papers.arxiv_2311_15746
