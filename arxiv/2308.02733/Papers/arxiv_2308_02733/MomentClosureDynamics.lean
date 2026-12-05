module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2308_02733.MomentTensorAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Variable-Moment Fluid Closures: Collective Hamiltonians and Hydrodynamic PDEs

This module formalizes the collective Hamiltonians $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$,
functional derivatives, centered evolution equations, and exact hydrodynamic PDE equivalences for
truncation orders $m_0 = 0, 1, 2$ from J. W. Burby, *"Variable-moment fluid closures with
Hamiltonian structure"* (`arXiv:2308.02733v1`). All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».spatialPartial`, `Papers.«arxiv-2308.02733».spatialDiv`,
  `Papers.«arxiv-2308.02733».tensorDiv2`, `Papers.«arxiv-2308.02733».tensorDiv3`,
  `Papers.«arxiv-2308.02733».timePartial`: spatial partial derivatives, divergences, and time
  derivatives on configuration space $Q = \mathbb{R}^N$.
* `Papers.«arxiv-2308.02733».HoldsDensityHierarchyEq`,
  `Papers.«arxiv-2308.02733».HoldsMomentumHierarchyEq`,
  `Papers.«arxiv-2308.02733».HoldsMomentumFluxHierarchyEq`:
  first three Vlasov-Poisson fluid moment hierarchy equations.
* `Papers.«arxiv-2308.02733».m0_continuity_eq`, `Papers.«arxiv-2308.02733».m0_euler_momentum_eq`:
  equivalence of the $m_0 = 0$ centered evolution equations with cold irrotational Euler-Poisson
  hydrodynamics.
* `Papers.«arxiv-2308.02733».m1_hydrodynamic_density_eq`,
  `Papers.«arxiv-2308.02733».m1_hydrodynamic_momentum_eq`:
  closed 2-moment hydrodynamic hierarchy for $m_0 = 1$.
* `Papers.«arxiv-2308.02733».m2_hydrodynamic_density_eq`,
  `Papers.«arxiv-2308.02733».m2_hydrodynamic_momentum_eq`,
  `Papers.«arxiv-2308.02733».m2_hydrodynamic_momentum_flux_eq`:
  closed 3-moment hydrodynamic hierarchy for $m_0 = 2$ with third-moment closure $\mathcal{T}$.

## Source correspondence

* Section 1, lines 59–65: First three moment hierarchy equations `\eqref{density_eqn}`,
  `\eqref{momentum_eqn}`, `\eqref{momentum_flux_eqn}`.
* Section 5, lines 513–594: Collective Hamiltonians $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$,
  functional derivatives, centered equations of motion, and transformation to non-centered fluid
  moments `\eqref{2o_one}`–`\eqref{2o_four}` with degree-3 closure $\mathcal{T}$.
-/

@[expose] public section

namespace Papers.arxiv_2308_02733

/-! ### Collective Hamiltonians and Hydrodynamic PDE Equivalence for $m_0 = 0, 1, 2$ -/

/-- Spatial partial derivative $\partial_{q^i} f(q)$ on configuration space $Q = \mathbb{R}^N$. -/
noncomputable def spatialPartial {N : ℕ} (i : Fin N)
    (f : (Fin N → ℝ) → ℝ) (q : Fin N → ℝ) : ℝ :=
  fderiv ℝ f q (Pi.single i 1)

/-- Spatial gradient $\nabla f(q) \in \mathbb{R}^N$ of a scalar field $f$ at $q \in Q$. -/
noncomputable def spatialGrad {N : ℕ} (f : (Fin N → ℝ) → ℝ) (q : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ spatialPartial i f q

/-- Spatial divergence $\nabla \cdot \bm{u}(q) = \sum_{i=1}^N \partial_{q^i} u_i(q)$. -/
noncomputable def spatialDiv {N : ℕ} (u : VecField N) (q : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, spatialPartial i (u i) q

/-- Rank-2 tensor divergence $(\nabla \cdot \mathbb{S})_i(q) =
\sum_{j=1}^N \partial_{q^j} S_{ji}(q)$. -/
noncomputable def tensorDiv2 {N : ℕ} (S : MatField N) (q : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ ∑ j : Fin N, spatialPartial j (fun x ↦ S j i x) q

/-- Rank-3 tensor divergence $(\nabla \cdot \mathcal{T})_{ij}(q) =
\sum_{k=1}^N \partial_{q^k} \mathcal{T}_{kij}(q)$. -/
noncomputable def tensorDiv3 {N : ℕ} (T : Rank3Field N) (q : Fin N → ℝ) :
    Fin N → Fin N → ℝ :=
  fun i j ↦ ∑ k : Fin N, spatialPartial k (fun x ↦ T k i j x) q

/-- Time partial derivative $\partial_t f(t, q)$. -/
noncomputable def timePartial {α : Type*} (f : ℝ → α → ℝ) (t : ℝ) (q : α) : ℝ :=
  deriv (fun s ↦ f s q) t

@[simp]
theorem spatialPartial_const {N : ℕ} (i : Fin N) (c : ℝ) (q : Fin N → ℝ) :
    spatialPartial i (fun _ ↦ c) q = 0 := by
  simp [spatialPartial]

theorem spatialPartial_add {N : ℕ} (i : Fin N) {f g : (Fin N → ℝ) → ℝ} {q : Fin N → ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    spatialPartial i (fun x ↦ f x + g x) q = spatialPartial i f q + spatialPartial i g q := by
  simp only [spatialPartial]
  change fderiv ℝ (f + g) q (Pi.single i 1) = _
  rw [fderiv_add hf hg, add_apply]

theorem spatialPartial_sub {N : ℕ} (i : Fin N) {f g : (Fin N → ℝ) → ℝ} {q : Fin N → ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    spatialPartial i (fun x ↦ f x - g x) q = spatialPartial i f q - spatialPartial i g q := by
  simp only [spatialPartial]
  change fderiv ℝ (f - g) q (Pi.single i 1) = _
  rw [fderiv_sub hf hg, sub_apply]

theorem spatialPartial_const_mul {N : ℕ} (i : Fin N) (c : ℝ) {f : (Fin N → ℝ) → ℝ}
    {q : Fin N → ℝ} (hf : DifferentiableAt ℝ f q) :
    spatialPartial i (fun x ↦ c * f x) q = c * spatialPartial i f q := by
  simp only [spatialPartial]
  rw [fderiv_const_mul hf, smul_apply, smul_eq_mul]

theorem spatialPartial_mul {N : ℕ} (i : Fin N) {f g : (Fin N → ℝ) → ℝ} {q : Fin N → ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    spatialPartial i (fun x ↦ f x * g x) q =
      spatialPartial i f q * g q + f q * spatialPartial i g q := by
  simp only [spatialPartial]
  change fderiv ℝ (f * g) q (Pi.single i 1) = _
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem spatialPartial_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (i : Fin N)
    {f : ι → (Fin N → ℝ) → ℝ} {q : Fin N → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) q) :
    spatialPartial i (fun x ↦ ∑ a ∈ s, f a x) q = ∑ a ∈ s, spatialPartial i (f a) q := by
  simp only [spatialPartial]
  rw [fderiv_fun_sum hf, sum_apply]

@[simp]
theorem timePartial_const {α : Type*} (c : ℝ) (t : ℝ) (q : α) :
    timePartial (fun _ _ ↦ c) t q = 0 := by
  simp [timePartial]

theorem timePartial_add {α : Type*} {f g : ℝ → α → ℝ} {t : ℝ} {q : α}
    (hf : DifferentiableAt ℝ (fun s ↦ f s q) t)
    (hg : DifferentiableAt ℝ (fun s ↦ g s q) t) :
    timePartial (fun s x ↦ f s x + g s x) t q = timePartial f t q + timePartial g t q := by
  simp only [timePartial]
  exact deriv_add hf hg

theorem timePartial_sub {α : Type*} {f g : ℝ → α → ℝ} {t : ℝ} {q : α}
    (hf : DifferentiableAt ℝ (fun s ↦ f s q) t)
    (hg : DifferentiableAt ℝ (fun s ↦ g s q) t) :
    timePartial (fun s x ↦ f s x - g s x) t q = timePartial f t q - timePartial g t q := by
  simp only [timePartial]
  exact deriv_sub hf hg

theorem timePartial_const_mul {α : Type*} (c : ℝ) {f : ℝ → α → ℝ} {t : ℝ} {q : α}
    (hf : DifferentiableAt ℝ (fun s ↦ f s q) t) :
    timePartial (fun s x ↦ c * f s x) t q = c * timePartial f t q := by
  simp only [timePartial]
  exact deriv_const_mul c hf

theorem timePartial_mul {α : Type*} {f g : ℝ → α → ℝ} {t : ℝ} {q : α}
    (hf : DifferentiableAt ℝ (fun s ↦ f s q) t)
    (hg : DifferentiableAt ℝ (fun s ↦ g s q) t) :
    timePartial (fun s x ↦ f s x * g s x) t q =
      timePartial f t q * g t q + f t q * timePartial g t q := by
  simp only [timePartial]
  exact deriv_mul hf hg

/-- Schwarz symmetry of mixed spatial partial derivatives $\partial_{q^i}\partial_{q^j} g =
\partial_{q^j}\partial_{q^i} g$ for any $C^2$ scalar field $g$. -/
theorem spatialPartial_comm {N : ℕ} {g : (Fin N → ℝ) → ℝ} {q : Fin N → ℝ}
    (hg : ContDiffAt ℝ 2 g q) (i j : Fin N) :
    spatialPartial i (spatialPartial j g) q = spatialPartial j (spatialPartial i g) q := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) q :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have happly (a b : Fin N) :
      spatialPartial a (spatialPartial b g) q =
        fderiv ℝ (fderiv ℝ g) q (Pi.single a 1) (Pi.single b 1) := by
    let L : ((Fin N → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)
    have hL : HasFDerivAt (fun x ↦ L (fderiv ℝ g x)) (L.comp (fderiv ℝ (fderiv ℝ g) q)) q :=
      L.hasFDerivAt.comp q hdiff.hasFDerivAt
    change fderiv ℝ (fun x ↦ L (fderiv ℝ g x)) q (Pi.single a 1) = _
    rw [hL.fderiv]
    rfl
  rw [happly i j, happly j i]
  exact (hg.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- Degree-0 Vlasov-Poisson fluid moment hierarchy equation Eq. `\eqref{density_eqn}` (line 61):
$\partial_t n + m^{-1} \nabla \cdot \bm{P} = 0$. -/
def HoldsDensityHierarchyEq {N : ℕ} (m : ℝ)
    (n : ℝ → ScalarField N) (P : ℝ → VecField N) : Prop :=
  ∀ t q, timePartial n t q + m⁻¹ * spatialDiv (P t) q = 0

/-- Degree-1 Vlasov-Poisson fluid moment hierarchy equation Eq. `\eqref{momentum_eqn}` (line 62):
$\partial_t \bm{P} + m^{-1} \nabla \cdot \mathbb{S} = -e n \nabla V$. -/
def HoldsMomentumHierarchyEq {N : ℕ} (m e : ℝ)
    (n V : ℝ → ScalarField N) (P : ℝ → VecField N) (S : ℝ → MatField N) : Prop :=
  ∀ t i q,
    timePartial (fun s x ↦ P s i x) t q + m⁻¹ * tensorDiv2 (S t) q i =
      -e * n t q * spatialPartial i (V t) q

/-- Degree-2 Vlasov-Poisson fluid moment hierarchy equation Eq. `\eqref{momentum_flux_eqn}`
(line 63): $\partial_t \mathbb{S} + m^{-1} \nabla \cdot \mathcal{T} =
-e (\nabla V \bm{P} + \bm{P} \nabla V)$. -/
def HoldsMomentumFluxHierarchyEq {N : ℕ} (m e : ℝ)
    (V : ℝ → ScalarField N) (P : ℝ → VecField N)
    (S : ℝ → MatField N) (T : ℝ → Rank3Field N) : Prop :=
  ∀ t i j q,
    timePartial (fun s x ↦ S s i j x) t q + m⁻¹ * tensorDiv3 (T t) q i j =
      -e * (spatialPartial i (V t) q * P t j q + P t i q * spatialPartial j (V t) q)

/-- Collective Hamiltonian integrand $\mathcal{H}_0(\psi, n)$ for $m_0 = 0$ (line 521):
$\frac{1}{2m} |\nabla\psi|^2 n + \frac{1}{2} e \hat{V}(n) n$. -/
noncomputable def hamiltonianDensity0 {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (q : Fin N → ℝ) : ℝ :=
  (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) * n q +
    (1 / 2) * e * Vhat n q * n q

/-- Functional derivative $\frac{\delta \mathcal{H}_0}{\delta \psi} =
-m^{-1} \nabla \cdot (n \nabla\psi)$ for $m_0 = 0$ (line 525). -/
noncomputable def functionalDerivPsi0 {N : ℕ} (m : ℝ)
    (ψ n : ScalarField N) (q : Fin N → ℝ) : ℝ :=
  -m⁻¹ * spatialDiv (fun i x ↦ n x * spatialPartial i ψ x) q

/-- Functional derivative $\frac{\delta \mathcal{H}_0}{\delta n} =
\frac{1}{2m} |\nabla\psi|^2 + e \hat{V}(n)$ for $m_0 = 0$ (line 525). -/
noncomputable def functionalDerivN0 {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (q : Fin N → ℝ) : ℝ :=
  (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q

/-- Pointwise integration-by-parts variational identity for $\mathcal{H}_0$: the first variation of
the collective Hamiltonian integrand decomposes into the functional derivatives
$\frac{\delta \mathcal{H}_0}{\delta \psi}$ and $\frac{\delta \mathcal{H}_0}{\delta n}$ plus an
exact divergence $m^{-1} \nabla \cdot (n \,\delta\psi\, \nabla\psi)$. -/
theorem hamiltonianDensity0_variation_ibp {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n δψ δn : ScalarField N) (q : Fin N → ℝ)
    (hn : DifferentiableAt ℝ n q) (hδψ : DifferentiableAt ℝ δψ q)
    (hψ : ∀ i, DifferentiableAt ℝ (spatialPartial i ψ) q) :
    m⁻¹ * (∑ i : Fin N, n q * spatialPartial i ψ q * spatialPartial i δψ q) +
        ((1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q) * δn q =
      functionalDerivPsi0 m ψ n q * δψ q +
        functionalDerivN0 m e Vhat ψ n q * δn q +
        m⁻¹ * spatialDiv (fun i x ↦ (n x * spatialPartial i ψ x) * δψ x) q := by
  unfold functionalDerivPsi0 functionalDerivN0 spatialDiv
  have hdiv :
      (∑ i : Fin N, spatialPartial i (fun x ↦ (n x * spatialPartial i ψ x) * δψ x) q) =
        ∑ i : Fin N,
          (spatialPartial i (fun x ↦ n x * spatialPartial i ψ x) q * δψ q +
            n q * spatialPartial i ψ q * spatialPartial i δψ q) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spatialPartial_mul i (hn.fun_mul (hψ i)) hδψ, mul_assoc]
  rw [hdiv, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- For $m_0 = 0$, the density PDE $\partial_t n = m^{-1} \nabla \cdot (n \nabla\psi)$
(line 529) with velocity $\bm{v} = -m^{-1} \nabla\psi$ implies the continuity equation
$\partial_t n + \nabla \cdot (n \bm{v}) = 0$ (line 534). -/
theorem m0_continuity_eq {N : ℕ} (m : ℝ) (ψ n : ℝ → ScalarField N) (v : ℝ → VecField N)
    (t : ℝ) (q : Fin N → ℝ)
    (hv : ∀ i x, v t i x = -m⁻¹ * spatialPartial i (ψ t) x)
    (hn_diff : DifferentiableAt ℝ (n t) q)
    (hψ_diff : ∀ i, DifferentiableAt ℝ (spatialPartial i (ψ t)) q)
    (hn_eq : timePartial n t q = m⁻¹ * spatialDiv (fun i x ↦ n t x * spatialPartial i (ψ t) x) q) :
    timePartial n t q + spatialDiv (fun i x ↦ n t x * v t i x) q = 0 := by
  rw [hn_eq]
  unfold spatialDiv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  convert Finset.sum_const_zero with i _
  have hfun : (fun x ↦ n t x * v t i x) = fun x ↦ -m⁻¹ * (n t x * spatialPartial i (ψ t) x) := by
    funext x
    rw [hv i x]
    ring
  change m⁻¹ * spatialPartial i (fun x ↦ n t x * spatialPartial i (ψ t) x) q +
    spatialPartial i (fun x ↦ n t x * v t i x) q = 0
  rw [hfun, spatialPartial_const_mul i (-m⁻¹) (hn_diff.fun_mul (hψ_diff i))]
  ring

/-- The Hamilton-Jacobi phase equation $\partial_t \psi = \frac{1}{2m} |\nabla\psi|^2 + e \hat{V}$
(lines 530, 549, 572) with velocity $\bm{v} = -m^{-1} \nabla\psi$ and $m \ne 0$ implies the
convective velocity equation $\partial_t \bm{v} + \bm{v} \cdot \nabla \bm{v} =
-\frac{e}{m} \nabla \hat{V}$ (lines 534, 577). -/
theorem convective_velocity_eq_of_psi_eq {N : ℕ} (m e : ℝ) (hm : m ≠ 0)
    (ψ V : ℝ → ScalarField N) (v : ℝ → VecField N) (t : ℝ) (i : Fin N) (q : Fin N → ℝ)
    (hv : ∀ s k x, v s k x = -m⁻¹ * spatialPartial k (ψ s) x)
    (hψ_diff : ∀ k, DifferentiableAt ℝ (spatialPartial k (ψ t)) q)
    (hV_diff : DifferentiableAt ℝ (V t) q)
    (hψ_t_diff : DifferentiableAt ℝ (fun s ↦ spatialPartial i (ψ s) q) t)
    (h_comm_t : spatialPartial i (fun x ↦ timePartial ψ t x) q =
      timePartial (fun s x ↦ spatialPartial i (ψ s) x) t q)
    (h_comm_x : ∀ j, spatialPartial i (spatialPartial j (ψ t)) q =
      spatialPartial j (spatialPartial i (ψ t)) q)
    (hψ_eq : ∀ x, timePartial ψ t x =
      (1 / (2 * m)) * (∑ j : Fin N, (spatialPartial j (ψ t) x) ^ 2) + e * V t x) :
    timePartial (fun s x ↦ v s i x) t q +
        ∑ j : Fin N, v t j q * spatialPartial j (v t i) q =
      -(e / m) * spatialPartial i (V t) q := by
  have hvt : timePartial (fun s x ↦ v s i x) t q = -m⁻¹ * spatialPartial i (timePartial ψ t) q := by
    have hfun : (fun s x ↦ v s i x) = fun s x ↦ -m⁻¹ * spatialPartial i (ψ s) x := by
      funext s x
      exact hv s i x
    rw [hfun, timePartial_const_mul (-m⁻¹) hψ_t_diff, ← h_comm_t]
  have h_rhs :
      spatialPartial i (timePartial ψ t) q =
        m⁻¹ * (∑ j : Fin N,
          spatialPartial j (ψ t) q * spatialPartial j (spatialPartial i (ψ t)) q) +
          e * spatialPartial i (V t) q := by
    have hfun : timePartial ψ t =
        fun x ↦ (1 / (2 * m)) * (∑ j : Fin N, (spatialPartial j (ψ t) x) ^ 2) + e * V t x :=
      funext hψ_eq
    rw [hfun]
    have hsum_diff : DifferentiableAt ℝ (fun x ↦ ∑ j : Fin N, (spatialPartial j (ψ t) x) ^ 2) q :=
      DifferentiableAt.fun_sum fun j _ ↦ (hψ_diff j).fun_pow 2
    rw [spatialPartial_add i (hsum_diff.const_mul (1 / (2 * m))) (hV_diff.const_mul e),
      spatialPartial_const_mul i (1 / (2 * m)) hsum_diff,
      spatialPartial_const_mul i e hV_diff,
      spatialPartial_finset_sum Finset.univ i (fun j _ ↦ (hψ_diff j).fun_pow 2)]
    congr 1
    have h_sq (j : Fin N) :
        spatialPartial i (fun x ↦ (spatialPartial j (ψ t) x) ^ 2) q =
          2 * (spatialPartial j (ψ t) q * spatialPartial j (spatialPartial i (ψ t)) q) := by
      have hpow : (fun x ↦ (spatialPartial j (ψ t) x) ^ 2) =
          fun x ↦ spatialPartial j (ψ t) x * spatialPartial j (ψ t) x := by
        funext x
        ring
      rw [hpow, spatialPartial_mul i (hψ_diff j) (hψ_diff j), h_comm_x j]
      ring
    simp_rw [h_sq, ← Finset.mul_sum]
    ring
  have hvx (j : Fin N) :
      spatialPartial j (v t i) q = -m⁻¹ * spatialPartial j (spatialPartial i (ψ t)) q := by
    have hfun : v t i = fun x ↦ -m⁻¹ * spatialPartial i (ψ t) x := funext (hv t i)
    rw [hfun, spatialPartial_const_mul j (-m⁻¹) (hψ_diff i)]
  rw [hvt, h_rhs]
  simp_rw [hvx, hv t _ q]
  have h_sum :
      (∑ j : Fin N,
        -m⁻¹ * spatialPartial j (ψ t) q * (-m⁻¹ * spatialPartial j (spatialPartial i (ψ t)) q)) =
      (m⁻¹) ^ 2 *
        ∑ j : Fin N, spatialPartial j (ψ t) q * spatialPartial j (spatialPartial i (ψ t)) q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_sum]
  field_simp [hm]
  ring

/-- For $m_0 = 0$, the continuity equation $\partial_t n + \nabla \cdot (n \bm{v}) = 0$ and the
convective velocity equation $\partial_t \bm{v} + \bm{v} \cdot \nabla \bm{v} =
-\frac{e}{m} \nabla \hat{V}$ imply the conservative cold Euler momentum equation
$\partial_t(m n \bm{v}) + \nabla \cdot (m n \bm{v} \bm{v}) = -e n \nabla \hat{V}$ (line 534). -/
theorem m0_euler_momentum_eq {N : ℕ} (m e : ℝ)
    (n V : ℝ → ScalarField N) (v : ℝ → VecField N) (t : ℝ) (i : Fin N) (q : Fin N → ℝ)
    (hn_t : DifferentiableAt ℝ (fun s ↦ n s q) t)
    (hv_t : DifferentiableAt ℝ (fun s ↦ v s i q) t)
    (hn_x : DifferentiableAt ℝ (n t) q)
    (hv_x : ∀ j, DifferentiableAt ℝ (v t j) q)
    (h_cont : timePartial n t q + spatialDiv (fun j x ↦ n t x * v t j x) q = 0)
    (h_conv : timePartial (fun s x ↦ v s i x) t q +
      ∑ j : Fin N, v t j q * spatialPartial j (v t i) q =
        -(e / m) * spatialPartial i (V t) q)
    (hm : m ≠ 0) :
    timePartial (fun s x ↦ m * (n s x * v s i x)) t q +
        ∑ j : Fin N, spatialPartial j (fun x ↦ m * ((n t x * v t j x) * v t i x)) q =
      -e * n t q * spatialPartial i (V t) q := by
  rw [timePartial_const_mul m (f := fun s x ↦ n s x * v s i x) (hn_t.fun_mul hv_t),
    timePartial_mul (f := n) (g := fun s x ↦ v s i x) hn_t hv_t]
  have h_div :
      (∑ j : Fin N, spatialPartial j (fun x ↦ m * ((n t x * v t j x) * v t i x)) q) =
        m * (spatialDiv (fun j x ↦ n t x * v t j x) q * v t i q +
          n t q * ∑ j : Fin N, v t j q * spatialPartial j (v t i) q) := by
    unfold spatialDiv
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [spatialPartial_const_mul j m ((hn_x.fun_mul (hv_x j)).fun_mul (hv_x i)),
      spatialPartial_mul j (hn_x.fun_mul (hv_x j)) (hv_x i)]
    ring
  rw [h_div]
  have h1 : timePartial n t q + spatialDiv (fun j x ↦ n t x * v t j x) q = 0 := h_cont
  have h2 : m * (timePartial (fun s x ↦ v s i x) t q +
      ∑ j : Fin N, v t j q * spatialPartial j (v t i) q) =
      -e * spatialPartial i (V t) q := by
    rw [h_conv]
    field_simp [hm]
  linear_combination (m * v t i q) * h1 + n t q * h2

/-- Collective Hamiltonian integrand $\mathcal{H}_1(\psi, n, \bm{P}_0)$ for $m_0 = 1$ (line 540):
$\frac{1}{2mn}|\bm{P}_0 - n \nabla\psi|^2 - \frac{1}{2mn}|\bm{P}_0|^2 +
\frac{1}{2} e \hat{V}(n) n$. -/
noncomputable def hamiltonianDensity1 {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (P₀ : VecField N)
    (q : Fin N → ℝ) : ℝ :=
  (1 / (2 * m * n q)) * (∑ i : Fin N, (P₀ i q - n q * spatialPartial i ψ q) ^ 2) -
    (1 / (2 * m * n q)) * (∑ i : Fin N, (P₀ i q) ^ 2) +
    (1 / 2) * e * Vhat n q * n q

/-- Pointwise algebraic simplification of the $m_0 = 1$ collective Hamiltonian integrand for
$n(q) \ne 0$: $\frac{1}{2mn}|\bm{P}_0 - n \nabla\psi|^2 - \frac{1}{2mn}|\bm{P}_0|^2 =
-\frac{1}{m} \bm{P}_0 \cdot \nabla\psi + \frac{1}{2m} n |\nabla\psi|^2$. -/
theorem hamiltonianDensity1_eq_simplified {N : ℕ} (m e : ℝ) (hm : m ≠ 0)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (P₀ : VecField N)
    (q : Fin N → ℝ) (hn : n q ≠ 0) :
    hamiltonianDensity1 m e Vhat ψ n P₀ q =
      -m⁻¹ * (∑ i : Fin N, P₀ i q * spatialPartial i ψ q) +
        (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) * n q +
        (1 / 2) * e * Vhat n q * n q := by
  unfold hamiltonianDensity1
  have h_sum :
      (∑ i : Fin N, (P₀ i q - n q * spatialPartial i ψ q) ^ 2) -
        (∑ i : Fin N, (P₀ i q) ^ 2) =
      -2 * n q * (∑ i : Fin N, P₀ i q * spatialPartial i ψ q) +
        (n q) ^ 2 * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← mul_sub, h_sum]
  field_simp [hm, hn]

/-- Functional derivative $\frac{\delta \mathcal{H}_1}{\delta \psi} =
m^{-1} \nabla \cdot (\bm{P}_0 - n \nabla\psi)$ for $m_0 = 1$ (line 544). -/
noncomputable def functionalDerivPsi1 {N : ℕ} (m : ℝ)
    (ψ n : ScalarField N) (P₀ : VecField N) (q : Fin N → ℝ) : ℝ :=
  m⁻¹ * spatialDiv (fun i x ↦ P₀ i x - n x * spatialPartial i ψ x) q

/-- Functional derivative $\frac{\delta \mathcal{H}_1}{\delta n} =
\frac{1}{2m} |\nabla\psi|^2 + e \hat{V}(n)$ for $m_0 = 1$ (line 544). -/
noncomputable def functionalDerivN1 {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (q : Fin N → ℝ) : ℝ :=
  (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q

/-- Functional derivative $\frac{\delta \mathcal{H}_1}{\delta \bm{P}_0} = -m^{-1} \nabla\psi$ for
$m_0 = 1$ (line 544). -/
noncomputable def functionalDerivP01 {N : ℕ} (m : ℝ)
    (ψ : ScalarField N) (i : Fin N) (q : Fin N → ℝ) : ℝ :=
  -m⁻¹ * spatialPartial i ψ q

/-- Normalized $m_0 = 1$ momentum flux closure $\mathbb{S}$ (line 554):
$\mathbb{S}_{ij} = -m^{-1} (\partial_i\psi) P_{0,j} - m^{-1} P_{0,i} (\partial_j\psi) +
m^{-1} n (\partial_i\psi)(\partial_j\psi)$. -/
noncomputable def m1MomentumFluxClosure {N : ℕ} (m : ℝ)
    (ψ n : ScalarField N) (P₀ : VecField N) : MatField N :=
  fun i j q ↦
    -m⁻¹ * spatialPartial i ψ q * P₀ j q -
      m⁻¹ * P₀ i q * spatialPartial j ψ q +
      m⁻¹ * n q * spatialPartial i ψ q * spatialPartial j ψ q

/-- For $m_0 = 1$, the density PDE $\partial_t n = -m^{-1} \nabla \cdot (\bm{P}_0 - n \nabla\psi)$
(line 548) with $\bm{P} = \bm{P}_0 - n \nabla\psi$ (line 552) implies
$\partial_t(m n) + \nabla \cdot \bm{P} = 0$ (line 558). -/
theorem m1_hydrodynamic_density_eq {N : ℕ} (m : ℝ) (hm : m ≠ 0)
    (ψ n : ℝ → ScalarField N) (P₀ P : ℝ → VecField N) (t : ℝ) (q : Fin N → ℝ)
    (hn_t : DifferentiableAt ℝ (fun s ↦ n s q) t)
    (hP : ∀ i x, P t i x = P₀ t i x - n t x * spatialPartial i (ψ t) x)
    (hn_eq : timePartial n t q =
      -m⁻¹ * spatialDiv (fun i x ↦ P₀ t i x - n t x * spatialPartial i (ψ t) x) q) :
    timePartial (fun s x ↦ m * n s x) t q + spatialDiv (P t) q = 0 := by
  rw [timePartial_const_mul m hn_t, hn_eq]
  have hP_fun : P t = fun i x ↦ P₀ t i x - n t x * spatialPartial i (ψ t) x := by
    funext i x
    exact hP i x
  rw [hP_fun]
  field_simp [hm]
  ring

/-- For $m_0 = 1$, any smooth solution $(\psi, n, \bm{P}_0)$ of the centered equations of motion
(lines 548–550) satisfies the hydrodynamic momentum equation
$\partial_t \bm{P} + \nabla \cdot \mathbb{S} = -e n \nabla \hat{V}(n)$ (line 558), where
$\bm{P} = \bm{P}_0 - n \nabla\psi$ and $\mathbb{S}$ is given by `m1MomentumFluxClosure`. -/
theorem m1_hydrodynamic_momentum_eq {N : ℕ} (m e : ℝ)
    (ψ n V : ℝ → ScalarField N) (P₀ P : ℝ → VecField N) (t : ℝ) (i : Fin N) (q : Fin N → ℝ)
    (hP_def : ∀ s k x, P s k x = P₀ s k x - n s x * spatialPartial k (ψ s) x)
    (hP0_t : DifferentiableAt ℝ (fun s ↦ P₀ s i q) t)
    (hn_t : DifferentiableAt ℝ (fun s ↦ n s q) t)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ spatialPartial i (ψ s) q) t)
    (hn_x : DifferentiableAt ℝ (n t) q)
    (hV_x : DifferentiableAt ℝ (V t) q)
    (hP0_x : ∀ k, DifferentiableAt ℝ (P₀ t k) q)
    (hψ_x : ∀ k, DifferentiableAt ℝ (spatialPartial k (ψ t)) q)
    (h_comm_t : spatialPartial i (timePartial ψ t) q =
      timePartial (fun s x ↦ spatialPartial i (ψ s) x) t q)
    (h_comm_x : ∀ j, spatialPartial i (spatialPartial j (ψ t)) q =
      spatialPartial j (spatialPartial i (ψ t)) q)
    (hn_eq : timePartial n t q =
      -m⁻¹ * spatialDiv (fun j x ↦ P₀ t j x - n t x * spatialPartial j (ψ t) x) q)
    (hψ_eq : ∀ x, timePartial ψ t x =
      (1 / (2 * m)) * (∑ j : Fin N, (spatialPartial j (ψ t) x) ^ 2) + e * V t x)
    (hP0_eq : timePartial (fun s x ↦ P₀ s i x) t q =
      m⁻¹ * (∑ j : Fin N, P₀ t j q * spatialPartial j (spatialPartial i (ψ t)) q) +
        m⁻¹ * (∑ j : Fin N, spatialPartial j (ψ t) q * spatialPartial j (P₀ t i) q) +
        m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j (ψ t)) q) * P₀ t i q) :
    timePartial (fun s x ↦ P s i x) t q +
        tensorDiv2 (m1MomentumFluxClosure m (ψ t) (n t) (P₀ t)) q i =
      -e * n t q * spatialPartial i (V t) q := by
  have hPt :
      timePartial (fun s x ↦ P s i x) t q =
        timePartial (fun s x ↦ P₀ s i x) t q -
          (timePartial n t q * spatialPartial i (ψ t) q +
            n t q * spatialPartial i (timePartial ψ t) q) := by
    have hfun : (fun s x ↦ P s i x) = fun s x ↦ P₀ s i x - n s x * spatialPartial i (ψ s) x := by
      funext s x
      exact hP_def s i x
    rw [hfun, timePartial_sub hP0_t (hn_t.mul hψ_t), timePartial_mul hn_t hψ_t, ← h_comm_t]
  have h_psi_grad :
      spatialPartial i (timePartial ψ t) q =
        m⁻¹ * (∑ j : Fin N,
          spatialPartial j (ψ t) q * spatialPartial j (spatialPartial i (ψ t)) q) +
          e * spatialPartial i (V t) q := by
    have hfun : timePartial ψ t =
        fun x ↦ (1 / (2 * m)) * (∑ j : Fin N, (spatialPartial j (ψ t) x) ^ 2) + e * V t x :=
      funext hψ_eq
    rw [hfun]
    have hsum_diff : DifferentiableAt ℝ (fun x ↦ ∑ j : Fin N, (spatialPartial j (ψ t) x) ^ 2) q :=
      DifferentiableAt.fun_sum fun j _ ↦ (hψ_x j).fun_pow 2
    rw [spatialPartial_add i (hsum_diff.const_mul (1 / (2 * m))) (hV_x.const_mul e),
      spatialPartial_const_mul i (1 / (2 * m)) hsum_diff,
      spatialPartial_const_mul i e hV_x,
      spatialPartial_finset_sum Finset.univ i (fun j _ ↦ (hψ_x j).fun_pow 2)]
    congr 1
    have h_sq (j : Fin N) :
        spatialPartial i (fun x ↦ (spatialPartial j (ψ t) x) ^ 2) q =
          2 * (spatialPartial j (ψ t) q * spatialPartial j (spatialPartial i (ψ t)) q) := by
      have hpow : (fun x ↦ (spatialPartial j (ψ t) x) ^ 2) =
          fun x ↦ spatialPartial j (ψ t) x * spatialPartial j (ψ t) x := by
        funext x
        ring
      rw [hpow, spatialPartial_mul i (hψ_x j) (hψ_x j), h_comm_x j]
      ring
    simp_rw [h_sq, ← Finset.mul_sum]
    ring
  have h_div_n :
      spatialDiv (fun j x ↦ P₀ t j x - n t x * spatialPartial j (ψ t) x) q =
        ∑ j : Fin N,
          (spatialPartial j (P₀ t j) q -
            (spatialPartial j (n t) q * spatialPartial j (ψ t) q +
              n t q * spatialPartial j (spatialPartial j (ψ t)) q)) := by
    unfold spatialDiv
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [spatialPartial_sub j (hP0_x j) (hn_x.fun_mul (hψ_x j)),
      spatialPartial_mul j hn_x (hψ_x j)]
  have h_div_S :
      tensorDiv2 (m1MomentumFluxClosure m (ψ t) (n t) (P₀ t)) q i =
        ∑ j : Fin N,
          ((-m⁻¹ * spatialPartial j (spatialPartial j (ψ t)) q * P₀ t i q +
              (-m⁻¹ * spatialPartial j (ψ t) q) * spatialPartial j (P₀ t i) q) -
            (m⁻¹ * spatialPartial j (P₀ t j) q * spatialPartial i (ψ t) q +
              m⁻¹ * P₀ t j q * spatialPartial j (spatialPartial i (ψ t)) q) +
            (((m⁻¹ * spatialPartial j (n t) q) * spatialPartial j (ψ t) q +
                m⁻¹ * n t q * spatialPartial j (spatialPartial j (ψ t)) q) *
                  spatialPartial i (ψ t) q +
              m⁻¹ * n t q * spatialPartial j (ψ t) q *
                spatialPartial j (spatialPartial i (ψ t)) q)) := by
    unfold tensorDiv2 m1MomentumFluxClosure
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 : DifferentiableAt ℝ (fun x ↦ (-m⁻¹ * spatialPartial j (ψ t) x) * P₀ t i x) q :=
      ((hψ_x j).const_mul (-m⁻¹)).fun_mul (hP0_x i)
    have hd2 : DifferentiableAt ℝ (fun x ↦ (m⁻¹ * P₀ t j x) * spatialPartial i (ψ t) x) q :=
      ((hP0_x j).const_mul m⁻¹).fun_mul (hψ_x i)
    have hd3 : DifferentiableAt ℝ
        (fun x ↦ ((m⁻¹ * n t x) * spatialPartial j (ψ t) x) * spatialPartial i (ψ t) x) q :=
      (((hn_x.const_mul m⁻¹).fun_mul (hψ_x j)).fun_mul (hψ_x i))
    rw [spatialPartial_add j (hd1.fun_sub hd2) hd3, spatialPartial_sub j hd1 hd2,
      spatialPartial_mul j ((hψ_x j).const_mul (-m⁻¹)) (hP0_x i),
      spatialPartial_const_mul j (-m⁻¹) (hψ_x j),
      spatialPartial_mul j ((hP0_x j).const_mul m⁻¹) (hψ_x i),
      spatialPartial_const_mul j m⁻¹ (hP0_x j),
      spatialPartial_mul j ((hn_x.const_mul m⁻¹).fun_mul (hψ_x j)) (hψ_x i),
      spatialPartial_mul j (hn_x.const_mul m⁻¹) (hψ_x j),
      spatialPartial_const_mul j m⁻¹ hn_x]
  rw [hPt, hP0_eq, hn_eq, h_div_n, h_psi_grad, h_div_S]
  have h_cancel :
      m⁻¹ * (∑ j : Fin N, P₀ t j q * spatialPartial j (spatialPartial i (ψ t)) q) +
        m⁻¹ * (∑ j : Fin N, spatialPartial j (ψ t) q * spatialPartial j (P₀ t i) q) +
        m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j (ψ t)) q) * P₀ t i q -
        (-m⁻¹ * (∑ j : Fin N,
            (spatialPartial j (P₀ t j) q -
              (spatialPartial j (n t) q * spatialPartial j (ψ t) q +
                n t q * spatialPartial j (spatialPartial j (ψ t)) q))) *
            spatialPartial i (ψ t) q +
          n t q * (m⁻¹ * (∑ j : Fin N,
            spatialPartial j (ψ t) q * spatialPartial j (spatialPartial i (ψ t)) q) +
            e * spatialPartial i (V t) q)) +
        ∑ j : Fin N,
          ((-m⁻¹ * spatialPartial j (spatialPartial j (ψ t)) q * P₀ t i q +
              (-m⁻¹ * spatialPartial j (ψ t) q) * spatialPartial j (P₀ t i) q) -
            (m⁻¹ * spatialPartial j (P₀ t j) q * spatialPartial i (ψ t) q +
              m⁻¹ * P₀ t j q * spatialPartial j (spatialPartial i (ψ t)) q) +
            (((m⁻¹ * spatialPartial j (n t) q) * spatialPartial j (ψ t) q +
                m⁻¹ * n t q * spatialPartial j (spatialPartial j (ψ t)) q) *
                  spatialPartial i (ψ t) q +
              m⁻¹ * n t q * spatialPartial j (ψ t) q *
                spatialPartial j (spatialPartial i (ψ t)) q)) =
      (∑ j : Fin N, (0 : ℝ)) - e * n t q * spatialPartial i (V t) q := by
    have h_comb :
        m⁻¹ * (∑ j : Fin N, P₀ t j q * spatialPartial j (spatialPartial i (ψ t)) q) +
          m⁻¹ * (∑ j : Fin N, spatialPartial j (ψ t) q * spatialPartial j (P₀ t i) q) +
          m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j (ψ t)) q) * P₀ t i q -
          (-m⁻¹ * (∑ j : Fin N,
              (spatialPartial j (P₀ t j) q -
                (spatialPartial j (n t) q * spatialPartial j (ψ t) q +
                  n t q * spatialPartial j (spatialPartial j (ψ t)) q))) *
              spatialPartial i (ψ t) q +
            n t q * (m⁻¹ * (∑ j : Fin N,
              spatialPartial j (ψ t) q * spatialPartial j (spatialPartial i (ψ t)) q) +
              e * spatialPartial i (V t) q)) =
        (∑ j : Fin N,
          (m⁻¹ * (P₀ t j q * spatialPartial j (spatialPartial i (ψ t)) q) +
            m⁻¹ * (spatialPartial j (ψ t) q * spatialPartial j (P₀ t i) q) +
            m⁻¹ * spatialPartial j (spatialPartial j (ψ t)) q * P₀ t i q +
            m⁻¹ * (spatialPartial j (P₀ t j) q -
              (spatialPartial j (n t) q * spatialPartial j (ψ t) q +
                n t q * spatialPartial j (spatialPartial j (ψ t)) q)) *
              spatialPartial i (ψ t) q -
            n t q * m⁻¹ *
              (spatialPartial j (ψ t) q * spatialPartial j (spatialPartial i (ψ t)) q))) -
          e * n t q * spatialPartial i (V t) q := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    rw [h_comb, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_cancel, Finset.sum_const_zero, zero_sub]
  ring

/-- Collective Hamiltonian integrand $\mathcal{H}_2(\psi, n, \bm{P}_0, \mathbb{S}_0)$ for
$m_0 = 2$ (line 564):
$\frac{1}{2m} \mathrm{Tr}(\mathbb{S}_0) - \frac{1}{m} \bm{P}_0 \cdot \nabla\psi +
\frac{1}{2m} |\nabla\psi|^2 n + \frac{1}{2} e \hat{V}(n) n$. -/
noncomputable def hamiltonianDensity2 {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (P₀ : VecField N)
    (S₀ : MatField N) (q : Fin N → ℝ) : ℝ :=
  (1 / (2 * m)) * (∑ i : Fin N, S₀ i i q) -
    m⁻¹ * (∑ i : Fin N, P₀ i q * spatialPartial i ψ q) +
    (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) * n q +
    (1 / 2) * e * Vhat n q * n q

/-- Functional derivative $\frac{\delta \mathcal{H}_2}{\delta \mathbb{S}_0} =
\frac{1}{2m} \delta^{i_1 i_2}$ for $m_0 = 2$ (line 568). -/
noncomputable def functionalDerivS02 {N : ℕ} (m : ℝ) (i j : Fin N) (_q : Fin N → ℝ) : ℝ :=
  if i = j then 1 / (2 * m) else 0

/-- For $m_0 = 2$, the centered density equation
$\partial_t n = -m^{-1} \nabla \cdot (\bm{P}_0 + m n \bm{v})$ (line 573) with
$\bm{P} = \bm{P}_0 + m n \bm{v}$ (line 579) implies Eq. (585)
$\partial_t n + m^{-1} \nabla \cdot \bm{P} = 0$. -/
theorem m2_hydrodynamic_density_eq {N : ℕ} (m : ℝ)
    (n : ℝ → ScalarField N) (P₀ v : ℝ → VecField N) (t : ℝ) (q : Fin N → ℝ)
    (hn_eq : timePartial n t q =
      -m⁻¹ * spatialDiv (fun i x ↦ P₀ t i x + m * n t x * v t i x) q) :
    timePartial n t q +
      m⁻¹ * spatialDiv (rawMomentumFromCentered m (n t) (P₀ t) (v t)) q = 0 := by
  rw [hn_eq]
  unfold rawMomentumFromCentered
  ring

/-- For $m_0 = 2$, any smooth solution $(\psi, n, \bm{P}_0, \mathbb{S}_0)$ of the centered
equations of motion (lines 572–574) satisfies the non-centered momentum hierarchy equation
Eq. (586): $\partial_t \bm{P} + m^{-1} \nabla \cdot \mathbb{S} = -e n \nabla \hat{V}$. -/
theorem m2_hydrodynamic_momentum_eq {N : ℕ} (m e : ℝ) (hm : m ≠ 0)
    (n V : ℝ → ScalarField N) (P₀ v : ℝ → VecField N) (S₀ : ℝ → MatField N)
    (t : ℝ) (i : Fin N) (q : Fin N → ℝ)
    (hP0_t : DifferentiableAt ℝ (fun s ↦ P₀ s i q) t)
    (hn_t : DifferentiableAt ℝ (fun s ↦ n s q) t)
    (hv_t : DifferentiableAt ℝ (fun s ↦ v s i q) t)
    (hn_x : DifferentiableAt ℝ (n t) q)
    (hP0_x : ∀ k, DifferentiableAt ℝ (P₀ t k) q)
    (hv_x : ∀ k, DifferentiableAt ℝ (v t k) q)
    (hS0_x : ∀ k, DifferentiableAt ℝ (fun x ↦ S₀ t k i x) q)
    (hn_eq : timePartial n t q =
      -m⁻¹ * spatialDiv (fun k x ↦ P₀ t k x + m * n t x * v t k x) q)
    (hv_eq : timePartial (fun s x ↦ v s i x) t q +
      ∑ k : Fin N, v t k q * spatialPartial k (v t i) q =
        -(e / m) * spatialPartial i (V t) q)
    (hP0_eq : timePartial (fun s x ↦ P₀ s i x) t q =
      -(∑ k : Fin N, v t k q * spatialPartial k (P₀ t i) q) -
        (∑ k : Fin N, spatialPartial k (v t i) q * P₀ t k q) -
        (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t i q -
        m⁻¹ * tensorDiv2 (S₀ t) q i) :
    timePartial (fun s x ↦ rawMomentumFromCentered m (n s) (P₀ s) (v s) i x) t q +
        m⁻¹ * tensorDiv2 (rawMomentumFluxFromCentered m (n t) (P₀ t) (v t) (S₀ t)) q i =
      -e * n t q * spatialPartial i (V t) q := by
  have hPt :
      timePartial (fun s x ↦ rawMomentumFromCentered m (n s) (P₀ s) (v s) i x) t q =
        timePartial (fun s x ↦ P₀ s i x) t q +
          m * (timePartial n t q * v t i q + n t q * timePartial (fun s x ↦ v s i x) t q) := by
    unfold rawMomentumFromCentered
    have hmul : (fun s x ↦ P₀ s i x + m * n s x * v s i x) =
        fun s x ↦ P₀ s i x + m * (n s x * v s i x) := by
      funext s x
      ring
    rw [hmul,
      timePartial_add (f := fun s x ↦ P₀ s i x) (g := fun s x ↦ m * (n s x * v s i x))
        hP0_t ((hn_t.mul hv_t).const_mul m),
      timePartial_const_mul m (f := fun s x ↦ n s x * v s i x) (hn_t.mul hv_t),
      timePartial_mul (f := n) (g := fun s x ↦ v s i x) hn_t hv_t]
  have h_div_n :
      spatialDiv (fun k x ↦ P₀ t k x + m * n t x * v t k x) q =
        ∑ k : Fin N,
          (spatialPartial k (P₀ t k) q +
            m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q)) := by
    unfold spatialDiv
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun x ↦ P₀ t k x + m * n t x * v t k x) =
        fun x ↦ P₀ t k x + m * (n t x * v t k x) := by
      funext x
      ring
    change spatialPartial k (fun x ↦ P₀ t k x + m * n t x * v t k x) q = _
    rw [hmul,
      spatialPartial_add k (hP0_x k) ((hn_x.fun_mul (hv_x k)).const_mul m),
      spatialPartial_const_mul k m (hn_x.fun_mul (hv_x k)),
      spatialPartial_mul k hn_x (hv_x k)]
  have h_div_S :
      tensorDiv2 (rawMomentumFluxFromCentered m (n t) (P₀ t) (v t) (S₀ t)) q i =
        tensorDiv2 (S₀ t) q i +
          ∑ k : Fin N,
            (m * ((spatialPartial k (v t k) q * P₀ t i q + v t k q * spatialPartial k (P₀ t i) q) +
                (spatialPartial k (P₀ t k) q * v t i q + P₀ t k q * spatialPartial k (v t i) q)) +
              m ^ 2 * ((spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q) *
                  v t i q +
                n t q * v t k q * spatialPartial k (v t i) q)) := by
    unfold tensorDiv2 rawMomentumFluxFromCentered
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd1 : DifferentiableAt ℝ (fun x ↦ v t k x * P₀ t i x) q := (hv_x k).fun_mul (hP0_x i)
    have hd2 : DifferentiableAt ℝ (fun x ↦ P₀ t k x * v t i x) q := (hP0_x k).mul (hv_x i)
    have hd_vp : DifferentiableAt ℝ (fun x ↦ v t k x * P₀ t i x + P₀ t k x * v t i x) q :=
      hd1.add hd2
    have hd_nvv : DifferentiableAt ℝ (fun x ↦ (n t x * v t k x) * v t i x) q :=
      (hn_x.mul (hv_x k)).mul (hv_x i)
    have h_s1 : spatialPartial k (fun x ↦ m * (v t k x * P₀ t i x + P₀ t k x * v t i x)) q =
        m * ((spatialPartial k (v t k) q * P₀ t i q + v t k q * spatialPartial k (P₀ t i) q) +
          (spatialPartial k (P₀ t k) q * v t i q + P₀ t k q * spatialPartial k (v t i) q)) := by
      rw [spatialPartial_const_mul k m hd_vp,
        spatialPartial_add k (f := fun x ↦ v t k x * P₀ t i x) (g := fun x ↦ P₀ t k x * v t i x)
          hd1 hd2,
        spatialPartial_mul k (hv_x k) (hP0_x i), spatialPartial_mul k (hP0_x k) (hv_x i)]
    have h_s2 : spatialPartial k (fun x ↦ m ^ 2 * ((n t x * v t k x) * v t i x)) q =
        m ^ 2 * ((spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q) *
            v t i q +
          n t q * v t k q * spatialPartial k (v t i) q) := by
      rw [spatialPartial_const_mul k (m ^ 2) hd_nvv,
        spatialPartial_mul k (f := fun x ↦ n t x * v t k x) (g := v t i)
          (hn_x.mul (hv_x k)) (hv_x i),
        spatialPartial_mul k hn_x (hv_x k)]
    have h_eq : (fun x ↦ S₀ t k i x + m * (v t k x * P₀ t i x + P₀ t k x * v t i x) +
        m ^ 2 * n t x * v t k x * v t i x) =
        fun x ↦ (S₀ t k i x + m * (v t k x * P₀ t i x + P₀ t k x * v t i x)) +
          m ^ 2 * ((n t x * v t k x) * v t i x) := by
      funext x
      ring
    rw [h_eq,
      spatialPartial_add k
        (f := fun x ↦ S₀ t k i x + m * (v t k x * P₀ t i x + P₀ t k x * v t i x))
        (g := fun x ↦ m ^ 2 * ((n t x * v t k x) * v t i x))
        ((hS0_x k).add (hd_vp.const_mul m)) (hd_nvv.const_mul (m ^ 2)),
      spatialPartial_add k (f := fun x ↦ S₀ t k i x)
        (g := fun x ↦ m * (v t k x * P₀ t i x + P₀ t k x * v t i x))
        (hS0_x k) (hd_vp.const_mul m),
      h_s1, h_s2, add_assoc]
  have hv_t_eq :
      m * timePartial (fun s x ↦ v s i x) t q =
        -m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) -
          e * spatialPartial i (V t) q := by
    have h := congrArg (m * ·) hv_eq
    have h_em : m * (-(e / m) * spatialPartial i (V t) q) = -e * spatialPartial i (V t) q := by
      field_simp [hm]
    linarith
  have h_mn :
      m * timePartial n t q =
        -∑ k : Fin N,
          (spatialPartial k (P₀ t k) q +
            m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q)) := by
    rw [hn_eq, h_div_n]
    field_simp [hm]
  have h_step :
      timePartial (fun s x ↦ P₀ s i x) t q +
        (m * timePartial n t q * v t i q + n t q * (m * timePartial (fun s x ↦ v s i x) t q)) +
        m⁻¹ * tensorDiv2 (rawMomentumFluxFromCentered m (n t) (P₀ t) (v t) (S₀ t)) q i =
      (∑ k : Fin N, (0 : ℝ)) - e * n t q * spatialPartial i (V t) q := by
    rw [hP0_eq, h_mn, hv_t_eq, h_div_S, mul_add]
    have h_m_sum :
        m⁻¹ * ∑ k : Fin N,
          (m * ((spatialPartial k (v t k) q * P₀ t i q + v t k q * spatialPartial k (P₀ t i) q) +
              (spatialPartial k (P₀ t k) q * v t i q + P₀ t k q * spatialPartial k (v t i) q)) +
            m ^ 2 * ((spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q) *
                v t i q +
              n t q * v t k q * spatialPartial k (v t i) q)) =
        ∑ k : Fin N,
          (((spatialPartial k (v t k) q * P₀ t i q + v t k q * spatialPartial k (P₀ t i) q) +
              (spatialPartial k (P₀ t k) q * v t i q + P₀ t k q * spatialPartial k (v t i) q)) +
            m * ((spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q) *
                v t i q +
              n t q * v t k q * spatialPartial k (v t i) q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hm]
    rw [h_m_sum]
    have h_lhs_sum :
        -(∑ k : Fin N, v t k q * spatialPartial k (P₀ t i) q) -
          (∑ k : Fin N, spatialPartial k (v t i) q * P₀ t k q) -
          (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t i q -
          m⁻¹ * tensorDiv2 (S₀ t) q i +
          (-(∑ k : Fin N,
              (spatialPartial k (P₀ t k) q +
                m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q))) *
              v t i q +
            n t q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) -
              e * spatialPartial i (V t) q)) +
          (m⁻¹ * tensorDiv2 (S₀ t) q i +
            ∑ k : Fin N,
              (((spatialPartial k (v t k) q * P₀ t i q + v t k q * spatialPartial k (P₀ t i) q) +
                  (spatialPartial k (P₀ t k) q * v t i q + P₀ t k q * spatialPartial k (v t i) q)) +
                m * ((spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q) *
                    v t i q +
                  n t q * v t k q * spatialPartial k (v t i) q))) =
        (∑ k : Fin N,
          (-v t k q * spatialPartial k (P₀ t i) q -
            spatialPartial k (v t i) q * P₀ t k q -
            spatialPartial k (v t k) q * P₀ t i q -
            (spatialPartial k (P₀ t k) q +
              m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q)) *
              v t i q -
            n t q * m * (v t k q * spatialPartial k (v t i) q) +
            (((spatialPartial k (v t k) q * P₀ t i q + v t k q * spatialPartial k (P₀ t i) q) +
                (spatialPartial k (P₀ t k) q * v t i q + P₀ t k q * spatialPartial k (v t i) q)) +
              m * ((spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q) *
                  v t i q +
                n t q * v t k q * spatialPartial k (v t i) q)))) -
          e * n t q * spatialPartial i (V t) q := by
      have h_move :
          -(∑ k : Fin N, v t k q * spatialPartial k (P₀ t i) q) -
            (∑ k : Fin N, spatialPartial k (v t i) q * P₀ t k q) -
            (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t i q -
            m⁻¹ * tensorDiv2 (S₀ t) q i +
            (-(∑ k : Fin N,
                (spatialPartial k (P₀ t k) q +
                  m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q))) *
                v t i q +
              n t q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) -
                e * spatialPartial i (V t) q)) +
            (m⁻¹ * tensorDiv2 (S₀ t) q i +
              ∑ k : Fin N,
                (((spatialPartial k (v t k) q * P₀ t i q +
                      v t k q * spatialPartial k (P₀ t i) q) +
                    (spatialPartial k (P₀ t k) q * v t i q +
                      P₀ t k q * spatialPartial k (v t i) q)) +
                  m * ((spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q) *
                      v t i q +
                    n t q * v t k q * spatialPartial k (v t i) q))) =
          ((∑ k : Fin N, -(v t k q * spatialPartial k (P₀ t i) q)) +
            (∑ k : Fin N, -(spatialPartial k (v t i) q * P₀ t k q)) +
            (∑ k : Fin N, -(spatialPartial k (v t k) q * P₀ t i q)) +
            (∑ k : Fin N,
              -(spatialPartial k (P₀ t k) q +
                m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q)) *
                v t i q) +
            (∑ k : Fin N, -(n t q * m * (v t k q * spatialPartial k (v t i) q))) +
            (∑ k : Fin N,
              (((spatialPartial k (v t k) q * P₀ t i q + v t k q * spatialPartial k (P₀ t i) q) +
                  (spatialPartial k (P₀ t k) q * v t i q + P₀ t k q * spatialPartial k (v t i) q)) +
                m * ((spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q) *
                    v t i q +
                  n t q * v t k q * spatialPartial k (v t i) q)))) -
            e * n t q * spatialPartial i (V t) q := by
        simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [h_move]
      simp only [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h_lhs_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hPt]
  have hsum0 : (∑ _k : Fin N, (0 : ℝ)) = 0 := Finset.sum_const_zero
  linarith [h_step, hsum0]

/-- For $m_0 = 2$, any smooth solution $(\psi, n, \bm{P}_0, \mathbb{S}_0)$ of the centered
equations of motion (lines 572–575) with symmetric $\mathbb{S}_0$ satisfies the non-centered
momentum-flux hierarchy equation Eq. `\eqref{2o_four}` (line 587):
$\partial_t \mathbb{S} + m^{-1} \nabla \cdot \mathcal{T} =
-e (\nabla \hat{V} \bm{P} + \bm{P} \nabla \hat{V})$, where $\mathcal{T}$ is the degree-3 closure
of lines 591–592. -/
theorem m2_hydrodynamic_momentum_flux_eq {N : ℕ} (m e : ℝ) (hm : m ≠ 0)
    (n V : ℝ → ScalarField N) (P₀ v : ℝ → VecField N) (S₀ : ℝ → MatField N)
    (t : ℝ) (i j : Fin N) (q : Fin N → ℝ)
    (hS0_symm : IsSymmetricMat (S₀ t))
    (hS0_t : DifferentiableAt ℝ (fun s ↦ S₀ s i j q) t)
    (hn_t : DifferentiableAt ℝ (fun s ↦ n s q) t)
    (hP0i_t : DifferentiableAt ℝ (fun s ↦ P₀ s i q) t)
    (hP0j_t : DifferentiableAt ℝ (fun s ↦ P₀ s j q) t)
    (hvi_t : DifferentiableAt ℝ (fun s ↦ v s i q) t)
    (hvj_t : DifferentiableAt ℝ (fun s ↦ v s j q) t)
    (hn_x : DifferentiableAt ℝ (n t) q)
    (hP0_x : ∀ k, DifferentiableAt ℝ (P₀ t k) q)
    (hv_x : ∀ k, DifferentiableAt ℝ (v t k) q)
    (hS0_x : ∀ a b, DifferentiableAt ℝ (fun x ↦ S₀ t a b x) q)
    (hn_eq : timePartial n t q =
      -m⁻¹ * spatialDiv (fun k x ↦ P₀ t k x + m * n t x * v t k x) q)
    (hvi_eq : timePartial (fun s x ↦ v s i x) t q +
      ∑ k : Fin N, v t k q * spatialPartial k (v t i) q =
        -(e / m) * spatialPartial i (V t) q)
    (hvj_eq : timePartial (fun s x ↦ v s j x) t q +
      ∑ k : Fin N, v t k q * spatialPartial k (v t j) q =
        -(e / m) * spatialPartial j (V t) q)
    (hP0i_eq : timePartial (fun s x ↦ P₀ s i x) t q =
      -(∑ k : Fin N, v t k q * spatialPartial k (P₀ t i) q) -
        (∑ k : Fin N, spatialPartial k (v t i) q * P₀ t k q) -
        (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t i q -
        m⁻¹ * tensorDiv2 (S₀ t) q i)
    (hP0j_eq : timePartial (fun s x ↦ P₀ s j x) t q =
      -(∑ k : Fin N, v t k q * spatialPartial k (P₀ t j) q) -
        (∑ k : Fin N, spatialPartial k (v t j) q * P₀ t k q) -
        (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t j q -
        m⁻¹ * tensorDiv2 (S₀ t) q j)
    (hS0_eq : timePartial (fun s x ↦ S₀ s i j x) t q =
      -(∑ k : Fin N, v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) -
        (∑ k : Fin N, spatialPartial k (v t i) q * S₀ t k j q) -
        (∑ k : Fin N, S₀ t i k q * spatialPartial k (v t j) q) -
        (∑ k : Fin N, spatialPartial k (v t k) q) * S₀ t i j q) :
    timePartial (fun s x ↦ rawMomentumFluxFromCentered m (n s) (P₀ s) (v s) (S₀ s) i j x) t q +
        m⁻¹ * tensorDiv3 (thirdMomentClosureCentered m (n t) (P₀ t) (v t) (S₀ t)) q i j =
      -e * (spatialPartial i (V t) q * rawMomentumFromCentered m (n t) (P₀ t) (v t) j q +
        rawMomentumFromCentered m (n t) (P₀ t) (v t) i q * spatialPartial j (V t) q) := by
  have hSt :
      timePartial (fun s x ↦ rawMomentumFluxFromCentered m (n s) (P₀ s) (v s) (S₀ s) i j x) t q =
        timePartial (fun s x ↦ S₀ s i j x) t q +
          m * ((timePartial (fun s x ↦ v s i x) t q * P₀ t j q +
              v t i q * timePartial (fun s x ↦ P₀ s j x) t q) +
            (timePartial (fun s x ↦ P₀ s i x) t q * v t j q +
              P₀ t i q * timePartial (fun s x ↦ v s j x) t q)) +
          m ^ 2 * ((timePartial n t q * v t i q +
              n t q * timePartial (fun s x ↦ v s i x) t q) * v t j q +
            n t q * v t i q * timePartial (fun s x ↦ v s j x) t q) := by
    unfold rawMomentumFluxFromCentered
    have hd1 : DifferentiableAt ℝ (fun s ↦ v s i q * P₀ s j q) t := hvi_t.mul hP0j_t
    have hd2 : DifferentiableAt ℝ (fun s ↦ P₀ s i q * v s j q) t := hP0i_t.mul hvj_t
    have hd_vp : DifferentiableAt ℝ (fun s ↦ v s i q * P₀ s j q + P₀ s i q * v s j q) t :=
      hd1.add hd2
    have hd_nvv : DifferentiableAt ℝ (fun s ↦ (n s q * v s i q) * v s j q) t :=
      (hn_t.mul hvi_t).mul hvj_t
    have h_s1 :
        timePartial (fun s x ↦ m * (v s i x * P₀ s j x + P₀ s i x * v s j x)) t q =
          m * ((timePartial (fun s x ↦ v s i x) t q * P₀ t j q +
              v t i q * timePartial (fun s x ↦ P₀ s j x) t q) +
            (timePartial (fun s x ↦ P₀ s i x) t q * v t j q +
              P₀ t i q * timePartial (fun s x ↦ v s j x) t q)) := by
      rw [timePartial_const_mul m (f := fun s x ↦ v s i x * P₀ s j x + P₀ s i x * v s j x) hd_vp,
        timePartial_add (f := fun s x ↦ v s i x * P₀ s j x)
          (g := fun s x ↦ P₀ s i x * v s j x) hd1 hd2,
        timePartial_mul (f := fun s x ↦ v s i x) (g := fun s x ↦ P₀ s j x) hvi_t hP0j_t,
        timePartial_mul (f := fun s x ↦ P₀ s i x) (g := fun s x ↦ v s j x) hP0i_t hvj_t]
    have h_s2 :
        timePartial (fun s x ↦ m ^ 2 * ((n s x * v s i x) * v s j x)) t q =
          m ^ 2 * ((timePartial n t q * v t i q +
              n t q * timePartial (fun s x ↦ v s i x) t q) * v t j q +
            n t q * v t i q * timePartial (fun s x ↦ v s j x) t q) := by
      rw [timePartial_const_mul (m ^ 2) (f := fun s x ↦ (n s x * v s i x) * v s j x) hd_nvv,
        timePartial_mul (f := fun s x ↦ n s x * v s i x) (g := fun s x ↦ v s j x)
          (hn_t.mul hvi_t) hvj_t,
        timePartial_mul (f := n) (g := fun s x ↦ v s i x) hn_t hvi_t]
    have h_eq : (fun s x ↦ S₀ s i j x + m * (v s i x * P₀ s j x + P₀ s i x * v s j x) +
        m ^ 2 * n s x * v s i x * v s j x) =
        fun s x ↦ (S₀ s i j x + m * (v s i x * P₀ s j x + P₀ s i x * v s j x)) +
          m ^ 2 * ((n s x * v s i x) * v s j x) := by
      funext s x
      ring
    rw [h_eq,
      timePartial_add
        (f := fun s x ↦ S₀ s i j x + m * (v s i x * P₀ s j x + P₀ s i x * v s j x))
        (g := fun s x ↦ m ^ 2 * ((n s x * v s i x) * v s j x))
        (hS0_t.add (hd_vp.const_mul m)) (hd_nvv.const_mul (m ^ 2)),
      timePartial_add (f := fun s x ↦ S₀ s i j x)
        (g := fun s x ↦ m * (v s i x * P₀ s j x + P₀ s i x * v s j x))
        hS0_t (hd_vp.const_mul m),
      h_s1, h_s2]
  have h_div_T :
      m⁻¹ * tensorDiv3 (thirdMomentClosureCentered m (n t) (P₀ t) (v t) (S₀ t)) q i j =
        ∑ k : Fin N,
          (((spatialPartial k (v t k) q * S₀ t i j q +
              v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) +
            (spatialPartial k (v t i) q * S₀ t k j q +
              v t i q * spatialPartial k (fun x ↦ S₀ t k j x) q) +
            (spatialPartial k (v t j) q * S₀ t i k q +
              v t j q * spatialPartial k (fun x ↦ S₀ t k i x) q)) +
          m * (((spatialPartial k (v t k) q * v t i q +
                v t k q * spatialPartial k (v t i) q) * P₀ t j q +
              v t k q * v t i q * spatialPartial k (P₀ t j) q) +
            ((spatialPartial k (v t k) q * v t j q +
                v t k q * spatialPartial k (v t j) q) * P₀ t i q +
              v t k q * v t j q * spatialPartial k (P₀ t i) q) +
            ((spatialPartial k (v t i) q * v t j q +
                v t i q * spatialPartial k (v t j) q) * P₀ t k q +
              v t i q * v t j q * spatialPartial k (P₀ t k) q)) +
          m ^ 2 * (((spatialPartial k (n t) q * v t k q +
                n t q * spatialPartial k (v t k) q) * v t i q +
              n t q * v t k q * spatialPartial k (v t i) q) * v t j q +
            n t q * v t k q * v t i q * spatialPartial k (v t j) q)) := by
    unfold tensorDiv3 thirdMomentClosureCentered vecMatSymmProd vecVecVecSymmProd vecCubeProd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd_vs1 : DifferentiableAt ℝ (fun x ↦ v t k x * S₀ t i j x) q :=
      (hv_x k).fun_mul (hS0_x i j)
    have hd_vs2 : DifferentiableAt ℝ (fun x ↦ v t i x * S₀ t k j x) q := (hv_x i).mul (hS0_x k j)
    have hd_vs3 : DifferentiableAt ℝ (fun x ↦ v t j x * S₀ t k i x) q := (hv_x j).mul (hS0_x k i)
    have hd_vs : DifferentiableAt ℝ
        (fun x ↦ (v t k x * S₀ t i j x + v t i x * S₀ t k j x) + v t j x * S₀ t k i x) q :=
      (hd_vs1.add hd_vs2).add hd_vs3
    have hd_vvp1 : DifferentiableAt ℝ (fun x ↦ (v t k x * v t i x) * P₀ t j x) q :=
      ((hv_x k).mul (hv_x i)).mul (hP0_x j)
    have hd_vvp2 : DifferentiableAt ℝ (fun x ↦ (v t k x * v t j x) * P₀ t i x) q :=
      ((hv_x k).mul (hv_x j)).mul (hP0_x i)
    have hd_vvp3 : DifferentiableAt ℝ (fun x ↦ (v t i x * v t j x) * P₀ t k x) q :=
      ((hv_x i).mul (hv_x j)).mul (hP0_x k)
    have hd_vvp : DifferentiableAt ℝ
        (fun x ↦ (((v t k x * v t i x) * P₀ t j x) + ((v t k x * v t j x) * P₀ t i x)) +
          ((v t i x * v t j x) * P₀ t k x)) q :=
      (hd_vvp1.add hd_vvp2).add hd_vvp3
    have hd_nvvv : DifferentiableAt ℝ (fun x ↦ ((n t x * v t k x) * v t i x) * v t j x) q :=
      ((hn_x.mul (hv_x k)).mul (hv_x i)).mul (hv_x j)
    have h_p1 :
        spatialPartial k
            (fun x ↦ m * ((v t k x * S₀ t i j x + v t i x * S₀ t k j x) + v t j x * S₀ t k i x))
            q =
          m * ((spatialPartial k (v t k) q * S₀ t i j q +
              v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) +
            (spatialPartial k (v t i) q * S₀ t k j q +
              v t i q * spatialPartial k (fun x ↦ S₀ t k j x) q) +
            (spatialPartial k (v t j) q * S₀ t i k q +
              v t j q * spatialPartial k (fun x ↦ S₀ t k i x) q)) := by
      rw [spatialPartial_const_mul k m hd_vs,
        spatialPartial_add k (f := fun x ↦ v t k x * S₀ t i j x + v t i x * S₀ t k j x)
          (g := fun x ↦ v t j x * S₀ t k i x) (hd_vs1.add hd_vs2) hd_vs3,
        spatialPartial_add k (f := fun x ↦ v t k x * S₀ t i j x)
          (g := fun x ↦ v t i x * S₀ t k j x) hd_vs1 hd_vs2,
        spatialPartial_mul k (hv_x k) (hS0_x i j),
        spatialPartial_mul k (hv_x i) (hS0_x k j),
        spatialPartial_mul k (hv_x j) (hS0_x k i),
        hS0_symm k i q]
    have h_p2 :
        spatialPartial k
            (fun x ↦ m ^ 2 * ((((v t k x * v t i x) * P₀ t j x) +
              ((v t k x * v t j x) * P₀ t i x)) + ((v t i x * v t j x) * P₀ t k x))) q =
          m ^ 2 * (((spatialPartial k (v t k) q * v t i q +
                v t k q * spatialPartial k (v t i) q) * P₀ t j q +
              v t k q * v t i q * spatialPartial k (P₀ t j) q) +
            ((spatialPartial k (v t k) q * v t j q +
                v t k q * spatialPartial k (v t j) q) * P₀ t i q +
              v t k q * v t j q * spatialPartial k (P₀ t i) q) +
            ((spatialPartial k (v t i) q * v t j q +
                v t i q * spatialPartial k (v t j) q) * P₀ t k q +
              v t i q * v t j q * spatialPartial k (P₀ t k) q)) := by
      rw [spatialPartial_const_mul k (m ^ 2) hd_vvp,
        spatialPartial_add k
          (f := fun x ↦ ((v t k x * v t i x) * P₀ t j x) + ((v t k x * v t j x) * P₀ t i x))
          (g := fun x ↦ (v t i x * v t j x) * P₀ t k x) (hd_vvp1.add hd_vvp2) hd_vvp3,
        spatialPartial_add k
          (f := fun x ↦ (v t k x * v t i x) * P₀ t j x)
          (g := fun x ↦ (v t k x * v t j x) * P₀ t i x) hd_vvp1 hd_vvp2,
        spatialPartial_mul k (f := fun x ↦ v t k x * v t i x) (g := P₀ t j)
          ((hv_x k).mul (hv_x i)) (hP0_x j),
        spatialPartial_mul k (hv_x k) (hv_x i),
        spatialPartial_mul k (f := fun x ↦ v t k x * v t j x) (g := P₀ t i)
          ((hv_x k).mul (hv_x j)) (hP0_x i),
        spatialPartial_mul k (hv_x k) (hv_x j),
        spatialPartial_mul k (f := fun x ↦ v t i x * v t j x) (g := P₀ t k)
          ((hv_x i).mul (hv_x j)) (hP0_x k),
        spatialPartial_mul k (hv_x i) (hv_x j)]
    have h_p3 :
        spatialPartial k (fun x ↦ m ^ 3 * ((((n t x * v t k x) * v t i x) * v t j x))) q =
          m ^ 3 * (((spatialPartial k (n t) q * v t k q +
                n t q * spatialPartial k (v t k) q) * v t i q +
              n t q * v t k q * spatialPartial k (v t i) q) * v t j q +
            n t q * v t k q * v t i q * spatialPartial k (v t j) q) := by
      rw [spatialPartial_const_mul k (m ^ 3) hd_nvvv,
        spatialPartial_mul k (f := fun x ↦ (n t x * v t k x) * v t i x) (g := v t j)
          ((hn_x.mul (hv_x k)).mul (hv_x i)) (hv_x j),
        spatialPartial_mul k (f := fun x ↦ n t x * v t k x) (g := v t i)
          (hn_x.mul (hv_x k)) (hv_x i),
        spatialPartial_mul k hn_x (hv_x k)]
    have h_T_re :
        (fun x ↦
          3 * m * ((1 / 3) *
            (v t k x * S₀ t i j x + v t i x * S₀ t k j x + v t j x * S₀ t k i x)) +
          3 * m ^ 2 * ((1 / 3) *
            (v t k x * v t i x * P₀ t j x + v t k x * v t j x * P₀ t i x +
              v t i x * v t j x * P₀ t k x)) +
          m ^ 3 * n t x * (v t k x * v t i x * v t j x)) =
        fun x ↦
          (m * ((v t k x * S₀ t i j x + v t i x * S₀ t k j x) + v t j x * S₀ t k i x) +
            m ^ 2 * ((((v t k x * v t i x) * P₀ t j x) + ((v t k x * v t j x) * P₀ t i x)) +
              ((v t i x * v t j x) * P₀ t k x))) +
          m ^ 3 * ((((n t x * v t k x) * v t i x) * v t j x)) := by
      funext x
      ring
    rw [h_T_re,
      spatialPartial_add k
        (f := fun x ↦ m * ((v t k x * S₀ t i j x + v t i x * S₀ t k j x) + v t j x * S₀ t k i x) +
          m ^ 2 * ((((v t k x * v t i x) * P₀ t j x) + ((v t k x * v t j x) * P₀ t i x)) +
            ((v t i x * v t j x) * P₀ t k x)))
        (g := fun x ↦ m ^ 3 * ((((n t x * v t k x) * v t i x) * v t j x)))
        ((hd_vs.const_mul m).add (hd_vvp.const_mul (m ^ 2))) (hd_nvvv.const_mul (m ^ 3)),
      spatialPartial_add k
        (f := fun x ↦ m * ((v t k x * S₀ t i j x + v t i x * S₀ t k j x) + v t j x * S₀ t k i x))
        (g := fun x ↦ m ^ 2 * ((((v t k x * v t i x) * P₀ t j x) +
          ((v t k x * v t j x) * P₀ t i x)) + ((v t i x * v t j x) * P₀ t k x)))
        (hd_vs.const_mul m) (hd_vvp.const_mul (m ^ 2)),
      h_p1, h_p2, h_p3]
    field_simp [hm]
  have h_div_n :
      m * timePartial n t q =
        -∑ k : Fin N,
          (spatialPartial k (P₀ t k) q +
            m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q)) := by
    rw [hn_eq]
    unfold spatialDiv
    have h_sum :
        (∑ k : Fin N, spatialPartial k (fun x ↦ P₀ t k x + m * n t x * v t k x) q) =
          ∑ k : Fin N,
            (spatialPartial k (P₀ t k) q +
              m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h_inner : (fun x ↦ P₀ t k x + m * n t x * v t k x) =
          fun x ↦ P₀ t k x + m * (n t x * v t k x) := by
        funext x
        ring
      rw [h_inner,
        spatialPartial_add k (hP0_x k) ((hn_x.fun_mul (hv_x k)).const_mul m),
        spatialPartial_const_mul k m (hn_x.fun_mul (hv_x k)),
        spatialPartial_mul k hn_x (hv_x k)]
    rw [h_sum]
    field_simp [hm]
  have hvi_t_eq :
      m * timePartial (fun s x ↦ v s i x) t q =
        -m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) -
          e * spatialPartial i (V t) q := by
    have h := congrArg (m * ·) hvi_eq
    have h_em : m * (-(e / m) * spatialPartial i (V t) q) = -e * spatialPartial i (V t) q := by
      field_simp [hm]
    linarith
  have hvj_t_eq :
      m * timePartial (fun s x ↦ v s j x) t q =
        -m * (∑ k : Fin N, v t k q * spatialPartial k (v t j) q) -
          e * spatialPartial j (V t) q := by
    have h := congrArg (m * ·) hvj_eq
    have h_em : m * (-(e / m) * spatialPartial j (V t) q) = -e * spatialPartial j (V t) q := by
      field_simp [hm]
    linarith
  have hP0i_m :
      m * timePartial (fun s x ↦ P₀ s i x) t q =
        -m * (∑ k : Fin N, v t k q * spatialPartial k (P₀ t i) q) -
          m * (∑ k : Fin N, spatialPartial k (v t i) q * P₀ t k q) -
          m * (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t i q -
          ∑ k : Fin N, spatialPartial k (fun x ↦ S₀ t k i x) q := by
    rw [hP0i_eq]
    unfold tensorDiv2
    field_simp [hm]
  have hP0j_m :
      m * timePartial (fun s x ↦ P₀ s j x) t q =
        -m * (∑ k : Fin N, v t k q * spatialPartial k (P₀ t j) q) -
          m * (∑ k : Fin N, spatialPartial k (v t j) q * P₀ t k q) -
          m * (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t j q -
          ∑ k : Fin N, spatialPartial k (fun x ↦ S₀ t k j x) q := by
    rw [hP0j_eq]
    unfold tensorDiv2
    field_simp [hm]
  have hSt_rew :
      timePartial (fun s x ↦ rawMomentumFluxFromCentered m (n s) (P₀ s) (v s) (S₀ s) i j x) t q =
        timePartial (fun s x ↦ S₀ s i j x) t q +
          ((m * timePartial (fun s x ↦ v s i x) t q) * P₀ t j q +
            v t i q * (m * timePartial (fun s x ↦ P₀ s j x) t q) +
            (m * timePartial (fun s x ↦ P₀ s i x) t q) * v t j q +
            P₀ t i q * (m * timePartial (fun s x ↦ v s j x) t q)) +
          m * ((m * timePartial n t q) * v t i q * v t j q +
            n t q * (m * timePartial (fun s x ↦ v s i x) t q) * v t j q +
            n t q * v t i q * (m * timePartial (fun s x ↦ v s j x) t q)) := by
    rw [hSt]
    ring
  rw [hSt_rew, hS0_eq, hvi_t_eq, hvj_t_eq, hP0i_m, hP0j_m, h_div_n, h_div_T]
  unfold rawMomentumFromCentered
  let A (k : Fin N) : ℝ :=
    -(v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) -
      spatialPartial k (v t i) q * S₀ t k j q -
      S₀ t i k q * spatialPartial k (v t j) q -
      spatialPartial k (v t k) q * S₀ t i j q -
      m * (v t k q * spatialPartial k (v t i) q) * P₀ t j q +
      v t i q * (-m * (v t k q * spatialPartial k (P₀ t j) q) -
        m * (spatialPartial k (v t j) q * P₀ t k q) -
        m * spatialPartial k (v t k) q * P₀ t j q -
        spatialPartial k (fun x ↦ S₀ t k j x) q) +
      (-m * (v t k q * spatialPartial k (P₀ t i) q) -
        m * (spatialPartial k (v t i) q * P₀ t k q) -
        m * spatialPartial k (v t k) q * P₀ t i q -
        spatialPartial k (fun x ↦ S₀ t k i x) q) * v t j q -
      P₀ t i q * (m * (v t k q * spatialPartial k (v t j) q)) -
      m * (spatialPartial k (P₀ t k) q +
          m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q)) *
        v t i q * v t j q -
      m * (n t q * (m * (v t k q * spatialPartial k (v t i) q)) * v t j q) -
      m * (n t q * v t i q * (m * (v t k q * spatialPartial k (v t j) q))) +
      (((spatialPartial k (v t k) q * S₀ t i j q +
          v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) +
        (spatialPartial k (v t i) q * S₀ t k j q +
          v t i q * spatialPartial k (fun x ↦ S₀ t k j x) q) +
        (spatialPartial k (v t j) q * S₀ t i k q +
          v t j q * spatialPartial k (fun x ↦ S₀ t k i x) q)) +
      m * (((spatialPartial k (v t k) q * v t i q +
            v t k q * spatialPartial k (v t i) q) * P₀ t j q +
          v t k q * v t i q * spatialPartial k (P₀ t j) q) +
        ((spatialPartial k (v t k) q * v t j q +
            v t k q * spatialPartial k (v t j) q) * P₀ t i q +
          v t k q * v t j q * spatialPartial k (P₀ t i) q) +
        ((spatialPartial k (v t i) q * v t j q +
            v t i q * spatialPartial k (v t j) q) * P₀ t k q +
          v t i q * v t j q * spatialPartial k (P₀ t k) q)) +
      m ^ 2 * (((spatialPartial k (n t) q * v t k q +
            n t q * spatialPartial k (v t k) q) * v t i q +
          n t q * v t k q * spatialPartial k (v t i) q) * v t j q +
        n t q * v t k q * v t i q * spatialPartial k (v t j) q))
  have hA : (∑ k : Fin N, A k) = 0 := by
    convert Finset.sum_const_zero with k _
    dsimp [A]
    ring
  have h_eq_A :
      -(∑ k : Fin N, v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) -
        (∑ k : Fin N, spatialPartial k (v t i) q * S₀ t k j q) -
        (∑ k : Fin N, S₀ t i k q * spatialPartial k (v t j) q) -
        (∑ k : Fin N, spatialPartial k (v t k) q) * S₀ t i j q +
        ((-m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) -
            e * spatialPartial i (V t) q) * P₀ t j q +
          v t i q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (P₀ t j) q) -
            m * (∑ k : Fin N, spatialPartial k (v t j) q * P₀ t k q) -
            m * (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t j q -
            ∑ k : Fin N, spatialPartial k (fun x ↦ S₀ t k j x) q) +
          (-m * (∑ k : Fin N, v t k q * spatialPartial k (P₀ t i) q) -
            m * (∑ k : Fin N, spatialPartial k (v t i) q * P₀ t k q) -
            m * (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t i q -
            ∑ k : Fin N, spatialPartial k (fun x ↦ S₀ t k i x) q) * v t j q +
          P₀ t i q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (v t j) q) -
            e * spatialPartial j (V t) q)) +
        m * (-(∑ k : Fin N,
              (spatialPartial k (P₀ t k) q +
                m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q))) *
            v t i q * v t j q +
          n t q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) -
            e * spatialPartial i (V t) q) * v t j q +
          n t q * v t i q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (v t j) q) -
            e * spatialPartial j (V t) q)) +
        ∑ k : Fin N,
          (((spatialPartial k (v t k) q * S₀ t i j q +
              v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) +
            (spatialPartial k (v t i) q * S₀ t k j q +
              v t i q * spatialPartial k (fun x ↦ S₀ t k j x) q) +
            (spatialPartial k (v t j) q * S₀ t i k q +
              v t j q * spatialPartial k (fun x ↦ S₀ t k i x) q)) +
          m * (((spatialPartial k (v t k) q * v t i q +
                v t k q * spatialPartial k (v t i) q) * P₀ t j q +
              v t k q * v t i q * spatialPartial k (P₀ t j) q) +
            ((spatialPartial k (v t k) q * v t j q +
                v t k q * spatialPartial k (v t j) q) * P₀ t i q +
              v t k q * v t j q * spatialPartial k (P₀ t i) q) +
            ((spatialPartial k (v t i) q * v t j q +
                v t i q * spatialPartial k (v t j) q) * P₀ t k q +
              v t i q * v t j q * spatialPartial k (P₀ t k) q)) +
          m ^ 2 * (((spatialPartial k (n t) q * v t k q +
                n t q * spatialPartial k (v t k) q) * v t i q +
              n t q * v t k q * spatialPartial k (v t i) q) * v t j q +
            n t q * v t k q * v t i q * spatialPartial k (v t j) q)) =
      (∑ k : Fin N, A k) -
        e * (spatialPartial i (V t) q * (P₀ t j q + m * n t q * v t j q) +
          (P₀ t i q + m * n t q * v t i q) * spatialPartial j (V t) q) := by
    have h_sep :
        -(∑ k : Fin N, v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) -
          (∑ k : Fin N, spatialPartial k (v t i) q * S₀ t k j q) -
          (∑ k : Fin N, S₀ t i k q * spatialPartial k (v t j) q) -
          (∑ k : Fin N, spatialPartial k (v t k) q) * S₀ t i j q +
          ((-m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) -
              e * spatialPartial i (V t) q) * P₀ t j q +
            v t i q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (P₀ t j) q) -
              m * (∑ k : Fin N, spatialPartial k (v t j) q * P₀ t k q) -
              m * (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t j q -
              ∑ k : Fin N, spatialPartial k (fun x ↦ S₀ t k j x) q) +
            (-m * (∑ k : Fin N, v t k q * spatialPartial k (P₀ t i) q) -
              m * (∑ k : Fin N, spatialPartial k (v t i) q * P₀ t k q) -
              m * (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t i q -
              ∑ k : Fin N, spatialPartial k (fun x ↦ S₀ t k i x) q) * v t j q +
            P₀ t i q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (v t j) q) -
              e * spatialPartial j (V t) q)) +
          m * (-(∑ k : Fin N,
                (spatialPartial k (P₀ t k) q +
                  m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q))) *
              v t i q * v t j q +
            n t q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) -
              e * spatialPartial i (V t) q) * v t j q +
            n t q * v t i q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (v t j) q) -
              e * spatialPartial j (V t) q)) +
          ∑ k : Fin N,
            (((spatialPartial k (v t k) q * S₀ t i j q +
                v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) +
              (spatialPartial k (v t i) q * S₀ t k j q +
                v t i q * spatialPartial k (fun x ↦ S₀ t k j x) q) +
              (spatialPartial k (v t j) q * S₀ t i k q +
                v t j q * spatialPartial k (fun x ↦ S₀ t k i x) q)) +
            m * (((spatialPartial k (v t k) q * v t i q +
                  v t k q * spatialPartial k (v t i) q) * P₀ t j q +
                v t k q * v t i q * spatialPartial k (P₀ t j) q) +
              ((spatialPartial k (v t k) q * v t j q +
                  v t k q * spatialPartial k (v t j) q) * P₀ t i q +
                v t k q * v t j q * spatialPartial k (P₀ t i) q) +
              ((spatialPartial k (v t i) q * v t j q +
                  v t i q * spatialPartial k (v t j) q) * P₀ t k q +
                v t i q * v t j q * spatialPartial k (P₀ t k) q)) +
            m ^ 2 * (((spatialPartial k (n t) q * v t k q +
                  n t q * spatialPartial k (v t k) q) * v t i q +
                n t q * v t k q * spatialPartial k (v t i) q) * v t j q +
              n t q * v t k q * v t i q * spatialPartial k (v t j) q)) =
        (-(∑ k : Fin N, v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) -
          (∑ k : Fin N, spatialPartial k (v t i) q * S₀ t k j q) -
          (∑ k : Fin N, S₀ t i k q * spatialPartial k (v t j) q) -
          (∑ k : Fin N, spatialPartial k (v t k) q) * S₀ t i j q -
          m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q) * P₀ t j q +
          v t i q * (-m * (∑ k : Fin N, v t k q * spatialPartial k (P₀ t j) q) -
            m * (∑ k : Fin N, spatialPartial k (v t j) q * P₀ t k q) -
            m * (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t j q -
            ∑ k : Fin N, spatialPartial k (fun x ↦ S₀ t k j x) q) +
          (-m * (∑ k : Fin N, v t k q * spatialPartial k (P₀ t i) q) -
            m * (∑ k : Fin N, spatialPartial k (v t i) q * P₀ t k q) -
            m * (∑ k : Fin N, spatialPartial k (v t k) q) * P₀ t i q -
            ∑ k : Fin N, spatialPartial k (fun x ↦ S₀ t k i x) q) * v t j q -
          P₀ t i q * (m * (∑ k : Fin N, v t k q * spatialPartial k (v t j) q)) -
          m * (∑ k : Fin N,
                (spatialPartial k (P₀ t k) q +
                  m * (spatialPartial k (n t) q * v t k q + n t q * spatialPartial k (v t k) q))) *
              v t i q * v t j q -
          m * (n t q * (m * (∑ k : Fin N, v t k q * spatialPartial k (v t i) q)) * v t j q) -
          m * (n t q * v t i q * (m * (∑ k : Fin N, v t k q * spatialPartial k (v t j) q))) +
          ∑ k : Fin N,
            (((spatialPartial k (v t k) q * S₀ t i j q +
                v t k q * spatialPartial k (fun x ↦ S₀ t i j x) q) +
              (spatialPartial k (v t i) q * S₀ t k j q +
                v t i q * spatialPartial k (fun x ↦ S₀ t k j x) q) +
              (spatialPartial k (v t j) q * S₀ t i k q +
                v t j q * spatialPartial k (fun x ↦ S₀ t k i x) q)) +
            m * (((spatialPartial k (v t k) q * v t i q +
                  v t k q * spatialPartial k (v t i) q) * P₀ t j q +
                v t k q * v t i q * spatialPartial k (P₀ t j) q) +
              ((spatialPartial k (v t k) q * v t j q +
                  v t k q * spatialPartial k (v t j) q) * P₀ t i q +
                v t k q * v t j q * spatialPartial k (P₀ t i) q) +
              ((spatialPartial k (v t i) q * v t j q +
                  v t i q * spatialPartial k (v t j) q) * P₀ t k q +
                v t i q * v t j q * spatialPartial k (P₀ t k) q)) +
            m ^ 2 * (((spatialPartial k (n t) q * v t k q +
                  n t q * spatialPartial k (v t k) q) * v t i q +
                n t q * v t k q * spatialPartial k (v t i) q) * v t j q +
              n t q * v t k q * v t i q * spatialPartial k (v t j) q))) -
          e * (spatialPartial i (V t) q * (P₀ t j q + m * n t q * v t j q) +
            (P₀ t i q + m * n t q * v t i q) * spatialPartial j (V t) q) := by
      ring
    rw [h_sep]
    congr 1
    dsimp only [A]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [h_eq_A, hA, zero_sub]
  ring

end Papers.arxiv_2308_02733
