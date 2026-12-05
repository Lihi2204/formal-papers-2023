module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwam Khapre, Kang Lyu, Andrew Yu, "Sharp
   bound for embedded eigenvalues of Dirac operators with decaying potentials",
   arXiv:2312.15866, https://arxiv.org/abs/2312.15866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Canonical Dirac Operators and Prüfer Variable Definitions

Core definitions and foundational API for one-dimensional Dirac operators in canonical form
$$L_{p,q} \begin{pmatrix} u \\ v \end{pmatrix} =
  \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \frac{d}{dx} \begin{pmatrix} u \\ v \end{pmatrix} +
  \begin{pmatrix} -p & q \\ q & p \end{pmatrix} \begin{pmatrix} u \\ v \end{pmatrix}$$
on $[0, \infty)$ with real potentials $p, q : \mathbb{R} \to \mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2312.15866».diracOp`: The formal differential expression $L_{p,q}(u, v)^T$.
- `Papers.«arxiv-2312.15866».IsDiracSol`: Carathéodory integral solution of
  $L_{p,q}(u, v)^T = \lambda (u, v)^T$ on $[0, \infty)$.
- `Papers.«arxiv-2312.15866».IsClassicalDiracSol`: Pointwise differentiable solution of
  $L_{p,q}(u, v)^T = \lambda (u, v)^T$ on $[0, \infty)$.
- `Papers.«arxiv-2312.15866».SatisfiesDiracBC`: Boundary condition
  $u(0)\sin\phi_0 - v(0)\cos\phi_0 = 0$.
- `Papers.«arxiv-2312.15866».IsDiracEigenvalue`: Eigenvalue predicate for $L_{p,q}$ on
  $L^2(0, \infty) \oplus L^2(0, \infty)$ under boundary condition $\phi_0$.
- `Papers.«arxiv-2312.15866».IsPruferVars`: Prüfer polar decomposition
  $u(x) = R(x)\cos\theta(x)$, $v(x) = R(x)\sin\theta(x)$ with $R(x) > 0$.
- `Papers.«arxiv-2312.15866».potRadius`: Euclidean potential magnitude $\sqrt{p(x)^2 + q(x)^2}$.
- `Papers.«arxiv-2312.15866».blockPotential` and `Papers.«arxiv-2312.15866».blockPhase`:
  Model building-block potential $V(x, b)$ and phase $\varphi(x, \lambda, a, \varphi_0)$.

## Source correspondence

- Equations `(do)` and `(boundarycondition)` in Section 1 of `arXiv:2312.15866`.
- Prüfer variable definitions in Section 2 of `arXiv:2312.15866`.
- Model functions `(p)` and `(phix)` in Section 3 of `arXiv:2312.15866`.
-/

public section

namespace Papers.arxiv_2312_15866

open MeasureTheory Set

/-- The canonical 1D Dirac differential expression
$L_{p,q}(u, v)^T = (-v' - p u + q v, u' + q u + p v)^T$ evaluated at `x` given derivative
values `(u', v')`. -/
@[expose] def diracOp (p q : ℝ → ℝ) (u v u' v' : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (-v' x - p x * u x + q x * v x, u' x + q x * u x + p x * v x)

theorem diracOp_def (p q : ℝ → ℝ) (u v u' v' : ℝ → ℝ) (x : ℝ) :
    diracOp p q u v u' v' x = (-v' x - p x * u x + q x * v x, u' x + q x * u x + p x * v x) :=
  rfl

@[simp]
theorem diracOp_fst (p q : ℝ → ℝ) (u v u' v' : ℝ → ℝ) (x : ℝ) :
    (diracOp p q u v u' v' x).1 = -v' x - p x * u x + q x * v x :=
  rfl

@[simp]
theorem diracOp_snd (p q : ℝ → ℝ) (u v u' v' : ℝ → ℝ) (x : ℝ) :
    (diracOp p q u v u' v' x).2 = u' x + q x * u x + p x * v x :=
  rfl

/-- Algebraically, $L_{p,q}(u, v)^T = \lambda (u, v)^T$ at a point `x` is equivalent to the
first-order system $u'(x) = (\lambda - p(x))v(x) - q(x)u(x)$ and
$v'(x) = -(\lambda + p(x))u(x) + q(x)v(x)$. -/
theorem diracOp_eq_smul_iff (p q : ℝ → ℝ) (lam : ℝ) (u v u' v' : ℝ → ℝ) (x : ℝ) :
    diracOp p q u v u' v' x = (lam * u x, lam * v x) ↔
      u' x = (lam - p x) * v x - q x * u x ∧ v' x = -(lam + p x) * u x + q x * v x := by
  simp only [diracOp_def, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨hu, hv⟩
    constructor <;> linarith

/-- Carathéodory integral solution of the canonical Dirac eigenvalue equation
$L_{p,q}(u, v)^T = \lambda (u, v)^T$ on $[0, \infty)$: $u, v$ are continuous on $[0, \infty)$ and
satisfy the integrated first-order system on every compact interval $[0, x]$ ($x \ge 0$). -/
def IsDiracSol (p q : ℝ → ℝ) (lam : ℝ) (u v : ℝ → ℝ) : Prop :=
  ContinuousOn u (Ici 0) ∧ ContinuousOn v (Ici 0) ∧
    ∀ x ≥ 0,
      IntervalIntegrable (fun t ↦ (lam - p t) * v t - q t * u t) volume 0 x ∧
      IntervalIntegrable (fun t ↦ -(lam + p t) * u t + q t * v t) volume 0 x ∧
      u x - u 0 = ∫ t in (0 : ℝ)..x, ((lam - p t) * v t - q t * u t) ∧
      v x - v 0 = ∫ t in (0 : ℝ)..x, (-(lam + p t) * u t + q t * v t)

theorem isDiracSol_iff (p q : ℝ → ℝ) (lam : ℝ) (u v : ℝ → ℝ) :
    IsDiracSol p q lam u v ↔
      ContinuousOn u (Ici 0) ∧ ContinuousOn v (Ici 0) ∧
      ∀ x ≥ 0,
        IntervalIntegrable (fun t ↦ (lam - p t) * v t - q t * u t) volume 0 x ∧
        IntervalIntegrable (fun t ↦ -(lam + p t) * u t + q t * v t) volume 0 x ∧
        u x - u 0 = ∫ t in (0 : ℝ)..x, ((lam - p t) * v t - q t * u t) ∧
        v x - v 0 = ∫ t in (0 : ℝ)..x, (-(lam + p t) * u t + q t * v t) :=
  Iff.rfl

theorem IsDiracSol.continuousOn_fst {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (h : IsDiracSol p q lam u v) : ContinuousOn u (Ici 0) :=
  h.1

theorem IsDiracSol.continuousOn_snd {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (h : IsDiracSol p q lam u v) : ContinuousOn v (Ici 0) :=
  h.2.1

theorem IsDiracSol.intervalIntegrable_fst {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (h : IsDiracSol p q lam u v) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t ↦ (lam - p t) * v t - q t * u t) volume 0 x :=
  (h.2.2 x hx).1

theorem IsDiracSol.intervalIntegrable_snd {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (h : IsDiracSol p q lam u v) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t ↦ -(lam + p t) * u t + q t * v t) volume 0 x :=
  (h.2.2 x hx).2.1

theorem IsDiracSol.integral_fst {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (h : IsDiracSol p q lam u v) {x : ℝ} (hx : 0 ≤ x) :
    u x - u 0 = ∫ t in (0 : ℝ)..x, ((lam - p t) * v t - q t * u t) :=
  (h.2.2 x hx).2.2.1

theorem IsDiracSol.integral_snd {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (h : IsDiracSol p q lam u v) {x : ℝ} (hx : 0 ≤ x) :
    v x - v 0 = ∫ t in (0 : ℝ)..x, (-(lam + p t) * u t + q t * v t) :=
  (h.2.2 x hx).2.2.2

/-- Scalar multiples and differences of Carathéodory Dirac solutions remain Carathéodory Dirac
solutions. -/
theorem IsDiracSol.sub_smul {p q : ℝ → ℝ} {lam : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ} (c : ℝ)
    (h₁ : IsDiracSol p q lam u₁ v₁) (h₂ : IsDiracSol p q lam u₂ v₂) :
    IsDiracSol p q lam (fun t ↦ u₁ t - c * u₂ t) (fun t ↦ v₁ t - c * v₂ t) := by
  refine ⟨h₁.1.sub (continuousOn_const.mul h₂.1), h₁.2.1.sub (continuousOn_const.mul h₂.2.1), ?_⟩
  intro x hx
  rcases h₁.2.2 x hx with ⟨hf₁, hg₁, hu₁, hv₁⟩
  rcases h₂.2.2 x hx with ⟨hf₂, hg₂, hu₂, hv₂⟩
  have hf : (fun t ↦ (lam - p t) * (v₁ t - c * v₂ t) - q t * (u₁ t - c * u₂ t)) =
      fun t ↦ ((lam - p t) * v₁ t - q t * u₁ t) - c * ((lam - p t) * v₂ t - q t * u₂ t) := by
    ext t; ring
  have hg : (fun t ↦ -(lam + p t) * (u₁ t - c * u₂ t) + q t * (v₁ t - c * v₂ t)) =
      fun t ↦ (-(lam + p t) * u₁ t + q t * v₁ t) - c * (-(lam + p t) * u₂ t + q t * v₂ t) := by
    ext t; ring
  rw [hf, hg]
  refine ⟨hf₁.sub (hf₂.const_mul c), hg₁.sub (hg₂.const_mul c), ?_, ?_⟩
  · rw [intervalIntegral.integral_sub hf₁ (hf₂.const_mul c),
      intervalIntegral.integral_const_mul, ← hu₁, ← hu₂]
    ring
  · rw [intervalIntegral.integral_sub hg₁ (hg₂.const_mul c),
      intervalIntegral.integral_const_mul, ← hv₁, ← hv₂]
    ring

/-- Pointwise differentiable solution of $L_{p,q}(u, v)^T = \lambda (u, v)^T$ on $[0, \infty)$. -/
def IsClassicalDiracSol (p q : ℝ → ℝ) (lam : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ x ≥ 0,
    HasDerivAt u ((lam - p x) * v x - q x * u x) x ∧
    HasDerivAt v (-(lam + p x) * u x + q x * v x) x

theorem isClassicalDiracSol_iff (p q : ℝ → ℝ) (lam : ℝ) (u v : ℝ → ℝ) :
    IsClassicalDiracSol p q lam u v ↔
      ∀ x ≥ 0,
        HasDerivAt u ((lam - p x) * v x - q x * u x) x ∧
        HasDerivAt v (-(lam + p x) * u x + q x * v x) x :=
  Iff.rfl

theorem IsClassicalDiracSol.hasDerivAt_fst {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (h : IsClassicalDiracSol p q lam u v) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt u ((lam - p x) * v x - q x * u x) x :=
  (h x hx).1

theorem IsClassicalDiracSol.hasDerivAt_snd {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (h : IsClassicalDiracSol p q lam u v) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt v (-(lam + p x) * u x + q x * v x) x :=
  (h x hx).2

/-- Self-adjoint boundary condition $u(0)\sin\phi_0 - v(0)\cos\phi_0 = 0$ at $x = 0$. -/
def SatisfiesDiracBC (φ₀ : ℝ) (u v : ℝ → ℝ) : Prop :=
  u 0 * Real.sin φ₀ - v 0 * Real.cos φ₀ = 0

@[simp]
theorem satisfiesDiracBC_iff (φ₀ : ℝ) (u v : ℝ → ℝ) :
    SatisfiesDiracBC φ₀ u v ↔ u 0 * Real.sin φ₀ - v 0 * Real.cos φ₀ = 0 :=
  Iff.rfl

/-- For $\phi_0 \in (0, \pi)$, the boundary condition $u(0)\sin\phi_0 - v(0)\cos\phi_0 = 0$ with a
non-trivial solution implies $v(0) \neq 0$ and $u(0) / v(0) = \cot\phi_0$. -/
theorem satisfiesDiracBC_div_eq_cot {φ₀ : ℝ} (hφ₀_pos : 0 < φ₀) (hφ₀_lt : φ₀ < Real.pi)
    {u v : ℝ → ℝ} (hbc : SatisfiesDiracBC φ₀ u v) (hne : u 0 ≠ 0 ∨ v 0 ≠ 0) :
    v 0 ≠ 0 ∧ u 0 / v 0 = Real.cot φ₀ := by
  have hsin : Real.sin φ₀ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hφ₀_pos hφ₀_lt)
  have hrel : u 0 * Real.sin φ₀ = v 0 * Real.cos φ₀ := sub_eq_zero.mp hbc
  have hv0 : v 0 ≠ 0 := by
    intro hv0
    rw [hv0, zero_mul] at hrel
    have hu0 : u 0 = 0 := (mul_eq_zero.mp hrel).resolve_right hsin
    exact hne.elim (fun h ↦ h hu0) (fun h ↦ h hv0)
  refine ⟨hv0, ?_⟩
  rw [Real.cot_eq_cos_div_sin, div_eq_div_iff hv0 hsin]
  linarith

/-- Real number $\lambda$ is an eigenvalue of $L_{p,q}$ on $L^2(0, \infty) \oplus L^2(0, \infty)$
under the boundary condition $u(0)\sin\phi_0 - v(0)\cos\phi_0 = 0$. -/
def IsDiracEigenvalue (p q : ℝ → ℝ) (φ₀ lam : ℝ) : Prop :=
  ∃ u v : ℝ → ℝ,
    IsDiracSol p q lam u v ∧
    SatisfiesDiracBC φ₀ u v ∧
    ¬(u =ᵐ[volume.restrict (Ioi 0)] 0 ∧ v =ᵐ[volume.restrict (Ioi 0)] 0) ∧
    MemLp u 2 (volume.restrict (Ioi 0)) ∧
    MemLp v 2 (volume.restrict (Ioi 0))

theorem isDiracEigenvalue_iff (p q : ℝ → ℝ) (φ₀ lam : ℝ) :
    IsDiracEigenvalue p q φ₀ lam ↔
      ∃ u v : ℝ → ℝ,
        IsDiracSol p q lam u v ∧
        SatisfiesDiracBC φ₀ u v ∧
        ¬(u =ᵐ[volume.restrict (Ioi 0)] 0 ∧ v =ᵐ[volume.restrict (Ioi 0)] 0) ∧
        MemLp u 2 (volume.restrict (Ioi 0)) ∧
        MemLp v 2 (volume.restrict (Ioi 0)) :=
  Iff.rfl

/-- Prüfer polar representation $(R(x), \theta(x))$ on $(0, \infty)$ for a pair $(u, v)$:
$R(x) > 0$, $u(x) = R(x)\cos\theta(x)$, and $v(x) = R(x)\sin\theta(x)$ for all $x > 0$. -/
def IsPruferVars (u v R θ : ℝ → ℝ) : Prop :=
  ∀ x > 0, 0 < R x ∧ u x = R x * Real.cos (θ x) ∧ v x = R x * Real.sin (θ x)

theorem isPruferVars_iff (u v R θ : ℝ → ℝ) :
    IsPruferVars u v R θ ↔
      ∀ x > 0, 0 < R x ∧ u x = R x * Real.cos (θ x) ∧ v x = R x * Real.sin (θ x) :=
  Iff.rfl

theorem IsPruferVars.pos {u v R θ : ℝ → ℝ} (hp : IsPruferVars u v R θ)
    {x : ℝ} (hx : 0 < x) : 0 < R x :=
  (hp x hx).1

theorem IsPruferVars.cos_eq {u v R θ : ℝ → ℝ} (hp : IsPruferVars u v R θ)
    {x : ℝ} (hx : 0 < x) : u x = R x * Real.cos (θ x) :=
  (hp x hx).2.1

theorem IsPruferVars.sin_eq {u v R θ : ℝ → ℝ} (hp : IsPruferVars u v R θ)
    {x : ℝ} (hx : 0 < x) : v x = R x * Real.sin (θ x) :=
  (hp x hx).2.2

/-- At any $x > 0$, Prüfer variables satisfy $u(x)^2 + v(x)^2 = R(x)^2$. -/
theorem IsPruferVars.sq_add_sq {u v R θ : ℝ → ℝ} (hp : IsPruferVars u v R θ)
    {x : ℝ} (hx : 0 < x) :
    u x ^ 2 + v x ^ 2 = R x ^ 2 := by
  rcases hp x hx with ⟨_, hu, hv⟩
  rw [hu, hv]
  calc
    (R x * Real.cos (θ x)) ^ 2 + (R x * Real.sin (θ x)) ^ 2
        = R x ^ 2 * (Real.cos (θ x) ^ 2 + Real.sin (θ x) ^ 2) := by ring
    _ = R x ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = R x ^ 2 := mul_one _

/-- Euclidean norm $\sqrt{p(x)^2 + q(x)^2}$ of the canonical Dirac potential pair $(p, q)$. -/
@[expose] noncomputable def potRadius (p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (p x ^ 2 + q x ^ 2)

theorem potRadius_def (p q : ℝ → ℝ) (x : ℝ) :
    potRadius p q x = Real.sqrt (p x ^ 2 + q x ^ 2) :=
  rfl

@[simp]
theorem potRadius_nonneg (p q : ℝ → ℝ) (x : ℝ) : 0 ≤ potRadius p q x :=
  Real.sqrt_nonneg _

@[simp]
theorem potRadius_zero_zero (x : ℝ) : potRadius 0 0 x = 0 := by
  simp [potRadius_def]

theorem potRadius_polar (V φ : ℝ → ℝ) (x : ℝ) :
    potRadius (fun t ↦ V t * Real.sin (φ t)) (fun t ↦ V t * Real.cos (φ t)) x = |V x| := by
  rw [potRadius_def]
  have h : (V x * Real.sin (φ x)) ^ 2 + (V x * Real.cos (φ x)) ^ 2 = V x ^ 2 := by
    calc
      (V x * Real.sin (φ x)) ^ 2 + (V x * Real.cos (φ x)) ^ 2
          = V x ^ 2 * (Real.sin (φ x) ^ 2 + Real.cos (φ x) ^ 2) := by ring
      _ = V x ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = V x ^ 2 := mul_one _
  rw [h, Real.sqrt_sq_eq_abs]

/-- Model Coulomb-type potential amplitude $V(x, b) = \frac{C}{1 + x - b}$ on $[a, \infty)$. -/
@[expose] noncomputable def blockPotential (C b x : ℝ) : ℝ :=
  C / (1 + x - b)

theorem blockPotential_def (C b x : ℝ) :
    blockPotential C b x = C / (1 + x - b) :=
  rfl

theorem blockPotential_nonneg {C b x : ℝ} (hC : 0 ≤ C) (hb : b ≤ x) :
    0 ≤ blockPotential C b x := by
  rw [blockPotential_def]
  exact div_nonneg hC (by linarith)

theorem blockPotential_pos {C b x : ℝ} (hC : 0 < C) (hb : b ≤ x) :
    0 < blockPotential C b x := by
  rw [blockPotential_def]
  exact div_pos hC (by linarith)

/-- Model phase function $\varphi(x, \lambda, a, \varphi_0) = -2\lambda(x - a) + 2\varphi_0$. -/
@[expose] def blockPhase (lam a φ₀ x : ℝ) : ℝ :=
  -2 * lam * (x - a) + 2 * φ₀

theorem blockPhase_def (lam a φ₀ x : ℝ) :
    blockPhase lam a φ₀ x = -2 * lam * (x - a) + 2 * φ₀ :=
  rfl

@[simp]
theorem blockPhase_self (lam a φ₀ : ℝ) :
    blockPhase lam a φ₀ a = 2 * φ₀ := by
  simp [blockPhase_def]

end Papers.arxiv_2312_15866
