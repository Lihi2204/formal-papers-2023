module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Ashyani, Yu-Heng Wu, Huan-Wei Hsu,
   Torbjörn E. M. Nordling, "An analysis of $\mathbb{P}$-invariance and dynamical compensation
   properties from a control perspective", arXiv:2303.10996 (v1),
   https://arxiv.org/abs/2303.10996v1, DOI: https://doi.org/10.1186/s12859-024-05718-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10996.Stability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Sontag's $\mathbb{P}$-Invariance and Positive Verification for `s`

This module formalizes Sontag's general $\mathbb{P}$-invariance framework and the positive
$\mathbb{P}$-invariance and dynamical compensation (DC) proofs for the adaptive gain scaling
parameter `s` from Section 3.2 (`\label{subsec:dc_p-invariance_result}`, Eqs. (13)–(17) and
Eq. (27)) of Ashyani, Wu, Hsu, and Nordling (`arXiv:2303.10996v1`):

1. General parameterized control system `ParamControlODE`,
   differentiable equivariance `IsPEquivariantOn`, $\mathbb{P}$-invariance `IsPInvariantOn`, and
   the theorem `trajectory_invariance_of_isPInvariantOn`
   that $\mathbb{P}$-invariance implies dynamical compensation.
2. Positive $\mathbb{P}$-invariance verification for `s ≠ 0` via `η_s(x₁, x₂) = (x₁ / s, x₂)`
   (`adaptivePI_isPEquivariant_s`, `adaptivePI_isPInvariant_s`,
   `adaptivePI_dynamicalCompensation_s`).
3. Direct variable substitution `v₁ = s x₁`, `v₂ = x₂` (Eq. (27)) and dynamical compensation
   between any two nonzero gain values `s₁` and `s₂` (`adaptivePI_variableSub_s`,
   `adaptivePI_dynamicalCompensation_s_between`).
4. Shared open-set calculus helpers (`snd_fderiv_eq_snd_of_snd_eq` and
   `exists_avoid_three_in_open`) used across Section 3.2.

## Main declarations

- `ParamControlODE`, `IsPEquivariantOn`, `IsPInvariantOn`,
  `trajectory_invariance_of_isPInvariantOn`: general $\mathbb{P}$-invariance framework.
- `adaptivePISystemS`, `etaS`, `etaSDeriv`, `hasFDerivAt_etaS`,
  `adaptivePI_isPEquivariant_s`, `adaptivePI_isPInvariant_s`,
  `adaptivePI_dynamicalCompensation_s`: $\mathbb{P}$-invariance for `s`.
- `adaptivePI_variableSub_s`, `adaptivePI_dynamicalCompensation_s_between`: variable substitution
  and rescaling invariance between arbitrary `s₁, s₂ ≠ 0`.
- `snd_fderiv_eq_snd_of_snd_eq`, `exists_avoid_three_in_open`: open-domain derivative and
  nonempty-open-set avoidance lemmas.

## Source correspondence

- `elsarticle-template-num_single_column.tex`, Section 3.2
  (`\label{subsec:dc_p-invariance_result}`, Section 3.2.1 Eqs. (15)–(17),
  Section 3.2.2 Eq. (27)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10996

open Set Filter Topology

/-- General parameterized control system `\dot{x} = f(x, u, p)`, `y = g(x, u, p)`, `x(0) = γ_p`. -/
structure ParamControlODE (X U Y P : Type*) where
  /-- State dynamics vector field `f(x, u, p)`. -/
  f : X → U → P → X
  /-- Output observation map `g(x, u, p)`. -/
  g : X → U → P → Y
  /-- Parameter-dependent initial state `γ_p`. -/
  γ : P → X

/-- Differentiable equivariance of a parameterized control system on a domain `Ω ⊆ X` from
nominal parameter `p₀` to parameter `p` (Eqs. `\label{p_invariancy_f}`–`\label{p_invariancy_g}`):
1. `f(η(x), u, p) = η_*(x) f(x, u, p₀)`,
2. `g(η(x), u, p) = g(x, u, p₀)`. -/
def IsPEquivariantOn {X U Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (sys : ParamControlODE X U Y P) (p₀ p : P) (Ω : Set X)
    (η : X → X) (η' : X → X →L[ℝ] X) : Prop :=
  (∀ x ∈ Ω, HasFDerivAt η (η' x) x) ∧
  (∀ x ∈ Ω, ∀ u : U, sys.f (η x) u p = η' x (sys.f x u p₀)) ∧
  (∀ x ∈ Ω, ∀ u : U, sys.g (η x) u p = sys.g x u p₀)

@[simp]
theorem isPEquivariantOn_iff {X U Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (sys : ParamControlODE X U Y P) (p₀ p : P) (Ω : Set X)
    (η : X → X) (η' : X → X →L[ℝ] X) :
    IsPEquivariantOn sys p₀ p Ω η η' ↔
      (∀ x ∈ Ω, HasFDerivAt η (η' x) x) ∧
      (∀ x ∈ Ω, ∀ u : U, sys.f (η x) u p = η' x (sys.f x u p₀)) ∧
      (∀ x ∈ Ω, ∀ u : U, sys.g (η x) u p = sys.g x u p₀) := Iff.rfl

/-- Sontag's $\mathbb{P}$-invariance property on a domain `Ω ⊆ X` from nominal parameter `p₀` to
parameter `p` witnessed by a differentiable transformation `η : X → X` with Fréchet derivative
`η' : X → X →L[ℝ] X`, combining `IsPEquivariantOn` with
initial-state matching `η(γ_{p₀}) = γ_p`. -/
def IsPInvariantOn {X U Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (sys : ParamControlODE X U Y P) (p₀ p : P) (Ω : Set X)
    (η : X → X) (η' : X → X →L[ℝ] X) : Prop :=
  IsPEquivariantOn sys p₀ p Ω η η' ∧
  sys.γ p₀ ∈ Ω ∧
  η (sys.γ p₀) = sys.γ p

@[simp]
theorem isPInvariantOn_iff {X U Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (sys : ParamControlODE X U Y P) (p₀ p : P) (Ω : Set X)
    (η : X → X) (η' : X → X →L[ℝ] X) :
    IsPInvariantOn sys p₀ p Ω η η' ↔
      IsPEquivariantOn sys p₀ p Ω η η' ∧
      sys.γ p₀ ∈ Ω ∧
      η (sys.γ p₀) = sys.γ p := Iff.rfl

theorem IsPInvariantOn.isPEquivariantOn {X U Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {sys : ParamControlODE X U Y P} {p₀ p : P} {Ω : Set X}
    {η : X → X} {η' : X → X →L[ℝ] X}
    (h : IsPInvariantOn sys p₀ p Ω η η') :
    IsPEquivariantOn sys p₀ p Ω η η' :=
  h.1

/-- $\mathbb{P}$-invariance implies dynamical compensation (DC): if `x(t)` solves the nominal IVP
at `p₀` within `Ω` on `I`, then `x̃(t) = η(x(t))` solves the perturbed IVP at `p` and yields the
exact same output `g(x̃(t), u(t), p) = g(x(t), u(t), p₀)` for all `t ∈ I`. -/
theorem trajectory_invariance_of_isPInvariantOn {X U Y P : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {sys : ParamControlODE X U Y P} {p₀ p : P} {Ω : Set X}
    {η : X → X} {η' : X → X →L[ℝ] X}
    (hpinv : IsPInvariantOn sys p₀ p Ω η η')
    {I : Set ℝ} {u : ℝ → U} {x : ℝ → X}
    (hxΩ : ∀ t ∈ I, x t ∈ Ω)
    (hode : ∀ t ∈ I, HasDerivWithinAt x (sys.f (x t) (u t) p₀) I t)
    (hinit : x 0 = sys.γ p₀) :
    let xTilde : ℝ → X := fun t ↦ η (x t)
    (∀ t ∈ I, HasDerivWithinAt xTilde (sys.f (xTilde t) (u t) p) I t) ∧
      xTilde 0 = sys.γ p ∧
      ∀ t ∈ I, sys.g (xTilde t) (u t) p = sys.g (x t) (u t) p₀ := by
  obtain ⟨⟨hdiff, hf, hg⟩, _, hγ⟩ := hpinv
  refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ hg (x t) (hxΩ t ht) (u t)⟩
  · have hcomp := (hdiff (x t) (hxΩ t ht)).comp_hasDerivWithinAt t (hode t ht)
    rw [← hf (x t) (hxΩ t ht) (u t)] at hcomp
    exact hcomp
  · dsimp only
    rw [hinit, hγ]

/-- On an open domain `Ω ⊆ ℝ × ℝ`, if `(η x).2 = x.2` identically on `Ω`, then the second
component of the Jacobian `η' x v` equals `v.2` for all `x ∈ Ω` and `v : ℝ × ℝ`. -/
theorem snd_fderiv_eq_snd_of_snd_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hdiff : ∀ x ∈ Ω, HasFDerivAt η (η' x) x)
    (hη2 : ∀ x ∈ Ω, (η x).2 = x.2) :
    ∀ x ∈ Ω, ∀ v : ℝ × ℝ, (η' x v).2 = v.2 := by
  intro x hx v
  have heq : (fun p : ℝ × ℝ ↦ (η p).2) =ᶠ[𝓝 x] (fun p : ℝ × ℝ ↦ p.2) :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) (fun p hp ↦ hη2 p hp)
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (η p).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (η' x)) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x (hdiff x hx)
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact DFunLike.congr_fun ((hd1.congr_of_eventuallyEq heq.symm).unique hd2) v

/-- Every nonempty open set `Ω ⊆ ℝ × ℝ` contains a point `p = (p.1, p.2)` avoiding a prescribed
first coordinate `a₀` and two prescribed second coordinates `b₁, b₂`. -/
theorem exists_avoid_three_in_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (a₀ b₁ b₂ : ℝ) : ∃ p ∈ Ω, p.1 ≠ a₀ ∧ p.2 ≠ b₁ ∧ p.2 ≠ b₂ := by
  obtain ⟨⟨u, v⟩, huv⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ (u, v) huv
  have hmem : ∀ dx dy : ℝ, |dx| < δ → |dy| < δ → (u + dx, v + dy) ∈ Ω := by
    intro dx dy hdx hdy
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simpa [Real.dist_eq] using And.intro hdx hdy
  have h4 : |δ / 4| < δ := by
    rw [abs_of_pos (by positivity)]
    linarith
  have h2 : |δ / 2| < δ := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hdx : ∃ dx : ℝ, |dx| < δ ∧ u + dx ≠ a₀ := by
    by_cases h : u = a₀
    · refine ⟨δ / 2, h2, ?_⟩
      linarith
    · exact ⟨0, by simp [hδ], by simpa using h⟩
  have hdy : ∃ dy : ℝ, |dy| < δ ∧ v + dy ≠ b₁ ∧ v + dy ≠ b₂ := by
    by_cases h10 : v = b₁
    · by_cases h2' : v + δ / 4 = b₂
      · refine ⟨δ / 2, h2, ?_, ?_⟩ <;> linarith
      · refine ⟨δ / 4, h4, ?_, h2'⟩
        linarith
    · by_cases h20 : v = b₂
      · by_cases h1 : v + δ / 4 = b₁
        · refine ⟨δ / 2, h2, ?_, ?_⟩ <;> linarith
        · refine ⟨δ / 4, h4, h1, ?_⟩
          linarith
      · exact ⟨0, by simp [hδ], by simpa using h10, by simpa using h20⟩
  obtain ⟨dx, hdx_lt, hdx_ne⟩ := hdx
  obtain ⟨dy, hdy_lt, hdy_ne1, hdy_ne2⟩ := hdy
  exact ⟨(u + dx, v + dy), hmem dx dy hdx_lt hdy_lt, hdx_ne, hdy_ne1, hdy_ne2⟩

/-- Adaptive PI system parameterized by gain `s`, in coordinates `(x₁, x₂) = (z, y)` with
output `g(x₁, x₂) = x₂` and initial state at the interior equilibrium `E₂(s)`. -/
noncomputable def adaptivePISystemS (b c l r₀ d₀ : ℝ) :
    ParamControlODE (ℝ × ℝ) (ℝ × ℝ) ℝ ℝ where
  f x u s := (-c * x.1 * (u.1 - x.2), b * x.2 + u.2 + s * x.1 * (l * u.1 - x.2))
  g x _ _ := x.2
  γ s := ((d₀ + b * r₀) / (s * r₀ * (1 - l)), r₀)

/-- State-space equivariance transformation `η_s(x₁, x₂) = (x₁ / s, x₂)` for parameter `s`. -/
noncomputable def etaS (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 / s, x.2)

/-- Jacobian linear map `(η_s)_*(x₁, x₂) = diag(1 / s, 1)` of `etaS s`. -/
noncomputable def etaSDeriv (s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (s⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `etaS s` has constant Fréchet derivative `etaSDeriv s` everywhere on `ℝ × ℝ`. -/
theorem hasFDerivAt_etaS (s : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (etaS s) (etaSDeriv s) x := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 / s) (s⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    simpa [div_eq_inv_mul] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul s⁻¹
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact h1.prodMk h2

/-- The adaptive PI feedback system satisfies equivariance (`IsPEquivariantOn`) with respect to
any nonzero parameter `s` across the entire state space `ℝ²` (Section 3.2.1, Eqs. (15)–(17)). -/
theorem adaptivePI_isPEquivariant_s (b c l r₀ d₀ s : ℝ) (hs : s ≠ 0) :
    IsPEquivariantOn (adaptivePISystemS b c l r₀ d₀) 1 s univ (etaS s) (fun _ ↦ etaSDeriv s) := by
  refine ⟨fun x _ ↦ hasFDerivAt_etaS s x, fun x _ u ↦ ?_, fun _ _ _ ↦ rfl⟩
  ext <;> simp only [adaptivePISystemS, etaS, etaSDeriv, ContinuousLinearMap.prod_apply,
    FunLike.coe_smul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  · field_simp
  · rw [mul_div_cancel₀ x.1 hs]
    ring

/-- The adaptive PI feedback system has the $\mathbb{P}$-invariance property with respect to
any nonzero parameter `s` (`s₀ = 1`, `r₀ ≠ 0`, `l ≠ 1`) across the entire state space `ℝ²`
(Section 3.2.1, Eqs. (15)–(17)). -/
theorem adaptivePI_isPInvariant_s (b c l r₀ d₀ s : ℝ) (hs : s ≠ 0) (hr₀ : r₀ ≠ 0) (hl : l ≠ 1) :
    IsPInvariantOn (adaptivePISystemS b c l r₀ d₀) 1 s univ (etaS s) (fun _ ↦ etaSDeriv s) := by
  refine ⟨adaptivePI_isPEquivariant_s b c l r₀ d₀ s hs, trivial, ?_⟩
  have hl' : 1 - l ≠ 0 := sub_ne_zero.mpr hl.symm
  ext <;> simp only [adaptivePISystemS, etaS]
  field_simp

/-- Dynamical compensation of the adaptive PI system with respect to `s ≠ 0`: starting from the
nominal equilibrium `γ(1)`, the trajectory `(z(t) / s, y(t))` solves the parameter-`s` ODE
system from `γ(s)` and produces the identical output `y(t)` for arbitrary time-varying inputs
`(r(t), d(t))`. -/
theorem adaptivePI_dynamicalCompensation_s (b c l r₀ d₀ s : ℝ)
    (hs : s ≠ 0) (hr₀ : r₀ ≠ 0) (hl : l ≠ 1)
    {I : Set ℝ} {r d z y : ℝ → ℝ}
    (hode : ∀ t ∈ I,
      HasDerivWithinAt (fun τ ↦ (z τ, y τ))
        ((adaptivePISystemS b c l r₀ d₀).f (z t, y t) (r t, d t) 1) I t)
    (hinit : (z 0, y 0) = (adaptivePISystemS b c l r₀ d₀).γ 1) :
    (∀ t ∈ I,
      HasDerivWithinAt (fun τ ↦ (z τ / s, y τ))
        ((adaptivePISystemS b c l r₀ d₀).f (z t / s, y t) (r t, d t) s) I t) ∧
      (z 0 / s, y 0) = (adaptivePISystemS b c l r₀ d₀).γ s := by
  have h := trajectory_invariance_of_isPInvariantOn
    (adaptivePI_isPInvariant_s b c l r₀ d₀ s hs hr₀ hl) (fun _ _ ↦ trivial) hode hinit
  exact ⟨h.1, h.2.1⟩

/-- Direct variable substitution `v₁ = s x₁`, `v₂ = x₂` (Section 3.2.2, Eq. (27)):
`v₁, v₂` satisfy the `s = 1` adaptive PI equations with identical output `y = v₂ = x₂`. -/
theorem adaptivePI_variableSub_s (P : AdaptivePI) {r d x₁ x₂ : ℝ → ℝ}
    (hsol : IsAdaptivePISol P r d x₂ x₁) :
    IsAdaptivePISol { P with s := 1 } r d x₂ (fun t ↦ P.s * x₁ t) := by
  rw [isAdaptivePISol_iff] at hsol ⊢
  intro t
  obtain ⟨hy, hx⟩ := hsol t
  refine ⟨?_, ?_⟩
  · convert hy using 1
    ring
  · convert hx.const_mul P.s using 1
    ring

/-- Dynamical compensation between any two nonzero gains `s₁` and `s₂` for arbitrary time-varying
inputs `(r(t), d(t))`: if `(y, z)` solves the adaptive PI system at gain `s₁` initialized at
`E₂(s₁)`, then `(y, (s₁ / s₂) * z)` solves the system at gain `s₂` initialized at `E₂(s₂)` with
the exact same output trajectory `y(t)`. -/
theorem adaptivePI_dynamicalCompensation_s_between (P : AdaptivePI) (hs₁ : P.s ≠ 0) {s₂ : ℝ}
    (hs₂ : s₂ ≠ 0) {r₀ d₀ : ℝ} (hr₀ : r₀ ≠ 0) (hl : P.l ≠ 1) {r d y z : ℝ → ℝ}
    (hsol : IsAdaptivePISol P r d y z)
    (hinit : (y 0, z 0) = equilibrium2 P r₀ d₀) :
    IsAdaptivePISol { P with s := s₂ } r d y (fun t ↦ (P.s / s₂) * z t) ∧
      (y 0, (P.s / s₂) * z 0) = equilibrium2 { P with s := s₂ } r₀ d₀ := by
  have hl' : 1 - P.l ≠ 0 := sub_ne_zero.mpr hl.symm
  have h1 := adaptivePI_variableSub_s P hsol
  rw [isAdaptivePISol_iff] at h1 ⊢
  refine ⟨fun t ↦ ?_, ?_⟩
  · obtain ⟨hy, hx⟩ := h1 t
    refine ⟨?_, ?_⟩
    · convert hy using 1
      dsimp only
      field_simp
    · have hx' := hx.const_mul s₂⁻¹
      have hfn : (fun τ ↦ s₂⁻¹ * (P.s * z τ)) = (fun τ ↦ (P.s / s₂) * z τ) := by
        ext τ
        ring
      rw [hfn] at hx'
      convert hx' using 1
      dsimp only
      field_simp
  · rw [equilibrium2_def] at hinit ⊢
    have hy0 : y 0 = r₀ := congrArg Prod.fst hinit
    have hz0 : z 0 = (d₀ + P.b * r₀) / (P.s * r₀ * (1 - P.l)) := congrArg Prod.snd hinit
    refine Prod.ext hy0 ?_
    dsimp only
    rw [hz0]
    field_simp

/-- Any solution `(y, z)` of `IsAdaptivePISol` whose output remains constant at `y(t) = r` on
`[0, T]` (`T > 0`) must start at the exact equilibrium `(y(0), z(0)) = equilibrium2 P r d`. -/
theorem eq_equilibrium2_of_y_const {P : AdaptivePI} (hs : P.s ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (hl : P.l ≠ 1) {d T : ℝ} (hT : 0 < T) {y z : ℝ → ℝ}
    (hsol : IsAdaptivePISol P (fun _ ↦ r) (fun _ ↦ d) y z)
    (hy_const : ∀ t ∈ Icc (0 : ℝ) T, y t = r) :
    (y 0, z 0) = equilibrium2 P r d := by
  have hsol' := (isAdaptivePISol_iff P (fun _ ↦ r) (fun _ ↦ d) y z).mp hsol
  have hl' : 1 - P.l ≠ 0 := sub_ne_zero.mpr hl.symm
  have ht2 : T / 2 ∈ Ioo (0 : ℝ) T := ⟨half_pos hT, half_lt_self hT⟩
  have hIoo_nhds : Ioo (0 : ℝ) T ∈ 𝓝 (T / 2) := isOpen_Ioo.mem_nhds ht2
  have hy_ev : y =ᶠ[𝓝 (T / 2)] fun _ ↦ r :=
    Filter.eventuallyEq_of_mem hIoo_nhds (fun t ht ↦ hy_const t (Ioo_subset_Icc_self ht))
  have hdy : deriv y (T / 2) = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hy_ev, deriv_const]
  have hdy_ode : deriv y (T / 2) = P.b * y (T / 2) + d + P.s * z (T / 2) * (P.l * r - y (T / 2)) :=
    (hsol' (T / 2)).1.deriv
  have hz_const_open : EqOn z (fun _ ↦ z (T / 2)) (Ioo (0 : ℝ) T) := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ _ ↦ (hsol' τ).2.differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        rw [(hsol' τ).2.deriv, hy_const τ (Ioo_subset_Icc_self hτ)]
        simp)
      ht ht2
  have hz_lim : Tendsto z (𝓝[Ioo (0 : ℝ) T] 0) (𝓝 (z (T / 2))) :=
    tendsto_const_nhds.congr' hz_const_open.symm.eventuallyEq_nhdsWithin
  have h0_mem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) T) := by
    rw [closure_Ioo hT.ne]
    exact left_mem_Icc.mpr hT.le
  have : NeBot (𝓝[Ioo (0 : ℝ) T] 0) := mem_closure_iff_nhdsWithin_neBot.mp h0_mem
  have hz_cont0 : Tendsto z (𝓝[Ioo (0 : ℝ) T] 0) (𝓝 (z 0)) :=
    (hsol' 0).2.continuousAt.continuousWithinAt
  have hz0_eq : z (T / 2) = z 0 := tendsto_nhds_unique hz_lim hz_cont0
  have hy_val : y (T / 2) = r := hy_const (T / 2) (Ioo_subset_Icc_self ht2)
  rw [hdy, hy_val, hz0_eq] at hdy_ode
  have hz0 : z 0 = (d + P.b * r) / (P.s * r * (1 - P.l)) := by
    field_simp
    linarith
  rw [equilibrium2_def]
  exact Prod.ext (hy_const 0 (left_mem_Icc.mpr hT.le)) hz0

end Papers.arxiv_2303_10996
