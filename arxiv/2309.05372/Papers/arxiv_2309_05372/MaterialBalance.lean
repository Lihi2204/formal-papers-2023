module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Ibraguimov, E. Zakirov, I. Indrupskiy,
   D. Anikeev, A. Zhaglova, "Peaceman Well Block Problem For Time-Dependent Flows of
   Compressible Fluid", arXiv:2309.05372v1, https://arxiv.org/abs/2309.05372v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Material Balance Equations and Directional Symmetry

Formalizes Sections 1 and 2.1 of Ibraguimov, Zakirov, Indrupskiy, Anikeev, and Zhaglova,
*Peaceman Well Block Problem For Time-Dependent Flows of Compressible Fluid* (`arXiv:2309.05372`):
the four-directional algebraic material balance system around a well block, directional
symmetry constraints (`+, -`), reductions to 1-D and isotropic 2-D material balance laws, the
general parametric material balance equation, and its specialization to a 1-D finite-difference
grid.

## Main declarations

- `IsDirectionalMaterialBalance`: four-direction algebraic material balance equations
  (`\eqref{Mat-Bal-Alg}`).
- `HasDirectionalSymmetry`: directional symmetry constraints w.r.t. `+` and `-`
  (Definition `\ref{direc-sym}`).
- `directional_balance_symmetric_x` / `directional_balance_symmetric_y`: exact directional
  sums along the `x` and `y` axes under symmetry.
- `directional_balance_reduce_1d` / `directional_balance_reduce_2d_isotropic`: exact
  reductions to 1-D and isotropic 2-D material balance equations.
- `IsParametricMaterialBalance`, `IsTimeDependent1DMaterialBalance`,
  `parametric_mb_iff_timeDependent1D`: equivalence between the general parametric material
  balance (`\eqref{1-D MB}`) and the 1-D time-dependent material balance (`\eqref{1-D MB-t}`)
  and finite-difference scheme (`\eqref{MB-fin-dif-1D}`).

## Source correspondence

- `Archive-RUDN-NNP.tex`:
  - System `\eqref{Mat-Bal-Alg}` (lines 194–199), totals `\eqref{qx+qy}` (lines 202–208).
  - Definition `\ref{direc-sym}` (lines 210–237), equations `\eqref{MB-A-Sym-x}`,
    `\eqref{MB-A-Sym-y}`, `\eqref{MB-A-Sym-1-D}`, `\eqref{Mat-Bal-Alg-Sym-in all- isotr}`
    (lines 241–255).
  - General parametric material balance `\eqref{1-D MB}` (line 280), finite-difference
    coefficients `\eqref{notation-MB}`–`\eqref{notation-delta}` (lines 384–396), and 1-D
    time-dependent material balance `\eqref{1-D MB-t}` / `\eqref{MB-fin-dif-1D}`
    (lines 419–427).

## Formalization notes

- In Equations (1.4)–(1.5) (`\eqref{Mat-Bal-Alg}`, lines 196–197), the printed right-hand
  accumulation terms repeat `p_{-r_0, 0}` rather than the directional pressures `p_{r_0, 0}` and
  `p_{0, -r_0}`. `IsDirectionalMaterialBalance` uses `p_r0_posx` and `p_r0_negy` so that both the
  `x`- and `y`-axis symmetric sums follow directly from `HasDirectionalSymmetry`.
- In Equations (1.14)–(1.17) (`\eqref{MB-A-Sym-x}`–`\eqref{Mat-Bal-Alg-Sym-in all- isotr}`,
  lines 242–254), summing `Q_x^- + Q_x^+` with `Q_x^- = Q_x^+ = Q_x / 2` yields `Q_x` (and `Q` in
  2-D) rather than `2 * Q_x` (and `4 * Q`).
- See `README.md#formalization-notes` and `Papers/arxiv_2309_05372/ErrataExamples.lean` for
  compiling witnesses of these discrepancies.
-/

public section

namespace Papers.arxiv_2309_05372

/-- Four-directional algebraic material balance equations (Equations (1.3)–(1.6),
`\eqref{Mat-Bal-Alg}`) on the central well block and its four orthogonal neighbors `(±1, 0)` and
`(0, ±1)` over time step `τ`, with each direction's accumulation term using its corresponding
directional well-block pressure. -/
def IsDirectionalMaterialBalance (Kx_neg Kx_pos Ky_neg Ky_pos Qx_neg Qx_pos Qy_neg Qy_pos τ : ℝ)
    (p_r0_negx p_r0_posx p_r0_negy p_r0_posy : ℝ → ℝ)
    (p1_negx p1_posx p1_negy p1_posy : ℝ → ℝ)
    (qx_neg qx_pos qy_neg qy_pos : ℝ → ℝ) : Prop :=
  ∀ s : ℝ,
    τ * Kx_neg * (p_r0_negx s - p1_negx s) =
      τ * qx_neg s + Qx_neg * (p_r0_negx (s + τ) - p_r0_negx s) ∧
    τ * Kx_pos * (p_r0_posx s - p1_posx s) =
      τ * qx_pos s + Qx_pos * (p_r0_posx (s + τ) - p_r0_posx s) ∧
    τ * Ky_neg * (p_r0_negy s - p1_negy s) =
      τ * qy_neg s + Qy_neg * (p_r0_negy (s + τ) - p_r0_negy s) ∧
    τ * Ky_pos * (p_r0_posy s - p1_posy s) =
      τ * qy_pos s + Qy_pos * (p_r0_posy (s + τ) - p_r0_posy s)

/-- Directional symmetry constraints with respect to `+` and `-` (Definition `\ref{direc-sym}`,
items (i)–(v), `\eqref{qx+-Kx+-sym}`–`\eqref{p-y-dir}`). -/
def HasDirectionalSymmetry (Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky : ℝ)
    (Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy : ℝ)
    (p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y : ℝ → ℝ)
    (p1_negx p1_posx p1_negy p1_posy p1_x p1_y : ℝ → ℝ)
    (qx_neg qx_pos qy_neg qy_pos qx qy : ℝ → ℝ) : Prop :=
  (Kx_neg = Kx ∧ Kx_pos = Kx ∧ Ky_neg = Ky ∧ Ky_pos = Ky) ∧
  (∀ s, qx_neg s = qx s / 2 ∧ qx_pos s = qx s / 2 ∧
        qy_neg s = qy s / 2 ∧ qy_pos s = qy s / 2) ∧
  (Qx_neg = Qx / 2 ∧ Qx_pos = Qx / 2 ∧ Qy_neg = Qy / 2 ∧ Qy_pos = Qy / 2) ∧
  (∀ s, p_r0_negx s = p_r0_x s ∧ p_r0_posx s = p_r0_x s ∧
        p1_negx s = p1_x s ∧ p1_posx s = p1_x s) ∧
  (∀ s, p_r0_negy s = p_r0_y s ∧ p_r0_posy s = p_r0_y s ∧
        p1_negy s = p1_y s ∧ p1_posy s = p1_y s)

/-- Symmetric `x`-direction material balance equation (`\eqref{MB-A-Sym-x}` with exact total
compressibility coefficient `Q_x = Q_x^- + Q_x^+`). -/
def IsSymmetricXMaterialBalance (Kx Qx τ : ℝ) (p_r0_x p1_x qx : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, τ * 2 * Kx * (p_r0_x s - p1_x s) = τ * qx s + Qx * (p_r0_x (s + τ) - p_r0_x s)

@[simp]
theorem isDirectionalMaterialBalance_iff
    (Kx_neg Kx_pos Ky_neg Ky_pos Qx_neg Qx_pos Qy_neg Qy_pos τ : ℝ)
    (p_r0_negx p_r0_posx p_r0_negy p_r0_posy : ℝ → ℝ)
    (p1_negx p1_posx p1_negy p1_posy : ℝ → ℝ)
    (qx_neg qx_pos qy_neg qy_pos : ℝ → ℝ) :
    IsDirectionalMaterialBalance Kx_neg Kx_pos Ky_neg Ky_pos Qx_neg Qx_pos Qy_neg Qy_pos τ
      p_r0_negx p_r0_posx p_r0_negy p_r0_posy p1_negx p1_posx p1_negy p1_posy
      qx_neg qx_pos qy_neg qy_pos ↔
      ∀ s : ℝ,
        τ * Kx_neg * (p_r0_negx s - p1_negx s) =
          τ * qx_neg s + Qx_neg * (p_r0_negx (s + τ) - p_r0_negx s) ∧
        τ * Kx_pos * (p_r0_posx s - p1_posx s) =
          τ * qx_pos s + Qx_pos * (p_r0_posx (s + τ) - p_r0_posx s) ∧
        τ * Ky_neg * (p_r0_negy s - p1_negy s) =
          τ * qy_neg s + Qy_neg * (p_r0_negy (s + τ) - p_r0_negy s) ∧
        τ * Ky_pos * (p_r0_posy s - p1_posy s) =
          τ * qy_pos s + Qy_pos * (p_r0_posy (s + τ) - p_r0_posy s) := by
  unfold IsDirectionalMaterialBalance
  rfl

@[simp]
theorem hasDirectionalSymmetry_iff (Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky : ℝ)
    (Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy : ℝ)
    (p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y : ℝ → ℝ)
    (p1_negx p1_posx p1_negy p1_posy p1_x p1_y : ℝ → ℝ)
    (qx_neg qx_pos qy_neg qy_pos qx qy : ℝ → ℝ) :
    HasDirectionalSymmetry Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky
      Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy
      p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y
      p1_negx p1_posx p1_negy p1_posy p1_x p1_y
      qx_neg qx_pos qy_neg qy_pos qx qy ↔
      (Kx_neg = Kx ∧ Kx_pos = Kx ∧ Ky_neg = Ky ∧ Ky_pos = Ky) ∧
      (∀ s, qx_neg s = qx s / 2 ∧ qx_pos s = qx s / 2 ∧
            qy_neg s = qy s / 2 ∧ qy_pos s = qy s / 2) ∧
      (Qx_neg = Qx / 2 ∧ Qx_pos = Qx / 2 ∧ Qy_neg = Qy / 2 ∧ Qy_pos = Qy / 2) ∧
      (∀ s, p_r0_negx s = p_r0_x s ∧ p_r0_posx s = p_r0_x s ∧
            p1_negx s = p1_x s ∧ p1_posx s = p1_x s) ∧
      (∀ s, p_r0_negy s = p_r0_y s ∧ p_r0_posy s = p_r0_y s ∧
            p1_negy s = p1_y s ∧ p1_posy s = p1_y s) := by
  unfold HasDirectionalSymmetry
  rfl

@[simp]
theorem isSymmetricXMaterialBalance_iff (Kx Qx τ : ℝ) (p_r0_x p1_x qx : ℝ → ℝ) :
    IsSymmetricXMaterialBalance Kx Qx τ p_r0_x p1_x qx ↔
      ∀ s : ℝ, τ * 2 * Kx * (p_r0_x s - p1_x s) = τ * qx s + Qx * (p_r0_x (s + τ) - p_r0_x s) := by
  unfold IsSymmetricXMaterialBalance
  rfl

/-- Symmetric `y`-direction material balance equation (`\eqref{MB-A-Sym-y}` with exact total
compressibility coefficient `Q_y = Q_y^- + Q_y^+`). -/
def IsSymmetricYMaterialBalance (Ky Qy τ : ℝ) (p_r0_y p1_y qy : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, τ * 2 * Ky * (p_r0_y s - p1_y s) = τ * qy s + Qy * (p_r0_y (s + τ) - p_r0_y s)

/-- Isotropic 2-D material balance equation (`\eqref{Mat-Bal-Alg-Sym-in all- isotr}` with exact
total compressibility coefficient `Q = Q_x + Q_y`). -/
def IsIsotropic2DMaterialBalance (K Q τ : ℝ) (p_r0 p1 q : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, τ * 4 * K * (p_r0 s - p1 s) = τ * q s + Q * (p_r0 (s + τ) - p_r0 s)

/-- Summing the `+x` and `-x` directional balance equations under `HasDirectionalSymmetry`
yields `IsSymmetricXMaterialBalance`. -/
theorem directional_balance_symmetric_x
    {Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy τ : ℝ}
    {p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y : ℝ → ℝ}
    {p1_negx p1_posx p1_negy p1_posy p1_x p1_y : ℝ → ℝ}
    {qx_neg qx_pos qy_neg qy_pos qx qy : ℝ → ℝ}
    (hmb : IsDirectionalMaterialBalance Kx_neg Kx_pos Ky_neg Ky_pos Qx_neg Qx_pos Qy_neg Qy_pos τ
      p_r0_negx p_r0_posx p_r0_negy p_r0_posy p1_negx p1_posx p1_negy p1_posy
      qx_neg qx_pos qy_neg qy_pos)
    (hsym : HasDirectionalSymmetry Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky
      Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy
      p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y
      p1_negx p1_posx p1_negy p1_posy p1_x p1_y
      qx_neg qx_pos qy_neg qy_pos qx qy) :
    IsSymmetricXMaterialBalance Kx Qx τ p_r0_x p1_x qx := by
  intro s
  rcases hmb s with ⟨hx_neg, hx_pos, _, _⟩
  rcases hsym with ⟨⟨hK1, hK2, _, _⟩, hq, ⟨hQ1, hQ2, _, _⟩, hp_x, _⟩
  rcases hq s with ⟨hqx1, hqx2, _, _⟩
  rcases hp_x s with ⟨hpr1, hpr2, hp11, hp12⟩
  rcases hp_x (s + τ) with ⟨hpr1_tau, hpr2_tau, _, _⟩
  rw [hK1, hqx1, hQ1, hpr1, hp11, hpr1_tau] at hx_neg
  rw [hK2, hqx2, hQ2, hpr2, hp12, hpr2_tau] at hx_pos
  linarith

/-- Summing the `+y` and `-y` directional balance equations under `HasDirectionalSymmetry`
yields `IsSymmetricYMaterialBalance`. -/
theorem directional_balance_symmetric_y
    {Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy τ : ℝ}
    {p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y : ℝ → ℝ}
    {p1_negx p1_posx p1_negy p1_posy p1_x p1_y : ℝ → ℝ}
    {qx_neg qx_pos qy_neg qy_pos qx qy : ℝ → ℝ}
    (hmb : IsDirectionalMaterialBalance Kx_neg Kx_pos Ky_neg Ky_pos Qx_neg Qx_pos Qy_neg Qy_pos τ
      p_r0_negx p_r0_posx p_r0_negy p_r0_posy p1_negx p1_posx p1_negy p1_posy
      qx_neg qx_pos qy_neg qy_pos)
    (hsym : HasDirectionalSymmetry Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky
      Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy
      p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y
      p1_negx p1_posx p1_negy p1_posy p1_x p1_y
      qx_neg qx_pos qy_neg qy_pos qx qy) :
    IsSymmetricYMaterialBalance Ky Qy τ p_r0_y p1_y qy := by
  intro s
  rcases hmb s with ⟨_, _, hy_neg, hy_pos⟩
  rcases hsym with ⟨⟨_, _, hK3, hK4⟩, hq, ⟨_, _, hQ3, hQ4⟩, _, hp_y⟩
  rcases hq s with ⟨_, _, hqy1, hqy2⟩
  rcases hp_y s with ⟨hpr3, hpr4, hp13, hp14⟩
  rcases hp_y (s + τ) with ⟨hpr3_tau, hpr4_tau, _, _⟩
  rw [hK3, hqy1, hQ3, hpr3, hp13, hpr3_tau] at hy_neg
  rw [hK4, hqy2, hQ4, hpr4, hp14, hpr4_tau] at hy_pos
  linarith

/-- Reduction of the symmetric 2-D directional system to the 1-D material balance equation
(`\eqref{MB-A-Sym-1-D}`) when the `y`-direction flow and pressure variations vanish. -/
theorem directional_balance_reduce_1d
    {Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy τ : ℝ}
    {p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y : ℝ → ℝ}
    {p1_negx p1_posx p1_negy p1_posy p1_x p1_y : ℝ → ℝ}
    {qx_neg qx_pos qy_neg qy_pos qx qy : ℝ → ℝ}
    (hmb : IsDirectionalMaterialBalance Kx_neg Kx_pos Ky_neg Ky_pos Qx_neg Qx_pos Qy_neg Qy_pos τ
      p_r0_negx p_r0_posx p_r0_negy p_r0_posy p1_negx p1_posx p1_negy p1_posy
      qx_neg qx_pos qy_neg qy_pos)
    (hsym : HasDirectionalSymmetry Kx_neg Kx_pos Ky_neg Ky_pos Kx Ky
      Qx_neg Qx_pos Qy_neg Qy_pos Qx Qy
      p_r0_negx p_r0_posx p_r0_negy p_r0_posy p_r0_x p_r0_y
      p1_negx p1_posx p1_negy p1_posy p1_x p1_y
      qx_neg qx_pos qy_neg qy_pos qx qy) :
    IsSymmetricXMaterialBalance Kx Qx τ p_r0_x p1_x qx :=
  directional_balance_symmetric_x hmb hsym

/-- Reduction of the symmetric `x`- and `y`-direction material balance laws to the isotropic
2-D material balance equation (`\eqref{Mat-Bal-Alg-Sym-in all- isotr}`) when `Kx = Ky = K`,
`p_r0_x = p_r0_y = p_r0`, `p1_x = p1_y = p1`, `q = qx + qy`, and `Q = Qx + Qy`. -/
theorem directional_balance_reduce_2d_isotropic
    {K Qx Qy τ : ℝ} {p_r0 p1 qx qy : ℝ → ℝ}
    (hx : IsSymmetricXMaterialBalance K Qx τ p_r0 p1 qx)
    (hy : IsSymmetricYMaterialBalance K Qy τ p_r0 p1 qy) :
    IsIsotropic2DMaterialBalance K (Qx + Qy) τ p_r0 p1 (fun s ↦ qx s + qy s) := by
  intro s
  have h1 := hx s
  have h2 := hy s
  dsimp only
  linarith

/-- General algebraic parametric material balance equation (`\eqref{1-D MB}`, line 280):
`τ * (J_{1,0}^p * (p_0(s) - p_1(s)) - I_q(s) * q(s)) = L_q^{p_0} * (p_0(s + τ) - p_0(s))`. -/
def IsParametricMaterialBalance (J10 Lq τ : ℝ) (Iq p_0 p_1 q : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, τ * (J10 * (p_0 s - p_1 s) - Iq s * q s) = Lq * (p_0 (s + τ) - p_0 s)

/-- Time-dependent 1-D material balance equation (`\eqref{1-D MB-t}`, line 420) with production
rate `q(s)` (positive for extraction, hence `-q(s) * Δ` on the right-hand side):
`2 * K * (p_0(s) - p_1(s)) = -q(s) * Δ + C^0 * ((p_0(s + τ) - p_0(s)) / τ) * Δ ^ 2`. -/
def IsTimeDependent1DMaterialBalance (K C0 Δ τ : ℝ) (p_0 p_1 q : ℝ → ℝ) : Prop :=
  ∀ s : ℝ,
    2 * K * (p_0 s - p_1 s) = -q s * Δ + C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2

/-- Under the 1-D finite-difference coefficient assignment (`\eqref{notation-MB}`–
`\eqref{notation-delta}`, lines 384–396) with `Δ_y * h = 1`, `Δ_x = Δ ≠ 0`, `τ ≠ 0`,
`C^0 = ϕ * C_p`, and extraction sign `-q(s)` in the source term, `IsParametricMaterialBalance`
is equivalent to `IsTimeDependent1DMaterialBalance`. -/
theorem parametric_mb_iff_timeDependent1D
    {K ϕ Cp Δ Δy h τ : ℝ} (hΔ : Δ ≠ 0) (hτ : τ ≠ 0) (hyh : Δy * h = 1)
    (p_0 p_1 q : ℝ → ℝ) :
    IsParametricMaterialBalance (2 * K / Δ ^ 2) (ϕ * Cp) τ
      (fun _ ↦ 1 / (h * Δy * Δ)) p_0 p_1 (fun s ↦ -q s) ↔
    IsTimeDependent1DMaterialBalance K (ϕ * Cp) Δ τ p_0 p_1 q := by
  constructor
  · intro hmb s
    have hs := hmb s
    have hhd : h * Δy = 1 := by linarith
    rw [hhd, one_mul] at hs
    have hmul : τ * (2 * K * (p_0 s - p_1 s)) =
        τ * (-q s * Δ + ϕ * Cp * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) := by
      have hscale : Δ ^ 2 * (τ * (2 * K / Δ ^ 2 * (p_0 s - p_1 s) - 1 / Δ * -q s)) =
          Δ ^ 2 * (ϕ * Cp * (p_0 (s + τ) - p_0 s)) := congrArg (Δ ^ 2 * ·) hs
      have hlhs : Δ ^ 2 * (τ * (2 * K / Δ ^ 2 * (p_0 s - p_1 s) - 1 / Δ * -q s)) =
          τ * (2 * K * (p_0 s - p_1 s) + q s * Δ) := by
        field_simp [hΔ]
        ring
      have hrhs : Δ ^ 2 * (ϕ * Cp * (p_0 (s + τ) - p_0 s)) =
          τ * (ϕ * Cp * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) := by
        field_simp [hτ]
      linarith
    exact mul_left_cancel₀ hτ hmul
  · intro hmb s
    have hs := hmb s
    have hhd : h * Δy = 1 := by linarith
    rw [hhd, one_mul]
    have hmul : Δ ^ 2 * (τ * (2 * K / Δ ^ 2 * (p_0 s - p_1 s) - 1 / Δ * -q s)) =
        Δ ^ 2 * (ϕ * Cp * (p_0 (s + τ) - p_0 s)) := by
      have hlhs : Δ ^ 2 * (τ * (2 * K / Δ ^ 2 * (p_0 s - p_1 s) - 1 / Δ * -q s)) =
          τ * (2 * K * (p_0 s - p_1 s) + q s * Δ) := by
        field_simp [hΔ]
        ring
      have hrhs : Δ ^ 2 * (ϕ * Cp * (p_0 (s + τ) - p_0 s)) =
          τ * (ϕ * Cp * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) := by
        field_simp [hτ]
      rw [hlhs, hrhs, hs]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hΔ) hmul

/-- Equivalence between the 1-D finite-difference discretization at the well block
(`\eqref{MB-fin-dif-1D}`, line 424, with `J = K`, `L = C^0`, `Δ_y * h = 1`) and the time-dependent
balance `2 * K * (p_1(s) - p_0(s)) = -q(s) * Δ + C^0 * ((p_0(s + τ) - p_0(s)) / τ) * Δ ^ 2`
(which agrees with `\eqref{1-D MB-t}` upon exchanging `p_0 - p_1` with `p_1 - p_0`). -/
theorem finDiff1D_iff_timeDependent1D
    {K C0 Δ Δy h τ : ℝ} (hΔ : Δ ≠ 0) (hτ : τ ≠ 0) (hyh : Δy * h = 1)
    (p_0 p_1 q : ℝ → ℝ) :
    (∀ s : ℝ, C0 * Δ * (Δy * h) * (p_0 (s + τ) - p_0 s) =
      τ * (2 * (K * (Δy * h)) * ((p_1 s - p_0 s) / Δ) + q s)) ↔
    (∀ s : ℝ,
      2 * K * (p_1 s - p_0 s) = -q s * Δ + C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) := by
  rw [hyh]
  constructor
  · intro hfd s
    have hs := hfd s
    have hmul : τ * (2 * K * (p_1 s - p_0 s)) =
        τ * (-q s * Δ + C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) := by
      have hscale : Δ * (C0 * Δ * 1 * (p_0 (s + τ) - p_0 s)) =
          Δ * (τ * (2 * (K * 1) * ((p_1 s - p_0 s) / Δ) + q s)) := congrArg (Δ * ·) hs
      have hlhs : Δ * (C0 * Δ * 1 * (p_0 (s + τ) - p_0 s)) =
          τ * (C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) := by
        field_simp [hτ]
      have hrhs : Δ * (τ * (2 * (K * 1) * ((p_1 s - p_0 s) / Δ) + q s)) =
          τ * (2 * K * (p_1 s - p_0 s) + q s * Δ) := by
        field_simp [hΔ]
      calc τ * (2 * K * (p_1 s - p_0 s))
          = τ * (2 * K * (p_1 s - p_0 s) + q s * Δ) - τ * (q s * Δ) := by ring
        _ = Δ * (τ * (2 * (K * 1) * ((p_1 s - p_0 s) / Δ) + q s)) - τ * (q s * Δ) := by
            rw [hrhs]
        _ = Δ * (C0 * Δ * 1 * (p_0 (s + τ) - p_0 s)) - τ * (q s * Δ) := by rw [hscale]
        _ = τ * (C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) - τ * (q s * Δ) := by rw [hlhs]
        _ = τ * (-q s * Δ + C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) := by ring
    exact mul_left_cancel₀ hτ hmul
  · intro hmb s
    have hs := hmb s
    have hscale : Δ * (C0 * Δ * 1 * (p_0 (s + τ) - p_0 s)) =
        Δ * (τ * (2 * (K * 1) * ((p_1 s - p_0 s) / Δ) + q s)) := by
      have hlhs : Δ * (C0 * Δ * 1 * (p_0 (s + τ) - p_0 s)) =
          τ * (C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) := by
        field_simp [hτ]
      have hrhs : Δ * (τ * (2 * (K * 1) * ((p_1 s - p_0 s) / Δ) + q s)) =
          τ * (2 * K * (p_1 s - p_0 s) + q s * Δ) := by
        field_simp [hΔ]
      rw [hlhs, hrhs]
      calc τ * (C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2)
          = τ * (-q s * Δ + C0 * ((p_0 (s + τ) - p_0 s) / τ) * Δ ^ 2) + τ * (q s * Δ) := by ring
        _ = τ * (2 * K * (p_1 s - p_0 s)) + τ * (q s * Δ) := by
            rw [← congrArg (τ * ·) hs]
        _ = τ * (2 * K * (p_1 s - p_0 s) + q s * Δ) := by ring
    exact mul_left_cancel₀ hΔ hscale

end Papers.arxiv_2309_05372

end
