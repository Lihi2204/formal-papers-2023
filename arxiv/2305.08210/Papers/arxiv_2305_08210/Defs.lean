module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shared Definitions and Solution Predicates for the HBV Models (`arXiv:2305.08210`)

Canonical state space, positive parameter records, autonomous and nonautonomous vector fields,
Lipschitz constants, and forward ODE solution predicates for Abdallah Alsammani, *Mathematical
Analysis of Autonomous and Nonautonomous Hepatitis B Virus Transmission Models*
(`arXiv:2305.08210v1`, `Main.tex`).

## Main declarations

- `Papers.arxiv_2305_08210.HBV.State`, `mkState`: canonical Euclidean state space
  `EuclideanSpace ℝ (Fin 3)` for `(x, y, z)` and its constructor with `@[simp]` projections.
- `Papers.arxiv_2305_08210.HBV.Params`, `AutoParams`, `NonautParams`: shared biological and
  antiviral parameter bundles (`effBeta`, `effProd`, `muStar`, time-varying `Λ ∈ [Λm, ΛM]`).
- `Papers.arxiv_2305_08210.HBV.nonautField`, `autoField`, `boxLipConst`: nonautonomous and
  autonomous HBV transmission vector fields and explicit hypercube Lipschitz constant.
- `Papers.arxiv_2305_08210.HBV.IsAutoSolOnIco`, `IsAutoSolOnIci`, `IsNonautSolOnIci`:
  half-open and global forward ODE solution predicates with coordinate derivative accessors.

## Source correspondence

- Eqs. (1)–(3) and Table 1 (§2): `HBV.Params`, `HBV.AutoParams`, `HBV.autoField`, `HBV.State`.
- Eq. (28) (§4.2): `HBV.NonautParams`, `HBV.nonautField`, `HBV.IsNonautSolOnIci`.
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Metric Real Set
open scoped NNReal Topology

namespace HBV

/-! ## 1. State Space and Orthant / Hypercube Coordinates -/

/-- Canonical three-compartment state space `(x, y, z) ∈ ℝ³` for uninfected cells `x`,
infected cells `y`, and free virus particles `z`. -/
abbrev State := EuclideanSpace ℝ (Fin 3)

/-- Construct a state vector `(x, y, z)` in `HBV.State`. -/
def mkState (x y z : ℝ) : State := WithLp.toLp 2 ![x, y, z]

/-- Defining equality for `HBV.mkState`. -/
theorem mkState_def (x y z : ℝ) : mkState x y z = WithLp.toLp 2 ![x, y, z] := by rfl

@[simp, grind =] theorem mkState_zero (x y z : ℝ) : mkState x y z 0 = x := by rfl
@[simp, grind =] theorem mkState_one (x y z : ℝ) : mkState x y z 1 = y := by rfl
@[simp, grind =] theorem mkState_two (x y z : ℝ) : mkState x y z 2 = z := by rfl

/-- Basis expansion of a three-compartment state `u : HBV.State`. -/
theorem state_eq_basis_sum (u : State) :
    u = u 0 • mkState 1 0 0 + u 1 • mkState 0 1 0 + u 2 • mkState 0 0 1 := by
  ext i; fin_cases i <;> simp [mkState_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Euclidean norm squared of `u : HBV.State` in coordinates. -/
theorem norm_sq_state (u : State) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Coordinatewise characterization of membership in `ODE.nonnegOrthant (Fin 3)`. -/
theorem mem_nonnegOrthant_iff_coords {u : State} :
    u ∈ ODE.nonnegOrthant (Fin 3) ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 := by
  rw [ODE.mem_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Coordinatewise characterization of membership in `ODE.boxCube (Fin 3) l r`. -/
theorem mem_boxCube_iff_coords {l r : ℝ} {u : State} :
    u ∈ ODE.boxCube (Fin 3) l r ↔
      (l ≤ u 0 ∧ u 0 ≤ r) ∧ (l ≤ u 1 ∧ u 1 ≤ r) ∧ (l ≤ u 2 ∧ u 2 ≤ r) := by
  rw [ODE.mem_boxCube_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- L¹-to-L² upper bound `‖u‖ ≤ |u 0| + |u 1| + |u 2|` on `HBV.State`. -/
theorem norm_le_sum_abs (u : State) : ‖u‖ ≤ |u 0| + |u 1| + |u 2| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_state]
  nlinarith [sq_abs (u 0), sq_abs (u 1), sq_abs (u 2),
    abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2)]

/-- Coordinatewise upper bound `|u i| ≤ ‖u‖` on `HBV.State`. -/
theorem abs_coord_le_norm (u : State) (i : Fin 3) : |u i| ≤ ‖u‖ :=
  PiLp.norm_apply_le u i

/-! ## 2. Biological and Antiviral Parameter Structures -/

/-- Shared biological and treatment parameters for the autonomous and nonautonomous HBV models. -/
@[ext]
structure Params where
  /-- Death rate of uninfected cells ($\mu_1 > 0$). -/
  μ₁ : ℝ
  /-- Death rate of infected cells ($\mu_2 > 0$). -/
  μ₂ : ℝ
  /-- Clearance rate of free virus particles ($\mu_3 > 0$). -/
  μ₃ : ℝ
  /-- Infection rate of uninfected cells by free virus ($\beta > 0$). -/
  β : ℝ
  /-- Antiviral reduction fraction on the infection rate ($0 < \eta < 1$). -/
  η : ℝ
  /-- Antiviral reduction fraction on viral production ($0 < \varepsilon < 1$). -/
  ε : ℝ
  /-- Free virus production rate of infected cells ($p > 0$). -/
  p : ℝ
  /-- Spontaneous cure rate of infected cells by non-cytolytic process ($q > 0$). -/
  q : ℝ
  /-- Strict positivity of $\mu_1$. -/
  hμ₁ : 0 < μ₁
  /-- Strict positivity of $\mu_2$. -/
  hμ₂ : 0 < μ₂
  /-- Strict positivity of $\mu_3$. -/
  hμ₃ : 0 < μ₃
  /-- Strict positivity of $\beta$. -/
  hβ : 0 < β
  /-- Strict positivity of $\eta$. -/
  hη₀ : 0 < η
  /-- Upper bound $\eta < 1$. -/
  hη₁ : η < 1
  /-- Strict positivity of $\varepsilon$. -/
  hε₀ : 0 < ε
  /-- Upper bound $\varepsilon < 1$. -/
  hε₁ : ε < 1
  /-- Strict positivity of $p$. -/
  hp : 0 < p
  /-- Strict positivity of $q$. -/
  hq : 0 < q

namespace Params

/-- Effective infection rate `(1 - η) * β` under antiviral treatment. -/
def effBeta (P : Params) : ℝ := (1 - P.η) * P.β

/-- Defining equality for `HBV.Params.effBeta`. -/
theorem effBeta_def (P : Params) : P.effBeta = (1 - P.η) * P.β := by rfl

/-- Positivity of `HBV.Params.effBeta`. -/
theorem effBeta_pos (P : Params) : 0 < P.effBeta := mul_pos (sub_pos.mpr P.hη₁) P.hβ

/-- Effective free-virus production rate `(1 - ε) * p` under antiviral treatment. -/
def effProd (P : Params) : ℝ := (1 - P.ε) * P.p

/-- Defining equality for `HBV.Params.effProd`. -/
theorem effProd_def (P : Params) : P.effProd = (1 - P.ε) * P.p := by rfl

/-- Positivity of `HBV.Params.effProd`. -/
theorem effProd_pos (P : Params) : 0 < P.effProd := mul_pos (sub_pos.mpr P.hε₁) P.hp

/-- Minimum cellular death rate `min μ₁ μ₂`. -/
def muStar (P : Params) : ℝ := min P.μ₁ P.μ₂

/-- Defining equality for `HBV.Params.muStar`. -/
theorem muStar_def (P : Params) : P.muStar = min P.μ₁ P.μ₂ := by rfl

/-- Positivity of `HBV.Params.muStar`. -/
theorem muStar_pos (P : Params) : 0 < P.muStar := lt_min P.hμ₁ P.hμ₂

/-- `P.muStar ≤ P.μ₁`. -/
theorem muStar_le_mu₁ (P : Params) : P.muStar ≤ P.μ₁ := min_le_left P.μ₁ P.μ₂

/-- `P.muStar ≤ P.μ₂`. -/
theorem muStar_le_mu₂ (P : Params) : P.muStar ≤ P.μ₂ := min_le_right P.μ₁ P.μ₂

end Params

/-- Parameter record for the autonomous HBV model, extending `HBV.Params` with a constant
uninfected-cell production rate `Λ > 0`. -/
@[ext]
structure AutoParams extends Params where
  /-- Constant production rate of uninfected cells ($\Lambda > 0$). -/
  Λ : ℝ
  /-- Strict positivity of $\Lambda$. -/
  hΛ : 0 < Λ

/-- Parameter record for the nonautonomous HBV model, extending `HBV.Params` with a continuous
time-dependent uninfected-cell production rate `Λ : ℝ → ℝ` uniformly bounded in `[Λm, ΛM]`
(`0 < Λm ≤ ΛM`). -/
@[ext]
structure NonautParams extends Params where
  /-- Time-dependent production rate of uninfected cells ($\Lambda(t)$). -/
  Λ : ℝ → ℝ
  /-- Strict positive lower bound $\Lambda_m > 0$ on $\Lambda$. -/
  Λm : ℝ
  /-- Uniform upper bound $\Lambda_M \ge \Lambda_m$ on $\Lambda$. -/
  ΛM : ℝ
  /-- Strict positivity of $\Lambda_m$. -/
  hΛm_pos : 0 < Λm
  /-- Ordering $\Lambda_m \le \Lambda_M$. -/
  hΛ_le : Λm ≤ ΛM
  /-- Continuity of $\Lambda : \mathbb{R} \to \mathbb{R}$. -/
  hΛ_cont : Continuous Λ
  /-- Uniform enclosure $\Lambda(t) \in [\Lambda_m, \Lambda_M]$ for all $t \in \mathbb{R}$. -/
  hΛ_mem : ∀ t, Λ t ∈ Icc Λm ΛM

namespace NonautParams

/-- Positivity of the upper bound `Q.ΛM`. -/
theorem ΛM_pos (Q : NonautParams) : 0 < Q.ΛM := Q.hΛm_pos.trans_le Q.hΛ_le
/-- Uniform lower bound `Q.Λm ≤ Q.Λ t`. -/
theorem Λ_ge (Q : NonautParams) (t : ℝ) : Q.Λm ≤ Q.Λ t := (Q.hΛ_mem t).1
/-- Uniform upper bound `Q.Λ t ≤ Q.ΛM`. -/
theorem Λ_le (Q : NonautParams) (t : ℝ) : Q.Λ t ≤ Q.ΛM := (Q.hΛ_mem t).2
/-- Strict positivity `0 < Q.Λ t` for all `t : ℝ`. -/
theorem Λ_pos (Q : NonautParams) (t : ℝ) : 0 < Q.Λ t := Q.hΛm_pos.trans_le (Q.Λ_ge t)
/-- Nonnegativity `0 ≤ Q.Λ t` for all `t : ℝ`. -/
theorem Λ_nonneg (Q : NonautParams) (t : ℝ) : 0 ≤ Q.Λ t := (Q.Λ_pos t).le
/-- Absolute value bound `|Q.Λ t| ≤ Q.ΛM` for all `t : ℝ`. -/
theorem abs_Λ_le (Q : NonautParams) (t : ℝ) : |Q.Λ t| ≤ Q.ΛM :=
  abs_le.mpr ⟨by linarith [Q.Λ_nonneg t, Q.ΛM_pos], Q.Λ_le t⟩
/-- Continuity of `Q.Λ` on any subset `s : Set ℝ`. -/
theorem continuousOn_Λ (Q : NonautParams) {s : Set ℝ} : ContinuousOn Q.Λ s :=
  Q.hΛ_cont.continuousOn

end NonautParams

/-! ## 3. HBV Transmission Vector Fields and Hypercube Lipschitz Constant -/

/-- Nonautonomous HBV transmission vector field `f(t, u)` for time-dependent production rate
`Λ : ℝ → ℝ`. -/
noncomputable def nonautField (P : Params) (Λ : ℝ → ℝ) (t : ℝ) (u : State) : State :=
  mkState
    (Λ t - P.μ₁ * u 0 - P.effBeta * u 0 * u 2 + P.q * u 1)
    (P.effBeta * u 0 * u 2 - P.μ₂ * u 1 - P.q * u 1)
    (P.effProd * u 1 - P.μ₃ * u 2)

/-- Defining equality for `HBV.nonautField`. -/
theorem nonautField_def (P : Params) (Λ : ℝ → ℝ) (t : ℝ) (u : State) :
    nonautField P Λ t u =
      mkState
        (Λ t - P.μ₁ * u 0 - P.effBeta * u 0 * u 2 + P.q * u 1)
        (P.effBeta * u 0 * u 2 - P.μ₂ * u 1 - P.q * u 1)
        (P.effProd * u 1 - P.μ₃ * u 2) := by rfl

@[simp, grind =]
theorem nonautField_apply_zero (P : Params) (Λ : ℝ → ℝ) (t : ℝ) (u : State) :
    nonautField P Λ t u 0 = Λ t - P.μ₁ * u 0 - P.effBeta * u 0 * u 2 + P.q * u 1 := by rfl

@[simp, grind =]
theorem nonautField_apply_one (P : Params) (Λ : ℝ → ℝ) (t : ℝ) (u : State) :
    nonautField P Λ t u 1 = P.effBeta * u 0 * u 2 - P.μ₂ * u 1 - P.q * u 1 := by rfl

@[simp, grind =]
theorem nonautField_apply_two (P : Params) (Λ : ℝ → ℝ) (t : ℝ) (u : State) :
    nonautField P Λ t u 2 = P.effProd * u 1 - P.μ₃ * u 2 := by rfl

/-- Autonomous HBV transmission vector field `f(u)`. -/
noncomputable def autoField (P : AutoParams) (u : State) : State :=
  nonautField P.toParams (fun _ ↦ P.Λ) 0 u

/-- Defining equality for `HBV.autoField`. -/
theorem autoField_def (P : AutoParams) (u : State) :
    autoField P u = nonautField P.toParams (fun _ ↦ P.Λ) 0 u := by rfl

@[simp, grind =]
theorem autoField_apply_zero (P : AutoParams) (u : State) :
    autoField P u 0 = P.Λ - P.μ₁ * u 0 - P.effBeta * u 0 * u 2 + P.q * u 1 := by rfl

@[simp, grind =]
theorem autoField_apply_one (P : AutoParams) (u : State) :
    autoField P u 1 = P.effBeta * u 0 * u 2 - P.μ₂ * u 1 - P.q * u 1 := by rfl

@[simp, grind =]
theorem autoField_apply_two (P : AutoParams) (u : State) :
    autoField P u 2 = P.effProd * u 1 - P.μ₃ * u 2 := by rfl

/-- Explicit spatial Lipschitz constant of `HBV.nonautField` on `ODE.boxCube (Fin 3) (-R) R`. -/
noncomputable def boxLipConst (P : Params) (R : ℝ) : ℝ≥0 :=
  ⟨P.μ₁ + P.μ₂ + P.μ₃ + 2 * P.q + P.effProd + 4 * P.effBeta * max R 0, by
    have h1 := P.hμ₁.le; have h2 := P.hμ₂.le; have h3 := P.hμ₃.le
    have hq := P.hq.le; have hep := P.effProd_pos.le; have heb := P.effBeta_pos.le
    positivity⟩

/-- Defining equality for `HBV.boxLipConst`. -/
theorem boxLipConst_def (P : Params) (R : ℝ) :
    (boxLipConst P R : ℝ) =
      P.μ₁ + P.μ₂ + P.μ₃ + 2 * P.q + P.effProd + 4 * P.effBeta * max R 0 := by rfl

/-! ## 4. ODE Solution Predicates and Coordinate Derivatives -/

/-- A curve `u : ℝ → State` solves the autonomous HBV ODE on `[t₀, t₀ + T)` with `u t₀ = u₀`. -/
def IsAutoSolOnIco (P : AutoParams) (t₀ T : ℝ) (u₀ : State) (u : ℝ → State) : Prop :=
  0 < T ∧ u t₀ = u₀ ∧
    ∀ t ∈ Ico t₀ (t₀ + T), HasDerivWithinAt u (autoField P (u t)) (Ico t₀ (t₀ + T)) t

/-- Defining equality for `HBV.IsAutoSolOnIco`. -/
theorem isAutoSolOnIco_def (P : AutoParams) (t₀ T : ℝ) (u₀ : State) (u : ℝ → State) :
    IsAutoSolOnIco P t₀ T u₀ u = (0 < T ∧ u t₀ = u₀ ∧
      ∀ t ∈ Ico t₀ (t₀ + T), HasDerivWithinAt u (autoField P (u t)) (Ico t₀ (t₀ + T)) t) := by
  rfl

@[grind =]
theorem isAutoSolOnIco_iff {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u : ℝ → State} :
    IsAutoSolOnIco P t₀ T u₀ u ↔ 0 < T ∧ u t₀ = u₀ ∧
      ∀ t ∈ Ico t₀ (t₀ + T), HasDerivWithinAt u (autoField P (u t)) (Ico t₀ (t₀ + T)) t := by
  rfl

/-- A curve `u : ℝ → State` is a global forward solution of the autonomous HBV ODE on `[t₀, ∞)`
with `u t₀ = u₀`. -/
def IsAutoSolOnIci (P : AutoParams) (t₀ : ℝ) (u₀ : State) (u : ℝ → State) : Prop :=
  u t₀ = u₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt u (autoField P (u t)) (Ici t₀) t

/-- Defining equality for `HBV.IsAutoSolOnIci`. -/
theorem isAutoSolOnIci_def (P : AutoParams) (t₀ : ℝ) (u₀ : State) (u : ℝ → State) :
    IsAutoSolOnIci P t₀ u₀ u =
      (u t₀ = u₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt u (autoField P (u t)) (Ici t₀) t) := by
  rfl

@[grind =]
theorem isAutoSolOnIci_iff {P : AutoParams} {t₀ : ℝ} {u₀ : State} {u : ℝ → State} :
    IsAutoSolOnIci P t₀ u₀ u ↔
      u t₀ = u₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt u (autoField P (u t)) (Ici t₀) t := by
  rfl

/-- A curve `u : ℝ → State` is a global forward solution of the nonautonomous HBV ODE on `[t₀, ∞)`
with production rate `Λ : ℝ → ℝ` and `u t₀ = u₀`. -/
def IsNonautSolOnIci (P : Params) (Λ : ℝ → ℝ) (t₀ : ℝ) (u₀ : State) (u : ℝ → State) : Prop :=
  u t₀ = u₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt u (nonautField P Λ t (u t)) (Ici t₀) t

/-- Defining equality for `HBV.IsNonautSolOnIci`. -/
theorem isNonautSolOnIci_def (P : Params) (Λ : ℝ → ℝ) (t₀ : ℝ) (u₀ : State) (u : ℝ → State) :
    IsNonautSolOnIci P Λ t₀ u₀ u =
      (u t₀ = u₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt u (nonautField P Λ t (u t)) (Ici t₀) t) := by
  rfl

@[grind =]
theorem isNonautSolOnIci_iff {P : Params} {Λ : ℝ → ℝ} {t₀ : ℝ} {u₀ : State} {u : ℝ → State} :
    IsNonautSolOnIci P Λ t₀ u₀ u ↔
      u t₀ = u₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt u (nonautField P Λ t (u t)) (Ici t₀) t := by
  rfl

/-- Coordinatewise `HasDerivWithinAt` projection for `State`-valued curves. -/
theorem hasDerivWithinAt_coord {u : ℝ → State} {d : State} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u d S t) (i : Fin 3) :
    HasDerivWithinAt (fun s ↦ u s i) (d i) S t := by
  change HasDerivWithinAt (EuclideanSpace.proj i ∘ u) (EuclideanSpace.proj i d) S t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t h

/-- Coordinatewise `HasDerivAt` projection for `State`-valued curves. -/
theorem hasDerivAt_coord {u : ℝ → State} {d : State} {t : ℝ}
    (h : HasDerivAt u d t) (i : Fin 3) :
    HasDerivAt (fun s ↦ u s i) (d i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ u) (EuclideanSpace.proj i d) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t h

namespace IsAutoSolOnIco

variable {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u : ℝ → State}

/-- A half-open autonomous solution has positive duration `0 < T`. -/
theorem pos (hu : IsAutoSolOnIco P t₀ T u₀ u) : 0 < T := hu.1
/-- Initial condition `u t₀ = u₀`. -/
theorem init (hu : IsAutoSolOnIco P t₀ T u₀ u) : u t₀ = u₀ := hu.2.1
/-- Forward ODE derivative condition on `[t₀, t₀ + T)`. -/
theorem hasDerivWithinAt (hu : IsAutoSolOnIco P t₀ T u₀ u) {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    HasDerivWithinAt u (autoField P (u t)) (Ico t₀ (t₀ + T)) t := hu.2.2 t ht
/-- Continuity on `[t₀, t₀ + T)`. -/
theorem continuousOn (hu : IsAutoSolOnIco P t₀ T u₀ u) : ContinuousOn u (Ico t₀ (t₀ + T)) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt
/-- Right-hand derivative on `Ici t` for every `t ∈ [t₀, t₀ + T)`. -/
theorem hasDerivWithinAt_Ici (hu : IsAutoSolOnIco P t₀ T u₀ u) {t : ℝ}
    (ht : t ∈ Ico t₀ (t₀ + T)) : HasDerivWithinAt u (autoField P (u t)) (Ici t) t :=
  ((hu.hasDerivWithinAt ht).mono (Ico_subset_Ico_left ht.1)).mono_of_mem_nhdsWithin <|
    mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨hs.1, hs.2⟩
/-- Two-sided derivative on the open interior `(t₀, t₀ + T)`. -/
theorem hasDerivAt (hu : IsAutoSolOnIco P t₀ T u₀ u) {t : ℝ} (ht : t ∈ Ioo t₀ (t₀ + T)) :
    HasDerivAt u (autoField P (u t)) t :=
  (hu.hasDerivWithinAt (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
/-- Right-hand derivative of the `x`-coordinate on `[t₀, t₀ + T)`. -/
theorem hasDerivWithinAt_coord_zero (hu : IsAutoSolOnIco P t₀ T u₀ u) {t : ℝ}
    (ht : t ∈ Ico t₀ (t₀ + T)) :
    HasDerivWithinAt (fun s ↦ u s 0) (autoField P (u t) 0) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 0
/-- Right-hand derivative of the `y`-coordinate on `[t₀, t₀ + T)`. -/
theorem hasDerivWithinAt_coord_one (hu : IsAutoSolOnIco P t₀ T u₀ u) {t : ℝ}
    (ht : t ∈ Ico t₀ (t₀ + T)) :
    HasDerivWithinAt (fun s ↦ u s 1) (autoField P (u t) 1) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 1
/-- Right-hand derivative of the `z`-coordinate on `[t₀, t₀ + T)`. -/
theorem hasDerivWithinAt_coord_two (hu : IsAutoSolOnIco P t₀ T u₀ u) {t : ℝ}
    (ht : t ∈ Ico t₀ (t₀ + T)) :
    HasDerivWithinAt (fun s ↦ u s 2) (autoField P (u t) 2) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 2

end IsAutoSolOnIco

namespace IsAutoSolOnIci

variable {P : AutoParams} {t₀ : ℝ} {u₀ : State} {u : ℝ → State}

/-- Initial condition `u t₀ = u₀`. -/
theorem init (hu : IsAutoSolOnIci P t₀ u₀ u) : u t₀ = u₀ := hu.1
/-- Forward ODE derivative condition on `[t₀, ∞)`. -/
theorem hasDerivWithinAt (hu : IsAutoSolOnIci P t₀ u₀ u) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt u (autoField P (u t)) (Ici t₀) t := hu.2 t ht
/-- Continuity on `[t₀, ∞)`. -/
theorem continuousOn (hu : IsAutoSolOnIci P t₀ u₀ u) : ContinuousOn u (Ici t₀) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt
/-- Right-hand derivative on `Ici t` for every `t ≥ t₀`. -/
theorem hasDerivWithinAt_Ici (hu : IsAutoSolOnIci P t₀ u₀ u) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt u (autoField P (u t)) (Ici t) t :=
  (hu.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)
/-- Two-sided derivative on `(t₀, ∞)`. -/
theorem hasDerivAt (hu : IsAutoSolOnIci P t₀ u₀ u) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt u (autoField P (u t)) t :=
  (hu.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)
/-- Restrict a global autonomous solution to `[t₀, t₀ + T)` for `T > 0`. -/
theorem restrict_Ico (hu : IsAutoSolOnIci P t₀ u₀ u) {T : ℝ} (hT : 0 < T) :
    IsAutoSolOnIco P t₀ T u₀ u :=
  ⟨hT, hu.init, fun _ ht ↦ (hu.hasDerivWithinAt ht.1).mono Ico_subset_Ici_self⟩
/-- Right-hand derivative of the `x`-coordinate on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_coord_zero (hu : IsAutoSolOnIci P t₀ u₀ u) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ u s 0) (autoField P (u t) 0) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 0
/-- Right-hand derivative of the `y`-coordinate on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_coord_one (hu : IsAutoSolOnIci P t₀ u₀ u) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ u s 1) (autoField P (u t) 1) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 1
/-- Right-hand derivative of the `z`-coordinate on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_coord_two (hu : IsAutoSolOnIci P t₀ u₀ u) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ u s 2) (autoField P (u t) 2) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 2

end IsAutoSolOnIci

namespace IsNonautSolOnIci

variable {P : Params} {Λ : ℝ → ℝ} {t₀ : ℝ} {u₀ : State} {u : ℝ → State}

/-- Initial condition `u t₀ = u₀`. -/
theorem init (hu : IsNonautSolOnIci P Λ t₀ u₀ u) : u t₀ = u₀ := hu.1
/-- Forward ODE derivative condition on `[t₀, ∞)`. -/
theorem hasDerivWithinAt (hu : IsNonautSolOnIci P Λ t₀ u₀ u) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt u (nonautField P Λ t (u t)) (Ici t₀) t := hu.2 t ht
/-- Continuity on `[t₀, ∞)`. -/
theorem continuousOn (hu : IsNonautSolOnIci P Λ t₀ u₀ u) : ContinuousOn u (Ici t₀) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt
/-- Right-hand derivative on `Ici t` for every `t ≥ t₀`. -/
theorem hasDerivWithinAt_Ici (hu : IsNonautSolOnIci P Λ t₀ u₀ u) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt u (nonautField P Λ t (u t)) (Ici t) t :=
  (hu.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)
/-- Two-sided derivative on `(t₀, ∞)`. -/
theorem hasDerivAt (hu : IsNonautSolOnIci P Λ t₀ u₀ u) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt u (nonautField P Λ t (u t)) t :=
  (hu.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)
/-- Right-hand derivative of the `x`-coordinate on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_coord_zero (hu : IsNonautSolOnIci P Λ t₀ u₀ u) {t : ℝ}
    (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ u s 0) (nonautField P Λ t (u t) 0) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 0
/-- Right-hand derivative of the `y`-coordinate on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_coord_one (hu : IsNonautSolOnIci P Λ t₀ u₀ u) {t : ℝ}
    (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ u s 1) (nonautField P Λ t (u t) 1) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 1
/-- Right-hand derivative of the `z`-coordinate on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_coord_two (hu : IsNonautSolOnIci P Λ t₀ u₀ u) {t : ℝ}
    (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ u s 2) (nonautField P Λ t (u t) 2) (Ici t) t :=
  hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici ht) 2

end IsNonautSolOnIci

end HBV

end Papers.arxiv_2305_08210

end
