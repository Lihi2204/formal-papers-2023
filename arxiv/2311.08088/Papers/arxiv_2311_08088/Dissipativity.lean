module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Ahmed Aboudonia, John
   Lygeros, "Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time", arXiv:2311.08088
   (v3), https://arxiv.org/abs/2311.08088. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Dissipativity Theory for Discrete-Time Systems

Formalization in Lean 4 under standard Lean axioms of Section II of
*Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time* (`arXiv:2311.08088v3`,
`Interconnection_DT_Dissipative_Sys_v3.tex`).

## Main declarations

* **Positive (semi)definite functions**: `IsPosSemidefFun`, `IsPosDefFun`, closure under sums
  and product sums, and equivalence with `Matrix.PosSemidef` / `Matrix.PosDef` for symmetric
  quadratic forms.
* **Discrete-time systems and dissipativity**: `IsAdmissibleDTSys`,
  `IsAdmissibleDTSysWithFeedthrough`, `dissipationRate`, `HasLocalStorage`,
  `IsLocallyDissipative`, `IsDissipative`, `qsrSupply`, `IsLocallyQSRDissipative`,
  `IsQSRDissipative`, `IsPassive`, `IsStrictlyPassive`, `IsOutputStrictlyPassive`,
  `IsLocallyPassiveWithFeedthrough`, `IsPassiveWithFeedthrough`, and
  `IsOutputStrictlyPassiveWithFeedthrough`.
* **Linear KYP LMIs and feedthrough obstruction**: `linearPassivityKYP`,
  `quadratic_passivity_iff_posSemidef_neg_linearPassivityKYP`,
  `posSemidef_neg_linearPassivityKYP_zero_feedthrough_imp`, `linearQSRKYP`,
  `quadratic_qsr_iff_posSemidef_neg_linearQSRKYP`, `HasPDQuadraticQSRStorage`, and
  `HasPDQuadraticQSRStorage.posSemidef_R`.
* **Necessary condition on `R`**: `IsQSRDissipative.posSemidef_R`,
  `IsLocallyQSRDissipative.posSemidef_R`, and `lemma1_secondDeriv_ineq_at_origin`.
* **Virtual outputs**: `virtualOutput`, `IsLocallyVirtualOutputStrictlyPassive`,
  `IsVirtualOutputStrictlyPassive`, and virtual-output passivity / `(Q, S, R)`-dissipativity
  equivalences (`isPassiveWithFeedthrough_virtualOutput_iff_isQSRDissipative`,
  `isVirtualOutputStrictlyPassive_quad_iff_isQSRDissipative`), together with explicit two-state
  non-vacuity and separation witnesses.

## Source correspondence

* Notation (Section I): `IsPosSemidefFun`, `IsPosDefFun`,
  `isPosSemidefFun_quad_iff_posSemidef`, `isPosDefFun_quad_iff_posDef`.
* Equations `(1a)–(1b)`: `IsAdmissibleDTSys`.
* Definition 1, Eqs. `(2)–(3)` (dissipation rate and power balance): `dissipationRate`,
  `HasLocalStorage`, `IsLocallyDissipative`, `IsDissipative`, `qsrSupply`,
  `IsLocallyQSRDissipative`, `IsQSRDissipative`, `IsPassive`, `IsStrictlyPassive`,
  `IsOutputStrictlyPassive`, `isPassive_iff_isQSRDissipative`.
* Section II-A, Eq. `(4)` (linear passivity LMI, repaired sign on `D`) and Eq. `(5)`
  (linear QSR LMI): `linearPassivityKYP`,
  `quadratic_passivity_iff_posSemidef_neg_linearPassivityKYP`,
  `posSemidef_neg_linearPassivityKYP_zero_feedthrough_imp`, `linearQSRKYP`,
  `quadratic_qsr_iff_posSemidef_neg_linearQSRKYP`, `HasPDQuadraticQSRStorage`,
  `HasPDQuadraticQSRStorage.posSemidef_R`.
* Lemma 1: `IsQSRDissipative.posSemidef_R` (regularity-free global generalization),
  `IsLocallyQSRDissipative.posSemidef_R`, and `lemma1_secondDeriv_ineq_at_origin`.
* Section II-B, Eq. `(6)` (virtual output) and Observation 1: `virtualOutput`,
  `isPassiveWithFeedthrough_virtualOutput_iff_isQSRDissipative`,
  `isVirtualOutputStrictlyPassive_quad_iff_isQSRDissipative`.

## Formalization notes

* Equation `(4)` (line 240) and line 244: the `(2, 2)` block is
  written `D + Gᵀ P G` (with consequence `D ⪯ -Gᵀ P G ⪯ 0`), reversing the sign of the
  feedthrough term `-(1/2)(D + Dᵀ)`. Scalar witnesses `D = 1` and `D = -1` show both
  directions fail with `+ D` (`literalPassivityKYP_counterexample_passive_infeasible`,
  `literalPassivityKYP_counterexample_feasible_nonpassive`). The exact quadratic equivalence holds
  with `Gᵀ P G - (1/2)(D + Dᵀ)` (`quadratic_passivity_iff_posSemidef_neg_linearPassivityKYP`),
  and `D = 0` forces `G = 0 ∧ C = 0` for positive definite `P`
  (`posSemidef_neg_linearPassivityKYP_zero_feedthrough_imp`).
-/

public section

open Matrix Set Filter
open scoped Topology

namespace Papers.arxiv_2311_08088

/-! ### 1. Positive Semidefinite and Positive Definite Functions -/

section PosDefFun
variable {E : Type*} [Zero E]

/-- A function `V : E → ℝ` is positive semidefinite on `𝒳` when `0 ∈ 𝒳`, `V 0 = 0`, and
`0 ≤ V x` for all `x ∈ 𝒳`. -/
@[expose, nolint defsWithUnderscore]
def IsPosSemidefFun (𝒳 : Set E) (V : E → ℝ) : Prop :=
  0 ∈ 𝒳 ∧ V 0 = 0 ∧ ∀ x ∈ 𝒳, 0 ≤ V x

theorem isPosSemidefFun_def (𝒳 : Set E) (V : E → ℝ) :
    IsPosSemidefFun 𝒳 V = (0 ∈ 𝒳 ∧ V 0 = 0 ∧ ∀ x ∈ 𝒳, 0 ≤ V x) := rfl
@[simp, grind =]
theorem isPosSemidefFun_iff {𝒳 : Set E} {V : E → ℝ} :
    IsPosSemidefFun 𝒳 V ↔ 0 ∈ 𝒳 ∧ V 0 = 0 ∧ ∀ x ∈ 𝒳, 0 ≤ V x := Iff.rfl
theorem IsPosSemidefFun.zero_mem {𝒳 : Set E} {V : E → ℝ} (h : IsPosSemidefFun 𝒳 V) :
    0 ∈ 𝒳 := h.1
theorem IsPosSemidefFun.map_zero {𝒳 : Set E} {V : E → ℝ} (h : IsPosSemidefFun 𝒳 V) :
    V 0 = 0 := h.2.1
theorem IsPosSemidefFun.nonneg {𝒳 : Set E} {V : E → ℝ} (h : IsPosSemidefFun 𝒳 V)
    {x : E} (hx : x ∈ 𝒳) : 0 ≤ V x := h.2.2 x hx

/-- Positive semidefiniteness is inherited on subsets containing `0`. -/
theorem IsPosSemidefFun.mono {𝒳 𝒳' : Set E} {V : E → ℝ} (h : IsPosSemidefFun 𝒳 V)
    (h0 : (0 : E) ∈ 𝒳') (hsub : 𝒳' ⊆ 𝒳) : IsPosSemidefFun 𝒳' V :=
  ⟨h0, h.map_zero, fun _ hx ↦ h.nonneg (hsub hx)⟩

/-- Sum of two PSD functions on `𝒳` is PSD on `𝒳`. -/
theorem IsPosSemidefFun.add {𝒳 : Set E} {V W : E → ℝ} (hV : IsPosSemidefFun 𝒳 V)
    (hW : IsPosSemidefFun 𝒳 W) : IsPosSemidefFun 𝒳 (fun x ↦ V x + W x) :=
  ⟨hV.zero_mem, by simp [hV.map_zero, hW.map_zero],
    fun _ hx ↦ add_nonneg (hV.nonneg hx) (hW.nonneg hx)⟩

/-- Nonnegative scalar multiple of a PSD function is PSD. -/
theorem IsPosSemidefFun.smul_nonneg {𝒳 : Set E} {V : E → ℝ} (hV : IsPosSemidefFun 𝒳 V)
    {c : ℝ} (hc : 0 ≤ c) : IsPosSemidefFun 𝒳 (fun x ↦ c * V x) :=
  ⟨hV.zero_mem, by simp [hV.map_zero], fun _ hx ↦ mul_nonneg hc (hV.nonneg hx)⟩

/-- A function `V : E → ℝ` is positive definite on `𝒳` when `0 ∈ 𝒳`, `V 0 = 0`, and
`0 < V x` for every nonzero `x ∈ 𝒳`. -/
@[expose, nolint defsWithUnderscore]
def IsPosDefFun (𝒳 : Set E) (V : E → ℝ) : Prop :=
  0 ∈ 𝒳 ∧ V 0 = 0 ∧ ∀ x ∈ 𝒳, x ≠ 0 → 0 < V x

theorem isPosDefFun_def (𝒳 : Set E) (V : E → ℝ) :
    IsPosDefFun 𝒳 V = (0 ∈ 𝒳 ∧ V 0 = 0 ∧ ∀ x ∈ 𝒳, x ≠ 0 → 0 < V x) := rfl
@[simp, grind =]
theorem isPosDefFun_iff {𝒳 : Set E} {V : E → ℝ} :
    IsPosDefFun 𝒳 V ↔ 0 ∈ 𝒳 ∧ V 0 = 0 ∧ ∀ x ∈ 𝒳, x ≠ 0 → 0 < V x := Iff.rfl
theorem IsPosDefFun.zero_mem {𝒳 : Set E} {V : E → ℝ} (h : IsPosDefFun 𝒳 V) : 0 ∈ 𝒳 := h.1
theorem IsPosDefFun.map_zero {𝒳 : Set E} {V : E → ℝ} (h : IsPosDefFun 𝒳 V) : V 0 = 0 := h.2.1
theorem IsPosDefFun.pos {𝒳 : Set E} {V : E → ℝ} (h : IsPosDefFun 𝒳 V) {x : E} (hx : x ∈ 𝒳)
    (hne : x ≠ 0) : 0 < V x := h.2.2 x hx hne

/-- Every PD function on `𝒳` is PSD on `𝒳`. -/
theorem IsPosDefFun.isPosSemidefFun {𝒳 : Set E} {V : E → ℝ} (h : IsPosDefFun 𝒳 V) :
    IsPosSemidefFun 𝒳 V :=
  ⟨h.zero_mem, h.map_zero, fun x hx ↦ by
    by_cases h0 : x = 0
    · simp [h0, h.map_zero]
    · exact (h.pos hx h0).le⟩

/-- On `𝒳`, a PD function vanishes exclusively at `0`. -/
theorem IsPosDefFun.eq_zero_iff {𝒳 : Set E} {V : E → ℝ} (h : IsPosDefFun 𝒳 V) {x : E}
    (hx : x ∈ 𝒳) : V x = 0 ↔ x = 0 :=
  ⟨fun hv ↦ by by_contra hne; exact (h.pos hx hne).ne' hv,
    fun hx0 ↦ by simp [hx0, h.map_zero]⟩

/-- Positive definiteness is inherited on subsets containing `0`. -/
theorem IsPosDefFun.mono {𝒳 𝒳' : Set E} {V : E → ℝ} (h : IsPosDefFun 𝒳 V)
    (h0 : (0 : E) ∈ 𝒳') (hsub : 𝒳' ⊆ 𝒳) : IsPosDefFun 𝒳' V :=
  ⟨h0, h.map_zero, fun _ hx hne ↦ h.pos (hsub hx) hne⟩

/-- Sum of two PD functions on `𝒳` is PD on `𝒳`. -/
theorem IsPosDefFun.add {𝒳 : Set E} {V W : E → ℝ} (hV : IsPosDefFun 𝒳 V)
    (hW : IsPosDefFun 𝒳 W) : IsPosDefFun 𝒳 (fun x ↦ V x + W x) :=
  ⟨hV.zero_mem, by simp [hV.map_zero, hW.map_zero],
    fun _ hx hne ↦ add_pos (hV.pos hx hne) (hW.pos hx hne)⟩

/-- Sum of a PD function and a PSD function is PD. -/
theorem IsPosDefFun.add_posSemidefFun {𝒳 : Set E} {V W : E → ℝ} (hV : IsPosDefFun 𝒳 V)
    (hW : IsPosSemidefFun 𝒳 W) : IsPosDefFun 𝒳 (fun x ↦ V x + W x) :=
  ⟨hV.zero_mem, by simp [hV.map_zero, hW.map_zero],
    fun _ hx hne ↦ add_pos_of_pos_of_nonneg (hV.pos hx hne) (hW.nonneg hx)⟩
end PosDefFun

/-- Finite sum of PSD functions on product domains is PSD. -/
theorem isPosSemidefFun_pi_sum {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Zero (E i)]
    {𝒳 : ∀ i, Set (E i)} {V : ∀ i, E i → ℝ} (hV : ∀ i, IsPosSemidefFun (𝒳 i) (V i)) :
    IsPosSemidefFun (Set.pi Set.univ 𝒳) (fun x ↦ ∑ i, V i (x i)) :=
  ⟨fun i _ ↦ (hV i).zero_mem, by simp [fun i ↦ (hV i).map_zero],
    fun _ hx ↦ Finset.sum_nonneg fun i _ ↦ (hV i).nonneg (hx i (mem_univ i))⟩

/-- Finite sum of PD functions on product domains is PD. -/
theorem isPosDefFun_pi_sum {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Zero (E i)]
    {𝒳 : ∀ i, Set (E i)} {V : ∀ i, E i → ℝ} (hV : ∀ i, IsPosDefFun (𝒳 i) (V i)) :
    IsPosDefFun (Set.pi Set.univ 𝒳) (fun x ↦ ∑ i, V i (x i)) :=
  ⟨fun i _ ↦ (hV i).zero_mem, by simp [fun i ↦ (hV i).map_zero], fun _ hx hne ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun i _ ↦ (hV i).isPosSemidefFun.nonneg (hx i (mem_univ i)))
      ⟨i₀, Finset.mem_univ i₀, (hV i₀).pos (hx i₀ (mem_univ i₀)) hi₀⟩⟩

section MatrixQuadForm
variable {n : Type*} [Fintype n]

/-- For symmetric `P`, `x ↦ x ⬝ᵥ (P *ᵥ x)` is PSD on `Set.univ` iff `P.PosSemidef`. -/
theorem isPosSemidefFun_quad_iff_posSemidef {P : Matrix n n ℝ} (hP : P.IsSymm) :
    IsPosSemidefFun Set.univ (fun x : n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) ↔ P.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hP
  simp only [isPosSemidefFun_iff, mem_univ, zero_dotProduct, mulVec_zero, true_and,
    forall_const, star_trivial, hH]

/-- For symmetric `P`, `x ↦ x ⬝ᵥ (P *ᵥ x)` is PD on `Set.univ` iff `P.PosDef`. -/
theorem isPosDefFun_quad_iff_posDef {P : Matrix n n ℝ} (hP : P.IsSymm) :
    IsPosDefFun Set.univ (fun x : n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) ↔ P.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hH : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hP
  simp only [isPosDefFun_iff, mem_univ, zero_dotProduct, mulVec_zero, true_and,
    forall_const, star_trivial, hH]

/-- Quadratic form of a `Matrix.PosSemidef` matrix is PSD on `Set.univ`. -/
theorem posSemidef_isPosSemidefFun_quad {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    IsPosSemidefFun Set.univ (fun x : n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) :=
  (isPosSemidefFun_quad_iff_posSemidef
    (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian)).mpr hP

/-- Quadratic form of a `Matrix.PosDef` matrix is PD on `Set.univ`. -/
theorem posDef_isPosDefFun_quad {P : Matrix n n ℝ} (hP : P.PosDef) :
    IsPosDefFun Set.univ (fun x : n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) :=
  (isPosDefFun_quad_iff_posDef
    (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian)).mpr hP
end MatrixQuadForm

/-! ### 2. Discrete-Time Nonlinear Systems With and Without Feedthrough -/

section DTSys
variable {n m p : Type*} [Fintype n] [Fintype m]

/-- Standing admissibility conditions for `x⁺ = f x u`, `y = h x`: `f` is locally Lipschitz in
`(x, u)`, `h` is continuous, and the origin is an equilibrium (`f 0 0 = 0`, `h 0 = 0`). -/
@[expose, nolint defsWithUnderscore]
def IsAdmissibleDTSys (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ)) : Prop :=
  LocallyLipschitz (Function.uncurry f) ∧ Continuous h ∧ f 0 0 = 0 ∧ h 0 = 0

theorem isAdmissibleDTSys_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ)) :
    IsAdmissibleDTSys f h =
      (LocallyLipschitz (Function.uncurry f) ∧ Continuous h ∧ f 0 0 = 0 ∧ h 0 = 0) := rfl
@[simp, grind =]
theorem isAdmissibleDTSys_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)} :
    IsAdmissibleDTSys f h ↔
      LocallyLipschitz (Function.uncurry f) ∧ Continuous h ∧ f 0 0 = 0 ∧ h 0 = 0 := Iff.rfl
theorem IsAdmissibleDTSys.f_zero {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} (hSys : IsAdmissibleDTSys f h) : f 0 0 = 0 := hSys.2.2.1
theorem IsAdmissibleDTSys.h_zero {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} (hSys : IsAdmissibleDTSys f h) : h 0 = 0 := hSys.2.2.2
theorem IsAdmissibleDTSys.continuousAt_input_zero {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} (hSys : IsAdmissibleDTSys f h) (x : n → ℝ) :
    ContinuousAt (f x) 0 :=
  (hSys.1.continuous.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt

/-- Standing admissibility conditions for a feedthrough system `x⁺ = f x u`, `y = h x u`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleDTSysWithFeedthrough (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ) → (p → ℝ)) : Prop :=
  LocallyLipschitz (Function.uncurry f) ∧ Continuous (Function.uncurry h) ∧
    f 0 0 = 0 ∧ h 0 0 = 0

@[simp, grind =]
theorem isAdmissibleDTSysWithFeedthrough_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (m → ℝ) → (p → ℝ)} :
    IsAdmissibleDTSysWithFeedthrough f h ↔
      LocallyLipschitz (Function.uncurry f) ∧ Continuous (Function.uncurry h) ∧
        f 0 0 = 0 ∧ h 0 0 = 0 := Iff.rfl

/-- An admissible system without feedthrough is admissible as a feedthrough system. -/
theorem IsAdmissibleDTSys.withFeedthrough {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} (hSys : IsAdmissibleDTSys f h) :
    IsAdmissibleDTSysWithFeedthrough f (fun x _ ↦ h x) :=
  ⟨hSys.1, hSys.2.1.comp continuous_fst, hSys.2.2.1, hSys.2.2.2⟩

private lemma continuous_mulVec {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    Continuous (fun v : κ → ℝ ↦ M *ᵥ v) :=
  continuous_pi fun _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_apply j)

private lemma contDiff_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    ContDiff ℝ 1 (fun v : κ → ℝ ↦ M *ᵥ v) := by
  refine contDiff_pi.mpr fun i ↦ ContDiff.sum fun j _ ↦ ?_
  exact contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).contDiff

/-- Every linear discrete-time system `x⁺ = A x + G u`, `y = C x` is admissible. -/
theorem isAdmissibleDTSys_linear (A : Matrix n n ℝ) (G : Matrix n m ℝ) (C : Matrix p n ℝ) :
    IsAdmissibleDTSys (fun x u ↦ A *ᵥ x + G *ᵥ u) (fun x ↦ C *ᵥ x) := by
  refine ⟨?_, continuous_mulVec C, by simp, by simp⟩
  have hf : ContDiff ℝ 1 (fun z : (n → ℝ) × (m → ℝ) ↦ A *ᵥ z.1 + G *ᵥ z.2) :=
    ((contDiff_mulVec A).comp contDiff_fst).add ((contDiff_mulVec G).comp contDiff_snd)
  exact hf.locallyLipschitz

/-- Every linear discrete-time system with feedthrough `x⁺ = A x + G u`, `y = C x + D u`
is admissible. -/
theorem isAdmissibleDTSysWithFeedthrough_linear (A : Matrix n n ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    IsAdmissibleDTSysWithFeedthrough (fun x u ↦ A *ᵥ x + G *ᵥ u)
      (fun x u ↦ C *ᵥ x + D *ᵥ u) := by
  refine ⟨(isAdmissibleDTSys_linear A G C).1, ?_, by simp, by simp⟩
  exact ((continuous_mulVec C).comp continuous_fst).add
    ((continuous_mulVec D).comp continuous_snd)
end DTSys

/-! ### 3. Dissipativity, Dissipation Rate, `(Q, S, R)`-Dissipativity, and Passivity -/

section Dissipativity
variable {n m p : Type*}

/-- Dissipation rate `φ(x, u) = s(h x, u) - V(f x u) + V x`. -/
@[expose, nolint defsWithUnderscore]
def dissipationRate (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (s : (p → ℝ) → (m → ℝ) → ℝ) (V : (n → ℝ) → ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  s (h x) u - V (f x u) + V x

theorem dissipationRate_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (s : (p → ℝ) → (m → ℝ) → ℝ) (V : (n → ℝ) → ℝ) (x : n → ℝ) (u : m → ℝ) :
    dissipationRate f h s V x u = s (h x) u - V (f x u) + V x := rfl
@[simp, grind =]
theorem dissipationRate_apply (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (s : (p → ℝ) → (m → ℝ) → ℝ) (V : (n → ℝ) → ℝ) (x : n → ℝ) (u : m → ℝ) :
    dissipationRate f h s V x u = s (h x) u - V (f x u) + V x := rfl

/-- Storage certificate on `𝒳`: `IsPosSemidefFun 𝒳 V` and `V(f x u) - V x ≤ s(h x) u`. -/
@[expose, nolint defsWithUnderscore]
def HasLocalStorage (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (𝒳 : Set (n → ℝ)) (s : (p → ℝ) → (m → ℝ) → ℝ) (V : (n → ℝ) → ℝ) : Prop :=
  IsPosSemidefFun 𝒳 V ∧ ∀ x ∈ 𝒳, ∀ u : m → ℝ, V (f x u) - V x ≤ s (h x) u

theorem hasLocalStorage_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (𝒳 : Set (n → ℝ)) (s : (p → ℝ) → (m → ℝ) → ℝ) (V : (n → ℝ) → ℝ) :
    HasLocalStorage f h 𝒳 s V =
      (IsPosSemidefFun 𝒳 V ∧ ∀ x ∈ 𝒳, ∀ u : m → ℝ, V (f x u) - V x ≤ s (h x) u) := rfl
@[simp, grind =]
theorem hasLocalStorage_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {𝒳 : Set (n → ℝ)} {s : (p → ℝ) → (m → ℝ) → ℝ} {V : (n → ℝ) → ℝ} :
    HasLocalStorage f h 𝒳 s V ↔
      IsPosSemidefFun 𝒳 V ∧ ∀ x ∈ 𝒳, ∀ u : m → ℝ, V (f x u) - V x ≤ s (h x) u := Iff.rfl

/-- Storage inequalities are equivalent to nonnegativity of `dissipationRate` on `𝒳 × ℝᵐ`. -/
theorem hasLocalStorage_iff_nonneg_dissipationRate {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} {𝒳 : Set (n → ℝ)} {s : (p → ℝ) → (m → ℝ) → ℝ}
    {V : (n → ℝ) → ℝ} :
    HasLocalStorage f h 𝒳 s V ↔
      IsPosSemidefFun 𝒳 V ∧ ∀ x ∈ 𝒳, ∀ u : m → ℝ, 0 ≤ dissipationRate f h s V x u := by
  simp only [hasLocalStorage_iff, dissipationRate_apply]
  constructor <;> rintro ⟨hV, hle⟩ <;> refine ⟨hV, fun x hx u ↦ ?_⟩ <;> linarith [hle x hx u]

theorem HasLocalStorage.mono {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {𝒳 𝒳' : Set (n → ℝ)} {s : (p → ℝ) → (m → ℝ) → ℝ} {V : (n → ℝ) → ℝ}
    (hS : HasLocalStorage f h 𝒳 s V) (h0 : (0 : n → ℝ) ∈ 𝒳') (hsub : 𝒳' ⊆ 𝒳) :
    HasLocalStorage f h 𝒳' s V :=
  ⟨hS.1.mono h0 hsub, fun x hx u ↦ hS.2 x (hsub hx) u⟩

/-- Local dissipativity of `(f, h)` on `𝒳` with respect to supply rate `s`. -/
@[expose, nolint defsWithUnderscore]
def IsLocallyDissipative (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (𝒳 : Set (n → ℝ)) (s : (p → ℝ) → (m → ℝ) → ℝ) : Prop :=
  s 0 0 = 0 ∧ ∃ V, HasLocalStorage f h 𝒳 s V

theorem isLocallyDissipative_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (𝒳 : Set (n → ℝ)) (s : (p → ℝ) → (m → ℝ) → ℝ) :
    IsLocallyDissipative f h 𝒳 s = (s 0 0 = 0 ∧ ∃ V, HasLocalStorage f h 𝒳 s V) := rfl
@[simp, grind =]
theorem isLocallyDissipative_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {𝒳 : Set (n → ℝ)} {s : (p → ℝ) → (m → ℝ) → ℝ} :
    IsLocallyDissipative f h 𝒳 s ↔ s 0 0 = 0 ∧ ∃ V, HasLocalStorage f h 𝒳 s V := Iff.rfl

theorem IsLocallyDissipative.mono {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {𝒳 𝒳' : Set (n → ℝ)} {s : (p → ℝ) → (m → ℝ) → ℝ} (hD : IsLocallyDissipative f h 𝒳 s)
    (h0 : (0 : n → ℝ) ∈ 𝒳') (hsub : 𝒳' ⊆ 𝒳) : IsLocallyDissipative f h 𝒳' s :=
  let ⟨hs, V, hV⟩ := hD; ⟨hs, V, hV.mono h0 hsub⟩

/-- Global dissipativity of `(f, h)` with respect to supply rate `s`. -/
@[expose, nolint defsWithUnderscore]
def IsDissipative (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (s : (p → ℝ) → (m → ℝ) → ℝ) : Prop :=
  IsLocallyDissipative f h Set.univ s

theorem isDissipative_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (s : (p → ℝ) → (m → ℝ) → ℝ) :
    IsDissipative f h s = IsLocallyDissipative f h Set.univ s := rfl
@[simp, grind =]
theorem isDissipative_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {s : (p → ℝ) → (m → ℝ) → ℝ} :
    IsDissipative f h s ↔ s 0 0 = 0 ∧ ∃ V, HasLocalStorage f h Set.univ s V := Iff.rfl

theorem IsDissipative.isLocallyDissipative {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} {s : (p → ℝ) → (m → ℝ) → ℝ} (hD : IsDissipative f h s)
    {𝒳 : Set (n → ℝ)} (h0 : (0 : n → ℝ) ∈ 𝒳) : IsLocallyDissipative f h 𝒳 s :=
  hD.mono h0 (subset_univ 𝒳)
end Dissipativity

section QSRSupply
variable {m p : Type*} [Fintype m] [Fintype p]

/-- Quadratic `(Q, S, R)` supply rate `s(y, u) = yᵀ Q y + 2 yᵀ S u + uᵀ R u`. -/
@[expose, nolint defsWithUnderscore]
def qsrSupply (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (y : p → ℝ) (u : m → ℝ) : ℝ :=
  y ⬝ᵥ (Q *ᵥ y) + 2 * (y ⬝ᵥ (S *ᵥ u)) + u ⬝ᵥ (R *ᵥ u)

theorem qsrSupply_def (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (y : p → ℝ) (u : m → ℝ) :
    qsrSupply Q S R y u = y ⬝ᵥ (Q *ᵥ y) + 2 * (y ⬝ᵥ (S *ᵥ u)) + u ⬝ᵥ (R *ᵥ u) := rfl
@[simp, grind =]
theorem qsrSupply_apply (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (y : p → ℝ) (u : m → ℝ) :
    qsrSupply Q S R y u = y ⬝ᵥ (Q *ᵥ y) + 2 * (y ⬝ᵥ (S *ᵥ u)) + u ⬝ᵥ (R *ᵥ u) := rfl
theorem qsrSupply_zero_zero (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) :
    qsrSupply Q S R 0 0 = 0 := by simp
theorem qsrSupply_zero_left (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (u : m → ℝ) : qsrSupply Q S R 0 u = u ⬝ᵥ (R *ᵥ u) := by simp
theorem qsrSupply_zero_right (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (y : p → ℝ) : qsrSupply Q S R y 0 = y ⬝ᵥ (Q *ᵥ y) := by simp

/-- Homogeneous scaling of `qsrSupply` in `u`. -/
theorem qsrSupply_smul_right (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (y : p → ℝ) (t : ℝ) (u : m → ℝ) :
    qsrSupply Q S R y (t • u) =
      y ⬝ᵥ (Q *ᵥ y) + 2 * t * (y ⬝ᵥ (S *ᵥ u)) + t ^ 2 * (u ⬝ᵥ (R *ᵥ u)) := by
  simp only [qsrSupply_apply, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma dotProduct_elim_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (M₁₁ : Matrix α α ℝ) (M₁₂ : Matrix α β ℝ) (M₂₁ : Matrix β α ℝ) (M₂₂ : Matrix β β ℝ)
    (x : α → ℝ) (u : β → ℝ) :
    Sum.elim x u ⬝ᵥ (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ Sum.elim x u) =
      x ⬝ᵥ (M₁₁ *ᵥ x) + x ⬝ᵥ (M₁₂ *ᵥ u) + u ⬝ᵥ (M₂₁ *ᵥ x) + u ⬝ᵥ (M₂₂ *ᵥ u) := by
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  change x ⬝ᵥ (M₁₁ *ᵥ x) + x ⬝ᵥ (M₁₂ *ᵥ u) + (u ⬝ᵥ (M₂₁ *ᵥ x) + u ⬝ᵥ (M₂₂ *ᵥ u)) = _
  ring

/-- Block-matrix quadratic form representation of `qsrSupply`. -/
theorem dotProduct_fromBlocks_qsrSupply (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (y : p → ℝ) (u : m → ℝ) :
    Sum.elim y u ⬝ᵥ (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim y u) = qsrSupply Q S R y u := by
  rw [dotProduct_elim_fromBlocks, qsrSupply_apply]
  have hcross : u ⬝ᵥ (Sᵀ *ᵥ y) = y ⬝ᵥ (S *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [hcross]; ring
end QSRSupply

section QSRDissipativity
variable {n m p : Type*} [Fintype m] [Fintype p]

/-- Local `(Q, S, R)`-dissipativity of `(f, h)` on `𝒳` with symmetric `Q` and `R`. -/
@[expose, nolint defsWithUnderscore]
def IsLocallyQSRDissipative (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (𝒳 : Set (n → ℝ)) (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) : Prop :=
  Q.IsSymm ∧ R.IsSymm ∧ ∃ V, HasLocalStorage f h 𝒳 (qsrSupply Q S R) V

theorem isLocallyQSRDissipative_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (𝒳 : Set (n → ℝ)) (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) :
    IsLocallyQSRDissipative f h 𝒳 Q S R =
      (Q.IsSymm ∧ R.IsSymm ∧ ∃ V, HasLocalStorage f h 𝒳 (qsrSupply Q S R) V) := rfl
@[simp, grind =]
theorem isLocallyQSRDissipative_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {𝒳 : Set (n → ℝ)} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ} :
    IsLocallyQSRDissipative f h 𝒳 Q S R ↔
      Q.IsSymm ∧ R.IsSymm ∧ ∃ V, HasLocalStorage f h 𝒳 (qsrSupply Q S R) V := Iff.rfl

theorem IsLocallyQSRDissipative.isLocallyDissipative {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} {𝒳 : Set (n → ℝ)} {Q : Matrix p p ℝ} {S : Matrix p m ℝ}
    {R : Matrix m m ℝ} (hD : IsLocallyQSRDissipative f h 𝒳 Q S R) :
    IsLocallyDissipative f h 𝒳 (qsrSupply Q S R) := ⟨qsrSupply_zero_zero Q S R, hD.2.2⟩

theorem IsLocallyQSRDissipative.mono {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {𝒳 𝒳' : Set (n → ℝ)} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hD : IsLocallyQSRDissipative f h 𝒳 Q S R) (h0 : (0 : n → ℝ) ∈ 𝒳') (hsub : 𝒳' ⊆ 𝒳) :
    IsLocallyQSRDissipative f h 𝒳' Q S R :=
  let ⟨hQ, hR, V, hV⟩ := hD; ⟨hQ, hR, V, hV.mono h0 hsub⟩

/-- Global `(Q, S, R)`-dissipativity of `(f, h)`. -/
@[expose, nolint defsWithUnderscore]
def IsQSRDissipative (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) : Prop :=
  IsLocallyQSRDissipative f h Set.univ Q S R

theorem isQSRDissipative_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (p → ℝ))
    (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) :
    IsQSRDissipative f h Q S R = IsLocallyQSRDissipative f h Set.univ Q S R := rfl
@[simp, grind =]
theorem isQSRDissipative_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ} :
    IsQSRDissipative f h Q S R ↔
      Q.IsSymm ∧ R.IsSymm ∧ ∃ V, HasLocalStorage f h Set.univ (qsrSupply Q S R) V := Iff.rfl

theorem IsQSRDissipative.isDissipative {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hD : IsQSRDissipative f h Q S R) : IsDissipative f h (qsrSupply Q S R) :=
  hD.isLocallyDissipative

theorem IsQSRDissipative.isLocallyQSRDissipative {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hD : IsQSRDissipative f h Q S R) {𝒳 : Set (n → ℝ)} (h0 : (0 : n → ℝ) ∈ 𝒳) :
    IsLocallyQSRDissipative f h 𝒳 Q S R := hD.mono h0 (subset_univ 𝒳)
end QSRDissipativity

section Passivity
variable {n m : Type*} [Fintype m]

/-- Passivity of `(f, h)` without feedthrough (`m = p`): `V(f x u) - V x ≤ h x ⬝ᵥ u`. -/
@[expose, nolint defsWithUnderscore]
def IsPassive (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) : Prop :=
  ∃ V, HasLocalStorage f h Set.univ (fun y u ↦ y ⬝ᵥ u) V

theorem isPassive_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) :
    IsPassive f h = ∃ V, HasLocalStorage f h Set.univ (fun y u ↦ y ⬝ᵥ u) V := rfl
@[simp, grind =]
theorem isPassive_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)} :
    IsPassive f h ↔ ∃ V, HasLocalStorage f h Set.univ (fun y u ↦ y ⬝ᵥ u) V := Iff.rfl

/-- Passivity coincides with global dissipativity for `y ⬝ᵥ u`. -/
theorem isPassive_iff_isDissipative {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)} :
    IsPassive f h ↔ IsDissipative f h (fun y u ↦ y ⬝ᵥ u) := by
  simp [isPassive_iff, isDissipative_iff]

/-- Passivity is equivalent to `(0, (1/2) I, 0)`-dissipativity. -/
theorem isPassive_iff_isQSRDissipative [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)} :
    IsPassive f h ↔ IsQSRDissipative f h 0 ((1 / 2 : ℝ) • 1) 0 := by
  have hsup : qsrSupply (0 : Matrix m m ℝ) ((1 / 2 : ℝ) • 1) 0 = fun y u ↦ y ⬝ᵥ u := by
    ext y u
    simp only [qsrSupply_apply, zero_mulVec, dotProduct_zero, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, zero_add, add_zero]
    ring
  simp only [isPassive_iff, isQSRDissipative_iff, hasLocalStorage_iff, hsup, Matrix.IsSymm,
    transpose_zero, true_and]

/-- Any passive system without feedthrough such that `h 0 = 0` and `f 0` is surjective has
identically zero output `h = 0`. -/
theorem eq_zero_of_isPassive_of_surjective {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (m → ℝ)} (hP : IsPassive f h) (hh0 : h 0 = 0)
    (hsurj : Function.Surjective (f 0)) : ∀ x, h x = 0 := by
  obtain ⟨V, hVpsd, hle⟩ := hP
  have hV0 : ∀ z, V z = 0 := fun z ↦ by
    obtain ⟨u, rfl⟩ := hsurj z
    have h1 := hle 0 (mem_univ 0) u
    dsimp only at h1
    rw [hVpsd.map_zero, hh0, zero_dotProduct, sub_zero] at h1
    exact le_antisymm h1 (hVpsd.nonneg (mem_univ _))
  intro x
  have h2 := hle x (mem_univ x) (-h x)
  dsimp only at h2
  rw [hV0 (f x (-h x)), hV0 x, sub_self, dotProduct_neg] at h2
  have hsq : h x ⬝ᵥ h x = 0 :=
    le_antisymm (neg_nonneg.mp h2) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  exact dotProduct_self_eq_zero.mp hsq

/-- Strict passivity of `(f, h)`: `V(f x u) - V x ≤ h x ⬝ᵥ u - ω x` for some PD `ω`. -/
@[nolint defsWithUnderscore]
def IsStrictlyPassive (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ))
    (ω : (n → ℝ) → ℝ) : Prop :=
  IsPosDefFun Set.univ ω ∧
    ∃ V, IsPosSemidefFun Set.univ V ∧ ∀ x u, V (f x u) - V x ≤ h x ⬝ᵥ u - ω x

@[simp, grind =]
theorem isStrictlyPassive_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)}
    {ω : (n → ℝ) → ℝ} :
    IsStrictlyPassive f h ω ↔ IsPosDefFun Set.univ ω ∧
      ∃ V, IsPosSemidefFun Set.univ V ∧ ∀ x u, V (f x u) - V x ≤ h x ⬝ᵥ u - ω x := Iff.rfl

theorem IsStrictlyPassive.isPassive {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (m → ℝ)} {ω : (n → ℝ) → ℝ} (hSP : IsStrictlyPassive f h ω) :
    IsPassive f h := by
  obtain ⟨hω, V, hVpsd, hle⟩ := hSP
  refine ⟨V, hVpsd, fun x _ u ↦ ?_⟩
  linarith [hle x u, hω.isPosSemidefFun.nonneg (mem_univ x)]

/-- Output strict passivity of `(f, h)`: `V(f x u) - V x ≤ h x ⬝ᵥ u - ρ(h x)` for PD `ρ`. -/
@[nolint defsWithUnderscore]
def IsOutputStrictlyPassive (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ))
    (ρ : (m → ℝ) → ℝ) : Prop :=
  IsPosDefFun Set.univ ρ ∧ ∃ V, HasLocalStorage f h Set.univ (fun y u ↦ y ⬝ᵥ u - ρ y) V

@[simp, grind =]
theorem isOutputStrictlyPassive_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)}
    {ρ : (m → ℝ) → ℝ} :
    IsOutputStrictlyPassive f h ρ ↔
      IsPosDefFun Set.univ ρ ∧ ∃ V, HasLocalStorage f h Set.univ (fun y u ↦ y ⬝ᵥ u - ρ y) V :=
  Iff.rfl

theorem IsOutputStrictlyPassive.isPassive {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (m → ℝ)} {ρ : (m → ℝ) → ℝ} (hOSP : IsOutputStrictlyPassive f h ρ) :
    IsPassive f h := by
  obtain ⟨hρ, V, hVpsd, hle⟩ := hOSP
  refine ⟨V, hVpsd, fun x _ u ↦ ?_⟩
  linarith [hle x (mem_univ x) u, hρ.isPosSemidefFun.nonneg (mem_univ (h x))]

/-- Output strict passivity with quadratic penalty `ρ(y) = yᵀ Qhat y` (`Qhat ≻ 0`) is
equivalent to `(-Qhat, (1/2) I, 0)`-dissipativity. -/
theorem isOutputStrictlyPassive_quad_iff_isQSRDissipative [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)} {Qhat : Matrix m m ℝ}
    (hQhat : Qhat.PosDef) :
    IsOutputStrictlyPassive f h (fun y ↦ y ⬝ᵥ (Qhat *ᵥ y)) ↔
      IsQSRDissipative f h (-Qhat) ((1 / 2 : ℝ) • 1) 0 := by
  have hQsymm : (-Qhat).IsSymm := (Matrix.isHermitian_iff_isSymm.mp hQhat.isHermitian).neg
  have hsup : qsrSupply (-Qhat) ((1 / 2 : ℝ) • 1) 0 =
      fun y u ↦ y ⬝ᵥ u - y ⬝ᵥ (Qhat *ᵥ y) := by
    ext y u
    simp only [qsrSupply_apply, neg_mulVec, dotProduct_neg, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, zero_mulVec, dotProduct_zero, add_zero]
    ring
  simp only [isOutputStrictlyPassive_iff, isQSRDissipative_iff, hasLocalStorage_iff,
    posDef_isPosDefFun_quad hQhat, hQsymm.eq, Matrix.IsSymm, transpose_zero, hsup, true_and]

/-- Local passivity for a system with feedthrough `y = h_ft x u`. -/
@[nolint defsWithUnderscore]
def IsLocallyPassiveWithFeedthrough (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (h_ft : (n → ℝ) → (m → ℝ) → (m → ℝ)) (𝒳 : Set (n → ℝ)) : Prop :=
  ∃ V, IsPosSemidefFun 𝒳 V ∧ ∀ x ∈ 𝒳, ∀ u : m → ℝ, V (f x u) - V x ≤ h_ft x u ⬝ᵥ u

@[simp, grind =]
theorem isLocallyPassiveWithFeedthrough_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h_ft : (n → ℝ) → (m → ℝ) → (m → ℝ)} {𝒳 : Set (n → ℝ)} :
    IsLocallyPassiveWithFeedthrough f h_ft 𝒳 ↔
      ∃ V, IsPosSemidefFun 𝒳 V ∧ ∀ x ∈ 𝒳, ∀ u : m → ℝ, V (f x u) - V x ≤ h_ft x u ⬝ᵥ u :=
  Iff.rfl

/-- Global passivity for a system with feedthrough `y = h_ft x u`. -/
@[nolint defsWithUnderscore]
def IsPassiveWithFeedthrough (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (h_ft : (n → ℝ) → (m → ℝ) → (m → ℝ)) : Prop :=
  IsLocallyPassiveWithFeedthrough f h_ft Set.univ

@[simp, grind =]
theorem isPassiveWithFeedthrough_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h_ft : (n → ℝ) → (m → ℝ) → (m → ℝ)} :
    IsPassiveWithFeedthrough f h_ft ↔
      ∃ V, IsPosSemidefFun Set.univ V ∧ ∀ x u, V (f x u) - V x ≤ h_ft x u ⬝ᵥ u := by
  simp [IsPassiveWithFeedthrough]

/-- Output strict passivity for a system with feedthrough `y = h_ft x u`. -/
@[nolint defsWithUnderscore]
def IsOutputStrictlyPassiveWithFeedthrough (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (h_ft : (n → ℝ) → (m → ℝ) → (m → ℝ)) (ρ : (m → ℝ) → ℝ) : Prop :=
  IsPosDefFun Set.univ ρ ∧
    ∃ V, IsPosSemidefFun Set.univ V ∧ ∀ x u, V (f x u) - V x ≤ h_ft x u ⬝ᵥ u - ρ (h_ft x u)

@[simp, grind =]
theorem isOutputStrictlyPassiveWithFeedthrough_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h_ft : (n → ℝ) → (m → ℝ) → (m → ℝ)} {ρ : (m → ℝ) → ℝ} :
    IsOutputStrictlyPassiveWithFeedthrough f h_ft ρ ↔ IsPosDefFun Set.univ ρ ∧
      ∃ V, IsPosSemidefFun Set.univ V ∧
        ∀ x u, V (f x u) - V x ≤ h_ft x u ⬝ᵥ u - ρ (h_ft x u) := Iff.rfl

/-- Passivity without feedthrough coincides with feedthrough passivity for `fun x _ ↦ h x`. -/
theorem isPassive_iff_isPassiveWithFeedthrough {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (m → ℝ)} :
    IsPassive f h ↔ IsPassiveWithFeedthrough f (fun x _ ↦ h x) := by
  simp [isPassive_iff, isPassiveWithFeedthrough_iff]
end Passivity

/-! ### 4. Linear KYP LMIs and Feedthrough Obstruction -/

section LinearKYP

/-- KYP block matrix for passivity of `x⁺ = A x + G u`, `y = C x + D u` with storage
`V(x) = xᵀ P x`:
`[[Aᵀ P A - P, Aᵀ P G - (1/2) Cᵀ], [Gᵀ P A - (1/2) C, Gᵀ P G - (1/2) (D + Dᵀ)]]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearPassivityKYP {n m : Type*} [Fintype n] (A : Matrix n n ℝ)
    (G : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * G - (1 / 2 : ℝ) • Cᵀ)
    (Gᵀ * P * A - (1 / 2 : ℝ) • C) (Gᵀ * P * G - (1 / 2 : ℝ) • (D + Dᵀ))

theorem linearPassivityKYP_def {n m : Type*} [Fintype n] (A : Matrix n n ℝ) (G : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (P : Matrix n n ℝ) :
    linearPassivityKYP A G C D P =
      Matrix.fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * G - (1 / 2 : ℝ) • Cᵀ)
        (Gᵀ * P * A - (1 / 2 : ℝ) • C) (Gᵀ * P * G - (1 / 2 : ℝ) • (D + Dᵀ)) := rfl

/-- `linearPassivityKYP` is symmetric whenever `P` is symmetric. -/
theorem linearPassivityKYP_isSymm {n m : Type*} [Fintype n] (A : Matrix n n ℝ) (G : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (linearPassivityKYP A G C D P).IsSymm := by
  rw [linearPassivityKYP_def, Matrix.IsSymm, fromBlocks_transpose, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  · rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hP.eq,
      Matrix.mul_assoc]
  · rw [transpose_sub, transpose_smul, transpose_transpose, transpose_mul, transpose_mul,
      transpose_transpose, hP.eq, Matrix.mul_assoc]
  · rw [transpose_sub, transpose_smul, transpose_add, transpose_transpose, add_comm Dᵀ D,
      transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_mul_mulVec {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (M : Matrix α β ℝ) (P : Matrix α α ℝ) (N : Matrix α γ ℝ)
    (x : β → ℝ) (u : γ → ℝ) :
    x ⬝ᵥ ((Mᵀ * P * N) *ᵥ u) = (M *ᵥ x) ⬝ᵥ (P *ᵥ (N *ᵥ u)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma dotProduct_mulVec_symm {α : Type*} [Fintype α] {P : Matrix α α ℝ} (hP : P.IsSymm)
    (v w : α → ℝ) : v ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]

/-- Exact quadratic form of `linearPassivityKYP` for symmetric `P`. -/
theorem dotProduct_linearPassivityKYP_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (G : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (linearPassivityKYP A G C D P *ᵥ Sum.elim x u) =
      ((A *ᵥ x + G *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + G *ᵥ u)) - x ⬝ᵥ (P *ᵥ x)) -
        (C *ᵥ x + D *ᵥ u) ⬝ᵥ u := by
  rw [linearPassivityKYP_def, dotProduct_elim_fromBlocks]
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add,
    smul_eq_mul, dotProduct_transpose_mul_mul_mulVec, mulVec_add, add_dotProduct]
  have h5 : x ⬝ᵥ (Cᵀ *ᵥ u) = (C *ᵥ x) ⬝ᵥ u := by rw [dotProduct_mulVec, vecMul_transpose]
  have h6 : u ⬝ᵥ (C *ᵥ x) = (C *ᵥ x) ⬝ᵥ u := dotProduct_comm _ _
  have h7 : u ⬝ᵥ (Dᵀ *ᵥ u) = (D *ᵥ u) ⬝ᵥ u := by rw [dotProduct_mulVec, vecMul_transpose]
  have h8 : u ⬝ᵥ (D *ᵥ u) = (D *ᵥ u) ⬝ᵥ u := dotProduct_comm _ _
  rw [h5, h6, h7, h8, dotProduct_mulVec_symm hP (G *ᵥ u) (A *ᵥ x)]
  ring

/-- Quadratic storage passivity of `x⁺ = A x + G u`, `y = C x + D u` with `V(x) = xᵀ P x`
is equivalent to `(-linearPassivityKYP A G C D P).PosSemidef`. -/
theorem quadratic_passivity_iff_posSemidef_neg_linearPassivityKYP {n m : Type*} [Fintype n]
    [Fintype m] (A : Matrix n n ℝ) (G : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (∀ x u, (A *ᵥ x + G *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + G *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) ≤
        (C *ᵥ x + D *ᵥ u) ⬝ᵥ u) ↔
      (-linearPassivityKYP A G C D P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (-linearPassivityKYP A G C D P).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr (linearPassivityKYP_isSymm A G C D hP)).neg
  constructor
  · intro hle
    refine ⟨hH, fun z ↦ ?_⟩
    rw [← Sum.elim_comp_inl_inr z, star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg,
      dotProduct_linearPassivityKYP_mulVec A G C D hP]
    exact sub_nonpos.mpr (hle _ _)
  · rintro ⟨_, hpsd⟩ x u
    have hz := hpsd (Sum.elim x u)
    rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg,
      dotProduct_linearPassivityKYP_mulVec A G C D hP] at hz
    exact sub_nonpos.mp hz

/-- Without direct feedthrough (`D = 0`), negative semidefiniteness of `linearPassivityKYP` with
a positive definite matrix `P` forces both `G = 0` and `C = 0`. -/
theorem posSemidef_neg_linearPassivityKYP_zero_feedthrough_imp {n m : Type*} [Fintype n]
    [Finite m] {A : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix m n ℝ} {P : Matrix n n ℝ}
    (hP : P.PosDef) (hkyp : (-linearPassivityKYP A G C 0 P).PosSemidef) :
    G = 0 ∧ C = 0 := by
  have := Fintype.ofFinite m
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hle : ∀ x u, ((A *ᵥ x + G *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + G *ᵥ u)) - x ⬝ᵥ (P *ᵥ x)) ≤
      (C *ᵥ x) ⬝ᵥ u := by
    have hq := (quadratic_passivity_iff_posSemidef_neg_linearPassivityKYP A G C 0 hPsymm).mpr hkyp
    simpa [zero_mulVec, add_zero] using hq
  have hG0 : ∀ u : m → ℝ, G *ᵥ u = 0 := fun u ↦ by
    have hu := hle 0 u
    simp only [mulVec_zero, zero_add, zero_dotProduct, sub_zero] at hu
    by_contra hne
    exact (hP.dotProduct_mulVec_pos hne).not_ge (by simpa [star_trivial] using hu)
  have hG : G = 0 := by
    classical
    ext i j
    simpa [mulVec_single] using congrFun (hG0 (Pi.single j 1)) i
  have hC0 : ∀ x : n → ℝ, ∀ u : m → ℝ, (C *ᵥ x) ⬝ᵥ u = 0 := fun x u ↦ by
    have ht : ∀ t : ℝ, (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ x) ≤
        t * ((C *ᵥ x) ⬝ᵥ u) := fun t ↦ by
      have h1 := hle x (t • u)
      rwa [hG0 (t • u), add_zero, dotProduct_smul, smul_eq_mul] at h1
    set a : ℝ := (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ x)
    set b : ℝ := (C *ᵥ x) ⬝ᵥ u
    by_contra hb
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · have h1 := ht ((|a| + 1) / (-b))
      have hmul : ((|a| + 1) / (-b)) * b = -(|a| + 1) := by
        rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hneg.ne)]; ring
      rw [hmul] at h1
      linarith [neg_abs_le a]
    · have h1 := ht (-((|a| + 1) / b))
      have hmul : (-((|a| + 1) / b)) * b = -(|a| + 1) := by
        rw [neg_mul, div_mul_cancel₀ _ hpos.ne']
      rw [hmul] at h1
      linarith [neg_abs_le a]
  have hC : C = 0 := by
    classical
    ext j i
    have hji := hC0 (Pi.single i 1) (Pi.single j 1)
    simpa [mulVec_single] using hji
  exact ⟨hG, hC⟩

/-- Obstruction without feedthrough: if `P.PosDef` and `G ≠ 0 ∨ C ≠ 0`, then
`(-linearPassivityKYP A G C 0 P).PosSemidef` cannot hold. -/
theorem not_posSemidef_neg_linearPassivityKYP_zero_feedthrough {n m : Type*} [Fintype n]
    [Finite m] {A : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix m n ℝ} {P : Matrix n n ℝ}
    (hP : P.PosDef) (hGC : G ≠ 0 ∨ C ≠ 0) :
    ¬ (-linearPassivityKYP A G C 0 P).PosSemidef := fun hkyp ↦ by
  obtain ⟨rfl, rfl⟩ := posSemidef_neg_linearPassivityKYP_zero_feedthrough_imp hP hkyp
  exact hGC.elim (fun h ↦ h rfl) (fun h ↦ h rfl)

/-- No positive definite quadratic storage `V(x) = xᵀ P x` can certify passivity of
`x⁺ = A x + G u`, `y = C x` without feedthrough unless `G = 0 ∧ C = 0`. -/
theorem not_quadratic_passivity_zero_feedthrough {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix m n ℝ} {P : Matrix n n ℝ}
    (hP : P.PosDef) (hGC : G ≠ 0 ∨ C ≠ 0) :
    ¬ ∀ x u, (A *ᵥ x + G *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + G *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) ≤
      (C *ᵥ x) ⬝ᵥ u := by
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  intro hle
  apply not_posSemidef_neg_linearPassivityKYP_zero_feedthrough hP hGC
  rw [← quadratic_passivity_iff_posSemidef_neg_linearPassivityKYP A G C 0 hPsymm]
  simpa [zero_mulVec, add_zero] using hle

/-- Literal passivity block matrix with `+ D` in the `(2, 2)` block rather than
`-(1/2) • (D + Dᵀ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def literalPassivityKYP {n m : Type*} [Fintype n] (A : Matrix n n ℝ)
    (G : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * G - (1 / 2 : ℝ) • Cᵀ)
    (Gᵀ * P * A - (1 / 2 : ℝ) • C) (Gᵀ * P * G + D)

theorem literalPassivityKYP_def {n m : Type*} [Fintype n] (A : Matrix n n ℝ)
    (G : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (P : Matrix n n ℝ) :
    literalPassivityKYP A G C D P =
      Matrix.fromBlocks (Aᵀ * P * A - P) (Aᵀ * P * G - (1 / 2 : ℝ) • Cᵀ)
        (Gᵀ * P * A - (1 / 2 : ℝ) • C) (Gᵀ * P * G + D) := rfl

/-- Counterexample (`D = 1`) showing `(-literalPassivityKYP ...).PosSemidef` is infeasible for
every `P` even though `x⁺ = 0, y = u` is passive with quadratic storage `V(x) = xᵀ x`. -/
theorem literalPassivityKYP_counterexample_passive_infeasible :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsPassiveWithFeedthrough (fun x u ↦ A *ᵥ x + G *ᵥ u) (fun x u ↦ C *ᵥ x + D *ᵥ u) ∧
      ∀ P : Matrix (Fin 1) (Fin 1) ℝ, ¬ (-literalPassivityKYP A G C D P).PosSemidef := by
  intro A G C D
  refine ⟨⟨fun x ↦ x ⬝ᵥ x, ?_, fun x _ u ↦ ?_⟩, fun P hpsd ↦ ?_⟩
  · simpa only [one_mulVec] using (posDef_isPosDefFun_quad Matrix.PosDef.one).isPosSemidefFun
  · simp only [A, G, C, D, zero_mulVec, one_mulVec, zero_add, dotProduct_zero, zero_sub]
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    linarith
  · have hdiag := hpsd.diag_nonneg (i := Sum.inr 0)
    simp only [literalPassivityKYP, G, D, Matrix.neg_apply, fromBlocks_apply₂₂, transpose_zero,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.one_apply_eq] at hdiag
    linarith

/-- Counterexample (`D = -1`) showing `(-literalPassivityKYP ...).PosSemidef` can hold with
`P = 1 ≻ 0` even though `x⁺ = 0, y = -u` is not passive. -/
theorem literalPassivityKYP_counterexample_feasible_nonpassive :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := -1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    P.PosDef ∧ (-literalPassivityKYP A G C D P).PosSemidef ∧
      ¬ IsPassiveWithFeedthrough (fun x u ↦ A *ᵥ x + G *ᵥ u) (fun x u ↦ C *ᵥ x + D *ᵥ u) := by
  intro A G C D P
  refine ⟨Matrix.PosDef.one, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      simp only [Matrix.IsSymm, transpose_neg, literalPassivityKYP, fromBlocks_transpose, A, G, C,
        D, P, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_sub, transpose_one, zero_add,
        smul_zero, sub_zero]
    · rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg]
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, literalPassivityKYP,
        A, G, C, D, P, zero_sub, zero_add, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply_eq,
        Matrix.zero_apply, transpose_zero, smul_zero, neg_zero, mul_zero, zero_mul, zero_add,
        neg_mul, one_mul, add_zero]
      have h1 : -(z (Sum.inl default) * z (Sum.inl default)) ≤ 0 :=
        neg_nonpos.mpr (mul_self_nonneg _)
      have h2 : -(z (Sum.inr default) * z (Sum.inr default)) ≤ 0 :=
        neg_nonpos.mpr (mul_self_nonneg _)
      linarith
  · rintro ⟨V, hVpsd, hle⟩
    have h01 := hle 0 (mem_univ 0) (fun _ ↦ 1)
    simp only [A, G, C, D, zero_mulVec, neg_mulVec, one_mulVec, zero_add, hVpsd.map_zero,
      sub_self] at h01
    simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_one, Pi.neg_apply, mul_neg, mul_one] at h01
    linarith

/-- KYP block matrix for `(Q, S, R)`-dissipativity of `x⁺ = A x + G u`, `y = C x` with
storage `V(x) = xᵀ P x`:
`[[Aᵀ P A - P - Cᵀ Q C, Aᵀ P G - Cᵀ S], [Gᵀ P A - Sᵀ C, Gᵀ P G - R]]`. -/
@[expose, nolint defsWithUnderscore]
def linearQSRKYP {n m p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (Aᵀ * P * A - P - Cᵀ * Q * C) (Aᵀ * P * G - Cᵀ * S)
    (Gᵀ * P * A - Sᵀ * C) (Gᵀ * P * G - R)

theorem linearQSRKYP_def {n m p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ)
    (G : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix p p ℝ) (S : Matrix p m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    linearQSRKYP A G C Q S R P =
      Matrix.fromBlocks (Aᵀ * P * A - P - Cᵀ * Q * C) (Aᵀ * P * G - Cᵀ * S)
        (Gᵀ * P * A - Sᵀ * C) (Gᵀ * P * G - R) := rfl

/-- `linearQSRKYP` is symmetric whenever `P`, `Q`, and `R` are symmetric. -/
theorem linearQSRKYP_isSymm {n m p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ)
    (G : Matrix n m ℝ) (C : Matrix p n ℝ) {Q : Matrix p p ℝ} {S : Matrix p m ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (linearQSRKYP A G C Q S R P).IsSymm := by
  rw [linearQSRKYP_def, Matrix.IsSymm, fromBlocks_transpose, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hP.eq,
      transpose_mul, transpose_mul, transpose_transpose, hQ.eq, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hP.eq, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hP.eq, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hP.eq, hR.eq,
      Matrix.mul_assoc]

/-- Exact quadratic form identity for `linearQSRKYP` when `P` is symmetric. -/
theorem dotProduct_linearQSRKYP_mulVec {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (G : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix p p ℝ)
    (S : Matrix p m ℝ) (R : Matrix m m ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (linearQSRKYP A G C Q S R P *ᵥ Sum.elim x u) =
      ((A *ᵥ x + G *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + G *ᵥ u)) - x ⬝ᵥ (P *ᵥ x)) -
        qsrSupply Q S R (C *ᵥ x) u := by
  rw [linearQSRKYP_def, dotProduct_elim_fromBlocks, qsrSupply_apply]
  simp only [sub_mulVec, dotProduct_sub, dotProduct_transpose_mul_mul_mulVec, mulVec_add,
    dotProduct_add, add_dotProduct]
  have h4 : x ⬝ᵥ ((Cᵀ * S) *ᵥ u) = (C *ᵥ x) ⬝ᵥ (S *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h6 : u ⬝ᵥ ((Sᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (S *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [h4, h6, dotProduct_mulVec_symm hP (G *ᵥ u) (A *ᵥ x)]
  ring

/-- Quadratic storage `(Q, S, R)`-dissipativity of `x⁺ = A x + G u`, `y = C x` with
`V(x) = xᵀ P x` (`P, Q, R` symmetric) is equivalent to `(-linearQSRKYP A G C Q S R P).PosSemidef`.
-/
theorem quadratic_qsr_iff_posSemidef_neg_linearQSRKYP {n m p : Type*} [Fintype n] [Fintype m]
    [Fintype p] (A : Matrix n n ℝ) (G : Matrix n m ℝ) (C : Matrix p n ℝ) {Q : Matrix p p ℝ}
    (S : Matrix p m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hR : R.IsSymm) :
    (∀ x u, (A *ᵥ x + G *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + G *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) ≤
        qsrSupply Q S R (C *ᵥ x) u) ↔
      (-linearQSRKYP A G C Q S R P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (-linearQSRKYP A G C Q S R P).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr (linearQSRKYP_isSymm A G C hP hQ hR)).neg
  constructor
  · intro hle
    refine ⟨hH, fun z ↦ ?_⟩
    rw [← Sum.elim_comp_inl_inr z, star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg,
      dotProduct_linearQSRKYP_mulVec A G C Q S R hP]
    exact sub_nonpos.mpr (hle _ _)
  · rintro ⟨_, hpsd⟩ x u
    have hz := hpsd (Sum.elim x u)
    rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg,
      dotProduct_linearQSRKYP_mulVec A G C Q S R hP] at hz
    exact sub_nonpos.mp hz

/-- Existence of a positive definite quadratic storage `V(x) = xᵀ P x` certifying
`(Q, S, R)`-dissipativity of `x⁺ = A x + G u`, `y = C x`. -/
@[expose, nolint defsWithUnderscore]
def HasPDQuadraticQSRStorage {n m p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ)
    (G : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix p p ℝ) (S : Matrix p m ℝ)
    (R : Matrix m m ℝ) : Prop :=
  Q.IsSymm ∧ R.IsSymm ∧ ∃ P : Matrix n n ℝ, P.PosDef ∧
    (-linearQSRKYP A G C Q S R P).PosSemidef

theorem hasPDQuadraticQSRStorage_def {n m p : Type*} [Fintype n] [Fintype p] (A : Matrix n n ℝ)
    (G : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix p p ℝ) (S : Matrix p m ℝ)
    (R : Matrix m m ℝ) :
    HasPDQuadraticQSRStorage A G C Q S R =
      (Q.IsSymm ∧ R.IsSymm ∧ ∃ P : Matrix n n ℝ, P.PosDef ∧
        (-linearQSRKYP A G C Q S R P).PosSemidef) := rfl

@[simp, grind =]
theorem hasPDQuadraticQSRStorage_iff {n m p : Type*} [Fintype n] [Fintype p] {A : Matrix n n ℝ}
    {G : Matrix n m ℝ} {C : Matrix p n ℝ} {Q : Matrix p p ℝ} {S : Matrix p m ℝ}
    {R : Matrix m m ℝ} :
    HasPDQuadraticQSRStorage A G C Q S R ↔
      Q.IsSymm ∧ R.IsSymm ∧ ∃ P : Matrix n n ℝ, P.PosDef ∧
        (-linearQSRKYP A G C Q S R P).PosSemidef := Iff.rfl

/-- Positive definite quadratic KYP feasibility certifies global `(Q, S, R)`-dissipativity. -/
theorem HasPDQuadraticQSRStorage.isQSRDissipative {n m p : Type*} [Fintype n] [Fintype m]
    [Fintype p] {A : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ} {Q : Matrix p p ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} (h : HasPDQuadraticQSRStorage A G C Q S R) :
    IsQSRDissipative (fun x u ↦ A *ᵥ x + G *ᵥ u) (fun x ↦ C *ᵥ x) Q S R := by
  obtain ⟨hQ, hR, P, hP, hkyp⟩ := h
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hle := (quadratic_qsr_iff_posSemidef_neg_linearQSRKYP A G C S hPsymm hQ hR).mpr hkyp
  exact ⟨hQ, hR, fun x ↦ x ⬝ᵥ (P *ᵥ x), (posDef_isPosDefFun_quad hP).isPosSemidefFun,
    fun x _ u ↦ hle x u⟩

/-- The `(2, 2)` block of `-linearQSRKYP A G C Q S R P` gives `(R - Gᵀ * P * G).PosSemidef`. -/
theorem posSemidef_R_sub_of_neg_linearQSRKYP {n m p : Type*} [Fintype n] [Fintype p]
    {A : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ} {Q : Matrix p p ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hkyp : (-linearQSRKYP A G C Q S R P).PosSemidef) : (R - Gᵀ * P * G).PosSemidef := by
  have hsub := hkyp.submatrix (Sum.inr : m → n ⊕ m)
  convert hsub using 1
  ext i j
  simp [linearQSRKYP]

/-- If `P.PosSemidef` and `(-linearQSRKYP A G C Q S R P).PosSemidef`, then `R.PosSemidef`. -/
theorem posSemidef_R_of_neg_linearQSRKYP {n m p : Type*} [Fintype n] [Finite m] [Fintype p]
    {A : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ} {Q : Matrix p p ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hkyp : (-linearQSRKYP A G C Q S R P).PosSemidef) : R.PosSemidef := by
  have := Fintype.ofFinite m
  have h1 : (R - Gᵀ * P * G).PosSemidef := posSemidef_R_sub_of_neg_linearQSRKYP hkyp
  have h2 : (Gᵀ * P * G).PosSemidef := hP.conjTranspose_mul_mul_same G
  simpa [sub_add_cancel] using h1.add h2

/-- Positive definite quadratic `(Q, S, R)`-dissipativity implies `R.PosSemidef`. -/
theorem HasPDQuadraticQSRStorage.posSemidef_R {n m p : Type*} [Fintype n] [Finite m] [Fintype p]
    {A : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ} {Q : Matrix p p ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} (h : HasPDQuadraticQSRStorage A G C Q S R) :
    R.PosSemidef := by
  obtain ⟨_, _, P, hP, hkyp⟩ := h
  exact posSemidef_R_of_neg_linearQSRKYP hP.posSemidef hkyp

end LinearKYP

/-! ### 5. Necessary Condition `R ⪰ 0` for `(Q, S, R)`-Dissipativity -/

section NecessaryR
variable {n m p : Type*} [Fintype m] [Fintype p]

/-- Any globally `(Q, S, R)`-dissipative system without feedthrough satisfies `R.PosSemidef`,
without assuming differentiability of the dynamics or storage function. -/
theorem IsQSRDissipative.posSemidef_R {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hDiss : IsQSRDissipative f h Q S R) : R.PosSemidef := by
  obtain ⟨_, hR, V, hVpsd, hle⟩ := hDiss
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hR)
    fun v ↦ ?_
  rw [star_trivial]
  set c₀ : ℝ := h 0 ⬝ᵥ (Q *ᵥ h 0)
  set c₁ : ℝ := 2 * (h 0 ⬝ᵥ (S *ᵥ v))
  set r : ℝ := v ⬝ᵥ (R *ᵥ v)
  have hquad : ∀ t : ℝ, 0 ≤ c₀ + c₁ * t + r * t ^ 2 := fun t ↦ by
    have hV0 := hVpsd.map_zero
    have hVt := hle 0 (mem_univ 0) (t • v)
    rw [hV0, sub_zero, qsrSupply_smul_right] at hVt
    have hVnn := hVpsd.nonneg (mem_univ (f 0 (t • v)))
    linarith [show c₀ + c₁ * t + r * t ^ 2 =
      h 0 ⬝ᵥ (Q *ᵥ h 0) + 2 * t * (h 0 ⬝ᵥ (S *ᵥ v)) + t ^ 2 * (v ⬝ᵥ (R *ᵥ v)) by ring]
  by_contra hr
  push Not at hr
  have hrpos : 0 < -r := neg_pos.mpr hr
  set t : ℝ := (|c₀| + |c₁| + 1) / (-r) + 1
  have htge : 1 ≤ t := le_add_of_nonneg_left (div_nonneg (by positivity) hrpos.le)
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one htge
  have hrt : (-r) * t = |c₀| + |c₁| + 1 + (-r) := by
    dsimp only [t]; rw [mul_add, mul_div_cancel₀ _ hrpos.ne', mul_one]
  have hlin : c₁ + r * t < -(|c₀| + 1) := by linarith [le_abs_self c₁]
  have hmul : t * (c₁ + r * t) < -(|c₀| + 1) := by
    have h1 : t * (c₁ + r * t) < t * (-(|c₀| + 1)) := mul_lt_mul_of_pos_left hlin htpos
    have h2 : (|c₀| + 1) ≤ t * (|c₀| + 1) := le_mul_of_one_le_left (by positivity) htge
    linarith
  have hpoly : c₀ + c₁ * t + r * t ^ 2 < 0 := by
    have h0 : c₀ ≤ |c₀| := le_abs_self c₀
    nlinarith [show c₀ + c₁ * t + r * t ^ 2 = c₀ + t * (c₁ + r * t) by ring]
  exact hpoly.not_ge (hquad t)

/-- Any locally `(Q, S, R)`-dissipative system on `𝒳 ∈ 𝓝 0` with `f 0 0 = 0`,
`ContinuousAt (f 0) 0`, and `h 0 = 0` satisfies `R.PosSemidef`. -/
theorem IsLocallyQSRDissipative.posSemidef_R {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} {𝒳 : Set (n → ℝ)} {Q : Matrix p p ℝ} {S : Matrix p m ℝ}
    {R : Matrix m m ℝ} (h𝒳 : 𝒳 ∈ 𝓝 (0 : n → ℝ)) (hf0 : f 0 0 = 0)
    (hf_cont : ContinuousAt (f 0) 0) (hh0 : h 0 = 0)
    (hDiss : IsLocallyQSRDissipative f h 𝒳 Q S R) : R.PosSemidef := by
  obtain ⟨_, hR, V, hVpsd, hle⟩ := hDiss
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hR)
    fun v ↦ ?_
  rw [star_trivial]
  have htend : Tendsto (fun t : ℝ ↦ f 0 (t • v)) (𝓝 0) (𝓝 (0 : n → ℝ)) := by
    have hsmul : Tendsto (fun t : ℝ ↦ t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : m → ℝ)) := by
      simpa only [id_eq, zero_smul] using
        (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).smul (tendsto_const_nhds (x := v))
    have hf0_tend : Tendsto (f 0) (𝓝 (0 : m → ℝ)) (𝓝 (0 : n → ℝ)) := by
      simpa [hf0] using hf_cont.tendsto
    exact hf0_tend.comp hsmul
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (htend.eventually h𝒳)
  set t : ℝ := δ / 2
  have htmem : f 0 (t • v) ∈ 𝒳 := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith)
  have hVnn : 0 ≤ V (f 0 (t • v)) := hVpsd.nonneg htmem
  have hVt := hle 0 hVpsd.zero_mem (t • v)
  rw [hVpsd.map_zero, sub_zero, hh0, qsrSupply_zero_left, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hVt
  have hsq : 0 < t * t := mul_pos (half_pos hδpos) (half_pos hδpos)
  nlinarith

/-- For an admissible discrete-time system, local `(Q, S, R)`-dissipativity on `𝒳 ∈ 𝓝 0`
implies `R.PosSemidef`. -/
theorem IsLocallyQSRDissipative.posSemidef_R_of_admissible [Fintype n]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)} {𝒳 : Set (n → ℝ)}
    {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hSys : IsAdmissibleDTSys f h) (h𝒳 : 𝒳 ∈ 𝓝 (0 : n → ℝ))
    (hDiss : IsLocallyQSRDissipative f h 𝒳 Q S R) : R.PosSemidef :=
  hDiss.posSemidef_R h𝒳 hSys.f_zero (hSys.continuousAt_input_zero 0) hSys.h_zero

private lemma second_deriv_nonneg_of_min_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0)
    (hgnn : ∀ t : ℝ, 0 ≤ g t) : 0 ≤ deriv (deriv g) 0 := by
  have hmin : IsLocalMin g 0 := Filter.Eventually.of_forall fun t ↦ by simpa [hg0] using hgnn t
  have hd0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  have hdiff_d : DifferentiableAt ℝ (deriv g) 0 :=
    ((hg.deriv' (n := 1)).differentiable (by norm_num)).differentiableAt
  by_contra hlt
  push Not at hlt
  have hslope : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ * (deriv g t - deriv g 0)) (𝓝[≠] 0)
      (𝓝 (deriv (deriv g) 0)) := hasDerivAt_iff_tendsto_slope.mp hdiff_d.hasDerivAt
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t - 0)⁻¹ * (deriv g t - deriv g 0) < 0 :=
    hslope.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  set b : ℝ := δ / 2
  have hbpos : 0 < b := half_pos hδpos
  obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hbpos
    hg.continuous.continuousOn fun _ _ ↦
      (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hcdist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    have hcb : c < δ / 2 := hc.2
    linarith
  have hcs : (c - 0)⁻¹ * (deriv g c - deriv g 0) < 0 := hδ hcdist hc.1.ne'
  rw [sub_zero, hd0, sub_zero] at hcs
  have hc_neg : deriv g c < 0 := by
    have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc.1
    nlinarith
  have hgb_neg : g b < 0 := by
    have h1 : g b = b * deriv g c := by
      have : deriv g c = (g b - g 0) / (b - 0) := hc_slope
      rw [hg0, sub_zero, sub_zero] at this
      field_simp [hbpos.ne'] at this ⊢
      linarith
    rw [h1]
    exact mul_neg_of_pos_of_neg hbpos hc_neg
  exact hgb_neg.not_ge (hgnn b)

/-- Second-derivative Hessian inequality at the origin for a `C^2` storage function `V` and
`C^2` input map `u ↦ f 0 u` of an admissible `(Q, S, R)`-dissipative system. -/
theorem lemma1_secondDeriv_ineq_at_origin [Fintype n] {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (p → ℝ)} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    {V : (n → ℝ) → ℝ} (hSys : IsAdmissibleDTSys f h) (hV_cont : ContDiff ℝ 2 V)
    (hf_cont : ContDiff ℝ 2 (f 0))
    (hStorage : HasLocalStorage f h Set.univ (qsrSupply Q S R) V) (v : m → ℝ) :
    0 ≤ deriv (deriv (fun t : ℝ ↦ dissipationRate f h (qsrSupply Q S R) V 0 (t • v))) 0 ∧
      0 ≤ fderiv ℝ (fderiv ℝ V) 0 (fderiv ℝ (f 0) 0 v) (fderiv ℝ (f 0) 0 v) ∧
      fderiv ℝ (fderiv ℝ V) 0 (fderiv ℝ (f 0) 0 v) (fderiv ℝ (f 0) 0 v) ≤
        2 * (v ⬝ᵥ (R *ᵥ v)) ∧
      deriv (deriv (fun t : ℝ ↦ dissipationRate f h (qsrSupply Q S R) V 0 (t • v))) 0 =
        2 * (v ⬝ᵥ (R *ᵥ v)) -
          fderiv ℝ (fderiv ℝ V) 0 (fderiv ℝ (f 0) 0 v) (fderiv ℝ (f 0) 0 v) := by
  obtain ⟨hVpsd, hle⟩ := hStorage
  have hline_cont : ContDiff ℝ 2 (fun t : ℝ ↦ t • v) := contDiff_id.smul contDiff_const
  have hg_cont : ContDiff ℝ 2 (fun t : ℝ ↦ V (f 0 (t • v))) :=
    (hV_cont.comp hf_cont).comp hline_cont
  have hs_cont : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2 * (v ⬝ᵥ (R *ᵥ v))) :=
    (contDiff_id.pow 2).mul contDiff_const
  have hφ_eq : (fun t : ℝ ↦ dissipationRate f h (qsrSupply Q S R) V 0 (t • v)) =
      fun t : ℝ ↦ t ^ 2 * (v ⬝ᵥ (R *ᵥ v)) - V (f 0 (t • v)) := by
    ext t
    simp only [dissipationRate_apply, hSys.h_zero, qsrSupply_zero_left, hVpsd.map_zero,
      add_zero, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hφ_cont : ContDiff ℝ 2 (fun t : ℝ ↦ dissipationRate f h (qsrSupply Q S R) V 0 (t • v)) := by
    rw [hφ_eq]; exact hs_cont.sub hg_cont
  have hφ_nn : ∀ t : ℝ, 0 ≤ dissipationRate f h (qsrSupply Q S R) V 0 (t • v) := fun t ↦ by
    have h1 := hle 0 (mem_univ 0) (t • v)
    simp only [dissipationRate_apply]; linarith
  have hφ_0 : dissipationRate f h (qsrSupply Q S R) V 0 ((0 : ℝ) • v) = 0 := by
    simp [dissipationRate_apply, hSys.h_zero, hSys.f_zero, hVpsd.map_zero]
  have hφ_d2 :
      0 ≤ deriv (deriv (fun t : ℝ ↦ dissipationRate f h (qsrSupply Q S R) V 0 (t • v))) 0 :=
    second_deriv_nonneg_of_min_zero hφ_cont hφ_0 (by simpa using hφ_nn)
  have hg_nn : ∀ t : ℝ, 0 ≤ V (f 0 (t • v)) := fun t ↦ hVpsd.nonneg (mem_univ _)
  have hg_0 : V (f 0 ((0 : ℝ) • v)) = 0 := by simp [hSys.f_zero, hVpsd.map_zero]
  have hV_diff1 : Differentiable ℝ V := hV_cont.differentiable (by norm_num)
  have hf_diff1 : Differentiable ℝ (f 0) := hf_cont.differentiable (by norm_num)
  have hf_fderiv_diff : Differentiable ℝ (fderiv ℝ V) :=
    (hV_cont.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hV_min : IsLocalMin V 0 :=
    Filter.Eventually.of_forall fun z ↦ by simpa [hVpsd.map_zero] using hVpsd.nonneg (mem_univ z)
  have hDV0 : fderiv ℝ V 0 = 0 := hV_min.fderiv_eq_zero
  have hg_deriv1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ V (f 0 (s • v))) t =
      fderiv ℝ V (f 0 (t • v)) (fderiv ℝ (f 0) (t • v) v) := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ f 0 (s • v)) (fderiv ℝ (f 0) (t • v) v) t :=
      hf_diff1.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const v)
    exact (hV_diff1.differentiableAt.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hg_deriv2 : deriv (deriv (fun t : ℝ ↦ V (f 0 (t • v)))) 0 =
      fderiv ℝ (fderiv ℝ V) 0 (fderiv ℝ (f 0) 0 v) (fderiv ℝ (f 0) 0 v) := by
    have hfun : deriv (fun s : ℝ ↦ V (f 0 (s • v))) =
        fun t : ℝ ↦ fderiv ℝ V (f 0 (t • v)) (fderiv ℝ (f 0) (t • v) v) := funext hg_deriv1
    rw [hfun]
    have hlin0 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have hlin := hf_diff1.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hlin0
    have hA := hf_fderiv_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hlin
    have hB : DifferentiableAt ℝ (fun t : ℝ ↦ fderiv ℝ (f 0) (t • v) v) 0 :=
      ((((hf_cont.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).comp
        (hline_cont.differentiable (by norm_num))).clm_apply
        (differentiable_const v)).differentiableAt
    have hclm := hA.clm_apply hB.hasDerivAt
    simpa [Function.comp_def, hSys.f_zero, hDV0] using hclm.deriv
  have hg_d2_nn : 0 ≤ deriv (deriv (fun t : ℝ ↦ V (f 0 (t • v)))) 0 :=
    second_deriv_nonneg_of_min_zero hg_cont hg_0 (by simpa using hg_nn)
  have hs_d2 : deriv (deriv (fun t : ℝ ↦ t ^ 2 * (v ⬝ᵥ (R *ᵥ v)))) 0 =
      2 * (v ⬝ᵥ (R *ᵥ v)) := by
    have h1 : deriv (fun t : ℝ ↦ t ^ 2 * (v ⬝ᵥ (R *ᵥ v))) =
        fun t : ℝ ↦ (2 * (v ⬝ᵥ (R *ᵥ v))) * t := by
      ext t
      have hsq : (fun s : ℝ ↦ s ^ 2 * (v ⬝ᵥ (R *ᵥ v))) =
          fun s : ℝ ↦ (s * s) * (v ⬝ᵥ (R *ᵥ v)) := by
        ext s; ring
      have hd : HasDerivAt (fun s : ℝ ↦ (s * s) * (v ⬝ᵥ (R *ᵥ v)))
          ((1 * t + t * 1) * (v ⬝ᵥ (R *ᵥ v))) t :=
        ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const (v ⬝ᵥ (R *ᵥ v))
      rw [hsq, hd.deriv]; ring
    rw [h1]
    have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * (v ⬝ᵥ (R *ᵥ v))) * t)
        (2 * (v ⬝ᵥ (R *ᵥ v))) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * (v ⬝ᵥ (R *ᵥ v))))
    exact hd2.deriv
  have hφ_d2_eq : deriv (deriv (fun t : ℝ ↦ dissipationRate f h (qsrSupply Q S R) V 0 (t • v))) 0 =
      2 * (v ⬝ᵥ (R *ᵥ v)) -
        fderiv ℝ (fderiv ℝ V) 0 (fderiv ℝ (f 0) 0 v) (fderiv ℝ (f 0) 0 v) := by
    have hsub1 : deriv (fun t : ℝ ↦ t ^ 2 * (v ⬝ᵥ (R *ᵥ v)) - V (f 0 (t • v))) =
        fun t ↦ deriv (fun s : ℝ ↦ s ^ 2 * (v ⬝ᵥ (R *ᵥ v))) t -
          deriv (fun s : ℝ ↦ V (f 0 (s • v))) t := by
      ext t
      exact deriv_sub (hs_cont.differentiable (by norm_num) |>.differentiableAt)
        (hg_cont.differentiable (by norm_num) |>.differentiableAt)
    have hd_s : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ s ^ 2 * (v ⬝ᵥ (R *ᵥ v)))) 0 :=
      ((hs_cont.deriv' (n := 1)).differentiable (by norm_num)).differentiableAt
    have hd_g : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ V (f 0 (s • v)))) 0 :=
      ((hg_cont.deriv' (n := 1)).differentiable (by norm_num)).differentiableAt
    rw [hφ_eq, hsub1, deriv_fun_sub hd_s hd_g, hs_d2, hg_deriv2]
  refine ⟨hφ_d2, ?_, ?_, hφ_d2_eq⟩
  · linarith [hg_d2_nn, hg_deriv2]
  · linarith [hφ_d2, hφ_d2_eq]
end NecessaryR

/-! ### 6. Virtual Outputs and Equivalence with `(Q, S, R)`-Dissipativity -/

section VirtualOutput
variable {n m : Type*} [Fintype m]

/-- Virtual output `z = h x + Rhat *ᵥ u` obtained by adding a direct linear feedthrough `Rhat`. -/
@[expose, nolint defsWithUnderscore]
def virtualOutput (h : (n → ℝ) → (m → ℝ)) (Rhat : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    m → ℝ :=
  h x + Rhat *ᵥ u

theorem virtualOutput_def (h : (n → ℝ) → (m → ℝ)) (Rhat : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    virtualOutput h Rhat x u = h x + Rhat *ᵥ u := rfl
@[simp, grind =]
theorem virtualOutput_apply (h : (n → ℝ) → (m → ℝ)) (Rhat : Matrix m m ℝ) (x : n → ℝ)
    (u : m → ℝ) : virtualOutput h Rhat x u = h x + Rhat *ᵥ u := rfl
theorem virtualOutput_zero_zero {h : (n → ℝ) → (m → ℝ)} (Rhat : Matrix m m ℝ) (hh0 : h 0 = 0) :
    virtualOutput h Rhat 0 0 = 0 := by simp [virtualOutput_apply, hh0]

/-- Continuity of `(x, u) ↦ virtualOutput h Rhat x u` when `h` is continuous. -/
theorem continuous_virtualOutput {h : (n → ℝ) → (m → ℝ)} (Rhat : Matrix m m ℝ)
    (hh : Continuous h) : Continuous (Function.uncurry (virtualOutput h Rhat)) :=
  (hh.comp continuous_fst).add ((continuous_mulVec Rhat).comp continuous_snd)

/-- Virtual passivity supply `zᵀ u = (y + Rhat u)ᵀ u` equals `qsrSupply 0 ((1/2) I) Rhat y u`. -/
theorem virtualOutput_dotProduct_eq_qsrSupply [DecidableEq m] (h : (n → ℝ) → (m → ℝ))
    (Rhat : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    virtualOutput h Rhat x u ⬝ᵥ u = qsrSupply 0 ((1 / 2 : ℝ) • 1) Rhat (h x) u := by
  simp only [virtualOutput_apply, add_dotProduct, qsrSupply_apply, zero_mulVec, dotProduct_zero,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, zero_add]
  rw [dotProduct_comm (Rhat *ᵥ u) u]; ring

/-- Virtual output-strict passivity supply `zᵀ u - yᵀ Qhat y` equals
`qsrSupply (-Qhat) ((1/2) I) Rhat y u`. -/
theorem virtualOutput_dotProduct_sub_eq_qsrSupply [DecidableEq m] (h : (n → ℝ) → (m → ℝ))
    (Qhat Rhat : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    virtualOutput h Rhat x u ⬝ᵥ u - h x ⬝ᵥ (Qhat *ᵥ h x) =
      qsrSupply (-Qhat) ((1 / 2 : ℝ) • 1) Rhat (h x) u := by
  simp only [virtualOutput_apply, add_dotProduct, qsrSupply_apply, neg_mulVec, dotProduct_neg,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (Rhat *ᵥ u) u]; ring

/-- Block-matrix identity for the virtual-output passivity supply rate. -/
theorem dotProduct_fromBlocks_virtual_passivity [DecidableEq m] (Rhat : Matrix m m ℝ)
    (y u : m → ℝ) :
    (y + Rhat *ᵥ u) ⬝ᵥ u =
      Sum.elim y u ⬝ᵥ
        (Matrix.fromBlocks 0 ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) Rhat *ᵥ Sum.elim y u) := by
  have ht : ((1 / 2 : ℝ) • (1 : Matrix m m ℝ))ᵀ = (1 / 2 : ℝ) • 1 := by
    rw [transpose_smul, transpose_one]
  nth_rw 2 [← ht]; rw [dotProduct_fromBlocks_qsrSupply]
  simp only [qsrSupply_apply, zero_mulVec, dotProduct_zero, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, zero_add, add_dotProduct]
  rw [dotProduct_comm (Rhat *ᵥ u) u]; ring

/-- Block-matrix identity for the virtual-output strict passivity supply `zᵀ u - yᵀ Qhat y`. -/
theorem dotProduct_fromBlocks_virtual_outputStrict [DecidableEq m] (Qhat Rhat : Matrix m m ℝ)
    (y u : m → ℝ) :
    (y + Rhat *ᵥ u) ⬝ᵥ u - y ⬝ᵥ (Qhat *ᵥ y) =
      Sum.elim y u ⬝ᵥ
        (Matrix.fromBlocks (-Qhat) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) Rhat *ᵥ Sum.elim y u) := by
  have ht : ((1 / 2 : ℝ) • (1 : Matrix m m ℝ))ᵀ = (1 / 2 : ℝ) • 1 := by
    rw [transpose_smul, transpose_one]
  nth_rw 2 [← ht]; rw [dotProduct_fromBlocks_qsrSupply]
  simp only [qsrSupply_apply, neg_mulVec, dotProduct_neg, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, add_dotProduct]
  rw [dotProduct_comm (Rhat *ᵥ u) u]; ring

/-- Local output strict passivity with respect to virtual output `z = h x + Rhat u` and
true-output dissipation penalty `ρ(h x)`. -/
@[expose, nolint defsWithUnderscore]
def IsLocallyVirtualOutputStrictlyPassive (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (𝒳 : Set (n → ℝ)) (Rhat : Matrix m m ℝ)
    (ρ : (m → ℝ) → ℝ) : Prop :=
  IsPosDefFun Set.univ ρ ∧ ∃ V, IsPosSemidefFun 𝒳 V ∧
    ∀ x ∈ 𝒳, ∀ u : m → ℝ, V (f x u) - V x ≤ virtualOutput h Rhat x u ⬝ᵥ u - ρ (h x)

theorem isLocallyVirtualOutputStrictlyPassive_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (𝒳 : Set (n → ℝ)) (Rhat : Matrix m m ℝ) (ρ : (m → ℝ) → ℝ) :
    IsLocallyVirtualOutputStrictlyPassive f h 𝒳 Rhat ρ =
      (IsPosDefFun Set.univ ρ ∧ ∃ V, IsPosSemidefFun 𝒳 V ∧
        ∀ x ∈ 𝒳, ∀ u : m → ℝ, V (f x u) - V x ≤ virtualOutput h Rhat x u ⬝ᵥ u - ρ (h x)) := rfl
@[simp, grind =]
theorem isLocallyVirtualOutputStrictlyPassive_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (m → ℝ)} {𝒳 : Set (n → ℝ)} {Rhat : Matrix m m ℝ} {ρ : (m → ℝ) → ℝ} :
    IsLocallyVirtualOutputStrictlyPassive f h 𝒳 Rhat ρ ↔
      IsPosDefFun Set.univ ρ ∧ ∃ V, IsPosSemidefFun 𝒳 V ∧
        ∀ x ∈ 𝒳, ∀ u : m → ℝ, V (f x u) - V x ≤ virtualOutput h Rhat x u ⬝ᵥ u - ρ (h x) := Iff.rfl

/-- Global output strict passivity with respect to virtual output `z = h x + Rhat u` and
true-output penalty `ρ(h x)`. -/
@[expose, nolint defsWithUnderscore]
def IsVirtualOutputStrictlyPassive (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (Rhat : Matrix m m ℝ) (ρ : (m → ℝ) → ℝ) : Prop :=
  IsLocallyVirtualOutputStrictlyPassive f h Set.univ Rhat ρ

theorem isVirtualOutputStrictlyPassive_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (Rhat : Matrix m m ℝ) (ρ : (m → ℝ) → ℝ) :
    IsVirtualOutputStrictlyPassive f h Rhat ρ =
      IsLocallyVirtualOutputStrictlyPassive f h Set.univ Rhat ρ := rfl

@[simp, grind =]
theorem isVirtualOutputStrictlyPassive_iff {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (m → ℝ)} {Rhat : Matrix m m ℝ} {ρ : (m → ℝ) → ℝ} :
    IsVirtualOutputStrictlyPassive f h Rhat ρ ↔
      IsPosDefFun Set.univ ρ ∧ ∃ V, IsPosSemidefFun Set.univ V ∧
        ∀ x u, V (f x u) - V x ≤ virtualOutput h Rhat x u ⬝ᵥ u - ρ (h x) := by
  simp [isVirtualOutputStrictlyPassive_def]

/-- Local passivity with virtual output `z = h x + Rhat u` (`Rhat` symmetric) is equivalent to
local `(0, (1/2) I, Rhat)`-dissipativity with respect to the true output. -/
theorem isLocallyPassiveWithFeedthrough_virtualOutput_iff_isLocallyQSRDissipative
    [DecidableEq m] {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)}
    {𝒳 : Set (n → ℝ)} {Rhat : Matrix m m ℝ} (hRhat : Rhat.IsSymm) :
    IsLocallyPassiveWithFeedthrough f (virtualOutput h Rhat) 𝒳 ↔
      IsLocallyQSRDissipative f h 𝒳 0 ((1 / 2 : ℝ) • 1) Rhat := by
  simp only [isLocallyPassiveWithFeedthrough_iff, isLocallyQSRDissipative_iff,
    hasLocalStorage_iff, virtualOutput_dotProduct_eq_qsrSupply, Matrix.IsSymm, transpose_zero,
    hRhat.eq, true_and]

/-- Passivity with virtual output `z = h x + Rhat u` (`Rhat` symmetric) is equivalent to
`(0, (1/2) I, Rhat)`-dissipativity with respect to the true output. -/
theorem isPassiveWithFeedthrough_virtualOutput_iff_isQSRDissipative [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)} {Rhat : Matrix m m ℝ}
    (hRhat : Rhat.IsSymm) :
    IsPassiveWithFeedthrough f (virtualOutput h Rhat) ↔
      IsQSRDissipative f h 0 ((1 / 2 : ℝ) • 1) Rhat :=
  isLocallyPassiveWithFeedthrough_virtualOutput_iff_isLocallyQSRDissipative hRhat

/-- Local output strict passivity with virtual output `z = h x + Rhat u` and PD quadratic
penalty `ρ(y) = yᵀ Qhat y` (`Qhat ≻ 0`, `Rhat` symmetric) is equivalent to local
`(-Qhat, (1/2) I, Rhat)`-dissipativity with respect to the true output. -/
theorem isLocallyVirtualOutputStrictlyPassive_quad_iff_isLocallyQSRDissipative [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)} {𝒳 : Set (n → ℝ)}
    {Qhat Rhat : Matrix m m ℝ} (hQhat : Qhat.PosDef) (hRhat : Rhat.IsSymm) :
    IsLocallyVirtualOutputStrictlyPassive f h 𝒳 Rhat (fun y ↦ y ⬝ᵥ (Qhat *ᵥ y)) ↔
      IsLocallyQSRDissipative f h 𝒳 (-Qhat) ((1 / 2 : ℝ) • 1) Rhat := by
  have hQsymm : (-Qhat).IsSymm := (Matrix.isHermitian_iff_isSymm.mp hQhat.isHermitian).neg
  simp only [isLocallyVirtualOutputStrictlyPassive_iff, isLocallyQSRDissipative_iff,
    hasLocalStorage_iff, posDef_isPosDefFun_quad hQhat, hQsymm, hRhat, true_and,
    virtualOutput_dotProduct_sub_eq_qsrSupply]

/-- Output strict passivity with virtual output `z = h x + Rhat u` and PD quadratic penalty
`ρ(y) = yᵀ Qhat y` (`Qhat ≻ 0`, `Rhat` symmetric) is equivalent to
`(-Qhat, (1/2) I, Rhat)`-dissipativity with respect to the true output. -/
theorem isVirtualOutputStrictlyPassive_quad_iff_isQSRDissipative [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (m → ℝ)}
    {Qhat Rhat : Matrix m m ℝ} (hQhat : Qhat.PosDef) (hRhat : Rhat.IsSymm) :
    IsVirtualOutputStrictlyPassive f h Rhat (fun y ↦ y ⬝ᵥ (Qhat *ᵥ y)) ↔
      IsQSRDissipative f h (-Qhat) ((1 / 2 : ℝ) • 1) Rhat :=
  isLocallyVirtualOutputStrictlyPassive_quad_iff_isLocallyQSRDissipative hQhat hRhat
end VirtualOutput

/-! ### 7. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Two-state discrete-time linear dynamics without feedthrough: `x⁺ = (1/2) x + u`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessDrift (x u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x + (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u

/-- Identity output map `y = x` on `Fin 2 → ℝ`. -/
@[nolint defsWithUnderscore]
def witnessOutput (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x

/-- `witnessDrift` and `witnessOutput` form an admissible discrete-time system. -/
theorem witness_isAdmissibleDTSys : IsAdmissibleDTSys witnessDrift witnessOutput :=
  isAdmissibleDTSys_linear ((1 / 2 : ℝ) • 1) 1 1

/-- The feedthrough-free system `(witnessDrift, witnessOutput)` is not passive. -/
theorem witness_not_isPassive : ¬ IsPassive witnessDrift witnessOutput := by
  intro hP
  have hsurj : Function.Surjective (witnessDrift 0) := fun z ↦
    ⟨z, by simp [witnessDrift]⟩
  have h0 := eq_zero_of_isPassive_of_surjective hP (by simp [witnessOutput]) hsurj (fun _ ↦ 1)
  have h1 := congrFun h0 0
  simp [witnessOutput] at h1

/-- `(witnessDrift, witnessOutput)` satisfies the `(Q, S, R)` KYP LMI with `Q = -(1/2) I`,
`S = (1/2) I`, `R = 2 I`, and storage `P = I ≻ 0`. -/
theorem witness_hasPDQuadraticQSRStorage :
    HasPDQuadraticQSRStorage ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (-(1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((2 : ℝ) • 1) := by
  have hQsymm : (-(1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    simp [Matrix.IsSymm]
  have hRsymm : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    simp [Matrix.IsSymm]
  refine ⟨hQsymm, hRsymm, 1, Matrix.PosDef.one, ?_⟩
  rw [← quadratic_qsr_iff_posSemidef_neg_linearQSRKYP _ _ _ _ (by simp [Matrix.IsSymm])
    hQsymm hRsymm]
  intro x u
  simp only [smul_mulVec, one_mulVec, qsrSupply_apply, neg_smul, neg_mulVec, dotProduct_neg,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, add_dotProduct, dotProduct_add]
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hux : u ⬝ᵥ x = x ⬝ᵥ u := dotProduct_comm u x
  linarith

/-- `(witnessDrift, witnessOutput)` is globally `(-(1/2) I, (1/2) I, 2 I)`-dissipative. -/
theorem witness_isQSRDissipative :
    IsQSRDissipative witnessDrift witnessOutput
      (-(1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((2 : ℝ) • 1) :=
  witness_hasPDQuadraticQSRStorage.isQSRDissipative

/-- `(witnessDrift, witnessOutput)` is output strictly passive with respect to virtual output
`z = y + 2 u` and PD penalty `ρ(y) = (1/2) yᵀ y`. -/
theorem witness_isVirtualOutputStrictlyPassive :
    IsVirtualOutputStrictlyPassive witnessDrift witnessOutput ((2 : ℝ) • 1)
      (fun y ↦ y ⬝ᵥ (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ y)) := by
  have hQhat : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hRhat : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    simp [Matrix.IsSymm]
  exact (isVirtualOutputStrictlyPassive_quad_iff_isQSRDissipative hQhat hRhat).mpr
    (by simpa only [neg_smul] using witness_isQSRDissipative)

/-- `(witnessDrift, witnessOutput)` is passive with respect to the virtual output `z = y + 2 u`. -/
theorem witness_isPassiveWithFeedthrough_virtualOutput :
    IsPassiveWithFeedthrough witnessDrift (virtualOutput witnessOutput ((2 : ℝ) • 1)) := by
  have hRhat : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    simp [Matrix.IsSymm]
  refine (isPassiveWithFeedthrough_virtualOutput_iff_isQSRDissipative hRhat).mpr ?_
  obtain ⟨_, hR, V, hVpsd, hle⟩ := witness_isQSRDissipative
  refine ⟨by simp [Matrix.IsSymm], hR, V, hVpsd, fun x hx u ↦ ?_⟩
  have h1 := hle x hx u
  simp only [qsrSupply_apply, neg_smul, neg_mulVec, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, smul_mulVec, one_mulVec, zero_mulVec, dotProduct_zero, zero_add] at h1 ⊢
  have hy : 0 ≤ witnessOutput x ⬝ᵥ witnessOutput x :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith

end Witnesses

end Papers.arxiv_2311_08088
