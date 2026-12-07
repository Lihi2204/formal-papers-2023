module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Core Definitions for Linear Problems, Homogeneous Algorithms, and Cones

Core abstractions for David Krieg and Peter Kritzer, *Homogeneous algorithms and solvable problems
on cones* (`arXiv:2311.15767`), built on `Mathlib` and
`PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius`:

1. **Homogeneity and real convexity**: `IsPosHomogeneous`, `IsHomogeneous`, `IsPosHomogeneousOn`,
   `IsHomogeneousOn`, `IsRealConvex`, `IsCone`, and `inflationCone`.
2. **Adaptive fixed-cardinality algorithms**: `InfoMapping`, `Alg`, `Alg.eval`, `Alg.IsNonAdaptive`,
   `Alg.IsHomogeneous`, `Alg.IsPosHomogeneous`, `worstCaseErr`, `relErr`, `diamInfo`, `radInfo`,
   `minErr`, `minHomNonAdapErr`, `minPosHomNonAdapErr`, `minRelErr`.
3. **Linear problems, uniform solvability, and complexity**: `IsLinearProblem`,
   `IsUniformlySolvable`, `infoComp`.
4. **Adaptive-cardinality algorithms and weak solvability**: `VarInfoMapping`, `VarAlg`,
   `VarAlg.cost`, `VarAlg.eval`, `IsEpsApprox`, `IsWeaklySolvable`.

## Main declarations

* `Papers.arxiv_2311_15767.IsPosHomogeneous`, `Papers.arxiv_2311_15767.IsHomogeneous`,
  `Papers.arxiv_2311_15767.IsRealConvex`, `Papers.arxiv_2311_15767.IsCone`,
  `Papers.arxiv_2311_15767.inflationCone`.
* `Papers.arxiv_2311_15767.InfoMapping`, `Papers.arxiv_2311_15767.Alg`,
  `Papers.arxiv_2311_15767.worstCaseErr`, `Papers.arxiv_2311_15767.relErr`,
  `Papers.arxiv_2311_15767.diamInfo`, `Papers.arxiv_2311_15767.radInfo`,
  `Papers.arxiv_2311_15767.minErr`, `Papers.arxiv_2311_15767.minHomNonAdapErr`,
  `Papers.arxiv_2311_15767.minRelErr`.
* `Papers.arxiv_2311_15767.IsLinearProblem`,
  `Papers.arxiv_2311_15767.IsUniformlySolvable`, `Papers.arxiv_2311_15767.infoComp`.
* `Papers.arxiv_2311_15767.VarInfoMapping`, `Papers.arxiv_2311_15767.VarAlg`,
  `Papers.arxiv_2311_15767.IsEpsApprox`, `Papers.arxiv_2311_15767.IsWeaklySolvable`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex`:
  - Section 1.1 (`L178-246`): `InfoMapping`, `Alg`, `worstCaseErr`, `IsLinearProblem`.
  - Section 1.2 (`L294-312`) & Notation (`L414-419`): `IsPosHomogeneous`, `IsHomogeneous`,
    `minErr`, `minHomNonAdapErr`.
  - Section 2 (`L430-446`, `L703-729`): `diamInfo`, `radInfo`, `relErr`, `minRelErr`.
  - Section 4 (`L970-1051`): `IsUniformlySolvable`, `infoComp`, `IsCone`, `VarInfoMapping`,
    `VarAlg`, `IsEpsApprox`, `IsWeaklySolvable`, `inflationCone`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ENNReal
open NumericalAnalysis.OptimalRecovery

namespace Papers.arxiv_2311_15767

/-! ### 1. Homogeneity, Real Convexity, and Cones -/

section Homogeneity

variable (𝕂 : Type*) {ℱ 𝒢 : Type*}

/-- Positive homogeneity of a map `ψ : ℱ → 𝒢` on a `𝕂`-module: `ψ ((r : 𝕂) • f) = (r : 𝕂) • ψ f`
for all `r : ℝ` with `0 ≤ r` and all `f : ℱ`. -/
@[expose]
def IsPosHomogeneous [RCLike 𝕂] [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (ψ : ℱ → 𝒢) : Prop :=
  ∀ (r : ℝ), 0 ≤ r → ∀ f : ℱ, ψ ((r : 𝕂) • f) = (r : 𝕂) • ψ f

theorem isPosHomogeneous_iff [RCLike 𝕂] [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (ψ : ℱ → 𝒢) :
    IsPosHomogeneous 𝕂 ψ ↔ ∀ (r : ℝ), 0 ≤ r → ∀ f : ℱ, ψ ((r : 𝕂) • f) = (r : 𝕂) • ψ f :=
  Iff.rfl

/-- Positive homogeneity of a map `ψ : ℱ → 𝒢` restricted to a subset `C ⊆ ℱ`. -/
@[expose]
def IsPosHomogeneousOn [RCLike 𝕂] [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (C : Set ℱ) (ψ : ℱ → 𝒢) : Prop :=
  ∀ (r : ℝ), 0 ≤ r → ∀ f ∈ C, (r : 𝕂) • f ∈ C → ψ ((r : 𝕂) • f) = (r : 𝕂) • ψ f

theorem isPosHomogeneousOn_iff [RCLike 𝕂] [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (C : Set ℱ) (ψ : ℱ → 𝒢) :
    IsPosHomogeneousOn 𝕂 C ψ ↔
      ∀ (r : ℝ), 0 ≤ r → ∀ f ∈ C, (r : 𝕂) • f ∈ C → ψ ((r : 𝕂) • f) = (r : 𝕂) • ψ f :=
  Iff.rfl

/-- Full `𝕂`-homogeneity of a map `ψ : ℱ → 𝒢`: `ψ (c • f) = c • ψ f` for all `c : 𝕂` and
`f : ℱ`. -/
@[expose]
def IsHomogeneous [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (ψ : ℱ → 𝒢) : Prop :=
  ∀ (c : 𝕂) (f : ℱ), ψ (c • f) = c • ψ f

theorem isHomogeneous_iff [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (ψ : ℱ → 𝒢) :
    IsHomogeneous 𝕂 ψ ↔ ∀ (c : 𝕂) (f : ℱ), ψ (c • f) = c • ψ f :=
  Iff.rfl

/-- Full `𝕂`-homogeneity of a map `ψ : ℱ → 𝒢` restricted to a subset `C ⊆ ℱ`. -/
@[expose]
def IsHomogeneousOn [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (C : Set ℱ) (ψ : ℱ → 𝒢) : Prop :=
  ∀ (c : 𝕂), ∀ f ∈ C, c • f ∈ C → ψ (c • f) = c • ψ f

theorem isHomogeneousOn_iff [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (C : Set ℱ) (ψ : ℱ → 𝒢) :
    IsHomogeneousOn 𝕂 C ψ ↔ ∀ (c : 𝕂), ∀ f ∈ C, c • f ∈ C → ψ (c • f) = c • ψ f :=
  Iff.rfl

variable {𝕂}

theorem IsHomogeneous.isPosHomogeneous [RCLike 𝕂] [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] {ψ : ℱ → 𝒢}
    (hψ : IsHomogeneous 𝕂 ψ) : IsPosHomogeneous 𝕂 ψ :=
  fun r _ f ↦ hψ (r : 𝕂) f

theorem IsPosHomogeneous.map_zero [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ] [AddCommGroup 𝒢]
    [Module 𝕂 𝒢] {ψ : ℱ → 𝒢} (hψ : IsPosHomogeneous 𝕂 ψ) : ψ 0 = 0 := by
  simpa using hψ 0 le_rfl 0

theorem IsHomogeneous.map_zero [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ] [AddCommGroup 𝒢]
    [Module 𝕂 𝒢] {ψ : ℱ → 𝒢} (hψ : IsHomogeneous 𝕂 ψ) : ψ 0 = 0 :=
  hψ.isPosHomogeneous.map_zero

theorem IsPosHomogeneous.comp [RCLike 𝕂] {ℋ : Type*} [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] [SMul 𝕂 ℋ]
    {ψ : 𝒢 → ℋ} {φ : ℱ → 𝒢} (hψ : IsPosHomogeneous 𝕂 ψ) (hφ : IsPosHomogeneous 𝕂 φ) :
    IsPosHomogeneous 𝕂 (ψ ∘ φ) :=
  fun r hr f ↦ by simp only [Function.comp_apply, hφ r hr f, hψ r hr]

theorem IsHomogeneous.comp {ℋ : Type*} [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] [SMul 𝕂 ℋ]
    {ψ : 𝒢 → ℋ} {φ : ℱ → 𝒢} (hψ : IsHomogeneous 𝕂 ψ) (hφ : IsHomogeneous 𝕂 φ) :
    IsHomogeneous 𝕂 (ψ ∘ φ) :=
  fun c f ↦ by simp only [Function.comp_apply, hφ c f, hψ c]

theorem isPosHomogeneous_of_linear [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ] [AddCommGroup 𝒢]
    [Module 𝕂 𝒢] (S : ℱ →ₗ[𝕂] 𝒢) : IsPosHomogeneous 𝕂 S :=
  fun r _ f ↦ S.map_smul (r : 𝕂) f

theorem isHomogeneous_of_linear [Semiring 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ] [AddCommGroup 𝒢]
    [Module 𝕂 𝒢] (S : ℱ →ₗ[𝕂] 𝒢) : IsHomogeneous 𝕂 S :=
  fun c f ↦ S.map_smul c f

/-- Real convexity of a subset `F` of a `𝕂`-vector space: `(a : 𝕂) • f + (b : 𝕂) • g ∈ F`
for all `f, g ∈ F` and nonnegative reals `a, b` with `a + b = 1`. -/
@[expose]
def IsRealConvex (𝕂 : Type*) [RCLike 𝕂] {ℱ : Type*} [AddCommGroup ℱ] [Module 𝕂 ℱ]
    (F : Set ℱ) : Prop :=
  ∀ ⦃f⦄, f ∈ F → ∀ ⦃g⦄, g ∈ F → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    (a : 𝕂) • f + (b : 𝕂) • g ∈ F

theorem isRealConvex_iff (𝕂 : Type*) [RCLike 𝕂] {ℱ : Type*} [AddCommGroup ℱ] [Module 𝕂 ℱ]
    (F : Set ℱ) :
    IsRealConvex 𝕂 F ↔
      ∀ ⦃f⦄, f ∈ F → ∀ ⦃g⦄, g ∈ F → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a : 𝕂) • f + (b : 𝕂) • g ∈ F :=
  Iff.rfl

theorem isRealConvex_iff_convex {𝕂 ℱ : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [Module ℝ ℱ] [IsScalarTower ℝ 𝕂 ℱ] (F : Set ℱ) :
    IsRealConvex 𝕂 F ↔ Convex ℝ F := by
  rw [isRealConvex_iff, convex_iff_forall_pos]
  have hsmul : ∀ (c : ℝ) (x : ℱ), (c : 𝕂) • x = c • x :=
    fun c x ↦ (RCLike.real_smul_eq_coe_smul c x).symm
  simp_rw [hsmul]
  constructor
  · intro h f hf g hg a b ha hb hab
    exact h hf hg a b ha.le hb.le hab
  · intro h f hf g hg a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab
      simpa using hg
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab; subst hab
      simpa using hf
    exact h hf hg ha' hb' hab

/-- A subset `C` of a `𝕂`-vector space is a cone if `((r : 𝕂) • f) ∈ C` for all `f ∈ C` and
`r : ℝ` with `0 < r`. -/
@[expose]
def IsCone (𝕂 : Type*) [RCLike 𝕂] {ℱ : Type*} [SMul 𝕂 ℱ] (C : Set ℱ) : Prop :=
  ∀ ⦃f⦄, f ∈ C → ∀ (r : ℝ), 0 < r → (r : 𝕂) • f ∈ C

theorem isCone_iff (𝕂 : Type*) [RCLike 𝕂] {ℱ : Type*} [SMul 𝕂 ℱ] (C : Set ℱ) :
    IsCone 𝕂 C ↔ ∀ ⦃f⦄, f ∈ C → ∀ (r : ℝ), 0 < r → (r : 𝕂) • f ∈ C :=
  Iff.rfl

/-- The cone `𝒞_t = { f ∈ ℱ | ‖f‖ ≤ t * ‖T f‖ }` determined by a linear map `T : ℱ → ℋ` and
inflation factor `t > 0`. -/
@[expose]
def inflationCone {ℱ ℋ : Type*} [NormedAddCommGroup ℱ] [NormedAddCommGroup ℋ]
    (T : ℱ → ℋ) (t : ℝ) : Set ℱ :=
  { f : ℱ | ‖f‖ ≤ t * ‖T f‖ }

theorem inflationCone_def {ℱ ℋ : Type*} [NormedAddCommGroup ℱ] [NormedAddCommGroup ℋ]
    (T : ℱ → ℋ) (t : ℝ) :
    inflationCone T t = { f : ℱ | ‖f‖ ≤ t * ‖T f‖ } := by
  rw [inflationCone]

@[simp]
theorem mem_inflationCone_iff {ℱ ℋ : Type*} [NormedAddCommGroup ℱ] [NormedAddCommGroup ℋ]
    {T : ℱ → ℋ} {t : ℝ} {f : ℱ} :
    f ∈ inflationCone T t ↔ ‖f‖ ≤ t * ‖T f‖ :=
  Iff.rfl

theorem isCone_inflationCone {𝕂 ℱ ℋ : Type*} [RCLike 𝕂] [NormedAddCommGroup ℱ]
    [NormedSpace 𝕂 ℱ] [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {T : ℱ → ℋ} (hT : IsPosHomogeneous 𝕂 T) (t : ℝ) :
    IsCone 𝕂 (inflationCone T t) := by
  intro f hf r hr
  rw [mem_inflationCone_iff, hT r hr.le f, norm_smul, norm_smul, RCLike.norm_ofReal,
    abs_of_pos hr]
  have hmul : r * ‖f‖ ≤ r * (t * ‖T f‖) := mul_le_mul_of_nonneg_left hf hr.le
  linarith

end Homogeneity

/-! ### 2. Fixed-Cardinality Information Mappings and Algorithms -/

section FixedAlgorithms

variable {𝕂 ℱ 𝒢 : Type*}

/-- Adaptive `n`-measurement information mapping on `ℱ` with functionals from `Λ : Set (ℱ → 𝕂)`.
At step `j : Fin n`, `selector j y` selects the next measurement functional in `Λ` as a function
of the previous measurement outcomes `y : Fin j → 𝕂`. -/
structure InfoMapping (n : ℕ) (𝕂 ℱ : Type*) (Λ : Set (ℱ → 𝕂)) where
  /-- Adaptive measurement selector at step `j`, given previous outcomes `y : Fin j → 𝕂`. -/
  selector : (j : Fin n) → (Fin j → 𝕂) → (ℱ → 𝕂)
  /-- Every chosen measurement lies in `Λ`. -/
  mem_pool : ∀ (j : Fin n) (y : Fin j → 𝕂), selector j y ∈ Λ

/-- Evaluate the first `k` adaptive measurements (`hk : k ≤ n`) of `N` on `f : ℱ`. -/
@[expose]
def InfoMapping.evalPrefix {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ) (f : ℱ) :
    (k : ℕ) → k ≤ n → (Fin k → 𝕂)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := N.evalPrefix f k (Nat.le_of_succ_le hk)
      fun i ↦ if hi : i.1 < k then prev ⟨i.1, hi⟩ else N.selector ⟨k, hk⟩ prev f

/-- Full adaptive information vector `N(f) : Fin n → 𝕂`. -/
@[expose]
def InfoMapping.eval {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ) (f : ℱ) :
    Fin n → 𝕂 :=
  N.evalPrefix f n le_rfl

theorem InfoMapping.eval_def {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ) (f : ℱ) :
    N.eval f = N.evalPrefix f n le_rfl :=
  rfl

@[simp]
theorem InfoMapping.evalPrefix_zero {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ)
    (f : ℱ) (h0 : 0 ≤ n) :
    N.evalPrefix f 0 h0 = Fin.elim0 :=
  rfl

theorem InfoMapping.evalPrefix_succ_lt {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ)
    (f : ℱ) {k : ℕ} (hk : k + 1 ≤ n) (i : Fin (k + 1)) (hi : i.1 < k) :
    N.evalPrefix f (k + 1) hk i = N.evalPrefix f k (Nat.le_of_succ_le hk) ⟨i.1, hi⟩ := by
  change (if h : i.1 < k then N.evalPrefix f k (Nat.le_of_succ_le hk) ⟨i.1, h⟩
    else N.selector ⟨k, hk⟩ (N.evalPrefix f k (Nat.le_of_succ_le hk)) f) = _
  simp [hi]

theorem InfoMapping.evalPrefix_succ_last {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ)
    (f : ℱ) {k : ℕ} (hk : k + 1 ≤ n) :
    N.evalPrefix f (k + 1) hk (Fin.last k) =
      N.selector ⟨k, hk⟩ (N.evalPrefix f k (Nat.le_of_succ_le hk)) f := by
  change (if h : k < k then N.evalPrefix f k (Nat.le_of_succ_le hk) ⟨k, h⟩
    else N.selector ⟨k, hk⟩ (N.evalPrefix f k (Nat.le_of_succ_le hk)) f) = _
  simp

theorem InfoMapping.evalPrefix_castLE {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ)
    (f : ℱ) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) (i : Fin k) :
    N.evalPrefix f m hm (Fin.castLE hkm i) = N.evalPrefix f k (hkm.trans hm) i := by
  induction m with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0
      exact Fin.elim0 i
  | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rfl
      · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
        have hi : (Fin.castLE hkm i).1 < m := Nat.lt_of_lt_of_le i.2 hkm'
        rw [N.evalPrefix_succ_lt f hm (Fin.castLE hkm i) hi]
        exact ih hkm' (Nat.le_of_succ_le hm)

theorem InfoMapping.eval_apply {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ) (f : ℱ)
    (j : Fin n) :
    N.eval f j =
      N.selector j (fun i : Fin j.1 ↦ N.eval f ⟨i.1, i.2.trans j.2⟩) f := by
  have h1 : N.evalPrefix f (j.1 + 1) j.2 (Fin.last j.1) =
      N.selector j (N.evalPrefix f j.1 (Nat.le_of_succ_le j.2)) f :=
    N.evalPrefix_succ_last f j.2
  have h2 : N.eval f j = N.evalPrefix f (j.1 + 1) j.2 (Fin.last j.1) := by
    rw [InfoMapping.eval_def]
    have hj : j = Fin.castLE j.2 (Fin.last j.1) := by ext; simp
    conv_lhs => rw [hj]
    exact N.evalPrefix_castLE f j.2 le_rfl (Fin.last j.1)
  rw [h2, h1]
  congr 1
  ext i
  rw [InfoMapping.eval_def]
  have hi : (⟨i.1, i.2.trans j.2⟩ : Fin n) = Fin.castLE (Nat.le_of_succ_le j.2) i := by
    ext; rfl
  conv_rhs => rw [hi, N.evalPrefix_castLE f (Nat.le_of_succ_le j.2) le_rfl i]

/-- A non-adaptive `n`-measurement information mapping built from a fixed tuple `L : Fin n → ℱ → 𝕂`
of functionals in `Λ`. -/
@[expose]
def InfoMapping.nonAdaptive {n : ℕ} {Λ : Set (ℱ → 𝕂)} (L : Fin n → (ℱ → 𝕂))
    (hL : ∀ j, L j ∈ Λ) : InfoMapping n 𝕂 ℱ Λ where
  selector j _ := L j
  mem_pool j _ := hL j

@[simp]
theorem InfoMapping.nonAdaptive_eval {n : ℕ} {Λ : Set (ℱ → 𝕂)} (L : Fin n → (ℱ → 𝕂))
    (hL : ∀ j, L j ∈ Λ) (f : ℱ) (j : Fin n) :
    (InfoMapping.nonAdaptive L hL).eval f j = L j f := by
  rw [InfoMapping.eval_apply]
  rfl

/-- Predicate expressing that `N : InfoMapping n 𝕂 ℱ Λ` is non-adaptive (its selector at step
`j` does not depend on prior measurement outcomes). -/
@[expose]
def InfoMapping.IsNonAdaptive {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ) : Prop :=
  ∀ (j : Fin n) (y₁ y₂ : Fin j → 𝕂), N.selector j y₁ = N.selector j y₂

theorem InfoMapping.isNonAdaptive_iff {n : ℕ} {Λ : Set (ℱ → 𝕂)} (N : InfoMapping n 𝕂 ℱ Λ) :
    N.IsNonAdaptive ↔ ∀ (j : Fin n) (y₁ y₂ : Fin j → 𝕂), N.selector j y₁ = N.selector j y₂ :=
  ⟨id, id⟩

theorem InfoMapping.isNonAdaptive_nonAdaptive {n : ℕ} {Λ : Set (ℱ → 𝕂)} (L : Fin n → (ℱ → 𝕂))
    (hL : ∀ j, L j ∈ Λ) :
    (InfoMapping.nonAdaptive L hL).IsNonAdaptive :=
  fun _ _ _ ↦ rfl

/-- When all functionals in `Λ` are positively homogeneous over `𝕂`, a non-adaptive information
mapping is positively homogeneous; when all are `𝕂`-homogeneous, it is `𝕂`-homogeneous. -/
theorem InfoMapping.isPosHomogeneous_of_nonAdaptive [RCLike 𝕂] [SMul 𝕂 ℱ]
    {n : ℕ} {Λ : Set (ℱ → 𝕂)} {N : InfoMapping n 𝕂 ℱ Λ} (hN : N.IsNonAdaptive)
    (hΛ : ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L) :
    IsPosHomogeneous 𝕂 N.eval := by
  intro r hr f
  ext j
  rw [N.eval_apply, Pi.smul_apply, N.eval_apply,
    hN j _ (fun i ↦ N.eval f ⟨i.1, i.2.trans j.2⟩)]
  exact hΛ _ (N.mem_pool j _) r hr f

theorem InfoMapping.isHomogeneous_of_nonAdaptive [SMul 𝕂 𝕂] [SMul 𝕂 ℱ]
    {n : ℕ} {Λ : Set (ℱ → 𝕂)} {N : InfoMapping n 𝕂 ℱ Λ} (hN : N.IsNonAdaptive)
    (hΛ : ∀ L ∈ Λ, IsHomogeneous 𝕂 L) :
    IsHomogeneous 𝕂 N.eval := by
  intro c f
  ext j
  rw [N.eval_apply, Pi.smul_apply, N.eval_apply,
    hN j _ (fun i ↦ N.eval f ⟨i.1, i.2.trans j.2⟩)]
  exact hΛ _ (N.mem_pool j _) c f

/-- An algorithm `A_n = φ ∘ N` of cardinality `n` using information mapping `N` from `Λ` and
recovery map `φ : (Fin n → 𝕂) → 𝒢`. -/
structure Alg (n : ℕ) (𝕂 ℱ 𝒢 : Type*) (Λ : Set (ℱ → 𝕂)) where
  /-- The underlying adaptive information mapping. -/
  info : InfoMapping n 𝕂 ℱ Λ
  /-- The recovery map `φ : 𝕂^n → 𝒢`. -/
  recovery : (Fin n → 𝕂) → 𝒢

/-- Evaluation of `A : Alg n 𝕂 ℱ 𝒢 Λ` on `f : ℱ`. -/
@[expose]
def Alg.eval {n : ℕ} {Λ : Set (ℱ → 𝕂)} (A : Alg n 𝕂 ℱ 𝒢 Λ) (f : ℱ) : 𝒢 :=
  A.recovery (A.info.eval f)

theorem Alg.eval_def {n : ℕ} {Λ : Set (ℱ → 𝕂)} (A : Alg n 𝕂 ℱ 𝒢 Λ) :
    A.eval = fun f ↦ A.recovery (A.info.eval f) :=
  rfl

@[simp]
theorem Alg.eval_apply {n : ℕ} {Λ : Set (ℱ → 𝕂)} (A : Alg n 𝕂 ℱ 𝒢 Λ) (f : ℱ) :
    A.eval f = A.recovery (A.info.eval f) :=
  rfl

/-- An algorithm is non-adaptive and homogeneous (`A ∈ 𝒜_n^*`) when its information mapping is
non-adaptive and `A.eval` is `𝕂`-homogeneous (matching `𝒜_n^*` in Theorem 1). -/
@[expose]
def Alg.IsNonAdaptiveHom [SMul 𝕂 ℱ] [SMul 𝕂 𝒢]
    {n : ℕ} {Λ : Set (ℱ → 𝕂)} (A : Alg n 𝕂 ℱ 𝒢 Λ) : Prop :=
  A.info.IsNonAdaptive ∧ IsHomogeneous 𝕂 A.eval

theorem Alg.isNonAdaptiveHom_iff [SMul 𝕂 ℱ] [SMul 𝕂 𝒢]
    {n : ℕ} {Λ : Set (ℱ → 𝕂)} (A : Alg n 𝕂 ℱ 𝒢 Λ) :
    A.IsNonAdaptiveHom ↔ A.info.IsNonAdaptive ∧ IsHomogeneous 𝕂 A.eval :=
  ⟨id, id⟩

/-- An algorithm is non-adaptive and positively homogeneous. -/
@[expose]
def Alg.IsNonAdaptivePosHom [RCLike 𝕂] [SMul 𝕂 ℱ] [SMul 𝕂 𝒢]
    {n : ℕ} {Λ : Set (ℱ → 𝕂)} (A : Alg n 𝕂 ℱ 𝒢 Λ) : Prop :=
  A.info.IsNonAdaptive ∧ IsPosHomogeneous 𝕂 A.eval

theorem Alg.isNonAdaptivePosHom_iff [RCLike 𝕂] [SMul 𝕂 ℱ] [SMul 𝕂 𝒢]
    {n : ℕ} {Λ : Set (ℱ → 𝕂)} (A : Alg n 𝕂 ℱ 𝒢 Λ) :
    A.IsNonAdaptivePosHom ↔ A.info.IsNonAdaptive ∧ IsPosHomogeneous 𝕂 A.eval :=
  ⟨id, id⟩

/-- Worst-case error `err(A, S, F) = sup_{f ∈ F} ‖S f - A f‖_𝒢` in `ℝ≥0∞`. -/
@[expose]
def worstCaseErr [NormedAddCommGroup 𝒢] (A : ℱ → 𝒢) (S : ℱ → 𝒢) (F : Set ℱ) : ℝ≥0∞ :=
  ⨆ f ∈ F, (‖S f - A f‖₊ : ℝ≥0∞)

theorem worstCaseErr_def [NormedAddCommGroup 𝒢] (A : ℱ → 𝒢) (S : ℱ → 𝒢) (F : Set ℱ) :
    worstCaseErr A S F = ⨆ f ∈ F, (‖S f - A f‖₊ : ℝ≥0∞) := by
  rw [worstCaseErr]

theorem worstCaseErr_eq_recoveryError [NormedAddCommGroup 𝒢]
    {Λ : Set (ℱ → 𝕂)} {n : ℕ} (N : InfoMapping n 𝕂 ℱ Λ) (φ : (Fin n → 𝕂) → 𝒢)
    (S : ℱ → 𝒢) (F : Set ℱ) :
    worstCaseErr (Alg.mk N φ).eval S F = recoveryError S N.eval F φ := by
  simp only [worstCaseErr_def, recoveryError_def, Alg.eval_apply, eDist_eq_eNorm_sub, N.eval_def]
  rfl

/-- Relative error `err̃(A, S) = sup_{f ≠ 0} ‖S f - A f‖_𝒢 / ‖f‖_ℱ` in `ℝ≥0∞`. -/
@[expose]
def relErr [NormedAddCommGroup ℱ] [NormedAddCommGroup 𝒢] (A : ℱ → 𝒢) (S : ℱ → 𝒢) : ℝ≥0∞ :=
  ⨆ (f : ℱ) (_ : f ≠ 0), (‖S f - A f‖₊ : ℝ≥0∞) / (‖f‖₊ : ℝ≥0∞)

theorem relErr_def [NormedAddCommGroup ℱ] [NormedAddCommGroup 𝒢] (A : ℱ → 𝒢) (S : ℱ → 𝒢) :
    relErr A S = ⨆ (f : ℱ) (_ : f ≠ 0), (‖S f - A f‖₊ : ℝ≥0∞) / (‖f‖₊ : ℝ≥0∞) := by
  rw [relErr]

/-- Diameter of information `diam(N, S, F) = sup { ‖S f - S g‖_𝒢 | f, g ∈ F, N f = N g }`
expressed via `NumericalAnalysis.OptimalRecovery.infoEDiam`. -/
@[expose]
def diamInfo [NormedAddCommGroup 𝒢] {n : ℕ} (N : ℱ → (Fin n → 𝕂)) (S : ℱ → 𝒢)
    (F : Set ℱ) : ℝ≥0∞ :=
  infoEDiam S N F

theorem diamInfo_def [NormedAddCommGroup 𝒢] {n : ℕ} (N : ℱ → (Fin n → 𝕂)) (S : ℱ → 𝒢)
    (F : Set ℱ) :
    diamInfo N S F = infoEDiam S N F := by
  rw [diamInfo]

/-- Radius of information `rad(N, S, F) = inf_{φ} err(φ ∘ N, S, F)` expressed via
`NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError`. -/
@[expose]
def radInfo [NormedAddCommGroup 𝒢] {n : ℕ} (N : ℱ → (Fin n → 𝕂)) (S : ℱ → 𝒢)
    (F : Set ℱ) : ℝ≥0∞ :=
  intrinsicRecoveryError S N F

theorem radInfo_def [NormedAddCommGroup 𝒢] {n : ℕ} (N : ℱ → (Fin n → 𝕂)) (S : ℱ → 𝒢)
    (F : Set ℱ) :
    radInfo N S F = intrinsicRecoveryError S N F := by
  rw [radInfo]

/-- Direct supremum-of-pairs characterization of `diamInfo N S F`. -/
theorem diamInfo_eq_iSup_pairs [NormedAddCommGroup 𝒢] {n : ℕ} (N : ℱ → (Fin n → 𝕂))
    (S : ℱ → 𝒢) (F : Set ℱ) :
    diamInfo N S F = ⨆ f ∈ F, ⨆ g ∈ F, ⨆ (_ : N f = N g), (‖S f - S g‖₊ : ℝ≥0∞) := by
  rw [diamInfo_def, infoEDiam_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z _ ↦ Metric.ediam_le_iff.mpr fun u hu v hv ↦ ?_
    obtain ⟨f, hf, hNf, rfl⟩ := (mem_targetValueSet_iff).mp hu
    obtain ⟨g, hg, hNg, rfl⟩ := (mem_targetValueSet_iff).mp hv
    rw [eDist_eq_eNorm_sub, eNorm_eq_nnNorm]
    refine le_iSup₂_of_le f hf (le_iSup₂_of_le g hg ?_)
    exact le_iSup_of_le (hNf.trans hNg.symm) le_rfl
  · refine iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup_le fun hNfg ↦ ?_
    refine le_iSup₂_of_le (N f) ⟨f, hf, rfl⟩ ?_
    rw [← eNorm_eq_nnNorm, ← eDist_eq_eNorm_sub]
    exact Metric.ediam_le_iff.mp le_rfl _ (mem_targetValueSet_iff.mpr ⟨f, hf, rfl, rfl⟩) _
      (mem_targetValueSet_iff.mpr ⟨g, hg, hNfg.symm, rfl⟩)

/-- The `n`-th minimal worst-case error `err(n, S, F, Λ)` over `𝒜_n`. -/
@[expose]
def minErr [NormedAddCommGroup 𝒢] (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ)
    (Λ : Set (ℱ → 𝕂)) : ℝ≥0∞ :=
  ⨅ A : Alg n 𝕂 ℱ 𝒢 Λ, worstCaseErr A.eval S F

theorem minErr_def [NormedAddCommGroup 𝒢] (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ)
    (Λ : Set (ℱ → 𝕂)) :
    minErr n S F Λ = ⨅ A : Alg n 𝕂 ℱ 𝒢 Λ, worstCaseErr A.eval S F := by
  rw [minErr]

/-- The `n`-th minimal worst-case error over homogeneous non-adaptive algorithms `𝒜_n^*`. -/
@[expose]
def minHomNonAdapErr [SMul 𝕂 ℱ] [NormedAddCommGroup 𝒢] [SMul 𝕂 𝒢]
    (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : ℝ≥0∞ :=
  ⨅ (A : Alg n 𝕂 ℱ 𝒢 Λ) (_ : A.IsNonAdaptiveHom), worstCaseErr A.eval S F

theorem minHomNonAdapErr_def [SMul 𝕂 ℱ] [NormedAddCommGroup 𝒢] [SMul 𝕂 𝒢]
    (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    minHomNonAdapErr n S F Λ =
      ⨅ (A : Alg n 𝕂 ℱ 𝒢 Λ) (_ : A.IsNonAdaptiveHom), worstCaseErr A.eval S F :=
  rfl

/-- The `n`-th minimal relative error `err̃(n, S, Λ)` on `ℱ`. -/
@[expose]
def minRelErr [NormedAddCommGroup ℱ] [NormedAddCommGroup 𝒢] (n : ℕ) (S : ℱ → 𝒢)
    (Λ : Set (ℱ → 𝕂)) : ℝ≥0∞ :=
  ⨅ A : Alg n 𝕂 ℱ 𝒢 Λ, relErr A.eval S

theorem minRelErr_def [NormedAddCommGroup ℱ] [NormedAddCommGroup 𝒢] (n : ℕ) (S : ℱ → 𝒢)
    (Λ : Set (ℱ → 𝕂)) :
    minRelErr n S Λ = ⨅ A : Alg n 𝕂 ℱ 𝒢 Λ, relErr A.eval S := by
  rw [minRelErr]

end FixedAlgorithms

/-! ### 3. Linear Problems, Uniform Solvability, and Complexity -/

section LinearProblemsAndComplexity

variable {𝕂 ℱ 𝒢 : Type*}

/-- Predicate characterizing a *linear problem* `(S : ℱ → 𝒢, F, Λ)` over `𝕂`:
1. `F` is nonempty, real-convex, and `𝕂`-balanced;
2. `S` is `𝕂`-linear;
3. every functional in `Λ` is `𝕂`-linear. -/
structure IsLinearProblem (𝕂 : Type*) [RCLike 𝕂] {ℱ 𝒢 : Type*}
    [AddCommGroup ℱ] [Module 𝕂 ℱ] [AddCommGroup 𝒢] [Module 𝕂 𝒢]
    (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : Prop where
  nonempty : F.Nonempty
  convex : IsRealConvex 𝕂 F
  balanced : Balanced 𝕂 F
  linear_sol : IsLinearMap 𝕂 S
  linear_meas : ∀ L ∈ Λ, IsLinearMap 𝕂 L

theorem IsLinearProblem.zero_mem [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsLinearProblem 𝕂 S F Λ) : (0 : ℱ) ∈ F :=
  hP.balanced.zero_mem hP.nonempty

theorem IsLinearProblem.neg_mem [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsLinearProblem 𝕂 S F Λ) {f : ℱ} (hf : f ∈ F) : -f ∈ F := by
  have h1 : ‖(-1 : 𝕂)‖ ≤ 1 := by simp
  simpa using hP.balanced (-1 : 𝕂) h1 ⟨f, hf, rfl⟩

theorem IsLinearProblem.midpoint_sub_mem [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsLinearProblem 𝕂 S F Λ) {f g : ℱ} (hf : f ∈ F) (hg : g ∈ F) :
    ((1 / 2 : ℝ) : 𝕂) • (f - g) ∈ F := by
  have hneg : -g ∈ F := hP.neg_mem hg
  have hconv := hP.convex hf hneg (1 / 2) (1 / 2) (by positivity) (by positivity) (by norm_num)
  simpa [sub_eq_add_neg, smul_add] using hconv

/-- A problem `(S : ℱ → 𝒢, F, Λ)` is *uniformly solvable* if for every `ε > 0` there exist
`n : ℕ` and an `n`-measurement algorithm `A : Alg n 𝕂 ℱ 𝒢 Λ` with `worstCaseErr A.eval S F ≤ ε`.
-/
@[expose]
def IsUniformlySolvable [NormedAddCommGroup 𝒢]
    (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (A : Alg n 𝕂 ℱ 𝒢 Λ),
    worstCaseErr A.eval S F ≤ ENNReal.ofReal ε

theorem isUniformlySolvable_iff [NormedAddCommGroup 𝒢]
    (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    IsUniformlySolvable S F Λ ↔
      ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (A : Alg n 𝕂 ℱ 𝒢 Λ),
        worstCaseErr A.eval S F ≤ ENNReal.ofReal ε :=
  ⟨id, id⟩

/-- The `ε`-complexity `comp(ε, S, F, Λ) = min { n ∈ ℕ | ∃ A ∈ 𝒜_n, err(A) ≤ ε }` in `ℕ∞`. -/
@[expose]
def infoComp [NormedAddCommGroup 𝒢]
    (ε : ℝ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ A : Alg n 𝕂 ℱ 𝒢 Λ, worstCaseErr A.eval S F ≤ ENNReal.ofReal ε), (n : ℕ∞)

theorem infoComp_def [NormedAddCommGroup 𝒢]
    (ε : ℝ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    infoComp ε S F Λ =
      ⨅ (n : ℕ) (_ : ∃ A : Alg n 𝕂 ℱ 𝒢 Λ, worstCaseErr A.eval S F ≤ ENNReal.ofReal ε),
        (n : ℕ∞) := by
  rw [infoComp]

theorem infoComp_anti [NormedAddCommGroup 𝒢]
    (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    infoComp ε₂ S F Λ ≤ infoComp ε₁ S F Λ := by
  rw [infoComp_def, infoComp_def]
  refine le_iInf₂ fun n ⟨A, hA⟩ ↦ ?_
  exact iInf₂_le n ⟨A, hA.trans (ENNReal.ofReal_le_ofReal hε)⟩

theorem infoComp_mono_set [NormedAddCommGroup 𝒢]
    (ε : ℝ) (S : ℱ → 𝒢) {F₁ F₂ : Set ℱ} (hF : F₁ ⊆ F₂) (Λ : Set (ℱ → 𝕂)) :
    infoComp ε S F₁ Λ ≤ infoComp ε S F₂ Λ := by
  rw [infoComp_def, infoComp_def]
  refine le_iInf₂ fun n ⟨A, hA⟩ ↦ ?_
  refine iInf₂_le n ⟨A, ?_⟩
  exact (iSup₂_le fun f hf ↦ le_iSup₂_of_le f (hF hf) le_rfl).trans hA

theorem infoComp_lt_top_of_uniformlySolvable [NormedAddCommGroup 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hS : IsUniformlySolvable S F Λ) {ε : ℝ} (hε : 0 < ε) :
    infoComp ε S F Λ < ⊤ := by
  obtain ⟨n, A, hA⟩ := hS ε hε
  rw [infoComp_def]
  exact lt_of_le_of_lt (iInf₂_le n ⟨A, hA⟩) (ENat.natCast_lt_top n)

theorem exists_alg_of_infoComp_eq_coe [NormedAddCommGroup 𝒢]
    {ε : ℝ} {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} {m : ℕ}
    (hm : infoComp ε S F Λ = (m : ℕ∞)) :
    ∃ A : Alg m 𝕂 ℱ 𝒢 Λ, worstCaseErr A.eval S F ≤ ENNReal.ofReal ε := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ A : Alg n 𝕂 ℱ 𝒢 Λ, worstCaseErr A.eval S F ≤ ENNReal.ofReal ε
  have hex : ∃ n, P n := by
    by_contra hne
    have htop : infoComp ε S F Λ = ⊤ := by
      rw [infoComp_def]
      exact iInf_eq_top.mpr fun n ↦ iInf_eq_top.mpr fun hn ↦ (hne ⟨n, hn⟩).elim
    rw [hm] at htop
    exact ENat.natCast_ne_top m htop
  let k := Nat.find hex
  have hkP : P k := Nat.find_spec hex
  have hle : (k : ℕ∞) ≤ infoComp ε S F Λ := by
    rw [infoComp_def]
    refine le_iInf₂ fun n hn ↦ ?_
    exact ENat.natCast_le_natCast.mpr (Nat.find_min' hex hn)
  have hge : infoComp ε S F Λ ≤ (k : ℕ∞) := by
    rw [infoComp_def]
    exact iInf₂_le k hkP
  have hkm : k = m := ENat.natCast_inj.mp (le_antisymm (hm ▸ hle) (hm ▸ hge))
  exact hkm ▸ hkP

theorem exists_alg_of_infoComp_lt_top [NormedAddCommGroup 𝒢]
    {ε : ℝ} {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hlt : infoComp ε S F Λ < ⊤) :
    ∃ (m : ℕ) (A : Alg m 𝕂 ℱ 𝒢 Λ),
      infoComp ε S F Λ = (m : ℕ∞) ∧ worstCaseErr A.eval S F ≤ ENNReal.ofReal ε := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  obtain ⟨A, hA⟩ := exists_alg_of_infoComp_eq_coe hm.symm
  exact ⟨m, A, hm.symm, hA⟩

theorem infoComp_le_coe_of_exists [NormedAddCommGroup 𝒢]
    {ε : ℝ} {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} {n : ℕ}
    (h : ∃ A : Alg n 𝕂 ℱ 𝒢 Λ, worstCaseErr A.eval S F ≤ ENNReal.ofReal ε) :
    infoComp ε S F Λ ≤ (n : ℕ∞) := by
  rw [infoComp_def]
  exact iInf₂_le n h

end LinearProblemsAndComplexity

/-! ### 4. Variable-Cardinality Adaptive Algorithms and Weak Solvability -/

section VariableCardinality

variable {𝕂 ℱ 𝒢 : Type*}

/-- Recursive measurement stream `evalStream nextMeas f n : List 𝕂` producing the first `n`
measurement outcomes on `f : ℱ`. -/
@[expose]
def evalStream (nextMeas : List 𝕂 → (ℱ → 𝕂)) (f : ℱ) : ℕ → List 𝕂
  | 0 => []
  | n + 1 =>
      let prev := evalStream nextMeas f n
      prev ++ [nextMeas prev f]

@[simp]
theorem evalStream_zero (nextMeas : List 𝕂 → (ℱ → 𝕂)) (f : ℱ) :
    evalStream nextMeas f 0 = [] := by
  rw [evalStream]

@[simp]
theorem evalStream_succ (nextMeas : List 𝕂 → (ℱ → 𝕂)) (f : ℱ) (n : ℕ) :
    evalStream nextMeas f (n + 1) =
      evalStream nextMeas f n ++ [nextMeas (evalStream nextMeas f n) f] := by
  rw [evalStream]

@[simp]
theorem length_evalStream (nextMeas : List 𝕂 → (ℱ → 𝕂)) (f : ℱ) (n : ℕ) :
    (evalStream nextMeas f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem evalStream_eq_of_forall_eq (nextMeas : List 𝕂 → (ℱ → 𝕂)) (f g : ℱ) {n : ℕ}
    (h : ∀ k < n, nextMeas (evalStream nextMeas g k) f = nextMeas (evalStream nextMeas g k) g) :
    evalStream nextMeas f n = evalStream nextMeas g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have hk : evalStream nextMeas f k = evalStream nextMeas g k :=
        ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      rw [evalStream_succ, evalStream_succ, hk, h k (Nat.lt_succ_self k)]

/-- Variable-cardinality adaptive information mapping `N : F → List 𝕂` (`N ∈ 𝕂^{<ω}`)
with adaptive measurement rule `nextMeas : List 𝕂 → Λ` and Boolean continuation rule
`stop : List 𝕂 → Bool` (terminating when `stop y = false`, i.e., `Δ(y) = 0`). -/
structure VarInfoMapping (𝕂 ℱ : Type*) (Λ : Set (ℱ → 𝕂)) (F : Set ℱ) where
  /-- Measurement functional chosen after observing `y : List 𝕂`. -/
  nextMeas : List 𝕂 → (ℱ → 𝕂)
  /-- Continuation rule (`true` = continue, `false` = stop). -/
  stop : List 𝕂 → Bool
  /-- Every chosen measurement functional performed when continuing (`stop y = true`) lies in
  `Λ`. -/
  mem_pool : ∀ y : List 𝕂, stop y = true → nextMeas y ∈ Λ
  /-- Termination on every input `f ∈ F`. -/
  terminates : ∀ f ∈ F, ∃ n : ℕ, stop (evalStream nextMeas f n) = false

/-- Number of measurements `cost(N, f)` performed by `N` on `f : ℱ` (well-defined on `F`,
defaulting to `0` if non-terminating outside `F`). -/
@[expose]
def VarInfoMapping.cost {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (N : VarInfoMapping 𝕂 ℱ Λ F) (f : ℱ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, N.stop (evalStream N.nextMeas f n) = false then Nat.find h else 0

theorem VarInfoMapping.cost_def {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (N : VarInfoMapping 𝕂 ℱ Λ F) (f : ℱ) :
    N.cost f = by
      classical
      exact if h : ∃ n : ℕ, N.stop (evalStream N.nextMeas f n) = false then Nat.find h else 0 :=
  rfl

theorem VarInfoMapping.stop_evalStream_cost {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (N : VarInfoMapping 𝕂 ℱ Λ F) {f : ℱ} (hf : f ∈ F) :
    N.stop (evalStream N.nextMeas f (N.cost f)) = false := by
  classical
  have hex := N.terminates f hf
  simpa [VarInfoMapping.cost_def, hex] using Nat.find_spec hex

theorem VarInfoMapping.stop_evalStream_lt_cost {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (N : VarInfoMapping 𝕂 ℱ Λ F) {f : ℱ} (hf : f ∈ F) {k : ℕ} (hk : k < N.cost f) :
    N.stop (evalStream N.nextMeas f k) = true := by
  classical
  have hex := N.terminates f hf
  have hk' : k < Nat.find hex := by simpa [VarInfoMapping.cost_def, hex] using hk
  by_contra hne
  have hfalse : N.stop (evalStream N.nextMeas f k) = false := Bool.eq_false_iff.mpr hne
  exact Nat.find_min hex hk' hfalse

theorem VarInfoMapping.cost_eq_iff {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (N : VarInfoMapping 𝕂 ℱ Λ F) {f : ℱ} (hf : f ∈ F) {m : ℕ} :
    N.cost f = m ↔
      N.stop (evalStream N.nextMeas f m) = false ∧
        ∀ k < m, N.stop (evalStream N.nextMeas f k) = true := by
  constructor
  · rintro rfl
    exact ⟨N.stop_evalStream_cost hf, fun k hk ↦ N.stop_evalStream_lt_cost hf hk⟩
  · rintro ⟨hm, hlt⟩
    rcases lt_trichotomy (N.cost f) m with h1 | rfl | h2
    · exact absurd (N.stop_evalStream_cost hf) (by rw [hlt _ h1]; decide)
    · rfl
    · exact absurd hm (by rw [N.stop_evalStream_lt_cost hf h2]; decide)

/-- Information vector `N(f) : List 𝕂` returned by `N` on `f : ℱ`. -/
@[expose]
def VarInfoMapping.eval {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (N : VarInfoMapping 𝕂 ℱ Λ F) (f : ℱ) : List 𝕂 :=
  evalStream N.nextMeas f (N.cost f)

theorem VarInfoMapping.eval_def {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (N : VarInfoMapping 𝕂 ℱ Λ F) (f : ℱ) :
    N.eval f = evalStream N.nextMeas f (N.cost f) :=
  rfl

theorem VarInfoMapping.eval_eq_of_forall_eq {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (N : VarInfoMapping 𝕂 ℱ Λ F) {f g : ℱ} (hf : f ∈ F) (hg : g ∈ F)
    (h : ∀ k < N.cost g,
      N.nextMeas (evalStream N.nextMeas g k) f = N.nextMeas (evalStream N.nextMeas g k) g) :
    N.cost f = N.cost g ∧ N.eval f = N.eval g := by
  have heq : evalStream N.nextMeas f (N.cost g) = evalStream N.nextMeas g (N.cost g) :=
    evalStream_eq_of_forall_eq N.nextMeas f g h
  have hcost : N.cost f = N.cost g := by
    refine (N.cost_eq_iff hf).mpr ⟨?_, fun k hk ↦ ?_⟩
    · rw [heq]; exact N.stop_evalStream_cost hg
    · have hk_stream : evalStream N.nextMeas f k = evalStream N.nextMeas g k :=
        evalStream_eq_of_forall_eq N.nextMeas f g fun j hj ↦ h j (hj.trans hk)
      rw [hk_stream]; exact N.stop_evalStream_lt_cost hg hk
  refine ⟨hcost, ?_⟩
  rw [VarInfoMapping.eval_def, VarInfoMapping.eval_def, hcost, heq]

/-- Adaptive-cardinality algorithm `A = (N, φ) ∈ 𝒜^+`. -/
structure VarAlg (𝕂 ℱ 𝒢 : Type*) (Λ : Set (ℱ → 𝕂)) (F : Set ℱ) where
  /-- Adaptive-cardinality information mapping. -/
  info : VarInfoMapping 𝕂 ℱ Λ F
  /-- Recovery mapping `φ : 𝕂^{<ω} → 𝒢`. -/
  recovery : List 𝕂 → 𝒢

/-- Cost `cost(A, f) = cost(A.info, f)` at input `f`. -/
@[expose]
def VarAlg.cost {Λ : Set (ℱ → 𝕂)} {F : Set ℱ} (A : VarAlg 𝕂 ℱ 𝒢 Λ F) (f : ℱ) : ℕ :=
  A.info.cost f

theorem VarAlg.cost_def {Λ : Set (ℱ → 𝕂)} {F : Set ℱ} (A : VarAlg 𝕂 ℱ 𝒢 Λ F) (f : ℱ) :
    A.cost f = A.info.cost f :=
  rfl

/-- Worst-case cost `cost(A, F₀) = sup_{f ∈ F₀} cost(A, f)` in `ℕ∞`. -/
def VarAlg.setCost {Λ : Set (ℱ → 𝕂)} {F : Set ℱ} (A : VarAlg 𝕂 ℱ 𝒢 Λ F) (F₀ : Set ℱ) : ℕ∞ :=
  ⨆ f ∈ F₀, (A.cost f : ℕ∞)

theorem VarAlg.setCost_def {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (A : VarAlg 𝕂 ℱ 𝒢 Λ F) (F₀ : Set ℱ) :
    A.setCost F₀ = ⨆ f ∈ F₀, (A.cost f : ℕ∞) := by
  simp only [VarAlg.setCost, A.cost_def]

/-- Output `A(f) = φ(N(f))` of a variable-cardinality algorithm. -/
@[expose]
def VarAlg.eval {Λ : Set (ℱ → 𝕂)} {F : Set ℱ} (A : VarAlg 𝕂 ℱ 𝒢 Λ F) (f : ℱ) : 𝒢 :=
  A.recovery (A.info.eval f)

theorem VarAlg.eval_def {Λ : Set (ℱ → 𝕂)} {F : Set ℱ} (A : VarAlg 𝕂 ℱ 𝒢 Λ F) (f : ℱ) :
    A.eval f = A.recovery (A.info.eval f) :=
  rfl

/-- `A ∈ 𝒜^+` is `ε`-approximating for `S` on `F` iff `‖S f - A f‖_𝒢 ≤ ε` for all `f ∈ F`. -/
@[expose]
def IsEpsApprox [NormedAddCommGroup 𝒢] {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (A : VarAlg 𝕂 ℱ 𝒢 Λ F) (S : ℱ → 𝒢) (ε : ℝ) : Prop :=
  ∀ f ∈ F, ‖S f - A.eval f‖ ≤ ε

theorem isEpsApprox_iff [NormedAddCommGroup 𝒢] {Λ : Set (ℱ → 𝕂)} {F : Set ℱ}
    (A : VarAlg 𝕂 ℱ 𝒢 Λ F) (S : ℱ → 𝒢) (ε : ℝ) :
    IsEpsApprox A S ε ↔ ∀ f ∈ F, ‖S f - A.eval f‖ ≤ ε :=
  ⟨id, id⟩

/-- `(S, F, Λ)` is *weakly solvable* if for every `ε > 0` there exists an `ε`-approximating
algorithm `A ∈ 𝒜^+`. -/
@[expose]
def IsWeaklySolvable [NormedAddCommGroup 𝒢]
    (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ F, IsEpsApprox A S ε

theorem isWeaklySolvable_iff [NormedAddCommGroup 𝒢]
    (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    IsWeaklySolvable S F Λ ↔
      ∀ ε : ℝ, 0 < ε → ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ F, IsEpsApprox A S ε :=
  Iff.rfl

end VariableCardinality

end Papers.arxiv_2311_15767
