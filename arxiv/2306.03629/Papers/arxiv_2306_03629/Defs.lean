module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Güven Aksoy, Daniel Akech Thiong,
   "Equality in Degrees of Compactness: Schauder's Theorem and s-numbers", arXiv:2306.03629,
   https://arxiv.org/abs/2306.03629. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.LiftingExtension
public import PaperLib.Analysis.OperatorIdeal.SymmApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Shared Definitions for arXiv:2306.03629

Canonical definitions for Sections 1--3 of Aksoy and Thiong, *Equality in Degrees of Compactness:
Schauder's Theorem and s-numbers* (`arXiv:2306.03629`), built on `Mathlib`, `TauCeti`, and
`PaperLib` (`LiftingExtension`, `SymmApproximation`).

## Main declarations

* `Papers.arxiv_2306_03629.IsOneIndexedSFunction`: $1$-indexed Pietsch $s$-function axioms.
* `Papers.arxiv_2306_03629.gelfandSeminormNumber`: seminorm formulation of Gelfand numbers.
* `Papers.arxiv_2306_03629.ballMeasureSet`, `Papers.arxiv_2306_03629.ballMeasureOp`,
  `Papers.arxiv_2306_03629.kuratowskiMeasureSet`,
  `Papers.arxiv_2306_03629.kuratowskiMeasureOp`: Hausdorff ball and Kuratowski measures of
  non-compactness.
* `Papers.arxiv_2306_03629.HasLocalReflexivity`: Principle of Local Reflexivity predicate.
* `Papers.arxiv_2306_03629.GeneralizedApproximationScheme`: generalized approximation scheme
  satisfying $(GA1)$--$(GA3)$, with builder `GeneralizedApproximationScheme.ofSubmoduleSeq`.
* `Papers.arxiv_2306_03629.genKolmogorovSet`, `Papers.arxiv_2306_03629.genKolmogorovOp`,
  `Papers.arxiv_2306_03629.IsQCompactSet`, `Papers.arxiv_2306_03629.IsQCompactOp`:
  generalized Kolmogorov numbers and $Q$-compact sets and operators.
* `Papers.arxiv_2306_03629.approxNumberScheme`, `Papers.arxiv_2306_03629.doubleDualScheme`,
  `Papers.arxiv_2306_03629.HasELRP`: scheme approximation numbers $a_n(T, Q)$, bidual scheme
  $Q^{**}$, and the Extended Local Reflexivity Property.

## Source correspondence

From `main.tex` (`arXiv:2306.03629`):
* Definition 1.1 (`main.tex:118-128`): `IsOneIndexedSFunction`.
* Definition 1.2 (`main.tex:142-162`): `gelfandSeminormNumber` alongside `singularValue`,
  `kolmogorovNumber`, `gelfandNumber`, `symmApproxNumber`.
* Equation at `main.tex:190` and Remark (`main.tex:295-297`): `kuratowskiMeasureSet`,
  `kuratowskiMeasureOp`, `ballMeasureSet`, `ballMeasureOp`.
* Definition 2.1 (`main.tex:193-200`): `HasLocalReflexivity`.
* Definitions (`main.tex:332-340`, `353-360`, `368-374`): `GeneralizedApproximationScheme`,
  `genKolmogorovSet`, `genKolmogorovOp`, `IsQCompactSet`, `IsQCompactOp`.
* Definitions (`main.tex:667-686`): `approxNumberScheme`, `doubleDualScheme`, `HasELRP`.

## Formalization Notes

* `main.tex:122` miswrites $s_m(S) + s_n(T)$ as $s_m(T) + s_n(T)$; `IsOneIndexedSFunction` records
  the standard repaired bound, and `Errata.lean` refutes the literal inequality.
* `main.tex:190,296` defines $\gamma(T)$ via diameters (`kuratowskiMeasureOp`) while citing
  $\lim_n \delta_n(T) = \gamma(T)$, which holds for `ballMeasureOp` (`Errata.lean`).
-/

public section

open scoped NNReal Pointwise

namespace Papers.arxiv_2306_03629

universe u v w

/-! ### Section 1: s-Functions and Gelfand Seminorm Characterization -/

/-- A `1`-indexed Pietsch $s$-function on bounded linear operators over `𝕜`, with the standard
repaired subadditivity axiom `s (S + T) (m + n - 1) ≤ s S m + s T n`. -/
structure IsOneIndexedSFunction (𝕜 : Type u) [RCLike 𝕜]
    (s : TauCeti.SNumbers.SNumberFamily 𝕜) : Prop where
  /-- Normalization `s₁(T) = ‖T‖₊`. -/
  norm_one : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y), s T 1 = ‖T‖₊
  /-- Antitonicity for indices `1 ≤ m ≤ n`. -/
  antitone_pos : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) {m n : ℕ},
    1 ≤ m → m ≤ n → s T n ≤ s T m
  /-- Subadditivity `s_{m+n-1}(S + T) ≤ s_m(S) + s_n(T)` for `1 ≤ m, n`. -/
  add_le : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) {m n : ℕ},
    1 ≤ m → 1 ≤ n → s (S + T) (m + n - 1) ≤ s S m + s T n
  /-- Ideal inequality `s_n(R ∘ T ∘ K) ≤ ‖R‖₊ * s_n(T) * ‖K‖₊` for `1 ≤ n`. -/
  comp_comp_le : ∀ {X₀ X Y Y₀ : Type u} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀]
    (R : Y →L[𝕜] Y₀) (T : X →L[𝕜] Y) (K : X₀ →L[𝕜] X) {n : ℕ},
    1 ≤ n → s (R ∘L T ∘L K) n ≤ ‖R‖₊ * s T n * ‖K‖₊
  /-- Rank bound: if `rank T < n` and `1 ≤ n`, then `s_n(T) = 0`. -/
  eq_zero_of_rank_lt : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {T : X →L[𝕜] Y} {n : ℕ},
    1 ≤ n → T.rank < n → s T n = 0
  /-- Normalization on Euclidean `ℓ₂^n`: `s_n(I_n) = 1` for `1 ≤ n`. -/
  id_euclidean : ∀ (n : ℕ), 1 ≤ n →
    s (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n))) n = 1

/-- Definitional unfolding of `IsOneIndexedSFunction`. -/
theorem isOneIndexedSFunction_def (𝕜 : Type u) [RCLike 𝕜]
    (s : TauCeti.SNumbers.SNumberFamily 𝕜) :
    IsOneIndexedSFunction 𝕜 s =
      ((∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y), s T 1 = ‖T‖₊) ∧
      (∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) {m n : ℕ},
        1 ≤ m → m ≤ n → s T n ≤ s T m) ∧
      (∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) {m n : ℕ},
        1 ≤ m → 1 ≤ n → s (S + T) (m + n - 1) ≤ s S m + s T n) ∧
      (∀ {X₀ X Y Y₀ : Type u} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
        [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
        [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀]
        (R : Y →L[𝕜] Y₀) (T : X →L[𝕜] Y) (K : X₀ →L[𝕜] X) {n : ℕ},
        1 ≤ n → s (R ∘L T ∘L K) n ≤ ‖R‖₊ * s T n * ‖K‖₊) ∧
      (∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {T : X →L[𝕜] Y} {n : ℕ},
        1 ≤ n → T.rank < n → s T n = 0) ∧
      (∀ (n : ℕ), 1 ≤ n →
        s (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n))) n = 1)) := by
  apply propext
  constructor
  · intro h
    exact ⟨h.norm_one, h.antitone_pos, h.add_le, h.comp_comp_le, h.eq_zero_of_rank_lt,
      h.id_euclidean⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Seminorm characterization of the `n`-th (`1`-indexed) Gelfand number of `T : E →L[𝕜] F`:
`inf { ε > 0 | ∃ k < n, ∃ a₁,...,aₖ ∈ E^*, ∀ x, ‖T x‖ ≤ max_i |aᵢ x| + ε ‖x‖ }`. -/
noncomputable def gelfandSeminormNumber {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) : ℝ≥0 :=
  sInf {ε : ℝ≥0 | 0 < ε ∧ ∃ (k : ℕ) (_ : k < n) (a : Fin k → StrongDual 𝕜 E),
    ∀ x : E, ‖T x‖₊ ≤ (⨆ i : Fin k, ‖a i x‖₊) + ε * ‖x‖₊}

/-- Definitional unfolding of `gelfandSeminormNumber`. -/
theorem gelfandSeminormNumber_def {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) :
    gelfandSeminormNumber T n =
      sInf {ε : ℝ≥0 | 0 < ε ∧ ∃ (k : ℕ) (_ : k < n) (a : Fin k → StrongDual 𝕜 E),
        ∀ x : E, ‖T x‖₊ ≤ (⨆ i : Fin k, ‖a i x‖₊) + ε * ‖x‖₊} :=
  (rfl)

/-! ### Section 2: Measures of Non-Compactness and Local Reflexivity -/

/-- The Hausdorff ball measure of non-compactness of a subset `D : Set E`, defined as the infimum
of radii `r > 0` for which `D` is covered by finitely many open balls of radius `r`. -/
noncomputable def ballMeasureSet {E : Type*} [SeminormedAddCommGroup E] (D : Set E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ (n : ℕ) (y : Fin n → E), D ⊆ ⋃ k, Metric.ball (y k) r}

/-- Definitional unfolding of `ballMeasureSet`. -/
theorem ballMeasureSet_def {E : Type*} [SeminormedAddCommGroup E] (D : Set E) :
    ballMeasureSet D =
      sInf {r : ℝ | 0 < r ∧ ∃ (n : ℕ) (y : Fin n → E), D ⊆ ⋃ k, Metric.ball (y k) r} :=
  (rfl)

/-- The Hausdorff ball measure of non-compactness of a bounded operator `T : E →L[𝕜] F`,
evaluated on `T '' closedBall 0 1`. -/
noncomputable def ballMeasureOp {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) : ℝ :=
  ballMeasureSet (T '' Metric.closedBall 0 1)

/-- Definitional unfolding of `ballMeasureOp`. -/
theorem ballMeasureOp_def {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    ballMeasureOp T = ballMeasureSet (T '' Metric.closedBall 0 1) :=
  (rfl)

/-- The Kuratowski (diameter) measure of non-compactness of `D : Set E`, guarding `Metric.diam`
with `Bornology.IsBounded`. -/
noncomputable def kuratowskiMeasureSet {E : Type*} [PseudoMetricSpace E] (D : Set E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ (n : ℕ) (A : Fin n → Set E),
    D ⊆ ⋃ k, A k ∧ ∀ k, Bornology.IsBounded (A k) ∧ Metric.diam (A k) < r}

/-- Definitional unfolding of `kuratowskiMeasureSet`. -/
theorem kuratowskiMeasureSet_def {E : Type*} [PseudoMetricSpace E] (D : Set E) :
    kuratowskiMeasureSet D =
      sInf {r : ℝ | 0 < r ∧ ∃ (n : ℕ) (A : Fin n → Set E),
        D ⊆ ⋃ k, A k ∧ ∀ k, Bornology.IsBounded (A k) ∧ Metric.diam (A k) < r} :=
  (rfl)

/-- The Kuratowski measure of non-compactness of `T : E →L[𝕜] F` on the closed unit ball. -/
noncomputable def kuratowskiMeasureOp {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) : ℝ :=
  kuratowskiMeasureSet (T '' Metric.closedBall 0 1)

/-- Definitional unfolding of `kuratowskiMeasureOp`. -/
theorem kuratowskiMeasureOp_def {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    kuratowskiMeasureOp T = kuratowskiMeasureSet (T '' Metric.closedBall 0 1) :=
  (rfl)

/-- Principle of Local Reflexivity (Johnson--Rosenthal--Zippin): for finite-dimensional
`E ≤ X**`, `F ≤ X*`, and `ε > 0`, there exists an injective linear map `T : E →L[𝕜] X` fixing
`X ∩ E`, preserving the pairing with `F`, and satisfying `‖T‖ * ‖T⁻¹‖ < 1 + ε` (via constants
`C₁, C₂ > 0` with `C₁ * C₂ < 1 + ε`). -/
def HasLocalReflexivity (𝕜 : Type*) [RCLike 𝕜] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (E : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) [FiniteDimensional 𝕜 E]
    (F : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 F] {ε : ℝ}, 0 < ε →
    ∃ (T : E →L[𝕜] X) (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ C₁ * C₂ < 1 + ε ∧
      Function.Injective T ∧
      (∀ x : X, ∀ hx : NormedSpace.inclusionInDoubleDual 𝕜 X x ∈ E, T ⟨_, hx⟩ = x) ∧
      (∀ (e : E) (f : StrongDual 𝕜 X), f ∈ F → f (T e) = e.1 f) ∧
      (∀ e : E, ‖T e‖ ≤ C₁ * ‖e‖ ∧ ‖e‖ ≤ C₂ * ‖T e‖)

/-- Definitional characterization of `HasLocalReflexivity`. -/
theorem hasLocalReflexivity_iff (𝕜 : Type*) [RCLike 𝕜] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasLocalReflexivity 𝕜 X ↔
      ∀ (E : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) [FiniteDimensional 𝕜 E]
        (F : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 F] {ε : ℝ}, 0 < ε →
        ∃ (T : E →L[𝕜] X) (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ C₁ * C₂ < 1 + ε ∧
          Function.Injective T ∧
          (∀ x : X, ∀ hx : NormedSpace.inclusionInDoubleDual 𝕜 X x ∈ E, T ⟨_, hx⟩ = x) ∧
          (∀ (e : E) (f : StrongDual 𝕜 X), f ∈ F → f (T e) = e.1 f) ∧
          (∀ e : E, ‖T e‖ ≤ C₁ * ‖e‖ ∧ ‖e‖ ≤ C₂ * ‖T e‖) :=
  Iff.rfl

/-! ### Section 3: Generalized Approximation Schemes and Q-Compactness -/

/-- A generalized approximation scheme `Q = (Qₙ)_{n ∈ ℕ}` on a normed `𝕜`-space `X`,
satisfying `(GA1)` `Q₀ = {{0}}` and monotonicity, `(GA2)` scalar stability `c • A ∈ Qₙ`,
and `(GA3)` additivity `A + B ∈ Q_{m+n}`. -/
@[ext]
structure GeneralizedApproximationScheme (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- The family of subsets `Qₙ` at level `n`. -/
  families : ℕ → Set (Set X)
  /-- `(GA1)` base: `Q₀ = {{0}}`. -/
  zero_eq : families 0 = {(0 : Set X)}
  /-- `(GA1)` monotonicity: `Qₘ ⊆ Qₙ` for `m ≤ n`. -/
  mono : ∀ {m n : ℕ}, m ≤ n → families m ⊆ families n
  /-- `(GA2)` scalar stability: `c • A ∈ Qₙ` whenever `A ∈ Qₙ`. -/
  smul_mem : ∀ (n : ℕ) (c : 𝕜) {A : Set X}, A ∈ families n → (c • A) ∈ families n
  /-- `(GA3)` additivity: `A + B ∈ Q_{m + n}` whenever `A ∈ Qₘ` and `B ∈ Qₙ`. -/
  add_mem : ∀ (m n : ℕ) {A B : Set X}, A ∈ families m → B ∈ families n →
    (A + B) ∈ families (m + n)

/-- Every generalized approximation scheme contains `{0}` at every level `n`. -/
@[simp]
theorem GeneralizedApproximationScheme.zero_set_mem {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) :
    (0 : Set X) ∈ Q.families n := by
  apply Q.mono (Nat.zero_le n)
  rw [Q.zero_eq]
  rfl

/-- Construct a `GeneralizedApproximationScheme` from a monotone sequence of submodules `S`
with `S 0 = ⊥`, setting `Qₙ = { (V : Set X) | V ≤ S n }`. -/
def GeneralizedApproximationScheme.ofSubmoduleSeq {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (S : ℕ → Submodule 𝕜 X)
    (h0 : S 0 = ⊥) (hmono : Monotone S) :
    GeneralizedApproximationScheme 𝕜 X where
  families n := {A : Set X | ∃ V : Submodule 𝕜 X, V ≤ S n ∧ A = (V : Set X)}
  zero_eq := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h0, le_bot_iff]
    constructor
    · rintro ⟨V, rfl, rfl⟩
      exact Submodule.bot_coe
    · rintro rfl
      exact ⟨⊥, rfl, Submodule.bot_coe.symm⟩
  mono {m n} hmn A := by
    rintro ⟨V, hV, rfl⟩
    exact ⟨V, hV.trans (hmono hmn), rfl⟩
  smul_mem n c A := by
    rintro ⟨V, hV, rfl⟩
    by_cases hc : c = 0
    · subst hc
      refine ⟨⊥, bot_le, ?_⟩
      ext x
      simp
    · refine ⟨V, hV, ?_⟩
      ext x
      simp only [Set.mem_smul_set, SetLike.mem_coe]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact V.smul_mem c hv
      · intro hx
        refine ⟨c⁻¹ • x, V.smul_mem c⁻¹ hx, ?_⟩
        simp [hc]
  add_mem m n A B := by
    rintro ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    refine ⟨V ⊔ W, sup_le (hV.trans (hmono (Nat.le_add_right m n)))
      (hW.trans (hmono (Nat.le_add_left n m))), ?_⟩
    ext x
    simp [Set.mem_add, Submodule.mem_sup]

/-- Membership characterization for `GeneralizedApproximationScheme.ofSubmoduleSeq`. -/
@[simp]
theorem GeneralizedApproximationScheme.mem_ofSubmoduleSeq_iff {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : ℕ → Submodule 𝕜 X) (h0 : S 0 = ⊥) (hmono : Monotone S) (n : ℕ) (A : Set X) :
    A ∈ (GeneralizedApproximationScheme.ofSubmoduleSeq S h0 hmono).families n ↔
      ∃ V : Submodule 𝕜 X, V ≤ S n ∧ A = (V : Set X) :=
  Iff.rfl

/-- The `n`-th generalized Kolmogorov number `δₙ(D; Q)` of a subset `D : Set X` with respect to a
generalized approximation scheme `Q`. -/
noncomputable def genKolmogorovSet {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (D : Set X) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ A ∈ Q.families n, D ⊆ Metric.closedBall (0 : X) r + A}

/-- Definitional unfolding of `genKolmogorovSet`. -/
theorem genKolmogorovSet_def {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (D : Set X) :
    genKolmogorovSet Q n D =
      sInf {r : ℝ | 0 < r ∧ ∃ A ∈ Q.families n, D ⊆ Metric.closedBall (0 : X) r + A} :=
  (rfl)

/-- Non-negativity of `genKolmogorovSet`. -/
theorem genKolmogorovSet_nonneg {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (D : Set X) :
    0 ≤ genKolmogorovSet Q n D :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Any `r > 0` witnessing `D ⊆ closedBall 0 r + A` for `A ∈ Qₙ` bounds `δₙ(D; Q)` above. -/
theorem genKolmogorovSet_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) {n : ℕ} {D : Set X} {r : ℝ} (hr : 0 < r)
    {A : Set X} (hA : A ∈ Q.families n) (hsub : D ⊆ Metric.closedBall (0 : X) r + A) :
    genKolmogorovSet Q n D ≤ r :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr, A, hA, hsub⟩

/-- Upper bound criterion for `genKolmogorovSet` on a bounded set `D`. -/
theorem le_genKolmogorovSet_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) {D : Set X} (hD : Bornology.IsBounded D)
    {c : ℝ} :
    c ≤ genKolmogorovSet Q n D ↔
      ∀ r > 0, ∀ A ∈ Q.families n, D ⊆ Metric.closedBall (0 : X) r + A → c ≤ r := by
  constructor
  · intro hc r hr A hA hsub
    exact hc.trans (genKolmogorovSet_le Q hr hA hsub)
  · intro h
    refine le_csInf ?_ ?_
    · obtain ⟨R, hR⟩ := hD.subset_closedBall 0
      refine ⟨max 1 R, lt_max_of_lt_left zero_lt_one, 0, Q.zero_set_mem n, fun x hx ↦ ?_⟩
      exact ⟨x, Metric.closedBall_subset_closedBall (le_max_right 1 R) (hR hx), 0, rfl, add_zero x⟩
    · rintro r ⟨hr, A, hA, hsub⟩
      exact h r hr A hA hsub

/-- `genKolmogorovSet Q n D` is antitone in `n`. -/
theorem genKolmogorovSet_antitone {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) {D : Set X} (hD : Bornology.IsBounded D) :
    Antitone (fun n ↦ genKolmogorovSet Q n D) := by
  intro m n hmn
  exact (le_genKolmogorovSet_iff Q m hD).mpr fun r hr A hA hsub ↦
    genKolmogorovSet_le Q hr (Q.mono hmn hA) hsub

/-- Characterization of `genKolmogorovSet` for `GeneralizedApproximationScheme.ofSubmoduleSeq`. -/
theorem genKolmogorovSet_ofSubmoduleSeq {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : ℕ → Submodule 𝕜 X) (h0 : S 0 = ⊥) (hmono : Monotone S) (n : ℕ) (D : Set X) :
    genKolmogorovSet (GeneralizedApproximationScheme.ofSubmoduleSeq S h0 hmono) n D =
      sInf {r : ℝ | 0 < r ∧ D ⊆ Metric.closedBall (0 : X) r + (S n : Set X)} := by
  rw [genKolmogorovSet_def]
  congr 1
  ext r
  constructor
  · rintro ⟨hr, A, ⟨V, hV, rfl⟩, hsub⟩
    refine ⟨hr, hsub.trans ?_⟩
    exact Set.add_subset_add_left fun x hx ↦ hV hx
  · rintro ⟨hr, hsub⟩
    exact ⟨hr, (S n : Set X), ⟨S n, le_rfl, rfl⟩, hsub⟩

/-- The `n`-th generalized Kolmogorov number `δₙ(T; Q)` of a bounded operator `T : Y →L[𝕜] X`. -/
noncomputable def genKolmogorovOp {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (T : Y →L[𝕜] X) : ℝ :=
  genKolmogorovSet Q n (T '' Metric.closedBall 0 1)

/-- Definitional unfolding of `genKolmogorovOp`. -/
theorem genKolmogorovOp_def {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (T : Y →L[𝕜] X) :
    genKolmogorovOp Q n T = genKolmogorovSet Q n (T '' Metric.closedBall 0 1) :=
  (rfl)

/-- Non-negativity of `genKolmogorovOp`. -/
theorem genKolmogorovOp_nonneg {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (T : Y →L[𝕜] X) :
    0 ≤ genKolmogorovOp Q n T :=
  genKolmogorovSet_nonneg Q n _

private lemma isBounded_image_closedBall {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : Y →L[𝕜] X) : Bornology.IsBounded (T '' Metric.closedBall 0 1) :=
  (Metric.isBounded_iff_subset_closedBall (0 : X)).mpr ⟨‖T‖, by
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    exact (T.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg T) hy)⟩

/-- Antitonicity of `genKolmogorovOp Q · T`. -/
theorem genKolmogorovOp_antitone {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (T : Y →L[𝕜] X) :
    Antitone (fun n ↦ genKolmogorovOp Q n T) :=
  genKolmogorovSet_antitone Q (isBounded_image_closedBall T)

/-- At `n = 0`, `δ₀(T; Q) = ‖T‖`. -/
@[simp]
theorem genKolmogorovOp_zero {𝕜 Y X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (T : Y →L[𝕜] X) :
    genKolmogorovOp Q 0 T = ‖T‖ := by
  have hbdd : Bornology.IsBounded (T '' Metric.closedBall (0 : Y) 1) :=
    isBounded_image_closedBall T
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hrpos : 0 < ‖T‖ + ε := lt_of_le_of_lt (norm_nonneg T) (lt_add_of_pos_right _ hε)
    refine genKolmogorovSet_le Q hrpos (Q.zero_set_mem 0) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨T y, ?_, 0, rfl, add_zero _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hyn : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact (T.le_opNorm y).trans ((mul_le_of_le_one_right (norm_nonneg T) hyn).trans
      (le_add_of_nonneg_right hε.le))
  · refine (le_genKolmogorovSet_iff Q 0 hbdd).mpr fun r hr A hA hsub ↦ ?_
    rw [Q.zero_eq, Set.mem_singleton_iff] at hA
    subst hA
    refine T.opNorm_le_bound hr.le fun y ↦ ?_
    by_cases hy : ‖y‖ = 0
    · calc ‖T y‖ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
        _ = r * ‖y‖ := by rw [hy, mul_zero, mul_zero]
    · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
      have hmem : T ((algebraMap ℝ 𝕜 ‖y‖⁻¹) • y) ∈
          Metric.closedBall (0 : X) r + (0 : Set X) :=
        hsub ⟨(algebraMap ℝ 𝕜 ‖y‖⁻¹) • y, by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_algebraMap',
            Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hypos.ne'], rfl⟩
      rcases hmem with ⟨u, hu, z, hz, heq⟩
      rw [Set.mem_zero] at hz
      subst hz
      change u + 0 = _ at heq
      rw [add_zero] at heq
      rw [heq, Metric.mem_closedBall, dist_zero_right] at hu
      rw [map_smul, norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_le_iff₀ hypos] at hu
      exact hu.trans_eq (mul_comm _ _)

/-- A bounded subset `D : Set X` is `Q`-compact if `δₙ(D; Q) → 0`. -/
def IsQCompactSet {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (D : Set X) : Prop :=
  Bornology.IsBounded D ∧
    Filter.Tendsto (fun n ↦ genKolmogorovSet Q n D) Filter.atTop (nhds 0)

/-- Simplification characterization of `IsQCompactSet`. -/
@[simp]
theorem isQCompactSet_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (D : Set X) :
    IsQCompactSet Q D ↔
      Bornology.IsBounded D ∧
        Filter.Tendsto (fun n ↦ genKolmogorovSet Q n D) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- A bounded operator `T : Y →L[𝕜] X` is `Q`-compact if `T(B_Y)` is `Q`-compact, i.e.,
`δₙ(T; Q) → 0`. -/
def IsQCompactOp {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (T : Y →L[𝕜] X) : Prop :=
  Filter.Tendsto (fun n ↦ genKolmogorovOp Q n T) Filter.atTop (nhds 0)

/-- Equivalence between `IsQCompactOp Q T` and `IsQCompactSet Q (T '' Metric.closedBall 0 1)`. -/
@[simp]
theorem isQCompactOp_iff_isQCompactSet {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (T : Y →L[𝕜] X) :
    IsQCompactOp Q T ↔ IsQCompactSet Q (T '' Metric.closedBall 0 1) := by
  have hbdd : Bornology.IsBounded (T '' Metric.closedBall (0 : Y) 1) :=
    isBounded_image_closedBall T
  simp [IsQCompactOp, IsQCompactSet, genKolmogorovOp_def, hbdd]

/-- The `n`-th approximation number `aₙ(T, Q)` of `T : X →L[𝕜] X` with respect to `Q`. -/
noncomputable def approxNumberScheme {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (T : X →L[𝕜] X) : ℝ :=
  sInf {r : ℝ | ∃ B : X →L[𝕜] X, (∃ A ∈ Q.families n, Set.range B ⊆ A) ∧ r = ‖T - B‖}

/-- Definitional unfolding of `approxNumberScheme`. -/
theorem approxNumberScheme_def {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (T : X →L[𝕜] X) :
    approxNumberScheme Q n T =
      sInf {r : ℝ | ∃ B : X →L[𝕜] X, (∃ A ∈ Q.families n, Set.range B ⊆ A) ∧ r = ‖T - B‖} :=
  (rfl)

/-- Non-negativity of `approxNumberScheme`. -/
theorem approxNumberScheme_nonneg {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (T : X →L[𝕜] X) :
    0 ≤ approxNumberScheme Q n T :=
  Real.sInf_nonneg fun _ ⟨_, _, hB⟩ ↦ hB ▸ norm_nonneg _

/-- Any `B : X →L[𝕜] X` with `range B ⊆ A` for `A ∈ Qₙ` bounds `aₙ(T, Q)` above by `‖T - B‖`. -/
theorem approxNumberScheme_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) {n : ℕ} {T B : X →L[𝕜] X}
    {A : Set X} (hA : A ∈ Q.families n) (hB : Set.range B ⊆ A) :
    approxNumberScheme Q n T ≤ ‖T - B‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨B, ⟨A, hA, hB⟩, rfl⟩

/-- Lower-bound characterization of `approxNumberScheme`. -/
theorem le_approxNumberScheme_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) (n : ℕ) (T : X →L[𝕜] X) {c : ℝ} :
    c ≤ approxNumberScheme Q n T ↔
      ∀ B : X →L[𝕜] X, (∃ A ∈ Q.families n, Set.range B ⊆ A) → c ≤ ‖T - B‖ := by
  constructor
  · intro hc B hB
    rcases hB with ⟨A, hA, hsub⟩
    exact hc.trans (approxNumberScheme_le Q hA hsub)
  · intro h
    refine le_csInf ⟨‖T‖, 0, ⟨0, Q.zero_set_mem n, ?_⟩, by simp⟩ ?_
    · rintro _ ⟨x, rfl⟩
      exact rfl
    · rintro r ⟨B, hB, rfl⟩
      exact h B hB

/-- Pushforward of a generalized approximation scheme `Q` on `X` to `Q** := J(Q)` on `X**`
via `NormedSpace.inclusionInDoubleDual 𝕜 X`. -/
noncomputable def doubleDualScheme {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Q : GeneralizedApproximationScheme 𝕜 X) :
    GeneralizedApproximationScheme 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) where
  families n := (fun A : Set X ↦ NormedSpace.inclusionInDoubleDual 𝕜 X '' A) '' Q.families n
  zero_eq := by
    rw [Q.zero_eq, Set.image_singleton]
    congr 1
    ext z
    simp
  mono {m n} hmn := Set.image_mono (Q.mono hmn)
  smul_mem n c := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨c • A, Q.smul_mem n c hA, ?_⟩
    ext z
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨NormedSpace.inclusionInDoubleDual 𝕜 X a, ⟨a, ha, rfl⟩, (map_smul _ c a).symm⟩
    · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨c • a, ⟨a, ha, rfl⟩, map_smul _ c a⟩
  add_mem m n := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    refine ⟨A + B, Q.add_mem m n hA hB, ?_⟩
    ext z
    simp only [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨x, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨NormedSpace.inclusionInDoubleDual 𝕜 X a, ⟨a, ha, rfl⟩,
        NormedSpace.inclusionInDoubleDual 𝕜 X b, ⟨b, hb, rfl⟩, (map_add _ a b).symm⟩
    · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add _ a b⟩

/-- Definitional characterization of `doubleDualScheme`. -/
@[simp]
theorem mem_doubleDualScheme_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Q : GeneralizedApproximationScheme 𝕜 X)
    (n : ℕ) (F : Set (StrongDual 𝕜 (StrongDual 𝕜 X))) :
    F ∈ (doubleDualScheme Q).families n ↔
      ∃ A ∈ Q.families n, NormedSpace.inclusionInDoubleDual 𝕜 X '' A = F :=
  Iff.rfl

/-- The Extended Local Reflexivity Property (ELRP) for `(X, Q)`: for every countable subset
`C ⊆ X**`, every `F ∈ Qₙ**`, and every `ε > 0`, there is `P : span(F ∪ C) →L[𝕜] X` with
`‖P‖ ≤ 1 + ε` acting as the identity on `C ∩ J(X)`. -/
def HasELRP (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Q : GeneralizedApproximationScheme 𝕜 X) : Prop :=
  ∀ (C : Set (StrongDual 𝕜 (StrongDual 𝕜 X))), C.Countable →
    ∀ (n : ℕ) (F : Set (StrongDual 𝕜 (StrongDual 𝕜 X))), F ∈ (doubleDualScheme Q).families n →
    ∀ {ε : ℝ}, 0 < ε →
      let K : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := Submodule.span 𝕜 (F ∪ C)
      ∃ P : K →L[𝕜] X, ‖P‖ ≤ 1 + ε ∧
        ∀ (x : X), NormedSpace.inclusionInDoubleDual 𝕜 X x ∈ C →
          ∀ hxK : NormedSpace.inclusionInDoubleDual 𝕜 X x ∈ K,
            P ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x, hxK⟩ = x

/-- Definitional unfolding of `HasELRP`. -/
theorem hasELRP_iff (𝕜 : Type*) [RCLike 𝕜] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Q : GeneralizedApproximationScheme 𝕜 X) :
    HasELRP 𝕜 X Q ↔
      ∀ (C : Set (StrongDual 𝕜 (StrongDual 𝕜 X))), C.Countable →
        ∀ (n : ℕ) (F : Set (StrongDual 𝕜 (StrongDual 𝕜 X))), F ∈ (doubleDualScheme Q).families n →
        ∀ {ε : ℝ}, 0 < ε →
          let K : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := Submodule.span 𝕜 (F ∪ C)
          ∃ P : K →L[𝕜] X, ‖P‖ ≤ 1 + ε ∧
            ∀ (x : X), NormedSpace.inclusionInDoubleDual 𝕜 X x ∈ C →
              ∀ hxK : NormedSpace.inclusionInDoubleDual 𝕜 X x ∈ K,
                P ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x, hxK⟩ = x :=
  Iff.rfl

end Papers.arxiv_2306_03629
