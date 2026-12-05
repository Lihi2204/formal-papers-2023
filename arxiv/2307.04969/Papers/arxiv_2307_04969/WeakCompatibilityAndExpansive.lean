module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 7", arXiv:2307.04969, https://arxiv.org/abs/2307.04969v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_04969.DigitalMetricSpaces

/-!
# Weak Compatibility, Implicit Contractions, and Expansive Mappings

This module formalizes Sections 8, 9, and 10 of Laurence Boxer, *Remarks on Fixed Point
Assertions in Digital Topology, 7* (`arXiv:2307.04969`), analyzing weakly compatible mappings
(`\cite{SalJha}`), implicit/occasionally weakly compatible assertions (`\cite{Sug}`), and
expansive self-mappings (`\cite{TiwariEtAl}`).

## Main declarations

- **Section 8 (`\cite{SalJha}`)**:
  - `Papers.arxiv_2307_04969.AreWeaklyCompatible`: weak compatibility (Definition 8.1).
  - `Papers.arxiv_2307_04969.SalJhaAssertion215`,
    `Papers.arxiv_2307_04969.SalJhaAssertion31`: Assertions 8.2 and 8.3.
  - `Papers.arxiv_2307_04969.salJha_example32_not_integer_valued`: Remark 8.4 showing
    $J(1) = 1 / (1 + 1) \notin \mathbb{Z}$.
- **Section 9 (`\cite{Sug}`)**:
  - `Papers.arxiv_2307_04969.SuganthiAssertion31`,
    `suganthi_example92_counterexample`: Assertion 9.1 and Example 9.2 counterexample ($X =
    \mathbb{N}$, $A(x) = x + 1$,
    $B(x) = 2$, $\gamma(x) = x / 2$).
  - `Papers.arxiv_2307_04969.AreOccasionallyWeaklyCompatible`,
    `Papers.arxiv_2307_04969.IsSuganthiPhi`,
    `Papers.arxiv_2307_04969.IsAlphaPsiPhiContractive`,
    `Papers.arxiv_2307_04969.IsAlphaAdmissible`, `Papers.arxiv_2307_04969.suganthiM`,
    `Papers.arxiv_2307_04969.SuganthiAssertion32`: Definitions 9.3–9.5
    and Assertion 9.6.
  - `Papers.arxiv_2307_04969.suganthi_example32_no_fixed_points`: Section 9.3 verification
    that $x \mapsto x + 1$ and $x \mapsto x - 1$ have no fixed points.
  - `Papers.arxiv_2307_04969.SuganthiM6`, `Papers.arxiv_2307_04969.continuous_mem_suganthiM6`:
    Section 9.4 verification that every continuous $\phi : [0, 1]^6 \to \mathbb{R}$ belongs to
    $M_6$ when $\varphi = \phi$.
- **Section 10 (`\cite{TiwariEtAl}`)**:
  - `Papers.arxiv_2307_04969.SatisfiesTiwariIneq1`..`SatisfiesTiwariIneq5`: expansive
    inequalities (10.1)–(10.5).
  - `tiwari_eq_id_of_surjective`: Proposition 10.6, proving $T_1 = T_2 = \mathrm{id}_X$ when
    $T_2$ is onto and
    $\alpha, \beta, \gamma, \eta > 0$, plus $|X| \le 1$ when $\alpha > 1$.
  - `Papers.arxiv_2307_04969.tiwari_thm31_commonFixedPt`,
    `Papers.arxiv_2307_04969.tiwari_thm32_commonFixedPt`: Theorems 10.1 and 10.2.
  - `Papers.arxiv_2307_04969.TiwariAssertion33`..`TiwariAssertion35`,
    `Papers.arxiv_2307_04969.tiwari_assertion33_nonpositive_denom_example`,
    `Papers.arxiv_2307_04969.tiwari_assertion34_negative_denom`: Assertions 10.3–10.5
    (`\label{Tiwari3.3}`..`\label{Tiwari3.5}`) and denominator-sign observations.

## Source correspondence

- `main.tex` (`arXiv:2307.04969`, Sections 8–10):
  - Section 8 (lines 1239–1340): Definition 8.1, Assertion 8.2, Assertion 8.3, Remark 8.4.
  - Section 9 (lines 1342–1542): Assertion 9.1, Example 9.2, Definitions
    9.3–9.5, Assertion 9.6, Section 9.3, Section 9.4.
  - Section 10 (lines 1543–1866): Theorems 10.1–10.2,
    Assertions 10.3–10.5 (`\label{Tiwari3.3}`..`\label{Tiwari3.5}`), Proposition 10.6.

## Formalization Notes

None in Sections 8–10.
-/

@[expose] public section

namespace Papers.arxiv_2307_04969

section WeaklyCompatibleSalujaJhade

/-- Self-maps $f, g : X \to X$ are *weakly compatible* (Definition 8.1) if they commute at
coincidence points: $f(x) = g(x) \implies f(g(x)) = g(f(x))$. -/
def AreWeaklyCompatible {X : Type*} (f g : X → X) : Prop :=
  ∀ x : X, f x = g x → f (g x) = g (f x)

/-- Definitional unfolding of `AreWeaklyCompatible`. -/
lemma areWeaklyCompatible_def {X : Type*} (f g : X → X) :
    AreWeaklyCompatible f g = (∀ x : X, f x = g x → f (g x) = g (f x)) := rfl

/-- Statement of Assertion 8.2 (`\label{SJ2.15}`, Proposition 2.15 of `\cite{SalJha}`). -/
def SalJhaAssertion215 {F : Type*} (J K : F → F) : Prop :=
  AreWeaklyCompatible J K →
  ∀ η : F, (∃ σ : F, J σ = η ∧ K σ = η) →
    (∀ σ' : F, J σ' = K σ' → J σ' = η) →
    (J η = η ∧ K η = η) ∧ ∀ ζ : F, J ζ = ζ ∧ K ζ = ζ → ζ = η

/-- Statement of Assertion 8.3 (`\label{SJ3.1}`, Theorem 3.1 of `\cite{SalJha}`). -/
def SalJhaAssertion31 {F : Type*} [MetricSpace F] (J K : F → F) : Prop :=
  Set.range J ⊆ Set.range K →
  (∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 / 4 ∧
    ∀ u q : F, dist (J u) (J q) ≤
      ξ * (dist (J u) (K q) + dist (J q) (K u) + dist (J u) (K u) + dist (J q) (K q))) →
  IsComplete (Set.range K) →
  AreWeaklyCompatible J K →
  ∃! z : F, J z = z ∧ K z = z

/-- Remark 8.4 (lines 1330–1340): For $J(u) = \frac{1}{1 + u}$ on $[0, 1]$, the value
$J(1) = \frac{1}{2}$ lies strictly between $0$ and $1$ and is not an integer. -/
theorem salJha_example32_not_integer_valued :
    let J : ℝ → ℝ := fun u ↦ 1 / (1 + u)
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (0 : ℝ) < J 1 ∧ J 1 < 1 ∧
    ¬ ∃ m : ℤ, (m : ℝ) = J 1 := by
  intro J
  refine ⟨⟨zero_le_one, le_rfl⟩, by norm_num [J], by norm_num [J], ?_⟩
  rintro ⟨m, hm⟩
  have h1 : ((0 : ℤ) : ℝ) < (m : ℝ) := by rw [hm]; norm_num [J]
  have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by rw [hm]; norm_num [J]
  have hm0 : (0 : ℤ) < m := Int.cast_lt.mp h1
  have hm1 : m < 1 := Int.cast_lt.mp h2
  omega

end WeaklyCompatibleSalujaJhade

section SuganthiAssertions

/-- Statement of Assertion 9.1 (`\label{Sug3.1}`, Theorem 3.1 of `\cite{Sug}`). -/
def SuganthiAssertion31 {X : Type*} [MetricSpace X] (A B : X → X) : Prop :=
  Set.range B ⊆ Set.range A →
  (∃ γ : ℝ → ℝ, (∀ a : ℝ, ContinuousWithinAt γ (Set.Ici a) a) ∧
    (∀ a : ℝ, 0 < a → γ a < a) ∧
    ∀ x y : X, dist (B x) (B y) ≤ γ (dist (A x) (A y))) →
  ∃! z : X, A z = z ∧ B z = z

/-- Example 9.2 (lines 1370–1379): On $X = \mathbb{N}$, the maps $A(x) = x + 1$, $B(x) = 2$,
and $\gamma(t) = t / 2$ satisfy all hypotheses of Assertion 9.1, yet $A$ has no
fixed point, refuting `SuganthiAssertion31`. -/
theorem suganthi_example92_counterexample :
    let A : ℕ → ℕ := fun x ↦ x + 1
    let B : ℕ → ℕ := fun _ ↦ 2
    let γ : ℝ → ℝ := fun t ↦ t / 2
    Set.range B ⊆ Set.range A ∧
    (∀ a : ℝ, ContinuousWithinAt γ (Set.Ici a) a) ∧
    (∀ a : ℝ, 0 < a → γ a < a) ∧
    (∀ x y : ℕ, dist (B x) (B y) ≤ γ (dist (A x) (A y))) ∧
    (∀ x : ℕ, A x ≠ x) ∧
    ¬ SuganthiAssertion31 A B := by
  intro A B γ
  have hrange : Set.range B ⊆ Set.range A := by
    rintro _ ⟨x, rfl⟩
    exact ⟨1, rfl⟩
  have hcont : ∀ a : ℝ, ContinuousWithinAt γ (Set.Ici a) a :=
    fun a ↦ (continuous_id.div_const 2).continuousWithinAt
  have hlt : ∀ a : ℝ, 0 < a → γ a < a := fun a ha ↦ by dsimp [γ]; linarith
  have hineq : ∀ x y : ℕ, dist (B x) (B y) ≤ γ (dist (A x) (A y)) := by
    intro x y
    dsimp [A, B, γ]
    rw [dist_self]
    exact div_nonneg dist_nonneg (by norm_num)
  have hnofix : ∀ x : ℕ, A x ≠ x := fun x ↦ by dsimp [A]; omega
  refine ⟨hrange, hcont, hlt, hineq, hnofix, ?_⟩
  intro hassert
  obtain ⟨z, ⟨hzA, _⟩, _⟩ := hassert hrange ⟨γ, hcont, hlt, hineq⟩
  exact hnofix z hzA

/-- Self-maps $f, g : X \to X$ are *occasionally weakly compatible* (Definition 9.3,
`\cite{Al-ThagEtAl}`) if there exists a coincidence point $x_0 \in X$ at which $f$ and $g$
commute: $f(x_0) = g(x_0)$ and $f(g(x_0)) = g(f(x_0))$. -/
def AreOccasionallyWeaklyCompatible {X : Type*} (f g : X → X) : Prop :=
  ∃ x₀ : X, f x₀ = g x₀ ∧ f (g x₀) = g (f x₀)

/-- Comparison function class $\Phi$ in Section 9.2 (lines 1397–1400): increasing functions
$\phi : [0, \infty) \to [0, \infty)$ with $\phi(t) < t$ for $t > 0$ and $\phi(0) = 0$. -/
def IsSuganthiPhi (φ : ℝ → ℝ) : Prop :=
  Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
  MonotoneOn φ (Set.Ici 0) ∧
  (∀ t : ℝ, 0 < t → φ t < t) ∧
  φ 0 = 0

/-- A self-map $T : X \to X$ is an *$\alpha$-$\psi$-$\phi$ contractive mapping*
(Definition 9.4, `\cite{SrideviEtAl}`) if $\phi, \psi \in \Phi$ and
$\alpha(x, y) \psi(d(Tx, Ty)) \le \psi(d(Tx, Ty)) - \phi(d(Tx, Ty))$ for all $x, y \in X$. -/
def IsAlphaPsiPhiContractive {X : Type*} [MetricSpace X]
    (α : X → X → ℝ) (ψ φ : ℝ → ℝ) (T : X → X) : Prop :=
  (∀ x y : X, 0 ≤ α x y) ∧
  IsSuganthiPhi φ ∧
  IsSuganthiPhi ψ ∧
  ∀ x y : X, α x y * ψ (dist (T x) (T y)) ≤ ψ (dist (T x) (T y)) - φ (dist (T x) (T y))

/-- A self-map $T : X \to X$ is *$\alpha$-admissible* (Definition 9.5,
`\cite{SametEtAl}`) if $\alpha(x, y) \ge 1 \implies \alpha(Tx, Ty) \ge 1$. -/
def IsAlphaAdmissible {X : Type*} (α : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y)

/-- Auxiliary quantity $M(x, y)$ in Assertion 9.6 (`\label{Sug3.2}`, lines 1443–1448). -/
noncomputable def suganthiM {X : Type*} [MetricSpace X] (S T A B : X → X) (x y : X) : ℝ :=
  max (dist (S x) (T y))
    (max (dist (B y) (S x))
      (max (dist (S x) (A x))
        (max (dist (B y) (T y))
          (max (dist (A x) (T y))
            ((2 * dist (S x) (A x)) / (1 + dist (B y) (T y)))))))

/-- Statement of Assertion 9.6 (`\label{Sug3.2}`, Theorem 3.2 of `\cite{Sug}`). -/
def SuganthiAssertion32 {X : Type*} [MetricSpace X]
    (α : X → X → ℝ) (ψ φ γ : ℝ → ℝ) (S T A B : X → X) : Prop :=
  IsAlphaPsiPhiContractive α ψ φ S →
  IsAlphaPsiPhiContractive α ψ φ T →
  IsAlphaPsiPhiContractive α ψ φ A →
  IsAlphaPsiPhiContractive α ψ φ B →
  AreOccasionallyWeaklyCompatible A S →
  AreOccasionallyWeaklyCompatible B T →
  (∀ x y : X, α x y * ψ (dist (A x) (B y)) ≤
    ψ (suganthiM S T A B x y) - γ (suganthiM S T A B x y)) →
  ∃! z : X, S z = z ∧ T z = z ∧ A z = z ∧ B z = z

/-- Section 9.3 (lines 1495–1501): None of the maps $x \mapsto x + 1$ or $x \mapsto x - 1$ on
$\mathbb{Z}$ has a fixed point. -/
theorem suganthi_example32_no_fixed_points :
    (∀ x : ℤ, x + 1 ≠ x) ∧ (∀ x : ℤ, x - 1 ≠ x) :=
  ⟨fun x ↦ by omega, fun x ↦ by omega⟩

/-- Implicit relation class $M_6$ from Section 9.4 (lines 1509–1520) for continuous functions
$\phi : [0, 1]^6 \to \mathbb{R}$ and an integrand $\varphi : \mathbb{R} \to \mathbb{R}$. -/
def SuganthiM6 (φ : (Fin 6 → Set.Icc (0 : ℝ) 1) → ℝ) (integrand : ℝ → ℝ) : Prop :=
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  Continuous φ ∧
  (∀ u : Set.Icc (0 : ℝ) 1,
    (∫ t in (0 : ℝ)..φ ![u, u, z, z, u, u], integrand t) ≤ 0 → 0 ≤ (u : ℝ)) ∧
  (∀ u : Set.Icc (0 : ℝ) 1,
    (∫ t in (0 : ℝ)..φ ![u, u, z, z, u, z], integrand t) ≤ 0 → 0 ≤ (u : ℝ)) ∧
  (∀ u : Set.Icc (0 : ℝ) 1,
    (∫ t in (0 : ℝ)..φ ![z, u, u, z, z, u], integrand t) ≤ 0 → 0 ≤ (u : ℝ))

/-- Section 9.4 (lines 1527–1534): Because the domain $[0, 1]^6$ already requires $u \in [0, 1]$,
every continuous function $\phi : [0, 1]^6 \to \mathbb{R}$ satisfies conditions (A), (B), and (C)
of $M_6$ (in particular when $\varphi = \phi$). -/
theorem continuous_mem_suganthiM6 {φ : (Fin 6 → Set.Icc (0 : ℝ) 1) → ℝ} (hφ : Continuous φ)
    (integrand : ℝ → ℝ) : SuganthiM6 φ integrand :=
  ⟨hφ, fun u _ ↦ u.2.1, fun u _ ↦ u.2.1, fun u _ ↦ u.2.1⟩

end SuganthiAssertions

section TiwariExpansiveAssertions

/-- Expansive inequality (10.1) of `\cite{TiwariEtAl}`. -/
def SatisfiesTiwariIneq1 {X : Type*} [MetricSpace X] (T₁ T₂ : X → X) (α β : ℝ) : Prop :=
  ∀ x y : X, dist (T₁ x) (T₂ y) ≥ α * dist x y + β * (dist x (T₁ x) + dist y (T₂ y))

/-- Expansive inequality (10.2) of `\cite{TiwariEtAl}`. -/
def SatisfiesTiwariIneq2 {X : Type*} [MetricSpace X] (T₁ T₂ : X → X) (α β : ℝ) : Prop :=
  ∀ x y : X, dist (T₁ x) (T₂ y) ≥ α * dist x y + β * (dist x (T₂ y) + dist y (T₁ x))

/-- Expansive inequality (10.3) of `\cite{TiwariEtAl}`. -/
def SatisfiesTiwariIneq3 {X : Type*} [MetricSpace X] (T₁ T₂ : X → X) (α β γ η : ℝ) : Prop :=
  ∀ x y : X, dist (T₁ x) (T₂ y) ≥
    α * dist x y + β * dist x (T₁ x) + γ * dist y (T₂ y) + η * (dist x (T₁ x) + dist y (T₂ y))

/-- Expansive inequality (10.4) of `\cite{TiwariEtAl}`. -/
def SatisfiesTiwariIneq4 {X : Type*} [MetricSpace X] (T₁ T₂ : X → X) (α β : ℝ) : Prop :=
  ∀ x y : X, dist (T₁ x) (T₂ y) ≥
    α * (dist x y + dist x (T₁ x) + dist y (T₂ y)) + (β * dist x (T₂ y) + dist y (T₁ x))

/-- Expansive inequality (10.5) of `\cite{TiwariEtAl}`. -/
def SatisfiesTiwariIneq5 {X : Type*} [MetricSpace X] (T₁ T₂ : X → X) (α β γ : ℝ) : Prop :=
  ∀ x y : X, dist (T₁ x) (T₂ y) ≥
    α * max (dist x y) (max (dist x (T₁ x)) (dist y (T₂ y))) +
      β * max (dist x (T₂ y)) (dist x y) + γ * dist x y

/-- Proposition 10.6: Let $(X, d)$ be a metric space and suppose
$T_1, T_2 : X \to X$ are mappings such that $T_2$ is onto and for all $x, y \in X$, $T_1$ and
$T_2$ satisfy any of (10.1), (10.2), (10.3), (10.4), or (10.5) where all of $\alpha, \beta, \gamma$,
and $\eta$ are positive. Then $T_1 = T_2 = \mathrm{id}_X$. Further, if $\alpha > 1$ then $X$ has
at most one point. -/
theorem tiwari_eq_id_of_surjective {X : Type*} [MetricSpace X] {T₁ T₂ : X → X}
    (hT₂ : Function.Surjective T₂) {α β γ η : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hη : 0 < η)
    (hineq : SatisfiesTiwariIneq1 T₁ T₂ α β ∨
      SatisfiesTiwariIneq2 T₁ T₂ α β ∨
      SatisfiesTiwariIneq3 T₁ T₂ α β γ η ∨
      SatisfiesTiwariIneq4 T₁ T₂ α β ∨
      SatisfiesTiwariIneq5 T₁ T₂ α β γ) :
    T₁ = id ∧ T₂ = id ∧ (1 < α → Subsingleton X) := by
  have heq_of_eq : ∀ x₀ y₀ : X, T₁ x₀ = T₂ y₀ → x₀ = y₀ ∧ T₁ x₀ = x₀ := by
    intro x₀ y₀ hxy
    have h0 : dist (T₁ x₀) (T₂ y₀) = 0 := by rw [hxy, dist_self]
    have hd : dist x₀ y₀ = 0 ∧ dist x₀ (T₁ x₀) = 0 := by
      rcases hineq with h1 | h2 | h3 | h4 | h5
      · have hle := h1 x₀ y₀; rw [h0] at hle
        exact ⟨by nlinarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := T₁ x₀),
            dist_nonneg (x := y₀) (y := T₂ y₀)],
          by nlinarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := T₁ x₀),
            dist_nonneg (x := y₀) (y := T₂ y₀)]⟩
      · have hle := h2 x₀ y₀; rw [h0] at hle
        have hdxy : dist x₀ y₀ = 0 := by
          nlinarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := T₂ y₀),
            dist_nonneg (x := y₀) (y := T₁ x₀)]
        have hdxT : dist x₀ (T₂ y₀) = 0 := by
          nlinarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := T₂ y₀),
            dist_nonneg (x := y₀) (y := T₁ x₀)]
        rw [← hxy] at hdxT
        exact ⟨hdxy, hdxT⟩
      · have hle := h3 x₀ y₀; rw [h0] at hle
        exact ⟨by nlinarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := T₁ x₀),
            dist_nonneg (x := y₀) (y := T₂ y₀)],
          by nlinarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := T₁ x₀),
            dist_nonneg (x := y₀) (y := T₂ y₀)]⟩
      · have hle := h4 x₀ y₀; rw [h0] at hle
        exact ⟨by nlinarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := T₁ x₀),
            dist_nonneg (x := y₀) (y := T₂ y₀), dist_nonneg (x := x₀) (y := T₂ y₀),
            dist_nonneg (x := y₀) (y := T₁ x₀)],
          by nlinarith [dist_nonneg (x := x₀) (y := y₀), dist_nonneg (x := x₀) (y := T₁ x₀),
            dist_nonneg (x := y₀) (y := T₂ y₀), dist_nonneg (x := x₀) (y := T₂ y₀),
            dist_nonneg (x := y₀) (y := T₁ x₀)]⟩
      · have hle := h5 x₀ y₀; rw [h0] at hle
        have hm1 : dist x₀ y₀ ≤ max (dist x₀ y₀) (max (dist x₀ (T₁ x₀)) (dist y₀ (T₂ y₀))) :=
          le_max_left _ _
        have hm2 : 0 ≤ max (dist x₀ (T₂ y₀)) (dist x₀ y₀) := le_max_of_le_left dist_nonneg
        have hdxy : dist x₀ y₀ = 0 := by nlinarith [dist_nonneg (x := x₀) (y := y₀)]
        have hmax0 : max (dist x₀ y₀) (max (dist x₀ (T₁ x₀)) (dist y₀ (T₂ y₀))) ≤ 0 := by
          nlinarith [dist_nonneg (x := x₀) (y := y₀)]
        have hdxT : dist x₀ (T₁ x₀) ≤ 0 :=
          (le_max_of_le_right (le_max_of_le_left le_rfl)).trans hmax0
        exact ⟨hdxy, le_antisymm hdxT dist_nonneg⟩
    exact ⟨eq_of_dist_eq_zero hd.1, (eq_of_dist_eq_zero hd.2).symm⟩
  have h1_id : T₁ = id := by
    ext x₀
    obtain ⟨y₀, hy₀⟩ := hT₂ (T₁ x₀)
    exact (heq_of_eq x₀ y₀ hy₀.symm).2
  have h2_id : T₂ = id := by
    ext y₀
    obtain ⟨z₀, hz₀⟩ := hT₂ y₀
    have hyz : y₀ = z₀ := (heq_of_eq y₀ z₀ (by rw [h1_id, id_eq, hz₀])).1
    calc T₂ y₀ = T₂ z₀ := by rw [hyz]
      _ = y₀ := hz₀
      _ = id y₀ := rfl
  refine ⟨h1_id, h2_id, fun hα1 ↦ ⟨fun x y ↦ ?_⟩⟩
  have halpha_le : α * dist x y ≤ dist x y := by
    rcases hineq with h1 | h2 | h3 | h4 | h5
    · have hle := h1 x y
      rw [h1_id, h2_id] at hle
      simp only [id_eq, dist_self, add_zero, mul_zero] at hle
      linarith
    · have hle := h2 x y
      rw [h1_id, h2_id] at hle
      simp only [id_eq, dist_comm y x] at hle
      nlinarith [dist_nonneg (x := x) (y := y)]
    · have hle := h3 x y
      rw [h1_id, h2_id] at hle
      simp only [id_eq, dist_self, mul_zero, add_zero] at hle
      linarith
    · have hle := h4 x y
      rw [h1_id, h2_id] at hle
      simp only [id_eq, dist_self, add_zero, dist_comm y x] at hle
      nlinarith [dist_nonneg (x := x) (y := y)]
    · have hle := h5 x y
      rw [h1_id, h2_id] at hle
      simp only [id_eq, dist_self] at hle
      have hm1 : dist x y ≤ max (dist x y) (max 0 0) := le_max_left _ _
      have hm2 : 0 ≤ max (dist x y) (dist x y) := le_max_of_le_left dist_nonneg
      nlinarith [dist_nonneg (x := x) (y := y)]
  have hd0 : dist x y = 0 := by nlinarith [dist_nonneg (x := x) (y := y)]
  exact eq_of_dist_eq_zero hd0

/-- Theorem 10.1 (`\label{Tiwari3.1}`, Theorem 3.1 of `\cite{TiwariEtAl}`): Under the hypotheses
of Theorem 10.1 (on a nonempty metric space), $T_1 = T_2 = \mathrm{id}_X$, so $T_1$ and $T_2$
have a common fixed point (in fact every point is a common fixed point). -/
theorem tiwari_thm31_commonFixedPt {X : Type*} [MetricSpace X] [Nonempty X]
    {T₁ T₂ : X → X} (hT₂ : Function.Surjective T₂) {α β : ℝ}
    (hα : 0 < α) (hβ_lo : 1 / 2 ≤ β)
    (hineq : SatisfiesTiwariIneq1 T₁ T₂ α β) :
    T₁ = id ∧ T₂ = id ∧ ∃ z : X, T₁ z = z ∧ T₂ z = z := by
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) hβ_lo
  obtain ⟨h1, h2, _⟩ := tiwari_eq_id_of_surjective hT₂ hα hβ zero_lt_one zero_lt_one (Or.inl hineq)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨h1, h2, x₀, by simp [h1, h2]⟩

/-- Theorem 10.2 (`\label{Tiwari3.2}`, Theorem 3.2 of `\cite{TiwariEtAl}`): Under the hypotheses
of Theorem 10.2 (on a nonempty metric space), $T_1 = T_2 = \mathrm{id}_X$, so $T_1$ and $T_2$
have a common fixed point. -/
theorem tiwari_thm32_commonFixedPt {X : Type*} [MetricSpace X] [Nonempty X]
    {T₁ T₂ : X → X} (hT₂ : Function.Surjective T₂) {α β : ℝ}
    (hα : 0 < α) (hβ_lo : 1 / 2 ≤ β)
    (hineq : SatisfiesTiwariIneq2 T₁ T₂ α β) :
    T₁ = id ∧ T₂ = id ∧ ∃ z : X, T₁ z = z ∧ T₂ z = z := by
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) hβ_lo
  obtain ⟨h1, h2, _⟩ :=
    tiwari_eq_id_of_surjective hT₂ hα hβ zero_lt_one zero_lt_one (Or.inr (Or.inl hineq))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨h1, h2, x₀, by simp [h1, h2]⟩

/-- Statement of Assertion 10.3 (`\label{Tiwari3.3}`, Theorem 3.3 of `\cite{TiwariEtAl}`). -/
def TiwariAssertion33 {X : Type*} [MetricSpace X] (T₁ T₂ : X → X) : Prop :=
  CompleteSpace X →
  Continuous T₁ →
  Continuous T₂ →
  Function.Surjective T₁ →
  Function.Surjective T₂ →
  (∃ α β γ η : ℝ, -1 ≤ α ∧ 0 < β ∧ γ ≤ 1 / 2 ∧ 1 / 2 < η ∧ η ≤ 1 ∧
    1 < α + β + γ + η ∧ SatisfiesTiwariIneq3 T₁ T₂ α β γ η) →
  ∃ z : X, T₁ z = z ∧ T₂ z = z

/-- Section 10.3 (lines 1679–1684): The hypotheses $\beta > 0$ and $1/2 < \eta \le 1$ in
Assertion 10.3 do not imply $1 - (\beta + \eta) > 0$. -/
lemma tiwari_assertion33_nonpositive_denom_example :
    let β : ℝ := 1 / 2
    let η : ℝ := 3 / 4
    0 < β ∧ 1 / 2 < η ∧ η ≤ 1 ∧ 1 - (β + η) ≤ 0 := by
  norm_num

/-- Statement of Assertion 10.4 (`\label{Tiwari3.4}`, Theorem 3.4 of `\cite{TiwariEtAl}`). -/
def TiwariAssertion34 {X : Type*} [MetricSpace X] (T₁ T₂ : X → X) : Prop :=
  CompleteSpace X →
  Continuous T₁ →
  Continuous T₂ →
  Function.Surjective T₁ →
  Function.Surjective T₂ →
  (∃ α β : ℝ, 0 ≤ α ∧ β < 1 ∧ 1 < α + β ∧ SatisfiesTiwariIneq4 T₁ T₂ α β) →
  ∃ z : X, T₁ z = z ∧ T₂ z = z

/-- Section 10.4 (lines 1741–1744): Under the hypothesis $\alpha + \beta > 1$ of Assertion 10.4,
the denominator $1 - (\alpha + \beta)$ is strictly negative. -/
lemma tiwari_assertion34_negative_denom {α β : ℝ} (h : 1 < α + β) :
    1 - (α + β) < 0 := by
  linarith

/-- Statement of Assertion 10.5 (`\label{Tiwari3.5}`, Theorem 3.5 of `\cite{TiwariEtAl}`). -/
def TiwariAssertion35 {X : Type*} [MetricSpace X] (T₁ T₂ : X → X) : Prop :=
  CompleteSpace X →
  Continuous T₁ →
  Continuous T₂ →
  Function.Surjective T₁ →
  Function.Surjective T₂ →
  (∃ α β γ : ℝ, 0 ≤ α ∧ 0 < β ∧ γ ≤ 1 ∧ 1 < α + β + γ ∧
    SatisfiesTiwariIneq5 T₁ T₂ α β γ) →
  ∃ z : X, T₁ z = z ∧ T₂ z = z

end TiwariExpansiveAssertions

end Papers.arxiv_2307_04969
