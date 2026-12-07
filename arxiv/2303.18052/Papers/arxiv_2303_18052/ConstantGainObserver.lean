module
/- Source paper attribution (adapted work):
   Title: Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing
   Authors: Samir Adly, Ba Khiet Le — arXiv:2303.18052 (v2), https://arxiv.org/abs/2303.18052
   Copyright © 2023 Samir Adly, Ba Khiet Le. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & disclaimer of warranties (Sec. 5):
   https://creativecommons.org/licenses/by/4.0/legalcode — provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import PaperLib.Analysis.ODE.UnitBallSignum
public import Papers.arxiv_2303_18052.Preliminaries

import Papers.arxiv_2303_18052.FullOrderObserver

/-!
# Constant-Gain Sliding Mode Observer and Finite-Time Output Error Settling

Formalization of the second half of Section 3 of Samir Adly and Ba Khiet Le, *Sliding Mode Observer
for Set-valued Lur'e Systems and Chattering Removing* (`arXiv:2303.18052v2`):

1. **Constant-gain sliding mode observer and printed $+\beta$ variant**
   (`lureConstGainObserverField`, `IsLureConstGainObserverSolFrom`,
   `lurePrintedPlusBetaObserverField`, `IsLurePrintedPlusBetaObserverSolFrom`,
   `exists_isLureConstGainObserverSolFrom`): set-valued observer inclusion with constant
   discontinuous gain $-\beta P^{-1} F^{\mathrm{T}} \mathrm{Sign}(e_y)$ and global forward
   existence on $[t_0, \infty)$.
2. **Boundedness of the uncertainty matching matrix**
   (`observerGain_norm_le_of_hasFullRowRank`): explicit operator-norm bound on $h(x, u)$ when
   $F$ has full row rank and $f_2$ is uniformly bounded (Lemma 2).
3. **Counterexample to the printed $+\beta$ sign convention**
   (`not_converges_printedPlusBetaObserver`): concrete scalar Lur'e plant and observer
   satisfying all hypotheses of Theorem 5 where the printed $+\beta$ term prevents convergence of
   both state and output errors.
4. **Exponential state convergence and explicit finite-time output settling**
   (`constGainObserver_exp_bound`, `constGainObserver_exp_converges_of_isSetMonotone`,
   `constGainObserver_exp_converges`, `constGainObserver_output_error_finite_time_bound`,
   `constGainObserver_output_error_finite_time_of_isSetMonotone`,
   `constGainObserver_output_error_finite_time`): exponential state decay under Assumption 4'
   ($\gamma' = L_1$) and explicit finite-time output error vanishing $e_y(t) = 0$ for all
   $t \ge t_f$, including under set-valued monotonicity alone (Theorem 5, Remark 3(ii)).
5. **Joint intended-domain non-vacuity witness** (`exists_constGainObserver_finite_time_witness`):
   explicit two-dimensional set-valued Lur'e system driven by `ODE.euclideanSetValuedSgn`
   satisfying every hypothesis of Theorem 5 with nonzero initial output error and finite-time
   output error vanishing.

## Main declarations

- `lureConstGainObserverField`, `IsLureConstGainObserverSolFrom`,
  `exists_isLureConstGainObserverSolFrom`: constant-gain sliding mode observer and global
  solution existence.
- `lurePrintedPlusBetaObserverField`, `IsLurePrintedPlusBetaObserverSolFrom`,
  `not_converges_printedPlusBetaObserver`: printed $+\beta$ observer inclusion and concrete
  non-convergence counterexample.
- `observerGain_norm_le_of_hasFullRowRank`: uniform norm bound on $h(x, u)$ under full row
  rank of $F$ and boundedness of $f_2$.
- `constGainObserver_exp_bound`, `constGainObserver_exp_converges_of_isSetMonotone`,
  `constGainObserver_exp_converges`, `constGainObserver_output_error_finite_time_bound`,
  `constGainObserver_output_error_finite_time_of_isSetMonotone`,
  `constGainObserver_output_error_finite_time`: exponential state convergence and finite-time
  output-error settling for the constant-gain observer.
- `exists_constGainObserver_finite_time_witness`: joint intended-domain non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `arXiv:2303.18052v2` (`Adly_Le_R1.tex`, Section 3):
  - Lemma 2 (lines 396–402) and Remark 2(ii) (line 553): `observerGain_norm_le_of_hasFullRowRank`.
  - Eq. (15) (lines 557–566): `lureConstGainObserverField`, `IsLureConstGainObserverSolFrom`,
    `lurePrintedPlusBetaObserverField`, `IsLurePrintedPlusBetaObserverSolFrom`,
    `exists_isLureConstGainObserverSolFrom`, `not_converges_printedPlusBetaObserver`.
  - Theorem 5 (lines 555–632) and Remark 3(i)–(ii) (lines 633–638):
    `constGainObserver_exp_bound`, `constGainObserver_exp_converges_of_isSetMonotone`,
    `constGainObserver_exp_converges`, `constGainObserver_output_error_finite_time_bound`,
    `constGainObserver_output_error_finite_time_of_isSetMonotone`,
    `constGainObserver_output_error_finite_time`.

## Formalization notes

- In Theorem 5, Eq. (15) (line 559), the observer inclusion prints $+\beta P^{-1} F^{\mathrm{T}}
  \mathrm{Sign}(e_y)$ (and writes $\tilde{x}$ instead of $\dot{\tilde{x}}$ on the left-hand side),
  whereas the proof (lines 572, 585) uses the dissipative minus sign $-\beta P^{-1} F^{\mathrm{T}}
  \mathrm{Sign}(e_y)$ matching Eq. (9) (line 406). `lureConstGainObserverField` uses the
  dissipative $-\beta$ sign, while `not_converges_printedPlusBetaObserver` constructs a system
  satisfying every hypothesis of Theorem 5 on which a trajectory of the printed $+\beta$ inclusion
  maintains $\|e_y(t)\| \ge 1$ for all $t \ge 0$.
- In Theorem 5 (lines 567, 587), the subspace hypothesis is printed as $\mathrm{im}(B) \subset
  \mathrm{im}(P^{-1} F)$ instead of the dimensionally compatible $\mathrm{im}(B) \subseteq
  \mathrm{im}(P^{-1} F^{\mathrm{T}})$ used in the proof (lines 588–590) and Lemma 1.
- In Theorem 5 (lines 602–609), the threshold $t_1$ can lie below $t_0$ when the initial error is
  already small; `constGainObserver_output_error_finite_time_bound` takes
  $t_1 = t_0 + \max(0, \dots)$ so $t_1 \ge t_0$ holds unconditionally.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set ODE
open scoped Matrix MatrixOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2303_18052

/-! ### 2. Constant-Gain Observer Definitions -/

section ConstGainObserverDef

/-- Set-valued vector field of the constant-gain sliding mode observer:
$\dot{\tilde{x}} \in A\tilde{x} - B\mathcal{F}(C\tilde{x} - K e_y) - L e_y + f_1(\tilde{x}, u(t))
- \beta P^{-1} F^{\mathrm{T}} \mathrm{Sign}(e_y)$ with $e_y = F\tilde{x} - y(t)$. -/
noncomputable def lureConstGainObserverField {n m p r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  let ey := euclideanCLM F xTilde - y t
  {v | ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
    v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) -
      β • euclideanCLM (P⁻¹ * Fᵀ) η}

/-- Definitional unfolding of `lureConstGainObserverField`. -/
theorem lureConstGainObserverField_def {n m p r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) :
    lureConstGainObserverField A B C F P L K 𝓕 f₁ β u y t xTilde =
      let ey := euclideanCLM F xTilde - y t
      {v | ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
        v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) -
          β • euclideanCLM (P⁻¹ * Fᵀ) η} := by
  rfl

/-- Membership characterization for `lureConstGainObserverField`. -/
@[simp, grind =]
theorem mem_lureConstGainObserverField_iff {n m p r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {β : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {t : ℝ} {xTilde v : EuclideanSpace ℝ (Fin n)} :
    v ∈ lureConstGainObserverField A B C F P L K 𝓕 f₁ β u y t xTilde ↔
      let ey := euclideanCLM F xTilde - y t
      ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
        v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) -
          β • euclideanCLM (P⁻¹ * Fᵀ) η :=
  Iff.rfl

/-- Global forward Bochner-integral solution predicate on `[t₀, ∞)` for the constant-gain
sliding mode observer. -/
def IsLureConstGainObserverSolFrom {n m p r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t₀ : ℝ) (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsNonautDiffInclusionSolFrom (lureConstGainObserverField A B C F P L K 𝓕 f₁ β u y) t₀ xTilde

/-- Definitional unfolding of `IsLureConstGainObserverSolFrom`. -/
theorem isLureConstGainObserverSolFrom_def {n m p r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t₀ : ℝ) (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u y t₀ xTilde =
      IsNonautDiffInclusionSolFrom
        (lureConstGainObserverField A B C F P L K 𝓕 f₁ β u y) t₀ xTilde := by
  rfl

/-- Characterization of `IsLureConstGainObserverSolFrom`. -/
@[simp, grind =]
theorem isLureConstGainObserverSolFrom_iff {n m p r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {β : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {t₀ : ℝ} {xTilde : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u y t₀ xTilde ↔
      IsNonautDiffInclusionSolFrom
        (lureConstGainObserverField A B C F P L K 𝓕 f₁ β u y) t₀ xTilde :=
  Iff.rfl


/-- Set-valued vector field with positive sliding-mode sign `+β P⁻¹ Fᵀ Sign(e_y)`:
$\dot{\tilde{x}} \in A\tilde{x} - B\mathcal{F}(C\tilde{x} - K e_y) - L e_y + f_1(\tilde{x}, u(t))
+ \beta P^{-1} F^{\mathrm{T}} \mathrm{Sign}(e_y)$ with $e_y = F\tilde{x} - y(t)$. -/
noncomputable def lurePrintedPlusBetaObserverField {n m p r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  let ey := euclideanCLM F xTilde - y t
  {v | ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
    v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) +
      β • euclideanCLM (P⁻¹ * Fᵀ) η}

/-- Definitional unfolding of `lurePrintedPlusBetaObserverField`. -/
theorem lurePrintedPlusBetaObserverField_def {n m p r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) :
    lurePrintedPlusBetaObserverField A B C F P L K 𝓕 f₁ β u y t xTilde =
      let ey := euclideanCLM F xTilde - y t
      {v | ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
        v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) +
          β • euclideanCLM (P⁻¹ * Fᵀ) η} := by
  rfl

/-- Membership characterization for `lurePrintedPlusBetaObserverField`. -/
@[simp, grind =]
theorem mem_lurePrintedPlusBetaObserverField_iff {n m p r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {β : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {t : ℝ} {xTilde v : EuclideanSpace ℝ (Fin n)} :
    v ∈ lurePrintedPlusBetaObserverField A B C F P L K 𝓕 f₁ β u y t xTilde ↔
      let ey := euclideanCLM F xTilde - y t
      ∃ ωTilde ∈ -𝓕 (euclideanCLM C xTilde - euclideanCLM K ey), ∃ η ∈ unitBallSgn ey,
        v = euclideanCLM A xTilde + euclideanCLM B ωTilde - euclideanCLM L ey + f₁ xTilde (u t) +
          β • euclideanCLM (P⁻¹ * Fᵀ) η :=
  Iff.rfl

/-- Global forward Bochner-integral solution predicate on `[t₀, ∞)` for the printed `+\beta`
constant-gain observer. -/
def IsLurePrintedPlusBetaObserverSolFrom {n m p r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t₀ : ℝ) (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsNonautDiffInclusionSolFrom
    (lurePrintedPlusBetaObserverField A B C F P L K 𝓕 f₁ β u y) t₀ xTilde

/-- Definitional unfolding of `IsLurePrintedPlusBetaObserverSolFrom`. -/
theorem isLurePrintedPlusBetaObserverSolFrom_def {n m p r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r)) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (t₀ : ℝ) (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLurePrintedPlusBetaObserverSolFrom A B C F P L K 𝓕 f₁ β u y t₀ xTilde =
      IsNonautDiffInclusionSolFrom
        (lurePrintedPlusBetaObserverField A B C F P L K 𝓕 f₁ β u y) t₀ xTilde := by
  rfl

/-- Characterization of `IsLurePrintedPlusBetaObserverSolFrom`. -/
@[simp, grind =]
theorem isLurePrintedPlusBetaObserverSolFrom_iff {n m p r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {β : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {t₀ : ℝ} {xTilde : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLurePrintedPlusBetaObserverSolFrom A B C F P L K 𝓕 f₁ β u y t₀ xTilde ↔
      IsNonautDiffInclusionSolFrom
        (lurePrintedPlusBetaObserverField A B C F P L K 𝓕 f₁ β u y) t₀ xTilde :=
  Iff.rfl

end ConstGainObserverDef


/-! ### 2. Global Filippov Existence for the Constant-Gain Observer -/

section ConstGainExistence

/-- Global forward existence of solutions on `[t₀, ∞)` for the constant-gain sliding mode
observer under Marchaud monotone feedback `𝓕` of affine linear growth, continuous Lipschitz
nonlinearity `f₁`, and continuous `u` and `y`. -/
theorem exists_isLureConstGainObserverSolFrom {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {β L₁ L₂ t₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hF_growth : ∃ aF ≥ 0, ∃ bF ≥ 0, ∀ z, ∀ w ∈ 𝓕 z, ‖w‖ ≤ aF + bF * ‖z‖)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hy_cont : ContinuousOn y (Set.Ici t₀))
    (xTilde₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xTilde : ℝ → EuclideanSpace ℝ (Fin n), xTilde t₀ = xTilde₀ ∧
      IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u y t₀ xTilde := by
  have hM : IsMarchaudMap 𝓕 := hA1.isMarchaudMap
  obtain ⟨aF, haF, bF, hbF, hFb⟩ := hF_growth
  obtain ⟨hL₁_pos, _, hf₁_lip, _⟩ := isLureLipschitzAssump2_iff.mp hA2
  refine exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := lureConstGainObserverField A B C F P L K 𝓕 f₁ β u y) (t₀ := t₀) ?_ ?_ ?_ ?_ xTilde₀
  · intro t _ xTilde
    let ey := euclideanCLM F xTilde - y t
    obtain ⟨w, hw⟩ := hM.nonempty (euclideanCLM C xTilde - euclideanCLM K ey)
    obtain ⟨η, hη⟩ := nonempty_unitBallSgn ey
    exact ⟨(euclideanCLM A) xTilde + euclideanCLM B (-w) - euclideanCLM L ey + f₁ xTilde (u t) -
      β • euclideanCLM (P⁻¹ * Fᵀ) η,
      -w, Set.mem_neg.mpr (by simpa [ey] using hw), η, hη, rfl⟩
  · intro t _ xTilde v₁ ⟨ω₁, hω₁, η₁, hη₁, hv₁⟩ v₂ ⟨ω₂, hω₂, η₂, hη₂, hv₂⟩ a b ha hb hab
    let ey := euclideanCLM F xTilde - y t
    have hconvF : Convex ℝ (-𝓕 (euclideanCLM C xTilde - euclideanCLM K ey)) :=
      (hM.convex _).neg
    have hconvS : Convex ℝ (unitBallSgn ey) := convex_unitBallSgn ey
    refine ⟨a • ω₁ + b • ω₂, hconvF hω₁ hω₂ ha hb hab,
      a • η₁ + b • η₂, hconvS hη₁ hη₂ ha hb hab, ?_⟩
    rw [hv₁, hv₂]
    have h1 : a • f₁ xTilde (u t) + b • f₁ xTilde (u t) = f₁ xTilde (u t) := by
      rw [← add_smul, hab, one_smul]
    calc a • (euclideanCLM A xTilde + euclideanCLM B ω₁ - euclideanCLM L ey + f₁ xTilde (u t) -
            β • euclideanCLM (P⁻¹ * Fᵀ) η₁) +
          b • (euclideanCLM A xTilde + euclideanCLM B ω₂ - euclideanCLM L ey + f₁ xTilde (u t) -
            β • euclideanCLM (P⁻¹ * Fᵀ) η₂)
        = (a + b) • euclideanCLM A xTilde + (a • euclideanCLM B ω₁ + b • euclideanCLM B ω₂) -
            (a + b) • euclideanCLM L ey + (a • f₁ xTilde (u t) + b • f₁ xTilde (u t)) -
            β • (a • euclideanCLM (P⁻¹ * Fᵀ) η₁ + b • euclideanCLM (P⁻¹ * Fᵀ) η₂) := by
          simp only [smul_add, smul_sub, add_smul]
          rw [smul_comm a β, smul_comm b β]
          abel
      _ = euclideanCLM A xTilde + euclideanCLM B (a • ω₁ + b • ω₂) - euclideanCLM L ey +
            f₁ xTilde (u t) - β • euclideanCLM (P⁻¹ * Fᵀ) (a • η₁ + b • η₂) := by
          rw [hab, one_smul, one_smul, h1, ← map_smul, ← map_smul, ← map_add,
            ← map_smul, ← map_smul, ← map_add]
  · intro T _
    let gainConst : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → ℝ := fun _ _ ↦ β
    have hgain : Continuous (Function.uncurry gainConst) := continuous_const
    exact isClosed_lureObserver_graph hM hf₁_cont hgain hu_cont hy_cont
  · intro T _
    obtain ⟨M₁, hM₁, hf₁0⟩ := continuous_eval_on_compact
      (g := fun t ↦ f₁ 0 (u t)) (t₀ := t₀) (T := T)
      (hf₁_cont.comp_continuousOn (continuousOn_const.prodMk hu_cont))
    obtain ⟨Myy, hMyy, hyyb⟩ := continuous_eval_on_compact hy_cont (T := T)
    let D₀ := ‖euclideanCLM K‖ * Myy
    let α := ‖euclideanCLM B‖ * (aF + bF * D₀) + ‖euclideanCLM L‖ * Myy + M₁ +
      |β| * ‖euclideanCLM (P⁻¹ * Fᵀ)‖
    let γ := ‖euclideanCLM A‖ +
      ‖euclideanCLM B‖ * bF * (‖euclideanCLM C‖ + ‖euclideanCLM K‖ * ‖euclideanCLM F‖) +
      ‖euclideanCLM L‖ * ‖euclideanCLM F‖ + L₁
    refine ⟨α, by positivity, γ, by positivity, fun t ht xTilde v ⟨ωTilde, hωT, η, hη, hv⟩ ↦ ?_⟩
    subst hv
    have hey_norm : ‖(euclideanCLM F) xTilde - y t‖ ≤ ‖euclideanCLM F‖ * ‖xTilde‖ + Myy :=
      (norm_sub_le _ _).trans (add_le_add ((euclideanCLM F).le_opNorm xTilde) (hyyb t ht))
    have harg_norm : ‖(euclideanCLM C) xTilde - euclideanCLM K (euclideanCLM F xTilde - y t)‖ ≤
        (‖euclideanCLM C‖ + ‖euclideanCLM K‖ * ‖euclideanCLM F‖) * ‖xTilde‖ + D₀ := by
      have h1 := norm_sub_le (euclideanCLM C xTilde) (euclideanCLM K (euclideanCLM F xTilde - y t))
      have h2 := ((euclideanCLM K).le_opNorm (euclideanCLM F xTilde - y t)).trans
        (mul_le_mul_of_nonneg_left hey_norm (norm_nonneg _))
      have h3 := (euclideanCLM C).le_opNorm xTilde
      dsimp only [D₀]; linarith
    have hωn : ‖ωTilde‖ ≤ aF + bF * D₀ +
        bF * (‖euclideanCLM C‖ + ‖euclideanCLM K‖ * ‖euclideanCLM F‖) * ‖xTilde‖ := by
      have h1 := hFb (euclideanCLM C xTilde - euclideanCLM K (euclideanCLM F xTilde - y t))
        (-ωTilde) (Set.mem_neg.mp hωT)
      rw [norm_neg] at h1
      have h2 := mul_le_mul_of_nonneg_left harg_norm hbF
      linarith
    have hf₁n : ‖f₁ xTilde (u t)‖ ≤ M₁ + L₁ * ‖xTilde‖ := by
      calc ‖f₁ xTilde (u t)‖
          = ‖(f₁ xTilde (u t) - f₁ 0 (u t)) + f₁ 0 (u t)‖ := by rw [sub_add_cancel]
        _ ≤ ‖f₁ xTilde (u t) - f₁ 0 (u t)‖ + ‖f₁ 0 (u t)‖ := norm_add_le _ _
        _ ≤ L₁ * ‖xTilde - 0‖ + M₁ := add_le_add (hf₁_lip xTilde 0 (u t)) (hf₁0 t ht)
        _ = M₁ + L₁ * ‖xTilde‖ := by rw [sub_zero, add_comm]
    have hηn : ‖(euclideanCLM (P⁻¹ * Fᵀ)) η‖ ≤ ‖euclideanCLM (P⁻¹ * Fᵀ)‖ :=
      ((euclideanCLM (P⁻¹ * Fᵀ)).le_opNorm η).trans
        ((mul_le_mul_of_nonneg_left (norm_le_one_of_mem_unitBallSgn hη)
          (norm_nonneg (euclideanCLM (P⁻¹ * Fᵀ)))).trans_eq (mul_one _))
    have hsmul_n : ‖β • euclideanCLM (P⁻¹ * Fᵀ) η‖ ≤ |β| * ‖euclideanCLM (P⁻¹ * Fᵀ)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hηn (abs_nonneg β)
    have htri1 := norm_sub_le
      (euclideanCLM A xTilde + euclideanCLM B ωTilde -
        euclideanCLM L (euclideanCLM F xTilde - y t) + f₁ xTilde (u t))
      (β • euclideanCLM (P⁻¹ * Fᵀ) η)
    have htri2 := norm_add_le
      (euclideanCLM A xTilde + euclideanCLM B ωTilde -
        euclideanCLM L (euclideanCLM F xTilde - y t))
      (f₁ xTilde (u t))
    have htri3 := norm_sub_le (euclideanCLM A xTilde + euclideanCLM B ωTilde)
      (euclideanCLM L (euclideanCLM F xTilde - y t))
    have htri4 := norm_add_le (euclideanCLM A xTilde) (euclideanCLM B ωTilde)
    have hAn := (euclideanCLM A).le_opNorm xTilde
    have hBn := ((euclideanCLM B).le_opNorm ωTilde).trans
      (mul_le_mul_of_nonneg_left hωn (norm_nonneg (euclideanCLM B)))
    have hLn := ((euclideanCLM L).le_opNorm (euclideanCLM F xTilde - y t)).trans
      (mul_le_mul_of_nonneg_left hey_norm (norm_nonneg (euclideanCLM L)))
    dsimp only [α, γ]
    nlinarith


end ConstGainExistence

/-! ### 3. Boundedness of the Uncertainty Matching Matrix `h` -/

section Lemma3

/-- Uniform operator-norm bound on the uncertainty matching matrix `h`: if `F` has full row
rank, `P` is symmetric positive definite, `(f₂ x u)ᵀ * P = h x u * F` for all `(x, u)`, and
`‖euclideanCLM (f₂ x u)‖ ≤ M`, then
`‖euclideanCLM (h x u)‖ ≤ ‖(euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F))‖ * max 0 M`, so `h` is
uniformly bounded by some `L₄ > 0`. -/
theorem observerGain_norm_le_of_hasFullRowRank {n p r l : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {M : ℝ} (hF : F.HasFullRowRank) (hP : P.PosDef)
    (hPf2 : ∀ x u, (f₂ x u)ᵀ * P = h x u * F)
    (hf2_bdd : ∀ x u, ‖euclideanCLM (f₂ x u)‖ ≤ M) :
    (∀ x u, ‖euclideanCLM (h x u)‖ ≤ ‖(euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F))‖ * max 0 M) ∧
      ∃ L₄ > 0, ∀ x u, ‖euclideanCLM (h x u)‖ ≤ L₄ := by
  have hS : (F * P⁻¹ * Fᵀ).PosDef := hF.posDef_mul_inv_mul_transpose hP
  have hS_inv : (F * P⁻¹ * Fᵀ) * (F * P⁻¹ * Fᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((F * P⁻¹ * Fᵀ).isUnit_iff_isUnit_det.mp hS.isUnit)
  have hP_symm := hP.isHermitian.isSymm
  have hP_inv_symm : P⁻¹.IsSymm := hP.inv.isHermitian.isSymm
  have hP_mul_inv : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  have h_eq : ∀ x u, h x u = ((F * P⁻¹ * Fᵀ)⁻¹ * F * f₂ x u)ᵀ := fun x u ↦ by
    have h1 : f₂ x u = P⁻¹ * Fᵀ * (h x u)ᵀ := by
      have ht := congrArg Matrix.transpose (hPf2 x u)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hP_symm.eq] at ht
      calc f₂ x u = (P⁻¹ * P) * f₂ x u := by rw [hP_mul_inv, Matrix.one_mul]
        _ = P⁻¹ * (P * f₂ x u) := Matrix.mul_assoc P⁻¹ P (f₂ x u)
        _ = P⁻¹ * Fᵀ * (h x u)ᵀ := by rw [ht, ← Matrix.mul_assoc]
    have h2 : (F * P⁻¹ * Fᵀ)⁻¹ * F * f₂ x u = (h x u)ᵀ := by
      calc (F * P⁻¹ * Fᵀ)⁻¹ * F * f₂ x u
          = (F * P⁻¹ * Fᵀ)⁻¹ * F * (P⁻¹ * Fᵀ * (h x u)ᵀ) := by rw [h1]
        _ = ((F * P⁻¹ * Fᵀ)⁻¹ * (F * P⁻¹ * Fᵀ)) * (h x u)ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin p) (Fin p) ℝ) * (h x u)ᵀ := by
            rw [Matrix.nonsing_inv_mul _ ((F * P⁻¹ * Fᵀ).isUnit_iff_isUnit_det.mp hS.isUnit)]
        _ = (h x u)ᵀ := Matrix.one_mul _
    rw [h2, Matrix.transpose_transpose]
  have hbound : ∀ x u,
      ‖euclideanCLM (h x u)‖ ≤ ‖(euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F))‖ * max 0 M := fun x u ↦ by
    rw [h_eq x u, norm_transpose_euclideanCLM, euclideanCLM_mul]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left ((hf2_bdd x u).trans (le_max_right 0 M)) (norm_nonneg _)
  let L₄ : ℝ := ‖(euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F))‖ * max 0 M + 1
  exact ⟨hbound, L₄, by positivity, fun x u ↦ (hbound x u).trans (by linarith)⟩

end Lemma3


/-! ### 4. Counterexample to Positive Sliding-Mode Feedback Sign -/

section PrintedPlusBetaCounterexample

/-- Non-convergence witness for positive sliding-mode sign `+β P⁻¹ Fᵀ Sign(e_y)`: there exist
one-dimensional Lur'e matrices, feedback `𝓕`, Lipschitz maps `f₁, f₂, h`, bounded uncertainty
`θ`, control `u`, positive constants `L₁, L₂, L₃, L₄, ε, β` with `L₃ * L₄ < β`, full-row-rank
`F` with `range B ⊆ range (P⁻¹ Fᵀ)`, and global plant and `+β`-observer solutions `x, xTilde`
satisfying `‖F xTilde t - F x t‖ ≥ 1` for all `t ≥ 0`. -/
theorem not_converges_printedPlusBetaObserver :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (F : Matrix (Fin 1) (Fin 1) ℝ)
      (P : Matrix (Fin 1) (Fin 1) ℝ) (L : Matrix (Fin 1) (Fin 1) ℝ)
      (K : Matrix (Fin 1) (Fin 1) ℝ)
      (𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (θ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (L₁ L₂ L₃ L₄ ε β : ℝ) (x xTilde : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsLureFeedbackAssump1 𝓕 ∧
      IsLureLipschitzAssump2 f₁ f₂ L₁ L₂ ∧
      IsLureUncertaintyAssump3 θ L₃ ∧
      (0 < L₄ ∧ ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄) ∧
      IsLureObserverLMIAssump4With A B C F f₂ L₁ ε P L K h ∧
      L₃ * L₄ < β ∧
      F.HasFullRowRank ∧
      Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ)) ∧
      IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ 0 x ∧
      IsLurePrintedPlusBetaObserverSolFrom A B C F P L K 𝓕 f₁ β u (lureOutput F x) 0 xTilde ∧
      (∀ t ≥ 0, 1 ≤ ‖lureOutput F xTilde t - lureOutput F x t‖) ∧
      ¬ Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let F : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let L : Matrix (Fin 1) (Fin 1) ℝ := 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let 𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := euclideanSetValuedSgn
  let f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  let f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 1
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 1
  let θ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let xTilde : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  have hA1 : IsLureFeedbackAssump1 𝓕 := by
    rw [isLureFeedbackAssump1_iff_isSetMonotone_and_isMarchaudMap]
    refine ⟨fun x₁ x₂ u₁ u₂ hu₁ hu₂ ↦ ?_, isMarchaudMap_euclideanSetValuedSgn⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    obtain ⟨hu₁_le, hu₁_mul⟩ := mem_setValuedSgn_iff.mp (hu₁ i)
    obtain ⟨hu₂_le, hu₂_mul⟩ := mem_setValuedSgn_iff.mp (hu₂ i)
    have h1 : x₁ i * u₂ i ≤ |x₁ i| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hu₂_le (abs_nonneg (x₁ i))).trans_eq (mul_one _))
    have h2 : x₂ i * u₁ i ≤ |x₂ i| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hu₁_le (abs_nonneg (x₂ i))).trans_eq (mul_one _))
    change 0 ≤ (u₁ i - u₂ i) * (x₁ i - x₂ i)
    nlinarith
  have hA2 : IsLureLipschitzAssump2 f₁ f₂ (1 / 2) 1 := isLureLipschitzAssump2_iff.mpr
    ⟨by norm_num, zero_lt_one, fun x₁ x₂ _ ↦ by simp [f₁],
      fun x₁ x₂ _ ↦ by simp [f₂]⟩
  have hA3 : IsLureUncertaintyAssump3 θ 1 :=
    isLureUncertaintyAssump3_iff.mpr ⟨zero_lt_one, fun _ _ _ ↦ by simp [θ]⟩
  have hh_bdd : (0 : ℝ) < 1 ∧ ∀ z w, ‖euclideanCLM (h z w)‖ ≤ 1 :=
    ⟨zero_lt_one, fun _ _ ↦ by
      simp only [h, euclideanCLM_one]
      exact ContinuousLinearMap.norm_id_le⟩
  have hLMI : P * (A - L * F) + (A - L * F)ᵀ * P + (1 / 2 : ℝ) • P ^ 2 + (1 / 2 : ℝ) • 1 +
      (1 / 2 : ℝ) • 1 ≤ 0 := by
    have hEq : P * (A - L * F) + (A - L * F)ᵀ * P + (1 / 2 : ℝ) • P ^ 2 + (1 / 2 : ℝ) • 1 +
        (1 / 2 : ℝ) • 1 = -((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [A, P, L, F]
      norm_num
    rw [hEq, Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
  have hBTP : Bᵀ * P = C - K * F := by simp [B, P, C, K, F]
  have hf2P : ∀ z w, (f₂ z w)ᵀ * P = h z w * F := fun _ _ ↦ by simp [f₂, P, h, F]
  have hA4 : IsLureObserverLMIAssump4With A B C F f₂ (1 / 2) (1 / 2) P L K h :=
    ⟨by norm_num, Matrix.PosDef.one, hLMI, hBTP, hf2P⟩
  have hF : F.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y; exact ⟨y, by simp [F]⟩
  have hrange : Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ)) := by
    simp [B, P, F]
  have hx_sol : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ 0 x := by
    rw [isLurePlantSolFrom_iff]
    refine ⟨continuousOn_const, fun T hT ↦ ⟨0, intervalIntegrable_const, fun t _ ↦ by simp [x],
      Eventually.of_forall fun t ↦ ?_⟩⟩
    rw [mem_lurePlantField_iff]
    refine ⟨0, ?_, by simp [x, A, B, f₁, f₂, θ]⟩
    intro i; simp [C, x]
  have h1_norm : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp
  have hxT_sol :
      IsLurePrintedPlusBetaObserverSolFrom A B C F P L K 𝓕 f₁ 2 u (lureOutput F x) 0 xTilde := by
    refine ⟨continuousOn_const, fun T hT ↦ ⟨0, intervalIntegrable_const, fun t _ ↦ by simp [xTilde],
      Eventually.of_forall fun t ↦ ?_⟩⟩
    rw [mem_lurePrintedPlusBetaObserverField_iff]
    have h1_mem_F : WithLp.toLp 2 (![1] : Fin 1 → ℝ) ∈ 𝓕 (WithLp.toLp 2 ![1]) := by
      intro i; fin_cases i; simp
    have hneg_mem : -WithLp.toLp 2 (![1] : Fin 1 → ℝ) ∈
        -𝓕 (euclideanCLM C (xTilde t) -
          euclideanCLM K (euclideanCLM F (xTilde t) - lureOutput F x t)) := by
      rw [Set.mem_neg, neg_neg]
      simpa [C, K, F, x, xTilde] using h1_mem_F
    have heta_mem : WithLp.toLp 2 (![1] : Fin 1 → ℝ) ∈
        unitBallSgn (euclideanCLM F (xTilde t) - lureOutput F x t) := by
      rw [mem_unitBallSgn_iff]
      refine ⟨le_of_eq h1_norm, ?_⟩
      have harg : (euclideanCLM F) (xTilde t) - lureOutput F x t = WithLp.toLp 2 ![1] := by
        simp [F, x, xTilde]
      rw [harg, real_inner_self_eq_norm_sq, h1_norm, one_pow]
    refine ⟨-WithLp.toLp 2 (![1] : Fin 1 → ℝ), hneg_mem,
      WithLp.toLp 2 (![1] : Fin 1 → ℝ), heta_mem, ?_⟩
    apply WithLp.ofLp_injective
    ext i; fin_cases i
    simp [A, B, L, F, P, f₁, x, xTilde, euclideanCLM_one]
    norm_num
  have h_err : ∀ t ≥ 0, 1 ≤ ‖lureOutput F xTilde t - lureOutput F x t‖ := fun t _ ↦ by
    have heq : lureOutput F xTilde t - lureOutput F x t = WithLp.toLp 2 ![1] := by
      simp [F, x, xTilde]
    rw [heq, h1_norm]
  have h_not_tendsto : ¬ Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) := by
    intro hlim
    have hconst : (fun t : ℝ ↦ xTilde t - x t) = fun _ ↦ WithLp.toLp 2 ![1] := by
      ext t i; simp [x, xTilde]
    rw [hconst] at hlim
    have hc : Tendsto (fun _ : ℝ ↦ WithLp.toLp 2 (![1] : Fin 1 → ℝ)) atTop
        (𝓝 (WithLp.toLp 2 (![1] : Fin 1 → ℝ))) := tendsto_const_nhds
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 (![1] : Fin 1 → ℝ) :=
      tendsto_nhds_unique hlim hc
    have hv := congrFun (congrArg WithLp.ofLp h0) 0
    norm_num at hv
  exact ⟨A, B, C, F, P, L, K, 𝓕, f₁, f₂, h, θ, u, 1 / 2, 1, 1, 1, 1 / 2, 2, x, xTilde,
    hA1, hA2, hA3, hh_bdd, hA4, by norm_num, hF, hrange, hx_sol, hxT_sol, h_err, h_not_tendsto⟩

end PrintedPlusBetaCounterexample

/-! ### 5. Constant-Gain Observer Convergence and Finite-Time Output Settling -/

section Theorem4

private lemma two_inner_sgn_sub_f2_le_const {n p r l : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {L₃ L₄ β : ℝ} (hP : P.PosDef) (hPf2 : ∀ z w, (f₂ z w)ᵀ * P = h z w * F)
    (hhb : ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄)
    {θval : EuclideanSpace ℝ (Fin l)} (hθb : ‖θval‖ ≤ L₃)
    (hβ : L₃ * L₄ ≤ β) (hL₃ : 0 ≤ L₃)
    (x xTilde : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin r))
    {η : EuclideanSpace ℝ (Fin p)}
    (hη : η ∈ unitBallSgn (euclideanCLM F (xTilde - x))) :
    -2 * β * inner ℝ (euclideanCLM P (euclideanCLM (P⁻¹ * Fᵀ) η)) (xTilde - x) -
      2 * inner ℝ (euclideanCLM P (euclideanCLM (f₂ x u) θval)) (xTilde - x) ≤ 0 := by
  have hP_symm := hP.isHermitian.isSymm
  have hP_mul_inv : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  have hterm1 : inner ℝ (euclideanCLM P (euclideanCLM (P⁻¹ * Fᵀ) η)) (xTilde - x) =
      ‖(euclideanCLM F) (xTilde - x)‖ := by
    rw [← euclideanCLM_mul_apply, ← Matrix.mul_assoc, hP_mul_inv, Matrix.one_mul,
      inner_euclideanCLM_left, Matrix.transpose_transpose, real_inner_comm]
    exact inner_of_mem_unitBallSgn hη
  have hterm2 : inner ℝ (euclideanCLM P (euclideanCLM (f₂ x u) θval)) (xTilde - x) =
      inner ℝ θval (euclideanCLM (h x u) (euclideanCLM F (xTilde - x))) := by
    rw [inner_euclideanCLM_left, hP_symm.eq, ← euclideanCLM_mul_apply,
      inner_euclideanCLM_left, ← euclideanCLM_mul_apply, hPf2 x u,
      euclideanCLM_mul_apply]
  have hterm2_abs : -inner ℝ θval (euclideanCLM (h x u) (euclideanCLM F (xTilde - x))) ≤
      L₃ * L₄ * ‖(euclideanCLM F) (xTilde - x)‖ := by
    have hcs := neg_le_abs (inner ℝ θval (euclideanCLM (h x u) (euclideanCLM F (xTilde - x))))
    have hcs2 := abs_real_inner_le_norm θval (euclideanCLM (h x u) (euclideanCLM F (xTilde - x)))
    have hn1 := ((euclideanCLM (h x u)).le_opNorm (euclideanCLM F (xTilde - x))).trans
      (mul_le_mul_of_nonneg_right (hhb x u) (norm_nonneg _))
    have hn2 := mul_le_mul hθb hn1 (norm_nonneg _) hL₃
    linarith
  rw [hterm1, hterm2]
  have hdiff : -2 * β * ‖(euclideanCLM F) (xTilde - x)‖ -
      2 * inner ℝ θval (euclideanCLM (h x u) (euclideanCLM F (xTilde - x))) ≤
      2 * (L₃ * L₄ - β) * ‖(euclideanCLM F) (xTilde - x)‖ := by linarith
  exact hdiff.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))


/-- Eigenvalue-rate exponential state error bound for the constant-gain sliding mode observer
under set-valued monotonicity of `𝓕`, uniform bound `‖euclideanCLM (h z w)‖ ≤ L₄`, reduced LMI
`γ = L₁`, and `L₃ * L₄ < β` (`[NeZero n]`). -/
theorem constGainObserver_exp_bound {n m p r l : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ L₄ ε β t₀ : ℝ}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hL₄ : 0 < L₄)
    (hh_bdd : ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄)
    (hA4 : IsLureObserverLMIAssump4With A B C F f₂ L₁ ε P L K h)
    (hβ : L₃ * L₄ < β)
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u (lureOutput F x) t₀ xTilde) :
    let hP := hA4.2.1
    ∀ t ≥ t₀,
      ‖xTilde t - x t‖ ≤
        Real.exp (-(ε * (t - t₀)) / (2 * hP.isHermitian.isSymm.maxEigenvalue)) *
          Real.sqrt (inner ℝ (euclideanCLM P (xTilde t₀ - x t₀)) (xTilde t₀ - x t₀) /
            hP.isHermitian.isSymm.minEigenvalue) := by
  intro hP
  obtain ⟨hL₁_pos, _, hf₁_lip, _⟩ := isLureLipschitzAssump2_iff.mp hA2
  obtain ⟨hL₃_pos, hθ_bdd⟩ := isLureUncertaintyAssump3_iff.mp hA3
  obtain ⟨hε, _, hLMI, hBTP, hPf2⟩ := isLureObserverLMIAssump4With_iff.mp hA4
  have hP_symm := hP.isHermitian.isSymm
  have hL₄_nn : 0 ≤ L₄ := hL₄.le
  refine sqrt_lyapunov_exp_bound hP hε (e := fun t ↦ xTilde t - x t) ?_ ?_
  · intro T hT
    obtain ⟨vx, hvx, hrep_x, _⟩ := (isLurePlantSolFrom_iff.mp hx).2 T hT
    obtain ⟨vxT, hvxT, hrep_xT, _⟩ := (isLureConstGainObserverSolFrom_iff.mp hxT).2 T hT
    exact (error_isAC_and_lyapunov_sub hP_symm hT.le hvx hrep_x hvxT hrep_xT).2.2.1
  · intro T hT
    obtain ⟨vx, hvx, hrep_x, hae_x⟩ := (isLurePlantSolFrom_iff.mp hx).2 T hT
    obtain ⟨vxT, hvxT, hrep_xT, hae_xT⟩ := (isLureConstGainObserverSolFrom_iff.mp hxT).2 T hT
    obtain ⟨_, _, _, hderiv⟩ :=
      error_isAC_and_lyapunov_sub hP_symm hT.le hvx hrep_x hvxT hrep_xT
    filter_upwards [hae_x, hae_xT, hderiv] with t htx htxT hdt
    obtain ⟨ω, hω, hvx_eq⟩ := (mem_lurePlantField_iff.mp htx)
    obtain ⟨ωT, hωT, η, hη, hvxT_eq⟩ := (mem_lureConstGainObserverField_iff.mp htxT)
    have hey_eq :
        (euclideanCLM F) (xTilde t) - lureOutput F x t = euclideanCLM F (xTilde t - x t) := by
      rw [lureOutput_apply, map_sub]
    rw [hey_eq] at hωT hη hvxT_eq
    have hve_eq : vxT t - vx t =
        euclideanCLM (A - L * F) (xTilde t - x t) + euclideanCLM B (ωT - ω) +
          (f₁ (xTilde t) (u t) - f₁ (x t) (u t)) -
          β • euclideanCLM (P⁻¹ * Fᵀ) η - (euclideanCLM (f₂ (x t) (u t))) (θ t (x t) (u t)) := by
      rw [hvxT_eq, hvx_eq]
      simp only [euclideanCLM_sub, euclideanCLM_mul, sub_apply,
        ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hpass := inner_pb_sub_nonpos_of_isSetMonotone hF1 hP_symm hBTP hω hωT
    have hlmi := lmi_quadratic_bound hP_symm hLMI (xTilde t - x t)
    have hf1 := two_inner_sub_f1_le hf₁_lip P hP_symm (x t) (xTilde t) (u t)
    have hf2 := two_inner_sgn_sub_f2_le_const hP hPf2 hh_bdd (hθ_bdd t (x t) (u t)) hβ.le
      hL₃_pos.le (x t) (xTilde t) (u t) hη
    have hpos_beta : 0 < β := lt_of_le_of_lt (mul_nonneg hL₃_pos.le hL₄_nn) hβ
    rw [hdt.deriv, hve_eq]
    have hlin :
        inner ℝ (euclideanCLM P
          (euclideanCLM (A - L * F) (xTilde t - x t) + euclideanCLM B (ωT - ω) +
            (f₁ (xTilde t) (u t) - f₁ (x t) (u t)) -
            β • euclideanCLM (P⁻¹ * Fᵀ) η -
            (euclideanCLM (f₂ (x t) (u t))) (θ t (x t) (u t)))) (xTilde t - x t) =
          inner ℝ (euclideanCLM P (euclideanCLM (A - L * F) (xTilde t - x t))) (xTilde t - x t) +
          inner ℝ (euclideanCLM P (euclideanCLM B (ωT - ω))) (xTilde t - x t) +
          inner ℝ (euclideanCLM P (f₁ (xTilde t) (u t) - f₁ (x t) (u t))) (xTilde t - x t) -
          β * inner ℝ (euclideanCLM P (euclideanCLM (P⁻¹ * Fᵀ) η)) (xTilde t - x t) -
          inner ℝ (euclideanCLM P ((euclideanCLM (f₂ (x t) (u t))) (θ t (x t) (u t))))
            (xTilde t - x t) := by
      simp only [map_sub, map_add, map_smul, inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [hlin]
    linarith [hpos_beta]


/-- Global exponential state convergence of the constant-gain sliding mode observer assuming
only set-valued monotonicity of `𝓕` (Remark 3(ii)). -/
theorem constGainObserver_exp_converges_of_isSetMonotone {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ L₄ ε β t₀ : ℝ}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hL₄ : 0 < L₄)
    (hh_bdd : ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄)
    (hA4 : IsLureObserverLMIAssump4With A B C F f₂ L₁ ε P L K h)
    (hβ : L₃ * L₄ < β)
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u (lureOutput F x) t₀ xTilde) :
    ∃ C₀ ≥ 0, ∃ rate > 0,
      (∀ t ≥ t₀, ‖xTilde t - x t‖ ≤ C₀ * Real.exp (-rate * (t - t₀))) ∧
      Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : ∀ t, xTilde t - x t = 0 := fun t ↦ Subsingleton.elim _ 0
    refine ⟨0, le_rfl, 1, zero_lt_one, fun t _ ↦ by simp [hzero t], ?_⟩
    simp [hzero]
  · have : NeZero n := ⟨hn⟩
    have hP := hA4.2.1
    have hε := hA4.1
    have hmax := hP.maxEigenvalue_pos
    let C₀ : ℝ := Real.sqrt (inner ℝ (euclideanCLM P (xTilde t₀ - x t₀)) (xTilde t₀ - x t₀) /
      hP.isHermitian.isSymm.minEigenvalue)
    let rate : ℝ := ε / (2 * hP.isHermitian.isSymm.maxEigenvalue)
    have hbound : ∀ t ≥ t₀, ‖xTilde t - x t‖ ≤ C₀ * Real.exp (-rate * (t - t₀)) := fun t ht ↦ by
      have hb := constGainObserver_exp_bound hF1 hA2 hA3 hL₄ hh_bdd hA4 hβ hx hxT t ht
      have harg : -(ε * (t - t₀)) / (2 * hP.isHermitian.isSymm.maxEigenvalue) =
          -rate * (t - t₀) := by
        dsimp only [rate]; ring
      rw [harg] at hb
      linarith
    have htend : Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) := by
      have hexp_lim : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-rate * (t - t₀))) atTop (𝓝 0) := by
        have harg_lim : Tendsto (fun t : ℝ ↦ -rate * (t - t₀)) atTop atBot :=
          (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg
            (neg_lt_zero.mpr (by positivity : 0 < rate))
        have hcomp : Tendsto (fun t : ℝ ↦ Real.exp (-rate * (t - t₀))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp harg_lim
        simpa only [mul_zero] using hcomp.const_mul C₀
      refine squeeze_zero_norm' ?_ hexp_lim
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact hbound t ht
    exact ⟨C₀, Real.sqrt_nonneg _, rate, by positivity, hbound, htend⟩

/-- Global exponential state convergence of the constant-gain sliding mode observer under
bounded `h`, reduced LMI parameter `γ = L₁`, and `L₃ * L₄ < β`. -/
theorem constGainObserver_exp_converges {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ L₄ ε β t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hL₄ : 0 < L₄)
    (hh_bdd : ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄)
    (hA4 : IsLureObserverLMIAssump4With A B C F f₂ L₁ ε P L K h)
    (hβ : L₃ * L₄ < β)
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u (lureOutput F x) t₀ xTilde) :
    ∃ C₀ ≥ 0, ∃ rate > 0,
      (∀ t ≥ t₀, ‖xTilde t - x t‖ ≤ C₀ * Real.exp (-rate * (t - t₀))) ∧
      Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) :=
  constGainObserver_exp_converges_of_isSetMonotone hA1.isSetMonotone hA2 hA3 hL₄ hh_bdd hA4 hβ
    hx hxT


/-- Quantitative finite-time output-error settling bound for the constant-gain sliding mode
observer: under `[NeZero n] [NeZero p]`, set-valued monotonicity of `𝓕`, full row rank of `F`,
and `range B ⊆ range (P⁻¹ Fᵀ)`, the output error `F xTilde t - F x t` vanishes identically at
or before the explicit settling horizon `t₁ + 2 * √W₁ / κ`. -/
theorem constGainObserver_output_error_finite_time_bound {n m p r l : ℕ} [NeZero n] [NeZero p]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ L₄ ε β t₀ : ℝ}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hL₄ : 0 < L₄)
    (hh_bdd : ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄)
    (hA4 : IsLureObserverLMIAssump4With A B C F f₂ L₁ ε P L K h)
    (hβ : L₃ * L₄ < β)
    (hF : F.HasFullRowRank)
    (hB_range : Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ)))
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u (lureOutput F x) t₀ xTilde) :
    let hP := hA4.2.1
    let M_y := (F * P⁻¹ * Fᵀ)⁻¹
    let hMy : M_y.PosDef := (hF.posDef_mul_inv_mul_transpose hP).inv
    let σ := β - L₃ * L₄
    let κ := σ / Real.sqrt (2 * hMy.isHermitian.isSymm.maxEigenvalue)
    let V₀ := inner ℝ (euclideanCLM P (xTilde t₀ - x t₀)) (xTilde t₀ - x t₀)
    let t₁ := t₀ + max 0 ((2 * hP.isHermitian.isSymm.maxEigenvalue / ε) *
      Real.log (2 * ‖euclideanCLM (M_y * F)‖ * (‖euclideanCLM (A - L * F)‖ + L₁) / σ *
        Real.sqrt (V₀ / hP.isHermitian.isSymm.minEigenvalue)))
    let W₁ := (1 / 2 : ℝ) * inner ℝ (euclideanCLM M_y (euclideanCLM F (xTilde t₁ - x t₁)))
      (euclideanCLM F (xTilde t₁ - x t₁))
    ∃ tf ∈ Set.Icc t₁ (t₁ + 2 * Real.sqrt W₁ / κ),
      ∀ t ≥ tf, lureOutput F xTilde t - lureOutput F x t = 0 := by
  intro hP M_y hMy σ κ V₀ t₁ W₁
  obtain ⟨hL₁_pos, _, hf₁_lip, _⟩ := isLureLipschitzAssump2_iff.mp hA2
  obtain ⟨hL₃_pos, hθ_bdd⟩ := isLureUncertaintyAssump3_iff.mp hA3
  obtain ⟨hε, _, _, hBTP, hPf2⟩ := isLureObserverLMIAssump4With_iff.mp hA4
  have hP_symm := hP.isHermitian.isSymm
  have hMy_symm := hMy.isHermitian.isSymm
  have hMy_min_pos : 0 < hMy_symm.minEigenvalue := hMy.isSymm_minEigenvalue_pos
  have hMy_max_pos : 0 < hMy_symm.maxEigenvalue := hMy.maxEigenvalue_pos
  have hσ_pos : 0 < σ := sub_pos.mpr hβ
  have hκ_pos : 0 < κ := by positivity
  let S : Matrix (Fin p) (Fin p) ℝ := F * P⁻¹ * Fᵀ
  have hS : S.PosDef := hF.posDef_mul_inv_mul_transpose hP
  have hMy_mul_S : M_y * S = 1 :=
    Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS.isUnit)
  have hMy_inv_S : S * M_y = 1 :=
    Matrix.mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hS.isUnit)
  have hproj := transpose_mul_inv_mul_transpose_mul_mul_eq hF hP hB_range
  have ht₁_ge : t₀ ≤ t₁ := le_add_of_nonneg_right (le_max_left _ _)
  let ey : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ (euclideanCLM F) (xTilde t - x t)
  let W : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * inner ℝ (euclideanCLM M_y (ey t)) (ey t)
  have hW_nn : ∀ t ≥ t₁, 0 ≤ W t := fun t _ ↦ by
    have hlow := minEigenvalue_mul_norm_sq_le_inner hMy_symm (ey t)
    dsimp only [W]
    nlinarith [mul_nonneg hMy_min_pos.le (sq_nonneg ‖ey t‖)]
  have hW_ac_and_deriv : ∀ T > t₁, IsAbsolutelyContinuousOn W t₁ T ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc t₁ T)), deriv W t ≤ -κ * Real.sqrt (W t) := by
    intro T hT
    have ht₀T : t₀ < T := ht₁_ge.trans_lt hT
    obtain ⟨vx, hvx, hrep_x, hae_x⟩ := (isLurePlantSolFrom_iff.mp hx).2 T ht₀T
    obtain ⟨vxT, hvxT, hrep_xT, hae_xT⟩ := hxT.2 T ht₀T
    obtain ⟨hve, hrep_e, _, hderiv_e⟩ :=
      error_isAC_and_lyapunov_sub hP_symm ht₀T.le hvx hrep_x hvxT hrep_xT
    let vey : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ (euclideanCLM F) (vxT t - vx t)
    have hvey_int : IntervalIntegrable vey volume t₁ T := by
      have hsub_int : IntervalIntegrable (fun t ↦ vxT t - vx t) volume t₁ T :=
        hve.mono_set (by
          rw [uIcc_of_le hT.le, uIcc_of_le ht₀T.le]; exact Set.Icc_subset_Icc_left ht₁_ge)
      exact ⟨(euclideanCLM F).integrable_comp hsub_int.1,
        (euclideanCLM F).integrable_comp hsub_int.2⟩
    have hrep_ey : ∀ t ∈ Set.Icc t₁ T, ey t = ey t₁ + ∫ s in t₁..t, vey s := fun t ht ↦ by
      have hsub1 : Set.uIcc t₀ t ⊆ Set.uIcc t₀ T := by
        rw [uIcc_of_le (ht₁_ge.trans ht.1), uIcc_of_le ht₀T.le]
        exact Set.Icc_subset_Icc_right ht.2
      have hsub2 : Set.uIcc t₀ t₁ ⊆ Set.uIcc t₀ T := by
        rw [uIcc_of_le ht₁_ge, uIcc_of_le ht₀T.le]
        exact Set.Icc_subset_Icc_right hT.le
      have hsub1t : Set.uIcc t₁ t ⊆ Set.uIcc t₀ T := by
        rw [uIcc_of_le ht.1, uIcc_of_le ht₀T.le]
        exact Set.Icc_subset_Icc ht₁_ge ht.2
      have h1 := hrep_e t ⟨ht₁_ge.trans ht.1, ht.2⟩
      have h2 := hrep_e t₁ ⟨ht₁_ge, hT.le⟩
      have hsplit : ∫ s in t₀..t, (vxT s - vx s) =
          (∫ s in t₀..t₁, (vxT s - vx s)) + ∫ s in t₁..t, (vxT s - vx s) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hve.mono_set hsub2) (hve.mono_set hsub1t)).symm
      have he_sub : xTilde t - x t = (xTilde t₁ - x t₁) + ∫ s in t₁..t, (vxT s - vx s) := by
        change (fun s ↦ xTilde s - x s) t = (fun s ↦ xTilde s - x s) t₁ +
          ∫ s in t₁..t, (vxT s - vx s)
        rw [h1, h2, hsplit]; abel
      dsimp only [ey, vey]
      rw [he_sub, map_add, (euclideanCLM F).intervalIntegral_comp_comm (hve.mono_set hsub1t)]
    obtain ⟨hAC_half, _⟩ := symm_bilinear_sub_eq_intervalIntegral (matrixBilinearForm M_y)
      (matrixBilinearForm_symm hMy_symm) hT.le hvey_int hrep_ey
    have hW_ac : IsAbsolutelyContinuousOn W t₁ T := by
      simpa only [W, matrixBilinearForm_apply] using hAC_half
    have hderiv_W : ∀ᵐ t ∂(volume.restrict (Set.Icc t₁ T)),
        HasDerivAt W (inner ℝ (euclideanCLM M_y (vey t)) (ey t)) t := by
      filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hvey_int hrep_ey] with t hdt
      have hp : HasDerivAt (fun s ↦ (matrixBilinearForm M_y) (ey s) (ey s))
          ((matrixBilinearForm M_y) (vey t) (ey t) + (matrixBilinearForm M_y) (ey t) (vey t)) t :=
        ((matrixBilinearForm M_y).hasFDerivAt.comp_hasDerivAt t hdt).clm_apply hdt
      have hp2 : HasDerivAt (fun s ↦ inner ℝ (euclideanCLM M_y (ey s)) (ey s))
          (2 * inner ℝ (euclideanCLM M_y (vey t)) (ey t)) t := by
        simpa only [matrixBilinearForm_apply, matrixBilinearForm_symm hMy_symm (ey t) (vey t),
          two_mul] using hp
      simpa only [W, one_div, mul_assoc, inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        hp2.const_mul (1 / 2 : ℝ)
    have hsub_meas : Set.Icc t₁ T ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_left ht₁_ge
    have hae_x_sub := ae_restrict_of_ae_restrict_of_subset hsub_meas hae_x
    have hae_xT_sub := ae_restrict_of_ae_restrict_of_subset hsub_meas hae_xT
    refine ⟨hW_ac, ?_⟩
    filter_upwards [hae_x_sub, hae_xT_sub, hderiv_W, ae_restrict_mem measurableSet_Icc]
      with t htx htxT hdt htmem
    obtain ⟨ω, hω, hvx_eq⟩ := (mem_lurePlantField_iff.mp htx)
    obtain ⟨ωT, hωT, η, hη, hvxT_eq⟩ := (mem_lureConstGainObserverField_iff.mp htxT)
    have hey_eq : (euclideanCLM F) (xTilde t) - lureOutput F x t = ey t := by
      dsimp only [ey]; rw [lureOutput_apply, map_sub]
    rw [hey_eq] at hωT hη hvxT_eq
    have hvey_eq : vey t =
        euclideanCLM F (euclideanCLM (A - L * F) (xTilde t - x t) +
          (f₁ (xTilde t) (u t) - f₁ (x t) (u t))) +
          euclideanCLM (F * B) (ωT - ω) -
          β • euclideanCLM S η - (euclideanCLM (F * f₂ (x t) (u t))) (θ t (x t) (u t)) := by
      dsimp only [vey, S]
      rw [hvxT_eq, hvx_eq, ← hey_eq]
      simp only [euclideanCLM_sub, euclideanCLM_mul, sub_apply,
        ContinuousLinearMap.comp_apply, map_sub, map_add, map_smul, lureOutput_apply]
      abel
    have hdrift_norm :
        ‖(euclideanCLM (M_y * F)) (euclideanCLM (A - L * F) (xTilde t - x t) +
          (f₁ (xTilde t) (u t) - f₁ (x t) (u t)))‖ ≤ σ / 2 := by
      have h1 := (euclideanCLM (M_y * F)).le_opNorm
        (euclideanCLM (A - L * F) (xTilde t - x t) + (f₁ (xTilde t) (u t) - f₁ (x t) (u t)))
      have h2 := norm_add_le (euclideanCLM (A - L * F) (xTilde t - x t))
        (f₁ (xTilde t) (u t) - f₁ (x t) (u t))
      have h3 := (euclideanCLM (A - L * F)).le_opNorm (xTilde t - x t)
      have h4 := hf₁_lip (xTilde t) (x t) (u t)
      have het : ‖xTilde t - x t‖ ≤
          Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue)) *
            Real.sqrt (V₀ / hP_symm.minEigenvalue) := by
        exact constGainObserver_exp_bound hF1 hA2 hA3 hL₄ hh_bdd
          hA4 hβ hx hxT t (ht₁_ge.trans htmem.1)
      have hcoeff : ‖euclideanCLM (M_y * F)‖ * (‖euclideanCLM (A - L * F)‖ + L₁) *
          Real.sqrt (V₀ / hP_symm.minEigenvalue) *
          Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue)) ≤ σ / 2 := by
        let Q : ℝ := 2 * ‖euclideanCLM (M_y * F)‖ * (‖euclideanCLM (A - L * F)‖ + L₁) / σ *
          Real.sqrt (V₀ / hP_symm.minEigenvalue)
        have hQ_nn : 0 ≤ Q := by positivity
        by_cases hQ_le : Q ≤ 1
        · have hmaxP_pos : 0 < hP_symm.maxEigenvalue := hP.maxEigenvalue_pos
          have hexp_le_one : Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have h1t : 0 ≤ t - t₀ := sub_nonneg.mpr (ht₁_ge.trans htmem.1)
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hε.le h1t))
              (by positivity)
          have hQ_mul : Q * (σ / 2) ≤ 1 * (σ / 2) :=
            mul_le_mul_of_nonneg_right hQ_le (by positivity)
          have hQ_eq : Q * (σ / 2) = ‖euclideanCLM (M_y * F)‖ *
              (‖euclideanCLM (A - L * F)‖ + L₁) * Real.sqrt (V₀ / hP_symm.minEigenvalue) := by
            dsimp only [Q]; field_simp [hσ_pos.ne']
          have hle1 : ‖euclideanCLM (M_y * F)‖ * (‖euclideanCLM (A - L * F)‖ + L₁) *
              Real.sqrt (V₀ / hP_symm.minEigenvalue) ≤ σ / 2 := by linarith
          calc ‖euclideanCLM (M_y * F)‖ * (‖euclideanCLM (A - L * F)‖ + L₁) *
                Real.sqrt (V₀ / hP_symm.minEigenvalue) *
                Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue))
              ≤ (σ / 2) * 1 := mul_le_mul hle1 hexp_le_one (Real.exp_nonneg _) (by positivity)
            _ = σ / 2 := mul_one _
        · push Not at hQ_le
          have hQ_pos : 0 < Q := zero_lt_one.trans hQ_le
          have hlog_pos : 0 < Real.log Q := Real.log_pos hQ_le
          have hmaxP_pos : 0 < hP_symm.maxEigenvalue := hP.maxEigenvalue_pos
          have ht_ge_log : (2 * hP_symm.maxEigenvalue / ε) * Real.log Q ≤ t - t₀ := by
            have ht1_le : t₀ + (2 * hP_symm.maxEigenvalue / ε) * Real.log Q ≤ t₁ := by
              dsimp only [t₁, Q]
              linarith [le_max_right (0 : ℝ) ((2 * hP_symm.maxEigenvalue / ε) * Real.log Q)]
            linarith [htmem.1]
          have hexp_bound : Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue)) ≤ Q⁻¹ := by
            have hQ_inv : Real.exp (-Real.log Q) = Q⁻¹ := by
              rw [Real.exp_neg, Real.exp_log hQ_pos]
            rw [← hQ_inv, Real.exp_le_exp]
            have hmul : Real.log Q ≤ (ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue) := by
              calc Real.log Q = (ε / (2 * hP_symm.maxEigenvalue)) *
                    ((2 * hP_symm.maxEigenvalue / ε) * Real.log Q) := by
                      field_simp [hε.ne', hmaxP_pos.ne']
                _ ≤ (ε / (2 * hP_symm.maxEigenvalue)) * (t - t₀) :=
                      mul_le_mul_of_nonneg_left ht_ge_log (by positivity)
                _ = (ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue) := by ring
            rw [neg_div]
            linarith
          have hQ_eq : ‖euclideanCLM (M_y * F)‖ * (‖euclideanCLM (A - L * F)‖ + L₁) *
              Real.sqrt (V₀ / hP_symm.minEigenvalue) = Q * (σ / 2) := by
            dsimp only [Q]; field_simp [hσ_pos.ne']
          calc ‖euclideanCLM (M_y * F)‖ * (‖euclideanCLM (A - L * F)‖ + L₁) *
                Real.sqrt (V₀ / hP_symm.minEigenvalue) *
                Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue))
              = (Q * (σ / 2)) * Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue)) := by
                  rw [hQ_eq]
            _ ≤ (Q * (σ / 2)) * Q⁻¹ := mul_le_mul_of_nonneg_left hexp_bound (by positivity)
            _ = σ / 2 := by field_simp [hQ_pos.ne']
      calc ‖(euclideanCLM (M_y * F)) (euclideanCLM (A - L * F) (xTilde t - x t) +
              (f₁ (xTilde t) (u t) - f₁ (x t) (u t)))‖
          ≤ ‖euclideanCLM (M_y * F)‖ * ‖(euclideanCLM (A - L * F)) (xTilde t - x t) +
              (f₁ (xTilde t) (u t) - f₁ (x t) (u t))‖ := h1
        _ ≤ ‖euclideanCLM (M_y * F)‖ *
              ((‖euclideanCLM (A - L * F)‖ + L₁) * ‖xTilde t - x t‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              linarith
        _ ≤ ‖euclideanCLM (M_y * F)‖ * ((‖euclideanCLM (A - L * F)‖ + L₁) *
              (Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue)) *
                Real.sqrt (V₀ / hP_symm.minEigenvalue))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left het (by positivity)) (norm_nonneg _)
        _ = ‖euclideanCLM (M_y * F)‖ * (‖euclideanCLM (A - L * F)‖ + L₁) *
              Real.sqrt (V₀ / hP_symm.minEigenvalue) *
              Real.exp (-(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue)) := by ring
        _ ≤ σ / 2 := hcoeff
    have hdrift_inner :
        inner ℝ (euclideanCLM M_y (euclideanCLM F (euclideanCLM (A - L * F) (xTilde t - x t) +
          (f₁ (xTilde t) (u t) - f₁ (x t) (u t))))) (ey t) ≤ (σ / 2) * ‖ey t‖ := by
      rw [← euclideanCLM_mul_apply]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdrift_norm (norm_nonneg _))
    have hpass_ey : inner ℝ (euclideanCLM M_y (euclideanCLM (F * B) (ωT - ω))) (ey t) ≤ 0 := by
      have heq : inner ℝ (euclideanCLM M_y (euclideanCLM (F * B) (ωT - ω))) (ey t) =
          inner ℝ (euclideanCLM P (euclideanCLM B (ωT - ω))) (xTilde t - x t) := by
        dsimp only [ey]
        rw [← euclideanCLM_mul_apply, inner_euclideanCLM_right,
          ← euclideanCLM_mul_apply, ← euclideanCLM_mul_apply, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, hproj, euclideanCLM_mul_apply]
      rw [heq]
      exact inner_pb_sub_nonpos_of_isSetMonotone hF1 hP_symm hBTP hω hωT
    have hsgn_ey : inner ℝ (euclideanCLM M_y (β • euclideanCLM S η)) (ey t) = β * ‖ey t‖ := by
      rw [map_smul, real_inner_smul_left, ← euclideanCLM_mul_apply, hMy_mul_S,
        euclideanCLM_one, ContinuousLinearMap.id_apply, real_inner_comm]
      rw [inner_of_mem_unitBallSgn hη]
    have hf2_ey : -inner ℝ (euclideanCLM M_y (euclideanCLM (F * f₂ (x t) (u t)) (θ t (x t) (u t))))
        (ey t) ≤ L₃ * L₄ * ‖ey t‖ := by
      have hf2_eq : M_y * (F * f₂ (x t) (u t)) = (h (x t) (u t))ᵀ := by
        have h1 : f₂ (x t) (u t) = P⁻¹ * Fᵀ * (h (x t) (u t))ᵀ := by
          have ht := congrArg Matrix.transpose (hPf2 (x t) (u t))
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            hP_symm.eq] at ht
          have hP_inv : P⁻¹ * P = 1 :=
            Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
          calc f₂ (x t) (u t) = (P⁻¹ * P) * f₂ (x t) (u t) := by rw [hP_inv, Matrix.one_mul]
            _ = P⁻¹ * (P * f₂ (x t) (u t)) := Matrix.mul_assoc _ _ _
            _ = P⁻¹ * Fᵀ * (h (x t) (u t))ᵀ := by rw [ht, ← Matrix.mul_assoc]
        calc M_y * (F * f₂ (x t) (u t))
            = M_y * (F * (P⁻¹ * Fᵀ * (h (x t) (u t))ᵀ)) := by rw [h1]
          _ = (M_y * S) * (h (x t) (u t))ᵀ := by dsimp only [S]; simp only [Matrix.mul_assoc]
          _ = (h (x t) (u t))ᵀ := by rw [hMy_mul_S, Matrix.one_mul]
      rw [← euclideanCLM_mul_apply, hf2_eq, inner_euclideanCLM_left,
        Matrix.transpose_transpose]
      have hcs := neg_le_abs
        (inner ℝ (θ t (x t) (u t)) ((euclideanCLM (h (x t) (u t))) (ey t)))
      have hcs2 := abs_real_inner_le_norm (θ t (x t) (u t)) ((euclideanCLM (h (x t) (u t))) (ey t))
      have hn1 := ((euclideanCLM (h (x t) (u t))).le_opNorm (ey t)).trans
        (mul_le_mul_of_nonneg_right (hh_bdd (x t) (u t)) (norm_nonneg _))
      have hn2 := mul_le_mul (hθ_bdd t (x t) (u t)) hn1 (norm_nonneg _) hL₃_pos.le
      linarith
    have hW_deriv_le : deriv W t ≤ -(σ / 2) * ‖ey t‖ := by
      rw [hdt.deriv, hvey_eq]
      have hlin1 :
          inner ℝ (euclideanCLM M_y
            (euclideanCLM F (euclideanCLM (A - L * F) (xTilde t - x t) +
              (f₁ (xTilde t) (u t) - f₁ (x t) (u t))) +
              euclideanCLM (F * B) (ωT - ω) -
              β • euclideanCLM S η - (euclideanCLM (F * f₂ (x t) (u t))) (θ t (x t) (u t))))
            (ey t) =
            inner ℝ (euclideanCLM M_y (euclideanCLM F (euclideanCLM (A - L * F) (xTilde t - x t) +
              (f₁ (xTilde t) (u t) - f₁ (x t) (u t))))) (ey t) +
            inner ℝ (euclideanCLM M_y (euclideanCLM (F * B) (ωT - ω))) (ey t) -
            inner ℝ (euclideanCLM M_y (β • euclideanCLM S η)) (ey t) -
            inner ℝ (euclideanCLM M_y ((euclideanCLM (F * f₂ (x t) (u t))) (θ t (x t) (u t))))
              (ey t) := by
        simp only [map_sub, map_add, inner_sub_left, inner_add_left]
      rw [hlin1, hsgn_ey]
      dsimp only [σ]
      linarith
    have hW_ray := inner_le_maxEigenvalue_mul_norm_sq hMy_symm (ey t)
    have hW_sqrt : Real.sqrt (W t) ≤ Real.sqrt (hMy_symm.maxEigenvalue / 2) * ‖ey t‖ := by
      have hle : W t ≤ (hMy_symm.maxEigenvalue / 2) * ‖ey t‖ ^ 2 := by
        dsimp only [W]; linarith
      calc Real.sqrt (W t)
          ≤ Real.sqrt ((hMy_symm.maxEigenvalue / 2) * ‖ey t‖ ^ 2) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (hMy_symm.maxEigenvalue / 2) * Real.sqrt (‖ey t‖ ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (hMy_symm.maxEigenvalue / 2) * ‖ey t‖ := by
            rw [Real.sqrt_sq (norm_nonneg _)]
    have hκ_mul : κ * Real.sqrt (W t) ≤ (σ / 2) * ‖ey t‖ := by
      have hκ_eq : κ * Real.sqrt (hMy_symm.maxEigenvalue / 2) = σ / 2 := by
        dsimp only [κ]
        have hsqrt_prod : Real.sqrt (2 * hMy_symm.maxEigenvalue) *
            Real.sqrt (hMy_symm.maxEigenvalue / 2) = hMy_symm.maxEigenvalue := by
          rw [← Real.sqrt_mul (by positivity),
            show 2 * hMy_symm.maxEigenvalue * (hMy_symm.maxEigenvalue / 2) =
              hMy_symm.maxEigenvalue ^ 2 by ring,
            Real.sqrt_sq hMy_max_pos.le]
        have hdenom : 0 < Real.sqrt (2 * hMy_symm.maxEigenvalue) := by positivity
        calc (σ / Real.sqrt (2 * hMy_symm.maxEigenvalue)) * Real.sqrt (hMy_symm.maxEigenvalue / 2)
            = σ * (Real.sqrt (hMy_symm.maxEigenvalue / 2) /
                Real.sqrt (2 * hMy_symm.maxEigenvalue)) := by ring
          _ = σ * ((Real.sqrt (hMy_symm.maxEigenvalue / 2) *
                Real.sqrt (2 * hMy_symm.maxEigenvalue)) /
                (Real.sqrt (2 * hMy_symm.maxEigenvalue) *
                  Real.sqrt (2 * hMy_symm.maxEigenvalue))) := by
              rw [mul_div_mul_right _ _ hdenom.ne']
          _ = σ * (hMy_symm.maxEigenvalue / (2 * hMy_symm.maxEigenvalue)) := by
              rw [mul_comm (Real.sqrt (hMy_symm.maxEigenvalue / 2)), hsqrt_prod,
                Real.mul_self_sqrt (by positivity)]
          _ = σ / 2 := by field_simp [hMy_max_pos.ne']
      calc κ * Real.sqrt (W t)
          ≤ κ * (Real.sqrt (hMy_symm.maxEigenvalue / 2) * ‖ey t‖) :=
            mul_le_mul_of_nonneg_left hW_sqrt hκ_pos.le
        _ = (κ * Real.sqrt (hMy_symm.maxEigenvalue / 2)) * ‖ey t‖ := by ring
        _ = (σ / 2) * ‖ey t‖ := by rw [hκ_eq]
    linarith
  obtain ⟨tf, htf_mem, hW_zero, _⟩ :=
    exists_hitting_time_eq_zero_of_ae_deriv_le_neg_mul_sqrt hκ_pos hW_nn
      (fun T hT ↦ (hW_ac_and_deriv T hT).1) (fun T hT ↦ (hW_ac_and_deriv T hT).2)
  refine ⟨tf, htf_mem, fun t ht ↦ ?_⟩
  have hWt : W t = 0 := hW_zero t ht
  have hlow := minEigenvalue_mul_norm_sq_le_inner hMy_symm (ey t)
  have hnorm_sq : ‖ey t‖ ^ 2 ≤ 0 := by
    have hnn : 0 ≤ hMy_symm.minEigenvalue * ‖ey t‖ ^ 2 :=
      mul_nonneg hMy_min_pos.le (sq_nonneg _)
    have hle : hMy_symm.minEigenvalue * ‖ey t‖ ^ 2 ≤ 0 := by
      have : inner ℝ (euclideanCLM M_y (ey t)) (ey t) = 0 := by dsimp only [W] at hWt; linarith
      linarith
    nlinarith [sq_nonneg ‖ey t‖]
  have hey0 : ey t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))
  simpa only [ey, lureOutput_apply, map_sub] using hey0


/-- Combined exponential state convergence and finite-time output-error vanishing for the
constant-gain sliding mode observer assuming only set-valued monotonicity of `𝓕` (Remark 3(ii)),
full row rank of `F`, and `range B ⊆ range (P⁻¹ Fᵀ)`. -/
theorem constGainObserver_output_error_finite_time_of_isSetMonotone {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ L₄ ε β t₀ : ℝ}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hL₄ : 0 < L₄)
    (hh_bdd : ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄)
    (hA4 : IsLureObserverLMIAssump4With A B C F f₂ L₁ ε P L K h)
    (hβ : L₃ * L₄ < β)
    (hF : F.HasFullRowRank)
    (hB_range : Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ)))
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u (lureOutput F x) t₀ xTilde) :
    (∃ C₀ ≥ 0, ∃ rate > 0,
      (∀ t ≥ t₀, ‖xTilde t - x t‖ ≤ C₀ * Real.exp (-rate * (t - t₀))) ∧
      Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0)) ∧
      ∃ tf ≥ t₀, ∀ t ≥ tf, lureOutput F xTilde t - lureOutput F x t = 0 := by
  refine ⟨constGainObserver_exp_converges_of_isSetMonotone hF1 hA2 hA3 hL₄ hh_bdd hA4 hβ
    hx hxT, ?_⟩
  by_cases hp : p = 0
  · subst hp
    exact ⟨t₀, le_rfl, fun t _ ↦ Subsingleton.elim _ 0⟩
  · have hn : n ≠ 0 := by
      intro hn0
      have hcard := card_le_of_hasFullRowRank hF
      simp only [Fintype.card_fin] at hcard
      omega
    have : NeZero n := ⟨hn⟩
    have : NeZero p := ⟨hp⟩
    obtain ⟨tf, htf_mem, hzero⟩ := constGainObserver_output_error_finite_time_bound
      hF1 hA2 hA3 hL₄ hh_bdd hA4 hβ hF hB_range hx hxT
    exact ⟨tf, (le_add_of_nonneg_right (le_max_left 0 _)).trans htf_mem.1, hzero⟩

/-- Combined exponential state convergence and finite-time output-error vanishing for the
constant-gain sliding mode observer under full row rank of `F` and
`range B ⊆ range (P⁻¹ Fᵀ)`. -/
theorem constGainObserver_output_error_finite_time {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ L₄ ε β t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hL₄ : 0 < L₄)
    (hh_bdd : ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄)
    (hA4 : IsLureObserverLMIAssump4With A B C F f₂ L₁ ε P L K h)
    (hβ : L₃ * L₄ < β)
    (hF : F.HasFullRowRank)
    (hB_range : Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ)))
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u (lureOutput F x) t₀ xTilde) :
    (∃ C₀ ≥ 0, ∃ rate > 0,
      (∀ t ≥ t₀, ‖xTilde t - x t‖ ≤ C₀ * Real.exp (-rate * (t - t₀))) ∧
      Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0)) ∧
      ∃ tf ≥ t₀, ∀ t ≥ tf, lureOutput F xTilde t - lureOutput F x t = 0 :=
  constGainObserver_output_error_finite_time_of_isSetMonotone hA1.isSetMonotone hA2 hA3 hL₄ hh_bdd
    hA4 hβ hF hB_range hx hxT

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the constant-gain
sliding mode observer: exhibits set-valued `𝓕 = euclideanSetValuedSgn`, full-row-rank `F` with
`range B ⊆ range (P⁻¹ Fᵀ)`, matrices and nonlinearities satisfying Assumptions 1–4 with reduced
LMI parameter `γ = L₁` and `L₃ * L₄ < β`, and global plant and observer trajectories `x, xTilde`
from `0` with `lureOutput F xTilde 0 ≠ lureOutput F x 0` and finite-time output error settling. -/
theorem exists_constGainObserver_finite_time_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (F : Matrix (Fin 1) (Fin 2) ℝ)
      (P : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 2) (Fin 1) ℝ)
      (K : Matrix (Fin 1) (Fin 1) ℝ)
      (𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 1) ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (L₁ L₂ L₃ L₄ ε β : ℝ)
      (x xTilde : ℝ → EuclideanSpace ℝ (Fin 2)),
      𝓕 = euclideanSetValuedSgn ∧
      F.HasFullRowRank ∧
      Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ)) ∧
      IsLureFeedbackAssump1 𝓕 ∧
      IsLureLipschitzAssump2 f₁ f₂ L₁ L₂ ∧
      IsLureUncertaintyAssump3 θ L₃ ∧
      (0 < L₄ ∧ ∀ z w, ‖euclideanCLM (h z w)‖ ≤ L₄) ∧
      IsLureObserverLMIAssump4With A B C F f₂ L₁ ε P L K h ∧
      L₃ * L₄ < β ∧
      IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ 0 x ∧
      IsLureConstGainObserverSolFrom A B C F P L K 𝓕 f₁ β u (lureOutput F x) 0 xTilde ∧
      lureOutput F xTilde 0 ≠ lureOutput F x 0 ∧
      ∃ tf ≥ 0, ∀ t ≥ tf, lureOutput F xTilde t - lureOutput F x t = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 1) ℝ := 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let 𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := euclideanSetValuedSgn
  let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ x
  let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ _ ↦ Matrix.of ![![1], ![0]]
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 1
  let θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let xTilde₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hF : F.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i; fin_cases i
    simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hB_range : Set.range (euclideanCLM B) ⊆ Set.range (euclideanCLM (P⁻¹ * Fᵀ)) := by
    have hPFT : P⁻¹ * Fᵀ = B := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, P, F]
    rw [hPFT]
  have hA1 : IsLureFeedbackAssump1 𝓕 := by
    rw [isLureFeedbackAssump1_iff_isSetMonotone_and_isMarchaudMap]
    refine ⟨fun x₁ x₂ u₁ u₂ hu₁ hu₂ ↦ ?_, isMarchaudMap_euclideanSetValuedSgn⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    obtain ⟨hu₁_le, _⟩ := mem_setValuedSgn_iff.mp (hu₁ i)
    obtain ⟨hu₂_le, _⟩ := mem_setValuedSgn_iff.mp (hu₂ i)
    have h1 : x₁ i * u₂ i ≤ |x₁ i| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hu₂_le (abs_nonneg (x₁ i))).trans_eq (mul_one _))
    have h2 : x₂ i * u₁ i ≤ |x₂ i| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hu₁_le (abs_nonneg (x₂ i))).trans_eq (mul_one _))
    change 0 ≤ (u₁ i - u₂ i) * (x₁ i - x₂ i)
    nlinarith
  have hF_bdd : ∀ z, ∀ w ∈ 𝓕 z, ‖w‖ ≤ 1 := fun z w hw ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    exact (mem_setValuedSgn_iff.mp (hw 0)).1
  have hA2 : IsLureLipschitzAssump2 f₁ f₂ 1 1 := isLureLipschitzAssump2_iff.mpr
    ⟨zero_lt_one, zero_lt_one, fun _ _ _ ↦ by simp [f₁], fun _ _ _ ↦ by simp [f₂]⟩
  have hA3 : IsLureUncertaintyAssump3 θ 1 :=
    isLureUncertaintyAssump3_iff.mpr ⟨zero_lt_one, fun _ _ _ ↦ by simp [θ]⟩
  have hh_bdd : (0 : ℝ) < 1 ∧ ∀ z w, ‖euclideanCLM (h z w)‖ ≤ 1 :=
    ⟨zero_lt_one, fun _ _ ↦ by
      simp only [h, euclideanCLM_one]
      exact ContinuousLinearMap.norm_id_le⟩
  have hLMI :
      P * (A - L * F) + (A - L * F)ᵀ * P + (1 : ℝ) • P ^ 2 + (1 : ℝ) • 1 + (1 : ℝ) • 1 ≤ 0 := by
    have hEq :
        P * (A - L * F) + (A - L * F)ᵀ * P + (1 : ℝ) • P ^ 2 + (1 : ℝ) • 1 + (1 : ℝ) • 1 =
          -((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, P, L, F] <;> norm_num
    rw [hEq, Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
  have hBTP : Bᵀ * P = C - K * F := by
    ext i j; fin_cases i; fin_cases j <;> simp [B, P, C, K, F]
  have hf2P : ∀ z w, (f₂ z w)ᵀ * P = h z w * F := fun _ _ ↦ by
    ext i j; fin_cases i; fin_cases j <;> simp [f₂, P, h, F]
  have hA4 : IsLureObserverLMIAssump4With A B C F f₂ 1 1 P L K h :=
    isLureObserverLMIAssump4With_iff.mpr ⟨zero_lt_one, Matrix.PosDef.one, hLMI, hBTP, hf2P⟩
  obtain ⟨x, hx0, hx⟩ := exists_isLurePlantSolFrom_of_bdd hA1 ⟨1, zero_le_one, hF_bdd⟩
    continuous_fst continuous_const hA2 hA3 continuous_const continuousOn_const x₀
  have hy_cont : ContinuousOn (lureOutput F x) (Set.Ici 0) :=
    ((euclideanCLM F).continuous.comp_continuousOn (isLurePlantSolFrom_iff.mp hx).1).congr
      fun t _ ↦ lureOutput_apply F x t
  obtain ⟨xTilde, hxT0, hxT⟩ := exists_isLureConstGainObserverSolFrom hA1
    ⟨1, zero_le_one, 0, le_rfl, fun z w hw ↦ by simpa using hF_bdd z w hw⟩
    continuous_fst hA2 continuousOn_const hy_cont xTilde₀
  have hy_ne : lureOutput F xTilde 0 ≠ lureOutput F x 0 := by
    intro heq
    rw [lureOutput_apply, lureOutput_apply, hx0, hxT0] at heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simp [F, x₀, xTilde₀] at h0
  obtain ⟨_, htf⟩ := constGainObserver_output_error_finite_time hA1 hA2 hA3 zero_lt_one hh_bdd.2
    hA4 (by norm_num : (1 : ℝ) * 1 < 2) hF hB_range hx hxT
  exact ⟨A, B, C, F, P, L, K, 𝓕, f₁, f₂, h, θ, u, 1, 1, 1, 1, 1, 2, x, xTilde,
    rfl, hF, hB_range, hA1, hA2, hA3, hh_bdd, hA4, by norm_num, hx, hxT, hy_ne, htf⟩

end Theorem4

end Papers.arxiv_2303_18052
