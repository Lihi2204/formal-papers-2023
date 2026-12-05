module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.LogSobolev.Interchange

/-!
# Interchange Process Dirichlet Form and Modified Logarithmic Sobolev Inequality

This module formalizes the preliminaries of Section 1.2 of Bartłomiej Polaczyk,
*Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), under standard Lean axioms.
The interchange generator, symmetric Dirichlet form, and modified logarithmic Sobolev inequality
are imported from `PaperLib.Probability.LogSobolev.Interchange` and instantiated in
`namespace Papers.arxiv_2301_03096`:

1. **Interchange process generator and Dirichlet form**: `interchangeGenerator` and
   `interchangeDirichletForm` on `Equiv.Perm (Fin n)` equipped with
   `Equiv.Perm.uniformMeasure (Fin n)`, together with the positive-part reversibility identity for
   monotone transformations.
2. **Modified logarithmic Sobolev inequality (Gao–Quastel / Bobkov–Tetali)**:
   `((n : ℝ) - 1)⁻¹ * (Equiv.Perm.uniformMeasure (Fin n)).entropy f ≤
     interchangeDirichletForm f (fun σ ↦ Real.log (f σ))`
   for `2 ≤ n` and every strictly positive observable `f : Equiv.Perm (Fin n) → ℝ`.
3. **Exponential-tilt mLS inequality**:
   `(Equiv.Perm.uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
     (l / (n : ℝ)) * ∫ σ, Real.exp (l * g σ) * ∑ i, ∑ j,
       max (1 - Real.exp (-l * (g σ - g (σ * Equiv.swap i j)))) 0 *
         max (g σ - g (σ * Equiv.swap i j)) 0 ∂Equiv.Perm.uniformMeasure (Fin n)`
   for all `1 ≤ n`, `g : Equiv.Perm (Fin n) → ℝ`, and `0 ≤ l`.

## Main declarations

* `Papers.arxiv_2301_03096.interchangeGenerator`,
  `Papers.arxiv_2301_03096.interchangeDirichletForm`: generator and symmetric Dirichlet form of
  the discrete interchange process on `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2301_03096.inv_sub_one_mul_entropy_le_interchangeDirichletForm`: modified
  logarithmic Sobolev inequality with constant `ρ₀ = 1 / (n - 1)` for `2 ≤ n`.
* `Papers.arxiv_2301_03096.entropy_exp_le_interchange_posPart`: exponential-tilt modified
  log-Sobolev inequality for all `1 ≤ n` and `0 ≤ l`.

## Source correspondence

* `sampling.tex`, Section 1.2 (lines 93–145) and Section 2
  (lines 179–187):
  - Interchange generator $L$ (lines 96–104) ↔ `Papers.arxiv_2301_03096.interchangeGenerator`.
  - Dirichlet form $\mathcal{E}(f, g)$ and positive-part formula (lines 110–134) ↔
    `Papers.arxiv_2301_03096.interchangeDirichletForm`,
    `Papers.arxiv_2301_03096.interchangeDirichletForm_eq_posPart_of_antitone`.
  - Modified log-Sobolev inequality (Eq. (1.1), lines 136–144) ↔
    `Papers.arxiv_2301_03096.inv_sub_one_mul_entropy_le_interchangeDirichletForm`.
  - Exponential-tilt mLS specialization (lines 180–187) ↔
    `Papers.arxiv_2301_03096.entropy_exp_le_interchange_posPart`.
-/

@[expose] public section

open MeasureTheory Equiv

namespace Papers.arxiv_2301_03096

/-- Generator of the discrete interchange process on `Perm (Fin n)`:
`(L f)(σ) = (n * (n - 1))⁻¹ * ∑ i, ∑ j, (f (σ * swap i j) - f σ)`. -/
noncomputable def interchangeGenerator {n : ℕ} (f : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) : ℝ :=
  Equiv.Perm.interchangeGenerator f σ

/-- Definitional unfolding of `interchangeGenerator`. -/
theorem interchangeGenerator_def {n : ℕ} (f : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) :
    interchangeGenerator f σ =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (f (σ * Equiv.swap i j) - f σ) :=
  Equiv.Perm.interchangeGenerator_def f σ

/-- Symmetric Dirichlet form of the discrete interchange process on `Perm (Fin n)` with respect to
`Equiv.Perm.uniformMeasure (Fin n)`. -/
noncomputable def interchangeDirichletForm {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) : ℝ :=
  Equiv.Perm.interchangeDirichletForm f g

/-- Definitional unfolding of `interchangeDirichletForm`. -/
theorem interchangeDirichletForm_def {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f g =
      (2 * ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n,
            (f (σ * Equiv.swap i j) - f σ) * (g (σ * Equiv.swap i j) - g σ)
          ∂Perm.uniformMeasure (Fin n) :=
  Equiv.Perm.interchangeDirichletForm_def f g

/-- Positive-part reversibility identity for `interchangeDirichletForm` when `f` and `g` share the
same monotonicity (`g σ ≤ g τ → f σ ≤ f τ`). -/
theorem interchangeDirichletForm_eq_posPart_of_antitone {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) (hmono : ∀ σ τ, g σ ≤ g τ → f σ ≤ f τ) :
    interchangeDirichletForm f g =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n,
            max (g (σ * Equiv.swap i j) - g σ) 0 * max (f (σ * Equiv.swap i j) - f σ) 0
          ∂Perm.uniformMeasure (Fin n) :=
  Equiv.Perm.interchangeDirichletForm_eq_posPart_of_antitone f g hmono

/-- **Modified logarithmic Sobolev inequality for the interchange process** (`2 ≤ n`):
for every strictly positive observable `f : Perm (Fin n) → ℝ`,
`((n : ℝ) - 1)⁻¹ * (uniformMeasure (Fin n)).entropy f ≤
  interchangeDirichletForm f (fun σ ↦ Real.log (f σ))`. -/
theorem inv_sub_one_mul_entropy_le_interchangeDirichletForm {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 2 ≤ n) (f : Perm (Fin n) → ℝ) (hf : ∀ σ : Perm (Fin n), 0 < f σ) :
    ((n : ℝ) - 1)⁻¹ * (Perm.uniformMeasure (Fin n)).entropy f ≤
      interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) :=
  Equiv.Perm.inv_sub_one_mul_entropy_le_interchangeDirichletForm hn f hf

/-- **Exponential-tilt modified log-Sobolev inequality** for the interchange process (`1 ≤ n`,
`0 ≤ l`):
`(uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
  (l / (n : ℝ)) * ∫ σ, Real.exp (l * g σ) * ∑ i, ∑ j,
    max (1 - Real.exp (-l * (g σ - g (σ * Equiv.swap i j)))) 0 *
      max (g σ - g (σ * Equiv.swap i j)) 0 ∂uniformMeasure (Fin n)`. -/
theorem entropy_exp_le_interchange_posPart {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 1 ≤ n) (g : Perm (Fin n) → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (Perm.uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
      (l / (n : ℝ)) *
        ∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (g σ - g (σ * Equiv.swap i j)))) 0 *
                max (g σ - g (σ * Equiv.swap i j)) 0
          ∂Perm.uniformMeasure (Fin n) :=
  Equiv.Perm.entropy_exp_le_interchange_posPart hn g hl

end Papers.arxiv_2301_03096
