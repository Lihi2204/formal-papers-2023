module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, Miguel A. Lejeune,
   "Risk-Adaptive Local Decision Rules", arXiv:2310.09844, https://arxiv.org/abs/2310.09844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09844.Defs

/-!
# Training Problems `(TP)`, `(TP)^ν`, and Superquantile Reformulation `(TP-super)`

This module formalizes the training problem formulations for *Risk-Adaptive Local Decision Rules*
(`arXiv:2310.09844`, Royset and Lejeune, `RoysetLejeune_decisionrules_revision2a.tex`, submitted
2023-10-15): the general training problem $\mathrm{(TP)}$, the regularized continuous-rule training
problem $\mathrm{(TP)}^\nu$ on compact parameter subsets $\Xi$ together with its extended-real
objective functional $\phi$ and $\tau$-minimizers, and the affine superquantile reformulation
$\mathrm{(TP\text{-}super)}$.

## Main declarations

- `Papers.arxiv_2310_09844.IsTpFeasible`, `Papers.arxiv_2310_09844.tpObj`,
  `Papers.arxiv_2310_09844.IsTpMinimizer`: general training problem $\mathrm{(TP)}$ over
  decision rules on $\mathbb{R}^r$.
- `Papers.arxiv_2310_09844.tpContObj`, `Papers.arxiv_2310_09844.IsTpContFeasible`,
  `Papers.arxiv_2310_09844.tpContPhi`, `Papers.arxiv_2310_09844.tpContMinVal`,
  `Papers.arxiv_2310_09844.IsTpContTauMinimizer`: training problems $\mathrm{(TP)}^\nu$ over
  continuous decision rules on a subset $\Xi \subseteq \mathbb{R}^r$.
- `Papers.arxiv_2310_09844.tpSuperObj`, `Papers.arxiv_2310_09844.IsTpSuperFeasible`:
  objective and feasibility predicate for the superquantile reformulation
  $\mathrm{(TP\text{-}super)}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_09844

/-! ### Training problems `(TP)` and `(TP)^ν` -/

section TrainingProblems

variable {Ω : Type*} {r n m q : ℕ}

/-- Feasibility in the training problem `(TP)`: `(F, G) ∈ Fset × Gset`,
`R k (ψ k (ξ, F(ξ), H(G(ξ)))) ≤ 0` for all `k : Fin q`, `(F(ξ(ω)), H(G(ξ(ω)))) ∈ C`, and
`G(ξ(ω)) ∈ D_ε(δ)` for all `ω ∈ Ω`. -/
def IsTpFeasible
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R : Fin q → (Ω → ℝ) → EReal)
    (Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)))
    (Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)))
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε : ℝ) (δ : EReal)
    (F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)) : Prop :=
  F ∈ Fset ∧ G ∈ Gset ∧
    (∀ k : Fin q,
      R k (fun ω ↦ ψ k (ξ ω, F (ξ ω), heaviside (G (ξ ω)))) ≤ 0) ∧
    (∀ ω : Ω, (F (ξ ω), heaviside (G (ξ ω))) ∈ C) ∧
    (∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δ)

/-- Unfolding formula for `IsTpFeasible`. -/
lemma isTpFeasible_def
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R : Fin q → (Ω → ℝ) → EReal)
    (Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)))
    (Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)))
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε : ℝ) (δ : EReal)
    (F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)) :
    IsTpFeasible C ψ R Fset Gset ξ ε δ F G =
      (F ∈ Fset ∧ G ∈ Gset ∧
        (∀ k : Fin q,
          R k (fun ω ↦ ψ k (ξ ω, F (ξ ω), heaviside (G (ξ ω)))) ≤ 0) ∧
        (∀ ω : Ω, (F (ξ ω), heaviside (G (ξ ω))) ∈ C) ∧
        (∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δ)) :=
  rfl

/-- Logical characterization of `IsTpFeasible`. -/
@[simp, grind =]
lemma isTpFeasible_iff
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R : Fin q → (Ω → ℝ) → EReal}
    {Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))}
    {Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m))}
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} {δ : EReal}
    {F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)} :
    IsTpFeasible C ψ R Fset Gset ξ ε δ F G ↔
      F ∈ Fset ∧ G ∈ Gset ∧
        (∀ k : Fin q,
          R k (fun ω ↦ ψ k (ξ ω, F (ξ ω), heaviside (G (ξ ω)))) ≤ 0) ∧
        (∀ ω : Ω, (F (ξ ω), heaviside (G (ξ ω))) ∈ C) ∧
        (∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δ) :=
  Iff.rfl

/-- Objective value `R₀(ψ₀(ξ, F(ξ), H(G(ξ))))` of the training problem `(TP)`. -/
def tpObj
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → EReal)
    (ξ : Ω → EuclideanSpace ℝ (Fin r))
    (F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)) : EReal :=
  R₀ (fun ω ↦ ψ₀ (ξ ω, F (ξ ω), heaviside (G (ξ ω))))

/-- Unfolding formula for `tpObj`. -/
lemma tpObj_def
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → EReal)
    (ξ : Ω → EuclideanSpace ℝ (Fin r))
    (F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)) :
    tpObj ψ₀ R₀ ξ F G = R₀ (fun ω ↦ ψ₀ (ξ ω, F (ξ ω), heaviside (G (ξ ω)))) :=
  rfl

/-- Evaluation formula for `tpObj`. -/
@[simp, grind =]
lemma tpObj_apply
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → EReal)
    (ξ : Ω → EuclideanSpace ℝ (Fin r))
    (F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)) :
    tpObj ψ₀ R₀ ξ F G = R₀ (fun ω ↦ ψ₀ (ξ ω, F (ξ ω), heaviside (G (ξ ω)))) :=
  rfl

/-- Minimizer predicate for the training problem `(TP)`. -/
def IsTpMinimizer
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → EReal) (R : Fin q → (Ω → ℝ) → EReal)
    (Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)))
    (Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)))
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε : ℝ) (δ : EReal)
    (F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsTpFeasible C ψ R Fset Gset ξ ε δ F G ∧
    ∀ F' G', IsTpFeasible C ψ R Fset Gset ξ ε δ F' G' →
      tpObj ψ₀ R₀ ξ F G ≤ tpObj ψ₀ R₀ ξ F' G'

/-- Unfolding formula for `IsTpMinimizer`. -/
lemma isTpMinimizer_def
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → EReal) (R : Fin q → (Ω → ℝ) → EReal)
    (Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)))
    (Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)))
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε : ℝ) (δ : EReal)
    (F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)) :
    IsTpMinimizer C ψ₀ ψ R₀ R Fset Gset ξ ε δ F G =
      (IsTpFeasible C ψ R Fset Gset ξ ε δ F G ∧
        ∀ F' G', IsTpFeasible C ψ R Fset Gset ξ ε δ F' G' →
          tpObj ψ₀ R₀ ξ F G ≤ tpObj ψ₀ R₀ ξ F' G') :=
  rfl

/-- Equivalence characterization of `IsTpMinimizer`. -/
@[simp, grind =]
lemma isTpMinimizer_iff
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → EReal} {R : Fin q → (Ω → ℝ) → EReal}
    {Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))}
    {Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m))}
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} {δ : EReal}
    {F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)} :
    IsTpMinimizer C ψ₀ ψ R₀ R Fset Gset ξ ε δ F G ↔
      IsTpFeasible C ψ R Fset Gset ξ ε δ F G ∧
        ∀ F' G', IsTpFeasible C ψ R Fset Gset ξ ε δ F' G' →
          tpObj ψ₀ R₀ ξ F G ≤ tpObj ψ₀ R₀ ξ F' G' :=
  Iff.rfl

/-- Real-valued regularized objective `R₀(ψ₀(ξ, F(ξ), H(G(ξ)))) + h(F, G)` for continuous
decision rules `(F, G)` on `Ξ`. -/
def tpContObj {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → ℝ)
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξ : Ω → ↥Ξ)
    (F : C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (G : C(↥Ξ, EuclideanSpace ℝ (Fin m))) : ℝ :=
  R₀ (fun ω ↦ ψ₀ ((ξ ω : EuclideanSpace ℝ (Fin r)), F (ξ ω), heaviside (G (ξ ω)))) +
    h (F, G)

/-- Unfolding formula for `tpContObj`. -/
lemma tpContObj_def {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → ℝ)
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξ : Ω → ↥Ξ)
    (F : C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (G : C(↥Ξ, EuclideanSpace ℝ (Fin m))) :
    tpContObj ψ₀ R₀ h ξ F G =
      R₀ (fun ω ↦ ψ₀ ((ξ ω : EuclideanSpace ℝ (Fin r)), F (ξ ω), heaviside (G (ξ ω)))) +
        h (F, G) :=
  rfl

/-- Evaluation formula for `tpContObj`. -/
@[simp, grind =]
lemma tpContObj_apply {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → ℝ)
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξ : Ω → ↥Ξ)
    (F : C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (G : C(↥Ξ, EuclideanSpace ℝ (Fin m))) :
    tpContObj ψ₀ R₀ h ξ F G =
      R₀ (fun ω ↦ ψ₀ ((ξ ω : EuclideanSpace ℝ (Fin r)), F (ξ ω), heaviside (G (ξ ω)))) +
        h (F, G) :=
  rfl

/-- Feasibility in the continuous-rule training problem `(TP)^ν` on `Ξ`. -/
def IsTpContFeasible {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R : Fin q → (Ω → ℝ) → ℝ)
    (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
    (ξ : Ω → ↥Ξ) (ε : ℝ) (δ : EReal)
    (F : C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (G : C(↥Ξ, EuclideanSpace ℝ (Fin m))) : Prop :=
  F ∈ Fset ∧ G ∈ Gset ∧
    (∀ k : Fin q,
      R k (fun ω ↦ ψ k ((ξ ω : EuclideanSpace ℝ (Fin r)), F (ξ ω), heaviside (G (ξ ω)))) ≤ 0) ∧
    (∀ ω : Ω, (F (ξ ω), heaviside (G (ξ ω))) ∈ C) ∧
    (∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δ)

/-- Unfolding formula for `IsTpContFeasible`. -/
lemma isTpContFeasible_def {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R : Fin q → (Ω → ℝ) → ℝ)
    (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
    (ξ : Ω → ↥Ξ) (ε : ℝ) (δ : EReal)
    (F : C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (G : C(↥Ξ, EuclideanSpace ℝ (Fin m))) :
    IsTpContFeasible C ψ R Fset Gset ξ ε δ F G =
      (F ∈ Fset ∧ G ∈ Gset ∧
        (∀ k : Fin q,
          R k (fun ω ↦
            ψ k ((ξ ω : EuclideanSpace ℝ (Fin r)), F (ξ ω), heaviside (G (ξ ω)))) ≤ 0) ∧
        (∀ ω : Ω, (F (ξ ω), heaviside (G (ξ ω))) ∈ C) ∧
        (∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δ)) :=
  rfl

/-- Equivalence characterization of `IsTpContFeasible`. -/
@[simp, grind =]
lemma isTpContFeasible_iff {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R : Fin q → (Ω → ℝ) → ℝ}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal}
    {F : C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {G : C(↥Ξ, EuclideanSpace ℝ (Fin m))} :
    IsTpContFeasible C ψ R Fset Gset ξ ε δ F G ↔
      F ∈ Fset ∧ G ∈ Gset ∧
        (∀ k : Fin q,
          R k (fun ω ↦
            ψ k ((ξ ω : EuclideanSpace ℝ (Fin r)), F (ξ ω), heaviside (G (ξ ω)))) ≤ 0) ∧
        (∀ ω : Ω, (F (ξ ω), heaviside (G (ξ ω))) ∈ C) ∧
        (∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δ) :=
  Iff.rfl

/-- When `q = 0`, `IsTpContFeasible` omits the risk constraints. -/
lemma isTpContFeasible_finZero_iff {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal}
    {F : C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {G : C(↥Ξ, EuclideanSpace ℝ (Fin m))} :
    IsTpContFeasible C
      (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin r) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
      (Fin.elim0 : Fin 0 → (Ω → ℝ) → ℝ) Fset Gset ξ ε δ F G ↔
      F ∈ Fset ∧ G ∈ Gset ∧ (∀ ω : Ω, (F (ξ ω), heaviside (G (ξ ω))) ∈ C) ∧
        (∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δ) := by
  simp only [isTpContFeasible_iff, Fin.forall_fin_zero, true_and]

/-- Extended-real objective functional `ϕ` of `(TP)^ν` on `C(Ξ, ℝ^n) × C(Ξ, ℝ^m)`, taking value
`tpContObj` on feasible pairs and `⊤` outside the feasible region. -/
def tpContPhi {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → ℝ) (R : Fin q → (Ω → ℝ) → ℝ)
    (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξ : Ω → ↥Ξ) (ε : ℝ) (δ : EReal)
    (FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))) : EReal := by
  classical
  exact if IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2
    then (tpContObj ψ₀ R₀ h ξ FG.1 FG.2 : EReal) else ⊤

/-- Evaluation of `tpContPhi` on a feasible pair `(F, G)`. -/
lemma tpContPhi_of_feasible
    {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal}
    {FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hfeas : IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2) :
    tpContPhi C ψ₀ ψ R₀ R Fset Gset h ξ ε δ FG =
      (tpContObj ψ₀ R₀ h ξ FG.1 FG.2 : EReal) := by
  classical
  simp only [tpContPhi, hfeas, ↓reduceIte]

/-- Evaluation of `tpContPhi` on an infeasible pair `(F, G)`. -/
lemma tpContPhi_of_not_feasible {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal}
    {FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hnfeas : ¬ IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2) :
    tpContPhi C ψ₀ ψ R₀ R Fset Gset h ξ ε δ FG = ⊤ := by
  classical
  simp only [tpContPhi, hnfeas, ↓reduceIte]

/-- Finiteness characterization of `tpContPhi`. -/
lemma tpContPhi_lt_top_iff {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal}
    {FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))} :
    tpContPhi C ψ₀ ψ R₀ R Fset Gset h ξ ε δ FG < ⊤ ↔
      IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2 := by
  by_cases hfeas : IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2
  · rw [tpContPhi_of_feasible hfeas]
    exact iff_of_true (EReal.coe_lt_top _) hfeas
  · rw [tpContPhi_of_not_feasible hfeas]
    exact iff_of_false (lt_irrefl ⊤) hfeas

/-- Minimum value `m^ν` of `(TP)^ν` in `EReal`. -/
def tpContMinVal {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → ℝ) (R : Fin q → (Ω → ℝ) → ℝ)
    (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξ : Ω → ↥Ξ) (ε : ℝ) (δ : EReal) : EReal :=
  ⨅ FG, tpContPhi C ψ₀ ψ R₀ R Fset Gset h ξ ε δ FG

/-- Unfolding formula for `tpContMinVal`. -/
lemma tpContMinVal_def {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → ℝ) (R : Fin q → (Ω → ℝ) → ℝ)
    (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξ : Ω → ↥Ξ) (ε : ℝ) (δ : EReal) :
    tpContMinVal C ψ₀ ψ R₀ R Fset Gset h ξ ε δ =
      ⨅ FG, tpContPhi C ψ₀ ψ R₀ R Fset Gset h ξ ε δ FG :=
  rfl

/-- Any feasible pair `(F, G)` bounds `tpContMinVal` from above. -/
lemma tpContMinVal_le_of_feasible {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal}
    {F : C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {G : C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hfeas : IsTpContFeasible C ψ R Fset Gset ξ ε δ F G) :
    tpContMinVal C ψ₀ ψ R₀ R Fset Gset h ξ ε δ ≤ (tpContObj ψ₀ R₀ h ξ F G : EReal) :=
  (iInf_le _ (F, G)).trans_eq (tpContPhi_of_feasible hfeas)

/-- Lower bound characterization for `tpContMinVal`. -/
lemma le_tpContMinVal_iff {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal} {a : EReal} :
    a ≤ tpContMinVal C ψ₀ ψ R₀ R Fset Gset h ξ ε δ ↔
      ∀ F G, IsTpContFeasible C ψ R Fset Gset ξ ε δ F G →
        a ≤ (tpContObj ψ₀ R₀ h ξ F G : EReal) := by
  rw [tpContMinVal_def, le_iInf_iff]
  constructor
  · intro H F G hFG
    have h1 := H (F, G)
    rwa [tpContPhi_of_feasible (FG := (F, G)) hFG] at h1
  · intro H FG
    by_cases hFG : IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2
    · rw [tpContPhi_of_feasible hFG]
      exact H FG.1 FG.2 hFG
    · rw [tpContPhi_of_not_feasible hFG]
      exact le_top

/-- `τ`-minimizer membership for `(TP)^ν`. -/
def IsTpContTauMinimizer {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → ℝ) (R : Fin q → (Ω → ℝ) → ℝ)
    (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξ : Ω → ↥Ξ) (ε : ℝ) (δ : EReal) (τ : ℝ)
    (FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))) : Prop :=
  IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2 ∧
    (tpContObj ψ₀ R₀ h ξ FG.1 FG.2 : EReal) ≤
      tpContMinVal C ψ₀ ψ R₀ R Fset Gset h ξ ε δ + (τ : EReal)

/-- Unfolding formula for `IsTpContTauMinimizer`. -/
lemma isTpContTauMinimizer_def {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → ℝ) (R : Fin q → (Ω → ℝ) → ℝ)
    (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n)))
    (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
    (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
    (ξ : Ω → ↥Ξ) (ε : ℝ) (δ : EReal) (τ : ℝ)
    (FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))) :
    IsTpContTauMinimizer C ψ₀ ψ R₀ R Fset Gset h ξ ε δ τ FG =
      (IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2 ∧
        (tpContObj ψ₀ R₀ h ξ FG.1 FG.2 : EReal) ≤
          tpContMinVal C ψ₀ ψ R₀ R Fset Gset h ξ ε δ + (τ : EReal)) :=
  rfl

/-- Equivalence characterization of `IsTpContTauMinimizer`. -/
@[simp, grind =]
lemma isTpContTauMinimizer_iff {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal} {τ : ℝ}
    {FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))} :
    IsTpContTauMinimizer C ψ₀ ψ R₀ R Fset Gset h ξ ε δ τ FG ↔
      IsTpContFeasible C ψ R Fset Gset ξ ε δ FG.1 FG.2 ∧
        (tpContObj ψ₀ R₀ h ξ FG.1 FG.2 : EReal) ≤
          tpContMinVal C ψ₀ ψ R₀ R Fset Gset h ξ ε δ + (τ : EReal) :=
  Iff.rfl

/-- A `τ`-minimizer of `(TP)^ν` guarantees `tpContMinVal + τ < ⊤` and `tpContMinVal ≠ ⊥`. -/
lemma tpContMinVal_add_lt_top_of_tauMinimizer {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R₀ : (Ω → ℝ) → ℝ} {R : Fin q → (Ω → ℝ) → ℝ}
    {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
    {ξ : Ω → ↥Ξ} {ε : ℝ} {δ : EReal} {τ : ℝ}
    {FG : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m))}
    (hmin : IsTpContTauMinimizer C ψ₀ ψ R₀ R Fset Gset h ξ ε δ τ FG) :
    tpContMinVal C ψ₀ ψ R₀ R Fset Gset h ξ ε δ + (τ : EReal) < ⊤ := by
  have h1 := tpContMinVal_le_of_feasible (ψ₀ := ψ₀) (R₀ := R₀) (h := h) hmin.1
  exact EReal.add_lt_top (lt_of_le_of_lt h1 (EReal.coe_lt_top _)).ne (EReal.coe_ne_top τ)

end TrainingProblems

/-! ### Superquantile reformulation `(TP-super)` -/

section SuperquantileReformulation

variable {Ω : Type*} {r n m q : ℕ}

/-- Objective value `z₀ + (1 - α₀)⁻¹ ∑ P(ω) u₀(ω)` of `(TP-super)`. -/
def tpSuperObj [Fintype Ω] (P : Ω → ℝ) (α₀ z₀ : ℝ) (u₀ : Ω → ℝ) : ℝ :=
  z₀ + (1 - α₀)⁻¹ * ∑ ω : Ω, P ω * u₀ ω

/-- Unfolding formula for `tpSuperObj`. -/
lemma tpSuperObj_def [Fintype Ω] (P : Ω → ℝ) (α₀ z₀ : ℝ) (u₀ : Ω → ℝ) :
    tpSuperObj P α₀ z₀ u₀ = z₀ + (1 - α₀)⁻¹ * ∑ ω : Ω, P ω * u₀ ω :=
  rfl

/-- Evaluation formula for `tpSuperObj`. -/
@[simp, grind =]
lemma tpSuperObj_apply [Fintype Ω] (P : Ω → ℝ) (α₀ z₀ : ℝ) (u₀ : Ω → ℝ) :
    tpSuperObj P α₀ z₀ u₀ = z₀ + (1 - α₀)⁻¹ * ∑ ω : Ω, P ω * u₀ ω :=
  rfl

/-- Feasibility predicate for the superquantile reformulation `(TP-super)`
(`\label{subsec:implement}`, lines 217-225). -/
def IsTpSuperFeasible [Fintype Ω]
    (P : Ω → ℝ) (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin m) (Fin r) ℝ × EuclideanSpace ℝ (Fin m)))
    (α : Fin q → ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε δ : ℝ)
    (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin m) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (z₀ : ℝ) (z : Fin q → ℝ) (u₀ : Ω → ℝ) (u : Fin q → Ω → ℝ)
    (y : Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  (A, a, B, b) ∈ S ∧
    (∀ k : Fin q, z k + (1 - α k)⁻¹ * ∑ ω : Ω, P ω * u k ω ≤ 0) ∧
    (∀ ω : Ω, ψ₀ (ξ ω, affineRule A a (ξ ω), y ω) - z₀ ≤ u₀ ω) ∧
    (∀ k : Fin q, ∀ ω : Ω, ψ k (ξ ω, affineRule A a (ξ ω), y ω) - z k ≤ u k ω) ∧
    (∀ ω : Ω, (affineRule A a (ξ ω), y ω) ∈ C) ∧
    (∀ ω : Ω, ∀ i : Fin m,
      -δ + (δ + ε) * y ω i ≤ inner ℝ (WithLp.toLp 2 (B i)) (ξ ω) + b i ∧
      inner ℝ (WithLp.toLp 2 (B i)) (ξ ω) + b i ≤ -ε + (δ + ε) * y ω i) ∧
    (∀ ω : Ω, 0 ≤ u₀ ω) ∧
    (∀ k : Fin q, ∀ ω : Ω, 0 ≤ u k ω) ∧
    (∀ ω : Ω, y ω ∈ binaryVecSet m)

/-- Unfolding formula for `IsTpSuperFeasible`. -/
lemma isTpSuperFeasible_def [Fintype Ω]
    (P : Ω → ℝ) (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin m) (Fin r) ℝ × EuclideanSpace ℝ (Fin m)))
    (α : Fin q → ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε δ : ℝ)
    (A : Matrix (Fin n) (Fin r) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin m) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (z₀ : ℝ) (z : Fin q → ℝ) (u₀ : Ω → ℝ) (u : Fin q → Ω → ℝ)
    (y : Ω → EuclideanSpace ℝ (Fin m)) :
    IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ A a B b z₀ z u₀ u y =
      ((A, a, B, b) ∈ S ∧
        (∀ k : Fin q, z k + (1 - α k)⁻¹ * ∑ ω : Ω, P ω * u k ω ≤ 0) ∧
        (∀ ω : Ω, ψ₀ (ξ ω, affineRule A a (ξ ω), y ω) - z₀ ≤ u₀ ω) ∧
        (∀ k : Fin q, ∀ ω : Ω, ψ k (ξ ω, affineRule A a (ξ ω), y ω) - z k ≤ u k ω) ∧
        (∀ ω : Ω, (affineRule A a (ξ ω), y ω) ∈ C) ∧
        (∀ ω : Ω, ∀ i : Fin m,
          -δ + (δ + ε) * y ω i ≤ inner ℝ (WithLp.toLp 2 (B i)) (ξ ω) + b i ∧
          inner ℝ (WithLp.toLp 2 (B i)) (ξ ω) + b i ≤ -ε + (δ + ε) * y ω i) ∧
        (∀ ω : Ω, 0 ≤ u₀ ω) ∧
        (∀ k : Fin q, ∀ ω : Ω, 0 ≤ u k ω) ∧
        (∀ ω : Ω, y ω ∈ binaryVecSet m)) :=
  rfl

/-- Logical characterization of `IsTpSuperFeasible`. -/
@[simp, grind =]
lemma isTpSuperFeasible_iff [Fintype Ω]
    {P : Ω → ℝ} {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin m) (Fin r) ℝ × EuclideanSpace ℝ (Fin m))}
    {α : Fin q → ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin r) ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {B : Matrix (Fin m) (Fin r) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {z₀ : ℝ} {z : Fin q → ℝ} {u₀ : Ω → ℝ} {u : Fin q → Ω → ℝ}
    {y : Ω → EuclideanSpace ℝ (Fin m)} :
    IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ A a B b z₀ z u₀ u y ↔
      (A, a, B, b) ∈ S ∧
        (∀ k : Fin q, z k + (1 - α k)⁻¹ * ∑ ω : Ω, P ω * u k ω ≤ 0) ∧
        (∀ ω : Ω, ψ₀ (ξ ω, affineRule A a (ξ ω), y ω) - z₀ ≤ u₀ ω) ∧
        (∀ k : Fin q, ∀ ω : Ω, ψ k (ξ ω, affineRule A a (ξ ω), y ω) - z k ≤ u k ω) ∧
        (∀ ω : Ω, (affineRule A a (ξ ω), y ω) ∈ C) ∧
        (∀ ω : Ω, ∀ i : Fin m,
          -δ + (δ + ε) * y ω i ≤ inner ℝ (WithLp.toLp 2 (B i)) (ξ ω) + b i ∧
          inner ℝ (WithLp.toLp 2 (B i)) (ξ ω) + b i ≤ -ε + (δ + ε) * y ω i) ∧
        (∀ ω : Ω, 0 ≤ u₀ ω) ∧
        (∀ k : Fin q, ∀ ω : Ω, 0 ≤ u k ω) ∧
        (∀ ω : Ω, y ω ∈ binaryVecSet m) :=
  Iff.rfl

end SuperquantileReformulation

end Papers.arxiv_2310_09844

end
