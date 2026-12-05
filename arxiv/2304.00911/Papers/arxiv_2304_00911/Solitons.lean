module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şenay Bulut, Pınar İnselöz,
   "Para-Sasaki-like Manifolds with Generalized Symmetric Metric Connection", arXiv:2304.00911,
   https://arxiv.org/abs/2304.00911. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00911/README.md.
-/

public import Papers.arxiv_2304_00911.Curvature
public import Papers.arxiv_2304_00911.Operators
public import TauCeti.Geometry.Manifold.Riemannian.Sol.Connection

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Sol.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Para-Einstein-Like Manifolds and Para-Ricci-Like Solitons for `arXiv:2304.00911`

Section 4 results on para-Einstein-like para-Sasaki-like manifolds and para-Ricci-like solitons
with respect to the generalized symmetric metric connection `∇̅ = genSymConnConst S α β`.

## Main declarations

- `IsParaEinsteinLikeFn`, `IsParaEinsteinLike`, `IsEtaEinsteinFn`, `IsEtaEinstein`,
  `IsEinsteinRicciFn`, `IsEinsteinRicci`: para-Einstein-like, `η`-Einstein, and Einstein
  conditions (`main.tex`, eq. `\label{11}`).
- `thm1_paraEinsteinLike_genSymConnConst`: Section 4 Theorem `\label{thm1}`.
- `covLieDerivMetric`, `IsParaRicciLikeSolitonFn`, `IsParaRicciLikeSoliton`,
  `IsEtaRicciSoliton`, `IsRicciSoliton`: para-Ricci-like soliton definitions (`main.tex`,
  eqs. `\label{51}`).
- `thm2_paraRicciLikeSoliton_ξ_genSymConnConst`: Section 4 Theorem `\label{thm2}`.
- `thm3_collinear_coeff_eq_neg`, `thm3_paraRicciLikeSoliton_collinear_repaired`,
  `thm3_literal_counterexample`: collinear-potential `v = k • ξ` Theorem 3 (using
  `ContractedBianchi` to prove `k = -b` when `n > 0`), its repaired formulas valid for all
  `n : ℕ`, and a disproof of the literal `main.tex:443–445` constants on `TauCeti.Sol`.
- `isApapR_solParaSasakianStructure`, `solParaSasakian_isParaEinsteinLike`,
  `solParaSasakian_isParaRicciLikeSoliton_ξ`, `remark_arbitrary_potential_counterexample`:
  soliton properties of `TauCeti.Sol` (`solParaSasakianStructure`) and counterexample to
  preservation under an arbitrary non-collinear potential `v = ξ + ∂_x` (`main.tex:460`).

## Source correspondence

- Section 4 (`main.tex`, `L359–463`): eqs. `\label{11}`, Theorem `\label{thm1}`, Theorem
  `\label{thm2}`, Theorem 3
  (`L438–456`), and Remark (`L460`).

## Formalization Notes

- `main.tex:443–445` (Theorem 3): uses `k = b` instead of `k = -b` (proven via contracted
  second Bianchi) and inherits the missing `k` in `-2β k g(x, φ y)` at `main.tex:453`,
  producing incorrect signs in `(λ, μ, ν)`. Repaired in
  `thm3_paraRicciLikeSoliton_collinear_repaired` and disproved on `TauCeti.Sol` in
  `thm3_literal_counterexample`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Real TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2304_00911

section ParaEinsteinLike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Almost para-Einstein-like condition with parameter functions `a, b, c : M → ℝ`:
`Ric = a g + b g̃ + c (η ⊗ η)`. -/
def IsParaEinsteinLikeFn [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a b c : M → ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    cov.ricciTensor x u v =
      a x * inner ℝ u v + b x * associatedMetric S x u v + c x * (S.η x u * S.η x v)

/-- Unfolding lemma for `IsParaEinsteinLikeFn`. -/
theorem isParaEinsteinLikeFn_def [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a b c : M → ℝ) :
    IsParaEinsteinLikeFn cov S a b c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        cov.ricciTensor x u v =
          a x * inner ℝ u v + b x * associatedMetric S x u v + c x * (S.η x u * S.η x v) := by
  rw [IsParaEinsteinLikeFn]

/-- Characterization of `IsParaEinsteinLikeFn`. -/
@[simp, grind =] theorem isParaEinsteinLikeFn_iff [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a b c : M → ℝ) :
    IsParaEinsteinLikeFn cov S a b c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        cov.ricciTensor x u v =
          a x * inner ℝ u v + b x * associatedMetric S x u v + c x * (S.η x u * S.η x v) :=
  isParaEinsteinLikeFn_def cov S a b c

/-- **Section 4, eq. `\label{11}`**: para-Einstein-like condition with constant parameters
`(a, b, c)`: `Ric = a g + b g̃ + c (η ⊗ η)`. -/
def IsParaEinsteinLike [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a b c : ℝ) : Prop :=
  IsParaEinsteinLikeFn cov S (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c)

/-- Unfolding lemma for `IsParaEinsteinLike`. -/
theorem isParaEinsteinLike_def [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a b c : ℝ) :
    IsParaEinsteinLike cov S a b c ↔
      IsParaEinsteinLikeFn cov S (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) := by
  rw [IsParaEinsteinLike]

/-- Pointwise characterization of `IsParaEinsteinLike`. -/
@[simp, grind =] theorem isParaEinsteinLike_iff [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a b c : ℝ) :
    IsParaEinsteinLike cov S a b c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        cov.ricciTensor x u v =
          a * inner ℝ u v + b * associatedMetric S x u v + c * (S.η x u * S.η x v) := by
  rw [isParaEinsteinLike_def, isParaEinsteinLikeFn_iff]

/-- Almost `η`-Einstein condition (`b = 0` in `IsParaEinsteinLikeFn`). -/
def IsEtaEinsteinFn [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a c : M → ℝ) : Prop :=
  IsParaEinsteinLikeFn cov S a 0 c

/-- Unfolding lemma for `IsEtaEinsteinFn`. -/
theorem isEtaEinsteinFn_iff [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a c : M → ℝ) :
    IsEtaEinsteinFn cov S a c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        cov.ricciTensor x u v = a x * inner ℝ u v + c x * (S.η x u * S.η x v) := by
  simp [IsEtaEinsteinFn]

/-- Constant-parameter `η`-Einstein condition (`b = 0` in `IsParaEinsteinLike`). -/
def IsEtaEinstein [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a c : ℝ) : Prop :=
  IsParaEinsteinLike cov S a 0 c

/-- Pointwise characterization of `IsEtaEinstein`. -/
@[simp, grind =] theorem isEtaEinstein_iff [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a c : ℝ) :
    IsEtaEinstein cov S a c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        cov.ricciTensor x u v = a * inner ℝ u v + c * (S.η x u * S.η x v) := by
  simp [IsEtaEinstein]

/-- Almost Einstein condition (`b = 0, c = 0` in `IsParaEinsteinLikeFn`). -/
def IsEinsteinRicciFn [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a : M → ℝ) : Prop :=
  IsParaEinsteinLikeFn cov S a 0 0

/-- Characterization of `IsEinsteinRicciFn`. -/
theorem isEinsteinRicciFn_iff [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a : M → ℝ) :
    IsEinsteinRicciFn cov S a ↔
      ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = a x * inner ℝ u v := by
  simp [IsEinsteinRicciFn]

/-- Constant-parameter Einstein condition (`b = 0, c = 0` in `IsParaEinsteinLike`). -/
def IsEinsteinRicci [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a : ℝ) : Prop :=
  IsParaEinsteinLike cov S a 0 0

/-- Pointwise characterization of `IsEinsteinRicci`. -/
@[simp, grind =] theorem isEinsteinRicci_iff [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (a : ℝ) :
    IsEinsteinRicci cov S a ↔
      ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = a * inner ℝ u v := by
  simp [IsEinsteinRicci]

/-- **Section 4, Theorem `\label{thm1}`**: if a `(2n + 1)`-dimensional `apapR` para-Sasaki-like
manifold is para-Einstein-like with constants `(a, b, c)` for the Levi-Civita connection `∇`,
then with `∇̅ = genSymConnConst S α β` it is para-Einstein-like with constants `(λ, μ, ν)`. -/
theorem thm1_paraEinsteinLike_genSymConnConst [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S) (h : S.IsParaSasakian)
    {a b c : ℝ} (hPE : IsParaEinsteinLike (leviCivitaConnection I M) S a b c) (α β : ℝ) :
    IsParaEinsteinLike (genSymConnConst S α β) S
      (β ^ 2 - β + (1 - 2 * (halfDim I M : ℝ)) * α ^ 2 + a)
      ((2 - 2 * (halfDim I M : ℝ)) * (α * β - α) + α + b)
      ((2 * (halfDim I M : ℝ) - 1) * α ^ 2 + (2 * (halfDim I M : ℝ) - 2) * α * β +
        (1 - 2 * (halfDim I M : ℝ)) * α + (2 * (halfDim I M : ℝ) + 1) * β - β ^ 2 + c) := by
  rw [isParaEinsteinLike_iff] at hPE ⊢
  intro x u v
  rw [ricciTensor_genSymConnConst hap h α β x u v, hPE x u v, associatedMetric_apply]
  ring

end ParaEinsteinLike

section CovLieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Metric Lie derivative `(ℒ^cov_V g)(u, w) = g(cov_u V, w) + g(u, cov_w V)` with respect
to any connection `cov`. -/
def covLieDerivMetric (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (V : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).lieDerivMetric cov V x

/-- Unfolding lemma for `covLieDerivMetric`. -/
theorem covLieDerivMetric_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (V : Π x : M, TangentSpace I x) (x : M) :
    covLieDerivMetric cov V x =
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).lieDerivMetric cov V x := by
  rw [covLieDerivMetric]

/-- Pointwise evaluation of `covLieDerivMetric`. -/
@[simp] theorem covLieDerivMetric_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (V : Π x : M, TangentSpace I x) (x : M) (u w : TangentSpace I x) :
    covLieDerivMetric cov V x u w = inner ℝ (cov V x u) w + inner ℝ u (cov V x w) := by
  rw [covLieDerivMetric_def, ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]

end CovLieDeriv

section ParaRicciLikeSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Identification of `covLieDerivMetric` for the Levi-Civita connection with
`riemannianLieDerivMetric`. -/
theorem covLieDerivMetric_leviCivita (V : Π x : M, TangentSpace I x) (x : M) :
    covLieDerivMetric (leviCivitaConnection I M) V x = riemannianLieDerivMetric I V x := by
  rw [covLieDerivMetric_def, riemannianLieDerivMetric_def]

/-- Identification of `covLieDerivMetric` for `genSymConn S α β` with `genLieDerivMetric`. -/
theorem covLieDerivMetric_genSymConn (S : AlmostParacontactMetricStructure I M)
    (α β : M → ℝ) (V : Π x : M, TangentSpace I x) (x : M) :
    covLieDerivMetric (genSymConn S α β) V x = genLieDerivMetric S α β V x := by
  rw [covLieDerivMetric_def, genLieDerivMetric_def]

/-- Identification of `covLieDerivMetric` for `genSymConnConst S α β` with
`genLieDerivMetric`. -/
theorem covLieDerivMetric_genSymConnConst (S : AlmostParacontactMetricStructure I M)
    (α β : ℝ) (V : Π x : M, TangentSpace I x) (x : M) :
    covLieDerivMetric (genSymConnConst S α β) V x =
      genLieDerivMetric S (fun _ ↦ α) (fun _ ↦ β) V x := by
  rw [covLieDerivMetric_def, genSymConnConst_def, genLieDerivMetric_def]

/-- Almost para-Ricci-like soliton with potential vector field `v` and parameter functions
`l, m, n : M → ℝ`:
`(1/2) ℒ^cov_v g + Ric^cov + l g + m g̃ + n (η ⊗ η) = 0`. -/
def IsParaRicciLikeSolitonFn [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x)
    (l m n : M → ℝ) : Prop :=
  ∀ (x : M) (u w : TangentSpace I x),
    (1 / 2 : ℝ) * covLieDerivMetric cov v x u w + cov.ricciTensor x u w +
      l x * inner ℝ u w + m x * associatedMetric S x u w +
      n x * (S.η x u * S.η x w) = 0

/-- Unfolding lemma for `IsParaRicciLikeSolitonFn`. -/
theorem isParaRicciLikeSolitonFn_def [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x)
    (l m n : M → ℝ) :
    IsParaRicciLikeSolitonFn cov S v l m n ↔
      ∀ (x : M) (u w : TangentSpace I x),
        (1 / 2 : ℝ) * covLieDerivMetric cov v x u w + cov.ricciTensor x u w +
          l x * inner ℝ u w + m x * associatedMetric S x u w +
          n x * (S.η x u * S.η x w) = 0 := by
  rw [IsParaRicciLikeSolitonFn]

/-- Pointwise characterization of `IsParaRicciLikeSolitonFn`. -/
@[simp, grind =] theorem isParaRicciLikeSolitonFn_iff [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x)
    (l m n : M → ℝ) :
    IsParaRicciLikeSolitonFn cov S v l m n ↔
      ∀ (x : M) (u w : TangentSpace I x),
        (1 / 2 : ℝ) * covLieDerivMetric cov v x u w + cov.ricciTensor x u w +
          l x * inner ℝ u w + m x * associatedMetric S x u w +
          n x * (S.η x u * S.η x w) = 0 :=
  isParaRicciLikeSolitonFn_def cov S v l m n

/-- **Section 4, eqs. `\label{51}` & `\label{53}`**: para-Ricci-like soliton with potential
vector field `v` and constant parameters `(l, m, n)`:
`(1/2) ℒ^cov_v g + Ric^cov + l g + m g̃ + n (η ⊗ η) = 0`. -/
def IsParaRicciLikeSoliton [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x)
    (l m n : ℝ) : Prop :=
  IsParaRicciLikeSolitonFn cov S v (fun _ ↦ l) (fun _ ↦ m) (fun _ ↦ n)

/-- Unfolding lemma for `IsParaRicciLikeSoliton`. -/
theorem isParaRicciLikeSoliton_def [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x)
    (l m n : ℝ) :
    IsParaRicciLikeSoliton cov S v l m n ↔
      IsParaRicciLikeSolitonFn cov S v (fun _ ↦ l) (fun _ ↦ m) (fun _ ↦ n) := by
  rw [IsParaRicciLikeSoliton]

/-- Pointwise characterization of `IsParaRicciLikeSoliton`. -/
@[simp, grind =] theorem isParaRicciLikeSoliton_iff [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x)
    (l m n : ℝ) :
    IsParaRicciLikeSoliton cov S v l m n ↔
      ∀ (x : M) (u w : TangentSpace I x),
        (1 / 2 : ℝ) * covLieDerivMetric cov v x u w + cov.ricciTensor x u w +
          l * inner ℝ u w + m * associatedMetric S x u w + n * (S.η x u * S.η x w) = 0 := by
  rw [isParaRicciLikeSoliton_def, isParaRicciLikeSolitonFn_iff]

/-- Soliton specialization to the Levi-Civita connection (`riemannianLieDerivMetric`). -/
theorem isParaRicciLikeSoliton_leviCivita_iff [T2Space M]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x) (l m n : ℝ) :
    IsParaRicciLikeSoliton (leviCivitaConnection I M) S v l m n ↔
      ∀ (x : M) (u w : TangentSpace I x),
        (1 / 2 : ℝ) * riemannianLieDerivMetric I v x u w +
          (leviCivitaConnection I M).ricciTensor x u w +
          l * inner ℝ u w + m * associatedMetric S x u w + n * (S.η x u * S.η x w) = 0 := by
  simp only [isParaRicciLikeSoliton_iff, covLieDerivMetric_leviCivita]

/-- Soliton specialization to `genSymConnConst S α β` (`genLieDerivMetric`). -/
theorem isParaRicciLikeSoliton_genSymConnConst_iff [T2Space M]
    (S : AlmostParacontactMetricStructure I M) (α β : ℝ)
    (v : Π x : M, TangentSpace I x) (l m n : ℝ) :
    IsParaRicciLikeSoliton (genSymConnConst S α β) S v l m n ↔
      ∀ (x : M) (u w : TangentSpace I x),
        (1 / 2 : ℝ) * genLieDerivMetric S (fun _ ↦ α) (fun _ ↦ β) v x u w +
          (genSymConnConst S α β).ricciTensor x u w +
          l * inner ℝ u w + m * associatedMetric S x u w + n * (S.η x u * S.η x w) = 0 := by
  simp only [isParaRicciLikeSoliton_iff, covLieDerivMetric_genSymConnConst]

/-- `η`-Ricci soliton (`m = 0` in `IsParaRicciLikeSoliton`). -/
def IsEtaRicciSoliton [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x)
    (l n : ℝ) : Prop :=
  IsParaRicciLikeSoliton cov S v l 0 n

/-- Ricci soliton (`m = 0, n = 0` in `IsParaRicciLikeSoliton`). -/
def IsRicciSoliton [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : AlmostParacontactMetricStructure I M) (v : Π x : M, TangentSpace I x)
    (l : ℝ) : Prop :=
  IsParaRicciLikeSoliton cov S v l 0 0

/-- **Section 4, Theorem `\label{thm2}`**: if a `(2n + 1)`-dimensional `apapR` para-Sasaki-like
manifold admits a para-Ricci-like soliton with potential `ξ` and constants `(a, b, c)` for the
Levi-Civita connection `∇`, then with `∇̅ = genSymConnConst S α β` it also admits a
para-Ricci-like soliton with potential `ξ` and constants `(λ, μ, ν)`. -/
theorem thm2_paraRicciLikeSoliton_ξ_genSymConnConst [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S) (h : S.IsParaSasakian)
    {a b c : ℝ} (hS : IsParaRicciLikeSoliton (leviCivitaConnection I M) S S.ξ a b c)
    (α β : ℝ) :
    IsParaRicciLikeSoliton (genSymConnConst S α β) S S.ξ
      ((2 * (halfDim I M : ℝ) - 1) * α ^ 2 - β ^ 2 + α + β + a)
      (2 * ((halfDim I M : ℝ) - 1) * α * β + (1 - 2 * (halfDim I M : ℝ)) * α + β + b)
      (β ^ 2 + (1 - 2 * (halfDim I M : ℝ)) * α ^ 2 +
        (α - α * β) * (2 * (halfDim I M : ℝ) - 2) -
        (2 * (halfDim I M : ℝ) + 2) * β + c) := by
  rw [isParaRicciLikeSoliton_leviCivita_iff] at hS
  rw [isParaRicciLikeSoliton_genSymConnConst_iff]
  intro x u w
  have heq := hS x u w
  rw [genLieDerivMetric_ξ_eq, ricciTensor_genSymConnConst hap h α β x u w,
    S.inner_φ_φ', S.inner_φ_left x u w, associatedMetric_apply]
  rw [associatedMetric_apply] at heq
  linear_combination heq

end ParaRicciLikeSoliton

private theorem finrank_eq_two_mul_halfDim_add_one_of_apapR
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S) (x : M) :
    (Module.finrank ℝ E : ℝ) - 1 = 2 * (halfDim I M : ℝ) := by
  have hd : Module.finrank ℝ E = 2 * halfDim I M + 1 := hap.finrank_eq_two_mul_halfDim_add_one x
  have hdr : (Module.finrank ℝ E : ℝ) = 2 * (halfDim I M : ℝ) + 1 := by exact_mod_cast hd
  linarith

section CollinearTheorem3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem sum_inner_basis_sol {ι : Type*} [Fintype ι] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : OrthonormalBasis ι ℝ V) (u v : V) :
    ∑ i, inner ℝ (b i) u * inner ℝ (b i) v = inner ℝ u v := by
  simpa [real_inner_comm] using b.sum_inner_mul_inner u v

/-- Pointwise derivative `u(k)` and Ricci tensor on a para-Sasaki-like manifold admitting a
para-Ricci-like soliton with collinear potential `v = k • ξ`. -/
theorem thm3_collinear_deriv_and_ricci [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S) (h : S.IsParaSasakian)
    {k : M → ℝ} {a b c : ℝ}
    (hS : IsParaRicciLikeSoliton (leviCivitaConnection I M) S (fun y ↦ k y • S.ξ y) a b c)
    {x : M} (hk : MDiffAt k x) :
    (∀ u : TangentSpace I x,
      mvfderiv I k x u = (2 * (halfDim I M : ℝ) - (a + b + c)) * S.η x u) ∧
    (∀ u w : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x u w =
        -a * inner ℝ u w - (b + k x) * inner ℝ u (S.φ x w) +
          (a - 2 * (halfDim I M : ℝ)) * (S.η x u * S.η x w)) := by
  rw [isParaRicciLikeSoliton_leviCivita_iff] at hS
  have hdim := finrank_eq_two_mul_halfDim_add_one_of_apapR hap x
  have hξk : mvfderiv I k x (S.ξ x) = 2 * (halfDim I M : ℝ) - (a + b + c) := by
    have h0 := hS x (S.ξ x) (S.ξ x)
    rw [riemannianLieDerivMetric_smul_ξ h hk, h.ricciTensor_ξ_right, hdim, S.φ_ξ,
      associatedMetric_ξ_right, S.η_ξ, S.inner_ξ_ξ, inner_zero_right] at h0
    linarith
  have hdk (u : TangentSpace I x) :
      mvfderiv I k x u = (2 * (halfDim I M : ℝ) - (a + b + c)) * S.η x u := by
    have h0 := hS x u (S.ξ x)
    rw [riemannianLieDerivMetric_smul_ξ h hk, h.ricciTensor_ξ_right, hdim, S.φ_ξ,
      associatedMetric_ξ_right, S.η_ξ, S.inner_ξ_right, inner_zero_right, hξk] at h0
    linarith
  refine ⟨hdk, fun u w ↦ ?_⟩
  have h0 := hS x u w
  rw [riemannianLieDerivMetric_smul_ξ h hk, hdk u, hdk w, associatedMetric_apply] at h0
  linarith

/-- Scalar curvature constancy under a collinear-potential `v = k • ξ` para-Ricci-like soliton
on an `apapR` para-Sasaki-like manifold. -/
theorem thm3_collinear_scalarCurvature [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S) (h : S.IsParaSasakian)
    {k : M → ℝ} {a b c : ℝ}
    (hS : IsParaRicciLikeSoliton (leviCivitaConnection I M) S (fun y ↦ k y • S.ξ y) a b c)
    {x : M} (hk : MDiffAt k x) :
    (leviCivitaConnection I M).scalarCurvature x = -2 * (halfDim I M : ℝ) * (a + 1) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let bOn := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hric := (thm3_collinear_deriv_and_ricci hap h hS hk).2
  have htr : ∑ i, inner ℝ (bOn i) (S.φ x (bOn i)) = 0 := by
    rw [← LinearMap.trace_eq_sum_inner (S.φ x) bOn, hap.trace_φ_eq_zero x]
  have hdim : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      2 * (halfDim I M : ℝ) + 1 := by
    rw [Fintype.card_fin]
    exact_mod_cast hap.finrank_eq_two_mul_halfDim_add_one x
  have hη_sq : ∑ i, S.η x (bOn i) * S.η x (bOn i) = 1 := by
    simpa only [S.inner_ξ_right, S.η_ξ] using sum_inner_basis_sol bOn (S.ξ x) (S.ξ x)
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x bOn]
  simp_rw [hric, bOn.inner_eq_one]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htr, hη_sq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdim]
  ring

/-- **Key Theorem 3 lemma (via Contracted Second Bianchi)**: for a `(2n + 1)`-dimensional (`n > 0`)
`apapR` para-Sasaki-like manifold admitting a `(a, b, c)` para-Ricci-like soliton with collinear
differentiable potential `v = k • ξ`, the proportionality factor satisfies `k x = -b` everywhere
on `M`. -/
theorem thm3_collinear_coeff_eq_neg [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S) (h : S.IsParaSasakian)
    {k : M → ℝ} {a b c : ℝ}
    (hS : IsParaRicciLikeSoliton (leviCivitaConnection I M) S (fun y ↦ k y • S.ξ y) a b c)
    (hk : ∀ y : M, MDiffAt k y) (hn : 0 < halfDim I M) (x : M) :
    k x = -b := by
  let cov := leviCivitaConnection I M
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let bOn := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hric_fn : ∀ y u w, cov.ricciTensor y u w =
      -a * inner ℝ u w - (b + k y) * inner ℝ u (S.φ y w) +
        (a - 2 * (halfDim I M : ℝ)) * (S.η y u * S.η y w) :=
    fun y ↦ (thm3_collinear_deriv_and_ricci hap h hS (hk y)).2
  have hscal_const : cov.scalarCurvature = fun _ : M ↦ -2 * (halfDim I M : ℝ) * (a + 1) :=
    funext fun y ↦ thm3_collinear_scalarCurvature hap h hS (hk y)
  have hbianchi := IsMetricCompatible.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
    (cov := cov) (isMetricCompatible_leviCivitaConnection I)
    (torsion_leviCivitaConnection_eq_zero I) x bOn (S.ξ x)
  have hmvf : mvfderiv I cov.scalarCurvature x (S.ξ x) = 0 := by
    rw [hscal_const, mvfderiv, mfderiv_const]
    simp
  rw [hmvf] at hbianchi
  have hsum_zero : ∑ i, cov.derivRicciTensor x (bOn i) (S.ξ x) (bOn i) = 0 := by linarith
  have hterm (i) : cov.derivRicciTensor x (bOn i) (S.ξ x) (bOn i) =
      (-2 * (halfDim I M : ℝ) + a) * inner ℝ (S.φ x (bOn i)) (bOn i) +
        (b + k x) * (1 - S.η x (bOn i) * S.η x (bOn i)) := by
    obtain ⟨B, hB, hBx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (bOn i)
    have hξd : MDiffAt (T% S.ξ) x := (S.contMDiff_ξ x).mdifferentiableAt (by simp)
    have hBd : MDiffAt (T% B) x := hB.mdifferentiableAt (by simp)
    have hd := cov.derivRicciTensor_apply hBd hξd (B x)
    have hfn : (fun y ↦ cov.ricciTensor y (B y) (S.ξ y)) =
        fun y ↦ -(2 * (halfDim I M : ℝ)) * S.η y (B y) := funext fun y ↦ by
      rw [h.ricciTensor_ξ_right, finrank_eq_two_mul_halfDim_add_one_of_apapR hap y]
    have hη_d := h.covDerivEta_eq B hB x
    rw [AlmostParacontactMetricStructure.covDerivEta_def] at hη_d
    have hη_mvf : mvfderiv I (fun y ↦ -(2 * (halfDim I M : ℝ)) * S.η y (B y)) x (B x) =
        -(2 * (halfDim I M : ℝ)) *
          (inner ℝ (S.φ x (B x)) (B x) + S.η x (cov B x (B x))) := by
      change mvfderiv I (-(2 * (halfDim I M : ℝ)) • fun y ↦ S.η y (B y)) x (B x) = _
      rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
        show mvfderiv I (fun y ↦ S.η y (B y)) x (B x) =
            inner ℝ (S.φ x (B x)) (B x) + S.η x (cov B x (B x)) by
          dsimp only [cov]; linarith]
    have hric_covB : cov.ricciTensor x (cov B x (B x)) (S.ξ x) =
        -(2 * (halfDim I M : ℝ)) * S.η x (cov B x (B x)) := by
      rw [h.ricciTensor_ξ_right, finrank_eq_two_mul_halfDim_add_one_of_apapR hap x]
    have hcov_ξ := h.covDeriv_ξ x (B x)
    have hric_φ : cov.ricciTensor x (B x) (S.φ x (B x)) =
        -a * inner ℝ (B x) (S.φ x (B x)) -
          (b + k x) * (inner ℝ (B x) (B x) - S.η x (B x) * S.η x (B x)) := by
      rw [hric_fn x (B x) (S.φ x (B x)), S.φ_apply_φ, inner_sub_right, inner_smul_right,
        S.inner_ξ_right, S.η_φ, mul_zero, mul_zero, add_zero]
    rw [hBx] at hd hη_mvf hric_covB hcov_ξ hric_φ
    rw [hd, hfn, hη_mvf, hric_covB, hcov_ξ, hric_φ, bOn.inner_eq_one, S.inner_φ_right]
    ring
  have htr : ∑ i, inner ℝ (S.φ x (bOn i)) (bOn i) = 0 := by
    have ht0 : ∑ i, inner ℝ (bOn i) (S.φ x (bOn i)) = 0 := by
      rw [← LinearMap.trace_eq_sum_inner (S.φ x) bOn, hap.trace_φ_eq_zero x]
    simpa only [S.inner_φ_left] using ht0
  have hdim : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      2 * (halfDim I M : ℝ) + 1 := by
    rw [Fintype.card_fin]
    exact_mod_cast hap.finrank_eq_two_mul_halfDim_add_one x
  have hη_sq : ∑ i, S.η x (bOn i) * S.η x (bOn i) = 1 := by
    simpa only [S.inner_ξ_right, S.η_ξ] using sum_inner_basis_sol bOn (S.ξ x) (S.ξ x)
  simp_rw [hterm] at hsum_zero
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htr, hη_sq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdim] at hsum_zero
  have hn_pos : (0 : ℝ) < (halfDim I M : ℝ) := by exact_mod_cast hn
  have hsum' : (b + k x) * (2 * (halfDim I M : ℝ)) = 0 := by linarith
  have hbk : b + k x = 0 := (mul_eq_zero.mp hsum').resolve_right (by positivity)
  linarith

/-- **Section 4, Theorem 3 (repaired)**: if a `(2n + 1)`-dimensional `apapR` para-Sasaki-like
manifold admits a `(a, b, c)` para-Ricci-like soliton with collinear differentiable potential
`v = k • ξ`, then with `∇̅ = genSymConnConst S α β` it also admits a para-Ricci-like soliton
with potential `v = k • ξ` and constants `(λ, μ, ν)`. (Repairs `main.tex:443–445`.) -/
theorem thm3_paraRicciLikeSoliton_collinear_repaired [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (hap : IsApapR S) (h : S.IsParaSasakian)
    {k : M → ℝ} {a b c : ℝ}
    (hS : IsParaRicciLikeSoliton (leviCivitaConnection I M) S (fun y ↦ k y • S.ξ y) a b c)
    (hk : ∀ y : M, MDiffAt k y) (α β : ℝ) :
    IsParaRicciLikeSoliton (genSymConnConst S α β) S (fun y ↦ k y • S.ξ y)
      (a - α * b - β ^ 2 + β + (2 * (halfDim I M : ℝ) - 1) * α ^ 2)
      (b - β * b + (α * β - α) * (2 * (halfDim I M : ℝ) - 2) - α)
      (c + α * b + β * b + α + (α - α * β) * (2 * (halfDim I M : ℝ) - 2) -
        (2 * (halfDim I M : ℝ) + 1) * β + β ^ 2 + (1 - 2 * (halfDim I M : ℝ)) * α ^ 2) := by
  by_cases hn : halfDim I M = 0
  · rw [isParaRicciLikeSoliton_leviCivita_iff] at hS
    rw [isParaRicciLikeSoliton_genSymConnConst_iff]
    intro x u w
    let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    have hd1 : Module.finrank ℝ (TangentSpace I x) = 1 := by
      have hdE := hap.finrank_eq_two_mul_halfDim_add_one x
      rw [hn] at hdE
      exact hdE
    have hξ_ne : S.ξ x ≠ 0 := fun h0 ↦ by
      have h1 := S.η_ξ x
      rw [h0, map_zero] at h1
      exact one_ne_zero h1.symm
    have hsp : Submodule.span ℝ ({S.ξ x} : Set (TangentSpace I x)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hξ_ne).trans hd1.symm)
    have hsmul (z : TangentSpace I x) : z = S.η x z • S.ξ x := by
      have hz : z ∈ Submodule.span ℝ ({S.ξ x} : Set (TangentSpace I x)) := hsp ▸ Submodule.mem_top
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      simp [S.η_ξ]
    have hφz (z : TangentSpace I x) : S.φ x z = 0 := by
      conv_lhs => rw [hsmul z]
      simp [S.φ_ξ]
    have heq := hS x u w
    rw [genLieDerivMetric_smul_ξ_eq, ricciTensor_genSymConnConst hap h α β x u w, hn,
      associatedMetric_apply]
    rw [associatedMetric_apply] at heq
    have huv : inner ℝ u w = S.η x u * S.η x w := by
      conv_lhs => rw [hsmul u, hsmul w]
      simp [inner_smul_left, inner_smul_right]
      ring
    have hφuw : inner ℝ u (S.φ x w) = 0 := by rw [hφz w, inner_zero_right]
    rw [huv, hφuw] at heq ⊢
    linear_combination heq
  · have hn_pos : 0 < halfDim I M := Nat.pos_of_ne_zero hn
    have hkx : ∀ x : M, k x = -b := thm3_collinear_coeff_eq_neg hap h hS hk hn_pos
    rw [isParaRicciLikeSoliton_leviCivita_iff] at hS
    rw [isParaRicciLikeSoliton_genSymConnConst_iff]
    intro x u w
    have heq := hS x u w
    rw [genLieDerivMetric_smul_ξ_eq, ricciTensor_genSymConnConst hap h α β x u w, hkx x,
      associatedMetric_apply]
    rw [associatedMetric_apply] at heq
    linear_combination heq

end CollinearTheorem3

section SolWitnessesAndCounterexamples

private theorem sol_xi_coords (p : TauCeti.Sol) :
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).1 = 0 ∧
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).2.1 = 0 ∧
    ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).2.2) ^ 2 = 1 := by
  let S := solParaSasakianStructure
  have hric := isParaSasakian_solParaSasakianStructure.ricciTensor_ξ_right p (S.ξ p)
  rw [TauCeti.Sol.ricciTensor_eq, S.η_ξ] at hric
  have hdim : (Module.finrank ℝ (ℝ × ℝ × ℝ) : ℝ) - 1 = 2 := by
    norm_num [Module.finrank_prod]
  rw [hdim] at hric
  set c := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (S.ξ p)
  have hc3 : c.2.2 ^ 2 = 1 := by linarith
  have hinn := S.inner_ξ_ξ p
  rw [TauCeti.Sol.inner_def] at hinn
  have hexp : exp (2 * p.z) * c.1 ^ 2 + exp (-2 * p.z) * c.2.1 ^ 2 = 0 := by
    change exp (2 * p.z) * c.1 * c.1 + exp (-2 * p.z) * c.2.1 * c.2.1 + c.2.2 * c.2.2 = 1
      at hinn
    linarith
  have hpos1 : 0 < exp (2 * p.z) := exp_pos _
  have hpos2 : 0 < exp (-2 * p.z) := exp_pos _
  have hc1_sq : c.1 ^ 2 = 0 := by nlinarith [sq_nonneg c.1, sq_nonneg c.2.1]
  have hc2_sq : c.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg c.1, sq_nonneg c.2.1]
  exact ⟨sq_eq_zero_iff.mp hc1_sq, sq_eq_zero_iff.mp hc2_sq, hc3⟩

private theorem sol_eta_eq (p : TauCeti.Sol) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    solParaSasakianStructure.η p u =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).2.2 *
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.2 := by
  obtain ⟨h1, h2, _⟩ := sol_xi_coords p
  rw [← solParaSasakianStructure.inner_ξ_right p u, TauCeti.Sol.inner_def, h1, h2]
  ring

/-- `TauCeti.Sol` with `solParaSasakianStructure` is an `apapR` manifold (`tr φ = 0`). -/
theorem isApapR_solParaSasakianStructure : IsApapR solParaSasakianStructure := by
  rw [isApapR_iff]
  intro p
  let c : TauCeti.Sol → ℝ := fun q ↦
    solParaSasakianStructure.η q (TauCeti.Sol.constantField (0, 0, 1) q)
  have hc_val (q : TauCeti.Sol) :
      c q = (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q (solParaSasakianStructure.ξ q)).2.2 := by
    dsimp only [c]
    rw [sol_eta_eq, TauCeti.Sol.constantField_apply]
    simp
  have hξ_eq : solParaSasakianStructure.ξ =
      fun q ↦ c q • TauCeti.Sol.constantField (0, 0, 1) q := funext fun q ↦ by
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q).injective
    obtain ⟨h1, h2, _⟩ := sol_xi_coords q
    simp only [map_smul, TauCeti.Sol.constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
    exact Prod.ext h1 (Prod.ext h2 (hc_val q).symm)
  have hc_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ c :=
    solParaSasakianStructure.contMDiff_η_apply (TauCeti.Sol.contMDiff_constantField (0, 0, 1))
  have hc_sq : (fun q ↦ c q * c q) = fun _ ↦ 1 := funext fun q ↦ by
    rw [hc_val, ← sq]
    exact (sol_xi_coords q).2.2
  have hc_deriv (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c p u = 0 := by
    have hcd := (hc_smooth p).mdifferentiableAt (by simp)
    have hmul : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q ↦ c q * c q) p u =
        c p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c p u + c p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c p u := by
      rw [mvfderiv_fun_mul hcd hcd]
      rfl
    have hconst : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun _ : TauCeti.Sol ↦ (1 : ℝ)) p u = 0 := by
      rw [mvfderiv, mfderiv_const]
      simp
    rw [hc_sq, hconst] at hmul
    have hc_ne : c p ≠ 0 := by
      intro h0
      have h1 := (sol_xi_coords p).2.2
      rw [← hc_val, h0] at h1
      norm_num at h1
    have hzero : (2 * c p) * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c p u = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero two_ne_zero hc_ne)
  have hφ_coord (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.φ p u) =
        (c p * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).1,
         -(c p * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.1), 0) := by
    obtain ⟨u, rfl⟩ := (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm.surjective u
    have hcd := (hc_smooth p).mdifferentiableAt (by simp)
    have hξu := isParaSasakian_solParaSasakianStructure.covDeriv_ξ p
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm u)
    rw [← hξu, hξ_eq]
    change tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol
          (c • TauCeti.Sol.constantField (0, 0, 1)) p
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm u)) = _
    rw [(leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).covariantDerivative_smul_section_apply
        hcd (TauCeti.Sol.mdifferentiableAt_constantField (0, 0, 1) p)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm u),
      hc_deriv ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm u),
      zero_smul, add_zero, map_smul, TauCeti.Sol.leviCivitaConnection_const_apply]
    ext <;> simp
  let b : Module.Basis (Unit ⊕ Unit ⊕ Unit) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    ((Module.Basis.singleton Unit ℝ).prod
      ((Module.Basis.singleton Unit ℝ).prod (Module.Basis.singleton Unit ℝ))).map
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm.toLinearEquiv
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  simp only [b, Module.Basis.map_repr, Module.Basis.map_apply, Module.Basis.prod_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.trans_apply, Module.Basis.prod_repr_inl,
    Module.Basis.prod_repr_inr]
  simp [hφ_coord]

/-- `TauCeti.Sol` with `solParaSasakianStructure` is para-Einstein-like with constants
`(0, 0, -2)`. -/
theorem solParaSasakian_isParaEinsteinLike :
    IsParaEinsteinLike (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol)
      solParaSasakianStructure 0 0 (-2) := by
  rw [isParaEinsteinLike_iff]
  intro p u v
  rw [TauCeti.Sol.ricciTensor_eq p u v, sol_eta_eq p u, sol_eta_eq p v]
  linear_combination (-2 * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.2 *
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2) * (sol_xi_coords p).2.2.symm

/-- `TauCeti.Sol` with `solParaSasakianStructure` admits a para-Ricci-like soliton with
potential `ξ` and constants `(0, -1, 3)`. -/
theorem solParaSasakian_isParaRicciLikeSoliton_ξ :
    IsParaRicciLikeSoliton (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol)
      solParaSasakianStructure solParaSasakianStructure.ξ 0 (-1) 3 := by
  rw [isParaRicciLikeSoliton_leviCivita_iff]
  intro p u w
  have hpe := (isParaEinsteinLike_iff _ _ 0 0 (-2)).mp solParaSasakian_isParaEinsteinLike p u w
  rw [lieDerivMetric_ξ_eq isParaSasakian_solParaSasakianStructure p u w, hpe,
    associatedMetric_apply]
  ring

/-- **Erratum 2 counterexample (`main.tex:443–445`)**: `TauCeti.Sol` (`n = 1`) admits a
collinear para-Ricci-like soliton with `k ≡ 1`, `(a, b, c) = (0, -1, 3)` for `∇`. With
`(α, β) = (1, 0)`, the literal printed constants `(λ, μ, ν) = (0, -1, 1)` of `main.tex:443–445`
fail the generalized soliton equation (whereas `thm3_paraRicciLikeSoliton_collinear_repaired`
gives `(2, -2, 3)`). -/
theorem thm3_literal_counterexample :
    let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
    let S := solParaSasakianStructure
    let n : ℝ := (halfDim J TauCeti.Sol : ℝ)
    let a : ℝ := 0
    let b : ℝ := -1
    let c : ℝ := 3
    let α : ℝ := 1
    let β : ℝ := 0
    let lam_lit : ℝ := a + α * b - β ^ 2 + β + (2 * n - 1) * α ^ 2
    let μ_lit : ℝ := b + β * b + (α - α * β) * (2 * n - 2)
    let ν_lit : ℝ := α * b - (2 * n + 1) * β + β ^ 2 + (1 - 2 * n) * α ^ 2 + c - β * b +
      (α * β - α) * (2 * n - 2)
    IsApapR S ∧ S.IsParaSasakian ∧
      IsParaRicciLikeSoliton (leviCivitaConnection J TauCeti.Sol) S (fun y ↦ (1 : ℝ) • S.ξ y)
        a b c ∧
      ¬ IsParaRicciLikeSoliton (genSymConnConst S α β) S (fun y ↦ (1 : ℝ) • S.ξ y)
          lam_lit μ_lit ν_lit := by
  dsimp only
  refine ⟨isApapR_solParaSasakianStructure, isParaSasakian_solParaSasakianStructure, ?_, ?_⟩
  · simpa only [one_smul] using solParaSasakian_isParaRicciLikeSoliton_ξ
  · intro hlit
    have hrep := thm3_paraRicciLikeSoliton_collinear_repaired isApapR_solParaSasakianStructure
      isParaSasakian_solParaSasakianStructure
      (k := fun _ ↦ (1 : ℝ)) (a := 0) (b := -1) (c := 3)
      (by simpa only [one_smul] using solParaSasakian_isParaRicciLikeSoliton_ξ)
      (fun _ ↦ (contMDiffAt_const (n := ∞) (c := (1 : ℝ))).mdifferentiableAt (by simp)) 1 0
    rw [isParaRicciLikeSoliton_genSymConnConst_iff] at hlit hrep
    have e1 := hlit (1 : TauCeti.Sol) (TauCeti.Sol.constantField (1, 0, 0) 1)
      (TauCeti.Sol.constantField (1, 0, 0) 1)
    have e2 := hrep (1 : TauCeti.Sol) (TauCeti.Sol.constantField (1, 0, 0) 1)
      (TauCeti.Sol.constantField (1, 0, 0) 1)
    have hηx : solParaSasakianStructure.η (1 : TauCeti.Sol)
        (TauCeti.Sol.constantField (1, 0, 0) 1) = 0 := by
      rw [sol_eta_eq, TauCeti.Sol.constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
      norm_num
    have hgx : inner ℝ (TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol))
        (TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol)) = 1 := by
      rw [TauCeti.Sol.inner_def, TauCeti.Sol.constantField_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      norm_num [TauCeti.Sol.z_one]
    have hhd : (halfDim 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol : ℝ) = 1 := by
      norm_num [halfDim_def, Module.finrank_prod]
    have hassoc : associatedMetric solParaSasakianStructure (1 : TauCeti.Sol)
        (TauCeti.Sol.constantField (1, 0, 0) 1) (TauCeti.Sol.constantField (1, 0, 0) 1) =
        inner ℝ (TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol))
          (solParaSasakianStructure.φ (1 : TauCeti.Sol)
            (TauCeti.Sol.constantField (1, 0, 0) 1)) := by
      rw [associatedMetric_apply, hηx, mul_zero, add_zero]
    rw [hhd, hηx, hgx, hassoc] at e1 e2
    have hid := solParaSasakianStructure.inner_φ_φ' (1 : TauCeti.Sol)
      (TauCeti.Sol.constantField (1, 0, 0) 1) (TauCeti.Sol.constantField (1, 0, 0) 1)
    rw [hgx, hηx, mul_zero, sub_zero] at hid
    have hcs : |inner ℝ (TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol))
        (solParaSasakianStructure.φ (1 : TauCeti.Sol)
          (TauCeti.Sol.constantField (1, 0, 0) 1))| ≤ 1 := by
      have hb := abs_real_inner_le_norm
        (TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol))
        (solParaSasakianStructure.φ (1 : TauCeti.Sol)
          (TauCeti.Sol.constantField (1, 0, 0) 1))
      have hn1 : ‖TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol)‖ = 1 := by
        have hsq : ‖TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol)‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, hgx]
        nlinarith [norm_nonneg (TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol))]
      have hn2 : ‖solParaSasakianStructure.φ (1 : TauCeti.Sol)
          (TauCeti.Sol.constantField (1, 0, 0) 1)‖ = 1 := by
        have hsq : ‖solParaSasakianStructure.φ (1 : TauCeti.Sol)
            (TauCeti.Sol.constantField (1, 0, 0) 1)‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, hid]
        nlinarith [norm_nonneg (solParaSasakianStructure.φ (1 : TauCeti.Sol)
          (TauCeti.Sol.constantField (1, 0, 0) 1))]
      rw [hn1, hn2, mul_one] at hb
      exact hb
    have hdiff : inner ℝ (TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol))
        (solParaSasakianStructure.φ (1 : TauCeti.Sol)
          (TauCeti.Sol.constantField (1, 0, 0) 1)) = 2 := by
      linarith
    rw [hdiff] at hcs
    norm_num at hcs

private theorem sol_killing_dx (p : TauCeti.Sol) (u w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    riemannianLieDerivMetric 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.Sol.constantField (1, 0, 0)) p u w = 0 := by
  rw [riemannianLieDerivMetric_apply]
  obtain ⟨u, rfl⟩ := (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm.surjective u
  obtain ⟨w, rfl⟩ := (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm.surjective w
  rw [TauCeti.Sol.inner_def, TauCeti.Sol.inner_def, TauCeti.Sol.leviCivitaConnection_const_apply,
    TauCeti.Sol.leviCivitaConnection_const_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ring

/-- **Section 4, Remark (`main.tex:460`)**: a para-Sasaki-like manifold admitting a
para-Ricci-like soliton with a non-collinear potential `v` need not admit one with respect to a
generalized symmetric metric connection. Witnessed on `TauCeti.Sol` with `v = ξ + ∂_x` (`(0, -1, 3)`
soliton for `∇`, since `∂_x` is Killing), which fails the `(genSymConnConst S 1 0)` soliton
equation for all `(λ, μ, ν) : ℝ`. -/
theorem remark_arbitrary_potential_counterexample :
    let S := solParaSasakianStructure
    let v : Π p : TauCeti.Sol, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
      fun p ↦ S.ξ p + TauCeti.Sol.constantField (1, 0, 0) p
    IsApapR S ∧ S.IsParaSasakian ∧
      IsParaRicciLikeSoliton (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol) S v 0 (-1) 3 ∧
      ∀ l m n : ℝ, ¬ IsParaRicciLikeSoliton (genSymConnConst S 1 0) S v l m n := by
  dsimp only
  let S := solParaSasakianStructure
  let v : Π p : TauCeti.Sol, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
    fun p ↦ S.ξ p + TauCeti.Sol.constantField (1, 0, 0) p
  refine ⟨isApapR_solParaSasakianStructure, isParaSasakian_solParaSasakianStructure, ?_, ?_⟩
  · rw [isParaRicciLikeSoliton_leviCivita_iff]
    intro p u w
    have hL : riemannianLieDerivMetric 𝓘(ℝ, ℝ × ℝ × ℝ) v p u w =
        riemannianLieDerivMetric 𝓘(ℝ, ℝ × ℝ × ℝ) S.ξ p u w := by
      have hdx := sol_killing_dx p u w
      rw [riemannianLieDerivMetric_apply] at hdx
      simp only [riemannianLieDerivMetric_apply]
      have hξd := S.mdifferentiableAt_ξ p
      have hdd := TauCeti.Sol.mdifferentiableAt_constantField (1, 0, 0) p
      change inner ℝ (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol
          (S.ξ + TauCeti.Sol.constantField (1, 0, 0)) p u) w +
        inner ℝ u (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol
          (S.ξ + TauCeti.Sol.constantField (1, 0, 0)) p w) = _
      rw [(leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).isCovariantDerivativeOnUniv.add
          hξd hdd,
        add_apply, add_apply, inner_add_left, inner_add_right]
      linarith
    have hξs := (isParaRicciLikeSoliton_leviCivita_iff S S.ξ 0 (-1) 3).mp
      solParaSasakian_isParaRicciLikeSoliton_ξ p u w
    linarith
  · intro l m n hsol
    rw [isParaRicciLikeSoliton_genSymConnConst_iff] at hsol
    let dx1 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (1 : TauCeti.Sol) :=
      TauCeti.Sol.constantField (1, 0, 0) 1
    let ξ1 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (1 : TauCeti.Sol) := S.ξ 1
    have hev := hsol (1 : TauCeti.Sol) dx1 ξ1
    have hη_dx : S.η (1 : TauCeti.Sol) dx1 = 0 := by
      dsimp only [dx1]
      rw [sol_eta_eq, TauCeti.Sol.constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
      norm_num
    have hdx_inner : inner ℝ dx1 dx1 = 1 := by
      dsimp only [dx1]
      rw [TauCeti.Sol.inner_def, TauCeti.Sol.constantField_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      norm_num [TauCeti.Sol.z_one]
    have hric : (genSymConnConst S 1 0).ricciTensor (1 : TauCeti.Sol) dx1 ξ1 = 0 := by
      dsimp only [ξ1]
      rw [ricciTensor_genSymConnConst_ξ_right isApapR_solParaSasakianStructure
        isParaSasakian_solParaSasakianStructure, hη_dx, mul_zero]
    have hinner : inner ℝ dx1 ξ1 = 0 := by
      dsimp only [ξ1]
      rw [S.inner_ξ_right, hη_dx]
    have hassoc : associatedMetric S (1 : TauCeti.Sol) dx1 ξ1 = 0 := by
      dsimp only [ξ1]
      rw [associatedMetric_ξ_right, hη_dx]
    have hgenL : genLieDerivMetric S (fun _ ↦ 1) (fun _ ↦ 0) v (1 : TauCeti.Sol) dx1 ξ1 = 1 := by
      rw [genLieDerivMetric_apply]
      have hξd := S.mdifferentiableAt_ξ 1
      have hdd := TauCeti.Sol.mdifferentiableAt_constantField (1, 0, 0) 1
      have : ContMDiffCovariantDerivative (genSymConn S (fun _ ↦ 1) (fun _ ↦ 0)) ∞ :=
        contMDiffCovariantDerivative_genSymConn S (contMDiff_const (c := (1 : ℝ)))
          (contMDiff_const (c := (0 : ℝ)))
      have hcov_add (z : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (1 : TauCeti.Sol)) :
          genSymConn S (fun _ ↦ 1) (fun _ ↦ 0) v (1 : TauCeti.Sol) z =
            genSymConn S (fun _ ↦ 1) (fun _ ↦ 0) S.ξ (1 : TauCeti.Sol) z +
              genSymConn S (fun _ ↦ 1) (fun _ ↦ 0) (TauCeti.Sol.constantField (1, 0, 0))
                (1 : TauCeti.Sol) z := by
        change genSymConn S (fun _ ↦ 1) (fun _ ↦ 0)
            (S.ξ + TauCeti.Sol.constantField (1, 0, 0)) (1 : TauCeti.Sol) z = _
        rw [(genSymConn S (fun _ ↦ 1) (fun _ ↦ 0)).isCovariantDerivativeOnUniv.add hξd hdd,
          add_apply]
      rw [hcov_add dx1, hcov_add ξ1, inner_add_left, inner_add_right]
      have hLξ : inner ℝ (genSymConn S (fun _ ↦ 1) (fun _ ↦ 0) S.ξ 1 dx1) ξ1 +
          inner ℝ dx1 (genSymConn S (fun _ ↦ 1) (fun _ ↦ 0) S.ξ 1 ξ1) = 0 := by
        dsimp only [ξ1]
        have hg := genLieDerivMetric_ξ_eq S (fun _ ↦ 1) (fun _ ↦ 0) (1 : TauCeti.Sol) dx1 (S.ξ 1)
        rw [genLieDerivMetric_apply, lieDerivMetric_ξ_eq isParaSasakian_solParaSasakianStructure,
          S.φ_ξ, inner_zero_right, inner_zero_right] at hg
        linarith
      have hLdx : inner ℝ (genSymConn S (fun _ ↦ 1) (fun _ ↦ 0)
            (TauCeti.Sol.constantField (1, 0, 0)) 1 dx1) ξ1 +
          inner ℝ dx1 (genSymConn S (fun _ ↦ 1) (fun _ ↦ 0)
            (TauCeti.Sol.constantField (1, 0, 0)) 1 ξ1) = 1 := by
        have hlc := sol_killing_dx (1 : TauCeti.Sol) dx1 ξ1
        rw [riemannianLieDerivMetric_apply] at hlc
        rw [genSymConn_apply, genSymConn_apply, one_smul, zero_smul, add_zero, one_smul,
          zero_smul, add_zero]
        have hdx_eq : TauCeti.Sol.constantField (1, 0, 0) (1 : TauCeti.Sol) = dx1 := rfl
        have hξ_eq : S.ξ (1 : TauCeti.Sol) = ξ1 := rfl
        rw [hdx_eq, hξ_eq, hη_dx, zero_smul, sub_zero, zero_smul, sub_zero, hdx_inner,
          real_inner_comm dx1 ξ1, hinner, zero_smul, one_smul, inner_add_left,
          inner_add_right, show inner ℝ ξ1 ξ1 = 1 from S.inner_ξ_ξ 1, inner_zero_right,
          add_zero]
        linarith
      linarith
    rw [hgenL, hric, hinner, hassoc, hη_dx] at hev
    norm_num at hev

end SolWitnessesAndCounterexamples

end Papers.arxiv_2304_00911

end
