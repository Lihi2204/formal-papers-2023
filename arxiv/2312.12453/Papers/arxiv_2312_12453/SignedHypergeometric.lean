module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Dario Stein, "Overdrawing Urns
   using Categories of Signed Probabilities", arXiv:2312.12453,
   https://arxiv.org/abs/2312.12453, DOI: https://doi.org/10.4204/EPTCS.397.11. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12453.Dirichlet
public import Papers.arxiv_2312_12453.DiscreteDraws
public import Papers.arxiv_2312_12453.SignedAndDualBasis

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Dual Dirichlet, Signed Hypergeometric Distributions, and Bayesian Inversion

Formalizes Sections 7 (`SgnDirHypgeomSec`) and 8 (`DaggerSec`, `Figures/Dirichlet-Swap.tikz`) of
Bart Jacobs and Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*
(`arXiv:2312.12453`, EPTCS 397, 2023, pp. 172–189), under standard Lean axioms.

Section 7 introduces the dual Dirichlet signed density and measure (`DualDirichletDef` item 1) and
the signed hypergeometric channel `shg[K] = mn[K] ⊙ DDir` (`DualDirichletDef` item 2), proves the
conservative extension theorem `shg[K](υ) = hg[K](υ)` for `K ≤ ‖υ‖` (`SgnDirichletHypgeomThm`),
derives the monomial-moment and coordinate-mean corollaries (`SgnDirichletHypgeomCor`), relates
`DDir(0)` to `Dir(1)` and `sam ≪ DDir(υ)` to `flrn(υ)` (`SgnDirichletProp`), proves all five
channel identities of `SgnHypgeomProp`, and exhibits a counterexample showing `shg ⊙ dd ≠ shg`.

Section 8 defines the dual multinomial channel `dmn[K]` (`DualBaseDstDef`), proves the
string-diagram equality `Dirichlet-Swap.tikz` swapping dual and ordinary Dirichlet distributions
(`SgnHypergeomDaggerThm` item 1), and concludes that `shg[L]` is the Bayesian inversion (dagger)
of `dmn[K] ⊙ Dir(1 + -)` under the uniform prior (`SgnHypergeomDaggerThm` item 2).

## Main declarations

* `Papers.arxiv_2312_12453.dualDirichletDensity`,
  `Papers.arxiv_2312_12453.dualDirichletMeasure`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst`.
* `Papers.arxiv_2312_12453.signedHypergeometricDst_self`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_eq_hypergeometricDstK`.
* `Papers.arxiv_2312_12453.simplexIntegral_pow_mul_dualDirichletDensity`,
  `Papers.arxiv_2312_12453.simplexIntegral_coord_mul_dualDirichletDensity`.
* `Papers.arxiv_2312_12453.zeroMlt`, `Papers.arxiv_2312_12453.dualDirichletDensity_zero`,
  `Papers.arxiv_2312_12453.continuousBind_dualDirichletDensity_sample`.
* `Papers.arxiv_2312_12453.signedHypergeometricDst_zero`,
  `Papers.arxiv_2312_12453.flrn_kleisliComp_signedHypergeometricDst`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_kleisliComp_multinomial`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_kleisliComp_signedHypergeometricDst`,
  `Papers.arxiv_2312_12453.drawDelete_kleisliComp_signedHypergeometricDst`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_kleisliComp_drawDelete_ne`.
* `Papers.arxiv_2312_12453.dualMultinomialDst`,
  `Papers.arxiv_2312_12453.dualMultinomialDirichletChannel`,
  `Papers.arxiv_2312_12453.sgnHypergeomDagger_graph_eq`,
  `Papers.arxiv_2312_12453.isSignedDagger_dualMultinomialDirichletChannel`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_eq_signedDagger`.

## Source correspondence

From `act_main.tex` (`arXiv:2312.12453`):
* Section 7:
  - `\label{DualDirichletDef}`: `dualDirichletDensity`, `dualDirichletMeasure`,
    `signedHypergeometricDst`, `signedHypergeometricDst_apply`.
  - `\label{SgnDirichletHypgeomThm}`: `signedHypergeometricDst_self`,
    `signedHypergeometricDst_eq_hypergeometricDstK`.
  - `\label{SgnDirichletHypgeomCor}`: `simplexIntegral_pow_mul_dualDirichletDensity`,
    `simplexIntegral_coord_mul_dualDirichletDensity_of_mem`,
    `simplexIntegral_coord_mul_dualDirichletDensity`.
  - `\label{SgnDirichletProp}`: `zeroMlt`, `dualDirichletDensity_zero`,
    `dualDirichletDensity_zero_eq_dirichletDensity_ones`, `dualDirichletMeasure_zero_apply`,
    `signedSimplexMeasure_dualDirichletDensity_zero`,
    `continuousBind_dualDirichletDensity_sample`.
  - `\label{SgnHypgeomProp}`: `signedHypergeometricDst_zero`,
    `flrn_kleisliComp_signedHypergeometricDst`,
    `signedHypergeometricDst_kleisliComp_multinomial`,
    `signedHypergeometricDst_kleisliComp_signedHypergeometricDst`,
    `drawDelete_kleisliComp_signedHypergeometricDst`,
    `signedHypergeometricDst_kleisliComp_drawDelete_ne`.
* Section 8 (`\label{DaggerSec}`, `Figures/Dirichlet-Swap.tikz`):
  - `\label{DualBaseDstDef}`: `dualMultinomialDst`, `dualMultinomialDst_apply`.
  - `\label{SgnHypergeomDaggerThm}`: `dualMultinomialDirichletChannel`,
    `sgnHypergeomDagger_graph_entry_eq`, `sgnHypergeomDagger_graph_eq`,
    `uniform_bind_dualMultinomialDirichletChannel`,
    `isSignedDagger_dualMultinomialDirichletChannel`, `signedHypergeometricDst_eq_signedDagger`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Finset MeasureTheory MvPolynomial ProbabilityTheory
open Convexity.StdSimplex
  (toSignedDist_apply toSignedDist_injective toSignedDist_join
    toSignedDist_map toSignedDist_single)
open scoped BigOperators Nat RealInnerProductSpace

namespace Papers.arxiv_2312_12453

/-! ### Section 7: Dual Dirichlet and signed hypergeometric (`DualDirichletDef`) -/

section DualDirichletDef

/-- Dual Dirichlet signed density `d_υ(r) = D_υ(r)` on `Δ^n` (`DualDirichletDef` item 1). -/
def dualDirichletDensity (n : ℕ) {L : ℕ} (υ : MltK (Fin n) L) (r : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval r (dualMultinomialPoly υ)

theorem dualDirichletDensity_def (n : ℕ) {L : ℕ} (υ : MltK (Fin n) L) :
    dualDirichletDensity n υ = fun r ↦ MvPolynomial.eval r (dualMultinomialPoly υ) := (rfl)

@[simp]
theorem dualDirichletDensity_apply (n : ℕ) {L : ℕ} (υ : MltK (Fin n) L) (r : Fin n → ℝ) :
    dualDirichletDensity n υ r = MvPolynomial.eval r (dualMultinomialPoly υ) := (rfl)

theorem continuous_dualDirichletDensity (n : ℕ) {L : ℕ} (υ : MltK (Fin n) L) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) ↦ dualDirichletDensity n υ p) := by
  simp_rw [dualDirichletDensity_apply]
  exact (MvPolynomial.continuous_eval (p := dualMultinomialPoly υ)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous)

theorem simplexIntegral_dualDirichletDensity {n L : ℕ} [NeZero n] (υ : MltK (Fin n) L) :
    simplexIntegral (Fin n) (dualDirichletDensity n υ) = 1 :=
  simplexIntegral_dualMultinomialPoly L υ

theorem isSignedDensity_dualDirichletDensity (n : ℕ) [NeZero n] {L : ℕ} (υ : MltK (Fin n) L) :
    IsSignedDensity n (dualDirichletDensity n υ) :=
  isSignedDensity_dualMultinomialPoly L υ

/-- Dual Dirichlet signed measure `DDir(υ)` on `Δ^n ⊆ EuclideanSpace ℝ (Fin n)`
(`DualDirichletDef` item 1). -/
def dualDirichletMeasure (n : ℕ) [NeZero n] {L : ℕ} (υ : MltK (Fin n) L) :
    SignedMeasure (EuclideanSpace ℝ (Fin n)) :=
  signedSimplexMeasure (Fin n) (dualDirichletDensity n υ)

theorem dualDirichletMeasure_def (n : ℕ) [NeZero n] {L : ℕ} (υ : MltK (Fin n) L) :
    dualDirichletMeasure n υ = signedSimplexMeasure (Fin n) (dualDirichletDensity n υ) := (rfl)

theorem dualDirichletMeasure_univ (n : ℕ) [NeZero n] {L : ℕ} (υ : MltK (Fin n) L) :
    dualDirichletMeasure n υ Set.univ = 1 :=
  signedSimplexMeasure_univ ((isSignedSimplexDensity_iff (Fin n) _).mpr
    ⟨integrable_of_continuous_simplexRefMeasure (continuous_dualDirichletDensity n υ),
      simplexIntegral_dualDirichletDensity υ⟩)

attribute [-instance] Nat.decidableForallFin in
private lemma integrable_continuousChannel_mul_continuous {n : ℕ} [NeZero n] {κ : Type*}
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ f p)
    {c : StdSimplex ℝ (Fin n) → SignedDist ℝ κ} {g : κ → (Fin n → ℝ) → ℝ}
    (hg_cont : ∀ y, Continuous (g y))
    (hg_eq : ∀ y (ω : StdSimplex ℝ (Fin n)), c ω y = g y (stdSimplexToEuclidean ω)) (y : κ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩) y else 0) * f p)
      (simplexRefMeasure (Fin n)) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n)) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  let p₀ : S := stdSimplexHomeomorphSimplex (Fin n) (StdSimplex.single (0 : Fin n))
  let projS : EuclideanSpace ℝ (Fin n) → S :=
    fun p ↦ ⟨if p ∈ S then p else p₀.1, by split_ifs with hp <;> [exact hp; exact p₀.2]⟩
  have hmeas_p : Measurable projS :=
    (Measurable.ite (measurableSet_closedSimplex n) measurable_id measurable_const).subtype_mk
  have hcont_c : Continuous fun ω : StdSimplex ℝ (Fin n) ↦ c ω y := by
    rw [show (fun ω : StdSimplex ℝ (Fin n) ↦ c ω y) =
        (g y) ∘ fun ω ↦ (ω.weights : Fin n → ℝ) from funext fun ω ↦ by
      rw [hg_eq y ω]
      exact congrArg (g y) (funext fun i ↦ stdSimplexToEuclidean_apply ω i)]
    exact (hg_cont y).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  have hmeas_c : Measurable fun p : EuclideanSpace ℝ (Fin n) ↦
      if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩) y else 0 := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) ↦
        if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
          c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩) y else 0) =
        fun p ↦ if p ∈ S then c ((stdSimplexHomeomorphSimplex (Fin n)).symm (projS p)) y
          else 0 from funext fun p ↦ by
      by_cases hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
      · have hpS : p ∈ S := hp
        rw [dite_eq_left hp, ite_eq_left hpS]
        exact congrArg (fun q : S ↦ c ((stdSimplexHomeomorphSimplex (Fin n)).symm q) y)
          (Subtype.ext (ite_eq_left hpS).symm)
      · rw [dite_eq_right hp, ite_eq_right (show p ∉ S from hp)]]
    exact Measurable.ite (measurableSet_closedSimplex n)
      (((hcont_c.comp (stdSimplexHomeomorphSimplex (Fin n)).symm.continuous).measurable).comp
        hmeas_p) measurable_const
  let B : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (hg_cont y).continuousOn
  refine (integrable_of_continuous_simplexRefMeasure hf).bdd_mul (c := max C 0)
    hmeas_c.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
  · rw [dite_eq_left hp, hg_eq y _]
    set ω := (stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩
    have hr_mem : (stdSimplexToEuclidean ω : Fin n → ℝ) ∈ B := fun i _ ↦ by
      rw [stdSimplexToEuclidean_apply]
      refine ⟨ω.nonneg i, ?_⟩
      calc ω.weights i ≤ ∑ j, ω.weights j :=
            Finset.single_le_sum (fun j _ ↦ ω.nonneg j) (Finset.mem_univ i)
        _ = 1 := ω.total_of_fintype
    exact (hC _ hr_mem).trans (le_max_left C 0)
  · rw [dite_eq_right hp, norm_zero]
    exact le_max_right C 0

attribute [-instance] Nat.decidableForallFin in
theorem integrable_multinomialDst_mul_dualDirichletDensity (n : ℕ) [NeZero n] (K : ℕ)
    {L : ℕ} (υ : MltK (Fin n) L) (m : MltK (Fin n) K) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        (multinomialDst K ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).toSignedDist m
      else 0) * dualDirichletDensity n υ p) (simplexRefMeasure (Fin n)) := by
  refine integrable_continuousChannel_mul_continuous (continuous_dualDirichletDensity n υ)
    (c := fun ω ↦ (multinomialDst K ω).toSignedDist)
    (g := fun ψ r ↦ MvPolynomial.eval r (multinomialVec ψ).1.1)
    (fun ψ ↦ MvPolynomial.continuous_eval (p := (multinomialVec ψ).1.1)) (fun ψ ω ↦ ?_) m
  rw [toSignedDist_apply, multinomialDst_weights_eq_eval_multinomialPoly,
    ← multinomialVec_poly]
  exact congrArg (fun x ↦ MvPolynomial.eval x _) (funext fun i ↦
    (stdSimplexToEuclidean_apply ω i).symm)

/-- Signed hypergeometric distribution `shg[K](υ) = mn[K] ≪ DDir(υ)` (`DualDirichletDef`
item 2). -/
def signedHypergeometricDst (n : ℕ) [NeZero n] (K : ℕ) {L : ℕ} (υ : MltK (Fin n) L) :
    Sgn (MltK (Fin n) K) :=
  continuousBind (dualDirichletDensity n υ) (fun ω ↦ (multinomialDst K ω).toSignedDist)
    (integrable_multinomialDst_mul_dualDirichletDensity n K υ)
    (simplexIntegral_dualDirichletDensity υ)

/-- Integral formula for `shg[K](υ)(m)` (`DualDirichletDef` item 2). -/
theorem signedHypergeometricDst_apply (n : ℕ) [NeZero n] (K : ℕ) {L : ℕ} (υ : MltK (Fin n) L)
    (m : MltK (Fin n) K) :
    signedHypergeometricDst n K υ m =
      simplexIntegral (Fin n) (fun r ↦
        MvPolynomial.eval r (multinomialVec m).1.1 * dualDirichletDensity n υ r) := by
  rw [signedHypergeometricDst, continuousBind_apply_of_continuous _ _
    (g := fun ψ r ↦ MvPolynomial.eval r (multinomialVec ψ).1.1) (fun ψ ω ↦ by
      rw [toSignedDist_apply, multinomialDst_weights_eq_eval_multinomialPoly,
        ← multinomialVec_poly]
      exact congrArg (fun x ↦ MvPolynomial.eval x _) (funext fun i ↦
        (stdSimplexToEuclidean_apply ω i).symm))]

end DualDirichletDef

/-! ### Conservative extension (`SgnDirichletHypgeomThm`, `SgnDirichletHypgeomCor`) -/

section SgnDirichletHypgeom

attribute [-instance] Nat.decidableForallFin in
private lemma continuousBind_congr_channel {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : (ι → ℝ) → ℝ} {c₁ c₂ : StdSimplex ℝ ι → SignedDist ℝ κ}
    (h : ∀ ω, c₁ ω = c₂ ω)
    (hc₁ : ∀ y, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c₁ ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p)
      (simplexRefMeasure ι))
    (hc₂ : ∀ y, Integrable (fun p : EuclideanSpace ℝ ι ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c₂ ((stdSimplexHomeomorphSimplex ι).symm ⟨p, hp⟩) y else 0) * f p)
      (simplexRefMeasure ι))
    (hf : simplexIntegral ι f = 1) :
    continuousBind f c₁ hc₁ hf = continuousBind f c₂ hc₂ hf := by
  ext y
  rw [continuousBind_apply, continuousBind_apply]
  congr 1
  funext p
  split_ifs with hp
  · rw [h]
  · rfl

attribute [-instance] Nat.decidableForallFin in
private lemma signedHypergeometricDst_bind_eq {n K L : ℕ} [NeZero n] (υ : MltK (Fin n) L)
    {κ : Type*} [Fintype κ] (d : MltK (Fin n) K → SignedDist ℝ κ)
    {c : StdSimplex ℝ (Fin n) → SignedDist ℝ κ}
    (hcomp : ∀ ω : StdSimplex ℝ (Fin n), (multinomialDst K ω).toSignedDist.bind d = c ω)
    (hc : ∀ y, Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩) y else 0) *
        dualDirichletDensity n υ p) (simplexRefMeasure (Fin n))) :
    (signedHypergeometricDst n K υ).bind d =
      continuousBind (dualDirichletDensity n υ) c hc
        (simplexIntegral_dualDirichletDensity υ) := by
  have hint_bind : ∀ y : κ,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
        (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
          ((multinomialDst K
            ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).toSignedDist.bind d) y
        else 0) * dualDirichletDensity n υ p) (simplexRefMeasure (Fin n)) := fun y ↦ by
    simpa [hcomp] using hc y
  rw [signedHypergeometricDst,
    continuousBind_bind d (integrable_multinomialDst_mul_dualDirichletDensity n K υ) hint_bind
      (simplexIntegral_dualDirichletDensity υ)]
  exact continuousBind_congr_channel hcomp hint_bind hc _

/-- Drawing all `L = ‖υ‖` balls from `shg[L](υ)` recovers the deterministic point mass `1|υ⟩`
(`SgnDirichletHypgeomThm`, first step). -/
theorem signedHypergeometricDst_self (n : ℕ) [NeZero n] {L : ℕ} (υ : MltK (Fin n) L) :
    signedHypergeometricDst n L υ = SignedDist.single υ := by
  classical
  ext m
  rw [signedHypergeometricDst_apply, SignedDist.single_apply]
  simp_rw [dualDirichletDensity_apply, dualMultinomialPoly_def]
  rw [← inner_HP_eq_simplexIntegral (multinomialVec m) (dualMultinomialVec υ),
    inner_multinomialVec_dualMultinomialVec]
  by_cases hm : m = υ <;> simp [hm, Ne.symm]

/-- Theorem `SgnDirichletHypgeomThm`: for `K ≤ ‖υ‖`, `shg[K](υ) = hg[K](υ)`. -/
theorem signedHypergeometricDst_eq_hypergeometricDstK (n : ℕ) [NeZero n] (K : ℕ) {L : ℕ}
    (hKL : K ≤ L) (υ : MltK (Fin n) L) :
    signedHypergeometricDst n K υ = (hypergeometricDstK K hKL υ).toSignedDist := by
  have hcomp : ∀ ω : StdSimplex ℝ (Fin n),
      (multinomialDst L ω).toSignedDist.bind (fun m ↦ (hypergeometricDstK K hKL m).toSignedDist) =
        (multinomialDst K ω).toSignedDist := fun ω ↦ by
    rw [← toSignedDist_dstBind, ← dstKleisliComp_apply]
    obtain ⟨M, hL⟩ := Nat.exists_eq_add_of_le hKL
    have hgen : ∀ N (hKN : K ≤ N), N = K + M →
        dstKleisliComp (hypergeometricDstK K hKN) (multinomialDst N) ω = multinomialDst K ω := by
      rintro N hKN rfl
      exact hypergeometric_kleisliComp_multinomial K M ω
    rw [hgen L hKL hL]
  calc
    signedHypergeometricDst n K υ
        = continuousBind (dualDirichletDensity n υ) (fun ω ↦ (multinomialDst K ω).toSignedDist)
            (integrable_multinomialDst_mul_dualDirichletDensity n K υ)
            (simplexIntegral_dualDirichletDensity υ) := rfl
    _ = (signedHypergeometricDst n L υ).bind
          (fun u ↦ (hypergeometricDstK K hKL u).toSignedDist) :=
        (signedHypergeometricDst_bind_eq υ
          (fun u ↦ (hypergeometricDstK K hKL u).toSignedDist) hcomp
          (integrable_multinomialDst_mul_dualDirichletDensity n K υ)).symm
    _ = (SignedDist.single υ).bind (fun u ↦ (hypergeometricDstK K hKL u).toSignedDist) := by
        rw [signedHypergeometricDst_self]
    _ = (hypergeometricDstK K hKL υ).toSignedDist :=
        SignedDist.single_bind υ _

/-- When `K ≤ L`, `shg[K](υ)` has nonnegative probabilities everywhere
(`SgnDirichletHypgeomThm`). -/
theorem signedHypergeometricDst_nonneg_of_le (n : ℕ) [NeZero n] (K : ℕ) {L : ℕ}
    (hKL : K ≤ L) (υ : MltK (Fin n) L) (m : MltK (Fin n) K) :
    0 ≤ signedHypergeometricDst n K υ m := by
  rw [signedHypergeometricDst_eq_hypergeometricDstK n K hKL υ, toSignedDist_apply]
  exact (hypergeometricDstK K hKL υ).nonneg m

/-- Corollary `SgnDirichletHypgeomCor` item 1 (`SgnDirichletHypgeomCorPow`): for `m ≤_K υ`,
`∫_{Δ^n} r^m · d_υ(r) dr = υ! · (L - K)! / ((υ - m)! · L!)`. -/
theorem simplexIntegral_pow_mul_dualDirichletDensity {n K L : ℕ} [NeZero n]
    (υ : MltK (Fin n) L) (m : MltK (Fin n) K) (hm : m.1 ≤ υ.1) :
    simplexIntegral (Fin n) (fun r ↦ (∏ i : Fin n, r i ^ m.1 i) * dualDirichletDensity n υ r) =
      (mltFact υ.1 : ℝ) * ((L - K)! : ℝ) / ((mltFact (υ.1 - m.1) : ℝ) * (L ! : ℝ)) := by
  classical
  have hKL : K ≤ L := by
    have hadd := congrArg mltSize (tsub_add_cancel_of_le hm)
    rw [mltSize_add, υ.2, m.2] at hadd
    omega
  have hpow : (fun r : Fin n → ℝ ↦ (∏ i : Fin n, r i ^ m.1 i) * dualDirichletDensity n υ r) =
      fun r ↦ (mltCoeff m.1 : ℝ)⁻¹ *
        (MvPolynomial.eval r (multinomialVec m).1.1 * dualDirichletDensity n υ r) := by
    ext r
    rw [eval_multinomialVec]
    have hc_ne : (mltCoeff m.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltCoeff_pos m.1).ne'
    field_simp [hc_ne]
  rw [hpow, simplexIntegral_def, integral_const_mul,
    ← simplexIntegral_def (f := fun r ↦
      MvPolynomial.eval r (multinomialVec m).1.1 * dualDirichletDensity n υ r),
    ← signedHypergeometricDst_apply, signedHypergeometricDst_eq_hypergeometricDstK n K hKL υ,
    toSignedDist_apply, hypergeometricDstK_weights_apply,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot,
    mltCoeff_cast_eq_div, m.2, mltChoose_cast_eq_div_of_le hm]
  have hch : (L.choose K : ℝ) = (L ! : ℝ) / ((K ! : ℝ) * ((L - K)! : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hKL :
        L.choose K * (K ! * (L - K)!) = L !)
  rw [hch]
  have h1 : (K ! : ℝ) ≠ 0 := by positivity
  have h2 : ((L - K)! : ℝ) ≠ 0 := by positivity
  have h3 : (L ! : ℝ) ≠ 0 := by positivity
  have h4 : (mltFact m.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero m.1)
  have h5 : (mltFact υ.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero υ.1)
  have h6 : (mltFact (υ.1 - m.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero (υ.1 - m.1))
  field_simp [h1, h2, h3, h4, h5, h6]

/-- Corollary `SgnDirichletHypgeomCor` item 2 (`SgnDirichletHypgeomCorVar`) on `i ∈ supp(υ)`:
`∫_{Δ^n} r_i · d_υ(r) dr = flrn(υ)(i)`. -/
theorem simplexIntegral_coord_mul_dualDirichletDensity_of_mem {n L : ℕ} [NeZero n]
    (hL : 1 ≤ L) (υ : MltK (Fin n) L) {i : Fin n} (hi : i ∈ υ.1.support) :
    simplexIntegral (Fin n) (fun r ↦ r i * dualDirichletDensity n υ r) =
      (flrnK hL υ).weights i := by
  classical
  let m : MltK (Fin n) 1 := ⟨Finsupp.single i 1, mltSize_single i 1⟩
  have hυi : 1 ≤ υ.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hm : m.1 ≤ υ.1 := fun j ↦ by
    change Finsupp.single i 1 j ≤ υ.1 j
    rw [Finsupp.single_apply]
    split_ifs with hj
    · subst hj; exact hυi
    · exact Nat.zero_le _
  have hprod : ∀ r : Fin n → ℝ, ∏ j : Fin n, r j ^ m.1 j = r i := fun r ↦ by
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by
      simp [m, Finsupp.single_eq_of_ne hj]) (by simp)]
    simp [m]
  rw [show (fun r : Fin n → ℝ ↦ r i * dualDirichletDensity n υ r) =
      fun r ↦ (∏ j : Fin n, r j ^ m.1 j) * dualDirichletDensity n υ r from
    funext fun r ↦ by rw [hprod r]]
  rw [simplexIntegral_pow_mul_dualDirichletDensity υ m hm, flrnK_weights_apply]
  have hfact_υ : (mltFact υ.1 : ℝ) = (υ.1 i : ℝ) * (mltFact (υ.1 - m.1) : ℝ) := by
    rw [mltFact_eq_prod_fintype, mltFact_eq_prod_fintype,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Nat.cast_mul, Nat.cast_mul]
    have hfirst : ((υ.1 i)! : ℝ) = (υ.1 i : ℝ) * (((υ.1 i - 1)! : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : υ.1 i ≠ 0)).symm
    have hrest :
        ∏ j ∈ Finset.univ.erase i, ((υ.1 j)! : ℝ) =
          ∏ j ∈ Finset.univ.erase i, (((υ.1 - m.1) j)! : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [m, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfirst, mul_assoc]
    congr 1
    simp only [m, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    simpa [Nat.cast_prod] using hrest
  have hfact_L : (L ! : ℝ) = (L : ℝ) * ((L - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : L ≠ 0)).symm
  rw [hfact_υ, hfact_L]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL1_ne : ((L - 1)! : ℝ) ≠ 0 := by positivity
  have hm_ne : (mltFact (υ.1 - m.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero _)
  field_simp [hL_ne, hL1_ne, hm_ne]

/-- Corollary `SgnDirichletHypgeomCor` item 2 (`SgnDirichletHypgeomCorVar`) for every
coordinate `i : Fin n`: `∫_{Δ^n} r_i · d_υ(r) dr = flrn(υ)(i)`. -/
theorem simplexIntegral_coord_mul_dualDirichletDensity {n L : ℕ} [NeZero n]
    (hL : 1 ≤ L) (υ : MltK (Fin n) L) (i : Fin n) :
    simplexIntegral (Fin n) (fun r ↦ r i * dualDirichletDensity n υ r) =
      (flrnK hL υ).weights i := by
  classical
  by_cases hi : i ∈ υ.1.support
  · exact simplexIntegral_coord_mul_dualDirichletDensity_of_mem hL υ hi
  · have hυ0 : υ.1 i = 0 := Finsupp.notMem_support_iff.mp hi
    let m : MltK (Fin n) 1 := ⟨Finsupp.single i 1, mltSize_single i 1⟩
    have hev : ∀ r : Fin n → ℝ, r i = MvPolynomial.eval r (multinomialVec m).1.1 := fun r ↦ by
      rw [eval_multinomialVec, mltCoeff_def, mltSize_single, mltFact_single, Nat.factorial_one,
        Nat.div_one, Nat.cast_one, one_mul, Finset.prod_eq_single i
          (fun j _ hj ↦ by simp [m, Finsupp.single_eq_of_ne hj]) (by simp)]
      simp [m]
    rw [show (fun r : Fin n → ℝ ↦ r i * dualDirichletDensity n υ r) =
        fun r ↦ MvPolynomial.eval r (multinomialVec m).1.1 * dualDirichletDensity n υ r from
      funext fun r ↦ by rw [hev r]]
    rw [← signedHypergeometricDst_apply, signedHypergeometricDst_eq_hypergeometricDstK n 1 hL υ,
      toSignedDist_apply, hypergeometricDstK_weights_apply, flrnK_weights_apply, hυ0,
      Nat.cast_zero, zero_div]
    refine ite_eq_right_iff.mpr fun hm ↦ ?_
    have h1 := hm i
    simp [m, hυ0] at h1

end SgnDirichletHypgeom

/-! ### Dual Dirichlet properties (`SgnDirichletProp`) -/

section SgnDirichletProp

/-- The empty multiset `0 ∈ M[0](Fin n)` (`SgnDirichletProp` item 1). -/
def zeroMlt (n : ℕ) : MltK (Fin n) 0 :=
  ⟨0, mltSize_zero⟩

theorem eq_zeroMlt {n : ℕ} (m : MltK (Fin n) 0) : m = zeroMlt n :=
  Subtype.ext ((mltSize_eq_zero_iff m.1).mp m.2)

/-- Proposition `SgnDirichletProp` item 1 (`SgnDirichletPropZero`): `d_0(r) = (n - 1)!`. -/
theorem dualDirichletDensity_zero (n : ℕ) [NeZero n] (r : Fin n → ℝ) :
    dualDirichletDensity n (zeroMlt n) r = ((n - 1)! : ℝ) := by
  have hFS : factSumMat n 0 = 1 := by
    ext u v
    rw [eq_zeroMlt u, eq_zeroMlt v, factSumMat_apply, Matrix.one_apply_eq]
    simp [zeroMlt]
  have hFS_inv : (factSumMat n 0)⁻¹ = 1 := by
    rw [hFS, inv_one]
  have hc00 : dualCoeffMat n 0 (zeroMlt n) (zeroMlt n) = ((n - 1)! : ℝ) := by
    rw [dualCoeffMat_apply, hFS_inv, Matrix.one_apply_eq]
    simp [zeroMlt, mltCoeff_def]
  have hvec : dualMultinomialVec (zeroMlt n) = ((n - 1)! : ℝ) • monomialVec (zeroMlt n) := by
    rw [dualMultinomialVec_eq_sum_monomialVec,
      Finset.sum_eq_single (zeroMlt n) (fun u _ hu ↦ absurd (eq_zeroMlt u) hu)
        (fun h ↦ absurd (Finset.mem_univ _) h), hc00]
  rw [dualDirichletDensity_apply, dualMultinomialPoly_def, hvec,
    SimplexHomogPoly.toSubmodule_smul, SetLike.val_smul, smul_eval, eval_monomialVec]
  simp [zeroMlt]

/-- Proposition `SgnDirichletProp` item 1 (`SgnDirichletPropZero`):
`d_0 = dir(1)` on `Fin n → ℝ`. -/
theorem dualDirichletDensity_zero_eq_dirichletDensity_ones (n : ℕ) [NeZero n] :
    dualDirichletDensity n (zeroMlt n) = dirichletDensity n onesFullMlt := by
  ext r
  rw [dualDirichletDensity_zero, dirichletDensity_ones]

/-- Proposition `SgnDirichletProp` item 1 (`SgnDirichletPropZero`):
`DDir(0) = Dir(1)` as measures on every measurable subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem dualDirichletMeasure_zero_apply (n : ℕ) [NeZero n]
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    dualDirichletMeasure n (zeroMlt n) s = (dirichletDst n onesFullMlt).real s := by
  rw [dualDirichletMeasure_def, signedSimplexMeasure_apply (Fin n)
      (integrable_of_continuous_simplexRefMeasure (continuous_dualDirichletDensity n (zeroMlt n)))
      hs,
    dualDirichletDensity_zero_eq_dirichletDensity_ones, ← dirichletDst_real_apply]

/-- `signedSimplexMeasure` form of `dualDirichletMeasure_zero_apply`. -/
theorem signedSimplexMeasure_dualDirichletDensity_zero (n : ℕ) [NeZero n]
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    signedSimplexMeasure (Fin n) (dualDirichletDensity n (zeroMlt n)) s =
      (dirichletDst n onesFullMlt).real s :=
  dualDirichletMeasure_zero_apply n hs

attribute [-instance] Nat.decidableForallFin in
theorem integrable_sample_mul_dualDirichletDensity (n : ℕ) [NeZero n] {L : ℕ}
    (υ : MltK (Fin n) L) (i : Fin n) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 then
        ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩).toSignedDist i else 0) *
        dualDirichletDensity n υ p) (simplexRefMeasure (Fin n)) :=
  integrable_continuousChannel_mul_continuous (continuous_dualDirichletDensity n υ)
    (c := fun ω : StdSimplex ℝ (Fin n) ↦ ω.toSignedDist)
    (g := fun j r ↦ r j) (fun j ↦ continuous_apply j)
    (fun j ω ↦ by simp [toSignedDist_apply, stdSimplexToEuclidean_apply]) i

attribute [-instance] Nat.decidableForallFin in
/-- Proposition `SgnDirichletProp` item 2 (`SgnDirichletPropSample`):
sampling from `DDir(υ)` gives `flrn(υ)`. -/
theorem continuousBind_dualDirichletDensity_sample (n : ℕ) [NeZero n] {L : ℕ}
    (hL : 1 ≤ L) (υ : MltK (Fin n) L)
    (hc : ∀ i, Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 then
        ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩).toSignedDist i else 0) *
        dualDirichletDensity n υ p) (simplexRefMeasure (Fin n)))
    (hf : simplexIntegral (Fin n) (dualDirichletDensity n υ) = 1) :
    continuousBind (dualDirichletDensity n υ) (fun ω ↦ ω.toSignedDist) hc hf =
      (flrnK hL υ).toSignedDist := by
  ext i
  rw [continuousBind_apply_of_continuous _ _ (g := fun j r ↦ r j)
      (fun j ω ↦ by simp [toSignedDist_apply, stdSimplexToEuclidean_apply]),
    simplexIntegral_coord_mul_dualDirichletDensity hL υ i, toSignedDist_apply]

end SgnDirichletProp

/-! ### Signed hypergeometric channel properties (`SgnHypgeomProp`) -/

section SgnHypgeomProp

/-- Proposition `SgnHypgeomProp` item 1: `shg[K](0) = uf_{M[K](Fin n)}`. -/
theorem signedHypergeometricDst_zero (n : ℕ) [NeZero n] (K : ℕ) :
    signedHypergeometricDst n K (zeroMlt n) = (uniformDst (MltK (Fin n) K)).toSignedDist := by
  ext m
  rw [signedHypergeometricDst_apply, dualDirichletDensity_zero_eq_dirichletDensity_ones,
    ← continuousBind_apply_of_continuous
      (integrable_multinomialDst_mul_dirichletDensity n K onesFullMlt)
      (simplexIntegral_dirichletDensity n onesFullMlt)
      (g := fun ψ r ↦ MvPolynomial.eval r (multinomialVec ψ).1.1) (fun ψ ω ↦ by
        rw [toSignedDist_apply, multinomialDst_weights_eq_eval_multinomialPoly,
          ← multinomialVec_poly]
        exact congrArg (fun x ↦ MvPolynomial.eval x _) (funext fun i ↦
          (stdSimplexToEuclidean_apply ω i).symm)),
    continuousBind_uniformSimplexDensity_multinomialDst]

/-- Proposition `SgnHypgeomProp` item 2: `flrn ⊙ shg[K] = flrn`. -/
theorem flrn_kleisliComp_signedHypergeometricDst (n : ℕ) [NeZero n] {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) (υ : MltK (Fin n) L) :
    SignedDist.kleisliComp (fun m ↦ (flrnK hK m).toSignedDist)
        (signedHypergeometricDst n K (L := L)) υ =
      (flrnK hL υ).toSignedDist := by
  rw [SignedDist.kleisliComp_apply, signedHypergeometricDst_bind_eq υ
    (fun m ↦ (flrnK hK m).toSignedDist)
    (fun ω ↦ by
      rw [← toSignedDist_dstBind, ← dstKleisliComp_apply, flrn_kleisliComp_multinomial hK ω,
        sampleChannel_apply])
    (integrable_sample_mul_dualDirichletDensity n υ)]
  exact continuousBind_dualDirichletDensity_sample n hL υ _ _

theorem signedHypergeometricDst_kleisliComp_multinomial_le (n : ℕ) [NeZero n] {K N : ℕ}
    (hKN : K ≤ N) (ω : StdSimplex ℝ (Fin n)) :
    SignedDist.kleisliComp (signedHypergeometricDst n K (L := N))
        (fun ω' ↦ (multinomialDst N ω').toSignedDist) ω =
      (multinomialDst K ω).toSignedDist := by
  rw [SignedDist.kleisliComp_apply]
  calc
    (multinomialDst N ω).toSignedDist.bind (signedHypergeometricDst n K (L := N))
        = (multinomialDst N ω).toSignedDist.bind
            (fun v ↦ (hypergeometricDstK K hKN v).toSignedDist) :=
          SignedDist.bind_congr rfl fun v _ ↦
            signedHypergeometricDst_eq_hypergeometricDstK n K hKN v
    _ = (dstKleisliComp (hypergeometricDstK K hKN) (multinomialDst N) ω).toSignedDist := by
          rw [← toSignedDist_dstBind, ← dstKleisliComp_apply]
    _ = (multinomialDst K ω).toSignedDist := by
          obtain ⟨M, hN⟩ := Nat.exists_eq_add_of_le hKN
          have hgen : ∀ N' (hKN' : K ≤ N'), N' = K + M →
              dstKleisliComp (hypergeometricDstK K hKN') (multinomialDst N') ω =
                multinomialDst K ω := by
            rintro N' hKN' rfl
            exact hypergeometric_kleisliComp_multinomial K M ω
          rw [hgen N hKN hN]

/-- Proposition `SgnHypgeomProp` item 3: `shg[K] ⊙ mn[L + K] = mn[K]`. -/
theorem signedHypergeometricDst_kleisliComp_multinomial (n : ℕ) [NeZero n] (K L : ℕ)
    (ω : StdSimplex ℝ (Fin n)) :
    SignedDist.kleisliComp (signedHypergeometricDst n K (L := L + K))
        (fun ω' ↦ (multinomialDst (L + K) ω').toSignedDist) ω =
      (multinomialDst K ω).toSignedDist :=
  signedHypergeometricDst_kleisliComp_multinomial_le n (Nat.le_add_left K L) ω

/-- Proposition `SgnHypgeomProp` item 4: `shg[K] ⊙ shg[K + L] = shg[K]`. -/
theorem signedHypergeometricDst_kleisliComp_signedHypergeometricDst (n : ℕ) [NeZero n]
    (K L M : ℕ) (υ : MltK (Fin n) M) :
    SignedDist.kleisliComp (signedHypergeometricDst n K (L := K + L))
        (signedHypergeometricDst n (K + L) (L := M)) υ =
      signedHypergeometricDst n K υ := by
  rw [SignedDist.kleisliComp_apply]
  exact signedHypergeometricDst_bind_eq υ (signedHypergeometricDst n K (L := K + L))
    (fun ω ↦ by
      have h := signedHypergeometricDst_kleisliComp_multinomial_le n (Nat.le_add_right K L) ω
      simpa only [SignedDist.kleisliComp_apply] using h)
    (integrable_multinomialDst_mul_dualDirichletDensity n K υ)

/-- Proposition `SgnHypgeomProp` item 5: `DD ⊙ shg[K + 1] = shg[K]`. -/
theorem drawDelete_kleisliComp_signedHypergeometricDst (n : ℕ) [NeZero n] (K M : ℕ)
    (υ : MltK (Fin n) M) :
    SignedDist.kleisliComp (fun w ↦ (drawDelete w).toSignedDist)
        (signedHypergeometricDst n (K + 1) (L := M)) υ =
      signedHypergeometricDst n K υ := by
  rw [SignedDist.kleisliComp_apply]
  exact signedHypergeometricDst_bind_eq υ (fun w ↦ (drawDelete w).toSignedDist)
    (fun ω ↦ by
      rw [← toSignedDist_dstBind, ← dstKleisliComp_apply, drawDelete_kleisliComp_multinomial K ω])
    (integrable_multinomialDst_mul_dualDirichletDensity n K υ)

/-- Counterexample showing `shg[K] ⊙ DD = shg[K]` fails in general (`SgnHypgeomSec`):
for `υ = 1|0⟩ ∈ M[1](Fin 2)`, deleting the ball yields `0` and then overdrawing `1` ball gives
the uniform distribution `1/2 |0⟩ + 1/2 |1⟩ ≠ 1|1|0⟩⟩ = shg[1](1|0⟩)`. -/
theorem signedHypergeometricDst_kleisliComp_drawDelete_ne :
    ∃ (υ : MltK (Fin 2) 1),
      SignedDist.kleisliComp (signedHypergeometricDst 2 1 (L := 0))
          (fun w ↦ (drawDelete w).toSignedDist) υ ≠
        signedHypergeometricDst 2 1 υ := by
  let υ : MltK (Fin 2) 1 := ⟨Finsupp.single 0 1, mltSize_single 0 1⟩
  refine ⟨υ, fun heq ↦ ?_⟩
  have hdd : (drawDelete υ).toSignedDist = SignedDist.single (zeroMlt 2) := by
    ext w
    rw [eq_zeroMlt w, SignedDist.single_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      toSignedDist_apply]
    have htot := (drawDelete υ).total_of_fintype
    rw [Finset.sum_eq_single (zeroMlt 2) (fun u _ hu ↦ absurd (eq_zeroMlt u) hu)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at htot
    exact htot
  have hlhs : SignedDist.kleisliComp (signedHypergeometricDst 2 1 (L := 0))
      (fun w ↦ (drawDelete w).toSignedDist) υ = (uniformDst (MltK (Fin 2) 1)).toSignedDist := by
    rw [SignedDist.kleisliComp_apply, hdd, SignedDist.single_bind,
      signedHypergeometricDst_zero 2 1]
  have hrhs : signedHypergeometricDst 2 1 υ = SignedDist.single υ :=
    signedHypergeometricDst_self 2 υ
  have hval := congrArg (fun σ : Sgn (MltK (Fin 2) 1) ↦ σ υ) heq
  rw [hlhs, hrhs, toSignedDist_apply, uniformDst_weights_apply, card_mltK (Fin 2) 1,
    Fintype.card_fin, SignedDist.single_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hval
  norm_num at hval

end SgnHypgeomProp

/-! ### Section 8: Dual multinomial channel and Bayesian inversion (`DualBaseDstDef`,
`SgnHypergeomDaggerThm`) -/

section DaggerSec

/-- Dual multinomial signed distribution `dmn[K](ω) ∈ S(M[K](Fin n))` (`DualBaseDstDef`):
`dmn[K](ω) = ∑_{m ∈ M[K](Fin n)} (K! / (K + n - 1)!) · D_m(ω) |m⟩`. -/
def dualMultinomialDst (n K : ℕ) [NeZero n] (ω : StdSimplex ℝ (Fin n)) :
    Sgn (MltK (Fin n) K) where
  weights :=
    Finsupp.equivFunOnFinite.symm fun m ↦
      ((K ! : ℝ) / ((K + n - 1)! : ℝ)) * MvPolynomial.eval ω.weights (dualMultinomialPoly m)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← Finset.mul_sum, sum_dualMultinomialPoly_eval n K ω.total_of_fintype]
    have hK : (K ! : ℝ) ≠ 0 := by positivity
    have hKn : (((K + n - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hK, hKn]

@[simp]
theorem dualMultinomialDst_apply (n K : ℕ) [NeZero n] (ω : StdSimplex ℝ (Fin n))
    (m : MltK (Fin n) K) :
    dualMultinomialDst n K ω m =
      ((K ! : ℝ) / ((K + n - 1)! : ℝ)) * MvPolynomial.eval ω.weights (dualMultinomialPoly m) := by
  rw [← SignedDist.weights_apply, dualMultinomialDst]
  simp

attribute [-instance] Nat.decidableForallFin in
theorem integrable_dualMultinomialDst_mul_dirichletDensity (n K : ℕ) [NeZero n]
    (υ : FullMlt (Fin n)) (m : MltK (Fin n) K) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        dualMultinomialDst n K ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩) m else 0) *
        dirichletDensity n υ p) (simplexRefMeasure (Fin n)) := by
  refine integrable_continuousChannel_mul_continuous (continuous_dirichletDensity n υ)
    (c := dualMultinomialDst n K)
    (g := fun u r ↦
      ((K ! : ℝ) / ((K + n - 1)! : ℝ)) * MvPolynomial.eval r (dualMultinomialPoly u))
    (fun u ↦ continuous_const.mul (MvPolynomial.continuous_eval (p := dualMultinomialPoly u)))
    (fun u ω ↦ ?_) m
  rw [dualMultinomialDst_apply]
  congr 1
  exact congrArg (fun x ↦ MvPolynomial.eval x _) (funext fun i ↦
    (stdSimplexToEuclidean_apply ω i).symm)

/-- Composite channel `dmn[K] ⊙ Dir(1 + -) : M[L](Fin n) ⇝ S(M[K](Fin n))` appearing in
Theorem `SgnHypergeomDaggerThm` (`Dirichlet-Swap.tikz`). -/
def dualMultinomialDirichletChannel (n K L : ℕ) [NeZero n] (ψ : MltK (Fin n) L) :
    Sgn (MltK (Fin n) K) :=
  continuousBind (dirichletDensity n (fullMltAdd onesFullMlt ψ.1)) (dualMultinomialDst n K)
    (integrable_dualMultinomialDst_mul_dirichletDensity n K (fullMltAdd onesFullMlt ψ.1))
    (simplexIntegral_dirichletDensity n (fullMltAdd onesFullMlt ψ.1))

theorem dualMultinomialDirichletChannel_apply (n K L : ℕ) [NeZero n] (ψ : MltK (Fin n) L)
    (m : MltK (Fin n) K) :
    dualMultinomialDirichletChannel n K L ψ m =
      simplexIntegral (Fin n) (fun r ↦
        (((K ! : ℝ) / ((K + n - 1)! : ℝ)) * MvPolynomial.eval r (dualMultinomialPoly m)) *
          dirichletDensity n (fullMltAdd onesFullMlt ψ.1) r) := by
  rw [dualMultinomialDirichletChannel, continuousBind_apply_of_continuous _ _
    (g := fun u r ↦
      ((K ! : ℝ) / ((K + n - 1)! : ℝ)) * MvPolynomial.eval r (dualMultinomialPoly u))
    (fun u ω ↦ by
      rw [dualMultinomialDst_apply]
      congr 1
      exact congrArg (fun x ↦ MvPolynomial.eval x _) (funext fun i ↦
        (stdSimplexToEuclidean_apply ω i).symm))]

private lemma dirichletDensity_onesAdd_apply {n L : ℕ} (ψ : MltK (Fin n) L)
    (r : Fin n → ℝ) :
    dirichletDensity n (fullMltAdd onesFullMlt ψ.1) r =
      (((L + n - 1)! : ℕ) : ℝ) / (mltFact ψ.1 : ℝ) * ∏ i : Fin n, r i ^ ψ.1 i := by
  rw [dirichletDensity_apply]
  have hsz : mltSize (fullMltAdd onesFullMlt ψ.1).1 = L + n := by
    rw [fullMltAdd_val, onesFullMlt_val, mltSize_add, mltSize_onesMlt, Fintype.card_fin, ψ.2,
      add_comm]
  have hsub : (fullMltAdd onesFullMlt ψ.1).1 - onesMlt (Fin n) = ψ.1 := by
    ext i
    simp
  have hprod : ∏ i : Fin n, r i ^ ((fullMltAdd onesFullMlt ψ.1).1 i - 1) =
      ∏ i : Fin n, r i ^ ψ.1 i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hsz, hsub, hprod]

private lemma card_mltK_inv (n M : ℕ) [NeZero n] :
    (Fintype.card (MltK (Fin n) M) : ℝ)⁻¹ =
      ((M ! : ℝ) * ((n - 1)! : ℝ)) / (((M + n - 1)! : ℕ) : ℝ) := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [card_mltK (Fin n) M, Fintype.card_fin]
  have hsub : n + M - 1 - M = n - 1 := by omega
  have hch : (((n + M - 1).choose M : ℕ) : ℝ) =
      (((M + n - 1)! : ℕ) : ℝ) / ((M ! : ℝ) * ((n - 1)! : ℝ)) := by
    rw [eq_div_iff (by positivity), Nat.add_comm M n]
    exact_mod_cast (by
      rw [← hsub, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega) :
        (n + M - 1).choose M * (M ! * (n - 1)!) = (n + M - 1)!)
  rw [hch, inv_div]

/-- Entrywise string-diagram swap identity (`SgnHypergeomDaggerThm` item 1, L2078–2105). -/
theorem sgnHypergeomDagger_graph_entry_eq (n K L : ℕ) [NeZero n]
    (m : MltK (Fin n) K) (ψ : MltK (Fin n) L) :
    ((SignedDist.uniform ℝ (MltK (Fin n) L)).graphLeft
        (dualMultinomialDirichletChannel n K L)) (m, ψ) =
      ((SignedDist.uniform ℝ (MltK (Fin n) K)).graphRight
        (signedHypergeometricDst n L (L := K))) (m, ψ) := by
  rw [SignedDist.graphLeft_apply, SignedDist.graphRight_apply, SignedDist.uniform_apply,
    SignedDist.uniform_apply, dualMultinomialDirichletChannel_apply,
    signedHypergeometricDst_apply]
  simp_rw [dirichletDensity_onesAdd_apply, dualDirichletDensity_apply]
  have hintL :
      simplexIntegral (Fin n) (fun r ↦
        (((K ! : ℝ) / ((K + n - 1)! : ℝ)) * MvPolynomial.eval r (dualMultinomialPoly m)) *
          ((((L + n - 1)! : ℕ) : ℝ) / (mltFact ψ.1 : ℝ) * ∏ i : Fin n, r i ^ ψ.1 i)) =
        (((K ! : ℝ) / ((K + n - 1)! : ℝ)) *
          ((((L + n - 1)! : ℕ) : ℝ) / (mltFact ψ.1 : ℝ))) *
          simplexIntegral (Fin n) (fun r ↦
            MvPolynomial.eval r (dualMultinomialPoly m) * ∏ i : Fin n, r i ^ ψ.1 i) := by
    rw [simplexIntegral_def, simplexIntegral_def, ← integral_const_mul]
    congr 1; funext p; ring
  have hintR :
      simplexIntegral (Fin n) (fun r ↦
        MvPolynomial.eval r (multinomialVec ψ).1.1 *
          MvPolynomial.eval r (dualMultinomialPoly m)) =
        (mltCoeff ψ.1 : ℝ) * simplexIntegral (Fin n) (fun r ↦
          MvPolynomial.eval r (dualMultinomialPoly m) * ∏ i : Fin n, r i ^ ψ.1 i) := by
    rw [simplexIntegral_def, simplexIntegral_def, ← integral_const_mul]
    congr 1; funext p; rw [eval_multinomialVec]; ring
  rw [card_mltK_inv n L, card_mltK_inv n K, hintL, hintR, mltCoeff_cast_eq_div, ψ.2]
  have h1 : (L ! : ℝ) ≠ 0 := by positivity
  have h2 : (K ! : ℝ) ≠ 0 := by positivity
  have h3 : ((n - 1)! : ℝ) ≠ 0 := by positivity
  have h4 : (((L + n - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  have h5 : (((K + n - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  have h6 : (mltFact ψ.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero ψ.1)
  field_simp [h1, h2, h3, h4, h5, h6]

/-- Theorem `SgnHypergeomDaggerThm` item 1 (`Dirichlet-Swap.tikz`): equality of joint
distributions swapping dual and ordinary Dirichlet distributions. -/
theorem sgnHypergeomDagger_graph_eq (n K L : ℕ) [NeZero n] :
    (SignedDist.uniform ℝ (MltK (Fin n) L)).graphLeft (dualMultinomialDirichletChannel n K L) =
      (SignedDist.uniform ℝ (MltK (Fin n) K)).graphRight
        (signedHypergeometricDst n L (L := K)) := by
  ext ⟨m, ψ⟩
  exact sgnHypergeomDagger_graph_entry_eq n K L m ψ

/-- Pushforward marginal of `dmn[K] ⊙ Dir(1 + -)` under the uniform prior on `M[L](Fin n)`
is the uniform distribution on `M[K](Fin n)`. -/
theorem uniform_bind_dualMultinomialDirichletChannel (n K L : ℕ) [NeZero n] :
    (SignedDist.uniform ℝ (MltK (Fin n) L)).bind (dualMultinomialDirichletChannel n K L) =
      SignedDist.uniform ℝ (MltK (Fin n) K) := by
  classical
  have hfstL :
      ((SignedDist.uniform ℝ (MltK (Fin n) L)).graphLeft
          (dualMultinomialDirichletChannel n K L)).map Prod.fst =
        (SignedDist.uniform ℝ (MltK (Fin n) L)).bind (dualMultinomialDirichletChannel n K L) := by
    ext m
    rw [SignedDist.map_apply_fintype, SignedDist.bind_apply_fintype, Finset.sum_filter,
      Fintype.sum_prod_type]
    simp_rw [SignedDist.graphLeft_apply]
    rw [Finset.sum_eq_single m (fun u _ hu ↦ Finset.sum_eq_zero fun ψ _ ↦ by simp [hu])
      (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp
  have hfstR :
      ((SignedDist.uniform ℝ (MltK (Fin n) K)).graphRight
          (signedHypergeometricDst n L (L := K))).map Prod.fst =
        SignedDist.uniform ℝ (MltK (Fin n) K) := by
    ext m
    rw [SignedDist.map_apply_fintype, Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [SignedDist.graphRight_apply]
    rw [Finset.sum_eq_single m (fun u _ hu ↦ Finset.sum_eq_zero fun ψ _ ↦ by simp [hu])
      (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp [← Finset.mul_sum, SignedDist.sum_fintype]
  rw [← hfstL, sgnHypergeomDagger_graph_eq n K L, hfstR]

/-- Theorem `SgnHypergeomDaggerThm` item 2: `shg[L]` is a Bayesian inversion (dagger) of
`dmn[K] ⊙ Dir(1 + -)` with respect to the uniform prior `uf_{M[L](Fin n)}`. -/
theorem isSignedDagger_dualMultinomialDirichletChannel (n K L : ℕ) [NeZero n] :
    IsSignedDagger (dualMultinomialDirichletChannel n K L)
      (SignedDist.uniform ℝ (MltK (Fin n) L))
      (signedHypergeometricDst n L (L := K)) := by
  rw [isSignedDagger_iff]
  intro ψ m
  rw [uniform_bind_dualMultinomialDirichletChannel n K L]
  have h := congrArg (fun σ : Sgn (MltK (Fin n) K × MltK (Fin n) L) ↦ σ (m, ψ))
    (sgnHypergeomDagger_graph_eq n K L)
  simpa [SignedDist.graphLeft_apply, SignedDist.graphRight_apply] using h

theorem uniform_bind_dualMultinomialDirichletChannel_ne_zero (n K L : ℕ) [NeZero n]
    (m : MltK (Fin n) K) :
    ((SignedDist.uniform ℝ (MltK (Fin n) L)).bind (dualMultinomialDirichletChannel n K L)) m ≠
      0 := by
  rw [uniform_bind_dualMultinomialDirichletChannel n K L, SignedDist.uniform_apply]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Uniqueness form of Theorem `SgnHypergeomDaggerThm` item 2:
`shg[L] = (dmn[K] ⊙ Dir(1 + -))†_{uf_{M[L](Fin n)}}`. -/
theorem signedHypergeometricDst_eq_signedDagger (n K L : ℕ) [NeZero n] :
    signedHypergeometricDst n L (L := K) =
      signedDagger (dualMultinomialDirichletChannel n K L)
        (SignedDist.uniform ℝ (MltK (Fin n) L))
        (uniform_bind_dualMultinomialDirichletChannel_ne_zero n K L) :=
  eq_signedDagger_of_isSignedDagger (dualMultinomialDirichletChannel n K L)
    (SignedDist.uniform ℝ (MltK (Fin n) L))
    (uniform_bind_dualMultinomialDirichletChannel_ne_zero n K L)
    (isSignedDagger_dualMultinomialDirichletChannel n K L)

end DaggerSec

end Papers.arxiv_2312_12453
