module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "A descent subgradient method using Mifflin line search for nonsmooth nonconvex
   optimization", arXiv:2304.04028, https://arxiv.org/abs/2304.04028. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04028.ApproxStationary

/-! # Global Convergence to a Clarke Stationary Point (`arXiv:2304.04028`)

This module formalizes Section 5 of the paper:
- the outer iterative scheme Algorithm 3, repeatedly invoking Algorithm 2 (`DG-SP`)
  with sequences `δ ν → 0` and `ε ν → 0` (parameterized by an arbitrary valid working-set reset
  rule `prune`);
- finite termination of Algorithm 3 (`alg3Gen_stops_of_pos_tol`) when `η > 0`;
- Theorem 5.1: for `η = 0`, under local Lipschitzness, weak upper semismoothness, and
  boundedness of `sublevelSet f (f x₀)`, the generated sequence
  `{x_ν}` lies in `sublevelSet f (f x₀)`, admits at least one accumulation point, and every
  accumulation point of `{x_ν}` is Clarke stationary (`0 ∈ ∂f(x*)`).

## Main declarations

- `Papers.arxiv_2304_04028.alg3GenPoint`, `alg3GenWorkingSet`: iterates and final working sets
  of Algorithm 3 with reset rule `prune`.
- `Papers.arxiv_2304_04028.alg3Stops`, `alg3Gen_stops_of_pos_tol`: finite stopping of Algorithm 3
  for `η > 0`.
- `Papers.arxiv_2304_04028.alg3Gen_succ_stationary`: `(δ ν, G_{ε ν}(x_{ν+1}))`-stationarity and
  monotone descent `f x_{ν+1} ≤ f x_ν` (`\eqref{T3-1}`).
- `Papers.arxiv_2304_04028.alg3Gen_exists_clusterPt`,
  `Papers.arxiv_2304_04028.alg3Gen_clarkeStationary_of_subseq`,
  `Papers.arxiv_2304_04028.alg3Gen_clarkeStationary_of_mapClusterPt`,
  `Papers.arxiv_2304_04028.alg3Gen_convergence`: Theorem 5.1.
- `Papers.arxiv_2304_04028.alg3Point`, `alg3_convergence`, `alg3Reset_convergence`: standard
  unpruned Algorithm 3 and its Appendix A reset specialization.

## Source correspondence

- `interactnlmsample.tex` (`arXiv:2304.04028`), Section 5:
  , , , `\eqref{T3-1}`, `\eqref{T3-2}`, `\eqref{T3-3}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2304_04028

open Filter Topology
open scoped InnerProductSpace

public section

section ClarkeConvergenceAlg

variable {n : ℕ}

private lemma goldsteinOpenSubdiff_mono {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : EuclideanSpace ℝ (Fin n)) :
    goldsteinOpenSubdiff f ε₁ x ⊆ goldsteinOpenSubdiff f ε₂ x := by
  rw [goldsteinOpenSubdiff_def, goldsteinOpenSubdiff_def]
  refine closure_mono (convexHull_mono ?_)
  intro g hg
  rcases Set.mem_iUnion₂.1 hg with ⟨y, hy, hgy⟩
  exact Set.mem_iUnion₂.2 ⟨y, Metric.ball_subset_ball hε hy, hgy⟩

private noncomputable def alg3GenState
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    ℕ → {q : EuclideanSpace ℝ (Fin n) × Finset (EuclideanSpace ℝ (Fin n)) // f q.1 ≤ f x₀}
  | 0 => ⟨(x₀, {subgrad 0 0 x₀}), le_rfl⟩
  | ν + 1 =>
    let prev := alg3GenState hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν
    let xPrev := prev.1.1
    have hPrev : f xPrev ≤ f x₀ := prev.2
    have hbdPrev : Bornology.IsBounded (sublevelSet f (f xPrev)) :=
      hbd.subset fun _ hz ↦ mem_sublevelSet.2 ((mem_sublevelSet.1 hz).trans hPrev)
    let xNext := alg2GenOutputPoint hf hwus (hε1 ν) hβ₁ hβ₁₂ hβ₂1 hζ0 (htBar0 ν) hp
      (htBart₀ ν) (ht₀ε ν) (hδ ν) (pickT ν) (hpick ν) (subgrad ν) (hsubgrad ν)
      (prune ν) (hprune ν) xPrev hbdPrev
    let GNext := alg2GenOutputSet hf hwus (hε1 ν) hβ₁ hβ₁₂ hβ₂1 hζ0 (htBar0 ν) hp
      (htBart₀ ν) (ht₀ε ν) (hδ ν) (pickT ν) (hpick ν) (subgrad ν) (hsubgrad ν)
      (prune ν) (hprune ν) xPrev hbdPrev
    have hNext := (alg2GenOutput_spec hf hwus (hε1 ν) hβ₁ hβ₁₂ hβ₂1 hζ0 (htBar0 ν) hp
      (htBart₀ ν) (ht₀ε ν) (hδ ν) (pickT ν) (hpick ν) (subgrad ν) (hsubgrad ν)
      (prune ν) (hprune ν) xPrev hbdPrev).2
    ⟨(xNext, GNext), hNext.trans hPrev⟩

/-- Iterate `x_ν` generated at outer iteration `ν` of Algorithm 3 with reset rule
`prune`. -/
noncomputable def alg3GenPoint
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) (ν : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (alg3GenState hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν).1.1

/-- Working set returned by `DG-SP` producing iterate `x_ν` (for `ν ≥ 1`,
`\mathcal{G}_{ε_{ν-1}}(x_ν)`). -/
noncomputable def alg3GenWorkingSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) (ν : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  (alg3GenState hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν).1.2

@[simp]
theorem alg3GenPoint_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd 0 = x₀ := by
  rfl

/-- All iterates of Algorithm 3 stay in `sublevelSet f (f x₀)`. -/
theorem alg3GenPoint_f_le_init
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) (ν : ℕ) :
    f (alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν) ≤ f x₀ :=
  (alg3GenState hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν).2

/-- Equation `\eqref{T3-1}`: at every outer step `ν`, `x_{ν+1}` is
`(δ ν, G_{ε ν}(x_{ν+1}))`-stationary and satisfies `f x_{ν+1} ≤ f x_ν`. -/
theorem alg3Gen_succ_stationary
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) (ν : ℕ) :
    let x := alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    let G := alg3GenWorkingSet hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    IsDeltaGStationary f (ε ν) (δ ν) (G (ν + 1)) (x (ν + 1)) ∧ f (x (ν + 1)) ≤ f (x ν) := by
  let prev := alg3GenState hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν
  let hbdPrev : Bornology.IsBounded (sublevelSet f (f prev.1.1)) :=
    hbd.subset fun _ hz ↦ mem_sublevelSet.2 ((mem_sublevelSet.1 hz).trans prev.2)
  exact alg2GenOutput_spec hf hwus (hε1 ν) hβ₁ hβ₁₂ hβ₂1 hζ0 (htBar0 ν) hp
    (htBart₀ ν) (ht₀ε ν) (hδ ν) (pickT ν) (hpick ν) (subgrad ν) (hsubgrad ν)
    (prune ν) (hprune ν) prev.1.1 hbdPrev

/-- Objective values `f (x_ν)` are antitone along Algorithm 3. -/
theorem alg3Gen_f_antitone
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    Antitone (fun ν ↦ f (alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
      htBart₀ ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν)) :=
  antitone_nat_of_succ_le fun ν ↦
    (alg3Gen_succ_stationary hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν).2

/-- Stopping predicate `δ_ν ≤ η ∧ ε_ν ≤ η` at outer iteration `ν` of Algorithm 3.
-/
def alg3Stops (δ ε : ℕ → ℝ) (η : ℝ) (ν : ℕ) : Prop :=
  δ ν ≤ η ∧ ε ν ≤ η

/-- Definitional unfolding of `alg3Stops`. -/
theorem alg3Stops_def (δ ε : ℕ → ℝ) (η : ℝ) (ν : ℕ) :
    alg3Stops δ ε η ν ↔ δ ν ≤ η ∧ ε ν ≤ η := by
  rfl

/-- Finite termination of Algorithm 3 when optimality tolerance `η > 0`:
there exists a finite outer index `ν` satisfying `alg3Stops δ ε η ν`, at which `x_{ν+1}` is
`(η, G_η(x_{ν+1}))`-stationary and `f x_{ν+1} ≤ f x_ν ≤ f x₀`. -/
theorem alg3Gen_stops_of_pos_tol
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ η : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hε_tend : Tendsto ε atTop (𝓝 0))
    (hη : 0 < η)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    let x := alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    let G := alg3GenWorkingSet hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    ∃ ν : ℕ, alg3Stops δ ε η ν ∧
      IsDeltaGStationary f η η (G (ν + 1)) (x (ν + 1)) ∧
      f (x (ν + 1)) ≤ f (x ν) ∧ f (x ν) ≤ f x₀ := by
  have hevδ : ∀ᶠ ν in atTop, δ ν < η := hδ_tend.eventually (gt_mem_nhds hη)
  have hevε : ∀ᶠ ν in atTop, ε ν < η := hε_tend.eventually (gt_mem_nhds hη)
  obtain ⟨ν, hνδ, hνε⟩ := (hevδ.and hevε).exists
  have hstat := alg3Gen_succ_stationary hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
    htBart₀ ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν
  rcases (isDeltaGStationary_def _ _ _ _ _).1 hstat.1 with ⟨hGne, hGsub, g, hg_conv, hgnorm⟩
  refine ⟨ν, ⟨hνδ.le, hνε.le⟩, (isDeltaGStationary_def _ _ _ _ _).2 ⟨hGne,
    hGsub.trans (goldsteinOpenSubdiff_mono hνε.le _), g, hg_conv, hgnorm.trans hνδ.le⟩,
    hstat.2, ?_⟩
  exact alg3GenPoint_f_le_init hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν

/-- Existence of at least one accumulation point in `sublevelSet f (f x₀)` for the sequence
generated by Algorithm 3. -/
theorem alg3Gen_exists_clusterPt
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    let x := alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    ∃ xStar ∈ sublevelSet f (f x₀),
      MapClusterPt xStar atTop x ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ x (φ m)) atTop (𝓝 xStar) := by
  intro x
  have hmem : ∀ ν : ℕ, x ν ∈ sublevelSet f (f x₀) := fun ν ↦
    mem_sublevelSet.2 (alg3GenPoint_f_le_init hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
      htBart₀ ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd ν)
  obtain ⟨xStar, hxStar, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sublevelSet hf.continuous hbd).tendsto_subseq hmem
  have hmap : MapClusterPt xStar atTop x := by
    have hle : Filter.map (x ∘ φ) atTop ≤ Filter.map x atTop := by
      rw [← Filter.map_map]
      exact Filter.map_mono hφ_mono.tendsto_atTop
    have hne : (𝓝 xStar ⊓ Filter.map (x ∘ φ) atTop).NeBot := by
      rw [inf_of_le_right hφ_tend]
      infer_instance
    exact hne.mono (inf_le_inf_left (𝓝 xStar) hle)
  exact ⟨xStar, hxStar, hmap, φ, hφ_mono, hφ_tend⟩

/-- Any limit of a subsequence of Algorithm 3 iterates is Clarke stationary for `f`.
-/
theorem alg3Gen_clarkeStationary_of_subseq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hε_tend : Tendsto ε atTop (𝓝 0))
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hlim : Tendsto (fun m ↦ alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
      htBart₀ ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd (φ m)) atTop (𝓝 xStar)) :
    IsClarkeStationary f xStar := by
  let x := alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd
  let G := alg3GenWorkingSet hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd
  let μ : ℕ → ℕ := fun m ↦ φ (m + 1) - 1
  have hμ_succ : ∀ m : ℕ, μ m + 1 = φ (m + 1) := fun m ↦ by
    have hpos : 0 < φ (m + 1) := lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ (Nat.succ_pos m))
    dsimp only [μ]
    omega
  have hμ_ge : ∀ m : ℕ, m ≤ μ m := fun m ↦ by
    have hge : m + 1 ≤ φ (m + 1) := hφ.id_le (m + 1)
    dsimp only [μ]
    omega
  have hμ_tend : Tendsto μ atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ hm.trans (hμ_ge m)⟩
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ x (μ m + 1)
  let εSeq : ℕ → ℝ := fun m ↦ ε (μ m)
  let gSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ minNormConvHull (G (μ m + 1))
  have hu_tend : Tendsto u atTop (𝓝 xStar) := by
    have hsub : Tendsto (fun m ↦ x (φ (m + 1))) atTop (𝓝 xStar) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    simpa [u, hμ_succ] using hsub
  have hεSeq_tend : Tendsto εSeq atTop (𝓝 0) := hε_tend.comp hμ_tend
  have hgSeq_norm : ∀ m : ℕ, ‖gSeq m‖ ≤ δ (μ m) := fun m ↦ by
    have hstat := (alg3Gen_succ_stationary hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
      htBart₀ ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd (μ m)).1
    exact (isDeltaGStationary_iff_norm_minNormConvHull_le.1 hstat).2.2
  have hgSeq_tend : Tendsto gSeq atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hδ_tend.comp hμ_tend)
    simpa [sub_zero] using hgSeq_norm m
  have hgSeq_mem : ∀ m : ℕ, gSeq m ∈ goldsteinOpenSubdiff f (εSeq m) (u m) := fun m ↦ by
    have hstat := (alg3Gen_succ_stationary hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
      htBart₀ ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd (μ m)).1
    rcases isDeltaGStationary_iff_norm_minNormConvHull_le.1 hstat with ⟨hGne, hGsub, _⟩
    exact minNormConvHull_mem_of_subset hGne (convex_goldsteinOpenSubdiff f (ε (μ m)) _) hGsub
  rw [isClarkeStationary_def]
  exact mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff hf hu_tend hεSeq_tend hgSeq_tend
    (Eventually.of_forall hgSeq_mem)

/-- Every accumulation point (`MapClusterPt`) of Algorithm 3 is Clarke stationary for `f`. -/
theorem alg3Gen_clarkeStationary_of_mapClusterPt
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hε_tend : Tendsto ε atTop (𝓝 0))
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀)))
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : MapClusterPt xStar atTop (alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
      htBart₀ ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd)) :
    IsClarkeStationary f xStar := by
  classical
  let x := alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd
  have hstep : ∀ prev m : ℕ, ∃ k : ℕ, prev < k ∧ dist (x k) xStar < 1 / ((m : ℝ) + 1) := by
    intro prev m
    have hfreq := mapClusterPt_iff_frequently.1 hxStar _
      (Metric.ball_mem_nhds xStar (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
    obtain ⟨k, hk_ge, hk_ball⟩ := Filter.frequently_atTop.1 hfreq (prev + 1)
    exact ⟨k, hk_ge, Metric.mem_ball.1 hk_ball⟩
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 0))
    (fun m prev ↦ Classical.choose (hstep prev (m + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hstep (φ m) (m + 1))).1
  have hφ_dist : ∀ m : ℕ, dist (x (φ m)) xStar < 1 / ((m : ℝ) + 1) := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ m => exact (Classical.choose_spec (hstep (φ m) (m + 1))).2
  have hφ_tend : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 xStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hφ_dist m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact alg3Gen_clarkeStationary_of_subseq hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
    htBart₀ ht₀ε hδ hδ_tend hε_tend pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    hφ_mono hφ_tend

/-- **Theorem 5.1**: under weak upper semismoothness,
boundedness of `sublevelSet f (f x₀)`, and `δ_ν → 0`, `ε_ν → 0`, the infinite sequence generated
by Algorithm 3 (`η = 0`, with any valid reset rule `prune`) possesses at least one accumulation
point in `sublevelSet f (f x₀)`, and every accumulation point is Clarke stationary (`0 ∈ ∂f(x*)`).
-/
theorem alg3Gen_convergence
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hε_tend : Tendsto ε atTop (𝓝 0))
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : ∀ ν, IsValidReset (prune ν))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    let x := alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    (∃ xStar ∈ sublevelSet f (f x₀), MapClusterPt xStar atTop x) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop x →
      IsClarkeStationary f xStar) := by
  refine ⟨?_, fun xStar hxStar ↦ ?_⟩
  · obtain ⟨xStar, hxStar, hmap, _⟩ := alg3Gen_exists_clusterPt hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0
      htBar0 hp htBart₀ ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    exact ⟨xStar, hxStar, hmap⟩
  · exact alg3Gen_clarkeStationary_of_mapClusterPt hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp
      htBart₀ ht₀ε hδ hδ_tend hε_tend pickT hpick subgrad hsubgrad prune hprune x₀ hbd hxStar

/-- Standard Algorithm 3 (, no working-set reset) iterate `x_ν`. -/
noncomputable def alg3Point
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) (ν : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad (fun _ ↦ id) (fun _ ↦ isValidReset_id) x₀ hbd ν

/-- Global convergence of standard Algorithm 3. -/
theorem alg3_convergence
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p : ℕ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hε_tend : Tendsto ε atTop (𝓝 0))
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    let x := alg3Point hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad x₀ hbd
    (∃ xStar ∈ sublevelSet f (f x₀), MapClusterPt xStar atTop x) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop x →
      IsClarkeStationary f xStar) :=
  alg3Gen_convergence hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    hδ_tend hε_tend pickT hpick subgrad hsubgrad (fun _ ↦ id) (fun _ ↦ isValidReset_id) x₀ hbd

/-- Global convergence of Algorithm 3 equipped with the Appendix A reset rule. -/
theorem alg3Reset_convergence
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {δ ε tBar t₀ : ℕ → ℝ} {β₁ β₂ ζ : ℝ} {p M : ℕ} {θ : ℝ}
    (hε1 : ∀ ν, ε ν ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : ∀ ν, 0 < tBar ν) (hp : 0 < p) (htBart₀ : ∀ ν, tBar ν < t₀ ν)
    (ht₀ε : ∀ ν, t₀ ν < ε ν) (hδ : ∀ ν, 0 < δ ν)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hε_tend : Tendsto ε atTop (𝓝 0))
    (pickT : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ ν k i a b, a < b →
      pickT ν k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ ν k z, subgrad ν k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    let x := alg3GenPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad (fun _ ↦ appendixAReset M θ)
      (fun _ ↦ isValidReset_appendixAReset M θ) x₀ hbd
    (∃ xStar ∈ sublevelSet f (f x₀), MapClusterPt xStar atTop x) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop x →
      IsClarkeStationary f xStar) :=
  alg3Gen_convergence hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    hδ_tend hε_tend pickT hpick subgrad hsubgrad (fun _ ↦ appendixAReset M θ)
    (fun _ ↦ isValidReset_appendixAReset M θ) x₀ hbd

end ClarkeConvergenceAlg

end

end Papers.arxiv_2304_04028
