module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2308_03491.PSumming

import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Injective Banach Normalized Bloch Ideal, Möbius Invariance, and Compactness Counterexamples

Formalizes Sections 1.2–1.3 and refutes Corollary 1.7 of `arXiv:2308.03491v2`:

1. **Injective Banach normalized Bloch ideal (`Proposition 1.2`)**:
   definitions `IsNormedNormalizedBlochIdeal`, `IsBanachNormalizedBlochIdeal`, and
   `IsInjectiveNormalizedBlochIdeal`, and proof that
   `[normPSummingSubmodule p, pSummingBlochConst p]` is an injective Banach normalized Bloch
   ideal for every $1 \le p \le \infty$.
2. **Möbius invariance (`Proposition 1.3`)**: definition
   `IsMobiusInvariantBlochSpace` and proof that `(pSummingSubmodule p X, pSummingBlochConst p)`
   is invariant under $\mathrm{Aut}(\mathbb{D})$ (`TauCeti.unitDiscAut`) for $1 \le p \le \infty$.
3. **Counterexamples to Corollary 1.7**: `lacunaryLpMap q` belongs to
   $\Pi_1^{\widehat{\mathcal{B}}}$ for every $1 \le q \le \infty$, refuting both weak compactness
   in $\ell_1(\mathbb{N})$ and norm compactness in reflexive $\ell_2(\mathbb{N})$ for
   $p$-summing Bloch mappings.

## Main declarations

* `IsNormedNormalizedBlochIdeal`, `IsBanachNormalizedBlochIdeal`,
  `IsInjectiveNormalizedBlochIdeal`, `normPSummingSubmodule`,
  `isPSummingBloch_smulVec`, `isPSummingBloch_precompHolomorphic`,
  `isPSummingBloch_postcompCLM`, `isPSummingBloch_of_linearIsometry_comp`,
  `isInjectiveBanachNormalizedBlochIdeal_normPSummingBlochSpace`.
* `IsMobiusInvariantBlochSpace`, `pSummingSubmodule`,
  `isMobiusInvariantBlochSpace_pSummingBlochSpace`.
* `isPSummingBloch_one_lacunaryLpMap`,
  `not_forall_isWeaklyCompactBloch_of_pSumming`,
  `not_forall_isCompactBloch_of_reflexive_pSumming`,
  `not_forall_reflexive_isCompactBloch_of_pSumming`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Section 1.2
Proposition `\label{ideal summing}` (lines 224–325), Section 1.3 Proposition `\label{prop-3-1}`
(lines 329–346), and Section 1.5 Corollary 1.7 (lines 509–521).

## Formalization notes

* In `arXiv:2308.03491v2`, Section 1.5, Corollary 1.7 (lines 509–521) states that every
  $p$-summing Bloch mapping ($1 \le p < \infty$) is weakly compact Bloch, and compact Bloch when
  $X$ is reflexive. Theorems `not_forall_isWeaklyCompactBloch_of_pSumming` and
  `not_forall_isCompactBloch_of_reflexive_pSumming` refute both assertions on $\ell_1(\mathbb{N})$
  and $\ell_2(\mathbb{N})$.
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter Metric MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

universe u

/-! ### 1. Injective Banach Normalized Bloch Ideal (`Proposition 1.2`) -/

section IdealProperty

/-- A **normed normalized Bloch ideal** (`main.tex` lines 224–240) on universe `u`: a family of
linear subspaces `I X ⊆ NormBlochSpace X` indexed by complex Banach spaces `X : Type u`, equipped
with a norm `N` on each `I X`, satisfying `(N1)`, `(I2)/(N2)`, and `(I3)/(N3)`. -/
structure IsNormedNormalizedBlochIdeal
    (I : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      Submodule ℂ (NormBlochSpace X))
    (N : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      I X → ℝ) : Prop where
  /-- `(N1)` Nonnegativity of `N`. -/
  norm_nonneg : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (f : I X), 0 ≤ N f
  /-- `(N1)` Definiteness of `N`. -/
  norm_eq_zero : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (f : I X), N f = 0 → f = 0
  /-- `(N1)` Subadditivity of `N`. -/
  norm_add_le : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (f g : I X), N (f + g) ≤ N f + N g
  /-- `(N1)` Absolute homogeneity of `N`. -/
  norm_smul : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (c : ℂ) (f : I X), N (c • f) = ‖c‖ * N f
  /-- `(N1)` Domination of the Bloch norm `p_ℬ(f) ≤ N f`. -/
  blochNorm_le : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (f : I X), ‖(f : NormBlochSpace X)‖ ≤ N f
  /-- `(I2)` Rank-one tensor membership `g · x ∈ I X`. -/
  smulVec_mem : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (g : NormBlochSpace ℂ) (x : X), NormBlochSpace.smulVec g x ∈ I X
  /-- `(N2)` Rank-one cross-norm identity `N(g · x) = p_ℬ(g) ‖x‖`. -/
  norm_smulVec : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (g : NormBlochSpace ℂ) (x : X),
    N ⟨NormBlochSpace.smulVec g x, smulVec_mem g x⟩ = ‖g‖ * ‖x‖
  /-- `(I3)` Two-sided composition ideal membership `T ∘ f ∘ h ∈ I Y`. -/
  comp_mem : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : I X) (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : h 0 = 0) (T : X →L[ℂ] Y),
    NormBlochSpace.postcompCLM T
      (NormBlochSpace.precompHolomorphicZero (f : NormBlochSpace X) h hh hmaps h0) ∈ I Y
  /-- `(N3)` Two-sided composition norm bound `N(T ∘ f ∘ h) ≤ ‖T‖ N(f)`. -/
  norm_comp_le : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : I X) (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : h 0 = 0) (T : X →L[ℂ] Y),
    N ⟨NormBlochSpace.postcompCLM T
      (NormBlochSpace.precompHolomorphicZero (f : NormBlochSpace X) h hh hmaps h0),
      comp_mem f h hh hmaps h0 T⟩ ≤ ‖T‖ * N f

/-- A **Banach normalized Bloch ideal** is a normed normalized Bloch ideal in which every
component `(I X, N)` is complete (`main.tex` line 237). -/
structure IsBanachNormalizedBlochIdeal
    (I : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      Submodule ℂ (NormBlochSpace X))
    (N : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      I X → ℝ) : Prop extends IsNormedNormalizedBlochIdeal I N where
  /-- Completeness of each component `(I X, N)` via convergence of absolutely summable series. -/
  complete : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    ∀ u : ℕ → I X, Summable (fun n ↦ N (u n)) →
      ∃ s : I X, ∀ m : ℕ, N (s - ∑ k ∈ Finset.range m, u k) ≤ ∑' k : ℕ, N (u (m + k))

/-- An **injective** normed normalized Bloch ideal (`main.tex` line 244): for every
`f : NormBlochSpace X` and linear isometry `ι : X →ₗᵢ[ℂ] Y`, if `ι ∘ f ∈ I Y` then `f ∈ I X`
with the same ideal norm. -/
def IsInjectiveNormalizedBlochIdeal
    (I : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      Submodule ℂ (NormBlochSpace X))
    (N : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      I X → ℝ) : Prop :=
  ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : NormBlochSpace X) (ι : X →ₗᵢ[ℂ] Y)
    (hmem : NormBlochSpace.postcompCLM ι.toContinuousLinearMap f ∈ I Y),
    ∃ hf : f ∈ I X,
      N ⟨f, hf⟩ = N ⟨NormBlochSpace.postcompCLM ι.toContinuousLinearMap f, hmem⟩

/-- The submodule of `NormBlochSpace X` consisting of normalized $p$-summing Bloch mappings. -/
def normPSummingSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] : Submodule ℂ (NormBlochSpace X) where
  carrier := {f | IsPSummingBloch p f}
  zero_mem' := (0 : NormPSummingBlochSpace p X).isPSummingBloch
  add_mem' {f g} hf hg :=
    ((⟨f, hf⟩ : NormPSummingBlochSpace p X) + ⟨g, hg⟩).isPSummingBloch
  smul_mem' c {f} hf :=
    (c • (⟨f, hf⟩ : NormPSummingBlochSpace p X)).isPSummingBloch

section IdealProofs

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma toReal_pos_of_fact' (hp : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))

/-- `(I2)/(N2)` for `NormBlochSpace.smulVec g x`: it is $p$-summing Bloch with
`pSummingBlochConst p (NormBlochSpace.smulVec g x) = ‖g‖ * ‖x‖`. -/
theorem isPSummingBloch_smulVec (g : NormBlochSpace ℂ) (x : X) :
    IsPSummingBloch p (NormBlochSpace.smulVec g x) ∧
      pSummingBlochConst p (NormBlochSpace.smulVec g x) = ‖g‖ * ‖x‖ := by
  have hdiff : DifferentiableOn ℂ (NormBlochSpace.smulVec g x) (ball (0 : ℂ) 1) :=
    (NormBlochSpace.smulVec g x).differentiableOn
  have hderiv (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      ‖deriv (NormBlochSpace.smulVec g x) w‖ = ‖deriv g w‖ * ‖x‖ := by
    rw [NormBlochSpace.deriv_smulVec_of_mem g x hw, norm_smul]
  have hb : IsPSummingBlochBound p (NormBlochSpace.smulVec g x) (‖g‖ * ‖x‖) := by
    refine isPSummingBlochBound_iff.mpr
      ⟨mul_nonneg (norm_nonneg g) (norm_nonneg x), fun n lam z ↦ ?_⟩
    by_cases hg0 : ‖g‖ = 0
    · have hg_eq : g = 0 := norm_eq_zero.mp hg0
      subst hg_eq
      have h0 : (NormBlochSpace.smulVec (0 : NormBlochSpace ℂ) x : ℂ → X) = 0 := by ext w; simp
      rw [h0, pSummingLHS_zero_map]; simp
    · let g₁ : NormBlochSpace ℂ := (‖g‖⁻¹ : ℂ) • g
      have hg₁_norm : ‖g₁‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg g),
          inv_mul_cancel₀ hg0]
      have hscale : pSummingLHS p lam z (NormBlochSpace.smulVec g x) =
          (‖g‖ * ‖x‖) * pSummingLHS p lam z g₁ := by
        have hpt (i : Fin n) :
            ‖lam i‖ * ‖deriv (NormBlochSpace.smulVec g x) (z i)‖ =
              (‖g‖ * ‖x‖) * (‖lam i‖ * ‖deriv g₁ (z i)‖) := by
          rw [hderiv (z i) (z i).2, g.deriv_smul_of_mem (‖g‖⁻¹ : ℂ) (z i).2, norm_smul,
            norm_inv, Complex.norm_of_nonneg (norm_nonneg g)]
          field_simp [hg0]
        by_cases hp : p = ∞
        · subst hp; rw [pSummingLHS_top, pSummingLHS_top]
          cases isEmpty_or_nonempty (Fin n)
          · simp
          · simp_rw [hpt]; exact (Real.mul_iSup_of_nonneg (by positivity) _).symm
        · rw [pSummingLHS_of_ne_top hp, pSummingLHS_of_ne_top hp]
          have hr0 : 0 < p.toReal := toReal_pos_of_fact' hp
          have hterm (i : Fin n) :
              (‖lam i‖ * ‖deriv (NormBlochSpace.smulVec g x) (z i)‖) ^ p.toReal =
                (‖g‖ * ‖x‖) ^ p.toReal * (‖lam i‖ * ‖deriv g₁ (z i)‖) ^ p.toReal := by
            rw [hpt i, Real.mul_rpow (by positivity) (by positivity)]
          simp_rw [hterm, ← Finset.mul_sum]
          rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hr0.ne', Real.rpow_one]
      rw [hscale]
      exact mul_le_mul_of_nonneg_left (pSummingLHS_le_pSummingRHS p lam z hg₁_norm) (by positivity)
  have hps : IsPSummingBloch p (NormBlochSpace.smulVec g x) :=
    isPSummingBloch_iff.mpr ⟨hdiff, _, hb⟩
  refine ⟨hps, le_antisymm (pSummingBlochConst_le_of_bound hb) ?_⟩
  rw [← NormBlochSpace.norm_smulVec g x]
  let f' : NormPSummingBlochSpace p X := ⟨NormBlochSpace.smulVec g x, hps⟩
  change ‖f'.toNormBlochSpace‖ ≤ ‖f'‖
  exact f'.norm_toNormBlochSpace_le

/-- `(I3)/(N3)` for precomposition with a holomorphic disc self-map `h` (`main.tex` lines
305–316): `f ∘ h` is $p$-summing Bloch with
`pSummingBlochConst p (f ∘ h) ≤ pSummingBlochConst p f`. -/
theorem isPSummingBloch_precompHolomorphic {f : VectorBlochSpace X} (hf : IsPSummingBloch p f)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsPSummingBloch p (f.precompHolomorphic h hh hmaps) ∧
      pSummingBlochConst p (f.precompHolomorphic h hh hmaps) ≤ pSummingBlochConst p f := by
  have hb : IsPSummingBlochBound p (f.precompHolomorphic h hh hmaps) (pSummingBlochConst p f) := by
    refine isPSummingBlochBound_iff.mpr ⟨pSummingBlochConst_nonneg p f, fun n lam z ↦ ?_⟩
    let lam' (i : Fin n) : ℂ := lam i * deriv h (z i)
    let z' (i : Fin n) : ball (0 : ℂ) 1 := ⟨h (z i), hmaps (z i).2⟩
    have hlhs_eq : pSummingLHS p lam z (f.precompHolomorphic h hh hmaps) =
        pSummingLHS p lam' z' f := by
      have hpt (i : Fin n) :
          ‖lam i‖ * ‖deriv (f.precompHolomorphic h hh hmaps) (z i)‖ =
            ‖lam' i‖ * ‖deriv f (z' i)‖ := by
        rw [f.deriv_precompHolomorphic_of_mem h hh hmaps (z i).2, norm_smul]
        dsimp [lam', z']; rw [norm_mul]; ring
      by_cases hp : p = ∞
      · subst hp; simp [pSummingLHS_top, hpt]
      · simp [pSummingLHS_of_ne_top hp, hpt]
    have hrhs_le : pSummingRHS p lam' z' ≤ pSummingRHS p lam z := by
      rw [pSummingRHS_def]
      refine ciSup_le fun g ↦ ?_
      let gh0 : VectorBlochSpace ℂ := g.1.toVectorBlochSpace.precompHolomorphic h hh hmaps
      let gh : NormBlochSpace ℂ :=
        NormBlochSpace.mkOfDifferentiableOn (fun w ↦ gh0 w - gh0 0)
          (gh0.differentiableOn.sub (differentiableOn_const _)) (sub_self _)
          (satisfiesVectorBlochBound_iff.mpr ⟨gh0.blochSeminorm, fun w hw ↦ by
            rw [deriv_sub_const]; exact gh0.one_sub_sq_mul_norm_deriv_le hw⟩)
      have hgh_norm : ‖gh‖ ≤ 1 := ((gh.norm_le_iff).mpr fun w hw ↦ by
        dsimp only [gh]
        rw [NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hw, deriv_sub_const]
        exact gh0.one_sub_sq_mul_norm_deriv_le hw).trans
        ((g.1.toVectorBlochSpace.blochSeminorm_precompHolomorphic_le h hh hmaps).trans
          (mem_closedBall_zero_iff.mp g.2))
      have hlhs_g : pSummingLHS p lam' z' g.1 = pSummingLHS p lam z gh := by
        have hpt (i : Fin n) :
            ‖lam' i‖ * ‖deriv g.1 (z' i)‖ = ‖lam i‖ * ‖deriv gh (z i)‖ := by
          dsimp only [gh]
          rw [NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ (z i).2,
            deriv_sub_const, VectorBlochSpace.deriv_precompHolomorphic_of_mem _ h hh hmaps (z i).2,
            smul_eq_mul, norm_mul]
          dsimp [lam', z']; rw [norm_mul]; ring
        by_cases hp : p = ∞
        · subst hp; simp [pSummingLHS_top, hpt]
        · simp [pSummingLHS_of_ne_top hp, hpt]
      rw [hlhs_g]
      exact pSummingLHS_le_pSummingRHS p lam z hgh_norm
    rw [hlhs_eq]
    exact ((isPSummingBlochBound_iff.mp (isPSummingBlochBound_pSummingBlochConst hf)).2
      n lam' z').trans (mul_le_mul_of_nonneg_left hrhs_le (pSummingBlochConst_nonneg p f))
  exact ⟨isPSummingBloch_iff.mpr ⟨(f.precompHolomorphic h hh hmaps).differentiableOn, _, hb⟩,
    pSummingBlochConst_le_of_bound hb⟩

/-- `(I3)/(N3)` for postcomposition with a continuous linear operator `T : X →L[ℂ] Y`:
`T ∘ f` is $p$-summing Bloch with `pSummingBlochConst p (T ∘ f) ≤ ‖T‖ * pSummingBlochConst p f`. -/
theorem isPSummingBloch_postcompCLM (T : X →L[ℂ] Y) {f : VectorBlochSpace X}
    (hf : IsPSummingBloch p f) :
    IsPSummingBloch p (VectorBlochSpace.postcompCLM T f) ∧
      pSummingBlochConst p (VectorBlochSpace.postcompCLM T f) ≤
        ‖T‖ * pSummingBlochConst p f := by
  have hb : IsPSummingBlochBound p (VectorBlochSpace.postcompCLM T f)
      (‖T‖ * pSummingBlochConst p f) := by
    refine isPSummingBlochBound_iff.mpr
      ⟨mul_nonneg (norm_nonneg T) (pSummingBlochConst_nonneg p f), fun n lam z ↦ ?_⟩
    have hlhs_le : pSummingLHS p lam z (VectorBlochSpace.postcompCLM T f) ≤
        ‖T‖ * pSummingLHS p lam z f := by
      have hpt (i : Fin n) :
          ‖lam i‖ * ‖deriv (VectorBlochSpace.postcompCLM T f) (z i)‖ ≤
            ‖T‖ * (‖lam i‖ * ‖deriv f (z i)‖) := by
        rw [VectorBlochSpace.deriv_postcompCLM_of_mem T f (z i).2]
        nlinarith [T.le_opNorm (deriv f (z i)), norm_nonneg (lam i)]
      by_cases hp : p = ∞
      · subst hp; rw [pSummingLHS_top, pSummingLHS_top]
        cases isEmpty_or_nonempty (Fin n)
        · simp
        · refine ciSup_le fun i ↦ (hpt i).trans ?_
          have hbdd : BddAbove (Set.range fun j : Fin n ↦ ‖lam j‖ * ‖deriv f (z j)‖) :=
            (Set.toFinite _).bddAbove
          exact mul_le_mul_of_nonneg_left (le_ciSup hbdd i) (norm_nonneg T)
      · rw [pSummingLHS_of_ne_top hp, pSummingLHS_of_ne_top hp]
        have hr0 : 0 < p.toReal := toReal_pos_of_fact' hp
        calc
          (∑ i : Fin n, (‖lam i‖ * ‖deriv (VectorBlochSpace.postcompCLM T f) (z i)‖) ^ p.toReal) ^
              (1 / p.toReal)
              ≤ (∑ i : Fin n, (‖T‖ * (‖lam i‖ * ‖deriv f (z i)‖)) ^ p.toReal) ^ (1 / p.toReal) :=
                Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (Finset.sum_le_sum fun i _ ↦
                    Real.rpow_le_rpow (by positivity) (hpt i) hr0.le) (by positivity)
          _ = ‖T‖ * (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal) ^ (1 / p.toReal) := by
                have ht (i : Fin n) :
                    (‖T‖ * (‖lam i‖ * ‖deriv f (z i)‖)) ^ p.toReal =
                      ‖T‖ ^ p.toReal * (‖lam i‖ * ‖deriv f (z i)‖) ^ p.toReal :=
                  Real.mul_rpow (norm_nonneg T) (by positivity)
                simp_rw [ht, ← Finset.mul_sum]
                rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg T) _)
                  (Finset.sum_nonneg fun _ _ ↦ by positivity),
                  ← Real.rpow_mul (norm_nonneg T), mul_one_div_cancel hr0.ne', Real.rpow_one]
    exact hlhs_le.trans <| (mul_le_mul_of_nonneg_left
      ((isPSummingBlochBound_iff.mp (isPSummingBlochBound_pSummingBlochConst hf)).2 n lam z)
      (norm_nonneg T)).trans_eq (by ring)
  exact ⟨isPSummingBloch_iff.mpr ⟨(VectorBlochSpace.postcompCLM T f).differentiableOn, _, hb⟩,
    pSummingBlochConst_le_of_bound hb⟩

/-- `(I)` Injectivity along a linear isometry `ι : X →ₗᵢ[ℂ] Y`: if `ι ∘ f` is $p$-summing Bloch,
then so is `f` with the exact same $p$-summing Bloch constant (`main.tex` lines 318–324). -/
theorem isPSummingBloch_of_linearIsometry_comp (ι : X →ₗᵢ[ℂ] Y) {f : VectorBlochSpace X}
    (hιf : IsPSummingBloch p (VectorBlochSpace.postcompCLM ι.toContinuousLinearMap f)) :
    IsPSummingBloch p f ∧
      pSummingBlochConst p f =
        pSummingBlochConst p (VectorBlochSpace.postcompCLM ι.toContinuousLinearMap f) := by
  have hlhs_eq {n : ℕ} (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) :
      pSummingLHS p lam z f =
        pSummingLHS p lam z (VectorBlochSpace.postcompCLM ι.toContinuousLinearMap f) := by
    have hpt (i : Fin n) :
        ‖lam i‖ * ‖deriv f (z i)‖ =
          ‖lam i‖ * ‖deriv (VectorBlochSpace.postcompCLM ι.toContinuousLinearMap f) (z i)‖ := by
      rw [VectorBlochSpace.deriv_postcompCLM_of_mem ι.toContinuousLinearMap f (z i).2,
        LinearIsometry.coe_toContinuousLinearMap, ι.norm_map]
    by_cases hp : p = ∞
    · subst hp; simp [pSummingLHS_top, hpt]
    · simp [pSummingLHS_of_ne_top hp, hpt]
  have hb : IsPSummingBlochBound p f
      (pSummingBlochConst p (VectorBlochSpace.postcompCLM ι.toContinuousLinearMap f)) :=
    isPSummingBlochBound_iff.mpr ⟨pSummingBlochConst_nonneg p _, fun n lam z ↦ by
      rw [hlhs_eq lam z]
      exact (isPSummingBlochBound_iff.mp
        (isPSummingBlochBound_pSummingBlochConst hιf)).2 n lam z⟩
  have hps : IsPSummingBloch p f := isPSummingBloch_iff.mpr ⟨f.differentiableOn, _, hb⟩
  refine ⟨hps, le_antisymm (pSummingBlochConst_le_of_bound hb) ?_⟩
  have hle := (isPSummingBloch_postcompCLM ι.toContinuousLinearMap hps).2
  have hop : ‖ι.toContinuousLinearMap‖ ≤ 1 := ι.norm_toContinuousLinearMap_le
  nlinarith [pSummingBlochConst_nonneg p f]

end IdealProofs

/-- **Proposition 1.2**: For every `1 ≤ p ≤ ∞`,
`[normPSummingSubmodule p, pSummingBlochConst p]` is an injective Banach normalized Bloch ideal. -/
theorem isInjectiveBanachNormalizedBlochIdeal_normPSummingBlochSpace
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBanachNormalizedBlochIdeal.{u} (fun X _ _ _ ↦ normPSummingSubmodule p X)
      (fun f ↦ pSummingBlochConst p (f.1 : NormBlochSpace _)) ∧
    IsInjectiveNormalizedBlochIdeal.{u} (fun X _ _ _ ↦ normPSummingSubmodule p X)
      (fun f ↦ pSummingBlochConst p (f.1 : NormBlochSpace _)) := by
  refine ⟨⟨⟨fun f ↦ pSummingBlochConst_nonneg p f.1,
    fun f hf0 ↦ Subtype.ext <| by
      have h0 : (⟨f.1, f.2⟩ : NormPSummingBlochSpace p _) = 0 := norm_eq_zero.mp hf0
      exact congrArg NormPSummingBlochSpace.toNormBlochSpace h0,
    fun f g ↦ by
      have h1 := norm_add_le (⟨f.1, f.2⟩ : NormPSummingBlochSpace p _) ⟨g.1, g.2⟩
      rw [NormPSummingBlochSpace.norm_def, NormPSummingBlochSpace.norm_def,
        NormPSummingBlochSpace.norm_def] at h1
      exact h1,
    fun c f ↦ by
      have h1 := norm_smul c (⟨f.1, f.2⟩ : NormPSummingBlochSpace p _)
      rw [NormPSummingBlochSpace.norm_def, NormPSummingBlochSpace.norm_def] at h1
      exact h1,
    fun f ↦ (⟨f.1, f.2⟩ : NormPSummingBlochSpace p _).norm_toNormBlochSpace_le,
    fun g x ↦ (isPSummingBloch_smulVec g x).1,
    fun g x ↦ (isPSummingBloch_smulVec g x).2,
    fun f h hh hmaps h0 T ↦ by
      have h1 := (isPSummingBloch_precompHolomorphic (p := p) f.2 h hh hmaps).1
      exact (isPSummingBloch_postcompCLM (p := p) T h1).1,
    fun f h hh hmaps h0 T ↦ by
      have h1 := isPSummingBloch_precompHolomorphic (p := p) f.2 h hh hmaps
      have h2 := isPSummingBloch_postcompCLM (p := p) T h1.1
      exact h2.2.trans (mul_le_mul_of_nonneg_left h1.2 (norm_nonneg T))⟩,
    fun X _ _ _ u hsum ↦ by
      let u' (n : ℕ) : NormPSummingBlochSpace p X := ⟨(u n).1, (u n).2⟩
      have hsum' : Summable u' := hsum.of_norm
      let s' : NormPSummingBlochSpace p X := ∑' n : ℕ, u' n
      refine ⟨⟨s'.toNormBlochSpace, s'.isPSummingBloch⟩, fun m ↦ ?_⟩
      have htail : s' - ∑ k ∈ Finset.range m, u' k = ∑' k : ℕ, u' (m + k) := by
        have h1 := hsum'.sum_add_tsum_nat_add m
        simp only [Nat.add_comm] at h1
        exact sub_eq_of_eq_add (h1.symm.trans (add_comm _ _))
      have hsum_eq (m : ℕ) (w : ℂ) :
          (∑ k ∈ Finset.range m, (u k : NormBlochSpace X)) w =
            (∑ n ∈ Finset.range m, u' n) w := by
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ,
            NormBlochSpace.add_apply, NormPSummingBlochSpace.add_apply, ih]; rfl
      have hdiff_eq : (⟨s'.toNormBlochSpace, s'.isPSummingBloch⟩ -
          ∑ k ∈ Finset.range m, u k : normPSummingSubmodule p X).1 =
          (s' - ∑ k ∈ Finset.range m, u' k).toNormBlochSpace := by
        rw [Submodule.coe_sub, Submodule.coe_sum]
        ext w
        rw [NormBlochSpace.sub_apply, hsum_eq]
        change s' w - (∑ n ∈ Finset.range m, u' n) w = (s' - ∑ k ∈ Finset.range m, u' k) w
        rw [NormPSummingBlochSpace.sub_apply]
      have hsum_tail : Summable (fun k : ℕ ↦ ‖u' (m + k)‖) := by
        have h1 : Summable (fun k : ℕ ↦ pSummingBlochConst p (u (m + k)).1) := by
          simpa only [Nat.add_comm] using (summable_nat_add_iff m).mpr hsum
        refine h1.congr fun k ↦ ?_
        rw [NormPSummingBlochSpace.norm_def]; rfl
      change pSummingBlochConst p ((⟨s'.toNormBlochSpace, s'.isPSummingBloch⟩ -
        ∑ k ∈ Finset.range m, u k : normPSummingSubmodule p X).1) ≤ _
      rw [hdiff_eq]
      change ‖s' - ∑ k ∈ Finset.range m, u' k‖ ≤ _
      rw [htail]
      exact norm_tsum_le_tsum_norm hsum_tail⟩,
    fun f ι hmem ↦ by
      have hres := isPSummingBloch_of_linearIsometry_comp (p := p) ι hmem
      exact ⟨hres.1, hres.2⟩⟩

end IdealProperty

/-! ### 2. Möbius Invariance (`Proposition 1.3`) -/

section MobiusInvariance

/-- A **Möbius-invariant Bloch space** (`main.tex` lines 336–340): a linear subspace `A` of
`VectorBlochSpace X` endowed with a seminorm `pA` such that:
1. there exists `c > 0` with `f.blochSeminorm ≤ c * pA f` for all `f ∈ A`;
2. for every Möbius automorphism `φ : TauCeti.unitDiscAut` and `f ∈ A`,
   `f.compUnitDiscAut φ ∈ A` with `pA (f.compUnitDiscAut φ) = pA f`. -/
structure IsMobiusInvariantBlochSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : Submodule ℂ (VectorBlochSpace X)) (pA : A → ℝ) : Prop where
  /-- Continuous inclusion into `VectorBlochSpace X`. -/
  exists_bloch_bound : ∃ c : ℝ, 0 < c ∧ ∀ f : A, (f : VectorBlochSpace X).blochSeminorm ≤ c * pA f
  /-- Invariance under precomposition with `φ : TauCeti.unitDiscAut`. -/
  compUnitDiscAut_mem : ∀ (φ : TauCeti.unitDiscAut) (f : A),
    (f : VectorBlochSpace X).compUnitDiscAut φ ∈ A
  /-- Isometric invariance of the seminorm under `φ : TauCeti.unitDiscAut`. -/
  seminorm_compUnitDiscAut : ∀ (φ : TauCeti.unitDiscAut) (f : A),
    pA ⟨(f : VectorBlochSpace X).compUnitDiscAut φ, compUnitDiscAut_mem φ f⟩ = pA f

/-- Submodule of `VectorBlochSpace X` of $p$-summing Bloch mappings. -/
def pSummingSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] : Submodule ℂ (VectorBlochSpace X) where
  carrier := {f | IsPSummingBloch p f}
  zero_mem' := (0 : PSummingBlochSpace p X).isPSummingBloch
  add_mem' {f g} hf hg := ((⟨f, hf⟩ : PSummingBlochSpace p X) + ⟨g, hg⟩).isPSummingBloch
  smul_mem' c {f} hf := (c • (⟨f, hf⟩ : PSummingBlochSpace p X)).isPSummingBloch

private lemma compUnitDiscAut_psumming_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (f : VectorBlochSpace X)
    (hf : IsPSummingBloch p f) (φ : TauCeti.unitDiscAut) :
    IsPSummingBloch p (f.compUnitDiscAut φ) ∧
      pSummingBlochConst p (f.compUnitDiscAut φ) ≤ pSummingBlochConst p f := by
  have hmaps : MapsTo (fun z : ℂ ↦ if hz : ‖z‖ < 1 then (φ.1 (Complex.UnitDisc.mk z hz) : ℂ) else 0)
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    simp only [hzn, ↓reduceDIte, mem_ball_zero_iff]
    exact (φ.1 (Complex.UnitDisc.mk z hzn)).norm_lt_one
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ if hz : ‖z‖ < 1 then (φ.1 (Complex.UnitDisc.mk z hz) : ℂ) else 0)
      (ball (0 : ℂ) 1) := by
    obtain ⟨u, a, he⟩ := TauCeti.mem_unitDiscAut_iff.mp φ.2
    refine (TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u a).congr fun z hz ↦ ?_
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    simp only [hzn, ↓reduceDIte, he, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply,
      Complex.UnitDisc.coe_mk]
  exact isPSummingBloch_precompHolomorphic hf _ hdiff hmaps

/-- **Proposition 1.3**: For every `1 ≤ p ≤ ∞` and complex normed space `X`,
`(pSummingSubmodule p X, pSummingBlochConst p)` is a Möbius-invariant Bloch space. -/
theorem isMobiusInvariantBlochSpace_pSummingBlochSpace (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsMobiusInvariantBlochSpace (pSummingSubmodule p X)
      (fun f ↦ pSummingBlochConst p (f : VectorBlochSpace X)) := by
  refine ⟨⟨1, zero_lt_one, fun f ↦ by
      rw [one_mul]
      have hle := (⟨f.1, f.2⟩ : PSummingBlochSpace p X).blochSeminorm_le_pSummingSeminorm
      rwa [PSummingBlochSpace.pSummingSeminorm_def] at hle⟩,
    fun φ f ↦ (compUnitDiscAut_psumming_le f.1 f.2 φ).1,
    fun φ f ↦ ?_⟩
  refine le_antisymm (compUnitDiscAut_psumming_le f.1 f.2 φ).2 ?_
  have hinv : (f.1.compUnitDiscAut φ).compUnitDiscAut φ⁻¹ = f.1 :=
    VectorBlochSpace.ext_on_ball fun z hz ↦ by
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      let w : Complex.UnitDisc := φ⁻¹.1 (Complex.UnitDisc.mk z hzn)
      have hw : (w : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr w.norm_lt_one
      rw [VectorBlochSpace.compUnitDiscAut_apply_of_mem _ _ hz,
        VectorBlochSpace.compUnitDiscAut_apply_of_mem _ _ hw,
        show Complex.UnitDisc.mk (w : ℂ) (mem_ball_zero_iff.mp hw) = w by ext; rfl]
      change f.1 ((φ.1 * φ⁻¹.1) (Complex.UnitDisc.mk z hzn) : ℂ) = f.1 z; simp
  have hback := (compUnitDiscAut_psumming_le (f.1.compUnitDiscAut φ)
    (compUnitDiscAut_psumming_le f.1 f.2 φ).1 φ⁻¹).2
  change pSummingBlochConst p ((f.1.compUnitDiscAut φ).compUnitDiscAut φ⁻¹) ≤
    pSummingBlochConst p (f.1.compUnitDiscAut φ) at hback
  rwa [hinv] at hback

end MobiusInvariance

/-! ### 3. Refutation of Corollary 1.7 (Weak and Norm Compactness of $p$-Summing Bloch Maps) -/

section Counterexamples

private lemma one_sub_sq_pos'' {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

/-- For every `1 ≤ q ≤ ∞`, the lacunary map `lacunaryLpMap q : ℂ → ℓ_q(ℕ)` is `1`-summing Bloch
with `pSummingBlochConst 1 (lacunaryLpMap q) ≤ 64 * √3`. -/
theorem isPSummingBloch_one_lacunaryLpMap (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsPSummingBloch 1 (lacunaryLpMap q) ∧
      pSummingBlochConst 1 (lacunaryLpMap q) ≤ 64 * Real.sqrt 3 := by
  have hb : IsPSummingBlochBound 1 (lacunaryLpMap q) (64 * Real.sqrt 3) := by
    refine isPSummingBlochBound_iff.mpr ⟨by positivity, fun n lam z ↦ ?_⟩
    rw [pSummingLHS_of_ne_top ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    have hstep1 : ∑ i : Fin n, ‖lam i‖ * ‖deriv (lacunaryLpMap q) (z i)‖ ≤
        4 * ∑ i : Fin n, ‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos := one_sub_sq_pos'' (z i).2
      have hd : ‖deriv (lacunaryLpMap q) (z i)‖ ≤ 4 / (1 - ‖(z i : ℂ)‖ ^ 2) := by
        rw [le_div_iff₀' hpos]
        exact one_sub_sq_mul_norm_deriv_lacunaryLpMap_le q (z i).2
      calc
        ‖lam i‖ * ‖deriv (lacunaryLpMap q) (z i)‖
            ≤ ‖lam i‖ * (4 / (1 - ‖(z i : ℂ)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = 4 * (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) := by ring
    obtain ⟨N, ε, hkhin⟩ :=
      exists_lacunaryRademacherPoly_sum_ge (fun i : Fin n ↦ ‖lam i‖) (fun _ ↦ norm_nonneg _) z
    let gε : NormBlochSpace ℂ :=
      NormBlochSpace.mkOfDifferentiableOn (lacunaryRademacherPoly ε)
        (differentiable_lacunaryRademacherPoly ε).differentiableOn
        (lacunaryRademacherPoly_zero ε)
        (satisfiesVectorBlochBound_iff.mpr
          ⟨1, fun w hw ↦ one_sub_sq_mul_norm_deriv_lacunaryRademacherPoly_le ε hw⟩)
    have hgε_norm : ‖gε‖ ≤ 1 := (gε.norm_le_iff).mpr fun w hw ↦ by
      dsimp only [gε]
      rw [NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hw]
      exact one_sub_sq_mul_norm_deriv_lacunaryRademacherPoly_le ε hw
    have hrhs_ge :
        ∑ i : Fin n, ‖lam i‖ * ‖deriv (lacunaryRademacherPoly ε) (z i)‖ ≤
          pSummingRHS 1 lam z := by
      have hle := pSummingLHS_le_pSummingRHS 1 lam z hgε_norm
      rw [pSummingLHS_of_ne_top ENNReal.one_ne_top] at hle
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hle
      have hcongr : (∑ i : Fin n, ‖lam i‖ * ‖deriv (lacunaryRademacherPoly ε) (z i)‖) =
          ∑ i : Fin n, ‖lam i‖ * ‖deriv gε (z i)‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [gε]
          rw [NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ (z i).2]
      rwa [hcongr]
    nlinarith [Real.sqrt_nonneg 3]
  exact ⟨isPSummingBloch_iff.mpr ⟨differentiableOn_lacunaryLpMap q, _, hb⟩,
    pSummingBlochConst_le_of_bound hb⟩

/-- **Counterexample to Corollary 1.7(1)**: For every `1 ≤ p ≤ ∞`, there exists a normalized
$p$-summing Bloch mapping into `ℓ_1(ℕ)` (namely `lacunaryLpMap 1`) that is not weakly compact
Bloch. -/
theorem not_forall_isWeaklyCompactBloch_of_pSumming (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ f : NormPSummingBlochSpace p (lp (fun _ : ℕ ↦ ℂ) 1), ¬ IsWeaklyCompactBloch f := by
  have hps : IsPSummingBloch p (lacunaryLpMap 1) :=
    (isPSummingBloch_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p)
      (isPSummingBloch_one_lacunaryLpMap 1).1).1
  let f : NormPSummingBlochSpace p (lp (fun _ : ℕ ↦ ℂ) 1) :=
    ⟨⟨⟨lacunaryLpMap 1, differentiableOn_lacunaryLpMap 1,
      fun _ hz ↦ lacunaryLpMap_of_notMem 1 hz, hps.satisfiesVectorBlochBound⟩,
      lacunaryLpMap_zero 1⟩, hps⟩
  refine ⟨f, fun hwc ↦ ?_⟩
  have hrange : blochRange (f : ℂ → lp (fun _ : ℕ ↦ ℂ) 1) = lacunaryBlochRange 1 :=
    (lacunaryBlochRange_def 1).symm
  exact not_isCompact_closure_weak_lacunaryBlochRange_one (hrange ▸ hwc.2)

/-- **Counterexample to Corollary 1.7(2)**: For every `1 ≤ p ≤ ∞`, there exists a normalized
$p$-summing Bloch mapping into the reflexive Hilbert space `ℓ_2(ℕ)` (namely `lacunaryLpMap 2`)
that is not compact Bloch. -/
theorem not_forall_isCompactBloch_of_reflexive_pSumming (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ f : NormPSummingBlochSpace p (lp (fun _ : ℕ ↦ ℂ) 2), ¬ IsCompactBloch f := by
  have hps : IsPSummingBloch p (lacunaryLpMap 2) :=
    (isPSummingBloch_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p)
      (isPSummingBloch_one_lacunaryLpMap 2).1).1
  let f : NormPSummingBlochSpace p (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨⟨⟨lacunaryLpMap 2, differentiableOn_lacunaryLpMap 2,
      fun _ hz ↦ lacunaryLpMap_of_notMem 2 hz, hps.satisfiesVectorBlochBound⟩,
      lacunaryLpMap_zero 2⟩, hps⟩
  refine ⟨f, fun hc ↦ ?_⟩
  have hrange : blochRange (f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2) = lacunaryBlochRange 2 :=
    (lacunaryBlochRange_def 2).symm
  exact not_isCompact_closure_lacunaryBlochRange_two (hrange ▸ hc.2)

/-- Because `ℓ_2(ℕ)` is reflexive (`lp.surjective_inclusionInDoubleDual`), the universal claim of
Corollary 1.7(2) fails even when restricted to reflexive complex Banach spaces. -/
theorem not_forall_reflexive_isCompactBloch_of_pSumming (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) →
        ∀ f : NormPSummingBlochSpace p X, IsCompactBloch f := by
  intro h
  obtain ⟨f, hnc⟩ := not_forall_isCompactBloch_of_reflexive_pSumming p
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    lp.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  exact hnc (h (lp (fun _ : ℕ ↦ ℂ) 2) hrefl f)

end Counterexamples

end Papers.arxiv_2308_03491
