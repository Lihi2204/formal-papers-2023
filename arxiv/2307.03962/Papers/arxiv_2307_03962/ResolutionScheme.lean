module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.SubsetSelectionExamples
public import PaperLib.Combinatorics.Design.Resolvable

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Resolution of a Block Design Scheme

This module formalizes mechanism decomposition by shared randomness, estimator and worst-case
$\ell_2^2$ risk preservation, the communication cost bound $C(P_U, Q) \le \log_2 |\mathcal{Z}|$,
the resolution-based decomposition of any resolvable block design mechanism, the
$\alpha$-resolution communication cost formula
$C(P_U, Q) = \log_2(v\alpha/k)$, and the explicit `(4, 2)`-block
design resolution example.

## Main declarations

- `Papers.arxiv_2307_03962.IsDecompositionMap`,
  `Papers.arxiv_2307_03962.IsMechanismDecomposition`,
  `Papers.arxiv_2307_03962.decompEstimator`,
  `Papers.arxiv_2307_03962.exists_decompEstimator_of_isMechanismDecomposition`,
  `Papers.arxiv_2307_03962.commCost_le_logb_card_of_decomp`: mechanism decomposition,
  estimator risk preservation (`lem:est_dec`), and communication cost upper bound.
- `Papers.arxiv_2307_03962.blockResPrior`, `Papers.arxiv_2307_03962.blockResMech`,
  `Papers.arxiv_2307_03962.blockResEstimator`,
  `Papers.arxiv_2307_03962.isMechanismDecomposition_blockResMech`,
  `Papers.arxiv_2307_03962.commCost_blockResMech_eq_sub_entropy`,
  `Papers.arxiv_2307_03962.exists_decomp_of_isResolution`,
  `Papers.arxiv_2307_03962.commCost_blockResMech_of_isAlphaResolution`: block design resolution
  construction (`thm:BlockDecomp`) and repaired $\alpha$-resolution formula (`cor:comm_alpha_res`).
- `Papers.arxiv_2307_03962.ex42Resolution`, `Papers.arxiv_2307_03962.ex42ResSubMechMat`,
  `Papers.arxiv_2307_03962.ex42ResPrior`, `Papers.arxiv_2307_03962.ex42ResMech`,
  `Papers.arxiv_2307_03962.isMechanismDecomposition_ex42ResMech`,
  `Papers.arxiv_2307_03962.commCost_ex42ResMech`: repaired `(4, 2)` resolution example
  (`ex:res_block`) achieving 1-bit communication cost.

## Source correspondence

From `resolution.tex`:

- Definition `\label{def:decomp}` and `\eqref{eq:decomposition}` (`resolution.tex:6-12`):
  `Papers.arxiv_2307_03962.IsDecompositionMap`,
  `Papers.arxiv_2307_03962.IsMechanismDecomposition`.
- Lemma `\label{lem:est_dec}` (`resolution.tex:24-35`):
  `Papers.arxiv_2307_03962.decompEstimator`,
  `Papers.arxiv_2307_03962.schemeExpectedSqError_decompEstimator`,
  `Papers.arxiv_2307_03962.schemeLoss_decompEstimator`,
  `Papers.arxiv_2307_03962.isUnbiasedShared_decompEstimator_iff`,
  `Papers.arxiv_2307_03962.exists_decompEstimator_of_isMechanismDecomposition`.
- Communication cost bound (`resolution.tex:38-43`):
  `Papers.arxiv_2307_03962.commCost_le_logb_card_of_decomp`,
  `Papers.arxiv_2307_03962.commCost_lt_logb_card_of_decomp`.
- Example `\label{ex:res_block}` (`resolution.tex:52-83`):
  `Papers.arxiv_2307_03962.ex42Resolution`, `Papers.arxiv_2307_03962.ex42ResSubMechMat`,
  `Papers.arxiv_2307_03962.ex42ResPrior`, `Papers.arxiv_2307_03962.ex42ResMech`,
  `Papers.arxiv_2307_03962.commCost_ex42ResMech`.
- Theorem `\label{thm:BlockDecomp}` (`resolution.tex:87-134`):
  `Papers.arxiv_2307_03962.blockResPrior`, `Papers.arxiv_2307_03962.blockResMech`,
  `Papers.arxiv_2307_03962.commCost_blockResMech_eq_sub_entropy`,
  `Papers.arxiv_2307_03962.exists_decomp_of_isResolution`.
- Corollary `\label{cor:comm_alpha_res}` (`resolution.tex:142-149`):
  `Papers.arxiv_2307_03962.commCost_blockResMech_of_isAlphaResolution`.

## Formalization Notes

See `Papers/arxiv_2307_03962/Errata.lean` for formal refutations of the literal index formula
$\{u, 6 - u\}$ in `\label{ex:res_block}` (repaired here to $\{u, 7 - u\}$) and the missing
$\log_2$ in `\label{cor:comm_alpha_res}` (repaired here to $\log_2(v\alpha/k)$).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_03962

open InformationTheory ProbabilityTheory Configuration

/-! ### Mechanism decomposition and estimator preservation -/

section MechanismDecomposition

variable {U X Y Z : Type*}

/-- Compatibility map condition for decomposing `tildeQ` via `(P_U, Q)` along active-output
injections `f u : activeOutputs Q u → Z`. -/
noncomputable def IsDecompositionMap [Fintype U] [Fintype Y] (P_U : U → ℝ)
    (Q : U → X → Y → ℝ) (tildeQ : X → Z → ℝ) (f : U → Y → Z) : Prop := by
  classical
  exact (∀ u : U, Set.InjOn (f u) (activeOutputs Q u : Set Y)) ∧
    ∀ x : X, ∀ z : Z,
      tildeQ x z =
        ∑ u : U, ∑ y ∈ (activeOutputs Q u).filter (fun y ↦ f u y = z), Q u x y * P_U u

/-- Unfolding formula for `Papers.arxiv_2307_03962.IsDecompositionMap`. -/
lemma isDecompositionMap_def [Fintype U] [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ)
    (tildeQ : X → Z → ℝ) (f : U → Y → Z) :
    IsDecompositionMap P_U Q tildeQ f =
      by classical
         exact (∀ u : U, Set.InjOn (f u) (activeOutputs Q u : Set Y)) ∧
           ∀ x : X, ∀ z : Z,
             tildeQ x z =
               ∑ u : U, ∑ y ∈ (activeOutputs Q u).filter (fun y ↦ f u y = z),
                 Q u x y * P_U u := by rfl

/-- Logical characterization of `Papers.arxiv_2307_03962.IsDecompositionMap`. -/
lemma isDecompositionMap_iff [Fintype U] [Fintype Y] [DecidableEq Z] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {f : U → Y → Z} :
    IsDecompositionMap P_U Q tildeQ f ↔
      (∀ u : U, Set.InjOn (f u) (activeOutputs Q u : Set Y)) ∧
        ∀ x : X, ∀ z : Z,
          tildeQ x z =
            ∑ u : U, ∑ y ∈ (activeOutputs Q u).filter (fun y ↦ f u y = z),
              Q u x y * P_U u := by
  classical
  rw [isDecompositionMap_def]
  have hsum : ∀ (x : X) (z : Z) (u : U),
      (∑ y ∈ @Finset.filter Y (fun y ↦ f u y = z) (Classical.decPred _) (activeOutputs Q u),
          Q u x y * P_U u) =
        ∑ y ∈ (activeOutputs Q u).filter (fun y ↦ f u y = z), Q u x y * P_U u := fun x z u ↦ by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y; simp
  refine and_congr_right fun _ ↦ forall₂_congr fun x z ↦ ?_
  simp_rw [hsum x z]

lemma IsDecompositionMap.injOn [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {tildeQ : X → Z → ℝ} {f : U → Y → Z} (h : IsDecompositionMap P_U Q tildeQ f) (u : U) :
    Set.InjOn (f u) (activeOutputs Q u : Set Y) := by
  classical
  exact (isDecompositionMap_iff.mp h).1 u

lemma IsDecompositionMap.eq_sum [Fintype U] [Fintype Y] [DecidableEq Z] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {f : U → Y → Z}
    (h : IsDecompositionMap P_U Q tildeQ f) (x : X) (z : Z) :
    tildeQ x z =
      ∑ u : U, ∑ y ∈ (activeOutputs Q u).filter (fun y ↦ f u y = z), Q u x y * P_U u :=
  (isDecompositionMap_iff.mp h).2 x z

/-- An $\varepsilon$-LDP shared-randomness mechanism $(P_U, Q)$ is a decomposition of an
$\varepsilon$-LDP no-shared mechanism $\tilde{Q}$ if there exist active-output injections
`f u : activeOutputs Q u → Z` satisfying the marginal compatibility identity. -/
noncomputable def IsMechanismDecomposition [Fintype U] [Fintype Y] [Fintype Z]
    (P_U : U → ℝ) (Q : U → X → Y → ℝ) (tildeQ : X → Z → ℝ) (ε : ℝ) : Prop :=
  IsSharedLDP P_U Q ε ∧ IsNoSharedLDP tildeQ ε ∧
    ∃ f : U → Y → Z, IsDecompositionMap P_U Q tildeQ f

/-- Unfolding formula for `Papers.arxiv_2307_03962.IsMechanismDecomposition`. -/
lemma isMechanismDecomposition_def [Fintype U] [Fintype Y] [Fintype Z] (P_U : U → ℝ)
    (Q : U → X → Y → ℝ) (tildeQ : X → Z → ℝ) (ε : ℝ) :
    IsMechanismDecomposition P_U Q tildeQ ε =
      (IsSharedLDP P_U Q ε ∧ IsNoSharedLDP tildeQ ε ∧
        ∃ f : U → Y → Z, IsDecompositionMap P_U Q tildeQ f) := by rfl

/-- Logical characterization of `Papers.arxiv_2307_03962.IsMechanismDecomposition`. -/
@[simp, grind =]
lemma isMechanismDecomposition_iff [Fintype U] [Fintype Y] [Fintype Z] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {ε : ℝ} :
    IsMechanismDecomposition P_U Q tildeQ ε ↔
      IsSharedLDP P_U Q ε ∧ IsNoSharedLDP tildeQ ε ∧
        ∃ f : U → Y → Z, IsDecompositionMap P_U Q tildeQ f := by exact Iff.rfl

lemma IsMechanismDecomposition.isSharedLDP [Fintype U] [Fintype Y] [Fintype Z] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsMechanismDecomposition P_U Q tildeQ ε) : IsSharedLDP P_U Q ε := h.1

lemma IsMechanismDecomposition.isNoSharedLDP [Fintype U] [Fintype Y] [Fintype Z] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsMechanismDecomposition P_U Q tildeQ ε) : IsNoSharedLDP tildeQ ε := h.2.1

lemma IsMechanismDecomposition.exists_map [Fintype U] [Fintype Y] [Fintype Z] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {ε : ℝ}
    (h : IsMechanismDecomposition P_U Q tildeQ ε) :
    ∃ f : U → Y → Z, IsDecompositionMap P_U Q tildeQ f := h.2.2

/-- Estimator induced on `(P_U, Q)` from a no-shared estimator `tildeP_hat` along `f`. -/
def decompEstimator {n v : ℕ} (f : U → Y → Z) (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    (Fin n → U × Y) → Fin v → ℝ :=
  fun w ↦ tildeP_hat (fun i ↦ f (w i).1 (w i).2)

/-- Unfolding formula for `Papers.arxiv_2307_03962.decompEstimator`. -/
lemma decompEstimator_def {n v : ℕ} (f : U → Y → Z)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    decompEstimator f tildeP_hat = fun w ↦ tildeP_hat (fun i ↦ f (w i).1 (w i).2) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.decompEstimator`. -/
@[simp, grind =]
lemma decompEstimator_apply {n v : ℕ} (f : U → Y → Z)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) (w : Fin n → U × Y) :
    decompEstimator f tildeP_hat w = tildeP_hat (fun i ↦ f (w i).1 (w i).2) := by rfl

private lemma sum_singleClientWeight_decomp [Fintype U] [Fintype Y] [DecidableEq Z]
    {v : ℕ} {P_X : Fin v → ℝ} {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ}
    {tildeQ : Fin v → Z → ℝ} {f : U → Y → Z}
    [Fintype {p : U × Y // p.2 ∈ activeOutputs Q p.1}]
    (hf : IsDecompositionMap P_U Q tildeQ f) (z₀ : Z) :
    ∑ p ∈ (Finset.univ : Finset {p : U × Y // p.2 ∈ activeOutputs Q p.1}).filter
        (fun p ↦ f p.1.1 p.1.2 = z₀), singleClientWeight v P_X P_U Q p.1 =
      ∑ x : Fin v, P_X x * tildeQ x z₀ := by
  classical
  let g : U × Y → ℝ := fun p ↦
    if p.2 ∈ activeOutputs Q p.1 ∧ f p.1 p.2 = z₀ then singleClientWeight v P_X P_U Q p else 0
  have hlhs :
      ∑ p ∈ (Finset.univ : Finset {p : U × Y // p.2 ∈ activeOutputs Q p.1}).filter
          (fun p ↦ f p.1.1 p.1.2 = z₀), singleClientWeight v P_X P_U Q p.1 =
        ∑ p : U × Y, g p := by
    rw [Finset.sum_filter]
    have hsub :
        (∑ p : {p : U × Y // p.2 ∈ activeOutputs Q p.1},
            if f p.1.1 p.1.2 = z₀ then singleClientWeight v P_X P_U Q p.1 else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : U × Y ↦ p.2 ∈ activeOutputs Q p.1),
            if f p.1 p.2 = z₀ then singleClientWeight v P_X P_U Q p else 0 :=
      (Finset.sum_subtype (Finset.univ.filter (fun p : U × Y ↦ p.2 ∈ activeOutputs Q p.1))
        (fun _ ↦ by simp)
        (fun p ↦ if f p.1 p.2 = z₀ then singleClientWeight v P_X P_U Q p else 0)).symm
    rw [hsub, Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [g]
    by_cases hy : y ∈ activeOutputs Q u <;> by_cases hfz : f u y = z₀ <;>
      simp only [hy, hfz, and_self, and_false, false_and, ↓reduceIte]
  have hrhs :
      ∑ p : U × Y, g p =
        ∑ u : U, ∑ y ∈ (activeOutputs Q u).filter (fun y ↦ f u y = z₀),
          singleClientWeight v P_X P_U Q (u, y) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_filter]
    calc ∑ y : Y, g (u, y)
        = ∑ y ∈ activeOutputs Q u, g (u, y) := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
            dsimp only [g]
            simp only [hy, false_and, ↓reduceIte]
      _ = ∑ y ∈ activeOutputs Q u,
            if f u y = z₀ then singleClientWeight v P_X P_U Q (u, y) else 0 := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          dsimp only [g]
          by_cases hfz : f u y = z₀ <;> simp only [hy, hfz, and_self, true_and, ↓reduceIte]
  rw [hlhs, hrhs]
  simp_rw [singleClientWeight_apply, Finset.mul_sum]
  have hinner : ∀ u : U,
      (∑ y ∈ (activeOutputs Q u).filter (fun y ↦ f u y = z₀),
          ∑ x : Fin v, P_U u * (P_X x * Q u x y)) =
        ∑ x : Fin v, ∑ y ∈ (activeOutputs Q u).filter (fun y ↦ f u y = z₀),
          P_U u * (P_X x * Q u x y) := fun _ ↦ Finset.sum_comm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hf.eq_sum x z₀, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma sum_sampleWeight_comp_decompMap {n v : ℕ} [Fintype U] [Fintype Y] [Fintype Z]
    {P_X : Fin v → ℝ} {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} {tildeQ : Fin v → Z → ℝ}
    {f : U → Y → Z} (hQnn : ∀ u x y, 0 ≤ Q u x y) (hf : IsDecompositionMap P_U Q tildeQ f)
    (g : (Fin n → Z) → ℝ) :
    ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w * g (fun i ↦ f (w i).1 (w i).2) =
      ∑ z : Fin n → Z, noSharedSampleWeight n v P_X tildeQ z * g z := by
  classical
  let A := {p : U × Y // p.2 ∈ activeOutputs Q p.1}
  let ι : (Fin n → A) → (Fin n → U × Y) := fun a i ↦ (a i).1
  have hι_inj : Function.Injective ι := fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  have hstep1 :
      (∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w * g (fun i ↦ f (w i).1 (w i).2)) =
        ∑ a : Fin n → A, sampleWeight n v P_X P_U Q (ι a) * g (fun i ↦ f (a i).1.1 (a i).1.2) := by
    symm
    calc ∑ a : Fin n → A, sampleWeight n v P_X P_U Q (ι a) * g (fun i ↦ f (a i).1.1 (a i).1.2)
        = ∑ w ∈ Finset.univ.image ι,
            sampleWeight n v P_X P_U Q w * g (fun i ↦ f (w i).1 (w i).2) := by
          rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ hι_inj h)]
      _ = ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w * g (fun i ↦ f (w i).1 (w i).2) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
          have hnot : ¬ ∀ i : Fin n, (w i).2 ∈ activeOutputs Q (w i).1 := fun hall ↦
            hw (Finset.mem_image.mpr ⟨fun i ↦ ⟨w i, hall i⟩, Finset.mem_univ _, rfl⟩)
          push Not at hnot
          obtain ⟨i₀, hi₀⟩ := hnot
          have h0 : singleClientWeight v P_X P_U Q (w i₀) = 0 := by
            rw [singleClientWeight_apply, Finset.sum_eq_zero fun x _ ↦ by
              rw [eq_zero_of_notMem_activeOutputs (fun x' ↦ hQnn (w i₀).1 x' (w i₀).2) hi₀ x,
                mul_zero], mul_zero]
          rw [sampleWeight_apply, Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
  let F : (Fin n → A) → (Fin n → Z) := fun a i ↦ f (a i).1.1 (a i).1.2
  rw [hstep1, ← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → A)) F]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hfiber :
      (∑ a ∈ Finset.univ.filter (fun a : Fin n → A ↦ F a = z),
          sampleWeight n v P_X P_U Q (ι a) * g (F a)) =
        (∑ a ∈ Finset.univ.filter (fun a : Fin n → A ↦ F a = z),
          sampleWeight n v P_X P_U Q (ι a)) * g z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [hfiber]
  congr 1
  let S : Fin n → Finset A := fun i ↦ Finset.univ.filter (fun p : A ↦ f p.1.1 p.1.2 = z i)
  have hpi : Finset.univ.filter (fun a : Fin n → A ↦ F a = z) = Fintype.piFinset S := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S, F]
    exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
  rw [hpi]
  simp_rw [sampleWeight_apply]
  change (∑ a ∈ Fintype.piFinset S, ∏ i : Fin n, singleClientWeight v P_X P_U Q (a i).1) =
    noSharedSampleWeight n v P_X tildeQ z
  rw [← Finset.prod_univ_sum S (fun _ p ↦ singleClientWeight v P_X P_U Q p.1),
    noSharedSampleWeight_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact sum_singleClientWeight_decomp hf (z i)

/-- Expected squared $\ell_2$ error preservation under mechanism decomposition. -/
theorem schemeExpectedSqError_decompEstimator {n v : ℕ} [Fintype U] [Fintype Y] [Fintype Z]
    {P_X : Fin v → ℝ} {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} {tildeQ : Fin v → Z → ℝ}
    {f : U → Y → Z} (hQnn : ∀ u x y, 0 ≤ Q u x y) (hf : IsDecompositionMap P_U Q tildeQ f)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    schemeExpectedSqError P_X P_U Q (decompEstimator f tildeP_hat) =
      noSharedExpectedSqError P_X tildeQ tildeP_hat := by
  rw [schemeExpectedSqError_def, noSharedExpectedSqError_def]
  exact sum_sampleWeight_comp_decompMap hQnn hf fun z ↦
    ‖(WithLp.equiv 2 (Fin v → ℝ)).symm P_X -
      (WithLp.equiv 2 (Fin v → ℝ)).symm (tildeP_hat z)‖ ^ 2

/-- Worst-case $\ell_2^2$ estimation loss preservation under mechanism decomposition. -/
theorem schemeLoss_decompEstimator {n v : ℕ} [Fintype U] [Fintype Y] [Fintype Z]
    {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} {tildeQ : Fin v → Z → ℝ}
    {f : U → Y → Z} (hQnn : ∀ u x y, 0 ≤ Q u x y) (hf : IsDecompositionMap P_U Q tildeQ f)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    schemeLoss P_U Q (decompEstimator f tildeP_hat) =
      noSharedSchemeLoss tildeQ tildeP_hat := by
  simp_rw [schemeLoss_def, noSharedSchemeLoss_def, schemeExpectedSqError_decompEstimator hQnn hf]

/-- Equivalence of unbiasedness for `decompEstimator f tildeP_hat` and `tildeP_hat`. -/
theorem isUnbiasedShared_decompEstimator_iff {n v : ℕ} [Fintype U] [Fintype Y] [Fintype Z]
    {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} {tildeQ : Fin v → Z → ℝ}
    {f : U → Y → Z} (hQnn : ∀ u x y, 0 ≤ Q u x y) (hf : IsDecompositionMap P_U Q tildeQ f)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    IsUnbiasedShared P_U Q (decompEstimator f tildeP_hat) ↔
      IsUnbiasedNoShared tildeQ tildeP_hat := by
  simp only [isUnbiasedShared_iff, isUnbiasedNoShared_iff]
  exact forall₃_congr fun P_X _ x ↦ by
    rw [decompEstimator_def, sum_sampleWeight_comp_decompMap hQnn hf fun z ↦ tildeP_hat z x]

/-- Any decomposition `(P_U, Q)` of `tildeQ` lifts any estimator `tildeP_hat` to an estimator
`P_hat := decompEstimator f tildeP_hat` with identical worst-case estimation loss and
unbiasedness. -/
theorem exists_decompEstimator_of_isMechanismDecomposition {n v : ℕ} [Fintype U] [Fintype Y]
    [Fintype Z] {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} {tildeQ : Fin v → Z → ℝ} {ε : ℝ}
    (hdec : IsMechanismDecomposition P_U Q tildeQ ε)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    ∃ f : U → Y → Z, IsDecompositionMap P_U Q tildeQ f ∧
      let P_hat := decompEstimator f tildeP_hat
      (∀ P_X : Fin v → ℝ,
        schemeExpectedSqError P_X P_U Q P_hat = noSharedExpectedSqError P_X tildeQ tildeP_hat) ∧
      schemeLoss P_U Q P_hat = noSharedSchemeLoss tildeQ tildeP_hat ∧
      (IsUnbiasedShared P_U Q P_hat ↔ IsUnbiasedNoShared tildeQ tildeP_hat) := by
  obtain ⟨f, hf⟩ := hdec.exists_map
  have hQnn : ∀ u x y, 0 ≤ Q u x y := fun u x y ↦ (hdec.isSharedLDP.isProbDist_Q u x).nonneg y
  exact ⟨f, hf, fun _ ↦ schemeExpectedSqError_decompEstimator hQnn hf tildeP_hat,
    schemeLoss_decompEstimator hQnn hf tildeP_hat,
    isUnbiasedShared_decompEstimator_iff hQnn hf tildeP_hat⟩

/-- Active output cardinality is bounded by `Fintype.card Z` whenever `f u` is injective on
`activeOutputs Q u`. -/
lemma card_activeOutputs_le_of_injOn [Fintype Y] [Fintype Z] {Q : U → X → Y → ℝ}
    {f : U → Y → Z} {u : U} (hf : Set.InjOn (f u) (activeOutputs Q u : Set Y)) :
    (activeOutputs Q u).card ≤ Fintype.card Z :=
  (Finset.card_le_card_of_injOn (f u) (fun _ _ ↦ Finset.mem_univ _) hf).trans_eq Finset.card_univ

/-- Any mechanism decomposition `(P_U, Q)` into `Z` has communication cost
`commCost P_U Q ≤ Real.logb 2 (Fintype.card Z)`. -/
theorem commCost_le_logb_card_of_decomp [Fintype U] [Fintype Y] [Fintype Z] [Nonempty X]
    {P_U : U → ℝ} {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {ε : ℝ}
    (hdec : IsMechanismDecomposition P_U Q tildeQ ε) :
    commCost P_U Q ≤ Real.logb 2 (Fintype.card Z) := by
  obtain ⟨f, hf⟩ := hdec.exists_map
  have hPU := hdec.isSharedLDP.isProbDist_U
  calc commCost P_U Q
      = ∑ u : U, P_U u * Real.logb 2 (activeOutputs Q u).card := commCost_def P_U Q
    _ ≤ ∑ u : U, P_U u * Real.logb 2 (Fintype.card Z) := by
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hPU.nonneg u)
        exact Real.logb_le_logb_of_le (by norm_num)
          (Nat.cast_pos.mpr (activeOutputs_nonempty (hdec.isSharedLDP.isProbDist_Q u)).card_pos)
          (by exact_mod_cast card_activeOutputs_le_of_injOn (hf.injOn u))
    _ = Real.logb 2 (Fintype.card Z) := by rw [← Finset.sum_mul, hPU.sum_eq_one, one_mul]

/-- Communication cost comparison: any decomposition `(P_U, Q)` of `tildeQ` has communication
cost at most that of `tildeQ`. -/
theorem commCost_le_commCost_noShared_of_decomp [Fintype U] [Fintype Y] [Fintype Z] [Nonempty X]
    {P_U : U → ℝ} {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {ε : ℝ}
    (hdec : IsMechanismDecomposition P_U Q tildeQ ε) :
    commCost P_U Q ≤ commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ tildeQ) := by
  rw [commCost_noShared_eq hdec.isNoSharedLDP.isNoSharedMechanism]
  exact commCost_le_logb_card_of_decomp hdec

/-- Strict communication cost reduction whenever some realization `u₀` has strictly fewer active
outputs than `Fintype.card Z`. -/
theorem commCost_lt_logb_card_of_decomp [Fintype U] [Fintype Y] [Fintype Z] [Nonempty X]
    {P_U : U → ℝ} {Q : U → X → Y → ℝ} {tildeQ : X → Z → ℝ} {ε : ℝ}
    (hdec : IsMechanismDecomposition P_U Q tildeQ ε)
    (hstrict : ∃ u₀ : U, (activeOutputs Q u₀).card < Fintype.card Z) :
    commCost P_U Q < Real.logb 2 (Fintype.card Z) := by
  obtain ⟨f, hf⟩ := hdec.exists_map
  obtain ⟨u₀, hu₀⟩ := hstrict
  have hPU := hdec.isSharedLDP.isProbDist_U
  have hterm_le : ∀ u ∈ (Finset.univ : Finset U),
      P_U u * Real.logb 2 (activeOutputs Q u).card ≤ P_U u * Real.logb 2 (Fintype.card Z) :=
    fun u _ ↦ mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num)
      (Nat.cast_pos.mpr (activeOutputs_nonempty (hdec.isSharedLDP.isProbDist_Q u)).card_pos)
      (by exact_mod_cast card_activeOutputs_le_of_injOn (hf.injOn u))) (hPU.nonneg u)
  have hterm_lt : P_U u₀ * Real.logb 2 (activeOutputs Q u₀).card <
      P_U u₀ * Real.logb 2 (Fintype.card Z) :=
    mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num)
      (Nat.cast_pos.mpr (activeOutputs_nonempty (hdec.isSharedLDP.isProbDist_Q u₀)).card_pos)
      (by exact_mod_cast hu₀)) (hdec.isSharedLDP.pos_U u₀)
  calc commCost P_U Q
      = ∑ u : U, P_U u * Real.logb 2 (activeOutputs Q u).card := commCost_def P_U Q
    _ < ∑ u : U, P_U u * Real.logb 2 (Fintype.card Z) :=
        Finset.sum_lt_sum hterm_le ⟨u₀, Finset.mem_univ u₀, hterm_lt⟩
    _ = Real.logb 2 (Fintype.card Z) := by rw [← Finset.sum_mul, hPU.sum_eq_one, one_mul]

end MechanismDecomposition

/-! ### Resolution of a block design scheme (`thm:BlockDecomp`, `cor:comm_alpha_res`) -/

section BlockDesignResolution

variable {P L : Type*}

/-- Shared-randomness distribution $P_U(C) = |C| / |L|$ over the resolution classes
$C \in \mathcal{R}$. -/
noncomputable def blockResPrior [Fintype L] [DecidableEq L]
    (R : Finpartition (Finset.univ : Finset L)) (u : R.parts) : ℝ :=
  (u.1.card : ℝ) / (Fintype.card L : ℝ)

/-- Unfolding formula for `Papers.arxiv_2307_03962.blockResPrior`. -/
lemma blockResPrior_def [Fintype L] [DecidableEq L] (R : Finpartition (Finset.univ : Finset L)) :
    blockResPrior R = fun u ↦ (u.1.card : ℝ) / (Fintype.card L : ℝ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.blockResPrior`. -/
@[simp, grind =]
lemma blockResPrior_apply [Fintype L] [DecidableEq L] (R : Finpartition (Finset.univ : Finset L))
    (u : R.parts) : blockResPrior R u = (u.1.card : ℝ) / (Fintype.card L : ℝ) := by rfl

lemma blockResPrior_pos [Fintype L] [DecidableEq L] [Nonempty L]
    (R : Finpartition (Finset.univ : Finset L)) (u : R.parts) : 0 < blockResPrior R u := by
  have hne : u.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (R.ne_bot u.2)
  exact div_pos (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr (Fintype.card_pos (α := L)))

theorem isProbDist_blockResPrior [Fintype L] [DecidableEq L] [Nonempty L]
    (R : Finpartition (Finset.univ : Finset L)) : IsProbDist (blockResPrior R) := by
  refine isProbDist_iff.mpr ⟨fun u ↦ (blockResPrior_pos R u).le, ?_⟩
  simp_rw [blockResPrior_apply, ← Finset.sum_div]
  have hsum : ∑ u : R.parts, (u.1.card : ℝ) = (Fintype.card L : ℝ) := by
    have hnat : ∑ u : R.parts, u.1.card = Fintype.card L := by
      rw [Finset.sum_coe_sort R.parts (fun C ↦ C.card)]
      exact R.sum_card_parts.trans Finset.card_univ
    exact_mod_cast hnat
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := L)))]

lemma resolutionClass_card_mul_r_eq [Finite P] [Fintype L] [Membership P L]
    [Nonempty P] {r k α : ℕ} [IsTactical P L r k] {C : Finset L}
    (hC : IsResolutionClass P C α) :
    C.card * r = Fintype.card L * α := by
  cases nonempty_fintype P
  have h1 : Fintype.card P * r = Fintype.card L * k :=
    IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul
  have h2 : k * C.card = Fintype.card P * α := hC.card_mul_eq_card_mul_alpha
  have hmul : Fintype.card P * (C.card * r) = Fintype.card P * (Fintype.card L * α) := by
    calc Fintype.card P * (C.card * r)
        = C.card * (Fintype.card P * r) := by ring
      _ = C.card * (Fintype.card L * k) := by rw [h1]
      _ = Fintype.card L * (k * C.card) := by ring
      _ = Fintype.card L * (Fintype.card P * α) := by rw [h2]
      _ = Fintype.card P * (Fintype.card L * α) := by ring
  exact Nat.mul_left_cancel Fintype.card_pos hmul

lemma blockResPrior_eq_alpha_div_r [Finite P] [Fintype L] [DecidableEq L] [Membership P L]
    [Nonempty P] [Nonempty L] {r k : ℕ} [IsTactical P L r k]
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) (u : R.parts) :
    blockResPrior R u = (αFn u.1 : ℝ) / (r : ℝ) := by
  cases nonempty_fintype P
  have hnat := resolutionClass_card_mul_r_eq (P := P) (L := L) (r := r) (k := k) (hR u.1 u.2)
  have hr_pos : 0 < r := by
    have h1 : Fintype.card P * r = Fintype.card L * k :=
      IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul
    have hk_pos : 0 < k := by
      have h2 : k * u.1.card = Fintype.card P * αFn u.1 :=
        (hR u.1 u.2).card_mul_eq_card_mul_alpha
      have hpos : 0 < Fintype.card P * αFn u.1 :=
        Nat.mul_pos Fintype.card_pos (hR u.1 u.2).alpha_pos
      rw [← h2] at hpos
      exact Nat.pos_of_mul_pos_right hpos
    have hpos : 0 < Fintype.card L * k := Nat.mul_pos Fintype.card_pos hk_pos
    rw [← h1] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hcast : (u.1.card : ℝ) * (r : ℝ) = (Fintype.card L : ℝ) * (αFn u.1 : ℝ) := by
    exact_mod_cast hnat
  rw [blockResPrior_apply, div_eq_div_iff (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := L)))
    (Nat.cast_ne_zero.mpr hr_pos.ne')]
  linarith

/-- Conditional channel $Q(y \mid u, x)$ induced by a resolution $\mathcal{R}$ over active
parts $C \in \mathcal{R}$. -/
noncomputable def blockResMech (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L]
    (R : Finpartition (Finset.univ : Finset L)) (αFn : Finset L → ℕ) (ε : ℝ)
    (u : R.parts) (x : P) (y : L) : ℝ := by
  classical
  exact if y ∈ u.1 then
    (if x ∈ y then Real.exp ε else 1) /
      ((αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ))
  else 0

/-- Unfolding formula for `Papers.arxiv_2307_03962.blockResMech`. -/
lemma blockResMech_def (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L]
    (R : Finpartition (Finset.univ : Finset L)) (αFn : Finset L → ℕ) (ε : ℝ) :
    blockResMech P L R αFn ε = fun u x y ↦ by
      classical
      exact if y ∈ u.1 then
        (if x ∈ y then Real.exp ε else 1) /
          ((αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ))
      else 0 := by rfl

lemma blockResMech_apply_of_mem [Fintype L] [DecidableEq L] [Membership P L]
    (R : Finpartition (Finset.univ : Finset L)) (αFn : Finset L → ℕ) (ε : ℝ)
    {u : R.parts} (x : P) {y : L} (hy : y ∈ u.1) :
    blockResMech P L R αFn ε u x y =
      (by classical exact if x ∈ y then Real.exp ε else 1) /
        ((αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ)) := by
  classical
  rw [blockResMech_def]
  simp [hy]

lemma blockResMech_apply_of_notMem [Fintype L] [DecidableEq L] [Membership P L]
    (R : Finpartition (Finset.univ : Finset L)) (αFn : Finset L → ℕ) (ε : ℝ)
    {u : R.parts} (x : P) {y : L} (hy : y ∉ u.1) :
    blockResMech P L R αFn ε u x y = 0 := by
  classical
  rw [blockResMech_def]
  simp [hy]

lemma blockResMech_denom_pos [Fintype L] [DecidableEq L]
    (R : Finpartition (Finset.univ : Finset L)) (αFn : Finset L → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (u : R.parts) :
    0 < (αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ) := by
  have hne : u.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (R.ne_bot u.2)
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have h1 : 0 ≤ (αFn u.1 : ℝ) * (Real.exp ε - 1) := mul_nonneg (Nat.cast_nonneg _) hexp
  have h2 : (0 : ℝ) < u.1.card := Nat.cast_pos.mpr hne.card_pos
  linarith

@[simp, grind =]
lemma activeOutputs_blockResMech [Fintype L] [DecidableEq L] [Membership P L] [Nonempty P]
    (R : Finpartition (Finset.univ : Finset L)) (αFn : Finset L → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (u : R.parts) :
    activeOutputs (blockResMech P L R αFn ε) u = u.1 := by
  classical
  ext y
  rw [mem_activeOutputs_iff]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hy
    rw [blockResMech_apply_of_notMem R αFn ε x hy] at hx
    exact lt_irrefl 0 hx
  · intro hy
    obtain ⟨x₀⟩ := ‹Nonempty P›
    refine ⟨x₀, ?_⟩
    rw [blockResMech_apply_of_mem R αFn ε x₀ hy]
    have hD := blockResMech_denom_pos R αFn hε u
    by_cases hmem : x₀ ∈ y <;> simp [hmem, hD, Real.exp_pos]

/-- `blockResMech` defines a valid shared-randomness mechanism for any resolution `R`. -/
theorem isSharedMechanism_blockResMech [Fintype L] [DecidableEq L] [Membership P L] [Nonempty P]
    [Nonempty L] {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) {ε : ℝ} (hε : 0 ≤ ε) :
    IsSharedMechanism (blockResPrior R) (blockResMech P L R αFn ε) := by
  classical
  rw [isSharedMechanism_iff]
  refine ⟨isProbDist_blockResPrior R, blockResPrior_pos R, fun u x ↦ isProbDist_iff.mpr ⟨?_, ?_⟩,
    fun y ↦ ?_⟩
  · intro y
    have hD := blockResMech_denom_pos R αFn hε u
    by_cases hy : y ∈ u.1
    · rw [blockResMech_apply_of_mem R αFn ε x hy]
      by_cases hmem : x ∈ y <;> simp only [hmem, ite_true, ite_false] <;> positivity
    · rw [blockResMech_apply_of_notMem R αFn ε x hy]
  · have hD := blockResMech_denom_pos R αFn hε u
    have hsub :
        (∑ y : L, blockResMech P L R αFn ε u x y) =
          ∑ y ∈ u.1,
            ((if x ∈ y then Real.exp ε else 1) /
              ((αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ))) := by
      calc (∑ y : L, blockResMech P L R αFn ε u x y)
          = ∑ y ∈ u.1, blockResMech P L R αFn ε u x y := by
            symm
            refine Finset.sum_subset (Finset.subset_univ u.1) fun y _ hy ↦
              blockResMech_apply_of_notMem R αFn ε x hy
        _ = ∑ y ∈ u.1, ((if x ∈ y then Real.exp ε else 1) /
              ((αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ))) := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [blockResMech_apply_of_mem R αFn ε x hy]
    rw [hsub, ← Finset.sum_div]
    have hcard_mem : (u.1.filter (fun y : L ↦ x ∈ y)).card = αFn u.1 :=
      (hR u.1 u.2).card_filter_eq x
    have hsum_ite :
        (∑ y ∈ u.1, if x ∈ y then Real.exp ε else (1 : ℝ)) =
          (αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ) := by
      have hite : ∀ y : L,
          (if x ∈ y then Real.exp ε else (1 : ℝ)) =
            (Real.exp ε - 1) * (if x ∈ y then (1 : ℝ) else 0) + 1 := fun y ↦ by
        by_cases h : x ∈ y <;> simp [h]
      simp_rw [hite, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have hind : ∑ y ∈ u.1, (if x ∈ y then (1 : ℝ) else 0) = (αFn u.1 : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_mem]
      rw [hind]; ring
    rw [hsum_ite, div_self hD.ne']
  · obtain ⟨x₀⟩ := ‹Nonempty P›
    let u₀ : R.parts := ⟨R.part y, R.part_mem.mpr (Finset.mem_univ y)⟩
    have hy : y ∈ u₀.1 := R.mem_part (Finset.mem_univ y)
    refine ⟨u₀, x₀, ?_⟩
    rw [blockResMech_apply_of_mem R αFn ε x₀ hy]
    have hD := blockResMech_denom_pos R αFn hε u₀
    by_cases hmem : x₀ ∈ y <;> simp [hmem, hD, Real.exp_pos]

/-- `blockResMech` satisfies shared-randomness $\varepsilon$-LDP (`IsSharedLDP`) for `ε > 0`. -/
theorem isSharedLDP_blockResMech [Fintype L] [DecidableEq L] [Membership P L] [Nonempty P]
    [Nonempty L] {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) {ε : ℝ} (hε : 0 < ε) :
    IsSharedLDP (blockResPrior R) (blockResMech P L R αFn ε) ε := by
  classical
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
  rw [isSharedLDP_iff_pointwise]
  refine ⟨hε, isSharedMechanism_blockResMech hR hε.le, fun u x x' y ↦ ?_⟩
  by_cases hy : y ∈ u.1
  · have hD := blockResMech_denom_pos R αFn hε.le u
    rw [blockResMech_apply_of_mem R αFn ε x hy, blockResMech_apply_of_mem R αFn ε x' hy]
    by_cases hx : x ∈ y <;> by_cases hx' : x' ∈ y <;> simp only [hx, hx', ite_true, ite_false]
    · exact le_mul_of_one_le_left (by positivity) hexp1
    · rw [mul_div_assoc', mul_one]
    · calc 1 / ((αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ))
          ≤ Real.exp ε / ((αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ)) := by gcongr
        _ ≤ Real.exp ε *
              (Real.exp ε / ((αFn u.1 : ℝ) * (Real.exp ε - 1) + (u.1.card : ℝ))) :=
            le_mul_of_one_le_left (by positivity) hexp1
    · exact le_mul_of_one_le_left (by positivity) hexp1
  · rw [blockResMech_apply_of_notMem R αFn ε x hy,
      blockResMech_apply_of_notMem R αFn ε x' hy, mul_zero]

/-- Identity map `fun _ y ↦ y` verifies the decomposition identity for `blockResMech` and
`blockDesignMech`. -/
theorem isDecompositionMap_blockResMech [Finite P] [Fintype L] [DecidableEq L] [Membership P L]
    [Nonempty P] [Nonempty L] {r k : ℕ} [IsTactical P L r k]
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) {ε : ℝ} (hε : 0 ≤ ε) :
    IsDecompositionMap (blockResPrior R) (blockResMech P L R αFn ε)
      (blockDesignMech P L r ε) (fun (_ : R.parts) (y : L) ↦ y) := by
  classical
  cases nonempty_fintype P
  rw [isDecompositionMap_iff]
  refine ⟨fun _ y₁ _ y₂ _ h ↦ h, fun x z ↦ ?_⟩
  let uz : R.parts := ⟨R.part z, R.part_mem.mpr (Finset.mem_univ z)⟩
  have hz_mem : z ∈ uz.1 := R.mem_part (Finset.mem_univ z)
  have hinner : ∀ u : R.parts,
      (∑ y ∈ (activeOutputs (blockResMech P L R αFn ε) u).filter (fun y ↦ y = z),
          blockResMech P L R αFn ε u x y * blockResPrior R u) =
        if u = uz then blockResMech P L R αFn ε uz x z * blockResPrior R uz else 0 := fun u ↦ by
    rw [activeOutputs_blockResMech R αFn hε u]
    by_cases hzu : z ∈ u.1
    · have hu_eq : u = uz := Subtype.ext (R.part_eq_of_mem u.2 hzu).symm
      subst hu_eq
      have hfilt : uz.1.filter (fun y ↦ y = z) = {z} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ h.symm ▸ ⟨hz_mem, rfl⟩⟩
      rw [hfilt, Finset.sum_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · have hneq : u ≠ uz := fun heq ↦ hzu (heq ▸ hz_mem)
      have hfilt : u.1.filter (fun y ↦ y = z) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hy rfl; exact hzu hy
      rw [hfilt, Finset.sum_empty, ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [blockResMech_apply_of_mem R αFn ε x hz_mem, blockResPrior_apply]
  have hnat := resolutionClass_card_mul_r_eq (P := P) (L := L) (r := r) (k := k) (hR uz.1 uz.2)
  have hcast : (uz.1.card : ℝ) * (r : ℝ) = (Fintype.card L : ℝ) * (αFn uz.1 : ℝ) := by
    exact_mod_cast hnat
  have hD1 : 0 < (αFn uz.1 : ℝ) * (Real.exp ε - 1) + (uz.1.card : ℝ) :=
    blockResMech_denom_pos R αFn hε uz
  have hD2 : 0 < (Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ) :=
    blockDesignMech_denom_pos L r hε
  have hcard_L : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden_eq :
      ((αFn uz.1 : ℝ) * (Real.exp ε - 1) + (uz.1.card : ℝ)) * (Fintype.card L : ℝ) =
        ((Real.exp ε - 1) * (r : ℝ) + (Fintype.card L : ℝ)) * (uz.1.card : ℝ) := by
    linear_combination -(Real.exp ε - 1) * hcast
  by_cases hx : x ∈ z
  · rw [blockDesignMech_apply_of_mem r ε hx]
    simp only [hx, ite_true]
    rw [div_mul_div_comm, div_eq_div_iff hD2.ne' (mul_ne_zero hD1.ne' hcard_L)]
    linear_combination Real.exp ε * hden_eq
  · rw [blockDesignMech_apply_of_notMem r ε hx]
    simp only [hx, ite_false]
    rw [div_mul_div_comm, div_eq_div_iff hD2.ne' (mul_ne_zero hD1.ne' hcard_L)]
    linear_combination hden_eq

/-- `(blockResPrior R, blockResMech P L R αFn ε)` is an $\varepsilon$-LDP decomposition of
`blockDesignMech P L r ε` for any resolution `R`. -/
theorem isMechanismDecomposition_blockResMech [Finite P] [Fintype L] [DecidableEq L]
    [Membership P L] [Nonempty P] [Nonempty L] {r k : ℕ} [IsTactical P L r k]
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) {ε : ℝ} (hε : 0 < ε) :
    IsMechanismDecomposition (blockResPrior R) (blockResMech P L R αFn ε)
      (blockDesignMech P L r ε) ε :=
  ⟨isSharedLDP_blockResMech hR hε, isNoSharedLDP_blockDesignMech hε,
    _, isDecompositionMap_blockResMech (k := k) hR hε.le⟩

/-- Canonical estimator for the resolution of a block design scheme. -/
noncomputable def blockResEstimator (n v k : ℕ) (L : Type*) [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] (R : Finpartition (Finset.univ : Finset L)) (ε : ℝ) :
    (Fin n → R.parts × L) → Fin v → ℝ :=
  decompEstimator (fun (_ : R.parts) (y : L) ↦ y) (blockDesignEstimator n v k L ε)

/-- Unfolding formula for `Papers.arxiv_2307_03962.blockResEstimator`. -/
lemma blockResEstimator_def (n v k : ℕ) (L : Type*) [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] (R : Finpartition (Finset.univ : Finset L)) (ε : ℝ) :
    blockResEstimator n v k L R ε =
      decompEstimator (fun (_ : R.parts) (y : L) ↦ y) (blockDesignEstimator n v k L ε) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.blockResEstimator`. -/
@[simp, grind =]
lemma blockResEstimator_apply (n v k : ℕ) (L : Type*) [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] (R : Finpartition (Finset.univ : Finset L)) (ε : ℝ)
    (w : Fin n → R.parts × L) (x : Fin v) :
    blockResEstimator n v k L R ε w x =
      blockDesignEstimator n v k L ε (fun i ↦ (w i).2) x := by rfl

/-- `blockResEstimator` is unbiased for `(blockResPrior R, blockResMech)` on any resolvable block
design (`0 < n`, `0 < k < v`, `ε > 0`). -/
theorem isUnbiasedShared_blockResMech {n v k r m : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass (Fin v) C (αFn C)) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedShared (blockResPrior R) (blockResMech (Fin v) L R αFn ε)
      (blockResEstimator n v k L R ε) := by
  have : Nonempty (Fin v) := ⟨⟨0, lt_trans hk hkv⟩⟩
  have hmech := isSharedMechanism_blockResMech hR hε.le
  have hmap := isDecompositionMap_blockResMech (P := Fin v) (L := L) (r := r) (k := k) hR hε.le
  rw [blockResEstimator_def, isUnbiasedShared_decompEstimator_iff
    (fun u x y ↦ (hmech.isProbDist_Q u x).nonneg y) hmap]
  exact isUnbiasedNoShared_blockDesign (m := m) hn hk hkv hε

/-- Worst-case $\ell_2^2$ estimation loss of a resolution of a block design scheme equals
`blockDesignRisk n v k ε`. -/
theorem schemeLoss_blockResMech {n v k r m : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass (Fin v) C (αFn C)) {ε : ℝ} (hε : 0 < ε) :
    schemeLoss (blockResPrior R) (blockResMech (Fin v) L R αFn ε)
        (blockResEstimator n v k L R ε) =
      blockDesignRisk n v k ε := by
  have : Nonempty (Fin v) := ⟨⟨0, lt_trans hk hkv⟩⟩
  have hmech := isSharedMechanism_blockResMech hR hε.le
  have hmap := isDecompositionMap_blockResMech (P := Fin v) (L := L) (r := r) (k := k) hR hε.le
  rw [blockResEstimator_def, schemeLoss_decompEstimator
    (fun u x y ↦ (hmech.isProbDist_Q u x).nonneg y) hmap]
  exact noSharedSchemeLoss_blockDesign (m := m) hn hk hkv hε

/-- Sum formula `∑ C ∈ R.parts, (|C| / |L|) * log₂ |C|` for `commCost` of `blockResMech`. -/
lemma commCost_blockResMech_eq_sum [Fintype L] [DecidableEq L] [Membership P L] [Nonempty P]
    (R : Finpartition (Finset.univ : Finset L)) (αFn : Finset L → ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (blockResPrior R) (blockResMech P L R αFn ε) =
      ∑ C ∈ R.parts, (C.card : ℝ) / (Fintype.card L : ℝ) * Real.logb 2 C.card := by
  rw [commCost_def]
  simp_rw [activeOutputs_blockResMech R αFn hε, blockResPrior_apply]
  exact (Finset.sum_coe_sort R.parts
    (fun C ↦ (C.card : ℝ) / (Fintype.card L : ℝ) * Real.logb 2 C.card))

/-- Class-index weighted sum formula `∑ C ∈ R.parts, (α_C / r) * log₂ |C|` for `commCost` of
`blockResMech`. -/
lemma commCost_blockResMech_eq_sum_alpha [Finite P] [Fintype L] [DecidableEq L] [Membership P L]
    [Nonempty P] [Nonempty L] {r k : ℕ} [IsTactical P L r k]
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (blockResPrior R) (blockResMech P L R αFn ε) =
      ∑ C ∈ R.parts, (αFn C : ℝ) / (r : ℝ) * Real.logb 2 C.card := by
  rw [commCost_def]
  simp_rw [activeOutputs_blockResMech R αFn hε]
  have heq : ∀ u : R.parts,
      blockResPrior R u * Real.logb 2 u.1.card = (αFn u.1 : ℝ) / (r : ℝ) * Real.logb 2 u.1.card :=
    fun u ↦ by rw [blockResPrior_eq_alpha_div_r (P := P) (L := L) (r := r) (k := k) hR u]
  rw [Finset.sum_congr rfl fun u _ ↦ heq u]
  exact Finset.sum_coe_sort R.parts (fun C ↦ (αFn C : ℝ) / (r : ℝ) * Real.logb 2 C.card)

/-- Communication cost identity $C(P_U, Q) = \log_2 |L| - H_2(P_U) = C(\tilde{Q}) - H_2(P_U)$ for
any resolution of a point-regular block design mechanism. -/
theorem commCost_blockResMech_eq_sub_entropy [Fintype L] [DecidableEq L] [Membership P L]
    [Nonempty P] [Nonempty L] {r : ℕ} [IsPointRegular P L r]
    (R : Finpartition (Finset.univ : Finset L)) (αFn : Finset L → ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (blockResPrior R) (blockResMech P L R αFn ε) =
      commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ blockDesignMech P L r ε) -
        pmfEntropyBase 2 (isProbDist_blockResPrior R).toPMF := by
  have hPU := isProbDist_blockResPrior R
  have hL_pos : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  rw [commCost_blockDesignMech hε, pmfEntropyBase_two_eq hPU, sub_neg_eq_add, commCost_def]
  simp_rw [activeOutputs_blockResMech R αFn hε]
  have hterm : ∀ u : R.parts,
      blockResPrior R u * Real.logb 2 u.1.card =
        blockResPrior R u * Real.logb 2 (Fintype.card L) +
          blockResPrior R u * Real.logb 2 (blockResPrior R u) := fun u ↦ by
    have hpu_pos : 0 < blockResPrior R u := blockResPrior_pos R u
    have hcard_eq : (u.1.card : ℝ) = (Fintype.card L : ℝ) * blockResPrior R u := by
      rw [blockResPrior_apply, mul_div_cancel₀ _ hL_pos.ne']
    rw [hcard_eq, Real.logb_mul hL_pos.ne' hpu_pos.ne', mul_add]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hPU.sum_eq_one, one_mul]

/-- Every block design mechanism whose underlying design admits a resolution $\mathcal{R}$ has a
decomposition $(P_U, Q)$ satisfying $C(P_U, Q) = C(\tilde{Q}) - H_2(P_U)$ and preserving
unbiasedness and worst-case $\ell_2^2$ estimation loss. -/
theorem exists_decomp_of_isResolution {n v k r m : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {R : Finpartition (Finset.univ : Finset L)} (hR : IsResolution (Fin v) R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
      (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (hPU : IsProbDist P_U)
      (P_hat : (Fin n → U × Y) → Fin v → ℝ),
      IsMechanismDecomposition P_U Q (blockDesignMech (Fin v) L r ε) ε ∧
      IsUnbiasedShared P_U Q P_hat ∧
      schemeLoss P_U Q P_hat = blockDesignRisk n v k ε ∧
      commCost P_U Q =
        commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ blockDesignMech (Fin v) L r ε) -
          pmfEntropyBase 2 hPU.toPMF := by
  classical
  have : Nonempty (Fin v) := ⟨⟨0, lt_trans hk hkv⟩⟩
  let αFn : Finset L → ℕ := fun C ↦
    if h : C ∈ R.parts then (hR.exists_isResolutionClass h).choose else 0
  have hα : ∀ C ∈ R.parts, IsResolutionClass (Fin v) C (αFn C) := fun C hC ↦ by
    simpa [αFn, hC] using (hR.exists_isResolutionClass hC).choose_spec
  let U₀ := Fin (Fintype.card R.parts)
  let Y₀ := Fin (Fintype.card L)
  let eU : U₀ ≃ R.parts := (Fintype.equivFin R.parts).symm
  let eY : Y₀ ≃ L := (Fintype.equivFin L).symm
  let P_U₀ : U₀ → ℝ := blockResPrior R ∘ eU
  let Q₀ : U₀ → Fin v → Y₀ → ℝ := fun u x y ↦ blockResMech (Fin v) L R αFn ε (eU u) x (eY y)
  let P_hat₀ : (Fin n → U₀ × Y₀) → Fin v → ℝ :=
    fun w ↦ blockResEstimator n v k L R ε (fun i ↦ (eU (w i).1, eY (w i).2))
  have hPU_orig : IsProbDist (blockResPrior R) := isProbDist_blockResPrior R
  have hPU₀ : IsProbDist P_U₀ := hPU_orig.comp_equiv eU
  have hdec_orig := isMechanismDecomposition_blockResMech (r := r) (k := k) hα hε
  obtain ⟨f_orig, hf_orig⟩ := hdec_orig.exists_map
  let f₀ : U₀ → Y₀ → L := fun u y ↦ f_orig (eU u) (eY y)
  have hf₀ : IsDecompositionMap P_U₀ Q₀ (blockDesignMech (Fin v) L r ε) f₀ := by
    rw [isDecompositionMap_iff]
    refine ⟨fun u ↦ ?_, fun x z ↦ ?_⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have hy₁' : eY y₁ ∈ activeOutputs (blockResMech (Fin v) L R αFn ε) (eU u) := by
        simpa [Q₀] using hy₁
      have hy₂' : eY y₂ ∈ activeOutputs (blockResMech (Fin v) L R αFn ε) (eU u) := by
        simpa [Q₀] using hy₂
      exact eY.injective (hf_orig.injOn (eU u) hy₁' hy₂' heq)
    · rw [hf_orig.eq_sum x z, ← eU.sum_comp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hact :
          ((activeOutputs Q₀ u).filter (fun y ↦ f₀ u y = z)).map eY.toEmbedding =
            (activeOutputs (blockResMech (Fin v) L R αFn ε) (eU u)).filter
              (fun y ↦ f_orig (eU u) y = z) := by
        ext y
        simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
          mem_activeOutputs_iff]
        constructor
        · rintro ⟨y₀, ⟨⟨x', hx'⟩, hy₀⟩, rfl⟩
          exact ⟨⟨x', hx'⟩, hy₀⟩
        · rintro ⟨⟨x', hx'⟩, hy⟩
          exact ⟨eY.symm y, ⟨⟨x', by simpa [Q₀] using hx'⟩, by simpa [f₀] using hy⟩, by simp⟩
      rw [← hact, Finset.sum_map]
      rfl
  have hdec₀ : IsMechanismDecomposition P_U₀ Q₀ (blockDesignMech (Fin v) L r ε) ε :=
    ⟨hdec_orig.isSharedLDP.comp_equiv eU eY, hdec_orig.isNoSharedLDP, f₀, hf₀⟩
  have hunb₀ : IsUnbiasedShared P_U₀ Q₀ P_hat₀ :=
    (isUnbiasedShared_comp_equiv eU eY).mpr
      (isUnbiasedShared_blockResMech (r := r) (k := k) (m := m) hn hk hkv hα hε)
  have hloss₀ : schemeLoss P_U₀ Q₀ P_hat₀ = blockDesignRisk n v k ε :=
    (schemeLoss_comp_equiv eU eY _ _ _).trans
      (schemeLoss_blockResMech (r := r) (k := k) (m := m) hn hk hkv hα hε)
  have hcomm₀ : commCost P_U₀ Q₀ =
      commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ blockDesignMech (Fin v) L r ε) -
        pmfEntropyBase 2 hPU₀.toPMF := by
    rw [commCost_comp_equiv eU eY (blockResPrior R) (blockResMech (Fin v) L R αFn ε),
      commCost_blockResMech_eq_sub_entropy (r := r) R αFn hε.le]
    congr 1
    simp_rw [pmfEntropyBase_two_eq hPU₀, pmfEntropyBase_two_eq hPU_orig]
    congr 1
    exact (eU.sum_comp fun u ↦ blockResPrior R u * Real.logb 2 (blockResPrior R u)).symm
  exact ⟨U₀, Y₀, inferInstance, inferInstance, P_U₀, Q₀, hPU₀, P_hat₀, hdec₀, hunb₀, hloss₀,
    hcomm₀⟩

/-- When $\mathcal{R}$ is an $\alpha$-resolution of a $k$-line-regular configuration `(P, L)`, the
communication cost of `blockResMech` equals $\log_2(|P|\alpha / k)$ bits. -/
theorem commCost_blockResMech_of_isAlphaResolution [Fintype P] [Fintype L] [DecidableEq L]
    [Membership P L] [Nonempty P] [Nonempty L] {k α : ℕ} [IsLineRegular P L k]
    {R : Finpartition (Finset.univ : Finset L)} (hR : IsAlphaResolution P R α) {ε : ℝ}
    (hε : 0 ≤ ε) :
    commCost (blockResPrior R) (blockResMech P L R (fun _ ↦ α) ε) =
      Real.logb 2 ((Fintype.card P : ℝ) * (α : ℝ) / (k : ℝ)) := by
  have hPU := isProbDist_blockResPrior R
  have hk_pos : 0 < k := by
    obtain ⟨C, hC⟩ := R.parts_nonempty Finset.univ_nonempty.ne_empty
    have hmul := (hR.isResolutionClass hC).card_mul_eq_card_mul_alpha (k := k)
    have hpos : 0 < Fintype.card P * α :=
      Nat.mul_pos Fintype.card_pos (hR.isResolutionClass hC).alpha_pos
    rw [← hmul] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  rw [commCost_def]
  simp_rw [activeOutputs_blockResMech R (fun _ ↦ α) hε]
  have hcard : ∀ u : R.parts,
      (u.1.card : ℝ) = (Fintype.card P : ℝ) * (α : ℝ) / (k : ℝ) := fun u ↦ by
    have hmul : (k : ℝ) * (u.1.card : ℝ) = (Fintype.card P : ℝ) * (α : ℝ) := by
      exact_mod_cast (hR.isResolutionClass u.2).card_mul_eq_card_mul_alpha (k := k)
    exact eq_div_of_mul_eq hk_ne (by linarith)
  simp_rw [hcard, ← Finset.sum_mul, hPU.sum_eq_one, one_mul]

/-- Specialization of the $\alpha$-resolution communication cost formula to `P = Fin v`:
$C(P_U, Q) = \log_2(v \alpha / k)$ bits. -/
theorem commCost_blockResMech_fin_of_isAlphaResolution {v k α : ℕ} {L : Type*} [Fintype L]
    [DecidableEq L] [Membership (Fin v) L] [Nonempty (Fin v)] [Nonempty L]
    [IsLineRegular (Fin v) L k] {R : Finpartition (Finset.univ : Finset L)}
    (hR : IsAlphaResolution (Fin v) R α) {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ α) ε) =
      Real.logb 2 ((v : ℝ) * (α : ℝ) / (k : ℝ)) := by
  simpa only [Fintype.card_fin] using
    commCost_blockResMech_of_isAlphaResolution (P := Fin v) hR hε

end BlockDesignResolution

/-! ### Repaired Example 2: `(4, 2)` block design resolution -/

section ExampleFourTwoResolution

/-- Repaired resolution class of `(Fin 4, Ex42Block)` corresponding to 1-based column pairs
`{u, 7 - u}` (`{1, 6}`, `{2, 5}`, `{3, 4}`). -/
@[expose] def ex42ResPart : Fin 3 → Finset Ex42Block
  | 0 => {⟨0⟩, ⟨5⟩}
  | 1 => {⟨1⟩, ⟨4⟩}
  | 2 => {⟨2⟩, ⟨3⟩}

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42ResPart`. -/
lemma ex42ResPart_def (u : Fin 3) :
    ex42ResPart u = {⟨⟨u.1, by omega⟩⟩, ⟨⟨5 - u.1, by omega⟩⟩} := by
  fin_cases u <;> rfl

/-- Each `ex42ResPart u` has cardinality `2`. -/
@[simp]
lemma card_ex42ResPart (u : Fin 3) : (ex42ResPart u).card = 2 := by
  have hne : (⟨⟨u.1, by omega⟩⟩ : Ex42Block) ≠ ⟨⟨5 - u.1, by omega⟩⟩ := by
    intro h
    have hc := congrArg (fun b : Ex42Block ↦ b.col.1) h
    dsimp at hc
    omega
  rw [ex42ResPart_def]
  exact Finset.card_pair hne

private lemma ex42ResPart_inj : Function.Injective ex42ResPart := by
  intro u₁ u₂ h
  have hm : (⟨⟨u₁.1, by omega⟩⟩ : Ex42Block) ∈ ex42ResPart u₂ := by
    rw [← h, ex42ResPart_def]
    exact Finset.mem_insert_self _ _
  rw [ex42ResPart_def, Finset.mem_insert, Finset.mem_singleton,
    Ex42Block.ext_iff, Ex42Block.ext_iff, Fin.ext_iff, Fin.ext_iff] at hm
  dsimp at hm
  have h1 := u₁.2; have h2 := u₂.2
  exact Fin.ext (by omega)

/-- Explicit `1`-resolution of `(Fin 4, Ex42Block)` into pairs `{1, 6}`, `{2, 5}`, `{3, 4}`. -/
@[expose] def ex42Resolution : Finpartition (Finset.univ : Finset Ex42Block) where
  parts := Finset.univ.image ex42ResPart
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨u₂, _, rfl⟩
    have hu : u₁ ≠ u₂ := fun heq ↦ hne (congrArg ex42ResPart heq)
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rw [ex42ResPart_def, Finset.mem_insert, Finset.mem_singleton,
      Ex42Block.ext_iff, Ex42Block.ext_iff, Fin.ext_iff, Fin.ext_iff] at hb₁ hb₂
    dsimp at hb₁ hb₂
    have h1 := u₁.2; have h2 := u₂.2
    exact hu (Fin.ext (by omega))
  sup_parts := by
    ext ⟨j⟩
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, id_eq, iff_true]
    have hj6 := j.2
    by_cases hj : j.1 < 3
    · refine ⟨_, ⟨⟨j.1, hj⟩, rfl⟩, ?_⟩
      rw [ex42ResPart_def]
      exact Finset.mem_insert_self _ _
    · refine ⟨_, ⟨⟨5 - j.1, by omega⟩, rfl⟩, ?_⟩
      simp only [ex42ResPart_def, Finset.mem_insert, Finset.mem_singleton,
        Ex42Block.ext_iff, Fin.ext_iff]
      right; omega
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u heq
    have hm : (⟨⟨u.1, by omega⟩⟩ : Ex42Block) ∈ ex42ResPart u := by
      rw [ex42ResPart_def]; exact Finset.mem_insert_self _ _
    rw [heq] at hm
    exact Finset.notMem_empty _ hm

/-- `ex42Resolution` has `3` parts. -/
@[simp]
lemma card_ex42Resolution_parts : ex42Resolution.parts.card = 3 := by
  change (Finset.univ.image ex42ResPart).card = 3
  rw [Finset.card_image_of_injective _ ex42ResPart_inj, Finset.card_fin]

/-- Equivalence between `Fin 3` and `ex42Resolution.parts`. -/
@[expose] def ex42ResolutionEquiv : Fin 3 ≃ ex42Resolution.parts where
  toFun u := ⟨ex42ResPart u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
  invFun C :=
    if C.1 = ex42ResPart 0 then 0
    else if C.1 = ex42ResPart 1 then 1
    else 2
  left_inv u := by fin_cases u <;> simp [ex42ResPart_inj.eq_iff]
  right_inv C := by
    obtain ⟨C, hC⟩ := C
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    fin_cases u <;> simp [ex42ResPart_inj.eq_iff]

/-- `ex42Resolution` is a `1`-resolution of `(Fin 4, Ex42Block)`. -/
theorem isAlphaResolution_ex42Resolution :
    IsAlphaResolution (Fin 4) ex42Resolution 1 := by
  classical
  rw [isAlphaResolution_iff]
  intro C hC
  rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
  rw [isResolutionClass_iff_filter]
  refine ⟨⟨_, by rw [ex42ResPart_def]; exact Finset.mem_insert_self _ _⟩, Nat.zero_lt_one,
    fun x ↦ ?_⟩
  have hsum_filter :
      ((ex42ResPart u).filter (fun b : Ex42Block ↦ x ∈ b)).card =
        (if ex42Matrix x ⟨u.1, by omega⟩ = 1 then 1 else 0) +
          (if ex42Matrix x ⟨5 - u.1, by omega⟩ = 1 then 1 else 0) := by
    have hnot : (⟨⟨u.1, by omega⟩⟩ : Ex42Block) ∉
        ({⟨⟨5 - u.1, by omega⟩⟩} : Finset Ex42Block) := by
      simp only [Finset.mem_singleton, Ex42Block.ext_iff, Fin.ext_iff]
      have := u.2; omega
    rw [Finset.card_filter, ex42ResPart_def, Finset.sum_insert hnot, Finset.sum_singleton,
      mem_ex42Block_iff, mem_ex42Block_iff]
  rw [hsum_filter]
  fin_cases u <;> fin_cases x <;> simp [ex42Matrix_def]

/-- Explicit `4 × 2` row-stochastic matrices $Q_1, Q_2, Q_3$ from Example 2 (`\label{ex:res_block}`,
`resolution.tex:60-80`). -/
@[expose] noncomputable def ex42ResSubMechMat (ε : ℝ) : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ
  | 0 => (1 / (Real.exp ε + 1)) •
      ![![Real.exp ε, 1],
        ![Real.exp ε, 1],
        ![1, Real.exp ε],
        ![1, Real.exp ε]]
  | 1 => (1 / (Real.exp ε + 1)) •
      ![![Real.exp ε, 1],
        ![1, Real.exp ε],
        ![Real.exp ε, 1],
        ![1, Real.exp ε]]
  | 2 => (1 / (Real.exp ε + 1)) •
      ![![Real.exp ε, 1],
        ![1, Real.exp ε],
        ![1, Real.exp ε],
        ![Real.exp ε, 1]]

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42ResSubMechMat`. -/
lemma ex42ResSubMechMat_def (ε : ℝ) (u : Fin 3) :
    ex42ResSubMechMat ε u =
      match u with
      | 0 => (1 / (Real.exp ε + 1)) •
          ![![Real.exp ε, 1], ![Real.exp ε, 1], ![1, Real.exp ε], ![1, Real.exp ε]]
      | 1 => (1 / (Real.exp ε + 1)) •
          ![![Real.exp ε, 1], ![1, Real.exp ε], ![Real.exp ε, 1], ![1, Real.exp ε]]
      | 2 => (1 / (Real.exp ε + 1)) •
          ![![Real.exp ε, 1], ![1, Real.exp ε], ![1, Real.exp ε], ![Real.exp ε, 1]] := by
  fin_cases u <;> rfl

/-- Uniform shared-randomness prior $P_U \equiv 1/3$ on `Fin 3`. -/
@[expose] noncomputable def ex42ResPrior : Fin 3 → ℝ := fun _ ↦ 1 / 3

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42ResPrior`. -/
lemma ex42ResPrior_def : ex42ResPrior = fun _ : Fin 3 ↦ (1 : ℝ) / 3 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.ex42ResPrior`. -/
@[simp, grind =]
lemma ex42ResPrior_apply (u : Fin 3) : ex42ResPrior u = 1 / 3 := by rfl

/-- Shared-randomness conditional mechanism $Q(y \mid u, x)$ on `Fin 3 → Fin 4 → Fin 6 → ℝ`
supported on repaired active pairs `{u, 5 - u}` (1-based `{u, 7 - u}`). -/
@[expose] noncomputable def ex42ResMech (ε : ℝ) (u : Fin 3) (x : Fin 4) (y : Fin 6) : ℝ :=
  if y.1 = u.1 then ex42ResSubMechMat ε u x 0
  else if y.1 = 5 - u.1 then ex42ResSubMechMat ε u x 1
  else 0

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42ResMech`. -/
lemma ex42ResMech_def (ε : ℝ) :
    ex42ResMech ε = fun u x y ↦
      if y.1 = u.1 then ex42ResSubMechMat ε u x 0
      else if y.1 = 5 - u.1 then ex42ResSubMechMat ε u x 1
      else 0 := by rfl

private lemma ex42ResPrior_eq_blockResPrior (u : Fin 3) :
    ex42ResPrior u = blockResPrior ex42Resolution (ex42ResolutionEquiv u) := by
  rw [blockResPrior_apply, Fintype.card_congr ex42BlockEquiv, Fintype.card_fin]
  change (1 : ℝ) / 3 = ((ex42ResPart u).card : ℝ) / (6 : ℝ)
  rw [card_ex42ResPart]
  norm_num

private def ex42ColIdx (u : Fin 3) : Fin 2 → Fin 6
  | 0 => ⟨u.1, by omega⟩
  | 1 => ⟨5 - u.1, by omega⟩

private lemma ex42ResSubMechMat_apply_eq (ε : ℝ) (u : Fin 3) (x : Fin 4) (b : Fin 2) :
    ex42ResSubMechMat ε u x b =
      (if ex42Matrix x (ex42ColIdx u b) = 1 then Real.exp ε else 1) / (Real.exp ε + 1) := by
  have hD : (0 : ℝ) < Real.exp ε + 1 := by positivity
  fin_cases u <;> fin_cases x <;> fin_cases b <;>
    simp [ex42ResSubMechMat_def, ex42Matrix_def, ex42ColIdx, div_eq_mul_inv, mul_comm]

lemma ex42ResMech_eq_blockResMech (ε : ℝ) (u : Fin 3) (x : Fin 4) (y : Fin 6) :
    ex42ResMech ε u x y =
      blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε
        (ex42ResolutionEquiv u) x (ex42BlockEquiv.symm y) := by
  classical
  have hD1 : ((1 : ℕ) : ℝ) * (Real.exp ε - 1) + ((ex42ResPart u).card : ℝ) = Real.exp ε + 1 := by
    rw [card_ex42ResPart]; norm_num; ring
  have hy_mem : ex42BlockEquiv.symm y ∈ (ex42ResolutionEquiv u).1 ↔
      y.1 = u.1 ∨ y.1 = 5 - u.1 := by
    change (⟨y⟩ : Ex42Block) ∈ ex42ResPart u ↔ y.1 = u.1 ∨ y.1 = 5 - u.1
    rw [ex42ResPart_def, Finset.mem_insert, Finset.mem_singleton,
      Ex42Block.ext_iff, Ex42Block.ext_iff, Fin.ext_iff, Fin.ext_iff]
  rw [ex42ResMech_def]
  dsimp only
  by_cases h0 : y.1 = u.1
  · have hy : ex42BlockEquiv.symm y ∈ (ex42ResolutionEquiv u).1 := hy_mem.mpr (Or.inl h0)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), blockResMech_apply_of_mem _ _ _ x hy]
    change ex42ResSubMechMat ε u x 0 = _
    rw [ex42ResSubMechMat_apply_eq]
    have hidx : ex42ColIdx u 0 = y := by ext; simp [ex42ColIdx, h0]
    rw [hidx]
    change _ = (if x ∈ (⟨y⟩ : Ex42Block) then Real.exp ε else 1) / _
    simp only [mem_ex42Block_iff]
    change (if ex42Matrix x y = 1 then Real.exp ε else 1) / (Real.exp ε + 1) =
      (if ex42Matrix x y = 1 then Real.exp ε else 1) /
        (((1 : ℕ) : ℝ) * (Real.exp ε - 1) + ((ex42ResPart u).card : ℝ))
    rw [hD1]
  · by_cases h1 : y.1 = 5 - u.1
    · have hy : ex42BlockEquiv.symm y ∈ (ex42ResolutionEquiv u).1 := hy_mem.mpr (Or.inr h1)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), blockResMech_apply_of_mem _ _ _ x hy]
      change ex42ResSubMechMat ε u x 1 = _
      rw [ex42ResSubMechMat_apply_eq]
      have hidx : ex42ColIdx u 1 = y := by ext; simp [ex42ColIdx, h1]
      rw [hidx]
      change _ = (if x ∈ (⟨y⟩ : Ex42Block) then Real.exp ε else 1) / _
      simp only [mem_ex42Block_iff]
      change (if ex42Matrix x y = 1 then Real.exp ε else 1) / (Real.exp ε + 1) =
        (if ex42Matrix x y = 1 then Real.exp ε else 1) /
          (((1 : ℕ) : ℝ) * (Real.exp ε - 1) + ((ex42ResPart u).card : ℝ))
      rw [hD1]
    · have hnot : ex42BlockEquiv.symm y ∉ (ex42ResolutionEquiv u).1 := fun hm ↦ by
        rcases hy_mem.mp hm with h | h <;> contradiction
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), blockResMech_apply_of_notMem _ _ _ x hnot]

/-- Active output set of `ex42ResMech ε` at `u : Fin 3` is `{u, 5 - u}` (1-based `{u, 7 - u}`). -/
@[simp]
lemma activeOutputs_ex42ResMech {ε : ℝ} (hε : 0 ≤ ε) (u : Fin 3) :
    activeOutputs (ex42ResMech ε) u = {⟨u.1, by omega⟩, ⟨5 - u.1, by omega⟩} := by
  ext y
  rw [mem_activeOutputs_iff]
  have heq : ∀ x : Fin 4, ex42ResMech ε u x y =
      blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε
        (ex42ResolutionEquiv u) x (ex42BlockEquiv.symm y) :=
    fun x ↦ ex42ResMech_eq_blockResMech ε u x y
  simp_rw [heq]
  rw [← mem_activeOutputs_iff, activeOutputs_blockResMech ex42Resolution (fun _ ↦ 1) hε]
  change (⟨y⟩ : Ex42Block) ∈ ex42ResPart u ↔ _
  rw [ex42ResPart_def, Finset.mem_insert, Finset.mem_singleton,
    Ex42Block.ext_iff, Ex42Block.ext_iff, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff, Fin.ext_iff]

/-- Each active output set of `ex42ResMech ε` has cardinality `2`. -/
lemma card_activeOutputs_ex42ResMech {ε : ℝ} (hε : 0 ≤ ε) (u : Fin 3) :
    (activeOutputs (ex42ResMech ε) u).card = 2 := by
  rw [activeOutputs_ex42ResMech hε u]
  exact Finset.card_pair fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega

/-- `(ex42ResPrior, ex42ResMech ε)` satisfies `IsSharedLDP` for `ε > 0`. -/
theorem isSharedLDP_ex42ResMech {ε : ℝ} (hε : 0 < ε) :
    IsSharedLDP ex42ResPrior (ex42ResMech ε) ε := by
  have heqP : ex42ResPrior = blockResPrior ex42Resolution ∘ ex42ResolutionEquiv :=
    funext ex42ResPrior_eq_blockResPrior
  have heqQ : ex42ResMech ε = fun u x y ↦
      blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε
        (ex42ResolutionEquiv u) x (ex42BlockEquiv.symm y) := by
    ext u x y; exact ex42ResMech_eq_blockResMech ε u x y
  rw [heqP, heqQ]
  exact (isSharedLDP_blockResMech
    (fun _ hC ↦ isAlphaResolution_ex42Resolution.isResolutionClass hC) hε).comp_equiv
    ex42ResolutionEquiv ex42BlockEquiv.symm

private lemma isDecompositionMap_ex42ResMech {ε : ℝ} (hε : 0 ≤ ε) :
    IsDecompositionMap ex42ResPrior (ex42ResMech ε) (fun x j ↦ ex42StochasticMatrix ε x j)
      (fun (_ : Fin 3) (y : Fin 6) ↦ y) := by
  classical
  rw [isDecompositionMap_iff]
  refine ⟨fun _ y₁ _ y₂ _ h ↦ h, fun x j ↦ ?_⟩
  rw [ex42StochasticMatrix_apply_eq_blockDesignMech, ← ex42BlockEquiv_symm_apply j]
  have hmap := isDecompositionMap_blockResMech (P := Fin 4) (L := Ex42Block) (r := 3) (k := 2)
    (fun _ hC ↦ isAlphaResolution_ex42Resolution.isResolutionClass hC) hε
  rw [hmap.eq_sum x (ex42BlockEquiv.symm j), ← ex42ResolutionEquiv.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hact :
      ((activeOutputs (ex42ResMech ε) u).filter (fun y ↦ y = j)).map
          ex42BlockEquiv.symm.toEmbedding =
        (activeOutputs (blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε)
            (ex42ResolutionEquiv u)).filter (fun y ↦ y = ex42BlockEquiv.symm j) := by
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
      activeOutputs_ex42ResMech hε u,
      activeOutputs_blockResMech ex42Resolution (fun _ ↦ 1) hε,
      ex42BlockEquiv_symm_apply]
    change (∃ y : Fin 6, (y ∈ ({⟨u.1, by omega⟩, ⟨5 - u.1, by omega⟩} : Finset (Fin 6)) ∧
        y = j) ∧ (⟨y⟩ : Ex42Block) = b) ↔ b ∈ ex42ResPart u ∧ b = ⟨j⟩
    rw [ex42ResPart_def]
    constructor
    · rintro ⟨y, ⟨hy, rfl⟩, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Ex42Block.ext_iff, Fin.ext_iff] at hy ⊢
      exact ⟨hy, trivial⟩
    · rintro ⟨hb, rfl⟩
      refine ⟨j, ⟨?_, rfl⟩, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Ex42Block.ext_iff, Fin.ext_iff] at hb ⊢
      exact hb
  rw [← hact, Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ex42ResMech_eq_blockResMech, ex42ResPrior_eq_blockResPrior]
  rfl

/-- `(ex42ResPrior, ex42ResMech ε)` is a decomposition of `ex42StochasticMatrix ε`. -/
theorem isMechanismDecomposition_ex42ResMech {ε : ℝ} (hε : 0 < ε) :
    IsMechanismDecomposition ex42ResPrior (ex42ResMech ε)
      (fun x j ↦ ex42StochasticMatrix ε x j) ε :=
  ⟨isSharedLDP_ex42ResMech hε, isNoSharedLDP_ex42StochasticMatrix hε,
    _, isDecompositionMap_ex42ResMech hε.le⟩

/-- Induced estimator for the `(4, 2)` resolution scheme. -/
noncomputable def ex42ResEstimator (n : ℕ) (ε : ℝ) : (Fin n → Fin 3 × Fin 6) → Fin 4 → ℝ :=
  decompEstimator (fun (_ : Fin 3) (y : Fin 6) ↦ y)
    (fun z x ↦ blockDesignEstimator n 4 2 Ex42Block ε (fun i ↦ ex42BlockEquiv.symm (z i)) x)

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42ResEstimator`. -/
lemma ex42ResEstimator_def (n : ℕ) (ε : ℝ) :
    ex42ResEstimator n ε =
      decompEstimator (fun (_ : Fin 3) (y : Fin 6) ↦ y)
        (fun z x ↦ blockDesignEstimator n 4 2 Ex42Block ε (fun i ↦ ex42BlockEquiv.symm (z i)) x) :=
  by rfl

/-- The `(4, 2)` resolution estimator is unbiased and preserves the exact worst-case loss
`blockDesignRisk n 4 2 ε`. -/
theorem ex42Res_unbiased_and_loss {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedShared ex42ResPrior (ex42ResMech ε) (ex42ResEstimator n ε) ∧
      schemeLoss ex42ResPrior (ex42ResMech ε) (ex42ResEstimator n ε) =
        blockDesignRisk n 4 2 ε := by
  have hdec := isMechanismDecomposition_ex42ResMech hε
  have hmap := isDecompositionMap_ex42ResMech hε.le
  have hQnn : ∀ u x y, 0 ≤ ex42ResMech ε u x y :=
    fun u x y ↦ (hdec.isSharedLDP.isProbDist_Q u x).nonneg y
  rw [ex42ResEstimator_def, isUnbiasedShared_decompEstimator_iff hQnn hmap,
    schemeLoss_decompEstimator hQnn hmap]
  exact ⟨isUnbiasedNoShared_ex42StochasticMatrix hn hε,
    noSharedSchemeLoss_ex42StochasticMatrix hn hε⟩

/-- Communication cost of the `(4, 2)` resolution scheme equals `1` bit, strictly improving on
`Real.logb 2 6`. -/
theorem commCost_ex42ResMech {ε : ℝ} (hε : 0 ≤ ε) :
    commCost ex42ResPrior (ex42ResMech ε) = 1 ∧
      commCost ex42ResPrior (ex42ResMech ε) < Real.logb 2 6 := by
  have heq : commCost ex42ResPrior (ex42ResMech ε) = 1 := by
    rw [commCost_def]
    simp_rw [card_activeOutputs_ex42ResMech hε, ex42ResPrior_apply]
    norm_num [Real.logb_self_eq_one]
  refine ⟨heq, heq ▸ ?_⟩
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end ExampleFourTwoResolution

end Papers.arxiv_2307_03962
