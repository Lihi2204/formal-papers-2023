module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: YR. Bai, S. Migorski, VT. Nguyen, JW. Peng,
   "Existence of solution to a new class of coupled variational-hemivariational inequalities",
   arXiv:2309.04597 (v1), https://arxiv.org/abs/2309.04597. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04597.Background
public import Papers.arxiv_2309_04597.ProblemHypotheses

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Main Existence and Weak Compactness Results for Coupled VHI Systems

This module formalizes, under standard Lean axioms, the Section 3 operator regularity hypotheses,
the five-step fixed-point and Minty existence/compactness proof, the main existence and weak
compactness theorem, and the three specialization corollaries of Y. R. Bai, S. Migórski,
V. T. Nguyen, and J. W. Peng, *Existence of solution to a new class of coupled
variational-hemivariational inequalities* (`arXiv:2309.04597v1`).

## Main declarations

* **Product reflexivity, product weak topology, and compact-operator sequential bridge**:
  `surjective_inclusionInDoubleDual_prod`, `weakSpaceProdEquiv`, `weakSpaceProdEquiv_apply`,
  `weakSpaceProdEquiv_symm_apply`, `tendsto_toWeakSpace_prod_iff`,
  `isCompact_toWeakSpace_prod_iff`, `tendsto_norm_of_tendsto_toWeakSpace_of_isCompactOperator`.
* **Coupled operator regularity hypotheses and specialization bridges**:
  `IsCoupledOperatorRegular` (`isCoupledOperatorRegular_of_nhdsNE`),
  `IsUnparamCoupledOperatorRegular` (`isCoupledOperatorRegular_const_first_iff`),
  `IsVariationalCoupledOperatorRegular` (`isCoupledOperatorRegular_zero_nonsmooth_of_variational`,
  `isCoupledOperatorRegular_zero_nonsmooth_iff`).
* **A priori growth-coercivity bounds and five-step coupled fixed-point analysis**:
  `exists_coupled_test_point_estimate`,
  `not_tendsto_norm_atTop_of_mem_firstSolMap_of_le_mul`, `isBounded_coupledVHISolSet`,
  `firstSolMap_nonempty_bounded_closed_convex`, `secondSolMap_nonempty_bounded_closed_convex`,
  `coupledFixedPointMap_nonempty_bounded_closed_convex`, `coupledBallBox`,
  `exists_invariant_coupledBallBox`, `isSeqWeaklyWeaklyClosed_firstSolMap`,
  `isSeqWeaklyWeaklyClosed_secondSolMap`, `isSeqWeaklyWeaklyClosed_coupledFixedPointMap`,
  `upperHemicontinuousOn_weakSpace_coupledFixedPointMap`.
* **Main existence and weak compactness theorem and corollaries**:
  `coupledVHISolSet_nonempty_and_weaklyCompact`,
  `unparamCoupledVHISolSet_nonempty_and_weaklyCompact`,
  `coupledHemivariationalSolSet_nonempty_and_weaklyCompact`,
  `coupledVariationalSolSet_nonempty_and_weaklyCompact`,
  and the genuinely coupled nonsmooth benchmark witness
  `coupledVHISolSet_main_theorem_nonsmooth_benchmark`.

## Source correspondence

* `main.tex`, Section 3 (`\label{Section3}`, lines 349–1006):
  hypotheses `H(A)` and `H(B)` (lines 426–506), Theorem 2 (`\label{theorems1}`, lines 508–848,
  Steps 1–5), primed hypotheses and Corollary 3.1 (`\label{corollarys1}`, lines 886–935),
  Corollary 3.2 (`\label{corollarys2}`, lines 938–941), and double-primed hypotheses and
  Corollary 3.3 (`\label{corollarys3}`, lines 945–995).

## Formalization Notes

* In `main.tex` (`arXiv:2309.04597v1`), Corollary 3.1
  (`\label{corollarys1}`, lines 932–935) lists `H(A)(i), (ii)', (iii), (iv)'` and
  `H(B)(i), (ii)', (iii), (iv)'`, and Corollary 3.3 (`\label{corollarys3}`, lines 992–995) lists
  `H(A)(i), (ii)'', (iii), (iv)''` and `H(B)(i), (ii)'', (iii), (iv)''`, writing a single undefined
  fourth label where the preceding text defines coercivity as `(v)'` (lines 890–930) and `(v)''`
  (lines 949–990) alongside the unprimed affine-linear growth condition `(iv)` (lines 441–445 and
  484–488). Both `(iv)` and `(v)'` (resp. `(v)''`) are included in `IsUnparamCoupledOperatorRegular`
  and `IsVariationalCoupledOperatorRegular`; infinite-dimensional counterexamples on
  $\ell^2(\mathbb{N}, \mathbb{R})$ omitting either condition alone are formalized in
  `Papers/arxiv_2309_04597/Witnesses.lean` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set Topology

namespace Papers.arxiv_2309_04597

/-! ### 1. Product reflexivity, product weak topology, and compact-operator norm convergence -/

section ProductWeakAndCompact

/-- Reflexivity of the product of two reflexive real normed spaces: if the canonical inclusions of
`V` and `E` into their continuous biduals are surjective, then so is the canonical inclusion of
`V × E` into its continuous bidual. -/
theorem surjective_inclusionInDoubleDual_prod {V E : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (V × E)) := by
  intro Φ
  let π₁ : StrongDual ℝ V →L[ℝ] StrongDual ℝ (V × E) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.comp (ContinuousLinearMap.fst ℝ V E)
        map_add' := fun f g ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        map_smul' := fun c f ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
      1 fun f ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun p ↦
          (f.le_opNorm p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg f))
  let π₂ : StrongDual ℝ E →L[ℝ] StrongDual ℝ (V × E) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g.comp (ContinuousLinearMap.snd ℝ V E)
        map_add' := fun f g ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        map_smul' := fun c g ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
      1 fun g ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun p ↦
          (g.le_opNorm p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg g))
  obtain ⟨v, hv⟩ := hV (Φ.comp π₁)
  obtain ⟨w, hw⟩ := hE (Φ.comp π₂)
  refine ⟨(v, w), ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hdecomp : φ = π₁ (φ.comp (ContinuousLinearMap.inl ℝ V E)) +
      π₂ (φ.comp (ContinuousLinearMap.inr ℝ V E)) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have hxy : (x, y) = (x, (0 : E)) + ((0 : V), y) := Prod.ext (add_zero x).symm (zero_add y).symm
    conv_lhs => rw [hxy, map_add]
    rfl
  have hv_apply : φ (v, 0) = Φ (π₁ (φ.comp (ContinuousLinearMap.inl ℝ V E))) :=
    ContinuousLinearMap.ext_iff.mp hv (φ.comp (ContinuousLinearMap.inl ℝ V E))
  have hw_apply : φ (0, w) = Φ (π₂ (φ.comp (ContinuousLinearMap.inr ℝ V E))) :=
    ContinuousLinearMap.ext_iff.mp hw (φ.comp (ContinuousLinearMap.inr ℝ V E))
  have hvw : (v, w) = (v, (0 : E)) + ((0 : V), w) := Prod.ext (add_zero v).symm (zero_add w).symm
  calc NormedSpace.inclusionInDoubleDual ℝ (V × E) (v, w) φ
      = φ (v, w) := rfl
    _ = φ (v, 0) + φ (0, w) := by conv_lhs => rw [hvw, map_add]
    _ = Φ (π₁ (φ.comp (ContinuousLinearMap.inl ℝ V E))) +
          Φ (π₂ (φ.comp (ContinuousLinearMap.inr ℝ V E))) := by rw [hv_apply, hw_apply]
    _ = Φ φ := by rw [← map_add, ← hdecomp]

/-- Canonical continuous linear equivalence identifying the weak topology on a product space
`WeakSpace ℝ (V × E)` with the product of the component weak spaces
`WeakSpace ℝ V × WeakSpace ℝ E`. -/
def weakSpaceProdEquiv (V E : Type*)
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    WeakSpace ℝ (V × E) ≃L[ℝ] WeakSpace ℝ V × WeakSpace ℝ E :=
  ContinuousLinearEquiv.equivOfInverse
    ((WeakSpace.map (ContinuousLinearMap.fst ℝ V E)).prod
      (WeakSpace.map (ContinuousLinearMap.snd ℝ V E)))
    ((WeakSpace.map (ContinuousLinearMap.inl ℝ V E)).coprod
      (WeakSpace.map (ContinuousLinearMap.inr ℝ V E)))
    (fun p ↦ by
      change (toWeakSpace ℝ (V × E))
          (((toWeakSpace ℝ (V × E)).symm p).1, (0 : E)) +
        (toWeakSpace ℝ (V × E))
          ((0 : V), ((toWeakSpace ℝ (V × E)).symm p).2) = p
      rw [← map_add]
      have hp : (((toWeakSpace ℝ (V × E)).symm p).1, (0 : E)) +
          ((0 : V), ((toWeakSpace ℝ (V × E)).symm p).2) = (toWeakSpace ℝ (V × E)).symm p :=
        Prod.ext (add_zero _) (zero_add _)
      rw [hp, LinearEquiv.apply_symm_apply])
    (fun q ↦ Prod.ext
      (by
        change toWeakSpace ℝ V (((toWeakSpace ℝ V).symm q.1, (0 : E)).1 +
          ((0 : V), (toWeakSpace ℝ E).symm q.2).1) = q.1
        simp)
      (by
        change toWeakSpace ℝ E (((toWeakSpace ℝ V).symm q.1, (0 : E)).2 +
          ((0 : V), (toWeakSpace ℝ E).symm q.2).2) = q.2
        simp))

/-- Action of `weakSpaceProdEquiv` on `toWeakSpace ℝ (V × E) p`. -/
@[simp, grind =]
theorem weakSpaceProdEquiv_apply {V E : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : V × E) :
    weakSpaceProdEquiv V E (toWeakSpace ℝ (V × E) p) =
      (toWeakSpace ℝ V p.1, toWeakSpace ℝ E p.2) := rfl

/-- Action of `(weakSpaceProdEquiv V E).symm` on `(toWeakSpace ℝ V v, toWeakSpace ℝ E w)`. -/
@[simp, grind =]
theorem weakSpaceProdEquiv_symm_apply {V E : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : V) (w : E) :
    (weakSpaceProdEquiv V E).symm (toWeakSpace ℝ V v, toWeakSpace ℝ E w) =
      toWeakSpace ℝ (V × E) (v, w) := by
  apply (weakSpaceProdEquiv V E).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, weakSpaceProdEquiv_apply]

/-- Weak convergence in `V × E` along any filter is equivalent to componentwise weak convergence in
`V` and in `E`. -/
theorem tendsto_toWeakSpace_prod_iff {V E ι : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {pSeq : ι → V × E} {p : V × E} :
    Tendsto (fun i ↦ toWeakSpace ℝ (V × E) (pSeq i)) l (𝓝 (toWeakSpace ℝ (V × E) p)) ↔
      Tendsto (fun i ↦ toWeakSpace ℝ V (pSeq i).1) l (𝓝 (toWeakSpace ℝ V p.1)) ∧
        Tendsto (fun i ↦ toWeakSpace ℝ E (pSeq i).2) l (𝓝 (toWeakSpace ℝ E p.2)) := by
  rw [(weakSpaceProdEquiv V E).toHomeomorph.isInducing.tendsto_nhds_iff]
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph, weakSpaceProdEquiv_apply]
  exact ⟨fun h ↦
      ⟨(continuous_fst (X := WeakSpace ℝ V) (Y := WeakSpace ℝ E)).continuousAt.tendsto.comp h,
        (continuous_snd (X := WeakSpace ℝ V) (Y := WeakSpace ℝ E)).continuousAt.tendsto.comp h⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prodMk_nhds h₂⟩

/-- Weak compactness of a subset `S ⊆ V × E` in `WeakSpace ℝ (V × E)` is equivalent to compactness
of its image in `WeakSpace ℝ V × WeakSpace ℝ E`. -/
theorem isCompact_toWeakSpace_prod_iff {V E : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (V × E)} :
    IsCompact (toWeakSpace ℝ (V × E) '' S) ↔
      IsCompact (Prod.map (toWeakSpace ℝ V) (toWeakSpace ℝ E) '' S) := by
  have himg : Prod.map (toWeakSpace ℝ V) (toWeakSpace ℝ E) '' S =
      weakSpaceProdEquiv V E '' (toWeakSpace ℝ (V × E) '' S) := by
    ext q; simp [Prod.map]
  rw [himg]
  exact ⟨fun h ↦ h.image (weakSpaceProdEquiv V E).continuous, fun h ↦ by
    simpa [Set.image_image] using h.image (weakSpaceProdEquiv V E).symm.continuous⟩

/-- Every compact continuous linear operator `K : E →L[ℝ] Z` between real normed spaces is
weakly-strongly sequentially continuous: if `wSeq` converges weakly to `w` in `E`, then
`K (wSeq n)` converges in norm to `K w` in `Z`. -/
theorem tendsto_norm_of_tendsto_toWeakSpace_of_isCompactOperator {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : E →L[ℝ] Z} (hK : IsCompactOperator K) {wSeq : ℕ → E} {w : E}
    (hw : Tendsto (toWeakSpace ℝ E ∘ wSeq) atTop (𝓝 (toWeakSpace ℝ E w))) :
    Tendsto (fun n ↦ K (wSeq n)) atTop (𝓝 (K w)) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  obtain ⟨φ, hφ, hdist⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨z, ψ, hψ, hlim⟩ := hK.exists_subseq_tendsto (u := wSeq ∘ φ)
    fun n ↦ hR (wSeq (φ n)) (mem_range_self (φ n))
  have hz_eq : z = K w := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun g ↦ ?_
    have h1 : Tendsto (fun k ↦ g (K (wSeq (φ (ψ k))))) atTop (𝓝 (g z)) :=
      (g.continuous.tendsto z).comp hlim
    have h2 : Tendsto (fun k ↦ g (K (wSeq (φ (ψ k))))) atTop (𝓝 (g (K w))) := by
      have heval : Continuous (fun u : WeakSpace ℝ E ↦ (g.comp K) ((toWeakSpace ℝ E).symm u)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ E).flip (g.comp K)
      simpa [Function.comp_def] using
        ((heval.tendsto (toWeakSpace ℝ E w)).comp (hw.comp hφ.tendsto_atTop)).comp
          hψ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  subst hz_eq
  rcases (Metric.tendsto_nhds.mp hlim ε hε).exists with ⟨k, hk⟩
  exact hk.not_ge (hdist (ψ k))

end ProductWeakAndCompact

/-! ### 2. Coupled operator regularity predicates and specialization reductions -/

section OperatorRegularity

variable {V E X Z₁ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]

/-- Coupled operator regularity hypothesis on `A : E → V → StrongDual ℝ V` relative to a
parameterized nonsmooth functional `J : Z₁ → X → ℝ`, bounded linear operators `γ₁ : V →L[ℝ] X`
and `δ₁ : E →L[ℝ] Z₁`, extended-real potential `ψ : V → EReal`, and forcing functional
`h : StrongDual ℝ V`:
1. directional upper-limit hemicontinuity along segments as `t → 0⁺`;
2. pointwise stable `ψ`-pseudomonotonicity of `u ↦ A w u + γ₁* ∂_C (J (δ₁ w))(γ₁ u)` with respect
   to `{h}`;
3. joint weak sequential upper semicontinuity of `(w, u) ↦ ⟨A(w, v), v - u⟩`;
4. affine-linear dual-norm growth `‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)` with `bA > 0`;
5. coupled coercivity `rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - (J (δ₁ w))⁰(γ₁ u; -γ₁ u)` with
   `IsCoercivityRate rA`. -/
def IsCoupledOperatorRegular (A : E → V → StrongDual ℝ V) (J : Z₁ → X → ℝ)
    (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁) (ψ : V → EReal) (h : StrongDual ℝ V) : Prop :=
  (∀ (w : E) (v u : V),
    Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
  (∀ w : E, IsStablePsiPseudomonotone ψ {h}
    (fun u : V ↦ {f : StrongDual ℝ V |
      ∃ ξ ∈ TauCeti.clarkeSubdiff (J (δ₁ w)) (γ₁ u), f = A w u + ξ.comp γ₁})) ∧
  (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
    Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
    Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
    Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
      (A w v (v - u) : EReal)) ∧
  (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
  (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
    ∀ (w : E) (u : V),
      rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (-γ₁ u))

/-- Definitional formula for `IsCoupledOperatorRegular`. -/
theorem isCoupledOperatorRegular_def (A : E → V → StrongDual ℝ V) (J : Z₁ → X → ℝ)
    (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁) (ψ : V → EReal) (h : StrongDual ℝ V) :
    IsCoupledOperatorRegular A J γ₁ δ₁ ψ h =
      ((∀ (w : E) (v u : V),
        Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
      (∀ w : E, IsStablePsiPseudomonotone ψ {h}
        (fun u : V ↦ {f : StrongDual ℝ V |
          ∃ ξ ∈ TauCeti.clarkeSubdiff (J (δ₁ w)) (γ₁ u), f = A w u + ξ.comp γ₁})) ∧
      (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
        Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
        Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
        Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
          (A w v (v - u) : EReal)) ∧
      (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
      (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
        ∀ (w : E) (u : V),
          rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (-γ₁ u))) := rfl

/-- Characterization of `IsCoupledOperatorRegular`. -/
@[simp, grind =]
theorem isCoupledOperatorRegular_iff {A : E → V → StrongDual ℝ V} {J : Z₁ → X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V} :
    IsCoupledOperatorRegular A J γ₁ δ₁ ψ h ↔
      (∀ (w : E) (v u : V),
        Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
      (∀ w : E, IsStablePsiPseudomonotone ψ {h}
        (fun u : V ↦ {f : StrongDual ℝ V |
          ∃ ξ ∈ TauCeti.clarkeSubdiff (J (δ₁ w)) (γ₁ u), f = A w u + ξ.comp γ₁})) ∧
      (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
        Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
        Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
        Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
          (A w v (v - u) : EReal)) ∧
      (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
      (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
        ∀ (w : E) (u : V),
          rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (-γ₁ u)) :=
  Iff.rfl

/-- Constructor for `IsCoupledOperatorRegular` from a two-sided `𝓝[≠] (0 : ℝ)` segment upper-limit
hypothesis. -/
theorem isCoupledOperatorRegular_of_nhdsNE {A : E → V → StrongDual ℝ V} {J : Z₁ → X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V}
    (hhemi : ∀ (w : E) (v u : V),
      Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
        (𝓝[≠] (0 : ℝ)) ≤ (A w u (v - u) : EReal))
    (hpseudo : ∀ w : E, IsStablePsiPseudomonotone ψ {h}
      (fun u : V ↦ {f : StrongDual ℝ V |
        ∃ ξ ∈ TauCeti.clarkeSubdiff (J (δ₁ w)) (γ₁ u), f = A w u + ξ.comp γ₁}))
    (hweak : ∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
      Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
      Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
      Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
        (A w v (v - u) : EReal))
    (hgr : ∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖))
    (hcoerc : ∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
      ∀ (w : E) (u : V),
        rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (-γ₁ u)) :
    IsCoupledOperatorRegular A J γ₁ δ₁ ψ h :=
  ⟨fun w v u ↦ (Filter.limsup_le_limsup_of_le
      (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt hx)).trans (hhemi w v u),
    hpseudo, hweak, hgr, hcoerc⟩

/-- Coupled operator regularity hypothesis for an unparameterized nonsmooth functional
`J' : X → ℝ`, without any auxiliary parameter space `Z₁` or operator `δ₁`. -/
def IsUnparamCoupledOperatorRegular (A : E → V → StrongDual ℝ V) (J' : X → ℝ)
    (γ₁ : V →L[ℝ] X) (ψ : V → EReal) (h : StrongDual ℝ V) : Prop :=
  (∀ (w : E) (v u : V),
    Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
  (∀ w : E, IsStablePsiPseudomonotone ψ {h}
    (fun u : V ↦ {f : StrongDual ℝ V |
      ∃ ξ ∈ TauCeti.clarkeSubdiff J' (γ₁ u), f = A w u + ξ.comp γ₁})) ∧
  (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
    Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
    Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
    Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
      (A w v (v - u) : EReal)) ∧
  (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
  (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
    ∀ (w : E) (u : V),
      rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv J' (γ₁ u) (-γ₁ u))

/-- Definitional formula for `IsUnparamCoupledOperatorRegular`. -/
theorem isUnparamCoupledOperatorRegular_def (A : E → V → StrongDual ℝ V) (J' : X → ℝ)
    (γ₁ : V →L[ℝ] X) (ψ : V → EReal) (h : StrongDual ℝ V) :
    IsUnparamCoupledOperatorRegular A J' γ₁ ψ h =
      ((∀ (w : E) (v u : V),
        Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
      (∀ w : E, IsStablePsiPseudomonotone ψ {h}
        (fun u : V ↦ {f : StrongDual ℝ V |
          ∃ ξ ∈ TauCeti.clarkeSubdiff J' (γ₁ u), f = A w u + ξ.comp γ₁})) ∧
      (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
        Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
        Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
        Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
          (A w v (v - u) : EReal)) ∧
      (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
      (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
        ∀ (w : E) (u : V),
          rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv J' (γ₁ u) (-γ₁ u))) := rfl

/-- Characterization of `IsUnparamCoupledOperatorRegular`. -/
@[simp, grind =]
theorem isUnparamCoupledOperatorRegular_iff {A : E → V → StrongDual ℝ V} {J' : X → ℝ}
    {γ₁ : V →L[ℝ] X} {ψ : V → EReal} {h : StrongDual ℝ V} :
    IsUnparamCoupledOperatorRegular A J' γ₁ ψ h ↔
      (∀ (w : E) (v u : V),
        Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
      (∀ w : E, IsStablePsiPseudomonotone ψ {h}
        (fun u : V ↦ {f : StrongDual ℝ V |
          ∃ ξ ∈ TauCeti.clarkeSubdiff J' (γ₁ u), f = A w u + ξ.comp γ₁})) ∧
      (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
        Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
        Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
        Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
          (A w v (v - u) : EReal)) ∧
      (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
      (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
        ∀ (w : E) (u : V),
          rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv J' (γ₁ u) (-γ₁ u)) :=
  Iff.rfl

/-- Exact equivalence between `IsCoupledOperatorRegular` for a parameter-independent functional
`fun _ x ↦ J' x` and `IsUnparamCoupledOperatorRegular`. -/
theorem isCoupledOperatorRegular_const_first_iff {A : E → V → StrongDual ℝ V} {J' : X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V} :
    IsCoupledOperatorRegular A (fun (_ : Z₁) x ↦ J' x) γ₁ δ₁ ψ h ↔
      IsUnparamCoupledOperatorRegular A J' γ₁ ψ h := Iff.rfl

/-- Coupled operator regularity hypothesis for pure coupled variational inequalities without
nonsmooth Clarke terms or trace/parameter spaces `X, Z₁, γ₁, δ₁, J`. -/
def IsVariationalCoupledOperatorRegular (A : E → V → StrongDual ℝ V) (ψ : V → EReal)
    (h : StrongDual ℝ V) : Prop :=
  (∀ (w : E) (v u : V),
    Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
  (∀ w : E, IsStablePsiPseudomonotone ψ {h} (fun u : V ↦ {A w u})) ∧
  (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
    Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
    Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
    Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
      (A w v (v - u) : EReal)) ∧
  (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
  (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
    ∀ (w : E) (u : V), rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u)

/-- Definitional formula for `IsVariationalCoupledOperatorRegular`. -/
theorem isVariationalCoupledOperatorRegular_def (A : E → V → StrongDual ℝ V) (ψ : V → EReal)
    (h : StrongDual ℝ V) :
    IsVariationalCoupledOperatorRegular A ψ h =
      ((∀ (w : E) (v u : V),
        Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
      (∀ w : E, IsStablePsiPseudomonotone ψ {h} (fun u : V ↦ {A w u})) ∧
      (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
        Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
        Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
        Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
          (A w v (v - u) : EReal)) ∧
      (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
      (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
        ∀ (w : E) (u : V), rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u)) := rfl

/-- Characterization of `IsVariationalCoupledOperatorRegular`. -/
@[simp, grind =]
theorem isVariationalCoupledOperatorRegular_iff {A : E → V → StrongDual ℝ V} {ψ : V → EReal}
    {h : StrongDual ℝ V} :
    IsVariationalCoupledOperatorRegular A ψ h ↔
      (∀ (w : E) (v u : V),
        Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
      (∀ w : E, IsStablePsiPseudomonotone ψ {h} (fun u : V ↦ {A w u})) ∧
      (∀ (wSeq : ℕ → E) (uSeq : ℕ → V) (w : E) (u v : V),
        Filter.Tendsto (toWeakSpace ℝ E ∘ wSeq) Filter.atTop (𝓝 (toWeakSpace ℝ E w)) →
        Filter.Tendsto (toWeakSpace ℝ V ∘ uSeq) Filter.atTop (𝓝 (toWeakSpace ℝ V u)) →
        Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
          (A w v (v - u) : EReal)) ∧
      (∃ bA : ℝ, 0 < bA ∧ ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
      (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
        ∀ (w : E) (u : V), rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u) := Iff.rfl

/-- Exact equivalence between `IsCoupledOperatorRegular` with `J = 0` and
`IsVariationalCoupledOperatorRegular`. -/
theorem isCoupledOperatorRegular_zero_nonsmooth_iff (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁)
    {A : E → V → StrongDual ℝ V} {ψ : V → EReal} {h : StrongDual ℝ V} :
    IsCoupledOperatorRegular A (0 : Z₁ → X → ℝ) γ₁ δ₁ ψ h ↔
      IsVariationalCoupledOperatorRegular A ψ h := by
  simp only [isCoupledOperatorRegular_iff, isVariationalCoupledOperatorRegular_iff, Pi.zero_apply,
    precomp_clarkeSubdiff_zero, TauCeti.clarkeDirDeriv_zero_left, sub_zero]

/-- Reduction of `IsCoupledOperatorRegular` with `J = 0` from
`IsVariationalCoupledOperatorRegular`. -/
theorem isCoupledOperatorRegular_zero_nonsmooth_of_variational (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁)
    {A : E → V → StrongDual ℝ V} {ψ : V → EReal} {h : StrongDual ℝ V}
    (hA : IsVariationalCoupledOperatorRegular A ψ h) :
    IsCoupledOperatorRegular A (0 : Z₁ → X → ℝ) γ₁ δ₁ ψ h :=
  (isCoupledOperatorRegular_zero_nonsmooth_iff γ₁ δ₁).mpr hA

end OperatorRegularity

/-! ### 3. Unified growth-coercivity bounds, invariant ball-box, and main existence theorem -/

section MainTheoremAnalysis

section StepsOneToFour

variable {V E X Y Z₁ Z₂ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]

/-- Single-test-point coupled coercivity-growth estimate: for fixed `u₀ ∈ effectiveDom ψ ∩ C`,
there exist constants `K₀, K₁, K₂ ≥ 0` such that every pair `(x, w) : V × E` satisfying the
variational-hemivariational inequality tested against `u₀` obeys
`rA ‖x‖ ‖w‖ * ‖x‖ ≤ K₀ + K₁ * ‖x‖ + K₂ * ‖w‖`. -/
theorem exists_coupled_test_point_estimate {C : Set V} {A : E → V → StrongDual ℝ V}
    {J : Z₁ → X → ℝ} {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V}
    (hψ : IsProperConvexLSCOn C ψ) (hJ : IsParamClarkeRegular J)
    {u₀ : V} (hu₀_dom : u₀ ∈ effectiveDom ψ)
    {bA : ℝ} (hbA : 0 < bA) (hA_gr : ∀ (w : E) (u : V), ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖))
    {rA : ℝ → ℝ → ℝ}
    (hcoerc : ∀ (w : E) (u : V),
      rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ u) (-γ₁ u)) :
    ∃ K₀ K₁ K₂ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (x : V) (w : E),
        (h (u₀ - x) : EReal) ≤
          ((A w x (u₀ - x) +
            TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (u₀ - x)) : ℝ) : EReal) +
            ψ u₀ - ψ x →
        rA ‖x‖ ‖w‖ * ‖x‖ ≤ K₀ + K₁ * ‖x‖ + K₂ * ‖w‖ := by
  obtain ⟨αψ, βψ, hαψ, hβψ, hmin⟩ :=
    exists_norm_affine_minorant_of_convex_lsc hψ.2.1 hψ.2.2.1 hψ.1 ⟨u₀, hu₀_dom⟩
  obtain ⟨cJ, hcJ, hJ_abs, -⟩ := hJ.exists_clarkeDirDeriv_sub_bound
  let K₀ : ℝ := bA * ‖u₀‖ + cJ * ‖γ₁ u₀‖ + |(ψ u₀).toReal| + βψ + ‖h‖ * ‖u₀‖
  let K₁ : ℝ := bA * ‖u₀‖ + cJ * ‖γ₁‖ * ‖γ₁ u₀‖ + αψ + ‖h‖
  let K₂ : ℝ := bA * ‖u₀‖ + cJ * ‖δ₁‖ * ‖γ₁ u₀‖
  refine ⟨K₀, K₁, K₂, by positivity, by positivity, by positivity, fun x w hineq ↦ ?_⟩
  have hx_dom : x ∈ effectiveDom ψ := mem_effectiveDom_of_ereal_le hψ.1 hu₀_dom hineq
  have hreal := (ereal_le_add_sub_iff_real hψ.1 _ _ hx_dom hu₀_dom).mp hineq
  have hsubadd : TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (u₀ - x)) ≤
      TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ u₀) +
        TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (-γ₁ x) := by
    rw [show γ₁ (u₀ - x) = γ₁ u₀ + (-γ₁ x) by rw [map_sub, sub_eq_add_neg]]
    exact clarkeDirDeriv_subadd (hJ.1 (δ₁ w)) (γ₁ x) (γ₁ u₀) (-γ₁ x)
  have hJ_u₀ : TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ u₀) ≤
      cJ * (1 + ‖γ₁‖ * ‖x‖ + ‖δ₁‖ * ‖w‖) * ‖γ₁ u₀‖ := by
    calc TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ u₀)
        ≤ |TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ u₀)| := le_abs_self _
      _ ≤ cJ * (1 + ‖γ₁ x‖ + ‖δ₁ w‖) * ‖γ₁ u₀‖ := hJ_abs (δ₁ w) (γ₁ x) (γ₁ u₀)
      _ ≤ cJ * (1 + ‖γ₁‖ * ‖x‖ + ‖δ₁‖ * ‖w‖) * ‖γ₁ u₀‖ := by
          gcongr
          · exact γ₁.le_opNorm x
          · exact δ₁.le_opNorm w
  have hA_u₀ : A w x u₀ ≤ bA * (1 + ‖x‖ + ‖w‖) * ‖u₀‖ := by
    calc A w x u₀ ≤ ‖A w x‖ * ‖u₀‖ := by
          simpa [Real.norm_eq_abs] using (le_abs_self _).trans ((A w x).le_opNorm u₀)
      _ ≤ bA * (1 + ‖x‖ + ‖w‖) * ‖u₀‖ :=
          mul_le_mul_of_nonneg_right (hA_gr w x) (norm_nonneg u₀)
  have hh_apply : -h (u₀ - x) ≤ ‖h‖ * (‖u₀‖ + ‖x‖) := by
    have habs : |h (u₀ - x)| ≤ ‖h‖ * ‖u₀ - x‖ := by
      simpa [Real.norm_eq_abs] using h.le_opNorm (u₀ - x)
    nlinarith [norm_sub_le u₀ x, neg_le_abs (h (u₀ - x)), norm_nonneg h]
  have hψ_min : -(ψ x).toReal ≤ αψ * ‖x‖ + βψ := by
    have hm := EReal.toReal_le_toReal (hmin x) (EReal.coe_ne_bot _) hx_dom.ne
    rw [EReal.toReal_coe] at hm
    linarith
  have hc := hcoerc w x
  have hAx_sub : A w x (u₀ - x) = A w x u₀ - A w x x := map_sub (A w x) u₀ x
  have hψ_u₀ : (ψ u₀).toReal ≤ |(ψ u₀).toReal| := le_abs_self _
  dsimp [K₀, K₁, K₂]
  nlinarith

/-- Segment Minty preservation of the single-test-point inequality: if `v` solves the first
decoupled inequality at parameter `w` and `x = (1 - τ) • u₀ + τ • v` with `u₀ ∈ effectiveDom ψ ∩ C`
and `τ ∈ Ioc 0 1`, then `x` also satisfies the variational-hemivariational inequality tested
against `u₀`. -/
private lemma test_point_ineq_of_segment_mem_firstSolMap {C : Set V} (hC_conv : Convex ℝ C)
    {A : E → V → StrongDual ℝ V} {J : Z₁ → X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V}
    (hψ : IsProperConvexLSCOn C ψ) (hJ : IsParamClarkeRegular J)
    {w : E} (hpseudo : IsStablePsiPseudomonotone ψ {h}
      (fun u : V ↦ {f : StrongDual ℝ V |
        ∃ ξ ∈ TauCeti.clarkeSubdiff (J (δ₁ w)) (γ₁ u), f = A w u + ξ.comp γ₁}))
    {u₀ : V} (hu₀_dom : u₀ ∈ effectiveDom ψ) (hu₀C : u₀ ∈ C)
    {v : V} (hv : v ∈ firstSolMap C A J γ₁ δ₁ ψ h w) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    let x := (1 - τ) • u₀ + τ • v
    (h (u₀ - x) : EReal) ≤
      ((A w x (u₀ - x) +
        TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (u₀ - x)) : ℝ) : EReal) +
        ψ u₀ - ψ x := by
  intro x
  rcases hτ.2.eq_or_lt with rfl | hτ_lt
  · have hx_eq : x = v := by simp [x]
    rw [hx_eq]
    exact hv.2 u₀ hu₀C
  have hτ_pos : 0 < τ := hτ.1
  have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt
  have hv_dom : v ∈ effectiveDom ψ :=
    mem_effectiveDom_of_ereal_le hψ.1 hu₀_dom (hv.2 u₀ hu₀C)
  have hxC : x ∈ C := hC_conv hu₀C hv.1 h1τ_pos.le hτ_pos.le (sub_add_cancel 1 τ)
  have hψ_x : ψ x ≤ (((1 - τ) * (ψ u₀).toReal + τ * (ψ v).toReal : ℝ) : EReal) :=
    ereal_convex_comb_le hψ.2.1 hψ.1 hu₀_dom hv_dom h1τ_pos.le hτ_pos.le (sub_add_cancel 1 τ)
  have hx_dom : x ∈ effectiveDom ψ := hψ_x.trans_lt (EReal.coe_lt_top _)
  have hψ_tr : (ψ x).toReal ≤ (1 - τ) * (ψ u₀).toReal + τ * (ψ v).toReal := by
    have hle := EReal.toReal_le_toReal hψ_x (hψ.1 x) (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe] at hle
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_mem_clarkeSubdiff_eq (hJ.1 (δ₁ w)) (γ₁ v) (γ₁ (x - v))
  have hex : ∃ uStar ∈ {f : StrongDual ℝ V |
      ∃ ζ ∈ TauCeti.clarkeSubdiff (J (δ₁ w)) (γ₁ v), f = A w v + ζ.comp γ₁},
      (h (x - v) : EReal) ≤ (uStar (x - v) : EReal) + ψ x - ψ v := by
    refine ⟨A w v + ξ.comp γ₁, ⟨ξ, hξ, rfl⟩, ?_⟩
    rw [add_apply, ContinuousLinearMap.comp_apply, hξ_eq]
    exact hv.2 x hxC
  obtain ⟨α, hα⟩ := nonempty_clarkeSubdiff_of_locallyLipschitz (hJ.1 (δ₁ w)) (γ₁ x)
  have hminty_e := hpseudo.forall_le_of_exists_le hψ.1 (Set.mem_singleton h) hex
    (A w x + α.comp γ₁) ⟨α, hα, rfl⟩
  have hminty_r := (ereal_le_add_sub_iff_real hψ.1 _ _ hv_dom hx_dom).mp hminty_e
  rw [add_apply, ContinuousLinearMap.comp_apply] at hminty_r
  let μ : ℝ := (1 - τ) / τ
  have hμ_pos : 0 < μ := div_pos h1τ_pos hτ_pos
  have hvec : x - v = μ • (u₀ - x) := by
    have h1 : x - v = (1 - τ) • (u₀ - v) := by
      simp only [x, smul_sub, sub_smul, one_smul]; abel
    have h2 : u₀ - x = τ • (u₀ - v) := by
      simp only [x, smul_sub, sub_smul, one_smul]; abel
    rw [h1, h2, smul_smul]
    congr 1; dsimp [μ]
    exact (div_mul_cancel₀ (1 - τ) hτ_pos.ne').symm
  have hψ_scale : (ψ x).toReal - (ψ v).toReal ≤ μ * ((ψ u₀).toReal - (ψ x).toReal) := by
    dsimp [μ]; rw [div_mul_eq_mul_div, le_div_iff₀ hτ_pos]; linarith
  rw [hvec, map_smul, smul_eq_mul, map_smul, smul_eq_mul, map_smul, map_smul,
    smul_eq_mul] at hminty_r
  have hα_le : α (γ₁ (u₀ - x)) ≤ TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (u₀ - x)) :=
    TauCeti.mem_clarkeSubdiff_iff.mp hα (γ₁ (u₀ - x))
  have hmul : μ * h (u₀ - x) ≤ μ * (A w x (u₀ - x) +
      TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (u₀ - x)) +
      (ψ u₀).toReal - (ψ x).toReal) := by nlinarith
  rw [ereal_le_add_sub_iff_real hψ.1 _ _ hx_dom hu₀_dom]
  exact le_of_mul_le_mul_left hmul hμ_pos

/-- Unified a priori divergence contradiction: under `Convex ℝ C`, `IsProperConvexLSCOn C ψ`,
`IsParamClarkeRegular J`, and `IsCoupledOperatorRegular A J γ₁ δ₁ ψ h`, there is no sequence of
solutions `vSeq n ∈ firstSolMap C A J γ₁ δ₁ ψ h (wSeq n)` with `‖vSeq n‖ → +∞` and
`‖wSeq n‖ ≤ M₁ * (‖vSeq n‖ + 1)` (`M₁ > 0`). -/
theorem not_tendsto_norm_atTop_of_mem_firstSolMap_of_le_mul {C : Set V} (hC_conv : Convex ℝ C)
    {A : E → V → StrongDual ℝ V} {J : Z₁ → X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V}
    (hψ : IsProperConvexLSCOn C ψ) (hJ : IsParamClarkeRegular J)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h)
    {vSeq : ℕ → V} {wSeq : ℕ → E}
    (hv_sol : ∀ n, vSeq n ∈ firstSolMap C A J γ₁ δ₁ ψ h (wSeq n))
    (hv_inf : Tendsto (fun n ↦ ‖vSeq n‖) atTop atTop)
    (hw_le : ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ n, ‖wSeq n‖ ≤ M₁ * (‖vSeq n‖ + 1)) :
    False := by
  rcases hψ.2.2.2 with ⟨u₀, hu₀_dom, hu₀C⟩
  rcases hA.2.2.2.1 with ⟨bA, hbA, hA_gr⟩
  rcases hA.2.2.2.2 with ⟨rA, hrA, hcoerc⟩
  obtain ⟨K₀, K₁, K₂, hK₀, hK₁, hK₂, hest⟩ :=
    exists_coupled_test_point_estimate hψ hJ hu₀_dom hbA hA_gr hcoerc
  by_cases hw_inf : Tendsto (fun n ↦ ‖wSeq n‖) atTop atTop
  · rcases hw_le with ⟨M₁, hM₁, hw_bd⟩
    let M' : ℝ := 2 * M₁
    have hM'_pos : 0 < M' := by positivity
    have hray : Tendsto (fun t : ℝ ↦ rA t (M' * t)) atTop atTop := by
      simpa using hrA.2.1 M' 0 hM'_pos.le le_rfl
    obtain ⟨T₀, hT₀⟩ :=
      (Filter.tendsto_atTop.mp hray (K₀ + K₁ + K₂ * M' + 1)).exists_forall_of_atTop
    have hw_div_inf : Tendsto (fun n ↦ ‖wSeq n‖ / M') atTop atTop :=
      hw_inf.atTop_div_const hM'_pos
    have hev_v : ∀ᶠ n in atTop, 1 ≤ ‖vSeq n‖ := hv_inf.eventually (Filter.eventually_ge_atTop 1)
    have hev_w : ∀ᶠ n in atTop, max (‖u₀‖ + 1) (max 1 T₀) ≤ ‖wSeq n‖ / M' :=
      hw_div_inf.eventually (Filter.eventually_ge_atTop _)
    rcases (hev_v.and hev_w).exists with ⟨n, hv_one, hw_big⟩
    have hu₀_lt : ‖u₀‖ < ‖wSeq n‖ / M' := by
      linarith [le_max_left (‖u₀‖ + 1) (max 1 T₀)]
    have hdiv_one : 1 ≤ ‖wSeq n‖ / M' :=
      (le_max_left 1 T₀).trans ((le_max_right (‖u₀‖ + 1) (max 1 T₀)).trans hw_big)
    have hdiv_T₀ : T₀ ≤ ‖wSeq n‖ / M' :=
      (le_max_right 1 T₀).trans ((le_max_right (‖u₀‖ + 1) (max 1 T₀)).trans hw_big)
    have hdiv_le_v : ‖wSeq n‖ / M' ≤ ‖vSeq n‖ := by
      rw [div_le_iff₀ hM'_pos]; have hw_n := hw_bd n; dsimp [M']; nlinarith
    let g : ℝ → ℝ := fun τ ↦ ‖(1 - τ) • u₀ + τ • vSeq n‖
    have hg_cont : Continuous g := by fun_prop
    have hg0 : g 0 = ‖u₀‖ := by simp [g]
    have hg1 : g 1 = ‖vSeq n‖ := by simp [g]
    have htarget : ‖wSeq n‖ / M' ∈ Icc (g 0) (g 1) := by
      rw [hg0, hg1]; exact ⟨hu₀_lt.le, hdiv_le_v⟩
    obtain ⟨τ, hτ_Icc, hτ_eq⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn htarget
    have hτ_ne0 : τ ≠ 0 := fun h0 ↦ by rw [h0, hg0] at hτ_eq; exact hu₀_lt.ne hτ_eq
    have hτ_Ioc : τ ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hτ_Icc.1 hτ_ne0.symm, hτ_Icc.2⟩
    let x : V := (1 - τ) • u₀ + τ • vSeq n
    have hx_norm : ‖x‖ = ‖wSeq n‖ / M' := hτ_eq
    have hw_eq : ‖wSeq n‖ = M' * ‖x‖ := by rw [hx_norm, mul_div_cancel₀ _ hM'_pos.ne']
    have hx_ineq := test_point_ineq_of_segment_mem_firstSolMap hC_conv hψ hJ
      (hA.2.1 (wSeq n)) hu₀_dom hu₀C (hv_sol n) hτ_Ioc
    have hx_est := hest x (wSeq n) hx_ineq
    rw [hw_eq] at hx_est
    have hrA_big : K₀ + K₁ + K₂ * M' + 1 ≤ rA ‖x‖ (M' * ‖x‖) :=
      hT₀ ‖x‖ (hx_norm.symm ▸ hdiv_T₀)
    have hx_one : 1 ≤ ‖x‖ := hx_norm.symm ▸ hdiv_one
    have hmul := mul_le_mul_of_nonneg_right hrA_big (norm_nonneg x)
    nlinarith
  · rw [Filter.tendsto_atTop] at hw_inf
    push Not at hw_inf
    rcases hw_inf with ⟨B, hfreq⟩
    obtain ⟨σ, hσ, hw_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
    let B' : ℝ := max B 0
    have hB'_nn : 0 ≤ B' := le_max_right B 0
    have hw_bdd : IsBounded (range fun k ↦ ‖wSeq (σ k)‖) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨B', ?_⟩
      rintro _ ⟨k, rfl⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hw_lt k).le.trans (le_max_left B 0)
    have hrA_sub : Tendsto (fun k ↦ rA ‖vSeq (σ k)‖ ‖wSeq (σ k)‖) atTop atTop :=
      hrA.tendsto_atTop_of_bdd_seq (fun k ↦ norm_nonneg _) hw_bdd (hv_inf.comp hσ.tendsto_atTop)
    have hev1 : ∀ᶠ k in atTop, 1 ≤ ‖vSeq (σ k)‖ :=
      (hv_inf.comp hσ.tendsto_atTop).eventually (Filter.eventually_ge_atTop 1)
    have hev2 : ∀ᶠ k in atTop, K₀ + K₁ + K₂ * B' + 1 ≤ rA ‖vSeq (σ k)‖ ‖wSeq (σ k)‖ :=
      hrA_sub.eventually (Filter.eventually_ge_atTop _)
    rcases (hev1.and hev2).exists with ⟨k, hv1, hr_big⟩
    have hw_le_B' : ‖wSeq (σ k)‖ ≤ B' := (hw_lt k).le.trans (le_max_left B 0)
    have hKw : K₂ * ‖wSeq (σ k)‖ ≤ K₂ * B' := mul_le_mul_of_nonneg_left hw_le_B' hK₂
    have hKBv : K₂ * B' ≤ (K₂ * B') * ‖vSeq (σ k)‖ :=
      le_mul_of_one_le_right (mul_nonneg hK₂ hB'_nn) hv1
    have hest_k := hest (vSeq (σ k)) (wSeq (σ k)) ((hv_sol (σ k)).2 u₀ hu₀C)
    have hmul := mul_le_mul_of_nonneg_right hr_big (norm_nonneg (vSeq (σ k)))
    nlinarith

/-- Norm-boundedness of the solution set `coupledVHISolSet` of the coupled
variational-hemivariational inequality system. -/
theorem isBounded_coupledVHISolSet {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hψ : IsProperConvexLSCOn C ψ) (hθ : IsProperConvexLSCOn D θ)
    (hJ : IsParamClarkeRegular J) (hH : IsParamClarkeRegular H)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h)
    (hB : IsCoupledOperatorRegular B H γ₂ δ₂ θ l) :
    IsBounded (coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l) := by
  classical
  by_contra hunbd
  rw [isBounded_iff_forall_norm_le] at hunbd
  push Not at hunbd
  choose pSeq hp_mem hp_gt using fun n : ℕ ↦ hunbd n
  by_cases hfreq : ∃ᶠ n in atTop, ‖(pSeq n).2‖ ≤ ‖(pSeq n).1‖
  · obtain ⟨σ, hσ, hle⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hv_inf : Tendsto (fun k ↦ ‖(pSeq (σ k)).1‖) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro M
      obtain ⟨K, hK⟩ := exists_nat_gt M
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h2 : (k : ℝ) ≤ (σ k : ℝ) := Nat.cast_le.mpr (hσ.id_le k)
      have h3 : (σ k : ℝ) < max ‖(pSeq (σ k)).1‖ ‖(pSeq (σ k)).2‖ := by
        simpa [Prod.norm_def] using hp_gt (σ k)
      have hmax : max ‖(pSeq (σ k)).1‖ ‖(pSeq (σ k)).2‖ = ‖(pSeq (σ k)).1‖ := max_eq_left (hle k)
      linarith
    exact not_tendsto_norm_atTop_of_mem_firstSolMap_of_le_mul hC.2.2 hψ hJ hA
      (fun k ↦ (hp_mem (σ k)).1) hv_inf ⟨1, zero_lt_one, fun k ↦ by linarith [hle k]⟩
  · rw [Filter.not_frequently] at hfreq
    obtain ⟨N, hN⟩ := hfreq.exists_forall_of_atTop
    have hw_inf : Tendsto (fun k ↦ ‖(pSeq (k + N)).2‖) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro M
      obtain ⟨K, hK⟩ := exists_nat_gt M
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      have hlt : ‖(pSeq (k + N)).1‖ < ‖(pSeq (k + N)).2‖ :=
        not_le.mp (hN (k + N) (Nat.le_add_left N k))
      have hmax : max ‖(pSeq (k + N)).1‖ ‖(pSeq (k + N)).2‖ = ‖(pSeq (k + N)).2‖ :=
        max_eq_right hlt.le
      have h3 : ((k + N : ℕ) : ℝ) < max ‖(pSeq (k + N)).1‖ ‖(pSeq (k + N)).2‖ := by
        simpa [Prod.norm_def] using hp_gt (k + N)
      have h1 : (K : ℝ) ≤ ((k + N : ℕ) : ℝ) := Nat.cast_le.mpr (hk.trans (Nat.le_add_right k N))
      linarith
    exact not_tendsto_norm_atTop_of_mem_firstSolMap_of_le_mul hD.2.2 hθ hH hB
      (fun k ↦ by rw [← secondSolMap_eq_firstSolMap]; exact (hp_mem (k + N)).2) hw_inf
      ⟨1, zero_lt_one, fun k ↦ by
        have hlt := not_le.mp (hN (k + N) (Nat.le_add_left N k)); linarith⟩

/-- Definitional identification of `firstSolMap` at parameter `w` with `decoupledVHISolutionSet`. -/
theorem firstSolMap_eq_decoupledVHISolutionSet (C : Set V) (A : E → V → StrongDual ℝ V)
    (J : Z₁ → X → ℝ) (γ₁ : V →L[ℝ] X) (δ₁ : E →L[ℝ] Z₁) (ψ : V → EReal) (h : StrongDual ℝ V)
    (w : E) :
    firstSolMap C A J γ₁ δ₁ ψ h w =
      decoupledVHISolutionSet C (A w) (J (δ₁ w)) γ₁ ψ h := rfl

/-- For every fixed `w : E`, the decoupled solution set `firstSolMap C A J γ₁ δ₁ ψ h w` is
nonempty, norm-bounded, norm-closed, and convex. -/
theorem firstSolMap_nonempty_bounded_closed_convex
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {C : Set V} {A : E → V → StrongDual ℝ V} {J : Z₁ → X → ℝ}
    {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V}
    (hC : IsClosedConvexNonempty C) (hψ : IsProperConvexLSCOn C ψ)
    (hJ : IsParamClarkeRegular J) (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h) (w : E) :
    let Pw := firstSolMap C A J γ₁ δ₁ ψ h w
    Pw.Nonempty ∧ IsBounded Pw ∧ IsClosed Pw ∧ Convex ℝ Pw := by
  intro Pw
  change (decoupledVHISolutionSet C (A w) (J (δ₁ w)) γ₁ ψ h).Nonempty ∧ _
  rcases hJ.2.1 with ⟨cJ, hcJ, hJ_bd⟩
  rcases hA.2.2.2.1 with ⟨bA, hbA, hA_bd⟩
  rcases hA.2.2.2.2 with ⟨rA, hrA, hcoerc⟩
  refine decoupled_vhi_nonempty_bounded_closed_convex hV hC.2.1 hC.2.2 (hJ.1 (δ₁ w))
    hψ.2.1 hψ.2.2.1 hψ.1 hψ.2.2.2
    ⟨cJ * (1 + ‖δ₁ w‖), cJ, by positivity, hcJ, fun x ξ hξ ↦ by linarith [hJ_bd (δ₁ w) x ξ hξ]⟩
    (hA.1 w) (hA.2.1 w)
    ⟨bA * (1 + ‖w‖), bA, by positivity, hbA.le, fun u ↦ by linarith [hA_bd w u]⟩
    ⟨fun t ↦ rA t ‖w‖, hrA.tendsto_atTop_fixed (norm_nonneg w), fun u ↦ hcoerc w u⟩

/-- For every fixed `u : V`, the decoupled solution set `secondSolMap D B H γ₂ δ₂ θ l u` is
nonempty, norm-bounded, norm-closed, and convex. -/
theorem secondSolMap_nonempty_bounded_closed_convex
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {D : Set E} {B : V → E → StrongDual ℝ E} {H : Z₂ → Y → ℝ}
    {γ₂ : E →L[ℝ] Y} {δ₂ : V →L[ℝ] Z₂} {θ : E → EReal} {l : StrongDual ℝ E}
    (hD : IsClosedConvexNonempty D) (hθ : IsProperConvexLSCOn D θ)
    (hH : IsParamClarkeRegular H) (hB : IsCoupledOperatorRegular B H γ₂ δ₂ θ l) (u : V) :
    let Qu := secondSolMap D B H γ₂ δ₂ θ l u
    Qu.Nonempty ∧ IsBounded Qu ∧ IsClosed Qu ∧ Convex ℝ Qu := by
  rw [secondSolMap_eq_firstSolMap]
  exact firstSolMap_nonempty_bounded_closed_convex hE hD hθ hH hB u

/-- For every `p : V × E`, the coupled multivalued fixed-point image
`coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p` is nonempty, norm-bounded, norm-closed,
and convex. -/
theorem coupledFixedPointMap_nonempty_bounded_closed_convex
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hψ : IsProperConvexLSCOn C ψ) (hθ : IsProperConvexLSCOn D θ)
    (hJ : IsParamClarkeRegular J) (hH : IsParamClarkeRegular H)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h)
    (hB : IsCoupledOperatorRegular B H γ₂ δ₂ θ l) (p : V × E) :
    let Γp := coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p
    Γp.Nonempty ∧ IsBounded Γp ∧ IsClosed Γp ∧ Convex ℝ Γp := by
  rcases firstSolMap_nonempty_bounded_closed_convex hV hC hψ hJ hA p.2 with
    ⟨hne₁, hbd₁, hcl₁, hcv₁⟩
  rcases secondSolMap_nonempty_bounded_closed_convex hE hD hθ hH hB p.1 with
    ⟨hne₂, hbd₂, hcl₂, hcv₂⟩
  exact ⟨hne₁.prod hne₂, hbd₁.prod hbd₂, hcl₁.prod hcl₂, hcv₁.prod hcv₂⟩

/-- Truncated product constraint ball-box
`coupledBallBox C D m₀ := {p ∈ C ×ˢ D | ‖p.1‖ ≤ m₀ ∧ ‖p.2‖ ≤ m₀}`. -/
def coupledBallBox {V₁ E₁ : Type*} [SeminormedAddCommGroup V₁] [SeminormedAddCommGroup E₁]
    (C : Set V₁) (D : Set E₁) (m₀ : ℝ) : Set (V₁ × E₁) :=
  {p ∈ C ×ˢ D | ‖p.1‖ ≤ m₀ ∧ ‖p.2‖ ≤ m₀}

/-- Definitional formula for `coupledBallBox`. -/
theorem coupledBallBox_def {V₁ E₁ : Type*} [SeminormedAddCommGroup V₁] [SeminormedAddCommGroup E₁]
    (C : Set V₁) (D : Set E₁) (m₀ : ℝ) :
    coupledBallBox C D m₀ = {p ∈ C ×ˢ D | ‖p.1‖ ≤ m₀ ∧ ‖p.2‖ ≤ m₀} := rfl

/-- Membership characterization for `coupledBallBox`. -/
@[simp, grind =]
theorem mem_coupledBallBox_iff {V₁ E₁ : Type*}
    [SeminormedAddCommGroup V₁] [SeminormedAddCommGroup E₁]
    {C : Set V₁} {D : Set E₁} {m₀ : ℝ} {p : V₁ × E₁} :
    p ∈ coupledBallBox C D m₀ ↔ p ∈ C ×ˢ D ∧ ‖p.1‖ ≤ m₀ ∧ ‖p.2‖ ≤ m₀ := Iff.rfl

private lemma coupledBallBox_eq_inter_closedBall {V₁ E₁ : Type*}
    [SeminormedAddCommGroup V₁] [SeminormedAddCommGroup E₁]
    (C : Set V₁) (D : Set E₁) (m₀ : ℝ) :
    coupledBallBox C D m₀ = (C ×ˢ D) ∩ closedBall (0 : V₁ × E₁) m₀ := by
  ext p; simp [Prod.norm_def]

/-- Existence of a positive radius `m₀ > 0` for which `coupledBallBox C D m₀` is nonempty,
norm-bounded, norm-closed, convex, and invariant under `coupledFixedPointMap`. -/
theorem exists_invariant_coupledBallBox {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hψ : IsProperConvexLSCOn C ψ) (hθ : IsProperConvexLSCOn D θ)
    (hJ : IsParamClarkeRegular J) (hH : IsParamClarkeRegular H)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h)
    (hB : IsCoupledOperatorRegular B H γ₂ δ₂ θ l) :
    ∃ m₀ : ℝ, 0 < m₀ ∧
      (coupledBallBox C D m₀).Nonempty ∧
      IsBounded (coupledBallBox C D m₀) ∧
      IsClosed (coupledBallBox C D m₀) ∧
      Convex ℝ (coupledBallBox C D m₀) ∧
      ∀ p ∈ coupledBallBox C D m₀,
        coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p ⊆
          coupledBallBox C D m₀ := by
  classical
  rcases hC.1 with ⟨u₁, hu₁⟩
  rcases hD.1 with ⟨w₁, hw₁⟩
  let N₀ : ℕ := Nat.ceil (max ‖u₁‖ ‖w₁‖) + 1
  have hex_inv : ∃ n : ℕ, ∀ p ∈ coupledBallBox C D ((n + N₀ : ℕ) : ℝ),
      coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p ⊆
        coupledBallBox C D ((n + N₀ : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hex_pair : ∀ n : ℕ, ∃ p q : V × E,
        p ∈ coupledBallBox C D ((n + N₀ : ℕ) : ℝ) ∧
        q ∈ coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p ∧
        (((n + N₀ : ℕ) : ℝ) < ‖q.1‖ ∨ ((n + N₀ : ℕ) : ℝ) < ‖q.2‖) := fun n ↦ by
      rcases hall n with ⟨p, hp, hsub⟩
      rw [Set.not_subset] at hsub
      rcases hsub with ⟨q, hq, hq_not⟩
      have hqCD : q ∈ C ×ˢ D :=
        coupledFixedPointMap_subset_prod C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p hq
      rw [mem_coupledBallBox_iff, not_and, not_and_or] at hq_not
      rcases hq_not hqCD with h1 | h2
      · exact ⟨p, q, hp, hq, Or.inl (not_le.mp h1)⟩
      · exact ⟨p, q, hp, hq, Or.inr (not_le.mp h2)⟩
    choose pSeq qSeq hp_box hq_map hq_gt using hex_pair
    by_cases hfreq : ∃ᶠ n in atTop, ((n + N₀ : ℕ) : ℝ) < ‖(qSeq n).1‖
    · obtain ⟨σ, hσ, hgt₁⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hv_inf : Tendsto (fun k ↦ ‖(qSeq (σ k)).1‖) atTop atTop := by
        rw [Filter.tendsto_atTop]; intro M
        obtain ⟨K, hK⟩ := exists_nat_gt M
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have h2 : (k : ℝ) ≤ ((σ k + N₀ : ℕ) : ℝ) :=
          Nat.cast_le.mpr ((hσ.id_le k).trans (Nat.le_add_right (σ k) N₀))
        linarith [hgt₁ k]
      exact not_tendsto_norm_atTop_of_mem_firstSolMap_of_le_mul hC.2.2 hψ hJ hA
        (fun k ↦ (hq_map (σ k)).1) hv_inf
        ⟨1, zero_lt_one, fun k ↦ by linarith [(hp_box (σ k)).2.2, hgt₁ k]⟩
    · rw [Filter.not_frequently] at hfreq
      obtain ⟨N, hN⟩ := hfreq.exists_forall_of_atTop
      have hgt₂ : ∀ k : ℕ, ((k + N + N₀ : ℕ) : ℝ) < ‖(qSeq (k + N)).2‖ := fun k ↦ by
        rcases hq_gt (k + N) with h1 | h2
        · exact absurd h1 (hN (k + N) (Nat.le_add_left N k))
        · exact h2
      have hz_inf : Tendsto (fun k ↦ ‖(qSeq (k + N)).2‖) atTop atTop := by
        rw [Filter.tendsto_atTop]; intro M
        obtain ⟨K, hK⟩ := exists_nat_gt M
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have h1 : (K : ℝ) ≤ ((k + N + N₀ : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hk.trans ((Nat.le_add_right k N).trans (Nat.le_add_right _ N₀)))
        linarith [hgt₂ k]
      exact not_tendsto_norm_atTop_of_mem_firstSolMap_of_le_mul hD.2.2 hθ hH hB
        (fun k ↦ by rw [← secondSolMap_eq_firstSolMap]; exact (hq_map (k + N)).2) hz_inf
        ⟨1, zero_lt_one, fun k ↦ by linarith [(hp_box (k + N)).2.1, hgt₂ k]⟩
  rcases hex_inv with ⟨n, hinv⟩
  let m₀ : ℝ := ((n + N₀ : ℕ) : ℝ)
  have hm₀_pos : 0 < m₀ := by dsimp [m₀, N₀]; exact_mod_cast Nat.succ_pos _
  have hm₀_ge : max ‖u₁‖ ‖w₁‖ ≤ m₀ := by
    calc max ‖u₁‖ ‖w₁‖ ≤ (Nat.ceil (max ‖u₁‖ ‖w₁‖) : ℝ) := Nat.le_ceil _
      _ ≤ m₀ := by dsimp [m₀, N₀]; exact_mod_cast (Nat.le_succ _).trans (Nat.le_add_left _ n)
  have hne : (coupledBallBox C D m₀).Nonempty :=
    ⟨(u₁, w₁), ⟨hu₁, hw₁⟩, (le_max_left _ _).trans hm₀_ge, (le_max_right _ _).trans hm₀_ge⟩
  refine ⟨m₀, hm₀_pos, hne, ?_, ?_, ?_, hinv⟩
  · rw [coupledBallBox_eq_inter_closedBall]; exact isBounded_closedBall.subset inter_subset_right
  · rw [coupledBallBox_eq_inter_closedBall]; exact (hC.2.1.prod hD.2.1).inter isClosed_closedBall
  · rw [coupledBallBox_eq_inter_closedBall]
    exact (hC.2.2.prod hD.2.2).inter (convex_closedBall 0 m₀)

/-- Sequential weak-weak graph closedness of `firstSolMap`: if `wSeq ⇀ w` in `E`, `vSeq ⇀ v` in `V`,
and `vSeq n ∈ firstSolMap C A J γ₁ δ₁ ψ h (wSeq n)` for every `n`, then
`v ∈ firstSolMap C A J γ₁ δ₁ ψ h w`. -/
theorem isSeqWeaklyWeaklyClosed_firstSolMap {C : Set V} {A : E → V → StrongDual ℝ V}
    {J : Z₁ → X → ℝ} {γ₁ : V →L[ℝ] X} {δ₁ : E →L[ℝ] Z₁} {ψ : V → EReal} {h : StrongDual ℝ V}
    (hC : IsClosedConvexNonempty C) (hγ₁ : IsCompactOperator γ₁) (hδ₁ : IsCompactOperator δ₁)
    (hψ : IsProperConvexLSCOn C ψ) (hJ : IsParamClarkeRegular J)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h) :
    IsSeqWeaklyWeaklyClosed (firstSolMap C A J γ₁ δ₁ ψ h) := by
  intro wSeq vSeq w v hmem hw hv
  have hvC : v ∈ C := hC.2.2.mem_of_tendsto_weak hC.2.1 (fun n ↦ (hmem n).1) hv
  have hδ₁_lim : Tendsto (fun n ↦ δ₁ (wSeq n)) atTop (𝓝 (δ₁ w)) :=
    tendsto_norm_of_tendsto_toWeakSpace_of_isCompactOperator hδ₁ hw
  have hγ₁_v_lim : Tendsto (fun n ↦ γ₁ (vSeq n)) atTop (𝓝 (γ₁ v)) :=
    tendsto_norm_of_tendsto_toWeakSpace_of_isCompactOperator hγ₁ hv
  have hh_lim : Tendsto (fun n ↦ h (vSeq n)) atTop (𝓝 (h v)) := by
    have heval : Continuous (fun u : WeakSpace ℝ V ↦ h ((toWeakSpace ℝ V).symm u)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ V).flip h
    simpa [Function.comp_def] using (heval.tendsto (toWeakSpace ℝ V v)).comp hv
  have hminty_dom : ∀ x ∈ effectiveDom ψ ∩ C,
      (h (x - v) : EReal) ≤
        ((A w x (x - v) +
          TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (x - v)) : ℝ) : EReal) +
          ψ x - ψ v := by
    intro x ⟨hx_dom, hxC⟩
    let Lx : ℝ := A w x (x - v) +
      TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (x - v)) - h (x - v) + (ψ x).toReal
    have hψ_le_eps : ∀ ε : ℝ, 0 < ε → ψ v ≤ ((Lx + ε : ℝ) : EReal) := fun ε hε ↦ by
      have hevA : ∀ᶠ n in atTop, A (wSeq n) x (x - vSeq n) < A w x (x - v) + ε / 3 := by
        have hltE : Filter.limsup (fun n ↦ ((A (wSeq n) x (x - vSeq n) : ℝ) : EReal)) atTop <
            ((A w x (x - v) + ε / 3 : ℝ) : EReal) :=
          (hA.2.2.1 wSeq vSeq w v x hw hv).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
        exact (Filter.eventually_lt_of_limsup_lt hltE).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
      have hγ₁_diff_lim : Tendsto (fun n ↦ γ₁ (x - vSeq n)) atTop (𝓝 (γ₁ (x - v))) := by
        have heq : (fun n ↦ γ₁ (x - vSeq n)) = fun n ↦ γ₁ x - γ₁ (vSeq n) :=
          funext fun n ↦ map_sub γ₁ x (vSeq n)
        rw [heq, map_sub γ₁ x v]
        exact tendsto_const_nhds.sub hγ₁_v_lim
      have hevJ : ∀ᶠ n in atTop,
          TauCeti.clarkeDirDeriv (J (δ₁ (wSeq n))) (γ₁ x) (γ₁ (x - vSeq n)) <
            TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (x - v)) + ε / 3 := by
        have hltJ : Filter.limsup
            (fun n ↦ (TauCeti.clarkeDirDeriv (J (δ₁ (wSeq n))) (γ₁ x) (γ₁ (x - vSeq n)) : EReal))
            atTop <
            ((TauCeti.clarkeDirDeriv (J (δ₁ w)) (γ₁ x) (γ₁ (x - v)) + ε / 3 : ℝ) : EReal) :=
          (limsup_clarkeDirDeriv_param_dir_le hJ (γ₁ x) hδ₁_lim hγ₁_diff_lim).trans_lt
            (EReal.coe_lt_coe_iff.mpr (by linarith))
        exact (Filter.eventually_lt_of_limsup_lt hltJ).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
      have hevh : ∀ᶠ n in atTop, -h (x - vSeq n) < -h (x - v) + ε / 3 := by
        have ht : Tendsto (fun n ↦ -h (x - vSeq n)) atTop (𝓝 (-h (x - v))) := by
          have heq : (fun n ↦ -h (x - vSeq n)) = fun n ↦ h (vSeq n) - h x :=
            funext fun n ↦ by rw [map_sub]; ring
          rw [heq, show -h (x - v) = h v - h x by rw [map_sub]; ring]
          exact hh_lim.sub tendsto_const_nhds
        exact ht.eventually (Iio_mem_nhds (by linarith))
      have hev_sub : ∀ᶠ n in atTop, ψ (vSeq n) ≤ ((Lx + ε : ℝ) : EReal) := by
        filter_upwards [hevA, hevJ, hevh] with n hnA hnJ hnh
        have hmn := ((mem_decoupledVHISolutionSet_iff_minty hC.2.2 (hJ.1 (δ₁ (wSeq n)))
          hψ.2.1 hψ.1 hψ.2.2.2 (hA.1 (wSeq n)) (hA.2.1 (wSeq n))).mp (hmem n)).2 x hxC
        have hle_n := (ereal_le_add_sub_iff_le_coe hψ.1 _ _ hx_dom).mp hmn
        refine hle_n.trans (EReal.coe_le_coe_iff.mpr ?_)
        dsimp [Lx]; linarith
      obtain ⟨N, hN⟩ := hev_sub.exists_forall_of_atTop
      let Sε : Set V := {u : V | ψ u ≤ ((Lx + ε : ℝ) : EReal)}
      have hSε_cl : IsClosed Sε :=
        hψ.isClosed_epigraph.preimage (continuous_id.prodMk continuous_const)
      have hSε_conv : Convex ℝ Sε := by
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        have hp : ψ (a • u₁ + b • u₂) ≤ ((a * (Lx + ε) + b * (Lx + ε) : ℝ) : EReal) :=
          hψ.2.1 (x := (u₁, Lx + ε)) (y := (u₂, Lx + ε)) hu₁ hu₂ ha hb hab
        rwa [← add_mul, hab, one_mul] at hp
      have hv_tail : Tendsto (fun k ↦ toWeakSpace ℝ V (vSeq (k + N))) atTop
          (𝓝 (toWeakSpace ℝ V v)) :=
        hv.comp (tendsto_add_atTop_nat N)
      exact hSε_conv.mem_of_tendsto_weak hSε_cl (fun k ↦ hN (k + N) (Nat.le_add_left N k)) hv_tail
    have hv_dom : v ∈ effectiveDom ψ :=
      (hψ_le_eps 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)
    have hv_le_Lx : ψ v ≤ (Lx : EReal) := by
      rw [← EReal.coe_toReal hv_dom.ne (hψ.1 v), EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := EReal.toReal_le_toReal (hψ_le_eps ε hε) (hψ.1 v) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at h1
    exact (ereal_le_add_sub_iff_le_coe hψ.1 _ _ hx_dom).mpr hv_le_Lx
  rcases hψ.2.2.2 with ⟨u₀, hu₀_dom, hu₀C⟩
  have hv_dom : v ∈ effectiveDom ψ :=
    mem_effectiveDom_of_ereal_le hψ.1 hu₀_dom (hminty_dom u₀ ⟨hu₀_dom, hu₀C⟩)
  change v ∈ decoupledVHISolutionSet C (A w) (J (δ₁ w)) γ₁ ψ h
  refine mem_decoupledVHISolutionSet_of_minty hC.2.2 (hJ.1 (δ₁ w)) hψ.2.1 hψ.1
    ⟨u₀, hu₀_dom, hu₀C⟩ (hA.1 w) hvC fun x hxC ↦ ?_
  rcases eq_or_ne (ψ x) ⊤ with hx_top | hx_fin
  · rw [hx_top, ← EReal.coe_toReal hv_dom.ne (hψ.1 v), EReal.coe_add_top, EReal.top_sub_coe]
    exact le_top
  exact hminty_dom x ⟨lt_top_iff_ne_top.mpr hx_fin, hxC⟩

/-- Sequential weak-weak graph closedness of `secondSolMap`. -/
theorem isSeqWeaklyWeaklyClosed_secondSolMap {D : Set E} {B : V → E → StrongDual ℝ E}
    {H : Z₂ → Y → ℝ} {γ₂ : E →L[ℝ] Y} {δ₂ : V →L[ℝ] Z₂} {θ : E → EReal} {l : StrongDual ℝ E}
    (hD : IsClosedConvexNonempty D) (hγ₂ : IsCompactOperator γ₂) (hδ₂ : IsCompactOperator δ₂)
    (hθ : IsProperConvexLSCOn D θ) (hH : IsParamClarkeRegular H)
    (hB : IsCoupledOperatorRegular B H γ₂ δ₂ θ l) :
    IsSeqWeaklyWeaklyClosed (secondSolMap D B H γ₂ δ₂ θ l) := by
  rw [secondSolMap_eq_firstSolMap]
  exact isSeqWeaklyWeaklyClosed_firstSolMap hD hγ₂ hδ₂ hθ hH hB

/-- Sequential weak-weak graph closedness of `coupledFixedPointMap` on `V × E`. -/
theorem isSeqWeaklyWeaklyClosed_coupledFixedPointMap {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hγ₁ : IsCompactOperator γ₁) (hγ₂ : IsCompactOperator γ₂)
    (hδ₁ : IsCompactOperator δ₁) (hδ₂ : IsCompactOperator δ₂)
    (hψ : IsProperConvexLSCOn C ψ) (hθ : IsProperConvexLSCOn D θ)
    (hJ : IsParamClarkeRegular J) (hH : IsParamClarkeRegular H)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h)
    (hB : IsCoupledOperatorRegular B H γ₂ δ₂ θ l) :
    IsSeqWeaklyWeaklyClosed
      (coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l) := by
  intro pSeq qSeq p q hmem hp hq
  rcases tendsto_toWeakSpace_prod_iff.mp hp with ⟨hp₁, hp₂⟩
  rcases tendsto_toWeakSpace_prod_iff.mp hq with ⟨hq₁, hq₂⟩
  exact ⟨isSeqWeaklyWeaklyClosed_firstSolMap hC hγ₁ hδ₁ hψ hJ hA
      (fun n ↦ (pSeq n).2) (fun n ↦ (qSeq n).1) p.2 q.1 (fun n ↦ (hmem n).1) hp₂ hq₁,
    isSeqWeaklyWeaklyClosed_secondSolMap hD hγ₂ hδ₂ hθ hH hB
      (fun n ↦ (pSeq n).1) (fun n ↦ (qSeq n).2) p.1 q.2 (fun n ↦ (hmem n).2) hp₁ hq₂⟩

/-- Weak-weak upper hemicontinuity of `coupledFixedPointMap` on any invariant norm-bounded,
norm-closed, convex subset `K ⊆ V × E`. -/
theorem upperHemicontinuousOn_weakSpace_coupledFixedPointMap
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hγ₁ : IsCompactOperator γ₁) (hγ₂ : IsCompactOperator γ₂)
    (hδ₁ : IsCompactOperator δ₁) (hδ₂ : IsCompactOperator δ₂)
    (hψ : IsProperConvexLSCOn C ψ) (hθ : IsProperConvexLSCOn D θ)
    (hJ : IsParamClarkeRegular J) (hH : IsParamClarkeRegular H)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h)
    (hB : IsCoupledOperatorRegular B H γ₂ δ₂ θ l)
    {K : Set (V × E)} (hK_bd : IsBounded K) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_inv : ∀ p ∈ K, coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l p ⊆ K) :
    UpperHemicontinuousOn
      (fun w : WeakSpace ℝ (V × E) ↦
        toWeakSpace ℝ (V × E) ''
          coupledFixedPointMap C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l
            ((toWeakSpace ℝ (V × E)).symm w))
      (toWeakSpace ℝ (V × E) '' K) := by
  have hVE := surjective_inclusionInDoubleDual_prod hV hE
  have hseq := isSeqWeaklyWeaklyClosed_coupledFixedPointMap
    hC hD hγ₁ hγ₂ hδ₁ hδ₂ hψ hθ hJ hH hA hB
  exact upperHemicontinuousOn_weakSpace_of_seq_closed_graph hVE hVE
    hK_bd hK_cl hK_conv hK_bd hK_inv fun x y x₀ y₀ _ hy hx_lim hy_lim ↦
      hseq x y x₀ y₀ hy hx_lim hy_lim

end StepsOneToFour

/-- **Main existence and weak compactness theorem for coupled variational-hemivariational
inequalities**: in reflexive real normed spaces `V` and `E`, under closed nonempty convex
constraints `C` and `D`, compact linear operators `γ₁, γ₂, δ₁, δ₂`, proper convex lower
semicontinuous potentials `ψ` and `θ`, parametric Clarke regularity of `J` and `H`, and coupled
operator regularity of `A` and `B`, the solution set `coupledVHISolSet` is nonempty and weakly
compact in `V × E`. -/
theorem coupledVHISolSet_nonempty_and_weaklyCompact {V E X Y Z₁ Z₂ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hγ₁ : IsCompactOperator γ₁) (hγ₂ : IsCompactOperator γ₂)
    (hδ₁ : IsCompactOperator δ₁) (hδ₂ : IsCompactOperator δ₂)
    (hψ : IsProperConvexLSCOn C ψ) (hθ : IsProperConvexLSCOn D θ)
    (hJ : IsParamClarkeRegular J) (hH : IsParamClarkeRegular H)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ ψ h)
    (hB : IsCoupledOperatorRegular B H γ₂ δ₂ θ l) :
    let S := coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ h l
    S.Nonempty ∧ IsCompact (toWeakSpace ℝ (V × E) '' S) := by
  intro S
  have hVE := surjective_inclusionInDoubleDual_prod hV hE
  obtain ⟨m₀, _, hbox_ne, hbox_bd, hbox_cl, hbox_conv, hbox_inv⟩ :=
    exists_invariant_coupledBallBox hC hD hψ hθ hJ hH hA hB
  have huhc := upperHemicontinuousOn_weakSpace_coupledFixedPointMap
    hV hE hC hD hγ₁ hγ₂ hδ₁ hδ₂ hψ hθ hJ hH hA hB hbox_bd hbox_cl hbox_conv hbox_inv
  have hval := coupledFixedPointMap_nonempty_bounded_closed_convex
    hV hE hC hD hψ hθ hJ hH hA hB
  obtain ⟨pStar, _, hp_fix⟩ := tychonoff_multivalued_fixedPoint hVE
    hbox_ne hbox_bd hbox_cl hbox_conv
    (fun p _ ↦ (hval p).1) (fun p _ ↦ (hval p).2) hbox_inv huhc
  have hS_ne : S.Nonempty := ⟨pStar, mem_coupledVHISolSet_iff_fixedPoint.mpr hp_fix⟩
  have hS_bd : IsBounded S := isBounded_coupledVHISolSet hC hD hψ hθ hJ hH hA hB
  have hseq := isSeqWeaklyWeaklyClosed_coupledFixedPointMap
    hC hD hγ₁ hγ₂ hδ₁ hδ₂ hψ hθ hJ hH hA hB
  have hS_wcpt : IsCompact (toWeakSpace ℝ (V × E) '' S) :=
    isCompact_toWeakSpace_of_isBounded_of_isWeakSeqClosed hVE hS_bd fun u p hu hp_lim ↦
      mem_coupledVHISolSet_iff_fixedPoint.mpr
        (hseq u u p p (fun n ↦ mem_coupledVHISolSet_iff_fixedPoint.mp (hu n)) hp_lim hp_lim)
  exact ⟨hS_ne, hS_wcpt⟩

end MainTheoremAnalysis

/-! ### 4. Specialization corollaries and nonsmooth coupled benchmark witness -/

section CorollariesAndBenchmark

/-- Existence and weak compactness of solutions for coupled variational-hemivariational
inequalities with unparameterized nonsmooth functionals `J' : X → ℝ` and `H' : Y → ℝ`. -/
theorem unparamCoupledVHISolSet_nonempty_and_weaklyCompact {V E X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J' : X → ℝ} {H' : Y → ℝ} {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hγ₁ : IsCompactOperator γ₁) (hγ₂ : IsCompactOperator γ₂)
    (hψ : IsProperConvexLSCOn C ψ) (hθ : IsProperConvexLSCOn D θ)
    (hJ' : IsUnparamClarkeRegular J') (hH' : IsUnparamClarkeRegular H')
    (hA' : IsUnparamCoupledOperatorRegular A J' γ₁ ψ h)
    (hB' : IsUnparamCoupledOperatorRegular B H' γ₂ θ l) :
    let S := unparamCoupledVHISolSet C D A B J' H' γ₁ γ₂ ψ θ h l
    S.Nonempty ∧ IsCompact (toWeakSpace ℝ (V × E) '' S) := by
  intro S
  change (coupledVHISolSet C D A B (fun (_ : ℝ) x ↦ J' x) (fun (_ : ℝ) y ↦ H' y)
      γ₁ γ₂ (0 : E →L[ℝ] ℝ) (0 : V →L[ℝ] ℝ) ψ θ h l).Nonempty ∧ _
  exact coupledVHISolSet_nonempty_and_weaklyCompact hV hE hC hD hγ₁ hγ₂
    isCompactOperator_zero isCompactOperator_zero hψ hθ
    (isParamClarkeRegular_of_isUnparamClarkeRegular hJ')
    (isParamClarkeRegular_of_isUnparamClarkeRegular hH')
    (isCoupledOperatorRegular_const_first_iff.mpr hA')
    (isCoupledOperatorRegular_const_first_iff.mpr hB')

/-- Existence and weak compactness of solutions for coupled hemivariational inequalities without
convex potentials (`ψ = 0`, `θ = 0`). -/
theorem coupledHemivariationalSolSet_nonempty_and_weaklyCompact {V E X Y Z₁ Z₂ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {J : Z₁ → X → ℝ} {H : Z₂ → Y → ℝ}
    {γ₁ : V →L[ℝ] X} {γ₂ : E →L[ℝ] Y} {δ₁ : E →L[ℝ] Z₁} {δ₂ : V →L[ℝ] Z₂}
    {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hγ₁ : IsCompactOperator γ₁) (hγ₂ : IsCompactOperator γ₂)
    (hδ₁ : IsCompactOperator δ₁) (hδ₂ : IsCompactOperator δ₂)
    (hJ : IsParamClarkeRegular J) (hH : IsParamClarkeRegular H)
    (hA : IsCoupledOperatorRegular A J γ₁ δ₁ 0 h)
    (hB : IsCoupledOperatorRegular B H γ₂ δ₂ 0 l) :
    let S := coupledHemivariationalSolSet C D A B J H γ₁ γ₂ δ₁ δ₂ h l
    S.Nonempty ∧ IsCompact (toWeakSpace ℝ (V × E) '' S) := by
  dsimp only
  rw [← coupledVHISolSet_zero_potentials_eq]
  exact coupledVHISolSet_nonempty_and_weaklyCompact hV hE hC hD hγ₁ hγ₂ hδ₁ hδ₂
    (isProperConvexLSCOn_zero hC.1) (isProperConvexLSCOn_zero hD.1) hJ hH hA hB

/-- Existence and weak compactness of solutions for coupled variational inequalities without
nonsmooth Clarke terms. -/
theorem coupledVariationalSolSet_nonempty_and_weaklyCompact {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set V} {D : Set E}
    {A : E → V → StrongDual ℝ V} {B : V → E → StrongDual ℝ E}
    {ψ : V → EReal} {θ : E → EReal} {h : StrongDual ℝ V} {l : StrongDual ℝ E}
    (hC : IsClosedConvexNonempty C) (hD : IsClosedConvexNonempty D)
    (hψ : IsProperConvexLSCOn C ψ) (hθ : IsProperConvexLSCOn D θ)
    (hA'' : IsVariationalCoupledOperatorRegular A ψ h)
    (hB'' : IsVariationalCoupledOperatorRegular B θ l) :
    let S := coupledVariationalSolSet C D A B ψ θ h l
    S.Nonempty ∧ IsCompact (toWeakSpace ℝ (V × E) '' S) := by
  dsimp only
  rw [← coupledVHISolSet_zero_nonsmooth_eq C D A B
    (0 : V →L[ℝ] ℝ) (0 : E →L[ℝ] ℝ) (0 : E →L[ℝ] ℝ) (0 : V →L[ℝ] ℝ) ψ θ h l]
  exact coupledVHISolSet_nonempty_and_weaklyCompact hV hE hC hD
    isCompactOperator_zero isCompactOperator_zero
    isCompactOperator_zero isCompactOperator_zero
    hψ hθ (isParamClarkeRegular_zero ℝ ℝ) (isParamClarkeRegular_zero ℝ ℝ)
    (isCoupledOperatorRegular_zero_nonsmooth_of_variational _ _ hA'')
    (isCoupledOperatorRegular_zero_nonsmooth_of_variational _ _ hB'')

private lemma monotone_clarkeSubdiff_abs {u v : ℝ} {ξ η : StrongDual ℝ ℝ}
    (hξ : ξ ∈ TauCeti.clarkeSubdiff (abs : ℝ → ℝ) u)
    (hη : η ∈ TauCeti.clarkeSubdiff (abs : ℝ → ℝ) v) :
    0 ≤ (η - ξ) (v - u) := by
  have hval : ∀ (x : ℝ) (ζ : StrongDual ℝ ℝ), ζ ∈ TauCeti.clarkeSubdiff (abs : ℝ → ℝ) x →
      (0 < x → ζ 1 = 1) ∧ (x < 0 → ζ 1 = -1) ∧ ζ 1 ∈ Icc (-1 : ℝ) 1 := by
    intro x ζ hζ
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hst : HasStrictFDerivAt (abs : ℝ → ℝ) (-ContinuousLinearMap.id ℝ ℝ) x :=
        (hasStrictFDerivAt_id x).neg.congr_of_eventuallyEq
          (Filter.Eventually.mono (Iio_mem_nhds hx_neg) fun _ hy ↦ (abs_of_neg hy).symm)
      rw [TauCeti.clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt hst, mem_singleton_iff] at hζ
      subst hζ
      exact ⟨fun h ↦ absurd h (not_lt_of_gt hx_neg), fun _ ↦ by simp, by simp⟩
    · rw [TauCeti.clarkeSubdiff_abs_zero] at hζ
      exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0), hζ⟩
    · have hst : HasStrictFDerivAt (abs : ℝ → ℝ) (ContinuousLinearMap.id ℝ ℝ) x :=
        (hasStrictFDerivAt_id x).congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioi_mem_nhds hx_pos) fun _ hy ↦ (abs_of_pos hy).symm)
      rw [TauCeti.clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt hst, mem_singleton_iff] at hζ
      subst hζ
      exact ⟨fun _ ↦ by simp, fun h ↦ absurd h (not_lt_of_gt hx_pos), by simp⟩
  have hξ_p := hval u ξ hξ
  have hη_p := hval v η hη
  have hlin : (η - ξ) (v - u) = (η 1 - ξ 1) * (v - u) := by
    calc (η - ξ) (v - u) = (η - ξ) ((v - u) • (1 : ℝ)) := by simp
      _ = (v - u) * (η 1 - ξ 1) := by rw [map_smul, sub_apply, smul_eq_mul]
      _ = (η 1 - ξ 1) * (v - u) := mul_comm _ _
  rw [hlin]
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos <;>
    rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · rw [hξ_p.2.1 hu_neg, hη_p.2.1 hv_neg]; ring_nf; exact le_rfl
  · rw [hξ_p.2.1 hu_neg]; nlinarith [hη_p.2.2.1]
  · rw [hξ_p.2.1 hu_neg, hη_p.1 hv_pos]; nlinarith
  · rw [hη_p.2.1 hv_neg]; nlinarith [hξ_p.2.2.1]
  · ring_nf; exact le_rfl
  · rw [hη_p.1 hv_pos]; nlinarith [hξ_p.2.2.2]
  · rw [hξ_p.1 hu_pos, hη_p.2.1 hv_neg]; nlinarith
  · rw [hξ_p.1 hu_pos]; nlinarith [hη_p.2.2.2]
  · rw [hξ_p.1 hu_pos, hη_p.1 hv_pos]; ring_nf; exact le_rfl

/-- End-to-end non-vacuity and nontriviality witness for
`coupledVHISolSet_nonempty_and_weaklyCompact`: a genuinely coupled, genuinely nonsmooth system on
`ℝ × ℝ` with `J _ x = |x|`, `H _ y = |y|`, `A w u = (2 * u + √|w|) • id`,
`B u w = (2 * w + √|u|) • id`, and coupled coercivity rate `r t s = 2 * t - √s - 1` satisfies
every hypothesis of `coupledVHISolSet_nonempty_and_weaklyCompact` and has a nonempty weakly compact
solution set. -/
theorem coupledVHISolSet_main_theorem_nonsmooth_benchmark :
    let C : Set ℝ := Set.Ici 0
    let D : Set ℝ := Set.Ici 0
    let A : ℝ → ℝ → StrongDual ℝ ℝ :=
      fun w u ↦ (2 * u + Real.sqrt |w|) • ContinuousLinearMap.id ℝ ℝ
    let B : ℝ → ℝ → StrongDual ℝ ℝ :=
      fun u w ↦ (2 * w + Real.sqrt |u|) • ContinuousLinearMap.id ℝ ℝ
    let J : ℝ → ℝ → ℝ := fun _ x ↦ |x|
    let H : ℝ → ℝ → ℝ := fun _ y ↦ |y|
    let γ₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let γ₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let δ₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let δ₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let ψ : ℝ → EReal := fun u ↦ (u : EReal)
    let θ : ℝ → EReal := fun w ↦ (w : EReal)
    IsCoupledOperatorRegular A J γ₁ δ₁ ψ 0 ∧
      (TauCeti.clarkeSubdiff (J 0) 0).Nontrivial ∧
      (coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ 0 0).Nonempty ∧
      IsCompact (toWeakSpace ℝ (ℝ × ℝ) ''
        coupledVHISolSet C D A B J H γ₁ γ₂ δ₁ δ₂ ψ θ 0 0) := by
  dsimp only
  let A : ℝ → ℝ → StrongDual ℝ ℝ :=
    fun w u ↦ (2 * u + Real.sqrt |w|) • ContinuousLinearMap.id ℝ ℝ
  let J : ℝ → ℝ → ℝ := fun _ x ↦ |x|
  let γ₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let ψ : ℝ → EReal := fun u ↦ (u : EReal)
  have hR : Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hcpt : IsCompactOperator γ₁ :=
    ⟨closedBall (0 : ℝ) 1, isCompact_closedBall 0 1, closedBall_mem_nhds 0 zero_lt_one⟩
  have hC : IsClosedConvexNonempty (Set.Ici (0 : ℝ)) :=
    ⟨⟨0, le_rfl⟩, isClosed_Ici, convex_Ici 0⟩
  have hψ : IsProperConvexLSCOn (Set.Ici (0 : ℝ)) ψ := by
    refine ⟨fun u ↦ EReal.coe_ne_bot u, ?_, continuous_coe_real_ereal.lowerSemicontinuous,
      ⟨0, EReal.coe_lt_top 0, le_rfl⟩⟩
    rw [convex_epigraph_iff_forall_combo_le (fun u ↦ EReal.coe_ne_bot u)]
    intro u v a b _ _ _
    simp [smul_eq_mul, EReal.coe_add, EReal.coe_mul]
  have hJ : IsParamClarkeRegular J := isParamClarkeRegular_const_abs ℝ
  have hA : IsCoupledOperatorRegular A J γ₁ γ₁ ψ 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w v u
      have hcont : Continuous (A w) := by dsimp [A]; fun_prop
      exact limsup_nhdsGT_dual_segment_le_of_continuous A w hcont u v
    · intro w
      refine isStablePsiPseudomonotone_of_monotone (fun u ↦ EReal.coe_ne_bot u) {0} ?_
      rintro u v _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩
      have hm : 0 ≤ (η - ξ) (v - u) := monotone_clarkeSubdiff_abs hξ hη
      have hlin : (A w v + η.comp γ₁ - (A w u + ξ.comp γ₁)) (v - u) =
          2 * (v - u) ^ 2 + (η - ξ) (v - u) := by
        dsimp [A, γ₁]
        simp only [ContinuousLinearMap.comp_id, sub_apply, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        ring
      rw [hlin]
      nlinarith [sq_nonneg (v - u)]
    · intro wSeq uSeq w u v hw hu
      have hw_r : Tendsto wSeq atTop (𝓝 w) :=
        tendsto_norm_of_tendsto_toWeakSpace_of_isCompactOperator hcpt hw
      have hu_r : Tendsto uSeq atTop (𝓝 u) :=
        tendsto_norm_of_tendsto_toWeakSpace_of_isCompactOperator hcpt hu
      have ht : Tendsto (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) atTop
          (𝓝 (A w v (v - u) : EReal)) := by
        refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
        have hcont : Continuous (fun p : ℝ × ℝ ↦ A p.1 v (v - p.2)) := by dsimp [A]; fun_prop
        exact (hcont.tendsto (w, u)).comp (hw_r.prodMk_nhds hu_r)
      exact le_of_eq ht.limsup_eq
    · refine ⟨2, two_pos, fun w u ↦ ?_⟩
      have hnorm : ‖A w u‖ = |2 * u + Real.sqrt (|w|)| := by
        dsimp [A]
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      have hsqrt_le : Real.sqrt (|w|) ≤ 1 + |w| := by
        have hsq : 0 ≤ (Real.sqrt (|w|) - 1) ^ 2 := sq_nonneg _
        have h2 : Real.sqrt (|w|) ^ 2 = |w| := Real.sq_sqrt (abs_nonneg w)
        nlinarith
      have h2u : |2 * u| = 2 * |u| := by rw [abs_mul, abs_of_pos two_pos]
      have hsw : |Real.sqrt (|w|)| = Real.sqrt (|w|) := abs_of_nonneg (Real.sqrt_nonneg _)
      rw [hnorm, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [abs_add_le (2 * u) (Real.sqrt (|w|)), h2u, hsw, hsqrt_le, abs_nonneg w]
    · refine ⟨fun t s ↦ 2 * t - 1 * Real.sqrt s - 1,
        isCoercivityRate_linear_sub_sqrt two_pos zero_le_one 1, fun w u ↦ ?_⟩
      have hlip : LipschitzWith 1 (abs : ℝ → ℝ) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub a b
      have hdir : TauCeti.clarkeDirDeriv (J (γ₁ w)) (γ₁ u) (-γ₁ u) ≤ |u| := by
        have habs := TauCeti.abs_clarkeDirDeriv_le_of_lipschitzOnWith (U := Set.univ)
          univ_mem hlip.lipschitzOnWith (-u) (x := u)
        simpa [J, γ₁, Real.norm_eq_abs] using (le_abs_self _).trans habs
      have hAuu : A w u u = 2 * |u| ^ 2 + Real.sqrt (|w|) * u := by
        dsimp [A]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, sq_abs]
        ring
      have hprod : -Real.sqrt (|w|) * |u| ≤ Real.sqrt (|w|) * u := by
        have habs : |Real.sqrt (|w|) * u| = Real.sqrt (|w|) * |u| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (|w|))]
        linarith [neg_abs_le (Real.sqrt (|w|) * u)]
      rw [hAuu, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith
  have hmain := coupledVHISolSet_nonempty_and_weaklyCompact hR hR hC hC hcpt hcpt hcpt hcpt
    hψ hψ hJ hJ hA hA
  exact ⟨hA, TauCeti.nontrivial_clarkeSubdiff_abs_zero, hmain.1, hmain.2⟩

end CorollariesAndBenchmark

end Papers.arxiv_2309_04597
