module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "A Direct Reduction from
   the Polynomial to the Adversary Method", arXiv:2301.10317, https://arxiv.org/abs/2301.10317.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10317.DeltaDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Adversary Construction and Second Proof of Theorem 1

Formalization of Section 4 (`sec:2sets`) of Aleksandrs Belovs, *"A Direct Reduction from the
Polynomial to the Adversary Method"* (`arXiv:2301.10317`): the Gram-preserving binding operator
`W : ℝ^Y → ℝ^X`, its projections `W_{≤ k}` and `W'_{≤ k}`, Claim 13 (`clm:WPrim`), the adversary
matrix `Γ = ∑_{k < m} W_{≤ k}` (`eqn:identicalGamma`), Proposition 14 (`prp:nuGammamu`), and the
second (adversary-method) proof of Theorem 1 (`thm:identically`). Also includes a compiling
counterexample documenting the upper summation-index typo (`∑_{k=0}^m` vs `∑_{k=0}^{m-1}`) in the
inline display at `main.tex:653-654`.

## Main definitions

* `Papers.arxiv_2301_10317.IsIndistinguishable`: two measures `μ, ν` agree on all partial
  assignments of weight at most `r` (`eqn:identically`).
* `Papers.arxiv_2301_10317.IsBindingOp`: characterization of the partial isometry
  `W : ℝ^κ →L[ℝ] ℝ^ι` sending `v^Y_α ↦ v^X_α` for `|α| ≤ kMax` and vanishing on `(Π^Y_{≤ kMax})ᗮ`.
* `Papers.arxiv_2301_10317.bindingLeOp`, `Papers.arxiv_2301_10317.bindingLeMat`,
  `Papers.arxiv_2301_10317.bindingLePrimOp`, `Papers.arxiv_2301_10317.bindingLePrimMat`:
  the operators `W_{≤ k}` and `W'_{≤ k}(j)` and their matrix representations.
* `Papers.arxiv_2301_10317.adversaryOpOf`, `Papers.arxiv_2301_10317.adversaryMatOf`,
  `Papers.arxiv_2301_10317.adversaryDiffOpOf`, `Papers.arxiv_2301_10317.adversaryDiffMatOf`:
  the adversary matrix `Γ = ∑_{k < m} W_{≤ k}` (`eqn:identicalGamma`) and its `Δ_j`-image
  `∑_{k < m} (W_{≤ k} - W'_{≤ k}(j))`.

## Main results

* `Papers.arxiv_2301_10317.two_mul_lt_of_disjoint_indistinguishable`: disjoint sets with
  `2m`-indistinguishable probability distributions automatically satisfy `2m < n`.
* `Papers.arxiv_2301_10317.exists_bindingOp`: existence of `W` from Lemma 2 (`lem:isometry`).
* `Papers.arxiv_2301_10317.deltaMaskBy_bindingLePrimMat_eq_zero`: Claim 13 (`clm:WPrim`),
  `Δ_j ∘ W'_{≤ k}(j) = 0`.
* `Papers.arxiv_2301_10317.adversaryMatOf_agreesOnDelta`,
  `Papers.arxiv_2301_10317.norm_deltaMaskBy_adversaryMatOf_le_two`, and
  `Papers.arxiv_2301_10317.norm_deltaMaskBy_adversaryMatOf_le_one_bool`: `Δ_j`-norm bounds.
* `Papers.arxiv_2301_10317.adversaryMatOf_mulVec_deltaVec`,
  `Papers.arxiv_2301_10317.inner_deltaVec_adversaryMatOf`, and
  `Papers.arxiv_2301_10317.norm_adversaryMatOf`: Proposition 14 (`prp:nuGammamu`),
  `‖Γ‖ = δ_μ* Γ δ_ν = m` and `Γ δ_ν = m δ_μ`.
* `Papers.arxiv_2301_10317.identically_query_lower_bound_via_adversary` and
  `Papers.arxiv_2301_10317.identically_query_lower_bound_via_adversary_bool`: Proof 2 of
  Theorem 1 (`thm:identically`).
* `Papers.arxiv_2301_10317.adversaryMat_agreesOnDelta_succ_counterexample`: counterexample to
  the `∑_{k=0}^m` upper-index typo at `main.tex:653-654`.
-/

public section

namespace Papers.arxiv_2301_10317

open Finset Matrix Cslib.Quantum
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

section Indistinguishability

variable {n : ℕ} {α : Type*}

/-- Two measures `μ` on `ι` and `ν` on `κ` are `r`-indistinguishable if they assign equal total
mass to every partial assignment of weight at most `r` (`eqn:identically`). -/
@[expose] def IsIndistinguishable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α)
    (μ : ι → ℝ) (ν : κ → ℝ) (r : ℕ) : Prop :=
  ∀ a : Assignment n α, a.weight ≤ r → probAgrees valX μ a = probAgrees valY ν a

/-- If `X, Y ⊆ [q]^n` are disjoint and admit `2m`-indistinguishable probability distributions,
then necessarily `2m < n` (and hence `m ≤ n`). -/
theorem two_mul_lt_of_disjoint_indistinguishable {m : ℕ}
    {X Y : Finset (Fin n → α)} (hdisj : Disjoint X Y)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsProbDist μ)
    (hind : IsIndistinguishable Subtype.val Subtype.val μ ν (2 * m)) :
    2 * m < n := by
  classical
  by_contra hge
  have hnle : n ≤ 2 * m := not_lt.mp hge
  have hex : ∃ x : X, 0 < μ x := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ x : X, μ x ≤ 0 := sum_nonpos fun x _ ↦ hall x
    linarith [hμ.2]
  obtain ⟨x₀, hx₀⟩ := hex
  let a : Assignment n α := Assignment.ofInput x₀.1
  have haw : a.weight ≤ 2 * m := by simpa [a] using hnle
  have heq := hind a haw
  have hX : probAgrees Subtype.val μ a = μ x₀ := by
    rw [probAgrees_eq_sum_ite, sum_eq_single x₀]
    · simp [a, Assignment.agrees_ofInput_iff]
    · intro x _ hxne
      have hval : x.1 ≠ x₀.1 := fun h ↦ hxne (Subtype.ext h)
      simp [a, Assignment.agrees_ofInput_iff, hval]
    · intro hmem; exact (hmem (mem_univ _)).elim
  have hY : probAgrees Subtype.val ν a = 0 := by
    rw [probAgrees_eq_sum_ite]
    refine sum_eq_zero fun y _ ↦ ?_
    have hval : y.1 ≠ x₀.1 := fun h ↦
      Finset.disjoint_left.mp hdisj x₀.2 (h ▸ y.2)
    simp [a, Assignment.agrees_ofInput_iff, hval]
  rw [hX, hY] at heq
  linarith

end Indistinguishability

section BindingConstruction

variable {n : ℕ} {α ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem clm_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {β : Type*} (s : Finset β)
    (f : β → E →L[ℝ] F) (v : E) :
    (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- A partial isometry `W : ℝ^κ →L[ℝ] ℝ^ι` binding `Π^Y_{≤ kMax}` onto `Π^X_{≤ kMax}`:
it maps `v^Y_α ↦ v^X_α` for every `|α| ≤ kMax`, preserves norms on `Π^Y_{≤ kMax}`, and vanishes
on `(Π^Y_{≤ kMax})ᗮ`. -/
@[expose] def IsBindingOp (valX : ι → Fin n → α) (valY : κ → Fin n → α)
    (μ : ι → ℝ) (ν : κ → ℝ) (kMax : ℕ)
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) : Prop :=
  (∀ a : Assignment n α, a.weight ≤ kMax → W (assignVec valY ν a) = assignVec valX μ a) ∧
    (∀ v ∈ piLeSubmodule valY ν kMax, ‖W v‖ = ‖v‖) ∧
    (∀ v ∈ (piLeSubmodule valY ν kMax)ᗮ, W v = 0)

/-- Existence of the binding operator `W` via Lemma 2 (`lem:isometry`) whenever `μ` and `ν` are
`2 * kMax`-indistinguishable and `kMax ≤ n`. -/
theorem exists_bindingOp [Finite α] (valX : ι → Fin n → α) (valY : κ → Fin n → α)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsMeasure μ) (hν : IsMeasure ν)
    {kMax : ℕ} (hkMax : kMax ≤ n)
    (hind : IsIndistinguishable valX valY μ ν (2 * kMax)) :
    ∃ W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι,
      IsBindingOp valX valY μ ν kMax W := by
  let A := {a : Assignment n α // a.weight ≤ kMax}
  let vY : A → EuclideanSpace ℝ κ := fun a ↦ assignVec valY ν a.1
  let vX : A → EuclideanSpace ℝ ι := fun a ↦ assignVec valX μ a.1
  have hgram : ∀ a b : A, inner ℝ (vY a) (vY b) = inner ℝ (vX a) (vX b) := by
    intro a b
    by_cases hcompat : a.1.Compatible b.1
    · rw [inner_assignVec_of_compatible valY hν hcompat,
        inner_assignVec_of_compatible valX hμ hcompat]
      have hw : (a.1.merge b.1).weight ≤ 2 * kMax := by
        have := Assignment.weight_merge_le a.1 b.1
        have := a.2
        have := b.2
        omega
      exact (hind (a.1.merge b.1) hw).symm
    · rw [inner_assignVec_of_not_compatible valY ν hcompat,
        inner_assignVec_of_not_compatible valX μ hcompat]
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_span_of_inner_eq vY vX hgram
  have hspanY : Submodule.span ℝ (Set.range vY) = piLeSubmodule valY ν kMax := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact assignVec_mem_piLeSubmodule_of_le valY ν a.2 hkMax
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, haw, rfl⟩
      exact Submodule.subset_span ⟨⟨a, haw.le⟩, rfl⟩
  let eqY : piLeSubmodule valY ν kMax ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range vY) :=
    LinearIsometryEquiv.ofEq _ _ hspanY.symm
  let W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    (Submodule.span ℝ (Set.range vX)).subtypeL.comp
      (T.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (eqY.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (piLeSubmodule valY ν kMax).orthogonalProjectionOnto))
  refine ⟨W, ?_, ?_, ?_⟩
  · intro a ha
    have hmem : assignVec valY ν a ∈ piLeSubmodule valY ν kMax :=
      assignVec_mem_piLeSubmodule_of_le valY ν ha hkMax
    have hproj : (piLeSubmodule valY ν kMax).orthogonalProjectionOnto (assignVec valY ν a) =
        ⟨assignVec valY ν a, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨assignVec valY ν a, hmem⟩
    have heqY : eqY ⟨assignVec valY ν a, hmem⟩ =
        ⟨vY ⟨a, ha⟩, Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩⟩ := rfl
    change (T (eqY ((piLeSubmodule valY ν kMax).orthogonalProjectionOnto (assignVec valY ν a))) :
      EuclideanSpace ℝ ι) = assignVec valX μ a
    rw [hproj, heqY]
    exact hT ⟨a, ha⟩
  · intro v hv
    have hproj : (piLeSubmodule valY ν kMax).orthogonalProjectionOnto v = ⟨v, hv⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩
    change ‖(T (eqY ((piLeSubmodule valY ν kMax).orthogonalProjectionOnto v)) :
      EuclideanSpace ℝ ι)‖ = ‖v‖
    rw [hproj]
    calc ‖(T (eqY ⟨v, hv⟩) : EuclideanSpace ℝ ι)‖
        = ‖T (eqY ⟨v, hv⟩)‖ := rfl
      _ = ‖eqY ⟨v, hv⟩‖ := T.norm_map _
      _ = ‖(⟨v, hv⟩ : piLeSubmodule valY ν kMax)‖ := eqY.norm_map _
      _ = ‖v‖ := rfl
  · intro v hv
    have hproj : (piLeSubmodule valY ν kMax).orthogonalProjectionOnto v = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hv
    simp [W, hproj]

/-- The restricted binding operator `W_{≤ k} = W ∘ Π^Y_{≤ k}`. -/
@[expose] noncomputable def bindingLeOp (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (k : ℕ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  W.comp (piLeProj valY ν k)

/-- Matrix representation of `W_{≤ k}`. -/
@[expose] noncomputable def bindingLeMat [DecidableEq κ]
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  Matrix.toEuclideanLin.symm (bindingLeOp W valY ν k).toLinearMap

/-- The coordinate-pinned binding operator `W'_{≤ k}(j) = W ∘ Π'^Y_{≤ k}(j)`. -/
@[expose] noncomputable def bindingLePrimOp (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (j : Fin n) (k : ℕ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  W.comp (piLePrimProj valY ν j k)

/-- Matrix representation of `W'_{≤ k}(j)`. -/
@[expose] noncomputable def bindingLePrimMat [DecidableEq κ]
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (j : Fin n) (k : ℕ) : Matrix ι κ ℝ :=
  Matrix.toEuclideanLin.symm (bindingLePrimOp W valY ν j k).toLinearMap

/-- The adversary operator `Γ = ∑_{k = 0}^{m - 1} W_{≤ k} = W ∘ (∑_{k = 0}^{m - 1} Π^Y_{≤ k})`
(`eqn:identicalGamma`). -/
@[expose] noncomputable def adversaryOpOf (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (m : ℕ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ k ∈ range m, bindingLeOp W valY ν k

/-- Matrix representation of the adversary operator `Γ = ∑_{k < m} W_{≤ k}`. -/
@[expose] noncomputable def adversaryMatOf [DecidableEq κ]
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (m : ℕ) : Matrix ι κ ℝ :=
  ∑ k ∈ range m, bindingLeMat W valY ν k

/-- The `Δ_j`-equivalent difference operator `∑_{k = 0}^{m - 1} (W_{≤ k} - W'_{≤ k}(j))`. -/
@[expose] noncomputable def adversaryDiffOpOf (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (j : Fin n) (m : ℕ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ k ∈ range m, (bindingLeOp W valY ν k - bindingLePrimOp W valY ν j k)

/-- Matrix representation of `adversaryDiffOpOf`. -/
@[expose] noncomputable def adversaryDiffMatOf [DecidableEq κ]
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (j : Fin n) (m : ℕ) : Matrix ι κ ℝ :=
  ∑ k ∈ range m, (bindingLeMat W valY ν k - bindingLePrimMat W valY ν j k)

omit [Fintype ι] in
theorem toEuclideanLin_bindingLeMat [DecidableEq κ]
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (k : ℕ) :
    Matrix.toEuclideanLin (bindingLeMat W valY ν k) = (bindingLeOp W valY ν k).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

omit [Fintype ι] in
theorem toEuclideanLin_bindingLePrimMat [DecidableEq κ]
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (j : Fin n) (k : ℕ) :
    Matrix.toEuclideanLin (bindingLePrimMat W valY ν j k) =
      (bindingLePrimOp W valY ν j k).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem adversaryOpOf_eq_comp (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (m : ℕ) :
    adversaryOpOf W valY ν m = W.comp (standardAdvOp valY ν m) := by
  ext v
  simp only [adversaryOpOf, bindingLeOp, standardAdvOp_eq_sum, clm_sum_apply,
    ContinuousLinearMap.comp_apply, map_sum]

theorem adversaryDiffOpOf_eq_comp (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (j : Fin n) (m : ℕ) :
    adversaryDiffOpOf W valY ν j m = W.comp (standardDiffOp valY ν j m) := by
  ext v
  simp only [adversaryDiffOpOf, bindingLeOp, bindingLePrimOp, standardDiffOp_eq_sum,
    clm_sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
    map_sum, map_sub]

theorem toEuclideanLin_adversaryMatOf [DecidableEq κ]
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (m : ℕ) :
    Matrix.toEuclideanLin (adversaryMatOf W valY ν m) =
      (adversaryOpOf W valY ν m).toLinearMap := by
  apply LinearMap.ext
  intro v
  simp only [adversaryMatOf, adversaryOpOf, map_sum, LinearMap.sum_apply,
    toEuclideanLin_bindingLeMat, ContinuousLinearMap.coe_coe, clm_sum_apply]

theorem toEuclideanLin_adversaryDiffMatOf [DecidableEq κ]
    (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (valY : κ → Fin n → α) (ν : κ → ℝ) (j : Fin n) (m : ℕ) :
    Matrix.toEuclideanLin (adversaryDiffMatOf W valY ν j m) =
      (adversaryDiffOpOf W valY ν j m).toLinearMap := by
  apply LinearMap.ext
  intro v
  simp only [adversaryDiffMatOf, adversaryDiffOpOf, map_sum, map_sub, LinearMap.sum_apply,
    LinearMap.sub_apply, toEuclideanLin_bindingLeMat, toEuclideanLin_bindingLePrimMat,
    ContinuousLinearMap.coe_coe, clm_sum_apply, sub_apply]

/-! ### Claim 13 (`clm:WPrim`) and `Δ_j` bounds -/

/-- **Claim 13 (`clm:WPrim`)**: for `k ≤ kMax`, `Δ_j ∘ W'_{≤ k}(j) = 0`. -/
theorem deltaMaskBy_bindingLePrimMat_eq_zero [DecidableEq κ] [DecidableEq α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    {kMax k : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hk : k ≤ kMax) (j : Fin n) :
    deltaMaskBy valX valY j (bindingLePrimMat W valY ν j k) = 0 := by
  ext x y
  simp only [deltaMaskBy_apply, Matrix.zero_apply]
  split_ifs with hxy
  · have hentry : bindingLePrimMat W valY ν j k x y =
        (W (piLePrimProj valY ν j k (EuclideanSpace.single y 1))).ofLp x := by
      have hlin := congrArg (fun L ↦ (L (EuclideanSpace.single y 1)).ofLp x)
        (toEuclideanLin_bindingLePrimMat W valY ν j k)
      simpa [bindingLePrimOp, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct,
        PiLp.ofLp_single, Pi.single_apply] using hlin
    rw [hentry, piLePrimProj_single_eq_fiber]
    have hmemY : (piLePrimFiberSubmodule valY ν j k (valY y j)).starProjection
        (EuclideanSpace.single y 1) ∈ piLePrimFiberSubmodule valY ν j k (valY y j) :=
      Submodule.starProjection_apply_mem _ _
    have hmemX : ∀ u ∈ piLePrimFiberSubmodule valY ν j k (valY y j),
        W u ∈ piLePrimFiberSubmodule valX μ j k (valY y j) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, haw, haj, rfl⟩ := hw
        rw [hW.1 a (haw.le.trans hk)]
        exact Submodule.subset_span ⟨a, haw, haj, rfl⟩
      | zero => simp
      | add u₁ u₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c u₁ _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ c h₁
    exact piLePrimFiberSubmodule_coord_eq_zero valX μ j k (valY y j) (hmemX _ hmemY) hxy
  · rfl

/-- `Γ ↦^{Δ_j} ∑_{k = 0}^{m - 1} (W_{≤ k} - W'_{≤ k}(j))` whenever `m ≤ kMax + 1`. -/
theorem adversaryMatOf_agreesOnDelta [DecidableEq κ] [DecidableEq α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hm : m ≤ kMax + 1) (j : Fin n) :
    AgreesOnDeltaBy valX valY j (adversaryMatOf W valY ν m)
      (adversaryDiffMatOf W valY ν j m) := by
  rw [agreesOnDeltaBy_iff]
  have hsub : adversaryMatOf W valY ν m - adversaryDiffMatOf W valY ν j m =
      ∑ k ∈ range m, bindingLePrimMat W valY ν j k := by
    rw [adversaryMatOf, adversaryDiffMatOf, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ by abel
  rw [hsub]
  ext x y
  simp only [deltaMaskBy_apply, Matrix.sum_apply, Matrix.zero_apply]
  split_ifs with hxy
  · refine sum_eq_zero fun k hk ↦ ?_
    have hkk : k ≤ kMax := by have := mem_range.mp hk; omega
    have h0 := congrFun (congrFun (deltaMaskBy_bindingLePrimMat_eq_zero hW hkk j) x) y
    simpa [deltaMaskBy_apply, hxy] using h0
  · rfl

theorem norm_adversaryDiffMatOf_eq [DecidableEq κ] [Finite α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hkMax : kMax ≤ n) (hm : m ≤ kMax + 1) (j : Fin n) :
    ‖adversaryDiffMatOf W valY ν j m‖ = ‖standardDiffMat valY ν j m‖ := by
  have hL : ‖adversaryDiffMatOf W valY ν j m‖ = ‖adversaryDiffOpOf W valY ν j m‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_adversaryDiffMatOf]
    rfl
  have hR : ‖standardDiffMat valY ν j m‖ = ‖standardDiffOp valY ν j m‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_standardDiffMat]
    rfl
  rw [hL, hR]
  have hvec : ∀ v : EuclideanSpace ℝ κ,
      ‖adversaryDiffOpOf W valY ν j m v‖ = ‖standardDiffOp valY ν j m v‖ := by
    intro v
    rw [adversaryDiffOpOf_eq_comp, ContinuousLinearMap.comp_apply]
    refine hW.2.1 _ ?_
    rw [standardDiffOp_eq_sum, clm_sum_apply]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hkk : k ≤ kMax := by have := mem_range.mp hk; omega
    have hle : piLeSubmodule valY ν k ≤ piLeSubmodule valY ν kMax :=
      piLeSubmodule_mono_le valY ν hkk hkMax
    exact hle (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
      (piLePrimSubmodule_le_piLeSubmodule valY ν j k (Submodule.starProjection_apply_mem _ _)))
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [hvec v]
    exact (standardDiffOp valY ν j m).le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [← hvec v]
    exact (adversaryDiffOpOf W valY ν j m).le_opNorm v

theorem norm_adversaryDiffMatOf_le_one [DecidableEq κ] [Finite α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hkMax : kMax ≤ n) (hm : m ≤ kMax + 1) (j : Fin n) :
    ‖adversaryDiffMatOf W valY ν j m‖ ≤ 1 := by
  rw [norm_adversaryDiffMatOf_eq hW hkMax hm j]
  have hR : ‖standardDiffMat valY ν j m‖ = ‖standardDiffOp valY ν j m‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_standardDiffMat]
    rfl
  rw [hR]
  exact norm_standardDiffOp_le_one valY ν j (by omega)

/-- General-alphabet `Δ_j` norm bound: `‖Γ ∘ Δ_j‖ ≤ 2` (`prp:trick` + `clm:standard`). -/
theorem norm_deltaMaskBy_adversaryMatOf_le_two [DecidableEq κ] [Finite α]
    [DecidableEq α] {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hkMax : kMax ≤ n) (hm : m ≤ kMax + 1) (j : Fin n) :
    ‖deltaMaskBy valX valY j (adversaryMatOf W valY ν m)‖ ≤ 2 := by
  have h1 := norm_deltaMaskBy_le_two_mul (adversaryMatOf_agreesOnDelta hW hm j)
  have h2 := norm_adversaryDiffMatOf_le_one hW hkMax hm j
  linarith

/-- Boolean-alphabet `Δ_j` norm bound: `‖Γ ∘ Δ_j‖ ≤ 1` (`prp:trick` + `clm:standard`). -/
theorem norm_deltaMaskBy_adversaryMatOf_le_one_bool [DecidableEq κ]
    {valX : ι → Fin n → Bool} {valY : κ → Fin n → Bool} {μ : ι → ℝ} {ν : κ → ℝ}
    {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hkMax : kMax ≤ n) (hm : m ≤ kMax + 1) (j : Fin n) :
    ‖deltaMaskBy valX valY j (adversaryMatOf W valY ν m)‖ ≤ 1 :=
  (norm_deltaMaskBy_le_of_bool (adversaryMatOf_agreesOnDelta hW hm j)).trans
    (norm_adversaryDiffMatOf_le_one hW hkMax hm j)

/-! ### Proposition 14 (`prp:nuGammamu`) -/

/-- Action of `Γ` on `δ_ν`: `Γ δ_ν = m δ_μ`. -/
theorem adversaryMatOf_mulVec_deltaVec [DecidableEq κ] [Finite α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hkMax : kMax ≤ n) (hm : m ≤ kMax + 1) :
    Matrix.toEuclideanLin (adversaryMatOf W valY ν m) (deltaVec ν) = (m : ℝ) • deltaVec μ := by
  rw [toEuclideanLin_adversaryMatOf]
  change adversaryOpOf W valY ν m (deltaVec ν) = (m : ℝ) • deltaVec μ
  rw [adversaryOpOf_eq_comp, ContinuousLinearMap.comp_apply,
    standardAdvOp_apply_deltaVec valY ν (by omega), map_smul]
  have hW0 : W (deltaVec ν) = deltaVec μ := by
    rw [← assignVec_empty valY ν, ← assignVec_empty valX μ]
    exact hW.1 Assignment.empty (by simp)
  rw [hW0]

/-- **Proposition 14 (`prp:nuGammamu`), bilinear evaluation**: `δ_μ* Γ δ_ν = m`. -/
theorem inner_deltaVec_adversaryMatOf [DecidableEq κ] [Finite α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : IsProbDist μ) {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hkMax : kMax ≤ n) (hm : m ≤ kMax + 1) :
    inner ℝ (deltaVec μ) (Matrix.toEuclideanLin (adversaryMatOf W valY ν m) (deltaVec ν)) = m := by
  rw [adversaryMatOf_mulVec_deltaVec hW hkMax hm, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_deltaVec_sq hμ.1, hμ.2, mul_one]

/-- **Proposition 14 (`prp:nuGammamu`), operator norm**: `‖Γ‖ = m`. -/
theorem norm_adversaryMatOf [DecidableEq κ] [Finite α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    (hν : IsProbDist ν) {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hkMax : kMax ≤ n) (hm : m ≤ kMax + 1) :
    ‖adversaryMatOf W valY ν m‖ = m := by
  have hL : ‖adversaryMatOf W valY ν m‖ = ‖adversaryOpOf W valY ν m‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_adversaryMatOf]
    rfl
  have hR : ‖standardAdvMat valY ν m‖ = ‖standardAdvOp valY ν m‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_standardAdvMat]
    rfl
  have hvec : ∀ v : EuclideanSpace ℝ κ,
      ‖adversaryOpOf W valY ν m v‖ = ‖standardAdvOp valY ν m v‖ := by
    intro v
    rw [adversaryOpOf_eq_comp, ContinuousLinearMap.comp_apply]
    refine hW.2.1 _ ?_
    rw [standardAdvOp_eq_sum, clm_sum_apply]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hkk : k ≤ kMax := by have := mem_range.mp hk; omega
    exact piLeSubmodule_mono_le valY ν hkk hkMax (Submodule.starProjection_apply_mem _ _)
  have heq : ‖adversaryOpOf W valY ν m‖ = ‖standardAdvOp valY ν m‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [hvec v]
      exact (standardAdvOp valY ν m).le_opNorm v
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [← hvec v]
      exact (adversaryOpOf W valY ν m).le_opNorm v
  have hpos : ∃ y : κ, 0 < ν y := by
    by_contra hall
    push Not at hall
    have : ∑ y : κ, ν y ≤ 0 := sum_nonpos fun y _ ↦ hall y
    linarith [hν.2]
  rw [hL, heq, ← hR]
  exact norm_standardAdvMat valY hpos (by omega)

/-- **Proposition 14 (`prp:nuGammamu`)**, combined statement:
`‖Γ‖ = m`, `δ_μ* Γ δ_ν = m`, and `Γ δ_ν = m δ_μ`. -/
theorem adversaryMatOf_norm_and_singular_vectors [DecidableEq κ] [Finite α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {kMax m : ℕ} {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hW : IsBindingOp valX valY μ ν kMax W) (hkMax : kMax ≤ n) (hm : m ≤ kMax + 1) :
    ‖adversaryMatOf W valY ν m‖ = m ∧
      inner ℝ (deltaVec μ) (Matrix.toEuclideanLin (adversaryMatOf W valY ν m) (deltaVec ν)) = m ∧
      Matrix.toEuclideanLin (adversaryMatOf W valY ν m) (deltaVec ν) = (m : ℝ) • deltaVec μ :=
  ⟨norm_adversaryMatOf hν hW hkMax hm,
    inner_deltaVec_adversaryMatOf hμ hW hkMax hm,
    adversaryMatOf_mulVec_deltaVec hW hkMax hm⟩

end BindingConstruction

/-! ### Proof 2 of Theorem 1 (`thm:identically`) via the Adversary Method -/

/-- **Theorem 1 (`thm:identically`), Proof 2 (adversary method, general alphabet `[q]^n`)**:
if `X, Y ⊆ [q]^n` are disjoint and admit probability distributions `μ` on `X` and `ν` on `Y`
agreeing on every partial assignment of weight at most `2m`, then any `T`-query quantum
value-query algorithm distinguishing `X` from `Y` with error `ε ≤ 1 / 2` satisfies
`(1 - 2 √(ε (1 - ε))) m ≤ 4 T`. -/
theorem identically_query_lower_bound_via_adversary {n m : ℕ} {α V W : Type*}
    [Finite α] [Fintype V] [Fintype W]
    {X Y : Finset (Fin n → α)} (hdisj : Disjoint X Y)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hind : IsIndistinguishable Subtype.val Subtype.val μ ν (2 * m))
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × V × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (hX : ∀ x ∈ X, 1 - ε ≤ measureProb (runValue step U ψ₀ x T) S_acc)
    (hY : ∀ y ∈ Y, measureProb (runValue step U ψ₀ y T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * m ≤ 4 * T := by
  classical
  have h2m : 2 * m < n := two_mul_lt_of_disjoint_indistinguishable hdisj hμ hind
  have hmn : m ≤ n := by omega
  obtain ⟨Wop, hW⟩ := exists_bindingOp Subtype.val Subtype.val hμ.1 hν.1 hmn hind
  set Γ := adversaryMatOf Wop Subtype.val ν m
  have hnorm : ‖Γ‖ = m := norm_adversaryMatOf hν hW hmn (Nat.le_succ m)
  have hmax : maxDeltaNormBy Subtype.val Subtype.val Γ ≤ 2 :=
    (maxDeltaNormBy_le_iff zero_le_two).mpr fun j ↦
      norm_deltaMaskBy_adversaryMatOf_le_two hW hmn (Nat.le_succ m) j
  have hadv := general_adversary_bound Γ step U hψ₀ T S_acc hε0 hε hX hY
  rw [hnorm] at hadv
  have hT0 : (0 : ℝ) ≤ 2 * T := by positivity
  calc (1 - 2 * √(ε * (1 - ε))) * m
      ≤ 2 * T * maxDeltaNormBy Subtype.val Subtype.val Γ := hadv
    _ ≤ 2 * T * 2 := mul_le_mul_of_nonneg_left hmax hT0
    _ = 4 * T := by ring

/-- **Theorem 1 (`thm:identically`), Proof 2 (Boolean specialization)**: for `X, Y ⊆ {0, 1}^n`
and the standard phase-oracle model `Cslib.Quantum.run`, `(1 - 2 √(ε (1 - ε))) m ≤ 2 T`. -/
theorem identically_query_lower_bound_via_adversary_bool {n m : ℕ} {W : Type*} [Fintype W]
    {X Y : Finset (Fin n → Bool)} (hdisj : Disjoint X Y)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hind : IsIndistinguishable Subtype.val Subtype.val μ ν (2 * m))
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W)
    {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (hX : ∀ x ∈ X, 1 - ε ≤ measureProb (run U ψ₀ x T) S_acc)
    (hY : ∀ y ∈ Y, measureProb (run U ψ₀ y T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * m ≤ 2 * T := by
  have h2m : 2 * m < n := two_mul_lt_of_disjoint_indistinguishable hdisj hμ hind
  have hmn : m ≤ n := by omega
  obtain ⟨Wop, hW⟩ := exists_bindingOp Subtype.val Subtype.val hμ.1 hν.1 hmn hind
  set Γ := adversaryMatOf Wop Subtype.val ν m
  have hnorm : ‖Γ‖ = m := norm_adversaryMatOf hν hW hmn (Nat.le_succ m)
  have hmax : maxDeltaNormBy Subtype.val Subtype.val Γ ≤ 1 :=
    (maxDeltaNormBy_le_iff zero_le_one).mpr fun j ↦
      norm_deltaMaskBy_adversaryMatOf_le_one_bool hW hmn (Nat.le_succ m) j
  have hadv := general_adversary_bound Γ phaseStep U hψ₀ T S_acc hε0 hε
    (fun x hx ↦ by simpa only [runValue_phaseStep] using hX x hx)
    (fun y hy ↦ by simpa only [runValue_phaseStep] using hY y hy)
  rw [hnorm] at hadv
  have hT0 : (0 : ℝ) ≤ 2 * T := by positivity
  calc (1 - 2 * √(ε * (1 - ε))) * m
      ≤ 2 * T * maxDeltaNormBy Subtype.val Subtype.val Γ := hadv
    _ ≤ 2 * T * 1 := mul_le_mul_of_nonneg_left hmax hT0
    _ = 2 * T := by ring

/-! ### Formalization note counterexample for the upper-index typo at `main.tex:653-654` -/

/-- **Formalization note counterexample (`main.tex:653-654`)**: in Section 4, the inline display
`Γ ↦^{Δ_1} ∑_{k = 0}^m (W_{≤ k} - W'_{≤ k})` sums up to `k = m` instead of `k = m - 1`. On
disjoint `X, Y ⊆ {0, 1}^3` (even and odd parity strings) with uniform distributions `μ, ν` and
`m = 1`, `μ` and `ν` are `2m`-indistinguishable, yet `Γ = W_{≤ 0}` does NOT satisfy
`Γ ↦^{Δ_0} ∑_{k = 0}^1 (W_{≤ k} - W'_{≤ k}(0))` for any binding operator `W`. -/
theorem adversaryMat_agreesOnDelta_succ_counterexample :
    ∃ (X Y : Finset (Fin 3 → Bool)) (μ : X → ℝ) (ν : Y → ℝ),
      Disjoint X Y ∧ IsProbDist μ ∧ IsProbDist ν ∧
      IsIndistinguishable Subtype.val Subtype.val μ ν 2 ∧
      ∀ W : EuclideanSpace ℝ Y →L[ℝ] EuclideanSpace ℝ X,
        IsBindingOp Subtype.val Subtype.val μ ν 1 W →
        ¬ AgreesOnDeltaBy Subtype.val Subtype.val (0 : Fin 3)
          (adversaryMatOf W Subtype.val ν 1) (adversaryDiffMatOf W Subtype.val ν 0 2) := by
  let isEven (x : Fin 3 → Bool) : Bool := !(xor (xor (x 0) (x 1)) (x 2))
  let X : Finset (Fin 3 → Bool) := univ.filter fun x ↦ isEven x = true
  let Y : Finset (Fin 3 → Bool) := univ.filter fun x ↦ isEven x = false
  let μ : X → ℝ := fun _ ↦ 1 / 4
  let ν : Y → ℝ := fun _ ↦ 1 / 4
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    rw [h1] at h2; cases h2
  have hcardX : X.card = 4 := by decide
  have hcardY : Y.card = 4 := by decide
  have hμ : IsProbDist μ := by
    refine ⟨fun _ ↦ by norm_num [μ], ?_⟩
    simp [μ, hcardX]
  have hν : IsProbDist ν := by
    refine ⟨fun _ ↦ by norm_num [ν], ?_⟩
    simp [ν, hcardY]
  have hind : IsIndistinguishable Subtype.val Subtype.val μ ν 2 := by
    intro a ha
    rw [probAgrees_eq_sum_ite, probAgrees_eq_sum_ite]
    simp only [μ, ν]
    have hcnt : ∀ (b : Bool),
        ((univ.filter fun x : Fin 3 → Bool ↦ isEven x = b ∧ a.Agrees x).card : ℕ) =
          if a.weight = 0 then 4 else if a.weight = 1 then 2 else 1 := by
      have haw_cases : a.weight = 0 ∨ a.weight = 1 ∨ a.weight = 2 := by omega
      intro b
      -- Direct finite check by `decide` via generalizing `a` with `a.weight ≤ 2`.
      revert a ha b
      decide
    have hXsum : (∑ x : X, if a.Agrees x.1 then (1 / 4 : ℝ) else 0) =
        ((univ.filter fun x : Fin 3 → Bool ↦ isEven x = true ∧ a.Agrees x).card : ℝ) * (1 / 4) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      have hcard_eq : (univ.filter fun x : X ↦ a.Agrees x.1).card =
          (univ.filter fun x : Fin 3 → Bool ↦ isEven x = true ∧ a.Agrees x).card := by
        refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ?_)
        · obtain ⟨-, hag⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.2).2, hag⟩
        · obtain ⟨-, hev, hag⟩ := mem_filter.mp hx
          exact ⟨⟨x, mem_filter.mpr ⟨mem_univ _, hev⟩⟩, mem_filter.mpr ⟨mem_univ _, hag⟩, rfl⟩
      exact_mod_cast hcard_eq
    have hYsum : (∑ y : Y, if a.Agrees y.1 then (1 / 4 : ℝ) else 0) =
        ((univ.filter fun x : Fin 3 → Bool ↦
          isEven x = false ∧ a.Agrees x).card : ℝ) * (1 / 4) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      have hcard_eq : (univ.filter fun y : Y ↦ a.Agrees y.1).card =
          (univ.filter fun x : Fin 3 → Bool ↦ isEven x = false ∧ a.Agrees x).card := by
        refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ?_)
        · obtain ⟨-, hag⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp y.2).2, hag⟩
        · obtain ⟨-, hev, hag⟩ := mem_filter.mp hy
          exact ⟨⟨y, mem_filter.mpr ⟨mem_univ _, hev⟩⟩, mem_filter.mpr ⟨mem_univ _, hag⟩, rfl⟩
      exact_mod_cast hcard_eq
    rw [hXsum, hYsum, hcnt true, hcnt false]
  refine ⟨X, Y, μ, ν, hdisj, hμ, hν, hind, fun W hW hag ↦ ?_⟩
  -- Subtracting `adversaryMatOf W 1 - adversaryDiffMatOf W 0 2` gives `W'_{≤0} + W'_{≤1} - W_{≤1}`.
  have hmask0 : deltaMaskBy Subtype.val Subtype.val (0 : Fin 3) (bindingLeMat W Subtype.val ν 1) =
      0 := by
    have hdiff_eq : adversaryMatOf W Subtype.val ν 1 - adversaryDiffMatOf W Subtype.val ν 0 2 =
        bindingLePrimMat W Subtype.val ν 0 0 + bindingLePrimMat W Subtype.val ν 0 1 -
          bindingLeMat W Subtype.val ν 1 := by
      simp only [adversaryMatOf, adversaryDiffMatOf, sum_range_succ, sum_range_zero, zero_add]
      abel
    rw [agreesOnDeltaBy_iff, hdiff_eq, deltaMaskBy_sub, deltaMaskBy_add,
      deltaMaskBy_bindingLePrimMat_eq_zero hW (Nat.zero_le 1) 0,
      deltaMaskBy_bindingLePrimMat_eq_zero hW le_rfl 0, add_zero, zero_sub, neg_eq_zero] at hag
    exact hag
  let a10 : Assignment 3 Bool := fun i ↦ if i = 1 then some false else none
  let a11 : Assignment 3 Bool := fun i ↦ if i = 1 then some true else none
  let a20 : Assignment 3 Bool := fun i ↦ if i = 2 then some false else none
  let a21 : Assignment 3 Bool := fun i ↦ if i = 2 then some true else none
  have hw10 : a10.weight = 1 := by decide
  have hw11 : a11.weight = 1 := by decide
  have hw20 : a20.weight = 1 := by decide
  have hw21 : a21.weight = 1 := by decide
  let vY : EuclideanSpace ℝ Y :=
    (assignVec Subtype.val ν a10 - assignVec Subtype.val ν a11) +
      (assignVec Subtype.val ν a20 - assignVec Subtype.val ν a21)
  have hvY_mem : vY ∈ piLeSubmodule Subtype.val ν 1 := by
    refine Submodule.add_mem _
      (Submodule.sub_mem _ (assignVec_mem_piLeSubmodule _ _ hw10)
        (assignVec_mem_piLeSubmodule _ _ hw11))
      (Submodule.sub_mem _ (assignVec_mem_piLeSubmodule _ _ hw20)
        (assignVec_mem_piLeSubmodule _ _ hw21))
  have hsingle_agrees : ∀ (k : Fin 3) (c : Bool) (z : Fin 3 → Bool),
      z k = c → Assignment.Agrees (fun i : Fin 3 ↦ if i = k then some c else none) z := by
    intro k c z hz i b hib
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, Option.some.injEq] at hib
      exact hz.trans hib
    · simp [hik] at hib
  have hvY_supp : ∀ y : Y, y.1 0 = false → vY.ofLp y = 0 := by
    intro y hy0
    have hy_ev : isEven y.1 = false := (mem_filter.mp y.2).2
    have hvals : (y.1 1 = false ∧ y.1 2 = true) ∨ (y.1 1 = true ∧ y.1 2 = false) := by
      cases h1 : y.1 1 <;> cases h2 : y.1 2 <;> simp [isEven, hy0, h1, h2] at hy_ev ⊢
    classical
    simp only [vY, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, assignVec_apply]
    rcases hvals with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha10 : a10.Agrees y.1 := hsingle_agrees 1 false y.1 h1
      have ha11 : ¬ a11.Agrees y.1 := fun h ↦ by
        have := h 1 true (by simp [a11]); rw [h1] at this; cases this
      have ha20 : ¬ a20.Agrees y.1 := fun h ↦ by
        have := h 2 false (by simp [a20]); rw [h2] at this; cases this
      have ha21 : a21.Agrees y.1 := hsingle_agrees 2 true y.1 h2
      simp [ha10, ha11, ha20, ha21]
    · have ha10 : ¬ a10.Agrees y.1 := fun h ↦ by
        have := h 1 false (by simp [a10]); rw [h1] at this; cases this
      have ha11 : a11.Agrees y.1 := hsingle_agrees 1 true y.1 h1
      have ha20 : a20.Agrees y.1 := hsingle_agrees 2 false y.1 h2
      have ha21 : ¬ a21.Agrees y.1 := fun h ↦ by
        have := h 2 true (by simp [a21]); rw [h2] at this; cases this
      simp [ha10, ha11, ha20, ha21]
  let x0 : X := ⟨fun _ ↦ false, by decide⟩
  have hzero_at_x0 :
      (Matrix.toEuclideanLin (bindingLeMat W Subtype.val ν 1) vY).ofLp x0 = 0 := by
    simp only [toEuclideanLin_apply_ofLp]
    refine sum_eq_zero fun y _ ↦ ?_
    by_cases hy0 : y.1 0 = false
    · rw [hvY_supp y hy0, mul_zero]
    · have hne : x0.1 0 ≠ y.1 0 := fun h ↦ hy0 h.symm
      have hm := congrFun (congrFun hmask0 x0) y
      simp only [deltaMaskBy_apply, hne, ne_eq, not_false_eq_true, ↓reduceIte,
        Matrix.zero_apply] at hm
      rw [hm, zero_mul]
  have hval_at_x0 :
      (Matrix.toEuclideanLin (bindingLeMat W Subtype.val ν 1) vY).ofLp x0 = 1 := by
    rw [toEuclideanLin_bindingLeMat]
    change (W (piLeProj Subtype.val ν 1 vY)).ofLp x0 = 1
    rw [piLeProj_apply_of_mem _ _ hvY_mem]
    simp only [vY, map_add, map_sub, hW.1 a10 hw10.le, hW.1 a11 hw11.le, hW.1 a20 hw20.le,
      hW.1 a21 hw21.le, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
    classical
    simp only [assignVec_apply]
    have ha10 : a10.Agrees x0.1 := hsingle_agrees 1 false x0.1 rfl
    have ha11 : ¬ a11.Agrees x0.1 := fun h ↦ by
      have := h 1 true (by simp [a11]); simp [x0] at this
    have ha20 : a20.Agrees x0.1 := hsingle_agrees 2 false x0.1 rfl
    have ha21 : ¬ a21.Agrees x0.1 := fun h ↦ by
      have := h 2 true (by simp [a21]); simp [x0] at this
    simp only [ha10, ha11, ha20, ha21, ↓reduceIte, sub_zero, μ]
    have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

end Papers.arxiv_2301_10317
