module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v1),
https://arxiv.org/abs/2306.04084v1. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_04084.FenchelDuality

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Strong Duality, Attainment, and KKT Primal Recovery (`arXiv:2306.04084v1`)

This module completes Section 3.1 of Naoki Marumo, Takeru Matsuda, and Yuto Miyatake,
*Modelling the discretization error of initial value problems using the Wishart distribution*
(`arXiv:2306.04084v1`, `arxiv_v2.tex`, lines 398–436):

1. **Riesz representation on arc-indexed symmetric matrices**: identifies
   `StrongDual ℝ (G.arcSet → Matrix.SymmFrobenius (Fin p))` with arc families
   `Y : G.arcSet → Matrix.SymmFrobenius (Fin p)` via `arcStrongDualOfSymm` and
   `exists_arcStrongDualOfSymm_eq`.
2. **Exact Fenchel conjugate derivation ( → ,
   equations `(5)` → `(6)`)**: computes the Fenchel conjugates of `dagPrimalG` and `dagPrimalF`
   (`fenchelConjugate_dagPrimalG_eq`, `fenchelConjugate_dagPrimalF_eq`), proves that the
   Fenchel–Rockafellar dual objective agrees with `-dagDualPenaltyEReal` on positive-semidefinite
   arc families (`fenchelDualObj_eq_dagDualPenaltyEReal`) and equals `⊥` otherwise, and equates
   `TauCeti.fenchelDualVal` with the extended-real supremum of `dagDualObj` over
   `dagDualFeasible` (`fenchelDualVal_eq_iSup_dagDualObj`).
3. **Primal attainment & uniqueness (, equation `(4)`)**: establishes
   existence and uniqueness of the global primal minimizer `QHat`
   (`existsUnique_isMinOn_dagPrimalObj`) by compactness of the bounded Loewner-monotone precision
   slice `[0, Γ⁻¹]` and lower semicontinuity of `dagPrecisionObj`.
4. **Slater/Rockafellar strong duality and dual attainment (, eq. `(6)`)**:
   combines `existsUnique_isMinOn_dagPrimalObj`, `hasFenchelQualification_dagPrimal`, and
   `TauCeti.exists_fenchelDual_attainment` to prove zero duality gap
   (`strongDuality_dagPrimal_dagDual`) and existence of a dual maximizer `YHat`
   (`exists_isMaxOn_dagDualObj`).
5. **KKT necessity and exact primal recovery (equation `(7)`)**: characterizes equality in weak
   duality by the KKT stationarity and complementary slackness conditions
   (`dagDualObj_eq_dagPrimalObj_iff_kkt`, `dagDualObj_eq_dagPrimalObj_iff_kkt_stationarity`,
   `dagPrimalRecovery_eq_iff_stationarity`) and proves that `dagPrimalRecovery G Γ k S YHat`
   recovers the unique primal minimizer from any dual maximizer `YHat`
   (`dagPrimalRecovery_isMinOn_of_isMaxOn_dagDualObj`,
   `dagPrimalRecovery_eq_of_isMaxOn_of_isMinOn`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

* **Riesz representation**: `arcStrongDualOfSymm`, `arcStrongDualOfSymm_def`,
  `arcStrongDualOfSymm_apply`, `arcStrongDualOfSymm_injective`, `exists_arcStrongDualOfSymm_eq`.
* **Conjugate derivation**: `fenchelConjugate_dagPrimalG_of_posSemidef`,
  `fenchelConjugate_dagPrimalG_of_not_posSemidef`, `fenchelConjugate_dagPrimalG_eq`,
  `fenchelConjugate_dagPrimalF_eq`, `fenchelDualObj_eq_dagDualPenaltyEReal`,
  `fenchelDualObj_eq_bot_of_not_posSemidef`, `fenchelDualVal_eq_iSup_dagDualObj`.
* **Primal & dual attainment and strong duality**: `existsUnique_isMinOn_dagPrimalObj`,
  `fenchelPrimalVal_dagPrimalF_dagPrimalG_eq_min`, `strongDuality_dagPrimal_dagDual`,
  `exists_isMaxOn_dagDualObj`.
* **KKT necessity & primal recovery**: `dagDualObj_eq_dagPrimalObj_iff_kkt`,
  `dagDualObj_eq_dagPrimalObj_iff_kkt_stationarity`, `dagPrimalRecovery_eq_iff_stationarity`,
  `dagDualObj_eq_dagPrimalObj_of_isMaxOn_of_isMinOn`,
  `dagPrimalRecovery_isMinOn_of_isMaxOn_dagDualObj`, `dagPrimalRecovery_eq_of_isMaxOn_of_isMinOn`.

## Source correspondence

* `arxiv_v2.tex` (`arXiv:2306.04084v1`, Section 3 & 3.1):
  * Lines 349–363 (, equation `(4)`): `existsUnique_isMinOn_dagPrimalObj`.
  * Lines 367–417 (, eq. `(5)`, and , eq. `(6)`):
    `arcStrongDualOfSymm`, `exists_arcStrongDualOfSymm_eq`, `fenchelConjugate_dagPrimalG_eq`,
    `fenchelConjugate_dagPrimalF_eq`, `fenchelDualObj_eq_dagDualPenaltyEReal`,
    `fenchelDualVal_eq_iSup_dagDualObj`, `strongDuality_dagPrimal_dagDual`,
    `exists_isMaxOn_dagDualObj`.
  * Lines 419–435 (KKT condition and equation `(7)`): `dagDualObj_eq_dagPrimalObj_iff_kkt`,
    `dagDualObj_eq_dagPrimalObj_iff_kkt_stationarity`, `dagPrimalRecovery_eq_iff_stationarity`,
    `dagPrimalRecovery_isMinOn_of_isMaxOn_dagDualObj`,
    `dagPrimalRecovery_eq_of_isMaxOn_of_isMinOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open Finset Function Filter Set Topology
open scoped MatrixOrder

/-! ### 1. Riesz Representation on Arc-Indexed Symmetric Matrices -/

section RieszRepresentation

private lemma continuous_finset_sum_local {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuous linear functional on `G.arcSet → Matrix.SymmFrobenius (Fin p)` induced by an
arc-indexed family of symmetric matrices `Y` via negated Frobenius inner product
`y ↦ -∑ e, inner ℝ (Y e) (y e)`. -/
def arcStrongDualOfSymm {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Y : G.arcSet → Matrix.SymmFrobenius (Fin p)) :
    StrongDual ℝ (G.arcSet → Matrix.SymmFrobenius (Fin p)) where
  toFun y := -∑ e : G.arcSet, inner ℝ (Y e) (y e)
  map_add' y₁ y₂ := by
    simp_rw [Pi.add_apply, inner_add_right, Finset.sum_add_distrib, neg_add]
  map_smul' c y := by
    simp only [Pi.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul,
      ← Finset.mul_sum, neg_mul_eq_mul_neg]
  cont := by
    refine Continuous.neg (continuous_finset_sum_local Finset.univ fun e _ ↦ ?_)
    exact continuous_const.inner (continuous_apply e)

/-- Definitional function coercion of `arcStrongDualOfSymm`. -/
theorem arcStrongDualOfSymm_def {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Y : G.arcSet → Matrix.SymmFrobenius (Fin p)) :
    (arcStrongDualOfSymm G Y : (G.arcSet → Matrix.SymmFrobenius (Fin p)) → ℝ) =
      fun y ↦ -∑ e : G.arcSet, inner ℝ (Y e) (y e) :=
  (rfl)

/-- Pointwise evaluation of `arcStrongDualOfSymm`. -/
@[simp]
theorem arcStrongDualOfSymm_apply {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Y : G.arcSet → Matrix.SymmFrobenius (Fin p))
    (y : G.arcSet → Matrix.SymmFrobenius (Fin p)) :
    arcStrongDualOfSymm G Y y = -∑ e : G.arcSet, inner ℝ (Y e) (y e) :=
  (rfl)

/-- Injectivity of `arcStrongDualOfSymm` on `G.arcSet → Matrix.SymmFrobenius (Fin p)`. -/
theorem arcStrongDualOfSymm_injective {p n : ℕ} (G : Digraph (Fin (n + 1))) :
    Function.Injective (arcStrongDualOfSymm (p := p) G) := by
  classical
  intro Y₁ Y₂ h
  funext e
  have heq : ∀ x : Matrix.SymmFrobenius (Fin p),
      inner ℝ (Y₁ e - Y₂ e) x = 0 := fun x ↦ by
    have h0 := DFunLike.congr_fun h (Pi.single e x)
    simp only [arcStrongDualOfSymm_apply] at h0
    have h1 : ∑ e' : G.arcSet,
        inner ℝ (Y₁ e') ((Pi.single e x : G.arcSet → Matrix.SymmFrobenius (Fin p)) e') =
        inner ℝ (Y₁ e) x := by
      rw [Finset.sum_eq_single e (fun e' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun hmem ↦ (hmem (Finset.mem_univ e)).elim), Pi.single_eq_same]
    have h2 : ∑ e' : G.arcSet,
        inner ℝ (Y₂ e') ((Pi.single e x : G.arcSet → Matrix.SymmFrobenius (Fin p)) e') =
        inner ℝ (Y₂ e) x := by
      rw [Finset.sum_eq_single e (fun e' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun hmem ↦ (hmem (Finset.mem_univ e)).elim), Pi.single_eq_same]
    rw [h1, h2] at h0
    rw [inner_sub_left]
    linarith
  have hnorm : inner ℝ (Y₁ e - Y₂ e) (Y₁ e - Y₂ e) = 0 := heq (Y₁ e - Y₂ e)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hnorm
  exact sub_eq_zero.mp hnorm

private def arcSingleCLM {p n : ℕ} (G : Digraph (Fin (n + 1))) [DecidableEq G.arcSet]
    (e : G.arcSet) :
    Matrix.SymmFrobenius (Fin p) →L[ℝ] (G.arcSet → Matrix.SymmFrobenius (Fin p)) where
  toLinearMap := LinearMap.single ℝ (fun _ : G.arcSet ↦ Matrix.SymmFrobenius (Fin p)) e
  cont := by
    rw [continuous_pi_iff]
    intro e'
    change Continuous fun x : Matrix.SymmFrobenius (Fin p) ↦
      (LinearMap.single ℝ (fun _ : G.arcSet ↦ Matrix.SymmFrobenius (Fin p)) e x) e'
    simp only [LinearMap.single_apply]
    by_cases h : e' = e
    · subst h
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simp only [Pi.single_apply, h, ↓reduceIte]
      exact continuous_const

/-- **Riesz representation on arc-indexed symmetric matrices**: every continuous linear functional
`yStar : StrongDual ℝ (G.arcSet → Matrix.SymmFrobenius (Fin p))` is represented as
`arcStrongDualOfSymm G Y` for some `Y : G.arcSet → Matrix.SymmFrobenius (Fin p)`. -/
theorem exists_arcStrongDualOfSymm_eq {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (yStar : StrongDual ℝ (G.arcSet → Matrix.SymmFrobenius (Fin p))) :
    ∃ Y : G.arcSet → Matrix.SymmFrobenius (Fin p), yStar = arcStrongDualOfSymm G Y := by
  classical
  let φ : G.arcSet → StrongDual ℝ (Matrix.SymmFrobenius (Fin p)) :=
    fun e ↦ yStar.comp (arcSingleCLM G e)
  let Y : G.arcSet → Matrix.SymmFrobenius (Fin p) :=
    fun e ↦ -(InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin p))).symm (φ e)
  refine ⟨Y, ContinuousLinearMap.ext fun y ↦ ?_⟩
  rw [arcStrongDualOfSymm_apply]
  have hterm : ∀ e : G.arcSet, -inner ℝ (Y e) (y e) = yStar (Pi.single e (y e)) := fun e ↦ by
    dsimp only [Y]
    rw [inner_neg_left, neg_neg, InnerProductSpace.toDual_symm_apply]
    have hsingle : arcSingleCLM G e (y e) = Pi.single e (y e) := by
      funext e'
      simp [arcSingleCLM, LinearMap.single_apply, Pi.single_apply]
    simp only [φ, ContinuousLinearMap.comp_apply, hsingle]
  calc yStar y
      = yStar (∑ e : G.arcSet, Pi.single e (y e)) := by
          congr 1; exact (Finset.univ_sum_single y).symm
    _ = ∑ e : G.arcSet, yStar (Pi.single e (y e)) := map_sum yStar _ _
    _ = ∑ e : G.arcSet, -inner ℝ (Y e) (y e) := Finset.sum_congr rfl fun e _ ↦ (hterm e).symm
    _ = -∑ e : G.arcSet, inner ℝ (Y e) (y e) := by rw [Finset.sum_neg_distrib]

end RieszRepresentation

/-! ### 2. Exact Fenchel Conjugate Derivation ( → ) -/

section ConjugateCalculation

private lemma sum_ereal_ne_bot_and_lt_top_iff {α : Type*} (s : Finset α) (f : α → EReal)
    (hne : ∀ x ∈ s, f x ≠ ⊥) :
    (∑ x ∈ s, f x ≠ ⊥) ∧ ((∑ x ∈ s, f x < ⊤) ↔ ∀ x ∈ s, f x < ⊤) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have ha : f a ≠ ⊥ := hne a (Finset.mem_insert_self a t)
    have ht : ∀ x ∈ t, f x ≠ ⊥ := fun x hx ↦ hne x (Finset.mem_insert_of_mem hx)
    obtain ⟨hsum_ne, hsum_lt⟩ := ih ht
    rw [Finset.sum_insert hat]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨ha, hsum_ne⟩, ?_⟩
    rw [lt_top_iff_ne_top, EReal.add_ne_top_iff_ne_top₂ ha hsum_ne,
      ← lt_top_iff_ne_top, ← lt_top_iff_ne_top, hsum_lt, Finset.forall_mem_insert]

private lemma sum_ereal_eq_top_of_mem_eq_top {α : Type*} (s : Finset α) (f : α → EReal)
    (hne : ∀ x ∈ s, f x ≠ ⊥) {a : α} (ha : a ∈ s) (htop : f a = ⊤) :
    ∑ x ∈ s, f x = ⊤ := by
  by_contra hne_top
  have hlt : ∑ x ∈ s, f x < ⊤ := lt_top_iff_ne_top.mpr hne_top
  have ha_lt := (sum_ereal_ne_bot_and_lt_top_iff s f hne).2.mp hlt a ha
  exact ha_lt.ne htop

private lemma arcStrongDualOfSymm_sub_shift {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ_sym : Γ⁻¹.IsSymm)
    (Y y : G.arcSet → Matrix.SymmFrobenius (Fin p)) :
    arcStrongDualOfSymm G Y y =
      -(∑ e : G.arcSet,
          ((Y e).toMatrix * ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹)).trace) +
        ∑ e : G.arcSet, (digraphIncidence G 0 e • (Y e).toMatrix * Γ⁻¹).trace := by
  let Γinv := Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_sym
  rw [arcStrongDualOfSymm_apply]
  have hterm : ∀ e : G.arcSet,
      inner ℝ (Y e) (y e) =
        ((Y e).toMatrix * ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹)).trace -
          (digraphIncidence G 0 e • (Y e).toMatrix * Γ⁻¹).trace := fun e ↦ by
    have heq : y e = (y e + digraphIncidence G 0 e • Γinv) - digraphIncidence G 0 e • Γinv := by
      abel
    conv_lhs => rw [heq]
    rw [inner_sub_right, inner_smul_right, Matrix.SymmFrobenius.inner_eq_trace_mul,
      Matrix.SymmFrobenius.inner_eq_trace_mul, map_add, map_smul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm]

/-- Exact Fenchel conjugate of `dagPrimalG G Γ` when every arc matrix `(Y e).toMatrix` is
positive semidefinite. -/
theorem fenchelConjugate_dagPrimalG_of_posSemidef {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Y : G.arcSet → Matrix.SymmFrobenius (Fin p)}
    (hY : ∀ e : G.arcSet, (Y e).toMatrix.PosSemidef) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalG G Γ)
        (arcStrongDualOfSymm G Y) =
      ((∑ e : G.arcSet, (digraphIncidence G 0 e • (Y e).toMatrix * Γ⁻¹).trace : ℝ) : EReal) := by
  have hΓ_sym : Γ⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΓ.inv.isHermitian
  let Γinv := Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_sym
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun y ↦ ?_) ?_
  · rw [TauCeti.strongDualPairing_apply]
    by_cases hpsd : ∀ e : G.arcSet,
        ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹).PosSemidef
    · have hG0 : dagPrimalG G Γ y = 0 := by
        rw [dagPrimalG_def]
        exact Finset.sum_eq_zero fun e _ ↦ psdIndicatorEReal_of_posSemidef (hpsd e)
      rw [hG0, sub_zero, EReal.coe_le_coe_iff, arcStrongDualOfSymm_sub_shift G hΓ_sym Y y]
      have hnonneg : 0 ≤ ∑ e : G.arcSet,
          ((Y e).toMatrix * ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹)).trace :=
        Finset.sum_nonneg fun e _ ↦ (hY e).trace_mul_nonneg (hpsd e)
      linarith
    · push Not at hpsd
      obtain ⟨e₀, he₀⟩ := hpsd
      have hGtop : dagPrimalG G Γ y = ⊤ := by
        rw [dagPrimalG_def]
        exact sum_ereal_eq_top_of_mem_eq_top Finset.univ _
          (fun _ _ ↦ psdIndicatorEReal_ne_bot _) (Finset.mem_univ e₀)
          (psdIndicatorEReal_of_not_posSemidef he₀)
      rw [hGtop, EReal.sub_top]
      exact bot_le
  · let y₀ : G.arcSet → Matrix.SymmFrobenius (Fin p) := fun e ↦ -(digraphIncidence G 0 e • Γinv)
    have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (dagPrimalG G Γ) y₀ (arcStrongDualOfSymm G Y)
    have hG0 : dagPrimalG G Γ y₀ = 0 := by
      rw [dagPrimalG_def]
      refine Finset.sum_eq_zero fun e _ ↦ psdIndicatorEReal_of_posSemidef ?_
      have hz : (y₀ e).toMatrix + digraphIncidence G 0 e • Γ⁻¹ = 0 := by
        simp [y₀, Γinv]
      rw [hz]
      exact Matrix.PosSemidef.zero
    have hval : arcStrongDualOfSymm G Y y₀ =
        ∑ e : G.arcSet, (digraphIncidence G 0 e • (Y e).toMatrix * Γ⁻¹).trace := by
      rw [arcStrongDualOfSymm_sub_shift G hΓ_sym Y y₀]
      have hz : ∀ e : G.arcSet, (y₀ e).toMatrix + digraphIncidence G 0 e • Γ⁻¹ = 0 := fun e ↦ by
        simp [y₀, Γinv]
      simp [hz]
    rw [TauCeti.strongDualPairing_apply, hG0, sub_zero, hval] at hle
    exact hle

/-- Exact Fenchel conjugate of `dagPrimalG G Γ` when some arc matrix `(Y e).toMatrix` is not
positive semidefinite (evaluates to `⊤`). -/
theorem fenchelConjugate_dagPrimalG_of_not_posSemidef {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Y : G.arcSet → Matrix.SymmFrobenius (Fin p)}
    (hY : ¬ ∀ e : G.arcSet, (Y e).toMatrix.PosSemidef) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalG G Γ)
        (arcStrongDualOfSymm G Y) = ⊤ := by
  classical
  have hΓ_sym : Γ⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΓ.inv.isHermitian
  let Γinv := Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_sym
  push Not at hY
  obtain ⟨e₀, he₀⟩ := hY
  have hneg : ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.PosSemidef ∧ ((Y e₀).toMatrix * B).trace < 0 := by
    have hiff := (Y e₀).isSymm_toMatrix.posSemidef_iff_forall_trace_mul_nonneg
    by_contra hnot
    push Not at hnot
    exact he₀ (hiff.mpr hnot)
  obtain ⟨B, hB_psd, hB_lt⟩ := hneg
  have hB_sym : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB_psd.isHermitian
  let Bsymm := Matrix.SymmFrobenius.ofIsSymm B hB_sym
  rw [eq_top_iff, ← EReal.ge_of_forall_gt_iff_ge]
  intro M _
  let c : ℝ := -((Y e₀).toMatrix * B).trace
  have hc_pos : 0 < c := neg_pos.mpr hB_lt
  let C₀ : ℝ := ∑ e : G.arcSet, (digraphIncidence G 0 e • (Y e).toMatrix * Γ⁻¹).trace
  let t : ℝ := max 0 ((M - C₀) / c)
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  let y : G.arcSet → Matrix.SymmFrobenius (Fin p) :=
    fun e ↦ (if e = e₀ then t • Bsymm else 0) - digraphIncidence G 0 e • Γinv
  have hG0 : dagPrimalG G Γ y = 0 := by
    rw [dagPrimalG_def]
    refine Finset.sum_eq_zero fun e _ ↦ psdIndicatorEReal_of_posSemidef ?_
    have hy : (y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹ =
        if e = e₀ then t • B else 0 := by
      by_cases he : e = e₀ <;> simp [y, he, Bsymm, Γinv]
    rw [hy]
    split_ifs
    · exact hB_psd.smul ht_nonneg
    · exact Matrix.PosSemidef.zero
  have hval : arcStrongDualOfSymm G Y y = t * c + C₀ := by
    rw [arcStrongDualOfSymm_sub_shift G hΓ_sym Y y]
    have hy : ∀ e : G.arcSet,
        ((Y e).toMatrix * ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹)).trace =
          if e = e₀ then -(t * c) else 0 := fun e ↦ by
      by_cases he : e = e₀
      · subst he
        simp [y, Bsymm, Γinv, c, Matrix.trace_smul, smul_eq_mul]
      · simp [y, he, Γinv]
    simp [hy, C₀]
  have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
    (dagPrimalG G Γ) y (arcStrongDualOfSymm G Y)
  rw [TauCeti.strongDualPairing_apply, hG0, sub_zero, hval] at hle
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hle
  have ht_ge : (M - C₀) / c ≤ t := le_max_right _ _
  have hmul : M - C₀ ≤ t * c := by
    calc M - C₀ = ((M - C₀) / c) * c := by field_simp
      _ ≤ t * c := mul_le_mul_of_nonneg_right ht_ge hc_pos.le
  linarith

/-- Complete characterization of the Fenchel conjugate of `dagPrimalG G Γ` at
`arcStrongDualOfSymm G Y`. -/
theorem fenchelConjugate_dagPrimalG_eq {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (Y : G.arcSet → Matrix.SymmFrobenius (Fin p))
    [Decidable (∀ e : G.arcSet, (Y e).toMatrix.PosSemidef)] :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalG G Γ)
        (arcStrongDualOfSymm G Y) =
      if ∀ e : G.arcSet, (Y e).toMatrix.PosSemidef then
        ((∑ e : G.arcSet, (digraphIncidence G 0 e • (Y e).toMatrix * Γ⁻¹).trace : ℝ) : EReal)
      else ⊤ := by
  split_ifs with hY
  · exact fenchelConjugate_dagPrimalG_of_posSemidef G hΓ hY
  · exact fenchelConjugate_dagPrimalG_of_not_posSemidef G hΓ hY

private lemma neg_arcStrongDual_comp_dagIncidenceCLM_apply {p n : ℕ}
    (G : Digraph (Fin (n + 1))) (Y : G.arcSet → Matrix.SymmFrobenius (Fin p))
    (x : Fin n → Matrix.SymmFrobenius (Fin p)) :
    (-(arcStrongDualOfSymm G Y).comp (dagIncidenceCLM G)) x =
      ∑ i : Fin n,
        ((∑ e : G.arcSet, digraphIncidence G i.succ e • (Y e).toMatrix) *
          (x i).toMatrix).trace := by
  rw [neg_apply, ContinuousLinearMap.comp_apply, arcStrongDualOfSymm_apply, neg_neg]
  have h1 : ∀ e : G.arcSet,
      inner ℝ (Y e) (dagIncidenceCLM G x e) =
        ∑ i : Fin n, digraphIncidence G i.succ e * ((Y e).toMatrix * (x i).toMatrix).trace :=
    fun e ↦ by
      rw [dagIncidenceCLM_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, Matrix.SymmFrobenius.inner_eq_trace_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma trace_incSum_sub_k_mul_S_eq {p : ℕ} {c : ℝ} (hc : c ≠ 0)
    (B S Z : Matrix (Fin p) (Fin p) ℝ) :
    (B * Z).trace - c * (S * Z).trace = c * (Z * ((1 / c) • B - S)).trace := by
  have hB : B = c • (((1 / c) • B - S) + S) := by
    rw [sub_add_cancel, smul_smul, mul_one_div_cancel hc, one_smul]
  conv_lhs => rw [hB]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_mul_comm ((1 / c) • B - S) Z]
  ring

private lemma dagPrimalF_eq_coe_of_posDef {p n : ℕ} (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {x : Fin n → Matrix.SymmFrobenius (Fin p)}
    (hx : ∀ i : Fin n, (x i).toMatrix.PosDef) :
    dagPrimalF k S x =
      ((∑ i : Fin n, k i * (-Real.log (x i).toMatrix.det + (S i * (x i).toMatrix).trace) : ℝ) :
        EReal) := by
  rw [dagPrimalF_def]
  have hterm : ∀ i : Fin n,
      (k i : EReal) * (Matrix.negLogDetEReal (x i).toMatrix +
          (((S i * (x i).toMatrix).trace : ℝ) : EReal)) =
        ((k i * (-Real.log (x i).toMatrix.det + (S i * (x i).toMatrix).trace) : ℝ) : EReal) :=
    fun i ↦ by rw [Matrix.negLogDetEReal_of_posDef (hx i), ← EReal.coe_add, ← EReal.coe_mul]
  simp_rw [hterm]
  exact (EReal.coe_finsetSum Finset.univ _).symm

private lemma dagPrimalF_eq_top_of_not_posDef {p n : ℕ} {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {x : Fin n → Matrix.SymmFrobenius (Fin p)}
    (hx : ¬ ∀ i : Fin n, (x i).toMatrix.PosDef) :
    dagPrimalF k S x = ⊤ := by
  push Not at hx
  obtain ⟨i₀, hi₀⟩ := hx
  rw [dagPrimalF_def]
  refine sum_ereal_eq_top_of_mem_eq_top Finset.univ _ (fun i _ ↦ ?_) (Finset.mem_univ i₀) ?_
  · have hk_pos : (0 : EReal) < (k i : EReal) := EReal.coe_pos.mpr (hk i)
    have hadd : Matrix.negLogDetEReal (x i).toMatrix +
        (((S i * (x i).toMatrix).trace : ℝ) : EReal) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨Matrix.negLogDetEReal_ne_bot _, EReal.coe_ne_bot _⟩
    rw [EReal.mul_ne_bot]
    exact ⟨.inl (EReal.coe_ne_bot _), .inr hadd, .inl (EReal.coe_ne_top _), .inl hk_pos.le⟩
  · rw [Matrix.negLogDetEReal_of_not_posDef hi₀, EReal.top_add_coe,
      EReal.coe_mul_top_of_pos (hk i₀)]

/-- Exact Fenchel conjugate of `dagPrimalF k S` at
`-(arcStrongDualOfSymm G Y).comp (dagIncidenceCLM G)` (Section 3.1,  →
). -/
theorem fenchelConjugate_dagPrimalF_eq {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm)
    (Y : G.arcSet → Matrix.SymmFrobenius (Fin p)) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalF k S)
        (-(arcStrongDualOfSymm G Y).comp (dagIncidenceCLM G)) =
      ∑ i : Fin n, (k i : EReal) *
        Matrix.negLogDetConjugateEReal
          ((1 / k i) •
            (∑ e : G.arcSet, digraphIncidence G i.succ e • (Y e).toMatrix) - S i) := by
  let B : Fin n → Matrix (Fin p) (Fin p) ℝ :=
    fun i ↦ ∑ e : G.arcSet, digraphIncidence G i.succ e • (Y e).toMatrix
  let Xmat : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦ (1 / k i) • B i - S i
  have hXsymm : ∀ i : Fin n, (Xmat i).IsSymm := fun i ↦ by
    refine Matrix.IsSymm.sub (Matrix.IsSymm.smul ?_ _) (hS i)
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.transpose_smul, (Y e).isSymm_toMatrix.eq]
  have hconj_ne_bot : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i) ≠ ⊥ := fun i _ ↦ by
    have hk_pos : (0 : EReal) < (k i : EReal) := EReal.coe_pos.mpr (hk i)
    rw [EReal.mul_ne_bot]
    exact ⟨.inl (EReal.coe_ne_bot _), .inr (Matrix.negLogDetConjugateEReal_ne_bot _),
      .inl (EReal.coe_ne_top _), .inl hk_pos.le⟩
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun x ↦ ?_) ?_
  · rw [TauCeti.strongDualPairing_apply]
    by_cases hx : ∀ i : Fin n, (x i).toMatrix.PosDef
    · by_cases hX : ∀ i : Fin n, (-Xmat i).PosDef
      · rw [neg_arcStrongDual_comp_dagIncidenceCLM_apply, dagPrimalF_eq_coe_of_posDef k S hx]
        change _ ≤ ∑ i : Fin n, (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i)
        have hterm : ∀ i : Fin n,
            (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i) =
              ((k i * (-Real.log (-Xmat i).det - (p : ℝ)) : ℝ) : EReal) := fun i ↦ by
          rw [Matrix.negLogDetConjugateEReal_of_neg_posDef (hX i), Fintype.card_fin,
            ← EReal.coe_mul]
        simp_rw [hterm]
        rw [← EReal.coe_finsetSum, ← EReal.coe_sub, EReal.coe_le_coe_iff,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hfy := Matrix.trace_mul_le_neg_log_det_add_conjugate (hx i) (hX i)
        rw [Fintype.card_fin] at hfy
        have htr := trace_incSum_sub_k_mul_S_eq (hk i).ne' (B i) (S i) (x i).toMatrix
        have hki : 0 < k i := hk i
        dsimp only [B, Xmat] at hfy htr ⊢
        nlinarith
      · push Not at hX
        obtain ⟨i₀, hi₀⟩ := hX
        have htop : ∑ i : Fin n, (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i) = ⊤ :=
          sum_ereal_eq_top_of_mem_eq_top Finset.univ _ hconj_ne_bot (Finset.mem_univ i₀) <| by
            rw [Matrix.negLogDetConjugateEReal_of_not_neg_posDef hi₀,
              EReal.coe_mul_top_of_pos (hk i₀)]
        change _ ≤ ∑ i : Fin n, (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i)
        rw [htop]
        exact le_top
    · rw [dagPrimalF_eq_top_of_not_posDef hk S hx, EReal.sub_top]
      exact bot_le
  · by_cases hX : ∀ i : Fin n, (-Xmat i).PosDef
    · have hx₀_sym : ∀ i : Fin n, (-Xmat i)⁻¹.IsSymm := fun i ↦
        Matrix.isHermitian_iff_isSymm.mp (hX i).inv.isHermitian
      let x₀ : Fin n → Matrix.SymmFrobenius (Fin p) :=
        fun i ↦ Matrix.SymmFrobenius.ofIsSymm (-Xmat i)⁻¹ (hx₀_sym i)
      have hx₀_pd : ∀ i : Fin n, (x₀ i).toMatrix.PosDef := fun i ↦ by
        simpa [x₀] using (hX i).inv
      have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (dagPrimalF k S) x₀ (-(arcStrongDualOfSymm G Y).comp (dagIncidenceCLM G))
      rw [TauCeti.strongDualPairing_apply, neg_arcStrongDual_comp_dagIncidenceCLM_apply,
        dagPrimalF_eq_coe_of_posDef k S hx₀_pd, ← EReal.coe_sub] at hle
      change ∑ i : Fin n, (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i) ≤ _
      have hterm : ∀ i : Fin n,
          (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i) =
            ((k i * (-Real.log (-Xmat i).det - (p : ℝ)) : ℝ) : EReal) := fun i ↦ by
        rw [Matrix.negLogDetConjugateEReal_of_neg_posDef (hX i), Fintype.card_fin,
          ← EReal.coe_mul]
      simp_rw [hterm, ← EReal.coe_finsetSum]
      refine le_trans (le_of_eq ?_) hle
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfy_eq : ((x₀ i).toMatrix * Xmat i).trace =
          -Real.log (x₀ i).toMatrix.det + (-Real.log (-Xmat i).det - (p : ℝ)) := by
        simpa [Fintype.card_fin] using
          (Matrix.trace_mul_eq_neg_log_det_add_conjugate_iff (hx₀_pd i) (hX i)).mpr
            (Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _)
      have htr := trace_incSum_sub_k_mul_S_eq (hk i).ne' (B i) (S i) (x₀ i).toMatrix
      dsimp only [B, Xmat] at hfy_eq htr ⊢
      calc k i * (-Real.log (-((1 / k i) • B i - S i)).det - (p : ℝ))
          = k i * ((x₀ i).toMatrix * ((1 / k i) • B i - S i)).trace -
              k i * (-Real.log (x₀ i).toMatrix.det) := by
            rw [hfy_eq]; ring
        _ = (B i * (x₀ i).toMatrix).trace -
              k i * (-Real.log (x₀ i).toMatrix.det + (S i * (x₀ i).toMatrix).trace) := by
            rw [← htr]; ring
    · push Not at hX
      obtain ⟨i₀, hi₀⟩ := hX
      have htop : ∑ i : Fin n, (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i) = ⊤ :=
        sum_ereal_eq_top_of_mem_eq_top Finset.univ _ hconj_ne_bot (Finset.mem_univ i₀) <| by
          rw [Matrix.negLogDetConjugateEReal_of_not_neg_posDef hi₀,
            EReal.coe_mul_top_of_pos (hk i₀)]
      change ∑ i : Fin n, (k i : EReal) * Matrix.negLogDetConjugateEReal (Xmat i) ≤ _
      rw [htop, ← EReal.ge_of_forall_gt_iff_ge]
      intro M _
      let X₀ : Matrix.SymmFrobenius (Fin p) :=
        Matrix.SymmFrobenius.ofIsSymm (Xmat i₀) (hXsymm i₀)
      have hconj_top :
          TauCeti.fenchelConjugate (innerₗ (Matrix.SymmFrobenius (Fin p)))
              (fun Z ↦ Matrix.negLogDetEReal Z.toMatrix) X₀ = ⊤ := by
        rw [Matrix.fenchelConjugate_negLogDetEReal_eq, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.negLogDetConjugateEReal_of_not_neg_posDef hi₀]
      let oneSymm : Matrix.SymmFrobenius (Fin p) :=
        Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin p) (Fin p) ℝ) Matrix.isSymm_one
      let c_other : ℝ := ∑ i ∈ Finset.univ.erase i₀,
        ((B i * (1 : Matrix (Fin p) (Fin p) ℝ)).trace -
          k i * (-Real.log (1 : Matrix (Fin p) (Fin p) ℝ).det +
            (S i * (1 : Matrix (Fin p) (Fin p) ℝ)).trace))
      let M' : ℝ := (M - c_other) / k i₀
      have hlt_top : ((M' : ℝ) : EReal) <
          ⨆ Z : Matrix.SymmFrobenius (Fin p),
            ((innerₗ (Matrix.SymmFrobenius (Fin p)) Z X₀ : ℝ) : EReal) -
              Matrix.negLogDetEReal Z.toMatrix := by
        rw [← TauCeti.fenchelConjugate_apply, hconj_top]
        exact EReal.coe_lt_top M'
      obtain ⟨Z₀, hZ₀⟩ := lt_iSup_iff.mp hlt_top
      have hZ₀_pd : Z₀.toMatrix.PosDef := by
        by_contra hnpd
        rw [Matrix.negLogDetEReal_of_not_posDef hnpd, EReal.sub_top] at hZ₀
        exact not_lt_of_ge bot_le hZ₀
      rw [Matrix.negLogDetEReal_of_posDef hZ₀_pd, innerₗ_apply_apply,
        Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hZ₀
      classical
      let x : Fin n → Matrix.SymmFrobenius (Fin p) := fun i ↦ if i = i₀ then Z₀ else oneSymm
      have hx_pd : ∀ i : Fin n, (x i).toMatrix.PosDef := fun i ↦ by
        by_cases hi : i = i₀
        · simp [x, hi, hZ₀_pd]
        · simpa [x, hi, oneSymm] using (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef)
      have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (dagPrimalF k S) x (-(arcStrongDualOfSymm G Y).comp (dagIncidenceCLM G))
      rw [TauCeti.strongDualPairing_apply, neg_arcStrongDual_comp_dagIncidenceCLM_apply,
        dagPrimalF_eq_coe_of_posDef k S hx_pd, ← EReal.coe_sub] at hle
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hle
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hi₀_val : (B i₀ * (x i₀).toMatrix).trace -
          k i₀ * (-Real.log (x i₀).toMatrix.det + (S i₀ * (x i₀).toMatrix).trace) =
          k i₀ * ((Z₀.toMatrix * Xmat i₀).trace - (-Real.log Z₀.toMatrix.det)) := by
        have hx₀_eq : (x i₀).toMatrix = Z₀.toMatrix := by simp [x]
        rw [hx₀_eq]
        have htr := trace_incSum_sub_k_mul_S_eq (hk i₀).ne' (B i₀) (S i₀) Z₀.toMatrix
        dsimp only [B, Xmat] at htr ⊢
        linarith
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          ((B i * (x i).toMatrix).trace -
            k i * (-Real.log (x i).toMatrix.det + (S i * (x i).toMatrix).trace)) = c_other := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [x, hne, oneSymm]
      rw [hi₀_val, hrest]
      have hki₀ : 0 < k i₀ := hk i₀
      have hmul : M - c_other <
          k i₀ * ((Z₀.toMatrix * Xmat i₀).trace - (-Real.log Z₀.toMatrix.det)) := by
        calc M - c_other = k i₀ * M' := by dsimp only [M']; field_simp
          _ < k i₀ * ((Z₀.toMatrix * Xmat i₀).trace - (-Real.log Z₀.toMatrix.det)) :=
              mul_lt_mul_of_pos_left hZ₀ hki₀
      linarith

/-- On positive-semidefinite arc families `Y`, the negated sum of Fenchel conjugates in
`TauCeti.fenchelDualVal` equals `-dagDualPenaltyEReal G Γ k S (fun e ↦ (Y e).toMatrix)`. -/
theorem fenchelDualObj_eq_dagDualPenaltyEReal {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm)
    {Y : G.arcSet → Matrix.SymmFrobenius (Fin p)}
    (hY : ∀ e : G.arcSet, (Y e).toMatrix.PosSemidef) :
    -(TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalF k S)
          (-(arcStrongDualOfSymm G Y).comp (dagIncidenceCLM G)) +
        TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalG G Γ)
          (arcStrongDualOfSymm G Y)) =
      -dagDualPenaltyEReal G Γ k S (fun e ↦ (Y e).toMatrix) := by
  rw [fenchelConjugate_dagPrimalF_eq G hk hS Y, fenchelConjugate_dagPrimalG_of_posSemidef G hΓ hY,
    dagDualPenaltyEReal_def, add_comm]

/-- When some arc matrix `(Y e).toMatrix` is not positive semidefinite, the dual objective
summand in `TauCeti.fenchelDualVal` evaluates to `⊥`. -/
theorem fenchelDualObj_eq_bot_of_not_posSemidef {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {Y : G.arcSet → Matrix.SymmFrobenius (Fin p)}
    (hY : ¬ ∀ e : G.arcSet, (Y e).toMatrix.PosSemidef) :
    -(TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalF k S)
          (-(arcStrongDualOfSymm G Y).comp (dagIncidenceCLM G)) +
        TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalG G Γ)
          (arcStrongDualOfSymm G Y)) = ⊥ := by
  let oneSymm : Matrix.SymmFrobenius (Fin p) :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin p) (Fin p) ℝ) Matrix.isSymm_one
  let x₁ : Fin n → Matrix.SymmFrobenius (Fin p) := fun _ ↦ oneSymm
  have hx₁_pd : ∀ i : Fin n, (x₁ i).toMatrix.PosDef := fun _ ↦ by
    simpa [x₁, oneSymm] using (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef)
  have hf_ne_top : dagPrimalF k S x₁ ≠ ⊤ := by
    rw [dagPrimalF_eq_coe_of_posDef k S hx₁_pd]
    exact EReal.coe_ne_top _
  have hconj_ne_bot :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalF k S)
        (-(arcStrongDualOfSymm G Y).comp (dagIncidenceCLM G)) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing hf_ne_top _
  rw [fenchelConjugate_dagPrimalG_of_not_posSemidef G hΓ hY,
    EReal.add_top_of_ne_bot hconj_ne_bot]
  rfl

/-- Exact identification of `TauCeti.fenchelDualVal` with the extended-real supremum of
`dagDualObj` over `dagDualFeasible` (, equation `(6)`). -/
theorem fenchelDualVal_eq_iSup_dagDualObj {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm) :
    TauCeti.fenchelDualVal (dagPrimalF k S) (dagPrimalG G Γ) (dagIncidenceCLM G) =
      ⨆ Y ∈ {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ | dagDualFeasible G k S Y},
        (dagDualObj G Γ k S Y : EReal) := by
  rw [TauCeti.fenchelDualVal_def]
  refine le_antisymm (iSup_le fun yStar ↦ ?_) (iSup_le fun Y ↦ iSup_le fun hY ↦ ?_)
  · obtain ⟨YSymm, rfl⟩ := exists_arcStrongDualOfSymm_eq G yStar
    by_cases hpsd : ∀ e : G.arcSet, (YSymm e).toMatrix.PosSemidef
    · rw [fenchelDualObj_eq_dagDualPenaltyEReal G hΓ hk hS hpsd]
      by_cases hfeas : dagDualFeasible G k S (fun e ↦ (YSymm e).toMatrix)
      · rw [dagDualPenaltyEReal_eq_neg_coe_dagDualObj hk hfeas, EReal.coe_neg, neg_neg]
        exact le_iSup_of_le (fun e ↦ (YSymm e).toMatrix) (le_iSup_of_le hfeas le_rfl)
      · have htop : dagDualPenaltyEReal G Γ k S (fun e ↦ (YSymm e).toMatrix) = ⊤ :=
          top_le_iff.mp (not_lt.mp fun hlt ↦
            hfeas ((dagDualPenaltyEReal_lt_top_iff hk hpsd).mp hlt))
        rw [htop]
        exact bot_le
    · rw [fenchelDualObj_eq_bot_of_not_posSemidef G hΓ k S hpsd]
      exact bot_le
  · have hY_psd : ∀ e : G.arcSet, (Y e).PosSemidef := (dagDualFeasible_iff.mp hY).1
    have hYsymm : ∀ e : G.arcSet, (Y e).IsSymm :=
      fun e ↦ Matrix.isHermitian_iff_isSymm.mp (hY_psd e).isHermitian
    let YSymm : G.arcSet → Matrix.SymmFrobenius (Fin p) :=
      fun e ↦ Matrix.SymmFrobenius.ofIsSymm (Y e) (hYsymm e)
    have hto : (fun e : G.arcSet ↦ (YSymm e).toMatrix) = Y := by
      ext e i j; simp [YSymm]
    have hpsd : ∀ e : G.arcSet, (YSymm e).toMatrix.PosSemidef := fun e ↦ by
      simpa [YSymm] using hY_psd e
    have hval := fenchelDualObj_eq_dagDualPenaltyEReal G hΓ hk hS hpsd
    rw [hto, dagDualPenaltyEReal_eq_neg_coe_dagDualObj hk hY, EReal.coe_neg, neg_neg] at hval
    calc ((dagDualObj G Γ k S Y : ℝ) : EReal)
        = -(TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalF k S)
              (-(arcStrongDualOfSymm G YSymm).comp (dagIncidenceCLM G)) +
            TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalG G Γ)
              (arcStrongDualOfSymm G YSymm)) := hval.symm
      _ ≤ ⨆ zStar,
            -(TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalF k S)
                (-zStar.comp (dagIncidenceCLM G)) +
              TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalG G Γ) zStar) :=
          le_iSup (fun zStar : StrongDual ℝ (G.arcSet → Matrix.SymmFrobenius (Fin p)) ↦
            -(TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalF k S)
                (-zStar.comp (dagIncidenceCLM G)) +
              TauCeti.fenchelConjugate TauCeti.strongDualPairing (dagPrimalG G Γ) zStar))
            (arcStrongDualOfSymm G YSymm)

end ConjugateCalculation

/-! ### 3. Primal Attainment and Uniqueness (, equation `(4)`) -/

section PrimalAttainment

private lemma abs_entry_le_half_diag_add_of_posSemidef {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (a b : Fin p) :
    0 ≤ A a a ∧ |A a b| ≤ (A a a + A b b) / 2 := by
  classical
  have hdiag : ∀ c : Fin p, 0 ≤ A c c := fun c ↦ by
    have hq := hA.dotProduct_mulVec_nonneg (Pi.single c (1 : ℝ))
    simpa [star_trivial, single_dotProduct, Matrix.mulVec_single_one,
      Matrix.col_apply] using hq
  have hsym : A b a = A a b := by
    have h := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    exact congrFun (congrFun h.eq a) b
  have hplus : 0 ≤ A a a + 2 * A a b + A b b := by
    have hq := hA.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ))
    have hval : star (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ)) ⬝ᵥ
        A.mulVec (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ)) = A a a + 2 * A a b + A b b := by
      simp only [star_trivial, dotProduct_add, add_dotProduct, Matrix.mulVec_add,
        single_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, one_mul, hsym]
      ring
    linarith [hq, hval]
  have hminus : 0 ≤ A a a - 2 * A a b + A b b := by
    have hq := hA.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ))
    have hval : star (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ)) ⬝ᵥ
        A.mulVec (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ)) = A a a - 2 * A a b + A b b := by
      simp only [star_trivial, dotProduct_sub, sub_dotProduct, Matrix.mulVec_sub,
        single_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, one_mul, hsym]
      ring
    linarith [hq, hval]
  refine ⟨hdiag a, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma lowerSemicontinuous_ereal_const_mul_pos {α : Type*} [TopologicalSpace α]
    {c : ℝ} (hc : 0 < c) {f : α → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ (c : EReal) * f x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have hpre : ((fun x ↦ (c : EReal) * f x) ⁻¹' Set.Iic ⊥) = f ⁻¹' Set.Iic ⊥ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff]
      constructor <;> intro h
      · rcases eq_or_ne (f x) ⊥ with hfx | hfx
        · exact hfx
        · exfalso
          by_cases htop : f x = ⊤
          · rw [htop, EReal.coe_mul_top_of_pos hc] at h
            exact top_ne_bot h
          · rw [← EReal.coe_toReal htop hfx, ← EReal.coe_mul] at h
            exact EReal.coe_ne_bot _ h
      · rw [h, EReal.coe_mul_bot_of_pos hc]
    rw [hpre]
    exact hf.isClosed_preimage ⊥
  | top =>
    convert isClosed_univ
    ext x
    simp
  | coe r =>
    have hpre : ((fun x ↦ (c : EReal) * f x) ⁻¹' Set.Iic (r : EReal)) =
        f ⁻¹' Set.Iic ((r / c : ℝ) : EReal) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic]
      rcases eq_or_ne (f x) ⊥ with hbot | hbot
      · simp [hbot, EReal.coe_mul_bot_of_pos hc]
      · rcases eq_or_ne (f x) ⊤ with htop | htop
        · simp [htop, EReal.coe_mul_top_of_pos hc]
        · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, EReal.coe_le_coe_iff,
            EReal.coe_le_coe_iff, le_div_iff₀ hc, mul_comm]
    rw [hpre]
    exact hf.isClosed_preimage _

private lemma lowerSemicontinuous_ereal_add {α : Type*} [TopologicalSpace α]
    {f g : α → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x y hy
  have hmem : {p : EReal × EReal | y < p.1 + p.2} ∈ 𝓝 (f x, g x) :=
    EReal.lowerSemicontinuous_add (f x, g x) y hy
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨U, hU, V, hV, hUV⟩ := hmem
  have exists_lt_in_nhds : ∀ {a : EReal} {S : Set EReal},
      a ≠ ⊥ → S ∈ 𝓝 a → ∃ a' ∈ S, a' < a := by
    intro a S ha hS
    induction a using EReal.rec with
    | bot => exact (ha rfl).elim
    | top =>
      obtain ⟨r, hr⟩ := EReal.mem_nhds_top_iff.mp hS
      exact ⟨((r + 1 : ℝ) : EReal),
        hr (Set.mem_Ioi.mpr (EReal.coe_lt_coe_iff.mpr (lt_add_one r))), EReal.coe_lt_top _⟩
    | coe r =>
      rw [EReal.nhds_coe, Filter.mem_map] at hS
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
      refine ⟨((r - ε / 2 : ℝ) : EReal), hball ?_,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
  obtain ⟨a', ha'U, ha'lt⟩ := exists_lt_in_nhds (hf_bot x) hU
  obtain ⟨b', hb'V, hb'lt⟩ := exists_lt_in_nhds (hg_bot x) hV
  have hy_lt : y < a' + b' := hUV (Set.mk_mem_prod ha'U hb'V)
  filter_upwards [hf x a' ha'lt, hg x b' hb'lt] with x' hfx' hgx'
  exact lt_of_lt_of_le hy_lt (add_le_add hfx'.le hgx'.le)

private lemma lowerSemicontinuous_ereal_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → EReal} (hf_bot : ∀ i ∈ s, ∀ x, f i x ≠ ⊥)
    (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : EReal))).lowerSemicontinuous
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    refine lowerSemicontinuous_ereal_add
      (hf_bot a (Finset.mem_insert_self a t))
      (fun x ↦ (sum_ereal_ne_bot_and_lt_top_iff t (fun i ↦ f i x)
        (fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi) x)).1)
      (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Existence and uniqueness of the DAG primal minimizer (, eq. `(4)`)**:
for any rooted DAG `G`, positive-definite root covariance `Γ`, positive weights `∀ i, 0 < k i`,
and arbitrary sample matrices `S`, there exists a unique primal-feasible covariance family `QHat`
minimizing `dagPrimalObj k S` over `{Q | dagPrimalFeasible G Γ Q}`. -/
theorem existsUnique_isMinOn_dagPrimalObj {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    ∃! QHat, dagPrimalFeasible G Γ QHat ∧
      IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat := by
  let K : Set (Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :=
    {P | P 0 = Γ⁻¹ ∧ (∀ v, (P v).PosSemidef ∧ P v ≤ Γ⁻¹) ∧
      ∀ e : G.arcSet, (∑ v : Fin (n + 1), digraphIncidence G v e • P v).PosSemidef}
  let P₀ : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun _ ↦ Γ⁻¹
  have hP₀_mem : P₀ ∈ K := by
    refine ⟨rfl, fun _ ↦ ⟨hΓ.inv.posSemidef, le_rfl⟩, fun e ↦ ?_⟩
    rw [sum_digraphIncidence_smul_eq hG.isLoopless e P₀, sub_self]
    exact Matrix.PosSemidef.zero
  have hK_ne : K.Nonempty := ⟨P₀, hP₀_mem⟩
  have hK_closed : IsClosed K := by
    let C₁ : Set (Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) := {P | P 0 = Γ⁻¹}
    let C₂ : Set (Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :=
      ⋂ v : Fin (n + 1), {P | (P v).PosSemidef}
    let C₃ : Set (Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :=
      ⋂ v : Fin (n + 1), {P | (Γ⁻¹ - P v).PosSemidef}
    let C₄ : Set (Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :=
      ⋂ e : G.arcSet, {P | (∑ v : Fin (n + 1), digraphIncidence G v e • P v).PosSemidef}
    have hK_eq : K = C₁ ∩ C₂ ∩ C₃ ∩ C₄ := by
      ext P
      simp only [K, C₁, C₂, C₃, C₄, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Matrix.le_iff, forall_and, and_assoc]
    have hC₁ : IsClosed C₁ :=
      isClosed_eq (continuous_apply (0 : Fin (n + 1))) continuous_const
    have hC₂ : IsClosed C₂ :=
      isClosed_iInter fun v ↦
        IsClosed.preimage (X := Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ)
          (continuous_apply v) isClosed_setOfPred_posSemidef
    have hC₃ : IsClosed C₃ :=
      isClosed_iInter fun v ↦
        IsClosed.preimage (X := Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ)
          (continuous_const.sub (continuous_apply v)) isClosed_setOfPred_posSemidef
    have hC₄ : IsClosed C₄ :=
      isClosed_iInter fun e ↦
        IsClosed.preimage (X := Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ)
          (continuous_finset_sum_local Finset.univ fun v _ ↦
            (continuous_apply v).const_smul (digraphIncidence G v e))
          isClosed_setOfPred_posSemidef
    rw [hK_eq]
    exact ((hC₁.inter hC₂).inter hC₃).inter hC₄
  have hK_compact : IsCompact K := by
    let R : ℝ := Γ⁻¹.trace
    let B : Set (Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :=
      Set.pi Set.univ fun _ : Fin (n + 1) ↦
        Set.pi Set.univ fun _ : Fin p ↦ Set.pi Set.univ fun _ : Fin p ↦ Set.Icc (-R) R
    have hK_sub : K ⊆ B := by
      intro P hP v _ a _ b _
      have hPv := (hP.2.1 v).1
      have hdiff := Matrix.le_iff.mp (hP.2.1 v).2
      obtain ⟨hPa, hPab⟩ := abs_entry_le_half_diag_add_of_posSemidef hPv a b
      obtain ⟨hPb, _⟩ := abs_entry_le_half_diag_add_of_posSemidef hPv b b
      obtain ⟨hda, _⟩ := abs_entry_le_half_diag_add_of_posSemidef hdiff a a
      obtain ⟨hdb, _⟩ := abs_entry_le_half_diag_add_of_posSemidef hdiff b b
      simp only [Matrix.sub_apply, sub_nonneg] at hda hdb
      have hΓ_diag : ∀ c : Fin p, 0 ≤ Γ⁻¹ c c :=
        fun c ↦ (abs_entry_le_half_diag_add_of_posSemidef hΓ.inv.posSemidef c c).1
      have hle_tr : ∀ c : Fin p, Γ⁻¹ c c ≤ R := fun c ↦
        Finset.single_le_sum (fun j _ ↦ hΓ_diag j) (Finset.mem_univ c)
      have hab_le : |P v a b| ≤ R := by
        calc |P v a b| ≤ (P v a a + P v b b) / 2 := hPab
          _ ≤ (Γ⁻¹ a a + Γ⁻¹ b b) / 2 := by linarith
          _ ≤ (R + R) / 2 := by linarith [hle_tr a, hle_tr b]
          _ = R := by ring
      exact Set.mem_Icc.mpr (abs_le.mp hab_le)
    have hB_compact : IsCompact B :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact hB_compact.of_isClosed_subset hK_closed hK_sub
  let obj : (Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) → EReal := fun P ↦
    ∑ i : Fin n,
      (k i : EReal) * (Matrix.negLogDetEReal (P i.succ) + ((S i * P i.succ).trace : EReal))
  have hobj_lsc : LowerSemicontinuous obj := by
    refine lowerSemicontinuous_ereal_finset_sum Finset.univ (fun i _ P ↦ ?_) (fun i _ ↦ ?_)
    · have hk_pos : (0 : EReal) < (k i : EReal) := EReal.coe_pos.mpr (hk i)
      have hadd : Matrix.negLogDetEReal (P i.succ) + ((S i * P i.succ).trace : EReal) ≠ ⊥ :=
        EReal.add_ne_bot_iff.mpr ⟨Matrix.negLogDetEReal_ne_bot _, EReal.coe_ne_bot _⟩
      rw [EReal.mul_ne_bot]
      exact ⟨.inl (EReal.coe_ne_bot _), .inr hadd, .inl (EReal.coe_ne_top _), .inl hk_pos.le⟩
    · refine lowerSemicontinuous_ereal_const_mul_pos (hk i) ?_
      refine lowerSemicontinuous_ereal_add
        (fun P ↦ Matrix.negLogDetEReal_ne_bot (P i.succ))
        (fun P ↦ EReal.coe_ne_bot _) ?_ ?_
      · exact Matrix.lowerSemicontinuous_negLogDetEReal.comp (continuous_apply i.succ)
      · refine (continuous_coe_real_ereal.comp ?_).lowerSemicontinuous
        exact Continuous.matrix_trace (continuous_const.matrix_mul (continuous_apply i.succ))
  have heq_on : Set.EqOn (dagPrecisionObj G k S) obj K := fun P hP ↦ by
    rw [dagPrecisionObj_def]
    have hzero : ∑ e : G.arcSet,
        psdIndicatorEReal (∑ v : Fin (n + 1), digraphIncidence G v e • P v) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ psdIndicatorEReal_of_posSemidef (hP.2.2 e)
    rw [hzero, add_zero]
  obtain ⟨PHat, hPHat_mem, hPHat_min_obj⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hK_ne hK_compact (hobj_lsc.lowerSemicontinuousOn K)
  have hPHat_min : IsMinOn (dagPrecisionObj G k S) K PHat := fun P hP_mem ↦ by
    change dagPrecisionObj G k S PHat ≤ dagPrecisionObj G k S P
    rw [heq_on hPHat_mem, heq_on hP_mem]
    exact hPHat_min_obj hP_mem
  have hP₀_lt_top : dagPrecisionObj G k S P₀ < ⊤ := by
    have hP₀_pd : ∀ v : Fin (n + 1), (P₀ v).PosDef := fun _ ↦ hΓ.inv
    have hP₀_edge : ∀ e : G.arcSet,
        (∑ v : Fin (n + 1), digraphIncidence G v e • P₀ v).PosSemidef := hP₀_mem.2.2
    have hzero : ∑ e : G.arcSet,
        psdIndicatorEReal (∑ v : Fin (n + 1), digraphIncidence G v e • P₀ v) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ psdIndicatorEReal_of_posSemidef (hP₀_edge e)
    rw [dagPrecisionObj_def, hzero, add_zero]
    have hterm : ∀ i : Fin n,
        (k i : EReal) * (Matrix.negLogDetEReal (P₀ i.succ) + ((S i * P₀ i.succ).trace : EReal)) =
          ((k i * (-Real.log (P₀ i.succ).det + (S i * P₀ i.succ).trace) : ℝ) : EReal) :=
      fun i ↦ by
        rw [Matrix.negLogDetEReal_of_posDef (hP₀_pd i.succ), ← EReal.coe_add, ← EReal.coe_mul]
    simp_rw [hterm, ← EReal.coe_finsetSum]
    exact EReal.coe_lt_top _
  have hPHat_lt_top : dagPrecisionObj G k S PHat < ⊤ :=
    lt_of_le_of_lt (hPHat_min hP₀_mem) hP₀_lt_top
  obtain ⟨_, hQHat_feas, hPHat_obj⟩ :=
    dagPrimalFeasible_of_dagPrecisionObj_lt_top hG hΓ hk hPHat_mem.1 hPHat_lt_top
  let QHat : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (PHat v)⁻¹
  have hQHat_min : IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat := by
    intro Q hQ
    obtain ⟨hP0, hPpd, hPE, hPobj⟩ := dagPrecision_of_dagPrimalFeasible hG hΓ hQ (k := k) (S := S)
    let P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (Q v)⁻¹
    have hP_mem : P ∈ K := by
      refine ⟨hP0, fun v ↦ ⟨(hPpd v).posSemidef, ?_⟩, hPE⟩
      exact hΓ.inv_le_inv (posDef_of_dagPrimalFeasible hG hΓ hQ v).1
    have hle := hPHat_min hP_mem
    change dagPrecisionObj G k S PHat ≤ dagPrecisionObj G k S P at hle
    rw [hPHat_obj, hPobj, EReal.coe_le_coe_iff] at hle
    exact hle
  refine ⟨QHat, ⟨hQHat_feas, hQHat_min⟩, fun Q ⟨hQ_feas, hQ_min⟩ ↦ ?_⟩
  exact eq_of_isMinOn_dagPrimalObj hG hΓ hk hQ_feas hQHat_feas hQ_min hQHat_min

end PrimalAttainment

/-! ### 4. Strong Duality and Dual Attainment (, equation `(6)`) -/

section StrongDualityAndAttainment

/-- At any primal minimizer `QHat`, `TauCeti.fenchelPrimalVal` equals
`(dagPrimalObj k S QHat : EReal)` (in particular, `≠ ⊥`). -/
theorem fenchelPrimalVal_dagPrimalF_dagPrimalG_eq_min {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {QHat : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ}
    (hQHat : dagPrimalFeasible G Γ QHat)
    (hmin : IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat) :
    TauCeti.fenchelPrimalVal (dagPrimalF k S) (dagPrimalG G Γ) (dagIncidenceCLM G) =
      (dagPrimalObj k S QHat : EReal) := by
  rw [fenchelPrimalVal_dagPrimalF_dagPrimalG hG hΓ hk S]
  refine le_antisymm (iInf_le_of_le QHat (iInf_le_of_le hQHat le_rfl)) ?_
  exact le_iInf fun Q ↦ le_iInf fun hQ ↦ EReal.coe_le_coe_iff.mpr (hmin hQ)

/-- **Dual attainment for  (equation `(6)`)** via Slater/Rockafellar strong
duality: whenever `G` is a rooted DAG, `Γ ≻ O`, `k > 0`, and `∀ i, (S i).IsSymm`, there exists
a dual-feasible arc family `YHat` attaining the global maximum of `dagDualObj G Γ k S` and
achieving zero duality gap with the primal minimum. -/
theorem exists_isMaxOn_dagDualObj {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm) :
    ∃ YHat : G.arcSet → Matrix (Fin p) (Fin p) ℝ,
      dagDualFeasible G k S YHat ∧
        IsMaxOn (dagDualObj G Γ k S) {Y | dagDualFeasible G k S Y} YHat := by
  obtain ⟨QHat, ⟨hQHat, hQHat_min⟩, -⟩ := existsUnique_isMinOn_dagPrimalObj hG hΓ hk S
  have hp_val := fenchelPrimalVal_dagPrimalF_dagPrimalG_eq_min hG hΓ hk hQHat hQHat_min
  have hp_ne_bot :
      TauCeti.fenchelPrimalVal (dagPrimalF k S) (dagPrimalG G Γ) (dagIncidenceCLM G) ≠ ⊥ := by
    rw [hp_val]; exact EReal.coe_ne_bot _
  obtain ⟨yStar, _, hyStar_eq⟩ := TauCeti.exists_fenchelDual_attainment
    (convex_epigraph_dagPrimalF hk S) (convex_epigraph_dagPrimalG G Γ)
    (hasFenchelQualification_dagPrimal hG hΓ hk S) hp_ne_bot
  obtain ⟨YSymm, rfl⟩ := exists_arcStrongDualOfSymm_eq G yStar
  have hpsd : ∀ e : G.arcSet, (YSymm e).toMatrix.PosSemidef := by
    by_contra hnp
    have hbot := fenchelDualObj_eq_bot_of_not_posSemidef G hΓ k S hnp
    rw [hp_val, hbot] at hyStar_eq
    exact EReal.coe_ne_bot _ hyStar_eq
  let YHat : G.arcSet → Matrix (Fin p) (Fin p) ℝ := fun e ↦ (YSymm e).toMatrix
  have hpen_eq : -dagDualPenaltyEReal G Γ k S YHat = (dagPrimalObj k S QHat : EReal) := by
    rw [← fenchelDualObj_eq_dagDualPenaltyEReal G hΓ hk hS hpsd, ← hyStar_eq, hp_val]
  have hpen_lt_top : dagDualPenaltyEReal G Γ k S YHat < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop] at hpen_eq
    exact EReal.coe_ne_bot _ hpen_eq.symm
  have hYHat_feas : dagDualFeasible G k S YHat :=
    (dagDualPenaltyEReal_lt_top_iff hk hpsd).mp hpen_lt_top
  rw [dagDualPenaltyEReal_eq_neg_coe_dagDualObj hk hYHat_feas, EReal.coe_neg, neg_neg,
    EReal.coe_eq_coe_iff] at hpen_eq
  refine ⟨YHat, hYHat_feas, fun Y' hY' ↦ ?_⟩
  change dagDualObj G Γ k S Y' ≤ dagDualObj G Γ k S YHat
  rw [hpen_eq]
  exact dagDualObj_le_dagPrimalObj hG hΓ hk hQHat hY'

/-- **Strong duality** between the Fenchel dual problem (, eq. `(6)`) and the
rooted DAG primal problem (, eq. `(4)`): the extended-real supremum of
`dagDualObj G Γ k S` over `{Y | dagDualFeasible G k S Y}` equals the extended-real infimum of
`dagPrimalObj k S` over `{Q | dagPrimalFeasible G Γ Q}`. -/
theorem strongDuality_dagPrimal_dagDual {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm) :
    ⨆ Y ∈ {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ | dagDualFeasible G k S Y},
        (dagDualObj G Γ k S Y : EReal) =
      ⨅ Q ∈ {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ | dagPrimalFeasible G Γ Q},
        (dagPrimalObj k S Q : EReal) := by
  rw [← fenchelDualVal_eq_iSup_dagDualObj G hΓ hk hS,
    ← fenchelPrimalVal_dagPrimalF_dagPrimalG hG hΓ hk S]
  exact (TauCeti.fenchelPrimalVal_eq_fenchelDualVal
    (convex_epigraph_dagPrimalF hk S) (convex_epigraph_dagPrimalG G Γ)
    (hasFenchelQualification_dagPrimal hG hΓ hk S)).symm

end StrongDualityAndAttainment

/-! ### 5. KKT Necessity and Exact Primal Recovery ( → `(7)`) -/

section KKTNecessityAndRecovery

private lemma isSymm_S_of_dagDualFeasible {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y) :
    ∀ i : Fin n, (S i).IsSymm := fun i ↦ by
  obtain ⟨hY_psd, hY_pd⟩ := dagDualFeasible_iff.mp hY
  have hYsymm : ∀ e : G.arcSet, (Y e).IsSymm :=
    fun e ↦ Matrix.isHermitian_iff_isSymm.mp (hY_psd e).isHermitian
  have hsum_symm : (∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.transpose_smul, (hYsymm e).eq]
  have hdiff_symm :
      (k i • S i - ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hY_pd i).isHermitian
  have hscaled_symm : (k i • S i).IsSymm := by
    have heq : k i • S i =
        (k i • S i - ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) +
          ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e := (sub_add_cancel _ _).symm
    rw [heq]
    exact hdiff_symm.add hsum_symm
  have hS_eq : S i = (k i)⁻¹ • (k i • S i) := by
    rw [smul_smul, inv_mul_cancel₀ (hk i).ne', one_smul]
  rw [hS_eq]
  exact hscaled_symm.smul _

private lemma sum_trace_incidence_decomp_local {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQ0 : Q 0 = Γ) :
    ∑ e : G.arcSet, (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace =
      (∑ e : G.arcSet, (digraphIncidence G 0 e • Y e * Γ⁻¹).trace) +
        ∑ i : Fin n,
          ((∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) * (Q i.succ)⁻¹).trace := by
  let P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (Q v)⁻¹
  have hLHS : ∑ e : G.arcSet, (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace =
      ∑ e : G.arcSet, (Y e * ∑ v : Fin (n + 1), digraphIncidence G v e • P v).trace :=
    Finset.sum_congr rfl fun e _ ↦ by rw [sum_digraphIncidence_smul_eq hG e P]
  rw [hLHS, sum_trace_mul_sum_digraphIncidence Y P, Fin.sum_univ_succ]
  congr 1
  simp only [P, hQ0, Matrix.sum_mul, Matrix.trace_sum]

private lemma posDef_inv_inv_local {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    (A⁻¹)⁻¹ = A := by
  let _ : Invertible A := hA.isUnit.invertible
  exact Matrix.inv_inv_of_invertible A

/-- Equivalence between `Q = dagPrimalRecovery G Γ k S Y` and the KKT stationarity equation
`(1 / k i) • ∑ e, digraphIncidence G i.succ e • Y e - S i = -(Q i.succ)` for primal-feasible `Q`
(lines 422–434). -/
theorem dagPrimalRecovery_eq_iff_stationarity {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQ0 : Q 0 = Γ) :
    Q = dagPrimalRecovery G Γ k S Y ↔
      ∀ i : Fin n,
        (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e - S i = -(Q i.succ) := by
  constructor
  · intro h i
    rw [h, dagPrimalRecovery_succ, neg_sub]
  · intro h
    ext v a b
    cases v using Fin.cases with
    | zero => rw [hQ0, dagPrimalRecovery_zero]
    | succ i =>
      have hi : Q i.succ = dagPrimalRecovery G Γ k S Y i.succ := by
        rw [dagPrimalRecovery_succ]
        have heq := congrArg Neg.neg (h i)
        rw [neg_sub, neg_neg] at heq
        exact heq.symm
      rw [hi]

/-- **KKT necessity and sufficiency for zero duality gap**: for any primal-feasible `Q` and
dual-feasible `Y`, `dagDualObj G Γ k S Y = dagPrimalObj k S Q` holds if and only if
`Q = dagPrimalRecovery G Γ k S Y` and complementary slackness
`∀ e : G.arcSet, (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace = 0` holds. -/
theorem dagDualObj_eq_dagPrimalObj_iff_kkt {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQ : dagPrimalFeasible G Γ Q)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y) :
    dagDualObj G Γ k S Y = dagPrimalObj k S Q ↔
      Q = dagPrimalRecovery G Γ k S Y ∧
        ∀ e : G.arcSet, (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace = 0 := by
  obtain ⟨_, hPpd, hPE, _⟩ := dagPrecision_of_dagPrimalFeasible hG hΓ hQ (k := k) (S := S)
  have hQ0 : Q 0 = Γ := ((dagPrimalFeasible_iff).mp hQ).1
  have hQpd : ∀ v : Fin (n + 1), (Q v).PosDef :=
    fun v ↦ (posDef_of_dagPrimalFeasible hG hΓ hQ v).2
  have hY_psd : ∀ e : G.arcSet, (Y e).PosSemidef := (dagDualFeasible_iff.mp hY).1
  have hscaled := (dagDualFeasible_iff_scaled hk).mp hY
  let B : Fin n → Matrix (Fin p) (Fin p) ℝ :=
    fun i ↦ ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e
  let X : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦ (1 / k i) • B i - S i
  let arcTerm : G.arcSet → ℝ := fun e ↦ (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace
  let vtxGap : Fin n → ℝ := fun i ↦
    k i * ((-Real.log (Q i.succ)⁻¹.det + (-Real.log (-X i).det - (p : ℝ))) -
      ((Q i.succ)⁻¹ * X i).trace)
  have harc_nonneg : ∀ e ∈ (Finset.univ : Finset G.arcSet), 0 ≤ arcTerm e := fun e _ ↦
    (hY_psd e).trace_mul_nonneg
      (by simpa only [sum_digraphIncidence_smul_eq hG.isLoopless e (fun v ↦ (Q v)⁻¹)] using hPE e)
  have hvtx_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ vtxGap i := fun i _ ↦ by
    have hX_pd : (-X i).PosDef := by simpa only [X, B, neg_sub] using hscaled.2 i
    have hfy := Matrix.trace_mul_le_neg_log_det_add_conjugate (hPpd i.succ) hX_pd
    rw [Fintype.card_fin] at hfy
    exact mul_nonneg (hk i).le (sub_nonneg.mpr hfy)
  have hgap : dagPrimalObj k S Q - dagDualObj G Γ k S Y =
      ∑ e : G.arcSet, arcTerm e + ∑ i : Fin n, vtxGap i := by
    have hdecomp := sum_trace_incidence_decomp_local hG.isLoopless Y hQ0
    have hvtx_id : ∀ i : Fin n,
        vtxGap i =
          k i * (-Real.log (Q i.succ)⁻¹.det + (S i * (Q i.succ)⁻¹).trace) -
            (k i * (Real.log (-X i).det + (p : ℝ)) + (B i * (Q i.succ)⁻¹).trace) := fun i ↦ by
      have htr := trace_incSum_sub_k_mul_S_eq (hk i).ne' (B i) (S i) (Q i.succ)⁻¹
      have hcomm : ((Q i.succ)⁻¹ * X i).trace = (X i * (Q i.succ)⁻¹).trace :=
        Matrix.trace_mul_comm _ _
      dsimp only [vtxGap]
      linarith
    simp_rw [hvtx_id, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hprimal : ∑ i : Fin n, k i * (-Real.log (Q i.succ)⁻¹.det + (S i * (Q i.succ)⁻¹).trace) =
        dagPrimalObj k S Q := (dagPrimalObj_def k S Q).symm
    have hdual : -(∑ e : G.arcSet, (digraphIncidence G 0 e • Y e * Γ⁻¹).trace) +
        ∑ i : Fin n, k i * (Real.log (-X i).det + (p : ℝ)) = dagDualObj G Γ k S Y := by
      rw [dagDualObj_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [X, B, neg_sub]
    dsimp only [arcTerm] at hdecomp ⊢
    linarith
  have hsum_zero_iff : dagDualObj G Γ k S Y = dagPrimalObj k S Q ↔
      (∀ i : Fin n, vtxGap i = 0) ∧ (∀ e : G.arcSet, arcTerm e = 0) := by
    constructor
    · intro heq
      have h0 : ∑ e : G.arcSet, arcTerm e + ∑ i : Fin n, vtxGap i = 0 := by linarith
      have harc0 : ∑ e : G.arcSet, arcTerm e = 0 := by
        have h1 : 0 ≤ ∑ e : G.arcSet, arcTerm e := Finset.sum_nonneg harc_nonneg
        have h2 : 0 ≤ ∑ i : Fin n, vtxGap i := Finset.sum_nonneg hvtx_nonneg
        linarith
      have hvtx0 : ∑ i : Fin n, vtxGap i = 0 := by linarith
      refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
      · exact (Finset.sum_eq_zero_iff_of_nonneg hvtx_nonneg).mp hvtx0 i (Finset.mem_univ i)
      · exact (Finset.sum_eq_zero_iff_of_nonneg harc_nonneg).mp harc0 e (Finset.mem_univ e)
    · rintro ⟨hvtx, harc⟩
      have h0 : ∑ e : G.arcSet, arcTerm e + ∑ i : Fin n, vtxGap i = 0 := by
        rw [Finset.sum_eq_zero fun e _ ↦ harc e, Finset.sum_eq_zero fun i _ ↦ hvtx i, add_zero]
      linarith
  rw [hsum_zero_iff]
  refine and_congr ?_ Iff.rfl
  rw [dagPrimalRecovery_eq_iff_stationarity k S Y hQ0]
  refine forall_congr' fun i ↦ ?_
  have hX_pd : (-X i).PosDef := by simpa only [X, B, neg_sub] using hscaled.2 i
  dsimp only [vtxGap]
  rw [mul_eq_zero, or_iff_right (hk i).ne', sub_eq_zero, eq_comm]
  rw [show -Real.log (Q i.succ)⁻¹.det + (-Real.log (-X i).det - (p : ℝ)) =
      -Real.log (Q i.succ)⁻¹.det + (-Real.log (-X i).det - (Fintype.card (Fin p) : ℝ)) by
    rw [Fintype.card_fin]]
  rw [Matrix.trace_mul_eq_neg_log_det_add_conjugate_iff (hPpd i.succ) hX_pd]
  constructor
  · intro hinv
    have heq := congrArg Inv.inv hinv
    rw [posDef_inv_inv_local (hQpd i.succ), posDef_inv_inv_local hX_pd] at heq
    have hneg := congrArg Neg.neg heq
    rw [neg_neg] at hneg
    exact hneg.symm
  · intro hstat
    have hneg : -X i = Q i.succ := by
      have heq := congrArg Neg.neg hstat
      simpa [X, B] using heq
    rw [hneg]

/-- **Explicit KKT stationarity and complementary slackness characterization**: for
primal-feasible `Q` and dual-feasible `Y`, zero duality gap
`dagDualObj G Γ k S Y = dagPrimalObj k S Q` holds if and only if
`(1 / k i) • ∑ e, digraphIncidence G i.succ e • Y e - S i = -(Q i.succ)` for all `i : Fin n`
and `(Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace = 0` for all `e : G.arcSet`. -/
theorem dagDualObj_eq_dagPrimalObj_iff_kkt_stationarity {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQ : dagPrimalFeasible G Γ Q)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y) :
    dagDualObj G Γ k S Y = dagPrimalObj k S Q ↔
      (∀ i : Fin n,
        (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e - S i = -(Q i.succ)) ∧
        ∀ e : G.arcSet, (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace = 0 := by
  have hQ0 : Q 0 = Γ := ((dagPrimalFeasible_iff).mp hQ).1
  rw [dagDualObj_eq_dagPrimalObj_iff_kkt hG hΓ hk hQ hY,
    dagPrimalRecovery_eq_iff_stationarity k S Y hQ0]

/-- At any primal minimizer `QHat` and any dual maximizer `YHat`, strong duality forces zero
duality gap `dagDualObj G Γ k S YHat = dagPrimalObj k S QHat`. -/
theorem dagDualObj_eq_dagPrimalObj_of_isMaxOn_of_isMinOn {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {QHat : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ}
    (hQHat : dagPrimalFeasible G Γ QHat)
    (hmin : IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat)
    {YHat : G.arcSet → Matrix (Fin p) (Fin p) ℝ}
    (hYHat : dagDualFeasible G k S YHat)
    (hmax : IsMaxOn (dagDualObj G Γ k S) {Y | dagDualFeasible G k S Y} YHat) :
    dagDualObj G Γ k S YHat = dagPrimalObj k S QHat := by
  have hS : ∀ i : Fin n, (S i).IsSymm := isSymm_S_of_dagDualFeasible hk hYHat
  have hstrong := strongDuality_dagPrimal_dagDual hG hΓ hk hS
  have hsup : ⨆ Y ∈ {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ | dagDualFeasible G k S Y},
      (dagDualObj G Γ k S Y : EReal) = (dagDualObj G Γ k S YHat : EReal) :=
    le_antisymm (iSup_le fun Y ↦ iSup_le fun hY ↦ EReal.coe_le_coe_iff.mpr (hmax hY))
      (le_iSup_of_le YHat (le_iSup_of_le hYHat le_rfl))
  have hinf : ⨅ Q ∈ {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ | dagPrimalFeasible G Γ Q},
      (dagPrimalObj k S Q : EReal) = (dagPrimalObj k S QHat : EReal) :=
    le_antisymm (iInf_le_of_le QHat (iInf_le_of_le hQHat le_rfl))
      (le_iInf fun Q ↦ le_iInf fun hQ ↦ EReal.coe_le_coe_iff.mpr (hmin hQ))
  rw [hsup, hinf, EReal.coe_eq_coe_iff] at hstrong
  exact hstrong

/-- **Exact primal recovery from any dual maximizer (equation `(7)`)**: for any dual-feasible
`YHat` maximizing `dagDualObj G Γ k S`, the recovered covariance family
`QHat = dagPrimalRecovery G Γ k S YHat` is primal-feasible, minimizes `dagPrimalObj k S`, and
satisfies complementary slackness on every arc of `G`. -/
theorem dagPrimalRecovery_isMinOn_of_isMaxOn_dagDualObj {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {YHat : G.arcSet → Matrix (Fin p) (Fin p) ℝ}
    (hYHat : dagDualFeasible G k S YHat)
    (hmax : IsMaxOn (dagDualObj G Γ k S) {Y | dagDualFeasible G k S Y} YHat) :
    dagPrimalFeasible G Γ (dagPrimalRecovery G Γ k S YHat) ∧
      IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q}
        (dagPrimalRecovery G Γ k S YHat) ∧
      ∀ e : G.arcSet,
        (YHat e * ((dagPrimalRecovery G Γ k S YHat e.1.1)⁻¹ -
          (dagPrimalRecovery G Γ k S YHat e.1.2)⁻¹)).trace = 0 := by
  obtain ⟨QHat, ⟨hQHat, hQHat_min⟩, -⟩ := existsUnique_isMinOn_dagPrimalObj hG hΓ hk S
  have hgap :=
    dagDualObj_eq_dagPrimalObj_of_isMaxOn_of_isMinOn hG hΓ hk hQHat hQHat_min hYHat hmax
  obtain ⟨hrec, hcomp⟩ := (dagDualObj_eq_dagPrimalObj_iff_kkt hG hΓ hk hQHat hYHat).mp hgap
  rw [← hrec]
  exact ⟨hQHat, hQHat_min, hcomp⟩

/-- **Uniqueness of primal recovery from any dual maximizer and primal minimizer**: if `QHat` is
any primal minimizer and `YHat` is any dual maximizer, then
`QHat = dagPrimalRecovery G Γ k S YHat`. -/
theorem dagPrimalRecovery_eq_of_isMaxOn_of_isMinOn {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {QHat : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ}
    (hQHat : dagPrimalFeasible G Γ QHat)
    (hmin : IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat)
    {YHat : G.arcSet → Matrix (Fin p) (Fin p) ℝ}
    (hYHat : dagDualFeasible G k S YHat)
    (hmax : IsMaxOn (dagDualObj G Γ k S) {Y | dagDualFeasible G k S Y} YHat) :
    QHat = dagPrimalRecovery G Γ k S YHat :=
  ((dagDualObj_eq_dagPrimalObj_iff_kkt hG hΓ hk hQHat hYHat).mp
    (dagDualObj_eq_dagPrimalObj_of_isMaxOn_of_isMinOn hG hΓ hk hQHat hmin hYHat hmax)).1

end KKTNecessityAndRecovery

end

end Papers.arxiv_2306_04084
