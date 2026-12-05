module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16607.Defs
public import Papers.arxiv_2303_16607.ReversibleGap
public import Papers.arxiv_2303_16607.ReversibleMixing
public import Papers.arxiv_2303_16607.Lookdown

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Spectral Gap Bounds for the Symmetric Inclusion Process

Formalization of Sections 1.1, 2, and 3 of Kim and Sau (arXiv:2303.16607) under standard Lean
axioms: spectral gaps `gapRW`, `gapSIPk`, and `gapSIP`, total-variation mixing bounds, eigenfunction
lifting, monotonicity of $\mathrm{gap}_k(G, \alpha)$, the creation operator $\mathfrak{a}_k^\dagger$
and orthogonal decomposition $L^2(\mu_{\alpha,k+1}) = \mathrm{Im}\,\mathfrak{a}_{k+1} \oplus_\perp
\mathrm{Ker}\,\mathfrak{a}_k^\dagger$, Dirichlet form decomposition, Courant–Fischer eigenvalue
and gap comparison for shifted random walks, the universal spectral gap inequalities, and the
Aldous-type spectral gap identity for $\alpha_{\min} \ge 1$.

## Main declarations

* `gapRW`, `gapSIPk`, `gapSIP`: spectral gaps of $\mathrm{RW}(G, \alpha)$ and
  $\mathrm{SIP}_k(G, \alpha)$.
* `sip_tvDist_upper_bound`, `sip_tvDist_lower_bound`: continuous-time total-variation mixing bounds.
* `liftOneEigenfun`, `neg_sipGen_liftOneEigenfun`, `gapSIPk_antitone`, `gapSIP_le_gapRW`:
  eigenfunction lifting and upper bound.
* `creOp`, `l2Inner_annOp_eq`, `range_annOp_inf_ker_creOp_eq_bot`,
  `range_annOp_sup_ker_creOp_eq_top`, `creOp_sipGen`, `neg_sipGen_add_eq_smul_iff`:
  creation operator, adjointness, orthogonal decomposition, intertwining, and eigenfunction
  decomposition.
* `revDirichletForm_sip_eq_sum_rw`, `lem_dirichlet_form_decomposition`,
  `eigenvaluesInc_rw_shift_ge`, `inf_gapRW_shift_ge`: Dirichlet form decomposition and
  Courant–Fischer comparison.
* `gapSIPk_lower_bound`, `spectral_gap_SIP`, `aldous_identity_SIP`: main spectral gap bounds and
  Aldous-type identity.
-/

public section

noncomputable section

open scoped BigOperators Matrix InnerProductSpace
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2303_16607

/-! ### 1. Reversibility bundles, spectral gap definitions, and mixing bounds -/

section GapDefinitions

/-- Reversibility bundle for `rwRate c α` with unnormalized weights `α`. -/
theorem isReversibleRate_rwRate_alpha {V : Type*} {c : V → V → ℝ} {α : V → ℝ}
    (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) :
    IsReversibleRate (rwRate c α) α :=
  isReversibleRate_iff.mpr
    ⟨hα, hasNonnegOffDiag_rwRate hc_nonneg fun x ↦ (hα x).le, rwRate_detailed_balance hc_symm⟩

/-- Reversibility bundle for `rwRate c α` with normalized stationary distribution `rwProb α`. -/
theorem isReversibleRate_rwRate {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) :
    IsReversibleRate (rwRate c α) (rwProb α) :=
  isReversibleRate_iff.mpr
    ⟨rwProb_pos hα, hasNonnegOffDiag_rwRate hc_nonneg fun x ↦ (hα x).le,
      rwProb_detailed_balance hc_symm⟩

/-- Reversibility bundle for `sipRate c α k` with invariant distribution `sipMeasure α k`. -/
theorem isReversibleRate_sipRate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) :
    IsReversibleRate (sipRate c α k) (sipMeasure α k) :=
  isReversibleRate_iff.mpr
    ⟨fun η ↦ sipMeasure_pos hα η, hasNonnegOffDiag_sipRate k hc_nonneg hα,
      fun η ζ ↦ sipMeasure_detailed_balance hc_symm hα η ζ⟩

/-- Spectral gap $\mathrm{gap}_{\mathrm{RW}}(G, \alpha)$ of the weighted random walk
$\mathrm{RW}(G, \alpha)$. -/
def gapRW {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) : ℝ :=
  revSpectralGap (rwRate c α) (rwProb α)

/-- Definitional expansion of `gapRW`. -/
theorem gapRW_def {V : Type*} [Fintype V] :
    gapRW (V := V) = fun c α ↦ revSpectralGap (rwRate c α) (rwProb α) := by rfl

/-- Evaluation formula for `gapRW`. -/
@[simp]
theorem gapRW_apply {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    gapRW c α = revSpectralGap (rwRate c α) (rwProb α) := by rfl

/-- `gapRW c α` agrees with the spectral gap computed against the unnormalized weights `α`. -/
theorem gapRW_eq_revSpectralGap_alpha {V : Type*} [Fintype V] [Nonempty V] (c : V → V → ℝ)
    {α : V → ℝ} (hα : ∀ x, 0 < α x) :
    gapRW c α = revSpectralGap (rwRate c α) α := by
  have hrw : rwProb α = (alphaSum α)⁻¹ • α := by
    ext x; simp [rwProb_def, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [gapRW_apply, hrw, revSpectralGap_invariant_smul (inv_pos.mpr (alphaSum_pos hα))]

/-- Nonnegativity of `gapRW c α`. -/
theorem gapRW_nonneg {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) :
    0 ≤ gapRW c α :=
  revSpectralGap_nonneg (isReversibleRate_rwRate hc_symm hc_nonneg hα)

/-- On a subsingleton vertex set, `gapRW c α = 0`. -/
theorem gapRW_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (c : V → V → ℝ) (α : V → ℝ) : gapRW c α = 0 :=
  revSpectralGap_eq_zero_of_subsingleton (rwRate c α) (rwProb α)

private theorem preconnected_fromRel_of_supportGraph {S : Type*} {q : S → S → ℝ}
    (hconn : (supportGraph q).Preconnected) :
    (SimpleGraph.fromRel fun x y : S ↦ x ≠ y ∧ 0 < q x y).Preconnected :=
  hconn.mono fun _ _ hxy ↦ (SimpleGraph.fromRel_adj ..).mpr
    (by rw [supportGraph_adj] at hxy; exact ⟨hxy.1, Or.inl ⟨hxy.1, hxy.2.1⟩⟩)

/-- Strict positivity of `gapRW c α` on a connected graph with at least two vertices. -/
theorem gapRW_pos {V : Type*} [Fintype V] [Nontrivial V] {c : V → V → ℝ} {α : V → ℝ}
    (hG : (supportGraph c).Connected) (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) :
    0 < gapRW c α :=
  revSpectralGap_pos_of_preconnected (isReversibleRate_rwRate hc_symm hc_nonneg hα)
    (preconnected_fromRel_of_supportGraph (supportGraph_rwRate_connected hG hα).preconnected)

/-- Spectral gap $\mathrm{gap}_k(G, \alpha)$ of the $k$-particle symmetric inclusion process
$\mathrm{SIP}_k(G, \alpha)$. -/
def gapSIPk {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) (k : ℕ) : ℝ :=
  revSpectralGap (sipRate c α k) (sipMeasure α k)

/-- Definitional expansion of `gapSIPk`. -/
theorem gapSIPk_def {V : Type*} [Fintype V] [DecidableEq V] :
    gapSIPk (V := V) = fun c α k ↦ revSpectralGap (sipRate c α k) (sipMeasure α k) := by rfl

/-- Evaluation formula for `gapSIPk`. -/
@[simp]
theorem gapSIPk_apply {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) (k : ℕ) :
    gapSIPk c α k = revSpectralGap (sipRate c α k) (sipMeasure α k) := by rfl

/-- Nonnegativity of `gapSIPk c α k`. -/
theorem gapSIPk_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (k : ℕ) (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) : 0 ≤ gapSIPk c α k :=
  revSpectralGap_nonneg (isReversibleRate_sipRate k hc_symm hc_nonneg hα)

/-- If `V` is nontrivial and `1 ≤ k`, then `Xi V k` is nontrivial. -/
theorem nontrivial_xi {V : Type*} [Fintype V] [Nontrivial V] {k : ℕ}
    (hk : 1 ≤ k) : Nontrivial (Xi V k) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  exact ⟨⟨singleSite a k, singleSite b k, fun h ↦ hab ((singleSite_inj (by omega)).mp h)⟩⟩

/-- If `V` is subsingleton, then `Xi V k` is subsingleton. -/
theorem subsingleton_xi {V : Type*} [Fintype V] [Subsingleton V] (k : ℕ) :
    Subsingleton (Xi V k) := by
  have heq (η : Xi V k) (x : V) : η x = k := by
    have hs := η.sum_coe_eq
    rwa [sum_eq_single x (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
      (fun h ↦ absurd (mem_univ x) h)] at hs
  exact ⟨fun η ζ ↦ Xi.ext fun x ↦ (heq η x).trans (heq ζ x).symm⟩

/-- Strict positivity of `gapSIPk c α k` for `1 ≤ k` on a connected nontrivial graph. -/
theorem gapSIPk_pos {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {c : V → V → ℝ}
    {α : V → ℝ} {k : ℕ} (hk : 1 ≤ k) (hG : (supportGraph c).Connected)
    (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) :
    0 < gapSIPk c α k := by
  have : Nontrivial (Xi V k) := nontrivial_xi hk
  exact revSpectralGap_pos_of_preconnected (isReversibleRate_sipRate k hc_symm hc_nonneg hα)
    (preconnected_fromRel_of_supportGraph (supportGraph_sipRate_preconnected hG hα k))

/-- On a subsingleton vertex set, `gapSIPk c α k = 0`. -/
theorem gapSIPk_eq_zero_of_subsingleton {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    (c : V → V → ℝ) (α : V → ℝ) (k : ℕ) : gapSIPk c α k = 0 := by
  have : Subsingleton (Xi V k) := subsingleton_xi k
  exact revSpectralGap_eq_zero_of_subsingleton (sipRate c α k) (sipMeasure α k)

/-- With zero particles, `gapSIPk c α 0 = 0`. -/
theorem gapSIPk_zero {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) :
    gapSIPk c α 0 = 0 :=
  revSpectralGap_eq_zero_of_subsingleton (sipRate c α 0) (sipMeasure α 0)

/-- Transporting `l2Inner` along `equivXiOne : Xi V 1 ≃ V` identifies `sipMeasure α 1` with
`rwProb α`. -/
theorem l2Inner_sipMeasure_one_eq_rwProb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (f g : Xi V 1 → ℝ) :
    l2Inner (sipMeasure α 1) f g =
      l2Inner (rwProb α) (fun x ↦ f (singleSite x 1)) (fun x ↦ g (singleSite x 1)) := by
  rw [l2Inner_def, l2Inner_def, ← Equiv.sum_comp (equivXiOne (V := V)).symm]
  exact sum_congr rfl fun x _ ↦ by rw [equivXiOne_symm_apply, sipMeasure_one_eq_rwProb hα x]

/-- Transporting `revMean` along `equivXiOne` identifies `sipMeasure α 1` with `rwProb α`. -/
theorem revMean_sipMeasure_one_eq_rwProb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (f : Xi V 1 → ℝ) :
    revMean (sipMeasure α 1) f = revMean (rwProb α) (fun x ↦ f (singleSite x 1)) := by
  rw [revMean_eq_sum_of_sum_eq_one (sum_sipMeasure_eq_one hα 1),
    revMean_eq_sum_of_sum_eq_one (isProbDist_rwProb hα).sum_eq_one,
    ← Equiv.sum_comp (equivXiOne (V := V)).symm]
  exact sum_congr rfl fun x _ ↦ by rw [equivXiOne_symm_apply, sipMeasure_one_eq_rwProb hα x]

/-- Transporting `revVar` along `equivXiOne` identifies `sipMeasure α 1` with `rwProb α`. -/
theorem revVar_sipMeasure_one_eq_rwProb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (f : Xi V 1 → ℝ) :
    revVar (sipMeasure α 1) f = revVar (rwProb α) (fun x ↦ f (singleSite x 1)) := by
  rw [revVar_apply, revVar_apply, l2Inner_sipMeasure_one_eq_rwProb hα,
    revMean_sipMeasure_one_eq_rwProb hα]

/-- Transporting `revDirichletForm` along `equivXiOne` identifies `SIP_1` with `RW`. -/
theorem revDirichletForm_sip_one_eq_rw {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (c : V → V → ℝ) {α : V → ℝ} (hα : ∀ x, 0 < α x) (f : Xi V 1 → ℝ) :
    revDirichletForm (sipRate c α 1) (sipMeasure α 1) f =
      revDirichletForm (rwRate c α) (rwProb α) (fun x ↦ f (singleSite x 1)) := by
  rw [revDirichletForm_apply, revDirichletForm_apply, l2Inner_sipMeasure_one_eq_rwProb hα]
  congr 1; ext x
  simp only [Pi.neg_apply, ← sipGen_eq_jumpGenerator, ← rwGen_eq_jumpGenerator,
    sipGen_one_eq_rwGen]

/-- The single-particle spectral gap `gapSIPk c α 1` equals the random-walk spectral gap
`gapRW c α`. -/
theorem gapSIPk_one_eq_gapRW {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (c : V → V → ℝ) {α : V → ℝ} (hα : ∀ x, 0 < α x) :
    gapSIPk c α 1 = gapRW c α := by
  rw [gapSIPk_apply, gapRW_apply, revSpectralGap_def, revSpectralGap_def]
  dsimp only; congr 1; ext r; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨f, ⟨η₁, η₂, hne⟩, rfl⟩
    refine ⟨fun x ↦ f (singleSite x 1), ⟨equivXiOne η₁, equivXiOne η₂, ?_⟩, ?_⟩
    · change f (singleSite (equivXiOne η₁) 1) ≠ f (singleSite (equivXiOne η₂) 1)
      rwa [singleSite_equivXiOne, singleSite_equivXiOne]
    · rw [revDirichletForm_sip_one_eq_rw c hα, revVar_sipMeasure_one_eq_rwProb hα]
  · rintro ⟨φ, ⟨x₁, x₂, hne⟩, rfl⟩
    refine ⟨fun η ↦ φ (equivXiOne η), ⟨singleSite x₁ 1, singleSite x₂ 1, ?_⟩, ?_⟩
    · simpa only [equivXiOne_singleSite] using hne
    · rw [revDirichletForm_sip_one_eq_rw c hα, revVar_sipMeasure_one_eq_rwProb hα]
      simp only [equivXiOne_singleSite]

/-- Spectral gap of the symmetric inclusion process, $\mathrm{gap}_{\mathrm{SIP}}(G, \alpha) =
\inf_{k \ge 2} \mathrm{gap}_k(G, \alpha)$. -/
def gapSIP {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℕ, 2 ≤ k ∧ r = gapSIPk c α k}

/-- Definitional expansion of `gapSIP`. -/
theorem gapSIP_def {V : Type*} [Fintype V] [DecidableEq V] :
    gapSIP (V := V) = fun c α ↦ sInf {r : ℝ | ∃ k : ℕ, 2 ≤ k ∧ r = gapSIPk c α k} := by rfl

/-- Indexed infimum expression `gapSIP c α = ⨅ m : ℕ, gapSIPk c α (m + 2)`. -/
theorem gapSIP_eq_ciInf {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) :
    gapSIP c α = ⨅ m : ℕ, gapSIPk c α (m + 2) := by
  rw [gapSIP_def, iInf]; dsimp only; congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k - 2, by rw [Nat.sub_add_cancel hk, h]⟩,
    fun ⟨m, h⟩ ↦ ⟨m + 2, Nat.le_add_left 2 m, h.symm⟩⟩

/-- `gapSIP c α` is bounded above by `gapSIPk c α k` for every `2 ≤ k`. -/
theorem gapSIP_le_gapSIPk {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) {k : ℕ} (hk : 2 ≤ k) :
    gapSIP c α ≤ gapSIPk c α k :=
  csInf_le ⟨0, fun _ ⟨m, _, hr⟩ ↦ hr ▸ gapSIPk_nonneg m hc_symm hc_nonneg hα⟩ ⟨k, hk, rfl⟩

/-- Lower bound criterion for `gapSIP c α`. -/
theorem le_gapSIP {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ} {α : V → ℝ} {r : ℝ}
    (hr : ∀ k : ℕ, 2 ≤ k → r ≤ gapSIPk c α k) : r ≤ gapSIP c α :=
  le_csInf ⟨gapSIPk c α 2, 2, le_rfl, rfl⟩ fun _ ⟨k, hk, h⟩ ↦ h ▸ hr k hk

/-- Nonnegativity of `gapSIP c α`. -/
theorem gapSIP_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) : 0 ≤ gapSIP c α :=
  le_gapSIP fun k _ ↦ gapSIPk_nonneg k hc_symm hc_nonneg hα

/-- On a subsingleton vertex set, `gapSIP c α = 0`. -/
theorem gapSIP_eq_zero_of_subsingleton {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    (c : V → V → ℝ) (α : V → ℝ) : gapSIP c α = 0 := by
  rw [gapSIP_def]; dsimp only
  have hset : {r : ℝ | ∃ k : ℕ, 2 ≤ k ∧ r = gapSIPk c α k} = {0} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨k, _, h⟩ ↦ h ▸ gapSIPk_eq_zero_of_subsingleton c α k,
      fun h ↦ ⟨2, le_rfl, h.trans (gapSIPk_eq_zero_of_subsingleton c α 2).symm⟩⟩
  rw [hset, csInf_singleton]

/-- Total-variation upper bound in vector form for $\mathrm{SIP}_k(G, \alpha)$. -/
theorem sip_two_mul_tvDistVec_upper_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) {t : ℝ} (ht : 0 ≤ t) :
    univ.sup' univ_nonempty
        (fun η : Xi V k ↦ 2 * tvDistVec (jumpTransitionDist (sipRate c α k) t η)
          (sipMeasure α k)) ≤
      (univ.inf' univ_nonempty (sipMeasure α k)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-gapSIPk c α k * t) := by
  refine sup'_le _ _ fun η _ ↦ ?_
  have hmin : 0 < univ.inf' univ_nonempty (sipMeasure α k) :=
    (lt_inf'_iff univ_nonempty).mpr fun ζ _ ↦ sipMeasure_pos hα ζ
  have hrpow : (sipMeasure α k η) ^ (-(1 / 2 : ℝ)) ≤
      (univ.inf' univ_nonempty (sipMeasure α k)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (sipMeasure_nonneg hα η), Real.rpow_neg hmin.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hmin _)
      (Real.rpow_le_rpow hmin.le (inf'_le (sipMeasure α k) (mem_univ η)) (by norm_num))
  exact (two_mul_tvDistVec_jumpTransitionDist_le (isProbDist_sipMeasure hα k)
    (isReversibleRate_sipRate k hc_symm hc_nonneg hα) ht η).trans
    (mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _))

/-- Measure-theoretic total-variation upper bound for $\mathrm{SIP}_k(G, \alpha)$. -/
theorem sip_tvDist_upper_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) {t : ℝ} (ht : 0 ≤ t) :
    univ.sup' univ_nonempty (fun η : Xi V k ↦
        tvDist (isProbDist_jumpTransitionDist (hasNonnegOffDiag_sipRate k hc_nonneg hα) ht
          η).toPMF.toMeasure (isProbDist_sipMeasure hα k).toPMF.toMeasure) ≤
      (univ.inf' univ_nonempty (sipMeasure α k)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-gapSIPk c α k * t) := by
  have heq : (fun η : Xi V k ↦
      tvDist (isProbDist_jumpTransitionDist (hasNonnegOffDiag_sipRate k hc_nonneg hα) ht
        η).toPMF.toMeasure (isProbDist_sipMeasure hα k).toPMF.toMeasure) =
      fun η : Xi V k ↦ 2 * tvDistVec (jumpTransitionDist (sipRate c α k) t η) (sipMeasure α k) :=
    funext fun η ↦ (two_mul_tvDistVec_eq_tvDist
      (isProbDist_jumpTransitionDist (hasNonnegOffDiag_sipRate k hc_nonneg hα) ht η)
      (isProbDist_sipMeasure hα k)).symm
  rw [heq]; exact sip_two_mul_tvDistVec_upper_bound k hc_symm hc_nonneg hα ht

/-- Total-variation lower bound in vector form for $\mathrm{SIP}_k(G, \alpha)$ (`1 ≤ k`). -/
theorem sip_two_mul_tvDistVec_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {c : V → V → ℝ} {α : V → ℝ} {k : ℕ} (hk : 1 ≤ k) (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) (t : ℝ) :
    Real.exp (-gapSIPk c α k * t) ≤
      univ.sup' univ_nonempty (fun η : Xi V k ↦
        2 * tvDistVec (jumpTransitionDist (sipRate c α k) t η) (sipMeasure α k)) := by
  have : Nontrivial (Xi V k) := nontrivial_xi hk
  exact exp_neg_gap_le_sup_two_mul_tvDistVec (isProbDist_sipMeasure hα k)
    (isReversibleRate_sipRate k hc_symm hc_nonneg hα) t

/-- Measure-theoretic total-variation lower bound for $\mathrm{SIP}_k(G, \alpha)$ (`1 ≤ k`). -/
theorem sip_tvDist_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {c : V → V → ℝ} {α : V → ℝ} {k : ℕ} (hk : 1 ≤ k) (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-gapSIPk c α k * t) ≤
      univ.sup' univ_nonempty (fun η : Xi V k ↦
        tvDist (isProbDist_jumpTransitionDist (hasNonnegOffDiag_sipRate k hc_nonneg hα) ht
          η).toPMF.toMeasure (isProbDist_sipMeasure hα k).toPMF.toMeasure) := by
  have : Nontrivial (Xi V k) := nontrivial_xi hk
  exact exp_neg_gap_le_sup_tvDist (isProbDist_sipMeasure hα k)
    (isReversibleRate_sipRate k hc_symm hc_nonneg hα) ht

end GapDefinitions

/-! ### 2. Eigenfunction lifting and upper bound on the spectral gap -/

section UpperBound

/-- Single-particle eigenfunction lift $f_{\psi, k}(\eta) = \sum_{x \in V} \psi(x)\, \eta_x$. -/
def liftOneEigenfun {V : Type*} [Fintype V] (ψ : V → ℝ) (k : ℕ) (η : Xi V k) : ℝ :=
  ∑ x : V, ψ x * (η x : ℝ)

/-- Definitional expansion of `liftOneEigenfun`. -/
theorem liftOneEigenfun_def {V : Type*} [Fintype V] (ψ : V → ℝ) (k : ℕ) :
    liftOneEigenfun ψ k = fun η ↦ ∑ x : V, ψ x * (η x : ℝ) := by rfl

/-- Pointwise evaluation formula for `liftOneEigenfun`. -/
@[simp, grind =]
theorem liftOneEigenfun_apply {V : Type*} [Fintype V] (ψ : V → ℝ) (k : ℕ) (η : Xi V k) :
    liftOneEigenfun ψ k η = ∑ x : V, ψ x * (η x : ℝ) := by rfl

/-- Relation between `liftOneEigenfun` and the iterated annihilation operator `annIter V 1 m`:
$f_{\psi, 1 + m}(\eta) = (m!)^{-1} (\mathfrak{a}_{1+m} \circ \cdots \circ \mathfrak{a}_2) g(\eta)$
where $g(\delta_x) = \psi(x)$. -/
theorem liftOneEigenfun_eq_annIter {V : Type*} [Fintype V] [DecidableEq V] (ψ : V → ℝ)
    (m : ℕ) (η : Xi V (1 + m)) :
    liftOneEigenfun ψ (1 + m) η =
      ((m.factorial : ℝ)⁻¹) * annIter V 1 m (fun ξ : Xi V 1 ↦ ψ (equivXiOne ξ)) η := by
  rw [annIter_one_apply, liftOneEigenfun_apply,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
  exact sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Evaluation of `liftOneEigenfun ψ k` at a single-site configuration `singleSite x k`. -/
theorem liftOneEigenfun_singleSite {V : Type*} [Fintype V] [DecidableEq V] (ψ : V → ℝ)
    (k : ℕ) (x : V) : liftOneEigenfun ψ k (singleSite x k) = (k : ℝ) * ψ x := by
  rw [liftOneEigenfun_apply, sum_eq_single x (fun y _ hy ↦ by simp [hy])
    (fun h ↦ absurd (mem_univ x) h), singleSite_self, mul_comm]

/-- If `1 ≤ k` and `ψ ≠ 0`, then `liftOneEigenfun ψ k ≠ 0`. -/
theorem liftOneEigenfun_ne_zero {V : Type*} [Fintype V] {ψ : V → ℝ}
    (hψ : ψ ≠ 0) {k : ℕ} (hk : 1 ≤ k) : liftOneEigenfun ψ k ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hψ
  intro h0; have hev := congrFun h0 (singleSite x k)
  rw [liftOneEigenfun_singleSite, Pi.zero_apply] at hev
  exact hx ((mul_eq_zero.mp hev).resolve_left (Nat.cast_ne_zero.mpr (by omega)))

/-- If `1 ≤ k` and `ψ` is nonconstant, then `liftOneEigenfun ψ k` is nonconstant. -/
theorem liftOneEigenfun_nonconst {V : Type*} [Fintype V] {ψ : V → ℝ}
    (hψ : ∃ x y : V, ψ x ≠ ψ y) {k : ℕ} (hk : 1 ≤ k) :
    ∃ η ζ : Xi V k, liftOneEigenfun ψ k η ≠ liftOneEigenfun ψ k ζ := by
  classical
  obtain ⟨x, y, hxy⟩ := hψ
  refine ⟨singleSite x k, singleSite y k, ?_⟩
  rw [liftOneEigenfun_singleSite, liftOneEigenfun_singleSite]
  exact fun h ↦ hxy (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) h)

private theorem neg_sipGen_liftOneEigenfun_one_add {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (α : V → ℝ) {ψ : V → ℝ} {lam : ℝ}
    (heig : -rwGen c α ψ = lam • ψ) (m : ℕ) :
    -sipGen c α (1 + m) (liftOneEigenfun ψ (1 + m)) = lam • liftOneEigenfun ψ (1 + m) := by
  let g : Xi V 1 → ℝ := fun ξ ↦ ψ (equivXiOne ξ)
  have hg_eig : -sipGen c α 1 g = lam • g := by
    ext ξ; rw [Pi.neg_apply, (singleSite_equivXiOne ξ).symm, sipGen_one_eq_rwGen,
      show (fun y ↦ g (singleSite y 1)) = ψ from funext fun y ↦ by simp [g]]
    simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, g, equivXiOne_singleSite] using
      congrFun heig (equivXiOne ξ)
  have hl_eq : liftOneEigenfun ψ (1 + m) = ((m.factorial : ℝ)⁻¹) • annIter V 1 m g := by
    ext η; rw [liftOneEigenfun_eq_annIter, Pi.smul_apply, smul_eq_mul]
  rw [hl_eq, sipGen_eq_jumpGenerator, jumpGenerator_smul, ← sipGen_eq_jumpGenerator,
    ← annIter_sipGen hc_symm α 1 m g,
    show -(((m.factorial : ℝ)⁻¹) • annIter V 1 m (sipGen c α 1 g)) =
      ((m.factorial : ℝ)⁻¹) • annIter V 1 m (-sipGen c α 1 g) by rw [map_neg, smul_neg],
    hg_eig, map_smul, smul_comm]

private theorem neg_sipGen_liftOneEigenfun_eq_cast {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α ψ : V → ℝ} {lam : ℝ} {a b : ℕ} (hab : a = b)
    (h : -sipGen c α a (liftOneEigenfun ψ a) = lam • liftOneEigenfun ψ a) :
    -sipGen c α b (liftOneEigenfun ψ b) = lam • liftOneEigenfun ψ b := by subst hab; exact h

/-- Lifting eigenfunctions of `-rwGen c α` to eigenfunctions of `-sipGen c α k` with the same
eigenvalue. -/
theorem neg_sipGen_liftOneEigenfun {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    (hc_symm : ∀ x y, c x y = c y x) (α : V → ℝ) {ψ : V → ℝ} {lam : ℝ}
    (heig : -rwGen c α ψ = lam • ψ) (k : ℕ) :
    -sipGen c α k (liftOneEigenfun ψ k) = lam • liftOneEigenfun ψ k := by
  cases k with
  | zero =>
    ext η; rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sipGen_zero,
      show liftOneEigenfun ψ 0 η = 0 from
        sum_eq_zero fun x _ ↦ by simp [Nat.le_zero.mp (η.le_total x)]]
    ring
  | succ m =>
    exact neg_sipGen_liftOneEigenfun_eq_cast (add_comm 1 m)
      (neg_sipGen_liftOneEigenfun_one_add hc_symm α heig m)

/-- Evaluating `annIter V ℓ m` on a constant function yields a positive multiple of that constant.
-/
theorem annIter_const {V : Type*} [Fintype V] [DecidableEq V] (ℓ m : ℕ) (r : ℝ) :
    annIter V ℓ m (fun _ ↦ r) = fun _ ↦ (∏ i ∈ range m, ((ℓ + i : ℕ) + 1 : ℝ)) * r := by
  induction m with
  | zero => ext η; simp
  | succ m ih =>
    ext η; rw [annIter_succ_apply, ih, annOp_const, prod_range_succ]; simp only [Nat.cast_add]; ring

/-- The iterated annihilation operator preserves nonconstancy when `V` is nonempty. -/
theorem annIter_nonconst {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {ℓ m : ℕ}
    {g : Xi V ℓ → ℝ} (hg : ∃ η ζ : Xi V ℓ, g η ≠ g ζ) :
    ∃ η ζ : Xi V (ℓ + m), annIter V ℓ m g η ≠ annIter V ℓ m g ζ := by
  by_contra hconst; push Not at hconst
  obtain ⟨η₀⟩ := (inferInstance : Nonempty (Xi V (ℓ + m)))
  set P : ℝ := ∏ i ∈ range m, ((ℓ + i : ℕ) + 1 : ℝ)
  have hP_pos : 0 < P := prod_pos fun i _ ↦ by positivity
  have hg_eq : g = fun _ ↦ annIter V ℓ m g η₀ / P := annIter_injective ℓ m <| funext fun η ↦ by
    rw [annIter_const, mul_div_cancel₀ _ hP_pos.ne']; exact hconst η η₀
  obtain ⟨η, ζ, hne⟩ := hg; exact hne (by rw [hg_eq])

private theorem gapSIPk_add_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℕ) :
    gapSIPk c α (ℓ + m) ≤ gapSIPk c α ℓ := by
  by_cases hnt : Nontrivial V
  · have : Nontrivial (Xi V ℓ) := nontrivial_xi hℓ
    obtain ⟨g, _, hg_nc, _, hg_eig⟩ :=
      exists_eigenfunction_revSpectralGap (isReversibleRate_sipRate ℓ hc_symm hc_nonneg hα)
    refine revSpectralGap_le_eigenvalue_of_nonconst
      (isReversibleRate_sipRate (ℓ + m) hc_symm hc_nonneg hα) (annIter_nonconst hg_nc) ?_
    rw [← sipGen_eq_jumpGenerator, ← annIter_sipGen hc_symm α ℓ m g, ← map_neg,
      sipGen_eq_jumpGenerator, hg_eig, map_smul, gapSIPk_apply]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [gapSIPk_eq_zero_of_subsingleton, gapSIPk_eq_zero_of_subsingleton]

/-- Monotonicity of $\mathrm{gap}_k(G, \alpha)$ in the particle number: for $1 \le \ell \le k$,
$\mathrm{gap}_k(G, \alpha) \le \mathrm{gap}_\ell(G, \alpha)$. -/
theorem gapSIPk_antitone {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    gapSIPk c α k ≤ gapSIPk c α ℓ := by
  rw [← Nat.add_sub_of_le hℓk]; exact gapSIPk_add_le hc_symm hc_nonneg hα hℓ (k - ℓ)

/-- Upper bound on each $k$-particle spectral gap: $\mathrm{gap}_k(G, \alpha) \le
\mathrm{gap}_{\mathrm{RW}}(G, \alpha)$ for all $1 \le k$. -/
theorem gapSIPk_le_gapRW {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) {k : ℕ} (hk : 1 ≤ k) : gapSIPk c α k ≤ gapRW c α := by
  rw [← gapSIPk_one_eq_gapRW c hα]; exact gapSIPk_antitone hc_symm hc_nonneg hα le_rfl hk

/-- Upper bound on the SIP spectral gap: $\mathrm{gap}_{\mathrm{SIP}}(G, \alpha) \le
\mathrm{gap}_{\mathrm{RW}}(G, \alpha)$. -/
theorem gapSIP_le_gapRW {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) : gapSIP c α ≤ gapRW c α :=
  (gapSIP_le_gapSIPk hc_symm hc_nonneg hα le_rfl).trans
    (gapSIPk_le_gapRW hc_symm hc_nonneg hα (by omega))

end UpperBound

/-! ### 3. Creation operator, orthogonal decomposition, and eigenfunction splitting -/

section CreationOperator

/-- Creation operator $\mathfrak{a}_k^\dagger : \mathbb{R}^{\Xi_{k+1}} \to \mathbb{R}^{\Xi_k}$
given by $(\mathfrak{a}_k^\dagger f)(\xi) = \sum_{x \in V} (\xi_x + \alpha_x) f(\xi + \delta_x)$.
-/
def creOp (V : Type*) [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ) :
    (Xi V (k + 1) → ℝ) →ₗ[ℝ] (Xi V k → ℝ) where
  toFun f ξ := ∑ x : V, ((ξ x : ℝ) + α x) * f (addSite ξ x)
  map_add' _ _ := by ext ξ; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    ext ξ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

/-- Definitional expansion of `creOp`. -/
theorem creOp_def (V : Type*) [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ) :
    (creOp V α k : (Xi V (k + 1) → ℝ) → (Xi V k → ℝ)) =
      fun f ξ ↦ ∑ x : V, ((ξ x : ℝ) + α x) * f (addSite ξ x) := by rfl

/-- Pointwise evaluation formula for `creOp`. -/
@[simp, grind =]
theorem creOp_apply {V : Type*} [Fintype V] [DecidableEq V] (α : V → ℝ) (k : ℕ)
    (f : Xi V (k + 1) → ℝ) (ξ : Xi V k) :
    creOp V α k f ξ = ∑ x : V, ((ξ x : ℝ) + α x) * f (addSite ξ x) := by rfl

/-- Adjoint identity between the annihilation and creation operators:
$\langle \mathfrak{a}_{k+1} g, f \rangle_{\alpha, k+1} =
\frac{k + 1}{|\alpha| + k} \langle g, \mathfrak{a}_k^\dagger f \rangle_{\alpha, k}$. -/
theorem l2Inner_annOp_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ x, 0 < α x) (k : ℕ) (g : Xi V k → ℝ) (f : Xi V (k + 1) → ℝ) :
    l2Inner (sipMeasure α (k + 1)) (annOp V k g) f =
      (((k : ℝ) + 1) / (alphaSum α + k)) * l2Inner (sipMeasure α k) g (creOp V α k f) := by
  have h1 : l2Inner (sipMeasure α (k + 1)) (annOp V k g) f =
      ∑ x : V, ∑ η : Xi V (k + 1),
        (if hx : 1 ≤ η x then sipMeasure α (k + 1) η * f η * g (subSite η hx) else 0) *
          (η x : ℝ) := by
    rw [l2Inner_def, ← sum_comm]
    refine sum_congr rfl fun η _ ↦ ?_
    rw [annOp_apply, sum_mul, mul_sum]
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  have h2 (x : V) :
      (∑ η : Xi V (k + 1),
        (if hx : 1 ≤ η x then sipMeasure α (k + 1) η * f η * g (subSite η hx) else 0) *
          (η x : ℝ)) =
      ∑ ξ : Xi V k, (((k : ℝ) + 1) / (alphaSum α + k)) * sipMeasure α k ξ *
        (g ξ * (((ξ x : ℝ) + α x) * f (addSite ξ x))) := by
    rw [sum_mul_nat_eq_sum_addSite k x]; refine sum_congr rfl fun ξ _ ↦ ?_
    rw [dite_eq_left (by simp : 1 ≤ addSite ξ x x), subSite_addSite]
    calc sipMeasure α (k + 1) (addSite ξ x) * f (addSite ξ x) * g ξ * ((ξ x : ℝ) + 1)
        = (sipMeasure α (k + 1) (addSite ξ x) * ((ξ x : ℝ) + 1)) * (g ξ * f (addSite ξ x)) := by
          ring
      _ = (((k : ℝ) + 1) / (alphaSum α + k)) * sipMeasure α k ξ *
            (g ξ * (((ξ x : ℝ) + α x) * f (addSite ξ x))) := by
          rw [sipMeasure_addSite_eq hα ξ x]; ring
  rw [h1]; simp_rw [h2]; rw [sum_comm, l2Inner_def, mul_sum]
  refine sum_congr rfl fun ξ _ ↦ ?_
  rw [creOp_apply, mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonality of `range (annOp V k)` and `ker (creOp V α k)` in $L^2(\mu_{\alpha, k+1})$. -/
theorem l2Inner_eq_zero_of_mem_range_annOp_of_mem_ker_creOp {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x) {k : ℕ} {f g : Xi V (k + 1) → ℝ}
    (hf : f ∈ LinearMap.range (annOp V k)) (hg : g ∈ LinearMap.ker (creOp V α k)) :
    l2Inner (sipMeasure α (k + 1)) f g = 0 := by
  obtain ⟨h, rfl⟩ := hf; rw [l2Inner_annOp_eq hα k h g, LinearMap.mem_ker.mp hg]; simp [l2Inner_def]

/-- Trivial intersection $\mathrm{Im}\,\mathfrak{a}_{k+1} \cap \mathrm{Ker}\,\mathfrak{a}_k^\dagger
= \{0\}$. -/
theorem range_annOp_inf_ker_creOp_eq_bot {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (k : ℕ) :
    LinearMap.range (annOp V k) ⊓ LinearMap.ker (creOp V α k) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have h0 := l2Inner_eq_zero_of_mem_range_annOp_of_mem_ker_creOp hα hf.1 hf.2
  rw [l2Inner_def, sum_eq_zero_iff_of_nonneg fun η _ ↦
    mul_nonneg (sipMeasure_nonneg hα η) (mul_self_nonneg _)] at h0
  ext η; exact mul_self_eq_zero.mp ((mul_eq_zero.mp (h0 η (mem_univ η))).resolve_left
    (sipMeasure_pos hα η).ne')

/-- Injectivity of the composition $\mathfrak{a}_k^\dagger \circ \mathfrak{a}_{k+1}$. -/
theorem creOp_comp_annOp_injective {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (k : ℕ) :
    Function.Injective ((creOp V α k).comp (annOp V k)) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hmem : annOp V k u ∈ LinearMap.range (annOp V k) ⊓ LinearMap.ker (creOp V α k) :=
    ⟨⟨u, rfl⟩, LinearMap.mem_ker.mpr hu⟩
  rw [range_annOp_inf_ker_creOp_eq_bot hα k, Submodule.mem_bot] at hmem
  exact annOp_injective k (hmem.trans (map_zero _).symm)

/-- Spanning property $\mathrm{Im}\,\mathfrak{a}_{k+1} + \mathrm{Ker}\,\mathfrak{a}_k^\dagger =
\top$ of the orthogonal decomposition of $L^2(\mu_{\alpha, k+1})$. -/
theorem range_annOp_sup_ker_creOp_eq_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (k : ℕ) :
    LinearMap.range (annOp V k) ⊔ LinearMap.ker (creOp V α k) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro f
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (creOp_comp_annOp_injective hα k)
    (creOp V α k f)
  rw [show f = annOp V k u + (f - annOp V k u) by abel]
  exact Submodule.add_mem_sup ⟨u, rfl⟩
    (by rw [LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr hu.symm)

/-- Complementary decomposition `IsCompl (range (annOp V k)) (ker (creOp V α k))`. -/
theorem isCompl_range_annOp_ker_creOp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (k : ℕ) :
    IsCompl (LinearMap.range (annOp V k)) (LinearMap.ker (creOp V α k)) :=
  ⟨disjoint_iff.mpr (range_annOp_inf_ker_creOp_eq_bot hα k),
    codisjoint_iff.mpr (range_annOp_sup_ker_creOp_eq_top hα k)⟩

/-- Unique orthogonal decomposition of any $f \in \mathbb{R}^{\Xi_{k+1}}$ as $f = f_1 + f_2$
with $f_1 \in \mathrm{Im}\,\mathfrak{a}_{k+1}$ and $f_2 \in \mathrm{Ker}\,\mathfrak{a}_k^\dagger$.
-/
theorem exists_unique_add_mem_range_annOp_ker_creOp {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x) (k : ℕ) (f : Xi V (k + 1) → ℝ) :
    ∃! p : (Xi V (k + 1) → ℝ) × (Xi V (k + 1) → ℝ),
      p.1 ∈ LinearMap.range (annOp V k) ∧ p.2 ∈ LinearMap.ker (creOp V α k) ∧
        f = p.1 + p.2 := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hsum⟩ := Submodule.mem_sup.mp
    (by rw [range_annOp_sup_ker_creOp_eq_top hα k]; trivial :
      f ∈ LinearMap.range (annOp V k) ⊔ LinearMap.ker (creOp V α k))
  refine ⟨(f₁, f₂), ⟨hf₁, hf₂, hsum.symm⟩, fun ⟨g₁, g₂⟩ ⟨hg₁, hg₂, heq⟩ ↦ ?_⟩
  have hdiff : f₁ - g₁ = g₂ - f₂ := funext fun η ↦ by
    have h1 := congrFun (hsum.trans heq) η; simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢; linarith
  have hbot : f₁ - g₁ ∈ LinearMap.range (annOp V k) ⊓ LinearMap.ker (creOp V α k) :=
    ⟨Submodule.sub_mem _ hf₁ hg₁, hdiff ▸ Submodule.sub_mem _ hg₂ hf₂⟩
  rw [range_annOp_inf_ker_creOp_eq_bot hα k, Submodule.mem_bot] at hbot
  exact Prod.ext (sub_eq_zero.mp hbot).symm (sub_eq_zero.mp (hdiff.symm.trans hbot))

private theorem eq_of_l2Inner_sipMeasure_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) {k : ℕ} {u v : Xi V k → ℝ}
    (h : ∀ g : Xi V k → ℝ, l2Inner (sipMeasure α k) g u = l2Inner (sipMeasure α k) g v) :
    u = v := by
  ext ξ; have h1 := h (Pi.single ξ 1); simp only [l2Inner_def] at h1
  rw [sum_eq_single ξ (fun _ _ hζ ↦ by simp [hζ]) (fun h0 ↦ absurd (mem_univ ξ) h0),
    sum_eq_single ξ (fun _ _ hζ ↦ by simp [hζ]) (fun h0 ↦ absurd (mem_univ ξ) h0)] at h1
  simp only [Pi.single_eq_same, one_mul] at h1
  exact mul_left_cancel₀ (sipMeasure_pos hα ξ).ne' h1

/-- Intertwining relation $\mathfrak{a}_k^\dagger L_{k+1} = L_k \mathfrak{a}_k^\dagger$ for the
creation operator. -/
theorem creOp_sipGen {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hα : ∀ x, 0 < α x) (k : ℕ)
    (f : Xi V (k + 1) → ℝ) :
    creOp V α k (sipGen c α (k + 1) f) = sipGen c α k (creOp V α k f) := by
  have hcoeff : (((k : ℝ) + 1) / (alphaSum α + k)) ≠ 0 := by have := alphaSum_pos hα; positivity
  refine eq_of_l2Inner_sipMeasure_eq hα fun g ↦ mul_left_cancel₀ hcoeff ?_
  calc (((k : ℝ) + 1) / (alphaSum α + k)) *
          l2Inner (sipMeasure α k) g (creOp V α k (sipGen c α (k + 1) f))
      = l2Inner (sipMeasure α (k + 1)) (annOp V k g) (sipGen c α (k + 1) f) :=
          (l2Inner_annOp_eq hα k g _).symm
    _ = l2Inner (sipMeasure α (k + 1)) (annOp V k (sipGen c α k g)) f := by
          rw [sipGen_eq_jumpGenerator,
            l2Inner_jumpGenerator_comm (fun η ζ ↦ sipMeasure_detailed_balance hc_symm hα η ζ),
            ← sipGen_eq_jumpGenerator, annOp_sipGen hc_symm α k g]
    _ = (((k : ℝ) + 1) / (alphaSum α + k)) *
          l2Inner (sipMeasure α k) g (sipGen c α k (creOp V α k f)) := by
          rw [l2Inner_annOp_eq hα k _ f]; congr 1
          rw [sipGen_eq_jumpGenerator,
            l2Inner_jumpGenerator_comm (fun η ζ ↦ sipMeasure_detailed_balance hc_symm hα η ζ)]

/-- Every constant function belongs to $\mathrm{Im}\,\mathfrak{a}_{k+1}$. -/
theorem const_mem_range_annOp {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (r : ℝ) :
    (fun _ : Xi V (k + 1) ↦ r) ∈ LinearMap.range (annOp V k) :=
  ⟨fun _ ↦ r / ((k : ℝ) + 1), funext fun _ ↦ by
    rw [annOp_const, mul_div_cancel₀ r (by positivity)]⟩

/-- Every function in $\mathrm{Ker}\,\mathfrak{a}_k^\dagger$ has mean zero under
$\mu_{\alpha, k+1}$. -/
theorem revMean_eq_zero_of_mem_ker_creOp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) {k : ℕ} {f : Xi V (k + 1) → ℝ}
    (hf : f ∈ LinearMap.ker (creOp V α k)) : revMean (sipMeasure α (k + 1)) f = 0 := by
  rw [revMean_eq_sum_of_sum_eq_one (sum_sipMeasure_eq_one hα (k + 1))]
  simpa only [l2Inner_def, one_mul] using
    l2Inner_eq_zero_of_mem_range_annOp_of_mem_ker_creOp hα (const_mem_range_annOp k 1) hf

/-- On $\mathrm{Ker}\,\mathfrak{a}_k^\dagger$, the variance under $\mu_{\alpha, k+1}$ equals the
$L^2$-norm squared. -/
theorem revVar_eq_l2Inner_of_mem_ker_creOp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) {k : ℕ} {f : Xi V (k + 1) → ℝ}
    (hf : f ∈ LinearMap.ker (creOp V α k)) :
    revVar (sipMeasure α (k + 1)) f = l2Inner (sipMeasure α (k + 1)) f f :=
  revVar_eq_l2Inner_of_revMean_eq_zero (revMean_eq_zero_of_mem_ker_creOp hα hf)

/-- Invariance of `LinearMap.range (annOp V k)` under `sipGen c α (k + 1)`. -/
theorem sipGen_mem_range_annOp {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    (hc_symm : ∀ x y, c x y = c y x) (α : V → ℝ) {k : ℕ} {f : Xi V (k + 1) → ℝ}
    (hf : f ∈ LinearMap.range (annOp V k)) :
    sipGen c α (k + 1) f ∈ LinearMap.range (annOp V k) := by
  obtain ⟨g, rfl⟩ := hf; exact ⟨sipGen c α k g, annOp_sipGen hc_symm α k g⟩

/-- Invariance of `LinearMap.ker (creOp V α k)` under `sipGen c α (k + 1)`. -/
theorem sipGen_mem_ker_creOp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hα : ∀ x, 0 < α x) {k : ℕ}
    {f : Xi V (k + 1) → ℝ} (hf : f ∈ LinearMap.ker (creOp V α k)) :
    sipGen c α (k + 1) f ∈ LinearMap.ker (creOp V α k) := by
  rw [LinearMap.mem_ker, creOp_sipGen hc_symm hα k f, LinearMap.mem_ker.mp hf,
    sipGen_eq_jumpGenerator, jumpGenerator_zero]

/-- Eigenfunction splitting across $\mathrm{Im}\,\mathfrak{a}_{k+1} \oplus_\perp
\mathrm{Ker}\,\mathfrak{a}_k^\dagger$: for $f_1 \in \mathrm{Im}\,\mathfrak{a}_{k+1}$ and
$f_2 \in \mathrm{Ker}\,\mathfrak{a}_k^\dagger$, $f_1 + f_2$ is a $\lambda$-eigenfunction of
$-L_{k+1}$ if and only if both $f_1$ and $f_2$ are $\lambda$-eigenfunctions of $-L_{k+1}$. -/
theorem neg_sipGen_add_eq_smul_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hα : ∀ x, 0 < α x) {k : ℕ}
    {f₁ f₂ : Xi V (k + 1) → ℝ} (hf₁ : f₁ ∈ LinearMap.range (annOp V k))
    (hf₂ : f₂ ∈ LinearMap.ker (creOp V α k)) (lam : ℝ) :
    -sipGen c α (k + 1) (f₁ + f₂) = lam • (f₁ + f₂) ↔
      -sipGen c α (k + 1) f₁ = lam • f₁ ∧ -sipGen c α (k + 1) f₂ = lam • f₂ := by
  refine ⟨fun heig ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [sipGen_eq_jumpGenerator, jumpGenerator_add, neg_add, ← sipGen_eq_jumpGenerator, h1, h2,
      smul_add]⟩
  rw [sipGen_eq_jumpGenerator, jumpGenerator_add, neg_add, ← sipGen_eq_jumpGenerator,
    smul_add] at heig
  have hdiff : (-sipGen c α (k + 1) f₁ - lam • f₁) = lam • f₂ - (-sipGen c α (k + 1) f₂) :=
    funext fun η ↦ by
      have hη := congrFun heig η
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hη ⊢
      linarith
  have hbot : -sipGen c α (k + 1) f₁ - lam • f₁ ∈
      LinearMap.range (annOp V k) ⊓ LinearMap.ker (creOp V α k) :=
    ⟨Submodule.sub_mem _ (Submodule.neg_mem _ (sipGen_mem_range_annOp hc_symm α hf₁))
        (Submodule.smul_mem _ lam hf₁),
      hdiff ▸ Submodule.sub_mem _ (Submodule.smul_mem _ lam hf₂)
        (Submodule.neg_mem _ (sipGen_mem_ker_creOp hc_symm hα hf₂))⟩
  rw [range_annOp_inf_ker_creOp_eq_bot hα k, Submodule.mem_bot] at hbot
  exact ⟨sub_eq_zero.mp hbot, (sub_eq_zero.mp (hdiff.symm.trans hbot)).symm⟩

/-- Every nonzero eigenfunction of $-L_{k+1}$ yields a nonzero eigenfunction with the same
eigenvalue lying in $\mathrm{Im}\,\mathfrak{a}_{k+1}$ or $\mathrm{Ker}\,\mathfrak{a}_k^\dagger$. -/
theorem exists_eigenfunction_in_range_annOp_or_ker_creOp {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x)
    (hα : ∀ x, 0 < α x) {k : ℕ} {f : Xi V (k + 1) → ℝ} (hf : f ≠ 0) {lam : ℝ}
    (heig : -sipGen c α (k + 1) f = lam • f) :
    ∃ h : Xi V (k + 1) → ℝ, h ≠ 0 ∧ -sipGen c α (k + 1) h = lam • h ∧
      (h ∈ LinearMap.range (annOp V k) ∨ h ∈ LinearMap.ker (creOp V α k)) := by
  obtain ⟨⟨f₁, f₂⟩, ⟨hf₁, hf₂, rfl⟩, _⟩ := exists_unique_add_mem_range_annOp_ker_creOp hα k f
  obtain ⟨heig₁, heig₂⟩ := (neg_sipGen_add_eq_smul_iff hc_symm hα hf₁ hf₂ lam).mp heig
  by_cases h1 : f₁ = 0
  · exact ⟨f₂, fun h2 ↦ hf (by simp [h1, h2]), heig₂, Or.inr hf₂⟩
  · exact ⟨f₁, h1, heig₁, Or.inl hf₁⟩

/-- Every nonconstant eigenfunction of $-L_{k+1}$ yields a nonconstant eigenfunction with the same
eigenvalue lying in $\mathrm{Im}\,\mathfrak{a}_{k+1}$ or $\mathrm{Ker}\,\mathfrak{a}_k^\dagger$. -/
theorem exists_nonconst_eigenfunction_in_range_annOp_or_ker_creOp {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x)
    (hα : ∀ x, 0 < α x) {k : ℕ} {f : Xi V (k + 1) → ℝ}
    (hf : ∃ η ζ : Xi V (k + 1), f η ≠ f ζ) {lam : ℝ}
    (heig : -sipGen c α (k + 1) f = lam • f) :
    ∃ h : Xi V (k + 1) → ℝ, (∃ η ζ : Xi V (k + 1), h η ≠ h ζ) ∧
      -sipGen c α (k + 1) h = lam • h ∧
      (h ∈ LinearMap.range (annOp V k) ∨ h ∈ LinearMap.ker (creOp V α k)) := by
  obtain ⟨⟨f₁, f₂⟩, ⟨hf₁, hf₂, rfl⟩, _⟩ := exists_unique_add_mem_range_annOp_ker_creOp hα k f
  obtain ⟨heig₁, heig₂⟩ := (neg_sipGen_add_eq_smul_iff hc_symm hα hf₁ hf₂ lam).mp heig
  by_cases h1 : ∃ η ζ : Xi V (k + 1), f₁ η ≠ f₁ ζ
  · exact ⟨f₁, h1, heig₁, Or.inl hf₁⟩
  · push Not at h1; obtain ⟨η, ζ, hne⟩ := hf
    exact ⟨f₂, ⟨η, ζ, fun h2 ↦ hne (by simp only [Pi.add_apply, h1 η ζ, h2])⟩, heig₂, Or.inr hf₂⟩

/-- Additive splitting of `revVar` across $\mathrm{Im}\,\mathfrak{a}_{k+1} \oplus_\perp
\mathrm{Ker}\,\mathfrak{a}_k^\dagger$. -/
theorem revVar_add_of_mem_range_annOp_ker_creOp {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x) {k : ℕ} {f₁ f₂ : Xi V (k + 1) → ℝ}
    (hf₁ : f₁ ∈ LinearMap.range (annOp V k)) (hf₂ : f₂ ∈ LinearMap.ker (creOp V α k)) :
    revVar (sipMeasure α (k + 1)) (f₁ + f₂) =
      revVar (sipMeasure α (k + 1)) f₁ + revVar (sipMeasure α (k + 1)) f₂ := by
  rw [revVar_eq_l2Inner_sub, revVar_eq_l2Inner_sub, revVar_eq_l2Inner_of_mem_ker_creOp hα hf₂,
    revMean_add, revMean_eq_zero_of_mem_ker_creOp hα hf₂, add_zero, l2Inner_add_left,
    l2Inner_comm _ f₁ (f₁ + f₂), l2Inner_add_left, l2Inner_comm _ f₂ (f₁ + f₂), l2Inner_add_left,
    l2Inner_comm _ f₂ f₁, l2Inner_eq_zero_of_mem_range_annOp_of_mem_ker_creOp hα hf₁ hf₂]
  ring

/-- Additive splitting of `revDirichletForm` across $\mathrm{Im}\,\mathfrak{a}_{k+1} \oplus_\perp
\mathrm{Ker}\,\mathfrak{a}_k^\dagger$. -/
theorem revDirichletForm_add_of_mem_range_annOp_ker_creOp {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x)
    (hα : ∀ x, 0 < α x) {k : ℕ} {f₁ f₂ : Xi V (k + 1) → ℝ}
    (hf₁ : f₁ ∈ LinearMap.range (annOp V k)) (hf₂ : f₂ ∈ LinearMap.ker (creOp V α k)) :
    revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) (f₁ + f₂) =
      revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f₁ +
        revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f₂ := by
  have h12 := l2Inner_eq_zero_of_mem_range_annOp_of_mem_ker_creOp hα hf₁
    (Submodule.neg_mem _ (sipGen_mem_ker_creOp hc_symm hα hf₂))
  have h21 : l2Inner (sipMeasure α (k + 1)) f₂ (-sipGen c α (k + 1) f₁) = 0 :=
    (l2Inner_comm ..).trans <| l2Inner_eq_zero_of_mem_range_annOp_of_mem_ker_creOp hα
      (Submodule.neg_mem _ (sipGen_mem_range_annOp hc_symm α hf₁)) hf₂
  rw [revDirichletForm_apply, revDirichletForm_apply, revDirichletForm_apply,
    jumpGenerator_add, neg_add, l2Inner_add_left, l2Inner_comm _ f₁, l2Inner_add_left,
    l2Inner_comm _ (-jumpGenerator (sipRate c α (k + 1)) f₁) f₁,
    l2Inner_comm _ (-jumpGenerator (sipRate c α (k + 1)) f₂) f₁,
    l2Inner_comm _ f₂, l2Inner_add_left,
    l2Inner_comm _ (-jumpGenerator (sipRate c α (k + 1)) f₁) f₂,
    l2Inner_comm _ (-jumpGenerator (sipRate c α (k + 1)) f₂) f₂,
    ← sipGen_eq_jumpGenerator, h12, h21]
  ring

end CreationOperator

/-! ### 4. Decomposition of Dirichlet forms and Courant–Fischer comparison -/

section DirichletAndComparison

/-- Exact decomposition of the $(k+1)$-particle Dirichlet form into an average of shifted
random-walk Dirichlet forms:
$\mathcal{E}_{\alpha, k+1}(f) = (k + 1) \sum_{\xi \in \Xi_k} \mu_{\alpha, k}(\xi)\,
\mathcal{D}_{\alpha + \xi}(f_\xi)$ where $f_\xi(x) = f(\xi + \delta_x)$. -/
theorem revDirichletForm_sip_eq_sum_rw {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (c : V → V → ℝ) {α : V → ℝ} (hα : ∀ x, 0 < α x) (k : ℕ) (f : Xi V (k + 1) → ℝ) :
    revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f =
      ((k : ℝ) + 1) * ∑ ξ : Xi V k, sipMeasure α k ξ *
        revDirichletForm (rwRate c (fun x ↦ α x + ξ x)) (rwProb (fun x ↦ α x + ξ x))
          (fun x ↦ f (addSite ξ x)) := by
  have hstep1 : revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f =
      ∑ x : V, ∑ η : Xi V (k + 1),
        (sipMeasure α (k + 1) η * f η *
          ∑ y : V, c x y * (α y + η y) * (f η - f (moveParticle η x y))) * (η x : ℝ) := by
    rw [revDirichletForm_apply, l2Inner_def, ← sum_comm]
    refine sum_congr rfl fun η _ ↦ ?_
    rw [Pi.neg_apply, ← sipGen_eq_jumpGenerator, sipGen_apply, ← sum_neg_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, ← sum_neg_distrib, mul_sum, mul_sum, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hstep2 (x : V) :
      (∑ η : Xi V (k + 1),
        (sipMeasure α (k + 1) η * f η *
          ∑ y : V, c x y * (α y + η y) * (f η - f (moveParticle η x y))) * (η x : ℝ)) =
      ∑ ξ : Xi V k, (((k : ℝ) + 1) / (alphaSum α + k)) * sipMeasure α k ξ *
        ((α x + ξ x) * f (addSite ξ x) *
          ∑ y : V, c x y * (α y + ξ y) * (f (addSite ξ x) - f (addSite ξ y))) := by
    rw [sum_mul_nat_eq_sum_addSite k x]; refine sum_congr rfl fun ξ _ ↦ ?_
    have hinner : (∑ y : V, c x y * (α y + (addSite ξ x y : ℝ)) *
          (f (addSite ξ x) - f (moveParticle (addSite ξ x) x y))) =
        ∑ y : V, c x y * (α y + (ξ y : ℝ)) * (f (addSite ξ x) - f (addSite ξ y)) :=
      sum_congr rfl fun y _ ↦ by
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [addSite_of_ne ξ hyx,
            ← addSite_subSite_eq_moveParticle (addSite ξ x) (by simp) y, subSite_addSite]
    rw [hinner]
    calc sipMeasure α (k + 1) (addSite ξ x) * f (addSite ξ x) *
            (∑ y : V, c x y * (α y + (ξ y : ℝ)) * (f (addSite ξ x) - f (addSite ξ y))) *
            ((ξ x : ℝ) + 1)
        = (sipMeasure α (k + 1) (addSite ξ x) * ((ξ x : ℝ) + 1)) * (f (addSite ξ x) *
            ∑ y : V, c x y * (α y + (ξ y : ℝ)) * (f (addSite ξ x) - f (addSite ξ y))) := by ring
      _ = (((k : ℝ) + 1) / (alphaSum α + k)) * sipMeasure α k ξ *
            ((α x + ξ x) * f (addSite ξ x) *
              ∑ y : V, c x y * (α y + ξ y) * (f (addSite ξ x) - f (addSite ξ y))) := by
          rw [sipMeasure_addSite_eq hα ξ x]; ring
  rw [hstep1]; simp_rw [hstep2]; rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ ↦ ?_
  rw [show revDirichletForm (rwRate c (fun x ↦ α x + ξ x)) (rwProb (fun x ↦ α x + ξ x))
        (fun x ↦ f (addSite ξ x)) =
      (alphaSum α + k)⁻¹ * ∑ x : V, (α x + ξ x) * f (addSite ξ x) *
        ∑ y : V, c x y * (α y + ξ y) * (f (addSite ξ x) - f (addSite ξ y)) by
    rw [revDirichletForm_apply, l2Inner_def, mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
    rw [Pi.neg_apply, ← rwGen_eq_jumpGenerator, rwGen_apply, rwProb_def, alphaSum_add_nat]
    dsimp only; rw [← sum_neg_distrib, mul_sum, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring, mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring

/-- Decomposition inequality for the SIP Dirichlet form on $\mathrm{Ker}\,\mathfrak{a}_k^\dagger$:
for $f \in \mathrm{Ker}\,\mathfrak{a}_k^\dagger$,
$(k + 1) (\inf_{\xi \in \Xi_k} \mathrm{gap}_{\mathrm{RW}}(G, \alpha + \xi))\,
\mathrm{Var}_{\alpha, k+1}(f) \le \mathcal{E}_{\alpha, k+1}(f)$. -/
theorem lem_dirichlet_form_decomposition {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) {k : ℕ} {f : Xi V (k + 1) → ℝ}
    (hf : f ∈ LinearMap.ker (creOp V α k)) :
    ((k : ℝ) + 1) *
        (univ.inf' univ_nonempty fun ξ : Xi V k ↦ gapRW c (fun x ↦ α x + ξ x)) *
        revVar (sipMeasure α (k + 1)) f ≤
      revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f := by
  set γmin : ℝ := univ.inf' univ_nonempty fun ξ : Xi V k ↦ gapRW c (fun x ↦ α x + ξ x)
  have hshift_pos (ξ : Xi V k) (x : V) : 0 < α x + (ξ x : ℝ) := by have := hα x; positivity
  have hvar_slice (ξ : Xi V k) :
      revVar (rwProb (fun x ↦ α x + ξ x)) (fun x ↦ f (addSite ξ x)) =
        (alphaSum α + k)⁻¹ * ∑ x : V, (α x + ξ x) * (f (addSite ξ x)) ^ 2 := by
    have hm : revMean (rwProb (fun x ↦ α x + ξ x)) (fun x ↦ f (addSite ξ x)) = 0 := by
      have hker : ∑ x : V, ((ξ x : ℝ) + α x) * f (addSite ξ x) = 0 := by
        simpa only [creOp_apply, Pi.zero_apply] using congrFun (LinearMap.mem_ker.mp hf) ξ
      rw [revMean_eq_sum_of_sum_eq_one (isProbDist_rwProb (hshift_pos ξ)).sum_eq_one,
        show ∑ x : V, rwProb (fun x ↦ α x + ξ x) x * f (addSite ξ x) =
          (alphaSum α + k)⁻¹ * ∑ x : V, ((ξ x : ℝ) + α x) * f (addSite ξ x) by
            rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
            rw [rwProb_def, alphaSum_add_nat]; dsimp only; rw [div_eq_mul_inv]; ring,
        hker, mul_zero]
    rw [revVar_eq_l2Inner_of_revMean_eq_zero hm, l2Inner_def, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [rwProb_def, alphaSum_add_nat]; dsimp only; rw [div_eq_mul_inv]; ring
  have hsum_var :
      ((k : ℝ) + 1) * ∑ ξ : Xi V k, sipMeasure α k ξ *
          revVar (rwProb (fun x ↦ α x + ξ x)) (fun x ↦ f (addSite ξ x)) =
        ((k : ℝ) + 1) * revVar (sipMeasure α (k + 1)) f := by
    calc ((k : ℝ) + 1) * ∑ ξ : Xi V k, sipMeasure α k ξ *
            revVar (rwProb (fun x ↦ α x + ξ x)) (fun x ↦ f (addSite ξ x))
        = ∑ ξ : Xi V k, ∑ x : V,
            (((k : ℝ) + 1) / (alphaSum α + k)) * sipMeasure α k ξ * (α x + ξ x) *
              (f (addSite ξ x)) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun ξ _ ↦ ?_
          rw [hvar_slice ξ, mul_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring
      _ = ∑ x : V, ∑ η : Xi V (k + 1), sipMeasure α (k + 1) η * (f η) ^ 2 * (η x : ℝ) := by
          rw [sum_comm]; refine sum_congr rfl fun x _ ↦ ?_
          refine (sum_congr rfl fun ξ _ ↦ ?_).trans
            (sum_mul_nat_eq_sum_addSite k x fun η ↦ sipMeasure α (k + 1) η * (f η) ^ 2).symm
          rw [← sipMeasure_addSite_eq hα ξ x]; ring
      _ = ((k : ℝ) + 1) * revVar (sipMeasure α (k + 1)) f := by
          rw [sum_comm, revVar_eq_l2Inner_of_mem_ker_creOp hα hf, l2Inner_def, mul_sum]
          exact sum_congr rfl fun η _ ↦ by
            rw [← mul_sum, ← Nat.cast_sum, η.sum_coe_eq, Nat.cast_add, Nat.cast_one]; ring
  rw [revDirichletForm_sip_eq_sum_rw c hα k f,
    show ((k : ℝ) + 1) * γmin * revVar (sipMeasure α (k + 1)) f =
      γmin * (((k : ℝ) + 1) * revVar (sipMeasure α (k + 1)) f) by ring, ← hsum_var,
    mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ξ _ ↦ ?_) (by positivity)
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (sipMeasure_nonneg hα ξ)
  exact (mul_le_mul_of_nonneg_right
    (inf'_le (fun ζ : Xi V k ↦ gapRW c (fun x ↦ α x + ζ x)) (mem_univ ξ))
    (revVar_nonneg (fun x ↦ (rwProb_pos (hshift_pos ξ) x).le) _)).trans
    (revSpectralGap_mul_revVar_le (isReversibleRate_rwRate hc_symm hc_nonneg (hshift_pos ξ)) _)

/-- Shifted random-walk Dirichlet form comparison: for every $\xi \in \Xi_k$ and $\phi : V \to
\mathbb{R}$, $\frac{|\alpha|}{|\alpha| + k} \mathcal{D}_\alpha(\phi) \le
\mathcal{D}_{\alpha + \xi}(\phi)$. -/
theorem dirichletForm_rw_le_shift {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) {k : ℕ} (ξ : Xi V k) (φ : V → ℝ) :
    (alphaSum α / (alphaSum α + k)) * revDirichletForm (rwRate c α) (rwProb α) φ ≤
      revDirichletForm (rwRate c (fun x ↦ α x + ξ x)) (rwProb (fun x ↦ α x + ξ x)) φ := by
  have hA_pos : 0 < alphaSum α := alphaSum_pos hα
  have hAk_pos : 0 < alphaSum α + k := by positivity
  rw [revDirichletForm_eq_half_sum (rwProb_detailed_balance hc_symm),
    revDirichletForm_eq_half_sum (rwProb_detailed_balance hc_symm),
    ← mul_assoc, mul_comm (alphaSum α / (alphaSum α + k)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]; refine sum_le_sum fun x _ ↦ ?_; rw [mul_sum]; refine sum_le_sum fun y _ ↦ ?_
  simp only [rwProb_def, rwRate_apply, alphaSum_add_nat]
  rw [show alphaSum α / (alphaSum α + k) * (α x / alphaSum α * (c x y * α y) * (φ x - φ y) ^ 2) =
      (α x * α y) * (c x y * (φ x - φ y) ^ 2 / (alphaSum α + k)) by
        field_simp [hA_pos.ne', hAk_pos.ne'],
    show (α x + ξ x) / (alphaSum α + k) * (c x y * (α y + ξ y)) * (φ x - φ y) ^ 2 =
      ((α x + ξ x) * (α y + ξ y)) * (c x y * (φ x - φ y) ^ 2 / (alphaSum α + k)) by
        field_simp [hAk_pos.ne']]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hα y).le (by have := hα x; positivity))
    (div_nonneg (mul_nonneg (hc_nonneg x y) (sq_nonneg _)) hAk_pos.le)

/-- Shifted random-walk $L^2$-norm comparison: for every $\xi \in \Xi_k$ and $\phi : V \to
\mathbb{R}$,
$\frac{\alpha_{\min} (|\alpha| + k)}{|\alpha| (\alpha_{\min} + k)} \|\phi\|_{L^2(\alpha + \xi)}^2
\le \|\phi\|_{L^2(\alpha)}^2$. -/
theorem l2Inner_rw_shift_le {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ x, 0 < α x) {k : ℕ} (ξ : Xi V k) (φ : V → ℝ) :
    (alphaMin α * (alphaSum α + k) / (alphaSum α * (alphaMin α + k))) *
        l2Inner (rwProb (fun x ↦ α x + ξ x)) φ φ ≤
      l2Inner (rwProb α) φ φ := by
  have hA_pos : 0 < alphaSum α := alphaSum_pos hα
  have hAk_pos : 0 < alphaSum α + k := by positivity
  have hmin_pos : 0 < alphaMin α := alphaMin_pos hα
  have hmink_pos : 0 < alphaMin α + k := by positivity
  rw [l2Inner_def, l2Inner_def, mul_sum]; refine sum_le_sum fun x _ ↦ ?_
  have hax_pos : 0 < α x := hα x
  have haxk_pos : 0 < α x + k := by positivity
  have hratio1 : alphaMin α / (alphaMin α + k) ≤ α x / (α x + k) := by
    rw [div_le_div_iff₀ hmink_pos haxk_pos]; nlinarith [alphaMin_le α x, Nat.cast_nonneg (α := ℝ) k]
  have hratio2 : (α x + ξ x) / (α x + k) ≤ 1 :=
    (div_le_one haxk_pos).mpr (by linarith [Nat.cast_le (α := ℝ).mpr (ξ.le_total x)])
  have hpt : alphaMin α * (alphaSum α + k) / (alphaSum α * (alphaMin α + k)) *
      ((α x + ξ x) / (alphaSum α + k)) ≤ α x / alphaSum α :=
    calc alphaMin α * (alphaSum α + k) / (alphaSum α * (alphaMin α + k)) *
            ((α x + ξ x) / (alphaSum α + k))
        = (alphaMin α / (alphaMin α + k)) * ((α x + ξ x) / alphaSum α) := by
          field_simp [hA_pos.ne', hAk_pos.ne', hmink_pos.ne']
      _ ≤ (α x / (α x + k)) * ((α x + ξ x) / alphaSum α) :=
          mul_le_mul_of_nonneg_right hratio1 (div_nonneg (by positivity) hA_pos.le)
      _ = (α x / alphaSum α) * ((α x + ξ x) / (α x + k)) := by ring
      _ ≤ α x / alphaSum α := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hratio2 (div_nonneg hax_pos.le hA_pos.le)
  simp only [rwProb_def, alphaSum_add_nat]; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpt (mul_self_nonneg _)

/-- Full Courant–Fischer eigenvalue comparison between $\mathrm{RW}(G, \alpha)$ and
$\mathrm{RW}(G, \alpha + \xi)$:
$\frac{\alpha_{\min}}{\alpha_{\min} + k} \lambda_j^\alpha \le \lambda_j^{\alpha + \xi}$ for every
index $j$. -/
theorem eigenvaluesInc_rw_shift_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) {k : ℕ} (ξ : Xi V k) (j : Fin (Fintype.card V)) :
    (alphaMin α / (alphaMin α + k)) *
        (isHermitian_symmNegGen (isReversibleRate_rwRate hc_symm hc_nonneg hα)).eigenvaluesInc j ≤
      (isHermitian_symmNegGen
        (isReversibleRate_rwRate hc_symm hc_nonneg
          (fun x ↦ by have := hα x; positivity : ∀ x, 0 < α x + ξ x))).eigenvaluesInc j := by
  have hA : 0 < alphaSum α := alphaSum_pos hα
  have hAk : 0 < alphaSum α + k := by positivity
  have hm : 0 < alphaMin α := alphaMin_pos hα
  have hmk : 0 < alphaMin α + k := by positivity
  rw [← show (alphaSum α / (alphaSum α + k)) *
      (alphaMin α * (alphaSum α + k) / (alphaSum α * (alphaMin α + k))) =
      alphaMin α / (alphaMin α + k) by field_simp [hA.ne', hAk.ne', hmk.ne']]
  exact eigenvaluesInc_symmNegGen_le_of_comparison (isReversibleRate_rwRate hc_symm hc_nonneg hα)
    (isReversibleRate_rwRate hc_symm hc_nonneg (fun x ↦ by have := hα x; positivity))
    (div_pos hA hAk) (div_pos (mul_pos hm hAk) (mul_pos hA hmk))
    (dirichletForm_rw_le_shift hc_symm hc_nonneg hα ξ) (l2Inner_rw_shift_le hα ξ) j

/-- Pointwise spectral-gap comparison for shifted site weights $\alpha + \xi$:
$\frac{\alpha_{\min}}{\alpha_{\min} + k} \mathrm{gap}_{\mathrm{RW}}(G, \alpha) \le
\mathrm{gap}_{\mathrm{RW}}(G, \alpha + \xi)$. -/
theorem gapRW_shift_ge {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x)
    {k : ℕ} (ξ : Xi V k) :
    (alphaMin α / (alphaMin α + k)) * gapRW c α ≤ gapRW c (fun x ↦ α x + ξ x) := by
  have hA : 0 < alphaSum α := alphaSum_pos hα
  have hAk : 0 < alphaSum α + k := by positivity
  have hm : 0 < alphaMin α := alphaMin_pos hα
  have hmk : 0 < alphaMin α + k := by positivity
  rw [← show (alphaSum α / (alphaSum α + k)) *
      (alphaMin α * (alphaSum α + k) / (alphaSum α * (alphaMin α + k))) =
      alphaMin α / (alphaMin α + k) by field_simp [hA.ne', hAk.ne', hmk.ne'], gapRW_apply,
    gapRW_apply]
  exact revSpectralGap_le_of_comparison (isReversibleRate_rwRate hc_symm hc_nonneg hα)
    (isReversibleRate_rwRate hc_symm hc_nonneg (fun x ↦ by have := hα x; positivity))
    (div_pos hA hAk) (div_pos (mul_pos hm hAk) (mul_pos hA hmk))
    (dirichletForm_rw_le_shift hc_symm hc_nonneg hα ξ) (l2Inner_rw_shift_le hα ξ)

/-- Min-max comparison lemma:
$\frac{\alpha_{\min}}{\alpha_{\min} + k} \mathrm{gap}_{\mathrm{RW}}(G, \alpha) \le
\inf_{\xi \in \Xi_k} \mathrm{gap}_{\mathrm{RW}}(G, \alpha + \xi)$. -/
theorem inf_gapRW_shift_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) (k : ℕ) :
    (alphaMin α / (alphaMin α + k)) * gapRW c α ≤
      univ.inf' univ_nonempty fun ξ : Xi V k ↦ gapRW c (fun x ↦ α x + ξ x) :=
  (le_inf'_iff univ_nonempty _).mpr fun ξ _ ↦ gapRW_shift_ge hc_symm hc_nonneg hα ξ

end DirichletAndComparison

/-! ### 5. Universal spectral gap bounds and Aldous-type identity -/

section MainTheorems

/-- Elementary weight bound: for $a > 0$ and $k \ge 1$,
$\min(1, a) \le \frac{(k + 1) a}{a + k}$. -/
theorem min_one_le_mul_div_add {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    min 1 a ≤ (((k : ℝ) + 1) * a) / (a + k) := by
  have hden : 0 < a + k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [le_div_iff₀ hden]
  by_cases ha1 : a ≤ 1
  · rw [min_eq_right ha1]; nlinarith
  · push Not at ha1; rw [min_eq_left ha1.le]; nlinarith

/-- Variational characterization on $\mathrm{Im}\,\mathfrak{a}_{k+1}$:
for $1 \le k$, the infimum of the $(k+1)$-particle Rayleigh quotient over nonconstant functions in
$\mathrm{Im}\,\mathfrak{a}_{k+1}$ equals $\mathrm{gap}_k(G, \alpha)$. -/
theorem sInf_rayleigh_range_annOp_eq_gapSIPk {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) {k : ℕ} (hk : 1 ≤ k) :
    sInf {r : ℝ | ∃ f : Xi V (k + 1) → ℝ, f ∈ LinearMap.range (annOp V k) ∧
        (∃ η ζ : Xi V (k + 1), f η ≠ f ζ) ∧
        r = revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f /
              revVar (sipMeasure α (k + 1)) f} =
      gapSIPk c α k := by
  have : Nontrivial (Xi V k) := nontrivial_xi hk
  set hrevk := isReversibleRate_sipRate k hc_symm hc_nonneg hα
  set hrev1 := isReversibleRate_sipRate (k + 1) hc_symm hc_nonneg hα
  set S : Set ℝ := {r : ℝ | ∃ f : Xi V (k + 1) → ℝ, f ∈ LinearMap.range (annOp V k) ∧
    (∃ η ζ : Xi V (k + 1), f η ≠ f ζ) ∧
    r = revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f /
          revVar (sipMeasure α (k + 1)) f}
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨f, _, _, hr⟩ ↦ hr ▸ div_nonneg
    (revDirichletForm_nonneg hrev1.hasNonnegOffDiag hrev1.nonneg hrev1.detailedBalance f)
    (revVar_nonneg hrev1.nonneg f)⟩
  obtain ⟨ψ, _, hψ_nc, hψ_mean, hψ_eig⟩ := exists_eigenfunction_revSpectralGap hrevk
  have hlift_nc : ∃ η ζ : Xi V (k + 1), annOp V k ψ η ≠ annOp V k ψ ζ := by
    simpa only [annIter_succ_apply, annIter_zero_apply, Nat.add_zero] using
      annIter_nonconst (m := 1) hψ_nc
  have hlift_eig : -sipGen c α (k + 1) (annOp V k ψ) = gapSIPk c α k • annOp V k ψ := by
    rw [← annOp_sipGen hc_symm α k ψ, ← map_neg, sipGen_eq_jumpGenerator, hψ_eig, map_smul,
      gapSIPk_apply]
  have hlift_mean : revMean (sipMeasure α (k + 1)) (annOp V k ψ) = 0 := by
    rw [revMean_eq_sum_of_sum_eq_one (sum_sipMeasure_eq_one hα (k + 1)),
      show ∑ η : Xi V (k + 1), sipMeasure α (k + 1) η * annOp V k ψ η =
        l2Inner (sipMeasure α (k + 1)) (annOp V k ψ) (fun _ ↦ 1) by simp [l2Inner_def],
      l2Inner_annOp_eq hα k ψ (fun _ ↦ 1),
      show creOp V α k (fun _ ↦ 1) = fun _ ↦ alphaSum α + k from funext fun ξ ↦ by
        calc ∑ x : V, ((ξ x : ℝ) + α x) * 1 = ∑ x : V, (α x + (ξ x : ℝ)) :=
              sum_congr rfl fun _ _ ↦ by ring
          _ = alphaSum α + k := by rw [← alphaSum_apply, alphaSum_add_nat],
      l2Inner_def,
      show ∑ ξ : Xi V k, sipMeasure α k ξ * (ψ ξ * (alphaSum α + k)) =
        (alphaSum α + k) * revMean (sipMeasure α k) ψ by
          rw [revMean_eq_sum_of_sum_eq_one (sum_sipMeasure_eq_one hα k), mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring,
      hψ_mean, mul_zero, mul_zero]
  have hlift_ray :
      revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) (annOp V k ψ) /
          revVar (sipMeasure α (k + 1)) (annOp V k ψ) = gapSIPk c α k := by
    have hl2_pos : 0 < l2Inner (sipMeasure α (k + 1)) (annOp V k ψ) (annOp V k ψ) := by
      rw [← revVar_eq_l2Inner_of_revMean_eq_zero hlift_mean]
      exact (revVar_pos_iff hrev1.pos _).mpr hlift_nc
    rw [revDirichletForm_apply, ← sipGen_eq_jumpGenerator, hlift_eig, l2Inner_comm,
      l2Inner_smul_left, revVar_eq_l2Inner_of_revMean_eq_zero hlift_mean,
      mul_div_cancel_right₀ _ hl2_pos.ne']
  refine le_antisymm (csInf_le hS_bdd ⟨annOp V k ψ, ⟨ψ, rfl⟩, hlift_nc, hlift_ray.symm⟩)
    (le_csInf ⟨gapSIPk c α k, annOp V k ψ, ⟨ψ, rfl⟩, hlift_nc, hlift_ray.symm⟩ ?_)
  rintro _ ⟨_, ⟨g, rfl⟩, hnc, rfl⟩
  rw [le_div_iff₀ ((revVar_pos_iff hrev1.pos _).mpr hnc)]
  by_cases hgap0 : gapSIPk c α k = 0
  · rw [hgap0, zero_mul]
    exact revDirichletForm_nonneg hrev1.hasNonnegOffDiag hrev1.nonneg hrev1.detailedBalance _
  · have hgap_pos : 0 < gapSIPk c α k :=
      lt_of_le_of_ne (gapSIPk_nonneg k hc_symm hc_nonneg hα) (Ne.symm hgap0)
    set M := symmNegGen (sipRate c α k) (sipMeasure α k)
    set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmNegGen hrevk)
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    let e : EuclideanSpace ℝ (Xi V k) ≃ₗ[ℝ] (Xi V k → ℝ) := WithLp.linearEquiv 2 ℝ (Xi V k → ℝ)
    let vg : EuclideanSpace ℝ (Xi V k) := e.symm (fun ξ ↦ √(sipMeasure α k ξ) * g ξ)
    let coeff (i : Fin (Fintype.card (Xi V k))) : ℝ := b.repr vg i
    let φ (i : Fin (Fintype.card (Xi V k))) : Xi V k → ℝ :=
      fun ξ ↦ (b i).ofLp ξ / √(sipMeasure α k ξ)
    let lam (i : Fin (Fintype.card (Xi V k))) : ℝ := hT.eigenvalues finrank_euclideanSpace i
    let u (i : Fin (Fintype.card (Xi V k))) : Xi V (k + 1) → ℝ := annOp V k (φ i)
    have hφ_eig (i : Fin (Fintype.card (Xi V k))) : -sipGen c α k (φ i) = lam i • φ i := by
      have hbi : M *ᵥ (b i).ofLp = lam i • (b i).ofLp :=
        congrArg e (hT.apply_eigenvectorBasis finrank_euclideanSpace i)
      rw [show (b i).ofLp = fun ξ ↦ √(sipMeasure α k ξ) * φ i ξ from funext fun ξ ↦
        (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hrevk.pos ξ)).ne').symm,
        symmNegGen_mulVec_sqrt hrevk.pos] at hbi
      ext ξ; have hξ := congrFun hbi ξ
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← sipGen_eq_jumpGenerator] at hξ ⊢
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hrevk.pos ξ)).ne' (by linarith)
    have hu_eig (i : Fin (Fintype.card (Xi V k))) : -sipGen c α (k + 1) (u i) = lam i • u i := by
      simp only [u]; rw [← annOp_sipGen hc_symm α k (φ i), ← map_neg, hφ_eig i, map_smul]
    have hφ_nonneg (i : Fin (Fintype.card (Xi V k))) : 0 ≤ lam i := by
      have h1 : 0 ≤ (b i).ofLp ⬝ᵥ (M *ᵥ (b i).ofLp) := by
        simpa [star_trivial] using (posSemidef_symmNegGen hrevk).dotProduct_mulVec_nonneg (b i).ofLp
      have h2 : M *ᵥ (b i).ofLp = lam i • (b i).ofLp :=
        congrArg e (hT.apply_eigenvectorBasis finrank_euclideanSpace i)
      have hnorm : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
        have horth : ⟪b i, b i⟫_ℝ = 1 := (orthonormal_iff_ite.mp b.orthonormal i i).trans (by simp)
        rw [PiLp.inner_apply] at horth; rw [dotProduct]
        simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using horth
      rw [h2, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at h1; exact h1
    have hfg : annOp V k g = ∑ i, coeff i • u i := by
      have hg_expand : g = ∑ i, coeff i • φ i := by
        have hval := congrArg e (b.sum_repr vg)
        ext ξ; have hξ := congrFun hval ξ
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hξ
        have hsq : √(sipMeasure α k ξ) ≠ 0 := (Real.sqrt_pos.mpr (hrevk.pos ξ)).ne'
        apply mul_left_cancel₀ hsq
        rw [show √(sipMeasure α k ξ) * g ξ = (e vg) ξ by simp [vg], ← hξ, Finset.sum_apply, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, φ, coeff]
        change (b.repr vg).ofLp i * (b i).ofLp ξ =
          √(sipMeasure α k ξ) * ((b.repr vg).ofLp i * ((b i).ofLp ξ / √(sipMeasure α k ξ)))
        field_simp [hsq]
      conv_lhs => rw [hg_expand]
      rw [map_sum]; exact sum_congr rfl fun _ _ ↦ map_smul _ _ _
    set Ipos : Finset (Fin (Fintype.card (Xi V k))) := univ.filter fun i ↦ lam i ≠ 0
    have hlam_ge_pos : ∀ i ∈ Ipos, gapSIPk c α k ≤ lam i := fun i hi ↦ by
      have hli_pos : 0 < lam i := lt_of_le_of_ne (hφ_nonneg i) (Ne.symm (mem_filter.mp hi).2)
      have hφ_ne : φ i ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero i (e.injective <| funext fun ξ ↦ by
        have h1 := congrFun h0 ξ; simp only [φ, Pi.zero_apply, div_eq_zero_iff] at h1
        exact h1.resolve_right (Real.sqrt_pos.mpr (hrevk.pos ξ)).ne')
      exact (revSpectralGap_le_eigenvalue_of_pos hrevk hφ_ne hli_pos
        (by simpa only [sipGen_eq_jumpGenerator] using hφ_eig i)).1
    let w : Xi V (k + 1) → ℝ := ∑ i ∈ Ipos, coeff i • u i
    have hdiff_const : ∀ η ζ : Xi V (k + 1), (annOp V k g - w) η = (annOp V k g - w) ζ := by
      intro η ζ; rw [show annOp V k g - w = ∑ i ∈ univ.filter (fun i ↦ lam i = 0), coeff i • u i by
        rw [hfg, sub_eq_iff_eq_add]
        exact (sum_filter_add_sum_filter_not univ (fun i ↦ lam i = 0)
          (fun i ↦ coeff i • u i)).symm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun i hi ↦ ?_
      have hli : lam i = 0 := (mem_filter.mp hi).2
      have huc (a b : Xi V (k + 1)) : u i a = u i b := by
        by_contra hne
        have hφ_nc : ∃ ξ₁ ξ₂ : Xi V k, φ i ξ₁ ≠ φ i ξ₂ := by
          by_contra hc; push Not at hc; obtain ⟨ξ₀⟩ := (inferInstance : Nonempty (Xi V k))
          dsimp only [u] at hne
          rw [show φ i = fun _ ↦ φ i ξ₀ from funext fun ξ ↦ hc ξ ξ₀, annOp_const,
            annOp_const] at hne
          exact hne rfl
        have hle := revSpectralGap_le_eigenvalue_of_nonconst hrevk hφ_nc
          (by simpa only [sipGen_eq_jumpGenerator] using hφ_eig i)
        rw [← gapSIPk_apply, hli] at hle; linarith
      rw [huc η ζ]
    obtain ⟨η₀⟩ := (inferInstance : Nonempty (Xi V (k + 1)))
    set c₀ : ℝ := (annOp V k g - w) η₀
    have hfg_eq : annOp V k g = fun η ↦ w η + c₀ := funext fun η ↦ by
      have h1 := hdiff_const η η₀; simp only [Pi.sub_apply, c₀] at h1 ⊢; linarith
    have hvar_eq : revVar (sipMeasure α (k + 1)) (annOp V k g) =
        revVar (sipMeasure α (k + 1)) w := by
      rw [hfg_eq]
      exact revVar_add_const (by rw [sum_sipMeasure_eq_one hα (k + 1)]; exact one_ne_zero) w c₀
    have hdir_eq : revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) (annOp V k g) =
        revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) w := by
      rw [hfg_eq]; exact revDirichletForm_add_const hrev1.detailedBalance w c₀
    have hw_mean : revMean (sipMeasure α (k + 1)) w = 0 := by
      rw [revMean_eq_sum_of_sum_eq_one (sum_sipMeasure_eq_one hα (k + 1))]
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]; rw [sum_comm]
      refine sum_eq_zero fun i hi ↦ ?_
      have ht : revMean (sipMeasure α (k + 1)) (u i) = 0 :=
        revMean_eq_zero_of_neg_jumpGenerator_eq_smul hrev1.detailedBalance (mem_filter.mp hi).2
          (by simpa only [sipGen_eq_jumpGenerator] using hu_eig i)
      calc ∑ η : Xi V (k + 1), sipMeasure α (k + 1) η * (coeff i * u i η)
          = coeff i * revMean (sipMeasure α (k + 1)) (u i) := by
            rw [revMean_eq_sum_of_sum_eq_one (sum_sipMeasure_eq_one hα (k + 1)), mul_sum]
            exact sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [ht, mul_zero]
    set Λ : Finset ℝ := Ipos.image lam
    let w_r (r : ℝ) : Xi V (k + 1) → ℝ := ∑ i ∈ Ipos.filter (fun i ↦ lam i = r), coeff i • u i
    have hLsum_aux : ∀ {ι : Type} (s : Finset ι) (F : ι → Xi V (k + 1) → ℝ),
        -sipGen c α (k + 1) (∑ i ∈ s, F i) = ∑ i ∈ s, -sipGen c α (k + 1) (F i) := by
      intro ι s F; classical
      induction s using Finset.induction_on with
      | empty => simp [sipGen_eq_jumpGenerator, jumpGenerator_zero]
      | insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha, sipGen_eq_jumpGenerator, jumpGenerator_add, neg_add,
          ← sipGen_eq_jumpGenerator, ih]
    have hw_sum : w = ∑ r ∈ Λ, w_r r := by
      ext η; simp only [w, w_r, Λ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem lam hi) _).symm
    have hwr_eig (r : ℝ) : -sipGen c α (k + 1) (w_r r) = r • w_r r := by
      dsimp only [w_r]; rw [hLsum_aux, smul_sum]; refine sum_congr rfl fun i hi ↦ ?_
      rw [sipGen_eq_jumpGenerator, jumpGenerator_smul, ← sipGen_eq_jumpGenerator, ← smul_neg,
        hu_eig i, (mem_filter.mp hi).2, smul_comm]
    have hwr_orth {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂) :
        l2Inner (sipMeasure α (k + 1)) (w_r r₁) (w_r r₂) = 0 := by
      have hsym := l2Inner_neg_jumpGenerator_comm hrev1.detailedBalance (w_r r₁) (w_r r₂)
      rw [← sipGen_eq_jumpGenerator, hwr_eig r₁, hwr_eig r₂, l2Inner_smul_left,
        l2Inner_comm _ (w_r r₁), l2Inner_smul_left, l2Inner_comm] at hsym
      exact (mul_eq_zero.mp (by linarith :
        (r₂ - r₁) * l2Inner (sipMeasure α (k + 1)) (w_r r₁) (w_r r₂) = 0)).resolve_left
        (sub_ne_zero.mpr hne.symm)
    have hl2_sum (F : ℝ → Xi V (k + 1) → ℝ) (v : Xi V (k + 1) → ℝ) :
        l2Inner (sipMeasure α (k + 1)) (∑ r ∈ Λ, F r) v =
          ∑ r ∈ Λ, l2Inner (sipMeasure α (k + 1)) (F r) v := by
      simp only [l2Inner_def, Finset.sum_apply, sum_mul, mul_sum]; exact sum_comm
    have hw_l2 : l2Inner (sipMeasure α (k + 1)) w w =
        ∑ r ∈ Λ, l2Inner (sipMeasure α (k + 1)) (w_r r) (w_r r) := by
      rw [hw_sum, hl2_sum]; refine sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [l2Inner_comm, hl2_sum, sum_eq_single r₁
        (fun r₂ _ hne ↦ by rw [l2Inner_comm, hwr_orth hne.symm]) (fun h ↦ absurd hr₁ h)]
    have hw_dir : revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) w =
        ∑ r ∈ Λ, r * l2Inner (sipMeasure α (k + 1)) (w_r r) (w_r r) := by
      rw [revDirichletForm_apply, ← sipGen_eq_jumpGenerator, hw_sum, hLsum_aux Λ w_r, hl2_sum w_r _]
      refine sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [l2Inner_comm, hl2_sum (fun r ↦ -sipGen c α (k + 1) (w_r r)) (w_r r₁), sum_eq_single r₁
        (fun r₂ _ hne ↦ by
          rw [hwr_eig r₂, l2Inner_smul_left, l2Inner_comm, hwr_orth hne.symm, mul_zero])
        (fun h ↦ absurd hr₁ h), hwr_eig r₁, l2Inner_smul_left]
    rw [hvar_eq, hdir_eq, revVar_eq_l2Inner_of_revMean_eq_zero hw_mean, hw_l2, hw_dir, mul_sum]
    refine sum_le_sum fun r hr ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact mul_le_mul_of_nonneg_right (hlam_ge_pos i hi) (l2Inner_self_nonneg hrev1.nonneg _)

private theorem card_xi_lt_succ {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (k : ℕ) :
    Fintype.card (Xi V k) < Fintype.card (Xi V (k + 1)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  refine Fintype.card_lt_of_injective_of_notMem (fun ξ ↦ addSite ξ a)
    (fun ξ₁ ξ₂ h ↦ by
      have hd := congrArg (fun η : Xi V (k + 1) ↦ if hx : 1 ≤ η a then subSite η hx else ξ₁) h
      rwa [dite_eq_left (by simp : 1 ≤ addSite ξ₁ a a),
        dite_eq_left (by simp : 1 ≤ addSite ξ₂ a a), subSite_addSite, subSite_addSite] at hd)
    (b := singleSite b (k + 1)) fun ⟨ξ, hξ⟩ ↦ ?_
  have h1 : (addSite ξ a : V → ℕ) a = (singleSite b (k + 1) : V → ℕ) a :=
    congrArg (fun η : Xi V (k + 1) ↦ η a) hξ
  rw [addSite_self, singleSite_of_ne hab] at h1
  omega

/-- Variational splitting of $\mathrm{gap}_{k+1}(G, \alpha)$ as the minimum of the Rayleigh-quotient
infima on $\mathrm{Im}\,\mathfrak{a}_{k+1}$ and $\mathrm{Ker}\,\mathfrak{a}_k^\dagger$ for $k \ge 1$
on a nontrivial vertex set. -/
theorem gapSIPk_succ_eq_min_sInf_range_annOp_ker_creOp {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) {k : ℕ} (hk : 1 ≤ k) :
    gapSIPk c α (k + 1) =
      min (sInf {r : ℝ | ∃ f : Xi V (k + 1) → ℝ, f ∈ LinearMap.range (annOp V k) ∧
            (∃ η ζ : Xi V (k + 1), f η ≠ f ζ) ∧
            r = revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f /
                  revVar (sipMeasure α (k + 1)) f})
        (sInf {r : ℝ | ∃ f : Xi V (k + 1) → ℝ, f ∈ LinearMap.ker (creOp V α k) ∧
            (∃ η ζ : Xi V (k + 1), f η ≠ f ζ) ∧
            r = revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f /
                  revVar (sipMeasure α (k + 1)) f}) := by
  have : Nontrivial (Xi V (k + 1)) := nontrivial_xi (by omega)
  set hrev1 := isReversibleRate_sipRate (k + 1) hc_symm hc_nonneg hα
  rw [sInf_rayleigh_range_annOp_eq_gapSIPk hc_symm hc_nonneg hα hk]
  set S_ker : Set ℝ := {r : ℝ | ∃ f : Xi V (k + 1) → ℝ, f ∈ LinearMap.ker (creOp V α k) ∧
    (∃ η ζ : Xi V (k + 1), f η ≠ f ζ) ∧
    r = revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) f /
          revVar (sipMeasure α (k + 1)) f}
  have hker_nt : ∃ f : Xi V (k + 1) → ℝ, f ∈ LinearMap.ker (creOp V α k) ∧ f ≠ 0 := by
    by_contra h0; push Not at h0
    have hker_bot : LinearMap.ker (creOp V α k) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun f hf ↦ h0 f hf
    have hrange_top : LinearMap.range (annOp V k) = ⊤ := by
      have hsup := range_annOp_sup_ker_creOp_eq_top hα k
      rwa [hker_bot, sup_bot_eq] at hsup
    have hsurj : Function.Surjective (annOp V k) := fun f ↦
      LinearMap.mem_range.mp (by rw [hrange_top]; trivial)
    let e_ann : (Xi V k → ℝ) ≃ₗ[ℝ] (Xi V (k + 1) → ℝ) :=
      LinearEquiv.ofBijective (annOp V k) ⟨annOp_injective k, hsurj⟩
    have hfin := e_ann.finrank_eq
    rw [Module.finrank_pi, Module.finrank_pi] at hfin
    exact (card_xi_lt_succ (V := V) k).ne hfin
  obtain ⟨f_ker, hf_ker, hf_ker_ne⟩ := hker_nt
  have hnc_ker : ∃ η ζ : Xi V (k + 1), f_ker η ≠ f_ker ζ := by
    by_contra hc; push Not at hc
    obtain ⟨η, hη⟩ := Function.ne_iff.mp hf_ker_ne
    have hm := revMean_eq_zero_of_mem_ker_creOp hα hf_ker
    rw [show f_ker = fun _ ↦ f_ker η from funext fun ζ ↦ hc ζ η,
      revMean_eq_sum_of_sum_eq_one (sum_sipMeasure_eq_one hα (k + 1)), ← sum_mul,
      sum_sipMeasure_eq_one hα (k + 1), one_mul] at hm
    exact hη hm
  have hS_bdd : BddBelow S_ker := ⟨0, fun _ ⟨f, _, _, hr⟩ ↦ hr ▸ div_nonneg
    (revDirichletForm_nonneg hrev1.hasNonnegOffDiag hrev1.nonneg hrev1.detailedBalance f)
    (revVar_nonneg hrev1.nonneg f)⟩
  refine le_antisymm (le_min (gapSIPk_antitone hc_symm hc_nonneg hα hk (Nat.le_succ k))
    (le_csInf ⟨_, f_ker, hf_ker, hnc_ker, rfl⟩ fun _ ⟨f, _, hnc, hr⟩ ↦ by
      rw [hr, gapSIPk_apply]; exact revSpectralGap_le_div hrev1 hnc)) ?_
  obtain ⟨ψ, _, hψ_nc, _, hψ_eig⟩ := exists_eigenfunction_revSpectralGap hrev1
  have hψ_eig' : -sipGen c α (k + 1) ψ = gapSIPk c α (k + 1) • ψ := by
    rw [sipGen_eq_jumpGenerator, gapSIPk_apply]; exact hψ_eig
  obtain ⟨h, hh_nc, hh_eig, hmem⟩ :=
    exists_nonconst_eigenfunction_in_range_annOp_or_ker_creOp hc_symm hα hψ_nc hψ_eig'
  rcases hmem with ⟨g, rfl⟩ | hker
  · have hg_nc : ∃ ξ₁ ξ₂ : Xi V k, g ξ₁ ≠ g ξ₂ := by
      by_contra hc; push Not at hc; obtain ⟨ξ₀⟩ := (inferInstance : Nonempty (Xi V k))
      obtain ⟨η, ζ, hne⟩ := hh_nc
      rw [show g = fun _ ↦ g ξ₀ from funext fun ξ ↦ hc ξ ξ₀, annOp_const, annOp_const] at hne
      exact hne rfl
    have hg_eig : -jumpGenerator (sipRate c α k) g =
        gapSIPk c α (k + 1) • g := annOp_injective k <| by
      rw [map_smul, map_neg, ← sipGen_eq_jumpGenerator, annOp_sipGen hc_symm α k g]
      exact hh_eig
    have hle := revSpectralGap_le_eigenvalue_of_nonconst
      (isReversibleRate_sipRate k hc_symm hc_nonneg hα) hg_nc hg_eig
    rw [← gapSIPk_apply] at hle; exact (min_le_left _ _).trans hle
  · have hl2_pos : 0 < l2Inner (sipMeasure α (k + 1)) h h := by
      rw [← revVar_eq_l2Inner_of_mem_ker_creOp hα hker]
      exact (revVar_pos_iff hrev1.pos h).mpr hh_nc
    have hray : revDirichletForm (sipRate c α (k + 1)) (sipMeasure α (k + 1)) h /
        revVar (sipMeasure α (k + 1)) h = gapSIPk c α (k + 1) := by
      rw [revDirichletForm_apply, ← sipGen_eq_jumpGenerator, hh_eig, l2Inner_comm,
        l2Inner_smul_left, revVar_eq_l2Inner_of_mem_ker_creOp hα hker,
        mul_div_cancel_right₀ _ hl2_pos.ne']
    exact (min_le_right _ _).trans (csInf_le hS_bdd ⟨h, hker, hh_nc, hray.symm⟩)

/-- Universal spectral gap lower bound for every finite particle number $k \ge 1$:
$(1 \wedge \alpha_{\min})\, \mathrm{gap}_{\mathrm{RW}}(G, \alpha) \le
\mathrm{gap}_k(G, \alpha)$. -/
theorem gapSIPk_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) :
    ∀ k : ℕ, 1 ≤ k → min 1 (alphaMin α) * gapRW c α ≤ gapSIPk c α k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [gapSIPk_one_eq_gapRW c hα]
      exact mul_le_of_le_one_left (gapRW_nonneg hc_symm hc_nonneg hα) (min_le_left _ _)
    | succ m =>
      have hk1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hih := ih hk1
      by_cases hnt : Nontrivial V
      · have : Nontrivial (Xi V (m + 1 + 1)) := nontrivial_xi (by omega)
        obtain ⟨ψ, _, hψ_nc, _, hψ_eig⟩ :=
          exists_eigenfunction_revSpectralGap
            (isReversibleRate_sipRate (m + 1 + 1) hc_symm hc_nonneg hα)
        have hψ_eig' : -sipGen c α (m + 1 + 1) ψ = gapSIPk c α (m + 1 + 1) • ψ := by
          rw [sipGen_eq_jumpGenerator, gapSIPk_apply]; exact hψ_eig
        obtain ⟨h, hh_nc, hh_eig, hmem⟩ :=
          exists_nonconst_eigenfunction_in_range_annOp_or_ker_creOp hc_symm hα hψ_nc hψ_eig'
        rcases hmem with ⟨g, rfl⟩ | hker
        · have hg_nc : ∃ ξ₁ ξ₂ : Xi V (m + 1), g ξ₁ ≠ g ξ₂ := by
            by_contra hc; push Not at hc
            obtain ⟨ξ₀⟩ := (inferInstance : Nonempty (Xi V (m + 1)))
            obtain ⟨η, ζ, hne⟩ := hh_nc
            rw [show g = fun _ ↦ g ξ₀ from funext fun ξ ↦ hc ξ ξ₀, annOp_const,
              annOp_const] at hne
            exact hne rfl
          have hg_eig : -jumpGenerator (sipRate c α (m + 1)) g =
              gapSIPk c α (m + 1 + 1) • g := annOp_injective (m + 1) <| by
            rw [map_smul, map_neg, ← sipGen_eq_jumpGenerator, annOp_sipGen hc_symm α (m + 1) g]
            exact hh_eig
          have hle := revSpectralGap_le_eigenvalue_of_nonconst
            (isReversibleRate_sipRate (m + 1) hc_symm hc_nonneg hα) hg_nc hg_eig
          rw [← gapSIPk_apply] at hle; exact hih.trans hle
        · have hvar_pos : 0 < revVar (sipMeasure α (m + 1 + 1)) h :=
            (revVar_pos_iff (fun η ↦ sipMeasure_pos hα η) h).mpr hh_nc
          have hdir_eq :
              revDirichletForm (sipRate c α (m + 1 + 1)) (sipMeasure α (m + 1 + 1)) h =
                gapSIPk c α (m + 1 + 1) * revVar (sipMeasure α (m + 1 + 1)) h := by
            rw [revDirichletForm_apply, ← sipGen_eq_jumpGenerator, hh_eig, l2Inner_comm,
              l2Inner_smul_left, revVar_eq_l2Inner_of_mem_ker_creOp hα hker]
          have hchain :
              min 1 (alphaMin α) * gapRW c α * revVar (sipMeasure α (m + 1 + 1)) h ≤
                gapSIPk c α (m + 1 + 1) * revVar (sipMeasure α (m + 1 + 1)) h := by
            rw [← hdir_eq]
            calc min 1 (alphaMin α) * gapRW c α * revVar (sipMeasure α (m + 1 + 1)) h
                ≤ ((((m + 1 : ℕ) : ℝ) + 1) * alphaMin α / (alphaMin α + (m + 1 : ℕ))) *
                    gapRW c α * revVar (sipMeasure α (m + 1 + 1)) h :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (min_one_le_mul_div_add (alphaMin_pos hα) hk1)
                      (gapRW_nonneg hc_symm hc_nonneg hα)) hvar_pos.le
              _ = (((m + 1 : ℕ) : ℝ) + 1) *
                    ((alphaMin α / (alphaMin α + (m + 1 : ℕ))) * gapRW c α) *
                    revVar (sipMeasure α (m + 1 + 1)) h := by ring
              _ ≤ (((m + 1 : ℕ) : ℝ) + 1) *
                    (univ.inf' univ_nonempty fun ξ : Xi V (m + 1) ↦
                      gapRW c (fun x ↦ α x + ξ x)) *
                    revVar (sipMeasure α (m + 1 + 1)) h :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (inf_gapRW_shift_ge hc_symm hc_nonneg hα (m + 1)) (by positivity)) hvar_pos.le
              _ ≤ revDirichletForm (sipRate c α (m + 1 + 1))
                    (sipMeasure α (m + 1 + 1)) h :=
                  lem_dirichlet_form_decomposition hc_symm hc_nonneg hα hker
          exact le_of_mul_le_mul_right hchain hvar_pos
      · rw [not_nontrivial_iff_subsingleton] at hnt
        rw [gapRW_eq_zero_of_subsingleton, gapSIPk_eq_zero_of_subsingleton, mul_zero]

/-- Universal upper and lower bounds for the spectral gap of the symmetric inclusion process on any
finite nonempty weighted graph:
$(1 \wedge \alpha_{\min})\, \mathrm{gap}_{\mathrm{RW}}(G, \alpha) \le
\mathrm{gap}_{\mathrm{SIP}}(G, \alpha) \le \mathrm{gap}_{\mathrm{RW}}(G, \alpha)$. -/
theorem spectral_gap_SIP {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) :
    min 1 (alphaMin α) * gapRW c α ≤ gapSIP c α ∧ gapSIP c α ≤ gapRW c α :=
  ⟨le_gapSIP fun k hk ↦ gapSIPk_lower_bound hc_symm hc_nonneg hα k (by omega),
    gapSIP_le_gapRW hc_symm hc_nonneg hα⟩

/-- Connected-graph specialization of the universal SIP spectral gap bounds (deriving
`[Nonempty V]` from `(supportGraph c).Connected`). -/
theorem spectral_gap_SIP_of_connected {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    {α : V → ℝ} (hG : (supportGraph c).Connected) (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) :
    have : Nonempty V := hG.nonempty
    min 1 (alphaMin α) * gapRW c α ≤ gapSIP c α ∧ gapSIP c α ≤ gapRW c α := by
  have : Nonempty V := hG.nonempty
  exact spectral_gap_SIP hc_symm hc_nonneg hα

/-- Aldous-type spectral gap identity for the symmetric inclusion process: when
$\alpha_{\min} \ge 1$,
$\mathrm{gap}_{\mathrm{SIP}}(G, \alpha) = \mathrm{gap}_{\mathrm{RW}}(G, \alpha)$. -/
theorem aldous_identity_SIP {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) (hmin : 1 ≤ alphaMin α) :
    gapSIP c α = gapRW c α := by
  obtain ⟨hlo, hhi⟩ := spectral_gap_SIP hc_symm hc_nonneg hα
  rw [min_eq_left hmin, one_mul] at hlo
  exact le_antisymm hhi hlo

/-- Particle-level Aldous-type spectral gap identity: when $\alpha_{\min} \ge 1$,
$\mathrm{gap}_k(G, \alpha) = \mathrm{gap}_{\mathrm{RW}}(G, \alpha)$ for all $k \ge 1$. -/
theorem gapSIPk_eq_gapRW_of_one_le_alphaMin {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y, c x y = c y x) (hc_nonneg : ∀ x y, 0 ≤ c x y)
    (hα : ∀ x, 0 < α x) (hmin : 1 ≤ alphaMin α) {k : ℕ} (hk : 1 ≤ k) :
    gapSIPk c α k = gapRW c α := by
  have hlo := gapSIPk_lower_bound hc_symm hc_nonneg hα k hk
  rw [min_eq_left hmin, one_mul] at hlo
  exact le_antisymm (gapSIPk_le_gapRW hc_symm hc_nonneg hα hk) hlo

/-- Connected-graph specialization of the Aldous-type spectral gap identity for SIP. -/
theorem aldous_identity_SIP_of_connected {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    {α : V → ℝ} (hG : (supportGraph c).Connected) (hc_symm : ∀ x y, c x y = c y x)
    (hc_nonneg : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x)
    (hmin : ∀ x : V, 1 ≤ α x) :
    gapSIP c α = gapRW c α := by
  have : Nonempty V := hG.nonempty
  exact aldous_identity_SIP hc_symm hc_nonneg hα (le_alphaMin hmin)

end MainTheorems

end Papers.arxiv_2303_16607

end
