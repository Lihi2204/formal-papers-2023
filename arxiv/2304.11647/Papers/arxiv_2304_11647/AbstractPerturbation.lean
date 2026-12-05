module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Perturbation Method in Orlicz Sequence Spaces", arXiv:2304.11647v1,
   https://arxiv.org/abs/2304.11647, DOI: https://doi.org/10.1007/s11228-024-00715-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Basic
public import Mathlib.Geometry.Convex.Cone.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Abstract Perturbation Spaces and Well-Posedness Modulo Compact

This module formalizes the abstract perturbation framework in the first half of Section 2 of
Hristina Topalova and Nadia Zlateva, *Perturbation Method in Orlicz Sequence Spaces*
(`arXiv:2304.11647v1`), under standard Lean axioms:

* `Papers.arxiv_2304_11647.eNetNoncompactness`: the `ℝ≥0∞`-valued `ε`-net index of noncompactness
  `α(A)`, its agreement with `Metric.hausdorffNoncompactness` on bounded sets, equivalence with
  compact `ε`-nets, distance-to-compact upper bound, and the Kuratowski nested intersection
  theorem.
* `Papers.arxiv_2304_11647.IsProperOn`, `Papers.arxiv_2304_11647.IsBoundedBelowOn`,
  `Papers.arxiv_2304_11647.epsArgmin`: extended-real minimization problems `(f, S)` and
  `ε`-argmin level sets `Ω_f^S(ε)`, including the sum-perturbation inclusion for `Ω_{f+g}^S(δ)`.
* `Papers.arxiv_2304_11647.IsWPMC`, `Papers.arxiv_2304_11647.IsTikhonovWellPosed`:
  well-posedness modulo compact (`wpmc`), Tikhonov singleton specialization, Kuratowski `ε`-net
  characterization, and the finite-dimensional bounded-domain theorem together with an
  unbounded-domain counterexample.
* `Papers.arxiv_2304_11647.PerturbationSpace`: perturbation cones of bounded continuous
  functions on `S` and the Baire-category abstract variational principle showing that `wpmc`
  perturbations form a dense `Gδ` subset of the perturbation cone.

## Main declarations

* `Papers.arxiv_2304_11647.eNetNoncompactness`,
  `Papers.arxiv_2304_11647.eNetNoncompactness_eq_ofReal_hausdorffNoncompactness`,
  `Papers.arxiv_2304_11647.eNetNoncompactness_eq_iInf_isCompact_epsNet`,
  `Papers.arxiv_2304_11647.eNetNoncompactness_le_of_exists_isCompact_infDist_le`,
  `Papers.arxiv_2304_11647.kuratowski_iInter_of_eNetNoncompactness_tendsto_zero`.
* `Papers.arxiv_2304_11647.IsProperOn`, `Papers.arxiv_2304_11647.IsBoundedBelowOn`,
  `Papers.arxiv_2304_11647.epsArgmin`, `Papers.arxiv_2304_11647.epsArgmin_add_subset`.
* `Papers.arxiv_2304_11647.IsWPMC`, `Papers.arxiv_2304_11647.IsTikhonovWellPosed`,
  `Papers.arxiv_2304_11647.isTikhonovWellPosed_iff_isWPMC_and_subsingleton`,
  `Papers.arxiv_2304_11647.isWPMC_iff_tendsto_eNetNoncompactness`,
  `Papers.arxiv_2304_11647.not_isWPMC_const_zero_real_univ`,
  `Papers.arxiv_2304_11647.isWPMC_of_finiteDimensional`.
* `Papers.arxiv_2304_11647.PerturbationSpace`,
  `Papers.arxiv_2304_11647.PerturbationSpace.zero_mem_cone`,
  `Papers.arxiv_2304_11647.PerturbationSpace.isGDelta_and_dense_wpmcSet`,
  `Papers.arxiv_2304_11647.PerturbationSpace.exists_lt_and_isWPMC`,
  `Papers.arxiv_2304_11647.PerturbationSpace.exists_lt_and_isWPMC_of_lowerSemicontinuous`.

## Source correspondence

* `main.tex` (`arXiv:2304.11647v1`), Section 2, lines 108–212:
  * Lines 110–111 (`α(S)` via finite or compact `ε`-nets):
    `eNetNoncompactness`, `eNetNoncompactness_eq_ofReal_hausdorffNoncompactness`,
    `eNetNoncompactness_eq_iInf_isCompact_epsNet`,
    `eNetNoncompactness_le_of_exists_isCompact_infDist_le`,
    `kuratowski_iInter_of_eNetNoncompactness_tendsto_zero`.
  * Lines 113–127 (`Ω_f^S(ε)` and `\label{eq:new-lema4}`):
    `epsArgmin`, `mem_epsArgmin_zero_iff`, `epsArgmin_add_subset`.
  * Definition 2.1 and Tikhonov singleton remark (lines 128–147):
    `IsWPMC`, `IsTikhonovWellPosed`, `isTikhonovWellPosed_iff_isWPMC_and_subsingleton`.
  * Equation (2.3) (`\label{eq:wpmc-characterization}`, lines 148–153):
    `isWPMC_iff_tendsto_eNetNoncompactness`.
  * Finite-dimensional remark (line 154):
    `not_isWPMC_const_zero_real_univ`, `const_zero_real_univ_discrepancy`,
    `isWPMC_of_finiteDimensional`.
  * Definition 2.2 (`\label{pert_sp}`, lines 156–173):
    `PerturbationSpace`, `PerturbationSpace.Span`, `PerturbationSpace.ConeType`,
    `PerturbationSpace.zero_mem_cone`.
  * Theorem 2.3 (`\label{min}`, lines 177–211):
    `PerturbationSpace.isGDelta_and_dense_wpmcSet`,
    `PerturbationSpace.exists_lt_and_isWPMC`,
    `PerturbationSpace.exists_lt_and_isWPMC_of_lowerSemicontinuous`.

## Formalization Notes

* Line 154 of `arXiv:2304.11647v1` remarks that if `X` is finite-dimensional and `S` is closed,
  then for every proper lower semicontinuous function `f : S → ℝ ∪ {+∞}` bounded below on `S` the
  problem `(f, S)` is `wpmc`. Without boundedness of `S` (or coercivity of `f`), the zero function
  `f = 0` on `S = Set.univ ⊆ ℝ` satisfies all stated assumptions while `Ω_f^S(0) = Set.univ` is
  noncompact (`not_isWPMC_const_zero_real_univ`, `const_zero_real_univ_discrepancy`). Adding
  `Bornology.IsBounded S` restores the statement (`isWPMC_of_finiteDimensional`).
-/

@[expose] public section

namespace Papers.arxiv_2304_11647

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Extended `ε`-Net Measure of Noncompactness -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The extended `ε`-net measure of noncompactness of a subset `A` of a pseudometric space,
defined in `ℝ≥0∞` as the infimum of all positive radii `ε > 0` for which `A` admits a finite
`ε`-net (`⊤` when `A` is unbounded). -/
noncomputable def eNetNoncompactness (A : Set X) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : 0 < ε ∧ Metric.HasFiniteEpsNet (ε : ℝ) A), (ε : ℝ≥0∞)

/-- Definitional unfolding of `eNetNoncompactness`. -/
lemma eNetNoncompactness_def (A : Set X) :
    eNetNoncompactness A =
      ⨅ (ε : ℝ≥0) (_ : 0 < ε ∧ Metric.HasFiniteEpsNet (ε : ℝ) A), (ε : ℝ≥0∞) :=
  rfl

private lemma eNetNoncompactness_le_coe {A : Set X} {ε : ℝ≥0} (hε : 0 < ε)
    (hnet : Metric.HasFiniteEpsNet (ε : ℝ) A) :
    eNetNoncompactness A ≤ (ε : ℝ≥0∞) :=
  iInf₂_le ε ⟨hε, hnet⟩

private lemma eNetNoncompactness_le_ofReal {A : Set X} {ε : ℝ} (hε : 0 < ε)
    (hnet : Metric.HasFiniteEpsNet ε A) :
    eNetNoncompactness A ≤ ENNReal.ofReal ε := by
  let ε₀ : ℝ≥0 := ⟨ε, hε.le⟩
  have hε₀ : 0 < ε₀ := NNReal.coe_pos.mp hε
  have hnet₀ : Metric.HasFiniteEpsNet (ε₀ : ℝ) A := hnet
  have heq : ((ε₀ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ε :=
    (ENNReal.ofReal_coe_nnreal (p := ε₀)).symm
  exact heq ▸ eNetNoncompactness_le_coe hε₀ hnet₀

private lemma exists_hasFiniteEpsNet_of_eNetNoncompactness_lt {A : Set X} {r : ℝ≥0∞}
    (h : eNetNoncompactness A < r) :
    ∃ ε : ℝ≥0, 0 < ε ∧ Metric.HasFiniteEpsNet (ε : ℝ) A ∧ (ε : ℝ≥0∞) < r := by
  rw [eNetNoncompactness_def] at h
  obtain ⟨ε, ⟨hε, hnet⟩, hlt⟩ := by
    simpa only [iInf_lt_iff, exists_prop] using h
  exact ⟨ε, hε, hnet, hlt⟩

/-- Unconditional monotonicity of `eNetNoncompactness` with respect to set inclusion. -/
theorem eNetNoncompactness_mono {A B : Set X} (hAB : A ⊆ B) :
    eNetNoncompactness A ≤ eNetNoncompactness B :=
  iInf₂_mono' fun ε ⟨hε, hnet⟩ ↦ ⟨ε, ⟨hε, hnet.mono_set hAB⟩, le_rfl⟩

private lemma eNetNoncompactness_eq_zero_of_totallyBounded {A : Set X} (hA : TotallyBounded A) :
    eNetNoncompactness A = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  exact eNetNoncompactness_le_coe hε
    (Metric.totallyBounded_iff_hasFiniteEpsNet.mp hA (ε : ℝ) (NNReal.coe_pos.mpr hε))

@[simp, grind =]
theorem eNetNoncompactness_empty : eNetNoncompactness (∅ : Set X) = 0 :=
  eNetNoncompactness_eq_zero_of_totallyBounded totallyBounded_empty

@[simp, grind =]
theorem eNetNoncompactness_singleton (x : X) : eNetNoncompactness ({x} : Set X) = 0 :=
  eNetNoncompactness_eq_zero_of_totallyBounded (totallyBounded_singleton x)

/-- A set has finite `eNetNoncompactness` (`< ⊤`) if and only if it is bounded. -/
theorem eNetNoncompactness_lt_top_iff_isBounded {A : Set X} :
    eNetNoncompactness A < ⊤ ↔ Bornology.IsBounded A := by
  constructor
  · intro hlt
    obtain ⟨ε, -, hnet, -⟩ := exists_hasFiniteEpsNet_of_eNetNoncompactness_lt hlt
    exact hnet.isBounded
  · intro hA
    obtain ⟨ε, hε, hnet⟩ := hA.exists_hasFiniteEpsNet
    exact (eNetNoncompactness_le_ofReal hε hnet).trans_lt ENNReal.ofReal_lt_top

/-- On bounded sets, `eNetNoncompactness` agrees with `ENNReal.ofReal` of
`Metric.hausdorffNoncompactness`. -/
theorem eNetNoncompactness_eq_ofReal_hausdorffNoncompactness {A : Set X}
    (hA : Bornology.IsBounded A) :
    eNetNoncompactness A = ENNReal.ofReal (Metric.hausdorffNoncompactness A) := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_real : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
    have hχ_nonneg : 0 ≤ Metric.hausdorffNoncompactness A :=
      Metric.hausdorffNoncompactness_nonneg A
    have hlt : Metric.hausdorffNoncompactness A < Metric.hausdorffNoncompactness A + δ :=
      lt_add_of_pos_right _ hδ_real
    have hnet : Metric.HasFiniteEpsNet (Metric.hausdorffNoncompactness A + δ) A :=
      Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt hA hlt
    have hpos : 0 < Metric.hausdorffNoncompactness A + δ :=
      add_pos_of_nonneg_of_pos hχ_nonneg hδ_real
    calc
      eNetNoncompactness A ≤ ENNReal.ofReal (Metric.hausdorffNoncompactness A + δ) :=
        eNetNoncompactness_le_ofReal hpos hnet
      _ = ENNReal.ofReal (Metric.hausdorffNoncompactness A) + (δ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hχ_nonneg hδ_real.le, ENNReal.ofReal_coe_nnreal]
  · refine le_iInf₂ fun ε ⟨hε, hnet⟩ ↦ ?_
    have hle : Metric.hausdorffNoncompactness A ≤ (ε : ℝ) :=
      Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet (NNReal.coe_pos.mpr hε) hnet
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle

/-- A set has `eNetNoncompactness` equal to `0` if and only if it is totally bounded. -/
theorem eNetNoncompactness_eq_zero_iff_totallyBounded {A : Set X} :
    eNetNoncompactness A = 0 ↔ TotallyBounded A := by
  refine ⟨fun h0 ↦ Metric.totallyBounded_iff_hasFiniteEpsNet.mpr fun ε hε ↦ ?_,
    eNetNoncompactness_eq_zero_of_totallyBounded⟩
  have hlt : eNetNoncompactness A < ENNReal.ofReal ε := by
    rw [h0]
    exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨δ, -, hnet, hδ_lt⟩ := exists_hasFiniteEpsNet_of_eNetNoncompactness_lt hlt
  have hδ_le : (δ : ℝ) ≤ ε :=
    (ENNReal.ofReal_coe_nnreal (p := δ) ▸ hδ_lt).le |> (ENNReal.ofReal_le_ofReal_iff hε.le).mp
  exact hnet.mono_radius hδ_le

/-- In a complete pseudometric space, a set has `eNetNoncompactness` equal to `0` if and only if
its closure is compact. -/
theorem eNetNoncompactness_eq_zero_iff_isCompact_closure [CompleteSpace X] {A : Set X} :
    eNetNoncompactness A = 0 ↔ IsCompact (closure A) := by
  rw [eNetNoncompactness_eq_zero_iff_totallyBounded, isCompact_iff_totallyBounded_isComplete]
  exact ⟨fun h ↦ ⟨h.closure, isClosed_closure.isComplete⟩, fun h ↦ h.1.subset subset_closure⟩

/-- Equivalence of finite `ε`-nets and compact `ε`-nets in the definition of
`eNetNoncompactness`. -/
theorem eNetNoncompactness_eq_iInf_isCompact_epsNet (A : Set X) :
    eNetNoncompactness A =
      ⨅ (ε : ℝ≥0) (_ : 0 < ε ∧ ∃ K : Set X, IsCompact K ∧ Metric.IsEpsNet (ε : ℝ) A K),
        (ε : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ε ⟨hε, K, hK, hAK⟩ ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨F, hF⟩ :=
      Metric.totallyBounded_iff_hasFiniteEpsNet.mp hK.totallyBounded (δ : ℝ)
        (NNReal.coe_pos.mpr hδ)
    obtain ⟨hF_fin, hKF⟩ := Metric.isFiniteEpsNet_def.mp hF
    have hAF : Metric.HasFiniteEpsNet (((ε + δ : ℝ≥0) : ℝ)) A := by
      refine Metric.hasFiniteEpsNet_def.mpr ⟨F, Metric.isFiniteEpsNet_def.mpr ⟨hF_fin, ?_⟩⟩
      refine Metric.isEpsNet_def.mpr fun x hx ↦ ?_
      obtain ⟨k, hkK, hxk⟩ := Metric.isEpsNet_def.mp hAK x hx
      obtain ⟨s, hsF, hks⟩ := Metric.isEpsNet_def.mp hKF k hkK
      refine ⟨s, hsF, ?_⟩
      calc
        dist x s ≤ dist x k + dist k s := dist_triangle x k s
        _ < (ε : ℝ) + (δ : ℝ) := add_lt_add hxk hks
        _ = ((ε + δ : ℝ≥0) : ℝ) := by norm_cast
    have hpos : 0 < ε + δ := add_pos hε hδ
    simpa only [ENNReal.coe_add] using eNetNoncompactness_le_coe hpos hAF
  · refine iInf₂_mono' fun ε ⟨hε, hnet⟩ ↦ ?_
    obtain ⟨F, hF⟩ := Metric.hasFiniteEpsNet_def.mp hnet
    obtain ⟨hF_fin, hAF⟩ := Metric.isFiniteEpsNet_def.mp hF
    exact ⟨ε, ⟨hε, F, hF_fin.isCompact, hAF⟩, le_rfl⟩

/-- Upper bound on `eNetNoncompactness` from pointwise `Metric.infDist` to a nonempty compact set
`K`. -/
theorem eNetNoncompactness_le_of_exists_isCompact_infDist_le {A K : Set X} {ε : ℝ}
    (hKne : K.Nonempty) (hK : IsCompact K) (hε : 0 ≤ ε)
    (hdist : ∀ y ∈ A, Metric.infDist y K ≤ ε) :
    eNetNoncompactness A ≤ ENNReal.ofReal ε := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_real : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  let r : ℝ≥0 := ⟨ε + δ, add_nonneg hε hδ_real.le⟩
  have hr_pos : 0 < r := NNReal.coe_pos.mp (add_pos_of_nonneg_of_pos hε hδ_real)
  have hAK : Metric.IsEpsNet (r : ℝ) A K := by
    refine Metric.isEpsNet_def.mpr fun y hy ↦ ?_
    have hlt : Metric.infDist y K < (r : ℝ) := by
      change Metric.infDist y K < ε + δ
      exact (hdist y hy).trans_lt (lt_add_of_pos_right ε hδ_real)
    exact (Metric.infDist_lt_iff hKne).mp hlt
  have hle : eNetNoncompactness A ≤ (r : ℝ≥0∞) := by
    rw [eNetNoncompactness_eq_iInf_isCompact_epsNet]
    exact iInf₂_le r ⟨hr_pos, K, hK, hAK⟩
  calc
    eNetNoncompactness A ≤ (r : ℝ≥0∞) := hle
    _ = ENNReal.ofReal (ε + δ) := (ENNReal.ofReal_coe_nnreal (p := r)).symm
    _ = ENNReal.ofReal ε + (δ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add hε hδ_real.le, ENNReal.ofReal_coe_nnreal]

end PseudoMetricSpace

/-! ### Kuratowski Nested Intersection Theorem -/

section Kuratowski

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Kuratowski nested intersection theorem (nonemptiness)**: in a complete metric space, any
antitone sequence of nonempty closed sets whose `eNetNoncompactness` tends to `0` has nonempty
intersection. -/
theorem nonempty_iInter_of_eNetNoncompactness_tendsto_zero {A : ℕ → Set X}
    (hanti : Antitone A) (hne : ∀ n, (A n).Nonempty) (hcl : ∀ n, IsClosed (A n))
    (htend : Tendsto (fun n ↦ eNetNoncompactness (A n)) atTop (𝓝 0)) :
    (⋂ n, A n).Nonempty := by
  let u : ℕ → X := fun n ↦ (hne n).choose
  have hu : ∀ n, u n ∈ A n := fun n ↦ (hne n).choose_spec
  have htb : TotallyBounded (range u) := by
    refine Metric.totallyBounded_iff_hasFiniteEpsNet.mpr fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, eNetNoncompactness (A n) < ENNReal.ofReal ε :=
      htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨N, hN⟩ := hev.exists
    obtain ⟨δ, -, hnetN, hδ_lt⟩ := exists_hasFiniteEpsNet_of_eNetNoncompactness_lt hN
    have hδ_le : (δ : ℝ) ≤ ε :=
      (ENNReal.ofReal_coe_nnreal (p := δ) ▸ hδ_lt).le |> (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    have hnet_tail : Metric.HasFiniteEpsNet ε (A N) := hnetN.mono_radius hδ_le
    obtain ⟨F₁, hF₁⟩ := Metric.hasFiniteEpsNet_def.mp hnet_tail
    obtain ⟨hF₁_fin, hF₁_net⟩ := Metric.isFiniteEpsNet_def.mp hF₁
    let F₂ : Set X := u '' {k : ℕ | k < N}
    have hF₂_fin : F₂.Finite := (finite_lt_nat N).image u
    refine Metric.hasFiniteEpsNet_def.mpr
      ⟨F₁ ∪ F₂, Metric.isFiniteEpsNet_def.mpr ⟨hF₁_fin.union hF₂_fin, ?_⟩⟩
    refine Metric.isEpsNet_def.mpr ?_
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k N with hk | hk
    · exact ⟨u k, Or.inr ⟨k, hk, rfl⟩, by simpa only [dist_self] using hε⟩
    · have huk : u k ∈ A N := hanti hk (hu k)
      obtain ⟨s, hs, hdist⟩ := Metric.isEpsNet_def.mp hF₁_net (u k) huk
      exact ⟨s, Or.inl hs, hdist⟩
  have hK : IsCompact (closure (range u)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
  let B : ℕ → Set X := fun n ↦ closure (range u) ∩ A n
  have hB_anti : ∀ n, B (n + 1) ⊆ B n := fun n ↦
    inter_subset_inter_right _ (hanti (Nat.le_succ n))
  have hB_ne : ∀ n, (B n).Nonempty := fun n ↦ ⟨u n, subset_closure (mem_range_self n), hu n⟩
  have hB0_compact : IsCompact (B 0) := hK.inter_right (hcl 0)
  have hB_closed : ∀ n, IsClosed (B n) := fun n ↦ isClosed_closure.inter (hcl n)
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B hB_anti hB_ne hB0_compact
      hB_closed
  exact ⟨x, mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).2⟩

/-- **Kuratowski nested intersection theorem (compactness)**: in a complete metric space, if `A`
is a sequence of closed sets whose `eNetNoncompactness` tends to `0`, then `⋂ n, A n` is
compact. -/
theorem isCompact_iInter_of_eNetNoncompactness_tendsto_zero {A : ℕ → Set X}
    (hcl : ∀ n, IsClosed (A n))
    (htend : Tendsto (fun n ↦ eNetNoncompactness (A n)) atTop (𝓝 0)) :
    IsCompact (⋂ n, A n) := by
  have hle : ∀ n, eNetNoncompactness (⋂ k, A k) ≤ eNetNoncompactness (A n) := fun n ↦
    eNetNoncompactness_mono (iInter_subset A n)
  have hzero : eNetNoncompactness (⋂ k, A k) = 0 :=
    le_antisymm (ge_of_tendsto' htend hle) zero_le
  have htb : TotallyBounded (⋂ k, A k) :=
    eNetNoncompactness_eq_zero_iff_totallyBounded.mp hzero
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, (isClosed_iInter hcl).isComplete⟩

/-- **Kuratowski nested intersection theorem (Hausdorff convergence to the intersection)**: in a
complete metric space, for any antitone sequence of closed sets whose `eNetNoncompactness` tends
to `0` and any `r > 0`, eventually every point of `A n` lies within `Metric.infDist < r` of
`⋂ k, A k`. -/
theorem exists_forall_infDist_iInter_lt_of_eNetNoncompactness_tendsto_zero {A : ℕ → Set X}
    (hanti : Antitone A) (hcl : ∀ n, IsClosed (A n))
    (htend : Tendsto (fun n ↦ eNetNoncompactness (A n)) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ A n, Metric.infDist x (⋂ k, A k) < r := by
  by_contra hcontra
  push Not at hcontra
  let C : ℕ → Set X := fun n ↦ A n ∩ {x : X | r ≤ Metric.infDist x (⋂ k, A k)}
  have hC_anti : Antitone C := fun m n hmn ↦ inter_subset_inter_left _ (hanti hmn)
  have hC_ne : ∀ N : ℕ, (C N).Nonempty := by
    intro N
    obtain ⟨n, hnN, x, hxAn, hrx⟩ := hcontra N
    exact ⟨x, hanti hnN hxAn, hrx⟩
  have hC_cl : ∀ n, IsClosed (C n) := fun n ↦
    (hcl n).inter (isClosed_Ici.preimage (Metric.continuous_infDist_pt (s := ⋂ k, A k)))
  have hC_tend : Tendsto (fun n ↦ eNetNoncompactness (C n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) (fun n ↦ eNetNoncompactness_mono inter_subset_left)
  obtain ⟨z, hz⟩ :=
    nonempty_iInter_of_eNetNoncompactness_tendsto_zero hC_anti hC_ne hC_cl hC_tend
  have hzA : z ∈ ⋂ k, A k := mem_iInter.mpr fun k ↦ (mem_iInter.mp hz k).1
  have hz_ge : r ≤ Metric.infDist z (⋂ k, A k) := (mem_iInter.mp hz 0).2
  rw [Metric.infDist_zero_of_mem hzA] at hz_ge
  linarith

/-- **Kuratowski nested intersection theorem**: in a complete metric space, any antitone sequence
of nonempty closed sets whose `eNetNoncompactness` tends to `0` has a nonempty compact
intersection attracting the sets uniformly in distance. -/
theorem kuratowski_iInter_of_eNetNoncompactness_tendsto_zero {A : ℕ → Set X}
    (hanti : Antitone A) (hne : ∀ n, (A n).Nonempty) (hcl : ∀ n, IsClosed (A n))
    (htend : Tendsto (fun n ↦ eNetNoncompactness (A n)) atTop (𝓝 0)) :
    (⋂ n, A n).Nonempty ∧
      IsCompact (⋂ n, A n) ∧
      ∀ r > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ A n, Metric.infDist x (⋂ k, A k) < r :=
  ⟨nonempty_iInter_of_eNetNoncompactness_tendsto_zero hanti hne hcl htend,
    isCompact_iInter_of_eNetNoncompactness_tendsto_zero hcl htend,
    fun _ hr ↦
      exists_forall_infDist_iInter_lt_of_eNetNoncompactness_tendsto_zero hanti hcl htend hr⟩

end Kuratowski

/-! ### Extended-Real Minimization and `ε`-Argmin Sets -/

section Minimization

/-- An `EReal`-valued function `f` is proper on `S` if it never takes the value `⊥` on `S` and
attains a value strictly less than `⊤` at some point of `S`. -/
def IsProperOn {X : Type*} (S : Set X) (f : X → EReal) : Prop :=
  (∀ x ∈ S, f x ≠ ⊥) ∧ ∃ x ∈ S, f x ≠ ⊤

/-- Definitional unfolding of `IsProperOn`. -/
lemma isProperOn_def {X : Type*} (S : Set X) (f : X → EReal) :
    IsProperOn S f = ((∀ x ∈ S, f x ≠ ⊥) ∧ ∃ x ∈ S, f x ≠ ⊤) :=
  rfl

@[simp, grind =]
theorem isProperOn_iff {X : Type*} {S : Set X} {f : X → EReal} :
    IsProperOn S f ↔ (∀ x ∈ S, f x ≠ ⊥) ∧ ∃ x ∈ S, f x ≠ ⊤ :=
  Iff.rfl

/-- An `EReal`-valued function `f` is bounded below on `S` if it is bounded below on `S` by some
real constant `m : ℝ`. -/
def IsBoundedBelowOn {X : Type*} (S : Set X) (f : X → EReal) : Prop :=
  ∃ m : ℝ, ∀ x ∈ S, (m : EReal) ≤ f x

/-- Definitional unfolding of `IsBoundedBelowOn`. -/
lemma isBoundedBelowOn_def {X : Type*} (S : Set X) (f : X → EReal) :
    IsBoundedBelowOn S f = ∃ m : ℝ, ∀ x ∈ S, (m : EReal) ≤ f x :=
  rfl

@[simp, grind =]
theorem isBoundedBelowOn_iff {X : Type*} {S : Set X} {f : X → EReal} :
    IsBoundedBelowOn S f ↔ ∃ m : ℝ, ∀ x ∈ S, (m : EReal) ≤ f x :=
  Iff.rfl

/-- The `ε`-argmin level set `Ω_f^S(ε) = {x ∈ S | f x ≤ inf_S f + ε}` of an `EReal`-valued
function `f` on `S`. -/
noncomputable def epsArgmin {X : Type*} (f : X → EReal) (S : Set X) (ε : ℝ) : Set X :=
  {x ∈ S | f x ≤ sInf (f '' S) + (ε : EReal)}

/-- Definitional unfolding of `epsArgmin`. -/
lemma epsArgmin_def {X : Type*} (f : X → EReal) (S : Set X) (ε : ℝ) :
    epsArgmin f S ε = {x ∈ S | f x ≤ sInf (f '' S) + (ε : EReal)} :=
  rfl

@[simp, grind =]
theorem mem_epsArgmin_iff {X : Type*} {f : X → EReal} {S : Set X} {ε : ℝ} {x : X} :
    x ∈ epsArgmin f S ε ↔ x ∈ S ∧ f x ≤ sInf (f '' S) + (ε : EReal) :=
  Iff.rfl

/-- Every `ε`-argmin set on `S` is contained in `S`. -/
theorem epsArgmin_subset {X : Type*} {f : X → EReal} {S : Set X} {ε : ℝ} :
    epsArgmin f S ε ⊆ S :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `epsArgmin` with respect to the tolerance parameter `ε`. -/
theorem epsArgmin_mono {X : Type*} {f : X → EReal} {S : Set X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    epsArgmin f S ε₁ ⊆ epsArgmin f S ε₂ := by
  intro x hx
  exact ⟨hx.1, hx.2.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hε))⟩

/-- If `f` is proper and bounded below on `S`, then `sInf (f '' S)` is a finite real number. -/
theorem sInf_eq_coe_of_isProperOn_of_isBoundedBelowOn {X : Type*} {S : Set X} {f : X → EReal}
    (hprop : IsProperOn S f) (hbdd : IsBoundedBelowOn S f) :
    ∃ v : ℝ, sInf (f '' S) = (v : EReal) := by
  obtain ⟨_, x₀, hx₀S, hfx₀_top⟩ := hprop
  obtain ⟨m, hm⟩ := hbdd
  have hle_top : sInf (f '' S) < ⊤ :=
    (sInf_le (mem_image_of_mem f hx₀S)).trans_lt (lt_top_iff_ne_top.mpr hfx₀_top)
  have hge_bot : (m : EReal) ≤ sInf (f '' S) := by
    refine le_sInf ?_
    rintro _ ⟨x, hxS, rfl⟩
    exact hm x hxS
  have hne_bot : sInf (f '' S) ≠ ⊥ :=
    ((EReal.bot_lt_coe m).trans_le hge_bot).ne'
  exact ⟨(sInf (f '' S)).toReal, (EReal.coe_toReal hle_top.ne hne_bot).symm⟩

/-- At tolerance `0`, `epsArgmin f S 0` is the exact set of minimizers of `f` on `S`. -/
theorem mem_epsArgmin_zero_iff {X : Type*} {f : X → EReal} {S : Set X} {x : X} :
    x ∈ epsArgmin f S 0 ↔ x ∈ S ∧ ∀ y ∈ S, f x ≤ f y := by
  simp only [mem_epsArgmin_iff, EReal.coe_zero, add_zero, le_sInf_iff, forall_mem_image]

/-- For every `ε > 0`, a proper function bounded below on `S` has a nonempty `ε`-argmin set. -/
theorem nonempty_epsArgmin {X : Type*} {S : Set X} {f : X → EReal}
    (hprop : IsProperOn S f) (hbdd : IsBoundedBelowOn S f) {ε : ℝ} (hε : 0 < ε) :
    (epsArgmin f S ε).Nonempty := by
  obtain ⟨v, hv⟩ := sInf_eq_coe_of_isProperOn_of_isBoundedBelowOn hprop hbdd
  have hlt : sInf (f '' S) < sInf (f '' S) + (ε : EReal) := by
    rw [hv, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨_, ⟨x, hxS, rfl⟩, hfx⟩ := sInf_lt_iff.mp hlt
  exact ⟨x, hxS, hfx.le⟩

/-- When `S` is closed and `f` is lower semicontinuous on `S`, every `ε`-argmin set
`epsArgmin f S ε` is closed. -/
theorem isClosed_epsArgmin {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → EReal}
    (hS : IsClosed S) (hf : LowerSemicontinuousOn f S) (ε : ℝ) :
    IsClosed (epsArgmin f S ε) := by
  obtain ⟨v, hv_closed, heq⟩ :=
    lowerSemicontinuousOn_iff_preimage_Iic.mp hf (sInf (f '' S) + (ε : EReal))
  have hset : epsArgmin f S ε = S ∩ f ⁻¹' Iic (sInf (f '' S) + (ε : EReal)) := rfl
  rw [hset, heq]
  exact hS.inter hv_closed

private lemma le_add_zero_of_forall_pos {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) : a ≤ b + (0 : EReal) := by
  rw [add_zero]
  induction b with
  | bot =>
    simpa only [EReal.bot_add] using h 1 zero_lt_one
  | top =>
    exact le_top
  | coe v =>
    induction a with
    | bot => exact bot_le
    | top =>
      have h1 := h 1 zero_lt_one
      rw [← EReal.coe_add] at h1
      exact (not_le_of_gt (EReal.coe_lt_top (v + 1)) h1).elim
    | coe u =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε' := h ε hε
      rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hε'

/-- The intersection of `epsArgmin f S ε` over all positive tolerances `ε > 0` equals the exact
minimizer set `epsArgmin f S 0`. -/
theorem iInter_epsArgmin_pos_eq_zero {X : Type*} (f : X → EReal) (S : Set X) :
    (⋂ ε : {r : ℝ // 0 < r}, epsArgmin f S ε.1) = epsArgmin f S 0 := by
  ext x
  constructor
  · intro hx
    have hx1 : x ∈ epsArgmin f S 1 := mem_iInter.mp hx ⟨1, zero_lt_one⟩
    refine ⟨hx1.1, ?_⟩
    rw [EReal.coe_zero]
    exact le_add_zero_of_forall_pos fun ε hε ↦ (mem_iInter.mp hx ⟨ε, hε⟩).2
  · intro hx
    exact mem_iInter.mpr fun ε ↦ epsArgmin_mono ε.2.le hx

/-- The countable intersection of `epsArgmin f S (1 / (n + 1))` over `n : ℕ` equals the exact
minimizer set `epsArgmin f S 0`. -/
theorem iInter_epsArgmin_one_div_nat_eq_zero {X : Type*} (f : X → EReal) (S : Set X) :
    (⋂ n : ℕ, epsArgmin f S (1 / ((n : ℝ) + 1))) = epsArgmin f S 0 := by
  rw [← iInter_epsArgmin_pos_eq_zero]
  ext x
  constructor
  · intro hx
    refine mem_iInter.mpr fun ⟨ε, hε⟩ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact epsArgmin_mono hn.le (mem_iInter.mp hx n)
  · intro hx
    exact mem_iInter.mpr fun n ↦ mem_iInter.mp hx ⟨1 / ((n : ℝ) + 1), by positivity⟩

/-- Sum-perturbation inclusion for `ε`-argmin sets: if `f` and `g` are proper and bounded below on
`S` and share a common `δ`-minimizer on `S`, then every `δ`-minimizer of `f + g` on `S` is a
`(3 * δ)`-minimizer of both `f` and `g` on `S`. -/
theorem epsArgmin_add_subset {X : Type*} {S : Set X} {f g : X → EReal} {δ : ℝ}
    (hf_prop : IsProperOn S f) (hg_prop : IsProperOn S g)
    (hf_bdd : IsBoundedBelowOn S f) (hg_bdd : IsBoundedBelowOn S g)
    (hne : (epsArgmin f S δ ∩ epsArgmin g S δ).Nonempty) :
    epsArgmin (f + g) S δ ⊆ epsArgmin f S (3 * δ) ∩ epsArgmin g S (3 * δ) := by
  obtain ⟨vf, hvf⟩ := sInf_eq_coe_of_isProperOn_of_isBoundedBelowOn hf_prop hf_bdd
  obtain ⟨vg, hvg⟩ := sInf_eq_coe_of_isProperOn_of_isBoundedBelowOn hg_prop hg_bdd
  obtain ⟨x, ⟨hxS, hfx⟩, ⟨-, hgx⟩⟩ := hne
  rw [hvf, ← EReal.coe_add] at hfx
  rw [hvg, ← EReal.coe_add] at hgx
  have hfx_top : f x ≠ ⊤ := (hfx.trans_lt (EReal.coe_lt_top _)).ne
  have hgx_top : g x ≠ ⊤ := (hgx.trans_lt (EReal.coe_lt_top _)).ne
  have hfx_bot : f x ≠ ⊥ := hf_prop.1 x hxS
  have hgx_bot : g x ≠ ⊥ := hg_prop.1 x hxS
  lift f x to ℝ using ⟨hfx_top, hfx_bot⟩ with rx hrx
  lift g x to ℝ using ⟨hgx_top, hgx_bot⟩ with sx hsx
  have hrx_le : rx ≤ vf + δ := EReal.coe_le_coe_iff.mp hfx
  have hsx_le : sx ≤ vg + δ := EReal.coe_le_coe_iff.mp hgx
  have hinf_fg : sInf ((f + g) '' S) ≤ ((rx + sx : ℝ) : EReal) := by
    refine (sInf_le (mem_image_of_mem (f + g) hxS)).trans ?_
    simp only [Pi.add_apply, ← hrx, ← hsx, EReal.coe_add, le_rfl]
  intro y hy
  obtain ⟨hyS, hfgy⟩ := mem_epsArgmin_iff.mp hy
  have hfgy_le : f y + g y ≤ ((rx + sx + δ : ℝ) : EReal) := by
    calc
      f y + g y ≤ sInf ((f + g) '' S) + (δ : EReal) := hfgy
      _ ≤ ((rx + sx : ℝ) : EReal) + (δ : EReal) := add_le_add hinf_fg le_rfl
      _ = ((rx + sx + δ : ℝ) : EReal) := by simp only [EReal.coe_add]
  have hfy_ge : (vf : EReal) ≤ f y := hvf ▸ sInf_le (mem_image_of_mem f hyS)
  have hgy_ge : (vg : EReal) ≤ g y := hvg ▸ sInf_le (mem_image_of_mem g hyS)
  have hfy_bot : f y ≠ ⊥ := hf_prop.1 y hyS
  have hgy_bot : g y ≠ ⊥ := hg_prop.1 y hyS
  have hfy_top : f y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot hgy_bot] at hfgy_le
    exact not_le_of_gt (EReal.coe_lt_top _) hfgy_le
  have hgy_top : g y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot hfy_bot] at hfgy_le
    exact not_le_of_gt (EReal.coe_lt_top _) hfgy_le
  lift f y to ℝ using ⟨hfy_top, hfy_bot⟩ with ry hry
  lift g y to ℝ using ⟨hgy_top, hgy_bot⟩ with sy hsy
  have hry_ge : vf ≤ ry := EReal.coe_le_coe_iff.mp hfy_ge
  have hsy_ge : vg ≤ sy := EReal.coe_le_coe_iff.mp hgy_ge
  have hsum_le : ry + sy ≤ rx + sx + δ := by
    rw [← EReal.coe_add] at hfgy_le
    exact EReal.coe_le_coe_iff.mp hfgy_le
  refine ⟨mem_epsArgmin_iff.mpr ⟨hyS, ?_⟩, mem_epsArgmin_iff.mpr ⟨hyS, ?_⟩⟩
  · rw [← hry, hvf, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · rw [← hsy, hvg, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

end Minimization

/-! ### Well-Posedness Modulo Compact and Tikhonov Well-Posedness -/

section WellPosedness

/-- A minimization problem `(f, S)` is *well-posed modulo compact* (`IsWPMC f S`) if `inf_S f` is
finite, the exact minimizer set `epsArgmin f S 0` is nonempty and compact, and every minimizing
sequence in `S` converges in `Metric.infDist` to `epsArgmin f S 0`. -/
def IsWPMC {X : Type*} [PseudoMetricSpace X] (f : X → EReal) (S : Set X) : Prop :=
  (∃ v : ℝ, sInf (f '' S) = (v : EReal)) ∧
    (epsArgmin f S 0).Nonempty ∧
    IsCompact (epsArgmin f S 0) ∧
    ∀ x : ℕ → X, (∀ n, x n ∈ S) →
      Tendsto (fun n ↦ f (x n)) atTop (𝓝 (sInf (f '' S))) →
      Tendsto (fun n ↦ Metric.infDist (x n) (epsArgmin f S 0)) atTop (𝓝 0)

/-- Definitional unfolding of `IsWPMC`. -/
lemma isWPMC_def {X : Type*} [PseudoMetricSpace X] (f : X → EReal) (S : Set X) :
    IsWPMC f S =
      ((∃ v : ℝ, sInf (f '' S) = (v : EReal)) ∧
        (epsArgmin f S 0).Nonempty ∧
        IsCompact (epsArgmin f S 0) ∧
        ∀ x : ℕ → X, (∀ n, x n ∈ S) →
          Tendsto (fun n ↦ f (x n)) atTop (𝓝 (sInf (f '' S))) →
          Tendsto (fun n ↦ Metric.infDist (x n) (epsArgmin f S 0)) atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isWPMC_iff {X : Type*} [PseudoMetricSpace X] {f : X → EReal} {S : Set X} :
    IsWPMC f S ↔
      (∃ v : ℝ, sInf (f '' S) = (v : EReal)) ∧
        (epsArgmin f S 0).Nonempty ∧
        IsCompact (epsArgmin f S 0) ∧
        ∀ x : ℕ → X, (∀ n, x n ∈ S) →
          Tendsto (fun n ↦ f (x n)) atTop (𝓝 (sInf (f '' S))) →
          Tendsto (fun n ↦ Metric.infDist (x n) (epsArgmin f S 0)) atTop (𝓝 0) :=
  Iff.rfl

/-- A minimization problem `(f, S)` is *Tikhonov well-posed* (`IsTikhonovWellPosed f S`) if
`inf_S f` is finite, `f` has a unique minimizer `x₀ ∈ S` (`epsArgmin f S 0 = {x₀}`), and every
minimizing sequence in `S` converges to `x₀`. -/
def IsTikhonovWellPosed {X : Type*} [PseudoMetricSpace X] (f : X → EReal) (S : Set X) : Prop :=
  (∃ v : ℝ, sInf (f '' S) = (v : EReal)) ∧
    ∃ x₀ ∈ S, epsArgmin f S 0 = {x₀} ∧
      ∀ x : ℕ → X, (∀ n, x n ∈ S) →
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 (sInf (f '' S))) →
        Tendsto x atTop (𝓝 x₀)

/-- Definitional unfolding of `IsTikhonovWellPosed`. -/
lemma isTikhonovWellPosed_def {X : Type*} [PseudoMetricSpace X] (f : X → EReal) (S : Set X) :
    IsTikhonovWellPosed f S =
      ((∃ v : ℝ, sInf (f '' S) = (v : EReal)) ∧
        ∃ x₀ ∈ S, epsArgmin f S 0 = {x₀} ∧
          ∀ x : ℕ → X, (∀ n, x n ∈ S) →
            Tendsto (fun n ↦ f (x n)) atTop (𝓝 (sInf (f '' S))) →
            Tendsto x atTop (𝓝 x₀)) :=
  rfl

@[simp, grind =]
theorem isTikhonovWellPosed_iff {X : Type*} [PseudoMetricSpace X] {f : X → EReal} {S : Set X} :
    IsTikhonovWellPosed f S ↔
      (∃ v : ℝ, sInf (f '' S) = (v : EReal)) ∧
        ∃ x₀ ∈ S, epsArgmin f S 0 = {x₀} ∧
          ∀ x : ℕ → X, (∀ n, x n ∈ S) →
            Tendsto (fun n ↦ f (x n)) atTop (𝓝 (sInf (f '' S))) →
            Tendsto x atTop (𝓝 x₀) :=
  Iff.rfl

/-- Tikhonov well-posedness is equivalent to well-posedness modulo compact together with the
minimizer set `epsArgmin f S 0` being a subsingleton. -/
theorem isTikhonovWellPosed_iff_isWPMC_and_subsingleton {X : Type*} [MetricSpace X]
    {f : X → EReal} {S : Set X} :
    IsTikhonovWellPosed f S ↔ IsWPMC f S ∧ (epsArgmin f S 0).Subsingleton := by
  constructor
  · rintro ⟨hinf, x₀, _, heq, hseq⟩
    refine ⟨⟨hinf, ?_, ?_, ?_⟩, heq ▸ subsingleton_singleton⟩
    · rw [heq]
      exact singleton_nonempty x₀
    · rw [heq]
      exact isCompact_singleton
    · intro x hxS hfx
      rw [heq]
      simpa only [Metric.infDist_singleton] using
        tendsto_iff_dist_tendsto_zero.mp (hseq x hxS hfx)
  · rintro ⟨⟨hinf, hne, -, hseq⟩, hsub⟩
    obtain ⟨x₀, hx₀⟩ := hne
    have heq : epsArgmin f S 0 = {x₀} := hsub.eq_singleton_of_mem hx₀
    refine ⟨hinf, x₀, epsArgmin_subset hx₀, heq, fun x hxS hfx ↦ ?_⟩
    have ht := hseq x hxS hfx
    rw [heq] at ht
    exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Metric.infDist_singleton] using ht)

/-- **Kuratowski characterization of well-posedness modulo compact**: in a complete metric space,
for a closed set `S` and a proper lower semicontinuous function `f` bounded below on `S`, `(f, S)`
is well-posed modulo compact if and only if `eNetNoncompactness (epsArgmin f S t) → 0` as
`t → 0⁺`. -/
theorem isWPMC_iff_tendsto_eNetNoncompactness {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set X} {f : X → EReal} (hS : IsClosed S) (hprop : IsProperOn S f)
    (hlsc : LowerSemicontinuousOn f S) (hbdd : IsBoundedBelowOn S f) :
    IsWPMC f S ↔
      Tendsto (fun t : ℝ ↦ eNetNoncompactness (epsArgmin f S t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨v, hv⟩ := sInf_eq_coe_of_isProperOn_of_isBoundedBelowOn hprop hbdd
  constructor
  · rintro ⟨-, hne0, hK0, hseq⟩
    have h_infDist : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ∈ Ioo 0 δ,
        ∀ y ∈ epsArgmin f S t, Metric.infDist y (epsArgmin f S 0) ≤ ε := by
      intro ε hε
      by_contra hcontra
      push Not at hcontra
      have hex : ∀ n : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
          ∃ y ∈ epsArgmin f S t, ε < Metric.infDist y (epsArgmin f S 0) :=
        fun n ↦ hcontra (1 / ((n : ℝ) + 1)) (by positivity)
      choose t ht y hy_mem hy_dist using hex
      have hyS : ∀ n, y n ∈ S := fun n ↦ epsArgmin_subset (hy_mem n)
      have ht_tend : Tendsto t atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat
          (fun n ↦ (ht n).1.le) (fun n ↦ (ht n).2.le)
      have hupper_tend : Tendsto (fun n ↦ ((v + t n : ℝ) : EReal)) atTop (𝓝 (sInf (f '' S))) := by
        rw [hv, EReal.tendsto_coe]
        simpa only [add_zero] using tendsto_const_nhds.add ht_tend
      have hfy_tend : Tendsto (fun n ↦ f (y n)) atTop (𝓝 (sInf (f '' S))) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend
          (fun n ↦ sInf_le (mem_image_of_mem f (hyS n))) (fun n ↦ ?_)
        have hle := (hy_mem n).2
        rwa [hv, ← EReal.coe_add] at hle
      have hdist_tend := hseq y hyS hfy_tend
      have hev := hdist_tend.eventually (Iio_mem_nhds hε)
      obtain ⟨N, hN⟩ := hev.exists
      linarith [hy_dist N, mem_Iio.mp hN]
    refine ENNReal.tendsto_nhds_zero.mpr fun r hr ↦ ?_
    obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ r := by
      rcases eq_or_ne r ⊤ with rfl | hr_top
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' hr_top,
          (ENNReal.ofReal_toReal hr_top).le⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := h_infDist ε hε_pos
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Iio_mem_nhds hδ_pos] with t ht_lt ht_pos
    exact (eNetNoncompactness_le_of_exists_isCompact_infDist_le hne0 hK0 hε_pos.le
      (hδ t ⟨ht_pos, ht_lt⟩)).trans hε_lt
  · intro htend
    let A : ℕ → Set X := fun n ↦ epsArgmin f S (1 / ((n : ℝ) + 1))
    have hA_eq : (⋂ n, A n) = epsArgmin f S 0 := iInter_epsArgmin_one_div_nat_eq_zero f S
    have hanti : Antitone A := fun m n hmn ↦
      epsArgmin_mono (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1))
    have hne : ∀ n, (A n).Nonempty := fun n ↦
      nonempty_epsArgmin hprop hbdd (by positivity)
    have hcl : ∀ n, IsClosed (A n) := fun n ↦ isClosed_epsArgmin hS hlsc _
    have hseq_pos : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have hA_tend : Tendsto (fun n ↦ eNetNoncompactness (A n)) atTop (𝓝 0) :=
      htend.comp hseq_pos
    obtain ⟨hne0, hK0, hdist⟩ :=
      kuratowski_iInter_of_eNetNoncompactness_tendsto_zero hanti hne hcl hA_tend
    rw [hA_eq] at hne0 hK0 hdist
    refine ⟨⟨v, hv⟩, hne0, hK0, fun x hxS hfx ↦ ?_⟩
    refine Metric.tendsto_nhds.mpr fun r hr ↦ ?_
    obtain ⟨N, hN⟩ := hdist r hr
    let δ : ℝ := 1 / ((N : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hlt_inf : sInf (f '' S) < ((v + δ : ℝ) : EReal) := by
      rw [hv, EReal.coe_lt_coe_iff]
      linarith
    filter_upwards [hfx.eventually (Iio_mem_nhds hlt_inf)] with k hk
    have hxk_mem : x k ∈ A N := by
      refine ⟨hxS k, ?_⟩
      rw [hv, ← EReal.coe_add]
      exact (mem_Iio.mp hk).le
    have hk_lt : Metric.infDist (x k) (epsArgmin f S 0) < r := hN N le_rfl (x k) hxk_mem
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hk_lt

/-- Counterexample on an unbounded closed set in `ℝ`: the constant zero function on `Set.univ` is
not well-posed modulo compact because `epsArgmin (fun _ ↦ 0) Set.univ 0 = Set.univ` is
noncompact. -/
theorem not_isWPMC_const_zero_real_univ :
    ¬ IsWPMC (fun _ : ℝ ↦ (0 : EReal)) Set.univ := by
  intro hw
  have heq : epsArgmin (fun _ : ℝ ↦ (0 : EReal)) Set.univ 0 = Set.univ := by
    ext x
    simp
  have hK : IsCompact (Set.univ : Set ℝ) := heq ▸ hw.2.2.1
  exact Metric.not_hasFiniteEpsNet_univ_real_witness
    (Metric.totallyBounded_iff_hasFiniteEpsNet.mp hK.totallyBounded 1 zero_lt_one)

/-- Complete statement-discrepancy witness on `ℝ`: `Set.univ` is closed and the constant zero
function is proper, continuous, lower semicontinuous, and bounded below on `Set.univ`, yet the
problem is not well-posed modulo compact. -/
theorem const_zero_real_univ_discrepancy :
    IsClosed (Set.univ : Set ℝ) ∧
      IsProperOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ (0 : EReal)) ∧
      Continuous (fun _ : ℝ ↦ (0 : EReal)) ∧
      LowerSemicontinuousOn (fun _ : ℝ ↦ (0 : EReal)) Set.univ ∧
      IsBoundedBelowOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ (0 : EReal)) ∧
      ¬ IsWPMC (fun _ : ℝ ↦ (0 : EReal)) Set.univ :=
  ⟨isClosed_univ,
    ⟨fun _ _ ↦ EReal.coe_ne_bot 0, 0, mem_univ 0, EReal.coe_ne_top 0⟩,
    continuous_const,
    lowerSemicontinuousOn_const,
    ⟨0, fun _ _ ↦ le_rfl⟩,
    not_isWPMC_const_zero_real_univ⟩

/-- In a finite-dimensional real normed space, on any closed and bounded set `S`, every proper
lower semicontinuous function bounded below on `S` is well-posed modulo compact. -/
theorem isWPMC_of_finiteDimensional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S : Set X} {f : X → EReal} (hS : IsClosed S)
    (hSbdd : Bornology.IsBounded S) (hprop : IsProperOn S f) (hlsc : LowerSemicontinuousOn f S)
    (hbdd : IsBoundedBelowOn S f) :
    IsWPMC f S := by
  have hproper : ProperSpace X := FiniteDimensional.proper ℝ X
  have hK : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS, hSbdd⟩
  have hαS : eNetNoncompactness S = 0 :=
    eNetNoncompactness_eq_zero_iff_totallyBounded.mpr hK.totallyBounded
  refine (isWPMC_iff_tendsto_eNetNoncompactness hS hprop hlsc hbdd).mpr ?_
  have hzero : ∀ t : ℝ, eNetNoncompactness (epsArgmin f S t) = 0 := fun t ↦
    le_antisymm ((eNetNoncompactness_mono epsArgmin_subset).trans (le_of_eq hαS)) zero_le
  simpa only [hzero] using tendsto_const_nhds

end WellPosedness

/-! ### Abstract Perturbation Spaces and Variational Principle -/

section PerturbationSpace

/-- A *perturbation space* on a subset `S` of a real normed space `X` consists of a convex cone
`cone` of real-valued functions on `X` together with a norm structure on `span ℝ cone` whose
algebraic operations match those of the submodule `span ℝ cone`, such that every element of the
span is continuous and uniformly bounded on `S` relative to the norm, the cone is complete, and
arbitrarily small norm/noncompactness peaking perturbations exist around every point of `S`. -/
structure PerturbationSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X) where
  /-- The convex cone `𝒫` of real-valued perturbation functions on `X`. -/
  cone : ConvexCone ℝ (X → ℝ)
  /-- The normed additive group structure on `Submodule.span ℝ cone`. -/
  normedSpan : NormedAddCommGroup (Submodule.span ℝ (cone : Set (X → ℝ)))
  /-- The real normed vector space structure on `Submodule.span ℝ cone`. -/
  normedSpaceSpan :
    @NormedSpace ℝ (Submodule.span ℝ (cone : Set (X → ℝ))) _ normedSpan.toSeminormedAddCommGroup
  /-- Every function in `Submodule.span ℝ cone` is continuous on `S`. -/
  continuousOn_span : ∀ g ∈ Submodule.span ℝ (cone : Set (X → ℝ)), ContinuousOn g S
  /-- The positive cone `{g ∈ span ℝ cone | g ∈ cone}` is complete with respect to `normedSpan`. -/
  isComplete_cone :
    @IsComplete (Submodule.span ℝ (cone : Set (X → ℝ))) normedSpan.toUniformSpace
      {g : Submodule.span ℝ (cone : Set (X → ℝ)) | (g : X → ℝ) ∈ cone}
  /-- The norm on `span ℝ cone` dominates uniform convergence on `S`. -/
  exists_sup_le :
    ∃ c > (0 : ℝ), ∀ (g : Submodule.span ℝ (cone : Set (X → ℝ))),
      ∀ x ∈ S, |(g : X → ℝ) x| ≤ c * @Norm.norm _ normedSpan.toNorm g
  /-- Local peaking property with controlled norm and `eNetNoncompactness` of `3δ`-argmin sets. -/
  exists_small_alpha :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ S,
      ∃ g : Submodule.span ℝ (cone : Set (X → ℝ)),
        (g : X → ℝ) ∈ cone ∧
        @Norm.norm _ normedSpan.toNorm g ≤ ε ∧
        x ∈ epsArgmin (fun y ↦ ((g : X → ℝ) y : EReal)) S δ ∧
        eNetNoncompactness (epsArgmin (fun y ↦ ((g : X → ℝ) y : EReal)) S (3 * δ)) ≤
          ENNReal.ofReal ε
  /-- Compatibility of `normedSpan`'s additive group with the submodule additive group. -/
  addCommGroup_eq :
    normedSpan.toAddCommGroup =
      (inferInstance : AddCommGroup (Submodule.span ℝ (cone : Set (X → ℝ)))) := by rfl
  /-- Compatibility of `normedSpaceSpan`'s scalar action with the submodule `ℝ`-action. -/
  smul_eq :
    ∀ (r : ℝ) (g : Submodule.span ℝ (cone : Set (X → ℝ))),
      @SMul.smul ℝ (Submodule.span ℝ (cone : Set (X → ℝ)))
        (@NormedSpace.toModule ℝ (Submodule.span ℝ (cone : Set (X → ℝ))) _
          normedSpan.toSeminormedAddCommGroup normedSpaceSpan).toSMul r g = r • g := by
    intros; rfl

namespace PerturbationSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}

/-- The linear span `Submodule.span ℝ P.cone` of a perturbation space `P`. -/
abbrev Span (P : PerturbationSpace X S) : Type _ :=
  Submodule.span ℝ (P.cone : Set (X → ℝ))

/-- High-priority `TopologicalSpace` instance on `P.Span` overriding the pointwise subspace
topology from `X → ℝ` so that `P.Span` carries its norm topology. -/
instance (priority := 2000) instTopologicalSpaceSpan (P : PerturbationSpace X S) :
    TopologicalSpace P.Span :=
  P.normedSpan.toUniformSpace.toTopologicalSpace

/-- High-priority `UniformSpace` instance on `P.Span` overriding the pointwise subspace uniformity
from `X → ℝ` so that `P.Span` carries its norm uniformity. -/
instance (priority := 2000) instUniformSpaceSpan (P : PerturbationSpace X S) :
    UniformSpace P.Span :=
  P.normedSpan.toUniformSpace

/-- Canonical `NormedAddCommGroup` instance on `P.Span` whose underlying `AddCommGroup` is
definitionally the submodule additive group. -/
instance (priority := 2000) instNormedAddCommGroupSpan (P : PerturbationSpace X S) :
    NormedAddCommGroup P.Span where
  toNorm := P.normedSpan.toNorm
  toAddCommGroup := inferInstance
  toMetricSpace := P.normedSpan.toMetricSpace
  dist_eq x y := by
    have h := P.normedSpan.dist_eq x y
    have hneg : @Neg.neg P.Span P.normedSpan.toAddCommGroup.toNeg = Neg.neg := by
      rw [P.addCommGroup_eq]
    have hadd : @HAdd.hAdd P.Span P.Span P.Span
        (@instHAdd P.Span P.normedSpan.toAddCommGroup.toAdd) = HAdd.hAdd := by
      rw [P.addCommGroup_eq]
    simpa only [hneg, hadd] using h

/-- Canonical `NormedSpace ℝ` instance on `P.Span` whose underlying `Module ℝ` is definitionally
the submodule `ℝ`-module structure. -/
instance (priority := 2000) instNormedSpaceSpan (P : PerturbationSpace X S) :
    NormedSpace ℝ P.Span where
  toModule := inferInstance
  norm_smul_le a b := by
    have h := @NormedSpace.norm_smul_le ℝ P.Span _ P.normedSpan.toSeminormedAddCommGroup
      P.normedSpaceSpan a b
    have heq : @HSMul.hSMul ℝ P.Span P.Span
        (@instHSMul ℝ P.Span (@NormedSpace.toModule ℝ P.Span _
          P.normedSpan.toSeminormedAddCommGroup P.normedSpaceSpan).toSMul) a b = a • b :=
      P.smul_eq a b
    simpa only [heq] using h

/-- The subtype `{g : P.Span // (g : X → ℝ) ∈ P.cone}` representing the complete metric space
`(𝒫, ‖·‖_𝒫)`. -/
abbrev ConeType (P : PerturbationSpace X S) : Type _ :=
  {g : P.Span // (g : X → ℝ) ∈ P.cone}

/-- Completeness of `P.ConeType` inherited from `P.isComplete_cone`. -/
instance instCompleteSpaceConeType (P : PerturbationSpace X S) :
    CompleteSpace P.ConeType :=
  completeSpace_coe_iff_isComplete.mpr P.isComplete_cone

/-- On a nonempty set `S`, the zero function belongs to the perturbation cone `P.cone`. -/
theorem zero_mem_cone (P : PerturbationSpace X S) (hS : S.Nonempty) :
    (0 : X → ℝ) ∈ P.cone := by
  obtain ⟨x₀, hx₀S⟩ := hS
  have hex : ∀ n : ℕ, ∃ g : P.Span, (g : X → ℝ) ∈ P.cone ∧ ‖g‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨δ, -, hδ⟩ := P.exists_small_alpha (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨g, hg_cone, hg_norm, -, -⟩ := hδ x₀ hx₀S
    exact ⟨g, hg_cone, hg_norm⟩
  choose g hg_cone hg_norm using hex
  have hnorm_tend : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ norm_nonneg (g n)) hg_norm
  have hg_tend : Tendsto g atTop (𝓝 (0 : P.Span)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hnorm_tend)
  have hclosed : IsClosed {u : P.Span | (u : X → ℝ) ∈ P.cone} := P.isComplete_cone.isClosed
  have h0 : (0 : P.Span) ∈ {u : P.Span | (u : X → ℝ) ∈ P.cone} :=
    hclosed.mem_of_tendsto hg_tend (Eventually.of_forall hg_cone)
  simpa only [mem_ofPred_eq, Submodule.coe_zero] using h0

/-- The subset of `P.ConeType` consisting of perturbations `g` for which `(f + g, S)` is
well-posed modulo compact. -/
def wpmcSet (P : PerturbationSpace X S) (f : X → EReal) : Set P.ConeType :=
  {g : P.ConeType | IsWPMC (fun x ↦ f x + ((g.1 : X → ℝ) x : EReal)) S}

/-- Definitional unfolding of `PerturbationSpace.wpmcSet`. -/
lemma wpmcSet_def (P : PerturbationSpace X S) (f : X → EReal) :
    P.wpmcSet f = {g : P.ConeType | IsWPMC (fun x ↦ f x + ((g.1 : X → ℝ) x : EReal)) S} :=
  rfl

@[simp, grind =]
theorem mem_wpmcSet_iff {P : PerturbationSpace X S} {f : X → EReal} {g : P.ConeType} :
    g ∈ P.wpmcSet f ↔ IsWPMC (fun x ↦ f x + ((g.1 : X → ℝ) x : EReal)) S :=
  Iff.rfl

private lemma isProperOn_coe_span (P : PerturbationSpace X S) (hS : S.Nonempty) (g : P.Span) :
    IsProperOn S (fun x ↦ ((g : X → ℝ) x : EReal)) := by
  obtain ⟨x₀, hx₀S⟩ := hS
  exact ⟨fun _ _ ↦ EReal.coe_ne_bot _, x₀, hx₀S, EReal.coe_ne_top _⟩

private lemma isBoundedBelowOn_coe_span (P : PerturbationSpace X S) (g : P.Span) :
    IsBoundedBelowOn S (fun x ↦ ((g : X → ℝ) x : EReal)) := by
  obtain ⟨c, -, hc⟩ := P.exists_sup_le
  refine ⟨-(c * ‖g‖), fun x hxS ↦ EReal.coe_le_coe_iff.mpr ?_⟩
  exact neg_le_of_abs_le (hc g x hxS)

private lemma isProperOn_add_coe_span {P : PerturbationSpace X S} {f : X → EReal}
    (hf : IsProperOn S f) (g : P.Span) :
    IsProperOn S (fun x ↦ f x + ((g : X → ℝ) x : EReal)) := by
  obtain ⟨hf_bot, x₀, hx₀S, hfx₀_top⟩ := hf
  refine ⟨fun x hxS ↦ ?_, x₀, hx₀S, ?_⟩
  · intro hbot
    rcases (EReal.add_eq_bot_iff.mp hbot) with h | h
    · exact hf_bot x hxS h
    · exact EReal.coe_ne_bot _ h
  · have hfx₀_bot : f x₀ ≠ ⊥ := hf_bot x₀ hx₀S
    lift f x₀ to ℝ using ⟨hfx₀_top, hfx₀_bot⟩ with r
    rw [← EReal.coe_add]
    exact EReal.coe_ne_top _

private lemma isBoundedBelowOn_add_coe_span (P : PerturbationSpace X S) {f : X → EReal}
    (hf : IsBoundedBelowOn S f) (g : P.Span) :
    IsBoundedBelowOn S (fun x ↦ f x + ((g : X → ℝ) x : EReal)) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨c, -, hc⟩ := P.exists_sup_le
  refine ⟨m - c * ‖g‖, fun x hxS ↦ ?_⟩
  have hgx : ((-(c * ‖g‖) : ℝ) : EReal) ≤ ((g : X → ℝ) x : EReal) :=
    EReal.coe_le_coe_iff.mpr (neg_le_of_abs_le (hc g x hxS))
  calc
    ((m - c * ‖g‖ : ℝ) : EReal) = (m : EReal) + ((-(c * ‖g‖) : ℝ) : EReal) := by
      rw [sub_eq_add_neg, EReal.coe_add]
    _ ≤ f x + ((g : X → ℝ) x : EReal) := add_le_add (hm x hxS) hgx

private lemma lowerSemicontinuousOn_add_coe_span (P : PerturbationSpace X S) {f : X → EReal}
    (hf : LowerSemicontinuousOn f S) (g : P.Span) :
    LowerSemicontinuousOn (fun x ↦ f x + ((g : X → ℝ) x : EReal)) S := by
  have hg_cont : ContinuousOn (fun x ↦ ((g : X → ℝ) x : EReal)) S :=
    continuous_coe_real_ereal.comp_continuousOn (P.continuousOn_span g g.2)
  exact hf.add' hg_cont.lowerSemicontinuousOn fun x _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

private lemma ereal_add_coe_add (z : EReal) (a b : ℝ) :
    z + ((a + b : ℝ) : EReal) = z + (a : EReal) + (b : EReal) := by
  induction z with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [← EReal.coe_add, add_assoc]

/-- **Baire dense-`Gδ` variational theorem**: in a complete real normed space `X`, for any
nonempty closed set `S`, perturbation space `P` on `S`, and proper lower semicontinuous function
`f : X → EReal` bounded below on `S`, the set `P.wpmcSet f` of perturbations `g ∈ P.ConeType` for
which `(f + g, S)` is well-posed modulo compact is a dense `Gδ` subset of `P.ConeType`. -/
theorem isGDelta_and_dense_wpmcSet [CompleteSpace X] (P : PerturbationSpace X S)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {f : X → EReal} (hf_prop : IsProperOn S f)
    (hf_lsc : LowerSemicontinuousOn f S) (hf_bdd : IsBoundedBelowOn S f) :
    IsGδ (P.wpmcSet f) ∧ Dense (P.wpmcSet f) := by
  let FG : P.ConeType → X → EReal := fun g x ↦ f x + ((g.1 : X → ℝ) x : EReal)
  let A : ℕ → Set P.ConeType := fun k ↦
    {g : P.ConeType |
      ∃ t > (0 : ℝ),
        eNetNoncompactness (epsArgmin (FG g) S t) < ENNReal.ofReal (1 / ((k : ℝ) + 1))}
  have h_eq : P.wpmcSet f = ⋂ k : ℕ, A k := by
    ext g
    rw [mem_wpmcSet_iff, isWPMC_iff_tendsto_eNetNoncompactness hS_cl
      (isProperOn_add_coe_span hf_prop g.1)
      (P.lowerSemicontinuousOn_add_coe_span hf_lsc g.1)
      (P.isBoundedBelowOn_add_coe_span hf_bdd g.1)]
    constructor
    · intro htend
      refine mem_iInter.mpr fun k ↦ ?_
      have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hev := htend.eventually (Iio_mem_nhds hr_pos)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
      refine ⟨δ / 2, half_pos hδ_pos, hδ ⟨?_, half_pos hδ_pos⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    · intro hmem
      refine ENNReal.tendsto_nhds_zero.mpr fun r hr ↦ ?_
      obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ r := by
        rcases eq_or_ne r ⊤ with rfl | hr_top
        · exact ⟨1, zero_lt_one, le_top⟩
        · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' hr_top,
            (ENNReal.ofReal_toReal hr_top).le⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε_pos
      obtain ⟨t₀, ht₀_pos, ht₀⟩ := mem_iInter.mp hmem k
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Iio_mem_nhds ht₀_pos] with t ht_lt _
      calc
        eNetNoncompactness (epsArgmin (FG g) S t) ≤
            eNetNoncompactness (epsArgmin (FG g) S t₀) :=
          eNetNoncompactness_mono (epsArgmin_mono ht_lt.le)
        _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := ht₀.le
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hk.le
        _ ≤ r := hε_le
  obtain ⟨c, hc_pos, hc_sup⟩ := P.exists_sup_le
  have h_open : ∀ k : ℕ, IsOpen (A k) := by
    intro k
    refine Metric.isOpen_iff.mpr fun g hg ↦ ?_
    obtain ⟨t₀, ht₀_pos, ht₀_lt⟩ := hg
    let β : ℝ := t₀ / 3
    have hβ_pos : 0 < β := by positivity
    have h3β : 3 * β = t₀ := by dsimp only [β]; ring
    refine ⟨β / (2 * c), by positivity, fun g' hg' ↦ ?_⟩
    let h : P.Span := g'.1 - g.1
    have hh_norm : ‖h‖ < β / (2 * c) := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hg'
    let H : X → EReal := fun x ↦ ((h : X → ℝ) x : EReal)
    have hH_prop : IsProperOn S H := P.isProperOn_coe_span hS_ne h
    have hH_bdd : IsBoundedBelowOn S H := P.isBoundedBelowOn_coe_span h
    obtain ⟨vh, hvh⟩ := sInf_eq_coe_of_isProperOn_of_isBoundedBelowOn hH_prop hH_bdd
    have hH_eq : epsArgmin H S β = S := by
      refine Subset.antisymm epsArgmin_subset fun x hxS ↦ ⟨hxS, ?_⟩
      rw [hvh, ← EReal.coe_add]
      have hle_inf : (((h : X → ℝ) x - β : ℝ) : EReal) ≤ sInf (H '' S) := by
        refine le_sInf ?_
        rintro _ ⟨y, hyS, rfl⟩
        rw [EReal.coe_le_coe_iff]
        have h1 : |(h : X → ℝ) x| ≤ c * ‖h‖ := hc_sup h x hxS
        have h2 : |(h : X → ℝ) y| ≤ c * ‖h‖ := hc_sup h y hyS
        have h3 : 2 * c * ‖h‖ < β := by
          have := mul_lt_mul_of_pos_left hh_norm (mul_pos zero_lt_two hc_pos)
          field_simp [hc_pos.ne'] at this
          linarith
        linarith [le_abs_self ((h : X → ℝ) x), neg_le_of_abs_le h2]
      rw [hvh, EReal.coe_le_coe_iff] at hle_inf
      rw [EReal.coe_le_coe_iff]
      linarith
    have hFG_prop : IsProperOn S (FG g) := isProperOn_add_coe_span hf_prop g.1
    have hFG_bdd : IsBoundedBelowOn S (FG g) := P.isBoundedBelowOn_add_coe_span hf_bdd g.1
    obtain ⟨x₀, hx₀⟩ := nonempty_epsArgmin hFG_prop hFG_bdd hβ_pos
    have hne_inter : (epsArgmin (FG g) S β ∩ epsArgmin H S β).Nonempty :=
      ⟨x₀, hx₀, hH_eq.symm ▸ epsArgmin_subset hx₀⟩
    have hFG_sum : FG g' = FG g + H := by
      ext x
      have hsub : (g'.1 : X → ℝ) x = (g.1 : X → ℝ) x + (h : X → ℝ) x := by
        simp [h]
      simp only [FG, H, Pi.add_apply, hsub, ereal_add_coe_add]
    have hsub_arg : epsArgmin (FG g') S β ⊆ epsArgmin (FG g) S t₀ := by
      rw [hFG_sum, ← h3β]
      exact (epsArgmin_add_subset hFG_prop hH_prop hFG_bdd hH_bdd hne_inter).trans inter_subset_left
    exact ⟨β, hβ_pos, (eNetNoncompactness_mono hsub_arg).trans_lt ht₀_lt⟩
  have h_dense : ∀ k : ℕ, Dense (A k) := by
    intro k
    refine Metric.dense_iff.mpr fun h r hr_pos ↦ ?_
    let ε' : ℝ := min r (1 / ((k : ℝ) + 1)) / 2
    have hε'_pos : 0 < ε' := half_pos (lt_min hr_pos (by positivity))
    have hε'_lt_r : ε' < r :=
      (half_lt_self (lt_min hr_pos (by positivity))).trans_le (min_le_left _ _)
    have hε'_lt_k : ε' < 1 / ((k : ℝ) + 1) :=
      (half_lt_self (lt_min hr_pos (by positivity))).trans_le (min_le_right _ _)
    obtain ⟨δ, hδ_pos, hδ_ex⟩ := P.exists_small_alpha ε' hε'_pos
    have hFH_prop : IsProperOn S (FG h) := isProperOn_add_coe_span hf_prop h.1
    have hFH_bdd : IsBoundedBelowOn S (FG h) := P.isBoundedBelowOn_add_coe_span hf_bdd h.1
    obtain ⟨x₀, hx₀⟩ := nonempty_epsArgmin hFH_prop hFH_bdd hδ_pos
    obtain ⟨g, hg_cone, hg_norm, hxg, hαg⟩ := hδ_ex x₀ (epsArgmin_subset hx₀)
    let h' : P.ConeType := ⟨h.1 + g, P.cone.add_mem h.2 hg_cone⟩
    let G : X → EReal := fun y ↦ ((g : X → ℝ) y : EReal)
    have hG_prop : IsProperOn S G := P.isProperOn_coe_span hS_ne g
    have hG_bdd : IsBoundedBelowOn S G := P.isBoundedBelowOn_coe_span g
    have hFG_sum : FG h' = FG h + G := by
      ext y
      simp only [FG, G, h', Pi.add_apply, Submodule.coe_add, ereal_add_coe_add]
    have hsub_arg : epsArgmin (FG h') S δ ⊆ epsArgmin G S (3 * δ) := by
      rw [hFG_sum]
      exact (epsArgmin_add_subset hFH_prop hG_prop hFH_bdd hG_bdd ⟨x₀, hx₀, hxg⟩).trans
        inter_subset_right
    have hdist : h' ∈ Metric.ball h r := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hdiff : h'.1 - h.1 = g := add_sub_cancel_left h.1 g
      rw [hdiff]
      exact hg_norm.trans_lt hε'_lt_r
    have hα_lt : eNetNoncompactness (epsArgmin (FG h') S δ) <
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      calc
        eNetNoncompactness (epsArgmin (FG h') S δ) ≤
            eNetNoncompactness (epsArgmin G S (3 * δ)) := eNetNoncompactness_mono hsub_arg
        _ ≤ ENNReal.ofReal ε' := hαg
        _ < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hε'_lt_k
    exact ⟨h', hdist, δ, hδ_pos, hα_lt⟩
  rw [h_eq]
  exact ⟨IsGδ.iInter_of_isOpen h_open, dense_iInter_of_isOpen_nat h_open h_dense⟩

/-- **Abstract perturbation theorem**: in a complete real normed space `X`, for any nonempty
closed set `S`, perturbation space `P` on `S`, proper lower semicontinuous function
`f : X → EReal` bounded below on `S`, and `ε > 0`, there exists `g ∈ P.Span` belonging to `P.cone`
with `‖g‖ < ε` such that `(f + g, S)` is well-posed modulo compact and `f + g` attains its minimum
on `S`. -/
theorem exists_lt_and_isWPMC [CompleteSpace X] (P : PerturbationSpace X S)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {f : X → EReal} (hf_prop : IsProperOn S f)
    (hf_lsc : LowerSemicontinuousOn f S) (hf_bdd : IsBoundedBelowOn S f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : P.Span, (g : X → ℝ) ∈ P.cone ∧ ‖g‖ < ε ∧
      IsWPMC (fun x ↦ f x + ((g : X → ℝ) x : EReal)) S ∧
      (epsArgmin (fun x ↦ f x + ((g : X → ℝ) x : EReal)) S 0).Nonempty := by
  have hdense := (P.isGDelta_and_dense_wpmcSet hS_ne hS_cl hf_prop hf_lsc hf_bdd).2
  let z₀ : P.ConeType := ⟨0, P.zero_mem_cone hS_ne⟩
  have hball_ne : (Metric.ball z₀ ε).Nonempty := ⟨z₀, Metric.mem_ball_self hε⟩
  obtain ⟨g, hg_ball, hg_wpmc⟩ := hdense.inter_open_nonempty _ Metric.isOpen_ball hball_ne
  rw [mem_wpmcSet_iff] at hg_wpmc
  have hg_norm : ‖g.1‖ < ε := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, z₀, dist_zero_right] using hg_ball
  exact ⟨g.1, g.2, hg_norm, hg_wpmc, hg_wpmc.2.1⟩

/-- Specialization of `exists_lt_and_isWPMC` to globally lower semicontinuous functions
`f : X → EReal`. -/
theorem exists_lt_and_isWPMC_of_lowerSemicontinuous [CompleteSpace X] (P : PerturbationSpace X S)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {f : X → EReal} (hf_prop : IsProperOn S f)
    (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBoundedBelowOn S f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : P.Span, (g : X → ℝ) ∈ P.cone ∧ ‖g‖ < ε ∧
      IsWPMC (fun x ↦ f x + ((g : X → ℝ) x : EReal)) S ∧
      (epsArgmin (fun x ↦ f x + ((g : X → ℝ) x : EReal)) S 0).Nonempty :=
  P.exists_lt_and_isWPMC hS_ne hS_cl hf_prop (hf_lsc.lowerSemicontinuousOn S) hf_bdd hε

end PerturbationSpace

end PerturbationSpace

end Papers.arxiv_2304_11647
