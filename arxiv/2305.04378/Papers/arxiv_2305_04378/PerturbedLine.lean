module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Papers.arxiv_2305_04378.GeneralLineLowerProb

import Papers.arxiv_2305_04378.SetBernoulliTools
import Papers.arxiv_2305_04378.GeneralLineLower
import Papers.arxiv_2305_04378.SymmetricLineLower

/-!
# Perturbed Line Growth

This module formalizes Proposition `\label{prop-line-perturbed}` under standard Lean axioms:
removing the corner $(r - 1, s - 1)$ from the line-growth zero-set $[0, r - 1] \times [0, s - 1]$
(`perturbedLineZeroSet r s`) for $2 \le s \le r \le \rho$ leaves the critical power
$\gamma_c = (r - 1) s / r$ (`asymLineGamma r s`) unchanged.

1. **Perturbed bad sites and deterministic domination**: `perturbedBadSites` collects unoccupied
   box sites with exact periodic neighbor counts $(r - 1, s - 1)$ in `lineLowerOcc`. When the
   line-saturation dynamics reaches a fixed point and `perturbedBadSites` is empty, `lineLowerOcc`
   dominates `crossGrowthPeriodicInf (perturbedLineZeroSet r s)`
   (`crossGrowthPeriodicInf_perturbedLineZeroSet_subset_of_fixed`).
2. **Unified FKG inertness bound**: `exists_perturbedBadSite_witness` and
   `lintegral_perturbedBadSites_le_of_fkg` decompose any bad site into intersecting blue row/column
   clumps of sizes $(a, b)$ plus $(r + s - 2) - a - b$ extra black sites outside the blue lines,
   showing `#(perturbedBadSites ...) = 0` with high probability in both the asymmetric ($s < r$)
   and symmetric ($s = r$) regimes.
3. **Perturbed line-growth critical power**:
   `lemma_perturbed_asym_lower`, `lemma_perturbed_sym_lower`, `prop_line_perturbed`, and
   `prop_line_perturbed_of_isSupercriticalCrossRange`.

## Main declarations

- `Papers.arxiv_2305_04378.perturbedBadSites`.
- `Papers.arxiv_2305_04378.crossGrowthPeriodicInf_perturbedLineZeroSet_subset_of_fixed`.
- `Papers.arxiv_2305_04378.lemma_perturbed_asym_lower`,
  `Papers.arxiv_2305_04378.lemma_perturbed_sym_lower`.
- `Papers.arxiv_2305_04378.prop_line_perturbed`,
  `Papers.arxiv_2305_04378.prop_line_perturbed_of_isSupercriticalCrossRange`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-line-perturbed}` (lines 2399–2455):
  - `\label{prop-line-perturbed}` (lines 2403–2455): `prop_line_perturbed`,
    `prop_line_perturbed_of_isSupercriticalCrossRange`.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal Finset unitInterval

/-! ### 1. Perturbed bad sites and deterministic domination -/

section DeterministicDomination

/-- Unoccupied sites in $B_n$ that have exactly $r - 1$ horizontal and $s - 1$ vertical periodic
$\rho$-neighbors in `lineLowerOcc n R C ξ₀`. -/
noncomputable def perturbedBadSites (r s ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    Finset (ℤ × ℤ) :=
  let _ := Classical.decPred fun x : ℤ × ℤ ↦
    x ∉ lineLowerOcc n R C ξ₀ ∧
    crossPeriodicHorizCount ρ n x (lineLowerOcc n R C ξ₀) = r - 1 ∧
    crossPeriodicVertCount ρ n x (lineLowerOcc n R C ξ₀) = s - 1
  (latticeBox2D n).filter fun x ↦
    x ∉ lineLowerOcc n R C ξ₀ ∧
    crossPeriodicHorizCount ρ n x (lineLowerOcc n R C ξ₀) = r - 1 ∧
    crossPeriodicVertCount ρ n x (lineLowerOcc n R C ξ₀) = s - 1

theorem mem_perturbedBadSites {r s ρ n : ℕ} {R C : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)} {x : ℤ × ℤ} :
    x ∈ perturbedBadSites r s ρ n R C ξ₀ ↔
      x ∈ latticeBox2D n ∧ x ∉ lineLowerOcc n R C ξ₀ ∧
      crossPeriodicHorizCount ρ n x (lineLowerOcc n R C ξ₀) = r - 1 ∧
      crossPeriodicVertCount ρ n x (lineLowerOcc n R C ξ₀) = s - 1 := by
  classical
  simp [perturbedBadSites]

private lemma perturbedBadSites_congr_box {r s ρ n : ℕ} {R C : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ))) :
    perturbedBadSites r s ρ n R C ξ₀ = perturbedBadSites r s ρ n R C ξ₀' := by
  have hocc : lineLowerOcc n R C ξ₀ = lineLowerOcc n R C ξ₀' := by
    rw [lineLowerOcc_def, lineLowerOcc_def, heq]
  ext x
  simp [mem_perturbedBadSites, hocc]

/-- When `lineLowerOcc n R C ξ₀` is fixed under both `lineLowerVertSat` and `lineLowerHorizSat`
and has no perturbed bad sites, it is inert for `perturbedLineZeroSet r s` and therefore dominates
`crossGrowthPeriodicInf (perturbedLineZeroSet r s)`. -/
theorem crossGrowthPeriodicInf_perturbedLineZeroSet_subset_of_fixed {r s ρ n : ℕ}
    {R C : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)}
    (hV : lineLowerVertSat s ρ n R C ξ₀ = C) (hH : lineLowerHorizSat r ρ n R C ξ₀ = R)
    (hbad : perturbedBadSites r s ρ n R C ξ₀ = ∅) :
    crossGrowthPeriodicInf (perturbedLineZeroSet r s) ρ n ξ₀ ⊆ lineLowerOcc n R C ξ₀ := by
  have hstep : ∀ t, crossGrowthPeriodic (perturbedLineZeroSet r s) ρ n ξ₀ t ⊆
      lineLowerOcc n R C ξ₀ := by
    intro t
    induction t with
    | zero => rw [crossGrowthPeriodic_zero, lineLowerOcc_def]; exact Set.subset_union_left
    | succ t ih =>
      rw [crossGrowthPeriodic_succ, crossPeriodicStep_def]
      rintro x (⟨hxt, _⟩ | ⟨hxB, hxnotZ⟩)
      · exact ih hxt
      · by_contra hxnotA
        have hxB' : x ∈ latticeBox2D n := Finset.mem_coe.mp hxB
        have hxI := mem_latticeBox2D.mp hxB'
        have hx2R : x.2 ∉ R := fun h ↦ hxnotA (by
          rw [lineLowerOcc_def]; exact Or.inr (mem_bpCompBlueSet.mpr ⟨hxB', Or.inl h⟩))
        have hx1C : x.1 ∉ C := fun h ↦ hxnotA (by
          rw [lineLowerOcc_def]; exact Or.inr (mem_bpCompBlueSet.mpr ⟨hxB', Or.inr h⟩))
        have hhor_le : crossPeriodicHorizCount ρ n x
              (crossGrowthPeriodic (perturbedLineZeroSet r s) ρ n ξ₀ t) ≤
            crossPeriodicHorizCount ρ n x (lineLowerOcc n R C ξ₀) := by
          rw [crossPeriodicHorizCount_def, crossPeriodicHorizCount_def]
          exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
            ((crossPeriodicHorizNhd ρ n x).finite_toSet.inter_of_left _)
        have hver_le : crossPeriodicVertCount ρ n x
              (crossGrowthPeriodic (perturbedLineZeroSet r s) ρ n ξ₀ t) ≤
            crossPeriodicVertCount ρ n x (lineLowerOcc n R C ξ₀) := by
          rw [crossPeriodicVertCount_def, crossPeriodicVertCount_def]
          exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
            ((crossPeriodicVertNhd ρ n x).finite_toSet.inter_of_left _)
        have hnotZ_occ : (crossPeriodicHorizCount ρ n x (lineLowerOcc n R C ξ₀),
            crossPeriodicVertCount ρ n x (lineLowerOcc n R C ξ₀)) ∉
              perturbedLineZeroSet r s := fun hmem ↦
          hxnotZ (isLowerSet_perturbedLineZeroSet r s (Prod.mk_le_mk.mpr ⟨hhor_le, hver_le⟩) hmem)
        rw [mem_perturbedLineZeroSet] at hnotZ_occ
        by_cases hhor : r ≤ crossPeriodicHorizCount ρ n x (lineLowerOcc n R C ξ₀)
        · exact hx2R (hH ▸ mem_lineLowerHorizSat.mpr
            (Or.inr ⟨Finset.mem_Ico.mpr hxI.2, x.1, Finset.mem_Ico.mpr hxI.1, hhor⟩))
        · by_cases hver : s ≤ crossPeriodicVertCount ρ n x (lineLowerOcc n R C ξ₀)
          · exact hx1C (hV ▸ mem_lineLowerVertSat.mpr
              (Or.inr ⟨Finset.mem_Ico.mpr hxI.1, x.2, Finset.mem_Ico.mpr hxI.2, hver⟩))
          · have hpair : (crossPeriodicHorizCount ρ n x (lineLowerOcc n R C ξ₀),
                crossPeriodicVertCount ρ n x (lineLowerOcc n R C ξ₀)) = (r - 1, s - 1) := by
              by_contra hne
              exact hnotZ_occ ⟨⟨by omega, by omega⟩, hne⟩
            have hmem_bad : x ∈ perturbedBadSites r s ρ n R C ξ₀ :=
              mem_perturbedBadSites.mpr ⟨hxB', hxnotA, congrArg Prod.fst hpair,
                congrArg Prod.snd hpair⟩
            rw [hbad] at hmem_bad
            exact Finset.notMem_empty x hmem_bad
  intro x hx
  obtain ⟨t, hxt⟩ := mem_crossGrowthPeriodicInf.mp hx
  exact hstep t hxt

end DeterministicDomination

/-! ### 2. Witness decomposition and unified FKG bound for perturbed bad sites -/

section PerturbedFKG

private lemma measureReal_biUnion_finset_le {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset β) (f : β → Set α) :
    μ.real (⋃ b ∈ s, f b) ≤ ∑ b ∈ s, μ.real (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Witness decomposition of a site $x \in \mathrm{perturbedBadSites}$: its vertical neighborhood
intersects $a \le a_{\max}$ blue rows and its horizontal neighborhood intersects $b \le b_{\max}$
blue columns, leaving $(r + s - 2) - a - b$ extra black sites in its periodic cross neighborhood
outside `bpCompBlueSet n R C`. -/
private lemma exists_perturbedBadSite_witness {r s ρ n a_max b_max : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) {R C : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)} {x : ℤ × ℤ}
    (ha_cond : a_max = s - 1 ∨ periodicClumpsIn n (3 * ρ) (a_max + 1) R = ∅)
    (hb_cond : b_max = r - 1 ∨ periodicClumpsIn n (3 * ρ) (b_max + 1) C = ∅)
    (hx : x ∈ perturbedBadSites r s ρ n R C ξ₀) :
    ∃ a ∈ Finset.Icc 0 a_max, ∃ b ∈ Finset.Icc 0 b_max,
      (a = 0 ∨ ∃ A ∈ periodicClumpsIn n (3 * ρ) a R, ∃ hA : A.Nonempty,
        periodicDist n x.2 (A.min' hA) ≤ ρ) ∧
      (b = 0 ∨ ∃ B ∈ periodicClumpsIn n (3 * ρ) b C, ∃ hB : B.Nonempty,
        periodicDist n x.1 (B.min' hB) ≤ ρ) ∧
      ∃ K ⊆ ((periodicBall n ρ x.1).image fun x' ↦ (x', x.2)) ∪
            ((periodicBall n ρ x.2).image fun y' ↦ (x.1, y')),
        (K : Set (ℤ × ℤ)) ⊆ (bpCompBlueSet n R C)ᶜ ∧
        #K = r + s - 2 - a - b ∧ (K : Set (ℤ × ℤ)) ⊆ ξ₀ := by
  classical
  obtain ⟨hxB, hxnot, hhor, hver⟩ := mem_perturbedBadSites.mp hx
  have hxI := mem_latticeBox2D.mp hxB
  have hx2R : x.2 ∉ R := fun h ↦ hxnot (by
    rw [lineLowerOcc_def]; exact Or.inr (mem_bpCompBlueSet.mpr ⟨hxB, Or.inl h⟩))
  have hx1C : x.1 ∉ C := fun h ↦ hxnot (by
    rw [lineLowerOcc_def]; exact Or.inr (mem_bpCompBlueSet.mpr ⟨hxB, Or.inr h⟩))
  have hxξ : x ∉ ξ₀ := fun h ↦ hxnot (by
    rw [lineLowerOcc_def]; exact Or.inl ⟨h, Finset.mem_coe.mpr hxB⟩)
  let A : Finset ℤ := (periodicBall n ρ x.2).filter (· ∈ R)
  let B : Finset ℤ := (periodicBall n ρ x.1).filter (· ∈ C)
  have hA_le_s : #A ≤ s - 1 := by
    have hsub : ((A.image fun y' ↦ (x.1, y') : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆
        (crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀ := by
      rintro ⟨x', y'⟩ hz
      obtain ⟨y'', hy'', heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      have hx'eq : x' = x.1 := (Prod.mk.inj heq).1.symm
      have hy'eq : y' = y'' := (Prod.mk.inj heq).2.symm
      subst hx'eq hy'eq
      obtain ⟨hyb, hyR⟩ := Finset.mem_filter.mp hy''
      have hybp := mem_periodicBall.mp hyb
      have hzB : (x.1, y') ∈ latticeBox2D n := mem_latticeBox2D.mpr ⟨hxI.1, hybp.1⟩
      exact ⟨Finset.mem_coe.mpr ((mem_crossPeriodicVertNhd_iff hn hxB).mpr ⟨hzB, rfl, hybp.2⟩),
        by rw [lineLowerOcc_def]; exact Or.inr (mem_bpCompBlueSet.mpr ⟨hzB, Or.inl hyR⟩)⟩
    have hinj : Function.Injective (fun y' : ℤ ↦ (x.1, y')) := fun _ _ h ↦ (Prod.mk.inj h).2
    calc
      #A = #(A.image fun y' ↦ (x.1, y')) := (Finset.card_image_of_injective A hinj).symm
      _ = ((A.image fun y' ↦ (x.1, y') : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).ncard :=
            (Set.ncard_coe_finset _).symm
      _ ≤ ((crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀).ncard :=
            Set.ncard_le_ncard hsub ((crossPeriodicVertNhd ρ n x).finite_toSet.inter_of_left _)
      _ = crossPeriodicVertCount ρ n x (lineLowerOcc n R C ξ₀) :=
            (crossPeriodicVertCount_def ρ n x _).symm
      _ = s - 1 := hver
  have hB_le_r : #B ≤ r - 1 := by
    have hsub : ((B.image fun x' ↦ (x', x.2) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆
        (crossPeriodicHorizNhd ρ n x : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀ := by
      rintro ⟨x', y'⟩ hz
      obtain ⟨x'', hx'', heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      have hx'eq : x' = x'' := (Prod.mk.inj heq).1.symm
      have hy'eq : y' = x.2 := (Prod.mk.inj heq).2.symm
      subst hx'eq hy'eq
      obtain ⟨hxb, hxC⟩ := Finset.mem_filter.mp hx''
      have hxbp := mem_periodicBall.mp hxb
      have hzB : (x', x.2) ∈ latticeBox2D n := mem_latticeBox2D.mpr ⟨hxbp.1, hxI.2⟩
      exact ⟨Finset.mem_coe.mpr ((mem_crossPeriodicHorizNhd_iff hn hxB).mpr ⟨hzB, rfl, hxbp.2⟩),
        by rw [lineLowerOcc_def]; exact Or.inr (mem_bpCompBlueSet.mpr ⟨hzB, Or.inr hxC⟩)⟩
    have hinj : Function.Injective (fun x' : ℤ ↦ (x', x.2)) := fun _ _ h ↦ (Prod.mk.inj h).1
    calc
      #B = #(B.image fun x' ↦ (x', x.2)) := (Finset.card_image_of_injective B hinj).symm
      _ = ((B.image fun x' ↦ (x', x.2) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).ncard :=
            (Set.ncard_coe_finset _).symm
      _ ≤ ((crossPeriodicHorizNhd ρ n x : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀).ncard :=
            Set.ncard_le_ncard hsub ((crossPeriodicHorizNhd ρ n x).finite_toSet.inter_of_left _)
      _ = crossPeriodicHorizCount ρ n x (lineLowerOcc n R C ξ₀) :=
            (crossPeriodicHorizCount_def ρ n x _).symm
      _ = r - 1 := hhor
  have hA_le_max : #A ≤ a_max := by
    rcases ha_cond with rfl | hno
    · exact hA_le_s
    · by_contra hgt
      obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (show a_max + 1 ≤ #A by omega)
      have hA'mem : A' ∈ periodicClumpsIn n (3 * ρ) (a_max + 1) R := by
        rw [mem_periodicClumpsIn]
        refine ⟨fun u hu ↦ (Finset.mem_filter.mp (hA'sub hu)).2, ?_⟩
        simpa [hA'card] using isPeriodicClump_of_subset_periodicBall hn
          (hA'sub.trans (Finset.filter_subset _ _))
      rw [hno] at hA'mem; exact Finset.notMem_empty A' hA'mem
  have hB_le_max : #B ≤ b_max := by
    rcases hb_cond with rfl | hno
    · exact hB_le_r
    · by_contra hgt
      obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (show b_max + 1 ≤ #B by omega)
      have hB'mem : B' ∈ periodicClumpsIn n (3 * ρ) (b_max + 1) C := by
        rw [mem_periodicClumpsIn]
        refine ⟨fun u hu ↦ (Finset.mem_filter.mp (hB'sub hu)).2, ?_⟩
        simpa [hB'card] using isPeriodicClump_of_subset_periodicBall hn
          (hB'sub.trans (Finset.filter_subset _ _))
      rw [hno] at hB'mem; exact Finset.notMem_empty B' hB'mem
  let U_V : Finset (ℤ × ℤ) :=
    ((periodicBall n ρ x.2 \ R).filter fun y' ↦ (x.1, y') ∈ ξ₀).image fun y' ↦ (x.1, y')
  let U_H : Finset (ℤ × ℤ) :=
    ((periodicBall n ρ x.1 \ C).filter fun x' ↦ (x', x.2) ∈ ξ₀).image fun x' ↦ (x', x.2)
  have hUV_ge : s - 1 - #A ≤ #U_V := by
    have hsub : ((crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀) ⊆
        (((A.image (fun y' ↦ (x.1, y')) ∪ U_V : Finset (ℤ × ℤ))) : Set (ℤ × ℤ)) := by
      rintro ⟨x', y'⟩ ⟨hzN, hzOcc⟩
      have hz := (mem_crossPeriodicVertNhd_iff hn hxB).mp (Finset.mem_coe.mp hzN)
      have hx' : x' = x.1 := hz.2.1; subst hx'
      have hyb : y' ∈ periodicBall n ρ x.2 :=
        mem_periodicBall.mpr ⟨(mem_latticeBox2D.mp hz.1).2, hz.2.2⟩
      rw [Finset.mem_coe, Finset.mem_union]
      by_cases hyR : y' ∈ R
      · exact Or.inl (Finset.mem_image.mpr ⟨y', Finset.mem_filter.mpr ⟨hyb, hyR⟩, rfl⟩)
      · refine Or.inr (Finset.mem_image.mpr ⟨y', Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hyb, hyR⟩, ?_⟩, rfl⟩)
        rw [lineLowerOcc_def] at hzOcc
        rcases hzOcc with ⟨hξ, _⟩ | hblue
        · exact hξ
        · rcases (mem_bpCompBlueSet.mp hblue).2 with hR | hC
          · exact absurd hR hyR
          · exact absurd hC hx1C
    have hle : s - 1 ≤ #A + #U_V := by
      rw [← hver, crossPeriodicVertCount_def]
      calc
        ((crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀).ncard
          ≤ (((A.image (fun y' ↦ (x.1, y')) ∪ U_V : Finset (ℤ × ℤ))) : Set (ℤ × ℤ)).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = #(A.image (fun y' ↦ (x.1, y')) ∪ U_V) := Set.ncard_coe_finset _
        _ ≤ #(A.image (fun y' ↦ (x.1, y'))) + #U_V := Finset.card_union_le _ _
        _ ≤ #A + #U_V := Nat.add_le_add_right Finset.card_image_le _
    omega
  have hUH_ge : r - 1 - #B ≤ #U_H := by
    have hsub : ((crossPeriodicHorizNhd ρ n x : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀) ⊆
        (((B.image (fun x' ↦ (x', x.2)) ∪ U_H : Finset (ℤ × ℤ))) : Set (ℤ × ℤ)) := by
      rintro ⟨x', y'⟩ ⟨hzN, hzOcc⟩
      have hz := (mem_crossPeriodicHorizNhd_iff hn hxB).mp (Finset.mem_coe.mp hzN)
      have hy' : y' = x.2 := hz.2.1; subst hy'
      have hxb : x' ∈ periodicBall n ρ x.1 :=
        mem_periodicBall.mpr ⟨(mem_latticeBox2D.mp hz.1).1, hz.2.2⟩
      rw [Finset.mem_coe, Finset.mem_union]
      by_cases hxC : x' ∈ C
      · exact Or.inl (Finset.mem_image.mpr ⟨x', Finset.mem_filter.mpr ⟨hxb, hxC⟩, rfl⟩)
      · refine Or.inr (Finset.mem_image.mpr ⟨x', Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hxb, hxC⟩, ?_⟩, rfl⟩)
        rw [lineLowerOcc_def] at hzOcc
        rcases hzOcc with ⟨hξ, _⟩ | hblue
        · exact hξ
        · rcases (mem_bpCompBlueSet.mp hblue).2 with hR | hC
          · exact absurd hR hx2R
          · exact absurd hC hxC
    have hle : r - 1 ≤ #B + #U_H := by
      rw [← hhor, crossPeriodicHorizCount_def]
      calc
        ((crossPeriodicHorizNhd ρ n x : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀).ncard
          ≤ (((B.image (fun x' ↦ (x', x.2)) ∪ U_H : Finset (ℤ × ℤ))) : Set (ℤ × ℤ)).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = #(B.image (fun x' ↦ (x', x.2)) ∪ U_H) := Set.ncard_coe_finset _
        _ ≤ #(B.image (fun x' ↦ (x', x.2))) + #U_H := Finset.card_union_le _ _
        _ ≤ #B + #U_H := Nat.add_le_add_right Finset.card_image_le _
    omega
  obtain ⟨K_V, hKV_sub, hKV_card⟩ := Finset.exists_subset_card_eq hUV_ge
  obtain ⟨K_H, hKH_sub, hKH_card⟩ := Finset.exists_subset_card_eq hUH_ge
  have hdisj : Disjoint K_H K_V := Finset.disjoint_left.mpr fun z hzH hzV ↦ by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (hKH_sub hzH)
    obtain ⟨y', hy', heq⟩ := Finset.mem_image.mp (hKV_sub hzV)
    have hx'eq : x' = x.1 := (Prod.mk.inj heq).1.symm
    have hmemξ : (x', x.2) ∈ ξ₀ := (Finset.mem_filter.mp hx').2
    rw [hx'eq] at hmemξ
    exact hxξ hmemξ
  refine ⟨#A, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hA_le_max⟩,
    #B, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hB_le_max⟩, ?_, ?_, K_H ∪ K_V, ?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos #A with hA0 | hApos
    · exact Or.inl hA0
    · refine Or.inr ⟨A, ?_, Finset.card_pos.mp hApos, ?_⟩
      · rw [mem_periodicClumpsIn]
        exact ⟨fun u hu ↦ (Finset.mem_filter.mp hu).2,
          isPeriodicClump_of_subset_periodicBall hn (Finset.filter_subset _ _)⟩
      · rw [periodicDist_symm]
        exact (mem_periodicBall.mp (Finset.filter_subset _ _ (Finset.min'_mem A _))).2
  · rcases Nat.eq_zero_or_pos #B with hB0 | hBpos
    · exact Or.inl hB0
    · refine Or.inr ⟨B, ?_, Finset.card_pos.mp hBpos, ?_⟩
      · rw [mem_periodicClumpsIn]
        exact ⟨fun u hu ↦ (Finset.mem_filter.mp hu).2,
          isPeriodicClump_of_subset_periodicBall hn (Finset.filter_subset _ _)⟩
      · rw [periodicDist_symm]
        exact (mem_periodicBall.mp (Finset.filter_subset _ _ (Finset.min'_mem B _))).2
  · intro z hz
    rcases Finset.mem_union.mp hz with hzH | hzV
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (hKH_sub hzH)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x', (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).1, rfl⟩)
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (hKV_sub hzV)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨y', (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy').1).1, rfl⟩)
  · intro z hz hblue
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzH | hzV
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (hKH_sub hzH)
      rcases (mem_bpCompBlueSet.mp hblue).2 with hR | hC
      · exact hx2R hR
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).2 hC
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (hKV_sub hzV)
      rcases (mem_bpCompBlueSet.mp hblue).2 with hR | hC
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy').1).2 hR
      · exact hx1C hC
  · rw [Finset.card_union_of_disjoint hdisj, hKH_card, hKV_card]; omega
  · intro z hz
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzH | hzV
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (hKH_sub hzH)
      exact (Finset.mem_filter.mp hx').2
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (hKV_sub hzV)
      exact (Finset.mem_filter.mp hy').2

/-- Unified FKG expectation bound on the number of perturbed bad sites restricted to a good
history set `G`. -/
private lemma lintegral_perturbedBadSites_le_of_fkg {H : Type*} [DecidableEq H]
    {r s ρ n a_max b_max : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (p : unitInterval) (hist : Set (ℤ × ℤ) → H) (R C : H → Finset ℤ) (G : Finset H)
    (hmeas_hist : ∀ h ∈ G, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | hist ξ₀ = h})
    (hlower : ∀ h ∈ G, ∀ ξ₀ ξ₀' : Set (ℤ × ℤ),
      ξ₀ ∩ bpCompBlueSet n (R h) (C h) = ξ₀' ∩ bpCompBlueSet n (R h) (C h) →
      ξ₀ ∩ (bpCompBlueSet n (R h) (C h))ᶜ ⊆ ξ₀' ∩ (bpCompBlueSet n (R h) (C h))ᶜ →
      hist ξ₀' = h → hist ξ₀ = h)
    (ha_cond : ∀ h ∈ G, a_max = s - 1 ∨ periodicClumpsIn n (3 * ρ) (a_max + 1) (R h) = ∅)
    (hb_cond : ∀ h ∈ G, b_max = r - 1 ∨ periodicClumpsIn n (3 * ρ) (b_max + 1) (C h) = ∅) :
    ∫⁻ ξ₀, (if hist ξ₀ ∈ G then
      (#(perturbedBadSites r s ρ n (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) : ℝ≥0∞) else 0)
      ∂(setBer((Set.univ : Set (ℤ × ℤ)), p)) ≤
    ENNReal.ofReal (∑ h ∈ G,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | hist ξ₀ = h} *
        ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
          (((if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
            (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
            ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
          (p : ℝ) ^ (r + s - 2 - a - b)) := by
  classical
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ ξ₀, (if hist ξ₀ ∈ G then
        (#(perturbedBadSites r s ρ 0 (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) : ℝ≥0∞) else 0) = 0 := by
      intro ξ₀; split_ifs with hG
      · have hempty : perturbedBadSites r s ρ 0 (R (hist ξ₀)) (C (hist ξ₀)) ξ₀ = ∅ := by
          ext x; simp [mem_perturbedBadSites, mem_latticeBox2D]
        simp [hempty]
      · rfl
    simp_rw [hzero]; simp
  let f : H → Set (ℤ × ℤ) → ℝ≥0∞ := fun h ξ₀ ↦
    if hist ξ₀ = h then (#(perturbedBadSites r s ρ n (R h) (C h) ξ₀) : ℝ≥0∞) else 0
  have hpt : (fun ξ₀ ↦ if hist ξ₀ ∈ G then
      (#(perturbedBadSites r s ρ n (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) : ℝ≥0∞) else 0) =
      fun ξ₀ ↦ ∑ h ∈ G, f h ξ₀ := by
    funext ξ₀; dsimp only [f]
    rw [Finset.sum_ite_eq G (hist ξ₀)
      (fun h ↦ (#(perturbedBadSites r s ρ n (R h) (C h) ξ₀) : ℝ≥0∞))]
  have hmeas_f : ∀ h ∈ G, Measurable (f h) := fun h hh ↦ by
    refine Measurable.ite (hmeas_hist h hh) ?_ measurable_const
    exact measurable_from_top.comp (measurable_to_countable' fun _ ↦
      measurableSet_of_congr_box (n := n) fun _ _ heq ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, perturbedBadSites_congr_box heq])
  have hterm_nn : ∀ h ∈ G, 0 ≤ μ.real {ξ₀ | hist ξ₀ = h} *
      ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
        (((if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
          (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
          ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
        (p : ℝ) ^ (r + s - 2 - a - b) := fun _ _ ↦
    mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) _))
  rw [hpt, lintegral_finsetSum _ hmeas_f, ENNReal.ofReal_sum_of_nonneg hterm_nn]
  refine Finset.sum_le_sum fun h hh ↦ ?_
  let Fh : Set (Set (ℤ × ℤ)) := {ξ₀ | hist ξ₀ = h}
  have hcard_eq : ∀ ξ₀, f h ξ₀ =
      ∑ x ∈ latticeBox2D n, if ξ₀ ∈ {ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh
        then (1 : ℝ≥0∞) else 0 := fun ξ₀ ↦ by
    dsimp only [f]; by_cases hξ : hist ξ₀ = h
    · simp only [hξ, ↓reduceIte, Set.mem_inter_iff, Fh, Set.mem_ofPred_eq, and_true]
      have hset_eq : perturbedBadSites r s ρ n (R h) (C h) ξ₀ =
          (latticeBox2D n).filter fun x ↦ x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀ := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨(mem_perturbedBadSites.mp hx).1, hx⟩, fun h ↦ h.2⟩
      conv_lhs => rw [hset_eq]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    · simp [Fh, hξ]
  have hm_x : ∀ x : ℤ × ℤ,
      MeasurableSet ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh) := fun x ↦
    (measurableSet_of_congr_box (n := n) fun _ _ heq ↦ by
      simp only [Set.mem_ofPred_eq, perturbedBadSites_congr_box heq]).inter (hmeas_hist h hh)
  have hint_eq : ∫⁻ ξ₀, f h ξ₀ ∂μ =
      ∑ x ∈ latticeBox2D n, μ ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh) := by
    have hmeas_ind : ∀ x ∈ latticeBox2D n, Measurable (fun ξ₀ : Set (ℤ × ℤ) ↦
        if ξ₀ ∈ {ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh
        then (1 : ℝ≥0∞) else 0) :=
      fun x _ ↦ Measurable.ite (hm_x x) measurable_const measurable_const
    rw [lintegral_congr hcard_eq, lintegral_finsetSum _ hmeas_ind]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hite : (fun ξ₀ ↦ if ξ₀ ∈ {ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh
        then (1 : ℝ≥0∞) else 0) =
        ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh).indicator 1 := by
      funext ξ₀; by_cases hx : ξ₀ ∈ {ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh
        <;> simp [hx]
    rw [hite, lintegral_indicator_one (hm_x x)]
  let yCands : ℕ → Finset ℤ := fun a ↦
    if a = 0 then Finset.Ico (0 : ℤ) n
    else (periodicClumpsIn n (3 * ρ) a (R h)).biUnion fun A ↦
      if hA : A.Nonempty then periodicBall n ρ (A.min' hA) else ∅
  let xCands : ℕ → Finset ℤ := fun b ↦
    if b = 0 then Finset.Ico (0 : ℤ) n
    else (periodicClumpsIn n (3 * ρ) b (C h)).biUnion fun B ↦
      if hB : B.Nonempty then periodicBall n ρ (B.min' hB) else ∅
  let siteWits : ℤ × ℤ → ℕ → ℕ → Finset (Finset (ℤ × ℤ)) := fun x a b ↦
    ((((periodicBall n ρ x.1).image fun x' ↦ (x', x.2)) ∪
      ((periodicBall n ρ x.2).image fun y' ↦ (x.1, y'))).powersetCard
        (r + s - 2 - a - b)).filter fun K ↦ (K : Set (ℤ × ℤ)) ⊆ (bpCompBlueSet n (R h) (C h))ᶜ
  have hyCands_card : ∀ a, #(yCands a) ≤
      (if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) * (2 * ρ + 1) := fun a ↦ by
    dsimp only [yCands]; split_ifs with ha0
    · rw [Int.card_Ico]; simp only [sub_zero, Int.toNat_natCast]
      exact Nat.le_mul_of_pos_right n (by omega)
    · refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ A ∈ periodicClumpsIn n (3 * ρ) a (R h),
            #(if hA : A.Nonempty then periodicBall n ρ (A.min' hA) else ∅)
          ≤ ∑ _A ∈ periodicClumpsIn n (3 * ρ) a (R h), (2 * ρ + 1) :=
            Finset.sum_le_sum fun A _ ↦ by
              split_ifs with hA
              · exact card_periodicBall_le n ρ (A.min' hA)
              · simp
        _ = #(periodicClumpsIn n (3 * ρ) a (R h)) * (2 * ρ + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
  have hxCands_card : ∀ b, #(xCands b) ≤
      (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) * (2 * ρ + 1) := fun b ↦ by
    dsimp only [xCands]; split_ifs with hb0
    · rw [Int.card_Ico]; simp only [sub_zero, Int.toNat_natCast]
      exact Nat.le_mul_of_pos_right n (by omega)
    · refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ B ∈ periodicClumpsIn n (3 * ρ) b (C h),
            #(if hB : B.Nonempty then periodicBall n ρ (B.min' hB) else ∅)
          ≤ ∑ _B ∈ periodicClumpsIn n (3 * ρ) b (C h), (2 * ρ + 1) :=
            Finset.sum_le_sum fun B _ ↦ by
              split_ifs with hB
              · exact card_periodicBall_le n ρ (B.min' hB)
              · simp
        _ = #(periodicClumpsIn n (3 * ρ) b (C h)) * (2 * ρ + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
  have hsiteWits_card : ∀ x a b, #(siteWits x a b) ≤ 2 ^ (2 * (2 * ρ + 1)) := fun x a b ↦ by
    let S : Finset (ℤ × ℤ) :=
      ((periodicBall n ρ x.1).image fun x' ↦ (x', x.2)) ∪
      ((periodicBall n ρ x.2).image fun y' ↦ (x.1, y'))
    have hS_le : #S ≤ 2 * (2 * ρ + 1) := by
      have h1 : #S ≤ #((periodicBall n ρ x.1).image fun x' ↦ (x', x.2)) +
          #((periodicBall n ρ x.2).image fun y' ↦ (x.1, y')) := Finset.card_union_le _ _
      have h2 := Finset.card_image_le (s := periodicBall n ρ x.1) (f := fun x' ↦ (x', x.2))
      have h3 := Finset.card_image_le (s := periodicBall n ρ x.2) (f := fun y' ↦ (x.1, y'))
      have h4 := card_periodicBall_le n ρ x.1
      have h5 := card_periodicBall_le n ρ x.2
      omega
    calc
      #(siteWits x a b) ≤ #(S.powersetCard (r + s - 2 - a - b)) :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ #(S.powerset) := Finset.card_le_card fun _ ht ↦
          Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ht).1
      _ = 2 ^ #S := Finset.card_powerset S
      _ ≤ 2 ^ (2 * (2 * ρ + 1)) := Nat.pow_le_pow_right (by omega) hS_le
  have hK_fkg : ∀ x a b, ∀ K ∈ siteWits x a b,
      μ.real ({ξ₀ | (K : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh) ≤
        (p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh := fun x a b K hK ↦ by
    obtain ⟨hKpow, hKcompl⟩ := Finset.mem_filter.mp hK
    have hKcard : #K = r + s - 2 - a - b := (Finset.mem_powersetCard.mp hKpow).2
    have hfkg := setBernoulli_real_inter_le_mul_of_isUpperSet_of_lowerSlice
      (bpCompBlueSet n (R h) (C h)) p (measurableSet_subset_finset K) (hmeas_hist h hh)
      (fun _ _ hsub hU ↦ hU.trans hsub)
      (fun S ↦ ⟨fun hU ↦ Set.subset_inter hU hKcompl, fun hU ↦ hU.trans Set.inter_subset_left⟩)
      (hlower h hh)
    rwa [setBernoulli_real_subset_finset p (Set.subset_univ _), hKcard] at hfkg
  have hx_bound : ∀ x ∈ latticeBox2D n,
      μ.real ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh) ≤
        ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
          if x ∈ xCands b ×ˢ yCands a then
            ((2 ^ (2 * (2 * ρ + 1)) : ℕ) : ℝ) * ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh)
          else 0 := fun x hxB ↦ by
    have hsub : {ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh ⊆
        ⋃ a ∈ Finset.Icc 0 a_max, ⋃ b ∈ Finset.Icc 0 b_max,
          if x ∈ xCands b ×ˢ yCands a then
            ⋃ K ∈ siteWits x a b, ({ξ₀ | (K : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh)
          else ∅ := by
      intro ξ₀ ⟨hxbad, hξh⟩
      obtain ⟨a, ha, b, hb, hAc, hBc, K, hKsub, hKcompl, hKcard, hKξ⟩ :=
        exists_perturbedBadSite_witness hn hr hs (ha_cond h hh) (hb_cond h hh) hxbad
      have hxI := mem_latticeBox2D.mp hxB
      have hy_mem : x.2 ∈ yCands a := by
        dsimp only [yCands]
        rcases hAc with rfl | ⟨A, hAmem, hAne, hdist⟩
        · simp [Finset.mem_Ico.mpr hxI.2]
        · split_ifs with ha0
          · exact Finset.mem_Ico.mpr hxI.2
          · exact Finset.mem_biUnion.mpr ⟨A, hAmem, by
              simp [hAne, mem_periodicBall, hxI.2, hdist]⟩
      have hx_mem : x.1 ∈ xCands b := by
        dsimp only [xCands]
        rcases hBc with rfl | ⟨B, hBmem, hBne, hdist⟩
        · simp [Finset.mem_Ico.mpr hxI.1]
        · split_ifs with hb0
          · exact Finset.mem_Ico.mpr hxI.1
          · exact Finset.mem_biUnion.mpr ⟨B, hBmem, by
              simp [hBne, mem_periodicBall, hxI.1, hdist]⟩
      have hxy : x ∈ xCands b ×ˢ yCands a := Finset.mem_product.mpr ⟨hx_mem, hy_mem⟩
      refine Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion₂.mpr ⟨b, hb, ?_⟩⟩
      simp only [hxy, ↓reduceIte]
      refine Set.mem_iUnion₂.mpr ⟨K, ?_, hKξ, hξh⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hKsub, hKcard⟩, hKcompl⟩
    calc
      μ.real ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh)
        ≤ μ.real (⋃ a ∈ Finset.Icc 0 a_max, ⋃ b ∈ Finset.Icc 0 b_max,
            if x ∈ xCands b ×ˢ yCands a then
              ⋃ K ∈ siteWits x a b, ({ξ₀ | (K : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh)
            else ∅) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ ∑ a ∈ Finset.Icc 0 a_max, μ.real (⋃ b ∈ Finset.Icc 0 b_max,
            if x ∈ xCands b ×ˢ yCands a then
              ⋃ K ∈ siteWits x a b, ({ξ₀ | (K : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh)
            else ∅) := measureReal_biUnion_finset_le μ _ _
      _ ≤ ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
            μ.real (if x ∈ xCands b ×ˢ yCands a then
              ⋃ K ∈ siteWits x a b, ({ξ₀ | (K : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh)
            else ∅) := Finset.sum_le_sum fun a _ ↦ measureReal_biUnion_finset_le μ _ _
      _ ≤ ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
            if x ∈ xCands b ×ˢ yCands a then
              ((2 ^ (2 * (2 * ρ + 1)) : ℕ) : ℝ) * ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh)
            else 0 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          split_ifs with hxy
          · calc
              μ.real (⋃ K ∈ siteWits x a b, ({ξ₀ | (K : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh))
                ≤ ∑ K ∈ siteWits x a b, μ.real ({ξ₀ | (K : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh) :=
                  measureReal_biUnion_finset_le μ _ _
              _ ≤ ∑ _K ∈ siteWits x a b, ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh) :=
                  Finset.sum_le_sum fun K hK ↦ hK_fkg x a b K hK
              _ = (#(siteWits x a b) : ℝ) * ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((2 ^ (2 * (2 * ρ + 1)) : ℕ) : ℝ) *
                    ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsiteWits_card x a b))
                    (mul_nonneg (pow_nonneg (unitInterval.nonneg p) _) measureReal_nonneg)
          · simp
  have hsum_real : ∑ x ∈ latticeBox2D n,
      μ.real ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh) ≤
      μ.real Fh * ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
        (((if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
          (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
          ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
        (p : ℝ) ^ (r + s - 2 - a - b) := by
    calc
      ∑ x ∈ latticeBox2D n, μ.real ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh)
        ≤ ∑ x ∈ latticeBox2D n, ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
            if x ∈ xCands b ×ˢ yCands a then
              ((2 ^ (2 * (2 * ρ + 1)) : ℕ) : ℝ) * ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh)
            else 0 := Finset.sum_le_sum hx_bound
      _ = ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max, ∑ x ∈ latticeBox2D n,
            if x ∈ xCands b ×ˢ yCands a then
              ((2 ^ (2 * (2 * ρ + 1)) : ℕ) : ℝ) * ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh)
            else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
            μ.real Fh *
              (((if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
                (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
                ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
              (p : ℝ) ^ (r + s - 2 - a - b) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hflt_le : #((latticeBox2D n).filter fun x ↦ x ∈ xCands b ×ˢ yCands a) ≤
              #(xCands b) * #(yCands a) := by
            calc
              #((latticeBox2D n).filter fun x ↦ x ∈ xCands b ×ˢ yCands a)
                ≤ #(xCands b ×ˢ yCands a) :=
                  Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
              _ = #(xCands b) * #(yCands a) := Finset.card_product _ _
          have hprod_le : #(xCands b) * #(yCands a) * 2 ^ (2 * (2 * ρ + 1)) ≤
              (if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
                (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
                ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) := by
            have h1 := Nat.mul_le_mul (hxCands_card b) (hyCands_card a)
            have h2 := Nat.mul_le_mul_right (2 ^ (2 * (2 * ρ + 1))) h1
            linarith
          have hcard_le : (#((latticeBox2D n).filter fun x ↦ x ∈ xCands b ×ˢ yCands a) : ℝ) *
              ((2 ^ (2 * (2 * ρ + 1)) : ℕ) : ℝ) ≤
              (((if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
                (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
                ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) := by
            have hnat : #((latticeBox2D n).filter fun x ↦ x ∈ xCands b ×ˢ yCands a) *
                2 ^ (2 * (2 * ρ + 1)) ≤
                (if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
                  (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
                  ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) :=
              (Nat.mul_le_mul_right _ hflt_le).trans hprod_le
            exact_mod_cast hnat
          have hnn : 0 ≤ (p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh :=
            mul_nonneg (pow_nonneg (unitInterval.nonneg p) _) measureReal_nonneg
          calc
            (#((latticeBox2D n).filter fun x ↦ x ∈ xCands b ×ˢ yCands a) : ℝ) *
                (((2 ^ (2 * (2 * ρ + 1)) : ℕ) : ℝ) * ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh))
              = ((#((latticeBox2D n).filter fun x ↦ x ∈ xCands b ×ˢ yCands a) : ℝ) *
                  ((2 ^ (2 * (2 * ρ + 1)) : ℕ) : ℝ)) *
                  ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh) := by ring
            _ ≤ (((if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
                  (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
                  ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
                  ((p : ℝ) ^ (r + s - 2 - a - b) * μ.real Fh) :=
                mul_le_mul_of_nonneg_right hcard_le hnn
            _ = μ.real Fh *
                  (((if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
                    (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
                    ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
                  (p : ℝ) ^ (r + s - 2 - a - b) := by ring
      _ = μ.real Fh * ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
            (((if a = 0 then n else #(periodicClumpsIn n (3 * ρ) a (R h))) *
              (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) *
              ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
            (p : ℝ) ^ (r + s - 2 - a - b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hint_eq]
  have heq_ofReal : ∑ x ∈ latticeBox2D n,
      μ ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh) =
      ENNReal.ofReal (∑ x ∈ latticeBox2D n,
        μ.real ({ξ₀ | x ∈ perturbedBadSites r s ρ n (R h) (C h) ξ₀} ∩ Fh)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq_ofReal]; exact ENNReal.ofReal_le_ofReal hsum_real

/-- Algebraic sum bound for the double sum in `lintegral_perturbedBadSites_le_of_fkg` when every
pair $(a, b) \in [0, a_{\max}] \times [0, b_{\max}]$ has total exponent $\le 0$. -/
private lemma perturbed_double_sum_le {r s ρ n a_max b_max : ℕ}
    {rowCnt colCnt : ℕ → ℕ} {rowExp colExp : ℕ → ℝ} {η : ℝ} {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hrow : ∀ a ∈ Finset.Icc 0 a_max,
      ((if a = 0 then n else rowCnt a : ℕ) : ℝ) ≤ η * (p : ℝ) ^ (-rowExp a))
    (hcol : ∀ b ∈ Finset.Icc 0 b_max,
      ((if b = 0 then n else colCnt b : ℕ) : ℝ) ≤ η * (p : ℝ) ^ (-colExp b))
    (hexp : ∀ a ∈ Finset.Icc 0 a_max, ∀ b ∈ Finset.Icc 0 b_max,
      rowExp a + colExp b - ((r + s - 2 - a - b : ℕ) : ℝ) ≤ 0) :
    ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
      (((if a = 0 then n else rowCnt a) * (if b = 0 then n else colCnt b) *
        ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
        (p : ℝ) ^ (r + s - 2 - a - b) ≤
      (((a_max + 1) * (b_max + 1) *
        ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ) *
        η * (p : ℝ) ^ (-(0 : ℝ)) := by
  let Kconst : ℕ := (2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))
  have hterm : ∀ a ∈ Finset.Icc 0 a_max, ∀ b ∈ Finset.Icc 0 b_max,
      (((if a = 0 then n else rowCnt a) * (if b = 0 then n else colCnt b) * Kconst : ℕ) : ℝ) *
        (p : ℝ) ^ (r + s - 2 - a - b) ≤ (Kconst : ℝ) * η := by
    intro a ha b hb
    have ha_le := hrow a ha
    have hb_le := hcol b hb
    have h1 : (((if a = 0 then n else rowCnt a) * (if b = 0 then n else colCnt b) : ℕ) : ℝ) ≤
        (η * (p : ℝ) ^ (-rowExp a)) * (η * (p : ℝ) ^ (-colExp b)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul ha_le hb_le (Nat.cast_nonneg _) (by positivity)
    have hpow_eq : (p : ℝ) ^ (-rowExp a) * (p : ℝ) ^ (-colExp b) * (p : ℝ) ^ (r + s - 2 - a - b) =
        (p : ℝ) ^ (-(rowExp a + colExp b - ((r + s - 2 - a - b : ℕ) : ℝ))) := by
      rw [← Real.rpow_add hp, ← Real.rpow_natCast (p : ℝ) (r + s - 2 - a - b), ← Real.rpow_add hp]
      congr 1; ring
    have hpow_le : (p : ℝ) ^ (-(rowExp a + colExp b - ((r + s - 2 - a - b : ℕ) : ℝ))) ≤ 1 := by
      rw [← Real.rpow_zero (p : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p)
        (neg_nonneg.mpr (hexp a ha b hb))
    have hη_sq : η * η ≤ η := mul_le_of_le_one_right hη0.le hη1
    calc
      (((if a = 0 then n else rowCnt a) * (if b = 0 then n else colCnt b) * Kconst : ℕ) : ℝ) *
          (p : ℝ) ^ (r + s - 2 - a - b)
        = (Kconst : ℝ) * ((((if a = 0 then n else rowCnt a) *
            (if b = 0 then n else colCnt b) : ℕ) : ℝ) * (p : ℝ) ^ (r + s - 2 - a - b)) := by
          rw [Nat.cast_mul]; ring
      _ ≤ (Kconst : ℝ) * ((η * (p : ℝ) ^ (-rowExp a)) * (η * (p : ℝ) ^ (-colExp b)) *
            (p : ℝ) ^ (r + s - 2 - a - b)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (pow_nonneg (unitInterval.nonneg p) _))
            (Nat.cast_nonneg Kconst)
      _ = (Kconst : ℝ) * ((η * η) *
            ((p : ℝ) ^ (-rowExp a) * (p : ℝ) ^ (-colExp b) * (p : ℝ) ^ (r + s - 2 - a - b))) := by
          ring
      _ = (Kconst : ℝ) * ((η * η) *
            (p : ℝ) ^ (-(rowExp a + colExp b - ((r + s - 2 - a - b : ℕ) : ℝ)))) := by
          rw [hpow_eq]
      _ ≤ (Kconst : ℝ) * (η * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hη_sq hpow_le (Real.rpow_pos_of_pos hp _).le hη0.le)
            (Nat.cast_nonneg Kconst)
      _ = (Kconst : ℝ) * η := by ring
  have hsum : ∑ a ∈ Finset.Icc 0 a_max, ∑ b ∈ Finset.Icc 0 b_max,
      (((if a = 0 then n else rowCnt a) * (if b = 0 then n else colCnt b) * Kconst : ℕ) : ℝ) *
        (p : ℝ) ^ (r + s - 2 - a - b) ≤
      ∑ _a ∈ Finset.Icc 0 a_max, ∑ _b ∈ Finset.Icc 0 b_max, (Kconst : ℝ) * η :=
    Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm a ha b hb
  refine hsum.trans_eq ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, neg_zero, Real.rpow_zero,
    mul_one]
  dsimp only [Kconst]; push_cast; ring

end PerturbedFKG

/-! ### 3. Asymmetric and symmetric perturbed lower bounds and `\label{prop-line-perturbed}` -/

section PerturbedLowerAndMain

/-- Asymmetric perturbed exponent bound: for $2 \le s < r$, $0 \le a \le s - 1$, and
$0 \le b \le r - 2$, $\alpha(a) + \beta(b) - (r + s - 2 - a - b) \le 0$. -/
private lemma asym_perturbed_exp_le_zero {r s a b : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    (ha : a ≤ s - 1) (hb : b ≤ r - 2) :
    asymLowerAlpha r s a + asymLowerBeta r s b - ((r + s - 2 - a - b : ℕ) : ℝ) ≤ 0 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr_lt : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have hsub : ((r + s - 2 - a - b : ℕ) : ℝ) = (r : ℝ) + (s : ℝ) - 2 - (a : ℝ) - (b : ℝ) := by
    have h1 : a + b ≤ r + s - 2 := by omega
    rw [show r + s - 2 - a - b = r + s - 2 - (a + b) by omega, Nat.cast_sub h1,
      Nat.cast_sub (by omega : 2 ≤ r + s), Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    ring
  have ha_nonpos : (a : ℝ) * ((s : ℝ) / (r : ℝ) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) (by linarith)
  have hb_le : (b : ℝ) ≤ (r : ℝ) - 2 := by
    have : (b : ℝ) ≤ ((r - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hb
    rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat] at this; exact this
  have hb_prod : (b : ℝ) * (1 - (s : ℝ) / (r : ℝ)) ≤ ((r : ℝ) - 2) * (1 - (s : ℝ) / (r : ℝ)) :=
    mul_le_mul_of_nonneg_right hb_le (by linarith)
  have hcancel : ((r : ℝ) - 2) * (1 - (s : ℝ) / (r : ℝ)) + 2 * asymLineGamma r s -
      ((r : ℝ) + (s : ℝ) - 2) = 0 := by
    rw [asymLineGamma_def]; field_simp; ring
  rw [asymLowerAlpha_def, asymLowerBeta_def, hsub]
  linarith

/-- Symmetric perturbed exponent bound: for $2 \le r$, $\varepsilon > 0$, and
$0 \le a, b \le r - 2$, $\alpha(a) + \alpha(b) - (2 r - 2 - a - b) \le 0$. -/
private lemma sym_perturbed_exp_le_zero {r a b : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε0 : 0 < ε)
    (ha : a ≤ r - 2) (hb : b ≤ r - 2) :
    symLowerAlpha r ε a + symLowerAlpha r ε b - ((r + r - 2 - a - b : ℕ) : ℝ) ≤ 0 := by
  have hsub : ((r + r - 2 - a - b : ℕ) : ℝ) = (r : ℝ) + (r : ℝ) - 2 - (a : ℝ) - (b : ℝ) := by
    have h1 : a + b ≤ r + r - 2 := by omega
    rw [show r + r - 2 - a - b = r + r - 2 - (a + b) by omega, Nat.cast_sub h1,
      Nat.cast_sub (by omega : 2 ≤ r + r), Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hab_nn : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by positivity
  rw [symLowerAlpha_def, symLowerAlpha_def, hsub]
  nlinarith

/-- Asymmetric perturbed periodic density bound: for $2 \le s < r$, $0 < \delta \le s / r$, and
$p^{-(\gamma - \delta)} \ll n(p) \ll p^{-\gamma}$, the periodic dynamics for
`perturbedLineZeroSet r s` on $B_{n(p)}$ occupies $o(n(p)^2)$ sites in probability. -/
theorem lemma_perturbed_asym_lower {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ (s : ℝ) / (r : ℝ)) {n : unitInterval → ℕ}
    (hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s - δ))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ))
    (hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-asymLineGamma r s)) :
    ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (perturbedLineZeroSet r s) ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr_lt : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (asymLowerBeta r s 1 / (1 - (s : ℝ) / (r : ℝ)))
  let ℓ : ℕ := max 1 ℓ₀
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hβ'_nonpos : asymLowerBetaPrime r s (ℓ + 1) 1 ≤ 0 := by
    have hℓ_gt : asymLowerBeta r s 1 / (1 - (s : ℝ) / (r : ℝ)) < (ℓ : ℝ) :=
      hℓ₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    have hmul : asymLowerBeta r s 1 < (ℓ : ℝ) * (1 - (s : ℝ) / (r : ℝ)) :=
      (div_lt_iff₀ (by linarith)).mp hℓ_gt
    rw [asymLowerBetaPrime_def, Nat.cast_add, Nat.cast_one]; linarith
  have hα'_nonpos : asymLowerAlphaPrime r s (ℓ + 1) 1 ≤ 0 := by
    have hlt := asymLowerAlpha_one_lt_beta_one hsr
    rw [asymLowerAlphaPrime_def]; rw [asymLowerBetaPrime_def] at hβ'_nonpos; linarith
  obtain ⟨hVℓ, hHℓ, _, _, hVno⟩ := lemma_asym_lower_ind (ρ := ρ) hs hsr hn_ub hℓ1
  obtain ⟨_, _, hDV, hDH, _⟩ := lemma_asym_lower_ind (ρ := ρ) hs hsr hn_ub (by omega : 1 ≤ ℓ + 1)
  have hDV0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | asymLowerDeltaVertCount r s ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos hβ'_nonpos).mp (hDV 1)
  have hDH0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos hα'_nonpos).mp (hDH 1)
  have hbad_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(perturbedBadSites r s ρ (n p) (asymLowerState r s ρ (n p) ξ₀ ℓ).1
        (asymLowerState r s ρ (n p) ξ₀ ℓ).2 ξ₀) : ℝ≥0∞)) 0 := by
    let step : ℕ := 2 * ℓ
    let C_p : ℝ := (((s - 1 + 1) * (r - 2 + 1) *
      ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ)
    refine powerUpper_of_good_lintegral_eta (α := 0) (C := C_p) (Nat.cast_nonneg _) ?_
    intro η hη0 hη1
    let G : unitInterval → Finset (Fin (step + 1) → Finset ℤ × Finset ℤ) := fun p ↦
      (lineLowerHistSpace (n p) step).filter fun h ↦
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (h (Fin.last step)).2 = ∅ ∧
        (∀ a ∈ Finset.Icc 1 (s - 1),
          (#(periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last step)).1) : ℝ) ≤
            η * (p : ℝ) ^ (-asymLowerAlpha r s a)) ∧
        (∀ b ∈ Finset.Icc 1 (r - 2),
          (#(periodicClumpsIn (n p) (3 * ρ) b (h (Fin.last step)).2) : ℝ) ≤
            η * (p : ℝ) ^ (-asymLowerBeta r s b))
    have hwhp_no : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ {ξ₀ | periodicClumpsIn (n p) (3 * ρ) (r - 1)
          (asymLowerState r s ρ (n p) ξ₀ ℓ).2 = ∅}) := by
      have hm_set : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (asymLowerState r s ρ (n p) ξ₀ ℓ).2 = ∅} :=
        fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerState_def, asymLowerHalfState_congr_box heq]
      rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_set)]
      refine hVno.congr' (Eventually.of_forall fun p ↦ ?_)
      congr 1; ext ξ₀
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
        asymLowerVertCount_pos_m (by omega : 1 ≤ r - 1), Finset.card_ne_zero,
        ← Finset.nonempty_iff_ne_empty]
    have hwhp_a : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ ⋂ a ∈ Finset.Icc 1 (s - 1),
          {ξ₀ | (asymLowerHorizCount r s ρ (n p) ξ₀ ℓ a : ℝ) ≤
            η * (p : ℝ) ^ (-asymLowerAlpha r s a)}) := by
      refine withHighProb_biInter_finset (Finset.Icc 1 (s - 1))
        (fun a _ ↦ Eventually.of_forall fun p ↦
          measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
            rcases Nat.eq_zero_or_pos a with rfl | ha1
            · simp [asymLowerHorizCount_zero_m]
            · simp [asymLowerHorizCount_pos_m ha1, asymLowerState_def,
                asymLowerHalfState_congr_box heq]) fun a _ ↦ ?_
      exact withHighProb_le_eta_rpow_of_powerUpper hη0
        (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          rcases Nat.eq_zero_or_pos a with rfl | ha1
          · simp [asymLowerHorizCount_zero_m]
          · simp [asymLowerHorizCount_pos_m ha1, asymLowerState_def,
              asymLowerHalfState_congr_box heq]) (hHℓ a)
    have hwhp_b : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ ⋂ b ∈ Finset.Icc 1 (r - 2),
          {ξ₀ | (asymLowerVertCount r s ρ (n p) ξ₀ ℓ b : ℝ) ≤
            η * (p : ℝ) ^ (-asymLowerBeta r s b)}) := by
      refine withHighProb_biInter_finset (Finset.Icc 1 (r - 2))
        (fun b _ ↦ Eventually.of_forall fun p ↦
          measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
            rcases Nat.eq_zero_or_pos b with rfl | hb1
            · simp [asymLowerVertCount_zero_m]
            · simp [asymLowerVertCount_pos_m hb1, asymLowerState_def,
                asymLowerHalfState_congr_box heq]) fun b _ ↦ ?_
      exact withHighProb_le_eta_rpow_of_powerUpper hη0
        (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          rcases Nat.eq_zero_or_pos b with rfl | hb1
          · simp [asymLowerVertCount_zero_m]
          · simp [asymLowerVertCount_pos_m hb1, asymLowerState_def,
              asymLowerHalfState_congr_box heq]) (hVℓ b)
    have hmG : ∀ᶠ p in smallProbFilter,
        MeasurableSet {ξ₀ : Set (ℤ × ℤ) | asymLowerHistory r s ρ (n p) ξ₀ step ∈ G p} :=
      Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun ξ₀ ξ₀' heq ↦ by
        have hheq : asymLowerHistory r s ρ (n p) ξ₀ step =
            asymLowerHistory r s ρ (n p) ξ₀' step := by
          funext j; simp only [asymLowerHistory_apply]; exact asymLowerHalfState_congr_box heq j.1
        simp [hheq]
    have hwhpG : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ {ξ₀ | asymLowerHistory r s ρ (n p) ξ₀ step ∈ G p}) := by
      have hm_no : ∀ᶠ p in smallProbFilter, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (asymLowerState r s ρ (n p) ξ₀ ℓ).2 = ∅} :=
        Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerState_def, asymLowerHalfState_congr_box heq]
      have hm_a : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ a ∈ Finset.Icc 1 (s - 1),
          {ξ₀ : Set (ℤ × ℤ) | (asymLowerHorizCount r s ρ (n p) ξ₀ ℓ a : ℝ) ≤
            η * (p : ℝ) ^ (-asymLowerAlpha r s a)}) :=
        Eventually.of_forall fun p ↦ (Finset.Icc 1 (s - 1)).measurableSet_biInter fun a _ ↦
          measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
            rcases Nat.eq_zero_or_pos a with rfl | ha1
            · simp [asymLowerHorizCount_zero_m]
            · simp [asymLowerHorizCount_pos_m ha1, asymLowerState_def,
                asymLowerHalfState_congr_box heq]
      have hm_b : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ b ∈ Finset.Icc 1 (r - 2),
          {ξ₀ : Set (ℤ × ℤ) | (asymLowerVertCount r s ρ (n p) ξ₀ ℓ b : ℝ) ≤
            η * (p : ℝ) ^ (-asymLowerBeta r s b)}) :=
        Eventually.of_forall fun p ↦ (Finset.Icc 1 (r - 2)).measurableSet_biInter fun b _ ↦
          measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
            rcases Nat.eq_zero_or_pos b with rfl | hb1
            · simp [asymLowerVertCount_zero_m]
            · simp [asymLowerVertCount_pos_m hb1, asymLowerState_def,
                asymLowerHalfState_congr_box heq]
      have h12 := hwhp_no.inter hwhp_a hm_no hm_a
      have hm12 : ∀ᶠ p in smallProbFilter, MeasurableSet ({ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (asymLowerState r s ρ (n p) ξ₀ ℓ).2 = ∅} ∩
          ⋂ a ∈ Finset.Icc 1 (s - 1), {ξ₀ : Set (ℤ × ℤ) |
            (asymLowerHorizCount r s ρ (n p) ξ₀ ℓ a : ℝ) ≤
              η * (p : ℝ) ^ (-asymLowerAlpha r s a)}) := by
        filter_upwards [hm_no, hm_a] with p h1 h2; exact h1.inter h2
      refine (h12.inter hwhp_b hm12 hm_b).mono (Eventually.of_forall fun p ξ₀ ⟨⟨hno, ha⟩, hb⟩ ↦ ?_)
      simp only [G, Set.mem_ofPred_eq, Finset.mem_filter, mem_lineLowerHistSpace]
      refine ⟨fun j ↦ by
          rw [asymLowerHistory_apply]
          exact asymLowerHalfState_subset_Ico r s ρ (n p) ξ₀ j.1,
        by simpa [asymLowerHistory_apply, asymLowerState_def, step] using hno,
        fun a haI ↦ ?_, fun b hbI ↦ ?_⟩
      · have hmem := Set.mem_iInter₂.mp ha a haI
        rw [Set.mem_ofPred_eq, asymLowerHorizCount_pos_m (Finset.mem_Icc.mp haI).1,
          asymLowerState_def] at hmem
        simpa [asymLowerHistory_apply, step] using hmem
      · have hmem := Set.mem_iInter₂.mp hb b hbI
        rw [Set.mem_ofPred_eq, asymLowerVertCount_pos_m (Finset.mem_Icc.mp hbI).1,
          asymLowerState_def] at hmem
        simpa [asymLowerHistory_apply, step] using hmem
    refine ⟨fun p ↦ {ξ₀ | asymLowerHistory r s ρ (n p) ξ₀ step ∈ G p}, hmG, hwhpG, ?_, ?_⟩
    · filter_upwards [hmG] with p hmp
      refine (measurable_natCast_of_congr_box (n := n p) fun _ _ heq ↦ ?_).indicator hmp
        |>.aemeasurable
      simp [asymLowerState_def, asymLowerHalfState_congr_box heq, perturbedBadSites_congr_box heq]
    · filter_upwards [eventually_pos_smallProbFilter,
        eventually_natCast_le_mul_rpow_of_isLittleO hη0 hn_ub] with p hp hnp
      have hind_eq : ({ξ₀ : Set (ℤ × ℤ) | asymLowerHistory r s ρ (n p) ξ₀ step ∈ G p}).indicator
          (fun ξ₀ ↦ (#(perturbedBadSites r s ρ (n p) (asymLowerState r s ρ (n p) ξ₀ ℓ).1
            (asymLowerState r s ρ (n p) ξ₀ ℓ).2 ξ₀) : ℝ≥0∞)) =
          fun ξ₀ ↦ if asymLowerHistory r s ρ (n p) ξ₀ step ∈ G p then
            (#(perturbedBadSites r s ρ (n p)
              (asymLowerHistory r s ρ (n p) ξ₀ step (Fin.last step)).1
              (asymLowerHistory r s ρ (n p) ξ₀ step (Fin.last step)).2 ξ₀) : ℝ≥0∞) else 0 := by
        funext ξ₀; by_cases hmem : asymLowerHistory r s ρ (n p) ξ₀ step ∈ G p
        · simp [Set.indicator_of_mem, hmem, asymLowerHistory_apply, asymLowerState_def, step]
        · simp [Set.indicator_of_notMem, hmem]
      rw [hind_eq]
      have hfkg := lintegral_perturbedBadSites_le_of_fkg (r := r) (s := s) (ρ := ρ) (n := n p)
        (a_max := s - 1) (b_max := r - 2) (by omega) (by omega) p
        (fun ξ₀ ↦ asymLowerHistory r s ρ (n p) ξ₀ step)
        (fun h ↦ (h (Fin.last step)).1) (fun h ↦ (h (Fin.last step)).2) (G p)
        (fun h _ ↦ measurableSet_asymLowerHistory_eq r s ρ (n p) step h)
        (fun _ _ _ _ heqL hsubLc hξ' ↦
          asymLowerHistory_eq_of_eq_on_blue_of_subset_compl heqL hsubLc hξ')
        (fun _ _ ↦ Or.inl rfl)
        (fun h hh ↦ by
          simp only [G, Finset.mem_filter] at hh
          exact Or.inr (by simpa [show r - 2 + 1 = r - 1 by omega] using hh.2.1))
      refine hfkg.trans (ENNReal.ofReal_le_ofReal (sum_prob_history_mul_le p _ (G p)
        (fun h _ ↦ measurableSet_asymLowerHistory_eq r s ρ (n p) step h)
        (by positivity) fun h hh ↦ ?_))
      simp only [G, Finset.mem_filter] at hh
      obtain ⟨_, _, haBnd, hbBnd⟩ := hh
      refine perturbed_double_sum_le (r := r) (s := s) (ρ := ρ) (n := n p)
        (a_max := s - 1) (b_max := r - 2) (rowExp := asymLowerAlpha r s)
        (colExp := asymLowerBeta r s) hp hη0 hη1 ?_ ?_ ?_
      · intro a ha
        rcases Nat.eq_zero_or_pos a with rfl | ha1
        · simp only [↓reduceIte, asymLowerAlpha_zero]; exact hnp
        · simp only [Nat.ne_of_gt ha1, ↓reduceIte]
          exact haBnd a (Finset.mem_Icc.mpr ⟨ha1, (Finset.mem_Icc.mp ha).2⟩)
      · intro b hb
        rcases Nat.eq_zero_or_pos b with rfl | hb1
        · simp only [↓reduceIte, asymLowerBeta_zero]; exact hnp
        · simp only [Nat.ne_of_gt hb1, ↓reduceIte]
          exact hbBnd b (Finset.mem_Icc.mpr ⟨hb1, (Finset.mem_Icc.mp hb).2⟩)
      · intro a ha b hb
        exact asym_perturbed_exp_le_zero hs hsr (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2
  have hbad0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | #(perturbedBadSites r s ρ (n p) (asymLowerState r s ρ (n p) ξ₀ ℓ).1
        (asymLowerState r s ρ (n p) ξ₀ ℓ).2 ξ₀) ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos le_rfl).mp hbad_pu
  have hdom : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ¬ crossGrowthPeriodicInf (perturbedLineZeroSet r s) ρ (n p) ξ₀ ⊆
        lineLowerOcc (n p) (asymLowerState r s ρ (n p) ξ₀ ℓ).1
          (asymLowerState r s ρ (n p) ξ₀ ℓ).2 ξ₀})
      smallProbFilter (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (hDV0.add hDH0).add hbad0)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun p ↦ ?_)
    have hsub : {ξ₀ : Set (ℤ × ℤ) |
        ¬ crossGrowthPeriodicInf (perturbedLineZeroSet r s) ρ (n p) ξ₀ ⊆
          lineLowerOcc (n p) (asymLowerState r s ρ (n p) ξ₀ ℓ).1
            (asymLowerState r s ρ (n p) ξ₀ ℓ).2 ξ₀} ⊆
        ({ξ₀ | asymLowerDeltaVertCount r s ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0} ∪
         {ξ₀ | asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0}) ∪
        {ξ₀ | #(perturbedBadSites r s ρ (n p) (asymLowerState r s ρ (n p) ξ₀ ℓ).1
          (asymLowerState r s ρ (n p) ξ₀ ℓ).2 ξ₀) ≠ 0} := by
      intro ξ₀ hnot; by_contra hgood
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hgood
      obtain ⟨⟨hV0, hH0⟩, hB0⟩ := hgood
      obtain ⟨hVf, hHf⟩ := asymLowerState_fixed_of_delta_zero hV0 hH0
      exact hnot (crossGrowthPeriodicInf_perturbedLineZeroSet_subset_of_fixed hVf hHf
        (Finset.card_eq_zero.mp hB0))
    exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (measureReal_union_le _ _)).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  have hβ1_pos : 0 < asymLowerBeta r s 1 := by
    rw [asymLowerBeta_def, asymLineGamma_eq_sub (by omega)]
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
    have hsr_le : 2 * ((s : ℝ) / (r : ℝ)) < (s : ℝ) := by
      rw [mul_div_assoc', div_lt_iff₀ hr_pos]; nlinarith
    push_cast; linarith
  have hβ1_le : asymLowerBeta r s 1 ≤ asymLineGamma r s - δ := by
    rw [asymLowerBeta_def]; push_cast; linarith
  have hn_lb' : (fun p : unitInterval ↦ (p : ℝ) ^ (-asymLowerBeta r s 1)) =o[smallProbFilter]
      fun p ↦ (n p : ℝ) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [eventually_pos_smallProbFilter, hn_lb.bound hc] with p hp hb
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb ⊢
    exact (Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p)
      (neg_le_neg hβ1_le)).trans hb
  have hn1 := eventually_one_le_of_rpow_pos_isLittleO hβ1_pos hn_lb'
  have hR_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(asymLowerState r s ρ (n p) ξ₀ ℓ).1 : ℝ≥0∞)) (asymLowerBeta r s 1) := by
    simpa [asymLowerHorizCount_one] using
      (hHℓ 1).mono_exponent (asymLowerAlpha_one_lt_beta_one hsr).le
  have hC_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(asymLowerState r s ρ (n p) ξ₀ ℓ).2 : ℝ≥0∞)) (asymLowerBeta r s 1) := by
    simpa [asymLowerVertCount_one] using hVℓ 1
  exact periodic_density_tendsto_zero_of_fixed_and_counts hn1 hn_lb' hdom hR_pu hC_pu

/-- Symmetric perturbed periodic density bound: for $2 \le r$, $\varepsilon \in (0, 1/2)$, and
$p^{-(r - 3/2 - \varepsilon)} \ll n(p) \ll p^{-(r - 1 - \varepsilon)}$, the periodic dynamics for
`perturbedLineZeroSet r r` on $B_{n(p)}$ occupies $o(n(p)^2)$ sites in probability. -/
theorem lemma_perturbed_sym_lower {r ρ : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {n : unitInterval → ℕ}
    (hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) - 3 / 2 - ε))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ))
    (hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-((r : ℝ) - 1 - ε))) :
    ∀ δ > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | δ * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (perturbedLineZeroSet r r) ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0) := by
  classical
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (symLowerAlpha r ε 1 / ε)
  let ℓ : ℕ := max 1 ℓ₀
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hα'_nonpos : symLowerAlphaPrime r ε (ℓ + 1) 1 ≤ 0 := by
    have hℓ_gt : symLowerAlpha r ε 1 / ε < (ℓ : ℝ) :=
      hℓ₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    have hmul : symLowerAlpha r ε 1 < (ℓ : ℝ) * ε := (div_lt_iff₀ hε0).mp hℓ_gt
    rw [symLowerAlphaPrime_def, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨hVℓ, hHℓ, _, _, hVno, hHno⟩ := symLower_ind (ρ := ρ) hr hε0 hn_ub hℓ1
  obtain ⟨_, _, hDV, hDH, _, _⟩ := symLower_ind (ρ := ρ) hr hε0 hn_ub (by omega : 1 ≤ ℓ + 1)
  have hDV0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | symLowerDeltaVertCount r ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos hα'_nonpos).mp (hDV 1)
  have hDH0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | symLowerDeltaHorizCount r ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos hα'_nonpos).mp (hDH 1)
  have hbad_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(perturbedBadSites r r ρ (n p) (symLowerState r ρ (n p) ξ₀ ℓ).1
        (symLowerState r ρ (n p) ξ₀ ℓ).2 ξ₀) : ℝ≥0∞)) 0 := by
    let C_p : ℝ := (((r - 2 + 1) * (r - 2 + 1) *
      ((2 * ρ + 1) * (2 * ρ + 1) * 2 ^ (2 * (2 * ρ + 1))) : ℕ) : ℝ)
    refine powerUpper_of_good_lintegral_eta (α := 0) (C := C_p) (Nat.cast_nonneg _) ?_
    intro η hη0 hη1
    let G : unitInterval → Finset (Fin (ℓ + 1) → Finset ℤ × Finset ℤ) := fun p ↦
      (lineLowerHistSpace (n p) ℓ).filter fun h ↦
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (h (Fin.last ℓ)).1 = ∅ ∧
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (h (Fin.last ℓ)).2 = ∅ ∧
        (∀ a ∈ Finset.Icc 1 (r - 2),
          (#(periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last ℓ)).1) : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε a)) ∧
        (∀ b ∈ Finset.Icc 1 (r - 2),
          (#(periodicClumpsIn (n p) (3 * ρ) b (h (Fin.last ℓ)).2) : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε b))
    have hwhp_noR : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ {ξ₀ | periodicClumpsIn (n p) (3 * ρ) (r - 1)
          (symLowerState r ρ (n p) ξ₀ ℓ).1 = ∅}) := by
      have hm_set : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ ℓ).1 = ∅} :=
        fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [symLowerState_congr_box heq]
      rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_set)]
      refine hHno.congr' (Eventually.of_forall fun p ↦ ?_)
      congr 1; ext ξ₀
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
        symLowerHorizCount_pos_m (by omega : 1 ≤ r - 1), Finset.card_ne_zero,
        ← Finset.nonempty_iff_ne_empty]
    have hwhp_noC : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ {ξ₀ | periodicClumpsIn (n p) (3 * ρ) (r - 1)
          (symLowerState r ρ (n p) ξ₀ ℓ).2 = ∅}) := by
      have hm_set : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ ℓ).2 = ∅} :=
        fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [symLowerState_congr_box heq]
      rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_set)]
      refine hVno.congr' (Eventually.of_forall fun p ↦ ?_)
      congr 1; ext ξ₀
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
        symLowerVertCount_pos_m (by omega : 1 ≤ r - 1), Finset.card_ne_zero,
        ← Finset.nonempty_iff_ne_empty]
    have hwhp_a : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ ⋂ a ∈ Finset.Icc 1 (r - 2),
          {ξ₀ | (symLowerHorizCount r ρ (n p) ξ₀ ℓ a : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε a)}) := by
      refine withHighProb_biInter_finset (Finset.Icc 1 (r - 2))
        (fun a _ ↦ Eventually.of_forall fun p ↦
          measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
            rcases Nat.eq_zero_or_pos a with rfl | ha1
            · simp [symLowerHorizCount_zero_m]
            · simp [symLowerHorizCount_pos_m ha1, symLowerState_congr_box heq]) fun a _ ↦ ?_
      exact withHighProb_le_eta_rpow_of_powerUpper hη0
        (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          rcases Nat.eq_zero_or_pos a with rfl | ha1
          · simp [symLowerHorizCount_zero_m]
          · simp [symLowerHorizCount_pos_m ha1, symLowerState_congr_box heq]) (hHℓ a)
    have hwhp_b : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ ⋂ b ∈ Finset.Icc 1 (r - 2),
          {ξ₀ | (symLowerVertCount r ρ (n p) ξ₀ ℓ b : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε b)}) := by
      refine withHighProb_biInter_finset (Finset.Icc 1 (r - 2))
        (fun b _ ↦ Eventually.of_forall fun p ↦
          measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
            rcases Nat.eq_zero_or_pos b with rfl | hb1
            · simp [symLowerVertCount_zero_m]
            · simp [symLowerVertCount_pos_m hb1, symLowerState_congr_box heq]) fun b _ ↦ ?_
      exact withHighProb_le_eta_rpow_of_powerUpper hη0
        (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          rcases Nat.eq_zero_or_pos b with rfl | hb1
          · simp [symLowerVertCount_zero_m]
          · simp [symLowerVertCount_pos_m hb1, symLowerState_congr_box heq]) (hVℓ b)
    have hmG : ∀ᶠ p in smallProbFilter,
        MeasurableSet {ξ₀ : Set (ℤ × ℤ) | symLowerHistory r ρ (n p) ξ₀ ℓ ∈ G p} :=
      Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun ξ₀ ξ₀' heq ↦ by
        have hheq : symLowerHistory r ρ (n p) ξ₀ ℓ = symLowerHistory r ρ (n p) ξ₀' ℓ := by
          funext j; simp only [symLowerHistory_apply]; exact symLowerState_congr_box heq j.1
        simp [hheq]
    have hwhpG : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ {ξ₀ | symLowerHistory r ρ (n p) ξ₀ ℓ ∈ G p}) := by
      have hm_noR : ∀ᶠ p in smallProbFilter, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ ℓ).1 = ∅} :=
        Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [symLowerState_congr_box heq]
      have hm_noC : ∀ᶠ p in smallProbFilter, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ ℓ).2 = ∅} :=
        Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [symLowerState_congr_box heq]
      have hm_a : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ a ∈ Finset.Icc 1 (r - 2),
          {ξ₀ : Set (ℤ × ℤ) | (symLowerHorizCount r ρ (n p) ξ₀ ℓ a : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε a)}) :=
        Eventually.of_forall fun p ↦ (Finset.Icc 1 (r - 2)).measurableSet_biInter fun a _ ↦
          measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
            rcases Nat.eq_zero_or_pos a with rfl | ha1
            · simp [symLowerHorizCount_zero_m]
            · simp [symLowerHorizCount_pos_m ha1, symLowerState_congr_box heq]
      have hm_b : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ b ∈ Finset.Icc 1 (r - 2),
          {ξ₀ : Set (ℤ × ℤ) | (symLowerVertCount r ρ (n p) ξ₀ ℓ b : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε b)}) :=
        Eventually.of_forall fun p ↦ (Finset.Icc 1 (r - 2)).measurableSet_biInter fun b _ ↦
          measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
            rcases Nat.eq_zero_or_pos b with rfl | hb1
            · simp [symLowerVertCount_zero_m]
            · simp [symLowerVertCount_pos_m hb1, symLowerState_congr_box heq]
      have h12 := hwhp_noR.inter hwhp_noC hm_noR hm_noC
      have hm12 : ∀ᶠ p in smallProbFilter, MeasurableSet ({ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ ℓ).1 = ∅} ∩
          {ξ₀ : Set (ℤ × ℤ) |
          periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ ℓ).2 = ∅}) := by
        filter_upwards [hm_noR, hm_noC] with p h1 h2; exact h1.inter h2
      have h34 := hwhp_a.inter hwhp_b hm_a hm_b
      have hm34 : ∀ᶠ p in smallProbFilter, MeasurableSet ((⋂ a ∈ Finset.Icc 1 (r - 2),
          {ξ₀ : Set (ℤ × ℤ) | (symLowerHorizCount r ρ (n p) ξ₀ ℓ a : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε a)}) ∩
          (⋂ b ∈ Finset.Icc 1 (r - 2),
          {ξ₀ : Set (ℤ × ℤ) | (symLowerVertCount r ρ (n p) ξ₀ ℓ b : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε b)})) := by
        filter_upwards [hm_a, hm_b] with p h1 h2; exact h1.inter h2
      refine (h12.inter h34 hm12 hm34).mono
        (Eventually.of_forall fun p ξ₀ ⟨⟨hnoR, hnoC⟩, ⟨ha, hb⟩⟩ ↦ ?_)
      simp only [G, Set.mem_ofPred_eq, Finset.mem_filter, mem_lineLowerHistSpace]
      refine ⟨fun j ↦ by
          rw [symLowerHistory_apply]
          exact symLowerState_subset_Ico r ρ (n p) ξ₀ j.1,
        by simpa [symLowerHistory_apply] using hnoR,
        by simpa [symLowerHistory_apply] using hnoC, fun a haI ↦ ?_, fun b hbI ↦ ?_⟩
      · have hmem := Set.mem_iInter₂.mp ha a haI
        rw [Set.mem_ofPred_eq, symLowerHorizCount_pos_m (Finset.mem_Icc.mp haI).1] at hmem
        simpa [symLowerHistory_apply] using hmem
      · have hmem := Set.mem_iInter₂.mp hb b hbI
        rw [Set.mem_ofPred_eq, symLowerVertCount_pos_m (Finset.mem_Icc.mp hbI).1] at hmem
        simpa [symLowerHistory_apply] using hmem
    refine ⟨fun p ↦ {ξ₀ | symLowerHistory r ρ (n p) ξ₀ ℓ ∈ G p}, hmG, hwhpG, ?_, ?_⟩
    · filter_upwards [hmG] with p hmp
      refine (measurable_natCast_of_congr_box (n := n p) fun _ _ heq ↦ ?_).indicator hmp
        |>.aemeasurable
      simp [symLowerState_congr_box heq, perturbedBadSites_congr_box heq]
    · filter_upwards [eventually_pos_smallProbFilter,
        eventually_natCast_le_mul_rpow_of_isLittleO hη0 hn_ub] with p hp hnp
      have hind_eq : ({ξ₀ : Set (ℤ × ℤ) | symLowerHistory r ρ (n p) ξ₀ ℓ ∈ G p}).indicator
          (fun ξ₀ ↦ (#(perturbedBadSites r r ρ (n p) (symLowerState r ρ (n p) ξ₀ ℓ).1
            (symLowerState r ρ (n p) ξ₀ ℓ).2 ξ₀) : ℝ≥0∞)) =
          fun ξ₀ ↦ if symLowerHistory r ρ (n p) ξ₀ ℓ ∈ G p then
            (#(perturbedBadSites r r ρ (n p)
              (symLowerHistory r ρ (n p) ξ₀ ℓ (Fin.last ℓ)).1
              (symLowerHistory r ρ (n p) ξ₀ ℓ (Fin.last ℓ)).2 ξ₀) : ℝ≥0∞) else 0 := by
        funext ξ₀; by_cases hmem : symLowerHistory r ρ (n p) ξ₀ ℓ ∈ G p
        · simp [Set.indicator_of_mem, hmem, symLowerHistory_apply]
        · simp [Set.indicator_of_notMem, hmem]
      rw [hind_eq]
      have hfkg := lintegral_perturbedBadSites_le_of_fkg (r := r) (s := r) (ρ := ρ) (n := n p)
        (a_max := r - 2) (b_max := r - 2) (by omega) (by omega) p
        (fun ξ₀ ↦ symLowerHistory r ρ (n p) ξ₀ ℓ)
        (fun h ↦ (h (Fin.last ℓ)).1) (fun h ↦ (h (Fin.last ℓ)).2) (G p)
        (fun h _ ↦ measurableSet_symLowerHistory_eq r ρ (n p) ℓ h)
        (fun _ _ _ _ heqL hsubLc hξ' ↦
          symLowerHistory_eq_of_eq_on_blue_of_subset_compl heqL hsubLc hξ')
        (fun h hh ↦ by
          simp only [G, Finset.mem_filter] at hh
          exact Or.inr (by simpa [show r - 2 + 1 = r - 1 by omega] using hh.2.1))
        (fun h hh ↦ by
          simp only [G, Finset.mem_filter] at hh
          exact Or.inr (by simpa [show r - 2 + 1 = r - 1 by omega] using hh.2.2.1))
      refine hfkg.trans (ENNReal.ofReal_le_ofReal (sum_prob_history_mul_le p _ (G p)
        (fun h _ ↦ measurableSet_symLowerHistory_eq r ρ (n p) ℓ h)
        (by positivity) fun h hh ↦ ?_))
      simp only [G, Finset.mem_filter] at hh
      obtain ⟨_, _, _, haBnd, hbBnd⟩ := hh
      refine perturbed_double_sum_le (r := r) (s := r) (ρ := ρ) (n := n p)
        (a_max := r - 2) (b_max := r - 2) (rowExp := symLowerAlpha r ε)
        (colExp := symLowerAlpha r ε) hp hη0 hη1 ?_ ?_ ?_
      · intro a ha
        rcases Nat.eq_zero_or_pos a with rfl | ha1
        · simp only [↓reduceIte, symLowerAlpha_zero]; exact hnp
        · simp only [Nat.ne_of_gt ha1, ↓reduceIte]
          exact haBnd a (Finset.mem_Icc.mpr ⟨ha1, (Finset.mem_Icc.mp ha).2⟩)
      · intro b hb
        rcases Nat.eq_zero_or_pos b with rfl | hb1
        · simp only [↓reduceIte, symLowerAlpha_zero]; exact hnp
        · simp only [Nat.ne_of_gt hb1, ↓reduceIte]
          exact hbBnd b (Finset.mem_Icc.mpr ⟨hb1, (Finset.mem_Icc.mp hb).2⟩)
      · intro a ha b hb
        exact sym_perturbed_exp_le_zero hr hε0 (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2
  have hbad0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | #(perturbedBadSites r r ρ (n p) (symLowerState r ρ (n p) ξ₀ ℓ).1
        (symLowerState r ρ (n p) ξ₀ ℓ).2 ξ₀) ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos le_rfl).mp hbad_pu
  have hdom : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ¬ crossGrowthPeriodicInf (perturbedLineZeroSet r r) ρ (n p) ξ₀ ⊆
        lineLowerOcc (n p) (symLowerState r ρ (n p) ξ₀ ℓ).1
          (symLowerState r ρ (n p) ξ₀ ℓ).2 ξ₀})
      smallProbFilter (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (hDV0.add hDH0).add hbad0)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun p ↦ ?_)
    have hsub : {ξ₀ : Set (ℤ × ℤ) |
        ¬ crossGrowthPeriodicInf (perturbedLineZeroSet r r) ρ (n p) ξ₀ ⊆
          lineLowerOcc (n p) (symLowerState r ρ (n p) ξ₀ ℓ).1
            (symLowerState r ρ (n p) ξ₀ ℓ).2 ξ₀} ⊆
        ({ξ₀ | symLowerDeltaVertCount r ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0} ∪
         {ξ₀ | symLowerDeltaHorizCount r ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0}) ∪
        {ξ₀ | #(perturbedBadSites r r ρ (n p) (symLowerState r ρ (n p) ξ₀ ℓ).1
          (symLowerState r ρ (n p) ξ₀ ℓ).2 ξ₀) ≠ 0} := by
      intro ξ₀ hnot; by_contra hgood
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hgood
      obtain ⟨⟨hV0, hH0⟩, hB0⟩ := hgood
      obtain ⟨hVf, hHf⟩ := symLowerState_fixed_of_delta_zero hV0 hH0
      exact hnot (crossGrowthPeriodicInf_perturbedLineZeroSet_subset_of_fixed hVf hHf
        (Finset.card_eq_zero.mp hB0))
    exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (measureReal_union_le _ _)).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  have hlb_pos : 0 < (r : ℝ) - 3 / 2 - ε := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hn1 := eventually_one_le_of_rpow_pos_isLittleO hlb_pos hn_lb
  have hα1_le : symLowerAlpha r ε 1 ≤ (r : ℝ) - 3 / 2 - ε := by
    rw [symLowerAlpha_def]; push_cast; linarith
  have hR_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(symLowerState r ρ (n p) ξ₀ ℓ).1 : ℝ≥0∞)) ((r : ℝ) - 3 / 2 - ε) := by
    simpa [symLowerHorizCount_one] using (hHℓ 1).mono_exponent hα1_le
  have hC_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(symLowerState r ρ (n p) ξ₀ ℓ).2 : ℝ≥0∞)) ((r : ℝ) - 3 / 2 - ε) := by
    simpa [symLowerVertCount_one] using (hVℓ 1).mono_exponent hα1_le
  exact periodic_density_tendsto_zero_of_fixed_and_counts hn1 hn_lb hdom hR_pu hC_pu

/-- **`\label{prop-line-perturbed}`**: Removing $(r - 1, s - 1)$ from `lineGrowthZeroSet r s`
for $2 \le s \le r \le \rho$ yields `perturbedLineZeroSet r s` with the same critical power
$\gamma_c = (r - 1) s / r$ (`asymLineGamma r s`). -/
theorem prop_line_perturbed {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s ≤ r) (hrρ : r ≤ ρ) :
    IsCriticalPower (perturbedLineZeroSet r s) ρ (asymLineGamma r s) := by
  rw [isCriticalPower_def]
  have hsub : perturbedLineZeroSet r s ⊆ lineGrowthZeroSet r s := by
    rw [perturbedLineZeroSet_def]; exact Set.sdiff_subset
  refine ⟨?_, ((isCriticalPower_def _ _ _).mp (thm_line hs hsr hrρ)).2.mono_zeroSet
    (isLowerSet_perturbedLineZeroSet r s) hsub⟩
  rcases lt_or_eq_of_le hsr with hlt | rfl
  · rw [isLowerPower_def]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hδ_pos : 0 < (s : ℝ) / (r : ℝ) := div_pos hs_pos hr_pos
    have hδ_lt : (s : ℝ) / (r : ℝ) < asymLineGamma r s := by
      rw [asymLineGamma_eq_sub (by omega)]
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
      have : 2 * ((s : ℝ) / (r : ℝ)) < (s : ℝ) := by
        rw [mul_div_assoc', div_lt_iff₀ hr_pos]; nlinarith
      linarith
    have hge := stochGe_rpow_of_periodic_density_range (by omega : 1 ≤ ρ) hδ_pos hδ_lt
      fun hn_lb hn_ub ↦ lemma_perturbed_asym_lower hs hlt hδ_pos le_rfl hn_lb hn_ub
    refine ⟨asymLineGamma_pos hs hlt, fun ε hε ↦ hge.mono_scale ?_⟩
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)
  · rw [asymLineGamma_self (by omega)]
    have hγ1 : (1 : ℝ) ≤ (s : ℝ) - 1 := by
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    refine isLowerPower_of_sym_periodic_density (by omega : 1 ≤ ρ) hγ1
      fun {ε} hε0 hε1 {n} hn_lb hn_ub ↦ ?_
    have heq : -((s : ℝ) - 1 - 1 / 2 - ε) = -((s : ℝ) - 3 / 2 - ε) := by ring
    rw [heq] at hn_lb
    exact lemma_perturbed_sym_lower hs hε0 hε1 hn_lb hn_ub

/-- Reformulation of `\label{prop-line-perturbed}` assuming `IsSupercriticalCrossRange`. -/
theorem prop_line_perturbed_of_isSupercriticalCrossRange {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s ≤ r)
    (hρ : IsSupercriticalCrossRange (perturbedLineZeroSet r s) ρ) :
    IsCriticalPower (perturbedLineZeroSet r s) ρ (asymLineGamma r s) := by
  have hrρ : r ≤ ρ :=
    ((isSupercriticalCrossRange_perturbedLineZeroSet (by omega) hs).mp hρ).2
  exact prop_line_perturbed hs hsr hrρ

end PerturbedLowerAndMain

end Papers.arxiv_2305_04378
