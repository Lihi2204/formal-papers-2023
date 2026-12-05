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

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.Asymptotics
public import Papers.arxiv_2305_04378.BootstrapLowerCore
public import Papers.arxiv_2305_04378.CrossDynamics
public import Papers.arxiv_2305_04378.PrelimBounds

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Papers.arxiv_2305_04378.ProbBounds
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# General Line-Growth Lower Bounds: Comparison Dynamics and FKG Counting Engine

Deterministic periodic-boundary line-saturation comparison dynamics, FKG decreasing-slice
invariance, and clump-extension expectation bounds supporting Sections 7.2–7.4
under standard Lean axioms.

## Main declarations

- `lineLowerOcc`, `lineLowerVertSat`, `lineLowerHorizSat`,
  `crossGrowthPeriodicInf_lineGrowthZeroSet_subset_of_fixed`.
- Asymmetric two-half-step comparison dynamics (`asymLowerHalfState`, `asymLowerState`,
  `asymLowerHistory`, `asymLowerVertCount`, `asymLowerHorizCount`, `asymLowerDeltaVertCount`,
  `asymLowerDeltaHorizCount`) and symmetric simultaneous dynamics (`symLowerState`,
  `symLowerHistory`, `symLowerVertCount`, `symLowerHorizCount`, `symLowerDeltaVertCount`,
  `symLowerDeltaHorizCount`).
- Neighborhood saturation decomposition and FKG expectation bounds:
  `exists_vert_sat_witness_capped`, `exists_vert_sat_witness_bounded`, `powerUpper_add_natCast`,
  `powerUpper_of_good_lintegral_eta`, `lintegral_new_vert_clumps_le_of_fkg`,
  `lintegral_new_horiz_clumps_le_of_fkg`, `sum_prob_history_mul_le`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`): Sections 7.2–7.3
(lines 2222–2388).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset unitInterval

/-! ### 1. Line-saturation primitives and comparison dynamics -/

section SaturationPrimitives

/-- Occupied configuration in $B_n$ given initial black sites $\xi_0$, blue rows $R$, and
blue columns $C$. -/
def lineLowerOcc (n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪ bpCompBlueSet n R C

theorem lineLowerOcc_def (n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    lineLowerOcc n R C ξ₀ = (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪ bpCompBlueSet n R C := by rfl

theorem lineLowerOcc_mono {n : ℕ} {R₁ R₂ C₁ C₂ : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) (hξ : ξ₀ ⊆ ξ₀') :
    lineLowerOcc n R₁ C₁ ξ₀ ⊆ lineLowerOcc n R₂ C₂ ξ₀' :=
  Set.union_subset_union (Set.inter_subset_inter_left _ hξ) (bpCompBlueSet_mono hR hC)

theorem lineLowerOcc_subset_box (n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    lineLowerOcc n R C ξ₀ ⊆ (latticeBox2D n : Set (ℤ × ℤ)) :=
  Set.union_subset Set.inter_subset_right fun _ hx ↦ (mem_bpCompBlueSet.mp hx).1

theorem lineLowerOcc_swap_image (n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    lineLowerOcc n C R (Prod.swap '' ξ₀) = Prod.swap '' lineLowerOcc n R C ξ₀ := by
  ext x
  simp only [lineLowerOcc_def, Set.mem_union, Set.mem_inter_iff, Set.mem_image,
    Finset.mem_coe, mem_latticeBox2D, mem_bpCompBlueSet]
  constructor
  · rintro (⟨⟨z, hz, rfl⟩, hxB⟩ | ⟨hxB, hxC | hxR⟩)
    · exact ⟨z, Or.inl ⟨hz, ⟨hxB.2, hxB.1⟩⟩, rfl⟩
    · exact ⟨x.swap, Or.inr ⟨⟨hxB.2, hxB.1⟩, Or.inr hxC⟩, Prod.swap_swap x⟩
    · exact ⟨x.swap, Or.inr ⟨⟨hxB.2, hxB.1⟩, Or.inl hxR⟩, Prod.swap_swap x⟩
  · rintro ⟨z, ⟨hz, hzB⟩ | ⟨hzB, hzR | hzC⟩, rfl⟩
    · exact Or.inl ⟨⟨z, hz, rfl⟩, ⟨hzB.2, hzB.1⟩⟩
    · exact Or.inr ⟨⟨hzB.2, hzB.1⟩, Or.inr hzR⟩
    · exact Or.inr ⟨⟨hzB.2, hzB.1⟩, Or.inl hzC⟩

/-- Columns in $[0, n - 1]$ already in $C$ or vertically `thresh`-saturated in
`lineLowerOcc n R C ξ₀`. -/
noncomputable def lineLowerVertSat (thresh ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    Finset ℤ :=
  let _ := Classical.decPred
    (fun c : ℤ ↦ ∃ y ∈ Finset.Ico (0 : ℤ) n,
      thresh ≤ crossPeriodicVertCount ρ n (c, y) (lineLowerOcc n R C ξ₀))
  C ∪ (Finset.Ico (0 : ℤ) n).filter fun c ↦
    ∃ y ∈ Finset.Ico (0 : ℤ) n, thresh ≤ crossPeriodicVertCount ρ n (c, y) (lineLowerOcc n R C ξ₀)

/-- Rows in $[0, n - 1]$ already in $R$ or horizontally `thresh`-saturated in
`lineLowerOcc n R C ξ₀`. -/
noncomputable def lineLowerHorizSat (thresh ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    Finset ℤ :=
  let _ := Classical.decPred
    (fun y : ℤ ↦ ∃ x ∈ Finset.Ico (0 : ℤ) n,
      thresh ≤ crossPeriodicHorizCount ρ n (x, y) (lineLowerOcc n R C ξ₀))
  R ∪ (Finset.Ico (0 : ℤ) n).filter fun y ↦
    ∃ x ∈ Finset.Ico (0 : ℤ) n, thresh ≤ crossPeriodicHorizCount ρ n (x, y) (lineLowerOcc n R C ξ₀)

theorem mem_lineLowerVertSat {thresh ρ n : ℕ} {R C : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)} {c : ℤ} :
    c ∈ lineLowerVertSat thresh ρ n R C ξ₀ ↔
      c ∈ C ∨ (c ∈ Finset.Ico (0 : ℤ) n ∧
        ∃ y ∈ Finset.Ico (0 : ℤ) n,
          thresh ≤ crossPeriodicVertCount ρ n (c, y) (lineLowerOcc n R C ξ₀)) := by
  classical
  simp [lineLowerVertSat]
theorem mem_lineLowerHorizSat {thresh ρ n : ℕ} {R C : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)} {y : ℤ} :
    y ∈ lineLowerHorizSat thresh ρ n R C ξ₀ ↔
      y ∈ R ∨ (y ∈ Finset.Ico (0 : ℤ) n ∧
        ∃ x ∈ Finset.Ico (0 : ℤ) n,
          thresh ≤ crossPeriodicHorizCount ρ n (x, y) (lineLowerOcc n R C ξ₀)) := by
  classical
  simp [lineLowerHorizSat]
theorem subset_lineLowerVertSat (thresh ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    C ⊆ lineLowerVertSat thresh ρ n R C ξ₀ := fun _ hc ↦ mem_lineLowerVertSat.mpr (Or.inl hc)
theorem subset_lineLowerHorizSat (thresh ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    R ⊆ lineLowerHorizSat thresh ρ n R C ξ₀ := fun _ hy ↦ mem_lineLowerHorizSat.mpr (Or.inl hy)
theorem lineLowerVertSat_subset_Ico {thresh ρ n : ℕ} {R C : Finset ℤ}
    (hC : C ⊆ Finset.Ico (0 : ℤ) n) (ξ₀ : Set (ℤ × ℤ)) :
    lineLowerVertSat thresh ρ n R C ξ₀ ⊆ Finset.Ico (0 : ℤ) n := fun _ hc ↦
  (mem_lineLowerVertSat.mp hc).elim (fun h ↦ hC h) (fun h ↦ h.1)
theorem lineLowerHorizSat_subset_Ico {thresh ρ n : ℕ} {R C : Finset ℤ}
    (hR : R ⊆ Finset.Ico (0 : ℤ) n) (ξ₀ : Set (ℤ × ℤ)) :
    lineLowerHorizSat thresh ρ n R C ξ₀ ⊆ Finset.Ico (0 : ℤ) n := fun _ hy ↦
  (mem_lineLowerHorizSat.mp hy).elim (fun h ↦ hR h) (fun h ↦ h.1)
theorem lineLowerVertSat_mono {thresh ρ n : ℕ} {R₁ R₂ C₁ C₂ : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) (hξ : ξ₀ ⊆ ξ₀') :
    lineLowerVertSat thresh ρ n R₁ C₁ ξ₀ ⊆ lineLowerVertSat thresh ρ n R₂ C₂ ξ₀' := by
  intro c hc; rw [mem_lineLowerVertSat] at hc ⊢
  rcases hc with hcC | ⟨hcI, y, hyI, hcnt⟩
  · exact Or.inl (hC hcC)
  · refine Or.inr ⟨hcI, y, hyI, hcnt.trans ?_⟩
    rw [crossPeriodicVertCount_def, crossPeriodicVertCount_def]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (lineLowerOcc_mono hR hC hξ))
      ((crossPeriodicVertNhd ρ n (c, y)).finite_toSet.inter_of_left _)
theorem lineLowerHorizSat_mono {thresh ρ n : ℕ} {R₁ R₂ C₁ C₂ : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) (hξ : ξ₀ ⊆ ξ₀') :
    lineLowerHorizSat thresh ρ n R₁ C₁ ξ₀ ⊆ lineLowerHorizSat thresh ρ n R₂ C₂ ξ₀' := by
  intro y hy; rw [mem_lineLowerHorizSat] at hy ⊢
  rcases hy with hyR | ⟨hyI, x, hxI, hcnt⟩
  · exact Or.inl (hR hyR)
  · refine Or.inr ⟨hyI, x, hxI, hcnt.trans ?_⟩
    rw [crossPeriodicHorizCount_def, crossPeriodicHorizCount_def]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (lineLowerOcc_mono hR hC hξ))
      ((crossPeriodicHorizNhd ρ n (x, y)).finite_toSet.inter_of_left _)
theorem lineLowerVertSat_congr_box {thresh ρ n : ℕ} {R C : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ))) :
    lineLowerVertSat thresh ρ n R C ξ₀ = lineLowerVertSat thresh ρ n R C ξ₀' := by
  ext c; simp only [mem_lineLowerVertSat, lineLowerOcc_def, heq]
theorem lineLowerHorizSat_congr_box {thresh ρ n : ℕ} {R C : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ))) :
    lineLowerHorizSat thresh ρ n R C ξ₀ = lineLowerHorizSat thresh ρ n R C ξ₀' := by
  ext y; simp only [mem_lineLowerHorizSat, lineLowerOcc_def, heq]
theorem lineLowerHorizSat_swap_image (thresh ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    lineLowerHorizSat thresh ρ n C R (Prod.swap '' ξ₀) = lineLowerVertSat thresh ρ n R C ξ₀ := by
  ext c; rw [mem_lineLowerHorizSat, mem_lineLowerVertSat]
  refine or_congr_right (and_congr_right fun _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
  rw [lineLowerOcc_swap_image, show (y, c) = (c, y).swap from rfl,
    ← crossPeriodicVertCount_eq_swap]
theorem lineLowerVertSat_swap_image (thresh ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    lineLowerVertSat thresh ρ n C R (Prod.swap '' ξ₀) = lineLowerHorizSat thresh ρ n R C ξ₀ := by
  have h := lineLowerHorizSat_swap_image thresh ρ n C R (Prod.swap '' ξ₀)
  simpa [Set.image_image] using h.symm

private lemma bpCompBlueSet_swap_image (n : ℕ) (R C : Finset ℤ) :
    bpCompBlueSet n C R = Prod.swap '' bpCompBlueSet n R C := by
  ext z; simp only [mem_bpCompBlueSet, Set.mem_image, mem_latticeBox2D]
  constructor
  · rintro ⟨hzB, hzC | hzR⟩
    · exact ⟨z.swap, ⟨⟨hzB.2, hzB.1⟩, Or.inr hzC⟩, Prod.swap_swap z⟩
    · exact ⟨z.swap, ⟨⟨hzB.2, hzB.1⟩, Or.inl hzR⟩, Prod.swap_swap z⟩
  · rintro ⟨w, ⟨hwB, hwR | hwC⟩, rfl⟩
    · exact ⟨⟨hwB.2, hwB.1⟩, Or.inr hwR⟩
    · exact ⟨⟨hwB.2, hwB.1⟩, Or.inl hwC⟩

/-- FKG decreasing-slice step for `lineLowerVertSat`: keeping $\xi_0$ fixed on a super-set of
blue lines $L = \mathrm{bpCompBlueSet}\ n\ R_{\mathrm{all}}\ C_{\mathrm{all}}$ containing the
newly saturated columns and decreasing $\xi_0$ outside $L$ leaves `lineLowerVertSat` unchanged. -/
private lemma lineLowerVertSat_eq_of_eq_on_blue_of_subset_compl {thresh ρ n : ℕ} (hn : 1 ≤ n)
    {R C R_all C_all : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (hsubC : lineLowerVertSat thresh ρ n R C ξ₀' ⊆ C_all)
    (heqL : ξ₀ ∩ bpCompBlueSet n R_all C_all = ξ₀' ∩ bpCompBlueSet n R_all C_all)
    (hsubLc : ξ₀ ∩ (bpCompBlueSet n R_all C_all)ᶜ ⊆ ξ₀' ∩ (bpCompBlueSet n R_all C_all)ᶜ) :
    lineLowerVertSat thresh ρ n R C ξ₀ = lineLowerVertSat thresh ρ n R C ξ₀' := by
  have hξ_sub : ξ₀ ⊆ ξ₀' := fun x hx ↦ by
    by_cases hxL : x ∈ bpCompBlueSet n R_all C_all
    · exact ((Set.ext_iff.mp heqL x).mp ⟨hx, hxL⟩).1
    · exact (hsubLc ⟨hx, hxL⟩).1
  refine Finset.Subset.antisymm (lineLowerVertSat_mono Subset.rfl Subset.rfl hξ_sub) ?_
  intro c hc'
  have hc_all : c ∈ C_all := hsubC hc'
  rw [mem_lineLowerVertSat] at hc' ⊢
  rcases hc' with hcC | ⟨hcI, y, hyI, hcnt⟩
  · exact Or.inl hcC
  · refine Or.inr ⟨hcI, y, hyI, ?_⟩
    have hcyB : (c, y) ∈ latticeBox2D n :=
      mem_latticeBox2D.mpr ⟨Finset.mem_Ico.mp hcI, Finset.mem_Ico.mp hyI⟩
    have heq_cnt : crossPeriodicVertCount ρ n (c, y) (lineLowerOcc n R C ξ₀) =
        crossPeriodicVertCount ρ n (c, y) (lineLowerOcc n R C ξ₀') := by
      rw [crossPeriodicVertCount_def, crossPeriodicVertCount_def]
      congr 1; ext z
      simp only [Set.mem_inter_iff, Finset.mem_coe, lineLowerOcc_def, Set.mem_union]
      refine and_congr_right fun hzN ↦ or_congr_left (and_congr_left fun _ ↦ ?_)
      have hz := (mem_crossPeriodicVertNhd_iff hn hcyB).mp hzN
      have hzL : z ∈ bpCompBlueSet n R_all C_all :=
        mem_bpCompBlueSet.mpr ⟨hz.1, Or.inr (hz.2.1 ▸ hc_all)⟩
      have hzEq := Set.ext_iff.mp heqL z
      simp only [Set.mem_inter_iff] at hzEq
      exact ⟨fun h ↦ (hzEq.mp ⟨h, hzL⟩).1, fun h ↦ (hzEq.mpr ⟨h, hzL⟩).1⟩
    rwa [heq_cnt]

private lemma lineLowerHorizSat_eq_of_eq_on_blue_of_subset_compl {thresh ρ n : ℕ} (hn : 1 ≤ n)
    {R C R_all C_all : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (hsubR : lineLowerHorizSat thresh ρ n R C ξ₀' ⊆ R_all)
    (heqL : ξ₀ ∩ bpCompBlueSet n R_all C_all = ξ₀' ∩ bpCompBlueSet n R_all C_all)
    (hsubLc : ξ₀ ∩ (bpCompBlueSet n R_all C_all)ᶜ ⊆ ξ₀' ∩ (bpCompBlueSet n R_all C_all)ᶜ) :
    lineLowerHorizSat thresh ρ n R C ξ₀ = lineLowerHorizSat thresh ρ n R C ξ₀' := by
  have hbi : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_bijective
  rw [← lineLowerVertSat_swap_image thresh ρ n R C ξ₀,
    ← lineLowerVertSat_swap_image thresh ρ n R C ξ₀']
  refine lineLowerVertSat_eq_of_eq_on_blue_of_subset_compl hn (R_all := C_all) (C_all := R_all)
    (by rw [lineLowerVertSat_swap_image]; exact hsubR) ?_ ?_
  · have h := congrArg (Set.image Prod.swap) heqL
    simp only [Set.image_inter hbi.injective, ← bpCompBlueSet_swap_image] at h; exact h
  · have h := Set.image_mono (f := Prod.swap) hsubLc
    simp only [Set.image_inter hbi.injective, Set.image_compl_eq hbi,
      ← bpCompBlueSet_swap_image] at h; exact h

/-- When neither `lineLowerVertSat` nor `lineLowerHorizSat` adds a new line, `lineLowerOcc n R C ξ₀`
is inert for periodic line growth `lineGrowthZeroSet r s`, hence dominates
`crossGrowthPeriodicInf`. -/
theorem crossGrowthPeriodicInf_lineGrowthZeroSet_subset_of_fixed {r s ρ n : ℕ}
    {R C : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)}
    (hV : lineLowerVertSat s ρ n R C ξ₀ = C) (hH : lineLowerHorizSat r ρ n R C ξ₀ = R) :
    crossGrowthPeriodicInf (lineGrowthZeroSet r s) ρ n ξ₀ ⊆ lineLowerOcc n R C ξ₀ := by
  have hstep : ∀ t, crossGrowthPeriodic (lineGrowthZeroSet r s) ρ n ξ₀ t ⊆
      lineLowerOcc n R C ξ₀ := by
    intro t; induction t with
    | zero => rw [crossGrowthPeriodic_zero]; exact Set.subset_union_left
    | succ t ih =>
      rw [crossGrowthPeriodic_succ, crossPeriodicStep_def]
      rintro x (⟨hxt, _⟩ | ⟨hxB, hxnotZ⟩)
      · exact ih hxt
      · by_contra hxnotA
        have hxB' : x ∈ latticeBox2D n := Finset.mem_coe.mp hxB
        have hxI := mem_latticeBox2D.mp hxB'
        have hx2R : x.2 ∉ R := fun h ↦ hxnotA (Or.inr (mem_bpCompBlueSet.mpr ⟨hxB', Or.inl h⟩))
        have hx1C : x.1 ∉ C := fun h ↦ hxnotA (Or.inr (mem_bpCompBlueSet.mpr ⟨hxB', Or.inr h⟩))
        have hxnotZ' : (crossPeriodicHorizCount ρ n x
              (crossGrowthPeriodic (lineGrowthZeroSet r s) ρ n ξ₀ t),
            crossPeriodicVertCount ρ n x
              (crossGrowthPeriodic (lineGrowthZeroSet r s) ρ n ξ₀ t)) ∉ lineGrowthZeroSet r s :=
          hxnotZ
        rw [mem_lineGrowthZeroSet, not_and_or, not_lt, not_lt] at hxnotZ'
        rcases hxnotZ' with hhor | hver
        · have hge : r ≤ crossPeriodicHorizCount ρ n (x.1, x.2) (lineLowerOcc n R C ξ₀) := by
            refine hhor.trans ?_
            rw [crossPeriodicHorizCount_def, crossPeriodicHorizCount_def]
            exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
              ((crossPeriodicHorizNhd ρ n x).finite_toSet.inter_of_left _)
          exact hx2R (hH ▸ mem_lineLowerHorizSat.mpr
            (Or.inr ⟨Finset.mem_Ico.mpr hxI.2, x.1, Finset.mem_Ico.mpr hxI.1, hge⟩))
        · have hge : s ≤ crossPeriodicVertCount ρ n (x.1, x.2) (lineLowerOcc n R C ξ₀) := by
            refine hver.trans ?_
            rw [crossPeriodicVertCount_def, crossPeriodicVertCount_def]
            exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
              ((crossPeriodicVertNhd ρ n x).finite_toSet.inter_of_left _)
          exact hx1C (hV ▸ mem_lineLowerVertSat.mpr
            (Or.inr ⟨Finset.mem_Ico.mpr hxI.1, x.2, Finset.mem_Ico.mpr hxI.2, hge⟩))
  intro x hx; obtain ⟨t, hxt⟩ := mem_crossGrowthPeriodicInf.mp hx; exact hstep t hxt

end SaturationPrimitives

/-! ### 2. Asymmetric and symmetric comparison dynamics and clump counts -/

section DynamicsDefinitions

/-- Half-step state `(R, C)` of the asymmetric lower-bound comparison dynamics on $B_n$:
odd half-steps occupy all $s$-saturated vertical lines, even half-steps occupy all $r$-saturated
horizontal lines (`\label{sec-line-asym-lower}`, `lng2.tex:2222-2227`). -/
noncomputable def asymLowerHalfState (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    ℕ → Finset ℤ × Finset ℤ
  | 0 => (∅, ∅)
  | k + 1 =>
    let st := asymLowerHalfState r s ρ n ξ₀ k
    if Even k then (st.1, lineLowerVertSat s ρ n st.1 st.2 ξ₀)
    else (lineLowerHorizSat r ρ n st.1 st.2 ξ₀, st.2)

@[simp] theorem asymLowerHalfState_zero (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    asymLowerHalfState r s ρ n ξ₀ 0 = (∅, ∅) := by rfl

theorem asymLowerHalfState_two_mul_add_one (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerHalfState r s ρ n ξ₀ (2 * ℓ + 1) =
      ((asymLowerHalfState r s ρ n ξ₀ (2 * ℓ)).1,
        lineLowerVertSat s ρ n (asymLowerHalfState r s ρ n ξ₀ (2 * ℓ)).1
          (asymLowerHalfState r s ρ n ξ₀ (2 * ℓ)).2 ξ₀) := by
  simp [asymLowerHalfState]

theorem asymLowerHalfState_two_mul_succ (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerHalfState r s ρ n ξ₀ (2 * (ℓ + 1)) =
      (lineLowerHorizSat r ρ n (asymLowerHalfState r s ρ n ξ₀ (2 * ℓ + 1)).1
          (asymLowerHalfState r s ρ n ξ₀ (2 * ℓ + 1)).2 ξ₀,
        (asymLowerHalfState r s ρ n ξ₀ (2 * ℓ + 1)).2) := by
  have hodd : ¬ Even (2 * ℓ + 1) := by simp
  rw [show 2 * (ℓ + 1) = (2 * ℓ + 1) + 1 by omega, asymLowerHalfState]; simp [hodd]

/-- Full-step state `(R^(ℓ), C^(ℓ))` after $\ell$ rounds of the asymmetric comparison dynamics. -/
noncomputable def asymLowerState (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    Finset ℤ × Finset ℤ :=
  asymLowerHalfState r s ρ n ξ₀ (2 * ℓ)

theorem asymLowerState_def (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerState r s ρ n ξ₀ ℓ = asymLowerHalfState r s ρ n ξ₀ (2 * ℓ) := by rfl

@[simp] theorem asymLowerState_zero (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    asymLowerState r s ρ n ξ₀ 0 = (∅, ∅) := by rfl

theorem asymLowerHalfState_mono_rows (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    Monotone (fun k ↦ (asymLowerHalfState r s ρ n ξ₀ k).1) :=
  monotone_nat_of_le_succ fun k ↦ by
    dsimp only [asymLowerHalfState]; split_ifs
    · exact Subset.rfl
    · exact subset_lineLowerHorizSat _ _ _ _ _ _

theorem asymLowerHalfState_mono_cols (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    Monotone (fun k ↦ (asymLowerHalfState r s ρ n ξ₀ k).2) :=
  monotone_nat_of_le_succ fun k ↦ by
    dsimp only [asymLowerHalfState]; split_ifs
    · exact subset_lineLowerVertSat _ _ _ _ _ _
    · exact Subset.rfl

theorem asymLowerHalfState_subset_Ico (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (k : ℕ) :
    (asymLowerHalfState r s ρ n ξ₀ k).1 ⊆ Finset.Ico (0 : ℤ) n ∧
      (asymLowerHalfState r s ρ n ξ₀ k).2 ⊆ Finset.Ico (0 : ℤ) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only [asymLowerHalfState]; split_ifs
    · exact ⟨ih.1, lineLowerVertSat_subset_Ico ih.2 ξ₀⟩
    · exact ⟨lineLowerHorizSat_subset_Ico ih.1 ξ₀, ih.2⟩

theorem asymLowerHalfState_congr_box {r s ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ))) (k : ℕ) :
    asymLowerHalfState r s ρ n ξ₀ k = asymLowerHalfState r s ρ n ξ₀' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [asymLowerHalfState]; rw [ih]; split_ifs
    · rw [lineLowerVertSat_congr_box heq]
    · rw [lineLowerHorizSat_congr_box heq]

/-- Half-step history up to half-step $k$ of the asymmetric comparison dynamics. -/
noncomputable def asymLowerHistory (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (k : ℕ) :
    Fin (k + 1) → Finset ℤ × Finset ℤ :=
  fun j ↦ asymLowerHalfState r s ρ n ξ₀ j.1

theorem asymLowerHistory_apply (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (k : ℕ) (j : Fin (k + 1)) :
    asymLowerHistory r s ρ n ξ₀ k j = asymLowerHalfState r s ρ n ξ₀ j.1 := by rfl

theorem measurableSet_asymLowerHistory_eq (r s ρ n k : ℕ)
    (h : Fin (k + 1) → Finset ℤ × Finset ℤ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | asymLowerHistory r s ρ n ξ₀ k = h} :=
  measurableSet_of_congr_box fun _ _ heq ↦ by
    have hfun : asymLowerHistory r s ρ n _ k = asymLowerHistory r s ρ n _ k :=
      funext fun j ↦ asymLowerHalfState_congr_box heq j.1
    simp [hfun]

/-- **FKG decreasing-slice property** for `asymLowerHistory`. -/
theorem asymLowerHistory_eq_of_eq_on_blue_of_subset_compl {r s ρ n k : ℕ}
    {h : Fin (k + 1) → Finset ℤ × Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heqL : ξ₀ ∩ bpCompBlueSet n (h (Fin.last k)).1 (h (Fin.last k)).2 =
      ξ₀' ∩ bpCompBlueSet n (h (Fin.last k)).1 (h (Fin.last k)).2)
    (hsubLc : ξ₀ ∩ (bpCompBlueSet n (h (Fin.last k)).1 (h (Fin.last k)).2)ᶜ ⊆
      ξ₀' ∩ (bpCompBlueSet n (h (Fin.last k)).1 (h (Fin.last k)).2)ᶜ)
    (hξ' : asymLowerHistory r s ρ n ξ₀' k = h) :
    asymLowerHistory r s ρ n ξ₀ k = h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ j (S : Set (ℤ × ℤ)), asymLowerHalfState r s ρ 0 S j = (∅, ∅) := fun j S ↦ by
      have hsub := asymLowerHalfState_subset_Ico r s ρ 0 S j; ext <;> simp_all
    rw [← hξ']; funext j; simp [asymLowerHistory, h0]
  · have hst : ∀ j ≤ k, asymLowerHalfState r s ρ n ξ₀ j = asymLowerHalfState r s ρ n ξ₀' j := by
      intro j hj; induction j with
      | zero => rfl
      | succ j ih =>
        have hprev := ih (Nat.le_of_succ_le hj)
        have hR_last : (h (Fin.last k)).1 = (asymLowerHalfState r s ρ n ξ₀' k).1 := by
          rw [← hξ']; rfl
        have hC_last : (h (Fin.last k)).2 = (asymLowerHalfState r s ρ n ξ₀' k).2 := by
          rw [← hξ']; rfl
        dsimp only [asymLowerHalfState]; rw [hprev]; split_ifs with hev
        · have hsubC : lineLowerVertSat s ρ n (asymLowerHalfState r s ρ n ξ₀' j).1
              (asymLowerHalfState r s ρ n ξ₀' j).2 ξ₀' ⊆ (h (Fin.last k)).2 := by
            rw [hC_last]
            have hstep : lineLowerVertSat s ρ n (asymLowerHalfState r s ρ n ξ₀' j).1
                (asymLowerHalfState r s ρ n ξ₀' j).2 ξ₀' =
                (asymLowerHalfState r s ρ n ξ₀' (j + 1)).2 := by simp [asymLowerHalfState, hev]
            rw [hstep]; exact asymLowerHalfState_mono_cols r s ρ n ξ₀' hj
          rw [lineLowerVertSat_eq_of_eq_on_blue_of_subset_compl hn hsubC heqL hsubLc]
        · have hsubR : lineLowerHorizSat r ρ n (asymLowerHalfState r s ρ n ξ₀' j).1
              (asymLowerHalfState r s ρ n ξ₀' j).2 ξ₀' ⊆ (h (Fin.last k)).1 := by
            rw [hR_last]
            have hstep : lineLowerHorizSat r ρ n (asymLowerHalfState r s ρ n ξ₀' j).1
                (asymLowerHalfState r s ρ n ξ₀' j).2 ξ₀' =
                (asymLowerHalfState r s ρ n ξ₀' (j + 1)).1 := by simp [asymLowerHalfState, hev]
            rw [hstep]; exact asymLowerHalfState_mono_rows r s ρ n ξ₀' hj
          rw [lineLowerHorizSat_eq_of_eq_on_blue_of_subset_compl hn hsubR heqL hsubLc]
    rw [← hξ']; funext j; exact hst j.1 (Nat.lt_succ_iff.mp j.2)

/-- Number $V_m^{(\ell)}$ of vertical $3\rho$-clumps of size $m$ after round $\ell$ of the
asymmetric comparison dynamics, with $V_0^{(\ell)} = n$. -/
noncomputable def asymLowerVertCount (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  if m = 0 then n else #(periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ ℓ).2)

/-- Number $H_m^{(\ell)}$ of horizontal $3\rho$-clumps of size $m$ after round $\ell$ of the
asymmetric comparison dynamics, with $H_0^{(\ell)} = n$. -/
noncomputable def asymLowerHorizCount (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  if m = 0 then n else #(periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ ℓ).1)

/-- Number $\Delta V_m^{(\ell)} = V_m^{(\ell)} - V_m^{(\ell - 1)}$ of new vertical $3\rho$-clumps
created at round $\ell$. -/
noncomputable def asymLowerDeltaVertCount (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  asymLowerVertCount r s ρ n ξ₀ ℓ m - asymLowerVertCount r s ρ n ξ₀ (ℓ - 1) m

/-- Number $\Delta H_m^{(\ell)} = H_m^{(\ell)} - H_m^{(\ell - 1)}$ of new horizontal $3\rho$-clumps
created at round $\ell$. -/
noncomputable def asymLowerDeltaHorizCount (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  asymLowerHorizCount r s ρ n ξ₀ ℓ m - asymLowerHorizCount r s ρ n ξ₀ (ℓ - 1) m

theorem asymLowerVertCount_zero_m (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerVertCount r s ρ n ξ₀ ℓ 0 = n := by simp [asymLowerVertCount]
theorem asymLowerHorizCount_zero_m (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerHorizCount r s ρ n ξ₀ ℓ 0 = n := by simp [asymLowerHorizCount]
theorem asymLowerVertCount_pos_m {r s ρ n m : ℕ} (hm : 1 ≤ m) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerVertCount r s ρ n ξ₀ ℓ m =
      #(periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ ℓ).2) := by
  have hm0 : m ≠ 0 := by omega
  simp [asymLowerVertCount, hm0]
theorem asymLowerHorizCount_pos_m {r s ρ n m : ℕ} (hm : 1 ≤ m) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerHorizCount r s ρ n ξ₀ ℓ m =
      #(periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ ℓ).1) := by
  have hm0 : m ≠ 0 := by omega
  simp [asymLowerHorizCount, hm0]
theorem asymLowerVertCount_one (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerVertCount r s ρ n ξ₀ ℓ 1 = #(asymLowerState r s ρ n ξ₀ ℓ).2 := by
  rw [asymLowerVertCount_pos_m le_rfl, asymLowerState_def,
    card_periodicClumpsIn_one (asymLowerHalfState_subset_Ico r s ρ n ξ₀ (2 * ℓ)).2]
theorem asymLowerHorizCount_one (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymLowerHorizCount r s ρ n ξ₀ ℓ 1 = #(asymLowerState r s ρ n ξ₀ ℓ).1 := by
  rw [asymLowerHorizCount_pos_m le_rfl, asymLowerState_def,
    card_periodicClumpsIn_one (asymLowerHalfState_subset_Ico r s ρ n ξ₀ (2 * ℓ)).1]
theorem asymLowerDeltaVertCount_def (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    asymLowerDeltaVertCount r s ρ n ξ₀ ℓ m =
      asymLowerVertCount r s ρ n ξ₀ ℓ m - asymLowerVertCount r s ρ n ξ₀ (ℓ - 1) m := by rfl
theorem asymLowerDeltaHorizCount_def (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    asymLowerDeltaHorizCount r s ρ n ξ₀ ℓ m =
      asymLowerHorizCount r s ρ n ξ₀ ℓ m - asymLowerHorizCount r s ρ n ξ₀ (ℓ - 1) m := by rfl
theorem asymLowerVertCount_mono (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (m : ℕ) :
    Monotone (fun ℓ ↦ asymLowerVertCount r s ρ n ξ₀ ℓ m) := by
  intro ℓ₁ ℓ₂ hle; dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [asymLowerVertCount]
  · rw [asymLowerVertCount_pos_m hm, asymLowerVertCount_pos_m hm]
    exact Finset.card_le_card (periodicClumpsIn_mono
      (asymLowerHalfState_mono_cols r s ρ n ξ₀ (by omega)))

theorem asymLowerHorizCount_mono (r s ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (m : ℕ) :
    Monotone (fun ℓ ↦ asymLowerHorizCount r s ρ n ξ₀ ℓ m) := by
  intro ℓ₁ ℓ₂ hle; dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [asymLowerHorizCount]
  · rw [asymLowerHorizCount_pos_m hm, asymLowerHorizCount_pos_m hm]
    exact Finset.card_le_card (periodicClumpsIn_mono
      (asymLowerHalfState_mono_rows r s ρ n ξ₀ (by omega)))

theorem asymLowerDeltaVertCount_succ_eq_sdiff {r s ρ n m : ℕ} (hm : 1 ≤ m) (ξ₀ : Set (ℤ × ℤ))
    (ℓ : ℕ) :
    asymLowerDeltaVertCount r s ρ n ξ₀ (ℓ + 1) m =
      #(periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ (ℓ + 1)).2 \
        periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ ℓ).2) := by
  have hsub : periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ ℓ).2 ⊆
      periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ (ℓ + 1)).2 :=
    periodicClumpsIn_mono (asymLowerHalfState_mono_cols r s ρ n ξ₀ (by omega))
  rw [asymLowerDeltaVertCount_def, Nat.add_sub_cancel, asymLowerVertCount_pos_m hm,
    asymLowerVertCount_pos_m hm, Finset.card_sdiff_of_subset hsub]

theorem asymLowerDeltaHorizCount_succ_eq_sdiff {r s ρ n m : ℕ} (hm : 1 ≤ m) (ξ₀ : Set (ℤ × ℤ))
    (ℓ : ℕ) :
    asymLowerDeltaHorizCount r s ρ n ξ₀ (ℓ + 1) m =
      #(periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ (ℓ + 1)).1 \
        periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ ℓ).1) := by
  have hsub : periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ ℓ).1 ⊆
      periodicClumpsIn n (3 * ρ) m (asymLowerState r s ρ n ξ₀ (ℓ + 1)).1 :=
    periodicClumpsIn_mono (asymLowerHalfState_mono_rows r s ρ n ξ₀ (by omega))
  rw [asymLowerDeltaHorizCount_def, Nat.add_sub_cancel, asymLowerHorizCount_pos_m hm,
    asymLowerHorizCount_pos_m hm, Finset.card_sdiff_of_subset hsub]

theorem asymLowerState_fixed_of_delta_zero {r s ρ n ℓ : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hV : asymLowerDeltaVertCount r s ρ n ξ₀ (ℓ + 1) 1 = 0)
    (hH : asymLowerDeltaHorizCount r s ρ n ξ₀ (ℓ + 1) 1 = 0) :
    lineLowerVertSat s ρ n (asymLowerState r s ρ n ξ₀ ℓ).1
      (asymLowerState r s ρ n ξ₀ ℓ).2 ξ₀ = (asymLowerState r s ρ n ξ₀ ℓ).2 ∧
    lineLowerHorizSat r ρ n (asymLowerState r s ρ n ξ₀ ℓ).1
      (asymLowerState r s ρ n ξ₀ ℓ).2 ξ₀ = (asymLowerState r s ρ n ξ₀ ℓ).1 := by
  rw [asymLowerDeltaVertCount_def, Nat.add_sub_cancel, asymLowerVertCount_one,
    asymLowerVertCount_one] at hV
  rw [asymLowerDeltaHorizCount_def, Nat.add_sub_cancel, asymLowerHorizCount_one,
    asymLowerHorizCount_one] at hH
  have hCeq : (asymLowerState r s ρ n ξ₀ ℓ).2 = (asymLowerState r s ρ n ξ₀ (ℓ + 1)).2 :=
    Finset.eq_of_subset_of_card_le (asymLowerHalfState_mono_cols r s ρ n ξ₀ (by omega)) (by omega)
  have hReq : (asymLowerState r s ρ n ξ₀ ℓ).1 = (asymLowerState r s ρ n ξ₀ (ℓ + 1)).1 :=
    Finset.eq_of_subset_of_card_le (asymLowerHalfState_mono_rows r s ρ n ξ₀ (by omega)) (by omega)
  have hC1 : (asymLowerState r s ρ n ξ₀ (ℓ + 1)).2 =
      lineLowerVertSat s ρ n (asymLowerState r s ρ n ξ₀ ℓ).1
        (asymLowerState r s ρ n ξ₀ ℓ).2 ξ₀ := by
    rw [asymLowerState_def, asymLowerHalfState_two_mul_succ, asymLowerHalfState_two_mul_add_one]
    rfl
  have hR1 : (asymLowerState r s ρ n ξ₀ (ℓ + 1)).1 =
      lineLowerHorizSat r ρ n (asymLowerState r s ρ n ξ₀ ℓ).1
        (asymLowerState r s ρ n ξ₀ (ℓ + 1)).2 ξ₀ := by
    rw [asymLowerState_def, asymLowerHalfState_two_mul_succ, asymLowerHalfState_two_mul_add_one]
    simp [asymLowerState_def]
  exact ⟨by rw [← hC1, hCeq], by rw [hCeq, ← hR1, hReq]⟩

/-- Simultaneous-step comparison dynamics `(R^(ℓ), C^(ℓ))` for the symmetric case $s = r$
(`\label{sec-line-sym-lower}`, `lng2.tex:2356-2357`). -/
noncomputable def symLowerState (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : ℕ → Finset ℤ × Finset ℤ
  | 0 => (∅, ∅)
  | ℓ + 1 =>
    let st := symLowerState r ρ n ξ₀ ℓ
    (lineLowerHorizSat r ρ n st.1 st.2 ξ₀, lineLowerVertSat r ρ n st.1 st.2 ξ₀)

@[simp] theorem symLowerState_zero (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    symLowerState r ρ n ξ₀ 0 = (∅, ∅) := by rfl

theorem symLowerState_succ (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    symLowerState r ρ n ξ₀ (ℓ + 1) =
      (lineLowerHorizSat r ρ n (symLowerState r ρ n ξ₀ ℓ).1 (symLowerState r ρ n ξ₀ ℓ).2 ξ₀,
        lineLowerVertSat r ρ n (symLowerState r ρ n ξ₀ ℓ).1 (symLowerState r ρ n ξ₀ ℓ).2 ξ₀) := by
  rfl

theorem symLowerState_mono_rows (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    Monotone (fun ℓ ↦ (symLowerState r ρ n ξ₀ ℓ).1) :=
  monotone_nat_of_le_succ fun _ ↦ subset_lineLowerHorizSat _ _ _ _ _ _

theorem symLowerState_mono_cols (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    Monotone (fun ℓ ↦ (symLowerState r ρ n ξ₀ ℓ).2) :=
  monotone_nat_of_le_succ fun _ ↦ subset_lineLowerVertSat _ _ _ _ _ _

theorem symLowerState_subset_Ico (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    (symLowerState r ρ n ξ₀ ℓ).1 ⊆ Finset.Ico (0 : ℤ) n ∧
      (symLowerState r ρ n ξ₀ ℓ).2 ⊆ Finset.Ico (0 : ℤ) n := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => exact ⟨lineLowerHorizSat_subset_Ico ih.1 ξ₀, lineLowerVertSat_subset_Ico ih.2 ξ₀⟩

theorem symLowerState_congr_box {r ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ))) (ℓ : ℕ) :
    symLowerState r ρ n ξ₀ ℓ = symLowerState r ρ n ξ₀' ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [symLowerState_succ, symLowerState_succ, ih, lineLowerHorizSat_congr_box heq,
      lineLowerVertSat_congr_box heq]

theorem symLowerState_swap_image (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    symLowerState r ρ n (Prod.swap '' ξ₀) ℓ = (symLowerState r ρ n ξ₀ ℓ).swap := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [symLowerState_succ, ih, Prod.fst_swap, Prod.snd_swap,
      lineLowerHorizSat_swap_image, lineLowerVertSat_swap_image]; rfl

/-- Full round-by-round history of the symmetric comparison dynamics up to round $\ell$. -/
noncomputable def symLowerHistory (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    Fin (ℓ + 1) → Finset ℤ × Finset ℤ := fun j ↦ symLowerState r ρ n ξ₀ j.1

theorem symLowerHistory_apply (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) (j : Fin (ℓ + 1)) :
    symLowerHistory r ρ n ξ₀ ℓ j = symLowerState r ρ n ξ₀ j.1 := by rfl

theorem measurableSet_symLowerHistory_eq (r ρ n ℓ : ℕ) (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | symLowerHistory r ρ n ξ₀ ℓ = h} :=
  measurableSet_of_congr_box fun _ _ heq ↦ by
    have hfun : symLowerHistory r ρ n _ ℓ = symLowerHistory r ρ n _ ℓ :=
      funext fun j ↦ symLowerState_congr_box heq j.1
    simp [hfun]

/-- **FKG decreasing-slice property** for `symLowerHistory`. -/
theorem symLowerHistory_eq_of_eq_on_blue_of_subset_compl {r ρ n ℓ : ℕ}
    {h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heqL : ξ₀ ∩ bpCompBlueSet n (h (Fin.last ℓ)).1 (h (Fin.last ℓ)).2 =
      ξ₀' ∩ bpCompBlueSet n (h (Fin.last ℓ)).1 (h (Fin.last ℓ)).2)
    (hsubLc : ξ₀ ∩ (bpCompBlueSet n (h (Fin.last ℓ)).1 (h (Fin.last ℓ)).2)ᶜ ⊆
      ξ₀' ∩ (bpCompBlueSet n (h (Fin.last ℓ)).1 (h (Fin.last ℓ)).2)ᶜ)
    (hξ' : symLowerHistory r ρ n ξ₀' ℓ = h) :
    symLowerHistory r ρ n ξ₀ ℓ = h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ j (S : Set (ℤ × ℤ)), symLowerState r ρ 0 S j = (∅, ∅) := fun j S ↦ by
      have hsub := symLowerState_subset_Ico r ρ 0 S j; ext <;> simp_all
    rw [← hξ']; funext j; simp [symLowerHistory, h0]
  · have hst : ∀ j ≤ ℓ, symLowerState r ρ n ξ₀ j = symLowerState r ρ n ξ₀' j := by
      intro j hj; induction j with
      | zero => rfl
      | succ j ih =>
        have hprev := ih (Nat.le_of_succ_le hj)
        have hR_last : (h (Fin.last ℓ)).1 = (symLowerState r ρ n ξ₀' ℓ).1 := by rw [← hξ']; rfl
        have hC_last : (h (Fin.last ℓ)).2 = (symLowerState r ρ n ξ₀' ℓ).2 := by rw [← hξ']; rfl
        have hsubR : lineLowerHorizSat r ρ n (symLowerState r ρ n ξ₀' j).1
            (symLowerState r ρ n ξ₀' j).2 ξ₀' ⊆ (h (Fin.last ℓ)).1 := by
          rw [hR_last]; exact symLowerState_mono_rows r ρ n ξ₀' hj
        have hsubC : lineLowerVertSat r ρ n (symLowerState r ρ n ξ₀' j).1
            (symLowerState r ρ n ξ₀' j).2 ξ₀' ⊆ (h (Fin.last ℓ)).2 := by
          rw [hC_last]; exact symLowerState_mono_cols r ρ n ξ₀' hj
        rw [symLowerState_succ, symLowerState_succ, hprev,
          lineLowerHorizSat_eq_of_eq_on_blue_of_subset_compl hn hsubR heqL hsubLc,
          lineLowerVertSat_eq_of_eq_on_blue_of_subset_compl hn hsubC heqL hsubLc]
    rw [← hξ']; funext j; exact hst j.1 (Nat.lt_succ_iff.mp j.2)

/-- Vertical $3\rho$-clump count $V_m^{(\ell)}$ in the symmetric comparison dynamics. -/
noncomputable def symLowerVertCount (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  if m = 0 then n else #(periodicClumpsIn n (3 * ρ) m (symLowerState r ρ n ξ₀ ℓ).2)

/-- Horizontal $3\rho$-clump count $H_m^{(\ell)}$ in the symmetric comparison dynamics. -/
noncomputable def symLowerHorizCount (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  if m = 0 then n else #(periodicClumpsIn n (3 * ρ) m (symLowerState r ρ n ξ₀ ℓ).1)

/-- New vertical $3\rho$-clump count $\Delta V_m^{(\ell)}$ in the symmetric comparison dynamics. -/
noncomputable def symLowerDeltaVertCount (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  symLowerVertCount r ρ n ξ₀ ℓ m - symLowerVertCount r ρ n ξ₀ (ℓ - 1) m

/-- New horizontal $3\rho$-clump count $\Delta H_m^{(\ell)}$ in the symmetric comparison dynamics.
-/
noncomputable def symLowerDeltaHorizCount (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  symLowerHorizCount r ρ n ξ₀ ℓ m - symLowerHorizCount r ρ n ξ₀ (ℓ - 1) m

theorem symLowerVertCount_zero_m (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    symLowerVertCount r ρ n ξ₀ ℓ 0 = n := by simp [symLowerVertCount]
theorem symLowerHorizCount_zero_m (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    symLowerHorizCount r ρ n ξ₀ ℓ 0 = n := by simp [symLowerHorizCount]
theorem symLowerVertCount_pos_m {r ρ n m : ℕ} (hm : 1 ≤ m) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    symLowerVertCount r ρ n ξ₀ ℓ m =
      #(periodicClumpsIn n (3 * ρ) m (symLowerState r ρ n ξ₀ ℓ).2) := by
  have hm0 : m ≠ 0 := by omega
  simp [symLowerVertCount, hm0]
theorem symLowerHorizCount_pos_m {r ρ n m : ℕ} (hm : 1 ≤ m) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    symLowerHorizCount r ρ n ξ₀ ℓ m =
      #(periodicClumpsIn n (3 * ρ) m (symLowerState r ρ n ξ₀ ℓ).1) := by
  have hm0 : m ≠ 0 := by omega
  simp [symLowerHorizCount, hm0]
theorem symLowerVertCount_one (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    symLowerVertCount r ρ n ξ₀ ℓ 1 = #(symLowerState r ρ n ξ₀ ℓ).2 := by
  rw [symLowerVertCount_pos_m le_rfl,
    card_periodicClumpsIn_one (symLowerState_subset_Ico r ρ n ξ₀ ℓ).2]
theorem symLowerHorizCount_one (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    symLowerHorizCount r ρ n ξ₀ ℓ 1 = #(symLowerState r ρ n ξ₀ ℓ).1 := by
  rw [symLowerHorizCount_pos_m le_rfl,
    card_periodicClumpsIn_one (symLowerState_subset_Ico r ρ n ξ₀ ℓ).1]
theorem symLowerDeltaVertCount_def (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    symLowerDeltaVertCount r ρ n ξ₀ ℓ m =
      symLowerVertCount r ρ n ξ₀ ℓ m - symLowerVertCount r ρ n ξ₀ (ℓ - 1) m := by rfl
theorem symLowerDeltaHorizCount_def (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    symLowerDeltaHorizCount r ρ n ξ₀ ℓ m =
      symLowerHorizCount r ρ n ξ₀ ℓ m - symLowerHorizCount r ρ n ξ₀ (ℓ - 1) m := by rfl
theorem symLowerHorizCount_swap_image (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    symLowerHorizCount r ρ n (Prod.swap '' ξ₀) ℓ m = symLowerVertCount r ρ n ξ₀ ℓ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [symLowerHorizCount, symLowerVertCount]
  · rw [symLowerHorizCount_pos_m hm, symLowerVertCount_pos_m hm, symLowerState_swap_image]; rfl
theorem symLowerDeltaHorizCount_swap_image (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    symLowerDeltaHorizCount r ρ n (Prod.swap '' ξ₀) ℓ m = symLowerDeltaVertCount r ρ n ξ₀ ℓ m := by
  simp only [symLowerDeltaHorizCount_def, symLowerDeltaVertCount_def,
    symLowerHorizCount_swap_image]
theorem symLowerVertCount_mono (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (m : ℕ) :
    Monotone (fun ℓ ↦ symLowerVertCount r ρ n ξ₀ ℓ m) := by
  intro ℓ₁ ℓ₂ hle; dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [symLowerVertCount]
  · rw [symLowerVertCount_pos_m hm, symLowerVertCount_pos_m hm]
    exact Finset.card_le_card (periodicClumpsIn_mono (symLowerState_mono_cols r ρ n ξ₀ hle))
theorem symLowerDeltaVertCount_succ_eq_sdiff {r ρ n m : ℕ} (hm : 1 ≤ m) (ξ₀ : Set (ℤ × ℤ))
    (ℓ : ℕ) :
    symLowerDeltaVertCount r ρ n ξ₀ (ℓ + 1) m =
      #(periodicClumpsIn n (3 * ρ) m (symLowerState r ρ n ξ₀ (ℓ + 1)).2 \
        periodicClumpsIn n (3 * ρ) m (symLowerState r ρ n ξ₀ ℓ).2) := by
  have hsub : periodicClumpsIn n (3 * ρ) m (symLowerState r ρ n ξ₀ ℓ).2 ⊆
      periodicClumpsIn n (3 * ρ) m (symLowerState r ρ n ξ₀ (ℓ + 1)).2 :=
    periodicClumpsIn_mono (symLowerState_mono_cols r ρ n ξ₀ (Nat.le_succ ℓ))
  rw [symLowerDeltaVertCount_def, Nat.add_sub_cancel, symLowerVertCount_pos_m hm,
    symLowerVertCount_pos_m hm, Finset.card_sdiff_of_subset hsub]

theorem symLowerState_fixed_of_delta_zero {r ρ n ℓ : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hV : symLowerDeltaVertCount r ρ n ξ₀ (ℓ + 1) 1 = 0)
    (hH : symLowerDeltaHorizCount r ρ n ξ₀ (ℓ + 1) 1 = 0) :
    lineLowerVertSat r ρ n (symLowerState r ρ n ξ₀ ℓ).1
      (symLowerState r ρ n ξ₀ ℓ).2 ξ₀ = (symLowerState r ρ n ξ₀ ℓ).2 ∧
    lineLowerHorizSat r ρ n (symLowerState r ρ n ξ₀ ℓ).1
      (symLowerState r ρ n ξ₀ ℓ).2 ξ₀ = (symLowerState r ρ n ξ₀ ℓ).1 := by
  rw [symLowerDeltaVertCount_def, Nat.add_sub_cancel, symLowerVertCount_one,
    symLowerVertCount_one] at hV
  rw [symLowerDeltaHorizCount_def, Nat.add_sub_cancel, symLowerHorizCount_one,
    symLowerHorizCount_one] at hH
  have hCsub : (symLowerState r ρ n ξ₀ ℓ).2 ⊆ (symLowerState r ρ n ξ₀ (ℓ + 1)).2 :=
    symLowerState_mono_cols r ρ n ξ₀ (Nat.le_succ ℓ)
  have hRsub : (symLowerState r ρ n ξ₀ ℓ).1 ⊆ (symLowerState r ρ n ξ₀ (ℓ + 1)).1 :=
    symLowerState_mono_rows r ρ n ξ₀ (Nat.le_succ ℓ)
  exact ⟨(Finset.eq_of_subset_of_card_le hCsub (by omega)).symm,
    (Finset.eq_of_subset_of_card_le hRsub (by omega)).symm⟩

end DynamicsDefinitions

/-! ### 3. Neighborhood saturation decomposition and `PowerUpper` helpers -/

section SaturationDecomposition

/-- Any subset of `periodicBall n ρ y` has diameter at most $3\rho$, hence forms a periodic
$3\rho$-clump of its cardinality. -/
theorem isPeriodicClump_of_subset_periodicBall {n ρ : ℕ} (hn : 1 ≤ n) {y : ℤ} {A : Finset ℤ}
    (hA : A ⊆ periodicBall n ρ y) : IsPeriodicClump n (3 * ρ) #A A := by
  rw [isPeriodicClump_def]
  refine ⟨fun u hu ↦ Finset.mem_Ico.mpr (mem_periodicBall.mp (hA hu)).1, rfl, fun u hu v hv ↦ ?_⟩
  have hu' := (mem_periodicBall.mp (hA hu)).2
  have hv' := (mem_periodicBall.mp (hA hv)).2
  calc
    periodicDist n u v ≤ periodicDist n u y + periodicDist n y v := periodicDist_triangle hn u y v
    _ = periodicDist n u y + periodicDist n v y := by rw [periodicDist_symm n y v]
    _ ≤ ρ + ρ := Nat.add_le_add hu' hv'
    _ ≤ 3 * ρ := by omega

/-- Vertical saturation witness decomposition for a newly saturated column $c \notin C$:
yields a center $y \in [0, n - 1]$ and helping clump $A \subseteq R \cap \mathrm{ball}_\rho(y)$
with size $a \le \mathrm{thresh}$ and at least $\mathrm{thresh} - a$ black sites on column $c$ in
$\mathrm{ball}_\rho(y) \setminus R$. When $c$ was not saturated under $R_{\mathrm{prev}} \subseteq
R$, $A$ is nonempty and not contained in $R_{\mathrm{prev}}$. -/
theorem exists_vert_sat_witness_capped {thresh ρ n : ℕ} (hn : 1 ≤ n) {R R_prev C : Finset ℤ}
    {ξ₀ : Set (ℤ × ℤ)} {c : ℤ} (hc : c ∈ lineLowerVertSat thresh ρ n R C ξ₀ \ C) :
    ∃ y ∈ Finset.Ico (0 : ℤ) n, ∃ A ⊆ (periodicBall n ρ y).filter (· ∈ R),
      #A ≤ thresh ∧
      (R_prev ⊆ R → c ∉ lineLowerVertSat thresh ρ n R_prev C ξ₀ → 1 ≤ #A ∧ ¬ A ⊆ R_prev) ∧
      ∃ K ⊆ periodicBall n ρ y \ R, #K = thresh - #A ∧ ∀ y' ∈ K, (c, y') ∈ ξ₀ := by
  classical
  rw [Finset.mem_sdiff, mem_lineLowerVertSat] at hc
  obtain ⟨hcC | ⟨hcI, y, hyI, hcnt⟩, hcnotC⟩ := hc
  · exact absurd hcC hcnotC
  have hcyB : (c, y) ∈ latticeBox2D n :=
    mem_latticeBox2D.mpr ⟨Finset.mem_Ico.mp hcI, Finset.mem_Ico.mp hyI⟩
  let UR : Finset ℤ := (periodicBall n ρ y).filter (· ∈ R)
  let Ublk : Finset ℤ := (periodicBall n ρ y \ R).filter (fun y' ↦ (c, y') ∈ ξ₀)
  have hcnt_le : crossPeriodicVertCount ρ n (c, y) (lineLowerOcc n R C ξ₀) ≤ #UR + #Ublk := by
    rw [crossPeriodicVertCount_def]
    have hsub : ((crossPeriodicVertNhd ρ n (c, y) : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀) ⊆
        (((UR ∪ Ublk).image fun y' ↦ (c, y') : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      rintro ⟨x', y'⟩ ⟨hzN, hzOcc⟩
      have hz := (mem_crossPeriodicVertNhd_iff hn hcyB).mp hzN
      have hx' : x' = c := hz.2.1; subst hx'
      have hy'ball : y' ∈ periodicBall n ρ y :=
        mem_periodicBall.mpr ⟨(mem_latticeBox2D.mp hz.1).2, hz.2.2⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨y', Finset.mem_union.mpr ?_, rfl⟩
      by_cases hy'R : y' ∈ R
      · exact Or.inl (Finset.mem_filter.mpr ⟨hy'ball, hy'R⟩)
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy'ball, hy'R⟩, ?_⟩)
        rcases hzOcc with ⟨hξ, _⟩ | hblue
        · exact hξ
        · rcases (mem_bpCompBlueSet.mp hblue).2 with hR | hC
          · exact absurd hR hy'R
          · exact absurd hC hcnotC
    exact ((Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
      (Set.ncard_coe_finset _)).trans (Finset.card_image_le.trans (Finset.card_union_le _ _))
  have hsum : thresh ≤ #UR + #Ublk := hcnt.trans hcnt_le
  have hUR_not_sub : R_prev ⊆ R → c ∉ lineLowerVertSat thresh ρ n R_prev C ξ₀ → ¬ UR ⊆ R_prev := by
    intro hRp hnot hsub; apply hnot; rw [mem_lineLowerVertSat]
    refine Or.inr ⟨hcI, y, hyI, ?_⟩
    have heq_set : ((crossPeriodicVertNhd ρ n (c, y) : Set (ℤ × ℤ)) ∩ lineLowerOcc n R_prev C ξ₀) =
        ((crossPeriodicVertNhd ρ n (c, y) : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C ξ₀) := by
      ext z; simp only [Set.mem_inter_iff, Finset.mem_coe]
      refine and_congr_right fun hzN ↦ ?_
      have hz := (mem_crossPeriodicVertNhd_iff hn hcyB).mp hzN
      refine ⟨fun h ↦ lineLowerOcc_mono hRp Subset.rfl Subset.rfl h, fun h ↦ ?_⟩
      rcases h with hξ | hblue
      · exact Or.inl hξ
      · rcases (mem_bpCompBlueSet.mp hblue).2 with hzR | hzC
        · have hzUR : z.2 ∈ UR := Finset.mem_filter.mpr
            ⟨mem_periodicBall.mpr ⟨(mem_latticeBox2D.mp hz.1).2, hz.2.2⟩, hzR⟩
          exact Or.inr (mem_bpCompBlueSet.mpr ⟨hz.1, Or.inl (hsub hzUR)⟩)
        · exact Or.inr (mem_bpCompBlueSet.mpr ⟨hz.1, Or.inr hzC⟩)
    rw [crossPeriodicVertCount_def, heq_set, ← crossPeriodicVertCount_def]; exact hcnt
  by_cases hUR_le : #UR ≤ thresh
  · obtain ⟨K, hKU, hKcard⟩ := Finset.exists_subset_card_eq (show thresh - #UR ≤ #Ublk by omega)
    refine ⟨y, hyI, UR, Subset.rfl, hUR_le, fun hRp hnot ↦ ?_, K,
      hKU.trans (Finset.filter_subset _ _), hKcard, fun y' hy' ↦ (Finset.mem_filter.mp (hKU hy')).2⟩
    have hns := hUR_not_sub hRp hnot
    obtain ⟨u, huUR, _⟩ := Finset.not_subset.mp hns
    exact ⟨Finset.card_pos.mpr ⟨u, huUR⟩, hns⟩
  · have hthresh_le : thresh ≤ #UR := by omega
    by_cases hcase : R_prev ⊆ R ∧ c ∉ lineLowerVertSat thresh ρ n R_prev C ξ₀
    · have hns := hUR_not_sub hcase.1 hcase.2
      obtain ⟨y₀, hy₀UR, hy₀Rp⟩ := Finset.not_subset.mp hns
      have hthresh_pos : 1 ≤ thresh := by
        by_contra h0
        have ht0 : thresh = 0 := by omega
        subst ht0
        exact hcase.2 (mem_lineLowerVertSat.mpr (Or.inr ⟨hcI, y, hyI, Nat.zero_le _⟩))
      have hcard_er : thresh - 1 ≤ #(UR.erase y₀) := by
        rw [Finset.card_erase_of_mem hy₀UR]; omega
      obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hcard_er
      let A := insert y₀ A₀
      have hy₀_not : y₀ ∉ A₀ := fun h ↦ (Finset.mem_erase.mp (hA₀sub h)).1 rfl
      have hA_card : #A = thresh := by rw [Finset.card_insert_of_notMem hy₀_not, hA₀card]; omega
      have hA_sub : A ⊆ UR := Finset.insert_subset hy₀UR (hA₀sub.trans (Finset.erase_subset _ _))
      refine ⟨y, hyI, A, hA_sub, hA_card.le, fun _ _ ↦ ⟨by omega, fun hsub ↦
        hy₀Rp (hsub (Finset.mem_insert_self y₀ A₀))⟩, ∅, Finset.empty_subset _, by simp [hA_card],
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hthresh_le
      refine ⟨y, hyI, A, hAsub, hAcard.le, fun hRp hnot ↦ absurd ⟨hRp, hnot⟩ hcase,
        ∅, Finset.empty_subset _, by simp [hAcard], fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Variant of `exists_vert_sat_witness_capped` when `R` has no `(a_max + 1)`-clumps (giving
`#A ≤ a_max` directly). -/
theorem exists_vert_sat_witness_bounded {thresh ρ n a_max : ℕ} (hn : 1 ≤ n)
    {R R_prev C : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)} {c : ℤ}
    (hno : periodicClumpsIn n (3 * ρ) (a_max + 1) R = ∅)
    (hc : c ∈ lineLowerVertSat thresh ρ n R C ξ₀ \ C) :
    ∃ y ∈ Finset.Ico (0 : ℤ) n, ∃ A ⊆ (periodicBall n ρ y).filter (· ∈ R),
      #A ≤ a_max ∧
      (R_prev ⊆ R → c ∉ lineLowerVertSat thresh ρ n R_prev C ξ₀ → 1 ≤ #A ∧ ¬ A ⊆ R_prev) ∧
      ∃ K ⊆ periodicBall n ρ y \ R, #K = thresh - #A ∧ ∀ y' ∈ K, (c, y') ∈ ξ₀ := by
  obtain ⟨y, hyI, A, hAsub, _, hnew, K, hKsub, hKcard, hKξ⟩ :=
    exists_vert_sat_witness_capped (R_prev := R_prev) hn hc
  have hA_le : #A ≤ a_max := by
    by_contra hgt
    obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (show a_max + 1 ≤ #A by omega)
    have hB_clump : B ∈ periodicClumpsIn n (3 * ρ) (a_max + 1) R := by
      rw [mem_periodicClumpsIn]
      refine ⟨fun u hu ↦ (Finset.mem_filter.mp (hAsub (hBA hu))).2, ?_⟩
      simpa [hBcard] using isPeriodicClump_of_subset_periodicBall hn
        (hBA.trans (hAsub.trans (Finset.filter_subset _ _)))
    rw [hno] at hB_clump; exact Finset.notMem_empty _ hB_clump
  exact ⟨y, hyI, A, hAsub, hA_le, hnew, K, hKsub, hKcard, hKξ⟩

/-- Addition closure of `PowerUpper` for `ℕ`-valued random variable families. -/
theorem powerUpper_add_natCast {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {N₁ N₂ : ∀ p, Ω p → ℕ} {α : ℝ}
    (h₁ : PowerUpper μ (fun p ω ↦ (N₁ p ω : ℝ≥0∞)) α)
    (h₂ : PowerUpper μ (fun p ω ↦ (N₂ p ω : ℝ≥0∞)) α) :
    PowerUpper μ (fun p ω ↦ ((N₁ p ω + N₂ p ω : ℕ) : ℝ≥0∞)) α := by
  rw [powerUpper_def] at h₁ h₂ ⊢
  intro ε hε
  have hsum : Tendsto (fun p ↦
      (μ p).real {ω | ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) ≤ (N₁ p ω : ℝ≥0∞)} +
      (μ p).real {ω | ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) ≤ (N₂ p ω : ℝ≥0∞)})
      smallProbFilter (nhds 0) := by
    simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp
  have hsub : {ω | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ ((N₁ p ω + N₂ p ω : ℕ) : ℝ≥0∞)} ⊆
      {ω | ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) ≤ (N₁ p ω : ℝ≥0∞)} ∪
      {ω | ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) ≤ (N₂ p ω : ℝ≥0∞)} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h1 : (N₁ p ω : ℝ) < (ε / 2) * (p : ℝ) ^ (-α) := by
      have := hnot.1
      rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _)]
        at this
    have h2 : (N₂ p ω : ℝ) < (ε / 2) * (p : ℝ) ^ (-α) := by
      have := hnot.2
      rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _)]
        at this
    have h3 : ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ ENNReal.ofReal ((N₁ p ω + N₂ p ω : ℕ) : ℝ) := by
      rwa [ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h3; push_cast at h3; linarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (measureReal_union_le _ _)

/-- **Good-event $\eta$-Markov criterion for `PowerUpper`**: if for every $\eta \in (0, 1]$ there
is a measurable high-probability event $G_\eta(p)$ on which the truncated expectation is at most
$C \, \eta \, p^{-\alpha}$ (with $C$ independent of $\eta$ and $p$), then $N \le_{\mathrm{p}}
\alpha$. -/
theorem powerUpper_of_good_lintegral_eta {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {N : ∀ p, Ω p → ℕ} {α C : ℝ} (hC : 0 ≤ C)
    (hgood : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ G : ∀ p, Set (Ω p),
        (∀ᶠ p in smallProbFilter, MeasurableSet (G p)) ∧
        WithHighProb μ G ∧
        (∀ᶠ p in smallProbFilter,
          AEMeasurable ((G p).indicator fun ω ↦ (N p ω : ℝ≥0∞)) (μ p)) ∧
        (∀ᶠ p in smallProbFilter,
          ∫⁻ ω, (G p).indicator (fun ω ↦ (N p ω : ℝ≥0∞)) ω ∂(μ p) ≤
            ENNReal.ofReal (C * η * (p : ℝ) ^ (-α)))) :
    PowerUpper μ (fun p ω ↦ (N p ω : ℝ≥0∞)) α := by
  rw [powerUpper_def]; intro ε hε; rw [Metric.tendsto_nhds]; intro δ hδ
  let η : ℝ := min 1 (δ * ε / (2 * (C + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (mul_pos hδ hε) (by linarith))
  have hCη_lt : C * η / ε < δ / 2 := by
    have hη_le : η ≤ δ * ε / (2 * (C + 1)) := min_le_right _ _
    have h1 : C * η ≤ C * (δ * ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hη_le hC
    have h2 : C * (δ * ε / (2 * (C + 1))) < (C + 1) * (δ * ε / (2 * (C + 1))) := by
      nlinarith [div_pos (mul_pos hδ hε) (show 0 < 2 * (C + 1) by linarith)]
    have h3 : (C + 1) * (δ * ε / (2 * (C + 1))) = δ * ε / 2 := by field_simp
    rw [div_lt_iff₀ hε]; linarith
  obtain ⟨G, hmG, hwhpG, hmeas, hlint⟩ := hgood η hη_pos (min_le_left _ _)
  have hGc := ((withHighProb_iff_tendsto_compl_zero hmG).mp hwhpG).eventually
    (gt_mem_nhds (half_pos hδ))
  filter_upwards [eventually_pos_smallProbFilter, hGc, hmeas, hlint] with p hp hGc_lt hmp hlp
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  let Y : Ω p → ℝ≥0∞ := (G p).indicator fun ω ↦ (N p ω : ℝ≥0∞)
  have hsub : {ω | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ (N p ω : ℝ≥0∞)} ⊆
      (G p)ᶜ ∪ {ω | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ Y ω} := fun ω hω ↦ by
    by_cases hG : ω ∈ G p
    · exact Or.inr (by simpa [Y, Set.indicator_of_mem hG] using hω)
    · exact Or.inl hG
  have hmarkov : (μ p).real {ω | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ Y ω} ≤ C * η / ε := by
    have hεp : 0 < ε * (p : ℝ) ^ (-α) := mul_pos hε (Real.rpow_pos_of_pos hp (-α))
    have hm := mul_meas_ge_le_lintegral₀ hmp (ENNReal.ofReal (ε * (p : ℝ) ^ (-α)))
    have hle_div : (μ p) {ω | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ Y ω} ≤
        ENNReal.ofReal (C * η * (p : ℝ) ^ (-α)) / ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) := by
      refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hεp).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
      rw [mul_comm]; exact hm.trans hlp
    have hreal := ENNReal.toReal_mono
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hεp).ne') hle_div
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hεp.le]
      at hreal
    have hcancel : C * η * (p : ℝ) ^ (-α) / (ε * (p : ℝ) ^ (-α)) = C * η / ε := by
      have hpne : (p : ℝ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hp (-α)).ne'
      field_simp
    rwa [hcancel] at hreal
  exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (measureReal_union_le _ _)).trans_lt (by linarith)

end SaturationDecomposition

/-! ### 4. Master FKG clump-extension expectation bounds -/

section MasterFKGEngine

/-- Number of periodic $D$-clumps $S \subseteq [0, n - 1]$ of size $m$ whose intersection with
$C$ has size $b < m$ is bounded by $(2 D + 1)^m \cdot \mathrm{baseCount}$. -/
private lemma card_cand_clumps_with_inter_card_le {n D m b : ℕ}
    [DecidablePred (IsPeriodicClump n D m)] (hbm : b < m) {C : Finset ℤ} :
    #(((Finset.Ico (0 : ℤ) n).powersetCard m).filter fun S ↦
      IsPeriodicClump n D m S ∧ #(S ∩ C) = b) ≤
      (2 * D + 1) ^ m * (if b = 0 then n else #(periodicClumpsIn n D b C)) := by
  classical
  let T := ((Finset.Ico (0 : ℤ) n).powersetCard m).filter fun S ↦
    IsPeriodicClump n D m S ∧ #(S ∩ C) = b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [↓reduceIte]
    have hsub : T ⊆ (Finset.Ico (0 : ℤ) n).biUnion fun c₀ ↦
        (periodicBall n D c₀).powersetCard m := by
      intro S hS; obtain ⟨_, hclump, _⟩ := Finset.mem_filter.mp hS
      rw [isPeriodicClump_def] at hclump
      obtain ⟨c₀, hc₀S⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      exact Finset.mem_biUnion.mpr ⟨c₀, hclump.1 hc₀S, Finset.mem_powersetCard.mpr ⟨fun u hu ↦
        mem_periodicBall.mpr ⟨Finset.mem_Ico.mp (hclump.1 hu), hclump.2.2 u hu c₀ hc₀S⟩,
        hclump.2.1⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc
      ∑ c₀ ∈ Finset.Ico (0 : ℤ) n, #((periodicBall n D c₀).powersetCard m)
        ≤ ∑ _c₀ ∈ Finset.Ico (0 : ℤ) n, (2 * D + 1) ^ m := Finset.sum_le_sum fun c₀ _ ↦ by
            rw [Finset.card_powersetCard]
            exact (Nat.choose_le_pow _ m).trans
              (Nat.pow_le_pow_left (card_periodicBall_le n D c₀) m)
      _ = (2 * D + 1) ^ m * n := by simp [mul_comm]
  · have hb0 : b ≠ 0 := by omega
    simp only [hb0, ↓reduceIte]
    let f : Finset ℤ → Finset (Finset ℤ) := fun B ↦
      if hB : B.Nonempty then
        ((periodicBall n D (B.min' hB)).powersetCard (m - b)).image (fun W ↦ B ∪ W)
      else ∅
    have hsub : T ⊆ (periodicClumpsIn n D b C).biUnion f := by
      intro S hS; obtain ⟨_, hclump, hcardB⟩ := Finset.mem_filter.mp hS
      rw [isPeriodicClump_def] at hclump
      let B := S ∩ C; let W := S \ C
      have hBne : B.Nonempty := Finset.card_pos.mp (by change 0 < #(S ∩ C); omega)
      have hB_in : B ∈ periodicClumpsIn n D b C := by
        rw [mem_periodicClumpsIn, isPeriodicClump_def]
        exact ⟨Finset.inter_subset_right, hclump.1.trans' Finset.inter_subset_left, hcardB,
          fun u hu v hv ↦ hclump.2.2 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1⟩
      refine Finset.mem_biUnion.mpr ⟨B, hB_in, ?_⟩
      simp only [f, hBne, ↓reduceDIte, Finset.mem_image]
      refine ⟨W, Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_, ?_⟩, ?_⟩
      · have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
        have hc₀S : B.min' hBne ∈ S := (Finset.mem_inter.mp (Finset.min'_mem B hBne)).1
        exact mem_periodicBall.mpr ⟨Finset.mem_Ico.mp (hclump.1 huS),
          hclump.2.2 u huS (B.min' hBne) hc₀S⟩
      · have hpart := Finset.card_sdiff_add_card_inter S C
        have hScard : #S = m := hclump.2.1; change #(S \ C) = m - b; omega
      · ext u; by_cases hu : u ∈ C <;> simp [B, W]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc
      ∑ B ∈ periodicClumpsIn n D b C, #(f B)
        ≤ ∑ _B ∈ periodicClumpsIn n D b C, (2 * D + 1) ^ m := Finset.sum_le_sum fun B _ ↦ by
            dsimp only [f]; split_ifs with hBne
            · refine Finset.card_image_le.trans ?_
              rw [Finset.card_powersetCard]
              exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left
                (card_periodicBall_le n D _) _).trans (Nat.pow_le_pow_right (by omega)
                  (Nat.sub_le m b)))
            · simp
      _ = (2 * D + 1) ^ m * #(periodicClumpsIn n D b C) := by simp [mul_comm]

/-- Single-column black-site witness finsets for `lintegral_new_vert_clumps_le_of_fkg`. -/
private noncomputable def vertColWitnesses (thresh ρ n a : ℕ) (R : Finset ℤ)
    (avail : Finset (Finset ℤ)) (c : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  let centers : Finset ℤ :=
    if a = 0 then Finset.Ico (0 : ℤ) n
    else avail.biUnion fun A ↦
      if hA : A.Nonempty then periodicBall n ρ (A.min' hA) else ∅
  centers.biUnion fun y ↦
    ((periodicBall n ρ y \ R).powersetCard (thresh - a)).image fun K ↦ K.image fun y' ↦ (c, y')

private lemma card_vertColWitnesses_le (thresh ρ n a : ℕ) (R : Finset ℤ)
    (avail : Finset (Finset ℤ)) (c : ℤ) :
    #(vertColWitnesses thresh ρ n a R avail c) ≤
      (if a = 0 then n else #avail) * (2 * ρ + 1) ^ (thresh + 1) := by
  classical
  let centers : Finset ℤ :=
    if a = 0 then Finset.Ico (0 : ℤ) n
    else avail.biUnion fun A ↦
      if hA : A.Nonempty then periodicBall n ρ (A.min' hA) else ∅
  have hcent : #centers ≤ (if a = 0 then n else #avail) * (2 * ρ + 1) := by
    dsimp only [centers]; split_ifs with ha0
    · simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      exact Nat.le_mul_of_pos_right n (by omega)
    · refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ A ∈ avail, #(if hA : A.Nonempty then periodicBall n ρ (A.min' hA) else ∅)
          ≤ ∑ _A ∈ avail, (2 * ρ + 1) := Finset.sum_le_sum fun A _ ↦ by
              split_ifs with hA
              · exact card_periodicBall_le n ρ (A.min' hA)
              · simp
        _ = #avail * (2 * ρ + 1) := by simp
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ y ∈ centers,
        #(((periodicBall n ρ y \ R).powersetCard (thresh - a)).image
          fun K ↦ K.image fun y' ↦ (c, y'))
      ≤ ∑ _y ∈ centers, (2 * ρ + 1) ^ thresh := Finset.sum_le_sum fun y _ ↦ by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_powersetCard]
          have hball : #(periodicBall n ρ y \ R) ≤ 2 * ρ + 1 :=
            (Finset.card_le_card Finset.sdiff_subset).trans (card_periodicBall_le n ρ y)
          exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hball _).trans
            (Nat.pow_le_pow_right (by omega) (Nat.sub_le thresh a)))
    _ = #centers * (2 * ρ + 1) ^ thresh := by simp
    _ ≤ ((if a = 0 then n else #avail) * (2 * ρ + 1)) * (2 * ρ + 1) ^ thresh :=
          Nat.mul_le_mul_right _ hcent
    _ = (if a = 0 then n else #avail) * (2 * ρ + 1) ^ (thresh + 1) := by rw [mul_assoc, ← pow_succ']

private lemma mem_vertColWitnesses_props {thresh ρ n a : ℕ} {R C : Finset ℤ}
    {avail : Finset (Finset ℤ)} {c : ℤ} {K : Finset (ℤ × ℤ)}
    (hcC : c ∉ C) (hK : K ∈ vertColWitnesses thresh ρ n a R avail c) :
    #K = thresh - a ∧ (∀ z ∈ K, z.1 = c) ∧ (K : Set (ℤ × ℤ)) ⊆ (bpCompBlueSet n R C)ᶜ := by
  classical
  rw [vertColWitnesses, Finset.mem_biUnion] at hK; obtain ⟨y, _, hKy⟩ := hK
  rw [Finset.mem_image] at hKy; obtain ⟨K₀, hK₀, rfl⟩ := hKy
  obtain ⟨hK₀sub, hK₀card⟩ := Finset.mem_powersetCard.mp hK₀
  have hinj : Function.Injective (fun y' : ℤ ↦ (c, y')) := fun _ _ h ↦ (Prod.mk.inj h).2
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, hK₀card], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hz; rfl
  · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    intro hblue; rcases (mem_bpCompBlueSet.mp hblue).2 with hy'R | hcC'
    · exact (Finset.mem_sdiff.mp (hK₀sub hy')).2 hy'R
    · exact hcC hcC'

/-- **Master FKG vertical clump-extension expectation bound**: for any history map `hist`
satisfying the decreasing-slice property off `bpCompBlueSet n (R h) (C h)`, on a finite set `G`
of histories whose newly saturated columns are witnessed by helping clumps in `avail h a`
($a_{\min} \le a \le a_{\max}$), the truncated expectation of newly formed vertical $3\rho$-clumps
of size $m \ge 1$ is bounded by the explicit factorized FKG sum. -/
theorem lintegral_new_vert_clumps_le_of_fkg {H : Type*} [DecidableEq H]
    {thresh ρ n m a_min a_max : ℕ}
    (p : unitInterval) (hist : Set (ℤ × ℤ) → H) (R C : H → Finset ℤ)
    (avail : H → ℕ → Finset (Finset ℤ)) (G : Finset H)
    (hmeas_hist : ∀ h ∈ G, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | hist ξ₀ = h})
    (hlower : ∀ h ∈ G, ∀ ξ₀ ξ₀' : Set (ℤ × ℤ),
      ξ₀ ∩ bpCompBlueSet n (R h) (C h) = ξ₀' ∩ bpCompBlueSet n (R h) (C h) →
      ξ₀ ∩ (bpCompBlueSet n (R h) (C h))ᶜ ⊆ ξ₀' ∩ (bpCompBlueSet n (R h) (C h))ᶜ →
      hist ξ₀' = h → hist ξ₀ = h)
    (hwit : ∀ h ∈ G, ∀ ξ₀ : Set (ℤ × ℤ), hist ξ₀ = h →
      ∀ c ∈ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀ \ C h,
        ∃ a ∈ Finset.Icc a_min a_max, ∃ y ∈ Finset.Ico (0 : ℤ) n,
          (a = 0 ∨ ∃ A ∈ avail h a, ∃ hA : A.Nonempty, periodicDist n y (A.min' hA) ≤ ρ) ∧
          ∃ K ⊆ periodicBall n ρ y \ R h, #K = thresh - a ∧ ∀ y' ∈ K, (c, y') ∈ ξ₀) :
    ∫⁻ ξ₀, (if hist ξ₀ ∈ G then
      (#(periodicClumpsIn n (3 * ρ) m
          (lineLowerVertSat thresh ρ n (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) \
        periodicClumpsIn n (3 * ρ) m (C (hist ξ₀))) : ℝ≥0∞) else 0)
      ∂(setBer((Set.univ : Set (ℤ × ℤ)), p)) ≤
    ENNReal.ofReal (∑ h ∈ G,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | hist ξ₀ = h} *
        ∑ b ∈ Finset.range m,
          (((2 * (3 * ρ) + 1) ^ m *
            (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (C h))) : ℕ) : ℝ) *
          (∑ a ∈ Finset.Icc a_min a_max,
            (((if a = 0 then n else #(avail h a)) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
              (p : ℝ) ^ (thresh - a)) ^ (m - b)) := by
  classical
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  let D := 3 * ρ
  let f : H → Set (ℤ × ℤ) → ℝ≥0∞ := fun h ξ₀ ↦
    if hist ξ₀ = h then
      (#(periodicClumpsIn n D m (lineLowerVertSat thresh ρ n (R h) (C h) ξ₀) \
        periodicClumpsIn n D m (C h)) : ℝ≥0∞)
    else 0
  have hpt : (fun ξ₀ ↦ if hist ξ₀ ∈ G then
      (#(periodicClumpsIn n D m (lineLowerVertSat thresh ρ n (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) \
        periodicClumpsIn n D m (C (hist ξ₀))) : ℝ≥0∞) else 0) =
      fun ξ₀ ↦ ∑ h ∈ G, f h ξ₀ := by
    funext ξ₀; dsimp only [f]
    rw [Finset.sum_ite_eq G (hist ξ₀) (fun h ↦ (#(periodicClumpsIn n D m
      (lineLowerVertSat thresh ρ n (R h) (C h) ξ₀) \ periodicClumpsIn n D m (C h)) : ℝ≥0∞))]
  have hmeas_f : ∀ h ∈ G, Measurable (f h) := fun h hh ↦ by
    refine Measurable.ite (hmeas_hist h hh) ?_ measurable_const
    exact measurable_from_top.comp (measurable_to_countable' fun _ ↦
      measurableSet_of_congr_box (n := n) fun _ _ heq ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, lineLowerVertSat_congr_box heq])
  have hterm_nn : ∀ h ∈ G, 0 ≤ μ.real {ξ₀ | hist ξ₀ = h} * ∑ b ∈ Finset.range m,
      (((2 * D + 1) ^ m * (if b = 0 then n else #(periodicClumpsIn n D b (C h))) : ℕ) : ℝ) *
        (∑ a ∈ Finset.Icc a_min a_max,
          (((if a = 0 then n else #(avail h a)) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
            (p : ℝ) ^ (thresh - a)) ^ (m - b) := fun _ _ ↦
    mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) _)) _))
  rw [hpt, lintegral_finsetSum _ hmeas_f, ENNReal.ofReal_sum_of_nonneg hterm_nn]
  refine Finset.sum_le_sum fun h hh ↦ ?_
  let Fh : Set (Set (ℤ × ℤ)) := {ξ₀ | hist ξ₀ = h}
  let cand : Finset (Finset ℤ) :=
    ((Finset.Ico (0 : ℤ) n).powersetCard m).filter fun S ↦ IsPeriodicClump n D m S ∧ ¬ S ⊆ C h
  have hcard_eq : ∀ ξ₀, f h ξ₀ =
      ∑ S ∈ cand, if ξ₀ ∈ {ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh
        then (1 : ℝ≥0∞) else 0 := fun ξ₀ ↦ by
    dsimp only [f]; by_cases hξ : hist ξ₀ = h
    · simp only [hξ, ↓reduceIte, Set.mem_inter_iff, Fh, Set.mem_ofPred_eq, and_true]
      have hset_eq : periodicClumpsIn n D m (lineLowerVertSat thresh ρ n (R h) (C h) ξ₀) \
          periodicClumpsIn n D m (C h) =
          cand.filter fun S ↦ S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀ := by
        ext S
        simp only [Finset.mem_sdiff, mem_periodicClumpsIn, Finset.mem_filter, cand,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hSsat, hcl⟩, hnot⟩
          have hcl' := hcl; rw [isPeriodicClump_def] at hcl'
          exact ⟨⟨⟨hcl'.1, hcl'.2.1⟩, hcl, fun hSC ↦ hnot ⟨hSC, hcl⟩⟩, hSsat⟩
        · rintro ⟨⟨_, hcl, hnot⟩, hSsat⟩
          exact ⟨⟨hSsat, hcl⟩, fun ⟨hSC, _⟩ ↦ hnot hSC⟩
      rw [hset_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    · simp [Fh, hξ]
  have hmS_all : ∀ S : Finset ℤ,
      MeasurableSet ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh) := fun S ↦
    (measurableSet_of_congr_box (n := n) fun _ _ heq ↦ by
      simp only [Set.mem_ofPred_eq, lineLowerVertSat_congr_box heq]).inter (hmeas_hist h hh)
  have hint_eq : ∫⁻ ξ₀, f h ξ₀ ∂μ =
      ∑ S ∈ cand, μ ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh) := by
    have hmeas_ind : ∀ S ∈ cand, Measurable (fun ξ₀ : Set (ℤ × ℤ) ↦
        if ξ₀ ∈ {ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh
        then (1 : ℝ≥0∞) else 0) :=
      fun S _ ↦ Measurable.ite (hmS_all S) measurable_const measurable_const
    rw [lintegral_congr hcard_eq, lintegral_finsetSum _ hmeas_ind]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hite : (fun ξ₀ ↦ if ξ₀ ∈ {ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh
        then (1 : ℝ≥0∞) else 0) =
        ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh).indicator 1 := by
      funext ξ₀; by_cases hx : ξ₀ ∈ {ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh
        <;> simp [hx]
    rw [hite, lintegral_indicator_one (hmS_all S)]
  let innerSum : ℝ := ∑ a ∈ Finset.Icc a_min a_max,
    (((if a = 0 then n else #(avail h a)) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
      (p : ℝ) ^ (thresh - a)
  have hinner_nn : 0 ≤ innerSum := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) _)
  have hS_bound : ∀ S ∈ cand,
      μ.real ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh) ≤
        μ.real Fh * innerSum ^ (m - #(S ∩ C h)) := by
    intro S hS; obtain ⟨_, hcl, _⟩ := Finset.mem_filter.mp hS
    rw [isPeriodicClump_def] at hcl
    let W : Finset ℤ := S \ C h
    have hWcard : #W = m - #(S ∩ C h) := by
      have hpart := Finset.card_sdiff_add_card_inter S (C h)
      have hSm : #S = m := hcl.2.1; change #(S \ C h) = m - #(S ∩ C h); omega
    let colW : ℤ → Finset (Finset (ℤ × ℤ)) := fun c ↦
      (Finset.Icc a_min a_max).biUnion fun a ↦ vertColWitnesses thresh ρ n a (R h) (avail h a) c
    let piW : Finset (∀ _ : W, Finset (ℤ × ℤ)) := Fintype.piFinset fun c : W ↦ colW c.1
    have hsub_union : {ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh ⊆
        ⋃ K ∈ piW, ({ξ₀ | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh) := by
      intro ξ₀ ⟨hSsat, hξh⟩
      have hex : ∀ c : W, ∃ Kc ∈ colW c.1, (Kc : Set (ℤ × ℤ)) ⊆ ξ₀ := fun c ↦ by
        have hcW : c.1 ∈ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀ \ C h :=
          Finset.mem_sdiff.mpr ⟨hSsat (Finset.mem_sdiff.mp c.2).1, (Finset.mem_sdiff.mp c.2).2⟩
        obtain ⟨a, ha, y, hyI, hcent, K₀, hK₀sub, hK₀card, hK₀ξ⟩ := hwit h hh ξ₀ hξh c.1 hcW
        refine ⟨K₀.image fun y' ↦ (c.1, y'), Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, fun z hz ↦ ?_⟩
        · rw [vertColWitnesses, Finset.mem_biUnion]
          refine ⟨y, ?_, Finset.mem_image.mpr ⟨K₀, Finset.mem_powersetCard.mpr ⟨hK₀sub, hK₀card⟩,
            rfl⟩⟩
          rcases hcent with rfl | ⟨A, hAavail, hAne, hdist⟩
          · simp [hyI]
          · by_cases ha0 : a = 0
            · simp [ha0, hyI]
            · simp only [ha0, ↓reduceIte, Finset.mem_biUnion]
              exact ⟨A, hAavail, by simp [hAne, mem_periodicBall, Finset.mem_Ico.mp hyI, hdist]⟩
        · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact hK₀ξ y' hy'
      choose K hKmem hKsub using hex
      refine Set.mem_iUnion₂.mpr ⟨K, Fintype.mem_piFinset.mpr hKmem, fun z hz ↦ ?_, hξh⟩
      obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
      exact hKsub c (Finset.mem_coe.mpr hzc)
    have hK_fkg : ∀ K ∈ piW,
        μ.real ({ξ₀ | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh) ≤
          (∏ c : W, (p : ℝ) ^ #(K c)) * μ.real Fh := by
      intro K hK; let U : Finset (ℤ × ℤ) := Finset.univ.biUnion K
      have hU_compl : (U : Set (ℤ × ℤ)) ⊆ (bpCompBlueSet n (R h) (C h))ᶜ := fun z hz ↦ by
        obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
        obtain ⟨a, _, hKa⟩ := Finset.mem_biUnion.mp (Fintype.mem_piFinset.mp hK c)
        exact (mem_vertColWitnesses_props (Finset.mem_sdiff.mp c.2).2 hKa).2.2
          (Finset.mem_coe.mpr hzc)
      have hcard_U : #U = ∑ c : W, #(K c) := by
        refine Finset.card_biUnion fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        obtain ⟨a₁, _, hK₁⟩ := Finset.mem_biUnion.mp (Fintype.mem_piFinset.mp hK c₁)
        obtain ⟨a₂, _, hK₂⟩ := Finset.mem_biUnion.mp (Fintype.mem_piFinset.mp hK c₂)
        exact hne (Subtype.ext
          (((mem_vertColWitnesses_props (Finset.mem_sdiff.mp c₁.2).2 hK₁).2.1 z hz₁).symm.trans
            ((mem_vertColWitnesses_props (Finset.mem_sdiff.mp c₂.2).2 hK₂).2.1 z hz₂)))
      have hfkg := setBernoulli_real_inter_le_mul_of_isUpperSet_of_lowerSlice
        (bpCompBlueSet n (R h) (C h)) p (measurableSet_subset_finset U) (hmeas_hist h hh)
        (fun _ _ hsub hU ↦ hU.trans hsub)
        (fun S ↦ ⟨fun hU ↦ Set.subset_inter hU hU_compl, fun hU ↦ hU.trans Set.inter_subset_left⟩)
        (hlower h hh)
      rwa [setBernoulli_real_subset_finset p (Set.subset_univ _), hcard_U,
        ← Finset.prod_pow_eq_pow_sum] at hfkg
    have hcol_bound : ∀ c : W, ∑ Kc ∈ colW c.1, (p : ℝ) ^ #Kc ≤ innerSum := fun c ↦ by
      have hcC : c.1 ∉ C h := (Finset.mem_sdiff.mp c.2).2
      have hbi_le : ∀ (s : Finset ℕ) (t : ℕ → Finset (Finset (ℤ × ℤ))),
          ∑ x ∈ s.biUnion t, (p : ℝ) ^ #x ≤ ∑ a ∈ s, ∑ x ∈ t a, (p : ℝ) ^ #x := fun s t ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, (p : ℝ) ^ #x :=
            Finset.sum_nonneg fun _ _ ↦ pow_nonneg (unitInterval.nonneg p) _
          linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t)
            (f := fun x ↦ (p : ℝ) ^ #x)]
      refine (hbi_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      let V := vertColWitnesses thresh ρ n a (R h) (avail h a) c.1
      have heq : ∑ Kc ∈ V, (p : ℝ) ^ #Kc = (#V : ℝ) * (p : ℝ) ^ (thresh - a) := by
        rw [Finset.sum_congr rfl fun Kc hKc ↦ by rw [(mem_vertColWitnesses_props hcC hKc).1]]; simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_vertColWitnesses_le thresh ρ n a (R h) (avail h a) c.1))
        (pow_nonneg (unitInterval.nonneg p) _)
    have hpiW_union : μ.real (⋃ K ∈ piW,
        ({ξ₀ | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh)) ≤
        ∑ K ∈ piW,
          μ.real ({ξ₀ | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh) := by
      have hm := measure_biUnion_finset_le (μ := μ) piW
        (fun K ↦ {ξ₀ | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh)
      have hfin : ∑ K ∈ piW,
          μ ({ξ₀ | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
      simp_rw [measureReal_def]
      exact (ENNReal.toReal_mono hfin hm).trans_eq
        (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _)
    calc
      μ.real ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh)
        ≤ μ.real (⋃ K ∈ piW,
            ({ξ₀ | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh)) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_union)
      _ ≤ ∑ K ∈ piW,
            μ.real ({ξ₀ | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh) :=
            hpiW_union
      _ ≤ ∑ K ∈ piW, (∏ c : W, (p : ℝ) ^ #(K c)) * μ.real Fh := Finset.sum_le_sum hK_fkg
      _ = μ.real Fh * ∏ c : W, ∑ Kc ∈ colW c.1, (p : ℝ) ^ #Kc := by
            dsimp only [piW]; rw [← Finset.sum_mul, mul_comm, Finset.prod_univ_sum]
      _ ≤ μ.real Fh * innerSum ^ (m - #(S ∩ C h)) := by
            refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (unitInterval.nonneg p) _)
              (fun c _ ↦ hcol_bound c)) measureReal_nonneg).trans_eq ?_
            simp [Finset.prod_const, hWcard]
  have hsum_real : ∑ S ∈ cand,
      μ.real ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh) ≤
      μ.real Fh * ∑ b ∈ Finset.range m,
        (((2 * D + 1) ^ m * (if b = 0 then n else #(periodicClumpsIn n D b (C h))) : ℕ) : ℝ) *
          innerSum ^ (m - b) := by
    have hfiber : cand = (Finset.range m).biUnion fun b ↦ cand.filter fun S ↦ #(S ∩ C h) = b := by
      ext S; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hS; obtain ⟨_, hcl, hnot⟩ := Finset.mem_filter.mp hS
        rw [isPeriodicClump_def] at hcl
        have hlt : #(S ∩ C h) < m := by
          have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := C h))
          rw [hcl.2.1] at hle
          refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
          have hseq := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_left (s₁ := S) (s₂ := C h)) (by rw [heq, hcl.2.1])
          rw [← hseq]; exact Finset.inter_subset_right
        exact ⟨#(S ∩ C h), hlt, hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    have hdisj : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun b ↦ cand.filter fun S ↦ #(S ∩ C h) = b) := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    calc
      ∑ S ∈ cand, μ.real ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh)
        = ∑ b ∈ Finset.range m, ∑ S ∈ cand.filter (fun S ↦ #(S ∩ C h) = b),
            μ.real ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh) := by
            conv_lhs => rw [hfiber]; exact Finset.sum_biUnion hdisj
      _ ≤ ∑ b ∈ Finset.range m,
            (#(cand.filter fun S ↦ #(S ∩ C h) = b) : ℝ) * (μ.real Fh * innerSum ^ (m - b)) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            calc ∑ S ∈ cand.filter (fun S ↦ #(S ∩ C h) = b),
                  μ.real ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh)
                ≤ ∑ _S ∈ cand.filter (fun S ↦ #(S ∩ C h) = b), (μ.real Fh * innerSum ^ (m - b)) :=
                  Finset.sum_le_sum fun S hS ↦ by
                    obtain ⟨hSc, hSb⟩ := Finset.mem_filter.mp hS
                    simpa [hSb] using hS_bound S hSc
              _ = (#(cand.filter fun S ↦ #(S ∩ C h) = b) : ℝ) * (μ.real Fh * innerSum ^ (m - b)) :=
                  by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Finset.range m,
            (((2 * D + 1) ^ m * (if b = 0 then n else #(periodicClumpsIn n D b (C h))) : ℕ) : ℝ) *
              (μ.real Fh * innerSum ^ (m - b)) := by
            refine Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right ?_
              (mul_nonneg measureReal_nonneg (pow_nonneg hinner_nn _))
            refine Nat.cast_le.mpr ((Finset.card_le_card fun S hS ↦ ?_).trans
              (card_cand_clumps_with_inter_card_le (Finset.mem_range.mp hb)))
            obtain ⟨hSc, hSb⟩ := Finset.mem_filter.mp hS
            obtain ⟨hSpow, hcl, _⟩ := Finset.mem_filter.mp hSc
            exact Finset.mem_filter.mpr ⟨hSpow, hcl, hSb⟩
      _ = μ.real Fh * ∑ b ∈ Finset.range m,
            (((2 * D + 1) ^ m * (if b = 0 then n else #(periodicClumpsIn n D b (C h))) : ℕ) : ℝ) *
              innerSum ^ (m - b) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hint_eq]
  have heq_ofReal : ∑ S ∈ cand, μ ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh) =
      ENNReal.ofReal (∑ S ∈ cand,
        μ.real ({ξ₀ | S ⊆ lineLowerVertSat thresh ρ n (R h) (C h) ξ₀} ∩ Fh)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq_ofReal]; exact ENNReal.ofReal_le_ofReal hsum_real

/-- **Master FKG horizontal clump-extension expectation bound**, obtained from
`lintegral_new_vert_clumps_le_of_fkg` by transpose invariance of `setBer(Set.univ, p)`. -/
theorem lintegral_new_horiz_clumps_le_of_fkg {H : Type*} [DecidableEq H]
    {thresh ρ n m a_min a_max : ℕ}
    (p : unitInterval) (hist : Set (ℤ × ℤ) → H) (R C : H → Finset ℤ)
    (avail : H → ℕ → Finset (Finset ℤ)) (G : Finset H)
    (hmeas_hist : ∀ h ∈ G, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | hist ξ₀ = h})
    (hlower : ∀ h ∈ G, ∀ ξ₀ ξ₀' : Set (ℤ × ℤ),
      ξ₀ ∩ bpCompBlueSet n (R h) (C h) = ξ₀' ∩ bpCompBlueSet n (R h) (C h) →
      ξ₀ ∩ (bpCompBlueSet n (R h) (C h))ᶜ ⊆ ξ₀' ∩ (bpCompBlueSet n (R h) (C h))ᶜ →
      hist ξ₀' = h → hist ξ₀ = h)
    (hwit : ∀ h ∈ G, ∀ ξ₀ : Set (ℤ × ℤ), hist ξ₀ = h →
      ∀ y ∈ lineLowerHorizSat thresh ρ n (R h) (C h) ξ₀ \ R h,
        ∃ a ∈ Finset.Icc a_min a_max, ∃ x ∈ Finset.Ico (0 : ℤ) n,
          (a = 0 ∨ ∃ A ∈ avail h a, ∃ hA : A.Nonempty, periodicDist n x (A.min' hA) ≤ ρ) ∧
          ∃ K ⊆ periodicBall n ρ x \ C h, #K = thresh - a ∧ ∀ x' ∈ K, (x', y) ∈ ξ₀) :
    ∫⁻ ξ₀, (if hist ξ₀ ∈ G then
      (#(periodicClumpsIn n (3 * ρ) m
          (lineLowerHorizSat thresh ρ n (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) \
        periodicClumpsIn n (3 * ρ) m (R (hist ξ₀))) : ℝ≥0∞) else 0)
      ∂(setBer((Set.univ : Set (ℤ × ℤ)), p)) ≤
    ENNReal.ofReal (∑ h ∈ G,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | hist ξ₀ = h} *
        ∑ b ∈ Finset.range m,
          (((2 * (3 * ρ) + 1) ^ m *
            (if b = 0 then n else #(periodicClumpsIn n (3 * ρ) b (R h))) : ℕ) : ℝ) *
          (∑ a ∈ Finset.Icc a_min a_max,
            (((if a = 0 then n else #(avail h a)) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
              (p : ℝ) ^ (thresh - a)) ^ (m - b)) := by
  classical
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  have hbi : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_bijective
  have hm_swap : Measurable (Set.image (Prod.swap : ℤ × ℤ → ℤ × ℤ)) :=
    measurable_image_set_of_injective hbi.injective
  have hmap : μ.map (Set.image Prod.swap) = μ := map_image_setBernoulli_univ_of_bijective hbi p
  let hist' : Set (ℤ × ℤ) → H := fun ξ₀ ↦ hist (Prod.swap '' ξ₀)
  have hmeas_g : Measurable (fun ξ₀ : Set (ℤ × ℤ) ↦ if hist ξ₀ ∈ G then
      (#(periodicClumpsIn n (3 * ρ) m
          (lineLowerHorizSat thresh ρ n (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) \
        periodicClumpsIn n (3 * ρ) m (R (hist ξ₀))) : ℝ≥0∞) else 0) := by
    have hpt : (fun ξ₀ : Set (ℤ × ℤ) ↦ if hist ξ₀ ∈ G then
        (#(periodicClumpsIn n (3 * ρ) m
            (lineLowerHorizSat thresh ρ n (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) \
          periodicClumpsIn n (3 * ρ) m (R (hist ξ₀))) : ℝ≥0∞) else 0) =
        fun ξ₀ ↦ ∑ h ∈ G, if hist ξ₀ = h then
          (#(periodicClumpsIn n (3 * ρ) m
              (lineLowerHorizSat thresh ρ n (R h) (C h) ξ₀) \
            periodicClumpsIn n (3 * ρ) m (R h)) : ℝ≥0∞) else 0 := by
      funext ξ₀
      exact (Finset.sum_ite_eq G (hist ξ₀) (fun h ↦ (#(periodicClumpsIn n (3 * ρ) m
        (lineLowerHorizSat thresh ρ n (R h) (C h) ξ₀) \
        periodicClumpsIn n (3 * ρ) m (R h)) : ℝ≥0∞))).symm
    rw [hpt]
    refine Finset.measurable_sum G fun h hh ↦ Measurable.ite (hmeas_hist h hh) ?_ measurable_const
    exact measurable_from_top.comp (measurable_to_countable' fun _ ↦
      measurableSet_of_congr_box (n := n) fun _ _ heq ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, lineLowerHorizSat_congr_box heq])
  have hlint_eq : ∫⁻ ξ₀, (if hist ξ₀ ∈ G then
      (#(periodicClumpsIn n (3 * ρ) m
          (lineLowerHorizSat thresh ρ n (R (hist ξ₀)) (C (hist ξ₀)) ξ₀) \
        periodicClumpsIn n (3 * ρ) m (R (hist ξ₀))) : ℝ≥0∞) else 0) ∂μ =
      ∫⁻ ξ₀, (if hist' ξ₀ ∈ G then
        (#(periodicClumpsIn n (3 * ρ) m
            (lineLowerVertSat thresh ρ n (C (hist' ξ₀)) (R (hist' ξ₀)) ξ₀) \
          periodicClumpsIn n (3 * ρ) m (R (hist' ξ₀))) : ℝ≥0∞) else 0) ∂μ := by
    conv_lhs => rw [← hmap]
    rw [lintegral_map hmeas_g hm_swap]
    refine lintegral_congr fun ξ₀ ↦ ?_
    dsimp only [hist']; split_ifs with hmem
    · rw [← lineLowerVertSat_swap_image thresh ρ n (R (hist (Prod.swap '' ξ₀)))
        (C (hist (Prod.swap '' ξ₀))) (Prod.swap '' ξ₀)]
      simp [Set.image_image]
    · rfl
  have hprob_eq : ∀ h ∈ G, μ.real {ξ₀ | hist' ξ₀ = h} = μ.real {ξ₀ | hist ξ₀ = h} := fun h hh ↦ by
    change μ.real (Set.image Prod.swap ⁻¹' {ξ₀ | hist ξ₀ = h}) = _
    rw [← map_measureReal_apply hm_swap (hmeas_hist h hh), hmap]
  rw [hlint_eq]
  have hmain := lintegral_new_vert_clumps_le_of_fkg (thresh := thresh) (ρ := ρ) (n := n) (m := m)
    (a_min := a_min) (a_max := a_max) p hist' C R avail G
    (fun h hh ↦ (hmeas_hist h hh).preimage hm_swap)
    (fun h hh ξ₀ ξ₀' heqL hsubLc hξ' ↦ by
      refine hlower h hh (Prod.swap '' ξ₀) (Prod.swap '' ξ₀') ?_ ?_ hξ'
      · rw [bpCompBlueSet_swap_image] at heqL
        have h1 := congrArg (Set.image Prod.swap) heqL
        simp only [Set.image_inter hbi.injective, Set.image_image,
          Prod.swap_swap, Set.image_id'] at h1
        exact h1
      · rw [bpCompBlueSet_swap_image] at hsubLc
        have h1 := Set.image_mono (f := Prod.swap) hsubLc
        simp only [Set.image_inter hbi.injective, Set.image_compl_eq hbi,
          Set.image_image, Prod.swap_swap, Set.image_id'] at h1
        exact h1)
    (fun h hh ξ₀ hξh y hy ↦ by
      have hy' : y ∈ lineLowerHorizSat thresh ρ n (R h) (C h) (Prod.swap '' ξ₀) \ R h := by
        rwa [lineLowerHorizSat_swap_image]
      obtain ⟨a, ha, x, hxI, hcent, K, hKsub, hKcard, hKξ⟩ := hwit h hh (Prod.swap '' ξ₀) hξh y hy'
      refine ⟨a, ha, x, hxI, hcent, K, hKsub, hKcard, fun x' hx' ↦ ?_⟩
      obtain ⟨z, hzξ, hzeq⟩ := hKξ x' hx'
      have : z = (y, x') := by rw [← Prod.swap_swap z, hzeq]; rfl
      exact this ▸ hzξ)
  refine hmain.trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun h hh ↦ by rw [hprob_eq h hh]

/-- **Good-history uniform bound**: if the per-history bound on `G` is at most `U ≥ 0`, then the
`∑ h ∈ G, μ.real {hist = h} * ...` factor is bounded by `U`. -/
theorem sum_prob_history_mul_le {H : Type*}
    (p : unitInterval) (hist : Set (ℤ × ℤ) → H) (G : Finset H)
    (hmeas : ∀ h ∈ G, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | hist ξ₀ = h})
    {f : H → ℝ} {U : ℝ} (hU : 0 ≤ U) (hf : ∀ h ∈ G, f h ≤ U) :
    ∑ h ∈ G, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | hist ξ₀ = h} * f h ≤ U := by
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  have hdisj : (G : Set H).PairwiseDisjoint (fun h ↦ {ξ₀ : Set (ℤ × ℤ) | hist ξ₀ = h}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsum_le_one : ∑ h ∈ G, μ.real {ξ₀ | hist ξ₀ = h} ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun h hh ↦ hmeas h hh)]; exact measureReal_le_one
  calc
    ∑ h ∈ G, μ.real {ξ₀ | hist ξ₀ = h} * f h
      ≤ ∑ h ∈ G, μ.real {ξ₀ | hist ξ₀ = h} * U :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hf h hh) measureReal_nonneg
    _ = (∑ h ∈ G, μ.real {ξ₀ | hist ξ₀ = h}) * U := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * U := mul_le_mul_of_nonneg_right hsum_le_one hU
    _ = U := one_mul U

end MasterFKGEngine

end Papers.arxiv_2305_04378
