module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wu, "Topological invariant of multilayer
   Haldane models with irregular stackings", arXiv:2302.00307 (v1),
   https://arxiv.org/abs/2302.00307v1, DOI: https://doi.org/10.1088/1361-648X/acdbf6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GreenInvariantHomotopy
public import PaperLib.Analysis.Matrix.GreenTopologicalInvariant
public import Papers.arxiv_2302_00307.MainTheorem
public import Papers.arxiv_2302_00307.Models
public import Papers.arxiv_2302_00307.PhaseTransitions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilayer Wilson Fermion Phase Diagrams and Topological Invariants

Formalizes the complete bilayer topological phase diagrams for AA-stacked and `αβ&βα`-stacked
Wilson/QWZ Chern insulators from Section 4 and Figure 1 of `arXiv:2302.00307v1` under standard
Lean axioms.

## Main declarations

* `exists_aaBilayer_wilson_gap_close_iff`: exact gap-closing characterization `1 ≤ |t| ≤ 3` for
  the `m = 1` AA-stacked bilayer Wilson model.
* `greenTopologicalInvariant_aaBilayer_wilson_topological`,
  `greenTopologicalInvariant_aaBilayer_wilson_trivial`: topological phase (`N₃ = 2` for `|t| < 1`)
  and normal insulator phase (`N₃ = 0` for `|t| > 3`) of the `m = 1` AA bilayer.
* `greenTopologicalInvariant_wilson_monolayer_neg_one`: monolayer `m = -1` Wilson invariant
  `N₃ = -1`.
* `exists_wilson_abba_gap_close_iff_abs`: unified `(m, u, v)` gap-closing locus
  `|m| ≤ 2 ∧ |u * v| = 1 - (|m| - 1)^2` for the `αβ&βα`-stacked bilayer Wilson model.
* `greenTopologicalInvariant_abbaBilayer_wilson_topological_pos`,
  `greenTopologicalInvariant_abbaBilayer_wilson_topological_neg`,
  `greenTopologicalInvariant_abbaBilayer_wilson_topological`,
  `greenTopologicalInvariant_abbaBilayer_wilson_trivial_exterior`,
  `greenTopologicalInvariant_abbaBilayer_wilson_trivial_of_two_lt_abs`,
  `greenTopologicalInvariant_abbaBilayer_wilson_trivial`: full classification of all gapped regions
  of the `(m, u, v)` phase diagram (`N₃ = 2`, `N₃ = -2`, and `N₃ = 0`).

## Source correspondence

*  (Sec. 4.1): `exists_aaBilayer_wilson_gap_close_iff`,
  `greenTopologicalInvariant_aaBilayer_wilson_topological`,
  `greenTopologicalInvariant_aaBilayer_wilson_trivial`.
* , , , , ,
   (Sec. 4.2, Fig. 1):
  `greenTopologicalInvariant_wilson_monolayer_neg_one`, `exists_wilson_abba_gap_close_iff_abs`,
  `greenTopologicalInvariant_abbaBilayer_wilson_topological_pos`,
  `greenTopologicalInvariant_abbaBilayer_wilson_topological_neg`,
  `greenTopologicalInvariant_abbaBilayer_wilson_topological`,
  `greenTopologicalInvariant_abbaBilayer_wilson_trivial_exterior`,
  `greenTopologicalInvariant_abbaBilayer_wilson_trivial_of_two_lt_abs`,
  `greenTopologicalInvariant_abbaBilayer_wilson_trivial`.
-/

public section

namespace Papers.arxiv_2302_00307

open Complex Matrix MeasureTheory
open scoped BigOperators Interval Kronecker

/-! ### 1. Shared Bilayer Homotopy Infrastructure -/

section HomotopyHelpers

private lemma isUnit_of_zero_notMem_spectrum_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (h0 : (0 : ℝ) ∉ spectrum ℝ A) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr
    (Ne.isUnit <| by simpa [mem_spectrum_real_iff_det_sub_eq_zero] using h0)

private lemma wilson_one_gap_bounds (p : ℝ × ℝ) :
    1 ≤ Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (1 + Real.cos p.1 + Real.cos p.2) ^ 2 ∧
      Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (1 + Real.cos p.1 + Real.cos p.2) ^ 2 ≤ 9 := by
  have hc1 := Real.sin_sq_add_cos_sq p.1
  have hc2 := Real.sin_sq_add_cos_sq p.2
  have hlo : 0 ≤ (1 + Real.cos p.1) * (1 + Real.cos p.2) := by
    nlinarith [Real.neg_one_le_cos p.1, Real.neg_one_le_cos p.2]
  have hhi : (1 + Real.cos p.1) * (1 + Real.cos p.2) ≤ 4 := by
    nlinarith [Real.neg_one_le_cos p.1, Real.cos_le_one p.1,
      Real.neg_one_le_cos p.2, Real.cos_le_one p.2]
  exact ⟨by linarith, by linarith⟩

private lemma contDiff_multilayerHaldane2_entry
    (h₁ h₂ h₃ : ℝ → ℝ × ℝ → ℝ) (t : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hh₁ : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ h₁ q.1 q.2))
    (hh₂ : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ h₂ q.1 q.2))
    (hh₃ : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ h₃ q.1 q.2))
    (ht : ∀ a b : Fin 2, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ t q.1 a b))
    (ia jb : Fin 2 × Fin 2) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦
      multilayerHaldane 2 (h₁ q.1 q.2) (h₂ q.1 q.2) (h₃ q.1 q.2) (fun _ ↦ t q.1) ia jb) := by
  rcases ia with ⟨i, a⟩
  rcases jb with ⟨j, b⟩
  have h1C : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (h₁ q.1 q.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hh₁
  have h2C : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (h₂ q.1 q.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hh₂
  have h3C : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (h₃ q.1 q.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hh₃
  have hent :
      (fun q : ℝ × ℝ × ℝ ↦
        multilayerHaldane 2 (h₁ q.1 q.2) (h₂ q.1 q.2) (h₃ q.1 q.2) (fun _ ↦ t q.1) (i, a) (j, b)) =
      fun q : ℝ × ℝ × ℝ ↦
        (if i = j then monolayerHaldane (h₁ q.1 q.2) (h₂ q.1 q.2) (h₃ q.1 q.2) a b else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then t q.1 a b
        else if (i : ℕ) + 1 = (j : ℕ) then t q.1 b a else 0) := by
    ext q
    simp only [multilayerHaldane_def, multilayerHaldaneGen_def, multilayerBlockHam_apply,
      blockDiagLayers_apply, tridiagHoppingMatrix_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [hent]
  refine ContDiff.add ?_ ?_
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hmono : (fun q : ℝ × ℝ × ℝ ↦
          monolayerHaldane (h₁ q.1 q.2) (h₂ q.1 q.2) (h₃ q.1 q.2) a b) =
          match a, b with
          | 0, 0 => fun q ↦ (h₃ q.1 q.2 : ℂ)
          | 0, 1 => fun q ↦ (h₁ q.1 q.2 : ℂ) - (h₂ q.1 q.2 : ℂ) * I
          | 1, 0 => fun q ↦ (h₁ q.1 q.2 : ℂ) + (h₂ q.1 q.2 : ℂ) * I
          | 1, 1 => fun q ↦ -(h₃ q.1 q.2 : ℂ) := by
        ext q
        rw [monolayerHaldane_eq]
        fin_cases a <;> fin_cases b <;> simp
      rw [hmono]
      fin_cases a <;> fin_cases b
      · exact h3C
      · exact h1C.sub (h2C.mul contDiff_const)
      · exact h1C.add (h2C.mul contDiff_const)
      · exact h3C.neg
    · simp only [hij, ↓reduceIte]; exact contDiff_const
  · by_cases h₁' : (j : ℕ) + 1 = (i : ℕ)
    · simp only [h₁', ↓reduceIte]; exact ht a b
    · by_cases h₂' : (i : ℕ) + 1 = (j : ℕ)
      · simp only [h₁', h₂', ↓reduceIte]; exact ht b a
      · simp only [h₁', h₂', ↓reduceIte]; exact contDiff_const

private lemma contDiff_coup_smul_one (t : ℝ → ℝ) (ht : ContDiff ℝ 2 t) (a b : Fin 2) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦
      ((t q.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a b) := by
  have htC : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (t q.1 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp ht).comp contDiff_fst
  by_cases hab : a = b
  · subst hab; simpa [Matrix.one_apply] using htC
  · simpa [Matrix.one_apply, hab] using contDiff_const

private lemma contDiff_coup_interlayerHopping (u v : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (a b : Fin 2) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦
      interlayerHopping (u q.1 : ℂ) (v q.1 : ℂ) a b) := by
  have huC : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (u q.1 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hu).comp contDiff_fst
  have hvC : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (v q.1 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hv).comp contDiff_fst
  fin_cases a <;> fin_cases b <;> simp only [interlayerHopping_apply, Matrix.of_apply]
  · exact contDiff_const
  · exact huC
  · exact hvC
  · exact contDiff_const

private lemma bilayer_wilson_homotopy_eq (α β : ℝ → ℝ) (coup : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (hcoup : ∀ a b : Fin 2, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ coup q.1 a b))
    (hcoup_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (coup s)ᴴ = (coup s)ᵀ)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        0 ∉ spectrum ℝ (multilayerHaldane 2 (α s * Real.sin p.1) (α s * Real.sin p.2)
          (β s + α s * Real.cos p.1 + α s * Real.cos p.2) (fun _ ↦ coup s))) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ multilayerHaldane 2 (α 1 * Real.sin p.1) (α 1 * Real.sin p.2)
          (β 1 + α 1 * Real.cos p.1 + α 1 * Real.cos p.2) (fun _ ↦ coup 1)) =
      Matrix.greenTopologicalInvariant
        (fun p ↦ multilayerHaldane 2 (α 0 * Real.sin p.1) (α 0 * Real.sin p.2)
          (β 0 + α 0 * Real.cos p.1 + α 0 * Real.cos p.2) (fun _ ↦ coup 0)) := by
  refine Matrix.greenTopologicalInvariant_homotopy
    (H := fun s p ↦ multilayerHaldane 2 (α s * Real.sin p.1) (α s * Real.sin p.2)
      (β s + α s * Real.cos p.1 + α s * Real.cos p.2) (fun _ ↦ coup s))
    ?_ ?_ ?_ ?_ ?_
  · refine contDiff_multilayerHaldane2_entry
      (fun s p ↦ α s * Real.sin p.1) (fun s p ↦ α s * Real.sin p.2)
      (fun s p ↦ β s + α s * Real.cos p.1 + α s * Real.cos p.2) coup
      ((hα.comp contDiff_fst).mul (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)))
      ((hα.comp contDiff_fst).mul (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)))
      (((hβ.comp contDiff_fst).add
        ((hα.comp contDiff_fst).mul
          (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd)))).add
        ((hα.comp contDiff_fst).mul (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd))))
      hcoup
  · intro s _ p₁ p₂; simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro s _ p₁ p₂; simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro s hs p _; exact isHermitian_multilayerHaldane _ _ _ (fun _ ↦ hcoup_herm s hs)
  · intro s hs p hp; exact isUnit_of_zero_notMem_spectrum_real (hgap s hs p hp)

private lemma aaBilayer_wilson_homotopy_eq (α β t : ℝ → ℝ)
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (ht : ContDiff ℝ 2 t)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        0 ∉ spectrum ℝ (aaBilayerHaldane (α s * Real.sin p.1) (α s * Real.sin p.2)
          (β s + α s * Real.cos p.1 + α s * Real.cos p.2) (t s))) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ aaBilayerHaldane (α 1 * Real.sin p.1) (α 1 * Real.sin p.2)
          (β 1 + α 1 * Real.cos p.1 + α 1 * Real.cos p.2) (t 1)) =
      Matrix.greenTopologicalInvariant
        (fun p ↦ aaBilayerHaldane (α 0 * Real.sin p.1) (α 0 * Real.sin p.2)
          (β 0 + α 0 * Real.cos p.1 + α 0 * Real.cos p.2) (t 0)) := by
  simp only [aaBilayerHaldane_def] at hgap ⊢
  exact bilayer_wilson_homotopy_eq α β (fun s ↦ (t s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    hα hβ (contDiff_coup_smul_one t ht)
    (fun _ _ ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp) hgap

private lemma abbaBilayer_wilson_homotopy_eq (α β u v : ℝ → ℝ)
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        0 ∉ spectrum ℝ (abbaBilayerHaldane (α s * Real.sin p.1) (α s * Real.sin p.2)
          (β s + α s * Real.cos p.1 + α s * Real.cos p.2) (u s) (v s))) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (α 1 * Real.sin p.1) (α 1 * Real.sin p.2)
          (β 1 + α 1 * Real.cos p.1 + α 1 * Real.cos p.2) (u 1) (v 1)) =
      Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (α 0 * Real.sin p.1) (α 0 * Real.sin p.2)
          (β 0 + α 0 * Real.cos p.1 + α 0 * Real.cos p.2) (u 0) (v 0)) := by
  simp only [abbaBilayerHaldane_def] at hgap ⊢
  exact bilayer_wilson_homotopy_eq α β
    (fun s ↦ interlayerHopping (u s : ℂ) (v s : ℂ)) hα hβ
    (contDiff_coup_interlayerHopping u v hu hv)
    (fun _ _ ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp) hgap

private lemma abbaBilayer_zero_hop_eq (m : ℝ) :
    (fun p : ℝ × ℝ ↦ abbaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
      (m + Real.cos p.1 + Real.cos p.2) 0 0) =
      fun p ↦ multilayerHaldane 2 (Real.sin p.1) (Real.sin p.2)
        (m + Real.cos p.1 + Real.cos p.2)
        (fun k : Fin (2 - 1) ↦ stackingHopping true ((0 : Fin (2 - 1) → ℝ) k : ℂ)) := by
  have h1 : (fun _ : Fin (2 - 1) ↦ interlayerHopping (0 : ℂ) 0) = 0 := by
    ext k a b; fin_cases a <;> fin_cases b <;> simp
  have h2 : (fun k : Fin (2 - 1) ↦ stackingHopping true ((0 : Fin (2 - 1) → ℝ) k : ℂ)) = 0 := by
    ext k a b; fin_cases a <;> fin_cases b <;> simp
  funext p
  rw [abbaBilayerHaldane_def]
  simp only [Complex.ofReal_zero]
  rw [h1, h2]

end HomotopyHelpers

/-! ### 2. AA-Stacked Bilayer Wilson Phase Transitions (Section 4.1) -/

section AABilayerPhaseDiagram

/-- Exact Brillouin-zone gap-closing characterization `1 ≤ |t| ≤ 3` for the `m = 1` AA-stacked
bilayer Wilson fermion. -/
theorem exists_aaBilayer_wilson_gap_close_iff (t : ℝ) :
    (∃ p : ℝ × ℝ, 0 ∈ spectrum ℝ (aaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
      (1 + Real.cos p.1 + Real.cos p.2) t)) ↔ 1 ≤ |t| ∧ |t| ≤ 3 := by
  constructor
  · rintro ⟨p, hp⟩
    rw [zero_mem_spectrum_real_aaBilayerHaldane_iff] at hp
    rw [hp]
    refine ⟨Real.one_le_sqrt.mpr (wilson_one_gap_bounds p).1,
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(wilson_one_gap_bounds p).2]⟩⟩
  · rintro ⟨ht1, ht3⟩
    let g : ℝ → ℝ := fun y ↦
      Real.sqrt (Real.sin 0 ^ 2 + Real.sin y ^ 2 + (1 + Real.cos 0 + Real.cos y) ^ 2)
    have hg0 : g 0 = 3 := by
      simp only [g, Real.sin_zero, Real.cos_zero]
      rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + (1 + 1 + 1) ^ 2 = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hgpi : g Real.pi = 1 := by
      simp only [g, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi]
      norm_num
    have hg_cont : ContinuousOn g (Set.Icc 0 Real.pi) := Continuous.continuousOn (by fun_prop)
    have hmem : |t| ∈ Set.Icc (g Real.pi) (g 0) := ⟨by linarith [hgpi], by linarith [hg0]⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc' Real.pi_pos.le hg_cont hmem
    exact ⟨(0, y), (zero_mem_spectrum_real_aaBilayerHaldane_iff (Real.sin 0) (Real.sin y)
      (1 + Real.cos 0 + Real.cos y) t).mpr hy.symm⟩

/-- Topological phase (`N₃ = 2`) of the AA-stacked bilayer `m = 1` Wilson model for `|t| < 1`. -/
theorem greenTopologicalInvariant_aaBilayer_wilson_topological {t : ℝ} (ht : |t| < 1) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ aaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (1 + Real.cos p.1 + Real.cos p.2) t) = 2 := by
  have hhom := aaBilayer_wilson_homotopy_eq (fun _ ↦ 1) (fun _ ↦ 1) (fun s ↦ s * t)
    contDiff_const contDiff_const (contDiff_id.mul contDiff_const) (fun s hs p _ ↦ by
      rw [zero_mem_spectrum_real_aaBilayerHaldane_iff]
      intro habs
      have hgap : 1 ≤ Real.sqrt ((1 * Real.sin p.1) ^ 2 + (1 * Real.sin p.2) ^ 2 +
          (1 + 1 * Real.cos p.1 + 1 * Real.cos p.2) ^ 2) := by
        simpa [one_mul, Real.sqrt_one] using Real.sqrt_le_sqrt (wilson_one_gap_bounds p).1
      have hst_lt : |s * t| < 1 := by
        rw [abs_mul, abs_of_nonneg hs.1]
        nlinarith [hs.1, hs.2, abs_nonneg t]
      linarith)
  simp only [one_mul, zero_mul] at hhom
  have h0t : (fun _ : Fin (2 - 1) ↦ ((0 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    ext k a b; simp
  have h0st : (fun k : Fin (2 - 1) ↦ stackingHopping true ((0 : Fin (2 - 1) → ℝ) k : ℂ)) = 0 := by
    ext k a b; fin_cases a <;> fin_cases b <;> simp
  have h0 : (fun p : ℝ × ℝ ↦ aaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
      (1 + Real.cos p.1 + Real.cos p.2) 0) =
      fun p ↦ multilayerHaldane 2 (Real.sin p.1) (Real.sin p.2)
        (1 + Real.cos p.1 + Real.cos p.2)
        (fun k : Fin (2 - 1) ↦ stackingHopping true ((0 : Fin (2 - 1) → ℝ) k : ℂ)) := by
    funext p; rw [aaBilayerHaldane_def, h0t, h0st]
  rw [hhom, h0]
  simpa using greenTopologicalInvariant_wilson_multilayer_one 2 (fun _ ↦ true) 0

/-- Normal/trivial insulator phase (`N₃ = 0`) of the AA-stacked bilayer `m = 1` Wilson model for
`|t| > 3`. -/
theorem greenTopologicalInvariant_aaBilayer_wilson_trivial {t : ℝ} (ht : 3 < |t|) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ aaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (1 + Real.cos p.1 + Real.cos p.2) t) = 0 := by
  have hhom := aaBilayer_wilson_homotopy_eq (fun s ↦ s) (fun s ↦ s) (fun _ ↦ t)
    contDiff_id contDiff_id contDiff_const (fun s hs p _ ↦ by
      rw [zero_mem_spectrum_real_aaBilayerHaldane_iff]
      intro habs
      have hsq_le : (s * Real.sin p.1) ^ 2 + (s * Real.sin p.2) ^ 2 +
          (s + s * Real.cos p.1 + s * Real.cos p.2) ^ 2 ≤ 9 := by
        have hfac : (s * Real.sin p.1) ^ 2 + (s * Real.sin p.2) ^ 2 +
            (s + s * Real.cos p.1 + s * Real.cos p.2) ^ 2 =
            s ^ 2 * (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 +
              (1 + Real.cos p.1 + Real.cos p.2) ^ 2) := by ring
        rw [hfac]
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        calc
          s ^ 2 * (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 +
              (1 + Real.cos p.1 + Real.cos p.2) ^ 2) ≤ 1 * 9 :=
            mul_le_mul hs2 (wilson_one_gap_bounds p).2 (by positivity) zero_le_one
          _ = 9 := one_mul 9
      have hr_le : Real.sqrt ((s * Real.sin p.1) ^ 2 + (s * Real.sin p.2) ^ 2 +
          (s + s * Real.cos p.1 + s * Real.cos p.2) ^ 2) ≤ 3 := by
        have h9 : Real.sqrt ((s * Real.sin p.1) ^ 2 + (s * Real.sin p.2) ^ 2 +
            (s + s * Real.cos p.1 + s * Real.cos p.2) ^ 2) ≤ Real.sqrt (3 ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_sq (by norm_num)] at h9
      linarith)
  simp only [one_mul, zero_mul, add_zero] at hhom
  rw [hhom, Matrix.greenTopologicalInvariant_const]

end AABilayerPhaseDiagram

/-! ### 3. Monolayer `m = -1` Invariant and Full `αβ&βα` Phase Diagram (Section 4.2, Fig. 1) -/

section ABBABilayerPhaseDiagram

private lemma intervalIntegral_add_pi_eq {f : ℝ → ℝ} (hf : Continuous f)
    (hper : ∀ t : ℝ, f (t + 2 * Real.pi) = f t) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), f (t + Real.pi) = ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  rw [intervalIntegral.integral_comp_add_right f Real.pi]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
    (hf.intervalIntegrable (μ := volume) (2 * Real.pi) (2 * Real.pi + Real.pi))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 Real.pi)
    (hf.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hshift : ∫ t in (2 * Real.pi)..(2 * Real.pi + Real.pi), f t =
      ∫ t in (0 : ℝ)..Real.pi, f t := by
    have hcomp := intervalIntegral.integral_comp_add_right f (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [zero_add, add_comm Real.pi (2 * Real.pi)] at hcomp
    have hper' : (fun x ↦ f (x + 2 * Real.pi)) = f := funext hper
    rw [hper'] at hcomp
    exact hcomp.symm
  rw [zero_add, ← h1, hshift]
  linarith

private lemma greenTopologicalInvariant_wilson_pauli_integrand (m : ℝ)
    (hgap : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (m + Real.cos p.1 + Real.cos p.2) ^ 2) :
    Matrix.greenTopologicalInvariant (fun p : ℝ × ℝ ↦ wilsonFermion m p.1 p.2) =
      ((-(4 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi),
          (((Real.cos p.1 + Real.cos p.2 + m * Real.cos p.1 * Real.cos p.2) /
            Real.sqrt (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 +
              (m + Real.cos p.1 + Real.cos p.2) ^ 2) ^ 3 : ℝ) : ℂ) := by
  have heq : (fun p : ℝ × ℝ ↦ wilsonFermion m p.1 p.2) =
      fun p : ℝ × ℝ ↦
        TauCeti.pauli ![Real.sin p.1, Real.sin p.2, m + Real.cos p.1 + Real.cos p.2] := by
    funext p; rw [← wilsonDiracHamiltonian_eq_wilsonFermion, Matrix.wilsonDiracHamiltonian_def]
  rw [heq, Matrix.greenTopologicalInvariant_pauli
    (d₁ := fun p : ℝ × ℝ ↦ Real.sin p.1)
    (d₂ := fun p : ℝ × ℝ ↦ Real.sin p.2)
    (d₃ := fun p : ℝ × ℝ ↦ m + Real.cos p.1 + Real.cos p.2)
    (Real.contDiff_sin.comp contDiff_fst) (Real.contDiff_sin.comp contDiff_snd)
    ((contDiff_const.add (Real.contDiff_cos.comp contDiff_fst)).add
      (Real.contDiff_cos.comp contDiff_snd)) hgap]
  congr 2
  ext p
  dsimp only
  have hd1x : deriv (fun x : ℝ ↦ Real.sin x) p.1 = Real.cos p.1 :=
    (Real.hasDerivAt_sin p.1).deriv
  have hd2x : deriv (fun _ : ℝ ↦ Real.sin p.2) p.1 = 0 := deriv_const (p.1 : ℝ) (Real.sin p.2)
  have hd3x : deriv (fun x : ℝ ↦ m + Real.cos x + Real.cos p.2) p.1 = -Real.sin p.1 :=
    (((hasDerivAt_const p.1 m).add (Real.hasDerivAt_cos p.1)).add_const
      (Real.cos p.2)).deriv.trans (by ring)
  have hd1y : deriv (fun _ : ℝ ↦ Real.sin p.1) p.2 = 0 := deriv_const (p.2 : ℝ) (Real.sin p.1)
  have hd2y : deriv (fun y : ℝ ↦ Real.sin y) p.2 = Real.cos p.2 :=
    (Real.hasDerivAt_sin p.2).deriv
  have hd3y : deriv (fun y : ℝ ↦ m + Real.cos p.1 + Real.cos y) p.2 = -Real.sin p.2 :=
    ((hasDerivAt_const p.2 (m + Real.cos p.1)).add (Real.hasDerivAt_cos p.2)).deriv.trans
      (by ring)
  rw [hd1x, hd2x, hd3x, hd1y, hd2y, hd3y, Complex.ofReal_div, Complex.ofReal_pow]
  congr 1
  norm_cast
  linear_combination (Real.cos p.2) * Real.sin_sq_add_cos_sq p.1 +
    (Real.cos p.1) * Real.sin_sq_add_cos_sq p.2

/-- Monolayer `m = -1` Wilson/QWZ Chern insulator has topological invariant `-1`. -/
theorem greenTopologicalInvariant_wilson_monolayer_neg_one :
    Matrix.greenTopologicalInvariant (fun p : ℝ × ℝ ↦ wilsonFermion (-1) p.1 p.2) = -1 := by
  have hpos1 : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (1 + Real.cos p.1 + Real.cos p.2) ^ 2 :=
    fun p _ ↦ by linarith [(wilson_one_gap_bounds p).1]
  have hposNeg1 : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (-1 + Real.cos p.1 + Real.cos p.2) ^ 2 := by
    intro p _
    have h := (wilson_one_gap_bounds (p.1 + Real.pi, p.2 + Real.pi)).1
    simp only [Real.sin_add_pi, Real.cos_add_pi, neg_sq] at h
    linarith [show (-1 + Real.cos p.1 + Real.cos p.2) ^ 2 =
      (1 + -Real.cos p.1 + -Real.cos p.2) ^ 2 by ring]
  have hI1 := greenTopologicalInvariant_wilson_pauli_integrand 1 hpos1
  have hINeg1 := greenTopologicalInvariant_wilson_pauli_integrand (-1) hposNeg1
  rw [greenTopologicalInvariant_wilson_monolayer_one] at hI1
  let B₂ := Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)
  let g₁ : ℝ × ℝ → ℝ := fun p ↦
    (Real.cos p.1 + Real.cos p.2 + Real.cos p.1 * Real.cos p.2) /
      Real.sqrt (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (1 + Real.cos p.1 + Real.cos p.2) ^ 2) ^ 3
  have hg₁_cont : Continuous g₁ := by
    refine Continuous.div (by fun_prop) ((Continuous.sqrt (by fun_prop)).pow 3) fun p ↦ ?_
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by linarith [(wilson_one_gap_bounds p).1])).ne'
  have hg_neg :
      (fun p : ℝ × ℝ ↦
        (((Real.cos p.1 + Real.cos p.2 + (-1) * Real.cos p.1 * Real.cos p.2) /
          Real.sqrt (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 +
            (-1 + Real.cos p.1 + Real.cos p.2) ^ 2) ^ 3 : ℝ) : ℂ)) =
      fun p : ℝ × ℝ ↦ ((-g₁ (p.1 + Real.pi, p.2 + Real.pi) : ℝ) : ℂ) := by
    ext p
    congr 1
    simp only [g₁, Real.sin_add_pi, Real.cos_add_pi, neg_sq]
    have hsq : (-1 + Real.cos p.1 + Real.cos p.2) ^ 2 =
        (1 + -Real.cos p.1 + -Real.cos p.2) ^ 2 := by ring
    rw [hsq]
    ring
  have hshift_int : ∫ p in B₂, g₁ (p.1 + Real.pi, p.2 + Real.pi) = ∫ p in B₂, g₁ p := by
    have hint_g1 : IntegrableOn g₁ B₂ (volume.prod volume) :=
      (hg₁_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hint_shift : IntegrableOn (fun p ↦ g₁ (p.1 + Real.pi, p.2 + Real.pi)) B₂
        (volume.prod volume) :=
      ((hg₁_cont.comp ((continuous_fst.add continuous_const).prodMk
        (continuous_snd.add continuous_const))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [Measure.volume_eq_prod ℝ ℝ,
      MeasureTheory.setIntegral_prod _ (Measure.volume_eq_prod ℝ ℝ ▸ hint_shift),
      MeasureTheory.setIntegral_prod _ (Measure.volume_eq_prod ℝ ℝ ▸ hint_g1)]
    simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hinner : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), g₁ (x + Real.pi, y + Real.pi)) =
        fun x : ℝ ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), g₁ (x + Real.pi, y) := by
      ext x
      exact intervalIntegral_add_pi_eq
        (hg₁_cont.comp (continuous_const.prodMk continuous_id))
        (fun t ↦ by simp [g₁, Real.sin_add_two_pi, Real.cos_add_two_pi])
    rw [hinner]
    refine intervalIntegral_add_pi_eq
      (f := fun x : ℝ ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), g₁ (x, y)) ?_ (fun x ↦ by
        simp [g₁, Real.sin_add_two_pi, Real.cos_add_two_pi])
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg₁_cont 0
      (2 * Real.pi)
  have hI1' : ((-(4 * Real.pi)⁻¹ : ℝ) : ℂ) * ((∫ p in B₂, g₁ p : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    convert hI1.symm using 2
    simp [B₂, g₁]
  rw [hINeg1, hg_neg]
  simp_rw [Complex.ofReal_neg]
  rw [integral_neg, integral_complex_ofReal, hshift_int, mul_neg, ← Complex.ofReal_neg, hI1']

/-- Unified `(m, u, v)` Brillouin-zone gap-closing locus `|m| ≤ 2 ∧ |u * v| = 1 - (|m| - 1)^2`
for the `αβ&βα`-stacked bilayer Wilson fermion. -/
theorem exists_wilson_abba_gap_close_iff_abs (m u v : ℝ) :
    (∃ p₁ p₂ : ℝ, 0 ∈ spectrum ℝ
      (abbaBilayerHaldane (Real.sin p₁) (Real.sin p₂) (m + Real.cos p₁ + Real.cos p₂) u v)) ↔
      |m| ≤ 2 ∧ |u * v| = 1 - (|m| - 1) ^ 2 := by
  rw [exists_wilson_abba_gap_close_iff]
  have hbranches : ∀ r : ℝ, 0 < r →
      (r = 1 - (1 + m) ^ 2 ∨ r = 1 - (1 - m) ^ 2 ↔
        |m| ≤ 2 ∧ r = 1 - (|m| - 1) ^ 2) := by
    intro r hr0
    by_cases hm : (0 : ℝ) ≤ m
    · rw [abs_of_nonneg hm]
      constructor
      · rintro (rfl | rfl)
        · exfalso; nlinarith
        · exact ⟨by nlinarith, by ring⟩
      · rintro ⟨hm2, rfl⟩
        right; ring
    · push Not at hm
      rw [abs_of_neg hm]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨by nlinarith, by ring⟩
        · exfalso; nlinarith
      · rintro ⟨hm2, rfl⟩
        left; ring
  constructor
  · rintro (⟨hgt, _, hbr⟩ | ⟨hlt, _, hbr⟩ | ⟨heq, hm⟩)
    · rw [abs_of_pos hgt]
      exact (hbranches (u * v) hgt).mp hbr
    · rw [abs_of_neg hlt]
      have hbr' := (hbranches (-u * v) (by linarith)).mp hbr
      exact ⟨hbr'.1, by linarith [hbr'.2]⟩
    · rw [heq, abs_zero]
      rcases hm with rfl | rfl | rfl <;> norm_num
  · rintro ⟨hm2, huv⟩
    have hm0 : 0 ≤ |m| := abs_nonneg m
    have hnonneg : 0 ≤ 1 - (|m| - 1) ^ 2 := by nlinarith
    rcases lt_trichotomy (u * v) 0 with hlt | heq | hgt
    · right; left
      rw [abs_of_neg hlt] at huv
      refine ⟨hlt, by linarith [sq_nonneg (|m| - 1)],
        (hbranches (-u * v) (by linarith)).mpr ⟨hm2, by linarith⟩⟩
    · right; right
      rw [heq, abs_zero] at huv
      have hsq1 : (|m| - 1) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq1 with h | h
      · have hm_abs : |m| = 2 := by linarith
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp hm_abs with rfl | rfl
        · exact ⟨heq, Or.inr (Or.inr rfl)⟩
        · exact ⟨heq, Or.inl rfl⟩
      · have hm_abs : |m| = 0 := by linarith
        exact ⟨heq, Or.inr (Or.inl (abs_eq_zero.mp hm_abs))⟩
    · left
      rw [abs_of_pos hgt] at huv
      exact ⟨hgt, by linarith [sq_nonneg (|m| - 1)], (hbranches (u * v) hgt).mpr ⟨hm2, huv⟩⟩

private lemma abbaBilayer_wilson_topological_deform {m₀ m u v : ℝ}
    (hm0 : 0 < |m|) (hm2 : |m| < 2) (huv : |u * v| < 1 - (|m| - 1) ^ 2)
    (hm₀_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < |(1 - s) * m₀ + s * m| ∧ |(1 - s) * m₀ + s * m| < 2) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (m + Real.cos p.1 + Real.cos p.2) u v) =
      (2 : ℂ) * Matrix.greenTopologicalInvariant
        (fun p : ℝ × ℝ ↦ wilsonFermion m₀ p.1 p.2) := by
  have hstep1 := abbaBilayer_wilson_homotopy_eq (fun _ ↦ 1) (fun _ ↦ m)
    (fun s ↦ s * u) (fun s ↦ s * v)
    contDiff_const contDiff_const (contDiff_id.mul contDiff_const) (contDiff_id.mul contDiff_const)
    (fun s hs p _ ↦ by
      have hlt : |(s * u) * (s * v)| < 1 - (|m| - 1) ^ 2 := by
        have hmul : |(s * u) * (s * v)| = s ^ 2 * |u * v| := by
          rw [show (s * u) * (s * v) = s ^ 2 * (u * v) by ring, abs_mul,
            abs_of_nonneg (sq_nonneg s)]
        rw [hmul]
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        calc
          s ^ 2 * |u * v| ≤ 1 * |u * v| := mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
          _ < 1 - (|m| - 1) ^ 2 := by linarith
      simpa using wilson_abba_gapped_topological_region hm0 hm2 hlt p.1 p.2)
  have hstep2 := abbaBilayer_wilson_homotopy_eq (fun _ ↦ 1) (fun s ↦ (1 - s) * m₀ + s * m)
    (fun _ ↦ 0) (fun _ ↦ 0)
    contDiff_const ((contDiff_const.sub contDiff_id).mul contDiff_const |>.add
      (contDiff_id.mul contDiff_const)) contDiff_const contDiff_const
    (fun s hs p _ ↦ by
      have ⟨hlo, hhi⟩ := hm₀_pos s hs
      have hlt : |(0 : ℝ) * 0| < 1 - (|(1 - s) * m₀ + s * m| - 1) ^ 2 := by
        rw [mul_zero, abs_zero]
        nlinarith
      simpa using wilson_abba_gapped_topological_region hlo hhi hlt p.1 p.2)
  simp only [one_mul, zero_mul, sub_zero, sub_self, zero_add] at hstep1 hstep2
  have hgap_m₀ : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (m₀ + Real.cos p.1 + Real.cos p.2) ^ 2 := by
    intro p _
    have ⟨hlo, hhi⟩ := hm₀_pos 0 ⟨le_rfl, zero_le_one⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hlo hhi
    by_contra hle
    push Not at hle
    have h0 : Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (m₀ + Real.cos p.1 + Real.cos p.2) ^ 2 = 0 :=
      le_antisymm hle (by positivity)
    have hs1 : Real.sin p.1 = 0 := by
      nlinarith [sq_nonneg (Real.sin p.2), sq_nonneg (m₀ + Real.cos p.1 + Real.cos p.2)]
    have hs2 : Real.sin p.2 = 0 := by
      nlinarith [sq_nonneg (Real.sin p.1), sq_nonneg (m₀ + Real.cos p.1 + Real.cos p.2)]
    have hm_zero : m₀ + Real.cos p.1 + Real.cos p.2 = 0 := by
      nlinarith [sq_nonneg (Real.sin p.1), sq_nonneg (Real.sin p.2)]
    have hc1 : Real.cos p.1 = 1 ∨ Real.cos p.1 = -1 := by
      have := Real.sin_sq_add_cos_sq p.1; rw [hs1] at this
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    have hc2 : Real.cos p.2 = 1 ∨ Real.cos p.2 = -1 := by
      have := Real.sin_sq_add_cos_sq p.2; rw [hs2] at this
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    have hm_vals : m₀ = -2 ∨ m₀ = 0 ∨ m₀ = 2 := by
      rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2
      · left; linarith
      · right; left; linarith
      · right; left; linarith
      · right; right; linarith
    rcases hm_vals with rfl | rfl | rfl
    · norm_num at hhi
    · norm_num at hlo
    · norm_num at hhi
  rw [hstep1, hstep2, abbaBilayer_zero_hop_eq]
  simpa [wilsonFermion_def] using greenTopologicalInvariant_multilayerHaldane 2
    (fun p ↦ Real.sin p.1) (fun p ↦ Real.sin p.2) (fun p ↦ m₀ + Real.cos p.1 + Real.cos p.2)
    (Real.contDiff_sin.comp contDiff_fst) (Real.contDiff_sin.comp contDiff_snd)
    ((contDiff_const.add (Real.contDiff_cos.comp contDiff_fst)).add
      (Real.contDiff_cos.comp contDiff_snd))
    (fun _ _ ↦ by simp [Real.sin_add_two_pi]) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [Real.sin_add_two_pi])
    (fun _ _ ↦ by simp [Real.cos_add_two_pi]) (fun _ _ ↦ by simp [Real.cos_add_two_pi])
    hgap_m₀ (fun _ ↦ true) 0

/-- Right-petal topological phase (`N₃ = 2`) of the `αβ&βα`-stacked bilayer Wilson model for
`0 < m < 2` and `|u * v| < 1 - (m - 1)^2`. -/
theorem greenTopologicalInvariant_abbaBilayer_wilson_topological_pos {m u v : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (huv : |u * v| < 1 - (m - 1) ^ 2) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (m + Real.cos p.1 + Real.cos p.2) u v) = 2 := by
  have hdeform := abbaBilayer_wilson_topological_deform (m₀ := 1)
    (by rw [abs_of_pos hm0]; exact hm0) (by rw [abs_of_pos hm0]; exact hm2)
    (by rw [abs_of_pos hm0]; exact huv) (fun s hs ↦ by
      have hpos : 0 < (1 - s) * 1 + s * m := by nlinarith [hs.1, hs.2]
      have hlt2 : (1 - s) * 1 + s * m < 2 := by nlinarith [hs.1, hs.2]
      rw [abs_of_pos hpos]; exact ⟨hpos, hlt2⟩)
  rw [hdeform, greenTopologicalInvariant_wilson_monolayer_one, mul_one]

/-- Left-petal topological phase (`N₃ = -2`) of the `αβ&βα`-stacked bilayer Wilson model for
`-2 < m < 0` and `|u * v| < 1 - (-m - 1)^2`. -/
theorem greenTopologicalInvariant_abbaBilayer_wilson_topological_neg {m u v : ℝ}
    (hm0 : -2 < m) (hm2 : m < 0) (huv : |u * v| < 1 - (-m - 1) ^ 2) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (m + Real.cos p.1 + Real.cos p.2) u v) = -2 := by
  have hdeform := abbaBilayer_wilson_topological_deform (m₀ := -1)
    (by rw [abs_of_neg hm2]; linarith) (by rw [abs_of_neg hm2]; linarith)
    (by rw [abs_of_neg hm2]; exact huv) (fun s hs ↦ by
      have hneg : (1 - s) * (-1) + s * m < 0 := by nlinarith [hs.1, hs.2]
      have hgt : -2 < (1 - s) * (-1) + s * m := by nlinarith [hs.1, hs.2]
      rw [abs_of_neg hneg]; exact ⟨by linarith, by linarith⟩)
  rw [hdeform, greenTopologicalInvariant_wilson_monolayer_neg_one]
  ring

/-- Topological phase (`N₃ = 2`) of the `αβ&βα`-stacked bilayer `m = 1` Wilson model throughout
the open region `|u * v| < 1`. -/
theorem greenTopologicalInvariant_abbaBilayer_wilson_topological {u v : ℝ} (huv : |u * v| < 1) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (1 + Real.cos p.1 + Real.cos p.2) u v) = 2 :=
  greenTopologicalInvariant_abbaBilayer_wilson_topological_pos (by norm_num) (by norm_num)
    (by simpa using huv)

/-- Trivial/normal insulator phase (`N₃ = 0`) of the `αβ&βα`-stacked bilayer `m`-mass Wilson
model throughout the exterior region `1 < |u * v|`. -/
theorem greenTopologicalInvariant_abbaBilayer_wilson_trivial {m u v : ℝ} (huv : 1 < |u * v|) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (m + Real.cos p.1 + Real.cos p.2) u v) = 0 := by
  have hhom := abbaBilayer_wilson_homotopy_eq (fun s ↦ s) (fun s ↦ s * m) (fun _ ↦ u) (fun _ ↦ v)
    contDiff_id (contDiff_id.mul contDiff_const) contDiff_const contDiff_const (fun s hs p _ ↦ by
      rw [zero_mem_spectrum_real_abbaBilayerHaldane_iff]
      rintro ⟨heq, _, _⟩
      have hdiff_le : |(s * Real.sin p.1) ^ 2 - (s * Real.sin p.2) ^ 2| ≤ 1 := by
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        have h1 : 0 ≤ Real.sin p.1 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ Real.sin p.2 ^ 2 := sq_nonneg _
        have h1le : Real.sin p.1 ^ 2 ≤ 1 := Real.sin_sq_le_one p.1
        have h2le : Real.sin p.2 ^ 2 ≤ 1 := Real.sin_sq_le_one p.2
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg s]
      rw [heq] at huv
      linarith)
  simp only [one_mul, zero_mul, add_zero] at hhom
  rw [hhom, Matrix.greenTopologicalInvariant_const]

/-- Trivial/normal insulator phase (`N₃ = 0`) throughout the entire exterior region
`1 - (|m| - 1)^2 < |u * v|` of the `(m, u, v)` phase diagram. -/
theorem greenTopologicalInvariant_abbaBilayer_wilson_trivial_exterior {m u v : ℝ}
    (huv : 1 - (|m| - 1) ^ 2 < |u * v|) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (m + Real.cos p.1 + Real.cos p.2) u v) = 0 := by
  by_cases hm2 : 2 < |m|
  · have hhom := abbaBilayer_wilson_homotopy_eq (fun s ↦ s) (fun _ ↦ m) (fun _ ↦ u) (fun _ ↦ v)
      contDiff_id contDiff_const contDiff_const contDiff_const (fun s hs p _ ↦ by
        rw [zero_mem_spectrum_real_abbaBilayerHaldane_iff]
        rintro ⟨_, _, hh3⟩
        have hbd : |s * Real.cos p.1 + s * Real.cos p.2| ≤ 2 := by
          have h1 : |Real.cos p.1| ≤ 1 := Real.abs_cos_le_one p.1
          have h2 : |Real.cos p.2| ≤ 1 := Real.abs_cos_le_one p.2
          have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
          calc
            |s * Real.cos p.1 + s * Real.cos p.2| ≤ |s * Real.cos p.1| + |s * Real.cos p.2| :=
              abs_add_le _ _
            _ = |s| * |Real.cos p.1| + |s| * |Real.cos p.2| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 + 1 * 1 := by gcongr
            _ = 2 := by norm_num
        have hm_eq : |m| = |s * Real.cos p.1 + s * Real.cos p.2| := by
          rw [show m = -(s * Real.cos p.1 + s * Real.cos p.2) by linarith, abs_neg]
        linarith)
    simp only [one_mul, zero_mul, add_zero] at hhom
    rw [hhom, Matrix.greenTopologicalInvariant_const]
  · push Not at hm2
    have hm0 : 0 ≤ |m| := abs_nonneg m
    have hnonneg : 0 ≤ 1 - (|m| - 1) ^ 2 := by nlinarith
    have huv_pos : 0 < |u * v| := by linarith
    let R : ℝ := 2 / |u * v|
    have hR : 0 < R := by positivity
    have hhom := abbaBilayer_wilson_homotopy_eq (fun _ ↦ 1) (fun _ ↦ m)
      (fun s ↦ (1 + s * R) * u) (fun _ ↦ v)
      contDiff_const contDiff_const ((contDiff_const.add (contDiff_id.mul contDiff_const)).mul
        contDiff_const) contDiff_const (fun s hs p _ ↦ by
        intro hmem
        have hex : ∃ p₁ p₂, 0 ∈ spectrum ℝ (abbaBilayerHaldane (Real.sin p₁) (Real.sin p₂)
            (m + Real.cos p₁ + Real.cos p₂) ((1 + s * R) * u) v) :=
          ⟨p.1, p.2, by simpa using hmem⟩
        rw [exists_wilson_abba_gap_close_iff_abs] at hex
        have hfac : |((1 + s * R) * u) * v| = (1 + s * R) * |u * v| := by
          rw [show ((1 + s * R) * u) * v = (1 + s * R) * (u * v) by ring, abs_mul,
            abs_of_pos (by nlinarith [hs.1, hR])]
        have hge : |u * v| ≤ (1 + s * R) * |u * v| :=
          le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [hs.1, hR])
        linarith [hex.2])
    simp only [one_mul, zero_mul, add_zero] at hhom
    have hgt1 : 1 < |(1 + R) * u * v| := by
      rw [show (1 + R) * u * v = (1 + R) * (u * v) by ring, abs_mul,
        abs_of_pos (by positivity)]
      have hRuv : R * |u * v| = 2 := by simp only [R]; field_simp [huv_pos.ne']
      nlinarith
    rw [← hhom]
    exact greenTopologicalInvariant_abbaBilayer_wilson_trivial hgt1

/-- Trivial/normal insulator phase (`N₃ = 0`) for large Wilson mass `|m| > 2`. -/
theorem greenTopologicalInvariant_abbaBilayer_wilson_trivial_of_two_lt_abs {m u v : ℝ}
    (hm : 2 < |m|) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ abbaBilayerHaldane (Real.sin p.1) (Real.sin p.2)
          (m + Real.cos p.1 + Real.cos p.2) u v) = 0 := by
  refine greenTopologicalInvariant_abbaBilayer_wilson_trivial_exterior ?_
  have h1 : 1 < |m| - 1 := by linarith
  nlinarith [abs_nonneg (u * v)]

end ABBABilayerPhaseDiagram

end Papers.arxiv_2302_00307
