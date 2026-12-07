module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v2), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09667.GapEigenvalueExistence
public import Papers.arxiv_2312_09667.HelmholtzReduction
public import Papers.arxiv_2312_09667.StabilityAndAppendices

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2312_09667.HelmholtzShooting
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Exponential Localisation of the Band-Gap Eigenpair

This module formalizes uniform exponential localisation (Proposition 5.1) for the unique
band-gap eigenpair of `defectCapacitanceMatrix m s₁ s₂` and couples it to Section 2
(Proposition 2.2) of arXiv:2312.09667v2 under standard Lean axioms:

- Canonical gap eigenvalue `defectGapEigenvalue m s₁ s₂`, strictly interior sorted spectral index
  `defectGapIndex m s₁ s₂` with separation bounds from `[0, 2/s₂]` and `[2/s₁, 2/s₁ + 2/s₂]`,
  and canonical `ℓ²`-normalized gap eigenvector `defectGapEigenvector m s₁ s₂`.
- Uniform exponential localisation (`IsLocalisedInterfaceEigenvector`) of `defectGapEigenvector`,
  plus `IsLocalisedInterfaceMode` on both the hat-basis expansion and genuine small-`δ` coupled
  Helmholtz eigenmodes.
-/

public section

namespace Papers.arxiv_2312_09667

open Filter Matrix Polynomial Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

/-! ## Canonical Gap Eigenvalue, Interior Index, and Unit Gap Eigenvector -/

/-- Canonical eigenvalue of `defectCapacitanceMatrix m s₁ s₂` lying in `asymptoticSpectralGap`
(defined as `0` when no eigenvalue lies in the gap). -/
noncomputable def defectGapEigenvalue (m : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  @dite _ (∃ lam : ℝ, lam ∈ asymptoticSpectralGap s₁ s₂ ∧
      lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem defectGapEigenvalue_def (m : ℕ) (s₁ s₂ : ℝ) :
    defectGapEigenvalue m s₁ s₂ =
      @dite _ (∃ lam : ℝ, lam ∈ asymptoticSpectralGap s₁ s₂ ∧
          lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- When a gap eigenvalue exists, `defectGapEigenvalue m s₁ s₂` belongs to `Γ` and the spectrum.
-/
theorem defectGapEigenvalue_mem_of_exists {m : ℕ} {s₁ s₂ : ℝ}
    (h : ∃ lam : ℝ, lam ∈ asymptoticSpectralGap s₁ s₂ ∧
      lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) :
    defectGapEigenvalue m s₁ s₂ ∈ asymptoticSpectralGap s₁ s₂ ∧
      defectGapEigenvalue m s₁ s₂ ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) := by
  dsimp only [defectGapEigenvalue]
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Uniqueness identification: any eigenvalue of `defectCapacitanceMatrix m s₁ s₂` in `Γ` equals
`defectGapEigenvalue m s₁ s₂`. -/
theorem defectGapEigenvalue_eq_of_mem {m : ℕ} {s₁ s₂ lam : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hgap : lam ∈ asymptoticSpectralGap s₁ s₂)
    (hspec : lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) :
    lam = defectGapEigenvalue m s₁ s₂ := by
  have hmem := defectGapEigenvalue_mem_of_exists ⟨lam, hgap, hspec⟩
  exact subsingleton_spectrum_defectCapacitanceMatrix_inter_gap m hs₁ hs₁₂
    ⟨hspec, hgap⟩ ⟨hmem.2, hmem.1⟩

/-- For any compact neighborhood `[λ₀ - ζ, λ₀ + ζ] ⊂ Γ`, eventually `defectGapEigenvalue m s₁ s₂`
lies in `(λ₀ - ζ, λ₀ + ζ)` and belongs to the spectrum. -/
theorem eventually_defectGapEigenvalue_near_limit {s₁ s₂ ζ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hζ : 0 < ζ)
    (hsub : Set.Icc (defectGapLimit s₁ s₂ - ζ) (defectGapLimit s₁ s₂ + ζ) ⊆
      asymptoticSpectralGap s₁ s₂) :
    ∀ᶠ m : ℕ in atTop,
      defectGapEigenvalue m s₁ s₂ ∈ Set.Ioo (defectGapLimit s₁ s₂ - ζ) (defectGapLimit s₁ s₂ + ζ) ∧
        defectGapEigenvalue m s₁ s₂ ∈ asymptoticSpectralGap s₁ s₂ ∧
        defectGapEigenvalue m s₁ s₂ ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) := by
  filter_upwards [exists_eigenvalue_defectCapacitanceMatrix_near_limit hs₁ hs₁₂ hζ hsub]
    with m ⟨lam, hIoo, hspec⟩
  have hgap : lam ∈ asymptoticSpectralGap s₁ s₂ := hsub ⟨hIoo.1.le, hIoo.2.le⟩
  have heq := defectGapEigenvalue_eq_of_mem hs₁ hs₁₂ hgap hspec
  rw [← heq]
  exact ⟨hIoo, hgap, hspec⟩

/-- Convergence `defectGapEigenvalue m s₁ s₂ → defectGapLimit s₁ s₂` as `m → ∞`. -/
theorem tendsto_defectGapEigenvalue {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    Tendsto (fun m : ℕ ↦ defectGapEigenvalue m s₁ s₂) atTop (nhds (defectGapLimit s₁ s₂)) := by
  set lam0 := defectGapLimit s₁ s₂
  have hmem : lam0 ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
    rw [← asymptoticSpectralGap_eq hs₁ hs₁₂]
    exact (defectGapLimit_mem_gap hs₁ hs₁₂).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ζ := min (ε / 2) (min (lam0 - 2 / s₂) (2 / s₁ - lam0) / 2)
  have hζ : 0 < ζ := lt_min (half_pos hε) (half_pos (lt_min (sub_pos.mpr hmem.1)
    (sub_pos.mpr hmem.2)))
  have hsub : Set.Icc (lam0 - ζ) (lam0 + ζ) ⊆ asymptoticSpectralGap s₁ s₂ := fun t ht ↦ by
    rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo]
    have h1 : 2 * ζ ≤ lam0 - 2 / s₂ := by
      have : ζ ≤ min (lam0 - 2 / s₂) (2 / s₁ - lam0) / 2 := min_le_right _ _
      linarith [min_le_left (lam0 - 2 / s₂) (2 / s₁ - lam0)]
    have h2 : 2 * ζ ≤ 2 / s₁ - lam0 := by
      have : ζ ≤ min (lam0 - 2 / s₂) (2 / s₁ - lam0) / 2 := min_le_right _ _
      linarith [min_le_right (lam0 - 2 / s₂) (2 / s₁ - lam0)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [eventually_defectGapEigenvalue_near_limit hs₁ hs₁₂ hζ hsub]
    with m ⟨hIoo, _, _⟩
  rw [Real.dist_eq, abs_lt]
  have hζ_le : ζ ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩

private theorem strictMono_eigenvaluesInc_defect {m : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) :
    StrictMono (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc := by
  have hH := isHermitian_defectCapacitanceMatrix m s₁ s₂
  have hinj_of : ∀ {C : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ} (hC : C.IsHermitian),
      C = capacitanceMatrix (defectDimerSpacings m s₁ s₂) →
      Function.Injective hC.eigenvalues := by
    rintro C hC rfl
    exact (simple_eigenvalues_capacitanceMatrix (N := 4 * m + 1)
      (defectDimerSpacings_pos hs₁ hs₂)).2.1
  have hinj := hinj_of hH (defectCapacitanceMatrix_def m s₁ s₂)
  refine hH.eigenvaluesInc_mono.strictMono_of_injective fun i j hij ↦ ?_
  rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def,
    ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH i.rev,
    ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH j.rev] at hij
  exact Fin.rev_inj.mp ((Fintype.equivOfCardEq _).injective (hinj hij))

private theorem mem_spectrum_of_eigenvaluesInc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvaluesInc i ∈ spectrum ℝ A := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero,
    hA.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
  exact ⟨i.rev, Finset.mem_val.mpr (Finset.mem_univ _),
    by simp [Matrix.IsHermitian.eigenvaluesInc_def]⟩

private theorem exists_eigenvaluesInc_eq_of_mem_spectrum {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ A) :
    ∃ i : Fin (Fintype.card (Fin n)), hA.eigenvaluesInc i = lam := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero,
    hA.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hlam
  obtain ⟨k, _, hk⟩ := hlam
  exact ⟨k.rev, by simpa [Matrix.IsHermitian.eigenvaluesInc_def] using hk⟩

private theorem zero_mem_spectrum_capacitanceMatrix {N : ℕ} [NeZero N] (s : Fin (N - 1) → ℝ) :
    0 ∈ spectrum ℝ (capacitanceMatrix s) := by
  have hdet : ((0 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - capacitanceMatrix s).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨(1 : Fin N → ℝ), fun h0 ↦ ?_, ?_⟩
    · have := congrFun h0 (0 : Fin N); simp at this
    · rw [Matrix.sub_mulVec, zero_smul, Matrix.zero_mulVec, zero_sub,
        capacitanceMatrix_mulVec_one, neg_zero]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly]
  change Polynomial.evalRingHom (0 : ℝ) (capacitanceMatrix s).charmatrix.det = 0
  rw [RingHom.map_det]
  convert hdet using 2
  ext i j
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_boole]
  by_cases hij : i = j <;> simp [hij]

private theorem two_div_s1_lt_eigenvaluesInc_last_defect {m : ℕ} (hm : 1 ≤ m) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    2 / s₁ + 1 / (2 * s₂) ≤
      (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc
        ⟨4 * m, by simp⟩ := by
  let hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  let x : Fin (4 * m + 1) → ℝ := fun k ↦ if k.1 = 0 then 1 else if k.1 = 1 then -1 else 0
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 ⟨0, by omega⟩; simp [x] at this
  have hx_dot : x ⬝ᵥ x = 2 := by
    let i₀ : Fin (4 * m + 1) := ⟨0, by omega⟩
    let i₁ : Fin (4 * m + 1) := ⟨1, by omega⟩
    have hi01 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega, Finset.mem_univ _⟩
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ hi01]
    have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, x j * x j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        have h0 : j.1 ≠ 0 := fun h ↦ hj.2.1 (Fin.ext (by dsimp [i₀]; exact h))
        have h1 : j.1 ≠ 1 := fun h ↦ hj.1 (Fin.ext (by dsimp [i₁]; exact h))
        simp only [x, h0, h1, ↓reduceIte, zero_mul]
    have hx0 : x i₀ = 1 := by simp [x, i₀]
    have hx1 : x i₁ = -1 := by simp [x, i₁]
    rw [hrest, hx0, hx1]; norm_num
  have hAx_dot : x ⬝ᵥ (defectCapacitanceMatrix m s₁ s₂ *ᵥ x) = 4 / s₁ + 1 / s₂ := by
    rw [defectCapacitanceMatrix_def, dotProduct_capacitanceMatrix_mulVec]
    let e₀ : Fin (4 * m) := ⟨0, by omega⟩
    let e₁ : Fin (4 * m) := ⟨1, by omega⟩
    have he01 : e₁ ∈ Finset.univ.erase e₀ := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [e₀, e₁] at this; omega, Finset.mem_univ _⟩
    let f : Fin (4 * m) → ℝ := fun e ↦
      (defectDimerSpacings m s₁ s₂ e)⁻¹ * (x ⟨e.1, by omega⟩ - x ⟨e.1 + 1, by omega⟩) ^ 2
    change ∑ e : Fin (4 * m), f e = 4 / s₁ + 1 / s₂
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ e₀),
      ← Finset.add_sum_erase (Finset.univ.erase e₀) f he01]
    have hrest : ∑ e ∈ (Finset.univ.erase e₀).erase e₁, f e = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at he
        have h0 : e.1 ≠ 0 := fun h ↦ he.2.1 (Fin.ext h)
        have h1 : e.1 ≠ 1 := fun h ↦ he.1 (Fin.ext h)
        have hxA : x ⟨e.1, by omega⟩ = 0 := by
          simp only [x, h0, h1, ↓reduceIte]
        have hxB : x ⟨e.1 + 1, by omega⟩ = 0 := by
          have h0' : e.1 + 1 ≠ 0 := by omega
          have h1' : e.1 + 1 ≠ 1 := by omega
          simp only [x, h0', h1', ↓reduceIte]
        simp [f, hxA, hxB]
    have hs0 : defectDimerSpacings m s₁ s₂ e₀ = s₁ := by
      simp [defectDimerSpacings_apply, e₀, show 0 < 2 * m by omega]
    have hs1 : defectDimerSpacings m s₁ s₂ e₁ = s₂ := by
      simp [defectDimerSpacings_apply, e₁, show 1 < 2 * m by omega, Nat.even_iff]
    have hf0 : f e₀ = 4 * s₁⁻¹ := by
      have hx0 : x ⟨e₀.1, by omega⟩ = 1 := by simp [x, e₀]
      have hx1 : x ⟨e₀.1 + 1, by omega⟩ = -1 := by simp [x, e₀]
      dsimp only [f]; rw [hs0, hx0, hx1]; ring
    have hf1 : f e₁ = s₂⁻¹ := by
      have hx0 : x ⟨e₁.1, by omega⟩ = -1 := by simp [x, e₁]
      have hx1 : x ⟨e₁.1 + 1, by omega⟩ = 0 := by simp [x, e₁]
      dsimp only [f]; rw [hs1, hx0, hx1]; ring
    rw [hrest, hf0, hf1, add_zero]; ring
  have hray : Matrix.rayleighQuotient (defectCapacitanceMatrix m s₁ s₂) x =
      2 / s₁ + 1 / (2 * s₂) := by
    rw [Matrix.rayleighQuotient_def, hAx_dot, hx_dot]
    have := hs₁.ne'; have := hs₂.ne'; field_simp; ring
  have hlast := Matrix.IsHermitian.rayleighQuotient_le_eigenvaluesInc_last hC hx_ne
  rw [hray] at hlast
  convert hlast using 2
  exact Fin.ext (by simp)

/-- For any `1 ≤ m` and `0 < s₁ < s₂`, an eigenvalue `lam ∈ Γ` of `defectCapacitanceMatrix m s₁ s₂`
occurs at a unique strictly interior sorted index `i` (`0 < i.1 ∧ i.1 + 1 < 4*m + 1`), with
adjacent eigenvalues lying outside `Γ` (`λ_{i-1} ≤ 2 / s₂` and `2 / s₁ ≤ λ_{i+1}`). -/
theorem defectGapEigenvalue_index_interior {m : ℕ} (hm : 1 ≤ m) {s₁ s₂ lam : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂) (hgap : lam ∈ asymptoticSpectralGap s₁ s₂)
    (hspec : lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) :
    let hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
    ∃! i : Fin (Fintype.card (Fin (4 * m + 1))), hC.eigenvaluesInc i = lam ∧
      ∃ (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))),
        hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩ ≤ 2 / s₂ ∧
        2 / s₁ ≤ hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩ ∧
        min (lam - 2 / s₂) (2 / s₁ - lam) ≤ unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁ := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  have hstrict : StrictMono hC.eigenvaluesInc :=
    strictMono_eigenvaluesInc_defect hs₁ hs₂
  obtain ⟨i, hi_eq⟩ := exists_eigenvaluesInc_eq_of_mem_spectrum hC hspec
  have hgap_ioo : lam ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
    rwa [← asymptoticSpectralGap_eq hs₁ hs₁₂]
  have hi₀ : 0 < i.1 := by
    have hzero_spec : (0 : ℝ) ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) := by
      rw [defectCapacitanceMatrix_def]
      exact zero_mem_spectrum_capacitanceMatrix (N := 4 * m + 1) (defectDimerSpacings m s₁ s₂)
    obtain ⟨k₀, hk₀⟩ := exists_eigenvaluesInc_eq_of_mem_spectrum hC hzero_spec
    have h0_le : (0 : ℝ) ≤ hC.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
      have hpsd : (defectCapacitanceMatrix m s₁ s₂).PosSemidef := by
        rw [defectCapacitanceMatrix_def]
        exact posSemidef_capacitanceMatrix (defectDimerSpacings_pos hs₁ hs₂)
      exact hpsd.eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩
    have h_le0 : hC.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ 0 := by
      rw [← hk₀]; exact hC.eigenvaluesInc_mono (Fin.zero_le k₀)
    have hi_ne0 : i ≠ ⟨0, Fintype.card_pos⟩ := fun h0 ↦ by
      have hlam0 : lam = 0 := by rw [← hi_eq, h0]; linarith
      linarith [hgap_ioo.1, show (0 : ℝ) < 2 / s₂ by positivity]
    exact Nat.pos_of_ne_zero fun h0 ↦ hi_ne0 (Fin.ext h0)
  have hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1)) := by
    have hlast := two_div_s1_lt_eigenvaluesInc_last_defect hm hs₁ hs₂
    have hlt_last : hC.eigenvaluesInc i < hC.eigenvaluesInc ⟨4 * m, by simp⟩ := by
      rw [hi_eq]; linarith [hgap_ioo.2, show (0 : ℝ) < 1 / (2 * s₂) by positivity]
    have hlt_idx : i < ⟨4 * m, by simp⟩ := hstrict.lt_iff_lt.mp hlt_last
    have hcard : Fintype.card (Fin (4 * m + 1)) = 4 * m + 1 := Fintype.card_fin _
    have hlt_val : i.1 < 4 * m := hlt_idx
    omega
  have hprev_le : hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩ ≤ 2 / s₂ := by
    by_contra! hgt
    have hlt_lam : hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩ < lam := by
      rw [← hi_eq]; exact hstrict (by change i.1 - 1 < i.1; omega)
    have hprev_gap : hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩ ∈ asymptoticSpectralGap s₁ s₂ := by
      rw [asymptoticSpectralGap_eq hs₁ hs₁₂]; exact ⟨hgt, hlt_lam.trans hgap_ioo.2⟩
    have hprev_spec := mem_spectrum_of_eigenvaluesInc hC ⟨i.1 - 1, by omega⟩
    have heq := subsingleton_spectrum_defectCapacitanceMatrix_inter_gap m hs₁ hs₁₂
      ⟨hprev_spec, hprev_gap⟩ ⟨hspec, hgap⟩
    linarith
  have hnext_ge : 2 / s₁ ≤ hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩ := by
    by_contra! hlt
    have hlam_lt : lam < hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩ := by
      rw [← hi_eq]; exact hstrict (by change i.1 < i.1 + 1; omega)
    have hnext_gap : hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩ ∈ asymptoticSpectralGap s₁ s₂ := by
      rw [asymptoticSpectralGap_eq hs₁ hs₁₂]; exact ⟨hgap_ioo.1.trans hlam_lt, hlt⟩
    have hnext_spec := mem_spectrum_of_eigenvaluesInc hC ⟨i.1 + 1, hi₁⟩
    have heq := subsingleton_spectrum_defectCapacitanceMatrix_inter_gap m hs₁ hs₁₂
      ⟨hnext_spec, hnext_gap⟩ ⟨hspec, hgap⟩
    linarith
  have hgap_ge :
      min (lam - 2 / s₂) (2 / s₁ - lam) ≤ unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁ := by
    rw [unperturbedEigenvalueGap_def]
    refine le_min ?_ ?_
    · rw [abs_of_nonpos (sub_nonpos.mpr (hC.eigenvaluesInc_mono
        (show i ≤ ⟨i.1 + 1, hi₁⟩ from Nat.le_succ _))), hi_eq]
      linarith [min_le_right (lam - 2 / s₂) (2 / s₁ - lam), hnext_ge]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hC.eigenvaluesInc_mono
        (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i from Nat.sub_le _ _))), hi_eq]
      linarith [min_le_left (lam - 2 / s₂) (2 / s₁ - lam), hprev_le]
  exact ⟨i, ⟨hi_eq, hi₀, hi₁, hprev_le, hnext_ge, hgap_ge⟩, fun j hj ↦ hstrict.injective
    (hj.1.trans hi_eq.symm)⟩

/-- Canonical sorted eigenvalue index of `defectGapEigenvalue m s₁ s₂`. -/
noncomputable def defectGapIndex (m : ℕ) (s₁ s₂ : ℝ) :
    Fin (Fintype.card (Fin (4 * m + 1))) :=
  let hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  @dite _ (∃ i : Fin (Fintype.card (Fin (4 * m + 1))),
      hC.eigenvaluesInc i = defectGapEigenvalue m s₁ s₂)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ ⟨0, Fintype.card_pos⟩)

/-- Canonical `ℓ²`-normalized unit eigenvector of `defectCapacitanceMatrix m s₁ s₂` corresponding
to `defectGapEigenvalue m s₁ s₂`. -/
noncomputable def defectGapEigenvector (m : ℕ) (s₁ s₂ : ℝ) :
    EuclideanSpace ℝ (Fin (4 * m + 1)) :=
  (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvectorBasis₀
    (defectGapIndex m s₁ s₂).rev

theorem norm_defectGapEigenvector (m : ℕ) (s₁ s₂ : ℝ) :
    ‖defectGapEigenvector m s₁ s₂‖ = 1 :=
  (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvectorBasis₀.orthonormal.1 _

private lemma defectGapEigenvector_ne_zero (m : ℕ) (s₁ s₂ : ℝ) :
    (defectGapEigenvector m s₁ s₂).ofLp ≠ 0 := fun h0 ↦ by
  have hn := norm_defectGapEigenvector m s₁ s₂
  rw [show defectGapEigenvector m s₁ s₂ = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
  exact zero_ne_one hn

theorem defectGapIndex_spec {m : ℕ} {s₁ s₂ : ℝ}
    (h : ∃ lam : ℝ, lam ∈ asymptoticSpectralGap s₁ s₂ ∧
      lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) :
    (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc (defectGapIndex m s₁ s₂) =
      defectGapEigenvalue m s₁ s₂ := by
  have hmem := defectGapEigenvalue_mem_of_exists h
  have hex := exists_eigenvaluesInc_eq_of_mem_spectrum
    (isHermitian_defectCapacitanceMatrix m s₁ s₂) hmem.2
  dsimp only [defectGapIndex]
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem defectCapacitanceMatrix_mulVec_defectGapEigenvector {m : ℕ} {s₁ s₂ : ℝ}
    (h : ∃ lam : ℝ, lam ∈ asymptoticSpectralGap s₁ s₂ ∧
      lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) :
    defectCapacitanceMatrix m s₁ s₂ *ᵥ (defectGapEigenvector m s₁ s₂).ofLp =
      defectGapEigenvalue m s₁ s₂ • (defectGapEigenvector m s₁ s₂).ofLp := by
  have hm := (isHermitian_defectCapacitanceMatrix m s₁ s₂).mulVec_eigenvectorBasis₀
    (defectGapIndex m s₁ s₂).rev
  rwa [← Matrix.IsHermitian.eigenvaluesInc_def, defectGapIndex_spec h] at hm

/-- Endpoint symmetry for eigenvectors of `defectCapacitanceMatrix`: `|v (4m)| = |v 0|`. -/
theorem abs_eigenvector_rev_last_eq_zero {m : ℕ} (hm : 1 ≤ m) {s₁ s₂ lam : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) {v : Fin (4 * m + 1) → ℝ} (hv_nz : v ≠ 0)
    (hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v) :
    |v ⟨4 * m, by omega⟩| = |v ⟨0, by omega⟩| := by
  obtain ⟨⟨c, _, σ, _, hprof⟩, _, _⟩ := eigenvectors_of_defectCapacitanceMatrix hm hs₁ hs₁₂ hv_nz hv
  have h0 := congrFun hprof ⟨0, by omega⟩
  have hlast := congrFun hprof ⟨4 * m, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply,
    show (0 : ℕ) ≤ 2 * m by omega, ↓reduceDIte, show ¬ (4 * m ≤ 2 * m) by omega,
    Nat.sub_self] at h0 hlast
  rw [h0, hlast, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul]

/-! ## Uniform Exponential Localisation of Gap Eigenvectors and Resonator Modes -/

private theorem defectCapacitanceMatrix_interior_row_abs_le {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ lam δ_α : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hδα : 0 < δ_α)
    (hlam : δ_α ≤ alphaParam s₁ s₂ - lam) {v : Fin (4 * m + 1) → ℝ}
    (hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v) {p : ℕ} (hp1 : 1 ≤ p)
    (hp2 : p < 4 * m) (hp_ne : p ≠ 2 * m) :
    |v ⟨p, by omega⟩| ≤ ((s₁⁻¹ + s₂⁻¹) / δ_α) *
      max |v ⟨p - 1, by omega⟩| |v ⟨p + 1, by omega⟩| := by
  let ip : Fin (4 * m + 1) := ⟨p, by omega⟩
  let eL : Fin (4 * m) := ⟨p - 1, by omega⟩
  let eR : Fin (4 * m) := ⟨p, hp2⟩
  have hrow := congrFun hv ip
  rw [defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_apply_flux] at hrow
  have hp_pos : 0 < ip.1 := hp1
  have hp_lt : ip.1 < 4 * m + 1 - 1 := hp2
  simp only [hp_pos, hp_lt, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hrow
  have hs_sum : (defectDimerSpacings m s₁ s₂ eL)⁻¹ + (defectDimerSpacings m s₁ s₂ eR)⁻¹ =
      alphaParam s₁ s₂ := by
    have hpar : Even (p - 1) ↔ ¬ Even p := by rw [Nat.even_iff, Nat.even_iff]; omega
    by_cases hlt : p < 2 * m
    · have hlt1 : p - 1 < 2 * m := by omega
      by_cases he : Even p <;>
        simp [defectDimerSpacings_apply, eL, eR, hlt, hlt1, hpar, he, alphaParam_apply, add_comm]
    · have hn1 : ¬ (p - 1 < 2 * m) := by omega
      by_cases he : Even p <;>
        simp [defectDimerSpacings_apply, eL, eR, hlt, hn1, hpar, he, alphaParam_apply, add_comm]
  have heL_nn : 0 ≤ (defectDimerSpacings m s₁ s₂ eL)⁻¹ :=
    inv_nonneg.mpr (defectDimerSpacings_pos hs₁ hs₂ eL).le
  have heR_nn : 0 ≤ (defectDimerSpacings m s₁ s₂ eR)⁻¹ :=
    inv_nonneg.mpr (defectDimerSpacings_pos hs₁ hs₂ eR).le
  have halg : (alphaParam s₁ s₂ - lam) * v ip =
      (defectDimerSpacings m s₁ s₂ eL)⁻¹ * v ⟨p - 1, by omega⟩ +
        (defectDimerSpacings m s₁ s₂ eR)⁻¹ * v ⟨p + 1, by omega⟩ := by
    change (defectDimerSpacings m s₁ s₂ eL)⁻¹ * (v ip - v ⟨p - 1, by omega⟩) +
      (defectDimerSpacings m s₁ s₂ eR)⁻¹ * (v ip - v ⟨p + 1, by omega⟩) = lam * v ip at hrow
    linear_combination hrow - v ip * hs_sum
  have hmul_le : δ_α * |v ip| ≤ (s₁⁻¹ + s₂⁻¹) *
      max |v ⟨p - 1, by omega⟩| |v ⟨p + 1, by omega⟩| := calc
    δ_α * |v ip| ≤ (alphaParam s₁ s₂ - lam) * |v ip| :=
        mul_le_mul_of_nonneg_right hlam (abs_nonneg _)
    _ = |(alphaParam s₁ s₂ - lam) * v ip| := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hδα hlam)]
    _ ≤ |(defectDimerSpacings m s₁ s₂ eL)⁻¹ * v ⟨p - 1, by omega⟩| +
          |(defectDimerSpacings m s₁ s₂ eR)⁻¹ * v ⟨p + 1, by omega⟩| := by
        rw [halg]; exact abs_add_le _ _
    _ = (defectDimerSpacings m s₁ s₂ eL)⁻¹ * |v ⟨p - 1, by omega⟩| +
          (defectDimerSpacings m s₁ s₂ eR)⁻¹ * |v ⟨p + 1, by omega⟩| := by
        rw [abs_mul, abs_mul, abs_of_nonneg heL_nn, abs_of_nonneg heR_nn]
    _ ≤ (defectDimerSpacings m s₁ s₂ eL)⁻¹ * max |v ⟨p - 1, by omega⟩| |v ⟨p + 1, by omega⟩| +
          (defectDimerSpacings m s₁ s₂ eR)⁻¹ * max |v ⟨p - 1, by omega⟩| |v ⟨p + 1, by omega⟩| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) heL_nn)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) heR_nn)
    _ = (s₁⁻¹ + s₂⁻¹) * max |v ⟨p - 1, by omega⟩| |v ⟨p + 1, by omega⟩| := by
        rw [← add_mul, hs_sum, alphaParam_apply]
  rw [div_mul_eq_mul_div, le_div_iff₀' hδα]
  exact hmul_le

private theorem gap_compact_uniform_decay {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    let lam0 := defectGapLimit s₁ s₂
    let ζ := min (lam0 - 2 / s₂) (alphaParam s₁ s₂ - lam0) / 2
    0 < ζ ∧ Set.Icc (lam0 - ζ) (lam0 + ζ) ⊆ asymptoticSpectralGap s₁ s₂ ∧
    ∃ (m₀ : ℕ), ∃ C_e > 0, ∃ γ > 0, 1 ≤ m₀ ∧ ∀ (m : ℕ), m₀ ≤ m → ∀ (lam : ℝ),
      lam ∈ Set.Icc (lam0 - ζ) (lam0 + ζ) → ∀ (v : Fin (4 * m + 1) → ℝ),
        v ≠ 0 → defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v →
          0 < |v ⟨2 * m, by omega⟩| ∧
          ∀ i : Fin (4 * m + 1),
            |v i| ≤ C_e * Real.exp (-γ * |(i.1 : ℝ) - (2 * m : ℝ)|) * |v ⟨2 * m, by omega⟩| := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set α := alphaParam s₁ s₂
  set β₁ := beta1 s₁
  set β₂ := beta2 s₂
  set lam0 := defectGapLimit s₁ s₂
  have hβ₁ : β₁ ≠ 0 := by simp [β₁, beta1_apply, hs₁.ne']
  have hβ₂ : β₂ ≠ 0 := by simp [β₂, beta2_apply, hs₂.ne']
  have hmem := (defectGapLimit_mem_gap hs₁ hs₁₂).1
  set ζ := min (lam0 - 2 / s₂) (α - lam0) / 2
  have hζ : 0 < ζ := half_pos (lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2))
  let K : Set ℝ := Set.Icc (lam0 - ζ) (lam0 + ζ)
  have hK_Ioo : K ⊆ Set.Ioo (2 / s₂) α := fun t ht ↦ by
    have h1 : 2 * ζ ≤ lam0 - 2 / s₂ := by
      dsimp [ζ]; linarith [min_le_left (lam0 - 2 / s₂) (α - lam0)]
    have h2 : 2 * ζ ≤ α - lam0 := by
      dsimp [ζ]; linarith [min_le_right (lam0 - 2 / s₂) (α - lam0)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hα_lt : α < 2 / s₁ := by
    simp only [α, alphaParam_apply, div_eq_mul_inv]
    linarith [inv_strictAnti₀ hs₁ hs₁₂]
  have hK_gap : K ⊆ asymptoticSpectralGap s₁ s₂ := fun t ht ↦ by
    rw [asymptoticSpectralGap_eq hs₁ hs₁₂]
    exact ⟨(hK_Ioo ht).1, (hK_Ioo ht).2.trans hα_lt⟩
  have hK_comp : IsCompact K := isCompact_Icc
  have hK_ne : K.Nonempty := ⟨lam0, ⟨by linarith, by linarith⟩⟩
  let μf : ℝ → ℝ := fun t ↦ yMap β₁ β₂ (t - α)
  let rf : ℝ → ℝ := fun t ↦ μf t - Real.sqrt (μf t ^ 2 - 1)
  let absrf : ℝ → ℝ := fun t ↦ |rf t|
  let numA : ℝ → ℝ := fun t ↦ evenProfileInitC1 s₁ s₂ t * rf t - evenProfileInitC2 s₁ s₂ t
  let numB : ℝ → ℝ := fun t ↦ evenProfileInitC2 s₁ s₂ t * rf t - evenProfileInitC1 s₁ s₂ t
  let qf : ℝ → ℝ := fun t ↦ |numA t| / |numB t|
  have hμ_cont : Continuous μf := by
    dsimp [μf]; simp only [yMap_apply]
    fun_prop (disch := exact mul_ne_zero (mul_ne_zero two_ne_zero hβ₁) hβ₂)
  have hrf_cont : Continuous rf := hμ_cont.sub ((hμ_cont.pow 2).sub continuous_const).sqrt
  have habsrf_cont : Continuous absrf := hrf_cont.abs
  have hc1_cont : Continuous (evenProfileInitC1 s₁ s₂) := by
    simp only [evenProfileInitC1_def]; fun_prop
  have hc2_cont : Continuous (evenProfileInitC2 s₁ s₂) := by
    simp only [evenProfileInitC2_def, qHat_one, yMap_apply,
      show alphaParam s₁ s₂ = α from rfl, show beta1 s₁ = β₁ from rfl,
      show beta2 s₂ = β₂ from rfl]
    have hdiv_ne : β₂ / β₁ ≠ 0 := div_ne_zero hβ₂ hβ₁
    have hden_ne : 2 * β₁ * β₂ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hβ₁) hβ₂
    fun_prop (disch := first | exact hdiv_ne | exact hden_ne)
  have hμ_lt : ∀ t ∈ K, μf t < -1 := fun t ht ↦ by
    have ht' := hK_gap ht
    rw [asymptoticSpectralGap_eq hs₁ hs₁₂] at ht'
    have hIcc : t ∈ Set.Icc 0 (2 / s₁ + 2 / s₂) :=
      ⟨(by positivity : (0 : ℝ) ≤ 2 / s₂).trans ht'.1.le,
        ht'.2.le.trans (by linarith [show 0 < 2 / s₂ by positivity])⟩
    exact (yMap_defect_gap_iff hs₁ hs₁₂ hIcc).2.mpr (hK_gap ht)
  have hnumB_ne : ∀ t ∈ K, numB t ≠ 0 := fun t ht ↦ by
    have hμt := hμ_lt t ht
    have hW2 : Real.sqrt (μf t ^ 2 - 1) ^ 2 = μf t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hr_eq : rf t ^ 2 - 2 * μf t * rf t + 1 = 0 := by
      dsimp [rf]; linear_combination hW2
    have hr_lt : rf t < -1 := by
      have : 0 < Real.sqrt (μf t ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
      dsimp [rf]; linarith
    exact evenProfile_hyperbolic_num_ne_zero hs₁ hs₁₂ (hK_gap ht) (hK_Ioo ht).2.ne hr_eq hr_lt
  have hqf_cont : ContinuousOn qf K := fun t ht ↦
    ((hc1_cont.mul hrf_cont).sub hc2_cont).abs.continuousAt.div
      (((hc2_cont.mul hrf_cont).sub hc1_cont).abs.continuousAt)
      (abs_ne_zero.mpr (hnumB_ne t ht)) |>.continuousWithinAt
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := hK_comp.exists_isMinOn hK_ne habsrf_cont.continuousOn
  obtain ⟨t_max, _, ht_max⟩ := hK_comp.exists_isMaxOn hK_ne habsrf_cont.continuousOn
  obtain ⟨t_q, _, ht_q⟩ := hK_comp.exists_isMaxOn hK_ne hqf_cont
  set r_min := absrf t_min
  set r_max := absrf t_max
  set M_q := qf t_q
  have hr_min_gt : 1 < r_min := by
    have hμt := hμ_lt t_min ht_min_mem
    have : 0 < Real.sqrt (μf t_min ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hlt : rf t_min < -1 := by dsimp [rf]; linarith
    rw [show r_min = |rf t_min| from rfl, abs_of_neg (by linarith)]; linarith
  have hr_min_pos : 0 < r_min := zero_lt_one.trans hr_min_gt
  have hM_q_nn : 0 ≤ M_q := div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hinv_pow : Tendsto (fun m : ℕ ↦ M_q * r_min⁻¹ ^ (2 * m - 1)) atTop (nhds 0) := by
    have hlt1 : r_min⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_min_gt
    have ht1 : Tendsto (fun k : ℕ ↦ r_min⁻¹ ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr_min_pos.le) hlt1
    have ht2 : Tendsto (fun m : ℕ ↦ 2 * m - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; refine ⟨b + 1, fun m hm ↦ by omega⟩
    rw [← mul_zero M_q]
    exact tendsto_const_nhds.mul (ht1.comp ht2)
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hinv_pow.eventually (Iio_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))
  set m₀ := max m₁ 1
  set γ := Real.log r_min / 2
  have hγ : 0 < γ := half_pos (Real.log_pos hr_min_gt)
  set δ_α := α - (lam0 + ζ)
  have hδ_α : 0 < δ_α := sub_pos.mpr (hK_Ioo ⟨by linarith, le_rfl⟩).2
  set C_even := 2 * (r_max * M_q + 1)
  have hC_even : 0 < C_even := by
    have : 0 ≤ r_max := abs_nonneg _
    positivity
  set C_odd := ((s₁⁻¹ + s₂⁻¹) / δ_α) * (C_even * Real.sqrt r_min)
  have hC_odd : 0 < C_odd := by
    have hrt : 0 < Real.sqrt r_min := Real.sqrt_pos.mpr hr_min_pos
    positivity
  set C_e := max C_even C_odd
  have hC_e : 0 < C_e := lt_max_of_lt_left hC_even
  refine ⟨hζ, hK_gap, m₀, C_e, hC_e, γ, hγ, le_max_right _ _, fun m hm lam hlam v hv_nz hv ↦ ?_⟩
  have hm_ge1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm_ge_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hμt := hμ_lt lam hlam
  have hμ_sq : 1 < μf lam ^ 2 := by nlinarith
  obtain ⟨σ, -, -, hhyp, -, -⟩ :=
    defectCapacitanceMatrix_eigenvector_trichotomy hm_ge1 hs₁ hs₁₂ hv_nz hv
  obtain ⟨hr_lt, -, hr_eq, -, heven_idx, -⟩ := hhyp hμ_sq
  set r := rf lam
  set s := v ⟨0, by omega⟩ / (α - lam)
  set c₁ := s * evenProfileInitC1 s₁ s₂ lam
  set c₂ := s * evenProfileInitC2 s₁ s₂ lam
  set A := r ^ (1 - (m : ℤ)) * (c₁ * r - c₂) / (r ^ 2 - 1)
  set B := r ^ (m : ℤ) * (c₂ * r - c₁) / (r ^ 2 - 1)
  have hr_abs_ge : r_min ≤ |r| := ht_min hlam
  have hr_abs_le : |r| ≤ r_max := ht_max hlam
  have hr_nz : r ≠ 0 := by linarith
  have hr2_ne : r ^ 2 - 1 ≠ 0 := by nlinarith
  have hB_nz : B ≠ 0 := by
    dsimp [B]
    exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ hr_nz) (by
      rw [show c₂ * r - c₁ = s * numB lam by dsimp [c₁, c₂, numB]; ring]
      refine mul_ne_zero (div_ne_zero ?_ (sub_ne_zero.mpr (hK_Ioo hlam).2.ne')) (hnumB_ne lam hlam)
      exact fun h0 ↦ hv_nz (eq_zero_of_mulVec_eq_smul_of_tridiagonal (by omega)
        (defectCapacitanceMatrix m s₁ s₂)
        (fun a b hab ↦ by
          rw [defectCapacitanceMatrix_def]
          exact capacitanceMatrix_eq_zero_of_dist _ (fun h ↦ by have := congrArg Fin.val h; omega)
            (by omega) (by omega))
        (fun e ↦ by
          rw [defectCapacitanceMatrix_def, capacitanceMatrix_superdiag]
          exact neg_ne_zero.mpr (inv_ne_zero (defectDimerSpacings_pos hs₁ hs₂ e).ne'))
        hv h0))) hr2_ne
  have hA_eq : |A| = |r| ^ (1 - 2 * (m : ℤ)) * qf lam * |B| := by
    have hnumB_nz := hnumB_ne lam hlam
    have hsplitA : c₁ * r - c₂ = s * numA lam := by dsimp [c₁, c₂, numA]; ring
    have hsplitB : c₂ * r - c₁ = s * numB lam := by dsimp [c₁, c₂, numB]; ring
    have hpow : r ^ (1 - (m : ℤ)) = r ^ (1 - 2 * (m : ℤ)) * r ^ (m : ℤ) := by
      rw [← zpow_add₀ hr_nz]; congr 1; ring
    have hdiv : A = r ^ (1 - 2 * (m : ℤ)) * (numA lam / numB lam) * B := by
      dsimp only [A, B]; rw [hsplitA, hsplitB, hpow]; field_simp [hr2_ne, hnumB_nz]
    rw [hdiv, abs_mul, abs_mul, abs_zpow, abs_div]
  have hA_le_halfB : |A| ≤ |B| / 2 := by
    have hpow_le : |r| ^ (1 - 2 * (m : ℤ)) ≤ r_min ^ (1 - 2 * (m : ℤ)) := by
      have hexp : 1 - 2 * (m : ℤ) = -((2 * m - 1 : ℕ) : ℤ) := by omega
      rw [hexp, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow,
        ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg r))
        (inv_anti₀ hr_min_pos hr_abs_ge) _
    have hqf_le : qf lam ≤ M_q := ht_q hlam
    have hm1' := hm₁ m hm_ge_m1
    have hr_pow_eq : r_min ^ (1 - 2 * (m : ℤ)) = r_min⁻¹ ^ (2 * m - 1) := by
      rw [show (1 - 2 * (m : ℤ)) = -((2 * m - 1 : ℕ) : ℤ) by omega, _root_.zpow_neg,
        zpow_natCast, inv_pow]
    have hcoef : |r| ^ (1 - 2 * (m : ℤ)) * qf lam ≤ 1 / 2 := calc
      |r| ^ (1 - 2 * (m : ℤ)) * qf lam
          ≤ r_min ^ (1 - 2 * (m : ℤ)) * M_q :=
        mul_le_mul hpow_le hqf_le (div_nonneg (abs_nonneg _) (abs_nonneg _))
          (zpow_nonneg hr_min_pos.le _)
      _ = M_q * r_min⁻¹ ^ (2 * m - 1) := by rw [hr_pow_eq, mul_comm]
      _ ≤ 1 / 2 := hm1'.le
    rw [hA_eq, div_eq_mul_one_div, mul_comm |B|]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg B)
  have hv_mid_eq : v ⟨2 * m, by omega⟩ = A + B := by
    have h0 := (heven_idx 0 (by omega)).1
    simpa [Nat.mul_zero, Nat.sub_zero, zpow_zero, mul_one] using h0
  have hv_mid_ge : |B| / 2 ≤ |v ⟨2 * m, by omega⟩| := by
    rw [hv_mid_eq]
    have htri := abs_sub_abs_le_abs_sub B (-A)
    rw [abs_neg, sub_neg_eq_add, add_comm] at htri
    linarith
  have hv_mid_pos : 0 < |v ⟨2 * m, by omega⟩| := lt_of_lt_of_le (half_pos (abs_pos.mpr hB_nz))
    hv_mid_ge
  have heven_bound : ∀ j : ℕ, (hj : j ≤ m) →
      |v ⟨2 * m - 2 * j, by omega⟩| ≤
        C_even * Real.exp (-γ * (2 * (j : ℝ))) * |v ⟨2 * m, by omega⟩| ∧
      |v ⟨2 * m + 2 * j, by omega⟩| ≤
        C_even * Real.exp (-γ * (2 * (j : ℝ))) * |v ⟨2 * m, by omega⟩| := by
    intro j hj
    have hexp_r : Real.exp (-γ * (2 * (j : ℝ))) = r_min ^ (-(j : ℤ)) := by
      rw [show -γ * (2 * (j : ℝ)) = Real.log r_min * ((-(j : ℤ) : ℤ) : ℝ) by
          dsimp [γ]; push_cast; ring,
        Real.exp_mul, Real.exp_log hr_min_pos, Real.rpow_intCast]
    have hrj_le : |r| ^ (-(j : ℤ)) ≤ r_min ^ (-(j : ℤ)) := by
      rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg r))
        (inv_anti₀ hr_min_pos hr_abs_ge) j
    have hArj_le : |A * r ^ (j : ℤ)| ≤ (r_max * M_q) * |B| * |r| ^ (-(j : ℤ)) := by
      rw [abs_mul, abs_zpow, hA_eq]
      have hpow_split : |r| ^ (1 - 2 * (m : ℤ)) * |r| ^ (j : ℤ) =
          |r| ^ (1 + 2 * (j : ℤ) - 2 * (m : ℤ)) * |r| ^ (-(j : ℤ)) := by
        rw [← zpow_add₀ (abs_ne_zero.mpr hr_nz), ← zpow_add₀ (abs_ne_zero.mpr hr_nz)]
        congr 1; ring
      have hpow1 : |r| ^ (1 + 2 * (j : ℤ) - 2 * (m : ℤ)) ≤ r_max := by
        have hle1 : 1 + 2 * (j : ℤ) - 2 * (m : ℤ) ≤ 1 := by omega
        exact (zpow_le_zpow_right₀ (by linarith : 1 ≤ |r|) hle1).trans
          (by simpa [zpow_one] using hr_abs_le)
      have hqf_le : qf lam ≤ M_q := ht_q hlam
      calc |r| ^ (1 - 2 * (m : ℤ)) * qf lam * |B| * |r| ^ (j : ℤ)
          = (|r| ^ (1 + 2 * (j : ℤ) - 2 * (m : ℤ)) * qf lam) * |B| * |r| ^ (-(j : ℤ)) := by
            linear_combination (qf lam * |B|) * hpow_split
        _ ≤ (r_max * M_q) * |B| * |r| ^ (-(j : ℤ)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hpow1 hqf_le (div_nonneg (abs_nonneg _) (abs_nonneg _))
                  (by positivity)) (abs_nonneg _)) (zpow_nonneg (abs_nonneg _) _)
    have htri_bd : |A * r ^ (j : ℤ) + B * r ^ (-(j : ℤ))| ≤
        C_even * Real.exp (-γ * (2 * (j : ℝ))) * |v ⟨2 * m, by omega⟩| := calc
      |A * r ^ (j : ℤ) + B * r ^ (-(j : ℤ))|
          ≤ |A * r ^ (j : ℤ)| + |B * r ^ (-(j : ℤ))| := abs_add_le _ _
      _ ≤ (r_max * M_q) * |B| * |r| ^ (-(j : ℤ)) + |B| * |r| ^ (-(j : ℤ)) := by
            have hBrj : |B * r ^ (-(j : ℤ))| = |B| * |r| ^ (-(j : ℤ)) := by
              rw [abs_mul, abs_zpow]
            rw [hBrj]; linarith [hArj_le]
      _ = (r_max * M_q + 1) * |r| ^ (-(j : ℤ)) * |B| := by ring
      _ ≤ (r_max * M_q + 1) * Real.exp (-γ * (2 * (j : ℝ))) * (2 * |v ⟨2 * m, by omega⟩|) := by
            rw [hexp_r]
            have hnn : 0 ≤ (r_max * M_q + 1) := by
              have : 0 ≤ r_max := abs_nonneg _
              positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrj_le hnn) (by linarith) (abs_nonneg _)
              (by positivity)
      _ = C_even * Real.exp (-γ * (2 * (j : ℝ))) * |v ⟨2 * m, by omega⟩| := by
            dsimp [C_even]; ring
    have hev_pair := heven_idx j hj
    refine ⟨?_, ?_⟩
    · rw [hev_pair.1]; exact htri_bd
    · rw [hev_pair.2, abs_mul, abs_neg_one_pow, one_mul]; exact htri_bd
  have hodd_step : ∀ {p k : ℕ} (hp1 : 1 ≤ p) (hp2 : p < 4 * m), p ≠ 2 * m → k + 1 ≤ m →
      |v ⟨p - 1, by omega⟩| ≤ C_even * Real.exp (-γ * (2 * (k : ℝ))) * |v ⟨2 * m, by omega⟩| →
      |v ⟨p + 1, by omega⟩| ≤ C_even * Real.exp (-γ * (2 * (k : ℝ))) * |v ⟨2 * m, by omega⟩| →
      |v ⟨p, by omega⟩| ≤ C_odd * Real.exp (-γ * (2 * (k : ℝ) + 1)) * |v ⟨2 * m, by omega⟩| := by
    intro p k hp1 hp2 hp_ne hk hL hR
    have hlam_δα : δ_α ≤ α - lam := by dsimp [δ_α, ζ]; linarith [hlam.2]
    have hrow := defectCapacitanceMatrix_interior_row_abs_le hm_ge1 hs₁ hs₂ hδ_α hlam_δα hv hp1
      hp2 hp_ne
    have hexp_split : Real.exp (-γ * (2 * (k : ℝ))) =
        Real.sqrt r_min * Real.exp (-γ * (2 * (k : ℝ) + 1)) := by
      have hrt : Real.sqrt r_min = Real.exp γ := by
        rw [Real.sqrt_eq_rpow, show r_min ^ (1 / 2 : ℝ) = (Real.exp (Real.log r_min)) ^ (1 / 2 : ℝ)
          by rw [Real.exp_log hr_min_pos], ← Real.exp_mul]
        congr 1; dsimp [γ]; ring
      rw [hrt, ← Real.exp_add]; congr 1; ring
    have hmax : max |v ⟨p - 1, by omega⟩| |v ⟨p + 1, by omega⟩| ≤
        C_even * Real.sqrt r_min * Real.exp (-γ * (2 * (k : ℝ) + 1)) * |v ⟨2 * m, by omega⟩| := by
      have hrew : C_even * Real.sqrt r_min * Real.exp (-γ * (2 * (k : ℝ) + 1)) *
          |v ⟨2 * m, by omega⟩| =
          C_even * Real.exp (-γ * (2 * (k : ℝ))) * |v ⟨2 * m, by omega⟩| := by
        rw [hexp_split]; ring
      rw [hrew]; exact max_le hL hR
    refine hrow.trans ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq ?_)
    dsimp [C_odd]; ring
  refine ⟨hv_mid_pos, fun i ↦ ?_⟩
  rcases le_or_gt i.1 (2 * m) with hle | hgt
  · by_cases hev : Even i.1
    · obtain ⟨k, hk⟩ := hev
      set j := m - k
      have hj : j ≤ m := by omega
      have hi_eq : i = ⟨2 * m - 2 * j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hdist : |(i.1 : ℝ) - (2 * m : ℝ)| = 2 * (j : ℝ) := by
        have : (i.1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonpos (sub_nonpos.mpr this)]
        have : (i.1 : ℝ) + 2 * (j : ℝ) = 2 * (m : ℝ) := by
          exact_mod_cast (show i.1 + 2 * j = 2 * m by dsimp [j]; omega)
        linarith
      rw [hdist, hi_eq]
      exact (heven_bound j hj).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (abs_nonneg _))
    · have hodd_i : i.1 % 2 = 1 := by rw [Nat.even_iff] at hev; omega
      have hi_lt : i.1 < 2 * m := by omega
      set j := (2 * m - i.1 - 1) / 2
      have hj : j + 1 ≤ m := by omega
      have hi_val : i.1 = 2 * m - 2 * j - 1 := by omega
      have hdist : |(i.1 : ℝ) - (2 * m : ℝ)| = 2 * (j : ℝ) + 1 := by
        have : (i.1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonpos (sub_nonpos.mpr this)]
        have : (i.1 : ℝ) + (2 * (j : ℝ) + 1) = 2 * (m : ℝ) := by
          exact_mod_cast (show i.1 + (2 * j + 1) = 2 * m by omega)
        linarith
      have hL := (heven_bound (j + 1) hj).1
      have hR := (heven_bound j (by omega)).1
      have hL' : |v ⟨i.1 - 1, by omega⟩| ≤
          C_even * Real.exp (-γ * (2 * (j : ℝ))) * |v ⟨2 * m, by omega⟩| := by
        rw [show (⟨i.1 - 1, by omega⟩ : Fin (4 * m + 1)) = ⟨2 * m - 2 * (j + 1), by omega⟩ from
          Fin.ext (by dsimp; omega)]
        refine hL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by push_cast; linarith [hγ])) hC_even.le) (abs_nonneg _))
      have hR' : |v ⟨i.1 + 1, by omega⟩| ≤
          C_even * Real.exp (-γ * (2 * (j : ℝ))) * |v ⟨2 * m, by omega⟩| := by
        rw [show (⟨i.1 + 1, by omega⟩ : Fin (4 * m + 1)) = ⟨2 * m - 2 * j, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact hR
      have hodd_bd := hodd_step (by omega) (by omega) hi_lt.ne hj hL' hR'
      rw [hdist]
      exact hodd_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (abs_nonneg _))
  · by_cases hev : Even i.1
    · obtain ⟨k, hk⟩ := hev
      set j := k - m
      have hj : j ≤ m := by omega
      have hi_eq : i = ⟨2 * m + 2 * j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hdist : |(i.1 : ℝ) - (2 * m : ℝ)| = 2 * (j : ℝ) := by
        have : (2 * m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt.le
        rw [abs_of_nonneg (sub_nonneg.mpr this)]
        have : (2 * m : ℝ) + 2 * (j : ℝ) = (i.1 : ℝ) := by
          exact_mod_cast (show 2 * m + 2 * j = i.1 by dsimp [j]; omega)
        linarith
      rw [hdist, hi_eq]
      exact (heven_bound j hj).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (abs_nonneg _))
    · have hodd_i : i.1 % 2 = 1 := by rw [Nat.even_iff] at hev; omega
      have hi_lt : i.1 < 4 * m := by omega
      set j := (i.1 - 2 * m - 1) / 2
      have hj : j + 1 ≤ m := by omega
      have hi_val : i.1 = 2 * m + 2 * j + 1 := by omega
      have hdist : |(i.1 : ℝ) - (2 * m : ℝ)| = 2 * (j : ℝ) + 1 := by
        have : (2 * m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt.le
        rw [abs_of_nonneg (sub_nonneg.mpr this)]
        have : (2 * m : ℝ) + (2 * (j : ℝ) + 1) = (i.1 : ℝ) := by
          exact_mod_cast (show 2 * m + (2 * j + 1) = i.1 by omega)
        linarith
      have hL := (heven_bound j (by omega)).2
      have hR := (heven_bound (j + 1) hj).2
      have hL' : |v ⟨i.1 - 1, by omega⟩| ≤
          C_even * Real.exp (-γ * (2 * (j : ℝ))) * |v ⟨2 * m, by omega⟩| := by
        rw [show (⟨i.1 - 1, by omega⟩ : Fin (4 * m + 1)) = ⟨2 * m + 2 * j, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact hL
      have hR' : |v ⟨i.1 + 1, by omega⟩| ≤
          C_even * Real.exp (-γ * (2 * (j : ℝ))) * |v ⟨2 * m, by omega⟩| := by
        rw [show (⟨i.1 + 1, by omega⟩ : Fin (4 * m + 1)) = ⟨2 * m + 2 * (j + 1), by omega⟩ from
          Fin.ext (by dsimp; omega)]
        refine hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by push_cast; linarith [hγ])) hC_even.le) (abs_nonneg _))
      have hodd_bd := hodd_step (by omega) hi_lt hgt.ne' hj hL' hR'
      rw [hdist]
      exact hodd_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (abs_nonneg _))

/-- Uniform exponential decay of `defectGapEigenvector m s₁ s₂` normalized by its strictly
positive central interface coordinate `|(defectGapEigenvector m s₁ s₂).ofLp ⟨2 * m, _⟩|`. -/
theorem defectGapEigenvector_center_decay {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    ∃ (m₀ : ℕ), ∃ C_e > 0, ∃ γ > 0, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      let v := (defectGapEigenvector m s₁ s₂).ofLp
      0 < |v ⟨2 * m, by omega⟩| ∧
      ∀ i : Fin (4 * m + 1),
        |v i| ≤ C_e * Real.exp (-γ * |(i.1 : ℝ) - (2 * m : ℝ)|) * |v ⟨2 * m, by omega⟩| := by
  obtain ⟨hζ, hK_gap, m₁, C_e, hC_e, γ, hγ, hm₁, hdecay⟩ := gap_compact_uniform_decay hs₁ hs₁₂
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp
    (eventually_defectGapEigenvalue_near_limit hs₁ hs₁₂ hζ hK_gap)
  refine ⟨max m₁ m₂, C_e, hC_e, γ, hγ, le_trans hm₁ (le_max_left _ _), fun m hm ↦ ?_⟩
  obtain ⟨hIoo, hgap, hspec⟩ := hm₂ m (le_trans (le_max_right _ _) hm)
  let v := (defectGapEigenvector m s₁ s₂).ofLp
  have hv_nz : v ≠ 0 := defectGapEigenvector_ne_zero m s₁ s₂
  have hv_eig : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = defectGapEigenvalue m s₁ s₂ • v :=
    defectCapacitanceMatrix_mulVec_defectGapEigenvector ⟨_, hgap, hspec⟩
  exact hdecay m (le_trans (le_max_left _ _) hm) (defectGapEigenvalue m s₁ s₂)
    ⟨hIoo.1.le, hIoo.2.le⟩ v hv_nz hv_eig

/-- **Proposition 5.1 (uniform exponential localisation)**: for `0 < s₁ < s₂`, the canonical gap
eigenvector family `m ↦ (defectGapEigenvector m s₁ s₂).ofLp` is exponentially localised around the
central interface resonator `2m` (`IsLocalisedInterfaceEigenvector`). -/
theorem isLocalisedInterfaceEigenvector_defectGapEigenvector {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂) :
    IsLocalisedInterfaceEigenvector (fun m : ℕ ↦ (defectGapEigenvector m s₁ s₂).ofLp) := by
  obtain ⟨m₀, C_e, hC_e, γ, hγ, _, hdecay⟩ := defectGapEigenvector_center_decay hs₁ hs₁₂
  rw [isLocalisedInterfaceEigenvector_iff]
  refine ⟨m₀, C_e, hC_e, γ, hγ, fun m hm ↦ ?_⟩
  let v := (defectGapEigenvector m s₁ s₂).ofLp
  have hv_nz : v ≠ 0 := defectGapEigenvector_ne_zero m s₁ s₂
  obtain ⟨_, hpoint⟩ := hdecay m hm
  refine ⟨hv_nz, fun i ↦ (hpoint i).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v ⟨2 * m, by omega⟩) (by positivity)

/-- **Proposition 5.1 (localised interface mode on the resonator chain)**: for any `0 < s₁ < s₂`
and `ell > 0`, letting `c m` be the defect resonator chain of `4m + 1` resonators of length `ell`,
both the leading-order capacitance hat-basis expansion and a family of genuine subwavelength
Helmholtz eigenmodes `u_m` (`δ_m > 0`) satisfy `IsLocalisedInterfaceMode c x₀` around
`x₀ m = (c m).xL ⟨2 * m, _⟩`. -/
theorem isLocalisedInterfaceMode_defect_chain {s₁ s₂ ell : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hell : 0 < ell) (mat : MaterialParams) :
    let c : ∀ m : ℕ, ResonatorChain (4 * m + 1) := fun m ↦
      { ell := ell
        spacing := defectDimerSpacings m s₁ s₂
        hell := hell
        hspacing := defectDimerSpacings_pos hs₁ (lt_trans hs₁ hs₁₂) }
    let x₀ : ℕ → ℝ := fun m ↦ (c m).xL ⟨2 * m, by omega⟩
    let uHat : ℕ → ℝ → ℂ := fun m x ↦
      ∑ j : Fin (4 * m + 1),
        ((defectGapEigenvector m s₁ s₂).ofLp j : ℂ) * (hatBasis (c m) j x : ℂ)
    IsLocalisedInterfaceMode c x₀ uHat ∧
    ∃ u : ℕ → ℝ → ℂ, ∃ ω : ℕ → ℂ, ∃ δ : ℕ → ℝ,
      IsLocalisedInterfaceMode c x₀ u ∧
      ∀ᶠ m : ℕ in atTop,
        0 < δ m ∧ u m ≠ 0 ∧
        IsHelmholtzSolution (c m) mat.waveSpeed mat.waveSpeedB (δ m) (ω m) (u m) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  let c : ∀ m : ℕ, ResonatorChain (4 * m + 1) := fun m ↦
    { ell := ell
      spacing := defectDimerSpacings m s₁ s₂
      hell := hell
      hspacing := defectDimerSpacings_pos hs₁ hs₂ }
  let x₀ : ℕ → ℝ := fun m ↦ (c m).xL ⟨2 * m, by omega⟩
  let uHat : ℕ → ℝ → ℂ := fun m x ↦
    ∑ j : Fin (4 * m + 1),
      ((defectGapEigenvector m s₁ s₂).ofLp j : ℂ) * (hatBasis (c m) j x : ℂ)
  obtain ⟨hζ, hK_gap, m₁, C_e, hC_e, γ, hγ, hm₁, hdecay⟩ := gap_compact_uniform_decay hs₁ hs₁₂
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp
    (eventually_defectGapEigenvalue_near_limit hs₁ hs₁₂ hζ hK_gap)
  set m₀ := max m₁ m₂
  set γ_x := γ / (ell + s₂)
  have hγ_x : 0 < γ_x := div_pos hγ (by positivity)
  set C_x := C_e * Real.exp γ
  have hC_x : 0 < C_x := mul_pos hC_e (Real.exp_pos γ)
  have hdist_le : ∀ (m : ℕ) (j : Fin (4 * m + 1)) {x : ℝ},
      x ∈ Set.Ioo ((c m).xL j) ((c m).xR j) →
      |x - x₀ m| ≤ (|(j.1 : ℝ) - (2 * m : ℝ)| + 1) * (ell + s₂) := by
    intro m j x hx
    have hsp_le : ∀ e : Fin (4 * m), (c m).spacing e ≤ s₂ := fun e ↦ by
      simp only [c, defectDimerSpacings_apply]; split_ifs <;> linarith
    have hsp_nn : ∀ e : Fin (4 * m), 0 ≤ (c m).spacing e := fun e ↦ ((c m).hspacing e).le
    rcases le_or_gt j.1 (2 * m) with hjle | hjgt
    · have hxL_le : x₀ m - (c m).xL j ≤ ((2 * m : ℝ) - (j.1 : ℝ)) * (ell + s₂) := by
        have hsum_sub :
            (∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) -
              (∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) =
              ∑ e : Fin (4 * m), if j.1 ≤ e.1 ∧ e.1 < 2 * m then (c m).spacing e else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> first | omega | ring
        have hsum_bd :
            (∑ e : Fin (4 * m), if j.1 ≤ e.1 ∧ e.1 < 2 * m then (c m).spacing e else 0) ≤
              ((2 * m : ℝ) - (j.1 : ℝ)) * s₂ := by
          let S : Finset (Fin (4 * m)) := Finset.univ.filter fun e ↦ j.1 ≤ e.1 ∧ e.1 < 2 * m
          have hcard : S.card ≤ 2 * m - j.1 := by
            have hinj : ∀ a ∈ S, a.1 ∈ Finset.Ico j.1 (2 * m) := fun a ha ↦
              Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2
            have hle_c := Finset.card_le_card_of_injOn Fin.val hinj fun a _ b _ hab ↦ Fin.ext hab
            simpa [Nat.card_Ico] using hle_c
          have hS_eq :
              (∑ e : Fin (4 * m), if j.1 ≤ e.1 ∧ e.1 < 2 * m then (c m).spacing e else 0) =
                ∑ e ∈ S, (c m).spacing e := by
            rw [Finset.sum_filter]
          rw [hS_eq]
          calc ∑ e ∈ S, (c m).spacing e
              ≤ ∑ _e ∈ S, s₂ := Finset.sum_le_sum fun e _ ↦ hsp_le e
            _ = (S.card : ℝ) * s₂ := by simp
            _ ≤ ((2 * m - j.1 : ℕ) : ℝ) * s₂ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hs₂.le
            _ = ((2 * m : ℝ) - (j.1 : ℝ)) * s₂ := by rw [Nat.cast_sub hjle]; push_cast; rfl
        have halg : x₀ m - (c m).xL j =
            (2 * (m : ℝ) - (j.1 : ℝ)) * ell +
              ((∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) -
                ∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) := by
          dsimp only [x₀]
          simp only [ResonatorChain.xL_apply]
          have hcell : (c m).ell = ell := rfl
          change ((2 * m : ℕ) : ℝ) * (c m).ell +
              (∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) -
            ((j.1 : ℝ) * (c m).ell +
              ∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) = _
          rw [hcell]; push_cast; ring
        rw [halg, hsum_sub]
        linarith [hsum_bd]
      have hx_le : (c m).xL j < x ∧ x < (c m).xL ⟨2 * m, by omega⟩ + ell := by
        refine ⟨hx.1, hx.2.trans_le ?_⟩
        rw [ResonatorChain.xR_apply]
        linarith [xL_mono (c m) (show j ≤ ⟨2 * m, by omega⟩ from hjle)]
      have hsub_abs : |x - x₀ m| ≤ max ell (((2 * m : ℝ) - (j.1 : ℝ)) * (ell + s₂)) := by
        rw [abs_le]
        constructor
        · have : 0 ≤ ell := hell.le; linarith [le_max_right ell (((2 * m : ℝ) - j.1) * (ell + s₂))]
        · linarith [le_max_left ell (((2 * m : ℝ) - j.1) * (ell + s₂))]
      refine hsub_abs.trans (max_le ?_ ?_)
      · have h0 : 0 ≤ |(j.1 : ℝ) - (2 * m : ℝ)| := abs_nonneg _
        nlinarith [hs₂.le]
      · have hje : ((2 * m : ℝ) - (j.1 : ℝ)) = |(j.1 : ℝ) - (2 * m : ℝ)| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hjle))]
        rw [hje]; nlinarith [hell.le, hs₂.le]
    · have hx_ge : x₀ m ≤ x := (xL_mono (c m) (show ⟨2 * m, by omega⟩ ≤ j from hjgt.le)).trans
        hx.1.le
      have hxR_le : (c m).xR j - x₀ m ≤ ((j.1 : ℝ) - (2 * m : ℝ) + 1) * (ell + s₂) := by
        have hsum_sub :
            (∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) -
              (∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) =
              ∑ e : Fin (4 * m), if 2 * m ≤ e.1 ∧ e.1 < j.1 then (c m).spacing e else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> first | omega | ring
        have hsum_bd :
            (∑ e : Fin (4 * m), if 2 * m ≤ e.1 ∧ e.1 < j.1 then (c m).spacing e else 0) ≤
              ((j.1 : ℝ) - (2 * m : ℝ)) * s₂ := by
          let S : Finset (Fin (4 * m)) := Finset.univ.filter fun e ↦ 2 * m ≤ e.1 ∧ e.1 < j.1
          have hcard : S.card ≤ j.1 - 2 * m := by
            have hinj : ∀ a ∈ S, a.1 ∈ Finset.Ico (2 * m) j.1 := fun a ha ↦
              Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2
            have hle_c := Finset.card_le_card_of_injOn Fin.val hinj fun a _ b _ hab ↦ Fin.ext hab
            simpa [Nat.card_Ico] using hle_c
          have hS_eq :
              (∑ e : Fin (4 * m), if 2 * m ≤ e.1 ∧ e.1 < j.1 then (c m).spacing e else 0) =
                ∑ e ∈ S, (c m).spacing e := by
            rw [Finset.sum_filter]
          rw [hS_eq]
          calc ∑ e ∈ S, (c m).spacing e
              ≤ ∑ _e ∈ S, s₂ := Finset.sum_le_sum fun e _ ↦ hsp_le e
            _ = (S.card : ℝ) * s₂ := by simp
            _ ≤ ((j.1 - 2 * m : ℕ) : ℝ) * s₂ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hs₂.le
            _ = ((j.1 : ℝ) - (2 * m : ℝ)) * s₂ := by rw [Nat.cast_sub hjgt.le]; push_cast; rfl
        have halg : (c m).xR j - x₀ m =
            ((j.1 : ℝ) - (2 * m : ℝ) + 1) * ell +
              ((∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) -
                ∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) := by
          dsimp only [x₀]
          simp only [ResonatorChain.xR_apply, ResonatorChain.xL_apply]
          have hcell : (c m).ell = ell := rfl
          change (j.1 : ℝ) * (c m).ell +
              (∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) + (c m).ell -
            (((2 * m : ℕ) : ℝ) * (c m).ell +
              ∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) = _
          rw [hcell]; push_cast; ring
        rw [halg, hsum_sub]
        linarith [hsum_bd, hs₂.le]
      rw [abs_of_nonneg (sub_nonneg.mpr hx_ge)]
      have hje : (j.1 : ℝ) - (2 * m : ℝ) = |(j.1 : ℝ) - (2 * m : ℝ)| :=
        (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hjgt.le))).symm
      rw [← hje]; linarith [hx.2]
  have huHat_eval : ∀ (m : ℕ) (j : Fin (4 * m + 1)) {x : ℝ},
      x ∈ Set.Ioo ((c m).xL j) ((c m).xR j) →
      uHat m x = ((defectGapEigenvector m s₁ s₂).ofLp j : ℂ) := by
    intro m j x hx
    dsimp only [uHat]
    have hxIcc : x ∈ Set.Icc ((c m).xL j) ((c m).xR j) := ⟨hx.1.le, hx.2.le⟩
    refine (Finset.sum_eq_single j (fun k _ hk ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
      (by rw [hatBasis_of_mem_Icc (c m) j hxIcc, Complex.ofReal_one, mul_one])
    rw [hatBasis_eq_zero_of_mem_other_Icc (c m) hk hxIcc, Complex.ofReal_zero, mul_zero]
  have huHat_mid : ∀ m : ℕ, m₀ ≤ m →
      let M := |(defectGapEigenvector m s₁ s₂).ofLp ⟨2 * m, by omega⟩|
      0 < M ∧ (∃ x ∈ (c m).resonatorSet, M ≤ ‖uHat m x‖) ∧
        ∀ x ∈ (c m).resonatorSet, ‖uHat m x‖ ≤ C_x * Real.exp (-γ_x * |x - x₀ m|) * M := by
    intro m hm
    obtain ⟨hIoo, hgap, hspec⟩ := hm₂ m (le_trans (le_max_right _ _) hm)
    let v := (defectGapEigenvector m s₁ s₂).ofLp
    have hv_nz : v ≠ 0 := defectGapEigenvector_ne_zero m s₁ s₂
    have hv_eig : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = defectGapEigenvalue m s₁ s₂ • v :=
      defectCapacitanceMatrix_mulVec_defectGapEigenvector ⟨_, hgap, hspec⟩
    obtain ⟨hM_pos, hpoint⟩ :=
      hdecay m (le_trans (le_max_left _ _) hm) (defectGapEigenvalue m s₁ s₂)
        ⟨hIoo.1.le, hIoo.2.le⟩ v hv_nz hv_eig
    refine ⟨hM_pos, ?_, ?_⟩
    · let xm := ((c m).xL ⟨2 * m, by omega⟩ + (c m).xR ⟨2 * m, by omega⟩) / 2
      have hxm_ioo : xm ∈ Set.Ioo ((c m).xL ⟨2 * m, by omega⟩) ((c m).xR ⟨2 * m, by omega⟩) := by
        have hlt := (c m).xL_lt_xR ⟨2 * m, by omega⟩
        dsimp only [xm]; exact ⟨by linarith, by linarith⟩
      refine ⟨xm, ResonatorChain.resonatorSet_def (c m) ▸
        Set.mem_iUnion.mpr ⟨⟨2 * m, by omega⟩, hxm_ioo⟩, ?_⟩
      rw [huHat_eval m ⟨2 * m, by omega⟩ hxm_ioo, Complex.norm_real, Real.norm_eq_abs]
    · intro x hx
      rw [ResonatorChain.resonatorSet_def, Set.mem_iUnion] at hx
      obtain ⟨j, hj⟩ := hx
      rw [huHat_eval m j hj, Complex.norm_real, Real.norm_eq_abs]
      have hdist := hdist_le m j hj
      have hexp : Real.exp (-γ * |(j.1 : ℝ) - (2 * m : ℝ)|) ≤
          Real.exp γ * Real.exp (-γ_x * |x - x₀ m|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiv : |x - x₀ m| / (ell + s₂) - 1 ≤ |(j.1 : ℝ) - (2 * m : ℝ)| := by
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          exact hdist
        have hmul : -γ * |(j.1 : ℝ) - (2 * m : ℝ)| ≤
            -γ * (|x - x₀ m| / (ell + s₂) - 1) :=
          mul_le_mul_of_nonpos_left hdiv (by linarith)
        have heq : -γ * (|x - x₀ m| / (ell + s₂) - 1) = γ + -γ_x * |x - x₀ m| := by
          dsimp [γ_x]; ring
        linarith
      calc |v j|
          ≤ C_e * Real.exp (-γ * |(j.1 : ℝ) - (2 * m : ℝ)|) * |v ⟨2 * m, by omega⟩| :=
              hpoint j
        _ ≤ C_e * (Real.exp γ * Real.exp (-γ_x * |x - x₀ m|)) * |v ⟨2 * m, by omega⟩| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC_e.le) hM_pos.le
        _ = C_x * Real.exp (-γ_x * |x - x₀ m|) * |v ⟨2 * m, by omega⟩| := by
              dsimp [C_x]; ring
  have huHat_loc : IsLocalisedInterfaceMode c x₀ uHat :=
    (isLocalisedInterfaceMode_iff c x₀ uHat).mpr
      ⟨m₀, C_x, hC_x, γ_x, hγ_x, fun m hm ↦ ⟨_, huHat_mid m hm⟩⟩
  have hbranch : ∀ m ≥ m₀, ∃ (ωm : ℂ) (um : ℝ → ℂ) (δm : ℝ),
      0 < δm ∧ um ≠ 0 ∧ IsHelmholtzSolution (c m) mat.waveSpeed mat.waveSpeedB δm ωm um ∧
      ∃ M' > 0, (∃ x ∈ (c m).resonatorSet, M' ≤ ‖um x‖) ∧
        ∀ x ∈ (c m).resonatorSet, ‖um x‖ ≤ (2 * C_x + 1) * Real.exp (-γ_x * |x - x₀ m|) * M' := by
    intro m hm
    obtain ⟨hIoo, hgap, hspec⟩ := hm₂ m (le_trans (le_max_right _ _) hm)
    let v := (defectGapEigenvector m s₁ s₂).ofLp
    have hv_nz : v ≠ 0 := defectGapEigenvector_ne_zero m s₁ s₂
    have hv_eig : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = defectGapEigenvalue m s₁ s₂ • v :=
      defectCapacitanceMatrix_mulVec_defectGapEigenvector ⟨_, hgap, hspec⟩
    have hv_ell : capacitanceMatrix (c m).spacing *ᵥ v =
        (defectGapEigenvalue m s₁ s₂ / ell * (c m).ell) • v := by
      have hmul : (defectGapEigenvalue m s₁ s₂ / ell * (c m).ell) = defectGapEigenvalue m s₁ s₂ :=
        div_mul_cancel₀ _ hell.ne'
      rwa [hmul, ← defectCapacitanceMatrix_def]
    obtain ⟨_, ωf, uf, _, _, hev_sol, ⟨C', hC', hev_approx⟩, _⟩ :=
      subwavelength_resonance_of_eigenpair (by omega) (c m) mat hv_nz hv_ell
    set M := |(defectGapEigenvector m s₁ s₂).ofLp ⟨2 * m, by omega⟩|
    obtain ⟨hM_pos, hM_ex, hM_bd⟩ := huHat_mid m hm
    let diam := ((4 * (m : ℝ) + 1) * (ell + s₂))
    let tol := (M / 2) * Real.exp (-γ_x * diam)
    have htol_pos : 0 < tol := mul_pos (half_pos hM_pos) (Real.exp_pos _)
    have hev_delta : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), C' * Real.sqrt δ ≤ tol := by
      have ht : Tendsto (fun δ : ℝ ↦ C' * Real.sqrt δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      exact (ht.eventually (Iio_mem_nhds htol_pos)).mono fun _ h ↦ h.le
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨δm, hδm_pos, ⟨hu_nz, hsol, _⟩, happrox_x, hδ_small⟩ :=
      (eventually_mem_nhdsWithin.and (hev_sol.and (hev_approx.and hev_delta))).exists
    refine ⟨ωf δm, uf δm, δm, hδm_pos, hu_nz, hsol, M / 2, half_pos hM_pos, ?_, ?_⟩
    · obtain ⟨xm, hxm_res, hxm_ge⟩ := hM_ex
      have hxm_Icc : xm ∈ Set.Icc ((c m).xL ⟨0, by omega⟩)
          ((c m).xR ⟨4 * m, by omega⟩) := by
        rw [ResonatorChain.resonatorSet_def, Set.mem_iUnion] at hxm_res
        obtain ⟨j, hj⟩ := hxm_res
        exact ⟨(xL_mono (c m) (Nat.zero_le _)).trans hj.1.le,
          hj.2.le.trans (xR_mono (c m) (show j ≤ ⟨4 * m, by omega⟩ from Nat.le_of_lt_succ j.2))⟩
      have herr := happrox_x xm hxm_Icc
      have htol_le : C' * Real.sqrt δm ≤ M / 2 :=
        hδ_small.trans (mul_le_of_le_one_right (half_pos hM_pos).le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))))
      have htri := norm_sub_norm_le (uHat m xm) (uf δm xm)
      rw [norm_sub_rev (uHat m xm) (uf δm xm)] at htri
      exact ⟨xm, hxm_res, by linarith⟩
    · intro x hx
      have hx_Icc : x ∈ Set.Icc ((c m).xL ⟨0, by omega⟩)
          ((c m).xR ⟨4 * m, by omega⟩) := by
        rw [ResonatorChain.resonatorSet_def, Set.mem_iUnion] at hx
        obtain ⟨j, hj⟩ := hx
        exact ⟨(xL_mono (c m) (Nat.zero_le _)).trans hj.1.le,
          hj.2.le.trans (xR_mono (c m) (show j ≤ ⟨4 * m, by omega⟩ from Nat.le_of_lt_succ j.2))⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ResonatorChain.resonatorSet_def (c m) ▸ hx)
      have hdist_x := hdist_le m j hj
      have hj_diam : |x - x₀ m| ≤ diam := by
        have h_abs : |(j.1 : ℝ) - 2 * (m : ℝ)| ≤ 4 * (m : ℝ) := by
          have : (j.1 : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
          rw [abs_le]; constructor <;> linarith
        have h1 : |(j.1 : ℝ) - (2 * m : ℝ)| + 1 ≤ (4 * (m : ℝ) + 1) := by linarith
        exact hdist_x.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      have herr : ‖uf δm x - uHat m x‖ ≤ (M / 2) * Real.exp (-γ_x * |x - x₀ m|) :=
        (happrox_x x hx_Icc).trans (hδ_small.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hj_diam (by linarith)))
          (half_pos hM_pos).le))
      have htri : ‖uf δm x‖ ≤ ‖uHat m x‖ + ‖uf δm x - uHat m x‖ := by
        calc ‖uf δm x‖ = ‖uHat m x + (uf δm x - uHat m x)‖ := by ring_nf
          _ ≤ ‖uHat m x‖ + ‖uf δm x - uHat m x‖ := norm_add_le _ _
      have hu_bd : ‖uHat m x‖ ≤ C_x * Real.exp (-γ_x * |x - x₀ m|) * M := hM_bd x hx
      calc ‖uf δm x‖
          ≤ ‖uHat m x‖ + ‖uf δm x - uHat m x‖ := htri
        _ ≤ C_x * Real.exp (-γ_x * |x - x₀ m|) * M +
              (M / 2) * Real.exp (-γ_x * |x - x₀ m|) := add_le_add hu_bd herr
        _ = (2 * C_x + 1) * Real.exp (-γ_x * |x - x₀ m|) * (M / 2) := by ring
  classical
  let ω : ℕ → ℂ := fun m ↦ if h : m₀ ≤ m then (hbranch m h).choose else 0
  let u : ℕ → ℝ → ℂ := fun m ↦
    if h : m₀ ≤ m then (hbranch m h).choose_spec.choose else fun _ ↦ 0
  let δ : ℕ → ℝ := fun m ↦
    if h : m₀ ≤ m then (hbranch m h).choose_spec.choose_spec.choose else 1
  refine ⟨huHat_loc, u, ω, δ, (isLocalisedInterfaceMode_iff c x₀ u).mpr
      ⟨m₀, 2 * C_x + 1, by positivity, γ_x, hγ_x, fun m hm ↦ ?_⟩, ?_⟩
  · dsimp only [u]; rw [dite_eq_left hm]
    exact (hbranch m hm).choose_spec.choose_spec.choose_spec.2.2.2
  · rw [Filter.eventually_atTop]
    refine ⟨m₀, fun m hm ↦ ?_⟩
    simp only [δ, u, ω, dite_eq_left hm]
    have hs := (hbranch m hm).choose_spec.choose_spec.choose_spec
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

end Papers.arxiv_2312_09667
