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
public import Papers.arxiv_2302_00307.Correspondence
public import Papers.arxiv_2302_00307.Models
public import Papers.arxiv_2302_00307.PhaseTransitions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Topological Invariant Theorems for Irregularly Stacked Multilayer Haldane Models

Synthesizes the zero-hopping direct-sum limit, the spectral correspondence, the multilayer graphene
gap-closing determinant, and homotopy invariance of the `(2+1)`-dimensional Matsubara Green's
function topological invariant to prove the main theorem of `arXiv:2302.00307v1` under standard
Lean axioms, together with concrete nontrivial witnesses on Wilson/QWZ multilayer Chern
insulators.

## Main declarations

* `greenTopologicalInvariant_multilayerHaldaneGen_zero`,
  `greenTopologicalInvariant_multilayerHaldane_zero`: additivity of the topological invariant in
  the zero interlayer hopping limit (`t = 0`).
* `greenTopologicalInvariant_multilayerHaldaneGen_chiral`,
  `greenTopologicalInvariant_multilayerHaldaneGen`,
  `greenTopologicalInvariant_multilayerHaldane`: main theorem proving invariance under arbitrary
  irregular chiral nearest-layer stackings and arbitrary finite hopping amplitudes, yielding
  `∑ i, N₃[H₁^i]` (respectively `n * N₃[H₁]`).
* `wilsonDiracHamiltonian_eq_wilsonFermion`, `greenTopologicalInvariant_wilson_monolayer_one`,
  `greenTopologicalInvariant_wilson_multilayer_one`, `exists_multilayer_haldane_nontrivial`:
  joint-satisfiability witnesses on `m = 1` Wilson/QWZ multilayer Chern insulators (`N₃ = n`).

## Source correspondence

* , : `greenTopologicalInvariant_multilayerHaldaneGen_zero`,
  `greenTopologicalInvariant_multilayerHaldane_zero`.
*  (and Remark on layer-dependent `h₁^i, h₂^i`):
  `greenTopologicalInvariant_multilayerHaldaneGen_chiral`,
  `greenTopologicalInvariant_multilayerHaldaneGen`,
  `greenTopologicalInvariant_multilayerHaldane`.
-/

public section

namespace Papers.arxiv_2302_00307

open Complex Matrix
open scoped BigOperators Kronecker

/-! ### 1. Zero Interlayer Hopping Limit -/

section ZeroHoppingLimit

private lemma isUnit_monolayerHaldane_of_pos {a b c : ℝ} (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    IsUnit (monolayerHaldane a b c) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, monolayerHaldane_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdet :
      (c : ℂ) * -(c : ℂ) - ((a : ℂ) - (b : ℂ) * I) * ((a : ℂ) + (b : ℂ) * I) =
        -((a ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination ((b : ℂ) ^ 2) * Complex.I_sq
  rw [hdet, neg_ne_zero]
  exact Complex.ofReal_ne_zero.mpr h.ne'

private lemma contDiff_monolayerHaldane_entry {a b c : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c) (r s : Fin 2) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ monolayerHaldane (a p) (b p) (c p) r s) := by
  have haC : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (a p : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
  have hbC : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (b p : ℂ)) := Complex.ofRealCLM.contDiff.comp hb
  have hcC : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (c p : ℂ)) := Complex.ofRealCLM.contDiff.comp hc
  have hent : (fun p : ℝ × ℝ ↦ monolayerHaldane (a p) (b p) (c p) r s) =
      match r, s with
      | 0, 0 => fun p ↦ (c p : ℂ)
      | 0, 1 => fun p ↦ (a p : ℂ) - (b p : ℂ) * I
      | 1, 0 => fun p ↦ (a p : ℂ) + (b p : ℂ) * I
      | 1, 1 => fun p ↦ -(c p : ℂ) := by
    ext p
    rw [monolayerHaldane_eq]
    fin_cases r <;> fin_cases s <;> simp
  rw [hent]
  fin_cases r <;> fin_cases s
  · exact hcC
  · exact haC.sub (hbC.mul contDiff_const)
  · exact haC.add (hbC.mul contDiff_const)
  · exact hcC.neg

/-- Direct-sum additivity of `Matrix.greenTopologicalInvariant` in the zero interlayer hopping
limit (`t = 0`) for layer-dependent gapped `C¹` monolayer Hamiltonians. -/
theorem greenTopologicalInvariant_multilayerHaldaneGen_zero (n : ℕ)
    (h₁ h₂ : Fin n → ℝ × ℝ → ℝ) (h₃ : ℝ × ℝ → ℝ)
    (h₁_diff : ∀ i, ContDiff ℝ 1 (h₁ i))
    (h₂_diff : ∀ i, ContDiff ℝ 1 (h₂ i))
    (h₃_diff : ContDiff ℝ 1 h₃)
    (hGap : ∀ i : Fin n,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        0 < h₁ i p ^ 2 + h₂ i p ^ 2 + h₃ p ^ 2) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ multilayerHaldaneGen n (fun i ↦ h₁ i p) (fun i ↦ h₂ i p) (h₃ p) 0) =
      ∑ i : Fin n, Matrix.greenTopologicalInvariant
        (fun p ↦ monolayerHaldane (h₁ i p) (h₂ i p) (h₃ p)) := by
  have hreidx :
      (fun p : ℝ × ℝ ↦ multilayerHaldaneGen n (fun i ↦ h₁ i p) (fun i ↦ h₂ i p) (h₃ p) 0) =
        fun p : ℝ × ℝ ↦
          Matrix.reindex (Equiv.prodComm (Fin 2) (Fin n)) (Equiv.prodComm (Fin 2) (Fin n))
            (Matrix.blockDiagonal (fun i : Fin n ↦ monolayerHaldane (h₁ i p) (h₂ i p) (h₃ p))) := by
    ext p ⟨i, a⟩ ⟨j, b⟩
    simp only [multilayerHaldaneGen_def, multilayerBlockHam_def, tridiagHoppingMatrix_zero,
      add_zero, blockDiagLayers_eq_reindex_blockDiagonal]
  rw [hreidx, Matrix.greenTopologicalInvariant_reindex]
  exact Matrix.greenTopologicalInvariant_blockDiagonal
    (fun i r s ↦ contDiff_monolayerHaldane_entry (h₁_diff i) (h₂_diff i) h₃_diff r s)
    (fun i p _ ↦ isHermitian_monolayerHaldane (h₁ i p) (h₂ i p) (h₃ p))
    (fun i p hp ↦ isUnit_monolayerHaldane_of_pos (hGap i p hp))

/-- Direct-sum multiplicity in the zero interlayer hopping limit (`t = 0`) for uniform gapped
`C¹` monolayer parameters `(h₁, h₂, h₃)`. -/
theorem greenTopologicalInvariant_multilayerHaldane_zero (n : ℕ)
    (h₁ h₂ h₃ : ℝ × ℝ → ℝ)
    (h₁_diff : ContDiff ℝ 1 h₁)
    (h₂_diff : ContDiff ℝ 1 h₂)
    (h₃_diff : ContDiff ℝ 1 h₃)
    (hGap : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < h₁ p ^ 2 + h₂ p ^ 2 + h₃ p ^ 2) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ multilayerHaldane n (h₁ p) (h₂ p) (h₃ p) 0) =
      (n : ℂ) * Matrix.greenTopologicalInvariant
        (fun p ↦ monolayerHaldane (h₁ p) (h₂ p) (h₃ p)) := by
  have hgen :
      (fun p ↦ multilayerHaldane n (h₁ p) (h₂ p) (h₃ p) 0) =
        fun p ↦ multilayerHaldaneGen n (fun _ ↦ h₁ p) (fun _ ↦ h₂ p) (h₃ p) 0 := by
    funext p; rw [multilayerHaldane_def]
  rw [hgen, greenTopologicalInvariant_multilayerHaldaneGen_zero n _ _ _
    (fun _ ↦ h₁_diff) (fun _ ↦ h₂_diff) h₃_diff (fun _ p hp ↦ hGap p hp)]
  simp [Finset.sum_const]

end ZeroHoppingLimit

/-! ### 2. Main Topological Invariance Theorem for Irregular Stackings -/

section MainTheorems

private lemma contDiff_ofReal_snd_comp {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (f q.2 : ℂ)) :=
  (Complex.ofRealCLM.contDiff.comp hf).comp contDiff_snd

private lemma isUnit_of_zero_notMem_spectrum_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (h0 : (0 : ℝ) ∉ spectrum ℝ A) : IsUnit A := by
  rw [mem_spectrum_real_iff_det_sub_eq_zero] at h0
  simp only [Complex.ofReal_zero, zero_smul, sub_zero] at h0
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit h0)

/-- **Main theorem (general layer-dependent chiral hoppings).**
For any `n : ℕ`, any `2π`-periodic `C²` monolayer Bloch parameters `h₁, h₂ : Fin n → ℝ × ℝ → ℝ`
and shared staggered mass `h₃ : ℝ × ℝ → ℝ` satisfying the monolayer gap condition
`(h₁ i p)² + (h₂ i p)² + (h₃ p)² > 0` on `[0, 2π]²`, and ANY nearest-layer chiral hopping
matrices `t k = interlayerHopping u v` with real `u, v` satisfying `u = 0 ∨ v = 0`, the
Matsubara Green's-function topological invariant of the `n`-layer Haldane model equals the sum of
the monolayer invariants across the `n` layers. -/
theorem greenTopologicalInvariant_multilayerHaldaneGen_chiral (n : ℕ)
    (h₁ h₂ : Fin n → ℝ × ℝ → ℝ) (h₃ : ℝ × ℝ → ℝ)
    (h₁_diff : ∀ i, ContDiff ℝ 2 (h₁ i))
    (h₂_diff : ∀ i, ContDiff ℝ 2 (h₂ i))
    (h₃_diff : ContDiff ℝ 2 h₃)
    (h₁_per₁ : ∀ i p₁ p₂, h₁ i (p₁ + 2 * Real.pi, p₂) = h₁ i (p₁, p₂))
    (h₁_per₂ : ∀ i p₁ p₂, h₁ i (p₁, p₂ + 2 * Real.pi) = h₁ i (p₁, p₂))
    (h₂_per₁ : ∀ i p₁ p₂, h₂ i (p₁ + 2 * Real.pi, p₂) = h₂ i (p₁, p₂))
    (h₂_per₂ : ∀ i p₁ p₂, h₂ i (p₁, p₂ + 2 * Real.pi) = h₂ i (p₁, p₂))
    (h₃_per₁ : ∀ p₁ p₂, h₃ (p₁ + 2 * Real.pi, p₂) = h₃ (p₁, p₂))
    (h₃_per₂ : ∀ p₁ p₂, h₃ (p₁, p₂ + 2 * Real.pi) = h₃ (p₁, p₂))
    (hGap : ∀ i : Fin n,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        0 < h₁ i p ^ 2 + h₂ i p ^ 2 + h₃ p ^ 2)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (ht : ∀ k, ∃ u v : ℝ, (u = 0 ∨ v = 0) ∧ t k = interlayerHopping (u : ℂ) (v : ℂ)) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ multilayerHaldaneGen n (fun i ↦ h₁ i p) (fun i ↦ h₂ i p) (h₃ p) t) =
      ∑ i : Fin n, Matrix.greenTopologicalInvariant
        (fun p ↦ monolayerHaldane (h₁ i p) (h₂ i p) (h₃ p)) := by
  let H : ℝ → ℝ × ℝ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
    fun s p ↦ multilayerHaldaneGen n (fun i ↦ h₁ i p) (fun i ↦ h₂ i p) (h₃ p)
      (fun k ↦ (s : ℂ) • t k)
  have hH_diff : ∀ ia jb, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2 ia jb) := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    have hent : (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2 (i, a) (j, b)) =
        fun q : ℝ × ℝ × ℝ ↦
          (if i = j then monolayerHaldane (h₁ i q.2) (h₂ i q.2) (h₃ q.2) a b else 0) +
          (if h₁' : (j : ℕ) + 1 = (i : ℕ) then
            (q.1 : ℂ) * t ⟨j, (Nat.lt_sub_iff_add_lt).mpr (h₁' ▸ i.isLt)⟩ a b
          else if h₂' : (i : ℕ) + 1 = (j : ℕ) then
            (q.1 : ℂ) * (t ⟨i, (Nat.lt_sub_iff_add_lt).mpr (h₂' ▸ j.isLt)⟩)ᵀ a b
          else 0) := by
      ext q
      simp only [H, multilayerHaldaneGen_def, multilayerBlockHam_apply, blockDiagLayers_apply,
        tridiagHoppingMatrix_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [hent]
    refine ContDiff.add ?_ ?_
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hmono : (fun q : ℝ × ℝ × ℝ ↦
            monolayerHaldane (h₁ i q.2) (h₂ i q.2) (h₃ q.2) a b) =
            match a, b with
            | 0, 0 => fun q ↦ (h₃ q.2 : ℂ)
            | 0, 1 => fun q ↦ (h₁ i q.2 : ℂ) - (h₂ i q.2 : ℂ) * I
            | 1, 0 => fun q ↦ (h₁ i q.2 : ℂ) + (h₂ i q.2 : ℂ) * I
            | 1, 1 => fun q ↦ -(h₃ q.2 : ℂ) := by
          ext q
          rw [monolayerHaldane_eq]
          fin_cases a <;> fin_cases b <;> simp
        rw [hmono]
        fin_cases a <;> fin_cases b
        · exact contDiff_ofReal_snd_comp h₃_diff
        · exact (contDiff_ofReal_snd_comp (h₁_diff i)).sub
            ((contDiff_ofReal_snd_comp (h₂_diff i)).mul contDiff_const)
        · exact (contDiff_ofReal_snd_comp (h₁_diff i)).add
            ((contDiff_ofReal_snd_comp (h₂_diff i)).mul contDiff_const)
        · exact (contDiff_ofReal_snd_comp h₃_diff).neg
      · simp only [hij, ↓reduceIte]; exact contDiff_const
    · by_cases h₁' : (j : ℕ) + 1 = (i : ℕ)
      · simp only [h₁', ↓reduceDIte]
        exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
      · by_cases h₂' : (i : ℕ) + 1 = (j : ℕ)
        · simp only [h₁', h₂', ↓reduceDIte]
          exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
        · simp only [h₁', h₂', ↓reduceDIte]; exact contDiff_const
  have hH_per₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p₁ p₂ : ℝ,
      H s (p₁ + 2 * Real.pi, p₂) = H s (p₁, p₂) := by
    intro s _ p₁ p₂
    dsimp only [H]
    have hh1 : (fun i ↦ h₁ i (p₁ + 2 * Real.pi, p₂)) = fun i ↦ h₁ i (p₁, p₂) :=
      funext fun i ↦ h₁_per₁ i p₁ p₂
    have hh2 : (fun i ↦ h₂ i (p₁ + 2 * Real.pi, p₂)) = fun i ↦ h₂ i (p₁, p₂) :=
      funext fun i ↦ h₂_per₁ i p₁ p₂
    rw [hh1, hh2, h₃_per₁]
  have hH_per₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p₁ p₂ : ℝ,
      H s (p₁, p₂ + 2 * Real.pi) = H s (p₁, p₂) := by
    intro s _ p₁ p₂
    dsimp only [H]
    have hh1 : (fun i ↦ h₁ i (p₁, p₂ + 2 * Real.pi)) = fun i ↦ h₁ i (p₁, p₂) :=
      funext fun i ↦ h₁_per₂ i p₁ p₂
    have hh2 : (fun i ↦ h₂ i (p₁, p₂ + 2 * Real.pi)) = fun i ↦ h₂ i (p₁, p₂) :=
      funext fun i ↦ h₂_per₂ i p₁ p₂
    rw [hh1, hh2, h₃_per₂]
  have ht_herm : ∀ (s : ℝ) (k : Fin (n - 1)), ((s : ℂ) • t k)ᴴ = ((s : ℂ) • t k)ᵀ := by
    intro s k
    obtain ⟨u, v, _, htk⟩ := ht k
    rw [htk]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, interlayerHopping_def]
  have ht_anti : ∀ (s : ℝ) (k : Fin (n - 1)),
      ((s : ℂ) • t k) * sigma3 + sigma3 * ((s : ℂ) • t k) = 0 := by
    intro s k
    obtain ⟨u, v, _, htk⟩ := ht k
    rw [htk, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, interlayerHopping_mul_sigma3_add,
      smul_zero]
  have ht_chiral : ∀ (s : ℝ) (k : Fin (n - 1)),
      ∃ u v : ℂ, (u = 0 ∨ v = 0) ∧ (s : ℂ) • t k = interlayerHopping u v := by
    intro s k
    obtain ⟨u, v, huv, htk⟩ := ht k
    refine ⟨(s : ℂ) * u, (s : ℂ) * v, ?_, ?_⟩
    · rcases huv with rfl | rfl <;> [left; right] <;> simp
    · rw [htk]; ext a b; fin_cases a <;> fin_cases b <;> simp [interlayerHopping_def]
  have hH_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        (H s p).IsHermitian := by
    intro s _ p _
    exact isHermitian_multilayerHaldaneGen _ _ _ (ht_herm s)
  have hH_unit : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        IsUnit (H s p) := by
    intro s _ p hp
    exact isUnit_of_zero_notMem_spectrum_real
      (zero_notMem_spectrum_real_multilayerHaldaneGen n (fun i ↦ h₁ i p) (fun i ↦ h₂ i p) (h₃ p)
        (ht_anti s) (ht_herm s) (ht_chiral s) (fun i ↦ hGap i p hp))
  have hhom := Matrix.greenTopologicalInvariant_homotopy hH_diff hH_per₁ hH_per₂ hH_herm hH_unit
  have h1 : H 1 = fun p ↦ multilayerHaldaneGen n (fun i ↦ h₁ i p) (fun i ↦ h₂ i p) (h₃ p) t := by
    ext p ia jb; simp [H]
  have h0 : H 0 = fun p ↦ multilayerHaldaneGen n (fun i ↦ h₁ i p) (fun i ↦ h₂ i p) (h₃ p) 0 := by
    have h0t : (fun k : Fin (n - 1) ↦ ((0 : ℝ) : ℂ) • t k) = 0 := by ext k a b; simp
    funext p; dsimp only [H]; rw [h0t]
  rw [h1, h0] at hhom
  rw [hhom]
  exact greenTopologicalInvariant_multilayerHaldaneGen_zero n h₁ h₂ h₃
    (fun i ↦ (h₁_diff i).of_le one_le_two) (fun i ↦ (h₂_diff i).of_le one_le_two)
    (h₃_diff.of_le one_le_two) hGap

/-- **Main theorem (layer-dependent irregular stacking sequence).**
For arbitrary layer-dependent `2π`-periodic `C²` parameters `(h₁ i, h₂ i)` and shared `h₃`
satisfying `(h₁ i p)² + (h₂ i p)² + (h₃ p)² > 0`, any binary stacking sequence
`isAB : Fin (n - 1) → Bool`, and any real interlayer hopping amplitudes `c : Fin (n - 1) → ℝ`,
`N₃[ℍ^H_n] = ∑ i, N₃[H₁^i]`. -/
theorem greenTopologicalInvariant_multilayerHaldaneGen (n : ℕ)
    (h₁ h₂ : Fin n → ℝ × ℝ → ℝ) (h₃ : ℝ × ℝ → ℝ)
    (h₁_diff : ∀ i, ContDiff ℝ 2 (h₁ i))
    (h₂_diff : ∀ i, ContDiff ℝ 2 (h₂ i))
    (h₃_diff : ContDiff ℝ 2 h₃)
    (h₁_per₁ : ∀ i p₁ p₂, h₁ i (p₁ + 2 * Real.pi, p₂) = h₁ i (p₁, p₂))
    (h₁_per₂ : ∀ i p₁ p₂, h₁ i (p₁, p₂ + 2 * Real.pi) = h₁ i (p₁, p₂))
    (h₂_per₁ : ∀ i p₁ p₂, h₂ i (p₁ + 2 * Real.pi, p₂) = h₂ i (p₁, p₂))
    (h₂_per₂ : ∀ i p₁ p₂, h₂ i (p₁, p₂ + 2 * Real.pi) = h₂ i (p₁, p₂))
    (h₃_per₁ : ∀ p₁ p₂, h₃ (p₁ + 2 * Real.pi, p₂) = h₃ (p₁, p₂))
    (h₃_per₂ : ∀ p₁ p₂, h₃ (p₁, p₂ + 2 * Real.pi) = h₃ (p₁, p₂))
    (hGap : ∀ i : Fin n,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        0 < h₁ i p ^ 2 + h₂ i p ^ 2 + h₃ p ^ 2)
    (isAB : Fin (n - 1) → Bool) (c : Fin (n - 1) → ℝ) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ multilayerHaldaneGen n (fun i ↦ h₁ i p) (fun i ↦ h₂ i p) (h₃ p)
          (fun k ↦ stackingHopping (isAB k) (c k : ℂ))) =
      ∑ i : Fin n, Matrix.greenTopologicalInvariant
        (fun p ↦ monolayerHaldane (h₁ i p) (h₂ i p) (h₃ p)) := by
  refine greenTopologicalInvariant_multilayerHaldaneGen_chiral n h₁ h₂ h₃
    h₁_diff h₂_diff h₃_diff h₁_per₁ h₁_per₂ h₂_per₁ h₂_per₂ h₃_per₁ h₃_per₂ hGap fun k ↦ ?_
  cases isAB k
  · exact ⟨0, c k, Or.inl rfl, by simp [stackingHopping_def]⟩
  · exact ⟨c k, 0, Or.inr rfl, by simp [stackingHopping_def]⟩

/-- **Main theorem (uniform multilayer Haldane model with irregular stacking).**
For any `n : ℕ`, any `2π`-periodic `C²` gapped monolayer Haldane model `(h₁, h₂, h₃)` with
`h₁(p)² + h₂(p)² + h₃(p)² > 0` on `[0, 2π]²`, any irregular stacking sequence
`isAB : Fin (n - 1) → Bool`, and any real nearest-layer hopping parameters `c : Fin (n - 1) → ℝ`,
the Matsubara Green's-function topological invariant satisfies
`N₃[ℍ^H_n] = n * N₃[H₁^H]`. -/
theorem greenTopologicalInvariant_multilayerHaldane (n : ℕ)
    (h₁ h₂ h₃ : ℝ × ℝ → ℝ)
    (h₁_diff : ContDiff ℝ 2 h₁)
    (h₂_diff : ContDiff ℝ 2 h₂)
    (h₃_diff : ContDiff ℝ 2 h₃)
    (h₁_per₁ : ∀ p₁ p₂, h₁ (p₁ + 2 * Real.pi, p₂) = h₁ (p₁, p₂))
    (h₁_per₂ : ∀ p₁ p₂, h₁ (p₁, p₂ + 2 * Real.pi) = h₁ (p₁, p₂))
    (h₂_per₁ : ∀ p₁ p₂, h₂ (p₁ + 2 * Real.pi, p₂) = h₂ (p₁, p₂))
    (h₂_per₂ : ∀ p₁ p₂, h₂ (p₁, p₂ + 2 * Real.pi) = h₂ (p₁, p₂))
    (h₃_per₁ : ∀ p₁ p₂, h₃ (p₁ + 2 * Real.pi, p₂) = h₃ (p₁, p₂))
    (h₃_per₂ : ∀ p₁ p₂, h₃ (p₁, p₂ + 2 * Real.pi) = h₃ (p₁, p₂))
    (hGap : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < h₁ p ^ 2 + h₂ p ^ 2 + h₃ p ^ 2)
    (isAB : Fin (n - 1) → Bool) (c : Fin (n - 1) → ℝ) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ multilayerHaldane n (h₁ p) (h₂ p) (h₃ p)
          (fun k ↦ stackingHopping (isAB k) (c k : ℂ))) =
      (n : ℂ) * Matrix.greenTopologicalInvariant
        (fun p ↦ monolayerHaldane (h₁ p) (h₂ p) (h₃ p)) := by
  have hgen :
      (fun p ↦ multilayerHaldane n (h₁ p) (h₂ p) (h₃ p)
          (fun k ↦ stackingHopping (isAB k) (c k : ℂ))) =
        fun p ↦ multilayerHaldaneGen n (fun _ ↦ h₁ p) (fun _ ↦ h₂ p) (h₃ p)
          (fun k ↦ stackingHopping (isAB k) (c k : ℂ)) := by
    funext p; rw [multilayerHaldane_def]
  rw [hgen, greenTopologicalInvariant_multilayerHaldaneGen n _ _ _
    (fun _ ↦ h₁_diff) (fun _ ↦ h₂_diff) h₃_diff
    (fun _ ↦ h₁_per₁) (fun _ ↦ h₁_per₂) (fun _ ↦ h₂_per₁) (fun _ ↦ h₂_per₂)
    h₃_per₁ h₃_per₂ (fun _ p hp ↦ hGap p hp) isAB c]
  simp [Finset.sum_const]

end MainTheorems

/-! ### 3. Nontrivial Wilson / QWZ Witness -/

section WilsonWitness

/-- Equality between `Matrix.wilsonDiracHamiltonian` and `wilsonFermion`. -/
theorem wilsonDiracHamiltonian_eq_wilsonFermion (m : ℝ) (p : ℝ × ℝ) :
    Matrix.wilsonDiracHamiltonian m p = wilsonFermion m p.1 p.2 := by
  rw [Matrix.wilsonDiracHamiltonian_def, wilsonFermion_def, monolayerHaldane_def]

/-- Monolayer `m = 1` Wilson/QWZ model has topological invariant `1`. -/
theorem greenTopologicalInvariant_wilson_monolayer_one :
    Matrix.greenTopologicalInvariant (fun p : ℝ × ℝ ↦ wilsonFermion 1 p.1 p.2) = 1 := by
  have heq : (fun p : ℝ × ℝ ↦ wilsonFermion 1 p.1 p.2) = Matrix.wilsonDiracHamiltonian 1 := by
    ext p i j; rw [wilsonDiracHamiltonian_eq_wilsonFermion]
  rw [heq, Matrix.greenTopologicalInvariant_wilsonDirac_one]

private lemma wilson_one_gap_pos (p : ℝ × ℝ) :
    1 ≤ Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (1 + Real.cos p.1 + Real.cos p.2) ^ 2 := by
  have hc1 := Real.sin_sq_add_cos_sq p.1
  have hc2 := Real.sin_sq_add_cos_sq p.2
  have h1 : 0 ≤ (1 + Real.cos p.1) * (1 + Real.cos p.2) := by
    nlinarith [Real.neg_one_le_cos p.1, Real.neg_one_le_cos p.2]
  nlinarith

/-- Exact topological invariant `n` for the `n`-layer irregularly stacked `m = 1` Wilson/QWZ
multilayer Chern insulator with arbitrary real nearest-layer hoppings `c`. -/
theorem greenTopologicalInvariant_wilson_multilayer_one (n : ℕ)
    (isAB : Fin (n - 1) → Bool) (c : Fin (n - 1) → ℝ) :
    Matrix.greenTopologicalInvariant
        (fun p ↦ multilayerHaldane n (Real.sin p.1) (Real.sin p.2)
          (1 + Real.cos p.1 + Real.cos p.2) (fun k ↦ stackingHopping (isAB k) (c k : ℂ))) =
      (n : ℂ) := by
  have hmain := greenTopologicalInvariant_multilayerHaldane n
    (fun p ↦ Real.sin p.1) (fun p ↦ Real.sin p.2) (fun p ↦ 1 + Real.cos p.1 + Real.cos p.2)
    (Real.contDiff_sin.comp contDiff_fst) (Real.contDiff_sin.comp contDiff_snd)
    ((contDiff_const.add (Real.contDiff_cos.comp contDiff_fst)).add
      (Real.contDiff_cos.comp contDiff_snd))
    (fun p₁ p₂ ↦ by simp [Real.sin_add_two_pi]) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun p₁ p₂ ↦ by simp [Real.sin_add_two_pi])
    (fun p₁ p₂ ↦ by simp [Real.cos_add_two_pi]) (fun p₁ p₂ ↦ by simp [Real.cos_add_two_pi])
    (fun p _ ↦ by linarith [wilson_one_gap_pos p]) isAB c
  have hmono :
      Matrix.greenTopologicalInvariant
          (fun p : ℝ × ℝ ↦ monolayerHaldane (Real.sin p.1) (Real.sin p.2)
            (1 + Real.cos p.1 + Real.cos p.2)) = 1 := by
    simpa [wilsonFermion_def] using greenTopologicalInvariant_wilson_monolayer_one
  rw [hmain, hmono, mul_one]

/-- Concrete intended-domain joint-satisfiability witness: a trilayer (`n = 3`) irregularly
stacked (`isAB = ![true, false]`, `c = ![0.3, 0.7]`) Wilson/QWZ Chern insulator satisfies every
hypothesis of `greenTopologicalInvariant_multilayerHaldane` and has topological invariant
`3 ≠ 0`. -/
theorem exists_multilayer_haldane_nontrivial :
    ∃ (h₁ h₂ h₃ : ℝ × ℝ → ℝ) (isAB : Fin 2 → Bool) (c : Fin 2 → ℝ),
      ContDiff ℝ 2 h₁ ∧ ContDiff ℝ 2 h₂ ∧ ContDiff ℝ 2 h₃ ∧
      (∀ p₁ p₂, h₁ (p₁ + 2 * Real.pi, p₂) = h₁ (p₁, p₂)) ∧
      (∀ p₁ p₂, h₁ (p₁, p₂ + 2 * Real.pi) = h₁ (p₁, p₂)) ∧
      (∀ p₁ p₂, h₂ (p₁ + 2 * Real.pi, p₂) = h₂ (p₁, p₂)) ∧
      (∀ p₁ p₂, h₂ (p₁, p₂ + 2 * Real.pi) = h₂ (p₁, p₂)) ∧
      (∀ p₁ p₂, h₃ (p₁ + 2 * Real.pi, p₂) = h₃ (p₁, p₂)) ∧
      (∀ p₁ p₂, h₃ (p₁, p₂ + 2 * Real.pi) = h₃ (p₁, p₂)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        0 < h₁ p ^ 2 + h₂ p ^ 2 + h₃ p ^ 2) ∧
      Matrix.greenTopologicalInvariant
          (fun p ↦ multilayerHaldane 3 (h₁ p) (h₂ p) (h₃ p)
            (fun k ↦ stackingHopping (isAB k) (c k : ℂ))) = 3 ∧
      Matrix.greenTopologicalInvariant
          (fun p ↦ multilayerHaldane 3 (h₁ p) (h₂ p) (h₃ p)
            (fun k ↦ stackingHopping (isAB k) (c k : ℂ))) ≠ 0 := by
  refine ⟨fun p ↦ Real.sin p.1, fun p ↦ Real.sin p.2,
    fun p ↦ 1 + Real.cos p.1 + Real.cos p.2, ![true, false], ![3 / 10, 7 / 10],
    Real.contDiff_sin.comp contDiff_fst, Real.contDiff_sin.comp contDiff_snd,
    (contDiff_const.add (Real.contDiff_cos.comp contDiff_fst)).add
      (Real.contDiff_cos.comp contDiff_snd),
    fun _ _ ↦ by simp [Real.sin_add_two_pi], fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun _ _ ↦ by simp [Real.sin_add_two_pi],
    fun _ _ ↦ by simp [Real.cos_add_two_pi], fun _ _ ↦ by simp [Real.cos_add_two_pi],
    fun p _ ↦ by linarith [wilson_one_gap_pos p], ?_, ?_⟩
  · simpa using greenTopologicalInvariant_wilson_multilayer_one 3 ![true, false] ![3 / 10, 7 / 10]
  · rw [greenTopologicalInvariant_wilson_multilayer_one 3 ![true, false] ![3 / 10, 7 / 10]]
    norm_num

end WilsonWitness

end Papers.arxiv_2302_00307
