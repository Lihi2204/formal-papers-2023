module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.LyapunovSchmidt
public import Papers.arxiv_2311_13506.Defs

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Lyapunov–Schmidt Reduction and Jet Formulas on the Tail System

Formalization of the simple-eigenvalue linear algebra and the Lyapunov–Schmidt reduction on the
parameter-dependent tail system `φ(λ, x₂) = F^{\overline{N}_2}(b_c(λ), x₂, λ)` for feedforward
coalescence networks `N = N₁ ∘ N₂` under standard Lean axioms.

## Main declarations

- `dotLeftCLM`, `range_sub_smul_eq_ker_dotLeftCLM`,
  `dotProduct_ne_zero_iff_rootMultiplicity_eq_one`,
  `exists_simple_eigenvectors_of_rootMultiplicity_eq_one`: left/right eigenvector pairing and
  characterization of algebraic simplicity (`rootMultiplicity = 1`).
- `reducedTailPhi`, `tailPhiOpen`, `tailJacobianMatrix`, `tailSplitting`, `tailComplementW`,
  `tailReducedPsi`, `exists_rect_tailLyapunovSchmidt`: rank-one Lyapunov–Schmidt decomposition
  `φ(λ, y v + W(λ, y)) = 0 ↔ ψ(λ, y) = 0` on an open rectangle around `(0, 0)`.
- `deriv_tailComplementW_y_zero`, `fderiv_tailComplementW_lam_zero`,
  `deriv_tailComplementW_lam_zero_ne_zero`, `deriv_tailReducedPsi_y_zero`,
  `deriv_tailReducedPsi_lam_zero`, `deriv_tailReducedPsi_lam_zero_eq_zero`: first partial
  derivatives of `W` and `ψ` at `(0, 0)`.
- `fderiv_fderiv_tailReducedPsi_eq`, `deriv_deriv_tailReducedPsi_y_zero`,
  `deriv_deriv_tailReducedPsi_y_zero_ne_zero_iff`, `deriv_lam_deriv_y_tailReducedPsi_zero`,
  `deriv_lam_deriv_y_tailReducedPsi_zero_eq_of_zero`, `deriv_deriv_tailReducedPsi_lam_zero`:
  second partial derivatives `ψ_{yy}`, `ψ_{yλ}`, and `ψ_{λλ}` at `(0, 0)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2,
L1815–1861):
- Lyapunov–Schmidt reduction of `φ(x₂, λ) = \overline{F}^{N₂}(b_c(λ), x₂, λ)` (L1819–1830):
  `reducedTailPhi`, `tailComplementW`, `tailReducedPsi`, `exists_rect_tailLyapunovSchmidt`,
  `deriv_tailReducedPsi_y_zero`, `deriv_tailReducedPsi_lam_zero_eq_zero`.
- Second-derivative formulas `ψ_{yy}`, `ψ_{yλ}`, `ψ_{λλ}` and simple-eigenvalue pairing
  `⟨v*, v⟩ ≠ 0` (L1847–1861): `deriv_deriv_tailReducedPsi_y_zero`,
  `deriv_lam_deriv_y_tailReducedPsi_zero`, `deriv_deriv_tailReducedPsi_lam_zero`,
  `dotProduct_ne_zero_iff_rootMultiplicity_eq_one`.
-/

public section

namespace Papers.arxiv_2311_13506

open Filter Matrix Polynomial Set Topology
open scoped ContDiff

/-! ### 1. Simple Eigenvalues, Left/Right Eigenvectors, and Range Annihilation -/

section SimpleEigenLinearAlgebra

/-- Continuous linear functional `y ↦ w ⬝ᵥ y` on `Fin m → ℝ`. -/
def dotLeftCLM {m : ℕ} (w : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  { toFun := fun y ↦ w ⬝ᵥ y, map_add' := dotProduct_add w,
    map_smul' := fun c y ↦ dotProduct_smul c w y, cont := by fun_prop }

lemma dotLeftCLM_def {m : ℕ} (w : Fin m → ℝ) :
    (dotLeftCLM w : (Fin m → ℝ) → ℝ) = fun y ↦ w ⬝ᵥ y := by rfl

@[simp, grind =] theorem dotLeftCLM_apply {m : ℕ} (w y : Fin m → ℝ) :
    dotLeftCLM w y = w ⬝ᵥ y := by rfl

theorem dotProduct_self_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

theorem dotProduct_self_ne_zero_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ v ≠ 0 := (dotProduct_self_pos_of_ne_zero hv).ne'

private lemma dotProduct_mulVec_sub_smul_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {μ : ℝ} {w : Fin m → ℝ} (hw : Aᵀ *ᵥ w = μ • w) (x : Fin m → ℝ) :
    w ⬝ᵥ (A.toLin' - μ • 1) x = 0 := by
  have h2 : w ⬝ᵥ (A - μ • 1) *ᵥ x = ((Aᵀ - μ • 1) *ᵥ w) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, show w ᵥ* (A - μ • 1) = (A - μ • 1)ᵀ *ᵥ w from
      (Matrix.mulVec_transpose (A - μ • 1) w).symm, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (Aᵀ - μ • 1) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw, sub_self]
  simpa [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLin'_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using
      h2.trans (by rw [h1, zero_dotProduct])

/-- When `dim ker(A - μI) = 1` and `v* ≠ 0` satisfies `Aᵀ v* = μ v*`, the range of `A - μI`
coincides with the hyperplane `ker (v* ⬝ᵥ ·)`. -/
theorem range_sub_smul_eq_ker_dotLeftCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (μ : ℝ)
    {vstar : Fin m → ℝ} (hvstar0 : vstar ≠ 0) (hvstar : Aᵀ *ᵥ vstar = μ • vstar)
    (hker : Module.finrank ℝ
      (LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ)))) = 1) :
    LinearMap.range (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ))) =
      LinearMap.ker (dotLeftCLM vstar : (Fin m → ℝ) →ₗ[ℝ] ℝ) := by
  have hle : LinearMap.range (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ))) ≤
      LinearMap.ker (dotLeftCLM vstar : (Fin m → ℝ) →ₗ[ℝ] ℝ) := by
    rintro _ ⟨x, rfl⟩; exact dotProduct_mulVec_sub_smul_eq_zero hvstar x
  have hsurj : Function.Surjective (dotLeftCLM vstar : (Fin m → ℝ) →ₗ[ℝ] ℝ) := fun r ↦ by
    refine ⟨(r / (vstar ⬝ᵥ vstar)) • vstar, ?_⟩
    change dotLeftCLM vstar ((r / (vstar ⬝ᵥ vstar)) • vstar) = r
    simp only [dotLeftCLM_apply, dotProduct_smul, smul_eq_mul]
    field_simp [dotProduct_self_ne_zero_of_ne_zero hvstar0]
  have hrk1 := LinearMap.finrank_range_add_finrank_ker
    (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ)))
  have hrk2 := LinearMap.finrank_range_add_finrank_ker
    (dotLeftCLM vstar : (Fin m → ℝ) →ₗ[ℝ] ℝ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrk2
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- When `dim ker(A - μI) = 1`, `v ≠ 0` is a right `μ`-eigenvector, and `v* ≠ 0` is a left
`μ`-eigenvector, `v* ⬝ᵥ v ≠ 0` holds iff `μ` is algebraically simple (`rootMultiplicity = 1`). -/
theorem dotProduct_ne_zero_iff_rootMultiplicity_eq_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (μ : ℝ) {v vstar : Fin m → ℝ} (hv0 : v ≠ 0) (hv : A *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : Aᵀ *ᵥ vstar = μ • vstar)
    (hker : Module.finrank ℝ
      (LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ)))) = 1) :
    vstar ⬝ᵥ v ≠ 0 ↔ A.charpoly.rootMultiplicity μ = 1 := by
  let T : Module.End ℝ (Fin m → ℝ) := A.toLin' - μ • 1
  rw [show vstar ⬝ᵥ v ≠ 0 ↔ v ∉ LinearMap.range T by
    rw [range_sub_smul_eq_ker_dotLeftCLM A μ hvstar0 hvstar hker]; simp [LinearMap.mem_ker]]
  have hv_mem : v ∈ LinearMap.ker T := by simp [T, LinearMap.mem_ker, Matrix.toLin'_apply, hv]
  have hspan : LinearMap.ker T = Submodule.span ℝ {v} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      (by rw [finrank_span_singleton hv0, hker])).symm
  rw [show A.charpoly.rootMultiplicity μ =
      Module.finrank ℝ (Module.End.maxGenEigenspace A.toLin' μ) by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin']]
  have h2cast : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := rfl
  constructor
  · intro hv_not
    have hdisj : Disjoint (LinearMap.ker T) (LinearMap.range T) := by
      rw [Submodule.disjoint_def, hspan]; intro x hx1 hx2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [inv_smul_smul₀ hc] using (LinearMap.range T).smul_mem c⁻¹ hx2)
          hv_not
    have hker2 : Module.End.genEigenspace A.toLin' μ 2 =
        Module.End.genEigenspace A.toLin' μ 1 := by
      refine le_antisymm ?_ ((Module.End.genEigenspace A.toLin' μ).monotone (by decide))
      intro x hx; rw [h2cast, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx
      have hTx : T x ∈ LinearMap.ker T ⊓ LinearMap.range T :=
        ⟨LinearMap.mem_ker.mpr (by
          change T (T x) = 0
          rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_two]; exact hx), ⟨x, rfl⟩⟩
      rw [hdisj.eq_bot, Submodule.mem_bot] at hTx
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Module.End.mem_genEigenspace_nat, pow_one]
      exact hTx
    rw [Module.End.maxGenEigenspace_eq_of_genEigenspace_succ_eq (n := 1) hker2,
      show ((1 : ℕ) : ℕ∞) = 1 from rfl, Module.End.genEigenspace_one]
    exact hker
  · intro hmax ⟨w, hw⟩
    have hw2 : w ∈ Module.End.genEigenspace A.toLin' μ 2 := by
      rw [h2cast, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_two,
        Module.End.mul_eq_comp, LinearMap.comp_apply]
      change T (T w) = 0; rw [hw]; exact hv_mem
    have hw1 : w ∉ LinearMap.ker T := fun hwk ↦ hv0 (hw.symm.trans (LinearMap.mem_ker.mp hwk))
    have hle1 : LinearMap.ker T ≤ Module.End.maxGenEigenspace A.toLin' μ := by
      rw [← Module.End.genEigenspace_one]; exact Module.End.genEigenspace_le_maximal A.toLin' μ 1
    have hfr := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle1 fun heq ↦ hw1 (by
      rw [heq]; exact Module.End.genEigenspace_le_maximal A.toLin' μ 2 hw2))
    dsimp only [T] at hfr; rw [hker, hmax] at hfr; exact Nat.lt_irrefl 1 hfr

/-- From `rootMultiplicity μ A.charpoly = 1`, construct `dim ker(A - μI) = 1` and nonzero right
and left `μ`-eigenvectors `v`, `v*` with `v* ⬝ᵥ v ≠ 0` and `range (A - μI) = ker (v* ⬝ᵥ ·)`. -/
theorem exists_simple_eigenvectors_of_rootMultiplicity_eq_one {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (μ : ℝ) (hmult : A.charpoly.rootMultiplicity μ = 1) :
    Module.finrank ℝ (LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ)))) = 1 ∧
      ∃ v vstar : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v ∧ vstar ≠ 0 ∧ Aᵀ *ᵥ vstar = μ • vstar ∧
        vstar ⬝ᵥ v ≠ 0 ∧
        LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ))) = Submodule.span ℝ {v} ∧
        LinearMap.range (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ))) =
          LinearMap.ker (dotLeftCLM vstar : (Fin m → ℝ) →ₗ[ℝ] ℝ) := by
  have hmax : Module.finrank ℝ (Module.End.maxGenEigenspace A.toLin' μ) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hmult]
  have hroot : A.charpoly.IsRoot μ :=
    (Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero).mp (hmult ▸ Nat.one_pos)
  have hc (B : Matrix (Fin m) (Fin m) ℝ) (hr : B.charpoly.IsRoot μ) :
      Polynomial.constantCoeff (B.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ))).charpoly = 0 := by
    rw [LinearMap.charpoly_sub_smul, Polynomial.constantCoeff_apply,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, Matrix.charpoly_toLin']; exact hr
  obtain ⟨v, hv0, hv_eq⟩ := (LinearMap.charpoly_constantCoeff_eq_zero_iff _).mp (hc A hroot)
  obtain ⟨vstar, hvstar0, hvstar_eq⟩ := (LinearMap.charpoly_constantCoeff_eq_zero_iff _).mp
    (hc Aᵀ (by rwa [Matrix.charpoly_transpose]))
  have hv : A *ᵥ v = μ • v := by
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLin'_apply, sub_eq_zero] using hv_eq
  have hvstar : Aᵀ *ᵥ vstar = μ • vstar := by
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLin'_apply,
      sub_eq_zero] using hvstar_eq
  have hv_mem : v ∈ LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ))) := hv_eq
  have : Nontrivial (LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ)))) :=
    ⟨⟨⟨v, hv_mem⟩, 0, Subtype.coe_ne_coe.mp (by simpa using hv0)⟩⟩
  have hker_pos : 0 < Module.finrank ℝ
      (LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ)))) := Module.finrank_pos
  have hle : LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ))) ≤
      Module.End.maxGenEigenspace A.toLin' μ := by
    rw [← Module.End.genEigenspace_one]; exact Module.End.genEigenspace_le_maximal A.toLin' μ 1
  have hker_le := (Submodule.finrank_mono hle).trans_eq hmax
  have hker1 : Module.finrank ℝ
      (LinearMap.ker (A.toLin' - μ • (1 : Module.End ℝ (Fin m → ℝ)))) = 1 := by omega
  exact ⟨hker1, v, vstar, hv0, hv, hvstar0, hvstar,
    (dotProduct_ne_zero_iff_rootMultiplicity_eq_one A μ hv0 hv hvstar0 hvstar hker1).mpr hmult,
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      (by rw [finrank_span_singleton hv0, hker1])).symm,
    range_sub_smul_eq_ker_dotLeftCLM A μ hvstar0 hvstar hker1⟩

end SimpleEigenLinearAlgebra

/-! ### 2. Lyapunov–Schmidt Reduction and Jet Formulas on `tailSystem` -/

section TailLyapunovSchmidt

/-- The reduced parameter-dependent tail system `φ(λ, x₂) = F^{\overline{N}_2}(b_c(λ), x₂, λ)`
on `ℝ × (Fin m₂ → ℝ)`. -/
def reducedTailPhi {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) : ℝ × (Fin m₂ → ℝ) → Fin m₂ → ℝ :=
  fun p ↦ tailSystem W₂ g h (b_c p.1, p.2, p.1)

lemma reducedTailPhi_def {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) :
    reducedTailPhi W₂ g h b_c = fun p ↦ tailSystem W₂ g h (b_c p.1, p.2, p.1) := by rfl

@[simp, grind =] theorem reducedTailPhi_apply {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ)
    (b_c : ℝ → ℝ) (lam : ℝ) (x₂ : Fin m₂ → ℝ) :
    reducedTailPhi W₂ g h b_c (lam, x₂) = tailSystem W₂ g h (b_c lam, x₂, lam) := by rfl

theorem reducedTailPhi_zero {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg0 : g (0, 0) = 0) (hbc0 : b_c 0 = 0) :
    reducedTailPhi W₂ g h b_c (0, 0) = 0 := by
  simp [reducedTailPhi, hbc0, tailSystem_zero_right W₂ hdiff hg0]

theorem contDiffAt_reducedTailPhi {m₂ : ℕ} {k : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    {b_c : ℝ → ℝ} (hg : ContDiffAt ℝ k g (0, 0)) (hh : ContDiffAt ℝ k h (0, 0, 0))
    (hbc : ContDiffAt ℝ k b_c 0) (hbc0 : b_c 0 = 0) :
    ContDiffAt ℝ k (reducedTailPhi W₂ g h b_c) (0, 0) := by
  have htail : ContDiffAt ℝ k (tailSystem W₂ g h) (b_c 0, (0 : Fin m₂ → ℝ), (0 : ℝ)) := by
    rw [hbc0]; exact contDiffAt_tailSystem W₂ (fun _ ↦ hg) (fun _ ↦ hh) (fun _ _ ↦ hh)
  exact ContDiffAt.comp (0, (0 : Fin m₂ → ℝ)) htail
    ((hbc.comp (0, (0 : Fin m₂ → ℝ)) contDiffAt_fst).prodMk
      (contDiffAt_snd.prodMk contDiffAt_fst))

/-- Canonical open neighborhood of `(0, 0)` on which `reducedTailPhi W₂ g h b_c` is `C^k`. -/
def tailPhiOpen {m₂ : ℕ} (k : ℕ) (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) : Set (ℝ × (Fin m₂ → ℝ)) :=
  interior {p | ContDiffAt ℝ k (reducedTailPhi W₂ g h b_c) p}

lemma tailPhiOpen_def {m₂ : ℕ} (k : ℕ) (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) :
    tailPhiOpen k W₂ g h b_c = interior {p | ContDiffAt ℝ k (reducedTailPhi W₂ g h b_c) p} := by
  rfl

theorem isOpen_tailPhiOpen {m₂ : ℕ} (k : ℕ) (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) :
    IsOpen (tailPhiOpen k W₂ g h b_c) := by exact isOpen_interior

theorem zero_mem_tailPhiOpen {m₂ : ℕ} {k : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ}
    (hg : ContDiffAt ℝ k g (0, 0)) (hh : ContDiffAt ℝ k h (0, 0, 0))
    (hbc : ContDiffAt ℝ k b_c 0) (hbc0 : b_c 0 = 0) :
    (0, (0 : Fin m₂ → ℝ)) ∈ tailPhiOpen k W₂ g h b_c := by
  exact mem_interior_iff_mem_nhds.mpr
    ((contDiffAt_reducedTailPhi W₂ hg hh hbc hbc0).eventually (by simp))

theorem contDiffOn_tailPhiOpen {m₂ : ℕ} (k : ℕ) (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) :
    ContDiffOn ℝ k (reducedTailPhi W₂ g h b_c) (tailPhiOpen k W₂ g h b_c) := by
  exact fun _ hp ↦ (interior_subset hp).contDiffWithinAt

/-- Origin Jacobian matrix `\underline{\overline{J}}_F^{N₂}` in `Fin m₂ → ℝ`. -/
noncomputable def tailJacobianMatrix {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) : Matrix (Fin m₂) (Fin m₂) ℝ :=
  dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
    fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)

lemma tailJacobianMatrix_def {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) :
    tailJacobianMatrix W₂ g h = dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian) := by rfl

theorem tailJacobianMatrix_eq_smul {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {μ : ℝ}
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0) :
    tailJacobianMatrix W₂ g h =
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • (dropFirstSubmatrix W₂.outLaplacian - μ • 1) := by
  rw [tailJacobianMatrix_def, dropFirstSubmatrix_add, dropFirstSubmatrix_smul,
    dropFirstSubmatrix_one, dropFirstSubmatrix_smul, eq_neg_of_add_eq_zero_left hcond]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]; ring

theorem differentiableAt_reducedTailPhi {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hbc : DifferentiableAt ℝ b_c 0) (hbc0 : b_c 0 = 0) :
    DifferentiableAt ℝ (reducedTailPhi W₂ g h b_c) (0, 0) := by
  refine differentiableAt_pi.mpr fun i ↦ ?_
  rw [show (fun p : ℝ × (Fin m₂ → ℝ) ↦ reducedTailPhi W₂ g h b_c p i) = fun p ↦
      g (p.2 i, p.1) + W₂ i.succ 0 * h (p.2 i, b_c p.1, p.1) +
        ∑ j : Fin m₂, W₂ i.succ j.succ * h (p.2 i, p.2 j, p.1) from
    funext fun p ↦ tailSystem_apply W₂ g h (b_c p.1) p.2 p.1 i]
  have hx : ∀ a : Fin m₂, DifferentiableAt ℝ (fun p : ℝ × (Fin m₂ → ℝ) ↦ p.2 a) (0, 0) :=
    fun a ↦ by fun_prop
  have hh' : DifferentiableAt ℝ h (0, b_c 0, 0) := by rw [hbc0]; exact hh
  exact ((hg.comp (0, (0 : Fin m₂ → ℝ)) ((hx i).prodMk differentiableAt_fst)).add
    ((hh'.comp (0, (0 : Fin m₂ → ℝ)) ((hx i).prodMk ((hbc.comp (0, (0 : Fin m₂ → ℝ))
      differentiableAt_fst).prodMk differentiableAt_fst))).const_mul (W₂ i.succ 0))).add
    (DifferentiableAt.fun_sum fun j _ ↦ (hh.comp (0, (0 : Fin m₂ → ℝ))
      ((hx i).prodMk ((hx j).prodMk differentiableAt_fst))).const_mul (W₂ i.succ j.succ))

theorem spatialFDeriv_reducedTailPhi_eq {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : DifferentiableAt ℝ b_c 0) (hbc0 : b_c 0 = 0) :
    spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0 =
      (tailJacobianMatrix W₂ g h).toLin'.toContinuousLinearMap := by
  rw [← fderiv_timeSlice (differentiableAt_reducedTailPhi W₂ hg hh hbc hbc0),
    show (fun x₂ : Fin m₂ → ℝ ↦ reducedTailPhi W₂ g h b_c (0, x₂)) =
      fun x₂ ↦ tailSystem W₂ g h (0, x₂, 0) from funext fun x₂ ↦ by simp [hbc0],
    fderiv_tailSystem_x2 W₂ hg hh (eq_neg_of_add_eq_zero_left
      (by rw [add_comm]; exact isDiffusive_deriv_add_eq_zero hdiff hh)), tailJacobianMatrix_def]

theorem fderiv_reducedTailPhi_inl {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ}
    (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hh : DifferentiableAt ℝ h (0, 0, 0)) (hdiff : IsDiffusive h)
    (hbc : DifferentiableAt ℝ b_c 0) (hbc0 : b_c 0 = 0) (hg : DifferentiableAt ℝ g (0, 0)) :
    fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0) (1, 0) =
      (deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian := by
  have hparam := (hasDerivAt_parameterCurve
    (differentiableAt_reducedTailPhi W₂ hg hh hbc hbc0)).congr_deriv (timeFDeriv_apply _ _ _)
  have hh3 : fderiv ℝ h (0, 0, 0) (0, 0, 1) = 0 := by
    have hc : HasDerivAt (fun lam : ℝ ↦ h (0, 0, lam)) (fderiv ℝ h (0, 0, 0) (0, 0, 1)) 0 :=
      hh.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))))
    rw [show (fun lam : ℝ ↦ h (0, 0, lam)) = 0 from funext fun lam ↦ hdiff 0 lam] at hc
    exact HasDerivAt.unique hc (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hh2 : fderiv ℝ h (0, 0, 0) (0, 1, 0) = -fderiv ℝ h (0, 0, 0) (1, 0, 0) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact isDiffusive_deriv_add_eq_zero hdiff hh)
  have hh' : HasFDerivAt h (fderiv ℝ h (0, 0, 0)) (0, b_c 0, 0) := by
    rw [hbc0]; exact hh.hasFDerivAt
  ext i
  have hev : (fun lam ↦ reducedTailPhi W₂ g h b_c (lam, 0) i) =ᶠ[𝓝 0]
      fun lam ↦ W₂ i.succ 0 * h (0, b_c lam, lam) := by
    filter_upwards [hg_triv] with lam hgl
    simp [reducedTailPhi_apply, tailSystem_apply, hgl, hdiff 0 lam]
  have hc : HasDerivAt (fun lam ↦ W₂ i.succ 0 * h (0, b_c lam, lam))
      (W₂ i.succ 0 * fderiv ℝ h (0, 0, 0) (0, deriv b_c 0, 1)) 0 :=
    (hh'.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hbc.hasDerivAt.prodMk (hasDerivAt_id (0 : ℝ))))).const_mul (W₂ i.succ 0)
  have hparam_i : HasDerivAt (fun lam ↦ reducedTailPhi W₂ g h b_c (lam, 0) i)
      (fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0) (1, 0) i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      0 hparam
  have hpi := (hparam_i.congr_of_eventuallyEq hev.symm).unique hc
  simp only [Pi.smul_apply, smul_eq_mul, firstCol_apply,
    Matrix.outLaplacian_apply_of_ne _ (Fin.succ_ne_zero i)] at hpi ⊢
  rw [hpi, show ((0 : ℝ), deriv b_c 0, (1 : ℝ)) =
      deriv b_c 0 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, hh2, hh3, smul_eq_mul]; ring

theorem ker_spatialFDeriv_reducedTailPhi {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ} {μ : ℝ} {v : Fin m₂ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : DifferentiableAt ℝ b_c 0) (hbc0 : b_c 0 = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v) :
    (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).ker = Submodule.span ℝ {v} := by
  have hker1 := (exists_simple_eigenvectors_of_rootMultiplicity_eq_one
    (dropFirstSubmatrix W₂.outLaplacian) μ hmult).1
  let T := (dropFirstSubmatrix W₂.outLaplacian).toLin' - μ • (1 : Module.End ℝ (Fin m₂ → ℝ))
  have hL : ((spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0 :
      (Fin m₂ → ℝ) →L[ℝ] Fin m₂ → ℝ) : (Fin m₂ → ℝ) →ₗ[ℝ] Fin m₂ → ℝ) =
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • T := by
    rw [spatialFDeriv_reducedTailPhi_eq W₂ hg hh hdiff hbc hbc0,
      tailJacobianMatrix_eq_smul W₂ hcond]
    ext x i; simp [T, Matrix.toLin'_apply]
  change LinearMap.ker ((spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0 :
    (Fin m₂ → ℝ) →L[ℝ] Fin m₂ → ℝ) : (Fin m₂ → ℝ) →ₗ[ℝ] Fin m₂ → ℝ) = Submodule.span ℝ {v}
  rw [hL, LinearMap.ker_smul T _ hh1]
  exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (by simp [T, LinearMap.mem_ker, Matrix.toLin'_apply, hv])))
    (by rw [finrank_span_singleton hv0, hker1])).symm

theorem range_tailJacobianMatrix_eq_ker_dotLeftCLM {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {μ : ℝ} {vstar : Fin m₂ → ℝ}
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar) :
    LinearMap.range (tailJacobianMatrix W₂ g h).toLin' =
      LinearMap.ker (dotLeftCLM vstar : (Fin m₂ → ℝ) →ₗ[ℝ] ℝ) := by
  have hker1 := (exists_simple_eigenvectors_of_rootMultiplicity_eq_one
    (dropFirstSubmatrix W₂.outLaplacian) μ hmult).1
  let T := (dropFirstSubmatrix W₂.outLaplacian).toLin' - μ • (1 : Module.End ℝ (Fin m₂ → ℝ))
  have hJ : (tailJacobianMatrix W₂ g h).toLin' = fderiv ℝ h (0, 0, 0) (1, 0, 0) • T := by
    rw [tailJacobianMatrix_eq_smul W₂ hcond]; ext x i; simp [T, Matrix.toLin'_apply]
  have hran_T : LinearMap.range (fderiv ℝ h (0, 0, 0) (1, 0, 0) • T) = LinearMap.range T := by
    ext y; simp only [LinearMap.mem_range, LinearMap.smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨fderiv ℝ h (0, 0, 0) (1, 0, 0) • x, by simpa [map_smul] using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨(fderiv ℝ h (0, 0, 0) (1, 0, 0))⁻¹ • x,
        by rw [map_smul, smul_smul, mul_inv_cancel₀ hh1, one_smul, hx]⟩⟩
  rw [hJ, hran_T]
  exact range_sub_smul_eq_ker_dotLeftCLM (dropFirstSubmatrix W₂.outLaplacian) μ
    hvstar0 hvstar hker1

theorem range_spatialFDeriv_reducedTailPhi {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ} {μ : ℝ} {vstar : Fin m₂ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : DifferentiableAt ℝ b_c 0) (hbc0 : b_c 0 = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar) :
    (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).range =
      LinearMap.ker (dotLeftCLM vstar : (Fin m₂ → ℝ) →ₗ[ℝ] ℝ) := by
  rw [spatialFDeriv_reducedTailPhi_eq W₂ hg hh hdiff hbc hbc0]
  exact range_tailJacobianMatrix_eq_ker_dotLeftCLM W₂ hcond hh1 hmult hvstar0 hvstar

/-- Rank-one Lyapunov–Schmidt splitting of `reducedTailPhi W₂ g h b_c` at `(0, 0)` on `Fin m₂ → ℝ`
using `(v ⬝ᵥ ·) / (v ⬝ᵥ v)` and `v* ⬝ᵥ ·`. -/
noncomputable def tailSplitting {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ)
    (b_c : ℝ → ℝ) (μ : ℝ) (v vstar : Fin m₂ → ℝ)
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : DifferentiableAt ℝ b_c 0) (hbc0 : b_c 0 = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar) :
    Bifurcation.LyapunovSchmidtSplitting
      (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0) :=
  Bifurcation.LyapunovSchmidtSplitting.ofRankOne
    (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0)
    v ((v ⬝ᵥ v)⁻¹ • dotLeftCLM v)
    (by simp [inv_mul_cancel₀ (dotProduct_self_ne_zero_of_ne_zero hv0)])
    (ker_spatialFDeriv_reducedTailPhi W₂ hg hh hdiff hbc hbc0 hcond hh1 hmult hv0 hv)
    ((vstar ⬝ᵥ vstar)⁻¹ • vstar) (dotLeftCLM vstar)
    (by simp [inv_mul_cancel₀ (dotProduct_self_ne_zero_of_ne_zero hvstar0)])
    (range_spatialFDeriv_reducedTailPhi W₂ hg hh hdiff hbc hbc0 hcond hh1 hmult hvstar0 hvstar)

lemma mem_ker_tailSplitting {m₂ : ℕ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ} {μ : ℝ} {v : Fin m₂ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : DifferentiableAt ℝ b_c 0) (hbc0 : b_c 0 = 0)
    (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0) :
    v ∈ (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    spatialFDeriv_reducedTailPhi_eq W₂ hg hh hdiff hbc hbc0, tailJacobianMatrix_eq_smul W₂ hcond]
  simp [Matrix.toLin'_apply, hv]

private noncomputable def tailKerLift {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ)
    (b_c : ℝ → ℝ) {v : Fin m₂ → ℝ}
    (hv_ker : v ∈ (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).ker) :
    ℝ × ℝ →L[ℝ] ℝ × (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).ker :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (⟨v, hv_ker⟩ : _) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma fderiv_fderiv_clm_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {g : E → F} {b : E}
    (hg : ContDiffAt ℝ 2 g b) (u w : E) :
    fderiv ℝ (fderiv ℝ (L ∘ g)) b u w = L (fderiv ℝ (fderiv ℝ g) b u w) := by
  rw [TauCeti.fderiv_fderiv_comp_apply L.contDiff.contDiffAt hg u w,
    show fderiv ℝ (fderiv ℝ L) (g b) = 0 by
      rw [show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv, fderiv_const_apply]]
  simp [L.fderiv]

section TailWAndPsi
variable {m₂ : ℕ} (k : ℕ) (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
  (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) (μ : ℝ) (v vstar : Fin m₂ → ℝ)
  (hk : 1 ≤ k) (hg : ContDiffAt ℝ k g (0, 0)) (hh : ContDiffAt ℝ k h (0, 0, 0))
  (hdiff : IsDiffusive h) (hbc : ContDiffAt ℝ k b_c 0) (hbc0 : b_c 0 = 0)
  (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
  (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
  (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
  (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
  (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar)

/-- Complementary Lyapunov–Schmidt map `W(λ, y) ∈ (span {v})⊥` solving the range projection of
`reducedTailPhi W₂ g h b_c (λ, y v + W(λ, y)) = 0`. -/
noncomputable def tailComplementW : ℝ × ℝ → Fin m₂ → ℝ :=
  let hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0)
    (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0
    hvstar
  let hv_ker := mem_ker_tailSplitting (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hv hcond
  fun p ↦ (S.complementMap (isOpen_tailPhiOpen k W₂ g h b_c)
    (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c)
    hk0 (p.1, ⟨p.2 • v, Submodule.smul_mem _ p.2 hv_ker⟩) : Fin m₂ → ℝ)

/-- Scalar Lyapunov–Schmidt reduced map `ψ(λ, y) = v* ⬝ᵥ φ(λ, y v + W(λ, y))`. -/
noncomputable def tailReducedPsi : ℝ × ℝ → ℝ :=
  fun p ↦ vstar ⬝ᵥ reducedTailPhi W₂ g h b_c
    (p.1, p.2 • v + tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar p)

local notation "tailW" => tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
  hcond hh1 hmult hv0 hv hvstar0 hvstar
local notation "tailPsi" => tailReducedPsi k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
  hcond hh1 hmult hv0 hv hvstar0 hvstar

lemma tailReducedPsi_def :
    tailPsi = fun p ↦ vstar ⬝ᵥ reducedTailPhi W₂ g h b_c (p.1, p.2 • v + tailW p) := by rfl

@[simp, grind =] theorem tailReducedPsi_apply (lam y : ℝ) :
    tailPsi (lam, y) = vstar ⬝ᵥ reducedTailPhi W₂ g h b_c (lam, y • v + tailW (lam, y)) := by rfl

theorem tailComplementW_zero : tailW (0, 0) = 0 := by
  dsimp only [tailComplementW]
  rw [show ((0 : ℝ), (⟨(0 : ℝ) • v, _⟩ :
      (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).ker)) = (0, 0) from
    Prod.ext rfl (Subtype.ext (zero_smul ℝ v)),
    Bifurcation.LyapunovSchmidtSplitting.complementMap_base, Submodule.coe_zero]

theorem tailReducedPsi_zero (hg0 : g (0, 0) = 0) : tailPsi (0, 0) = 0 := by
  simp [tailComplementW_zero, reducedTailPhi_zero W₂ hdiff hg0 hbc0]

theorem eventually_tailComplementW_lam_zero_eq_zero
    (hphi_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), reducedTailPhi W₂ g h b_c (lam, 0) = 0) :
    ∀ᶠ lam in 𝓝 (0 : ℝ), tailW (lam, 0) = 0 := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0)
    (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0
    hvstar
  filter_upwards [S.eventually_complementMap_zero_of_trivial (isOpen_tailPhiOpen k W₂ g h b_c)
    (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c)
    hk0 hphi_triv] with lam hSl
  dsimp only [tailComplementW]
  rw [show (lam, (⟨(0 : ℝ) • v, _⟩ :
      (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).ker)) = (lam, 0) from
    Prod.ext rfl (Subtype.ext (zero_smul ℝ v))]
  change ((S.complementMap (isOpen_tailPhiOpen k W₂ g h b_c)
    (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c)
    hk0 (lam, 0) : S.domCompl) : Fin m₂ → ℝ) = 0
  rw [hSl, Submodule.coe_zero]

theorem eventually_tailReducedPsi_lam_zero_eq_zero
    (hphi_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), reducedTailPhi W₂ g h b_c (lam, 0) = 0) :
    ∀ᶠ lam in 𝓝 (0 : ℝ), tailPsi (lam, 0) = 0 := by
  filter_upwards [hphi_triv,
    eventually_tailComplementW_lam_zero_eq_zero k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar hphi_triv] with lam hpl hWl
  rw [tailReducedPsi_apply, zero_smul, zero_add, hWl, hpl, dotProduct_zero]

theorem dotProduct_tailComplementW (p : ℝ × ℝ) : v ⬝ᵥ tailW p = 0 := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  have hmem : tailW p ∈ (tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0)
      (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv
      hvstar0 hvstar).domCompl := Subtype.prop _
  rw [tailSplitting, Bifurcation.LyapunovSchmidtSplitting.domCompl_ofRankOne] at hmem
  change (((v ⬝ᵥ v)⁻¹ • dotLeftCLM v) (tailW p)) = 0 at hmem
  simp only [smul_apply, dotLeftCLM_apply, smul_eq_mul] at hmem
  exact (mul_eq_zero.mp hmem).resolve_left (inv_ne_zero (dotProduct_self_ne_zero_of_ne_zero hv0))

theorem contDiffAt_tailComplementW : ContDiffAt ℝ k tailW (0, 0) := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
  let ι := tailKerLift W₂ g h b_c (mem_ker_tailSplitting (hg.differentiableAt hk0)
    (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hv hcond)
  have hS : ContDiffAt ℝ k (S.complementMap (isOpen_tailPhiOpen k W₂ g h b_c)
      (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0)
      (ι (0, 0)) := by
    simpa [ι, tailKerLift] using S.contDiffAt_complementMap_base (isOpen_tailPhiOpen k W₂ g h b_c)
      (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0
  exact S.domCompl.subtypeL.contDiff.contDiffAt.comp (0, 0) (hS.comp (0, 0) ι.contDiff.contDiffAt)

theorem contDiffAt_tailReducedPsi : ContDiffAt ℝ k tailPsi (0, 0) := by
  have hphi' : ContDiffAt ℝ k (reducedTailPhi W₂ g h b_c)
      ((0 : ℝ), (0 : ℝ) • v + tailW (0, 0)) := by
    simpa [tailComplementW_zero] using contDiffAt_reducedTailPhi W₂ hg hh hbc hbc0
  have harg : ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ (p.1, p.2 • v + tailW p)) (0, 0) :=
    contDiffAt_fst.prodMk ((contDiffAt_snd.smul contDiffAt_const).add
      (contDiffAt_tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar))
  exact (dotLeftCLM vstar).contDiff.contDiffAt.comp (0, 0)
    (ContDiffAt.comp (g := reducedTailPhi W₂ g h b_c) (0, 0) hphi' harg)

theorem exists_rect_tailLyapunovSchmidt (hg0 : g (0, 0) = 0) :
    ∃ η₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ContDiffOn ℝ k tailW (Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k tailPsi (Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀) ∧
      (∀ p ∈ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀,
        (p.1, p.2 • v + tailW p) ∈ tailPhiOpen k W₂ g h b_c) ∧
      ∀ p ∈ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀,
        reducedTailPhi W₂ g h b_c (p.1, p.2 • v + tailW p) = 0 ↔ tailPsi p = 0 := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
  let ι := tailKerLift W₂ g h b_c (mem_ker_tailSplitting (hg.differentiableAt hk0)
    (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hv hcond)
  obtain ⟨U, V, hU_open, h0U, _, _, hψ_cd, _, hmemUV, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap (isOpen_tailPhiOpen k W₂ g h b_c)
      (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0
      (reducedTailPhi_zero W₂ hdiff hg0 hbc0)
  have hpre : ι ⁻¹' U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    ι.continuous.continuousAt.preimage_mem_nhds
      (by simpa [ι, tailKerLift] using hU_open.mem_nhds h0U)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  obtain ⟨η₀, hη₀, hA_sub⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨ε₀, hε₀, hB_sub⟩ := Metric.mem_nhds_iff.mp hB
  let Uℝ : Set (ℝ × ℝ) := Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀
  have hUℝ_sub : Uℝ ⊆ ι ⁻¹' U := fun p hp ↦ hAB
    ⟨hA_sub (by simpa [Real.ball_eq_Ioo] using hp.1),
      hB_sub (by simpa [Real.ball_eq_Ioo] using hp.2)⟩
  have hW_cd : ContDiffOn ℝ k tailW Uℝ := S.domCompl.subtypeL.contDiff.comp_contDiffOn
    (hψ_cd.comp ι.contDiff.contDiffOn fun p hp ↦ hUℝ_sub hp)
  have hmem_phi : ∀ p ∈ Uℝ, (p.1, p.2 • v + tailW p) ∈ tailPhiOpen k W₂ g h b_c :=
    fun p hp ↦ by simpa [ι, tailKerLift, tailComplementW] using (hmemUV (ι p) (hUℝ_sub hp)).1
  have hpsi_cd : ContDiffOn ℝ k tailPsi Uℝ :=
    (dotLeftCLM vstar).contDiff.comp_contDiffOn
      (ContDiffOn.comp (g := reducedTailPhi W₂ g h b_c)
        (contDiffOn_tailPhiOpen k W₂ g h b_c) (contDiffOn_fst.prodMk
          (((contDiff_snd (E := ℝ) (F := ℝ)).smul
            (contDiff_const (𝕜 := ℝ) (c := v))).contDiffOn.add hW_cd)) hmem_phi)
  refine ⟨η₀, hη₀, ε₀, hε₀, hW_cd, hpsi_cd, hmem_phi, fun p hp ↦ ?_⟩
  let w := Bifurcation.LyapunovSchmidtSplitting.complementMap S
    (isOpen_tailPhiOpen k W₂ g h b_c) (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0)
    (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0 (ι p)
  have h2 := (hUV (ι p) (hUℝ_sub hp) w (hmemUV (ι p) (hUℝ_sub hp)).2).2
  rw [zero_add] at h2
  have h_ip : ((ι p).1, ↑(ι p).2 + (w : Fin m₂ → ℝ)) = (p.1, p.2 • v + tailW p) := rfl
  rw [h_ip] at h2
  have hred_iff : Bifurcation.LyapunovSchmidtSplitting.reducedMap S
      (isOpen_tailPhiOpen k W₂ g h b_c) (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0)
      (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0 (ι p) = 0 ↔ tailPsi p = 0 := by
    rw [Bifurcation.LyapunovSchmidtSplitting.reducedMap_def, S.projCoker_apply_eq_zero_iff,
      range_spatialFDeriv_reducedTailPhi W₂ (hg.differentiableAt hk0) (hh.differentiableAt hk0)
        hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hvstar0 hvstar]
    simp [LinearMap.mem_ker]; rfl
  exact h2.trans ⟨fun ⟨_, hr⟩ ↦ hred_iff.mp hr, fun hr ↦ ⟨rfl, hred_iff.mpr hr⟩⟩

private lemma hasFDerivAt_tailComplementW :
    let hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 :=
      (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
    let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0) (hh.differentiableAt hk0)
      hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
    let ι := tailKerLift W₂ g h b_c (mem_ker_tailSplitting (hg.differentiableAt hk0)
      (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hv hcond)
    HasFDerivAt tailW (S.domCompl.subtypeL.comp ((fderiv ℝ (S.complementMap
      (isOpen_tailPhiOpen k W₂ g h b_c) (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0)
      (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0) (0, 0)).comp ι)) (0, 0) := by
  intro hk0 S ι
  have hS_diff : HasFDerivAt (S.complementMap (isOpen_tailPhiOpen k W₂ g h b_c)
      (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0)
      (fderiv ℝ (S.complementMap (isOpen_tailPhiOpen k W₂ g h b_c)
        (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0)
        (0, 0)) (ι (0, 0)) := by
    simpa [ι, tailKerLift] using ((S.contDiffAt_complementMap_base (isOpen_tailPhiOpen k W₂ g h b_c)
      (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c)
      hk0).differentiableAt hk0).hasFDerivAt
  exact S.domCompl.subtypeL.hasFDerivAt.comp (0, 0) (hS_diff.comp (0, 0) ι.hasFDerivAt)

theorem fderiv_tailComplementW_apply_inr : fderiv ℝ tailW (0, 0) (0, 1) = 0 := by
  have hk1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le hk1).ne'
  let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
  let hv_ker := mem_ker_tailSplitting (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hv hcond
  rw [(hasFDerivAt_tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    show tailKerLift W₂ g h b_c hv_ker (0, 1) = (0, ⟨v, hv_ker⟩) by ext <;> simp [tailKerLift],
    S.fderiv_complementMap_apply_inr (isOpen_tailPhiOpen k W₂ g h b_c)
      (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk1]
  simp

theorem deriv_tailComplementW_y_zero : deriv (fun y ↦ tailW (0, y)) 0 = 0 := by
  have hdiffW := (contDiffAt_tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar).differentiableAt
    (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  rw [(hasFDerivAt_timeSlice hdiffW).hasDerivAt.deriv, spatialFDeriv_apply]
  exact fderiv_tailComplementW_apply_inr k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar

theorem fderiv_tailComplementW_lam_zero (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (him : (deriv b_c 0) • firstCol W₂.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix W₂ g h).toLin') :
    tailJacobianMatrix W₂ g h *ᵥ deriv (fun lam ↦ tailW (lam, 0)) 0 =
      -((deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian) := by
  have hk1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le hk1).ne'
  let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
  let hv_ker := mem_ker_tailSplitting (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hv hcond
  have hW_diff := (contDiffAt_tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar).differentiableAt hk0
  have h_eq := congrArg (fun L : (ℝ × ℝ) →L[ℝ] Fin m₂ → ℝ ↦ L (1, 0))
    (hasFDerivAt_tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar).fderiv
  simp only [ContinuousLinearMap.comp_apply,
    show tailKerLift W₂ g h b_c hv_ker (1, 0) = (1, 0) by ext <;> simp [tailKerLift],
    Submodule.coe_subtypeL, Submodule.coe_subtype] at h_eq
  rw [S.fderiv_complementMap_apply_inl (isOpen_tailPhiOpen k W₂ g h b_c)
    (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk1] at h_eq
  have hran : fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0) (1, 0) ∈
      (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).range := by
    rw [fderiv_reducedTailPhi_inl W₂ hg_triv (hh.differentiableAt hk0) hdiff
      (hbc.differentiableAt hk0) hbc0 (hg.differentiableAt hk0),
      range_spatialFDeriv_reducedTailPhi W₂ (hg.differentiableAt hk0) (hh.differentiableAt hk0)
      hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hvstar0 hvstar,
      ← range_tailJacobianMatrix_eq_ker_dotLeftCLM W₂ hcond hh1 hmult hvstar0 hvstar,
      show (deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian =
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • ((deriv b_c 0) • firstCol W₂.outLaplacian) by
          rw [smul_smul, mul_comm]]
    exact Submodule.smul_mem _ _ him
  have hproj : (S.projRange (fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0) (1, 0)) :
      Fin m₂ → ℝ) = fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0) (1, 0) := by
    have hsum := S.projCoker_add_projRange (fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0) (1, 0))
    rwa [S.projCoker_apply_eq_zero_iff.mpr hran, Submodule.coe_zero, zero_add] at hsum
  have hJW : (tailJacobianMatrix W₂ g h) *ᵥ deriv (fun lam ↦ tailW (lam, 0)) 0 =
      spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0 (fderiv ℝ tailW (0, 0) (1, 0)) := by
    rw [(hasDerivAt_parameterCurve hW_diff).deriv, timeFDeriv_apply,
      spatialFDeriv_reducedTailPhi_eq W₂ (hg.differentiableAt hk0) (hh.differentiableAt hk0)
      hdiff (hbc.differentiableAt hk0) hbc0]; rfl
  rw [hJW, h_eq, Submodule.coe_neg, map_neg, ← S.coe_equivRange, S.equivRange.apply_symm_apply,
    hproj, fderiv_reducedTailPhi_inl W₂ hg_triv (hh.differentiableAt hk0) hdiff
      (hbc.differentiableAt hk0) hbc0 (hg.differentiableAt hk0)]

theorem deriv_tailComplementW_lam_zero_ne_zero (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (him : (deriv b_c 0) • firstCol W₂.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix W₂ g h).toLin')
    (hbc' : deriv b_c 0 ≠ 0) (hLc : firstCol W₂.outLaplacian ≠ 0) :
    deriv (fun lam ↦ tailW (lam, 0)) 0 ≠ 0 := by
  intro h0
  have heq := fderiv_tailComplementW_lam_zero k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar hg_triv him
  rw [h0, Matrix.mulVec_zero, eq_comm, neg_eq_zero, smul_eq_zero] at heq
  exact heq.elim (mul_ne_zero hbc' hh1) hLc

theorem deriv_tailReducedPsi_y_zero : deriv (fun y ↦ tailPsi (0, y)) 0 = 0 := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  have hW_diff := (contDiffAt_tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar).differentiableAt hk0
  have hWy : HasDerivAt (fun y ↦ tailW (0, y)) 0 0 :=
    (hasFDerivAt_timeSlice hW_diff).hasDerivAt.congr_deriv (by
      rw [spatialFDeriv_apply]
      exact fderiv_tailComplementW_apply_inr k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar)
  have hL_diff : HasDerivAt (fun y ↦ ((0 : ℝ), y • v + tailW (0, y))) (0, v) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const v).add hWy)
  have hphi_diff : HasFDerivAt (reducedTailPhi W₂ g h b_c)
      (fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0)) ((0 : ℝ), (0 : ℝ) • v + tailW (0, 0)) := by
    simpa [tailComplementW_zero] using (differentiableAt_reducedTailPhi W₂
      (hg.differentiableAt hk0) (hh.differentiableAt hk0) (hbc.differentiableAt hk0)
      hbc0).hasFDerivAt
  have hcomp := (dotLeftCLM vstar).hasFDerivAt.comp_hasDerivAt 0
    (hphi_diff.comp_hasDerivAt (0 : ℝ) hL_diff)
  change HasDerivAt (fun y ↦ tailPsi (0, y)) _ 0 at hcomp
  have hv0' : spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0 v = 0 :=
    LinearMap.mem_ker.mp (mem_ker_tailSplitting (hg.differentiableAt hk0)
      (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hv hcond)
  rw [hcomp.deriv, ← spatialFDeriv_apply (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0 v, hv0',
    dotLeftCLM_apply, dotProduct_zero]

theorem deriv_tailReducedPsi_lam_zero (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0) :
    deriv (fun lam ↦ tailPsi (lam, 0)) 0 =
      (deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) * (vstar ⬝ᵥ firstCol W₂.outLaplacian) := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  have hW_diff := (contDiffAt_tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar).differentiableAt hk0
  have hWlam : HasDerivAt (fun lam ↦ tailW (lam, 0)) (deriv (fun lam ↦ tailW (lam, 0)) 0) 0 :=
    (hasDerivAt_parameterCurve hW_diff).congr_deriv (hasDerivAt_parameterCurve hW_diff).deriv.symm
  have hL_diff : HasDerivAt (fun lam ↦ (lam, (0 : ℝ) • v + tailW (lam, 0)))
      (1, deriv (fun lam ↦ tailW (lam, 0)) 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : Fin m₂ → ℝ)).add hWlam)
  have hphi_diff : HasFDerivAt (reducedTailPhi W₂ g h b_c)
      (fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0)) ((0 : ℝ), (0 : ℝ) • v + tailW (0, 0)) := by
    simpa [tailComplementW_zero] using (differentiableAt_reducedTailPhi W₂
      (hg.differentiableAt hk0) (hh.differentiableAt hk0) (hbc.differentiableAt hk0)
      hbc0).hasFDerivAt
  have hcomp := (dotLeftCLM vstar).hasFDerivAt.comp_hasDerivAt 0
    (hphi_diff.comp_hasDerivAt (0 : ℝ) hL_diff)
  change HasDerivAt (fun lam ↦ tailPsi (lam, 0)) _ 0 at hcomp
  have hvan : vstar ⬝ᵥ fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0)
      (0, deriv (fun lam ↦ tailW (lam, 0)) 0) = 0 := by
    rw [← spatialFDeriv_apply (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0]
    have hmem : spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0
        (deriv (fun lam ↦ tailW (lam, 0)) 0) ∈
        (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).range := ⟨_, rfl⟩
    rwa [range_spatialFDeriv_reducedTailPhi W₂ (hg.differentiableAt hk0)
      (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hvstar0
      hvstar] at hmem
  rw [hcomp.deriv, dotLeftCLM_apply,
    show ((1 : ℝ), deriv (fun lam ↦ tailW (lam, 0)) 0) =
      (1, 0) + (0, deriv (fun lam ↦ tailW (lam, 0)) 0) by ext <;> simp, map_add, dotProduct_add,
    hvan, add_zero, fderiv_reducedTailPhi_inl W₂ hg_triv (hh.differentiableAt hk0) hdiff
      (hbc.differentiableAt hk0) hbc0 (hg.differentiableAt hk0), dotProduct_smul, smul_eq_mul]

theorem deriv_tailReducedPsi_lam_zero_eq_zero (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (him : (deriv b_c 0) • firstCol W₂.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix W₂ g h).toLin') :
    deriv (fun lam ↦ tailPsi (lam, 0)) 0 = 0 := by
  rw [deriv_tailReducedPsi_lam_zero k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar hg_triv]
  rw [range_tailJacobianMatrix_eq_ker_dotLeftCLM W₂ hcond hh1 hmult hvstar0 hvstar] at him
  change dotLeftCLM vstar (deriv b_c 0 • firstCol W₂.outLaplacian) = 0 at him
  rw [dotLeftCLM_apply, dotProduct_smul, smul_eq_mul] at him
  rw [mul_assoc, mul_comm (fderiv ℝ h (0, 0, 0) (1, 0, 0)), ← mul_assoc, him, zero_mul]

end TailWAndPsi

section TailSecondJets
variable {m₂ : ℕ} (k : ℕ) (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
  (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) (μ : ℝ) (v vstar : Fin m₂ → ℝ)
  (hk : 2 ≤ k) (hg : ContDiffAt ℝ k g (0, 0)) (hh : ContDiffAt ℝ k h (0, 0, 0))
  (hdiff : IsDiffusive h) (hbc : ContDiffAt ℝ k b_c 0) (hbc0 : b_c 0 = 0)
  (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
  (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
  (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
  (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
  (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar)

local notation "tailW2" => tailComplementW k W₂ g h b_c μ v vstar (le_trans (by decide) hk)
  hg hh hdiff hbc hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
local notation "tailPsi2" => tailReducedPsi k W₂ g h b_c μ v vstar (le_trans (by decide) hk)
  hg hh hdiff hbc hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar

theorem fderiv_fderiv_tailReducedPsi_eq (p q : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ tailPsi2) (0, 0) p q =
      vstar ⬝ᵥ fderiv ℝ (fderiv ℝ (reducedTailPhi W₂ g h b_c)) (0, 0)
        (p.1, p.2 • v + p.1 • deriv (fun lam ↦ tailW2 (lam, 0)) 0)
        (q.1, q.2 • v + q.1 • deriv (fun lam ↦ tailW2 (lam, 0)) 0) := by
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  have hk2 : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (two_pos.trans_le hk2).ne'
  let W := tailW2
  let Wlam := deriv (fun lam ↦ W (lam, 0)) 0
  let L : ℝ × ℝ → ℝ × (Fin m₂ → ℝ) := fun r ↦ (r.1, r.2 • v + W r)
  have hW2 : ContDiffAt ℝ 2 W (0, 0) :=
    (contDiffAt_tailComplementW k W₂ g h b_c μ v vstar hk1 hg hh hdiff hbc hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar).of_le hk2
  have hL2 : ContDiffAt ℝ 2 L (0, 0) :=
    contDiffAt_fst.prodMk ((contDiffAt_snd.smul contDiffAt_const).add hW2)
  have hL0 : L (0, 0) = (0, 0) := by simp [L, W, tailComplementW_zero]
  have hphi2 : ContDiffAt ℝ 2 (reducedTailPhi W₂ g h b_c) (0, 0) :=
    (contDiffAt_reducedTailPhi W₂ hg hh hbc hbc0).of_le hk2
  rw [show tailPsi2 = (dotLeftCLM vstar) ∘ (reducedTailPhi W₂ g h b_c ∘ L) from rfl,
    fderiv_fderiv_clm_comp (dotLeftCLM vstar) ((hL0 ▸ hphi2).comp (0, 0) hL2) p q,
    dotLeftCLM_apply, TauCeti.fderiv_fderiv_comp_apply (hL0 ▸ hphi2) hL2 p q, hL0, dotProduct_add]
  have hW_diff := hW2.differentiableAt (by norm_num)
  have hWlam_fd : fderiv ℝ W (0, 0) (1, 0) = Wlam :=
    ((hasDerivAt_parameterCurve hW_diff).congr_deriv (timeFDeriv_apply _ _ _)).deriv.symm
  have hWy_fd : fderiv ℝ W (0, 0) (0, 1) = 0 :=
    fderiv_tailComplementW_apply_inr k W₂ g h b_c μ v vstar hk1 hg hh hdiff hbc hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar
  let B : ℝ × ℝ →L[ℝ] Fin m₂ → ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight v ∘L ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_fd : HasFDerivAt L ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (B + fderiv ℝ W (0, 0))) (0, 0) :=
    hasFDerivAt_fst.prodMk (B.hasFDerivAt.add hW_diff.hasFDerivAt)
  have hfL : ∀ r : ℝ × ℝ, fderiv ℝ L (0, 0) r = (r.1, r.2 • v + r.1 • Wlam) := fun r ↦ by
    have hW_r : fderiv ℝ W (0, 0) r = r.1 • Wlam := by
      conv_lhs => rw [show r = r.1 • (1, 0) + r.2 • (0, 1) by ext <;> simp]
      rw [map_add, map_smul, map_smul, hWlam_fd, hWy_fd, smul_zero, add_zero]
    rw [hL_fd.fderiv]; simp [B, hW_r]
  let A : (ℝ × ℝ) →L[ℝ] ℝ × (Fin m₂ → ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod B
  have hL_sub : (fun r ↦ L r - A r) = (ContinuousLinearMap.inr ℝ ℝ (Fin m₂ → ℝ)) ∘ W := by
    ext r <;> simp [L, A, B]
  have hL_diff_ev : ∀ᶠ r in 𝓝 ((0 : ℝ), (0 : ℝ)), DifferentiableAt ℝ L r :=
    ((hL2.of_le one_le_two).eventually (by simp)).mono fun _ hr ↦ hr.differentiableAt one_ne_zero
  have hL_d2 : fderiv ℝ (fderiv ℝ L) (0, 0) p q = (0, fderiv ℝ (fderiv ℝ W) (0, 0) p q) := by
    rw [← TauCeti.fderiv_fderiv_sub_clm hL_diff_ev A, hL_sub,
      fderiv_fderiv_clm_comp (ContinuousLinearMap.inr ℝ ℝ (Fin m₂ → ℝ)) hW2 p q]; rfl
  have hvan : vstar ⬝ᵥ fderiv ℝ (reducedTailPhi W₂ g h b_c) (0, 0)
      (0, fderiv ℝ (fderiv ℝ W) (0, 0) p q) = 0 := by
    rw [← spatialFDeriv_apply (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0]
    have hmem : spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0
        (fderiv ℝ (fderiv ℝ W) (0, 0) p q) ∈
        (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).range := ⟨_, rfl⟩
    rwa [range_spatialFDeriv_reducedTailPhi W₂ (hg.differentiableAt hk0)
      (hh.differentiableAt hk0) hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hvstar0
      hvstar] at hmem
  rw [hfL p, hfL q, hL_d2, hvan, add_zero]

theorem deriv_deriv_tailReducedPsi_y_zero :
    deriv (deriv (fun y ↦ tailPsi2 (0, y))) 0 = vstar ⬝ᵥ hessianQuadH W₂ g h v := by
  have hk2 : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hpsi2 : ContDiffAt ℝ 2 tailPsi2 (0, 0) :=
    (contDiffAt_tailReducedPsi k W₂ g h b_c μ v vstar (le_trans (by decide) hk)
      hg hh hdiff hbc hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).of_le hk2
  have hphi2 : ContDiffAt ℝ 2 (reducedTailPhi W₂ g h b_c) (0, 0) :=
    (contDiffAt_reducedTailPhi W₂ hg hh hbc hbc0).of_le hk2
  have hs := TauCeti.fderiv_fderiv_slice_right_apply hpsi2 (1 : ℝ) (1 : ℝ)
  rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hs
  simp only [mul_one, one_smul, iteratedDeriv_succ, iteratedDeriv_zero] at hs
  change deriv (deriv (fun y ↦ tailPsi2 (0, y))) 0 = _
  rw [hs, fderiv_fderiv_tailReducedPsi_eq k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar (0, 1) (0, 1)]
  simp only [one_smul, zero_smul, add_zero]
  rw [← TauCeti.fderiv_fderiv_slice_right_apply hphi2 v v]
  have hslice : (fun y : Fin m₂ → ℝ ↦ reducedTailPhi W₂ g h b_c (0, y)) =
      fun y ↦ tailSystem W₂ g h (0, y, 0) := funext fun y ↦ by simp [hbc0]
  have htail2 : ContDiffAt ℝ 2 (fun y : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, y, 0)) 0 := by
    rw [← hslice]; exact hphi2.comp (0 : Fin m₂ → ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have happ : fderiv ℝ (fun x₂ ↦ fderiv ℝ (fun y ↦ tailSystem W₂ g h (0, y, 0)) x₂ v) 0 =
      (ContinuousLinearMap.apply ℝ (Fin m₂ → ℝ) v).comp
        (fderiv ℝ (fderiv ℝ (fun y ↦ tailSystem W₂ g h (0, y, 0))) 0) :=
    ((ContinuousLinearMap.apply ℝ (Fin m₂ → ℝ) v).hasFDerivAt.comp (0 : Fin m₂ → ℝ)
      (htail2.hasFDerivAt_fderiv le_rfl)).fderiv
  rw [hslice, hessianQuadH_def, happ]; rfl

theorem deriv_deriv_tailReducedPsi_y_zero_ne_zero_iff :
    deriv (deriv (fun y ↦ tailPsi2 (0, y))) 0 ≠ 0 ↔
      hessianQuadH W₂ g h v ∉ LinearMap.range (tailJacobianMatrix W₂ g h).toLin' := by
  rw [deriv_deriv_tailReducedPsi_y_zero k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar,
    range_tailJacobianMatrix_eq_ker_dotLeftCLM W₂ hcond hh1 hmult hvstar0 hvstar]
  simp [LinearMap.mem_ker]

private lemma fderiv_h_snd_eq_neg_fst_near_zero {h : ℝ × ℝ × ℝ → ℝ}
    (hh : ContDiffAt ℝ 2 h (0, 0, 0)) (hdiff : IsDiffusive h) :
    ∀ᶠ lam in 𝓝 (0 : ℝ),
      fderiv ℝ h (0, 0, lam) (0, 1, 0) = -fderiv ℝ h (0, 0, lam) (1, 0, 0) := by
  have hev : ∀ᶠ lam in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (0, 0, lam) :=
    (by fun_prop : ContinuousAt (fun lam : ℝ ↦ ((0 : ℝ), (0 : ℝ), lam)) 0).eventually
      (((hh.of_le one_le_two).eventually (by simp)).mono fun _ hz ↦
        hz.differentiableAt one_ne_zero)
  filter_upwards [hev] with lam hhl
  have hc : HasDerivAt (fun z : ℝ ↦ h (z, z, lam)) (fderiv ℝ h (0, 0, lam) (1, 1, 0)) 0 :=
    hhl.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) lam)))
  rw [show (fun z : ℝ ↦ h (z, z, lam)) = 0 from funext fun z ↦ hdiff z lam] at hc
  have h0 : fderiv ℝ h (0, 0, lam) (1, 1, 0) = 0 :=
    HasDerivAt.unique hc (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [show ((1 : ℝ), (1 : ℝ), (0 : ℝ)) = (1, 0, 0) + (0, 1, 0) by ext <;> simp, map_add] at h0
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0)

private lemma fderiv_fderiv_reducedTailPhi_inl_inr {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ} {μ : ℝ} {v : Fin m₂ → ℝ}
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : ContDiffAt ℝ 2 b_c 0) (hbc0 : b_c 0 = 0)
    (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v) :
    fderiv ℝ (fderiv ℝ (reducedTailPhi W₂ g h b_c)) (0, 0) (1, 0) (0, v) =
      (fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) +
        μ * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1)) • v +
      (deriv b_c 0 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0)) •
        (fun i ↦ W₂ i.succ 0 * v i) := by
  let L_v : ℝ × ℝ →L[ℝ] ℝ × (Fin m₂ → ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Φ : ℝ × ℝ → Fin m₂ → ℝ := reducedTailPhi W₂ g h b_c ∘ L_v
  have hphi2 := contDiffAt_reducedTailPhi W₂ hg hh hbc hbc0
  have hphi2_L : ContDiffAt ℝ 2 (reducedTailPhi W₂ g h b_c) (L_v (0, 0)) := by
    rw [show L_v (0, 0) = (0, 0) from map_zero L_v]; exact hphi2
  have hΦ2 : ContDiffAt ℝ 2 Φ (0, 0) := hphi2_L.comp (0, 0) L_v.contDiff.contDiffAt
  have hL_d2 : fderiv ℝ (fderiv ℝ L_v) (0, 0) = 0 := by
    rw [show fderiv ℝ L_v = fun _ ↦ L_v from funext fun _ ↦ L_v.fderiv, fderiv_const_apply]
  have hchain := TauCeti.fderiv_fderiv_comp_apply hphi2_L L_v.contDiff.contDiffAt (1, 0) (0, 1)
  simp only [map_zero, L_v.fderiv, hL_d2, zero_apply, add_zero,
    show L_v (1, 0) = (1, 0) by ext <;> simp [L_v],
    show L_v (0, 1) = (0, v) by ext <;> simp [L_v]] at hchain
  rw [show L_v (0, 0) = (0, 0) from map_zero L_v] at hchain
  have hΦ_eq : ∀ i : Fin m₂,
      fderiv ℝ (fderiv ℝ (reducedTailPhi W₂ g h b_c)) (0, 0) (1, 0) (0, v) i =
        deriv (fun lam ↦ deriv (fun s ↦ Φ (lam, s) i) 0) 0 := fun i ↦ by
    let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i
    have hΦi2 : ContDiffAt ℝ 2 (fun p ↦ Φ p i) (0, 0) := π.contDiff.contDiffAt.comp (0, 0) hΦ2
    change _ = deriv (fun lam ↦ deriv (fun s ↦ Φ (lam, s) i) 0) 0
    rw [← congrFun hchain i]
    change π (fderiv ℝ (fderiv ℝ Φ) (0, 0) (1, 0) (0, 1)) = _
    rw [← fderiv_fderiv_clm_comp π hΦ2 (1, 0) (0, 1),
      show (⇑π ∘ Φ) = fun p ↦ Φ p i from rfl,
      ← TauCeti.deriv_deriv_slice_left hΦi2 (by simp)]
    exact (deriv_deriv_comm (g := fun p : ℝ × ℝ ↦ Φ p i) (by simpa using hΦi2)).symm
  have hg_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (0, lam) :=
    (continuousAt_const.prodMk continuousAt_id).eventually (((hg.of_le one_le_two).eventually
      (by simp)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero)
  have hh0_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (0, 0, lam) :=
    (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually
      (((hh.of_le one_le_two).eventually (by simp)).mono fun _ hz ↦
        hz.differentiableAt one_ne_zero)
  have hhc_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (0, b_c lam, lam) := by
    have hca : Tendsto (fun lam : ℝ ↦ ((0 : ℝ), b_c lam, lam)) (𝓝 0) (𝓝 ((0 : ℝ), 0, 0)) := by
      simpa [hbc0] using
        (continuousAt_const.prodMk (hbc.continuousAt.prodMk continuousAt_id)).tendsto
    exact hca.eventually (((hh.of_le one_le_two).eventually (by simp)).mono fun _ hz ↦
      hz.differentiableAt one_ne_zero)
  have hg_der : HasDerivAt (fun lam ↦ fderiv ℝ g (0, lam) (1, 0))
      (fderiv ℝ (fderiv ℝ g) (0, 0) (0, 1) (1, 0)) 0 :=
    (((hg.hasFDerivAt_fderiv le_rfl).comp 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hasDerivAt_id (0 : ℝ))).hasFDerivAt).clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (0 : ℝ))).hasDerivAt.congr_deriv (by simp)
  have hh0_der : HasDerivAt (fun lam ↦ fderiv ℝ h (0, 0, lam) (1, 0, 0))
      (fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 0, 1) (1, 0, 0)) 0 := by
    have hp0 : HasDerivAt (fun lam : ℝ ↦ ((0 : ℝ), (0 : ℝ), lam))
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    exact (((hh.hasFDerivAt_fderiv le_rfl).comp (0 : ℝ) hp0.hasFDerivAt).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (0 : ℝ))).hasDerivAt.congr_deriv (by
      simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul])
  have hhc_der : HasDerivAt (fun lam ↦ fderiv ℝ h (0, b_c lam, lam) (1, 0, 0))
      (deriv b_c 0 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (1, 0, 0) +
        fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 0, 1) (1, 0, 0)) 0 := by
    have hh2' : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (0, 0, 0)) (0, b_c 0, 0) := by
      rw [hbc0]; exact hh.hasFDerivAt_fderiv le_rfl
    have hpc : HasDerivAt (fun lam : ℝ ↦ ((0 : ℝ), b_c lam, lam))
        ((0 : ℝ), deriv b_c 0, (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hbc.differentiableAt (by norm_num)).hasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)))
    refine ((hh2'.comp (0 : ℝ) hpc.hasFDerivAt).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (0 : ℝ))).hasDerivAt.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [show ((0 : ℝ), deriv b_c 0, (1 : ℝ)) =
        deriv b_c 0 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul]; simp [smul_eq_mul]
  ext i; rw [hΦ_eq i]
  have hev_s : (fun lam ↦ deriv (fun s ↦ Φ (lam, s) i) 0) =ᶠ[𝓝 (0 : ℝ)] fun lam ↦
      v i * fderiv ℝ g (0, lam) (1, 0) +
        W₂ i.succ 0 * v i * fderiv ℝ h (0, b_c lam, lam) (1, 0, 0) +
        (∑ j : Fin m₂, W₂ i.succ j.succ * (v i - v j)) * fderiv ℝ h (0, 0, lam) (1, 0, 0) := by
    filter_upwards [hg_ev, hh0_ev, hhc_ev, fderiv_h_snd_eq_neg_fst_near_zero hh hdiff]
      with lam hgl hh0l hhcl hha
    have hdg : HasDerivAt (fun s : ℝ ↦ g (s * v i, lam)) (v i * fderiv ℝ g (0, lam) (1, 0)) 0 := by
      refine ((by simpa using hgl.hasFDerivAt : HasFDerivAt g (fderiv ℝ g (0, lam))
        (id 0 * v i, lam)).comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).prodMk
          (hasDerivAt_const (0 : ℝ) lam))).congr_deriv ?_
      simp only [one_mul]
      rw [show (v i, (0 : ℝ)) = v i • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
    have hdhc : HasDerivAt (fun s : ℝ ↦ W₂ i.succ 0 * h (s * v i, b_c lam, lam))
        (W₂ i.succ 0 * v i * fderiv ℝ h (0, b_c lam, lam) (1, 0, 0)) 0 := by
      refine (((by simpa using hhcl.hasFDerivAt : HasFDerivAt h (fderiv ℝ h (0, b_c lam, lam))
        (id 0 * v i, b_c lam, lam)).comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).prodMk
          (hasDerivAt_const (0 : ℝ) (b_c lam, lam)))).const_mul (W₂ i.succ 0)).congr_deriv ?_
      simp only [one_mul]
      rw [show (v i, (0 : ℝ × ℝ)) = v i • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by ext <;> simp,
        map_smul, smul_eq_mul, mul_assoc]
    have hdhh : HasDerivAt
        (fun s : ℝ ↦ ∑ j : Fin m₂, W₂ i.succ j.succ * h (s * v i, s * v j, lam))
        ((∑ j : Fin m₂, W₂ i.succ j.succ * (v i - v j)) * fderiv ℝ h (0, 0, lam) (1, 0, 0)) 0 := by
      refine (HasDerivAt.fun_sum fun j _ ↦ ?_).congr_deriv (Finset.sum_mul _ _ _).symm
      refine (((by simpa using hh0l.hasFDerivAt : HasFDerivAt h (fderiv ℝ h (0, 0, lam))
        (id 0 * v i, id 0 * v j, lam)).comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const (v j)).prodMk
            (hasDerivAt_const (0 : ℝ) lam)))).const_mul (W₂ i.succ j.succ)).congr_deriv ?_
      simp only [one_mul]
      rw [show (v i, v j, (0 : ℝ)) = v i • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          v j • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by ext <;> simp, map_add, map_smul, map_smul, hha]
      simp only [smul_eq_mul]; ring
    rw [show (fun s : ℝ ↦ Φ (lam, s) i) = fun s ↦ g (s * v i, lam) +
        W₂ i.succ 0 * h (s * v i, b_c lam, lam) +
        ∑ j : Fin m₂, W₂ i.succ j.succ * h (s * v i, s * v j, lam) from funext fun s ↦ by
      simp [Φ, L_v, reducedTailPhi_apply, tailSystem_apply],
      ((hdg.fun_add hdhc).fun_add hdhh).deriv]
  have htot := ((hg_der.const_mul (v i)).fun_add
    (hhc_der.const_mul (W₂ i.succ 0 * v i))).fun_add
      (hh0_der.const_mul (∑ j : Fin m₂, W₂ i.succ j.succ * (v i - v j)))
  rw [hev_s.deriv_eq, htot.deriv]
  have hLbar : W₂ i.succ 0 * v i + ∑ j : Fin m₂, W₂ i.succ j.succ * (v i - v j) = μ * v i := by
    have hi_ev := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, dropFirstSubmatrix_apply, Matrix.outLaplacian_apply,
      Matrix.outWeight_def, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] at hi_ev
    have hm : ∀ j : Fin m₂, ((if i.succ = j.succ then
        W₂ i.succ 0 + ∑ k : Fin m₂, W₂ i.succ k.succ else 0) - W₂ i.succ j.succ) * v j =
        (if i = j then (W₂ i.succ 0 + ∑ k : Fin m₂, W₂ i.succ k.succ) * v j else 0) -
          W₂ i.succ j.succ * v j := fun j ↦ by
      by_cases hij : i = j <;> simp [hij, Fin.succ_inj]; ring
    simp only [hm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi_ev
    have hs2 : ∑ j : Fin m₂, W₂ i.succ j.succ * (v i - v j) =
        (∑ j : Fin m₂, W₂ i.succ j.succ) * v i - ∑ j : Fin m₂, W₂ i.succ j.succ * v j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith
  rw [(hg.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0),
    (hh.isSymmSndFDerivAt (by simp)).eq (0, 0, 1) (1, 0, 0),
    (hh.isSymmSndFDerivAt (by simp)).eq (0, 1, 0) (1, 0, 0)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1) * hLbar

theorem deriv_lam_deriv_y_tailReducedPsi_zero :
    deriv (fun lam ↦ deriv (fun y ↦ tailPsi2 (lam, y)) 0) 0 =
      vstar ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x₂ ↦ tailSystem W₂ g h (0, x₂, 0))) 0 v
        (deriv (fun lam ↦ tailW2 (lam, 0)) 0) +
        (fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) +
          μ * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1)) * (vstar ⬝ᵥ v) +
        deriv b_c 0 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) *
          ∑ i : Fin m₂, vstar i * (W₂ i.succ 0 * v i) := by
  let Wlam := deriv (fun lam ↦ tailW2 (lam, 0)) 0
  have hk2 : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hpsi2 : ContDiffAt ℝ 2 tailPsi2 (0, 0) :=
    (contDiffAt_tailReducedPsi k W₂ g h b_c μ v vstar (le_trans (by decide) hk)
      hg hh hdiff hbc hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).of_le hk2
  have hphi2 : ContDiffAt ℝ 2 (reducedTailPhi W₂ g h b_c) (0, 0) :=
    (contDiffAt_reducedTailPhi W₂ hg hh hbc hbc0).of_le hk2
  rw [deriv_deriv_comm (by simpa using hpsi2), TauCeti.deriv_deriv_slice_left hpsi2 (by simp),
    fderiv_fderiv_tailReducedPsi_eq k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar (1, 0) (0, 1)]
  simp only [zero_smul, one_smul, zero_add, add_zero]
  rw [show ((1 : ℝ), Wlam) = (0, Wlam) + (1, 0) by ext <;> simp, map_add, add_apply,
    dotProduct_add]
  have h1 : fderiv ℝ (fderiv ℝ (reducedTailPhi W₂ g h b_c)) (0, 0) (0, Wlam) (0, v) =
      fderiv ℝ (fderiv ℝ (fun x₂ ↦ tailSystem W₂ g h (0, x₂, 0))) 0 v Wlam := by
    rw [← TauCeti.fderiv_fderiv_slice_right_apply hphi2 Wlam v]
    have hslice : (fun x₂ : Fin m₂ → ℝ ↦ reducedTailPhi W₂ g h b_c (0, x₂)) =
        fun x₂ ↦ tailSystem W₂ g h (0, x₂, 0) := funext fun x₂ ↦ by simp [hbc0]
    have htail2 : ContDiffAt ℝ 2 (fun x₂ : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, x₂, 0)) 0 := by
      rw [← hslice]; exact hphi2.comp (0 : Fin m₂ → ℝ) (contDiffAt_const.prodMk contDiffAt_id)
    rw [hslice]; exact (htail2.isSymmSndFDerivAt (by simp)).eq Wlam v
  rw [h1, fderiv_fderiv_reducedTailPhi_inl_inr W₂ (hg.of_le hk2) (hh.of_le hk2)
    hdiff (hbc.of_le hk2) hbc0 hv, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  simp only [dotProduct, add_assoc]; rfl

theorem deriv_lam_deriv_y_tailReducedPsi_zero_eq_of_zero
    (hzero : deriv b_c 0 = 0 ∨ firstCol W₂.outLaplacian = 0 ∨
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) = 0) :
    deriv (fun lam ↦ deriv (fun y ↦ tailPsi2 (lam, y)) 0) 0 =
      vstar ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x₂ ↦ tailSystem W₂ g h (0, x₂, 0))) 0 v
        (deriv (fun lam ↦ tailW2 (lam, 0)) 0) +
        (fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) +
          μ * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1)) * (vstar ⬝ᵥ v) := by
  rw [deriv_lam_deriv_y_tailReducedPsi_zero k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar]
  rcases hzero with hbc' | hLc | hh12
  · simp [hbc']
  · have hW0 : ∀ i : Fin m₂, W₂ i.succ 0 = 0 := fun i ↦ by
      simpa [firstCol_apply, Matrix.outLaplacian_apply_of_ne _ (Fin.succ_ne_zero i)] using
        congrFun hLc i
    simp [hW0]
  · simp [hh12]

theorem deriv_deriv_tailReducedPsi_lam_zero :
    deriv (deriv (fun lam ↦ tailPsi2 (lam, 0))) 0 =
      vstar ⬝ᵥ fderiv ℝ (fderiv ℝ (reducedTailPhi W₂ g h b_c)) (0, 0)
        (1, deriv (fun lam ↦ tailW2 (lam, 0)) 0) (1, deriv (fun lam ↦ tailW2 (lam, 0)) 0) := by
  have hk2 : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hpsi2 : ContDiffAt ℝ 2 tailPsi2 (0, 0) :=
    (contDiffAt_tailReducedPsi k W₂ g h b_c μ v vstar (le_trans (by decide) hk)
      hg hh hdiff hbc hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).of_le hk2
  have hcomp2 := TauCeti.iteratedDeriv_two_comp (by simpa using hpsi2)
    (contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ 2 (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0)
  have hd1 : deriv (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0 = (1, 0) :=
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).deriv
  have hd2 : iteratedDeriv 2 (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun lam : ℝ ↦ (lam, (0 : ℝ))) =
      fun _ ↦ (1, (0 : ℝ)) from funext fun lam ↦
        ((hasDerivAt_id lam).prodMk (hasDerivAt_const lam (0 : ℝ))).deriv, deriv_const]
  simp only [id_eq] at hcomp2
  rw [hd1, hd2, map_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_one] at hcomp2
  change deriv (deriv (fun lam ↦ tailPsi2 (lam, 0))) 0 =
    fderiv ℝ (fderiv ℝ tailPsi2) (0, 0) (1, 0) (1, 0) at hcomp2
  rw [hcomp2, fderiv_fderiv_tailReducedPsi_eq k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar (1, 0) (1, 0)]
  simp only [zero_smul, one_smul, zero_add]

end TailSecondJets

end TailLyapunovSchmidt

section BranchJoinHelpers

/-- Combining an equilibrium branch `(b₁, b_c)` of `N₁` with a tail equilibrium branch `b₂` of
`N₂ \ {c}` yields an equilibrium branch of the FFCN coalescence `N₁ ∘ N₂`. -/
theorem isEquilibriumBranch_joinVec {m₁ m₂ : ℕ}
    {W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {D₁ D : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ} {b₂ : ℝ → Fin m₂ → ℝ}
    (hb₁ : IsEquilibriumBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hD_sub : D ⊆ D₁) (hD_dom : IsBranchDomain D) (hb₂_0 : b₂ 0 = 0)
    (hb₂_cont : ContinuousOn b₂ D)
    (htail : ∀ lam ∈ D, tailSystem W₂ g h (b_c lam, b₂ lam, lam) = 0) :
    IsEquilibriumBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D
      (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂ lam)) := by
  refine ⟨hD_dom, ?_, ?_, fun lam hlam ↦ ?_⟩
  · ext k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · simpa [finSumFinEquiv_apply_left] using congrFun hb₁.2.1 i
    · simpa [finSumFinEquiv_apply_right] using congrFun hb₂_0 j
  · refine continuousOn_pi.mpr fun k ↦ ?_
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [finSumFinEquiv_apply_left, joinVec_castAdd]
      exact (continuous_apply i).comp_continuousOn (hb₁.2.2.1.mono hD_sub)
    · simp only [finSumFinEquiv_apply_right, joinVec_natAdd]
      exact (continuous_apply j).comp_continuousOn hb₂_cont
  · exact (admissibleSystem_coalesce_eq_zero_iff_of_isFFCN W₁ hff g hdiff _ _ _ _).mpr
      ⟨hb₁.2.2.2 lam (hD_sub hlam), htail lam hlam⟩

/-- A function nonvanishing away from `0` on a branch domain `D` is frequently nonzero in
`𝓝[D] 0`. -/
theorem frequently_ne_zero_nhdsWithin_of_isBranchDomain {α : Type*} [Zero α]
    {D : Set ℝ} (hD : IsBranchDomain D) {f : ℝ → α}
    (h_all : ∀ lam ∈ D, lam ≠ 0 → f lam ≠ 0) :
    ∃ᶠ lam in 𝓝[D] (0 : ℝ), f lam ≠ 0 := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨ε, hε, rfl | rfl | rfl⟩ := hD <;>
    (let t := min r ε / 2
     have ht0 : 0 < t := half_pos (lt_min hr hε)
     have htr : t < r := (half_lt_self (lt_min hr hε)).trans_le (min_le_left _ _)
     have htε : t < ε := (half_lt_self (lt_min hr hε)).trans_le (min_le_right _ _))
  · have htD : t ∈ Ioo (-ε) ε := ⟨by linarith, htε⟩
    exact ⟨t, hVU ⟨hball (by simpa [Real.ball_eq_Ioo] using ⟨by linarith, htr⟩), htD⟩,
      h_all t htD ht0.ne'⟩
  · have htD : t ∈ Ico 0 ε := ⟨ht0.le, htε⟩
    exact ⟨t, hVU ⟨hball (by simpa [Real.ball_eq_Ioo] using ⟨by linarith, htr⟩), htD⟩,
      h_all t htD ht0.ne'⟩
  · have htD : -t ∈ Ioc (-ε) 0 := ⟨neg_lt_neg htε, neg_nonpos.mpr ht0.le⟩
    exact ⟨-t, hVU ⟨hball (by simpa [Real.ball_eq_Ioo] using ⟨htr, by linarith⟩), htD⟩,
      h_all (-t) htD (neg_ne_zero.mpr ht0.ne')⟩

/-- Lifting a bifurcation branch `(b₁, b_c)` of `N₁` via a tail equilibrium branch `b₂` on
`D₁ ∩ (-δ, δ)` gives a bifurcation branch of `N₁ ∘ N₂`. -/
theorem isBifurcationBranch_joinVec_of_left {m₁ m₂ : ℕ}
    {W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {D₁ : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ} {b₂ : ℝ → Fin m₂ → ℝ}
    (hb₁ : IsBifurcationBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    {δ : ℝ} (hδ : 0 < δ) (hb₂_0 : b₂ 0 = 0)
    (hb₂_cont : ContinuousOn b₂ (D₁ ∩ Ioo (-δ) δ))
    (htail : ∀ lam ∈ D₁ ∩ Ioo (-δ) δ, tailSystem W₂ g h (b_c lam, b₂ lam, lam) = 0) :
    IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
      (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂ lam)) := by
  refine ⟨isEquilibriumBranch_joinVec hff hdiff hb₁.1 Set.inter_subset_left
    (hb₁.1.1.inter_Ioo hδ) hb₂_0 hb₂_cont htail, ?_⟩
  rw [IsBranchDomain.nhdsWithin_inter_Ioo D₁ hδ]
  exact hb₁.2.mono fun lam hne h0 ↦ hne (funext fun i ↦ by
    simpa [joinVec_castAdd] using congrFun h0 (Fin.castAdd m₂ i))

/-- Lifting an equilibrium branch `(b₁, b_c)` of `N₁` via a nonvanishing tail branch `b₂` on `D`
gives a bifurcation branch of `N₁ ∘ N₂`. -/
theorem isBifurcationBranch_joinVec_of_right {m₁ m₂ : ℕ}
    {W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {D₁ D : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ} {b₂ : ℝ → Fin m₂ → ℝ}
    (hb₁ : IsEquilibriumBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hD_sub : D ⊆ D₁) (hD_dom : IsBranchDomain D) (hb₂_0 : b₂ 0 = 0)
    (hb₂_cont : ContinuousOn b₂ D)
    (htail : ∀ lam ∈ D, tailSystem W₂ g h (b_c lam, b₂ lam, lam) = 0)
    (hb₂_ne : ∀ lam ∈ D, lam ≠ 0 → b₂ lam ≠ 0) :
    IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D
      (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂ lam)) := by
  refine ⟨isEquilibriumBranch_joinVec hff hdiff hb₁ hD_sub hD_dom hb₂_0 hb₂_cont htail, ?_⟩
  exact (frequently_ne_zero_nhdsWithin_of_isBranchDomain hD_dom hb₂_ne).mono fun lam hne h0 ↦
    hne (funext fun j ↦ by simpa [joinVec_natAdd] using congrFun h0 (Fin.natAdd (m₁ + 1) j))

/-- The `λ`-derivative of `W(λ, 0)` at `0` is orthogonal to `v`. -/
theorem dotProduct_deriv_tailComplementW_zero {m₂ : ℕ} (k : ℕ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) (μ : ℝ) (v vstar : Fin m₂ → ℝ)
    (hk : 1 ≤ k) (hg : ContDiffAt ℝ k g (0, 0)) (hh : ContDiffAt ℝ k h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : ContDiffAt ℝ k b_c 0) (hbc0 : b_c 0 = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar) :
    v ⬝ᵥ deriv (fun lam ↦ tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0)) 0 = 0 := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  have hW_diff := (contDiffAt_tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar).differentiableAt hk0
  have hWlam := (hasDerivAt_parameterCurve hW_diff).congr_deriv
    (hasDerivAt_parameterCurve hW_diff).deriv.symm
  have hd := (dotLeftCLM v).hasFDerivAt.comp_hasDerivAt 0 hWlam
  have hzero : (fun lam : ℝ ↦ dotLeftCLM v (tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff
      hbc hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0))) = fun _ ↦ 0 := funext fun lam ↦ by
    simp [dotProduct_tailComplementW]
  dsimp only [Function.comp_def] at hd
  rw [hzero] at hd
  simpa using hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- Any continuous family `x₂(λ)` of tail equilibria with `x₂(0) = 0` matches the
Lyapunov–Schmidt splitting `(v ⬝ᵥ x₂(λ) / (v ⬝ᵥ v)) • v + W(λ, y₀(λ))` near `λ = 0` and annihilates
`tailReducedPsi`. -/
theorem tailReducedPsi_eq_zero_of_tailSystem {m₂ k : ℕ} (hk : 1 ≤ k)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) (μ : ℝ) (v vstar : Fin m₂ → ℝ)
    (hg : ContDiffAt ℝ k g (0, 0)) (hh : ContDiffAt ℝ k h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : ContDiffAt ℝ k b_c 0) (hbc0 : b_c 0 = 0) (hg0 : g (0, 0) = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar)
    {x₂ : ℝ → Fin m₂ → ℝ} (hx₂_c : ContinuousAt x₂ 0) (hx₂0 : x₂ 0 = 0)
    (hx₂_sol : ∀ᶠ lam in 𝓝 (0 : ℝ), tailSystem W₂ g h (b_c lam, x₂ lam, lam) = 0) :
    let y₀ : ℝ → ℝ := fun lam ↦ (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ x₂ lam)
    ∀ᶠ lam in 𝓝 (0 : ℝ),
      tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
          hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, y₀ lam) =
        x₂ lam - y₀ lam • v ∧
      tailReducedPsi k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
          hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, y₀ lam) = 0 := by
  intro y₀
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
  let hv_ker := mem_ker_tailSplitting (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hv hcond
  obtain ⟨U, V, hU_o, h0U, hV_o, h0V, _, _, _, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap (isOpen_tailPhiOpen k W₂ g h b_c)
      (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0
      (reducedTailPhi_zero W₂ hdiff hg0 hbc0)
  have hvv : v ⬝ᵥ v ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hv0
  have hy₀_c : ContinuousAt y₀ 0 :=
    continuousAt_const.mul ((dotLeftCLM v).continuous.continuousAt.comp hx₂_c)
  have hy₀0 : y₀ 0 = 0 := by simp [y₀, hx₂0]
  let w₀ : ℝ → Fin m₂ → ℝ := fun lam ↦ x₂ lam - y₀ lam • v
  have hw₀_mem (lam : ℝ) : w₀ lam ∈ S.domCompl := by
    dsimp only [S, tailSplitting]
    rw [Bifurcation.LyapunovSchmidtSplitting.domCompl_ofRankOne]
    change (((v ⬝ᵥ v)⁻¹ • dotLeftCLM v) (w₀ lam)) = 0
    simp only [smul_apply, dotLeftCLM_apply, w₀, dotProduct_sub, dotProduct_smul, smul_eq_mul, y₀]
    field_simp [hvv]; ring
  have hw₀_c : ContinuousAt w₀ 0 := hx₂_c.sub (hy₀_c.smul continuousAt_const)
  have hw₀0 : w₀ 0 = 0 := by simp [w₀, hx₂0, hy₀0]
  let p : ℝ → ℝ × (spatialFDeriv (𝕜 := ℝ) (reducedTailPhi W₂ g h b_c) 0 0).ker :=
    fun lam ↦ (lam, ⟨y₀ lam • v, Submodule.smul_mem _ (y₀ lam) hv_ker⟩)
  let wsub : ℝ → S.domCompl := fun lam ↦ ⟨w₀ lam, hw₀_mem lam⟩
  have hp_c : ContinuousAt p 0 :=
    continuousAt_id.prodMk ((continuousAt_codRestrict_iff _).mpr (hy₀_c.smul continuousAt_const))
  have hp0 : p 0 = (0, 0) := Prod.ext rfl (Subtype.ext (by simp [p, hy₀0]))
  have hwsub_c : ContinuousAt wsub 0 := (continuousAt_codRestrict_iff _).mpr hw₀_c
  have hwsub0 : wsub 0 = 0 := Subtype.ext hw₀0
  filter_upwards [hp_c.eventually (by rw [hp0]; exact hU_o.mem_nhds h0U),
    hwsub_c.eventually (by rw [hwsub0]; exact hV_o.mem_nhds h0V), hx₂_sol] with
      lam hlp hlw hsol
  have hphi0 : reducedTailPhi W₂ g h b_c ((p lam).1, (0 : Fin m₂ → ℝ) + ((p lam).2 : Fin m₂ → ℝ) +
      (wsub lam : Fin m₂ → ℝ)) = 0 := by
    simpa [p, wsub, w₀, reducedTailPhi_apply] using hsol
  have hw_eq := ((hUV (p lam) hlp (wsub lam) hlw).2.mp hphi0).1
  have hW_eq : tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, y₀ lam) = w₀ lam := by
    dsimp only [tailComplementW]
    exact congrArg Subtype.val hw_eq.symm
  refine ⟨hW_eq, ?_⟩
  rw [tailReducedPsi_apply, hW_eq]
  have hx_eq : y₀ lam • v + w₀ lam = x₂ lam := by simp [w₀]
  rw [hx_eq, reducedTailPhi_apply, hsol, dotProduct_zero]

/-- Near `(0, 0)`, `reducedTailPhi W₂ g h b_c` evaluated on `(λ, y v + W(λ, y))` lies in
`span {v*}` with coefficient `(v* ⬝ᵥ v*)⁻¹ * ψ(λ, y)`. -/
theorem eventually_reducedTailPhi_tailComplementW_eq_smul {m₂ k : ℕ} (hk : 1 ≤ k)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (b_c : ℝ → ℝ) (μ : ℝ) (v vstar : Fin m₂ → ℝ)
    (hg : ContDiffAt ℝ k g (0, 0)) (hh : ContDiffAt ℝ k h (0, 0, 0))
    (hdiff : IsDiffusive h) (hbc : ContDiffAt ℝ k b_c 0) (hbc0 : b_c 0 = 0) (hg0 : g (0, 0) = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      reducedTailPhi W₂ g h b_c (p.1, p.2 • v +
        tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
          hcond hh1 hmult hv0 hv hvstar0 hvstar p) =
        ((vstar ⬝ᵥ vstar)⁻¹ *
          tailReducedPsi k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
            hcond hh1 hmult hv0 hv hvstar0 hvstar p) • vstar := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  let S := tailSplitting W₂ g h b_c μ v vstar (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
  let hv_ker := mem_ker_tailSplitting (hg.differentiableAt hk0) (hh.differentiableAt hk0)
    hdiff (hbc.differentiableAt hk0) hbc0 hv hcond
  let ι := tailKerLift W₂ g h b_c hv_ker
  obtain ⟨U, V, hU_o, h0U, _, _, _, _, hmemUV, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap (isOpen_tailPhiOpen k W₂ g h b_c)
      (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0
      (reducedTailPhi_zero W₂ hdiff hg0 hbc0)
  have hpre : ι ⁻¹' U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    ι.continuous.continuousAt.preimage_mem_nhds
      (by simpa [ι, tailKerLift] using hU_o.mem_nhds h0U)
  filter_upwards [hpre] with p hp
  let w := S.complementMap (isOpen_tailPhiOpen k W₂ g h b_c)
    (zero_mem_tailPhiOpen W₂ hg hh hbc hbc0) (contDiffOn_tailPhiOpen k W₂ g h b_c) hk0 (ι p)
  have hpr : S.projRange (reducedTailPhi W₂ g h b_c
      ((ι p).1, (0 : Fin m₂ → ℝ) + ↑(ι p).2 + (w : Fin m₂ → ℝ))) = 0 :=
    ((hUV (ι p) hp w (hmemUV (ι p) hp).2).1).mpr rfl
  have h_arg : ((ι p).1, (0 : Fin m₂ → ℝ) + ↑(ι p).2 + (w : Fin m₂ → ℝ)) =
      (p.1, p.2 • v + tailComplementW k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar p) := by
    dsimp only [ι, tailKerLift, w, S, tailComplementW]; simp
  rw [h_arg] at hpr
  let y := reducedTailPhi W₂ g h b_c (p.1, p.2 • v + tailComplementW k W₂ g h b_c μ v vstar hk hg
    hh hdiff hbc hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar p)
  have hy_mem : y ∈ S.codomCompl := S.projRange_apply_eq_zero_iff.mp hpr
  have hcod : S.codomCompl = Submodule.span ℝ {((vstar ⬝ᵥ vstar)⁻¹ • vstar)} := by
    dsimp only [S, tailSplitting]
    exact Bifurcation.LyapunovSchmidtSplitting.codomCompl_ofRankOne _ _ _ _ _ _ _ _ _
  rw [hcod, Submodule.mem_span_singleton] at hy_mem
  obtain ⟨c, hc⟩ := hy_mem
  have hdot := congrArg (vstar ⬝ᵥ ·) hc.symm
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hvvstar : vstar ⬝ᵥ vstar ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hvstar0
  have hc_eq : c * (vstar ⬝ᵥ vstar)⁻¹ =
      (vstar ⬝ᵥ vstar)⁻¹ *
        tailReducedPsi k W₂ g h b_c μ v vstar hk hg hh hdiff hbc hbc0
          hcond hh1 hmult hv0 hv hvstar0 hvstar p := by
    rw [tailReducedPsi_apply]; change _ = (vstar ⬝ᵥ vstar)⁻¹ * (vstar ⬝ᵥ y)
    rw [hdot]; field_simp [hvvstar]
  change y = _
  rw [← hc, smul_smul, hc_eq]

end BranchJoinHelpers

end Papers.arxiv_2311_13506
