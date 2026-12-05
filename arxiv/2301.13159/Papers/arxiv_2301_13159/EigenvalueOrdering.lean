module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhana Kuncheva and Ognyan Kounchev,
"Spectral properties of the Laplacian of temporal networks following a constant block Jacobi
model", arXiv:2301.13159 (v1), https://arxiv.org/abs/2301.13159. Original paper copyright (c)
2023 Zhana Kuncheva and Ognyan Kounchev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2301_13159.Defs
public import Papers.arxiv_2301_13159.SupraLaplacianTheory

import PaperLib.Analysis.Matrix.AscendingWeyl
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Eigenvalue Ordering of Fourier-Mode Fibers in Constant Block Jacobi Supra-Laplacians

Weyl perturbation sandwich bounds on canonical ascending eigenvalues
`Matrix.IsHermitian.eigenvaluesInc`, Fourier-mode eigenvalue monotonicity, zero-mode and
supra-Laplacian minimal eigenvalue `0`, off-diagonal negativity, `d`-regular exact shift identity,
and counterexamples plus universal refutation for the proof display in Proof 4 of Proposition 3 in
Section 3 of Kuncheva and Kounchev (`arXiv:2301.13159v1`). All declarations live strictly inside
`Papers.arxiv_2301_13159` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Weyl perturbation sandwich and Loewner monotonicity**:
  `weyl_eigenvaluesInc_sandwich`, `eigenvaluesInc_le_of_posSemidef_sub`.
- **Fourier-mode fiber eigenvalue monotonicity, minimal eigenvalue `0`, and positivity**:
  `jacobiFiberEigenvalue`, `jacobiFiberEigenvalue_def`, `jacobiFiberEigenvalue_nonneg`,
  `jacobiFiberEigenvalue_monotone_index`, `jacobiFiberEigenvalue_mono_first_half`,
  `jacobiFiberEigenvalue_mono_odd`, `jacobiFiberEigenvalue_mono_odd_sub_one`,
  `jacobiFiberEigenvalue_mono_even`, `jacobiFiberEigenvalue_mono_even_sub_one`,
  `jacobiFiberEigenvalue_antitone_second_half`, `jacobiFiberEigenvalue_pos_of_ne_zero`,
  `jacobiFiberEigenvalue_zero_zero`, `constBlockJacobiSupraLap_eigenvaluesInc_zero`,
  `Connected.jacobiFiberEigenvalue_zero_zero`, `Connected.jacobiFiberEigenvalue_zero_one_pos`,
  `Connected.jacobiFiberEigenvalue_pos_of_ne_zero`.
- **Off-diagonal negativity, `d`-regular shift identity, and proof-display refutation**:
  `jacobiOffDiagBlock_eigenvaluesInc_neg`, `IsRegularOfDegree.jacobiOffDiagBlock_eq`,
  `IsRegularOfDegree.jacobiFiberEigenvalue_eq`, `counterexample_prop2_proof_shift_formula_fin2`,
  `counterexample_prop2_proof_shift_decreases_fin2`, `not_prop2_proof_shift_formula`.

## Source correspondence

Corresponds to Section 3 (lines 373–433) and Section 4 Figure 5 (lines 622–633) in
`arXiv:2301.13159v1`:
- Lines 410–418 (Eq. (9), Golub and Van Loan Theorem 8.1.5 additive perturbation bounds):
  `weyl_eigenvaluesInc_sandwich`, `eigenvaluesInc_le_of_posSemidef_sub`.
- Lines 387–408 and 625–632 (Figure 1, Figure 5, and Proposition 3 on monotonicity of `λ_j^{(k)}`
  across Fourier modes `k`):
  `jacobiFiberEigenvalue`, `jacobiFiberEigenvalue_mono_first_half`,
  `jacobiFiberEigenvalue_mono_odd_sub_one`, `jacobiFiberEigenvalue_mono_odd`,
  `jacobiFiberEigenvalue_mono_even_sub_one`, `jacobiFiberEigenvalue_mono_even`,
  `jacobiFiberEigenvalue_antitone_second_half`, `jacobiFiberEigenvalue_zero_zero`,
  `constBlockJacobiSupraLap_eigenvaluesInc_zero`, `Connected.jacobiFiberEigenvalue_zero_zero`,
  `Connected.jacobiFiberEigenvalue_zero_one_pos`,
  `Connected.jacobiFiberEigenvalue_pos_of_ne_zero`.
- Lines 421–428 (`d`-regular exact eigenvalue shift vs. proof display in Proof 4 of Proposition 3):
  `jacobiOffDiagBlock_eigenvaluesInc_neg`, `IsRegularOfDegree.jacobiOffDiagBlock_eq`,
  `IsRegularOfDegree.jacobiFiberEigenvalue_eq`, `counterexample_prop2_proof_shift_formula_fin2`,
  `counterexample_prop2_proof_shift_decreases_fin2`, `not_prop2_proof_shift_formula`.

## Formalization notes

Statement discrepancy in the proof display in Proof 4 of Proposition 3 (Section 3, lines 421–428 of
`arXiv:2301.13159v1`): while the statement of Proposition 3 holds unconditionally for `0 ≤ ω`
(`jacobiFiberEigenvalue_mono_first_half`, `jacobiFiberEigenvalue_mono_odd_sub_one`), lines 421–428
treat the normalized off-diagonal block `L̃_W = -ω (D + 2ω I)⁻¹` as having nonnegative eigenvalues
equal to `ω` and write `λ_j^{(k)} = λ_j(L̃) + 2 cos(k · 2π / T) ω`. For `0 < ω`, all eigenvalues
of `L̃_W` are strictly negative (`jacobiOffDiagBlock_eigenvaluesInc_neg`), and on a `d`-regular
graph the exact identity is
`λ_j^{(k)} = λ_j(L̃) - (2ω / (d + 2ω)) cos(k · 2π / T)`
(`IsRegularOfDegree.jacobiFiberEigenvalue_eq`). On `K₂` (`G = ⊤` on `Fin 2`, `T = 3` and `T = 5`,
`ω = 1`), `counterexample_prop2_proof_shift_formula_fin2`,
`counterexample_prop2_proof_shift_decreases_fin2`, and `not_prop2_proof_shift_formula` refute the
unnormalized `+ 2 cos(·) ω` display under all standing assumptions of the paper.
-/

public section

namespace Papers.arxiv_2301_13159

open Finset Matrix
open scoped ComplexOrder

/-! ### 1. Golub–Van Loan Weyl Perturbation Sandwich and Loewner Monotonicity -/

section WeylSandwich

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Two-sided Weyl perturbation sandwich for canonical ascending eigenvalues of Hermitian matrices
`V` and `E` over a nonempty finite index type:
`λ_j(V) + λ_min(E) ≤ λ_j(V + E) ≤ λ_j(V) + λ_max(E)`. -/
theorem weyl_eigenvaluesInc_sandwich [Nonempty ι] {V E : Matrix ι ι 𝕜}
    (hV : V.IsHermitian) (hE : E.IsHermitian) (j : Fin (Fintype.card ι)) :
    hV.eigenvaluesInc j + hE.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      (hV.add hE).eigenvaluesInc j ∧
    (hV.add hE).eigenvaluesInc j ≤
      hV.eigenvaluesInc j +
        hE.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
  refine ⟨?_, ?_⟩
  · simpa only [Nat.sub_zero] using
      hV.le_eigenvaluesInc_add hE (hV.add hE) j ⟨0, Fintype.card_pos⟩
        (Fin.le_def.mpr (Nat.zero_le j.val))
  · simpa only [Nat.add_zero, Nat.sub_zero] using
      hV.eigenvaluesInc_add_le hE (hV.add hE) j (j := 0) (by simp)

/-- Loewner monotonicity of canonical ascending eigenvalues: if `B - A` is positive semidefinite
for Hermitian matrices `A` and `B`, then `hA.eigenvaluesInc j ≤ hB.eigenvaluesInc j` for every
index `j`. -/
theorem eigenvaluesInc_le_of_posSemidef_sub {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (B - A).PosSemidef)
    (j : Fin (Fintype.card ι)) :
    hA.eigenvaluesInc j ≤ hB.eigenvaluesInc j := by
  have : Nonempty ι := Fintype.card_pos_iff.mp j.pos
  have hmin : 0 ≤ hAB.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
    hAB.eigenvaluesInc_nonneg _
  have hlow := (weyl_eigenvaluesInc_sandwich hA hAB.isHermitian j).1
  have hcongr : (hA.add hAB.isHermitian).eigenvaluesInc j = hB.eigenvaluesInc j :=
    congrFun (Matrix.IsHermitian.eigenvaluesInc_congr (add_sub_cancel A B)
      (hA.add hAB.isHermitian) hB) j
  linarith

end WeylSandwich

/-! ### 2. Monotonicity, Minimal Eigenvalue, and Positivity of Fourier-Mode Fiber Eigenvalues -/

/-- The `j`-th ascending eigenvalue `λ_j^{(k)}` of the `k`-th discrete Fourier fiber
`L̃ + 2 cos(k · 2π / T) L̃_W` of a simple graph `G` with inter-layer weight `ω`. -/
@[expose] noncomputable def jacobiFiberEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (T : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ω : ℝ) (k : Fin T)
    (j : Fin (Fintype.card V)) : ℝ :=
  (isHermitian_jacobiFiber_block G T ω k).eigenvaluesInc j

section FiberEigenvalueMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Definitional expansion of `jacobiFiberEigenvalue`. -/
theorem jacobiFiberEigenvalue_def (T : ℕ) (ω : ℝ) (k : Fin T) (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k j =
      (isHermitian_jacobiFiber_block G T ω k).eigenvaluesInc j := rfl

/-- For `0 ≤ ω`, every Fourier-mode fiber eigenvalue `jacobiFiberEigenvalue T G ω k j` is
nonnegative. -/
theorem jacobiFiberEigenvalue_nonneg (T : ℕ) {ω : ℝ} (hω : 0 ≤ ω) (k : Fin T)
    (j : Fin (Fintype.card V)) :
    0 ≤ jacobiFiberEigenvalue T G ω k j :=
  (posSemidef_jacobiFiber G T hω k).eigenvaluesInc_nonneg j

/-- At any fixed Fourier mode `k : Fin T`, `jacobiFiberEigenvalue T G ω k` is monotone in the
eigenvalue index `j`. -/
theorem jacobiFiberEigenvalue_monotone_index (T : ℕ) (ω : ℝ) (k : Fin T) :
    Monotone (jacobiFiberEigenvalue T G ω k) :=
  (isHermitian_jacobiFiber_block G T ω k).eigenvaluesInc_mono

private lemma jacobiFiberEigenvalue_le_of_cos_le {T : ℕ} {ω : ℝ} (hω : 0 ≤ ω) {k₁ k₂ : Fin T}
    (hcos : Real.cos ((k₂ : ℝ) * (2 * Real.pi / (T : ℝ))) ≤
      Real.cos ((k₁ : ℝ) * (2 * Real.pi / (T : ℝ))))
    (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k₁ j ≤ jacobiFiberEigenvalue T G ω k₂ j := by
  let θ₁ : ℝ := (k₁ : ℝ) * (2 * Real.pi / (T : ℝ))
  let θ₂ : ℝ := (k₂ : ℝ) * (2 * Real.pi / (T : ℝ))
  have hdiff :
      jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k₂ -
          jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k₁ =
        Matrix.diagonal fun i ↦ 2 * (Real.cos θ₁ - Real.cos θ₂) * ω * (perturbedDeg G ω i)⁻¹ := by
    ext u v
    rw [Matrix.sub_apply, jacobiFiber_apply, jacobiFiber_apply]
    rcases eq_or_ne u v with rfl | huv
    · simp only [jacobiOffDiagBlock_apply_self, Matrix.diagonal_apply_eq, θ₁, θ₂]
      ring
    · simp [huv]
  have hpsd :
      (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k₂ -
        jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k₁).PosSemidef := by
    rw [hdiff, Matrix.posSemidef_diagonal_iff]
    intro i
    have hcos_sub : 0 ≤ Real.cos θ₁ - Real.cos θ₂ := sub_nonneg.mpr hcos
    have hdeg_inv : 0 ≤ (perturbedDeg G ω i)⁻¹ := inv_nonneg.mpr (perturbedDeg_nonneg G hω i)
    positivity
  exact eigenvaluesInc_le_of_posSemidef_sub
    (isHermitian_jacobiFiber_block G T ω k₁) (isHermitian_jacobiFiber_block G T ω k₂) hpsd j

/-- First-half Fourier-mode monotonicity: for any `T : ℕ`, `0 ≤ ω`, eigenvalue index `j`, and modes
`k₁ k₂ : Fin T` satisfying `k₁.val ≤ k₂.val` and `2 * k₂.val ≤ T`,
`jacobiFiberEigenvalue T G ω k₁ j ≤ jacobiFiberEigenvalue T G ω k₂ j`. -/
theorem jacobiFiberEigenvalue_mono_first_half {T : ℕ} {ω : ℝ} (hω : 0 ≤ ω) {k₁ k₂ : Fin T}
    (hk12 : k₁.val ≤ k₂.val) (hk2 : 2 * k₂.val ≤ T) (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k₁ j ≤ jacobiFiberEigenvalue T G ω k₂ j := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr k₁.pos
  have hstep : 0 ≤ 2 * Real.pi / (T : ℝ) := by positivity
  have hθ1 : 0 ≤ (k₁ : ℝ) * (2 * Real.pi / (T : ℝ)) := by positivity
  have hθ12 : (k₁ : ℝ) * (2 * Real.pi / (T : ℝ)) ≤ (k₂ : ℝ) * (2 * Real.pi / (T : ℝ)) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk12) hstep
  have hθ2 : (k₂ : ℝ) * (2 * Real.pi / (T : ℝ)) ≤ Real.pi := by
    have hk2R : 2 * (k₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hk2
    calc (k₂ : ℝ) * (2 * Real.pi / (T : ℝ))
        = (2 * (k₂ : ℝ) / (T : ℝ)) * Real.pi := by ring
      _ ≤ 1 * Real.pi :=
          mul_le_mul_of_nonneg_right ((div_le_one hTpos).mpr hk2R) Real.pi_pos.le
      _ = Real.pi := one_mul _
  exact jacobiFiberEigenvalue_le_of_cos_le G hω
    (Real.cos_le_cos_of_nonneg_of_le_pi hθ1 hθ2 hθ12) j

/-- For odd `T` and `0 ≤ ω`, `jacobiFiberEigenvalue T G ω k j` is monotonically increasing across
all modes `k₁.val ≤ k₂.val ≤ (T - 1) / 2`. -/
theorem jacobiFiberEigenvalue_mono_odd {T : ℕ} (hT : Odd T) {ω : ℝ} (hω : 0 ≤ ω) {k₁ k₂ : Fin T}
    (hk12 : k₁.val ≤ k₂.val) (hk2 : k₂.val ≤ (T - 1) / 2) (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k₁ j ≤ jacobiFiberEigenvalue T G ω k₂ j := by
  rcases hT with ⟨m, rfl⟩
  exact jacobiFiberEigenvalue_mono_first_half G hω hk12 (by omega) j

/-- For odd `T` and `0 ≤ ω`, `jacobiFiberEigenvalue T G ω k j` is monotonically increasing across
modes `k₁.val ≤ k₂.val ≤ (T - 1) / 2 - 1`. -/
theorem jacobiFiberEigenvalue_mono_odd_sub_one {T : ℕ} (hT : Odd T) {ω : ℝ} (hω : 0 ≤ ω)
    {k₁ k₂ : Fin T} (hk12 : k₁.val ≤ k₂.val) (hk2 : k₂.val ≤ (T - 1) / 2 - 1)
    (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k₁ j ≤ jacobiFiberEigenvalue T G ω k₂ j :=
  jacobiFiberEigenvalue_mono_odd G hT hω hk12 (hk2.trans (Nat.sub_le _ _)) j

/-- For even `T` and `0 ≤ ω`, `jacobiFiberEigenvalue T G ω k j` is monotonically increasing across
all modes `k₁.val ≤ k₂.val ≤ T / 2`. -/
theorem jacobiFiberEigenvalue_mono_even {T : ℕ} (hT : Even T) {ω : ℝ} (hω : 0 ≤ ω) {k₁ k₂ : Fin T}
    (hk12 : k₁.val ≤ k₂.val) (hk2 : k₂.val ≤ T / 2) (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k₁ j ≤ jacobiFiberEigenvalue T G ω k₂ j := by
  rcases hT with ⟨m, rfl⟩
  exact jacobiFiberEigenvalue_mono_first_half G hω hk12 (by omega) j

/-- For even `T` and `0 ≤ ω`, `jacobiFiberEigenvalue T G ω k j` is monotonically increasing across
modes `k₁.val ≤ k₂.val ≤ T / 2 - 1`. -/
theorem jacobiFiberEigenvalue_mono_even_sub_one {T : ℕ} (hT : Even T) {ω : ℝ} (hω : 0 ≤ ω)
    {k₁ k₂ : Fin T} (hk12 : k₁.val ≤ k₂.val) (hk2 : k₂.val ≤ T / 2 - 1)
    (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k₁ j ≤ jacobiFiberEigenvalue T G ω k₂ j :=
  jacobiFiberEigenvalue_mono_even G hT hω hk12 (hk2.trans (Nat.sub_le _ _)) j

/-- Second-half Fourier-mode antitonicity: for `0 ≤ ω` and modes `k₁ k₂ : Fin T` satisfying
`T ≤ 2 * k₁.val` and `k₁.val ≤ k₂.val`,
`jacobiFiberEigenvalue T G ω k₂ j ≤ jacobiFiberEigenvalue T G ω k₁ j`. -/
theorem jacobiFiberEigenvalue_antitone_second_half {T : ℕ} {ω : ℝ} (hω : 0 ≤ ω) {k₁ k₂ : Fin T}
    (hk1 : T ≤ 2 * k₁.val) (hk12 : k₁.val ≤ k₂.val) (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k₂ j ≤ jacobiFiberEigenvalue T G ω k₁ j := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr k₁.pos
  have hstep : 0 ≤ 2 * Real.pi / (T : ℝ) := by positivity
  let θ₁ : ℝ := (k₁ : ℝ) * (2 * Real.pi / (T : ℝ))
  let θ₂ : ℝ := (k₂ : ℝ) * (2 * Real.pi / (T : ℝ))
  have hθ2_le : θ₂ ≤ 2 * Real.pi := by
    have hk2R : (k₂ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr k₂.isLt.le
    calc θ₂ = ((k₂ : ℝ) / (T : ℝ)) * (2 * Real.pi) := by ring
      _ ≤ 1 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right ((div_le_one hTpos).mpr hk2R) (by positivity)
      _ = 2 * Real.pi := one_mul _
  have hθ1_ge : Real.pi ≤ θ₁ := by
    have hk1R : (T : ℝ) ≤ 2 * (k₁ : ℝ) := by exact_mod_cast hk1
    calc Real.pi = 1 * Real.pi := (one_mul _).symm
      _ ≤ (2 * (k₁ : ℝ) / (T : ℝ)) * Real.pi :=
          mul_le_mul_of_nonneg_right ((one_le_div hTpos).mpr hk1R) Real.pi_pos.le
      _ = θ₁ := by ring
  have hθ12 : θ₁ ≤ θ₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk12) hstep
  have hcos : Real.cos θ₁ ≤ Real.cos θ₂ := by
    rw [← Real.cos_two_pi_sub θ₁, ← Real.cos_two_pi_sub θ₂]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  exact jacobiFiberEigenvalue_le_of_cos_le G hω hcos j

/-- For any simple graph `G` on a nonempty finite vertex set, `0 < ω`, and any nonzero Fourier mode
`k ≠ 0`, the smallest fiber eigenvalue `jacobiFiberEigenvalue T G ω k ⟨0, Fintype.card_pos⟩` is
strictly positive. -/
theorem jacobiFiberEigenvalue_pos_of_ne_zero [Nonempty V] {T : ℕ} [NeZero T] {ω : ℝ} (hω : 0 < ω)
    {k : Fin T} (hk : k ≠ 0) :
    0 < jacobiFiberEigenvalue T G ω k ⟨0, Fintype.card_pos⟩ := by
  have hkval_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr k.pos
  let θ : ℝ := (k : ℝ) * (2 * Real.pi / (T : ℝ))
  have hθpos : 0 < θ := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkval_pos
    positivity
  have hθlt : θ < 2 * Real.pi := by
    have hklt : (k : ℝ) < (T : ℝ) := Nat.cast_lt.mpr k.isLt
    calc θ = ((k : ℝ) / (T : ℝ)) * (2 * Real.pi) := by ring
      _ < 1 * (2 * Real.pi) :=
          mul_lt_mul_of_pos_right ((div_lt_one hTpos).mpr hklt) (by positivity)
      _ = 2 * Real.pi := one_mul _
  have hcos_lt_one : Real.cos θ < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one θ) fun heq ↦ hθpos.ne' ?_
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθlt).mp heq
  have hpd : (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_jacobiFiber_block G T ω k)
      fun y hy ↦ ?_
    rw [star_trivial, dotProduct_jacobiFiber_mulVec G T hω.le k y,
      G.dotProduct_lapMatrix_mulVec_eq_half_sum]
    have hlap : 0 ≤ 2⁻¹ * ∑ u : V, ∑ v : V,
        if G.Adj u v then ((invSqrtPerturbedDegMatrix G ω *ᵥ y) u -
          (invSqrtPerturbedDegMatrix G ω *ᵥ y) v) ^ 2 else 0 := by positivity
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy
    have hSu₀ : (invSqrtPerturbedDegMatrix G ω *ᵥ y) u₀ ≠ 0 := by
      rw [invSqrtPerturbedDegMatrix_mulVec_apply]
      exact mul_ne_zero
        (inv_ne_zero (Real.sqrt_pos.mpr (perturbedDeg_pos_of_pos G hω u₀)).ne') hu₀
    have hnorm_pos :
        0 < dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ y)
          (invSqrtPerturbedDegMatrix G ω *ᵥ y) := by
      refine Finset.sum_pos' (fun u _ ↦ mul_self_nonneg _) ⟨u₀, Finset.mem_univ _, ?_⟩
      exact mul_self_pos.mpr hSu₀
    have hsub_pos : 0 < 1 - Real.cos θ := sub_pos.mpr hcos_lt_one
    have hcoef_pos : 0 < 2 * ω * (1 - Real.cos θ) := by positivity
    exact add_pos_of_nonneg_of_pos hlap (mul_pos hcoef_pos hnorm_pos)
  rw [jacobiFiberEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
    ← (isHermitian_jacobiFiber_block G T ω k).eigenvalues_apply_equivOfCardEq]
  exact hpd.eigenvalues_pos _

private lemma exists_ne_zero_lap_invSqrtPerturbedDeg_zero [Nonempty V] {ω : ℝ} (hω : 0 ≤ ω) :
    ∃ y : V → ℝ, y ≠ 0 ∧ G.lapMatrix ℝ *ᵥ (invSqrtPerturbedDegMatrix G ω *ᵥ y) = 0 := by
  by_cases hpos : ∀ i : V, 0 < perturbedDeg G ω i
  · refine ⟨sqrtPerturbedDegMatrix G ω *ᵥ 1, ?_, ?_⟩
    · intro hzero
      obtain ⟨u₀⟩ := ‹Nonempty V›
      have hu₀ := congrFun hzero u₀
      rw [sqrtPerturbedDegMatrix_mulVec_apply, Pi.one_apply, mul_one, Pi.zero_apply] at hu₀
      exact (Real.sqrt_pos.mpr (hpos u₀)).ne' hu₀
    · have hinv : invSqrtPerturbedDegMatrix G ω *ᵥ (sqrtPerturbedDegMatrix G ω *ᵥ 1) = 1 := by
        ext i
        rw [invSqrtPerturbedDegMatrix_mulVec_apply, sqrtPerturbedDegMatrix_mulVec_apply,
          Pi.one_apply, mul_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne']
      rw [hinv, G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
      intro _ _ _; rfl
  · push Not at hpos
    obtain ⟨u₀, hu₀⟩ := hpos
    have hdeg0 : perturbedDeg G ω u₀ = 0 := le_antisymm hu₀ (perturbedDeg_nonneg G hω u₀)
    refine ⟨Pi.single u₀ 1, ?_, ?_⟩
    · intro hzero
      have h := congrFun hzero u₀
      simp at h
    · have hinv : invSqrtPerturbedDegMatrix G ω *ᵥ Pi.single u₀ (1 : ℝ) = 0 := by
        ext i
        rw [invSqrtPerturbedDegMatrix_mulVec_apply, Pi.zero_apply]
        rcases eq_or_ne i u₀ with rfl | hi
        · simp [hdeg0]
        · simp [Pi.single_eq_of_ne hi]
      rw [hinv, Matrix.mulVec_zero]

/-- Unconditionally on any simple graph over a nonempty finite vertex set with `[NeZero T]` and
`0 ≤ ω`, the smallest eigenvalue of the zero-frequency Fourier fiber (`k = 0`) equals `0`. -/
theorem jacobiFiberEigenvalue_zero_zero [Nonempty V] (T : ℕ) [NeZero T] {ω : ℝ} (hω : 0 ≤ ω) :
    jacobiFiberEigenvalue T G ω 0 ⟨0, Fintype.card_pos⟩ = 0 := by
  refine le_antisymm ?_ (jacobiFiberEigenvalue_nonneg G T hω 0 _)
  obtain ⟨y, hy, hlap⟩ := exists_ne_zero_lap_invSqrtPerturbedDeg_zero G hω
  have hle := (isHermitian_jacobiFiber_block G T ω 0).eigenvaluesInc_zero_le_rayleighQuotient hy
  have hquad :
      dotProduct y
        (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) 0 *ᵥ y) = 0 := by
    rw [dotProduct_jacobiFiber_mulVec G T hω 0 y, hlap, dotProduct_zero]
    simp
  have hray :
      Matrix.rayleighQuotient
        (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) 0) y = 0 := by
    rw [Matrix.rayleighQuotient_def, hquad, zero_div]
  rw [jacobiFiberEigenvalue_def]
  exact hle.trans_eq hray

/-- Unconditionally on any simple graph over a nonempty finite vertex set with `[NeZero T]` and
`0 ≤ ω`, the smallest ascending eigenvalue of `constBlockJacobiSupraLap G T ω` equals `0`. -/
theorem constBlockJacobiSupraLap_eigenvaluesInc_zero [Nonempty V] (T : ℕ) [NeZero T] {ω : ℝ}
    (hω : 0 ≤ ω) :
    (isHermitian_constBlockJacobiSupraLap G T ω).eigenvaluesInc ⟨0, Fintype.card_pos⟩ = 0 := by
  refine le_antisymm ?_ ((posSemidef_constBlockJacobiSupraLap G T hω).eigenvaluesInc_nonneg _)
  obtain ⟨y, hy, hlap⟩ := exists_ne_zero_lap_invSqrtPerturbedDeg_zero G hω
  let ψ : Fin T × V → ℝ := fun q ↦ y q.2
  have hψ : ψ ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy
    intro hzero
    exact hu₀ (congrFun hzero (0, u₀))
  have hle := (isHermitian_constBlockJacobiSupraLap G T ω).eigenvaluesInc_zero_le_rayleighQuotient
    hψ
  have hquad : dotProduct ψ (constBlockJacobiSupraLap G T ω *ᵥ ψ) = 0 := by
    rw [dotProduct_constBlockJacobiSupraLap_mulVec G T hω ψ]
    simp only [ψ, hlap, dotProduct_zero, Finset.sum_const_zero, sub_self, sq, mul_zero, add_zero]
  have hray : Matrix.rayleighQuotient (constBlockJacobiSupraLap G T ω) ψ = 0 := by
    rw [Matrix.rayleighQuotient_def, hquad, zero_div]
  exact hle.trans_eq hray

end FiberEigenvalueMonotonicity

section ConnectedZeroMode

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a connected graph over a finite vertex set and `0 ≤ ω`, the smallest eigenvalue of the
zero-frequency Fourier fiber (`k = 0`) equals `0`. -/
theorem Connected.jacobiFiberEigenvalue_zero_zero (T : ℕ) [NeZero T]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {ω : ℝ} (hω : 0 ≤ ω) :
    jacobiFiberEigenvalue T G ω 0 ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩ = 0 := by
  have : Nonempty V := hconn.nonempty
  exact Papers.arxiv_2301_13159.jacobiFiberEigenvalue_zero_zero G T hω

/-- On a connected graph over a nontrivial finite vertex set and `0 ≤ ω`, the second ascending
eigenvalue (`j = 1`) of the zero-frequency Fourier fiber (`k = 0`) is strictly positive. -/
theorem Connected.jacobiFiberEigenvalue_zero_one_pos [Nontrivial V] (T : ℕ) [NeZero T]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {ω : ℝ} (hω : 0 ≤ ω) :
    0 < jacobiFiberEigenvalue T G ω 0 ⟨1, Fintype.one_lt_card⟩ := by
  let M := jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) 0
  have hpsd : M.PosSemidef := posSemidef_jacobiFiber G T hω 0
  have hker_dim : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 1 := by
    have hker : LinearMap.ker (Matrix.toLin' M) =
        Submodule.span ℝ {sqrtPerturbedDegMatrix G ω *ᵥ 1} := by
      ext y
      rw [LinearMap.mem_ker, Matrix.toLin'_apply,
        Connected.jacobiFiber_zero_mulVec_eq_zero_iff hconn hω, Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
    rw [hker]
    exact finrank_span_singleton (Connected.sqrtPerturbedDeg_mulVec_one_ne_zero hconn hω)
  have hrank : M.rank = Fintype.card V - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
    rw [Module.finrank_fintype_fun_eq_card, hker_dim] at hrn
    change Module.finrank ℝ (LinearMap.range (Matrix.toLin' M)) = Fintype.card V - 1
    omega
  refine lt_of_le_of_ne (jacobiFiberEigenvalue_nonneg G T hω 0 _) fun hzero ↦ ?_
  have hrev_zero : hpsd.isHermitian.eigenvalues₀
      (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev = 0 := hzero.symm
  have htail : ∀ i : Fin (Fintype.card V), Fintype.card V - 2 ≤ i.val →
      hpsd.isHermitian.eigenvalues₀ i = 0 := by
    intro i hi
    have hle : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev ≤ i := by
      rw [Fin.le_def, Fin.val_rev]
      omega
    exact le_antisymm
      ((hpsd.isHermitian.eigenvalues₀_antitone hle).trans_eq hrev_zero)
      (hpsd.eigenvalues₀_nonneg i)
  have hrank_le : M.rank ≤ Fintype.card V - 2 :=
    (hpsd.rank_le_iff_eigenvalues₀_eq_zero (Fintype.card V - 2)).mpr htail
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  omega

/-- On a connected graph with `0 < ω`, every nonzero Fourier mode `k ≠ 0` has strictly positive
smallest fiber eigenvalue `jacobiFiberEigenvalue T G ω k ⟨0, _⟩`. -/
theorem Connected.jacobiFiberEigenvalue_pos_of_ne_zero {T : ℕ} [NeZero T] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {ω : ℝ} (hω : 0 < ω) {k : Fin T} (hk : k ≠ 0) :
    0 < jacobiFiberEigenvalue T G ω k ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩ := by
  have : Nonempty V := hconn.nonempty
  exact Papers.arxiv_2301_13159.jacobiFiberEigenvalue_pos_of_ne_zero G hω hk

end ConnectedZeroMode

/-! ### 3. Off-Diagonal Negativity, `d`-Regular Shift Formula, and Proof-Display Refutation -/

section RegularShiftAndCounterexample

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `0 < ω`, every ascending eigenvalue of `jacobiOffDiagBlock G ω = -ω (D + 2ω I)⁻¹` is
strictly negative. -/
theorem jacobiOffDiagBlock_eigenvaluesInc_neg (G : SimpleGraph V) [DecidableRel G.Adj] {ω : ℝ}
    (hω : 0 < ω) (j : Fin (Fintype.card V)) :
    (isHermitian_jacobiOffDiagBlock G ω).eigenvaluesInc j < 0 := by
  have hneg_eq : -jacobiOffDiagBlock G ω =
      Matrix.diagonal fun i ↦ ω * (perturbedDeg G ω i)⁻¹ := by
    ext u v
    rcases eq_or_ne u v with rfl | huv
    · simp
    · simp [huv]
  have hpd : (-jacobiOffDiagBlock G ω).PosDef := by
    rw [hneg_eq, Matrix.posDef_diagonal_iff]
    intro i
    exact mul_pos hω (inv_pos.mpr (perturbedDeg_pos_of_pos G hω i))
  have hpos : 0 < (isHermitian_jacobiOffDiagBlock G ω).neg.eigenvaluesInc j.rev := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def,
      ← (isHermitian_jacobiOffDiagBlock G ω).neg.eigenvalues_apply_equivOfCardEq]
    exact hpd.eigenvalues_pos _
  rw [(isHermitian_jacobiOffDiagBlock G ω).eigenvaluesInc_neg j.rev, Fin.rev_rev] at hpos
  linarith

/-- On a `d`-regular graph `G` with `0 < (d : ℝ) + 2 * ω`, the off-diagonal coupling block
`jacobiOffDiagBlock G ω` equals `(-(ω / (d + 2ω))) • 1`. -/
theorem IsRegularOfDegree.jacobiOffDiagBlock_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {ω : ℝ} (hdω : 0 < (d : ℝ) + 2 * ω) :
    jacobiOffDiagBlock G ω = (-(ω / ((d : ℝ) + 2 * ω))) • (1 : Matrix V V ℝ) := by
  ext u v
  rcases eq_or_ne u v with rfl | huv
  · rw [jacobiOffDiagBlock_apply_self, perturbedDeg_def, hreg u, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    refine mul_right_cancel₀ hdω.ne' ?_
    rw [mul_assoc, inv_mul_cancel₀ hdω.ne', mul_one, neg_mul, div_mul_cancel₀ _ hdω.ne']
  · simp [huv]

/-- Exact Fourier-mode eigenvalue shift formula on a `d`-regular graph `G` with `0 < d + 2ω`:
`jacobiFiberEigenvalue T G ω k j = λ_j(L̃) - (2ω / (d + 2ω)) cos(k · 2π / T)`. -/
theorem IsRegularOfDegree.jacobiFiberEigenvalue_eq {T : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {ω : ℝ} (hdω : 0 < (d : ℝ) + 2 * ω) (k : Fin T)
    (j : Fin (Fintype.card V)) :
    jacobiFiberEigenvalue T G ω k j =
      (isHermitian_jacobiDiagBlock G ω).eigenvaluesInc j -
        2 * ω / ((d : ℝ) + 2 * ω) * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))) := by
  let c : ℝ := -(2 * ω / ((d : ℝ) + 2 * ω) * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))))
  have hmat :
      jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k =
        c • (1 : Matrix V V ℝ) + (1 : ℝ) • jacobiDiagBlock G ω := by
    rw [jacobiFiber_def, IsRegularOfDegree.jacobiOffDiagBlock_eq hreg hdω, smul_smul, one_smul,
      add_comm]
    congr 2
    simp only [c]
    ring
  have hAff : (c • (1 : Matrix V V ℝ) + (1 : ℝ) • jacobiDiagBlock G ω).IsHermitian :=
    (isHermitian_jacobiDiagBlock G ω).smul_one_add_smul_real c 1
  have hcongr : jacobiFiberEigenvalue T G ω k j = hAff.eigenvaluesInc j :=
    congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hmat
      (isHermitian_jacobiFiber_block G T ω k) hAff) j
  rw [hcongr,
    (isHermitian_jacobiDiagBlock G ω).eigenvaluesInc_smul_one_add_real_of_nonneg c zero_le_one hAff
      j]
  simp only [c]
  ring

private lemma jacobiDiagBlock_top_fin2_eigenvalue_zero :
    (isHermitian_jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1).eigenvaluesInc
      ⟨0, Fintype.card_pos⟩ = 2 / 3 := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := SimpleGraph.IsRegularOfDegree.top
  have h0 : jacobiFiberEigenvalue 3 (⊤ : SimpleGraph (Fin 2)) 1 0 ⟨0, Fintype.card_pos⟩ = 0 :=
    jacobiFiberEigenvalue_zero_zero (⊤ : SimpleGraph (Fin 2)) 3 zero_le_one
  have hshift :=
    IsRegularOfDegree.jacobiFiberEigenvalue_eq hreg (T := 3) (ω := 1) (by norm_num) 0
      ⟨0, Fintype.card_pos⟩
  rw [h0] at hshift
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, Real.cos_zero] at hshift
  linarith

/-- Standing-assumption counterexample on `K₂ = (⊤ : SimpleGraph (Fin 2))` (`1`-regular, connected)
with `T = 3` (`Odd 3`) and `ω = 1 > 0` at `k = 0`, `j = 0`: the actual fiber eigenvalue is `0`,
whereas `λ_0(L̃) + 2 cos(0 · 2π / 3) · 1` evaluates to `8 / 3 ≠ 0`. -/
theorem counterexample_prop2_proof_shift_formula_fin2 :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
    Odd 3 ∧
    (0 : ℝ) < 1 ∧
    jacobiFiberEigenvalue 3 (⊤ : SimpleGraph (Fin 2)) 1 0 ⟨0, Fintype.card_pos⟩ = 0 ∧
    (isHermitian_jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1).eigenvaluesInc ⟨0, Fintype.card_pos⟩ +
        2 * Real.cos ((0 : ℝ) * (2 * Real.pi / 3)) * 1 = 8 / 3 ∧
    jacobiFiberEigenvalue 3 (⊤ : SimpleGraph (Fin 2)) 1 0 ⟨0, Fintype.card_pos⟩ ≠
      (isHermitian_jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1).eigenvaluesInc
          ⟨0, Fintype.card_pos⟩ +
        2 * Real.cos ((0 : ℝ) * (2 * Real.pi / 3)) * 1 := by
  have h0 : jacobiFiberEigenvalue 3 (⊤ : SimpleGraph (Fin 2)) 1 0 ⟨0, Fintype.card_pos⟩ = 0 :=
    jacobiFiberEigenvalue_zero_zero (⊤ : SimpleGraph (Fin 2)) 3 zero_le_one
  have hdiag := jacobiDiagBlock_top_fin2_eigenvalue_zero
  have hformula :
      (isHermitian_jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1).eigenvaluesInc
          ⟨0, Fintype.card_pos⟩ +
        2 * Real.cos ((0 : ℝ) * (2 * Real.pi / 3)) * 1 = 8 / 3 := by
    rw [hdiag]
    simp only [zero_mul, Real.cos_zero]
    norm_num
  refine ⟨SimpleGraph.connected_top, ⟨1, rfl⟩, zero_lt_one, h0, hformula, ?_⟩
  rw [h0, hformula]
  norm_num

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))` with `ω = 1`, passing from `k = 0` to `k = 1` increases the
actual fiber eigenvalue (`0 < 1` at `T = 3`, and strictly increases inside `0 ≤ k ≤ (5 - 1)/2 - 1`
at `T = 5`), whereas the unnormalized `+ 2 cos(k · 2π / T) · 1` shift expression strictly decreases
(`-1 / 3 < 8 / 3` at `T = 3`, and strictly decreases from `k = 0` to `k = 1` at `T = 5`). -/
theorem counterexample_prop2_proof_shift_decreases_fin2 :
    jacobiFiberEigenvalue 3 (⊤ : SimpleGraph (Fin 2)) 1 0 ⟨0, Fintype.card_pos⟩ = 0 ∧
    jacobiFiberEigenvalue 3 (⊤ : SimpleGraph (Fin 2)) 1 1 ⟨0, Fintype.card_pos⟩ = 1 ∧
    (isHermitian_jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1).eigenvaluesInc ⟨0, Fintype.card_pos⟩ +
        2 * Real.cos ((1 : ℝ) * (2 * Real.pi / 3)) * 1 = -1 / 3 ∧
    jacobiFiberEigenvalue 5 (⊤ : SimpleGraph (Fin 2)) 1 0 ⟨0, Fintype.card_pos⟩ <
      jacobiFiberEigenvalue 5 (⊤ : SimpleGraph (Fin 2)) 1 1 ⟨0, Fintype.card_pos⟩ ∧
    (isHermitian_jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1).eigenvaluesInc ⟨0, Fintype.card_pos⟩ +
        2 * Real.cos ((1 : ℝ) * (2 * Real.pi / 5)) * 1 <
      (isHermitian_jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1).eigenvaluesInc
          ⟨0, Fintype.card_pos⟩ +
        2 * Real.cos ((0 : ℝ) * (2 * Real.pi / 5)) * 1 := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := SimpleGraph.IsRegularOfDegree.top
  have hdiag := jacobiDiagBlock_top_fin2_eigenvalue_zero
  have hcos3 : Real.cos ((1 : ℝ) * (2 * Real.pi / 3)) = -1 / 2 := by
    have hang : (1 : ℝ) * (2 * Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
    rw [hang, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have h3_0 : jacobiFiberEigenvalue 3 (⊤ : SimpleGraph (Fin 2)) 1 0 ⟨0, Fintype.card_pos⟩ = 0 :=
    jacobiFiberEigenvalue_zero_zero (⊤ : SimpleGraph (Fin 2)) 3 zero_le_one
  have h3_1 : jacobiFiberEigenvalue 3 (⊤ : SimpleGraph (Fin 2)) 1 1 ⟨0, Fintype.card_pos⟩ = 1 := by
    have hshift :=
      IsRegularOfDegree.jacobiFiberEigenvalue_eq hreg (T := 3) (ω := 1) (by norm_num) 1
        ⟨0, Fintype.card_pos⟩
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at hshift
    rw [hdiag, hcos3] at hshift
    linarith
  have hform3_1 :
      (isHermitian_jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1).eigenvaluesInc
          ⟨0, Fintype.card_pos⟩ +
        2 * Real.cos ((1 : ℝ) * (2 * Real.pi / 3)) * 1 = -1 / 3 := by
    rw [hdiag, hcos3]
    norm_num
  have h5_0 : jacobiFiberEigenvalue 5 (⊤ : SimpleGraph (Fin 2)) 1 0 ⟨0, Fintype.card_pos⟩ = 0 :=
    jacobiFiberEigenvalue_zero_zero (⊤ : SimpleGraph (Fin 2)) 5 zero_le_one
  have h5_1_pos :
      0 < jacobiFiberEigenvalue 5 (⊤ : SimpleGraph (Fin 2)) 1 1 ⟨0, Fintype.card_pos⟩ :=
    jacobiFiberEigenvalue_pos_of_ne_zero (⊤ : SimpleGraph (Fin 2)) zero_lt_one (by decide)
  have hcos5_lt : Real.cos ((1 : ℝ) * (2 * Real.pi / 5)) <
      Real.cos ((0 : ℝ) * (2 * Real.pi / 5)) := by
    refine Real.cos_lt_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · positivity
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  exact ⟨h3_0, h3_1, hform3_1, h5_0 ▸ h5_1_pos, by linarith⟩

/-- Universal refutation of the unnormalized shift formula
`λ_j^{(k)} = λ_j(L̃) + 2 cos(k · 2π / T) ω` under all standing assumptions (connected,
regular, nontrivial finite simple graph, odd `T ≥ 3`, and `ω > 0`). -/
theorem not_prop2_proof_shift_formula :
    ¬ ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → (∃ d : ℕ, G.IsRegularOfDegree d) →
        ∀ (T : ℕ) [NeZero T], Odd T → 3 ≤ T →
          ∀ ω : ℝ, 0 < ω →
            ∀ (k : Fin T) (j : Fin (Fintype.card (Fin n))),
              jacobiFiberEigenvalue T G ω k j =
                (isHermitian_jacobiDiagBlock G ω).eigenvaluesInc j +
                  2 * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))) * ω := by
  intro hall
  have hspec :=
    hall 2 (le_refl 2) (⊤ : SimpleGraph (Fin 2)) SimpleGraph.connected_top
      ⟨1, SimpleGraph.IsRegularOfDegree.top⟩ 3 ⟨1, rfl⟩ (le_refl 3) 1 zero_lt_one 0
      ⟨0, Fintype.card_pos⟩
  have hne := counterexample_prop2_proof_shift_formula_fin2.2.2.2.2.2
  simp only [Fin.val_zero, CharP.cast_eq_zero, Nat.cast_ofNat] at hspec
  exact hne hspec

end RegularShiftAndCounterexample

end Papers.arxiv_2301_13159
