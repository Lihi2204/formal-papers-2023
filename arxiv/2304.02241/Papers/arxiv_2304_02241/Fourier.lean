module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Ting Lin, "A Note on Quantum Phase
   Estimation", arXiv:2304.02241, https://arxiv.org/abs/2304.02241. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Transform, Vector Cauchy–Schwarz, and High-Dimensional EPR State

This module formalizes the Fourier-basis preliminaries and linear-algebraic identities of
Yao-Ting Lin, *A Note on Quantum Phase Estimation* (`arXiv:2304.02241`):

* **Definition 2.1 (`main.tex:853-868`)**: the quantum Fourier transform `qft N` over `ZMod N`
  (directly recalling `Cslib.Quantum.qft N`), the Fourier basis states `fourierKet N y`
  (`|ŷ⟩ = QFT |y⟩`), their complex conjugates `fourierKetConj N y` (`|-ŷ⟩ = QFT† |y⟩`),
  the commutative diagram relating `QFT`, `QFT†`, `|y⟩`, `|ŷ⟩`, and `|-ŷ⟩`, and orthonormality
  of the Fourier basis.
* **Lemma 2.9 (`lem:CS_ineq`, `main.tex:963-976`)**: the Cauchy–Schwarz inequality for weighted
  sums of vectors in any complex normed space,
  `‖∑ i ∈ s, α i • ψ i‖ ^ 2 ≤ (∑ i ∈ s, ‖α i‖ ^ 2) * (∑ i ∈ s, ‖ψ i‖ ^ 2)`.
* **Fact 4.1 (`fact:EPR`, `main.tex:1088-1103`)**: the Fourier-basis representation of the
  high-dimensional maximally entangled (EPR) state `Cslib.Quantum.maxEntangled (ZMod N)`,
  `N⁻¹/² ∑_y |y⟩|y⟩ = N⁻¹/² ∑_y |-ŷ⟩|ŷ⟩`.

## Main definitions

* `Papers.arxiv_2304_02241.qft`: recall of `Cslib.Quantum.qft`.
* `Papers.arxiv_2304_02241.fourierKet`: the Fourier basis vector `|ŷ⟩ = QFT |y⟩`.
* `Papers.arxiv_2304_02241.fourierKetConj`: the conjugate Fourier basis vector `|-ŷ⟩`.

## Main results

* `Papers.arxiv_2304_02241.qft_mulVec_ket`,
  `Papers.arxiv_2304_02241.qft_conjTranspose_mulVec_fourierKet`,
  `Papers.arxiv_2304_02241.qft_conjTranspose_mulVec_ket`,
  `Papers.arxiv_2304_02241.qft_mulVec_fourierKetConj`: the QFT commutative diagram.
* `Papers.arxiv_2304_02241.orthonormal_fourierKet`: `{|ŷ⟩}_{y ∈ ZMod N}` is orthonormal.
* `Papers.arxiv_2304_02241.norm_sum_smul_sq_le`: Lemma 2.9 (`lem:CS_ineq`).
* `Papers.arxiv_2304_02241.maxEntangled_eq_sum_fourier`: Fact 4.1 (`fact:EPR`).
-/

public section

namespace Papers.arxiv_2304_02241

open Matrix Finset Cslib.Quantum
open scoped Real

section QFT

variable (N : ℕ) [NeZero N]

/-- The quantum Fourier transform over `ZMod N` (Definition 2.1, `main.tex:853-868`), recalling
`Cslib.Quantum.qft`. -/
noncomputable abbrev qft : Matrix.unitaryGroup (ZMod N) ℂ :=
  Cslib.Quantum.qft N

/-- The Fourier basis vector `|ŷ⟩ = QFT |y⟩ = (√N)⁻¹ ∑_{y'} ω_N^{y y'} |y'⟩`
(Definition 2.1, `main.tex:856`). -/
noncomputable def fourierKet (y : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 ((qft N : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ (ket y).ofLp)

/-- The conjugate Fourier basis vector `|-ŷ⟩`, obtained by entrywise complex conjugation of
`|ŷ⟩` (Definition 2.1, `main.tex:866`). -/
noncomputable def fourierKetConj (y : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 (star (fourierKet N y).ofLp)

/-- Amplitude of `|ŷ⟩` at computational basis index `y'`. -/
theorem fourierKet_apply (y y' : ZMod N) :
    (fourierKet N y).ofLp y' = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (y * y') := by
  simp only [fourierKet, WithLp.ofLp_toLp, mulVec, dotProduct, ket_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qft, Cslib.Quantum.qft_apply,
    mul_comm y' y]

/-- Amplitude of `|ŷ⟩` in explicit exponential form `exp(2π i y y' / N) / √N`. -/
theorem fourierKet_apply_eq_exp (y y' : ZMod N) :
    (fourierKet N y).ofLp y' =
      Complex.exp (2 * π * Complex.I * y.val * y'.val / N) / Real.sqrt N := by
  have h1 : (fourierKet N y).ofLp y' = (qft N : Matrix (ZMod N) (ZMod N) ℂ) y y' := by
    rw [fourierKet_apply, qft, Cslib.Quantum.qft_apply]
  rw [h1, qft, Cslib.Quantum.qft_apply_eq_exp]

/-- Expansion of `|ŷ⟩` in the computational basis:
`|ŷ⟩ = (√N)⁻¹ ∑_{y'} ω_N^{y y'} |y'⟩` (Definition 2.1, `main.tex:856`). -/
theorem fourierKet_eq_sum (y : ZMod N) :
    fourierKet N y =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
        ∑ y' : ZMod N, (ZMod.stdAddChar (y * y') : ℂ) • ket y' := by
  ext z
  simp only [fourierKet_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Amplitude of `|0̂⟩` at every basis index `y'` is `(√N)⁻¹`. -/
theorem fourierKet_zero_apply (y' : ZMod N) :
    (fourierKet N 0).ofLp y' = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by
  simp [fourierKet_apply]

/-- `|0̂⟩` is the uniform superposition `(√N)⁻¹ ∑_y |y⟩` (`main.tex:948`). -/
theorem fourierKet_zero_eq_uniform :
    fourierKet N 0 = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • ∑ y : ZMod N, ket y := by
  rw [fourierKet_eq_sum]
  simp

/-- Amplitude of `|-ŷ⟩` is the complex conjugate of the amplitude of `|ŷ⟩`. -/
theorem fourierKetConj_apply (y y' : ZMod N) :
    (fourierKetConj N y).ofLp y' = star ((fourierKet N y).ofLp y') := by
  rfl

/-- `|-ŷ⟩` equals `|(-y)̂⟩` in `ZMod N`. -/
theorem fourierKetConj_eq_fourierKet_neg (y : ZMod N) :
    fourierKetConj N y = fourierKet N (-y) := by
  ext y'
  rw [fourierKetConj_apply, fourierKet_apply, fourierKet_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, mul_comm, neg_mul]
  ring

/-- Amplitude of `|-ŷ⟩` via `ZMod.stdAddChar`. -/
theorem fourierKetConj_apply_stdAddChar (y y' : ZMod N) :
    (fourierKetConj N y).ofLp y' =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (-(y * y')) := by
  rw [fourierKetConj_eq_fourierKet_neg, fourierKet_apply, neg_mul]

/-- Top arrow of the QFT diagram (Definition 2.1, `main.tex:862`): `QFT |y⟩ = |ŷ⟩`. -/
theorem qft_mulVec_ket (y : ZMod N) :
    (qft N : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ (ket y).ofLp = (fourierKet N y).ofLp := by
  rfl

/-- Right arrow of the QFT diagram (Definition 2.1, `main.tex:862`): `QFT† |ŷ⟩ = |y⟩`. -/
theorem qft_conjTranspose_mulVec_fourierKet (y : ZMod N) :
    (qft N : Matrix (ZMod N) (ZMod N) ℂ)ᴴ *ᵥ (fourierKet N y).ofLp = (ket y).ofLp := by
  rw [← qft_mulVec_ket, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp (qft N).2, Matrix.one_mulVec]

/-- Left arrow of the QFT diagram (Definition 2.1, `main.tex:862`): `QFT† |y⟩ = |-ŷ⟩`. -/
theorem qft_conjTranspose_mulVec_ket (y : ZMod N) :
    (qft N : Matrix (ZMod N) (ZMod N) ℂ)ᴴ *ᵥ (ket y).ofLp = (fourierKetConj N y).ofLp := by
  ext y'
  rw [mulVec, dotProduct, fourierKetConj_apply, fourierKet_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.conjTranspose_apply, qft, Cslib.Quantum.qft_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal]

/-- Bottom arrow of the QFT diagram (Definition 2.1, `main.tex:863`): `QFT |-ŷ⟩ = |y⟩`. -/
theorem qft_mulVec_fourierKetConj (y : ZMod N) :
    (qft N : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ (fourierKetConj N y).ofLp = (ket y).ofLp := by
  rw [← qft_conjTranspose_mulVec_ket, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp (qft N).2, Matrix.one_mulVec]

/-- Inner product of two Fourier basis states: `⟨ŷ₁ | ŷ₂⟩ = δ_{y₁, y₂}`. -/
theorem inner_fourierKet (y₁ y₂ : ZMod N) :
    inner ℂ (fourierKet N y₁) (fourierKet N y₂) = if y₁ = y₂ then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ z : ZMod N,
      (fourierKet N y₂).ofLp z * star ((fourierKet N y₁).ofLp z) =
        (N : ℂ)⁻¹ * ZMod.stdAddChar (z * (y₂ - y₁)) := fun z => by
    simp only [fourierKet_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, Cslib.Quantum.sqrt_inv_mul_sqrt_inv, ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [Pi.star_apply]
  rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  by_cases h : y₁ = y₂
  · subst h
    simp [hN]
  · have hsub : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

/-- Every Fourier basis vector `|ŷ⟩` has unit norm. -/
theorem norm_fourierKet (y : ZMod N) : ‖fourierKet N y‖ = 1 := by
  have h := inner_fourierKet N y y
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h
  have h1 : ‖fourierKet N y‖ ^ 2 = 1 := Complex.ofReal_eq_one.mp (by simpa using h)
  have hsq : ‖fourierKet N y‖ ^ 2 = (1 : ℝ) ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- The Fourier basis `{|ŷ⟩}_{y ∈ ZMod N}` is an orthonormal family in `ℂ^{ZMod N}`
(Definition 2.1, `main.tex:858`). -/
theorem orthonormal_fourierKet : Orthonormal ℂ (fourierKet N) := by
  rw [orthonormal_iff_ite]
  intro y₁ y₂
  rw [inner_fourierKet]

/-- The conjugate Fourier basis `{|-ŷ⟩}_{y ∈ ZMod N}` is an orthonormal family in `ℂ^{ZMod N}`. -/
theorem orthonormal_fourierKetConj : Orthonormal ℂ (fourierKetConj N) := by
  rw [orthonormal_iff_ite]
  intro y₁ y₂
  rw [fourierKetConj_eq_fourierKet_neg, fourierKetConj_eq_fourierKet_neg, inner_fourierKet]
  simp

/-- Fact 4.1 (`fact:EPR`, `main.tex:1088-1103`): the high-dimensional EPR state
`|Ψ⟩ = (√N)⁻¹ ∑_{y ∈ [N]} |y⟩|y⟩` equals `(√N)⁻¹ ∑_{y ∈ [N]} |-ŷ⟩|ŷ⟩`. -/
theorem maxEntangled_eq_sum_fourier :
    Cslib.Quantum.maxEntangled (ZMod N) =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
        ∑ y : ZMod N, Cslib.Quantum.prodState (fourierKetConj N y) (fourierKet N y) := by
  ext ⟨a, b⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Cslib.Quantum.maxEntangled_apply, ZMod.card]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    Cslib.Quantum.prodState_apply, smul_eq_mul]
  have hterm : ∀ y : ZMod N,
      (fourierKetConj N y).ofLp a * (fourierKet N y).ofLp b =
        (N : ℂ)⁻¹ * ZMod.stdAddChar (y * (b - a)) := fun y => by
    rw [fourierKetConj_apply_stdAddChar, fourierKet_apply, mul_mul_mul_comm,
      Cslib.Quantum.sqrt_inv_mul_sqrt_inv, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  by_cases hab : a = b
  · subst hab
    simp [hN]
  · have hsub : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    simp [hab, hsub]

end QFT

section CauchySchwarz

/-- **Lemma 2.9 (`lem:CS_ineq`, `main.tex:963-976`)**: for any finite index set `s`, complex scalars
`α : ι → ℂ`, and vectors `ψ : ι → E` in a complex normed space,
`‖∑ i ∈ s, α i • ψ i‖ ^ 2 ≤ (∑ i ∈ s, ‖α i‖ ^ 2) * (∑ i ∈ s, ‖ψ i‖ ^ 2)`. -/
theorem norm_sum_smul_sq_le {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (α : ι → ℂ) (ψ : ι → E) :
    ‖∑ i ∈ s, α i • ψ i‖ ^ 2 ≤ (∑ i ∈ s, ‖α i‖ ^ 2) * (∑ i ∈ s, ‖ψ i‖ ^ 2) := by
  have htri : ‖∑ i ∈ s, α i • ψ i‖ ≤ ∑ i ∈ s, ‖α i‖ * ‖ψ i‖ := by
    calc ‖∑ i ∈ s, α i • ψ i‖
        ≤ ∑ i ∈ s, ‖α i • ψ i‖ := norm_sum_le s (fun i => α i • ψ i)
      _ = ∑ i ∈ s, ‖α i‖ * ‖ψ i‖ := Finset.sum_congr rfl fun i _ => norm_smul (α i) (ψ i)
  have hsq : ‖∑ i ∈ s, α i • ψ i‖ ^ 2 ≤ (∑ i ∈ s, ‖α i‖ * ‖ψ i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖α i‖) (fun i => ‖ψ i‖))

end CauchySchwarz

end Papers.arxiv_2304_02241
