/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Lorenzo Morini, "Super band
   gaps and periodic approximants of generalised Fibonacci tilings", arXiv:2302.10063 (v1),
   https://arxiv.org/abs/2302.10063. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2302_10063.TilingsAndTraces

/-!
# Super Band Gaps in Discrete Mass-Spring Fibonacci Systems

Formalization of Section 4.1 (`\eqref{eq:massspring}`–`\label{thm:highfreqgaps}`, L547–656) of
Bryn Davies and Lorenzo Morini, *Super band gaps and periodic approximants of generalised
Fibonacci tilings* (`arXiv:2302.10063v1`, `main.tex`), in Lean
with standard axioms:

1. **Single-element transfer matrix (`\eqref{eq:massspring}`)**: defines `massSpringElement` as
   an `SL(2, ℝ)` matrix with entries `!![1, -(1 / k); m * ω ^ 2, 1 - m * ω ^ 2 / k]`, its trace
   `2 - m * ω ^ 2 / k`, the mass/spring factorization `massMatrix m ω * springMatrix k hk`, and
   equivalence with the frequency-domain discrete mass-spring difference equations
   `massSpring_step_iff`.
2. **Unit-cell transfer, Floquet–Bloch dispersion, and base-gap threshold (`\eqref{uFn}`,
   `\eqref{disp}`)**: defines `massSpringTransfer` and `massSpringTraceSeq` via `transferCell`
   and `traceSeq`, establishes unit-cell state propagation `massSpring_unitCell_mulVec`,
   dispersion and band-gap characterizations, and the single-phase gap threshold
   `trace_massSpringElement_lt_neg_two` / `massSpring_base_bandGap_of_gt`.
3. **High-frequency asymptotics and uniform super band gap**: proves
   the `O(ω⁻²)` high-frequency expansion `massSpringElement_highFreq_isBigO` and establishes
   `massSpring_highFreq_superBandGap` (`\omega > \omega^* \implies \omega \in \mathcal{S}_0`)
   uniformly in all unit-cell orders `n : ℕ` via an exact inductive matrix invariant on products
   of `-T^A` and `-T^B`.
4. **Erratum counterexamples and Figure 3 benchmark**: formalizes counterexamples to the proof
   exponents (`erratum_highfreqgaps_exponents`) and `n = 0` trace lower bound
   (`erratum_highfreqgaps_lower_bound_n0`), together with the Figure 3 benchmark witness
   `massSpring_fig3_witness` (`k_A = 200`, `k_B = 100`, `m_A = m_B = 1`).

## Main declarations

* **Single element**: `Papers.arxiv_2302_10063.MassSpring.massSpringElement`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringElement_def`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringElement_apply`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringElement_apply_zero_zero`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringElement_apply_zero_one`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringElement_apply_one_zero`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringElement_apply_one_one`,
  `Papers.arxiv_2302_10063.MassSpring.trace_massSpringElement`,
  `Papers.arxiv_2302_10063.MassSpring.massMatrix`,
  `Papers.arxiv_2302_10063.MassSpring.massMatrix_def`,
  `Papers.arxiv_2302_10063.MassSpring.massMatrix_apply`,
  `Papers.arxiv_2302_10063.MassSpring.springMatrix`,
  `Papers.arxiv_2302_10063.MassSpring.springMatrix_def`,
  `Papers.arxiv_2302_10063.MassSpring.springMatrix_apply`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringElement_eq_massMatrix_mul_springMatrix`,
  `Papers.arxiv_2302_10063.MassSpring.massSpring_step_iff`.
* **Unit cell & dispersion**: `Papers.arxiv_2302_10063.MassSpring.massSpringTransfer`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTransfer_def`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTransfer_zero`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTransfer_one`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTransfer_add_two`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTraceSeq`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTraceSeq_def`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTraceSeq_eq_trace_massSpringTransfer`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTraceSeq_zero`,
  `Papers.arxiv_2302_10063.MassSpring.massSpringTraceSeq_one`,
  `Papers.arxiv_2302_10063.MassSpring.massSpring_unitCell_mulVec`,
  `Papers.arxiv_2302_10063.MassSpring.massSpring_dispersion_iff`,
  `Papers.arxiv_2302_10063.MassSpring.massSpring_bandGap_iff`,
  `Papers.arxiv_2302_10063.MassSpring.trace_massSpringElement_lt_neg_two`,
  `Papers.arxiv_2302_10063.MassSpring.massSpring_base_bandGap_of_gt`.
* **High-frequency theorem & errata**:
  `Papers.arxiv_2302_10063.MassSpring.massSpringElement_highFreq_isBigO`,
  `Papers.arxiv_2302_10063.MassSpring.eleven_halves_lt_abs_massSpringTraceSeq`,
  `Papers.arxiv_2302_10063.MassSpring.massSpring_highFreq_superBandGap`,
  `Papers.arxiv_2302_10063.MassSpring.erratum_highfreqgaps_exponents`,
  `Papers.arxiv_2302_10063.MassSpring.erratum_highfreqgaps_lower_bound_n0`,
  `Papers.arxiv_2302_10063.MassSpring.massSpring_fig3_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10063v1`), Section 4.1
(`L547–656`):
* `\eqref{eq:massspring}` (`L548–569`): `massSpringElement`, `massMatrix`, `springMatrix`,
  `massSpringElement_eq_massMatrix_mul_springMatrix`, `massSpring_step_iff`.
* `\eqref{uFn}`, `\eqref{disp}` (`L571–581`): `massSpringTransfer`, `massSpringTraceSeq`,
  `massSpring_unitCell_mulVec`, `massSpring_dispersion_iff`, `massSpring_bandGap_iff`.
* `L618–623`: `trace_massSpringElement`, `trace_massSpringElement_lt_neg_two`,
  `massSpring_base_bandGap_of_gt`.
* `L628–638`: `massSpringElement_highFreq_isBigO`.
* `\label{thm:highfreqgaps}` (`L624–656`): `eleven_halves_lt_abs_massSpringTraceSeq`,
  `massSpring_highFreq_superBandGap`.
* Figure 3 (`\label{fig:SBG_massspring}`, `L584–611`): `massSpring_fig3_witness`.

## Formalization Notes

* **Erratum 4 (`\label{thm:highfreqgaps}` proof, `L641` & `L652–653` of
  `main.tex`, `arXiv:2302.10063v1`)**:
  Two proof discrepancies occur in the proof of `\label{thm:highfreqgaps}`:
  1. At `L641` (and repeated at `L652`), the prefactor of `T_n` is written as
     `(m_A)^{m F_{n-2}} (m_B)^{l F_{n-1}} \omega^{2 F_n}`. This swaps and misindexes the `A` and
     `B` letter counts in `\mathcal{F}_n`: for `m = l = 1, n = 3`, `\mathcal{F}_3 = ABA` has `2`
     copies of `A` and `1` copy of `B`, whereas `m F_1 = 1 \ne 2` and `l F_2 = 2 \ne 1`; and for
     `m = 2, l = 1, n = 3`, the exponent sum is `2 F_1 + 1 F_2 = 5 \ne 7 = F_3`
     (`erratum_highfreqgaps_exponents`).
  2. At `L652–653`, the proof deduces
     `|\mathrm{tr}(T_n)| \ge ((\min\{m_A, m_B\} / \max\{k_A, k_B\}) \omega^2)^{F_n}` from the
     pointwise-in-`n` asymptotic formula `L641` (whose `O(\omega^{-2})` remainder is not shown to be
     uniform in `n`). In addition, the inequality at `L653` fails at `n = 0` (`F_0 = 1`,
     `T_0 = T^B`) for `m_A = m_B = k_A = k_B = 1` and every `\omega > 1`, where
     `|\mathrm{tr}(T_0)| = |2 - \omega^2| < \omega^2` (`erratum_highfreqgaps_lower_bound_n0`).
  Theorem `\label{thm:highfreqgaps}` itself holds unconditionally
  (`massSpring_highFreq_superBandGap`) via an exact uniform-in-`n` inductive matrix invariant on
  products of `-T^A` and `-T^B` for `\omega > \sqrt{12 \max\{k_A, k_B\} / \min\{m_A, m_B\}}`,
  yielding `11 / 2 < |\mathrm{tr}(T_n)|` for all `n \ge 0`
  (`eleven_halves_lt_abs_massSpringTraceSeq`).
-/

@[expose] public section

namespace Papers.arxiv_2302_10063.MassSpring

open PaperLib
open scoped Matrix MatrixGroups

/-! ### 1. Single-Element Transfer Matrix and Mass/Spring Factorization -/

section SingleElement

/-- Single-element `SL(2, ℝ)` transfer matrix `T^X(\omega, m, k)` of a discrete mass-spring cell
with mass `m`, nonzero spring stiffness `k`, and angular frequency `ω`. -/
noncomputable def massSpringElement (m k ω : ℝ) (hk : k ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![1, -(1 / k)], ![m * ω ^ 2, 1 - m * ω ^ 2 / k]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hk]
    ring⟩

/-- Matrix-entry expansion of `massSpringElement`. -/
theorem massSpringElement_def (m k ω : ℝ) (hk : k ≠ 0) :
    (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1, -(1 / k)], ![m * ω ^ 2, 1 - m * ω ^ 2 / k]] :=
  rfl

/-- General entry evaluation of `massSpringElement`. -/
theorem massSpringElement_apply (m k ω : ℝ) (hk : k ≠ 0) (i j : Fin 2) :
    (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ) i j =
      Matrix.of ![![1, -(1 / k)], ![m * ω ^ 2, 1 - m * ω ^ 2 / k]] i j :=
  rfl

/-- The `(0, 0)` entry of `massSpringElement` equals `1`. -/
@[simp, grind =]
theorem massSpringElement_apply_zero_zero (m k ω : ℝ) (hk : k ≠ 0) :
    (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 :=
  rfl

/-- The `(0, 1)` entry of `massSpringElement` equals `-(1 / k)`. -/
@[simp, grind =]
theorem massSpringElement_apply_zero_one (m k ω : ℝ) (hk : k ≠ 0) :
    (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(1 / k) :=
  rfl

/-- The `(1, 0)` entry of `massSpringElement` equals `m * ω ^ 2`. -/
@[simp, grind =]
theorem massSpringElement_apply_one_zero (m k ω : ℝ) (hk : k ≠ 0) :
    (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = m * ω ^ 2 :=
  rfl

/-- The `(1, 1)` entry of `massSpringElement` equals `1 - m * ω ^ 2 / k`. -/
@[simp, grind =]
theorem massSpringElement_apply_one_one (m k ω : ℝ) (hk : k ≠ 0) :
    (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 - m * ω ^ 2 / k :=
  rfl

/-- Trace of a single-element mass-spring transfer matrix: `\mathrm{tr}(T^X) = 2 - m ω² / k`. -/
@[simp, grind =]
theorem trace_massSpringElement (m k ω : ℝ) (hk : k ≠ 0) :
    (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 - m * ω ^ 2 / k := by
  rw [Matrix.trace_fin_two, massSpringElement_apply_zero_zero, massSpringElement_apply_one_one]
  ring

/-- Lumped-mass `SL(2, ℝ)` transfer matrix associated with mass `m` and angular frequency `ω`. -/
noncomputable def massMatrix (m ω : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 0], ![m * ω ^ 2, 1]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring⟩

/-- Matrix-entry expansion of `massMatrix`. -/
theorem massMatrix_def (m ω : ℝ) :
    (massMatrix m ω : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1, 0], ![m * ω ^ 2, 1]] :=
  rfl

/-- General entry evaluation of `massMatrix`. -/
theorem massMatrix_apply (m ω : ℝ) (i j : Fin 2) :
    (massMatrix m ω : Matrix (Fin 2) (Fin 2) ℝ) i j =
      Matrix.of ![![1, 0], ![m * ω ^ 2, 1]] i j :=
  rfl

/-- The `(0, 0)` entry of `massMatrix` equals `1`. -/
@[simp, grind =]
theorem massMatrix_apply_zero_zero (m ω : ℝ) :
    (massMatrix m ω : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 :=
  rfl

/-- The `(0, 1)` entry of `massMatrix` equals `0`. -/
@[simp, grind =]
theorem massMatrix_apply_zero_one (m ω : ℝ) :
    (massMatrix m ω : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 :=
  rfl

/-- The `(1, 0)` entry of `massMatrix` equals `m * ω ^ 2`. -/
@[simp, grind =]
theorem massMatrix_apply_one_zero (m ω : ℝ) :
    (massMatrix m ω : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = m * ω ^ 2 :=
  rfl

/-- The `(1, 1)` entry of `massMatrix` equals `1`. -/
@[simp, grind =]
theorem massMatrix_apply_one_one (m ω : ℝ) :
    (massMatrix m ω : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 :=
  rfl

/-- Linear-spring `SL(2, ℝ)` transfer matrix associated with nonzero stiffness `k`. -/
noncomputable def springMatrix (k : ℝ) (hk : k ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, -(1 / k)], ![0, 1]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero]
    have hk1 : k / k = 1 := div_self hk
    rw [← hk1, sub_zero]⟩

/-- Matrix-entry expansion of `springMatrix`. -/
theorem springMatrix_def (k : ℝ) (hk : k ≠ 0) :
    (springMatrix k hk : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1, -(1 / k)], ![0, 1]] :=
  rfl

/-- General entry evaluation of `springMatrix`. -/
theorem springMatrix_apply (k : ℝ) (hk : k ≠ 0) (i j : Fin 2) :
    (springMatrix k hk : Matrix (Fin 2) (Fin 2) ℝ) i j =
      Matrix.of ![![1, -(1 / k)], ![0, 1]] i j :=
  rfl

/-- The `(0, 0)` entry of `springMatrix` equals `1`. -/
@[simp, grind =]
theorem springMatrix_apply_zero_zero (k : ℝ) (hk : k ≠ 0) :
    (springMatrix k hk : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 :=
  rfl

/-- The `(0, 1)` entry of `springMatrix` equals `-(1 / k)`. -/
@[simp, grind =]
theorem springMatrix_apply_zero_one (k : ℝ) (hk : k ≠ 0) :
    (springMatrix k hk : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(1 / k) :=
  rfl

/-- The `(1, 0)` entry of `springMatrix` equals `0`. -/
@[simp, grind =]
theorem springMatrix_apply_one_zero (k : ℝ) (hk : k ≠ 0) :
    (springMatrix k hk : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
  rfl

/-- The `(1, 1)` entry of `springMatrix` equals `1`. -/
@[simp, grind =]
theorem springMatrix_apply_one_one (k : ℝ) (hk : k ≠ 0) :
    (springMatrix k hk : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 :=
  rfl

/-- Factorization of a single-element mass-spring transfer matrix as the product of its mass
transfer matrix and spring transfer matrix: `T^X = M^X * K^X`. -/
theorem massSpringElement_eq_massMatrix_mul_springMatrix (m k ω : ℝ) (hk : k ≠ 0) :
    massSpringElement m k ω hk = massMatrix m ω * springMatrix k hk := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, massSpringElement_def, massMatrix_def, springMatrix_def]
  apply Matrix.ext
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Equivalence between the discrete mass-spring difference equations
`(u₁ = u₀ - f₀ / k ∧ f₁ - f₀ = m ω² u₁)` and multiplication by `massSpringElement m k ω hk`. -/
theorem massSpring_step_iff {m k ω : ℝ} (hk : k ≠ 0) (u₀ f₀ u₁ f₁ : ℝ) :
    (u₁ = u₀ - f₀ / k ∧ f₁ - f₀ = m * ω ^ 2 * u₁) ↔
      ![u₁, f₁] = (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, f₀] := by
  constructor
  · rintro ⟨hu, hf⟩
    rw [hu] at hf
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, massSpringElement_apply_zero_zero, massSpringElement_apply_zero_one,
      massSpringElement_apply_one_zero, massSpringElement_apply_one_one, one_mul]
    refine ⟨?_, ?_⟩
    · rw [hu]; ring
    · linear_combination hf
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, massSpringElement_apply_zero_zero,
      massSpringElement_apply_zero_one, massSpringElement_apply_one_zero,
      massSpringElement_apply_one_one, one_mul] at h0 h1
    refine ⟨?_, ?_⟩
    · rw [h0]
      ring
    · rw [h0, h1]
      ring

end SingleElement

/-! ### 2. Unit-Cell Transfer Matrices, Dispersion, and Base Band-Gap Threshold -/

section UnitCellAndDispersion

/-- `SL(2, ℝ)` transfer matrix of the `n`-th generalised Fibonacci unit cell in the discrete
mass-spring system with parameters `(m_fib, l_fib)` and element parameters `(mA, kA)` and
`(mB, kB)`. -/
noncomputable def massSpringTransfer (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω : ℝ) : SL(2, ℝ) :=
  transferCell m_fib l_fib (fun ω' ↦ massSpringElement mA kA ω' hkA)
    (fun ω' ↦ massSpringElement mB kB ω' hkB) n ω

/-- Definitional expansion of `massSpringTransfer`. -/
theorem massSpringTransfer_def (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω : ℝ) :
    massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB n ω =
      transferCell m_fib l_fib (fun ω' ↦ massSpringElement mA kA ω' hkA)
        (fun ω' ↦ massSpringElement mB kB ω' hkB) n ω :=
  rfl

/-- At `n = 0`, `massSpringTransfer` equals the `B`-element transfer matrix. -/
@[simp, grind =]
theorem massSpringTransfer_zero (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (ω : ℝ) :
    massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB 0 ω =
      massSpringElement mB kB ω hkB := by
  rw [massSpringTransfer_def, transferCell_zero]

/-- At `n = 1`, `massSpringTransfer` equals the `A`-element transfer matrix. -/
@[simp, grind =]
theorem massSpringTransfer_one (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (ω : ℝ) :
    massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB 1 ω =
      massSpringElement mA kA ω hkA := by
  rw [massSpringTransfer_def, transferCell_one]

/-- Contravariant recurrence for `massSpringTransfer`: `T_{n+2}(ω) = T_n(ω)^l * T_{n+1}(ω)^m`. -/
theorem massSpringTransfer_add_two (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω : ℝ) :
    massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB (n + 2) ω =
      massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB n ω ^ l_fib *
        massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB (n + 1) ω ^ m_fib := by
  rw [massSpringTransfer_def, transferCell_add_two]
  rfl

/-- Trace sequence `x_n(ω) = \mathrm{tr}(T_n(ω))` of the discrete mass-spring system. -/
noncomputable def massSpringTraceSeq (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω : ℝ) : ℝ :=
  traceSeq m_fib l_fib (fun ω' ↦ massSpringElement mA kA ω' hkA)
    (fun ω' ↦ massSpringElement mB kB ω' hkB) n ω

/-- Definitional expansion of `massSpringTraceSeq`. -/
theorem massSpringTraceSeq_def (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω : ℝ) :
    massSpringTraceSeq m_fib l_fib mA mB kA kB hkA hkB n ω =
      traceSeq m_fib l_fib (fun ω' ↦ massSpringElement mA kA ω' hkA)
        (fun ω' ↦ massSpringElement mB kB ω' hkB) n ω :=
  rfl

/-- Characterization of `massSpringTraceSeq` as the trace of `massSpringTransfer`. -/
theorem massSpringTraceSeq_eq_trace_massSpringTransfer (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω : ℝ) :
    massSpringTraceSeq m_fib l_fib mA mB kA kB hkA hkB n ω =
      ((massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB n ω : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [massSpringTraceSeq_def, traceSeq_eq_trace_transferCell, massSpringTransfer_def]

/-- At `n = 0`, `massSpringTraceSeq` equals `2 - mB * ω ^ 2 / kB`. -/
@[simp, grind =]
theorem massSpringTraceSeq_zero (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (ω : ℝ) :
    massSpringTraceSeq m_fib l_fib mA mB kA kB hkA hkB 0 ω = 2 - mB * ω ^ 2 / kB := by
  rw [massSpringTraceSeq_def, traceSeq_zero, trace_massSpringElement]

/-- At `n = 1`, `massSpringTraceSeq` equals `2 - mA * ω ^ 2 / kA`. -/
@[simp, grind =]
theorem massSpringTraceSeq_one (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (ω : ℝ) :
    massSpringTraceSeq m_fib l_fib mA mB kA kB hkA hkB 1 ω = 2 - mA * ω ^ 2 / kA := by
  rw [massSpringTraceSeq_def, traceSeq_one, trace_massSpringElement]

/-- Unit-cell state propagation across the `n`-th mass-spring Fibonacci cell:
`\mathbf{u}_{F_n} = T_n(\omega) \mathbf{u}_0`. -/
theorem massSpring_unitCell_mulVec (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω u₀ f₀ : ℝ) :
    propagateWord
        (massSpringElement mA kA ω hkA : Matrix (Fin 2) (Fin 2) ℝ)
        (massSpringElement mB kB ω hkB : Matrix (Fin 2) (Fin 2) ℝ)
        (List.genFibWord m_fib l_fib n) ![u₀, f₀] =
      (massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB n ω :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, f₀] := by
  rw [massSpringTransfer_def]
  exact propagateWord_genFibWord m_fib l_fib
    (fun ω' ↦ massSpringElement mA kA ω' hkA) (fun ω' ↦ massSpringElement mB kB ω' hkB)
    n ω ![u₀, f₀]

/-- Floquet–Bloch dispersion relation `\cos(K L_n) = \frac{1}{2} \mathrm{tr}(T_n(\omega))` for the
`n`-th mass-spring Fibonacci unit cell. -/
theorem massSpring_dispersion_iff (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω L K : ℝ) :
    (∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer (massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB n ω) *ᵥ u =
          Complex.exp (Complex.I * K * L) • u) ↔
      Real.cos (K * L) =
        (1 / 2 : ℝ) * massSpringTraceSeq m_fib l_fib mA mB kA kB hkA hkB n ω := by
  rw [massSpringTraceSeq_eq_trace_massSpringTransfer]
  exact blochMode_dispersion_iff
    (massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB n ω) L K

/-- Band-gap criterion for the `n`-th mass-spring unit cell when `L ≠ 0`:
`2 < |x_n(ω)|` iff no real Floquet–Bloch mode exists. -/
theorem massSpring_bandGap_iff (m_fib l_fib : ℕ) (mA mB kA kB : ℝ)
    (hkA : kA ≠ 0) (hkB : kB ≠ 0) (n : ℕ) (ω : ℝ) {L : ℝ} (hL : L ≠ 0) :
    2 < |massSpringTraceSeq m_fib l_fib mA mB kA kB hkA hkB n ω| ↔
      ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer (massSpringTransfer m_fib l_fib mA mB kA kB hkA hkB n ω) *ᵥ u =
          Complex.exp (Complex.I * K * L) • u := by
  rw [massSpringTraceSeq_eq_trace_massSpringTransfer]
  exact bandGap_iff_no_real_blochMode hL

/-- Single-phase band-gap threshold: if `2 * √(k / m) < |ω|` with `0 < m` and `0 < k`, then
`\mathrm{tr}(T^X(ω)) < -2`. -/
theorem trace_massSpringElement_lt_neg_two {m k ω : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hω : 2 * Real.sqrt (k / m) < |ω|) :
    (massSpringElement m k ω hk.ne' : Matrix (Fin 2) (Fin 2) ℝ).trace < -2 := by
  rw [trace_massSpringElement]
  have hsq_lt : (2 * Real.sqrt (k / m)) ^ 2 < |ω| ^ 2 := by
    have hnonneg : 0 ≤ 2 * Real.sqrt (k / m) := by positivity
    nlinarith only [hnonneg, hω]
  have hkm : (2 * Real.sqrt (k / m)) ^ 2 = 4 * (k / m) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [hkm, sq_abs] at hsq_lt
  have h4k : 4 * k < m * ω ^ 2 := by
    have h1 : 4 * (k / m) * m < ω ^ 2 * m := mul_lt_mul_of_pos_right hsq_lt hm
    have h2 : 4 * (k / m) * m = 4 * k := by field_simp [hm.ne']
    linarith only [h1, h2]
  have h4 : 4 < m * ω ^ 2 / k := (lt_div_iff₀ hk).mpr h4k
  linarith only [h4]

/-- If `max (2 * √(kA / mA)) (2 * √(kB / mB)) < |ω|`, then `ω` lies in the band gaps of both the
`0`-th and `1`-st unit cells (`2 < |x_0(ω)|` and `2 < |x_1(ω)|`). -/
theorem massSpring_base_bandGap_of_gt (m_fib l_fib : ℕ) {mA mB kA kB ω : ℝ}
    (hmA : 0 < mA) (hmB : 0 < mB) (hkA : 0 < kA) (hkB : 0 < kB)
    (hω : max (2 * Real.sqrt (kA / mA)) (2 * Real.sqrt (kB / mB)) < |ω|) :
    2 < |massSpringTraceSeq m_fib l_fib mA mB kA kB hkA.ne' hkB.ne' 0 ω| ∧
      2 < |massSpringTraceSeq m_fib l_fib mA mB kA kB hkA.ne' hkB.ne' 1 ω| := by
  have hltA : 2 * Real.sqrt (kA / mA) < |ω| := (le_max_left _ _).trans_lt hω
  have hltB : 2 * Real.sqrt (kB / mB) < |ω| := (le_max_right _ _).trans_lt hω
  have htrA := trace_massSpringElement_lt_neg_two hmA hkA hltA
  have htrB := trace_massSpringElement_lt_neg_two hmB hkB hltB
  rw [trace_massSpringElement] at htrA htrB
  have hposA : 2 < -(2 - mA * ω ^ 2 / kA) := by linarith only [htrA]
  have hposB : 2 < -(2 - mB * ω ^ 2 / kB) := by linarith only [htrB]
  rw [massSpringTraceSeq_zero, massSpringTraceSeq_one]
  exact ⟨lt_of_lt_of_le hposB (neg_le_abs _), lt_of_lt_of_le hposA (neg_le_abs _)⟩

end UnitCellAndDispersion

/-! ### 3. High-Frequency Asymptotics -/

section HighFreqAsymptotics

open scoped Matrix.Norms.Elementwise

/-- High-frequency expansion of `T^X(ω, m, k)` as `ω → ∞`:
`(m ω²)⁻¹ • T^X - Matrix.of ![![0, 0], ![1, -(1 / k)]] = O((ω²)⁻¹)`. -/
theorem massSpringElement_highFreq_isBigO (m k : ℝ) (hm : m ≠ 0) (hk : k ≠ 0) :
    (fun ω : ℝ ↦
        (m * ω ^ 2)⁻¹ • (massSpringElement m k ω hk : Matrix (Fin 2) (Fin 2) ℝ) -
          Matrix.of ![![0, 0], ![1, -(1 / k)]]) =O[Filter.atTop]
      (fun ω : ℝ ↦ (ω ^ 2)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (max |m⁻¹| |(m * k)⁻¹|) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun ω hω ↦ ?_⟩
  have hω_ne : ω ≠ 0 := (zero_lt_one.trans_le hω).ne'
  have hω2_nonneg : 0 ≤ (ω ^ 2)⁻¹ := by positivity
  have hC_nonneg : 0 ≤ max |m⁻¹| |(m * k)⁻¹| := le_trans (abs_nonneg _) (le_max_left _ _)
  rw [Real.norm_of_nonneg hω2_nonneg]
  refine (Matrix.norm_le_iff (mul_nonneg hC_nonneg hω2_nonneg)).mpr ?_
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
    massSpringElement_apply_zero_zero, massSpringElement_apply_zero_one,
    massSpringElement_apply_one_zero, massSpringElement_apply_one_one, Real.norm_eq_abs]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have heq : (m * ω ^ 2)⁻¹ * 1 - 0 = m⁻¹ * (ω ^ 2)⁻¹ := by field_simp [hm, hω_ne]; ring
    rw [heq, abs_mul, abs_of_nonneg hω2_nonneg]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hω2_nonneg
  · have heq : (m * ω ^ 2)⁻¹ * -(1 / k) - 0 = -((m * k)⁻¹ * (ω ^ 2)⁻¹) := by
      field_simp [hm, hk, hω_ne]; ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg hω2_nonneg]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hω2_nonneg
  · have heq : (m * ω ^ 2)⁻¹ * (m * ω ^ 2) - 1 = 0 := by
      rw [inv_mul_cancel₀ (mul_ne_zero hm (pow_ne_zero 2 hω_ne)), sub_self]
    rw [heq, abs_zero]
    exact mul_nonneg hC_nonneg hω2_nonneg
  · have heq : (m * ω ^ 2)⁻¹ * (1 - m * ω ^ 2 / k) - -(1 / k) = m⁻¹ * (ω ^ 2)⁻¹ := by
      field_simp [hm, hk, hω_ne]
      ring
    rw [heq, abs_mul, abs_of_nonneg hω2_nonneg]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hω2_nonneg

end HighFreqAsymptotics

/-! ### 4. Uniform High-Frequency Super Band Gap -/

section HighFreqSuperBandGap

private def HighFreqInv (W kMax : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  P 0 0 < 0 ∧
  0 < P 0 1 ∧
  P 1 0 < 0 ∧
  0 < P 1 1 ∧
  P.det = 1 ∧
  11 ≤ P 1 1 ∧
  P 0 1 * W ≤ 2 * P 1 1 ∧
  (-P 1 0) / P 1 1 ≤ 3 * kMax - kMax / P 1 1

private lemma highFreqInv_negMassSpring {W kMax m k ω : ℝ}
    (hkMax : 0 < kMax) (hk : 0 < k) (hk_le : k ≤ kMax)
    (hW_le : W ≤ m * ω ^ 2) (h12 : 12 * kMax ≤ W) :
    HighFreqInv W kMax (-(massSpringElement m k ω hk.ne' : Matrix (Fin 2) (Fin 2) ℝ)) := by
  set M : ℝ := m * ω ^ 2
  have h12k : 12 * k ≤ M := by linarith only [h12, hk_le, hW_le]
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) h12k
  have hdiv12 : 12 ≤ M / k := (le_div_iff₀ hk).mpr h12k
  have hd_ge : 11 ≤ M / k - 1 := by linarith only [hdiv12]
  have hd_pos : 0 < M / k - 1 := by linarith only [hd_ge]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [hk]
  · simp only [Matrix.neg_apply, massSpringElement_apply_one_zero]
    change -M < 0
    linarith only [hM_pos]
  · simp only [Matrix.neg_apply, massSpringElement_apply_one_one, neg_sub]
    exact hd_pos
  · rw [Matrix.det_neg, Fintype.card_fin, Matrix.SpecialLinearGroup.det_coe]
    norm_num
  · simp only [Matrix.neg_apply, massSpringElement_apply_one_one, neg_sub]
    exact hd_ge
  · simp only [Matrix.neg_apply, massSpringElement_apply_zero_one, neg_neg,
      massSpringElement_apply_one_one, neg_sub]
    have h1 : (1 / k) * W ≤ M / k := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hW_le hk.le
    linarith only [h1, hd_ge]
  · simp only [Matrix.neg_apply, massSpringElement_apply_one_zero, neg_neg,
      massSpringElement_apply_one_one, neg_sub]
    rw [le_sub_iff_add_le, ← add_div]
    refine (div_le_iff₀ hd_pos).mpr ?_
    have hk_div : M ≤ kMax * (M / k) := by
      calc
        M = k * (M / k) := by field_simp [hk.ne']
        _ ≤ kMax * (M / k) := mul_le_mul_of_nonneg_right hk_le (div_nonneg hM_pos.le hk.le)
    have h2 : 4 * kMax ≤ 2 * kMax * (M / k) := by nlinarith only [hkMax, hdiv12]
    change M + kMax ≤ 3 * kMax * (M / k - 1)
    linarith only [hk_div, h2, hkMax]

private lemma highFreqInv_mul_left {W kMax m k ω : ℝ}
    (hkMax : 0 < kMax) (hk : 0 < k) (hk_le : k ≤ kMax)
    (hW_le : W ≤ m * ω ^ 2) (h12 : 12 * kMax ≤ W) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : HighFreqInv W kMax P) :
    HighFreqInv W kMax
      (-(massSpringElement m k ω hk.ne' : Matrix (Fin 2) (Fin 2) ℝ) * P) := by
  rcases hP with ⟨ha_neg, hb_pos, hc_neg, hd_pos, hdetP, hd11, hbW, hc_div⟩
  set M : ℝ := m * ω ^ 2
  set a : ℝ := P 0 0
  set b : ℝ := P 0 1
  set c : ℝ := P 1 0
  set d : ℝ := P 1 1
  set S : Matrix (Fin 2) (Fin 2) ℝ := -(massSpringElement m k ω hk.ne' : Matrix (Fin 2) (Fin 2) ℝ)
  set Q : Matrix (Fin 2) (Fin 2) ℝ := S * P
  have h12kMax : 12 * kMax ≤ M := h12.trans hW_le
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) h12kMax
  have h12k : 12 * k ≤ M := by linarith only [h12kMax, hk_le]
  have hQ00 : Q 0 0 = -a + c / k := by
    simp only [Q, S, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.neg_apply,
      massSpringElement_apply_zero_zero, massSpringElement_apply_zero_one, neg_neg]
    ring
  have hQ01 : Q 0 1 = -b + d / k := by
    simp only [Q, S, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.neg_apply,
      massSpringElement_apply_zero_zero, massSpringElement_apply_zero_one, neg_neg]
    ring
  have hQ10 : Q 1 0 = M * Q 0 0 - c := by
    simp only [Q, S, hQ00, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.neg_apply,
      massSpringElement_apply_one_zero, massSpringElement_apply_one_one, neg_sub]
    ring
  have hQ11 : Q 1 1 = M * Q 0 1 - d := by
    simp only [Q, S, hQ01, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.neg_apply,
      massSpringElement_apply_one_zero, massSpringElement_apply_one_one, neg_sub]
    ring
  have h6bkMax : 6 * kMax * b ≤ d := by
    have h12bk : 12 * kMax * b ≤ b * W := by nlinarith only [hb_pos, h12]
    linarith only [h12bk, hbW]
  have h6bk : 6 * k * b ≤ d := by nlinarith only [hk_le, hb_pos, h6bkMax]
  have h5d_le : 5 * d ≤ 6 * k * Q 0 1 := by
    have hmul : k * Q 0 1 = d - k * b := by rw [hQ01]; field_simp [hk.ne']; ring
    linarith only [hmul, h6bk]
  have hQ01_pos : 0 < Q 0 1 := by
    have hpos_prod : 0 < 6 * k * Q 0 1 := by linarith only [h5d_le, hd_pos]
    exact pos_of_mul_pos_right hpos_prod (by positivity)
  have h5d_le_max : 5 * d ≤ 6 * kMax * Q 0 1 := by
    calc
      5 * d ≤ 6 * k * Q 0 1 := h5d_le
      _ ≤ 6 * kMax * Q 0 1 := by gcongr
  have h10d_le : 10 * d ≤ M * Q 0 1 := by
    have hmul : 12 * kMax * Q 0 1 ≤ M * Q 0 1 := mul_le_mul_of_nonneg_right h12kMax hQ01_pos.le
    linarith only [h5d_le_max, hmul]
  have hQ11_ge_9d : 9 * d ≤ Q 1 1 := by linarith only [hQ11, h10d_le]
  have hQ11_ge11 : 11 ≤ Q 1 1 := by linarith only [hQ11_ge_9d, hd11]
  have hQ11_pos : 0 < Q 1 1 := by linarith only [hQ11_ge11]
  have hdetP_eq : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two, a, b, c, d] using hdetP
  have hQ00_neg : Q 0 0 < 0 := by
    have hbk_lt_d : b * k < d := by nlinarith only [h6bk, hd_pos]
    have hid : b * k * Q 0 0 = -(1 + (-a) * (d - b * k)) := by
      rw [hQ00]
      field_simp [hk.ne']
      linear_combination -hdetP_eq
    have hpos_rhs : 0 < 1 + (-a) * (d - b * k) := by nlinarith only [ha_neg, hbk_lt_d]
    have hprod_neg : b * k * Q 0 0 < 0 := by linarith only [hid, hpos_rhs]
    by_contra! hle
    have hnonneg : 0 ≤ b * k * Q 0 0 := mul_nonneg (mul_nonneg hb_pos.le hk.le) hle
    linarith only [hprod_neg, hnonneg]
  have hQ10_neg : Q 1 0 < 0 := by
    have h6ak_lt : 6 * k * (-a) < -c := by
      have hac : (-a) * d < (-c) * b := by linarith only [hdetP_eq]
      have h6_mul : 6 * k * ((-a) * d) < 6 * k * ((-c) * b) :=
        mul_lt_mul_of_pos_left hac (by positivity)
      have hcb_le : 6 * k * ((-c) * b) ≤ (-c) * d := by
        have h1 : 6 * k * ((-c) * b) = (-c) * (6 * k * b) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left h6bk (by linarith only [hc_neg])
      have hd_mul : 6 * k * (-a) * d < (-c) * d := by linarith only [h6_mul, hcb_le]
      nlinarith only [hd_pos, hd_mul]
    have hid : 6 * k * (-Q 1 0) = 6 * (M - k) * (-c) - 6 * M * k * (-a) := by
      rw [hQ10, hQ00]
      field_simp [hk.ne']
      ring
    have h6Mka : 6 * M * k * (-a) < M * (-c) := by
      have h1 : M * (6 * k * (-a)) < M * (-c) := mul_lt_mul_of_pos_left h6ak_lt hM_pos
      linarith only [h1]
    have hpos_prod : 0 < 6 * k * (-Q 1 0) := by
      have h5Mk : 0 < 5 * M - 6 * k := by linarith only [h12k, hk]
      nlinarith only [hid, h6Mka, h5Mk, hc_neg]
    have hneg_pos : 0 < -Q 1 0 := pos_of_mul_pos_right hpos_prod (by positivity)
    linarith only [hneg_pos]
  have hdetQ : Q.det = 1 := by
    rw [show Q = S * P from rfl, Matrix.det_mul, hdetP, mul_one]
    rw [show S = -(massSpringElement m k ω hk.ne' : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      Matrix.det_neg, Fintype.card_fin, Matrix.SpecialLinearGroup.det_coe]
    norm_num
  have hQW : Q 0 1 * W ≤ 2 * Q 1 1 := by
    have h1 : Q 0 1 * W ≤ Q 0 1 * M := mul_le_mul_of_nonneg_left hW_le hQ01_pos.le
    have h2 : 9 * (M * Q 0 1) ≤ 10 * Q 1 1 := by linarith only [hQ11, h10d_le]
    linarith only [h1, h2, hQ11_pos]
  have hQc_div : (-Q 1 0) / Q 1 1 ≤ 3 * kMax - kMax / Q 1 1 := by
    rw [le_sub_iff_add_le, ← add_div]
    refine (div_le_iff₀ hQ11_pos).mpr ?_
    have hc_le : -c ≤ 3 * kMax * d - kMax := by
      have hc' : (-c) / d + kMax / d ≤ 3 * kMax := le_sub_iff_add_le.mp hc_div
      rw [← add_div] at hc'
      linarith only [(div_le_iff₀ hd_pos).mp hc']
    have hid0 :
        d * (3 * kMax * Q 1 1 - kMax - (-Q 1 0)) =
          (3 * kMax * d + c) * Q 1 1 - M * (a * d - b * c) - kMax * d := by
      rw [hQ11, hQ10, hQ01, hQ00]
      field_simp [hk.ne']
      ring
    rw [hdetP_eq, mul_one] at hid0
    have hstep1 :
        kMax * Q 1 1 - M - kMax * d ≤ (3 * kMax * d + c) * Q 1 1 - M - kMax * d := by
      have hkMax_le : kMax ≤ 3 * kMax * d + c := by linarith only [hc_le]
      exact sub_le_sub_right (sub_le_sub_right
        (mul_le_mul_of_nonneg_right hkMax_le hQ11_pos.le) _) _
    have hstep2 : kMax * Q 1 1 - M - kMax * d = M * (kMax * Q 0 1 - 1) - 2 * kMax * d := by
      rw [hQ11]; ring
    have hstep3 : 0 < 6 * (M * (kMax * Q 0 1 - 1) - 2 * kMax * d) := by
      have h6M : 6 * M ≤ M * d := by nlinarith only [hM_pos, hd11]
      have h5Md : 5 * (M * d) ≤ 6 * M * (kMax * Q 0 1) := by nlinarith only [hM_pos, h5d_le_max]
      have h4M : 3 * (M * d) ≤ 4 * (M * d) - 12 * kMax * d := by nlinarith only [h12kMax, hd_pos]
      have hMd_pos : 0 < 3 * (M * d) := by positivity
      linarith only [h6M, h5Md, h4M, hMd_pos]
    have hd_mul_pos : 0 < d * (3 * kMax * Q 1 1 - kMax - (-Q 1 0)) := by
      linarith only [hid0, hstep1, hstep2, hstep3]
    have hdiff_pos : 0 < 3 * kMax * Q 1 1 - kMax - (-Q 1 0) :=
      pos_of_mul_pos_right hd_mul_pos hd_pos.le
    linarith only [hdiff_pos]
  exact ⟨hQ00_neg, hQ01_pos, hQ10_neg, hQ11_pos, hdetQ, hQ11_ge11, hQW, hQc_div⟩

private lemma highFreqInv_trace_gt {W kMax : ℝ} (hkMax : 0 < kMax) (h12 : 12 * kMax ≤ W)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : HighFreqInv W kMax P) :
    11 / 2 < |P.trace| := by
  rcases hP with ⟨_, hb_pos, _, hd_pos, hdetP, hd11, hbW, hc_div⟩
  set a : ℝ := P 0 0
  set b : ℝ := P 0 1
  set c : ℝ := P 1 0
  set d : ℝ := P 1 1
  have hdetP_eq : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two, a, b, c, d] using hdetP
  have h6bkMax : 6 * kMax * b ≤ d := by
    have h12bk : 12 * kMax * b ≤ b * W := by nlinarith only [hb_pos, h12]
    linarith only [h12bk, hbW]
  have hc_lt : -c < 3 * kMax * d := by
    have hc' : (-c) / d + kMax / d ≤ 3 * kMax := le_sub_iff_add_le.mp hc_div
    rw [← add_div] at hc'
    have hc_le := (div_le_iff₀ hd_pos).mp hc'
    linarith only [hc_le, hkMax]
  have had_lt : (-a) * d < (-c) * b := by linarith only [hdetP_eq]
  have h2ad_lt : 2 * (-a) * d < d * d := by
    have h1 : 2 * (-a) * d < 2 * (-c) * b := by linarith only [had_lt]
    have h2 : 2 * (-c) * b < 2 * (3 * kMax * d) * b := by nlinarith only [hb_pos, hc_lt]
    have h3 : 2 * (3 * kMax * d) * b = (6 * kMax * b) * d := by ring
    have h4 : (6 * kMax * b) * d ≤ d * d := mul_le_mul_of_nonneg_right h6bkMax hd_pos.le
    linarith only [h1, h2, h3, h4]
  have h2a_lt_d : 2 * (-a) < d := by nlinarith only [hd_pos, h2ad_lt]
  have htr_gt : 11 / 2 < P.trace := by
    rw [Matrix.trace_fin_two]
    change 11 / 2 < a + d
    linarith only [h2a_lt_d, hd11]
  exact lt_of_lt_of_le htr_gt (le_abs_self _)

private lemma coe_list_prod_sl2 (L : List SL(2, ℝ)) :
    ((L.prod : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (L.map fun T : SL(2, ℝ) ↦ (T : Matrix (Fin 2) (Fin 2) ℝ)).prod := by
  induction L with
  | nil => simp
  | cons T t ih => simp [Matrix.SpecialLinearGroup.coe_mul, ih]

private lemma neg_map_list_prod (L : List (Matrix (Fin 2) (Fin 2) ℝ)) :
    (L.map (- ·)).prod = (-1 : ℝ) ^ L.length • L.prod := by
  induction L with
  | nil => simp
  | cons A t ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, List.length_cons, ih, neg_mul,
      mul_smul_comm, pow_succ, mul_neg_one, neg_smul]

private lemma genFibWord_ne_nil_of_pos {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) (n : ℕ) :
    List.genFibWord m l n ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, List.length_genFibWord]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [Nat.genFib_add_two]
    have hle := Nat.add_le_add (Nat.mul_le_mul hm ih1) (Nat.mul_le_mul hl ih0)
    omega

private lemma highFreqInv_listProd {W kMax mA mB kA kB ω : ℝ}
    (hkMax : 0 < kMax) (hkA : 0 < kA) (hkB : 0 < kB)
    (hkA_le : kA ≤ kMax) (hkB_le : kB ≤ kMax)
    (hWA : W ≤ mA * ω ^ 2) (hWB : W ≤ mB * ω ^ 2) (h12 : 12 * kMax ≤ W)
    {w : List Bool} (hw : w ≠ []) :
    HighFreqInv W kMax
      (w.map fun b ↦
        -(if b then (massSpringElement mA kA ω hkA.ne' : Matrix (Fin 2) (Fin 2) ℝ)
          else (massSpringElement mB kB ω hkB.ne' : Matrix (Fin 2) (Fin 2) ℝ))).prod := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons b t ih =>
    by_cases ht : t = []
    · subst ht
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      cases b
      · exact highFreqInv_negMassSpring hkMax hkB hkB_le hWB h12
      · exact highFreqInv_negMassSpring hkMax hkA hkA_le hWA h12
    · rw [List.map_cons, List.prod_cons]
      have iht := ih ht
      cases b
      · exact highFreqInv_mul_left hkMax hkB hkB_le hWB h12 iht
      · exact highFreqInv_mul_left hkMax hkA hkA_le hWA h12 iht

/-- **Uniform high-frequency trace lower bound**: for any `1 ≤ m_fib`, `1 ≤ l_fib`, positive
masses `mA, mB` and stiffnesses `kA, kB`, and every `ω` with
`√(12 * max kA kB / min mA mB) ≤ ω`, every unit-cell trace satisfies `11 / 2 < |x_n(ω)|`. -/
theorem eleven_halves_lt_abs_massSpringTraceSeq {m_fib l_fib : ℕ}
    (hm : 1 ≤ m_fib) (hl : 1 ≤ l_fib) {mA mB kA kB ω : ℝ}
    (hmA : 0 < mA) (hmB : 0 < mB) (hkA : 0 < kA) (hkB : 0 < kB)
    (hω : Real.sqrt (12 * max kA kB / min mA mB) ≤ ω) (n : ℕ) :
    11 / 2 < |massSpringTraceSeq m_fib l_fib mA mB kA kB hkA.ne' hkB.ne' n ω| := by
  set mMin : ℝ := min mA mB
  set kMax : ℝ := max kA kB
  set W : ℝ := mMin * ω ^ 2
  have hmMin_pos : 0 < mMin := lt_min hmA hmB
  have hkMax_pos : 0 < kMax := lt_max_iff.mpr (Or.inl hkA)
  have hsq : 12 * kMax / mMin ≤ ω ^ 2 := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hω
    rw [← sq, Real.sq_sqrt (by positivity), ← sq] at h1
    exact h1
  have h12 : 12 * kMax ≤ W := by
    have hdiv := (div_le_iff₀ hmMin_pos).mp hsq
    simpa only [W, mul_comm (ω ^ 2) mMin] using hdiv
  have hWA : W ≤ mA * ω ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ω)
  have hWB : W ≤ mB * ω ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ω)
  have hne : (List.genFibWord m_fib l_fib n).reverse ≠ [] := by
    simpa only [ne_eq, List.reverse_eq_nil_iff] using genFibWord_ne_nil_of_pos hm hl n
  have hinv := highFreqInv_listProd hkMax_pos hkA hkB (le_max_left _ _) (le_max_right _ _)
    hWA hWB h12 hne
  have htr_neg := highFreqInv_trace_gt hkMax_pos h12 hinv
  let L : List (Matrix (Fin 2) (Fin 2) ℝ) :=
    (List.genFibWord m_fib l_fib n).reverse.map fun b ↦
      if b then (massSpringElement mA kA ω hkA.ne' : Matrix (Fin 2) (Fin 2) ℝ)
      else (massSpringElement mB kB ω hkB.ne' : Matrix (Fin 2) (Fin 2) ℝ)
  have hneg_eq :
      ((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
        -(if b then (massSpringElement mA kA ω hkA.ne' : Matrix (Fin 2) (Fin 2) ℝ)
          else (massSpringElement mB kB ω hkB.ne' : Matrix (Fin 2) (Fin 2) ℝ))).prod =
        (-1 : ℝ) ^ L.length • L.prod := by
    have hmap := neg_map_list_prod L
    simpa only [L, List.map_map, Function.comp_def] using hmap
  have hL_eq :
      L.prod =
        ((massSpringTransfer m_fib l_fib mA mB kA kB hkA.ne' hkB.ne' n ω : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [massSpringTransfer_def, transferCell_def, Matrix.SpecialLinearGroup.genFibTransfer_def,
      Matrix.SpecialLinearGroup.evalTransferWord_def, coe_list_prod_sl2]
    simp only [L, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun b _ ↦ ?_
    cases b <;> rfl
  rw [hneg_eq, hL_eq, Matrix.trace_smul, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul] at htr_neg
  rwa [massSpringTraceSeq_eq_trace_massSpringTransfer]

/-- **Main high-frequency super-band-gap theorem**: for any `1 ≤ m_fib`, `1 ≤ l_fib`, and
positive masses and stiffnesses `mA, mB, kA, kB`, there exists `ω_star > 0` such that every
`ω > ω_star` lies in `superBandGap (massSpringTraceSeq ...) 0`. -/
theorem massSpring_highFreq_superBandGap {m_fib l_fib : ℕ}
    (hm : 1 ≤ m_fib) (hl : 1 ≤ l_fib) {mA mB kA kB : ℝ}
    (hmA : 0 < mA) (hmB : 0 < mB) (hkA : 0 < kA) (hkB : 0 < kB) :
    ∃ ω_star : ℝ, 0 < ω_star ∧ ∀ ω : ℝ, ω_star < ω →
      ω ∈ superBandGap (massSpringTraceSeq m_fib l_fib mA mB kA kB hkA.ne' hkB.ne') 0 := by
  have hmMin_pos : 0 < min mA mB := lt_min hmA hmB
  have hkMax_pos : 0 < max kA kB := lt_max_iff.mpr (Or.inl hkA)
  refine ⟨Real.sqrt (12 * max kA kB / min mA mB), Real.sqrt_pos.mpr (by positivity),
    fun ω hω ↦ ?_⟩
  rw [mem_superBandGap_iff]
  intro n _
  exact lt_trans (by norm_num)
    (eleven_halves_lt_abs_massSpringTraceSeq hm hl hmA hmB hkA hkB hω.le n)

end HighFreqSuperBandGap

/-! ### 5. Erratum 4 Counterexamples and Figure 3 Witness -/

section ErrataAndWitnesses

/-- Counterexample on letter-count exponents: for `(m_fib, l_fib) = (1, 1)` at `n = 3`,
`List.genFibWord 1 1 3` has `2` copies of `true` and `1` copy of `false` (disagreeing with
`1 * F_1 = 1` and `1 * F_2 = 2`), and for `(m_fib, l_fib) = (2, 1)` at `n = 3`,
`2 * F_1 + 1 * F_2 = 5 ≠ 7 = F_3`. -/
theorem erratum_highfreqgaps_exponents :
    (List.genFibWord 1 1 3).count true = 2 ∧
    (List.genFibWord 1 1 3).count true ≠ 1 * Nat.genFib 1 1 1 ∧
    (List.genFibWord 1 1 3).count false = 1 ∧
    (List.genFibWord 1 1 3).count false ≠ 1 * Nat.genFib 1 1 2 ∧
    2 * Nat.genFib 2 1 1 + 1 * Nat.genFib 2 1 2 = 5 ∧
    Nat.genFib 2 1 3 = 7 ∧
    2 * Nat.genFib 2 1 1 + 1 * Nat.genFib 2 1 2 ≠ Nat.genFib 2 1 3 := by
  have hw : List.genFibWord 1 1 3 = [true, false, true] := by
    rw [genFibWord_three_eq]
    simp
  have h1 : Nat.genFib 1 1 1 = 1 := Nat.genFib_one 1 1
  have h2 : Nat.genFib 1 1 2 = 2 := by
    rw [Nat.genFib_add_two, Nat.genFib_one, Nat.genFib_zero]
  have h21_1 : Nat.genFib 2 1 1 = 1 := Nat.genFib_one 2 1
  have h21_2 : Nat.genFib 2 1 2 = 3 := by
    rw [Nat.genFib_add_two, Nat.genFib_one, Nat.genFib_zero]
  have h21_3 : Nat.genFib 2 1 3 = 7 := by
    rw [Nat.genFib_add_two, h21_2, h21_1]
  rw [hw, h1, h2, h21_1, h21_2, h21_3]
  decide

/-- Counterexample at `n = 0`: for `mA = mB = kA = kB = 1` and every `ω > 1`,
`|massSpringTraceSeq 1 1 1 1 1 1 ... 0 ω| = |2 - ω^2| < ω^2 =
(min 1 1 / max 1 1 * ω^2) ^ (Nat.genFib 1 1 0)`. -/
theorem erratum_highfreqgaps_lower_bound_n0 (ω : ℝ) (hω : 1 < ω) :
    |massSpringTraceSeq 1 1 1 1 1 1 one_ne_zero one_ne_zero 0 ω| <
      (min (1 : ℝ) 1 / max (1 : ℝ) 1 * ω ^ 2) ^ Nat.genFib 1 1 0 := by
  rw [massSpringTraceSeq_zero, Nat.genFib_zero]
  norm_num
  rw [abs_lt]
  constructor <;> nlinarith only [hω]

/-- Benchmark witness for `kA = 200`, `kB = 100`, `mA = 1`, `mB = 1`: the explicit
threshold satisfies `√(12 * max 200 100 / min 1 1) = √2400 < 49`, and `ω = 50` lies in the super
band gap `\mathcal{S}_0` for every generalised Fibonacci tiling `(m_fib, l_fib)` with
`1 ≤ m_fib` and `1 ≤ l_fib`. -/
theorem massSpring_fig3_witness {m_fib l_fib : ℕ} (hm : 1 ≤ m_fib) (hl : 1 ≤ l_fib) :
    Real.sqrt (12 * max (200 : ℝ) 100 / min (1 : ℝ) 1) < 49 ∧
      (50 : ℝ) ∈ superBandGap
        (massSpringTraceSeq m_fib l_fib 1 1 200 100 (by norm_num) (by norm_num)) 0 := by
  have hsqrt : Real.sqrt (12 * max (200 : ℝ) 100 / min (1 : ℝ) 1) < 49 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨hsqrt, ?_⟩
  rw [mem_superBandGap_iff]
  intro n _
  have hle : Real.sqrt (12 * max (200 : ℝ) 100 / min (1 : ℝ) 1) ≤ (50 : ℝ) :=
    hsqrt.le.trans (by norm_num)
  exact lt_trans (by norm_num)
    (eleven_halves_lt_abs_massSpringTraceSeq hm hl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hle n)

end ErrataAndWitnesses

end Papers.arxiv_2302_10063.MassSpring
