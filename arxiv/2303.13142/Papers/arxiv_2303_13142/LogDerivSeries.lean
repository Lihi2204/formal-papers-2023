module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, Yu. V.
   Trubnikov, "Hadamard and Vandermonde determinants and
   Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
   arXiv:2303.13142, https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, and
Yu. V. Trubnikov, "Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
arXiv:2303.13142 (v1), https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2303_13142/README.md.
-/

public import PaperLib.Analysis.Analytic.TaylorHadamard
public import Papers.arxiv_2303_13142.Vandermonde
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Polynomial Logarithmic Derivatives, Taylor/Laurent Expansions, and Hadamard Determinants

This module formalizes the foundational objects underlying the Bernoulli--Euler--Lagrange--Aitken
Hadamard-determinant root-finding framework for complex polynomials:
1. **Guarded ratio convergence** (`Papers.arxiv_2303_13142.HasRatioTendsto`): requires
   denominators to be eventually nonzero in addition to convergence of `k ↦ u k / v k`, guarding
   against totalized division by zero.
2. **Distinct nonzero root factorizations**
   (`Papers.arxiv_2303_13142.HasDistinctRootFactorization`): packages a polynomial `P : ℂ[X]`
   with nonzero constant term in distinct-root multiplicity form, together with canonical
   existence of a norm-ordered factorization
   (`Papers.arxiv_2303_13142.exists_hasDistinctRootFactorization_monotone_norm`).
3. **Logarithmic derivative and Taylor expansion at `0`** (`Papers.arxiv_2303_13142.logDeriv`,
   `Papers.arxiv_2303_13142.logDerivTaylorCoeff`): partial-fraction decomposition, analyticity
   at `0`, the closed-form root power sum `- ∑ j, m_j / z_j ^ (k + 1)`, convergence on the
   minimal-root disk, and coefficient uniqueness.
4. **Laurent expansion at `∞`** (`Papers.arxiv_2303_13142.logDerivAtInfChart`,
   `Papers.arxiv_2303_13142.logDerivLaurentCoeff`): inversion-chart analyticity at `0`, the
   Newton power sum `∑ j, m_j * z_j ^ k`, convergence outside the maximal-root disk, and
   coefficient uniqueness.
5. **Taylor and Laurent Hadamard determinants** (`Papers.arxiv_2303_13142.taylorHadamardDet`,
   `Papers.arxiv_2303_13142.laurentHadamardDet`): Hankel determinants built from the Taylor and
   Laurent coefficients of `P' / P`.

## Main declarations

* `Papers.arxiv_2303_13142.HasRatioTendsto`, `Papers.arxiv_2303_13142.hasRatioTendsto_def`,
  `Papers.arxiv_2303_13142.hasRatioTendsto_iff`,
  `Papers.arxiv_2303_13142.HasRatioTendsto.eventually_ne_zero`,
  `Papers.arxiv_2303_13142.HasRatioTendsto.tendsto`,
  `Papers.arxiv_2303_13142.HasRatioTendsto.unique`,
  `Papers.arxiv_2303_13142.HasRatioTendsto.const_mul`,
  `Papers.arxiv_2303_13142.hasRatioTendsto_const_mul_iff`.
* `Papers.arxiv_2303_13142.HasDistinctRootFactorization`,
  `Papers.arxiv_2303_13142.hasDistinctRootFactorization_def`,
  `Papers.arxiv_2303_13142.hasDistinctRootFactorization_iff`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.leadingCoeff_ne_zero`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.injective`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.root_ne_zero`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.norm_root_pos`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.mult_pos`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.eq_C_mul_prod`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.ne_zero`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.eval_eq_prod`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.eval_zero_ne_zero`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.eval_ne_zero_iff`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.natDegree_eq_sum`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.rootMultiplicity_eq`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.mem_rootSet_iff`,
  `Papers.arxiv_2303_13142.exists_hasDistinctRootFactorization_monotone_norm`.
* `Papers.arxiv_2303_13142.logDeriv`, `Papers.arxiv_2303_13142.logDeriv_def`,
  `Papers.arxiv_2303_13142.logDeriv_apply`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.logDeriv_eq_sum`,
  `Papers.arxiv_2303_13142.logDerivTaylorCoeff`,
  `Papers.arxiv_2303_13142.logDerivTaylorCoeff_def`,
  `Papers.arxiv_2303_13142.analyticAt_logDeriv_zero`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.logDerivTaylorCoeff_eq`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.hasSum_logDerivTaylorCoeff`,
  `Papers.arxiv_2303_13142.eq_logDerivTaylorCoeff_of_eventually_hasSum`,
  `Papers.arxiv_2303_13142.eq_logDerivTaylorCoeff_of_hasSum_ball`.
* `Papers.arxiv_2303_13142.logDerivAtInfChart`,
  `Papers.arxiv_2303_13142.logDerivAtInfChart_def`,
  `Papers.arxiv_2303_13142.logDerivAtInfChart_zero`,
  `Papers.arxiv_2303_13142.logDerivAtInfChart_of_ne_zero`,
  `Papers.arxiv_2303_13142.logDerivLaurentCoeff`,
  `Papers.arxiv_2303_13142.logDerivLaurentCoeff_def`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.analyticAt_logDerivAtInfChart_zero`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.logDerivLaurentCoeff_eq`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.hasSum_logDerivLaurentCoeff`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.hasSum_logDerivLaurentCoeff_of_pos`,
  `Papers.arxiv_2303_13142.HasDistinctRootFactorization.eq_logDerivLaurentCoeff_of_hasSum`.
* `Papers.arxiv_2303_13142.taylorHadamardDet`,
  `Papers.arxiv_2303_13142.taylorHadamardDet_def`,
  `Papers.arxiv_2303_13142.taylorHadamardDet_eq_det`,
  `Papers.arxiv_2303_13142.taylorHadamardDet_zero`,
  `Papers.arxiv_2303_13142.taylorHadamardDet_one`,
  `Papers.arxiv_2303_13142.laurentHadamardDet`,
  `Papers.arxiv_2303_13142.laurentHadamardDet_def`,
  `Papers.arxiv_2303_13142.laurentHadamardDet_eq_det`,
  `Papers.arxiv_2303_13142.laurentHadamardDet_zero`,
  `Papers.arxiv_2303_13142.laurentHadamardDet_one`.

## Source correspondence

* `main.tex` (`arXiv:2303.13142v1`):
  - `\eqref{e-1}`: `Papers.arxiv_2303_13142.HasDistinctRootFactorization`,
    `Papers.arxiv_2303_13142.exists_hasDistinctRootFactorization_monotone_norm`.
  - `\eqref{e-2}` and proof of `\ref{t-1}` (`c_k` formula):
    `Papers.arxiv_2303_13142.logDeriv`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.logDeriv_eq_sum`,
    `Papers.arxiv_2303_13142.logDerivTaylorCoeff`,
    `Papers.arxiv_2303_13142.analyticAt_logDeriv_zero`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.logDerivTaylorCoeff_eq`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.hasSum_logDerivTaylorCoeff`.
  - `\eqref{e-3}` and `H_{k,1} = c_k`: `Papers.arxiv_2303_13142.taylorHadamardDet`,
    `Papers.arxiv_2303_13142.taylorHadamardDet_eq_det`,
    `Papers.arxiv_2303_13142.taylorHadamardDet_one`.
  - `\eqref{e-9'}` and proof of `\ref{t-4}` (`b_k` formula):
    `Papers.arxiv_2303_13142.logDerivAtInfChart`,
    `Papers.arxiv_2303_13142.logDerivLaurentCoeff`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.analyticAt_logDerivAtInfChart_zero`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.logDerivLaurentCoeff_eq`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.hasSum_logDerivLaurentCoeff`,
    `Papers.arxiv_2303_13142.HasDistinctRootFactorization.hasSum_logDerivLaurentCoeff_of_pos`.
  - `\eqref{e-3'}` and `\mathbf{H}_{k,1} = b_k`:
    `Papers.arxiv_2303_13142.laurentHadamardDet`,
    `Papers.arxiv_2303_13142.laurentHadamardDet_eq_det`,
    `Papers.arxiv_2303_13142.laurentHadamardDet_one`.
  - Guarded sequence-ratio limits in `\ref{t-2}`, `\ref{t-3}`, `\ref{t-2'}`, `\ref{t-3'}`:
    `Papers.arxiv_2303_13142.HasRatioTendsto`.

## Formalization notes

None.
-/

public section

open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_13142

open Filter Polynomial

/-! ### 1. Guarded sequence-ratio convergence -/

/-- Guarded convergence of the ratio sequence `k ↦ u k / v k` to `L : ℂ`: the denominator `v k`
is eventually nonzero, and `k ↦ u k / v k` tends to `L` along `Filter.atTop`. -/
def HasRatioTendsto (u v : ℕ → ℂ) (L : ℂ) : Prop :=
  (∀ᶠ k in atTop, v k ≠ 0) ∧ Tendsto (fun k ↦ u k / v k) atTop (𝓝 L)

/-- Definitional unfolding of `Papers.arxiv_2303_13142.HasRatioTendsto`. -/
theorem hasRatioTendsto_def (u v : ℕ → ℂ) (L : ℂ) :
    HasRatioTendsto u v L =
      ((∀ᶠ k in atTop, v k ≠ 0) ∧ Tendsto (fun k ↦ u k / v k) atTop (𝓝 L)) := by rfl

/-- Characterization of `Papers.arxiv_2303_13142.HasRatioTendsto` as eventual nonvanishing of
the denominator and convergence of the pointwise quotient. -/
@[simp, grind =]
theorem hasRatioTendsto_iff (u v : ℕ → ℂ) (L : ℂ) :
    HasRatioTendsto u v L ↔
      (∀ᶠ k in atTop, v k ≠ 0) ∧ Tendsto (fun k ↦ u k / v k) atTop (𝓝 L) := Iff.rfl

/-- Extract eventual nonvanishing of the denominator from
`Papers.arxiv_2303_13142.HasRatioTendsto`. -/
theorem HasRatioTendsto.eventually_ne_zero {u v : ℕ → ℂ} {L : ℂ} (h : HasRatioTendsto u v L) :
    ∀ᶠ k in atTop, v k ≠ 0 := h.1

/-- Extract the quotient limit from `Papers.arxiv_2303_13142.HasRatioTendsto`. -/
theorem HasRatioTendsto.tendsto {u v : ℕ → ℂ} {L : ℂ} (h : HasRatioTendsto u v L) :
    Tendsto (fun k ↦ u k / v k) atTop (𝓝 L) := h.2

/-- Uniqueness of the guarded ratio limit in `ℂ`. -/
theorem HasRatioTendsto.unique {u v : ℕ → ℂ} {L₁ L₂ : ℂ} (h₁ : HasRatioTendsto u v L₁)
    (h₂ : HasRatioTendsto u v L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Scaling the numerator sequence by a constant `c : ℂ` scales the guarded ratio limit by `c`. -/
theorem HasRatioTendsto.const_mul {u v : ℕ → ℂ} {L : ℂ} (c : ℂ) (h : HasRatioTendsto u v L) :
    HasRatioTendsto (fun k ↦ c * u k) v (c * L) := by
  refine ⟨h.eventually_ne_zero, ?_⟩
  simpa only [mul_div_assoc] using tendsto_const_nhds.mul h.tendsto

/-- For a nonzero constant `c : ℂ`, scaling the numerator and limit by `c` preserves guarded ratio
convergence. -/
theorem hasRatioTendsto_const_mul_iff {u v : ℕ → ℂ} {L c : ℂ} (hc : c ≠ 0) :
    HasRatioTendsto (fun k ↦ c * u k) v (c * L) ↔ HasRatioTendsto u v L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul c⟩
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.const_mul c⁻¹

/-! ### 2. Distinct nonzero root factorization -/

/-- A complex polynomial `P : ℂ[X]` admits a distinct nonzero root factorization with roots
`z : Fin p → ℂ` and multiplicities `m : Fin p → ℕ` when `P` is nonzero, the `z j` are pairwise
distinct and nonzero, every `m j` is positive, and
`P = C P.leadingCoeff * ∏ j, (X - C (z j)) ^ m j`. -/
def HasDistinctRootFactorization (P : ℂ[X]) {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) : Prop :=
  P.leadingCoeff ≠ 0 ∧ Function.Injective z ∧ (∀ j, z j ≠ 0) ∧ (∀ j, 0 < m j) ∧
    P = C P.leadingCoeff * ∏ j : Fin p, (X - C (z j)) ^ m j

/-- Definitional equation for `Papers.arxiv_2303_13142.HasDistinctRootFactorization`. -/
theorem hasDistinctRootFactorization_def (P : ℂ[X]) {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) :
    HasDistinctRootFactorization P z m =
      (P.leadingCoeff ≠ 0 ∧ Function.Injective z ∧ (∀ j, z j ≠ 0) ∧ (∀ j, 0 < m j) ∧
        P = C P.leadingCoeff * ∏ j : Fin p, (X - C (z j)) ^ m j) := by rfl

/-- Characterization of `Papers.arxiv_2303_13142.HasDistinctRootFactorization`. -/
@[simp, grind =]
theorem hasDistinctRootFactorization_iff (P : ℂ[X]) {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) :
    HasDistinctRootFactorization P z m ↔
      P.leadingCoeff ≠ 0 ∧ Function.Injective z ∧ (∀ j, z j ≠ 0) ∧ (∀ j, 0 < m j) ∧
        P = C P.leadingCoeff * ∏ j : Fin p, (X - C (z j)) ^ m j := Iff.rfl

section FactorizationAPI

variable {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}

/-- A polynomial admitting a distinct nonzero root factorization has nonzero leading coefficient. -/
theorem HasDistinctRootFactorization.leadingCoeff_ne_zero
    (h : HasDistinctRootFactorization P z m) : P.leadingCoeff ≠ 0 := h.1

/-- The root tuple `z` in a distinct nonzero root factorization is injective. -/
theorem HasDistinctRootFactorization.injective (h : HasDistinctRootFactorization P z m) :
    Function.Injective z := h.2.1

/-- Every root `z j` in a distinct nonzero root factorization is nonzero. -/
theorem HasDistinctRootFactorization.root_ne_zero (h : HasDistinctRootFactorization P z m)
    (j : Fin p) : z j ≠ 0 := h.2.2.1 j

/-- Every root `z j` in a distinct nonzero root factorization has positive modulus. -/
theorem HasDistinctRootFactorization.norm_root_pos (h : HasDistinctRootFactorization P z m)
    (j : Fin p) : 0 < ‖z j‖ := norm_pos_iff.mpr (h.root_ne_zero j)

/-- Every multiplicity `m j` in a distinct nonzero root factorization is positive. -/
theorem HasDistinctRootFactorization.mult_pos (h : HasDistinctRootFactorization P z m)
    (j : Fin p) : 0 < m j := h.2.2.2.1 j

/-- Product formula for `P` from `Papers.arxiv_2303_13142.HasDistinctRootFactorization`. -/
theorem HasDistinctRootFactorization.eq_C_mul_prod (h : HasDistinctRootFactorization P z m) :
    P = C P.leadingCoeff * ∏ j : Fin p, (X - C (z j)) ^ m j := h.2.2.2.2

/-- A polynomial admitting a distinct nonzero root factorization is nonzero. -/
theorem HasDistinctRootFactorization.ne_zero (h : HasDistinctRootFactorization P z m) :
    P ≠ 0 := fun h0 ↦ h.leadingCoeff_ne_zero (by simp [h0])

/-- Pointwise evaluation formula for `P` from
`Papers.arxiv_2303_13142.HasDistinctRootFactorization`. -/
theorem HasDistinctRootFactorization.eval_eq_prod (h : HasDistinctRootFactorization P z m)
    (w : ℂ) : P.eval w = P.leadingCoeff * ∏ j : Fin p, (w - z j) ^ m j := by
  conv_lhs => rw [h.eq_C_mul_prod]; simp [eval_prod]

/-- A polynomial admitting a distinct nonzero root factorization does not vanish at `0`. -/
theorem HasDistinctRootFactorization.eval_zero_ne_zero (h : HasDistinctRootFactorization P z m) :
    P.eval 0 ≠ 0 := by
  rw [h.eval_eq_prod]
  refine mul_ne_zero h.leadingCoeff_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  exact pow_ne_zero _ (sub_ne_zero.mpr (h.root_ne_zero j).symm)

/-- Pointwise nonvanishing of `P` is equivalent to avoiding all distinct roots `z j`. -/
theorem HasDistinctRootFactorization.eval_ne_zero_iff (h : HasDistinctRootFactorization P z m)
    (w : ℂ) : P.eval w ≠ 0 ↔ ∀ j : Fin p, w ≠ z j := by
  rw [h.eval_eq_prod, mul_ne_zero_iff, and_iff_right h.leadingCoeff_ne_zero,
    Finset.prod_ne_zero_iff]
  refine ⟨fun hw j ↦ ?_, fun hw j _ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hw j))⟩
  exact sub_ne_zero.mp (pow_ne_zero_iff (h.mult_pos j).ne' |>.mp (hw j (Finset.mem_univ j)))

private theorem HasDistinctRootFactorization.roots_eq (h : HasDistinctRootFactorization P z m) :
    P.roots = (Finset.univ : Finset (Fin p)).val.bind fun j ↦ m j • ({z j} : Multiset ℂ) := by
  have hprod_ne : (∏ j : Fin p, (X - C (z j)) ^ m j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero (z j))
  conv_lhs => rw [h.eq_C_mul_prod]
  rw [roots_C_mul _ h.leadingCoeff_ne_zero, roots_prod _ _ hprod_ne]
  simp_rw [roots_pow, roots_X_sub_C]

/-- The degree `P.natDegree` equals the sum of multiplicities `∑ j, m j`. -/
theorem HasDistinctRootFactorization.natDegree_eq_sum (h : HasDistinctRootFactorization P z m) :
    P.natDegree = ∑ j : Fin p, m j := by
  rw [(IsAlgClosed.splits P).natDegree_eq_card_roots, h.roots_eq, Multiset.card_bind]
  simp [Finset.sum_eq_multiset_sum]

/-- The multiplicity of `z j` as a root of `P` equals `m j`. -/
theorem HasDistinctRootFactorization.rootMultiplicity_eq (h : HasDistinctRootFactorization P z m)
    (j : Fin p) : P.rootMultiplicity (z j) = m j := by
  classical
  rw [← P.count_roots, h.roots_eq, Multiset.count_bind]
  have hsum : ((Finset.univ : Finset (Fin p)).val.map fun i ↦
      Multiset.count (z j) (m i • ({z i} : Multiset ℂ))).sum =
      ∑ i : Fin p, if i = j then m i else 0 := by
    rw [← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Multiset.count_nsmul, Multiset.count_singleton]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : z j ≠ z i := fun heq ↦ hij (h.injective heq.symm)
      simp [hij, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- The root set of `P` in `ℂ` consists precisely of the entries `z j`. -/
theorem HasDistinctRootFactorization.mem_rootSet_iff (h : HasDistinctRootFactorization P z m)
    (w : ℂ) : w ∈ P.rootSet ℂ ↔ ∃ j : Fin p, z j = w := by
  rw [mem_rootSet_of_ne h.ne_zero, coe_aeval_eq_eval, ← not_iff_not]
  push Not
  simpa [eq_comm] using h.eval_ne_zero_iff w

end FactorizationAPI

/-- Every complex polynomial `P : ℂ[X]` not vanishing at `0` admits a distinct nonzero root
factorization whose root norms `j ↦ ‖z j‖` are monotonically nondecreasing. -/
theorem exists_hasDistinctRootFactorization_monotone_norm {P : ℂ[X]} (hP0 : P.eval 0 ≠ 0) :
    ∃ (p : ℕ) (z : Fin p → ℂ) (m : Fin p → ℕ),
      HasDistinctRootFactorization P z m ∧ Monotone (fun j ↦ ‖z j‖) := by
  classical
  have hP_ne : P ≠ 0 := fun h0 ↦ hP0 (by simp [h0])
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
  set S : Finset ℂ := P.roots.toFinset
  let e : Fin S.card ≃ S := S.equivFin.symm
  let raw : Fin S.card → ℂ := fun i ↦ (e i).1
  let σ : Equiv.Perm (Fin S.card) := Tuple.sort (fun i ↦ ‖raw i‖)
  let z : Fin S.card → ℂ := raw ∘ σ
  let m : Fin S.card → ℕ := fun j ↦ P.rootMultiplicity (z j)
  refine ⟨S.card, z, m, ⟨hlead, ?_, ?_, ?_, ?_⟩, Tuple.monotone_sort (fun i ↦ ‖raw i‖)⟩
  · exact Subtype.coe_injective.comp (e.injective.comp σ.injective)
  · intro j hzj0
    have hzmem : z j ∈ P.roots := Multiset.mem_toFinset.mp (e (σ j)).2
    have hev : P.eval (z j) = 0 := (mem_roots hP_ne).mp hzmem
    rw [hzj0] at hev; exact hP0 hev
  · intro j
    have hzmem : z j ∈ P.roots := Multiset.mem_toFinset.mp (e (σ j)).2
    dsimp only [m]; rw [← P.count_roots]
    exact Multiset.count_pos.mpr hzmem
  · conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    congr 1
    have hmult : (P.roots.map fun a ↦ X - C a).prod =
        ∏ a ∈ S, (X - C a) ^ P.rootMultiplicity a := by
      simp only [S, ← P.count_roots, Finset.prod_multiset_map_count]
    rw [hmult]
    refine (Finset.prod_bij (fun j _ ↦ z j) (fun j _ ↦ (e (σ j)).2)
      (fun j₁ _ j₂ _ h12 ↦ σ.injective (e.injective (Subtype.ext h12)))
      (fun a ha ↦ ⟨σ.symm (e.symm ⟨a, ha⟩), Finset.mem_univ _, by simp [z, raw]⟩)
      fun j _ ↦ rfl).symm

/-! ### 3. Logarithmic derivative and Taylor series at `0` -/

/-- The logarithmic derivative `w ↦ P'(w) / P(w)` of a complex polynomial `P : ℂ[X]`. -/
noncomputable def logDeriv (P : ℂ[X]) (w : ℂ) : ℂ :=
  P.derivative.eval w / P.eval w

/-- Definitional equation for `Papers.arxiv_2303_13142.logDeriv`. -/
theorem logDeriv_def (P : ℂ[X]) :
    logDeriv P = fun w ↦ P.derivative.eval w / P.eval w := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_13142.logDeriv`. -/
@[simp, grind =]
theorem logDeriv_apply (P : ℂ[X]) (w : ℂ) :
    logDeriv P w = P.derivative.eval w / P.eval w := by rfl

/-- Partial-fraction expansion of `logDeriv P w` away from the roots of `P`. -/
theorem HasDistinctRootFactorization.logDeriv_eq_sum {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) {w : ℂ} (hw : ∀ j, w ≠ z j) :
    logDeriv P w = ∑ j : Fin p, (m j : ℂ) / (w - z j) := by
  have hPw : P.eval w ≠ 0 := (h.eval_ne_zero_iff w).mpr hw
  rw [logDeriv_apply, (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hPw, h.roots_eq,
    Multiset.map_bind, Multiset.sum_bind, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, div_eq_mul_inv]

/-- The `k`-th Taylor coefficient at `0` of the logarithmic derivative `logDeriv P`. -/
noncomputable def logDerivTaylorCoeff (P : ℂ[X]) (k : ℕ) : ℂ :=
  PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv P) 0)

/-- Definitional equation for `Papers.arxiv_2303_13142.logDerivTaylorCoeff`. -/
theorem logDerivTaylorCoeff_def (P : ℂ[X]) (k : ℕ) :
    logDerivTaylorCoeff P k = PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv P) 0) := by rfl

/-- If `P.eval 0 ≠ 0`, then `logDeriv P` is analytic at `0`. -/
theorem analyticAt_logDeriv_zero {P : ℂ[X]} (hP0 : P.eval 0 ≠ 0) :
    AnalyticAt ℂ (logDeriv P) 0 := by
  rw [logDeriv_def]
  exact (AnalyticOnNhd.eval_polynomial P.derivative 0 (Set.mem_univ 0)).div
    (AnalyticOnNhd.eval_polynomial P 0 (Set.mem_univ 0)) hP0

private theorem hasSum_pole_taylor {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (m₀ : ℕ) {w : ℂ}
    (hw : ‖w‖ < ‖z₀‖) :
    HasSum (fun k : ℕ ↦ (-(m₀ : ℂ) / z₀ ^ (k + 1)) * w ^ k) ((m₀ : ℂ) / (w - z₀)) := by
  have hnorm : ‖w / z₀‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hz₀)]; exact hw
  have hgeom : HasSum (fun k : ℕ ↦ (-(m₀ : ℂ) / z₀) * (w / z₀) ^ k)
      ((-(m₀ : ℂ) / z₀) * (1 - w / z₀)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hnorm).mul_left (-(m₀ : ℂ) / z₀)
  have hterm : (fun k : ℕ ↦ (-(m₀ : ℂ) / z₀) * (w / z₀) ^ k) =
      fun k : ℕ ↦ (-(m₀ : ℂ) / z₀ ^ (k + 1)) * w ^ k := by
    ext k; rw [div_pow, pow_succ']; ring
  have hval : (-(m₀ : ℂ) / z₀) * (1 - w / z₀)⁻¹ = (m₀ : ℂ) / (w - z₀) := by
    have hwz : w - z₀ ≠ 0 := sub_ne_zero.mpr (fun heq ↦ by rw [heq] at hw; exact lt_irrefl _ hw)
    have hzw : z₀ - w ≠ 0 := sub_ne_zero.mpr (fun heq ↦ by rw [heq] at hw; exact lt_irrefl _ hw)
    field_simp [hz₀, hwz, hzw]; ring
  rwa [hterm, hval] at hgeom

private theorem le_radius_of_hasSum_point {c : ℕ → ℂ} {ρ : ℝ≥0} {s : ℂ}
    (hs : HasSum (fun k : ℕ ↦ c k * (ρ : ℂ) ^ k) s) :
    (ρ : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  have h0 := hs.summable.tendsto_atTop_zero.norm
  simp_rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg,
    norm_zero] at h0
  have hten : Filter.Tendsto
      (fun k ↦ ‖(FormalMultilinearSeries.ofScalars ℂ c) k‖ * (ρ : ℝ) ^ k)
      Filter.atTop (𝓝 0) := by
    simpa only [FormalMultilinearSeries.ofScalars_norm] using h0
  exact (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto hten

private theorem le_radius_of_hasSum_eball {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hsum : ∀ {w : ℂ}, w ∈ Metric.eball (0 : ℂ) r →
      HasSum (fun k : ℕ ↦ (FormalMultilinearSeries.ofScalars ℂ c) k fun _ ↦ w) (f (0 + w))) :
    r ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
  have hwmem : (r' : ℂ) ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    have hnn : ‖(r' : ℂ)‖₊ = r' := NNReal.eq (by simp)
    simpa [hnn] using hr'
  have hs := hsum hwmem
  simp_rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
  exact le_radius_of_hasSum_point hs

private theorem hasFPowerSeriesOnBall_logDeriv_zero {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) :
    ∃ r : ℝ≥0∞, 0 < r ∧ (∀ w : ℂ, w ∈ Metric.eball (0 : ℂ) r → ∀ j : Fin p, ‖w‖ < ‖z j‖) ∧
      HasFPowerSeriesOnBall (logDeriv P)
        (FormalMultilinearSeries.ofScalars ℂ
          fun k : ℕ ↦ - ∑ j : Fin p, (m j : ℂ) / (z j) ^ (k + 1)) 0 r := by
  let c : ℕ → ℂ := fun k ↦ - ∑ j : Fin p, (m j : ℂ) / (z j) ^ (k + 1)
  let r : ℝ≥0∞ := (Finset.univ : Finset (Fin p)).inf fun j ↦ (‖z j‖₊ : ℝ≥0∞)
  have hr_pos : 0 < r := (Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun j _ ↦ by
    exact_mod_cast h.norm_root_pos j
  have hmem_lt : ∀ w : ℂ, w ∈ Metric.eball (0 : ℂ) r → ∀ j : Fin p, ‖w‖ < ‖z j‖ := by
    intro w hw j
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hw
    have hwj : (‖w‖₊ : ℝ≥0∞) < (‖z j‖₊ : ℝ≥0∞) :=
      lt_of_lt_of_le hw (Finset.inf_le (Finset.mem_univ j))
    exact_mod_cast hwj
  have hsum : ∀ {w : ℂ}, w ∈ Metric.eball (0 : ℂ) r →
      HasSum (fun k : ℕ ↦ (FormalMultilinearSeries.ofScalars ℂ c) k fun _ ↦ w)
        (logDeriv P (0 + w)) := by
    intro w hw
    have hw_lt : ∀ j : Fin p, ‖w‖ < ‖z j‖ := hmem_lt w hw
    have hw_ne : ∀ j : Fin p, w ≠ z j := fun j heq ↦ by
      have := hw_lt j; rw [heq] at this; exact lt_irrefl _ this
    have hsum_j := hasSum_sum (s := (Finset.univ : Finset (Fin p))) fun j _ ↦
      hasSum_pole_taylor (h.root_ne_zero j) (m j) (hw_lt j)
    rw [zero_add, h.logDeriv_eq_sum hw_ne]
    convert hsum_j using 1
    ext k; simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c,
      ← Finset.sum_neg_distrib, Finset.sum_mul, neg_div]
  exact ⟨r, hr_pos, hmem_lt, ⟨le_radius_of_hasSum_eball hsum, hr_pos, hsum⟩⟩

/-- Closed-form expression for the `k`-th Taylor coefficient of `logDeriv P` at `0` as a power
sum of reciprocals of the distinct roots of `P`. -/
theorem HasDistinctRootFactorization.logDerivTaylorCoeff_eq {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ) :
    logDerivTaylorCoeff P k = - ∑ j : Fin p, (m j : ℂ) / (z j) ^ (k + 1) := by
  obtain ⟨_, _, _, hball⟩ := hasFPowerSeriesOnBall_logDeriv_zero h
  rw [logDerivTaylorCoeff_def, hball.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]

/-- Convergent Taylor series expansion of `logDeriv P` on the open disk around `0` avoiding all
roots `z j`. -/
theorem HasDistinctRootFactorization.hasSum_logDerivTaylorCoeff {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) {w : ℂ}
    (hw : ∀ j : Fin p, ‖w‖ < ‖z j‖) :
    HasSum (fun k : ℕ ↦ logDerivTaylorCoeff P k * w ^ k) (logDeriv P w) := by
  have hw_ne : ∀ j : Fin p, w ≠ z j := fun j heq ↦ by
    have := hw j; rw [heq] at this; exact lt_irrefl _ this
  have hsum_j := hasSum_sum (s := (Finset.univ : Finset (Fin p))) fun j _ ↦
    hasSum_pole_taylor (h.root_ne_zero j) (m j) (hw j)
  rw [h.logDeriv_eq_sum hw_ne]
  convert hsum_j using 1
  ext k; rw [h.logDerivTaylorCoeff_eq k, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [neg_div]

/-- Uniqueness of Taylor coefficients of `logDeriv P` at `0`: any sequence `c` whose power series
sums to `logDeriv P` on a neighborhood of `0` equals `logDerivTaylorCoeff P`. -/
theorem eq_logDerivTaylorCoeff_of_eventually_hasSum {P : ℂ[X]} {c : ℕ → ℂ}
    (hc : ∀ᶠ w in 𝓝 (0 : ℂ), HasSum (fun k : ℕ ↦ c k * w ^ k) (logDeriv P w)) :
    c = logDerivTaylorCoeff P := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hc
  let ρ : NNReal := ⟨r / 2, by positivity⟩
  have hρ_pos : (0 : ℝ) < ρ := half_pos hr_pos
  have hρ_lt : (ρ : ℝ) < r := half_lt_self hr_pos
  have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
    exact hρ_lt
  have hrad : (ρ : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius :=
    le_radius_of_hasSum_point (hr_ball (ρ : ℂ) hρ_mem)
  have hball :
      HasFPowerSeriesOnBall (logDeriv P) (FormalMultilinearSeries.ofScalars ℂ c) 0 ρ := by
    refine ⟨hrad, by exact_mod_cast hρ_pos, fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    have hy_mem : y ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hy_lt : ‖y‖ < (ρ : ℝ) := by exact_mod_cast hy
      exact hy_lt.trans hρ_lt
    simp_rw [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact hr_ball y hy_mem
  ext k; rw [logDerivTaylorCoeff_def, hball.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]

/-- Uniqueness of Taylor coefficients of `logDeriv P` on an open ball `Metric.ball 0 r` with
`0 < r`. -/
theorem eq_logDerivTaylorCoeff_of_hasSum_ball {P : ℂ[X]} {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ w ∈ Metric.ball (0 : ℂ) r, HasSum (fun k : ℕ ↦ c k * w ^ k) (logDeriv P w)) :
    c = logDerivTaylorCoeff P :=
  eq_logDerivTaylorCoeff_of_eventually_hasSum <|
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) hc

/-! ### 4. Laurent series expansion at `∞` -/

/-- Inversion-chart function at `∞` for `logDeriv P`: `w ↦ w⁻¹ * logDeriv P w⁻¹` for `w ≠ 0`,
extended continuously by `P.natDegree` at `w = 0`. -/
noncomputable def logDerivAtInfChart (P : ℂ[X]) (w : ℂ) : ℂ :=
  if w = 0 then (P.natDegree : ℂ) else w⁻¹ * logDeriv P w⁻¹

/-- Definitional equation for `Papers.arxiv_2303_13142.logDerivAtInfChart`. -/
theorem logDerivAtInfChart_def (P : ℂ[X]) (w : ℂ) :
    logDerivAtInfChart P w =
      if w = 0 then (P.natDegree : ℂ) else w⁻¹ * logDeriv P w⁻¹ := by rfl

/-- Evaluation of `Papers.arxiv_2303_13142.logDerivAtInfChart` at `0`. -/
@[simp, grind =]
theorem logDerivAtInfChart_zero (P : ℂ[X]) :
    logDerivAtInfChart P 0 = (P.natDegree : ℂ) := by rw [logDerivAtInfChart_def, ite_eq_left rfl]

/-- Evaluation of `Papers.arxiv_2303_13142.logDerivAtInfChart` away from `0`. -/
theorem logDerivAtInfChart_of_ne_zero (P : ℂ[X]) {w : ℂ} (hw : w ≠ 0) :
    logDerivAtInfChart P w = w⁻¹ * logDeriv P w⁻¹ := by rw [logDerivAtInfChart_def, ite_eq_right hw]

/-- The `k`-th Laurent coefficient `b_k` of `logDeriv P` at `∞`, defined as the `k`-th Taylor
coefficient at `0` of `logDerivAtInfChart P`. -/
noncomputable def logDerivLaurentCoeff (P : ℂ[X]) (k : ℕ) : ℂ :=
  PowerSeries.coeff k (TauCeti.taylorSeries (logDerivAtInfChart P) 0)

/-- Definitional equation for `Papers.arxiv_2303_13142.logDerivLaurentCoeff`. -/
theorem logDerivLaurentCoeff_def (P : ℂ[X]) (k : ℕ) :
    logDerivLaurentCoeff P k =
      PowerSeries.coeff k (TauCeti.taylorSeries (logDerivAtInfChart P) 0) := by rfl

private theorem hasSum_pole_laurent_chart (z₀ : ℂ) (m₀ : ℕ) {w : ℂ} (hw : ‖z₀ * w‖ < 1) :
    HasSum (fun k : ℕ ↦ ((m₀ : ℂ) * z₀ ^ k) * w ^ k) ((m₀ : ℂ) * (1 - z₀ * w)⁻¹) := by
  have hgeom := (hasSum_geometric_of_norm_lt_one hw).mul_left (m₀ : ℂ)
  have hterm : (fun k : ℕ ↦ (m₀ : ℂ) * (z₀ * w) ^ k) =
      fun k : ℕ ↦ ((m₀ : ℂ) * z₀ ^ k) * w ^ k := by
    ext k; rw [mul_pow, mul_assoc]
  rwa [hterm] at hgeom

private theorem hasFPowerSeriesOnBall_logDerivAtInfChart_zero {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) :
    ∃ r : ℝ≥0∞, 0 < r ∧ (∀ w : ℂ, w ∈ Metric.eball (0 : ℂ) r → ∀ j : Fin p, ‖z j * w‖ < 1) ∧
      HasFPowerSeriesOnBall (logDerivAtInfChart P)
        (FormalMultilinearSeries.ofScalars ℂ
          fun k : ℕ ↦ ∑ j : Fin p, (m j : ℂ) * (z j) ^ k) 0 r := by
  let b : ℕ → ℂ := fun k ↦ ∑ j : Fin p, (m j : ℂ) * (z j) ^ k
  let r : ℝ≥0∞ := (Finset.univ : Finset (Fin p)).inf fun j ↦ ((‖z j‖₊)⁻¹ : ℝ≥0∞)
  have hr_pos : 0 < r := (Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun j _ ↦
    ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  have hmem_lt : ∀ w : ℂ, w ∈ Metric.eball (0 : ℂ) r → ∀ j : Fin p, ‖z j * w‖ < 1 := by
    intro w hw j
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hw
    have hwj : (‖w‖₊ : ℝ≥0∞) < ((‖z j‖₊)⁻¹ : ℝ≥0∞) :=
      lt_of_lt_of_le hw (Finset.inf_le (Finset.mem_univ j))
    rw [← ENNReal.coe_inv (nnNorm_ne_zero_iff.mpr (h.root_ne_zero j)), ENNReal.coe_lt_coe] at hwj
    have hzj_pos : 0 < ‖z j‖ := h.norm_root_pos j
    have hw_lt : ‖w‖ < ‖z j‖⁻¹ := by exact_mod_cast hwj
    rw [norm_mul, ← lt_div_iff₀' hzj_pos, div_eq_mul_inv, one_mul]; exact hw_lt
  have hchart_eq : ∀ {w : ℂ}, (∀ j : Fin p, ‖z j * w‖ < 1) →
      logDerivAtInfChart P w = ∑ j : Fin p, (m j : ℂ) * (1 - z j * w)⁻¹ := by
    intro w hw_lt
    by_cases hw0 : w = 0
    · subst hw0; rw [logDerivAtInfChart_zero, h.natDegree_eq_sum]; simp
    · have hwinv_ne : ∀ j : Fin p, w⁻¹ ≠ z j := fun j heq ↦ by
        have hmul : z j * w = 1 := by rw [← heq, inv_mul_cancel₀ hw0]
        have hlt := hw_lt j; rw [hmul, norm_one] at hlt; exact lt_irrefl _ hlt
      rw [logDerivAtInfChart_of_ne_zero P hw0, h.logDeriv_eq_sum hwinv_ne, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1zj : 1 - z j * w ≠ 0 := fun h0 ↦ by
        have hzw : z j * w = 1 := (sub_eq_zero.mp h0).symm
        have hlt := hw_lt j; rw [hzw, norm_one] at hlt; exact lt_irrefl _ hlt
      have hwj : w⁻¹ - z j ≠ 0 := sub_ne_zero.mpr (hwinv_ne j)
      field_simp [hw0, hwj, h1zj]
  have hsum : ∀ {w : ℂ}, w ∈ Metric.eball (0 : ℂ) r →
      HasSum (fun k : ℕ ↦ (FormalMultilinearSeries.ofScalars ℂ b) k fun _ ↦ w)
        (logDerivAtInfChart P (0 + w)) := by
    intro w hw
    have hw_lt := hmem_lt w hw
    rw [zero_add, hchart_eq hw_lt]
    have hsum_j := hasSum_sum (s := (Finset.univ : Finset (Fin p))) fun j _ ↦
      hasSum_pole_laurent_chart (z j) (m j) (hw_lt j)
    convert hsum_j using 1
    ext k; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    dsimp only [b]; rw [Finset.sum_mul]
  exact ⟨r, hr_pos, hmem_lt, ⟨le_radius_of_hasSum_eball hsum, hr_pos, hsum⟩⟩

/-- Analyticity of the inversion-chart function `logDerivAtInfChart P` at `0` for any polynomial
`P` admitting a distinct nonzero root factorization. -/
theorem HasDistinctRootFactorization.analyticAt_logDerivAtInfChart_zero {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) :
    AnalyticAt ℂ (logDerivAtInfChart P) 0 := by
  obtain ⟨_, _, _, hball⟩ := hasFPowerSeriesOnBall_logDerivAtInfChart_zero h
  exact hball.analyticAt

/-- Closed-form Newton power-sum formula for the `k`-th Laurent coefficient
`logDerivLaurentCoeff P` at `∞`. -/
theorem HasDistinctRootFactorization.logDerivLaurentCoeff_eq {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (k : ℕ) :
    logDerivLaurentCoeff P k = ∑ j : Fin p, (m j : ℂ) * (z j) ^ k := by
  obtain ⟨_, _, _, hball⟩ := hasFPowerSeriesOnBall_logDerivAtInfChart_zero h
  rw [logDerivLaurentCoeff_def, hball.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]

/-- Convergent Laurent series expansion of `logDeriv P` outside the maximal-modulus root disk. -/
theorem HasDistinctRootFactorization.hasSum_logDerivLaurentCoeff {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ∀ j : Fin p, ‖z j‖ < ‖w‖) :
    HasSum (fun k : ℕ ↦ logDerivLaurentCoeff P k / w ^ (k + 1)) (logDeriv P w) := by
  have hwinv_ne : ∀ j : Fin p, w ≠ z j := fun j heq ↦ by
    have := hw j; rw [heq] at this; exact lt_irrefl _ this
  have hzw_lt : ∀ j : Fin p, ‖z j * w⁻¹‖ < 1 := fun j ↦ by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.mpr hw0)]
    exact hw j
  have hsum_j := hasSum_sum (s := (Finset.univ : Finset (Fin p))) fun j _ ↦
    (hasSum_pole_laurent_chart (z j) (m j) (hzw_lt j)).mul_left w⁻¹
  have hsum_lhs : (fun k : ℕ ↦ ∑ j ∈ (Finset.univ : Finset (Fin p)),
      w⁻¹ * (((m j : ℂ) * (z j) ^ k) * (w⁻¹) ^ k)) =
      fun k : ℕ ↦ logDerivLaurentCoeff P k / w ^ (k + 1) := by
    ext k; rw [h.logDerivLaurentCoeff_eq k, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv, ← inv_pow, pow_succ']; ring
  have hsum_rhs : (∑ j : Fin p, w⁻¹ * ((m j : ℂ) * (1 - z j * w⁻¹)⁻¹)) = logDeriv P w := by
    rw [h.logDeriv_eq_sum hwinv_ne]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwzj : w - z j ≠ 0 := sub_ne_zero.mpr (hwinv_ne j)
    have h1zw : 1 - z j * w⁻¹ ≠ 0 := fun h0 ↦ by
      have hlt := hzw_lt j; rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl _ hlt
    field_simp [hw0, hwzj, h1zw]
  rwa [hsum_lhs, hsum_rhs] at hsum_j

/-- Convergent Laurent series expansion of `logDeriv P` outside all roots when `0 < p`
(automatically forcing `w ≠ 0`). -/
theorem HasDistinctRootFactorization.hasSum_logDerivLaurentCoeff_of_pos {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (hp : 0 < p)
    {w : ℂ} (hw : ∀ j : Fin p, ‖z j‖ < ‖w‖) :
    HasSum (fun k : ℕ ↦ logDerivLaurentCoeff P k / w ^ (k + 1)) (logDeriv P w) := by
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have hnorm := hw ⟨0, hp⟩
    rw [h0, norm_zero] at hnorm
    exact absurd hnorm (not_lt_of_ge (h.norm_root_pos ⟨0, hp⟩).le)
  exact h.hasSum_logDerivLaurentCoeff hw0 hw

/-- Uniqueness of Laurent coefficients of `logDeriv P` at `∞` for any polynomial admitting a
distinct nonzero root factorization. -/
theorem HasDistinctRootFactorization.eq_logDerivLaurentCoeff_of_hasSum {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) {b : ℕ → ℂ}
    {R : ℝ} (hb : ∀ w : ℂ, R < ‖w‖ → HasSum (fun k : ℕ ↦ b k / w ^ (k + 1)) (logDeriv P w)) :
    b = logDerivLaurentCoeff P := by
  let M : ℝ := max 1 R
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  let r : ℝ := M⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hM_pos
  have hchart_sum : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0},
      HasSum (fun k : ℕ ↦ b k * u ^ k) (logDerivAtInfChart P u) := by
    intro u ⟨hu_ball, hu0⟩
    have hu_ne : u ≠ 0 := by simpa using hu0
    have hu_lt : ‖u‖ < M⁻¹ := by simpa [r, Metric.mem_ball, dist_zero_right] using hu_ball
    have hwinv_gt : M < ‖u⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hu_ne) hM_pos).mp hu_lt
    have hwR : R < ‖u⁻¹‖ := lt_of_le_of_lt (le_max_right 1 R) hwinv_gt
    have hsum_w := (hb u⁻¹ hwR).mul_left u⁻¹
    have hterm : (fun k : ℕ ↦ u⁻¹ * (b k / (u⁻¹) ^ (k + 1))) = fun k : ℕ ↦ b k * u ^ k := by
      ext k
      rw [div_eq_mul_inv, inv_pow, inv_inv, pow_succ', ← mul_assoc, mul_comm u⁻¹ (b k),
        mul_assoc, ← mul_assoc u⁻¹ u (u ^ k), inv_mul_cancel₀ hu_ne, one_mul]
    rwa [hterm, ← logDerivAtInfChart_of_ne_zero P hu_ne] at hsum_w
  let ρ : NNReal := ⟨r / 2, by positivity⟩
  have hρ_pos : (0 : ℝ) < ρ := half_pos hr_pos
  have hρ_lt : (ρ : ℝ) < r := half_lt_self hr_pos
  have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact hρ_lt
    · simp only [Set.mem_singleton_iff, Complex.ofReal_eq_zero, NNReal.coe_eq_zero]
      exact (ne_of_gt hρ_pos)
  have hrad : (ρ : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ b).radius :=
    le_radius_of_hasSum_point (hchart_sum (ρ : ℂ) hρ_mem)
  let g : ℂ → ℂ := (FormalMultilinearSeries.ofScalars ℂ b).sum
  have hρ_pos_enn : (0 : ℝ≥0∞) < ρ := by exact_mod_cast hρ_pos
  have hg_ball : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) 0 ρ :=
    ((FormalMultilinearSeries.ofScalars ℂ b).hasFPowerSeriesOnBall
      (lt_of_lt_of_le hρ_pos_enn hrad)).mono hρ_pos_enn hrad
  have hg_an : AnalyticAt ℂ g 0 := hg_ball.analyticAt
  have hchart_an : AnalyticAt ℂ (logDerivAtInfChart P) 0 :=
    h.analyticAt_logDerivAtInfChart_zero
  have hpunc : ∀ᶠ u in 𝓝[≠] (0 : ℂ), g u = logDerivAtInfChart P u := by
    refine Filter.mem_of_superset (inter_mem_nhdsWithin {0}ᶜ (Metric.ball_mem_nhds 0 hρ_pos)) ?_
    intro u ⟨hu_ne, hu_ball⟩
    have hu_mem : u ∈ Metric.ball (0 : ℂ) r \ {0} :=
      ⟨Metric.ball_subset_ball hρ_lt.le hu_ball, hu_ne⟩
    have hgu : HasSum (fun k ↦ b k * u ^ k) (g u) := by
      have hu_eb : u ∈ Metric.eball (0 : ℂ) ρ := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        exact_mod_cast (by simpa [Metric.mem_ball, dist_zero_right] using hu_ball : ‖u‖ < ρ)
      have hg_sum := hg_ball.hasSum hu_eb
      simp_rw [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hg_sum
      exact hg_sum
    exact hgu.unique (hchart_sum u hu_mem)
  have hg0 : g 0 = logDerivAtInfChart P 0 :=
    tendsto_nhds_unique (hg_an.continuousAt.continuousWithinAt.tendsto.congr' hpunc)
      hchart_an.continuousAt.continuousWithinAt.tendsto
  have hnhd : ∀ᶠ u in 𝓝 (0 : ℂ), g u = logDerivAtInfChart P u := by
    rw [eventually_nhdsWithin_iff] at hpunc
    filter_upwards [hpunc] with u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · exact hg0
    · exact hu hu0
  have hfps :
      HasFPowerSeriesAt (logDerivAtInfChart P) (FormalMultilinearSeries.ofScalars ℂ b) 0 :=
    hg_ball.hasFPowerSeriesAt.congr hnhd
  ext k; rw [logDerivLaurentCoeff_def, hfps.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]

/-! ### 5. Taylor and Laurent Hadamard determinants -/

/-- The Taylor Hadamard determinant `H_{k,r}` of `P : ℂ[X]`, defined as the `r × r` Hankel
determinant of `logDerivTaylorCoeff P` starting at index `k`. -/
noncomputable def taylorHadamardDet (P : ℂ[X]) (k r : ℕ) : ℂ :=
  NumberWall.hankelDet (logDerivTaylorCoeff P) r k

/-- Definitional equation for `Papers.arxiv_2303_13142.taylorHadamardDet`. -/
theorem taylorHadamardDet_def (P : ℂ[X]) (k r : ℕ) :
    taylorHadamardDet P k r = NumberWall.hankelDet (logDerivTaylorCoeff P) r k := by rfl

/-- Explicit `r × r` Hankel matrix determinant form of
`Papers.arxiv_2303_13142.taylorHadamardDet`. -/
theorem taylorHadamardDet_eq_det (P : ℂ[X]) (k r : ℕ) :
    taylorHadamardDet P k r =
      (Matrix.of fun i j : Fin r ↦ logDerivTaylorCoeff P (k + i + j)).det := by
  rw [taylorHadamardDet_def, NumberWall.hankelDet_def, NumberWall.hankelMatrix_def]

/-- Order-`0` Taylor Hadamard determinant equals `1`. -/
@[simp, grind =]
theorem taylorHadamardDet_zero (P : ℂ[X]) (k : ℕ) :
    taylorHadamardDet P k 0 = 1 := by rw [taylorHadamardDet_def, NumberWall.hankelDet_zero]

/-- Order-`1` Taylor Hadamard determinant recovers the `k`-th Taylor coefficient
`logDerivTaylorCoeff P k`. -/
@[simp, grind =]
theorem taylorHadamardDet_one (P : ℂ[X]) (k : ℕ) :
    taylorHadamardDet P k 1 = logDerivTaylorCoeff P k := by
  rw [taylorHadamardDet_eq_det, Matrix.det_fin_one]; simp

/-- The Laurent Hadamard determinant `𝐇_{k,r}` of `P : ℂ[X]`, defined as the `r × r` Hankel
determinant of `logDerivLaurentCoeff P` starting at index `k`. -/
noncomputable def laurentHadamardDet (P : ℂ[X]) (k r : ℕ) : ℂ :=
  NumberWall.hankelDet (logDerivLaurentCoeff P) r k

/-- Definitional equation for `Papers.arxiv_2303_13142.laurentHadamardDet`. -/
theorem laurentHadamardDet_def (P : ℂ[X]) (k r : ℕ) :
    laurentHadamardDet P k r = NumberWall.hankelDet (logDerivLaurentCoeff P) r k := by rfl

/-- Explicit `r × r` Hankel matrix determinant form of
`Papers.arxiv_2303_13142.laurentHadamardDet`. -/
theorem laurentHadamardDet_eq_det (P : ℂ[X]) (k r : ℕ) :
    laurentHadamardDet P k r =
      (Matrix.of fun i j : Fin r ↦ logDerivLaurentCoeff P (k + i + j)).det := by
  rw [laurentHadamardDet_def, NumberWall.hankelDet_def, NumberWall.hankelMatrix_def]

/-- Order-`0` Laurent Hadamard determinant equals `1`. -/
@[simp, grind =]
theorem laurentHadamardDet_zero (P : ℂ[X]) (k : ℕ) :
    laurentHadamardDet P k 0 = 1 := by rw [laurentHadamardDet_def, NumberWall.hankelDet_zero]

/-- Order-`1` Laurent Hadamard determinant recovers the `k`-th Laurent coefficient
`logDerivLaurentCoeff P k`. -/
@[simp, grind =]
theorem laurentHadamardDet_one (P : ℂ[X]) (k : ℕ) :
    laurentHadamardDet P k 1 = logDerivLaurentCoeff P k := by
  rw [laurentHadamardDet_eq_det, Matrix.det_fin_one]; simp

end Papers.arxiv_2303_13142
