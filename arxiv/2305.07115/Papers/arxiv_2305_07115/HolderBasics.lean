module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Transition Matrices, Hölder Regularity, and Operator-Norm Bounds

This module defines the `s`-ary subdivision transition matrices `E_q`, the standard Dyn–Levin
transition family `{E_0, ..., E_{s-1}}`, the extended family `{E_0, ..., E_t}`, and the associated
Hölder regularities, together with the Perron-root / `L^∞` operator-norm sandwich inequalities and
row-sum norm helpers. All results are proved under standard Lean axioms.

## Main declarations

* Transition matrices and families:
  `transitionMatrix`, `transitionMatrix_nonneg`, `dynLevinFamily`, `paperTransitionFamily`,
  `dynLevinFamily_finite`, `dynLevinFamily_isBounded`, `dynLevinFamily_nonempty`,
  `paperTransitionFamily_finite`, `paperTransitionFamily_isBounded`,
  `paperTransitionFamily_nonempty`, `dynLevinFamily_subset_paperTransitionFamily`,
  `jointSpectralRadius_dynLevin_le_paperTransition`.
* Hölder regularity and the spectral-radius / operator-norm sandwich inequality:
  `holderRegularity`, `paperHolderRegularity`, `paperHolderRegularity_le_holderRegularity`,
  `perronRoot_le_jointSpectralRadius_dynLevin`, `jointSpectralRadius_dynLevin_le_of_norm_le`,
  `perronRoot_le_jointSpectralRadius_paperTransition`,
  `jointSpectralRadius_paperTransition_le_of_norm_le`,
  `max_perronRoot_le_jointSpectralRadius_le_max_opNorm`,
  `max_perronRoot_le_jointSpectralRadius_le_max_opNorm_paper`,
  `jointSpectralRadius_eq_of_perronRoot_eq_norm_bound`.
* `L^∞` operator-norm helpers:
  `linfty_opNorm_le_of_rowSum_le`, `rowSum_le_linfty_opNorm`, `linfty_opNorm_eq_of_rowSum`.

## Source correspondence

Corresponds to Section 4, Definition `def-2.3` (equations `(a)` and `(2aa)`) of
Rabia Hameed and Sidra Nosheen, *Relationship Between the $2n$-points Binary and
$(3n-1)$-points Quaternary Approximating Subdivision Schemes*, `arXiv:2305.07115v1`.

## Formalization Notes

Definition `def-2.3` in `arXiv:2305.07115v1` indexes the transition matrix family by
`q = 0, ..., t` (formalized as `paperTransitionFamily`) rather than the standard
Dyn–Levin index set `q = 0, ..., s - 1` (formalized as `dynLevinFamily`). Both families and
their associated Hölder regularities (`holderRegularity` and `paperHolderRegularity`) are
formalized here so downstream modules establish sharp bounds for both definitions.
-/

public section

namespace Papers.arxiv_2305_07115

open scoped Matrix NNReal Matrix.Norms.Operator

/-! ### 1. Transition matrices and families -/

section TransitionMatrices

/-- The `q`-th `t × t` transition matrix `E_q` associated to an `s`-ary subdivision residual
symbol with coefficients `e : Fin (t + 1) → ℝ`. Using 0-based indices `i, j : Fin t`, the
`(i, j)` entry equals `e_{t + (i + 1) - s * (j + 1) + q}` when this index lies in `[0, t]`,
and `0` otherwise. -/
def transitionMatrix (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) (q : ℕ) :
    Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j : Fin t ↦
    let idx : ℤ := (t : ℤ) + (i.1 + 1 : ℤ) - (s : ℤ) * (j.1 + 1 : ℤ) + (q : ℤ)
    if h : 0 ≤ idx ∧ idx ≤ t then e ⟨idx.toNat, by omega⟩ else 0

theorem transitionMatrix_def (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) (q : ℕ) :
    transitionMatrix s e q = Matrix.of fun i j : Fin t ↦
      let idx : ℤ := (t : ℤ) + (i.1 + 1 : ℤ) - (s : ℤ) * (j.1 + 1 : ℤ) + (q : ℤ)
      if h : 0 ≤ idx ∧ idx ≤ t then e ⟨idx.toNat, by omega⟩ else 0 := by rfl

/-- Entrywise evaluation of `transitionMatrix`. -/
@[simp]
theorem transitionMatrix_apply (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) (q : ℕ) (i j : Fin t) :
    transitionMatrix s e q i j =
      let idx : ℤ := (t : ℤ) + (i.1 + 1 : ℤ) - (s : ℤ) * (j.1 + 1 : ℤ) + (q : ℤ)
      if h : 0 ≤ idx ∧ idx ≤ t then e ⟨idx.toNat, by omega⟩ else 0 := by rfl

/-- If every coefficient `e k` is nonnegative, every entry of `transitionMatrix s e q` is
nonnegative. -/
theorem transitionMatrix_nonneg (s : ℕ) {t : ℕ} {e : Fin (t + 1) → ℝ}
    (he : ∀ k, 0 ≤ e k) (q : ℕ) (i j : Fin t) :
    0 ≤ transitionMatrix s e q i j := by
  simp only [transitionMatrix_apply]
  split_ifs with h
  · exact he _
  · exact le_rfl

/-- The standard Rioul / Dyn–Levin family of `s` transition matrices `{E_0, ..., E_{s-1}}`. -/
def dynLevinFamily (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    Set (Matrix (Fin t) (Fin t) ℝ) :=
  Set.range fun q : Fin s ↦ transitionMatrix s e q.1

theorem dynLevinFamily_def (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    dynLevinFamily s e = Set.range fun q : Fin s ↦ transitionMatrix s e q.1 := by rfl

/-- Membership characterization for `dynLevinFamily`. -/
@[simp]
theorem mem_dynLevinFamily_iff (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ)
    (A : Matrix (Fin t) (Fin t) ℝ) :
    A ∈ dynLevinFamily s e ↔ ∃ q : Fin s, transitionMatrix s e q.1 = A := by rfl

/-- The extended transition matrix family `{E_0, ..., E_t}` indexed by `q ∈ Fin (t + 1)`. -/
def paperTransitionFamily (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    Set (Matrix (Fin t) (Fin t) ℝ) :=
  Set.range fun q : Fin (t + 1) ↦ transitionMatrix s e q.1

theorem paperTransitionFamily_def (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    paperTransitionFamily s e = Set.range fun q : Fin (t + 1) ↦ transitionMatrix s e q.1 := by rfl

/-- Membership characterization for `paperTransitionFamily`. -/
@[simp]
theorem mem_paperTransitionFamily_iff (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ)
    (A : Matrix (Fin t) (Fin t) ℝ) :
    A ∈ paperTransitionFamily s e ↔ ∃ q : Fin (t + 1), transitionMatrix s e q.1 = A := by rfl

/-- `dynLevinFamily` is finite. -/
theorem dynLevinFamily_finite (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    (dynLevinFamily s e).Finite := by
  rw [dynLevinFamily_def]; exact Set.finite_range _

/-- `dynLevinFamily` is bounded in the `L^∞` operator norm. -/
theorem dynLevinFamily_isBounded (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    Bornology.IsBounded (dynLevinFamily s e) := (dynLevinFamily_finite s e).isBounded

/-- `dynLevinFamily` is nonempty whenever `0 < s`. -/
theorem dynLevinFamily_nonempty {s t : ℕ} (hs : 0 < s) (e : Fin (t + 1) → ℝ) :
    (dynLevinFamily s e).Nonempty := by
  exact ⟨transitionMatrix s e 0, (mem_dynLevinFamily_iff s e _).mpr ⟨⟨0, hs⟩, rfl⟩⟩

/-- `paperTransitionFamily` is finite. -/
theorem paperTransitionFamily_finite (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    (paperTransitionFamily s e).Finite := by
  rw [paperTransitionFamily_def]; exact Set.finite_range _

/-- `paperTransitionFamily` is bounded in the `L^∞` operator norm. -/
theorem paperTransitionFamily_isBounded (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    Bornology.IsBounded (paperTransitionFamily s e) := (paperTransitionFamily_finite s e).isBounded

/-- `paperTransitionFamily` is always nonempty. -/
theorem paperTransitionFamily_nonempty (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    (paperTransitionFamily s e).Nonempty := by
  exact ⟨transitionMatrix s e 0, (mem_paperTransitionFamily_iff s e _).mpr ⟨0, rfl⟩⟩

/-- When `s ≤ t + 1`, the standard Dyn–Levin family is a subset of the extended family. -/
theorem dynLevinFamily_subset_paperTransitionFamily {s t : ℕ} (h : s ≤ t + 1)
    (e : Fin (t + 1) → ℝ) :
    dynLevinFamily s e ⊆ paperTransitionFamily s e := by
  rintro A ⟨q, rfl⟩; exact ⟨⟨q.1, lt_of_lt_of_le q.2 h⟩, rfl⟩

/-- Monotonicity of the joint spectral radius from `dynLevinFamily` to
`paperTransitionFamily` whenever `s ≤ t + 1`. -/
theorem jointSpectralRadius_dynLevin_le_paperTransition {s t : ℕ} (h : s ≤ t + 1)
    (e : Fin (t + 1) → ℝ) :
    Matrix.jointSpectralRadius (dynLevinFamily s e) ≤
      Matrix.jointSpectralRadius (paperTransitionFamily s e) :=
  Matrix.jointSpectralRadius_mono (dynLevinFamily_subset_paperTransitionFamily h e)
    (paperTransitionFamily_isBounded s e)

end TransitionMatrices

/-! ### 2. Hölder regularity and the sandwich inequality -/

section HolderRegularity

/-- Hölder regularity `p - log_s (ρ(E_0, ..., E_{s-1}))` defined using the standard Dyn–Levin
transition matrix family. -/
noncomputable def holderRegularity (s p : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) : ℝ :=
  (p : ℝ) - Real.logb (s : ℝ) (Matrix.jointSpectralRadius (dynLevinFamily s e))

theorem holderRegularity_def (s p : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    holderRegularity s p e =
      (p : ℝ) - Real.logb (s : ℝ) (Matrix.jointSpectralRadius (dynLevinFamily s e)) := by rfl

/-- Hölder regularity `p - log_s (ρ(E_0, ..., E_t))` defined using the extended transition
matrix family indexed by `q ∈ Fin (t + 1)`. -/
noncomputable def paperHolderRegularity (s p : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) : ℝ :=
  (p : ℝ) - Real.logb (s : ℝ) (Matrix.jointSpectralRadius (paperTransitionFamily s e))

theorem paperHolderRegularity_def (s p : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ) :
    paperHolderRegularity s p e =
      (p : ℝ) - Real.logb (s : ℝ) (Matrix.jointSpectralRadius (paperTransitionFamily s e)) := by
  rfl

/-- When `2 ≤ s`, `s ≤ t + 1`, and the Dyn–Levin joint spectral radius is positive, the extended
family yields a Hölder regularity no larger than the Dyn–Levin regularity. -/
theorem paperHolderRegularity_le_holderRegularity {s p t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1)
    {e : Fin (t + 1) → ℝ} (hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily s e)) :
    paperHolderRegularity s p e ≤ holderRegularity s p e := by
  rw [paperHolderRegularity_def, holderRegularity_def]
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hle := Real.logb_le_logb_of_le hs1 hpos
    (jointSpectralRadius_dynLevin_le_paperTransition hst e)
  linarith

/-- Each transition matrix in `dynLevinFamily` has Perron root bounded above by the joint
spectral radius. -/
theorem perronRoot_le_jointSpectralRadius_dynLevin (s : ℕ) {t : ℕ} (e : Fin (t + 1) → ℝ)
    (q : Fin s) :
    Matrix.perronRoot (transitionMatrix s e q.1) ≤
      Matrix.jointSpectralRadius (dynLevinFamily s e) :=
  Matrix.perronRoot_le_jointSpectralRadius (dynLevinFamily_isBounded s e) ⟨q, rfl⟩

/-- If every transition matrix in `dynLevinFamily` has `L^∞` operator norm at most `M`, then the
joint spectral radius is at most `M`. -/
theorem jointSpectralRadius_dynLevin_le_of_norm_le {s t : ℕ} {e : Fin (t + 1) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hnorm : ∀ q : Fin s, ‖transitionMatrix s e q.1‖ ≤ M) :
    Matrix.jointSpectralRadius (dynLevinFamily s e) ≤ M :=
  Matrix.jointSpectralRadius_le_of_norm_le hM fun _ ⟨q, hq⟩ ↦ hq ▸ hnorm q

/-- Each transition matrix in `paperTransitionFamily` has Perron root bounded above by the joint
spectral radius. -/
theorem perronRoot_le_jointSpectralRadius_paperTransition (s : ℕ) {t : ℕ}
    (e : Fin (t + 1) → ℝ) (q : Fin (t + 1)) :
    Matrix.perronRoot (transitionMatrix s e q.1) ≤
      Matrix.jointSpectralRadius (paperTransitionFamily s e) :=
  Matrix.perronRoot_le_jointSpectralRadius (paperTransitionFamily_isBounded s e) ⟨q, rfl⟩

/-- If every transition matrix in `paperTransitionFamily` has `L^∞` operator norm at most `M`,
then the joint spectral radius is at most `M`. -/
theorem jointSpectralRadius_paperTransition_le_of_norm_le {s t : ℕ} {e : Fin (t + 1) → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ q : Fin (t + 1), ‖transitionMatrix s e q.1‖ ≤ M) :
    Matrix.jointSpectralRadius (paperTransitionFamily s e) ≤ M :=
  Matrix.jointSpectralRadius_le_of_norm_le hM fun _ ⟨q, hq⟩ ↦ hq ▸ hnorm q

/-- Sandwich inequality for `dynLevinFamily`: the joint spectral radius lies between the maximum
Perron root and the maximum `L^∞` operator norm over `q : Fin s`. -/
theorem max_perronRoot_le_jointSpectralRadius_le_max_opNorm {s t : ℕ} (hs : 0 < s)
    (e : Fin (t + 1) → ℝ) :
    let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hne (fun q : Fin s ↦ Matrix.perronRoot (transitionMatrix s e q.1)) ≤
        Matrix.jointSpectralRadius (dynLevinFamily s e) ∧
      Matrix.jointSpectralRadius (dynLevinFamily s e) ≤
        Finset.univ.sup' hne (fun q : Fin s ↦ ‖transitionMatrix s e q.1‖) := by
  intro hne
  refine ⟨Finset.sup'_le hne _ fun q _ ↦ perronRoot_le_jointSpectralRadius_dynLevin s e q,
    jointSpectralRadius_dynLevin_le_of_norm_le ((norm_nonneg _).trans
      (Finset.le_sup' (fun r : Fin s ↦ ‖transitionMatrix s e r.1‖) (Finset.mem_univ ⟨0, hs⟩)))
      fun q ↦ Finset.le_sup' (fun r : Fin s ↦ ‖transitionMatrix s e r.1‖) (Finset.mem_univ q)⟩

/-- Sandwich inequality for `paperTransitionFamily`: the joint spectral radius lies between the
maximum Perron root and the maximum `L^∞` operator norm over `q : Fin (t + 1)`. -/
theorem max_perronRoot_le_jointSpectralRadius_le_max_opNorm_paper (s : ℕ) {t : ℕ}
    (e : Fin (t + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun q : Fin (t + 1) ↦ Matrix.perronRoot (transitionMatrix s e q.1)) ≤
        Matrix.jointSpectralRadius (paperTransitionFamily s e) ∧
      Matrix.jointSpectralRadius (paperTransitionFamily s e) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun q : Fin (t + 1) ↦ ‖transitionMatrix s e q.1‖) :=
  ⟨Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦
      perronRoot_le_jointSpectralRadius_paperTransition s e q,
    jointSpectralRadius_paperTransition_le_of_norm_le ((norm_nonneg _).trans
      (Finset.le_sup' (fun r : Fin (t + 1) ↦ ‖transitionMatrix s e r.1‖) (Finset.mem_univ 0)))
      fun q ↦ Finset.le_sup' (fun r : Fin (t + 1) ↦ ‖transitionMatrix s e r.1‖)
        (Finset.mem_univ q)⟩

/-- Exact determination of the joint spectral radius when the Perron-root lower bound of some
member matches a uniform `L^∞` operator-norm upper bound on `S`. -/
theorem jointSpectralRadius_eq_of_perronRoot_eq_norm_bound {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Set (Matrix ι ι ℝ)} {A : Matrix ι ι ℝ} {c : ℝ}
    (hS : Bornology.IsBounded S) (hA : A ∈ S) (hρ : c ≤ Matrix.perronRoot A)
    (hnorm : ∀ B ∈ S, ‖B‖ ≤ c) :
    Matrix.jointSpectralRadius S = c :=
  le_antisymm (Matrix.jointSpectralRadius_le_of_norm_le ((norm_nonneg A).trans (hnorm A hA)) hnorm)
    (hρ.trans (Matrix.perronRoot_le_jointSpectralRadius hS hA))

end HolderRegularity

/-! ### 3. Operator-norm helpers -/

section OpNormHelpers

/-- If every `L^∞` row sum `∑ j, |A i j|` is bounded by `M ≥ 0`, then `‖A‖ ≤ M`. -/
theorem linfty_opNorm_le_of_rowSum_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {M : ℝ} (hM : 0 ≤ M) (hrow : ∀ i : m, ∑ j : n, |A i j| ≤ M) :
    ‖A‖ ≤ M := by
  rw [Matrix.linfty_opNorm_def]
  let c : ℝ≥0 := ⟨M, hM⟩
  change ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ (c : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe]
  change ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ M
  rw [NNReal.coe_sum]
  simpa [coe_nnNorm, Real.norm_eq_abs] using hrow i

/-- Every row sum `∑ j, |A i j|` is bounded above by the `L^∞` operator norm `‖A‖`. -/
theorem rowSum_le_linfty_opNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) :
    ∑ j : n, |A i j| ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have heq : (∑ j : n, |A i j|) = ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sum]; simp [coe_nnNorm, Real.norm_eq_abs]
  rw [heq, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖A r j‖₊) (Finset.mem_univ i)

/-- Exact evaluation of the `L^∞` operator norm when `M` upper-bounds every row sum and is
attained at some row `i₀`. -/
theorem linfty_opNorm_eq_of_rowSum {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {M : ℝ} (hrow : ∀ i : m, ∑ j : n, |A i j| ≤ M)
    (i₀ : m) (hi₀ : ∑ j : n, |A i₀ j| = M) :
    ‖A‖ = M :=
  le_antisymm
    (linfty_opNorm_le_of_rowSum_le (hi₀ ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hrow)
    (hi₀ ▸ rowSum_le_linfty_opNorm A i₀)

end OpNormHelpers

end Papers.arxiv_2305_07115
