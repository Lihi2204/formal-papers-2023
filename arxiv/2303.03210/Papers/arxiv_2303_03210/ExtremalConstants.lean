module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03210.InvertedTriangle

import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Optimal Inverted-Triangle Basis Constants on Finite-Dimensional Inner Product Spaces

This module formalizes Section 6 (`\section{Open Problems}`) of Stefan Gerdjikov
and Nikolai Nikolov, *Some inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$*
(`arXiv:2303.03210v1`), over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`):

1. **Admissible constant sets and optimal constants**:
   `orthogonalConstSet`, `orthogonalConst`, `unitBasisConstSet`, `unitBasisConst`, `angleConstSet`,
   and `angleConst` formalize $c_n^\perp(V)$, $c_n^\angle(V)$, and $c_n^\theta(V)$ across all
   definite `𝕜`-seminorms (`∀ v, f v = 0 → v = 0`).
2. **Endpoint specializations and monotonicity**:
   $c_n^\perp(V) = c_n^0(V)$ (`orthogonalConst_eq_angleConst_zero`), $c_n^\angle(V) = c_n^1(V)$
   (`unitBasisConst_eq_angleConst_one`), monotonicity of `angleConstSet` in `θ`, and emptiness for
   `θ < 0` in dimension at least `2`.
3. **Attainment, universal bounds, and dimension `1`**:
   Infimum attainment (`isLeast_angleConst`, `isLeast_orthogonalConst`, `isLeast_unitBasisConst`),
   antitonicity on `[0, ∞)`, universal bounds
   `1 ≤ unitBasisConst 𝕜 V ≤ angleConst 𝕜 V θ ≤ orthogonalConst 𝕜 V ≤ 2 ^ (Module.finrank 𝕜 V) - 1`,
   and evaluation to `1` when `Module.finrank 𝕜 V = 1`.

## Main declarations

* `IsMinimalBasis.sum_mul_div_two_pow_sub_one_le`,
  `IsMaximalBasis.sum_mul_div_two_pow_sub_one_le`.
* `orthogonalConstSet`, `orthogonalConst`, `unitBasisConstSet`, `unitBasisConst`, `angleConstSet`,
  `angleConst`, `orthogonalConst_eq_angleConst_zero`, `unitBasisConst_eq_angleConst_one`.
* `isLeast_angleConst`, `isLeast_orthogonalConst`, `isLeast_unitBasisConst`,
  `angleConst_antitoneOn`, `one_le_unitBasisConst`, `unitBasisConst_le_angleConst`,
  `angleConst_le_orthogonalConst`, `orthogonalConst_le_two_pow_sub_one`,
  `angleConst_eq_one_of_finrank_eq_one`, `orthogonalConst_eq_one_of_finrank_eq_one`,
  `unitBasisConst_eq_one_of_finrank_eq_one`.

## Source correspondence

* `main.tex` (`\section{Open Problems}`,
  lines 693–727).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2303_03210

/-! ### 1. Coordinate-tuple greedy bounds and admissible constant sets -/

section GreedyCoordBounds

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private lemma inner_sum_orthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V)
    (α : Fin n → 𝕜) (i : Fin n) :
    ⟪b i, ∑ j : Fin n, α j • b j⟫_𝕜 = α i := by
  classical
  rw [inner_sum, Fintype.sum_eq_single i]
  · simp [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  · intro j hj; rw [inner_smul_right, b.inner_eq_zero hj.symm, mul_zero]

/-- Coordinate-tuple form of the $(2^n - 1)$ inverted triangle inequality for $f$-minimal `b`
(`n ≥ 1`, `main.tex`, lines 694–697). -/
theorem IsMinimalBasis.sum_mul_div_two_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n)
    {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hb : IsMinimalBasis b f)
    (α : Fin n → 𝕜) :
    (∑ i : Fin n, ‖α i‖ * f (b i)) / (2 ^ n - 1) ≤ f (∑ i : Fin n, α i • b i) := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hc_pos : 0 < (2 : ℝ) ^ n - 1 := by linarith
  rw [div_le_iff₀ hc_pos, mul_comm]
  simpa only [inner_sum_orthonormalBasis b α] using
    hb.sum_norm_inner_left_mul_le (∑ j : Fin n, α j • b j)

/-- Coordinate-tuple form of the $(2^n - 1)$ inverted triangle inequality for $f$-maximal `b`
(`n ≥ 1`, `main.tex`, lines 694–697). -/
theorem IsMaximalBasis.sum_mul_div_two_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n)
    {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f)
    (α : Fin n → 𝕜) :
    (∑ i : Fin n, ‖α i‖ * f (b i)) / (2 ^ n - 1) ≤ f (∑ i : Fin n, α i • b i) := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hc_pos : 0 < (2 : ℝ) ^ n - 1 := by linarith
  rw [div_le_iff₀ hc_pos, mul_comm]
  simpa only [inner_sum_orthonormalBasis b α] using
    hb.sum_norm_inner_left_mul_le (∑ j : Fin n, α j • b j)

end GreedyCoordBounds

section ConstDefs

/-- Admissible constants `c > 0` such that every definite `𝕜`-seminorm `f` on `V` admits an
orthonormal basis `b` satisfying `(∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)`. -/
def orthogonalConstSet (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
        (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)}

/-- Optimal orthonormal-basis inverted-triangle constant $c_n^\perp(V)$. -/
noncomputable def orthogonalConst (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] : ℝ :=
  sInf (orthogonalConstSet 𝕜 V)

/-- Admissible constants `c > 0` such that every definite `𝕜`-seminorm `f` on `V` admits a linear
basis `b` of unit vectors satisfying `(∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)`. -/
def unitBasisConstSet (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
    ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      (∀ i, ‖b i‖ = 1) ∧
        ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
          (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)}

/-- Optimal unit-basis inverted-triangle constant $c_n^\angle(V)$. -/
noncomputable def unitBasisConst (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] : ℝ :=
  sInf (unitBasisConstSet 𝕜 V)

/-- Admissible constants `c > 0` such that every definite `𝕜`-seminorm `f` on `V` admits a linear
basis `b` of unit vectors with `‖⟪b i, b j⟫_𝕜‖ ≤ θ` (`i ≠ j`) satisfying
`(∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)`. -/
def angleConstSet (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (θ : ℝ) : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
    ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      (∀ i, ‖b i‖ = 1) ∧
        (∀ i j, i ≠ j → ‖⟪b i, b j⟫_𝕜‖ ≤ θ) ∧
        ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
          (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)}

/-- Optimal angle-constrained unit-basis constant $c_n^\theta(V)$. -/
noncomputable def angleConst (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (θ : ℝ) : ℝ :=
  sInf (angleConstSet 𝕜 V θ)

variable (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Explicit unfolding equation for `orthogonalConstSet`. -/
theorem orthogonalConstSet_def :
    orthogonalConstSet 𝕜 V =
      {c : ℝ | 0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
        ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
          ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
            (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)} := by rfl

variable {𝕜 V} in
/-- Membership characterization for `orthogonalConstSet`. -/
@[simp, grind =]
theorem mem_orthogonalConstSet_iff {c : ℝ} :
    c ∈ orthogonalConstSet 𝕜 V ↔
      0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
        ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
          ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
            (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i) := by rfl

/-- Explicit unfolding equation for `orthogonalConst`. -/
theorem orthogonalConst_def : orthogonalConst 𝕜 V = sInf (orthogonalConstSet 𝕜 V) := by rfl

/-- Explicit unfolding equation for `unitBasisConstSet`. -/
theorem unitBasisConstSet_def :
    unitBasisConstSet 𝕜 V =
      {c : ℝ | 0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
        ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
          (∀ i, ‖b i‖ = 1) ∧
            ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
              (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)} := by rfl

variable {𝕜 V} in
/-- Membership characterization for `unitBasisConstSet`. -/
@[simp, grind =]
theorem mem_unitBasisConstSet_iff {c : ℝ} :
    c ∈ unitBasisConstSet 𝕜 V ↔
      0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
        ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
          (∀ i, ‖b i‖ = 1) ∧
            ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
              (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i) := by rfl

/-- Explicit unfolding equation for `unitBasisConst`. -/
theorem unitBasisConst_def : unitBasisConst 𝕜 V = sInf (unitBasisConstSet 𝕜 V) := by rfl

/-- Explicit unfolding equation for `angleConstSet`. -/
theorem angleConstSet_def (θ : ℝ) :
    angleConstSet 𝕜 V θ =
      {c : ℝ | 0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
        ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
          (∀ i, ‖b i‖ = 1) ∧
            (∀ i j, i ≠ j → ‖⟪b i, b j⟫_𝕜‖ ≤ θ) ∧
            ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
              (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i)} := by rfl

variable {𝕜 V} in
/-- Membership characterization for `angleConstSet`. -/
@[simp, grind =]
theorem mem_angleConstSet_iff {θ c : ℝ} :
    c ∈ angleConstSet 𝕜 V θ ↔
      0 < c ∧ ∀ f : Seminorm 𝕜 V, (∀ v : V, f v = 0 → v = 0) →
        ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
          (∀ i, ‖b i‖ = 1) ∧
            (∀ i j, i ≠ j → ‖⟪b i, b j⟫_𝕜‖ ≤ θ) ∧
            ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
              (∑ i, ‖α i‖ * f (b i)) / c ≤ f (∑ i, α i • b i) := by rfl

/-- Explicit unfolding equation for `angleConst`. -/
theorem angleConst_def (θ : ℝ) : angleConst 𝕜 V θ = sInf (angleConstSet 𝕜 V θ) := by rfl

/-- At `θ = 0`, `orthogonalConstSet 𝕜 V = angleConstSet 𝕜 V 0`. -/
theorem orthogonalConstSet_eq_angleConstSet_zero :
    orthogonalConstSet 𝕜 V = angleConstSet 𝕜 V 0 := by
  ext c
  simp only [mem_orthogonalConstSet_iff, mem_angleConstSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine ⟨b.toBasis, fun i ↦ by simp [b.orthonormal.1 i], fun i j hij ↦ ?_, fun α ↦ ?_⟩
    · simp [b.inner_eq_zero hij]
    · simpa using hb α
  · rintro ⟨b, hunit, horth, hb⟩
    have hon : Orthonormal 𝕜 b :=
      ⟨hunit, fun {i j} hij ↦ norm_eq_zero.mp (le_antisymm (horth i j hij) (norm_nonneg _))⟩
    refine ⟨OrthonormalBasis.mk hon b.span_eq.ge, fun α ↦ ?_⟩
    simpa [OrthonormalBasis.coe_mk] using hb α

/-- At `θ = 0`, `orthogonalConst 𝕜 V = angleConst 𝕜 V 0` ($c_n^\perp(V) = c_n^0(V)$). -/
theorem orthogonalConst_eq_angleConst_zero :
    orthogonalConst 𝕜 V = angleConst 𝕜 V 0 := by
  rw [orthogonalConst_def, angleConst_def, orthogonalConstSet_eq_angleConstSet_zero]

/-- At `θ = 1`, Cauchy-Schwarz gives `unitBasisConstSet 𝕜 V = angleConstSet 𝕜 V 1`. -/
theorem unitBasisConstSet_eq_angleConstSet_one :
    unitBasisConstSet 𝕜 V = angleConstSet 𝕜 V 1 := by
  ext c
  simp only [mem_unitBasisConstSet_iff, mem_angleConstSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨b, hunit, hb⟩
    refine ⟨b, hunit, fun i j _ ↦ ?_, hb⟩
    exact (norm_inner_le_norm (b i) (b j)).trans_eq (by rw [hunit i, hunit j, mul_one])
  · rintro ⟨b, hunit, _, hb⟩; exact ⟨b, hunit, hb⟩

/-- At `θ = 1`, `unitBasisConst 𝕜 V = angleConst 𝕜 V 1` ($c_n^\angle(V) = c_n^1(V)$). -/
theorem unitBasisConst_eq_angleConst_one :
    unitBasisConst 𝕜 V = angleConst 𝕜 V 1 := by
  rw [unitBasisConst_def, angleConst_def, unitBasisConstSet_eq_angleConstSet_one]

variable {𝕜 V} in
/-- Relaxing the off-diagonal inner-product threshold enlarges `angleConstSet`. -/
theorem angleConstSet_mono {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    angleConstSet 𝕜 V θ₁ ⊆ angleConstSet 𝕜 V θ₂ := fun _ hc ↦ by
  rw [mem_angleConstSet_iff] at hc ⊢
  exact ⟨hc.1, fun f hf ↦ let ⟨b, hu, ho, hb⟩ := hc.2 f hf;
    ⟨b, hu, fun i j hij ↦ (ho i j hij).trans hθ, hb⟩⟩

private lemma eq_zero_of_normSeminorm_eq_zero {v : V} (hv : normSeminorm 𝕜 V v = 0) : v = 0 :=
  norm_eq_zero.mp (by simpa only [coe_normSeminorm] using hv)

variable {𝕜 V} in
/-- When `2 ≤ Module.finrank 𝕜 V` and `θ < 0`, `angleConstSet 𝕜 V θ = ∅`. -/
theorem angleConstSet_eq_empty_of_neg (hdim : 2 ≤ Module.finrank 𝕜 V) {θ : ℝ} (hθ : θ < 0) :
    angleConstSet 𝕜 V θ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨b, _, horth, _⟩ := (mem_angleConstSet_iff.mp hc).2 (normSeminorm 𝕜 V)
    fun _ hv ↦ eq_zero_of_normSeminorm_eq_zero 𝕜 V hv
  let i₀ : Fin (Module.finrank 𝕜 V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank 𝕜 V) := ⟨1, by omega⟩
  have hle : ‖⟪b i₀, b i₁⟫_𝕜‖ ≤ θ := horth i₀ i₁ (Fin.ne_of_val_ne (by simp [i₀, i₁]))
  linarith [norm_nonneg ⟪b i₀, b i₁⟫_𝕜]

variable {𝕜 V} in
private lemma angleConstSet_upward_closed {θ c₁ c₂ : ℝ} (hc₁ : c₁ ∈ angleConstSet 𝕜 V θ)
    (hle : c₁ ≤ c₂) : c₂ ∈ angleConstSet 𝕜 V θ := by
  rw [mem_angleConstSet_iff] at hc₁ ⊢
  refine ⟨hc₁.1.trans_le hle, fun f hf ↦ ?_⟩
  obtain ⟨b, hunit, horth, hb⟩ := hc₁.2 f hf
  refine ⟨b, hunit, horth, fun α ↦ ?_⟩
  have hnn : 0 ≤ ∑ i : Fin (Module.finrank 𝕜 V), ‖α i‖ * f (b i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg f _)
  exact (div_le_div_of_nonneg_left hnn hc₁.1 hle).trans (hb α)

end ConstDefs

/-! ### 2. Attainment, monotonicity, universal bounds, and dimension `1` -/

private lemma tendsto_sum_atTop {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {g : ι → ℕ → E} {a : ι → E} (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (a i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, g i m) atTop (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simpa only [Finset.sum_cons] using
      (hg i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

section NontrivialBounds

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [Nontrivial V]

/-- Every `c ∈ unitBasisConstSet 𝕜 V` on a nontrivial space satisfies `1 ≤ c`. -/
theorem one_le_of_mem_unitBasisConstSet {c : ℝ} (hc : c ∈ unitBasisConstSet 𝕜 V) : 1 ≤ c := by
  classical
  obtain ⟨hc_pos, hall⟩ := mem_unitBasisConstSet_iff.mp hc
  obtain ⟨b, hunit, hbound⟩ :=
    hall (normSeminorm 𝕜 V) (fun _ hv ↦ eq_zero_of_normSeminorm_eq_zero 𝕜 V hv)
  let i₀ : Fin (Module.finrank 𝕜 V) := ⟨0, Module.finrank_pos⟩
  have h := hbound (Pi.single i₀ (1 : 𝕜))
  rw [Fintype.sum_eq_single i₀ (fun i hi ↦ by simp [Pi.single_eq_of_ne hi]),
    Fintype.sum_eq_single i₀ (fun i hi ↦ by simp [Pi.single_eq_of_ne hi])] at h
  simpa [coe_normSeminorm, hunit i₀, inv_le_one₀ hc_pos] using h

/-- Every `c ∈ angleConstSet 𝕜 V θ` on a nontrivial space satisfies `1 ≤ c`. -/
theorem one_le_of_mem_angleConstSet {θ c : ℝ} (hc : c ∈ angleConstSet 𝕜 V θ) : 1 ≤ c := by
  rw [mem_angleConstSet_iff] at hc
  exact one_le_of_mem_unitBasisConstSet <| mem_unitBasisConstSet_iff.mpr
    ⟨hc.1, fun f hf ↦ let ⟨b, hu, _, hb⟩ := hc.2 f hf; ⟨b, hu, hb⟩⟩

/-- Every `c ∈ orthogonalConstSet 𝕜 V` on a nontrivial space satisfies `1 ≤ c`. -/
theorem one_le_of_mem_orthogonalConstSet {c : ℝ} (hc : c ∈ orthogonalConstSet 𝕜 V) : 1 ≤ c := by
  rw [orthogonalConstSet_eq_angleConstSet_zero] at hc
  exact one_le_of_mem_angleConstSet hc

section ExplicitTypeArgs

variable (𝕜 V)

/-- `unitBasisConstSet 𝕜 V` is bounded below by `1`. -/
theorem bddBelow_unitBasisConstSet : BddBelow (unitBasisConstSet 𝕜 V) :=
  ⟨1, fun _ hc ↦ one_le_of_mem_unitBasisConstSet hc⟩

/-- `angleConstSet 𝕜 V θ` is bounded below by `1` for every `θ`. -/
theorem bddBelow_angleConstSet (θ : ℝ) : BddBelow (angleConstSet 𝕜 V θ) :=
  ⟨1, fun _ hc ↦ one_le_of_mem_angleConstSet hc⟩

/-- `orthogonalConstSet 𝕜 V` is bounded below by `1`. -/
theorem bddBelow_orthogonalConstSet : BddBelow (orthogonalConstSet 𝕜 V) :=
  ⟨1, fun _ hc ↦ one_le_of_mem_orthogonalConstSet hc⟩

/-- `2 ^ (Module.finrank 𝕜 V) - 1` belongs to `orthogonalConstSet 𝕜 V`. -/
theorem two_pow_sub_one_mem_orthogonalConstSet :
    (2 : ℝ) ^ Module.finrank 𝕜 V - 1 ∈ orthogonalConstSet 𝕜 V := by
  have hn_pos : 1 ≤ Module.finrank 𝕜 V := Nat.succ_le_of_lt Module.finrank_pos
  have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ Module.finrank 𝕜 V := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_pos
  refine mem_orthogonalConstSet_iff.mpr ⟨by linarith, fun f _ ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_isMinimalBasis f
  exact ⟨b, hb.sum_mul_div_two_pow_sub_one_le hn_pos⟩

/-- For every `θ ≥ 0`, `2 ^ (Module.finrank 𝕜 V) - 1 ∈ angleConstSet 𝕜 V θ`. -/
theorem two_pow_sub_one_mem_angleConstSet {θ : ℝ} (hθ : 0 ≤ θ) :
    (2 : ℝ) ^ Module.finrank 𝕜 V - 1 ∈ angleConstSet 𝕜 V θ := by
  refine angleConstSet_mono hθ ?_
  rw [← orthogonalConstSet_eq_angleConstSet_zero]
  exact two_pow_sub_one_mem_orthogonalConstSet 𝕜 V

/-- `2 ^ (Module.finrank 𝕜 V) - 1` belongs to `unitBasisConstSet 𝕜 V`. -/
theorem two_pow_sub_one_mem_unitBasisConstSet :
    (2 : ℝ) ^ Module.finrank 𝕜 V - 1 ∈ unitBasisConstSet 𝕜 V := by
  rw [unitBasisConstSet_eq_angleConstSet_one]
  exact two_pow_sub_one_mem_angleConstSet 𝕜 V zero_le_one

/-- `orthogonalConstSet 𝕜 V` is nonempty on any nontrivial finite-dimensional space. -/
theorem nonempty_orthogonalConstSet : (orthogonalConstSet 𝕜 V).Nonempty :=
  ⟨_, two_pow_sub_one_mem_orthogonalConstSet 𝕜 V⟩

/-- `angleConstSet 𝕜 V θ` is nonempty for every `θ ≥ 0`. -/
theorem nonempty_angleConstSet {θ : ℝ} (hθ : 0 ≤ θ) : (angleConstSet 𝕜 V θ).Nonempty :=
  ⟨_, two_pow_sub_one_mem_angleConstSet 𝕜 V hθ⟩

/-- `unitBasisConstSet 𝕜 V` is nonempty on any nontrivial finite-dimensional space. -/
theorem nonempty_unitBasisConstSet : (unitBasisConstSet 𝕜 V).Nonempty :=
  ⟨_, two_pow_sub_one_mem_unitBasisConstSet 𝕜 V⟩

/-- **Attainment of `angleConst`**: for `θ ≥ 0`, `angleConst 𝕜 V θ` is the least element of
`angleConstSet 𝕜 V θ`. -/
theorem isLeast_angleConst {θ : ℝ} (hθ : 0 ≤ θ) :
    IsLeast (angleConstSet 𝕜 V θ) (angleConst 𝕜 V θ) := by
  let cStar : ℝ := angleConst 𝕜 V θ
  have hcStar_pos : 0 < cStar :=
    zero_lt_one.trans_le
      (le_csInf (nonempty_angleConstSet 𝕜 V hθ) fun _ hc ↦ one_le_of_mem_angleConstSet hc)
  refine ⟨?_, fun _ hc ↦ csInf_le (bddBelow_angleConstSet 𝕜 V θ) hc⟩
  rw [mem_angleConstSet_iff]
  refine ⟨hcStar_pos, fun f hf ↦ ?_⟩
  have hcont_f : Continuous f := f.continuous_of_finiteDimensional
  let seqC : ℕ → ℝ := fun m ↦ cStar + ((m : ℝ) + 1)⁻¹
  have hseq_mem : ∀ m : ℕ, seqC m ∈ angleConstSet 𝕜 V θ := fun m ↦ by
    have hlt : cStar < seqC m := by
      dsimp [seqC]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    obtain ⟨c', hc'_mem, hc'_lt⟩ := exists_lt_of_csInf_lt (nonempty_angleConstSet 𝕜 V hθ) hlt
    exact angleConstSet_upward_closed hc'_mem hc'_lt.le
  have hex : ∀ m : ℕ, ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      (∀ i, ‖b i‖ = 1) ∧ (∀ i j, i ≠ j → ‖⟪b i, b j⟫_𝕜‖ ≤ θ) ∧
      ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
        ∑ i, ‖α i‖ * f (b i) ≤ seqC m * f (∑ i, α i • b i) := fun m ↦ by
    obtain ⟨hm_pos, hm_all⟩ := mem_angleConstSet_iff.mp (hseq_mem m)
    obtain ⟨b, hunit, horth, hb⟩ := hm_all f hf
    exact ⟨b, hunit, horth, fun α ↦ by linarith [(div_le_iff₀ hm_pos).mp (hb α)]⟩
  choose bSeq hb_unit hb_orth hb_bound using hex
  have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  have : ProperSpace V := FiniteDimensional.proper 𝕜 V
  let K : Set (Fin (Module.finrank 𝕜 V) → V) := Set.pi Set.univ fun _ ↦ Metric.sphere (0 : V) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : V) 1
  obtain ⟨uStar, huStar_mem, φ, hφ_mono, hφ_tend⟩ :=
    hK_compact.tendsto_subseq fun m i _ ↦ mem_sphere_zero_iff_norm.mpr (hb_unit m i)
  have hu_tend_i : ∀ i : Fin (Module.finrank 𝕜 V),
      Tendsto (fun m ↦ bSeq (φ m) i) atTop (𝓝 (uStar i)) :=
    fun i ↦ (tendsto_pi_nhds.mp hφ_tend) i
  have hu_unit : ∀ i : Fin (Module.finrank 𝕜 V), ‖uStar i‖ = 1 :=
    fun i ↦ mem_sphere_zero_iff_norm.mp (huStar_mem i trivial)
  have hu_orth : ∀ i j : Fin (Module.finrank 𝕜 V), i ≠ j → ‖⟪uStar i, uStar j⟫_𝕜‖ ≤ θ :=
    fun i j hij ↦
      le_of_tendsto' (((hu_tend_i i).inner (hu_tend_i j)).norm) fun m ↦ hb_orth (φ m) i j hij
  have hc_tend : Tendsto (seqC ∘ φ) atTop (𝓝 cStar) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (by simpa [seqC] using tendsto_const_nhds.add hinv :
      Tendsto seqC atTop (𝓝 cStar)).comp hφ_mono.tendsto_atTop
  have hu_bound : ∀ α : Fin (Module.finrank 𝕜 V) → 𝕜,
      ∑ i, ‖α i‖ * f (uStar i) ≤ cStar * f (∑ i, α i • uStar i) := fun α ↦ by
    have hlhs : Tendsto (fun m ↦ ∑ i, ‖α i‖ * f (bSeq (φ m) i)) atTop
        (𝓝 (∑ i, ‖α i‖ * f (uStar i))) :=
      tendsto_sum_atTop Finset.univ fun i _ ↦
        tendsto_const_nhds.mul (hcont_f.continuousAt.tendsto.comp (hu_tend_i i))
    have hvec : Tendsto (fun m ↦ ∑ i, α i • bSeq (φ m) i) atTop (𝓝 (∑ i, α i • uStar i)) :=
      tendsto_sum_atTop Finset.univ fun i _ ↦ tendsto_const_nhds.smul (hu_tend_i i)
    have hrhs : Tendsto (fun m ↦ seqC (φ m) * f (∑ i, α i • bSeq (φ m) i)) atTop
        (𝓝 (cStar * f (∑ i, α i • uStar i))) :=
      hc_tend.mul (hcont_f.continuousAt.tendsto.comp hvec)
    exact le_of_tendsto_of_tendsto' hlhs hrhs fun m ↦ hb_bound (φ m) α
  have hu_lin : LinearIndependent 𝕜 uStar := by
    rw [Fintype.linearIndependent_iff]
    intro α hα i
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ ‖α j‖ * f (uStar j) :=
      fun j _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg f _)
    have hsum0 : ∑ j, ‖α j‖ * f (uStar j) = 0 :=
      le_antisymm (by simpa [hα] using hu_bound α) (Finset.sum_nonneg hnn)
    have hterm0 : ‖α i‖ * f (uStar i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    have hu_ne : uStar i ≠ 0 := fun h0 ↦ by simpa [h0] using hu_unit i
    exact norm_eq_zero.mp
      ((mul_eq_zero.mp hterm0).resolve_right fun h0 ↦ hu_ne (hf (uStar i) h0))
  have : NeZero (Module.finrank 𝕜 V) := ⟨(Module.finrank_pos (R := 𝕜) (M := V)).ne'⟩
  let bStar : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V :=
    basisOfLinearIndependentOfCardEqFinrank hu_lin (Fintype.card_fin _)
  have hbStar : (bStar : Fin (Module.finrank 𝕜 V) → V) = uStar :=
    coe_basisOfLinearIndependentOfCardEqFinrank hu_lin (Fintype.card_fin _)
  refine ⟨bStar, fun i ↦ by simpa [hbStar] using hu_unit i,
    fun i j hij ↦ by simpa [hbStar] using hu_orth i j hij, fun α ↦ ?_⟩
  rw [div_le_iff₀ hcStar_pos, mul_comm]
  simpa [hbStar] using hu_bound α

/-- **Attainment of `orthogonalConst`**: `orthogonalConst 𝕜 V` is the least element of
`orthogonalConstSet 𝕜 V`. -/
theorem isLeast_orthogonalConst : IsLeast (orthogonalConstSet 𝕜 V) (orthogonalConst 𝕜 V) := by
  rw [orthogonalConstSet_eq_angleConstSet_zero, orthogonalConst_eq_angleConst_zero]
  exact isLeast_angleConst 𝕜 V le_rfl

/-- **Attainment of `unitBasisConst`**: `unitBasisConst 𝕜 V` is the least element of
`unitBasisConstSet 𝕜 V`. -/
theorem isLeast_unitBasisConst : IsLeast (unitBasisConstSet 𝕜 V) (unitBasisConst 𝕜 V) := by
  rw [unitBasisConstSet_eq_angleConstSet_one, unitBasisConst_eq_angleConst_one]
  exact isLeast_angleConst 𝕜 V zero_le_one

/-- `angleConst 𝕜 V θ ∈ angleConstSet 𝕜 V θ` whenever `0 ≤ θ`. -/
theorem angleConst_mem_angleConstSet {θ : ℝ} (hθ : 0 ≤ θ) :
    angleConst 𝕜 V θ ∈ angleConstSet 𝕜 V θ :=
  (isLeast_angleConst 𝕜 V hθ).1

/-- `orthogonalConst 𝕜 V ∈ orthogonalConstSet 𝕜 V`. -/
theorem orthogonalConst_mem_orthogonalConstSet :
    orthogonalConst 𝕜 V ∈ orthogonalConstSet 𝕜 V :=
  (isLeast_orthogonalConst 𝕜 V).1

/-- `unitBasisConst 𝕜 V ∈ unitBasisConstSet 𝕜 V`. -/
theorem unitBasisConst_mem_unitBasisConstSet :
    unitBasisConst 𝕜 V ∈ unitBasisConstSet 𝕜 V :=
  (isLeast_unitBasisConst 𝕜 V).1

/-- `angleConst 𝕜 V` is antitone on `[0, ∞)`: if `0 ≤ θ₁ ≤ θ₂`, then
`angleConst 𝕜 V θ₂ ≤ angleConst 𝕜 V θ₁`. -/
theorem angleConst_antitoneOn {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) :
    angleConst 𝕜 V θ₂ ≤ angleConst 𝕜 V θ₁ :=
  csInf_le_csInf (bddBelow_angleConstSet 𝕜 V θ₂) (nonempty_angleConstSet 𝕜 V hθ₁)
    (angleConstSet_mono hθ)

/-- `1 ≤ unitBasisConst 𝕜 V` on any nontrivial finite-dimensional space. -/
theorem one_le_unitBasisConst : 1 ≤ unitBasisConst 𝕜 V :=
  one_le_of_mem_unitBasisConstSet (unitBasisConst_mem_unitBasisConstSet 𝕜 V)

/-- `1 ≤ angleConst 𝕜 V θ` for every `θ ≥ 0`. -/
theorem one_le_angleConst {θ : ℝ} (hθ : 0 ≤ θ) : 1 ≤ angleConst 𝕜 V θ :=
  one_le_of_mem_angleConstSet (angleConst_mem_angleConstSet 𝕜 V hθ)

/-- `1 ≤ orthogonalConst 𝕜 V` on any nontrivial finite-dimensional space. -/
theorem one_le_orthogonalConst : 1 ≤ orthogonalConst 𝕜 V :=
  one_le_of_mem_orthogonalConstSet (orthogonalConst_mem_orthogonalConstSet 𝕜 V)

/-- For `θ ∈ [0, 1]`, `unitBasisConst 𝕜 V ≤ angleConst 𝕜 V θ`. -/
theorem unitBasisConst_le_angleConst {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    unitBasisConst 𝕜 V ≤ angleConst 𝕜 V θ := by
  rw [unitBasisConst_eq_angleConst_one]; exact angleConst_antitoneOn 𝕜 V hθ₀ hθ₁

/-- For `θ ≥ 0`, `angleConst 𝕜 V θ ≤ orthogonalConst 𝕜 V`. -/
theorem angleConst_le_orthogonalConst {θ : ℝ} (hθ : 0 ≤ θ) :
    angleConst 𝕜 V θ ≤ orthogonalConst 𝕜 V := by
  rw [orthogonalConst_eq_angleConst_zero]; exact angleConst_antitoneOn 𝕜 V le_rfl hθ

/-- `unitBasisConst 𝕜 V ≤ orthogonalConst 𝕜 V` on any nontrivial finite-dimensional space. -/
theorem unitBasisConst_le_orthogonalConst : unitBasisConst 𝕜 V ≤ orthogonalConst 𝕜 V :=
  (unitBasisConst_le_angleConst 𝕜 V le_rfl zero_le_one).trans
    (angleConst_le_orthogonalConst 𝕜 V le_rfl)

/-- `orthogonalConst 𝕜 V ≤ 2 ^ (Module.finrank 𝕜 V) - 1`. -/
theorem orthogonalConst_le_two_pow_sub_one :
    orthogonalConst 𝕜 V ≤ (2 : ℝ) ^ Module.finrank 𝕜 V - 1 :=
  (isLeast_orthogonalConst 𝕜 V).2 (two_pow_sub_one_mem_orthogonalConstSet 𝕜 V)

/-- For `θ ≥ 0`, `angleConst 𝕜 V θ ≤ 2 ^ (Module.finrank 𝕜 V) - 1`. -/
theorem angleConst_le_two_pow_sub_one {θ : ℝ} (hθ : 0 ≤ θ) :
    angleConst 𝕜 V θ ≤ (2 : ℝ) ^ Module.finrank 𝕜 V - 1 :=
  (angleConst_le_orthogonalConst 𝕜 V hθ).trans (orthogonalConst_le_two_pow_sub_one 𝕜 V)

/-- `unitBasisConst 𝕜 V ≤ 2 ^ (Module.finrank 𝕜 V) - 1`. -/
theorem unitBasisConst_le_two_pow_sub_one :
    unitBasisConst 𝕜 V ≤ (2 : ℝ) ^ Module.finrank 𝕜 V - 1 :=
  (unitBasisConst_le_orthogonalConst 𝕜 V).trans (orthogonalConst_le_two_pow_sub_one 𝕜 V)

end ExplicitTypeArgs

end NontrivialBounds

section DimOne

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- When `Module.finrank 𝕜 V = 1` and `0 ≤ θ`, `angleConst 𝕜 V θ = 1`. -/
theorem angleConst_eq_one_of_finrank_eq_one (hfin : Module.finrank 𝕜 V = 1) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    angleConst 𝕜 V θ = 1 := by
  have : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := 𝕜) (M := V) (by rw [hfin]; exact Nat.zero_lt_one)
  refine le_antisymm ?_ (one_le_angleConst 𝕜 V hθ)
  calc
    angleConst 𝕜 V θ ≤ (2 : ℝ) ^ Module.finrank 𝕜 V - 1 := angleConst_le_two_pow_sub_one 𝕜 V hθ
    _ = 1 := by rw [hfin]; norm_num

/-- When `Module.finrank 𝕜 V = 1`, `orthogonalConst 𝕜 V = 1`. -/
theorem orthogonalConst_eq_one_of_finrank_eq_one (hfin : Module.finrank 𝕜 V = 1) :
    orthogonalConst 𝕜 V = 1 := by
  rw [orthogonalConst_eq_angleConst_zero]; exact angleConst_eq_one_of_finrank_eq_one hfin le_rfl

/-- When `Module.finrank 𝕜 V = 1`, `unitBasisConst 𝕜 V = 1`. -/
theorem unitBasisConst_eq_one_of_finrank_eq_one (hfin : Module.finrank 𝕜 V = 1) :
    unitBasisConst 𝕜 V = 1 := by
  rw [unitBasisConst_eq_angleConst_one]; exact angleConst_eq_one_of_finrank_eq_one hfin zero_le_one

end DimOne

end Papers.arxiv_2303_03210
