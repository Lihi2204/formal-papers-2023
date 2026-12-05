module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems",
   arXiv:2304.01540 (v1), https://arxiv.org/abs/2304.01540v1, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.09.021. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2304_01540.NormalizedOperator

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Equilibrium Stability Transfer and Transverse Projective Sections

Formalization of Theorem 2 (, Section 4, lines 944–1052) of
U. A. Rozikov, S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time
dynamical systems* (`arXiv:2304.01540v1`).

We formalize attractiveness, Lyapunov stability, uniform stability, asymptotic stability, and
exponential stability for discrete-time operators in the basis `ℓ¹` norm, bridge them to the
canonical topological predicates `Dynamics.IsDiscreteLyapunovStableIn` and
`Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`, prove the radial scaling instability
obstructions on the ambient space `ℝ^{n+ν}` (`W^[t](c • z*) = c^(2^t) • z*`), introduce Lipschitz
positively projective transverse sections `σ : S^{n,ν} → ℝ₊^{n+ν}` through a normalizable fixed
point `z*`, prove the fundamental normalization perturbation inequality (4.11)–(4.12), and
establish all five stability-transfer implications (a)–(d) from `W` to `V` at `(ϖ(z*))⁻¹ • z*`.

## Main declarations

- `Papers.arxiv_2304_01540.GonosomalBasis.IsAttractiveOn`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStableOn`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsUniformlyStableOn`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsAsymptoticallyStableOn`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsExponentiallyStableOn`: discrete-time equilibrium
  stability predicates in the `ℓ¹` norm of `B`, bridged to `Dynamics.IsDiscreteLyapunovStableIn`
  and `Dynamics.IsDiscreteLocallyAsymptoticallyStableIn` via
  `isStableOn_iff_isUniformlyStableOn`, `isUniformlyStableOn_iff_isDiscreteLyapunovStableIn`,
  `isStableOn_iff_isDiscreteLyapunovStableIn`, and
  `isAsymptoticallyStableOn_iff_isDiscreteLocallyAsymptoticallyStableIn`.
- `Papers.arxiv_2304_01540.GonosomalBasis.not_isAttractiveOn_univ_of_ne_zero_isFixedPt`,
  `Papers.arxiv_2304_01540.GonosomalBasis.not_isStableOn_univ_of_ne_zero_isFixedPt`,
  `Papers.arxiv_2304_01540.GonosomalBasis.three_le_l1Norm_sub_of_mem_simplex_of_nonneg_isFixedPt`:
  radial scaling obstructions on `ℝ^{n+ν}` and `ℓ¹` separation `≥ 3` on `S^{n+ν-1}`.
- `Papers.arxiv_2304_01540.GonosomalBasis.IsProjectiveSectionThrough`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.l1Norm_iterate_normalizedOp_sub_le`:
  Lipschitz projective sections and fundamental normalization bound (4.11)–(4.12).
- `GonosomalBasis.IsStochastic.attractive_normalizedOp_of_section`,
  `GonosomalBasis.IsStochastic.stable_normalizedOp_of_section`,
  `GonosomalBasis.IsStochastic.uniformlyStable_normalizedOp_of_section`,
  `GonosomalBasis.IsStochastic.asymptoticallyStable_normalizedOp_of_section`,
  `GonosomalBasis.IsStochastic.exponentiallyStable_normalizedOp_of_section`,
  `GonosomalBasis.IsStochastic.isDiscreteLyapunovStableIn_normalizedOp_of_section`,
  `GonosomalBasis.IsStochastic.isDiscreteLocallyAsymptoticallyStableIn_normalizedOp_of_section`:
  Theorem 2(a)–(d).

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Theorem 2 (, lines 944–1052):
    `GonosomalBasis.not_isAttractiveOn_univ_of_ne_zero_isFixedPt`,
    `GonosomalBasis.not_isStableOn_univ_of_ne_zero_isFixedPt`,
    `GonosomalBasis.IsStochastic.l1Norm_iterate_normalizedOp_sub_le`,
    `GonosomalBasis.IsStochastic.attractive_normalizedOp_of_section`,
    `GonosomalBasis.IsStochastic.stable_normalizedOp_of_section`,
    `GonosomalBasis.IsStochastic.uniformlyStable_normalizedOp_of_section`,
    `GonosomalBasis.IsStochastic.asymptoticallyStable_normalizedOp_of_section`,
    `GonosomalBasis.IsStochastic.exponentiallyStable_normalizedOp_of_section`,
    `GonosomalBasis.IsStochastic.isDiscreteLyapunovStableIn_normalizedOp_of_section`,
    `GonosomalBasis.IsStochastic.isDiscreteLocallyAsymptoticallyStableIn_normalizedOp_of_section`

## Formalization Notes

In Theorem 2 (, lines 944–959), quadratic homogeneity
`W^[t](c • z*) = c^(2^t) • z*` implies that no nonzero fixed point `z*` of `W` is attractive or
Lyapunov stable on the full ambient space `ℝ^{n+ν}`, and `‖z - z*‖₁ ≥ 3` on `S^{n,ν}` since
`ϖ(z*) ≥ 4` and `ϖ(z) = 1`. Restricting `W` to a Lipschitz positively projective section
`σ : S^{n,ν} → ℝ₊^{n+ν}` through `z*` makes all five stability-transfer implications non-vacuous
via the inequalities (4.11)–(4.12) of the source proof (instantiated concretely in
`DominantLethal.lean`). Counterexamples are proved in `Counterexamples.lean` and documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

namespace GonosomalBasis

section StabilityDefs

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A] {n ν : ℕ}
  (B : GonosomalBasis ℝ A n ν)

/-- Attractiveness of an equilibrium point `zStar` of `f` on a domain `D` in the basis `ℓ¹` norm. -/
def IsAttractiveOn (f : A → A) (D : Set A) (zStar : A) : Prop :=
  ∃ ρ > 0, ∀ z ∈ D, B.l1Norm (z - zStar) < ρ →
    Filter.Tendsto (fun t ↦ B.l1Norm (f^[t] z - zStar)) Filter.atTop (nhds 0)

theorem isAttractiveOn_def (f : A → A) (D : Set A) (zStar : A) :
    B.IsAttractiveOn f D zStar =
      (∃ ρ > 0, ∀ z ∈ D, B.l1Norm (z - zStar) < ρ →
        Filter.Tendsto (fun t ↦ B.l1Norm (f^[t] z - zStar)) Filter.atTop (nhds 0)) := rfl

/-- Lyapunov stability of an equilibrium point `zStar` of `f` on `D` in the basis `ℓ¹` norm. -/
def IsStableOn (f : A → A) (D : Set A) (zStar : A) : Prop :=
  ∀ t₀ : ℕ, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ D, B.l1Norm (z - zStar) < δ →
    ∀ t ≥ t₀, B.l1Norm (f^[t] z - zStar) < ε

theorem isStableOn_def (f : A → A) (D : Set A) (zStar : A) :
    B.IsStableOn f D zStar =
      (∀ t₀ : ℕ, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ D, B.l1Norm (z - zStar) < δ →
        ∀ t ≥ t₀, B.l1Norm (f^[t] z - zStar) < ε) := rfl

/-- Uniform Lyapunov stability of an equilibrium point `zStar` of `f` on `D` in the basis `ℓ¹`
norm. -/
def IsUniformlyStableOn (f : A → A) (D : Set A) (zStar : A) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z ∈ D, B.l1Norm (z - zStar) < δ →
    ∀ t : ℕ, B.l1Norm (f^[t] z - zStar) < ε

theorem isUniformlyStableOn_def (f : A → A) (D : Set A) (zStar : A) :
    B.IsUniformlyStableOn f D zStar =
      (∀ ε > 0, ∃ δ > 0, ∀ z ∈ D, B.l1Norm (z - zStar) < δ →
        ∀ t : ℕ, B.l1Norm (f^[t] z - zStar) < ε) := rfl

/-- Asymptotic stability (attractiveness together with Lyapunov stability) of `zStar` on `D`. -/
def IsAsymptoticallyStableOn (f : A → A) (D : Set A) (zStar : A) : Prop :=
  B.IsAttractiveOn f D zStar ∧ B.IsStableOn f D zStar

theorem isAsymptoticallyStableOn_def (f : A → A) (D : Set A) (zStar : A) :
    B.IsAsymptoticallyStableOn f D zStar =
      (B.IsAttractiveOn f D zStar ∧ B.IsStableOn f D zStar) := rfl

/-- Exponential stability of an equilibrium point `zStar` of `f` on `D` in the basis `ℓ¹` norm. -/
def IsExponentiallyStableOn (f : A → A) (D : Set A) (zStar : A) : Prop :=
  ∀ t₀ : ℕ, ∃ δ > 0, ∃ M > 0, ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ z ∈ D, B.l1Norm (z - zStar) ≤ δ →
      ∀ t ≥ t₀, B.l1Norm (f^[t] z - zStar) ≤ M * η ^ t * B.l1Norm (z - zStar)

theorem isExponentiallyStableOn_def (f : A → A) (D : Set A) (zStar : A) :
    B.IsExponentiallyStableOn f D zStar =
      (∀ t₀ : ℕ, ∃ δ > 0, ∃ M > 0, ∃ η : ℝ, 0 < η ∧ η < 1 ∧
        ∀ z ∈ D, B.l1Norm (z - zStar) ≤ δ →
          ∀ t ≥ t₀, B.l1Norm (f^[t] z - zStar) ≤ M * η ^ t * B.l1Norm (z - zStar)) :=
  rfl

/-- For an autonomous discrete-time map `f`, Lyapunov stability on `D` is equivalent to uniform
Lyapunov stability on `D`. -/
theorem isStableOn_iff_isUniformlyStableOn {f : A → A} {D : Set A} {zStar : A} :
    B.IsStableOn f D zStar ↔ B.IsUniformlyStableOn f D zStar :=
  ⟨fun h ε hε ↦ by
      obtain ⟨δ, hδ, hb⟩ := h 0 ε hε
      exact ⟨δ, hδ, fun z hz hd t ↦ hb z hz hd t (Nat.zero_le t)⟩,
   fun h _ ε hε ↦ by
      obtain ⟨δ, hδ, hb⟩ := h ε hε
      exact ⟨δ, hδ, fun z hz hd t _ ↦ hb z hz hd t⟩⟩

/-- Exponential stability on `D` implies uniform Lyapunov stability on `D`. -/
theorem IsExponentiallyStableOn.isUniformlyStableOn {B : GonosomalBasis ℝ A n ν}
    {f : A → A} {D : Set A} {zStar : A} (hexp : B.IsExponentiallyStableOn f D zStar) :
    B.IsUniformlyStableOn f D zStar := by
  intro ε hε
  obtain ⟨δ, hδ, M, hM, η, hη0, hη1, hW⟩ := hexp 0
  refine ⟨min δ (ε / (M + 1)), lt_min hδ (div_pos hε (by linarith)), fun z hz hdist t ↦ ?_⟩
  have hle_δ : B.l1Norm (z - zStar) ≤ δ := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have hlt_M : B.l1Norm (z - zStar) < ε / (M + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hpow : η ^ t ≤ 1 := pow_le_one₀ hη0.le hη1.le
  calc B.l1Norm (f^[t] z - zStar)
      ≤ M * η ^ t * B.l1Norm (z - zStar) := hW z hz hle_δ t (Nat.zero_le t)
    _ ≤ M * 1 * B.l1Norm (z - zStar) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM.le) (B.l1Norm_nonneg _)
    _ ≤ (M + 1) * B.l1Norm (z - zStar) := by
        nlinarith [B.l1Norm_nonneg (z - zStar)]
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hlt_M (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Exponential stability on `D` implies Lyapunov stability on `D`. -/
theorem IsExponentiallyStableOn.isStableOn {B : GonosomalBasis ℝ A n ν}
    {f : A → A} {D : Set A} {zStar : A} (hexp : B.IsExponentiallyStableOn f D zStar) :
    B.IsStableOn f D zStar :=
  B.isStableOn_iff_isUniformlyStableOn.mpr hexp.isUniformlyStableOn

/-- A *Lipschitz positively projective transverse section* `σ : A → A` through a normalizable fixed
point `zStar` over `S^{n,ν}` lifts each `z ∈ S^{n,ν}` near `u* = (ϖ(zStar))⁻¹ • zStar` to a
positive ray representative `σ(z) ∈ ℝ₊^{n+ν}` satisfying `(ϖ(σ(z)))⁻¹ • σ(z) = z`,
`σ(u*) = zStar`, and `‖σ(z) - zStar‖₁ ≤ L ‖z - u*‖₁`. -/
structure IsProjectiveSectionThrough (σ : A → A) (zStar : A) : Prop where
  /-- Basepoint compatibility `σ((ϖ(zStar))⁻¹ • zStar) = zStar`. -/
  map_basepoint : σ ((B.weight zStar)⁻¹ • zStar) = zStar
  /-- Local cone, positive-weight, ray-section, and Lipschitz regularity near `u*`. -/
  exists_radius_lipschitz :
    ∃ r₀ > 0, ∃ L > 0, ∀ z ∈ B.interiorSimplex,
      B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) ≤ r₀ →
        σ z ∈ B.nonnegCone ∧ 0 < B.weight (σ z) ∧
          (B.weight (σ z))⁻¹ • σ z = z ∧
          B.l1Norm (σ z - zStar) ≤ L * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar)

end StabilityDefs

section TopologicalStabilityBridge

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A]
  {n ν : ℕ} (B : GonosomalBasis ℝ A n ν)

/-- Canonical continuous linear equivalence between `A` and `PiLp 1 (fun _ : Fin n ⊕ Fin ν ↦ ℝ)`
induced by the gonosomal basis `B`. -/
noncomputable def toPiLpOneCLE : A ≃L[ℝ] PiLp 1 (fun _ : Fin n ⊕ Fin ν ↦ ℝ) := by
  have : FiniteDimensional ℝ A := Module.Finite.of_basis B.basis
  exact (B.basis.equivFun.trans (WithLp.linearEquiv 1 ℝ (Fin n ⊕ Fin ν → ℝ)).symm
    ).toContinuousLinearEquiv

private lemma norm_toPiLpOneCLE (z : A) : ‖B.toPiLpOneCLE z‖ = B.l1Norm z := by
  have h1 := PiLp.norm_eq_of_nat (p := 1) 1 (by norm_num) (B.toPiLpOneCLE z)
  simpa [Fintype.sum_sum_type, Real.norm_eq_abs, l1Norm_def, femaleCoord_def, maleCoord_def,
    toPiLpOneCLE] using h1

private lemma norm_toPiLpOneCLE_sub (x y : A) :
    ‖B.toPiLpOneCLE x - B.toPiLpOneCLE y‖ = B.l1Norm (x - y) := by
  rw [← map_sub, B.norm_toPiLpOneCLE]

/-- On any Hausdorff topological `ℝ`-algebra admitting a gonosomal basis `B`, `IsUniformlyStableOn`
is equivalent to `Dynamics.IsDiscreteLyapunovStableIn`. -/
theorem isUniformlyStableOn_iff_isDiscreteLyapunovStableIn {f : A → A} {D : Set A} {zStar : A} :
    B.IsUniformlyStableOn f D zStar ↔ Dynamics.IsDiscreteLyapunovStableIn f D zStar := by
  let e := B.toPiLpOneCLE.toHomeomorph
  let g : PiLp 1 (fun _ : Fin n ⊕ Fin ν ↦ ℝ) → PiLp 1 (fun _ : Fin n ⊕ Fin ν ↦ ℝ) :=
    fun u ↦ e (f (e.symm u))
  have hconj : Function.Semiconj e f g := fun x ↦ by simp [g]
  have hiter : ∀ (t : ℕ) (x : A), g^[t] (e x) = e (f^[t] x) := fun t x ↦
    (hconj.iterate_right t x).symm
  rw [← Dynamics.isDiscreteLyapunovStableIn_homeomorph_iff e hconj,
    Dynamics.isDiscreteLyapunovStableIn_iff_norm, isUniformlyStableOn_def]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hdist n
    rw [hiter n z]
    have hd : B.l1Norm (z - zStar) < δ := by simpa [e, B.norm_toPiLpOneCLE_sub] using hdist
    simpa [e, B.norm_toPiLpOneCLE_sub] using hb z hz hd n
  · obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ, hδ, fun z hz hdist t ↦ ?_⟩
    have hd : ‖e z - e zStar‖ < δ := by simpa [e, B.norm_toPiLpOneCLE_sub] using hdist
    have ht := hb (e z) ⟨z, hz, rfl⟩ hd t
    rw [hiter t z] at ht
    simpa [e, B.norm_toPiLpOneCLE_sub] using ht

/-- On any Hausdorff topological `ℝ`-algebra admitting a gonosomal basis `B`, `IsStableOn` is
equivalent to `Dynamics.IsDiscreteLyapunovStableIn`. -/
theorem isStableOn_iff_isDiscreteLyapunovStableIn {f : A → A} {D : Set A} {zStar : A} :
    B.IsStableOn f D zStar ↔ Dynamics.IsDiscreteLyapunovStableIn f D zStar :=
  B.isStableOn_iff_isUniformlyStableOn.trans B.isUniformlyStableOn_iff_isDiscreteLyapunovStableIn

/-- On any Hausdorff topological `ℝ`-algebra admitting a gonosomal basis `B`,
`IsAsymptoticallyStableOn` is equivalent to `Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`. -/
theorem isAsymptoticallyStableOn_iff_isDiscreteLocallyAsymptoticallyStableIn
    {f : A → A} {D : Set A} {zStar : A} :
    B.IsAsymptoticallyStableOn f D zStar ↔
      Dynamics.IsDiscreteLocallyAsymptoticallyStableIn f D zStar := by
  let e := B.toPiLpOneCLE.toHomeomorph
  let g : PiLp 1 (fun _ : Fin n ⊕ Fin ν ↦ ℝ) → PiLp 1 (fun _ : Fin n ⊕ Fin ν ↦ ℝ) :=
    fun u ↦ e (f (e.symm u))
  have hconj : Function.Semiconj e f g := fun x ↦ by simp [g]
  have hiter : ∀ (t : ℕ) (x : A), g^[t] (e x) = e (f^[t] x) := fun t x ↦
    (hconj.iterate_right t x).symm
  rw [isAsymptoticallyStableOn_def, and_comm, B.isStableOn_iff_isDiscreteLyapunovStableIn,
    ← Dynamics.isDiscreteLocallyAsymptoticallyStableIn_homeomorph_iff e hconj,
    Dynamics.isDiscreteLocallyAsymptoticallyStableIn_iff_norm,
    ← Dynamics.isDiscreteLyapunovStableIn_iff_norm,
    Dynamics.isDiscreteLyapunovStableIn_homeomorph_iff e hconj]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨ρ, hρ, hattr⟩ ↦ ⟨ρ, hρ, ?_⟩, fun ⟨ρ, hρ, hattr⟩ ↦ ⟨ρ, hρ, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩ hdist
    have hd : B.l1Norm (z - zStar) < ρ := by simpa [e, B.norm_toPiLpOneCLE_sub] using hdist
    have ht := hattr z hz hd
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (ht.congr fun n ↦ ?_)
    rw [hiter n z]
    simpa [e] using (B.norm_toPiLpOneCLE_sub (f^[n] z) zStar).symm
  · intro z hz hdist
    have hd : ‖e z - e zStar‖ < ρ := by simpa [e, B.norm_toPiLpOneCLE_sub] using hdist
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp (hattr (e z) ⟨z, hz, rfl⟩ hd)
    refine ht.congr fun n ↦ ?_
    rw [hiter n z]
    simpa [e] using B.norm_toPiLpOneCLE_sub (f^[n] z) zStar

end TopologicalStabilityBridge

section StabilityTransfer

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {n ν : ℕ} (B : GonosomalBasis ℝ A n ν)

/-- Every point `z ∈ S^{n+ν-1}` has `ℓ¹` distance at least `3` from any nonzero non-negative fixed
point `zStar` of `gonosomalOp`. -/
theorem three_le_l1Norm_sub_of_mem_simplex_of_nonneg_isFixedPt {z zStar : A}
    (hz : z ∈ B.simplex) (hzs : zStar ∈ B.nonnegCone) (hne : zStar ≠ 0)
    (hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar) :
    3 ≤ B.l1Norm (z - zStar) := by
  have h4 := B.four_le_weight_of_nonneg_isFixedPt hzs hne hfix
  have habs := B.abs_weight_sub_le_l1Norm z zStar
  rw [hz.2] at habs
  have hle : B.weight zStar - 1 ≤ |1 - B.weight zStar| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- Radial instability obstruction: no nonzero fixed point `zStar` of `gonosomalOp` is attractive
on the full ambient space `Set.univ`. -/
theorem not_isAttractiveOn_univ_of_ne_zero_isFixedPt {zStar : A} (hne : zStar ≠ 0)
    (hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar) :
    ¬ B.IsAttractiveOn (gonosomalOp (K := ℝ)) Set.univ zStar := by
  rintro ⟨ρ, hρ, hattr⟩
  have hnorm_pos : 0 < B.l1Norm zStar :=
    lt_of_le_of_ne (B.l1Norm_nonneg zStar) fun h ↦ hne (B.l1Norm_eq_zero_iff.mp h.symm)
  let c : ℝ := max (1 / 2) (1 - ρ / (2 * B.l1Norm zStar))
  have hc_pos : 0 ≤ c := le_trans (by norm_num) (le_max_left _ _)
  have hc_lt_one : c < 1 := by
    refine max_lt (by norm_num) ?_
    have : 0 < ρ / (2 * B.l1Norm zStar) := div_pos hρ (by positivity)
    linarith
  have hdist : B.l1Norm (c • zStar - zStar) < ρ := by
    have hsub : c • zStar - zStar = (c - 1) • zStar := by rw [sub_smul, one_smul]
    rw [hsub, B.l1Norm_smul, abs_of_neg (by linarith), neg_sub]
    have hc_ge : 1 - ρ / (2 * B.l1Norm zStar) ≤ c := le_max_right _ _
    have hle : (1 - c) * B.l1Norm zStar ≤ (ρ / (2 * B.l1Norm zStar)) * B.l1Norm zStar :=
      mul_le_mul_of_nonneg_right (by linarith) hnorm_pos.le
    have hsimp : (ρ / (2 * B.l1Norm zStar)) * B.l1Norm zStar = ρ / 2 := by
      field_simp [hnorm_pos.ne']
    linarith
  have htend := hattr (c • zStar) (Set.mem_univ _) hdist
  have hiter : (fun t ↦ B.l1Norm ((gonosomalOp (K := ℝ))^[t] (c • zStar) - zStar)) =
      fun t : ℕ ↦ (1 - c ^ (2 ^ t)) * B.l1Norm zStar := by
    ext t
    rw [gonosomalOp_iterate_smul_of_isFixedPt hfix c t]
    have hsub : (c ^ (2 ^ t)) • zStar - zStar = (c ^ (2 ^ t) - 1) • zStar := by
      rw [sub_smul, one_smul]
    have hpow_lt : c ^ (2 ^ t) ≤ 1 := pow_le_one₀ hc_pos hc_lt_one.le
    rw [hsub, B.l1Norm_smul, abs_of_nonpos (by linarith), neg_sub]
  rw [hiter] at htend
  have hc_tend : Filter.Tendsto (fun t : ℕ ↦ (1 - c ^ (2 ^ t)) * B.l1Norm zStar) Filter.atTop
      (nhds (B.l1Norm zStar)) := by
    have hpow : Filter.Tendsto (fun t : ℕ ↦ c ^ (2 ^ t)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos hc_lt_one).comp
        (Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const (B.l1Norm zStar)
  exact hnorm_pos.ne' (tendsto_nhds_unique htend hc_tend).symm

/-- Radial instability obstruction: no nonzero fixed point `zStar` of `gonosomalOp` is Lyapunov
stable on the full ambient space `Set.univ`. -/
theorem not_isStableOn_univ_of_ne_zero_isFixedPt {zStar : A} (hne : zStar ≠ 0)
    (hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar) :
    ¬ B.IsStableOn (gonosomalOp (K := ℝ)) Set.univ zStar := by
  intro hstab
  have hnorm_pos : 0 < B.l1Norm zStar :=
    lt_of_le_of_ne (B.l1Norm_nonneg zStar) fun h ↦ hne (B.l1Norm_eq_zero_iff.mp h.symm)
  obtain ⟨δ, hδ, hball⟩ := hstab 0 (B.l1Norm zStar) hnorm_pos
  let c : ℝ := 1 + δ / (2 * B.l1Norm zStar)
  have hc_gt : 1 < c := by
    have : 0 < δ / (2 * B.l1Norm zStar) := div_pos hδ (by positivity)
    linarith
  have hdist : B.l1Norm (c • zStar - zStar) < δ := by
    have hsub : c • zStar - zStar = (c - 1) • zStar := by rw [sub_smul, one_smul]
    rw [hsub, B.l1Norm_smul, abs_of_pos (by linarith)]
    have hsimp : (c - 1) * B.l1Norm zStar = δ / 2 := by
      dsimp [c]
      field_simp [hnorm_pos.ne']
      ring
    linarith
  have hbound : ∀ t : ℕ, (c ^ (2 ^ t) - 1) * B.l1Norm zStar < B.l1Norm zStar := fun t ↦ by
    have hb := hball (c • zStar) (Set.mem_univ _) hdist t (Nat.zero_le t)
    rw [gonosomalOp_iterate_smul_of_isFixedPt hfix c t] at hb
    have hsub : (c ^ (2 ^ t)) • zStar - zStar = (c ^ (2 ^ t) - 1) • zStar := by
      rw [sub_smul, one_smul]
    have h1 : 1 ≤ c ^ (2 ^ t) := one_le_pow₀ hc_gt.le
    rwa [hsub, B.l1Norm_smul, abs_of_nonneg (by linarith)] at hb
  have htend : Filter.Tendsto (fun t : ℕ ↦ c ^ (2 ^ t)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hc_gt).comp
      (Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id)
  obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop 2).exists
  have hlt := hbound t
  nlinarith

/-- Fundamental normalization perturbation estimate: for `w ∈ ℝ₊^{n+ν}` and a normalizable fixed
point `zStar ∈ ℝ₊^{n+ν}` of `W`, whenever `‖W^[t](w) - zStar‖₁ ≤ C < ϖ(zStar)` (with `t ≥ 1`), one
has `ϖ(W^[t](w)) ≥ ϖ(zStar) - C > 0` and
`‖V^[t]((ϖ(w))⁻¹ • w) - (ϖ(zStar))⁻¹ • zStar‖₁ ≤ 2 C / (ϖ(zStar) - C)`. -/
theorem IsStochastic.l1Norm_iterate_normalizedOp_sub_le {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {zStar w : A} (hzs : zStar ∈ B.normalizableFixedPoints)
    (hw_nn : w ∈ B.nonnegCone) (hw_pos : 0 < B.weight w) {t : ℕ} (ht : 1 ≤ t)
    {C : ℝ} (hC_lt : C < B.weight zStar)
    (herr : B.l1Norm ((gonosomalOp (K := ℝ))^[t] w - zStar) ≤ C) :
    B.l1Norm (B.normalizedOp^[t] ((B.weight w)⁻¹ • w) - (B.weight zStar)⁻¹ • zStar) ≤
      2 * C / (B.weight zStar - C) := by
  have habs : |B.weight ((gonosomalOp (K := ℝ))^[t] w) - B.weight zStar| ≤
      B.l1Norm ((gonosomalOp (K := ℝ))^[t] w - zStar) :=
    B.abs_weight_sub_le_l1Norm _ _
  have hwt_lower : B.weight zStar - C ≤ B.weight ((gonosomalOp (K := ℝ))^[t] w) := by
    have := neg_abs_le (B.weight ((gonosomalOp (K := ℝ))^[t] w) - B.weight zStar)
    linarith
  have hwt_pos : 0 < B.weight ((gonosomalOp (K := ℝ))^[t] w) := by linarith
  have hV_scale : B.normalizedOp^[t] ((B.weight w)⁻¹ • w) =
      (B.weight ((gonosomalOp (K := ℝ))^[t] w))⁻¹ • (gonosomalOp (K := ℝ))^[t] w := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Function.iterate_succ_apply, B.normalizedOp_smul (inv_ne_zero hw_pos.ne'),
      ← Function.iterate_succ_apply, hB.iterate_normalizedOp_eq_of_pos hw_nn (by omega) hwt_pos.ne']
  rw [hV_scale]
  set wt := B.weight ((gonosomalOp (K := ℝ))^[t] w)
  set ws := B.weight zStar
  have hsplit : wt⁻¹ • (gonosomalOp (K := ℝ))^[t] w - ws⁻¹ • zStar =
      wt⁻¹ • ((gonosomalOp (K := ℝ))^[t] w - zStar) + (wt⁻¹ - ws⁻¹) • zStar := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  have htri := B.l1Norm_triangle (wt⁻¹ • ((gonosomalOp (K := ℝ))^[t] w - zStar))
      ((wt⁻¹ - ws⁻¹) • zStar)
  rw [B.l1Norm_smul, B.l1Norm_smul, abs_of_pos (inv_pos.mpr hwt_pos),
    B.l1Norm_eq_weight_of_mem_nonnegCone hzs.1] at htri
  have hws_pos : 0 < ws := hzs.2.1
  have hinv_diff : |wt⁻¹ - ws⁻¹| * ws = |ws - wt| / wt := by
    have hdiff : wt⁻¹ - ws⁻¹ = (ws - wt) / (wt * ws) := by
      field_simp [hwt_pos.ne', hws_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hwt_pos hws_pos)]
    field_simp [hwt_pos.ne', hws_pos.ne']
  have habs' : |ws - wt| ≤ C := by rw [abs_sub_comm]; linarith
  have hsum_le : wt⁻¹ * B.l1Norm ((gonosomalOp (K := ℝ))^[t] w - zStar) + |wt⁻¹ - ws⁻¹| * ws ≤
      2 * C / wt := by
    rw [hinv_diff]
    have h1 : wt⁻¹ * B.l1Norm ((gonosomalOp (K := ℝ))^[t] w - zStar) ≤ C / wt := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hwt_pos.le)
    have h2 : |ws - wt| / wt ≤ C / wt := div_le_div_of_nonneg_right habs' hwt_pos.le
    have h2C : C / wt + C / wt = 2 * C / wt := by ring
    linarith
  have hC_nn : 0 ≤ 2 * C := by linarith [B.l1Norm_nonneg ((gonosomalOp (K := ℝ))^[t] w - zStar)]
  have hdenom : 2 * C / wt ≤ 2 * C / (ws - C) :=
    div_le_div_of_nonneg_left hC_nn (by linarith) hwt_lower
  linarith

/-- Attractiveness of `zStar` for `W` along a projective section `σ` implies attractiveness of
`(ϖ(zStar))⁻¹ • zStar` for `V` on `S^{n,ν}`. -/
theorem IsStochastic.attractive_normalizedOp_of_section {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {σ : A → A} {zStar : A}
    (hzs : zStar ∈ B.normalizableFixedPoints)
    (hsec : B.IsProjectiveSectionThrough σ zStar)
    (hattr : B.IsAttractiveOn (gonosomalOp (K := ℝ)) (σ '' B.interiorSimplex) zStar) :
    B.IsAttractiveOn B.normalizedOp B.interiorSimplex ((B.weight zStar)⁻¹ • zStar) := by
  obtain ⟨ρ, hρ, hW⟩ := hattr
  obtain ⟨r₀, hr₀, L, hL, hreg⟩ := hsec.exists_radius_lipschitz
  refine ⟨min r₀ (ρ / L), lt_min hr₀ (div_pos hρ hL), fun z hz hdist ↦ ?_⟩
  have hle_r₀ : B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) ≤ r₀ :=
    le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  obtain ⟨hσ_nn, hσ_pos, hσ_proj, hσ_lip⟩ := hreg z hz hle_r₀
  have hσ_dist : B.l1Norm (σ z - zStar) < ρ := by
    have hlt : B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) < ρ / L :=
      lt_of_lt_of_le hdist (min_le_right _ _)
    calc B.l1Norm (σ z - zStar)
        ≤ L * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) := hσ_lip
      _ < L * (ρ / L) := mul_lt_mul_of_pos_left hlt hL
      _ = ρ := mul_div_cancel₀ ρ hL.ne'
  have htendW := hW (σ z) ⟨z, hz, rfl⟩ hσ_dist
  have h4 : 4 ≤ B.weight zStar :=
    B.four_le_weight_of_nonneg_isFixedPt hzs.1
      ((B.weight_pos_iff_ne_zero_of_mem_nonnegCone hzs.1).mp hzs.2.1) hzs.2.2
  rw [Metric.tendsto_atTop] at htendW ⊢
  intro ε hε
  let ε' := min (ε / 2) 1
  have hε'_pos : 0 < ε' := lt_min (by linarith) zero_lt_one
  obtain ⟨N, hN⟩ := htendW ε' hε'_pos
  refine ⟨max N 1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right N 1) ht
  have htN : N ≤ t := le_trans (le_max_left N 1) ht
  have herr : B.l1Norm ((gonosomalOp (K := ℝ))^[t] (σ z) - zStar) ≤ ε' := by
    have hd := hN t htN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (B.l1Norm_nonneg _)] at hd
    exact hd.le
  have hε'_lt : ε' < B.weight zStar := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hV := hB.l1Norm_iterate_normalizedOp_sub_le hzs hσ_nn hσ_pos ht1 hε'_lt herr
  rw [hσ_proj] at hV
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (B.l1Norm_nonneg _)]
  have hdenom : 3 ≤ B.weight zStar - ε' := by
    have : ε' ≤ 1 := min_le_right _ _
    linarith
  have h2ε' : 2 * ε' / (B.weight zStar - ε') < ε := by
    have hε'_nn : 0 ≤ 2 * ε' := by positivity
    have h1 : 2 * ε' / (B.weight zStar - ε') ≤ 2 * ε' / 3 :=
      div_le_div_of_nonneg_left hε'_nn (by norm_num) hdenom
    have h2 : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  exact lt_of_le_of_lt hV h2ε'

/-- Lyapunov stability of `zStar` for `W` along `σ` implies Lyapunov stability of
`(ϖ(zStar))⁻¹ • zStar` for `V` on `S^{n,ν}`. -/
theorem IsStochastic.stable_normalizedOp_of_section {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {σ : A → A} {zStar : A}
    (hzs : zStar ∈ B.normalizableFixedPoints)
    (hsec : B.IsProjectiveSectionThrough σ zStar)
    (hstab : B.IsStableOn (gonosomalOp (K := ℝ)) (σ '' B.interiorSimplex) zStar) :
    B.IsStableOn B.normalizedOp B.interiorSimplex ((B.weight zStar)⁻¹ • zStar) := by
  intro t₀ ε hε
  let ε₁ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  obtain ⟨δ, hδ, hW⟩ := hstab t₀ ε₁ hε₁_pos
  obtain ⟨r₀, hr₀, L, hL, hreg⟩ := hsec.exists_radius_lipschitz
  refine ⟨min (min r₀ ε) (δ / L), lt_min (lt_min hr₀ hε) (div_pos hδ hL), fun z hz hdist t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  · have hle_r₀ : B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) ≤ r₀ :=
      le_of_lt (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _)))
    obtain ⟨hσ_nn, hσ_pos, hσ_proj, hσ_lip⟩ := hreg z hz hle_r₀
    have hσ_dist : B.l1Norm (σ z - zStar) < δ := by
      have hlt : B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) < δ / L :=
        lt_of_lt_of_le hdist (min_le_right _ _)
      calc B.l1Norm (σ z - zStar)
          ≤ L * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) := hσ_lip
        _ < L * (δ / L) := mul_lt_mul_of_pos_left hlt hL
        _ = δ := mul_div_cancel₀ δ hL.ne'
    have herr_lt := hW (σ z) ⟨z, hz, rfl⟩ hσ_dist t ht
    have h4 : 4 ≤ B.weight zStar :=
      B.four_le_weight_of_nonneg_isFixedPt hzs.1
        ((B.weight_pos_iff_ne_zero_of_mem_nonnegCone hzs.1).mp hzs.2.1) hzs.2.2
    have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
    have hV := hB.l1Norm_iterate_normalizedOp_sub_le hzs hσ_nn hσ_pos ht_pos
      (by linarith) herr_lt.le
    rw [hσ_proj] at hV
    have hle : 2 * ε₁ / (B.weight zStar - ε₁) ≤ 2 * ε₁ / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hε₁_leε : ε₁ ≤ ε := min_le_left _ _
    linarith

/-- Uniform Lyapunov stability of `zStar` for `W` along `σ` implies uniform Lyapunov stability of
`(ϖ(zStar))⁻¹ • zStar` for `V` on `S^{n,ν}`. -/
theorem IsStochastic.uniformlyStable_normalizedOp_of_section {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {σ : A → A} {zStar : A}
    (hzs : zStar ∈ B.normalizableFixedPoints)
    (hsec : B.IsProjectiveSectionThrough σ zStar)
    (hustab : B.IsUniformlyStableOn (gonosomalOp (K := ℝ)) (σ '' B.interiorSimplex) zStar) :
    B.IsUniformlyStableOn B.normalizedOp B.interiorSimplex ((B.weight zStar)⁻¹ • zStar) :=
  B.isStableOn_iff_isUniformlyStableOn.mp
    (hB.stable_normalizedOp_of_section hzs hsec (B.isStableOn_iff_isUniformlyStableOn.mpr hustab))

/-- Asymptotic stability of `zStar` for `W` along `σ` implies asymptotic stability of
`(ϖ(zStar))⁻¹ • zStar` for `V` on `S^{n,ν}`. -/
theorem IsStochastic.asymptoticallyStable_normalizedOp_of_section {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {σ : A → A} {zStar : A}
    (hzs : zStar ∈ B.normalizableFixedPoints)
    (hsec : B.IsProjectiveSectionThrough σ zStar)
    (hasymp : B.IsAsymptoticallyStableOn (gonosomalOp (K := ℝ)) (σ '' B.interiorSimplex) zStar) :
    B.IsAsymptoticallyStableOn B.normalizedOp B.interiorSimplex ((B.weight zStar)⁻¹ • zStar) :=
  ⟨hB.attractive_normalizedOp_of_section hzs hsec hasymp.1,
    hB.stable_normalizedOp_of_section hzs hsec hasymp.2⟩

/-- Exponential stability of `zStar` for `W` along `σ` implies exponential stability of
`(ϖ(zStar))⁻¹ • zStar` for `V` on `S^{n,ν}`. -/
theorem IsStochastic.exponentiallyStable_normalizedOp_of_section {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {σ : A → A} {zStar : A}
    (hzs : zStar ∈ B.normalizableFixedPoints)
    (hsec : B.IsProjectiveSectionThrough σ zStar)
    (hexp : B.IsExponentiallyStableOn (gonosomalOp (K := ℝ)) (σ '' B.interiorSimplex) zStar) :
    B.IsExponentiallyStableOn B.normalizedOp B.interiorSimplex ((B.weight zStar)⁻¹ • zStar) := by
  intro t₀
  obtain ⟨δ, hδ, M, hM, η, hη0, hη1, hW⟩ := hexp t₀
  obtain ⟨r₀, hr₀, L, hL, hreg⟩ := hsec.exists_radius_lipschitz
  have hML : 0 < M * L := mul_pos hM hL
  let δ' := min r₀ (min (δ / L) (1 / (M * L)))
  have hδ'_pos : 0 < δ' := lt_min hr₀ (lt_min (div_pos hδ hL) (div_pos zero_lt_one hML))
  let M' := max 1 (M * L)
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M * L))
  refine ⟨δ', hδ'_pos, M', hM'_pos, η, hη0, hη1, fun z hz hdist t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [Function.iterate_zero_apply, pow_zero, mul_one]
    have h1 : 1 ≤ M' := le_max_left 1 (M * L)
    calc B.l1Norm (z - (B.weight zStar)⁻¹ • zStar)
        = 1 * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) := (one_mul _).symm
      _ ≤ M' * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) :=
          mul_le_mul_of_nonneg_right h1 (B.l1Norm_nonneg _)
  · have hle_r₀ : B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) ≤ r₀ :=
      le_trans hdist (min_le_left _ _)
    obtain ⟨hσ_nn, hσ_pos, hσ_proj, hσ_lip⟩ := hreg z hz hle_r₀
    have hle_δL : B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) ≤ δ / L :=
      le_trans hdist (le_trans (min_le_right _ _) (min_le_left _ _))
    have hle_ML : B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) ≤ 1 / (M * L) :=
      le_trans hdist (le_trans (min_le_right _ _) (min_le_right _ _))
    have hσ_dist : B.l1Norm (σ z - zStar) ≤ δ := by
      calc B.l1Norm (σ z - zStar)
          ≤ L * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) := hσ_lip
        _ ≤ L * (δ / L) := mul_le_mul_of_nonneg_left hle_δL hL.le
        _ = δ := mul_div_cancel₀ δ hL.ne'
    have hW_exp := hW (σ z) ⟨z, hz, rfl⟩ hσ_dist t ht
    let C := M * η ^ t * B.l1Norm (σ z - zStar)
    have hpow_le : η ^ t ≤ 1 := pow_le_one₀ hη0.le hη1.le
    have hC_le1 : C ≤ 1 := by
      calc M * η ^ t * B.l1Norm (σ z - zStar)
          ≤ M * 1 * (L * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hM.le) hσ_lip (B.l1Norm_nonneg _)
              (by positivity)
        _ = (M * L) * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) := by ring
        _ ≤ (M * L) * (1 / (M * L)) := mul_le_mul_of_nonneg_left hle_ML hML.le
        _ = 1 := mul_one_div_cancel hML.ne'
    have h4 : 4 ≤ B.weight zStar :=
      B.four_le_weight_of_nonneg_isFixedPt hzs.1
        ((B.weight_pos_iff_ne_zero_of_mem_nonnegCone hzs.1).mp hzs.2.1) hzs.2.2
    have hV := hB.l1Norm_iterate_normalizedOp_sub_le hzs hσ_nn hσ_pos ht_pos (by linarith) hW_exp
    rw [hσ_proj] at hV
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg hM.le (pow_nonneg hη0.le t)) (B.l1Norm_nonneg _)
    have hdiv_le : 2 * C / (B.weight zStar - C) ≤ C := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hML_le : M * L ≤ M' := le_max_right 1 (M * L)
    have hC_lip : C ≤ M' * η ^ t * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) := by
      calc M * η ^ t * B.l1Norm (σ z - zStar)
          ≤ M * η ^ t * (L * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar)) :=
            mul_le_mul_of_nonneg_left hσ_lip (mul_nonneg hM.le (pow_nonneg hη0.le t))
        _ = (M * L) * (η ^ t * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar)) := by ring
        _ ≤ M' * (η ^ t * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar)) :=
            mul_le_mul_of_nonneg_right hML_le
              (mul_nonneg (pow_nonneg hη0.le t) (B.l1Norm_nonneg _))
        _ = M' * η ^ t * B.l1Norm (z - (B.weight zStar)⁻¹ • zStar) := (mul_assoc _ _ _).symm
    linarith

/-- Topological Lyapunov stability transfer along a projective section `σ` in terms of
`Dynamics.IsDiscreteLyapunovStableIn`. -/
theorem IsStochastic.isDiscreteLyapunovStableIn_normalizedOp_of_section
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A]
    {B : GonosomalBasis ℝ A n ν} (hB : B.IsStochastic) {σ : A → A} {zStar : A}
    (hzs : zStar ∈ B.normalizableFixedPoints) (hsec : B.IsProjectiveSectionThrough σ zStar)
    (hstab : Dynamics.IsDiscreteLyapunovStableIn (gonosomalOp (K := ℝ))
      (σ '' B.interiorSimplex) zStar) :
    Dynamics.IsDiscreteLyapunovStableIn B.normalizedOp B.interiorSimplex
      ((B.weight zStar)⁻¹ • zStar) :=
  B.isUniformlyStableOn_iff_isDiscreteLyapunovStableIn.mp
    (hB.uniformlyStable_normalizedOp_of_section hzs hsec
      (B.isUniformlyStableOn_iff_isDiscreteLyapunovStableIn.mpr hstab))

/-- Topological local asymptotic stability transfer along a projective section `σ` in terms of
`Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`. -/
theorem IsStochastic.isDiscreteLocallyAsymptoticallyStableIn_normalizedOp_of_section
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A]
    {B : GonosomalBasis ℝ A n ν} (hB : B.IsStochastic) {σ : A → A} {zStar : A}
    (hzs : zStar ∈ B.normalizableFixedPoints) (hsec : B.IsProjectiveSectionThrough σ zStar)
    (hasymp : Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (gonosomalOp (K := ℝ))
      (σ '' B.interiorSimplex) zStar) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn B.normalizedOp B.interiorSimplex
      ((B.weight zStar)⁻¹ • zStar) :=
  B.isAsymptoticallyStableOn_iff_isDiscreteLocallyAsymptoticallyStableIn.mp
    (hB.asymptoticallyStable_normalizedOp_of_section hzs hsec
      (B.isAsymptoticallyStableOn_iff_isDiscreteLocallyAsymptoticallyStableIn.mpr hasymp))

end StabilityTransfer

end GonosomalBasis

end Papers.arxiv_2304_01540

end
