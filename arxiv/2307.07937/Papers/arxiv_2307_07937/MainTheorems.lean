module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07937.Defs
public import Papers.arxiv_2307_07937.DoubleExtension
public import Papers.arxiv_2307_07937.Example12
public import Papers.arxiv_2307_07937.LorentzDerived
public import Papers.arxiv_2307_07937.TransLorentzCase3

import Mathlib.Tactic.Linarith

/-!
# Main Theorems for Trans-Lorentz Geodesic Orbit Nilmanifolds

This module assembles the two main structural theorems and corollaries of
Chen–Nikolayevsky–Wolf–Zhang (`arXiv:2307.07937`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2307_07937.theorem_nondeg_derived` (Theorem 1, `th:nondeg`): if the induced
  metric on $\mathfrak{n}' = [\mathfrak{n}, \mathfrak{n}]$ of a trans-Lorentz $G$-geodesic orbit
  nilpotent Lie algebra is nondegenerate, then $\mathfrak{n}$ is abelian or $2$-step nilpotent.
* `Papers.arxiv_2307_07937.theorem_deg_derived` (Theorem 2, `th:deg`, proved in
  `DoubleExtension.lean`): if the metric restricted to $\mathfrak{n}'$ is degenerate, then
  $(\mathfrak{n}, \langle \cdot, \cdot \rangle)$ is either a $2$-dimensional double extension of a
  Lorentz $G_0$-geodesic orbit nilpotent Lie algebra or a $4$-dimensional double extension of a
  Riemannian $G_0$-geodesic orbit nilpotent Lie algebra.
* `Papers.arxiv_2307_07937.lorentz_geodesicOrbit_dichotomy` and
  `Papers.arxiv_2307_07937.remark_repeat_doubleExtension` (Remark 2, `rem:repeatde`): every
  Lorentz $G$-geodesic orbit nilpotent Lie algebra is either at most $2$-step nilpotent or a
  $2$-dimensional double extension of a Riemannian (hence at most $2$-step nilpotent) geodesic
  orbit nilpotent Lie algebra, refining the Lorentz branch of Theorem 2.
* Non-vacuity theorems `theorem_nondeg_derived_nonvacuity` and `theorem_deg_derived_nonvacuity`,
  verifying joint satisfiability of the hypotheses of Theorems 1 and 2 on explicit non-abelian
  trans-Lorentz geodesic orbit nilpotent Lie algebras.

## Source correspondence

In `main.tex` (`arXiv:2307.07937`):
* Theorem 1 (`th:nondeg`, L229–231): `theorem_nondeg_derived`.
* Theorem 2 (`th:deg`, L254–256): `theorem_deg_derived` (in `DoubleExtension.lean`).
* Remark 2 (`rem:repeatde`, L258–262): `lorentz_geodesicOrbit_dichotomy`,
  `remark_repeat_doubleExtension`.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

section MainResults

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N] [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]

omit [LieRing.IsNilpotent N] in
private theorem restrict_ortho_nondegenerate {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd : B.Nondegenerate) {W : Submodule ℝ N} (hW : (B.restrict W).Nondegenerate) :
    (B.restrict (B.orthogonal W)).Nondegenerate := by
  have hcompl : IsCompl W (B.orthogonal W) :=
    B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hW
  have hL : (B.restrict (B.orthogonal W)).SeparatingLeft := by
    intro ⟨x, hxO⟩ hx
    apply Subtype.ext
    refine hnd.1 x fun y ↦ ?_
    have hy : y ∈ W ⊔ B.orthogonal W := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨w, hw, z, hz, rfl⟩
    rw [map_add, hSymm.eq x w, (B.mem_orthogonal_iff.mp hxO) w hw, zero_add]
    exact hx ⟨z, hz⟩
  exact ⟨hL, fun y hy ↦ hL y fun x ↦ by rw [(hSymm.restrict _).eq]; exact hy x⟩

/-- **Theorem 1** (`th:nondeg`, `main.tex` L229–231): Let $(M = G / H, ds^2)$ be a connected
trans-Lorentz $G$-geodesic orbit nilmanifold with $G = N \rtimes H$ and $N$ nilpotent, and let
$\langle \cdot, \cdot \rangle$ be the induced inner product on $\mathfrak{n} = \mathrm{Lie}(N)$.
If $\langle \cdot, \cdot \rangle|_{\mathfrak{n}'}$ is nondegenerate, then $\mathfrak{n}$ is either
abelian or $2$-step nilpotent. -/
theorem theorem_nondeg_derived {B : BilinForm ℝ N} (hB : IsTransLorentzMetric B)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  obtain ⟨hSymm, hnd, hsig⟩ := isTransLorentzMetric_iff.mp hB
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have hndv : (B.restrict v).Nondegenerate := restrict_ortho_nondegenerate hSymm hnd hnd'
  have hsum : sigNeg (B.restrict n').toQuadraticMap + sigNeg (B.restrict v).toQuadraticMap = 2 := by
    rw [sigNeg_add_sigNeg_orthogonal hSymm hnd', hsig]
  have hcase : sigNeg (B.restrict n').toQuadraticMap = 0 ∨
      (sigNeg (B.restrict n').toQuadraticMap = 1 ∧ sigNeg (B.restrict v).toQuadraticMap = 1) ∨
      (sigNeg (B.restrict n').toQuadraticMap = 2 ∧ sigNeg (B.restrict v).toQuadraticMap = 0) := by
    omega
  rcases hcase with h0 | ⟨h1, hv1⟩ | ⟨h2, hv0⟩
  · exact atMostTwoStep_of_definite_derived hSymm
      (isDefinite_iff.mpr ⟨hSymm.restrict n', hnd', Or.inl h0⟩) hh hGO
  · exact proposition_dernondeg2 hSymm hnd
      (isLorentzMetric_iff.mpr ⟨hSymm.restrict n', hnd', h1⟩)
      (isLorentzMetric_iff.mpr ⟨hSymm.restrict v, hndv, hv1⟩) hh hGO
  · exact proposition_dernondeg1 hSymm hnd
      (isTransLorentzMetric_iff.mpr ⟨hSymm.restrict n', hnd', h2⟩)
      (isDefinite_iff.mpr ⟨hSymm.restrict v, hndv, Or.inl hv0⟩) hh hGO

/-- **Lorentz geodesic orbit nilmanifold dichotomy** (`[NW, Theorems 2 and 3]`, used in Remark 2
`rem:repeatde`, `main.tex` L258–262): every Lorentz $G$-geodesic orbit nilpotent Lie algebra is
either abelian or $2$-step nilpotent (when $\mathfrak{n}'$ is nondegenerate), or a $2$-dimensional
double extension of a Riemannian $G_0$-geodesic orbit nilpotent Lie algebra (which is itself
abelian or $2$-step nilpotent). -/
theorem lorentz_geodesicOrbit_dichotomy {B : BilinForm ℝ N} (hB : IsLorentzMetric B)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2) ∨
      ∃ (e m1 : Submodule ℝ N) (hp : IsDoubleExtensionPair B h e m1),
        Module.finrank ℝ e = 1 ∧
        IsRiemannianMetric (doubleExtQuotientForm (isLorentzMetric_iff.mp hB).1 hp) ∧
        IsGeodesicOrbit (doubleExtQuotientForm (isLorentzMetric_iff.mp hB).1 hp)
          (LieDerivation.bilinSkewSubalgebra
            (doubleExtQuotientForm (isLorentzMetric_iff.mp hB).1 hp)) ∧
        (IsLieAbelian (doubleExtQuotient hp) ∨
          LieModule.nilpotencyLength (doubleExtQuotient hp) (doubleExtQuotient hp) = 2) := by
  by_cases hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate
  · exact Or.inl (atMostTwoStep_of_lorentz_nondeg_derived hB hnd' hh hGO)
  · right
    obtain ⟨hSymm, hnd, hsig⟩ := isLorentzMetric_iff.mp hB
    let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
    let v : Submodule ℝ N := B.orthogonal n'
    have hrad_pos : 0 < Module.finrank ℝ (n' ⊓ B.orthogonal n' : Submodule ℝ N) := by
      rw [← finrank_ker_restrict_eq_inf_orthogonal hSymm n']
      by_contra h0
      have hbot : LinearMap.ker (B.restrict n') = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0))
      exact hnd' (BilinForm.nondegenerate_iff_ker_eq_bot.mpr hbot)
    have hwitt := finrank_rad_add_sigNeg_le hSymm hnd n'
    rw [hsig] at hwitt
    have hdeg1 : Module.finrank ℝ (n' ⊓ v : Submodule ℝ N) = 1 := by
      change Module.finrank ℝ (n' ⊓ B.orthogonal n' : Submodule ℝ N) = 1; omega
    have hneg0 : sigNeg (B.restrict n').toQuadraticMap = 0 := by omega
    have hp : IsDoubleExtensionPair B h (n' ⊓ v) (n' ⊔ v) :=
      doubleExt_deg_one_semidef hSymm hnd hh hGO hdeg1 hneg0
    obtain ⟨hSymm0, hnd0, _, hsig0, hGO0⟩ := lemma_doubleExtension hSymm hnd hh hGO hp
    have hR0 : IsRiemannianMetric (doubleExtQuotientForm hSymm hp) :=
      isRiemannianMetric_iff.mpr ⟨hSymm0, hnd0, by omega⟩
    have _ : LieRing.IsNilpotent (doubleExtQuotient hp) := doubleExtQuotient_isNilpotent hp
    refine ⟨n' ⊓ v, n' ⊔ v, hp, hdeg1, hR0, hGO0,
      atMostTwoStep_of_riemannian hR0 le_rfl hGO0⟩

/-- **Remark 2** (`rem:repeatde`, `main.tex` L258–262): under the hypotheses of Theorem 2
(`th:deg`), the reduced metric Lie algebra $(\mathfrak{m}_0, \langle \cdot, \cdot \rangle_0)$ is
either:
1. a Riemannian $G_0$-geodesic orbit nilpotent Lie algebra (from a $4$-dimensional double
   extension) which is abelian or $2$-step nilpotent; or
2. a Lorentz $G_0$-geodesic orbit nilpotent Lie algebra (from a $2$-dimensional double extension)
   which is itself either abelian or $2$-step nilpotent, or a $2$-dimensional double extension of a
   Riemannian (hence abelian or $2$-step nilpotent) $G_0$-geodesic orbit nilpotent Lie algebra. -/
theorem remark_repeat_doubleExtension {B : BilinForm ℝ N} (hB : IsTransLorentzMetric B)
    (hdeg : ¬ (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    ∃ (e m1 : Submodule ℝ N) (hp : IsDoubleExtensionPair B h e m1),
      let B₀ := doubleExtQuotientForm (isTransLorentzMetric_iff.mp hB).1 hp
      IsGeodesicOrbit B₀ (LieDerivation.bilinSkewSubalgebra B₀) ∧
      ((Module.finrank ℝ e = 2 ∧ IsRiemannianMetric B₀ ∧
          (IsLieAbelian (doubleExtQuotient hp) ∨
            LieModule.nilpotencyLength (doubleExtQuotient hp) (doubleExtQuotient hp) = 2)) ∨
       (Module.finrank ℝ e = 1 ∧ IsLorentzMetric B₀ ∧
          ((IsLieAbelian (doubleExtQuotient hp) ∨
              LieModule.nilpotencyLength (doubleExtQuotient hp) (doubleExtQuotient hp) = 2) ∨
            ∃ (e' m1' : Submodule ℝ (doubleExtQuotient hp))
              (hp' : IsDoubleExtensionPair B₀ (LieDerivation.bilinSkewSubalgebra B₀) e' m1'),
              Module.finrank ℝ e' = 1 ∧
              IsRiemannianMetric
                (doubleExtQuotientForm
                  (doubleExtQuotientForm_isSymm (isTransLorentzMetric_iff.mp hB).1 hp) hp') ∧
              (IsLieAbelian (doubleExtQuotient hp') ∨
                LieModule.nilpotencyLength (doubleExtQuotient hp') (doubleExtQuotient hp') =
                  2)))) := by
  obtain ⟨e, m1, hp, hcase, hGO0⟩ := theorem_deg_derived hB hdeg hh hGO
  have _ : LieRing.IsNilpotent (doubleExtQuotient hp) := doubleExtQuotient_isNilpotent hp
  refine ⟨e, m1, hp, hGO0, ?_⟩
  rcases hcase with ⟨he1, hL0⟩ | ⟨he2, hR0⟩
  · right
    refine ⟨he1, hL0, ?_⟩
    rcases lorentz_geodesicOrbit_dichotomy hL0 le_rfl hGO0 with
      h2 | ⟨e', m1', hp', he', hR', _, h2'⟩
    · exact Or.inl h2
    · exact Or.inr ⟨e', m1', hp', he', hR', h2'⟩
  · left
    exact ⟨he2, hR0, atMostTwoStep_of_riemannian hR0 le_rfl hGO0⟩

end MainResults

section NonVacuity

/-- Unconditional joint-satisfiability witness for **Theorem 1** (`theorem_nondeg_derived`):
`NondegWitness` is a non-abelian $5$-dimensional trans-Lorentz geodesic orbit nilpotent Lie
algebra whose derived algebra is nondegenerate (and hence $2$-step nilpotent by Theorem 1). -/
theorem theorem_nondeg_derived_nonvacuity :
    IsTransLorentzMetric nondegWitnessForm ∧
    (nondegWitnessForm.restrict
      (LieAlgebra.derivedSeries ℝ NondegWitness 1 : Submodule ℝ NondegWitness)).Nondegenerate ∧
    IsGeodesicOrbit nondegWitnessForm (LieDerivation.bilinSkewSubalgebra nondegWitnessForm) ∧
    ¬ IsLieAbelian NondegWitness ∧
    LieModule.nilpotencyLength NondegWitness NondegWitness = 2 := by
  have h2 := theorem_nondeg_derived nondegWitnessForm_isTransLorentzMetric
    nondegWitness_derived_nondegenerate le_rfl nondegWitness_isGeodesicOrbit
  exact ⟨nondegWitnessForm_isTransLorentzMetric, nondegWitness_derived_nondegenerate,
    nondegWitness_isGeodesicOrbit, nondegWitness_not_isLieAbelian,
    h2.resolve_left nondegWitness_not_isLieAbelian⟩

/-- Unconditional joint-satisfiability witness for **Theorem 2** (`theorem_deg_derived`):
`DegWitness` is a non-abelian $4$-dimensional trans-Lorentz geodesic orbit nilpotent Lie algebra
whose derived algebra is degenerate, and Theorem 2 yields its double-extension reduction. -/
theorem theorem_deg_derived_nonvacuity :
    IsTransLorentzMetric degWitnessForm ∧
    ¬ (degWitnessForm.restrict
      (LieAlgebra.derivedSeries ℝ DegWitness 1 : Submodule ℝ DegWitness)).Nondegenerate ∧
    IsGeodesicOrbit degWitnessForm (LieDerivation.bilinSkewSubalgebra degWitnessForm) ∧
    ¬ IsLieAbelian DegWitness ∧
    ∃ (e m1 : Submodule ℝ DegWitness)
      (hp : IsDoubleExtensionPair degWitnessForm
        (LieDerivation.bilinSkewSubalgebra degWitnessForm) e m1),
      let B₀ := doubleExtQuotientForm
        (isTransLorentzMetric_iff.mp degWitnessForm_isTransLorentzMetric).1 hp
      ((Module.finrank ℝ e = 1 ∧ IsLorentzMetric B₀) ∨
       (Module.finrank ℝ e = 2 ∧ IsRiemannianMetric B₀)) ∧
      IsGeodesicOrbit B₀ (LieDerivation.bilinSkewSubalgebra B₀) :=
  ⟨degWitnessForm_isTransLorentzMetric, degWitness_derived_degenerate,
   degWitness_isGeodesicOrbit, degWitness_not_isLieAbelian,
   theorem_deg_derived degWitnessForm_isTransLorentzMetric degWitness_derived_degenerate
     le_rfl degWitness_isGeodesicOrbit⟩

end NonVacuity

end Papers.arxiv_2307_07937
