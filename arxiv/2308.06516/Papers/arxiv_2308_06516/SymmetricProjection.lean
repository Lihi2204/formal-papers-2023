module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert I McLachlan, "Runge--Kutta methods
   determined from extended phase space methods for Hamiltonian systems", arXiv:2308.06516,
   https://arxiv.org/abs/2308.06516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06516.ExtendedRKSymplectic
public import Papers.arxiv_2308_06516.MidpointProjection

/-!
# Symmetric Projection Method and Monoimplicit Symplectic Runge–Kutta Reduction

Formalization of Section 3 (`extendedrk.tex` lines 186–340: Ohsawa's extended phase space
integrator with symmetric projection, the $s = 3$ leapfrog $(3, 4)$ extended tableau and
$3 \times 3$ monoimplicit symplectic tableau, and Proposition 4 on general $s$-stage alternating
composition reduction to monoimplicit symplectic Runge–Kutta methods; Corollary 5 is formalized in
`SymmetricProjectionOrder`) of Robert I McLachlan, *"Runge--Kutta methods determined from extended
phase space methods for Hamiltonian systems"*, `arXiv:2308.06516v1`.

## Main declarations

- `Papers.arxiv_2308_06516.extendedPhaseDiag`,
  `Papers.arxiv_2308_06516.extendedPhaseConstraint`,
  `Papers.arxiv_2308_06516.extendedPhaseShift`,
  `Papers.arxiv_2308_06516.IsExtendedPhaseSymmetricProjectionStep`,
  `Papers.arxiv_2308_06516.duplicatedDiag`,
  `Papers.arxiv_2308_06516.duplicatedShift`,
  `Papers.arxiv_2308_06516.IsDuplicatedSymmetricProjectionStep`,
  `Papers.arxiv_2308_06516.isExtendedPhaseSymmetricProjectionStep_iff_duplicated`: Ohsawa's
  symmetric projection in $(q, x, p, y)$ and $(z, \hat{z})$ coordinates and coordinate equivalence.
- `Papers.arxiv_2308_06516.symmetricProjectionLeapfrogExtendedTableau`,
  `Papers.arxiv_2308_06516.symmetricProjectionLeapfrogNullspaceMatrix`,
  `Papers.arxiv_2308_06516.isDuplicatedSymmetricProjectionStep_duplicatedLeapfrog_iff`,
  `Papers.arxiv_2308_06516.symmetricProjectionLeapfrogExtendedTableau_isNullspaceBasis`,
  `Papers.arxiv_2308_06516.symmetricProjectionLeapfrogExtendedTableau_symplecticMatrix`,
  `Papers.arxiv_2308_06516.symmetricProjectionLeapfrogReducedTableau_entries`: the $s = 3$
  leapfrog $(3, 4)$ extended tableau, nullspace basis $V$, $V^\top M V = 0$, and $3 \times 3$
  monoimplicit symplectic Butcher tableau.
- `Papers.arxiv_2308_06516.alternatingDuplicatedStep`,
  `Papers.arxiv_2308_06516.symmetricProjectionExtendedTableau`,
  `Papers.arxiv_2308_06516.symmetricProjectionReducedTableau`,
  `Papers.arxiv_2308_06516.toButcherTableau_symmetricProjectionExtendedTableau`,
  `Papers.arxiv_2308_06516.isDuplicatedSymmetricProjectionStep_alternatingDuplicatedStep_iff`,
  `Papers.arxiv_2308_06516.symmetricProjectionReducedTableau_weights_mul_matrix`,
  `Papers.arxiv_2308_06516.symmetricProjectionReducedTableau_isMonoimplicit`,
  `Papers.arxiv_2308_06516.symmetricProjectionReducedTableau_isSymplecticTableau`: Proposition 4
  exact reduction of any $s$-stage alternating composition to an $s$-stage monoimplicit symplectic
  Runge–Kutta tableau.

## Source correspondence

- `arXiv:2308.06516v1` (`extendedrk.tex`, Section 3):
  - Symmetric projection definition (lines 188–200, 256–264): `extendedPhaseDiag`,
    `extendedPhaseConstraint`, `extendedPhaseShift`, `IsExtendedPhaseSymmetricProjectionStep`,
    `duplicatedDiag`, `duplicatedShift`, `IsDuplicatedSymmetricProjectionStep`,
    `isExtendedPhaseSymmetricProjectionStep_iff_duplicated`.
  - $s = 3$ leapfrog construction (lines 266–309):
    `symmetricProjectionLeapfrogExtendedTableau`, `symmetricProjectionLeapfrogNullspaceMatrix`,
    `isDuplicatedSymmetricProjectionStep_duplicatedLeapfrog_iff`,
    `symmetricProjectionLeapfrogExtendedTableau_isNullspaceBasis`,
    `symmetricProjectionLeapfrogExtendedTableau_symplecticMatrix`,
    `symmetricProjectionLeapfrogReducedTableau_entries`.
  - Proposition 4 (lines 243–245, 311–339): `alternatingDuplicatedStep`,
    `symmetricProjectionExtendedTableau`, `symmetricProjectionReducedTableau`,
    `toButcherTableau_symmetricProjectionExtendedTableau`,
    `isDuplicatedSymmetricProjectionStep_alternatingDuplicatedStep_iff`,
    `symmetricProjectionReducedTableau_weights_mul_matrix`,
    `symmetricProjectionReducedTableau_isMonoimplicit`,
    `symmetricProjectionReducedTableau_isSymplecticTableau`.

## Formalization Notes

- In `extendedrk.tex` line 261, $S_\mu : (z, \hat{z}) \mapsto (z + \mu, z - \mu)$ is a
  typographical slip for $S_\mu : (z, \hat{z}) \mapsto (z + \mu, \hat{z} - \mu)$ (needed so that
  $S_\mu \circ \Delta(z) = (z + \mu, z - \mu)$ while $S_\mu$ acts on arbitrary points
  $(z, \hat{z}) \in \mathbb{R}^{2n}$ as in step 5 on line 197).
- In `extendedrk.tex` line 312, the alternating product
  $\Psi_h = \exp(a_s h X_{\hat{H}_B}) \exp(a_{s-1} h X_{\hat{H}_A}) \cdots
  \exp(a_2 h X_{\hat{H}_B}) \exp(a_1 h X_{\hat{H}_A})$ writes $X_{\hat{H}_B}$ on the final
  factor even when $s$ is odd; the alternating pattern (`X_{\hat{H}_A}` at odd 1-based stage
  indices, `X_{\hat{H}_B}` at even 1-based stage indices) is used consistently in lines 316–325.
-/

@[expose] public section

open scoped ContDiff Topology Matrix

namespace Papers.arxiv_2308_06516

/-! ### Ohsawa's Symmetric Projection in Extended Phase Space and Duplicated Variables -/

section SymmetricProjectionDefs

/-- Diagonal lift `\Delta_{\mathrm{phase}}(q, p) = ((q, q), (p, p))` into
`(E × E) × (E × E)` (`extendedrk.tex` line 193). -/
def extendedPhaseDiag {E : Type*} (zp : E × E) : (E × E) × (E × E) :=
  ((zp.1, zp.1), (zp.2, zp.2))

/-- Definitional unfolding of `extendedPhaseDiag`. -/
lemma extendedPhaseDiag_def {E : Type*} (zp : E × E) :
    extendedPhaseDiag zp = ((zp.1, zp.1), (zp.2, zp.2)) := rfl

/-- Evaluation of `extendedPhaseDiag`. -/
@[simp, grind =] lemma extendedPhaseDiag_apply {E : Type*} (q p : E) :
    extendedPhaseDiag (q, p) = ((q, q), (p, p)) := rfl

/-- Constraint map `D(q, x, p, y) = (q - x, p - y)` whose kernel is the diagonal subspace
`\mathcal{N} = \ker D` (`extendedrk.tex` line 190). -/
def extendedPhaseConstraint {E : Type*} [Sub E] (ζ : (E × E) × (E × E)) : E × E :=
  (ζ.1.1 - ζ.1.2, ζ.2.1 - ζ.2.2)

/-- Definitional unfolding of `extendedPhaseConstraint`. -/
lemma extendedPhaseConstraint_def {E : Type*} [Sub E] (ζ : (E × E) × (E × E)) :
    extendedPhaseConstraint ζ = (ζ.1.1 - ζ.1.2, ζ.2.1 - ζ.2.2) := rfl

/-- Evaluation of `extendedPhaseConstraint`. -/
@[simp, grind =] lemma extendedPhaseConstraint_apply {E : Type*} [Sub E] (q x p y : E) :
    extendedPhaseConstraint ((q, x), (p, y)) = (q - x, p - y) := rfl

/-- Characterization of the constraint kernel `\mathcal{N} = \ker D` as the range of
`extendedPhaseDiag`. -/
theorem extendedPhaseConstraint_eq_zero_iff {E : Type*} [AddCommGroup E]
    (ζ : (E × E) × (E × E)) :
    extendedPhaseConstraint ζ = 0 ↔ ∃ zp : E × E, ζ = extendedPhaseDiag zp := by
  rcases ζ with ⟨⟨q, x⟩, ⟨p, y⟩⟩
  simp only [extendedPhaseConstraint_apply, Prod.mk_eq_zero, sub_eq_zero, extendedPhaseDiag]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨(q, p), rfl⟩
  · rintro ⟨⟨q', p'⟩, h⟩
    injection h with h1 h2
    injection h1 with hq hx
    injection h2 with hp hy
    exact ⟨hq.trans hx.symm, hp.trans hy.symm⟩

/-- Transpose perturbation `D^\top (\mu_q, \mu_p) = ((\mu_q, -\mu_q), (\mu_p, -\mu_p))`
(`extendedrk.tex` lines 194–197). -/
def extendedPhaseShift {E : Type*} [Neg E] (μ : E × E) : (E × E) × (E × E) :=
  ((μ.1, -μ.1), (μ.2, -μ.2))

/-- Definitional unfolding of `extendedPhaseShift`. -/
lemma extendedPhaseShift_def {E : Type*} [Neg E] (μ : E × E) :
    extendedPhaseShift μ = ((μ.1, -μ.1), (μ.2, -μ.2)) := rfl

/-- Evaluation of `extendedPhaseShift`. -/
@[simp, grind =] lemma extendedPhaseShift_apply {E : Type*} [Neg E] (μq μp : E) :
    extendedPhaseShift (μq, μp) = ((μq, -μq), (μp, -μp)) := rfl

/-- Ohsawa's extended phase space integrator with symmetric projection (`extendedrk.tex` lines
191–199): `z₀ ↦ z₁` holds if there exists `\mu \in E × E` such that
`\Phi(\Delta(z₀) + D^\top \mu) + D^\top \mu = \Delta(z₁) \in \mathcal{N}`. -/
def IsExtendedPhaseSymmetricProjectionStep {E : Type*} [AddCommGroup E]
    (Φ : (E × E) × (E × E) → (E × E) × (E × E)) (z₀ z₁ : E × E) : Prop :=
  ∃ μ : E × E,
    let ζHat₀ := extendedPhaseDiag z₀ + extendedPhaseShift μ
    let ζHat₁ := Φ ζHat₀
    let ζ₁ := ζHat₁ + extendedPhaseShift μ
    extendedPhaseConstraint ζ₁ = 0 ∧ z₁ = (ζ₁.1.1, ζ₁.2.1)

/-- Diagonal embedding `\Delta(z) = (z, z)` into `Z × Z` (`extendedrk.tex` line 261). -/
def duplicatedDiag {Z : Type*} (z : Z) : Z × Z := (z, z)

/-- Definitional unfolding of `duplicatedDiag`. -/
lemma duplicatedDiag_def {Z : Type*} (z : Z) : duplicatedDiag z = (z, z) := rfl

/-- Evaluation of `duplicatedDiag`. -/
@[simp, grind =] lemma duplicatedDiag_apply {Z : Type*} (z : Z) : duplicatedDiag z = (z, z) := rfl

/-- Symmetric shift `S_\mu(z, \hat{z}) = (z + \mu, \hat{z} - \mu)` on `Z × Z`
(`extendedrk.tex` line 261, correcting the typo `(z + \mu, z - \mu)`). -/
def duplicatedShift {Z : Type*} [Add Z] [Sub Z] (μ : Z) (w : Z × Z) : Z × Z :=
  (w.1 + μ, w.2 - μ)

/-- Definitional unfolding of `duplicatedShift`. -/
lemma duplicatedShift_def {Z : Type*} [Add Z] [Sub Z] (μ : Z) (w : Z × Z) :
    duplicatedShift μ w = (w.1 + μ, w.2 - μ) := rfl

/-- Evaluation of `duplicatedShift`. -/
@[simp, grind =] lemma duplicatedShift_apply {Z : Type*} [Add Z] [Sub Z] (μ z zHat : Z) :
    duplicatedShift μ (z, zHat) = (z + μ, zHat - μ) := rfl

/-- Symmetric projection step relation `z₀ ↦ z₁` in duplicated coordinates `(z, \hat{z})` for an
extended step map `\Psi : ℝ → Z × Z → Z × Z` at step size `h : ℝ` (`extendedrk.tex` lines
261–264): there exists `\mu \in Z` such that
`S_\mu(\Psi_h(S_\mu(z₀, z₀))) = (z₁, z₁)`. -/
def IsDuplicatedSymmetricProjectionStep {Z : Type*} [Add Z] [Sub Z]
    (Ψ : ℝ → Z × Z → Z × Z) (h : ℝ) (z₀ z₁ : Z) : Prop :=
  ∃ μ : Z,
    duplicatedShift μ (Ψ h (duplicatedShift μ (duplicatedDiag z₀))) = duplicatedDiag z₁

/-- Definitional equality unfolding `IsDuplicatedSymmetricProjectionStep`. -/
lemma isDuplicatedSymmetricProjectionStep_def {Z : Type*} [Add Z] [Sub Z]
    (Ψ : ℝ → Z × Z → Z × Z) (h : ℝ) (z₀ z₁ : Z) :
    IsDuplicatedSymmetricProjectionStep Ψ h z₀ z₁ =
      ∃ μ : Z,
        duplicatedShift μ (Ψ h (duplicatedShift μ (duplicatedDiag z₀))) = duplicatedDiag z₁ := rfl

/-- **Coordinate Equivalence for Symmetric Projection (`extendedrk.tex` lines 261–264)**:
under `phaseToDuplicated E`, Ohsawa's extended phase space symmetric projection step for `\Phi`
is equivalent to `IsDuplicatedSymmetricProjectionStep` for the conjugated map `\Psi`. -/
theorem isExtendedPhaseSymmetricProjectionStep_iff_duplicated {E : Type*} [AddCommGroup E]
    [Module ℝ E] (Φ : (E × E) × (E × E) → (E × E) × (E × E))
    (Ψ : ℝ → (E × E) × (E × E) → (E × E) × (E × E)) (h : ℝ)
    (hconj : ∀ ζ : (E × E) × (E × E),
      phaseToDuplicated E (Φ ζ) = Ψ h (phaseToDuplicated E ζ))
    (z₀ z₁ : E × E) :
    IsExtendedPhaseSymmetricProjectionStep Φ z₀ z₁ ↔
      IsDuplicatedSymmetricProjectionStep Ψ h z₀ z₁ := by
  rcases z₀ with ⟨q₀, p₀⟩
  rcases z₁ with ⟨q₁, p₁⟩
  constructor
  · rintro ⟨⟨μq, μp⟩, hcon, hz1⟩
    refine ⟨(μq, -μp), ?_⟩
    have hshift0 : phaseToDuplicated E
        (extendedPhaseDiag (q₀, p₀) + extendedPhaseShift (μq, μp)) =
        duplicatedShift (μq, -μp) (duplicatedDiag (q₀, p₀)) := by
      simp only [extendedPhaseDiag_apply, extendedPhaseShift_apply, Prod.mk_add_mk,
        phaseToDuplicated_apply, duplicatedShift_apply, duplicatedDiag_apply, Prod.mk_sub_mk]
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_) <;> module
    rcases hΦ : Φ (extendedPhaseDiag (q₀, p₀) + extendedPhaseShift (μq, μp)) with
      ⟨⟨q', x'⟩, ⟨p', y'⟩⟩
    have hΨ_eq : Ψ h (duplicatedShift (μq, -μp) (duplicatedDiag (q₀, p₀))) =
        ((q', y'), (x', p')) := by
      rw [← hshift0, ← hconj, hΦ, phaseToDuplicated_apply]
    rw [hΦ] at hcon hz1
    simp only [extendedPhaseConstraint_apply, extendedPhaseShift_apply, Prod.mk_add_mk,
      Prod.mk_eq_zero, Prod.mk.injEq] at hcon hz1
    rcases hcon with ⟨hqx, hpy⟩
    rcases hz1 with ⟨hq1, hp1⟩
    rw [hΨ_eq, hq1, hp1]
    simp only [duplicatedShift_apply, duplicatedDiag_apply, Prod.mk_add_mk, Prod.mk_sub_mk]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
    · exact (sub_eq_zero.mp hpy).symm
    · rw [sub_eq_add_neg]
      exact (sub_eq_zero.mp hqx).symm
    · exact sub_neg_eq_add p' μp
  · rintro ⟨⟨μq, μp⟩, hdup⟩
    refine ⟨(μq, -μp), ?_⟩
    have hshift0 : phaseToDuplicated E
        (extendedPhaseDiag (q₀, p₀) + extendedPhaseShift (μq, -μp)) =
        duplicatedShift (μq, μp) (duplicatedDiag (q₀, p₀)) := by
      simp only [extendedPhaseDiag_apply, extendedPhaseShift_apply, Prod.mk_add_mk,
        phaseToDuplicated_apply, duplicatedShift_apply, duplicatedDiag_apply, Prod.mk_sub_mk]
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_) <;> module
    rcases hΦ : Φ (extendedPhaseDiag (q₀, p₀) + extendedPhaseShift (μq, -μp)) with
      ⟨⟨q', x'⟩, ⟨p', y'⟩⟩
    have hΨ_eq : Ψ h (duplicatedShift (μq, μp) (duplicatedDiag (q₀, p₀))) =
        ((q', y'), (x', p')) := by
      rw [← hshift0, ← hconj, hΦ, phaseToDuplicated_apply]
    rw [hΨ_eq] at hdup
    simp only [duplicatedShift_apply, duplicatedDiag_apply, Prod.mk_add_mk, Prod.mk_sub_mk,
      Prod.mk.injEq] at hdup
    rcases hdup with ⟨⟨hq1, hy1⟩, ⟨hx1, hp1⟩⟩
    dsimp only
    rw [hΦ]
    simp only [extendedPhaseConstraint_apply, extendedPhaseShift_apply, Prod.mk_add_mk,
      Prod.mk_eq_zero, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hq1, ← sub_eq_add_neg, hx1, sub_self]
    · rw [← sub_eq_add_neg, neg_neg, hp1, ← hy1]; module
    · exact hq1.symm
    · rw [← hp1]; module

end SymmetricProjectionDefs

/-! ### The $s = 3$ Leapfrog Extended Tableau and $3 \times 3$ Monoimplicit Tableau -/

section LeapfrogExample

/-- The `(3, 4)` extended Runge–Kutta tableau for symmetric projection of the duplicated leapfrog
method (`extendedrk.tex` lines 288–290). -/
noncomputable def symmetricProjectionLeapfrogExtendedTableau : ExtendedRKTableau 3 4 where
  matrix := !![
    0, 0, 0, -1;
    1 / 2, 0, 0, 1;
    0, 1, 0, -1]
  weights := ![1 / 4, 1 / 2, 1 / 4, 0]
  constraints := !![-(1 / 2), 1, -(1 / 2), -4]

/-- Nullspace basis matrix `V` for `symmetricProjectionLeapfrogExtendedTableau.constraints`
(`extendedrk.tex` line 293). -/
def symmetricProjectionLeapfrogNullspaceMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  !![
    2, -1, -8;
    1, 0, 0;
    0, 1, 0;
    0, 0, 1]

/-- For any vector field `f : Z → Z`, initial point `z₀ : Z`, and nonzero step size `h ≠ 0`,
Ohsawa's symmetric projection applied to `duplicatedLeapfrog f h` is equivalent to
`symmetricProjectionLeapfrogExtendedTableau.IsExtendedStep f h z₀ z₁` (`extendedrk.tex` lines
266–290). -/
theorem isDuplicatedSymmetricProjectionStep_duplicatedLeapfrog_iff
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (f : Z → Z) {h : ℝ} (hh : h ≠ 0) (z₀ z₁ : Z) :
    IsDuplicatedSymmetricProjectionStep (duplicatedLeapfrog f) h z₀ z₁ ↔
      symmetricProjectionLeapfrogExtendedTableau.IsExtendedStep f h z₀ z₁ := by
  constructor
  · rintro ⟨μ, hproj⟩
    let k₃ : Z := h⁻¹ • μ
    have hk₃ : h • k₃ = μ := smul_inv_smul₀ hh μ
    let Z₀ : Z := z₀ - μ
    let Z₁ : Z := z₀ + ((1 / 2 : ℝ) * h) • f Z₀ + μ
    let Z₂ : Z := z₀ - μ + h • f Z₁
    let Zvec : Fin 3 → Z := ![Z₀, Z₁, Z₂]
    let kvec : Fin 4 → Z := ![f Z₀, f Z₁, f Z₂, k₃]
    have hz1_eq : Z₁ + ((1 / 2 : ℝ) * h) • f Z₂ + μ = z₁ := by
      have h1 := congrArg Prod.fst hproj
      simp only [duplicatedShift_apply, duplicatedDiag_apply, duplicatedLeapfrog_def,
        duplicatedFlowA_apply, duplicatedFlowB_apply] at h1
      have hsub1 : z₀ + μ + ((1 / 2 : ℝ) * h) • f (z₀ - μ) = Z₁ := by
        dsimp only [Z₁, Z₀]; module
      rw [hsub1] at h1
      exact h1
    have hcon_eq : Z₂ - μ = z₁ := by
      have h2 := congrArg Prod.snd hproj
      simp only [duplicatedShift_apply, duplicatedDiag_apply, duplicatedLeapfrog_def,
        duplicatedFlowA_apply, duplicatedFlowB_apply] at h2
      have hsub1 : z₀ + μ + ((1 / 2 : ℝ) * h) • f (z₀ - μ) = Z₁ := by
        dsimp only [Z₁, Z₀]; module
      rw [hsub1] at h2
      exact h2
    have hscaled : h • ((-(1 / 2 : ℝ)) • f Z₀ + (1 : ℝ) • f Z₁ +
        (-(1 / 2 : ℝ)) • f Z₂ + (-4 : ℝ) • k₃) = 0 := by
      have hdiff : (Z₂ - μ) - (Z₁ + ((1 / 2 : ℝ) * h) • f Z₂ + μ) = 0 := by
        rw [hcon_eq, hz1_eq, sub_self]
      have hexp : (Z₂ - μ) - (Z₁ + ((1 / 2 : ℝ) * h) • f Z₂ + μ) =
          h • ((-(1 / 2 : ℝ)) • f Z₀ + (1 : ℝ) • f Z₁ +
            (-(1 / 2 : ℝ)) • f Z₂ + (-4 : ℝ) • k₃) := by
        dsimp only [Z₂, Z₁, Z₀]
        rw [← hk₃]
        module
      exact hexp ▸ hdiff
    have hcon4 : (-(1 / 2 : ℝ)) • f Z₀ + (1 : ℝ) • f Z₁ +
        (-(1 / 2 : ℝ)) • f Z₂ + (-4 : ℝ) • k₃ = 0 :=
      (smul_eq_zero.mp hscaled).resolve_left hh
    refine ⟨Zvec, kvec, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;>
        · norm_num [ExtendedRKTableau.stageEval_apply, symmetricProjectionLeapfrogExtendedTableau,
            Fin.sum_univ_four, Zvec, kvec, Z₀, Z₁, Z₂]
          rw [hk₃]
          module
    · intro i hi
      fin_cases i <;> rfl
    · intro r
      fin_cases r
      norm_num [symmetricProjectionLeapfrogExtendedTableau, Fin.sum_univ_four, kvec]
      convert hcon4 using 1
      module
    · norm_num [ExtendedRKTableau.stepOut_apply, symmetricProjectionLeapfrogExtendedTableau,
        Fin.sum_univ_four, kvec]
      rw [← hz1_eq]
      have hcon_h : ((1 / 2 : ℝ) * h) • ((-(1 / 2 : ℝ)) • f Z₀ + (1 : ℝ) • f Z₁ +
          (-(1 / 2 : ℝ)) • f Z₂ + (-4 : ℝ) • k₃) = 0 := by
        rw [hcon4, smul_zero]
      have hlin : z₀ + (h • ((1 / 4 : ℝ) • f Z₀ + (1 / 2 : ℝ) • f Z₁ + (1 / 4 : ℝ) • f Z₂)) -
          (Z₁ + ((1 / 2 : ℝ) * h) • f Z₂ + μ) =
          ((1 / 2 : ℝ) * h) • ((-(1 / 2 : ℝ)) • f Z₀ + (1 : ℝ) • f Z₁ +
            (-(1 / 2 : ℝ)) • f Z₂ + (-4 : ℝ) • k₃) := by
        dsimp only [Z₁, Z₀]
        rw [← hk₃]
        module
      have hlin' : z₀ + (h • (1 / 4 : ℝ) • f Z₀ + h • (1 / 2 : ℝ) • f Z₁ +
          h • (1 / 4 : ℝ) • f Z₂) = Z₁ + ((1 / 2 : ℝ) * h) • f Z₂ + μ := by
        rw [← sub_eq_zero]
        calc
          z₀ + (h • (1 / 4 : ℝ) • f Z₀ + h • (1 / 2 : ℝ) • f Z₁ + h • (1 / 4 : ℝ) • f Z₂) -
              (Z₁ + ((1 / 2 : ℝ) * h) • f Z₂ + μ)
              = z₀ + (h • ((1 / 4 : ℝ) • f Z₀ + (1 / 2 : ℝ) • f Z₁ + (1 / 4 : ℝ) • f Z₂)) -
                  (Z₁ + ((1 / 2 : ℝ) * h) • f Z₂ + μ) := by module
          _ = ((1 / 2 : ℝ) * h) • ((-(1 / 2 : ℝ)) • f Z₀ + (1 : ℝ) • f Z₁ +
                (-(1 / 2 : ℝ)) • f Z₂ + (-4 : ℝ) • k₃) := hlin
          _ = 0 := hcon_h
      exact hlin'.symm
  · rintro ⟨Zvec, kvec, ⟨hZ, hk, hcon⟩, hz1⟩
    let μ : Z := h • kvec 3
    have hk0 : kvec 0 = f (Zvec 0) := hk 0 (by omega)
    have hk1 : kvec 1 = f (Zvec 1) := hk 1 (by omega)
    have hk2 : kvec 2 = f (Zvec 2) := hk 2 (by omega)
    have h0 := hZ 0
    have h1 := hZ 1
    have h2 := hZ 2
    norm_num [ExtendedRKTableau.stageEval_apply, symmetricProjectionLeapfrogExtendedTableau,
      Fin.sum_univ_four] at h0 h1 h2
    have hZ0 : Zvec 0 = z₀ - μ := by dsimp only [μ]; rw [h0]; module
    have hZ1 : Zvec 1 = z₀ + μ + ((1 / 2 : ℝ) * h) • f (Zvec 0) := by
      dsimp only [μ]; rw [h1, hk0]; module
    have hZ2 : Zvec 2 = z₀ - μ + h • f (Zvec 1) := by
      dsimp only [μ]; rw [h2, hk1]; module
    have hcon0 := hcon 0
    norm_num [symmetricProjectionLeapfrogExtendedTableau, Fin.sum_univ_four] at hcon0
    have hz1' := hz1
    norm_num [ExtendedRKTableau.stepOut_apply, symmetricProjectionLeapfrogExtendedTableau,
      Fin.sum_univ_four] at hz1'
    refine ⟨μ, ?_⟩
    simp only [duplicatedLeapfrog_def, duplicatedFlowA_apply, duplicatedFlowB_apply,
      duplicatedShift_apply, duplicatedDiag_apply]
    have hsub1 : z₀ + μ + ((1 / 2 : ℝ) * h) • f (z₀ - μ) = Zvec 1 := by
      rw [← hZ0, hZ1]
    rw [hsub1]
    have hsub2 : z₀ - μ + h • f (Zvec 1) = Zvec 2 := hZ2.symm
    rw [hsub2]
    have hcon_h : ((1 / 2 : ℝ) * h) •
        (-(1 / 2 : ℝ) • kvec 0 + kvec 1 + -(1 / 2 : ℝ) • kvec 2 + (-4 : ℝ) • kvec 3) = 0 := by
      have h0 := congrArg (fun v : Z ↦ ((1 / 2 : ℝ) * h) • v) hcon0
      simp only [smul_zero] at h0
      convert h0 using 2
      module
    refine Prod.ext ?_ ?_
    · rw [hz1']
      have hlin : Zvec 1 + ((1 / 2 : ℝ) * h) • f (Zvec 2) + μ -
          (z₀ + (h • (1 / 4 : ℝ) • kvec 0 + h • (1 / 2 : ℝ) • kvec 1 +
            h • (1 / 4 : ℝ) • kvec 2)) =
          -((1 / 2 : ℝ) * h) •
            (-(1 / 2 : ℝ) • kvec 0 + kvec 1 + -(1 / 2 : ℝ) • kvec 2 + (-4 : ℝ) • kvec 3) := by
        rw [hZ1, ← hk0, ← hk2]
        dsimp only [μ]
        module
      rw [neg_smul, hcon_h, neg_zero] at hlin
      exact sub_eq_zero.mp hlin
    · rw [hz1']
      have hlin : Zvec 2 - μ -
          (z₀ + (h • (1 / 4 : ℝ) • kvec 0 + h • (1 / 2 : ℝ) • kvec 1 +
            h • (1 / 4 : ℝ) • kvec 2)) =
          ((1 / 2 : ℝ) * h) •
            (-(1 / 2 : ℝ) • kvec 0 + kvec 1 + -(1 / 2 : ℝ) • kvec 2 + (-4 : ℝ) • kvec 3) := by
        rw [hZ2, ← hk1]
        dsimp only [μ]
        module
      exact sub_eq_zero.mp (hlin.trans hcon_h)

/-- `symmetricProjectionLeapfrogNullspaceMatrix` is a nullspace basis for
`symmetricProjectionLeapfrogExtendedTableau` (`extendedrk.tex` line 293). -/
theorem symmetricProjectionLeapfrogExtendedTableau_isNullspaceBasis :
    symmetricProjectionLeapfrogExtendedTableau.IsNullspaceBasis
      symmetricProjectionLeapfrogNullspaceMatrix := by
  rw [ExtendedRKTableau.isNullspaceBasis_iff]
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    norm_num [Fin.sum_univ_three, symmetricProjectionLeapfrogNullspaceMatrix] at h1 h2 h3
    intro p; fin_cases p <;> assumption
  · apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      have hdV : symmetricProjectionLeapfrogExtendedTableau.constraints *
          symmetricProjectionLeapfrogNullspaceMatrix = 0 := by
        ext r p; fin_cases r; fin_cases p <;>
          norm_num [symmetricProjectionLeapfrogExtendedTableau,
            symmetricProjectionLeapfrogNullspaceMatrix, Matrix.mul_apply, Fin.sum_univ_four]
      rw [hdV, Matrix.zero_mulVec]
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hx0 := congrFun hx 0
      norm_num [symmetricProjectionLeapfrogExtendedTableau, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] at hx0
      refine ⟨![x 1, x 2, x 3], ?_⟩
      ext i
      fin_cases i
      · norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          symmetricProjectionLeapfrogNullspaceMatrix]
        linarith
      · norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          symmetricProjectionLeapfrogNullspaceMatrix]
      · norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          symmetricProjectionLeapfrogNullspaceMatrix]
      · norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          symmetricProjectionLeapfrogNullspaceMatrix]

/-- Explicit `4 × 4` symplecticity matrix `M` and nullspace orthogonality `Vᵀ * M * V = 0` for
`symmetricProjectionLeapfrogExtendedTableau` (`extendedrk.tex` lines 295–297). -/
theorem symmetricProjectionLeapfrogExtendedTableau_symplecticMatrix :
    symmetricProjectionLeapfrogExtendedTableau.symplecticMatrix =
      (1 / 16 : ℝ) • !![
        1, -2, 1, 4;
        -2, 4, -2, -8;
        1, -2, 1, 4;
        4, -8, 4, 0] ∧
    symmetricProjectionLeapfrogNullspaceMatrixᵀ *
      symmetricProjectionLeapfrogExtendedTableau.symplecticMatrix *
      symmetricProjectionLeapfrogNullspaceMatrix = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [ExtendedRKTableau.symplecticMatrix_apply, ExtendedRKTableau.paddedMatrix_apply,
        symmetricProjectionLeapfrogExtendedTableau]
  · ext p q; fin_cases p <;> fin_cases q <;>
      · simp only [ExtendedRKTableau.symplecticMatrix_apply, ExtendedRKTableau.paddedMatrix_apply,
          symmetricProjectionLeapfrogExtendedTableau, symmetricProjectionLeapfrogNullspaceMatrix,
          Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.of_apply,
          Matrix.transpose_apply]
        norm_num

/-- Eliminating `k₄` from `symmetricProjectionLeapfrogExtendedTableau` yields the `3`-stage
monoimplicit symplectic Runge–Kutta tableau (`extendedrk.tex` lines 302–308). -/
theorem symmetricProjectionLeapfrogReducedTableau_entries :
    let T := symmetricProjectionLeapfrogExtendedTableau.toButcherTableau (by omega)
    T.nodes = ![0, 1 / 2, 1] ∧
    T.weights = ![1 / 4, 1 / 2, 1 / 4] ∧
    T.matrix = !![
      1 / 8, -(1 / 4), 1 / 8;
      3 / 8, 1 / 4, -(1 / 8);
      1 / 8, 3 / 4, 1 / 8] ∧
    PaperLib.ButcherTableau.IsMonoimplicit T ∧
    T.IsSymplecticTableau := by
  let T := symmetricProjectionLeapfrogExtendedTableau.toButcherTableau (by omega)
  have haux : IsUnit
      (symmetricProjectionLeapfrogExtendedTableau.auxConstraintBlock (by omega)).det := by
    have hsub : Subsingleton (Fin (4 - 3)) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    have hdet :
        (symmetricProjectionLeapfrogExtendedTableau.auxConstraintBlock (by omega)).det = -4 := by
      rw [Matrix.det_eq_elem_of_subsingleton _ 0]
      norm_num [ExtendedRKTableau.auxConstraintBlock_apply, ExtendedRKTableau.auxIndex_def,
        symmetricProjectionLeapfrogExtendedTableau]
    rw [hdet]
    exact IsUnit.mk0 (-4 : ℝ) (by norm_num)
  have hinv :
      (symmetricProjectionLeapfrogExtendedTableau.auxConstraintBlock (by omega))⁻¹ =
        !![-(1 / 4)] := by
    apply Matrix.inv_eq_right_inv
    ext r l; fin_cases r; fin_cases l
    norm_num [ExtendedRKTableau.auxConstraintBlock_apply, ExtendedRKTableau.auxIndex_def,
      symmetricProjectionLeapfrogExtendedTableau, Matrix.mul_apply]
  have hmat : T.matrix = !![
      1 / 8, -(1 / 4), 1 / 8;
      3 / 8, 1 / 4, -(1 / 8);
      1 / 8, 3 / 4, 1 / 8] := by
    ext i j
    change (symmetricProjectionLeapfrogExtendedTableau.toButcherTableau (by omega)).matrix i j = _
    rw [ExtendedRKTableau.toButcherTableau_matrix, hinv]
    fin_cases i <;> fin_cases j <;>
      norm_num [ExtendedRKTableau.stageMatrixBlock_apply, ExtendedRKTableau.auxMatrixBlock_apply,
        ExtendedRKTableau.stageConstraintBlock_apply, ExtendedRKTableau.auxIndex_def,
        symmetricProjectionLeapfrogExtendedTableau, Matrix.mul_apply, Matrix.sub_apply,
        Fin.sum_univ_one]
  have hweights : T.weights = ![1 / 4, 1 / 2, 1 / 4] := by
    have hw := symmetricProjectionLeapfrogExtendedTableau.toButcherTableau_weights_of_aux_zero
      (by omega) fun i hi ↦ by
        fin_cases i <;> (first | exact absurd hi (by decide) | rfl)
    rw [hw]
    ext i; fin_cases i <;>
      norm_num [ExtendedRKTableau.stageWeights_apply, symmetricProjectionLeapfrogExtendedTableau]
  have hnodes : T.nodes = ![0, 1 / 2, 1] := by
    ext i
    change (symmetricProjectionLeapfrogExtendedTableau.toButcherTableau (by omega)).nodes i = _
    rw [ExtendedRKTableau.toButcherTableau_nodes]
    change ∑ j, T.matrix i j = _
    rw [hmat]
    fin_cases i <;> norm_num [Fin.sum_univ_three]
  refine ⟨hnodes, hweights, hmat, ?_, ?_⟩
  · refine PaperLib.ButcherTableau.isMonoimplicit_of_strictLower_add_smul_vecMulVec
      (T := T) (L := !![0, 0, 0; 1 / 2, 0, 0; 0, 1, 0]) (α := 1 / 4)
      (u := ![-1, 1, -1]) (v := ![-(1 / 2), 1, -(1 / 2)]) ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
    · rw [hmat]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.vecMulVec_apply]
  · rw [ExtendedRKTableau.toButcherTableau_isSymplecticTableau_iff_nullspace_symplecticMatrix
      (by omega) haux symmetricProjectionLeapfrogExtendedTableau_isNullspaceBasis
      (fun i hi ↦ by fin_cases i <;> (first | exact absurd hi (by decide) | rfl))]
    exact symmetricProjectionLeapfrogExtendedTableau_symplecticMatrix.2

end LeapfrogExample

/-! ### Proposition 4: General $s$-Stage Alternating Composition Reduction -/

section AlternatingCompositionReduction

/-- Alternating flow substep at 0-based stage index `r : ℕ`: `duplicatedFlowA` for even `r`
(corresponding to 1-based odd stages `1, 3, 5, ...`) and `duplicatedFlowB` for odd `r`
(corresponding to 1-based even stages `2, 4, 6, ...`) (`extendedrk.tex` line 312). -/
def alternatingFlowStep {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : Z → Z) (r : ℕ) (t : ℝ) (w : Z × Z) : Z × Z :=
  if r % 2 = 0 then duplicatedFlowA f t w else duplicatedFlowB f t w

/-- Evaluative lemma for `alternatingFlowStep`. -/
lemma alternatingFlowStep_def {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : Z → Z) (r : ℕ) (t : ℝ) (w : Z × Z) :
    alternatingFlowStep f r t w =
      if r % 2 = 0 then duplicatedFlowA f t w else duplicatedFlowB f t w := rfl

/-- `s`-stage alternating composition `\Psi_h` with time-step parameters `a : Fin s → ℝ`
(`extendedrk.tex` line 312), defined recursively over `r ≤ s`. -/
def alternatingDuplicatedPrefix {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : Z → Z) {s : ℕ} (a : Fin s → ℝ) (h : ℝ) :
    (r : ℕ) → r ≤ s → Z × Z → Z × Z
  | 0, _, w => w
  | r + 1, hrs, w =>
      alternatingFlowStep f r (a ⟨r, hrs⟩ * h)
        (alternatingDuplicatedPrefix f a h r (Nat.le_of_succ_le hrs) w)

/-- Base case of `alternatingDuplicatedPrefix`. -/
@[simp, grind =] lemma alternatingDuplicatedPrefix_zero {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : Z → Z) {s : ℕ} (a : Fin s → ℝ) (h : ℝ) (h0 : 0 ≤ s) (w : Z × Z) :
    alternatingDuplicatedPrefix f a h 0 h0 w = w := rfl

/-- Recursive step of `alternatingDuplicatedPrefix`. -/
lemma alternatingDuplicatedPrefix_succ {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : Z → Z) {s : ℕ} (a : Fin s → ℝ) (h : ℝ) (r : ℕ) (hrs : r + 1 ≤ s) (w : Z × Z) :
    alternatingDuplicatedPrefix f a h (r + 1) hrs w =
      alternatingFlowStep f r (a ⟨r, hrs⟩ * h)
        (alternatingDuplicatedPrefix f a h r (Nat.le_of_succ_le hrs) w) := rfl

/-- Full `s`-stage alternating composition `\Psi_h` with time-step parameters `a : Fin s → ℝ`
(`extendedrk.tex` line 312). -/
def alternatingDuplicatedStep {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : Z → Z) {s : ℕ} (a : Fin s → ℝ) (h : ℝ) (w : Z × Z) : Z × Z :=
  alternatingDuplicatedPrefix f a h s (le_refl s) w

/-- Definitional unfolding of `alternatingDuplicatedStep`. -/
lemma alternatingDuplicatedStep_def {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : Z → Z) {s : ℕ} (a : Fin s → ℝ) (h : ℝ) (w : Z × Z) :
    alternatingDuplicatedStep f a h w =
      alternatingDuplicatedPrefix f a h s (le_refl s) w := rfl

/-- Alternating shift sign `u_i = (-1)^{i+1}` (0-indexed: `-1` for even `i`, `+1` for odd `i`)
(`extendedrk.tex` line 325). -/
def altStageSign {s : ℕ} (i : Fin s) : ℝ :=
  if i.1 % 2 = 0 then -1 else 1

/-- Definitional unfolding of `altStageSign`. -/
lemma altStageSign_def {s : ℕ} (i : Fin s) :
    altStageSign i = if i.1 % 2 = 0 then -1 else 1 := rfl

/-- `altStageSign i * altStageSign j = 1` when `i.1 % 2 = j.1 % 2` and `-1` otherwise. -/
lemma altStageSign_mul_altStageSign {s : ℕ} (i j : Fin s) :
    altStageSign i * altStageSign j = if i.1 % 2 = j.1 % 2 then 1 else -1 := by
  simp only [altStageSign]
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
    simp [hi, hj] <;> omega

/-- Alternating slope constraint weight `v_j = a_j (-1)^{j+1}` (`extendedrk.tex` line 325). -/
def altSlopeWeight {s : ℕ} (a : Fin s → ℝ) (j : Fin s) : ℝ :=
  a j * altStageSign j

/-- Definitional unfolding of `altSlopeWeight`. -/
lemma altSlopeWeight_def {s : ℕ} (a : Fin s → ℝ) (j : Fin s) :
    altSlopeWeight a j = a j * altStageSign j := rfl

/-- Strictly lower-triangular checkerboard matrix `L` with `L_{ij} = a_j` when `j < i` and
`i - j` is odd, and `0` otherwise (`extendedrk.tex` lines 316–323). -/
def altStrictLowerMatrix {s : ℕ} (a : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ if j.1 < i.1 ∧ (i.1 - j.1) % 2 = 1 then a j else 0

/-- Definitional unfolding of `altStrictLowerMatrix`. -/
lemma altStrictLowerMatrix_def {s : ℕ} (a : Fin s → ℝ) :
    altStrictLowerMatrix a =
      Matrix.of fun i j ↦ if j.1 < i.1 ∧ (i.1 - j.1) % 2 = 1 then a j else 0 := rfl

/-- Entrywise evaluation of `altStrictLowerMatrix`. -/
@[simp, grind =] lemma altStrictLowerMatrix_apply {s : ℕ} (a : Fin s → ℝ) (i j : Fin s) :
    altStrictLowerMatrix a i j = if j.1 < i.1 ∧ (i.1 - j.1) % 2 = 1 then a j else 0 := rfl

/-- `altStrictLowerMatrix a` is strictly lower triangular (`L_{ij} = 0` for `i ≤ j`). -/
theorem altStrictLowerMatrix_strictLower {s : ℕ} (a : Fin s → ℝ) (i j : Fin s) (hij : i ≤ j) :
    altStrictLowerMatrix a i j = 0 := by
  have hnot : ¬ (j.1 < i.1 ∧ (i.1 - j.1) % 2 = 1) := by
    have hle : i.1 ≤ j.1 := Fin.le_def.mp hij
    omega
  simp only [altStrictLowerMatrix_apply, hnot, ↓reduceIte]

/-- The `(s, s + 1)` extended Runge–Kutta tableau representing Ohsawa's symmetric projection
applied to an `s`-stage alternating composition with weights `a : Fin s → ℝ` (`extendedrk.tex`
lines 313–325). -/
noncomputable def symmetricProjectionExtendedTableau {s : ℕ} (a : Fin s → ℝ) :
    ExtendedRKTableau s (s + 1) where
  matrix := Matrix.of fun i j ↦
    if hj : j.1 < s then altStrictLowerMatrix a i ⟨j.1, hj⟩ else altStageSign i
  weights := fun j ↦
    if hj : j.1 < s then (1 / 2 : ℝ) * a ⟨j.1, hj⟩ else 0
  constraints := Matrix.of fun _ j ↦
    if hj : j.1 < s then altSlopeWeight a ⟨j.1, hj⟩ else -4

/-- Entrywise matrix formula for `symmetricProjectionExtendedTableau`. -/
@[simp, grind =] lemma symmetricProjectionExtendedTableau_matrix_apply {s : ℕ} (a : Fin s → ℝ)
    (i : Fin s) (j : Fin (s + 1)) :
    (symmetricProjectionExtendedTableau a).matrix i j =
      if hj : j.1 < s then altStrictLowerMatrix a i ⟨j.1, hj⟩ else altStageSign i := rfl

/-- Entrywise weight formula for `symmetricProjectionExtendedTableau`. -/
@[simp, grind =] lemma symmetricProjectionExtendedTableau_weights_apply {s : ℕ} (a : Fin s → ℝ)
    (j : Fin (s + 1)) :
    (symmetricProjectionExtendedTableau a).weights j =
      if hj : j.1 < s then (1 / 2 : ℝ) * a ⟨j.1, hj⟩ else 0 := rfl

/-- Entrywise constraint matrix formula for `symmetricProjectionExtendedTableau`. -/
@[simp, grind =] lemma symmetricProjectionExtendedTableau_constraints_apply {s : ℕ} (a : Fin s → ℝ)
    (r : Fin (s + 1 - s)) (j : Fin (s + 1)) :
    (symmetricProjectionExtendedTableau a).constraints r j =
      if hj : j.1 < s then altSlopeWeight a ⟨j.1, hj⟩ else -4 := rfl

/-- The reduced `s`-stage Butcher tableau `A = L + \frac{1}{4} u v^\top`, `b_i = \frac{1}{2} a_i`
determined by Ohsawa's symmetric projection of an `s`-stage alternating composition
(`extendedrk.tex` line 314). -/
noncomputable def symmetricProjectionReducedTableau {s : ℕ} (a : Fin s → ℝ) : ButcherTableau s :=
  let A := altStrictLowerMatrix a + (1 / 4 : ℝ) • Matrix.vecMulVec altStageSign (altSlopeWeight a)
  { matrix := A
    weights := fun i ↦ (1 / 2 : ℝ) * a i
    nodes := fun i ↦ ∑ j : Fin s, A i j }

/-- Definitional unfolding of `symmetricProjectionReducedTableau`. -/
lemma symmetricProjectionReducedTableau_def {s : ℕ} (a : Fin s → ℝ) :
    symmetricProjectionReducedTableau a =
      let A := altStrictLowerMatrix a +
        (1 / 4 : ℝ) • Matrix.vecMulVec altStageSign (altSlopeWeight a)
      { matrix := A
        weights := fun i ↦ (1 / 2 : ℝ) * a i
        nodes := fun i ↦ ∑ j : Fin s, A i j } := rfl

/-- Eliminating the `(s + 1)`-th auxiliary slope from `symmetricProjectionExtendedTableau a`
yields `symmetricProjectionReducedTableau a` (`extendedrk.tex` lines 313–314). -/
theorem toButcherTableau_symmetricProjectionExtendedTableau {s : ℕ} (a : Fin s → ℝ) :
    (symmetricProjectionExtendedTableau a).toButcherTableau (Nat.le_succ s) =
      symmetricProjectionReducedTableau a := by
  let T := symmetricProjectionExtendedTableau a
  have hsum_single : ∀ g : Fin (s + 1 - s) → ℝ,
      (∑ k : Fin (s + 1 - s), g k) = g ⟨0, by omega⟩ := fun g ↦
    Fintype.sum_eq_single ⟨0, by omega⟩ fun k hk ↦ absurd (Fin.ext (by omega)) hk
  have haux1 : T.auxConstraintBlock (Nat.le_succ s) = Matrix.of fun _ _ ↦ (-4 : ℝ) := by
    ext r l
    simp [T, ExtendedRKTableau.auxConstraintBlock_apply, ExtendedRKTableau.auxIndex_def,
      symmetricProjectionExtendedTableau]
  have hinv :
      (T.auxConstraintBlock (Nat.le_succ s))⁻¹ = Matrix.of fun _ _ ↦ -(1 / 4 : ℝ) := by
    rw [haux1]
    apply Matrix.inv_eq_right_inv
    ext r l
    simp only [Matrix.mul_apply, hsum_single, Matrix.of_apply, Matrix.one_apply]
    have hrl : r = l := Fin.ext (by omega)
    subst hrl
    norm_num
  have hmat : (T.toButcherTableau (Nat.le_succ s)).matrix =
      (symmetricProjectionReducedTableau a).matrix := by
    ext i j
    simp only [ExtendedRKTableau.toButcherTableau_matrix, Matrix.sub_apply,
      ExtendedRKTableau.stageMatrixBlock_apply, Matrix.mul_apply, hsum_single,
      ExtendedRKTableau.auxMatrixBlock_apply,
      ExtendedRKTableau.stageConstraintBlock_apply, hinv, Matrix.of_apply,
      symmetricProjectionReducedTableau, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp [T, symmetricProjectionExtendedTableau, ExtendedRKTableau.auxIndex_def,
      altSlopeWeight]
    ring
  have hweights : (T.toButcherTableau (Nat.le_succ s)).weights =
      (symmetricProjectionReducedTableau a).weights := by
    have hw := T.toButcherTableau_weights_of_aux_zero (Nat.le_succ s) fun i hi ↦ by
      have hnot : ¬ i.1 < s := Nat.not_lt.mpr hi
      simp [T, symmetricProjectionExtendedTableau, hnot]
    rw [hw]
    ext i
    simp [T, ExtendedRKTableau.stageWeights_apply, symmetricProjectionExtendedTableau,
      symmetricProjectionReducedTableau]
  ext i j
  · exact congrFun (congrFun hmat i) j
  · exact congrFun hweights i
  · simp only [ExtendedRKTableau.toButcherTableau_nodes, symmetricProjectionReducedTableau]
    exact Finset.sum_congr rfl fun j _ ↦ congrFun (congrFun hmat i) j

private lemma alternatingDuplicatedPrefix_eval
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {s : ℕ} (a : Fin s → ℝ)
    (f : Z → Z) (h : ℝ) (z₀ μ : Z) (Y : Fin s → Z) (r : ℕ) (hrs : r ≤ s)
    (hY : ∀ i : Fin s, i.1 < r →
      Y i = z₀ + altStageSign i • μ +
        h • ∑ j : Fin s, altStrictLowerMatrix a i j • f (Y j)) :
    alternatingDuplicatedPrefix f a h r hrs (duplicatedShift μ (duplicatedDiag z₀)) =
      (z₀ + μ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 0),
        a j • f (Y j),
       z₀ - μ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 1),
        a j • f (Y j)) := by
  induction r with
  | zero =>
    simp [alternatingDuplicatedPrefix, duplicatedShift_apply, duplicatedDiag_apply]
  | succ r ihr =>
    simp only [alternatingDuplicatedPrefix]
    rw [ihr (Nat.le_of_succ_le hrs) fun i hi ↦ hY i (Nat.lt_succ_of_lt hi)]
    have hYr : Y ⟨r, hrs⟩ = z₀ + altStageSign ⟨r, hrs⟩ • μ +
        h • ∑ j : Fin s, altStrictLowerMatrix a ⟨r, hrs⟩ j • f (Y j) :=
      hY ⟨r, hrs⟩ (Nat.lt_succ_self r)
    have hfilter_succ : ∀ p : ℕ → Prop, [DecidablePred p] →
        (Finset.univ.filter fun j : Fin s ↦ j.1 < r + 1 ∧ p j.1) =
          (Finset.univ.filter fun j : Fin s ↦ j.1 < r ∧ p j.1) ∪
            (if p r then {⟨r, hrs⟩} else ∅) := by
      intro p _
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hpr : p r
      · simp only [hpr, ↓reduceIte, Finset.mem_singleton, Fin.ext_iff]
        refine ⟨fun ⟨hj_lt, hpj⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj_lt) with hlt | heq
          · exact Or.inl ⟨hlt, hpj⟩
          · exact Or.inr heq
        · rcases h with ⟨hlt, hpj⟩ | heq
          · exact ⟨Nat.lt_succ_of_lt hlt, hpj⟩
          · exact ⟨heq ▸ Nat.lt_succ_self r, heq ▸ hpr⟩
      · simp only [hpr, ↓reduceIte, Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hj_lt, hpj⟩
          have hne : j.1 ≠ r := fun h ↦ hpr (h ▸ hpj)
          exact ⟨by omega, hpj⟩
        · rintro ⟨hj_lt, hpj⟩
          exact ⟨by omega, hpj⟩
    by_cases hpar : r % 2 = 0
    · have hstage_eq : z₀ - μ +
          h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 1),
            a j • f (Y j) = Y ⟨r, hrs⟩ := by
        rw [hYr]
        simp only [altStageSign, hpar, ↓reduceIte, neg_one_smul, ← sub_eq_add_neg]
        congr 1; congr 1
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 1))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hodd : (r - j.1) % 2 = 1 := by omega
          simp [altStrictLowerMatrix_apply, hj.1, hodd]
        · intro j _ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hnot : ¬ (j.1 < r ∧ (r - j.1) % 2 = 1) := by omega
          simp [altStrictLowerMatrix_apply, hnot]
      simp only [alternatingFlowStep, hpar, ↓reduceIte, duplicatedFlowA_apply, hstage_eq]
      have hf_even := hfilter_succ (fun n ↦ n % 2 = 0)
      simp only [hpar, ↓reduceIte] at hf_even
      have hf_odd := hfilter_succ (fun n ↦ n % 2 = 1)
      have hnot_odd : ¬ r % 2 = 1 := by omega
      simp only [hnot_odd, ↓reduceIte, Finset.union_empty] at hf_odd
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 0)
          {⟨r, hrs⟩} := by
        rw [Finset.disjoint_singleton_right]; simp
      rw [hf_even, Finset.sum_union hdisj, Finset.sum_singleton, hf_odd]
      ext <;> dsimp only
      · rw [smul_add, smul_smul]; module
      · exact hstage_eq.symm
    · have hstage_eq : z₀ + μ +
          h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 0),
            a j • f (Y j) = Y ⟨r, hrs⟩ := by
        rw [hYr]
        simp only [altStageSign, hpar, ↓reduceIte, one_smul]
        congr 1; congr 1
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 0))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hodd : (r - j.1) % 2 = 1 := by omega
          simp [altStrictLowerMatrix_apply, hj.1, hodd]
        · intro j _ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hnot : ¬ (j.1 < r ∧ (r - j.1) % 2 = 1) := by omega
          simp [altStrictLowerMatrix_apply, hnot]
      simp only [alternatingFlowStep, hpar, ↓reduceIte, duplicatedFlowB_apply, hstage_eq]
      have hf_odd := hfilter_succ (fun n ↦ n % 2 = 1)
      have hpar1 : r % 2 = 1 := by omega
      simp only [hpar1, ↓reduceIte] at hf_odd
      have hf_even := hfilter_succ (fun n ↦ n % 2 = 0)
      simp only [hpar, ↓reduceIte, Finset.union_empty] at hf_even
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 1)
          {⟨r, hrs⟩} := by
        rw [Finset.disjoint_singleton_right]; simp
      rw [hf_odd, Finset.sum_union hdisj, Finset.sum_singleton, hf_even]
      ext <;> dsimp only
      · exact hstage_eq.symm
      · rw [smul_add, smul_smul]; module

/-- Forward stage-elimination identity for `symmetricProjectionReducedTableau a`: if `Y` is a
stage solution for `f`, `h`, `z₀`, then shifting `(z₀, z₀)` by `μ`, applying
`alternatingDuplicatedStep f a h`, and shifting again yields `(z₁, z₁)`. -/
theorem duplicatedShift_alternatingDuplicatedStep_of_stageSolution
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {s : ℕ} (a : Fin s → ℝ)
    (f : Z → Z) (h : ℝ) (z₀ : Z) (Y : Fin s → Z)
    (hY : (symmetricProjectionReducedTableau a).IsStageSolution f h z₀ Y) :
    let μ := h • ((1 / 4 : ℝ) • ∑ j : Fin s, altSlopeWeight a j • f (Y j))
    let z₁ := (symmetricProjectionReducedTableau a).stageOut f h z₀ Y
    duplicatedShift μ (alternatingDuplicatedStep f a h (duplicatedShift μ (duplicatedDiag z₀))) =
      (z₁, z₁) := by
  dsimp only
  let ks : Z := (1 / 4 : ℝ) • ∑ j : Fin s, altSlopeWeight a j • f (Y j)
  let μ : Z := h • ks
  let z₁ : Z := (symmetricProjectionReducedTableau a).stageOut f h z₀ Y
  have hsplit_par :
      (∑ j : Fin s, a j • f (Y j)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0), a j • f (Y j)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1), a j • f (Y j)) := by
    have hf0 : (Finset.univ.filter fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0) =
        Finset.univ.filter (fun j : Fin s ↦ j.1 % 2 = 0) := by ext j; simp
    have hf1 : (Finset.univ.filter fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1) =
        Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 % 2 = 0) := by ext j; simp
    rw [hf0, hf1, Finset.sum_filter_add_sum_filter_not]
  have hsplit_alt :
      (∑ j : Fin s, altSlopeWeight a j • f (Y j)) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0), a j • f (Y j)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1), a j • f (Y j)) := by
    have hf0 : (Finset.univ.filter fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0) =
        Finset.univ.filter (fun j : Fin s ↦ j.1 % 2 = 0) := by ext j; simp
    have hf1 : (Finset.univ.filter fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1) =
        Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 % 2 = 0) := by ext j; simp
    rw [hf0, hf1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin s ↦ j.1 % 2 = 0)]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [altSlopeWeight, altStageSign, hj]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [altSlopeWeight, altStageSign, hj]
  have hY_all : ∀ i : Fin s,
      Y i = z₀ + altStageSign i • μ +
        h • ∑ j : Fin s, altStrictLowerMatrix a i j • f (Y j) := fun i ↦ by
    have hi := (ButcherTableau.isStageSolution_iff_forall.mp hY i).symm
    rw [hi]
    simp only [symmetricProjectionReducedTableau, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, μ, ks]
    have hrank :
        (∑ x : Fin s, ((1 / 4 : ℝ) * (altStageSign i * altSlopeWeight a x)) • f (Y x)) =
          altStageSign i • ((1 / 4 : ℝ) • ∑ x : Fin s, altSlopeWeight a x • f (Y x)) := by
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring_nf
    rw [hrank, smul_add, smul_smul, mul_comm h (altStageSign i), ← smul_smul]
    module
  have hfull := alternatingDuplicatedPrefix_eval a f h z₀ μ Y s (le_refl s) fun i _ ↦ hY_all i
  dsimp only [alternatingDuplicatedStep]
  rw [hfull]
  simp only [duplicatedShift_apply, Prod.mk.injEq]
  have hz1_half : (symmetricProjectionReducedTableau a).stageOut f h z₀ Y = z₀ + h • ((1 / 2 : ℝ) •
      ((∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0), a j • f (Y j)) +
       (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1), a j • f (Y j)))) := by
    simp only [ButcherTableau.stageOut_apply, symmetricProjectionReducedTableau]
    have hsum_half : (∑ x : Fin s, ((1 / 2 : ℝ) * a x) • f (Y x)) =
        (1 / 2 : ℝ) • ∑ x : Fin s, a x • f (Y x) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]
    rw [hsum_half, hsplit_par]
  refine ⟨?_, ?_⟩
  · rw [hz1_half]; dsimp only [μ, ks]; rw [hsplit_alt]
    simp only [smul_add, smul_smul]
    module
  · rw [hz1_half]; dsimp only [μ, ks]; rw [hsplit_alt]
    simp only [smul_add, smul_smul]
    module

/-- **Proposition 4 Stage-Elimination Equivalence (`extendedrk.tex` lines 243–245 & 311–314)**:
for any `s`-stage alternating composition with weights `a : Fin s → ℝ` and any nonzero step size
`h ≠ 0`, Ohsawa's symmetric projection step `z₀ ↦ z₁` holds if and only if `z₁` is a Runge–Kutta
step of `symmetricProjectionReducedTableau a`. -/
theorem isDuplicatedSymmetricProjectionStep_alternatingDuplicatedStep_iff
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {s : ℕ} (a : Fin s → ℝ)
    (f : Z → Z) {h : ℝ} (hh : h ≠ 0) (z₀ z₁ : Z) :
    IsDuplicatedSymmetricProjectionStep (alternatingDuplicatedStep f a) h z₀ z₁ ↔
      ∃ Y : Fin s → Z,
        (symmetricProjectionReducedTableau a).IsStageSolution f h z₀ Y ∧
        z₁ = (symmetricProjectionReducedTableau a).stageOut f h z₀ Y := by
  let T := symmetricProjectionExtendedTableau a
  have haux : IsUnit (T.auxConstraintBlock (Nat.le_succ s)).det := by
    have hsub : Subsingleton (Fin (s + 1 - s)) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    have hdet : (T.auxConstraintBlock (Nat.le_succ s)).det = -4 := by
      rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, by omega⟩]
      simp [T, ExtendedRKTableau.auxConstraintBlock_apply, ExtendedRKTableau.auxIndex_def,
        symmetricProjectionExtendedTableau]
    rw [hdet]
    exact IsUnit.mk0 (-4 : ℝ) (by norm_num)
  have hsplit_par : ∀ (g : Fin s → Z),
      (∑ j : Fin s, a j • g j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0), a j • g j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1), a j • g j) := by
    intro g
    have hf0 : (Finset.univ.filter fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0) =
        Finset.univ.filter (fun j : Fin s ↦ j.1 % 2 = 0) := by ext j; simp
    have hf1 : (Finset.univ.filter fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1) =
        Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 % 2 = 0) := by ext j; simp
    rw [hf0, hf1, Finset.sum_filter_add_sum_filter_not]
  have hsplit_alt : ∀ (g : Fin s → Z),
      (∑ j : Fin s, altSlopeWeight a j • g j) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0), a j • g j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1), a j • g j) := by
    intro g
    have hf0 : (Finset.univ.filter fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0) =
        Finset.univ.filter (fun j : Fin s ↦ j.1 % 2 = 0) := by ext j; simp
    have hf1 : (Finset.univ.filter fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1) =
        Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 % 2 = 0) := by ext j; simp
    rw [hf0, hf1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin s ↦ j.1 % 2 = 0)]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [altSlopeWeight, altStageSign, hj]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [altSlopeWeight, altStageSign, hj]
  constructor
  · rw [← toButcherTableau_symmetricProjectionExtendedTableau a,
      ← T.isExtendedStep_iff_butcherTableau (Nat.le_succ s) haux]
    rintro ⟨μ, hproj⟩
    let ks : Z := h⁻¹ • μ
    have hks : h • ks = μ := smul_inv_smul₀ hh μ
    let Y : Fin s → Z := fun i ↦
      if i.1 % 2 = 0 then
        (alternatingDuplicatedPrefix f a h i.1 (Nat.le_of_lt i.2)
          (duplicatedShift μ (duplicatedDiag z₀))).2
      else
        (alternatingDuplicatedPrefix f a h i.1 (Nat.le_of_lt i.2)
          (duplicatedShift μ (duplicatedDiag z₀))).1
    have hY_rec : ∀ (r : ℕ) (hrs : r ≤ s),
        ∀ i : Fin s, i.1 < r →
          Y i = z₀ + altStageSign i • μ +
            h • ∑ j : Fin s, altStrictLowerMatrix a i j • f (Y j) := by
      intro r
      induction r with
      | zero => intro _ i hi; omega
      | succ r ihr =>
        intro hrs i hi
        by_cases hir : i.1 < r
        · exact ihr (Nat.le_of_succ_le hrs) i hir
        · have hi_eq : i = ⟨r, hrs⟩ :=
            Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hir) hi)
          subst hi_eq
          have hpref := alternatingDuplicatedPrefix_eval a f h z₀ μ Y r (Nat.le_of_succ_le hrs)
            (ihr (Nat.le_of_succ_le hrs))
          by_cases hpar : r % 2 = 0
          · have hYi : Y ⟨r, hrs⟩ =
                (alternatingDuplicatedPrefix f a h r (Nat.le_of_succ_le hrs)
                  (duplicatedShift μ (duplicatedDiag z₀))).2 := by simp [Y, hpar]
            rw [hYi, hpref]
            simp only [altStageSign, hpar, ↓reduceIte, neg_one_smul, ← sub_eq_add_neg]
            congr 1; congr 1
            rw [← Finset.sum_subset (Finset.subset_univ
              (Finset.univ.filter fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 1))]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hodd : (r - j.1) % 2 = 1 := by omega
              simp [altStrictLowerMatrix_apply, hj.1, hodd]
            · intro j _ hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hnot : ¬ (j.1 < r ∧ (r - j.1) % 2 = 1) := by omega
              simp [altStrictLowerMatrix_apply, hnot]
          · have hYi : Y ⟨r, hrs⟩ =
                (alternatingDuplicatedPrefix f a h r (Nat.le_of_succ_le hrs)
                  (duplicatedShift μ (duplicatedDiag z₀))).1 := by simp [Y, hpar]
            rw [hYi, hpref]
            simp only [altStageSign, hpar, ↓reduceIte, one_smul]
            congr 1; congr 1
            rw [← Finset.sum_subset (Finset.subset_univ
              (Finset.univ.filter fun j : Fin s ↦ j.1 < r ∧ j.1 % 2 = 0))]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hodd : (r - j.1) % 2 = 1 := by omega
              simp [altStrictLowerMatrix_apply, hj.1, hodd]
            · intro j _ hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hnot : ¬ (j.1 < r ∧ (r - j.1) % 2 = 1) := by omega
              simp [altStrictLowerMatrix_apply, hnot]
    have hY_all : ∀ i : Fin s,
        Y i = z₀ + altStageSign i • μ +
          h • ∑ j : Fin s, altStrictLowerMatrix a i j • f (Y j) := fun i ↦
      hY_rec s (le_refl s) i i.2
    have hfull := alternatingDuplicatedPrefix_eval a f h z₀ μ Y s (le_refl s) fun i _ ↦ hY_all i
    dsimp only [alternatingDuplicatedStep] at hproj
    rw [hfull] at hproj
    simp only [duplicatedShift_apply, duplicatedDiag_apply, Prod.mk.injEq] at hproj
    rcases hproj with ⟨hz1_eq, hcon_eq⟩
    let kvec : Fin (s + 1) → Z := fun j ↦
      if hj : j.1 < s then f (Y ⟨j.1, hj⟩) else ks
    refine ⟨Y, kvec, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      rw [hY_all i, ExtendedRKTableau.stageEval_apply, Fin.sum_univ_castSucc]
      simp only [T, symmetricProjectionExtendedTableau, Matrix.of_apply, Fin.val_castSucc,
        Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false, kvec]
      rw [← hks]
      module
    · intro i hi
      simp [kvec, i.2]
    · intro r
      have hr_eq : r = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hr_eq
      rw [Fin.sum_univ_castSucc]
      simp only [T, symmetricProjectionExtendedTableau, Matrix.of_apply, Fin.val_castSucc,
        Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false, kvec]
      have hcon_scaled : h • ((∑ x : Fin s, altSlopeWeight a x • f (Y x)) + (-4 : ℝ) • ks) = 0 := by
        rw [smul_add, hsplit_alt (fun j ↦ f (Y j))]
        have hdiff :
            (z₀ - μ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1),
              a j • f (Y j) - μ) -
            (z₀ + μ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0),
              a j • f (Y j) + μ) = 0 := sub_eq_zero.mpr (hcon_eq.trans hz1_eq.symm)
        have hlin :
            h • (-(∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0),
                a j • f (Y j)) +
              (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1),
                a j • f (Y j))) + h • ((-4 : ℝ) • ks) =
            (z₀ - μ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1),
              a j • f (Y j) - μ) -
            (z₀ + μ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0),
              a j • f (Y j) + μ) := by
          rw [smul_comm h (-4 : ℝ) ks, hks]; module
        exact hlin.trans hdiff
      exact (smul_eq_zero.mp hcon_scaled).resolve_left hh
    · rw [ExtendedRKTableau.stepOut_apply, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, T, symmetricProjectionExtendedTableau, kvec, zero_smul, add_zero]
      have havg : z₁ + z₁ =
          (z₀ + μ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0),
            a j • f (Y j) + μ) +
          (z₀ - μ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1),
            a j • f (Y j) - μ) := by
        rw [hz1_eq, hcon_eq]
      have hsum_half : (∑ x : Fin s, ((1 / 2 : ℝ) * a x) • f (Y x)) =
          (1 / 2 : ℝ) • ∑ x : Fin s, a x • f (Y x) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]
      rw [hsum_half, hsplit_par (fun j ↦ f (Y j))]
      have h2eq : (2 : ℝ) • z₁ =
          (2 : ℝ) • (z₀ + h • ((1 / 2 : ℝ) •
            ((∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 0),
                a j • f (Y j)) +
             (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < s ∧ j.1 % 2 = 1),
                a j • f (Y j))))) := by
        rw [two_smul, havg]; module
      exact smul_right_injective Z (by norm_num : (2 : ℝ) ≠ 0) h2eq
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨_, duplicatedShift_alternatingDuplicatedStep_of_stageSolution a f h z₀ Y hY⟩

/-- Piecewise kernel `c_k` (`1` for even `k`, `-1` for odd `k > 0`, `3` for odd `k < 0`) in
Proposition 4 (`extendedrk.tex` lines 329–335). -/
def symmetricProjectionKernel (k : ℤ) : ℝ :=
  if k % 2 = 0 then 1 else if 0 < k then -1 else 3

/-- Definitional unfolding of `symmetricProjectionKernel`. -/
lemma symmetricProjectionKernel_def (k : ℤ) :
    symmetricProjectionKernel k =
      if k % 2 = 0 then 1 else if 0 < k then -1 else 3 := rfl

/-- Reflection symmetry `c_k + c_{-k} = 2` for every integer `k : ℤ` (`extendedrk.tex` line
337). -/
lemma symmetricProjectionKernel_add_neg (k : ℤ) :
    symmetricProjectionKernel k + symmetricProjectionKernel (-k) = 2 := by
  simp only [symmetricProjectionKernel]
  by_cases hev : k % 2 = 0
  · have hneg : (-k) % 2 = 0 := by omega
    simp only [hev, hneg, ↓reduceIte]
    norm_num
  · have hneg : ¬ (-k) % 2 = 0 := by omega
    simp only [hev, hneg, ↓reduceIte]
    by_cases hpos : 0 < k
    · have hneg_lt : ¬ k < 0 := by omega
      simp only [hpos, hneg_lt, ↓reduceIte, Left.neg_pos_iff]
      norm_num
    · have hne0 : k ≠ 0 := fun h ↦ hev (by simp [h])
      have hneg_lt : k < 0 := by omega
      simp only [hpos, hneg_lt, ↓reduceIte, Left.neg_pos_iff]
      norm_num

/-- **Proposition 4 Product Identity (`extendedrk.tex` line 327)**:
`b_i a_{ij} = \frac{1}{2} b_i b_j c_{j - i}` for all `i, j : Fin s`. -/
theorem symmetricProjectionReducedTableau_weights_mul_matrix {s : ℕ} (a : Fin s → ℝ)
    (i j : Fin s) :
    (symmetricProjectionReducedTableau a).weights i *
        (symmetricProjectionReducedTableau a).matrix i j =
      (1 / 2 : ℝ) * (symmetricProjectionReducedTableau a).weights i *
        (symmetricProjectionReducedTableau a).weights j *
        symmetricProjectionKernel ((j.1 : ℤ) - (i.1 : ℤ)) := by
  have hsign := altStageSign_mul_altStageSign i j
  simp only [symmetricProjectionReducedTableau, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, altSlopeWeight]
  have hmul :
      ((1 / 2 : ℝ) * a i) *
        (altStrictLowerMatrix a i j + (1 / 4 : ℝ) * (altStageSign i * (a j * altStageSign j))) =
      ((1 / 2 : ℝ) * a i) *
        (altStrictLowerMatrix a i j + (1 / 4 : ℝ) * (a j * (altStageSign i * altStageSign j))) := by
    ring
  rw [hmul, hsign]
  by_cases hpar : i.1 % 2 = j.1 % 2
  · have hev : ((j.1 : ℤ) - (i.1 : ℤ)) % 2 = 0 := by omega
    have hnot : ¬ (j.1 < i.1 ∧ (i.1 - j.1) % 2 = 1) := by omega
    simp only [hpar, hnot, ↓reduceIte, zero_add, symmetricProjectionKernel, hev,
      altStrictLowerMatrix_apply]
    ring
  · have hodd_z : ¬ ((j.1 : ℤ) - (i.1 : ℤ)) % 2 = 0 := by omega
    by_cases hlt : j.1 < i.1
    · have hodd_n : (i.1 - j.1) % 2 = 1 := by omega
      have hpos : ¬ (0 : ℤ) < (j.1 : ℤ) - (i.1 : ℤ) := by omega
      simp only [hpar, hlt, hodd_n, and_self, ↓reduceIte, symmetricProjectionKernel, hodd_z, hpos,
        altStrictLowerMatrix_apply]
      ring
    · have hnot : ¬ (j.1 < i.1 ∧ (i.1 - j.1) % 2 = 1) := by omega
      have hne : i.1 ≠ j.1 := fun h ↦ hpar (by rw [h])
      have hpos : (0 : ℤ) < (j.1 : ℤ) - (i.1 : ℤ) := by omega
      simp only [hpar, hnot, ↓reduceIte, zero_add, symmetricProjectionKernel, hodd_z, hpos,
        altStrictLowerMatrix_apply]
      ring

/-- **Proposition 4 Monoimplicitness (`extendedrk.tex` lines 243–245 & 314)**:
`symmetricProjectionReducedTableau a` is monoimplicit for every `a : Fin s → ℝ`. -/
theorem symmetricProjectionReducedTableau_isMonoimplicit {s : ℕ} (a : Fin s → ℝ) :
    PaperLib.ButcherTableau.IsMonoimplicit (symmetricProjectionReducedTableau a) :=
  PaperLib.ButcherTableau.isMonoimplicit_of_strictLower_add_smul_vecMulVec
    (T := symmetricProjectionReducedTableau a) (altStrictLowerMatrix_strictLower a) rfl

/-- **Proposition 4 Symplecticity (`extendedrk.tex` lines 243–245 & 337–338)**:
`symmetricProjectionReducedTableau a` is a symplectic Runge–Kutta tableau (`IsSymplecticTableau`)
for every `a : Fin s → ℝ`. -/
theorem symmetricProjectionReducedTableau_isSymplecticTableau {s : ℕ} (a : Fin s → ℝ) :
    (symmetricProjectionReducedTableau a).IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff]
  ext i j
  simp only [ButcherTableau.burrageButcherMatrix_apply, Matrix.zero_apply]
  rw [symmetricProjectionReducedTableau_weights_mul_matrix a i j,
    symmetricProjectionReducedTableau_weights_mul_matrix a j i]
  have hker := symmetricProjectionKernel_add_neg ((j.1 : ℤ) - (i.1 : ℤ))
  have hneg : -((j.1 : ℤ) - (i.1 : ℤ)) = (i.1 : ℤ) - (j.1 : ℤ) := by ring
  rw [hneg] at hker
  calc
    (1 / 2 : ℝ) * (symmetricProjectionReducedTableau a).weights i *
        (symmetricProjectionReducedTableau a).weights j *
        symmetricProjectionKernel ((j.1 : ℤ) - (i.1 : ℤ)) +
      (1 / 2 : ℝ) * (symmetricProjectionReducedTableau a).weights j *
        (symmetricProjectionReducedTableau a).weights i *
        symmetricProjectionKernel ((i.1 : ℤ) - (j.1 : ℤ)) -
      (symmetricProjectionReducedTableau a).weights i *
        (symmetricProjectionReducedTableau a).weights j
        = (1 / 2 : ℝ) * (symmetricProjectionReducedTableau a).weights i *
            (symmetricProjectionReducedTableau a).weights j *
            (symmetricProjectionKernel ((j.1 : ℤ) - (i.1 : ℤ)) +
              symmetricProjectionKernel ((i.1 : ℤ) - (j.1 : ℤ))) -
          (symmetricProjectionReducedTableau a).weights i *
            (symmetricProjectionReducedTableau a).weights j := by ring
    _ = (1 / 2 : ℝ) * (symmetricProjectionReducedTableau a).weights i *
          (symmetricProjectionReducedTableau a).weights j * 2 -
        (symmetricProjectionReducedTableau a).weights i *
          (symmetricProjectionReducedTableau a).weights j := by rw [hker]
    _ = 0 := by ring

end AlternatingCompositionReduction

end Papers.arxiv_2308_06516
