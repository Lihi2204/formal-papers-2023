module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Shavit, Oliver Bühler, Jalal Shatah,
   "The role of sign indefinite invariants in shaping turbulent cascades", arXiv:2311.04183
   (v1), https://arxiv.org/abs/2311.04183, DOI: https://doi.org/10.1103/PhysRevLett.133.014001.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Canonical Hamiltonian Formulation of the 2D Boussinesq Equations

Formalizes the two-dimensional Boussinesq equations on a vertical periodic `xz`-plane, their
canonical 2D Poisson bracket `{g, f} = ∂_x g ∂_z f - ∂_z g ∂_x f`, the non-canonical Hamiltonian
formulation `∂_t (D φ) = J(φ) (δ E / δ(D φ))`, the Casimir/momentum structure of pseudomomentum
`P = ⟪D φ, C D φ⟫`, and exact conservation of total energy `E` and pseudomomentum `P` for smooth
periodic solutions.

## Main declarations
- `Papers.arxiv_2311_04183.partialX`, `partialZ`, `laplacian2D`, `poissonBracket`: spatial
  differential operators and canonical 2D Jacobian Poisson bracket on `ℝ × ℝ → ℝ`.
- `Papers.arxiv_2311_04183.PeriodicScalar2D`: smooth `(L, L)`-periodic scalar field on `ℝ × ℝ`.
- `Papers.arxiv_2311_04183.boussinesqInertiaOp`, `boussinesqPoissonOp`, `boussinesqCasimirOp`:
  operators `D = diag(-Δ, N²)`, `J(φ)`, and `C`.
- `Papers.arxiv_2311_04183.boussinesqEnergy`, `boussinesqPseudomomentum`: quadratic invariants
  `E = ∫ (-ψ Δψ + N² η²)` and `P = ∫ η Δψ`.
- `Papers.arxiv_2311_04183.boussinesq_hamiltonian_iff`: equivalence between the 2D Boussinesq
  system and `∂_t (D φ) = J(φ) (2 φ)`.
- `Papers.arxiv_2311_04183.PeriodicScalar2D.poisson_skew_integral`,
  `Papers.arxiv_2311_04183.boussinesqPoissonOp_skew_integral`: skew-symmetry of `{g, ·}` and
  of the `2 × 2` Poisson operator `J(φ)` on periodic fields (`main.tex` line 246).
- `Papers.arxiv_2311_04183.poisson_casimir_translation`: `J(φ) (2 C D φ) = -(D φ)_x / 2`.
- `Papers.arxiv_2311_04183.boussinesq_energy_conserved`,
  `Papers.arxiv_2311_04183.boussinesq_pseudomomentum_conserved`: exact conservation of `E` and
  `P` along smooth periodic Boussinesq flows.

## Source correspondence
- `main.tex` (`arXiv:2311.04183v1`), lines 229–269:
  `eq:2D Boussinesq`, `eq:e general eqn`, `eq:J`, `eq:energy`, `eq:pm`, and Casimir translation
  identity.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_04183

open MeasureTheory

/-- Horizontal partial derivative `∂_x f` on `ℝ × ℝ`. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, p.2)) p.1

/-- Vertical partial derivative `∂_z f` on `ℝ × ℝ`. -/
noncomputable def partialZ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun z ↦ f (p.1, z)) p.2

/-- Two-dimensional spatial Laplacian `Δ f = ∂_x² f + ∂_z² f` on `ℝ × ℝ`. -/
noncomputable def laplacian2D (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialX f) p + partialZ (partialZ f) p

/-- Canonical two-dimensional Jacobian Poisson bracket
`{g, f} = ∂_x g ∂_z f - ∂_z g ∂_x f`. -/
noncomputable def poissonBracket (g f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX g p * partialZ f p - partialZ g p * partialX f p

lemma partialX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX f p = deriv (fun x ↦ f (x, p.2)) p.1 := by
  unfold partialX; rfl

lemma partialZ_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ f p = deriv (fun z ↦ f (p.1, z)) p.2 := by
  unfold partialZ; rfl

lemma laplacian2D_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D f p = partialX (partialX f) p + partialZ (partialZ f) p := by
  unfold laplacian2D; rfl

lemma poissonBracket_def (g f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    poissonBracket g f p = partialX g p * partialZ f p - partialZ g p * partialX f p := by
  unfold poissonBracket; rfl

lemma poissonBracket_self (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    poissonBracket f f p = 0 := by
  rw [poissonBracket_def]
  ring

lemma poissonBracket_antisymm (g f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    poissonBracket g f p = -poissonBracket f g p := by
  rw [poissonBracket_def, poissonBracket_def]
  ring

lemma partialX_smul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ c * f q) p = c * partialX f p := by
  rw [partialX_def, partialX_def]
  exact deriv_const_mul_field c

lemma partialZ_smul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ c * f q) p = c * partialZ f p := by
  rw [partialZ_def, partialZ_def]
  exact deriv_const_mul_field c

lemma partialX_neg (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ -f q) p = -partialX f p := by
  simpa only [neg_one_mul] using partialX_smul (-1) f p

lemma partialZ_neg (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ -f q) p = -partialZ f p := by
  simpa only [neg_one_mul] using partialZ_smul (-1) f p

lemma partialX_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ × ℝ) :
    partialX (fun q ↦ f q + g q) p = partialX f p + partialX g p := by
  have hfx : HasDerivAt (fun x ↦ f (x, p.2)) (partialX f p) p.1 := by
    have hd : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
      (hf (p.1, p.2)).comp p.1
        (DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const _))
    simpa [partialX_def] using hd.hasDerivAt
  have hgx : HasDerivAt (fun x ↦ g (x, p.2)) (partialX g p) p.1 := by
    have hd : DifferentiableAt ℝ (fun x ↦ g (x, p.2)) p.1 :=
      (hg (p.1, p.2)).comp p.1
        (DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const _))
    simpa [partialX_def] using hd.hasDerivAt
  rw [partialX_def]
  exact (hfx.add hgx).deriv

lemma partialZ_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ × ℝ) :
    partialZ (fun q ↦ f q + g q) p = partialZ f p + partialZ g p := by
  have hfz : HasDerivAt (fun z ↦ f (p.1, z)) (partialZ f p) p.2 := by
    have hd : DifferentiableAt ℝ (fun z ↦ f (p.1, z)) p.2 :=
      (hf (p.1, p.2)).comp p.2
        (DifferentiableAt.prodMk (differentiableAt_const _) differentiableAt_id)
    simpa [partialZ_def] using hd.hasDerivAt
  have hgz : HasDerivAt (fun z ↦ g (p.1, z)) (partialZ g p) p.2 := by
    have hd : DifferentiableAt ℝ (fun z ↦ g (p.1, z)) p.2 :=
      (hg (p.1, p.2)).comp p.2
        (DifferentiableAt.prodMk (differentiableAt_const _) differentiableAt_id)
    simpa [partialZ_def] using hd.hasDerivAt
  rw [partialZ_def]
  exact (hfz.add hgz).deriv

lemma partialX_mul {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ × ℝ) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p := by
  have hfx : HasDerivAt (fun x ↦ f (x, p.2)) (partialX f p) p.1 := by
    have hd : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
      (hf (p.1, p.2)).comp p.1
        (DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const _))
    simpa [partialX_def] using hd.hasDerivAt
  have hgx : HasDerivAt (fun x ↦ g (x, p.2)) (partialX g p) p.1 := by
    have hd : DifferentiableAt ℝ (fun x ↦ g (x, p.2)) p.1 :=
      (hg (p.1, p.2)).comp p.1
        (DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const _))
    simpa [partialX_def] using hd.hasDerivAt
  rw [partialX_def]
  exact (hfx.mul hgx).deriv

lemma partialZ_mul {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ × ℝ) :
    partialZ (fun q ↦ f q * g q) p = partialZ f p * g p + f p * partialZ g p := by
  have hfz : HasDerivAt (fun z ↦ f (p.1, z)) (partialZ f p) p.2 := by
    have hd : DifferentiableAt ℝ (fun z ↦ f (p.1, z)) p.2 :=
      (hf (p.1, p.2)).comp p.2
        (DifferentiableAt.prodMk (differentiableAt_const _) differentiableAt_id)
    simpa [partialZ_def] using hd.hasDerivAt
  have hgz : HasDerivAt (fun z ↦ g (p.1, z)) (partialZ g p) p.2 := by
    have hd : DifferentiableAt ℝ (fun z ↦ g (p.1, z)) p.2 :=
      (hg (p.1, p.2)).comp p.2
        (DifferentiableAt.prodMk (differentiableAt_const _) differentiableAt_id)
    simpa [partialZ_def] using hd.hasDerivAt
  rw [partialZ_def]
  exact (hfz.mul hgz).deriv

lemma poissonBracket_mul_right {g f h : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (p : ℝ × ℝ) :
    poissonBracket g (fun q ↦ f q * h q) p =
      f p * poissonBracket g h p + h p * poissonBracket g f p := by
  simp only [poissonBracket_def, partialX_mul hf hh, partialZ_mul hf hh]
  ring

lemma poissonBracket_smul_left (c : ℝ) (g f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    poissonBracket (fun q ↦ c * g q) f p = c * poissonBracket g f p := by
  simp only [poissonBracket_def, partialX_smul, partialZ_smul]
  ring

lemma poissonBracket_smul_right (c : ℝ) (g f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    poissonBracket g (fun q ↦ c * f q) p = c * poissonBracket g f p := by
  simp only [poissonBracket_def, partialX_smul, partialZ_smul]
  ring

lemma poissonBracket_neg_right (g f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    poissonBracket g (fun q ↦ -f q) p = -poissonBracket g f p := by
  simp only [poissonBracket_def, partialX_neg, partialZ_neg]
  ring

lemma partialX_partialZ_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (p : ℝ × ℝ) :
    partialX (partialZ f) p = partialZ (partialX f) p := by
  have df : Differentiable ℝ f := ContDiff.differentiable hf (by decide)
  have hfr : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right le_top
  have hsm_z : ContDiff ℝ ⊤ (fun q ↦ fderiv ℝ f q (0, 1)) :=
    hfr.clm_apply contDiff_const
  have hsm_x : ContDiff ℝ ⊤ (fun q ↦ fderiv ℝ f q (1, 0)) :=
    hfr.clm_apply contDiff_const
  have heq_z : partialZ f = fun q ↦ fderiv ℝ f q (0, 1) := by
    ext q
    have hc : HasDerivAt (fun z ↦ f (q.1, z)) (fderiv ℝ f q (0, 1)) q.2 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt q.2 (df q).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))
    rw [partialZ_def]
    exact hc.deriv
  have heq_x : partialX f = fun q ↦ fderiv ℝ f q (1, 0) := by
    ext q
    have hc : HasDerivAt (fun x ↦ f (x, q.2)) (fderiv ℝ f q (1, 0)) q.1 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt q.1 (df q).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
    rw [partialX_def]
    exact hc.deriv
  have h1 : partialX (partialZ f) p = fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1)) p (1, 0) := by
    rw [partialX_def, heq_z]
    have hc : HasDerivAt (fun x ↦ fderiv ℝ f (x, p.2) (0, 1))
        (fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1)) p (1, 0)) p.1 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt p.1
        (ContDiff.differentiable hsm_z (by decide) p).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
    exact hc.deriv
  have h2 : partialZ (partialX f) p = fderiv ℝ (fun q ↦ fderiv ℝ f q (1, 0)) p (0, 1) := by
    rw [partialZ_def, heq_x]
    have hc : HasDerivAt (fun z ↦ fderiv ℝ f (p.1, z) (1, 0))
        (fderiv ℝ (fun q ↦ fderiv ℝ f q (1, 0)) p (0, 1)) p.2 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt p.2
        (ContDiff.differentiable hsm_x (by decide) p).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
    exact hc.deriv
  rw [h1, h2]
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    (ContDiff.differentiable hfr (by decide) p).hasFDerivAt
  have h12 : fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1)) p (1, 0) =
      (fderiv ℝ (fderiv ℝ f) p) (1, 0) (0, 1) := by
    have happ := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hd
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun L ↦ L ((1 : ℝ), (0 : ℝ))) happ.fderiv
  have h21 : fderiv ℝ (fun q ↦ fderiv ℝ f q (1, 0)) p (0, 1) =
      (fderiv ℝ (fderiv ℝ f) p) (0, 1) (1, 0) := by
    have happ := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hd
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun L ↦ L ((0 : ℝ), (1 : ℝ))) happ.fderiv
  rw [h12, h21]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

lemma continuous_box_outer_intervalIntegrable {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) (L : ℝ) :
    IntervalIntegrable (fun x ↦ ∫ z in (0 : ℝ)..L, g (x, z)) volume 0 L := by
  by_cases hL : 0 ≤ L
  · have h_eq : (fun x ↦ ∫ z in (0 : ℝ)..L, g (x, z)) =
        fun x ↦ ∫ z in Set.Ioc 0 L, g (x, z) := by
      ext x
      exact intervalIntegral.integral_of_le hL
    rw [h_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
    have hcomp : IntegrableOn g (Set.Icc 0 L ×ˢ Set.Icc 0 L) (volume.prod volume) :=
      hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hioc : IntegrableOn g (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) (volume.prod volume) :=
      hcomp.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at hioc
    exact hioc.integral_prod_left
  · push Not at hL
    have h_eq : (fun x ↦ ∫ z in (0 : ℝ)..L, g (x, z)) =
        fun x ↦ -(∫ z in Set.Ioc L 0, g (x, z)) := by
      ext x
      exact intervalIntegral.integral_of_ge hL.le
    rw [h_eq]
    refine IntervalIntegrable.symm ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    have hcomp : IntegrableOn g (Set.Icc L 0 ×ˢ Set.Icc L 0) (volume.prod volume) :=
      hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hioc : IntegrableOn g (Set.Ioc L 0 ×ˢ Set.Ioc L 0) (volume.prod volume) :=
      hcomp.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at hioc
    exact hioc.integral_prod_left.neg

/-- Smooth `(L, L)`-periodic scalar field on the vertical `xz`-plane. -/
@[ext]
structure PeriodicScalar2D (L : ℝ) where
  /-- Underlying scalar function on `ℝ × ℝ`. -/
  val : ℝ × ℝ → ℝ
  /-- Smoothness of the scalar field. -/
  smooth : ContDiff ℝ ⊤ val
  /-- Periodicity in the horizontal coordinate `x`. -/
  periodicX : ∀ x z : ℝ, val (x + L, z) = val (x, z)
  /-- Periodicity in the vertical coordinate `z`. -/
  periodicZ : ∀ x z : ℝ, val (x, z + L) = val (x, z)

namespace PeriodicScalar2D

variable {L : ℝ}

lemma differentiable (f : PeriodicScalar2D L) : Differentiable ℝ f.val :=
  f.smooth.differentiable (by decide)

/-- Horizontal derivative of a smooth periodic scalar field. -/
noncomputable def dx (f : PeriodicScalar2D L) : PeriodicScalar2D L where
  val := partialX f.val
  smooth := by
    have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ fderiv ℝ f.val p (1, 0)) :=
      (f.smooth.fderiv_right le_top).clm_apply contDiff_const
    convert h1 using 1
    ext p
    have hc : HasDerivAt (fun x ↦ f.val (x, p.2)) (fderiv ℝ f.val p (1, 0)) p.1 := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt p.1 (f.differentiable p).hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
    rw [partialX_def]
    exact hc.deriv
  periodicX x z := by
    have hfn : (fun t ↦ f.val (t + L, z)) = (fun t ↦ f.val (t, z)) := by
      ext t; exact f.periodicX t z
    have hd0 : DifferentiableAt ℝ (fun t ↦ f.val (t, z)) (x + L) :=
      (f.differentiable (x + L, z)).comp (x + L)
        (DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const _))
    have hc : HasDerivAt (fun t ↦ f.val (t + L, z)) (partialX f.val (x + L, z)) x := by
      have hcomp : HasDerivAt ((fun t ↦ f.val (t, z)) ∘ fun t ↦ t + L)
          (deriv (fun t ↦ f.val (t, z)) (x + L) * 1) x :=
        HasDerivAt.comp x hd0.hasDerivAt ((hasDerivAt_id x).add_const L)
      simpa [Function.comp_def, partialX_def] using hcomp
    have h1 : deriv (fun t ↦ f.val (t + L, z)) x = partialX f.val (x + L, z) := hc.deriv
    rw [hfn, ← partialX_def f.val (x, z)] at h1
    exact h1.symm
  periodicZ x z := by
    have hfn : (fun t ↦ f.val (t, z + L)) = (fun t ↦ f.val (t, z)) := by
      ext t; exact f.periodicZ t z
    rw [partialX_def, partialX_def]
    dsimp only
    rw [hfn]

@[simp]
lemma dx_apply (f : PeriodicScalar2D L) (p : ℝ × ℝ) :
    f.dx.val p = partialX f.val p := by
  unfold dx; rfl

/-- Vertical derivative of a smooth periodic scalar field. -/
noncomputable def dz (f : PeriodicScalar2D L) : PeriodicScalar2D L where
  val := partialZ f.val
  smooth := by
    have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ fderiv ℝ f.val p (0, 1)) :=
      (f.smooth.fderiv_right le_top).clm_apply contDiff_const
    convert h1 using 1
    ext p
    have hc : HasDerivAt (fun z ↦ f.val (p.1, z)) (fderiv ℝ f.val p (0, 1)) p.2 := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt p.2 (f.differentiable p).hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
    rw [partialZ_def]
    exact hc.deriv
  periodicX x z := by
    have hfn : (fun t ↦ f.val (x + L, t)) = (fun t ↦ f.val (x, t)) := by
      ext t; exact f.periodicX x t
    rw [partialZ_def, partialZ_def]
    dsimp only
    rw [hfn]
  periodicZ x z := by
    have hfn : (fun t ↦ f.val (x, t + L)) = (fun t ↦ f.val (x, t)) := by
      ext t; exact f.periodicZ x t
    have hd0 : DifferentiableAt ℝ (fun t ↦ f.val (x, t)) (z + L) :=
      (f.differentiable (x, z + L)).comp (z + L)
        (DifferentiableAt.prodMk (differentiableAt_const _) differentiableAt_id)
    have hc : HasDerivAt (fun t ↦ f.val (x, t + L)) (partialZ f.val (x, z + L)) z := by
      have hcomp : HasDerivAt ((fun t ↦ f.val (x, t)) ∘ fun t ↦ t + L)
          (deriv (fun t ↦ f.val (x, t)) (z + L) * 1) z :=
        HasDerivAt.comp z hd0.hasDerivAt ((hasDerivAt_id z).add_const L)
      simpa [Function.comp_def, partialZ_def] using hcomp
    have h1 : deriv (fun t ↦ f.val (x, t + L)) z = partialZ f.val (x, z + L) := hc.deriv
    rw [hfn, ← partialZ_def f.val (x, z)] at h1
    exact h1.symm

@[simp]
lemma dz_apply (f : PeriodicScalar2D L) (p : ℝ × ℝ) :
    f.dz.val p = partialZ f.val p := by
  unfold dz; rfl

/-- Spatial Laplacian of a smooth periodic scalar field. -/
noncomputable def laplacian (f : PeriodicScalar2D L) : PeriodicScalar2D L where
  val := laplacian2D f.val
  smooth := f.dx.dx.smooth.add f.dz.dz.smooth
  periodicX x z := by
    rw [laplacian2D_def, laplacian2D_def]
    have h1 : partialX (partialX f.val) (x + L, z) = partialX (partialX f.val) (x, z) :=
      f.dx.dx.periodicX x z
    have h2 : partialZ (partialZ f.val) (x + L, z) = partialZ (partialZ f.val) (x, z) :=
      f.dz.dz.periodicX x z
    rw [h1, h2]
  periodicZ x z := by
    rw [laplacian2D_def, laplacian2D_def]
    have h1 : partialX (partialX f.val) (x, z + L) = partialX (partialX f.val) (x, z) :=
      f.dx.dx.periodicZ x z
    have h2 : partialZ (partialZ f.val) (x, z + L) = partialZ (partialZ f.val) (x, z) :=
      f.dz.dz.periodicZ x z
    rw [h1, h2]

@[simp]
lemma laplacian_apply (f : PeriodicScalar2D L) (p : ℝ × ℝ) :
    f.laplacian.val p = laplacian2D f.val p := by
  unfold laplacian; rfl

/-- Pointwise product of two smooth periodic scalar fields. -/
def mul (f g : PeriodicScalar2D L) : PeriodicScalar2D L where
  val p := f.val p * g.val p
  smooth := f.smooth.mul g.smooth
  periodicX x z := by simp [f.periodicX, g.periodicX]
  periodicZ x z := by simp [f.periodicZ, g.periodicZ]

@[simp]
lemma mul_apply (f g : PeriodicScalar2D L) (p : ℝ × ℝ) :
    (f.mul g).val p = f.val p * g.val p := by
  unfold mul; rfl

/-- Integral of `f` over the periodic box `[0, L] × [0, L]`. -/
noncomputable def boxIntegral (f : PeriodicScalar2D L) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, f.val (x, z)

lemma boxIntegral_def (f : PeriodicScalar2D L) :
    f.boxIntegral = ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, f.val (x, z) := by
  unfold boxIntegral; rfl

lemma boxIntegral_dx_eq_zero (f : PeriodicScalar2D L) :
    f.dx.boxIntegral = 0 := by
  have hinner : ∀ z : ℝ, (∫ x in (0 : ℝ)..L, f.dx.val (x, z)) = 0 := by
    intro z
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t ↦ f.val (t, z)) (f.dx.val (x, z)) x := by
      intro x _
      have hd : DifferentiableAt ℝ (fun t ↦ f.val (t, z)) x :=
        (f.differentiable (x, z)).comp x
          (DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const _))
      simpa [dx_apply, partialX_def] using hd.hasDerivAt
    have hint : IntervalIntegrable (fun x ↦ f.dx.val (x, z)) volume 0 L :=
      (f.dx.smooth.continuous.comp (Continuous.prodMk_left z)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hp := f.periodicX 0 z
    rw [zero_add] at hp
    linarith
  have hswap : f.dx.boxIntegral =
      ∫ z in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, f.dx.val (x, z) := by
    rw [boxIntegral_def]
    by_cases hL : 0 ≤ L
    · simp only [intervalIntegral.integral_of_le hL]
      have hcomp : IntegrableOn f.dx.val (Set.Icc 0 L ×ˢ Set.Icc 0 L) (volume.prod volume) :=
        f.dx.smooth.continuous.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hioc : IntegrableOn f.dx.val (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) (volume.prod volume) :=
        hcomp.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at hioc
      exact MeasureTheory.integral_integral_swap hioc
    · push Not at hL
      simp only [intervalIntegral.integral_of_ge hL.le, integral_neg, neg_inj]
      have hcomp : IntegrableOn f.dx.val (Set.Icc L 0 ×ˢ Set.Icc L 0) (volume.prod volume) :=
        f.dx.smooth.continuous.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hioc : IntegrableOn f.dx.val (Set.Ioc L 0 ×ˢ Set.Ioc L 0) (volume.prod volume) :=
        hcomp.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at hioc
      exact MeasureTheory.integral_integral_swap hioc
  rw [hswap]
  simp only [dx_apply] at hinner
  simp [hinner]

lemma boxIntegral_dz_eq_zero (f : PeriodicScalar2D L) :
    f.dz.boxIntegral = 0 := by
  rw [boxIntegral_def]
  have hinner : ∀ x : ℝ, (∫ z in (0 : ℝ)..L, f.dz.val (x, z)) = 0 := by
    intro x
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t ↦ f.val (x, t)) (f.dz.val (x, z)) z := by
      intro z _
      have hd : DifferentiableAt ℝ (fun t ↦ f.val (x, t)) z :=
        (f.differentiable (x, z)).comp z
          (DifferentiableAt.prodMk (differentiableAt_const _) differentiableAt_id)
      simpa [dz_apply, partialZ_def] using hd.hasDerivAt
    have hint : IntervalIntegrable (fun z ↦ f.dz.val (x, z)) volume 0 L :=
      (f.dz.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hp := f.periodicZ x 0
    rw [zero_add] at hp
    linarith
  simp only [dz_apply] at hinner
  simp [hinner]

lemma boxIntegral_add (f g : PeriodicScalar2D L) :
    (⟨fun p ↦ f.val p + g.val p, ContDiff.add f.smooth g.smooth,
      fun x z ↦ by simp [f.periodicX, g.periodicX],
      fun x z ↦ by simp [f.periodicZ, g.periodicZ]⟩ : PeriodicScalar2D L).boxIntegral =
      f.boxIntegral + g.boxIntegral := by
  rw [boxIntegral_def, boxIntegral_def, boxIntegral_def]
  have h1 : ∀ x : ℝ, (∫ z in (0 : ℝ)..L, (f.val (x, z) + g.val (x, z))) =
      (∫ z in (0 : ℝ)..L, f.val (x, z)) + (∫ z in (0 : ℝ)..L, g.val (x, z)) := by
    intro x
    exact intervalIntegral.integral_add
      ((f.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L)
      ((g.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L)
  simp_rw [h1]
  exact intervalIntegral.integral_add
    (continuous_box_outer_intervalIntegrable f.smooth.continuous L)
    (continuous_box_outer_intervalIntegrable g.smooth.continuous L)

lemma boxIntegral_ibp_x (f g : PeriodicScalar2D L) :
    (f.dx.mul g).boxIntegral + (f.mul g.dx).boxIntegral = 0 := by
  have heq : (⟨fun p ↦ (f.dx.mul g).val p + (f.mul g.dx).val p,
      ContDiff.add (f.dx.mul g).smooth (f.mul g.dx).smooth,
      fun x z ↦ by
        have hx1 := f.dx.periodicX x z
        have hx2 := g.dx.periodicX x z
        simp only [dx_apply] at hx1 hx2
        simp only [mul_apply, dx_apply, hx1, hx2, f.periodicX, g.periodicX],
      fun x z ↦ by
        have hz1 := f.dx.periodicZ x z
        have hz2 := g.dx.periodicZ x z
        simp only [dx_apply] at hz1 hz2
        simp only [mul_apply, dx_apply, hz1, hz2, f.periodicZ, g.periodicZ]⟩ :
      PeriodicScalar2D L) = (f.mul g).dx := by
    ext p
    have hm : (f.mul g).val = fun q ↦ f.val q * g.val q := rfl
    simp only [mul_apply, dx_apply, hm]
    exact (partialX_mul f.differentiable g.differentiable p).symm
  rw [← boxIntegral_add, heq]
  exact (f.mul g).boxIntegral_dx_eq_zero

lemma boxIntegral_ibp_z (f g : PeriodicScalar2D L) :
    (f.dz.mul g).boxIntegral + (f.mul g.dz).boxIntegral = 0 := by
  have heq : (⟨fun p ↦ (f.dz.mul g).val p + (f.mul g.dz).val p,
      ContDiff.add (f.dz.mul g).smooth (f.mul g.dz).smooth,
      fun x z ↦ by
        have hx1 := f.dz.periodicX x z
        have hx2 := g.dz.periodicX x z
        simp only [dz_apply] at hx1 hx2
        simp only [mul_apply, dz_apply, hx1, hx2, f.periodicX, g.periodicX],
      fun x z ↦ by
        have hz1 := f.dz.periodicZ x z
        have hz2 := g.dz.periodicZ x z
        simp only [dz_apply] at hz1 hz2
        simp only [mul_apply, dz_apply, hz1, hz2, f.periodicZ, g.periodicZ]⟩ :
      PeriodicScalar2D L) = (f.mul g).dz := by
    ext p
    have hm : (f.mul g).val = fun q ↦ f.val q * g.val q := rfl
    simp only [mul_apply, dz_apply, hm]
    exact (partialZ_mul f.differentiable g.differentiable p).symm
  rw [← boxIntegral_add, heq]
  exact (f.mul g).boxIntegral_dz_eq_zero

/-- Poisson bracket of two smooth periodic scalar fields as a smooth periodic scalar field. -/
noncomputable def bracket (g f : PeriodicScalar2D L) : PeriodicScalar2D L where
  val := poissonBracket g.val f.val
  smooth := (g.dx.smooth.mul f.dz.smooth).sub (g.dz.smooth.mul f.dx.smooth)
  periodicX x z := by
    rw [poissonBracket_def, poissonBracket_def]
    have h1 : partialX g.val (x + L, z) = partialX g.val (x, z) := g.dx.periodicX x z
    have h2 : partialZ f.val (x + L, z) = partialZ f.val (x, z) := f.dz.periodicX x z
    have h3 : partialZ g.val (x + L, z) = partialZ g.val (x, z) := g.dz.periodicX x z
    have h4 : partialX f.val (x + L, z) = partialX f.val (x, z) := f.dx.periodicX x z
    rw [h1, h2, h3, h4]
  periodicZ x z := by
    rw [poissonBracket_def, poissonBracket_def]
    have h1 : partialX g.val (x, z + L) = partialX g.val (x, z) := g.dx.periodicZ x z
    have h2 : partialZ f.val (x, z + L) = partialZ f.val (x, z) := f.dz.periodicZ x z
    have h3 : partialZ g.val (x, z + L) = partialZ g.val (x, z) := g.dz.periodicZ x z
    have h4 : partialX f.val (x, z + L) = partialX f.val (x, z) := f.dx.periodicZ x z
    rw [h1, h2, h3, h4]

@[simp]
lemma bracket_apply (g f : PeriodicScalar2D L) (p : ℝ × ℝ) :
    (g.bracket f).val p = poissonBracket g.val f.val p := by
  unfold bracket; rfl

lemma boxIntegral_bracket_eq_zero (g f : PeriodicScalar2D L) :
    (g.bracket f).boxIntegral = 0 := by
  let term2 : PeriodicScalar2D L :=
    ⟨fun p ↦ -((g.mul f.dx).dz).val p, (g.mul f.dx).dz.smooth.neg,
      fun x z ↦ neg_inj.mpr ((g.mul f.dx).dz.periodicX x z),
      fun x z ↦ neg_inj.mpr ((g.mul f.dx).dz.periodicZ x z)⟩
  have heq : g.bracket f =
      (⟨fun p ↦ ((g.mul f.dz).dx).val p + term2.val p,
        ContDiff.add (g.mul f.dz).dx.smooth term2.smooth,
        fun x z ↦ congrArg₂ (· + ·) ((g.mul f.dz).dx.periodicX x z) (term2.periodicX x z),
        fun x z ↦ congrArg₂ (· + ·) ((g.mul f.dz).dx.periodicZ x z) (term2.periodicZ x z)⟩ :
        PeriodicScalar2D L) := by
    ext p
    have hm1 : (g.mul f.dz).val = fun q ↦ g.val q * f.dz.val q := rfl
    have hm2 : (g.mul f.dx).val = fun q ↦ g.val q * f.dx.val q := rfl
    have hdz_fn : f.dz.val = partialZ f.val := funext f.dz_apply
    have hdx_fn : f.dx.val = partialX f.val := funext f.dx_apply
    dsimp only [term2]
    rw [bracket_apply, poissonBracket_def, dx_apply, dz_apply, hm1, hm2,
      partialX_mul g.differentiable f.dz.differentiable,
      partialZ_mul g.differentiable f.dx.differentiable,
      hdz_fn, hdx_fn, partialX_partialZ_comm f.smooth p]
    ring
  rw [heq, ((g.mul f.dz).dx).boxIntegral_add term2]
  have h1 := (g.mul f.dz).boxIntegral_dx_eq_zero
  have h2 : term2.boxIntegral = -(g.mul f.dx).dz.boxIntegral := by
    rw [boxIntegral_def, boxIntegral_def]
    dsimp only [term2]
    simp_rw [intervalIntegral.integral_neg]
  rw [h1, h2, (g.mul f.dx).boxIntegral_dz_eq_zero]
  ring

/-- Skew-symmetry of `{g, ·}` under box integration (`eq:J`):
`∫ f {g, h} = -∫ h {g, f}`. -/
theorem poisson_skew_integral (f g h : PeriodicScalar2D L) :
    (f.mul (g.bracket h)).boxIntegral = -(h.mul (g.bracket f)).boxIntegral := by
  have heq : g.bracket (f.mul h) =
      (⟨fun p ↦ (f.mul (g.bracket h)).val p + (h.mul (g.bracket f)).val p,
        ContDiff.add (f.mul (g.bracket h)).smooth (h.mul (g.bracket f)).smooth,
        fun x z ↦ congrArg₂ (· + ·)
          ((f.mul (g.bracket h)).periodicX x z) ((h.mul (g.bracket f)).periodicX x z),
        fun x z ↦ congrArg₂ (· + ·)
          ((f.mul (g.bracket h)).periodicZ x z) ((h.mul (g.bracket f)).periodicZ x z)⟩ :
        PeriodicScalar2D L) := by
    ext p
    have hm : (f.mul h).val = fun q ↦ f.val q * h.val q := rfl
    dsimp only
    rw [bracket_apply, hm, poissonBracket_mul_right f.differentiable h.differentiable]
    simp only [bracket_apply, mul_apply]
  have h0 := boxIntegral_bracket_eq_zero g (f.mul h)
  rw [heq, (f.mul (g.bracket h)).boxIntegral_add (h.mul (g.bracket f))] at h0
  linarith

/-- Scalar multiple of a smooth periodic scalar field. -/
def smul (c : ℝ) (f : PeriodicScalar2D L) : PeriodicScalar2D L where
  val p := c * f.val p
  smooth := contDiff_const.mul f.smooth
  periodicX x z := by simp [f.periodicX]
  periodicZ x z := by simp [f.periodicZ]

@[simp]
lemma smul_apply (c : ℝ) (f : PeriodicScalar2D L) (p : ℝ × ℝ) :
    (f.smul c).val p = c * f.val p := by
  unfold smul; rfl

lemma boxIntegral_smul (c : ℝ) (f : PeriodicScalar2D L) :
    (f.smul c).boxIntegral = c * f.boxIntegral := by
  rw [boxIntegral_def, boxIntegral_def]
  simp_rw [smul_apply, intervalIntegral.integral_const_mul (μ := volume)]

/-- Sum of two smooth periodic scalar fields. -/
def add (f g : PeriodicScalar2D L) : PeriodicScalar2D L where
  val p := f.val p + g.val p
  smooth := f.smooth.add g.smooth
  periodicX x z := by simp [f.periodicX, g.periodicX]
  periodicZ x z := by simp [f.periodicZ, g.periodicZ]

@[simp]
lemma add_apply (f g : PeriodicScalar2D L) (p : ℝ × ℝ) :
    (f.add g).val p = f.val p + g.val p := by
  unfold add; rfl

lemma boxIntegral_of_add (f g : PeriodicScalar2D L) :
    (f.add g).boxIntegral = f.boxIntegral + g.boxIntegral := by
  unfold add
  exact f.boxIntegral_add g

end PeriodicScalar2D

/-- Two-component state vector `φ = (ψ, η)` for the 2D Boussinesq system (`eq:e general eqn`). -/
structure BoussinesqState where
  /-- Stream function `ψ` such that `(ψ_x, ψ_z) = (w, -u)`. -/
  psi : ℝ × ℝ → ℝ
  /-- Vertical buoyancy displacement `η`. -/
  eta : ℝ × ℝ → ℝ

/-- Diagonal inertia operator `D = diag(-Δ, N²)` acting on `φ = (ψ, η)` (`eq:e general eqn`). -/
noncomputable def boussinesqInertiaOp (N : ℝ) (φ : BoussinesqState) : BoussinesqState where
  psi p := -laplacian2D φ.psi p
  eta p := N ^ 2 * φ.eta p

@[simp]
lemma boussinesqInertiaOp_psi (N : ℝ) (φ : BoussinesqState) (p : ℝ × ℝ) :
    (boussinesqInertiaOp N φ).psi p = -laplacian2D φ.psi p := by
  unfold boussinesqInertiaOp; rfl

@[simp]
lemma boussinesqInertiaOp_eta (N : ℝ) (φ : BoussinesqState) (p : ℝ × ℝ) :
    (boussinesqInertiaOp N φ).eta p = N ^ 2 * φ.eta p := by
  unfold boussinesqInertiaOp; rfl

/-- Non-canonical Poisson operator `J(φ)` acting on a covector `ξ = (ξ₁, ξ₂)` (`eq:J`). -/
noncomputable def boussinesqPoissonOp (N : ℝ) (φ ξ : BoussinesqState) : BoussinesqState where
  psi p := (1 / 2 : ℝ) * (poissonBracket (fun q ↦ -laplacian2D φ.psi q) ξ.psi p +
    poissonBracket (fun q ↦ N ^ 2 * φ.eta q) ξ.eta p + N ^ 2 * partialX ξ.eta p)
  eta p := (1 / 2 : ℝ) * (poissonBracket (fun q ↦ N ^ 2 * φ.eta q) ξ.psi p +
    N ^ 2 * partialX ξ.psi p)

@[simp]
lemma boussinesqPoissonOp_psi (N : ℝ) (φ ξ : BoussinesqState) (p : ℝ × ℝ) :
    (boussinesqPoissonOp N φ ξ).psi p =
      (1 / 2 : ℝ) * (poissonBracket (fun q ↦ -laplacian2D φ.psi q) ξ.psi p +
        poissonBracket (fun q ↦ N ^ 2 * φ.eta q) ξ.eta p + N ^ 2 * partialX ξ.eta p) := by
  unfold boussinesqPoissonOp; rfl

@[simp]
lemma boussinesqPoissonOp_eta (N : ℝ) (φ ξ : BoussinesqState) (p : ℝ × ℝ) :
    (boussinesqPoissonOp N φ ξ).eta p =
      (1 / 2 : ℝ) * (poissonBracket (fun q ↦ N ^ 2 * φ.eta q) ξ.psi p +
        N ^ 2 * partialX ξ.psi p) := by
  unfold boussinesqPoissonOp; rfl

/-- Nonlinear part of `J(φ)` obtained by omitting the `N² ∂_x` terms (`main.tex` line 266). -/
noncomputable def boussinesqNonlinearPoissonOp (N : ℝ) (φ ξ : BoussinesqState) :
    BoussinesqState where
  psi p := (1 / 2 : ℝ) * (poissonBracket (fun q ↦ -laplacian2D φ.psi q) ξ.psi p +
    poissonBracket (fun q ↦ N ^ 2 * φ.eta q) ξ.eta p)
  eta p := (1 / 2 : ℝ) * poissonBracket (fun q ↦ N ^ 2 * φ.eta q) ξ.psi p

@[simp]
lemma boussinesqNonlinearPoissonOp_psi (N : ℝ) (φ ξ : BoussinesqState) (p : ℝ × ℝ) :
    (boussinesqNonlinearPoissonOp N φ ξ).psi p =
      (1 / 2 : ℝ) * (poissonBracket (fun q ↦ -laplacian2D φ.psi q) ξ.psi p +
        poissonBracket (fun q ↦ N ^ 2 * φ.eta q) ξ.eta p) := by
  unfold boussinesqNonlinearPoissonOp; rfl

@[simp]
lemma boussinesqNonlinearPoissonOp_eta (N : ℝ) (φ ξ : BoussinesqState) (p : ℝ × ℝ) :
    (boussinesqNonlinearPoissonOp N φ ξ).eta p =
      (1 / 2 : ℝ) * poissonBracket (fun q ↦ N ^ 2 * φ.eta q) ξ.psi p := by
  unfold boussinesqNonlinearPoissonOp; rfl

/-- Symmetric operator `C = -(1 / (2 N²)) [[0, 1], [1, 0]]` defining pseudomomentum (`eq:pm`). -/
noncomputable def boussinesqCasimirOp (N : ℝ) (ζ : BoussinesqState) : BoussinesqState where
  psi p := -(1 / (2 * N ^ 2)) * ζ.eta p
  eta p := -(1 / (2 * N ^ 2)) * ζ.psi p

@[simp]
lemma boussinesqCasimirOp_psi (N : ℝ) (ζ : BoussinesqState) (p : ℝ × ℝ) :
    (boussinesqCasimirOp N ζ).psi p = -(1 / (2 * N ^ 2)) * ζ.eta p := by
  unfold boussinesqCasimirOp; rfl

@[simp]
lemma boussinesqCasimirOp_eta (N : ℝ) (ζ : BoussinesqState) (p : ℝ × ℝ) :
    (boussinesqCasimirOp N ζ).eta p = -(1 / (2 * N ^ 2)) * ζ.psi p := by
  unfold boussinesqCasimirOp; rfl

/-- Full `2 × 2` operator skew-symmetry of `J(φ)` (`boussinesqPoissonOp`) under `L²([0, L]²)`
inner products (`eq:J`, `main.tex` line 246): for any smooth periodic state `(ψ, η)` and smooth
periodic covectors `(ζ₁, ζ₂)` and `(ξ₁, ξ₂)`,
`∫ (ζ₁ (J(φ) ξ)_ψ + ζ₂ (J(φ) ξ)_η) = -∫ (ξ₁ (J(φ) ζ)_ψ + ξ₂ (J(φ) ζ)_η)`. -/
theorem boussinesqPoissonOp_skew_integral {L : ℝ} (N : ℝ)
    (ψ η ζ₁ ζ₂ ξ₁ ξ₂ : PeriodicScalar2D L) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (ζ₁.val (x, z) * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨ξ₁.val, ξ₂.val⟩).psi (x, z) +
       ζ₂.val (x, z) * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨ξ₁.val, ξ₂.val⟩).eta (x, z))) =
    -(∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (ξ₁.val (x, z) * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨ζ₁.val, ζ₂.val⟩).psi (x, z) +
       ξ₂.val (x, z) * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨ζ₁.val, ζ₂.val⟩).eta (x, z))) := by
  let vort := ψ.laplacian.smul (-1)
  let buoy := η.smul (N ^ 2)
  have hvort : vort.val = fun q ↦ -laplacian2D ψ.val q := by
    ext q; simp [vort]
  have hbuoy : buoy.val = fun q ↦ N ^ 2 * η.val q := by
    ext q; simp [buoy]
  let T1 := fun (a₁ a₂ b₁ b₂ : PeriodicScalar2D L) ↦
    ((a₁.mul (vort.bracket b₁)).add
      ((a₁.mul (buoy.bracket b₂)).add
        ((a₁.mul b₂.dx).smul (N ^ 2)))).add
      ((a₂.mul (buoy.bracket b₁)).add
        ((a₂.mul b₁.dx).smul (N ^ 2)))
  have hpoint : ∀ (a₁ a₂ b₁ b₂ : PeriodicScalar2D L) (p : ℝ × ℝ),
      a₁.val p * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨b₁.val, b₂.val⟩).psi p +
      a₂.val p * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨b₁.val, b₂.val⟩).eta p =
      ((T1 a₁ a₂ b₁ b₂).smul (1 / 2)).val p := by
    intro a₁ a₂ b₁ b₂ p
    simp only [T1, boussinesqPoissonOp, PeriodicScalar2D.smul_apply, PeriodicScalar2D.add_apply,
      PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply, PeriodicScalar2D.dx_apply,
      hvort, hbuoy]
    ring
  have hint : ∀ (a₁ a₂ b₁ b₂ : PeriodicScalar2D L),
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
        (a₁.val (x, z) * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨b₁.val, b₂.val⟩).psi (x, z) +
         a₂.val (x, z) * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨b₁.val, b₂.val⟩).eta (x, z))) =
      (1 / 2 : ℝ) *
        ((a₁.mul (vort.bracket b₁)).boxIntegral +
         (a₁.mul (buoy.bracket b₂)).boxIntegral +
         N ^ 2 * (a₁.mul b₂.dx).boxIntegral +
         (a₂.mul (buoy.bracket b₁)).boxIntegral +
         N ^ 2 * (a₂.mul b₁.dx).boxIntegral) := by
    intro a₁ a₂ b₁ b₂
    have heq :
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
          (a₁.val (x, z) * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨b₁.val, b₂.val⟩).psi (x, z) +
           a₂.val (x, z) * (boussinesqPoissonOp N ⟨ψ.val, η.val⟩ ⟨b₁.val, b₂.val⟩).eta (x, z))) =
        ((T1 a₁ a₂ b₁ b₂).smul (1 / 2)).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z
      exact hpoint a₁ a₂ b₁ b₂ (x, z)
    rw [heq, PeriodicScalar2D.boxIntegral_smul]
    dsimp only [T1]
    simp only [PeriodicScalar2D.boxIntegral_of_add, PeriodicScalar2D.boxIntegral_smul]
    ring
  rw [hint ζ₁ ζ₂ ξ₁ ξ₂, hint ξ₁ ξ₂ ζ₁ ζ₂]
  have hs1 := ζ₁.poisson_skew_integral vort ξ₁
  have hs2 := ζ₁.poisson_skew_integral buoy ξ₂
  have hs3 := ζ₂.poisson_skew_integral buoy ξ₁
  have hx1 : (ζ₁.mul ξ₂.dx).boxIntegral = -(ξ₂.mul ζ₁.dx).boxIntegral := by
    have hibp := ζ₁.boxIntegral_ibp_x ξ₂
    have hcomm : (ζ₁.dx.mul ξ₂).boxIntegral = (ξ₂.mul ζ₁.dx).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  have hx2 : (ζ₂.mul ξ₁.dx).boxIntegral = -(ξ₁.mul ζ₂.dx).boxIntegral := by
    have hibp := ζ₂.boxIntegral_ibp_x ξ₁
    have hcomm : (ζ₂.dx.mul ξ₁).boxIntegral = (ξ₁.mul ζ₂.dx).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  rw [hs1, hs2, hs3, hx1, hx2]
  ring

/-- Two-dimensional Boussinesq equations (`eq:2D Boussinesq`):
`Δ ψ_t + {ψ, Δ ψ} = -N² η_x` and `η_t + {ψ, η} = ψ_x`. -/
def IsBoussinesqSolution (N : ℝ) (ψ_t η_t : ℝ × ℝ → ℝ) (φ : BoussinesqState) : Prop :=
  (∀ p, laplacian2D ψ_t p + poissonBracket φ.psi (laplacian2D φ.psi) p =
    -N ^ 2 * partialX φ.eta p) ∧
  (∀ p, η_t p + poissonBracket φ.psi φ.eta p = partialX φ.psi p)

lemma isBoussinesqSolution_def (N : ℝ) (ψ_t η_t : ℝ × ℝ → ℝ) (φ : BoussinesqState) :
    IsBoussinesqSolution N ψ_t η_t φ ↔
      (∀ p, laplacian2D ψ_t p + poissonBracket φ.psi (laplacian2D φ.psi) p =
        -N ^ 2 * partialX φ.eta p) ∧
      (∀ p, η_t p + poissonBracket φ.psi φ.eta p = partialX φ.psi p) := by
  unfold IsBoussinesqSolution; rfl

/-- Equivalence between the 2D Boussinesq PDE (`eq:2D Boussinesq`) and the non-canonical
Hamiltonian equation `∂_t (D φ) = J(φ) (2 φ)` (`eq:e general eqn`). -/
theorem boussinesq_hamiltonian_iff (N : ℝ) (hN : N ≠ 0) (ψ_t η_t : ℝ × ℝ → ℝ)
    (φ : BoussinesqState) :
    IsBoussinesqSolution N ψ_t η_t φ ↔
      (∀ p, -laplacian2D ψ_t p =
        (boussinesqPoissonOp N φ ⟨fun q ↦ 2 * φ.psi q, fun q ↦ 2 * φ.eta q⟩).psi p) ∧
      (∀ p, N ^ 2 * η_t p =
        (boussinesqPoissonOp N φ ⟨fun q ↦ 2 * φ.psi q, fun q ↦ 2 * φ.eta q⟩).eta p) := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  unfold IsBoussinesqSolution boussinesqPoissonOp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hp1 := h1 p
      dsimp only
      rw [poissonBracket_smul_right, poissonBracket_smul_right, partialX_smul]
      have hself : poissonBracket (fun q ↦ N ^ 2 * φ.eta q) φ.eta p = 0 := by
        rw [poissonBracket_smul_left, poissonBracket_self, mul_zero]
      have hanti : poissonBracket (fun q ↦ -laplacian2D φ.psi q) φ.psi p =
          poissonBracket φ.psi (laplacian2D φ.psi) p := by
        simp only [poissonBracket_def, partialX_neg, partialZ_neg]
        ring
      rw [hself, hanti]
      linarith
    · have hp2 := h2 p
      dsimp only
      rw [poissonBracket_smul_right, partialX_smul, poissonBracket_smul_left,
        poissonBracket_antisymm φ.eta φ.psi p]
      have heta : η_t p = partialX φ.psi p - poissonBracket φ.psi φ.eta p := by linarith
      rw [heta]
      ring
  · rintro ⟨h1, h2⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hp1 := h1 p
      dsimp only at hp1
      rw [poissonBracket_smul_right, poissonBracket_smul_right, partialX_smul] at hp1
      have hself : poissonBracket (fun q ↦ N ^ 2 * φ.eta q) φ.eta p = 0 := by
        rw [poissonBracket_smul_left, poissonBracket_self, mul_zero]
      have hanti : poissonBracket (fun q ↦ -laplacian2D φ.psi q) φ.psi p =
          poissonBracket φ.psi (laplacian2D φ.psi) p := by
        simp only [poissonBracket_def, partialX_neg, partialZ_neg]
        ring
      rw [hself, hanti] at hp1
      linarith
    · have hp2 := h2 p
      dsimp only at hp2
      rw [poissonBracket_smul_right, partialX_smul, poissonBracket_smul_left,
        poissonBracket_antisymm φ.eta φ.psi p] at hp2
      apply mul_left_cancel₀ hN2
      linarith

/-- Casimir-translation identity (`main.tex` line 263):
`J(φ) (2 C D φ) = -(1 / 2) ∂_x (D φ)`. -/
theorem poisson_casimir_translation (N : ℝ) (hN : N ≠ 0) (φ : BoussinesqState) (p : ℝ × ℝ) :
    let ξ : BoussinesqState :=
      let c := boussinesqCasimirOp N (boussinesqInertiaOp N φ)
      ⟨fun q ↦ 2 * c.psi q, fun q ↦ 2 * c.eta q⟩
    (boussinesqPoissonOp N φ ξ).psi p = -(1 / 2 : ℝ) * partialX (fun q ↦ -laplacian2D φ.psi q) p ∧
    (boussinesqPoissonOp N φ ξ).eta p = -(1 / 2 : ℝ) * partialX (fun q ↦ N ^ 2 * φ.eta q) p := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hxi1 : (fun q ↦ 2 * (boussinesqCasimirOp N (boussinesqInertiaOp N φ)).psi q) =
      (fun q ↦ -φ.eta q) := by
    ext q
    simp only [boussinesqCasimirOp, boussinesqInertiaOp]
    field_simp [hN2]
  have hxi2 : (fun q ↦ 2 * (boussinesqCasimirOp N (boussinesqInertiaOp N φ)).eta q) =
      (fun q ↦ (1 / N ^ 2) * laplacian2D φ.psi q) := by
    ext q
    simp only [boussinesqCasimirOp, boussinesqInertiaOp]
    field_simp [hN2]
  dsimp only
  rw [hxi1, hxi2]
  constructor
  · simp only [boussinesqPoissonOp, poissonBracket_neg_right, poissonBracket_smul_left,
      poissonBracket_smul_right, partialX_smul]
    have hlin : N ^ 2 * ((1 / N ^ 2) * partialX (laplacian2D φ.psi) p) =
        partialX (laplacian2D φ.psi) p := by
      field_simp [hN2]
    rw [hlin, partialX_neg]
    have hneg : poissonBracket (fun q ↦ -laplacian2D φ.psi q) φ.eta p =
        -poissonBracket (laplacian2D φ.psi) φ.eta p := by
      simp only [poissonBracket_def, partialX_neg, partialZ_neg]
      ring
    have hterm : (1 / N ^ 2) * (N ^ 2 * poissonBracket φ.eta (laplacian2D φ.psi) p) =
        poissonBracket φ.eta (laplacian2D φ.psi) p := by
      field_simp [hN2]
    rw [hneg, hterm, poissonBracket_antisymm (laplacian2D φ.psi) φ.eta p]
    ring
  · simp only [boussinesqPoissonOp, poissonBracket_neg_right, poissonBracket_smul_left,
      poissonBracket_self, partialX_neg, partialX_smul]
    ring

/-- The nonlinear part of `J(φ)` annihilates `C D φ` (`main.tex` line 266). -/
theorem nonlinear_poisson_kernel_casimir (N : ℝ) (hN : N ≠ 0) (φ : BoussinesqState) (p : ℝ × ℝ) :
    let c := boussinesqCasimirOp N (boussinesqInertiaOp N φ)
    (boussinesqNonlinearPoissonOp N φ c).psi p = 0 ∧
    (boussinesqNonlinearPoissonOp N φ c).eta p = 0 := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hc1 : (boussinesqCasimirOp N (boussinesqInertiaOp N φ)).psi =
      (fun q ↦ -(1 / 2 : ℝ) * φ.eta q) := by
    ext q
    simp only [boussinesqCasimirOp, boussinesqInertiaOp]
    field_simp [hN2]
  have hc2 : (boussinesqCasimirOp N (boussinesqInertiaOp N φ)).eta =
      (fun q ↦ (1 / (2 * N ^ 2)) * laplacian2D φ.psi q) := by
    ext q
    simp only [boussinesqCasimirOp, boussinesqInertiaOp]
    field_simp [hN2]
  dsimp only
  simp only [boussinesqNonlinearPoissonOp]
  rw [hc1, hc2, poissonBracket_smul_left, poissonBracket_smul_right, poissonBracket_smul_right]
  constructor
  · have hneg : poissonBracket (fun q ↦ -laplacian2D φ.psi q) φ.eta p =
        -poissonBracket (laplacian2D φ.psi) φ.eta p := by
      simp only [poissonBracket_def, partialX_neg, partialZ_neg]
      ring
    rw [hneg, poissonBracket_antisymm (laplacian2D φ.psi) φ.eta p]
    field_simp [hN2]
    ring
  · rw [poissonBracket_smul_left, poissonBracket_smul_right, poissonBracket_self]
    ring

/-- Total Boussinesq energy `E = ∫ (-ψ Δψ + N² η²)` over `[0, L]²` (`eq:energy`). -/
noncomputable def boussinesqEnergy {L : ℝ} (N : ℝ) (ψ η : PeriodicScalar2D L) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
    (-ψ.val (x, z) * laplacian2D ψ.val (x, z) + N ^ 2 * (η.val (x, z)) ^ 2)

lemma boussinesqEnergy_def {L : ℝ} (N : ℝ) (ψ η : PeriodicScalar2D L) :
    boussinesqEnergy N ψ η = ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (-ψ.val (x, z) * laplacian2D ψ.val (x, z) + N ^ 2 * (η.val (x, z)) ^ 2) := by
  unfold boussinesqEnergy; rfl

/-- Boussinesq pseudomomentum `P = ∫ η Δψ` over `[0, L]²` (`eq:pm`). -/
noncomputable def boussinesqPseudomomentum {L : ℝ} (ψ η : PeriodicScalar2D L) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, η.val (x, z) * laplacian2D ψ.val (x, z)

lemma boussinesqPseudomomentum_def {L : ℝ} (ψ η : PeriodicScalar2D L) :
    boussinesqPseudomomentum ψ η =
      ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, η.val (x, z) * laplacian2D ψ.val (x, z) := by
  unfold boussinesqPseudomomentum; rfl

/-- Quadratic form identity `⟪φ, D φ⟫ = E` (`eq:energy`). -/
theorem boussinesqEnergy_eq_quadForm {L : ℝ} (N : ℝ) (ψ η : PeriodicScalar2D L) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (ψ.val (x, z) * (boussinesqInertiaOp N ⟨ψ.val, η.val⟩).psi (x, z) +
       η.val (x, z) * (boussinesqInertiaOp N ⟨ψ.val, η.val⟩).eta (x, z))) =
      boussinesqEnergy N ψ η := by
  unfold boussinesqEnergy boussinesqInertiaOp
  congr 1 with x
  congr 1 with z
  ring

/-- Quadratic form identity `⟪D φ, C D φ⟫ = P` (`eq:pm`). -/
theorem boussinesqPseudomomentum_eq_quadForm {L : ℝ} (N : ℝ) (hN : N ≠ 0)
    (ψ η : PeriodicScalar2D L) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      let dφ := boussinesqInertiaOp N ⟨ψ.val, η.val⟩
      let cdφ := boussinesqCasimirOp N dφ
      dφ.psi (x, z) * cdφ.psi (x, z) + dφ.eta (x, z) * cdφ.eta (x, z)) =
      boussinesqPseudomomentum ψ η := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  unfold boussinesqPseudomomentum boussinesqInertiaOp boussinesqCasimirOp
  congr 1 with x
  congr 1 with z
  field_simp [hN2]
  ring

/-- Energy equals the positive semi-definite Dirichlet plus potential integral
`∫ (|∇ψ|² + N² η²)`. -/
theorem boussinesqEnergy_eq_gradient_norm {L : ℝ} (N : ℝ) (ψ η : PeriodicScalar2D L) :
    boussinesqEnergy N ψ η =
      ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
        ((partialX ψ.val (x, z)) ^ 2 + (partialZ ψ.val (x, z)) ^ 2 +
          N ^ 2 * (η.val (x, z)) ^ 2) := by
  have hdx : ψ.dx.val = partialX ψ.val := funext ψ.dx_apply
  have hdz : ψ.dz.val = partialZ ψ.val := funext ψ.dz_apply
  have hlap : ∀ p : ℝ × ℝ,
      -ψ.val p * laplacian2D ψ.val p =
        -((ψ.dx.dx.mul ψ).val p + (ψ.dz.dz.mul ψ).val p) := by
    intro p
    rw [laplacian2D_def, PeriodicScalar2D.mul_apply, PeriodicScalar2D.mul_apply,
      PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply, hdx, hdz]
    ring
  have hsm1 : ContDiff ℝ ⊤ (fun p ↦ -ψ.val p * laplacian2D ψ.val p) :=
    ContDiff.mul (ContDiff.neg ψ.smooth) ψ.laplacian.smooth
  have hsm2 : ContDiff ℝ ⊤ (fun p ↦ N ^ 2 * (η.val p) ^ 2) :=
    ContDiff.mul contDiff_const (ContDiff.pow η.smooth 2)
  have hsm3 : ContDiff ℝ ⊤ (fun p ↦ (partialX ψ.val p) ^ 2 + (partialZ ψ.val p) ^ 2) := by
    have hsm3' : ContDiff ℝ ⊤ (fun p ↦ (ψ.dx.val p) ^ 2 + (ψ.dz.val p) ^ 2) :=
      ContDiff.add (ContDiff.pow ψ.dx.smooth 2) (ContDiff.pow ψ.dz.smooth 2)
    simpa only [hdx, hdz] using hsm3'
  unfold boussinesqEnergy
  have hsplit1 : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (-ψ.val (x, z) * laplacian2D ψ.val (x, z) + N ^ 2 * (η.val (x, z)) ^ 2)) =
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, -ψ.val (x, z) * laplacian2D ψ.val (x, z)) +
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * (η.val (x, z)) ^ 2) := by
    have hinner : ∀ x, (∫ z in (0 : ℝ)..L,
        (-ψ.val (x, z) * laplacian2D ψ.val (x, z) + N ^ 2 * (η.val (x, z)) ^ 2)) =
        (∫ z in (0 : ℝ)..L, -ψ.val (x, z) * laplacian2D ψ.val (x, z)) +
        (∫ z in (0 : ℝ)..L, N ^ 2 * (η.val (x, z)) ^ 2) := by
      intro x
      exact intervalIntegral.integral_add
        ((hsm1.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L)
        ((hsm2.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L)
    simp_rw [hinner]
    exact intervalIntegral.integral_add
      (continuous_box_outer_intervalIntegrable hsm1.continuous L)
      (continuous_box_outer_intervalIntegrable hsm2.continuous L)
  have hsplit2 : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      ((partialX ψ.val (x, z)) ^ 2 + (partialZ ψ.val (x, z)) ^ 2 +
        N ^ 2 * (η.val (x, z)) ^ 2)) =
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
        ((partialX ψ.val (x, z)) ^ 2 + (partialZ ψ.val (x, z)) ^ 2)) +
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * (η.val (x, z)) ^ 2) := by
    have hinner : ∀ x, (∫ z in (0 : ℝ)..L,
        ((partialX ψ.val (x, z)) ^ 2 + (partialZ ψ.val (x, z)) ^ 2 +
          N ^ 2 * (η.val (x, z)) ^ 2)) =
        (∫ z in (0 : ℝ)..L, ((partialX ψ.val (x, z)) ^ 2 + (partialZ ψ.val (x, z)) ^ 2)) +
        (∫ z in (0 : ℝ)..L, N ^ 2 * (η.val (x, z)) ^ 2) := by
      intro x
      exact intervalIntegral.integral_add
        ((hsm3.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L)
        ((hsm2.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L)
    simp_rw [hinner]
    exact intervalIntegral.integral_add
      (continuous_box_outer_intervalIntegrable hsm3.continuous L)
      (continuous_box_outer_intervalIntegrable hsm2.continuous L)
  rw [hsplit1, hsplit2]
  congr 1
  have hx_term : (ψ.dx.mul ψ.dx).boxIntegral = -(ψ.dx.dx.mul ψ).boxIntegral := by
    have h := ψ.dx.boxIntegral_ibp_x ψ
    linarith
  have hz_term : (ψ.dz.mul ψ.dz).boxIntegral = -(ψ.dz.dz.mul ψ).boxIntegral := by
    have h := ψ.dz.boxIntegral_ibp_z ψ
    linarith
  have hsum_lhs : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      -ψ.val (x, z) * laplacian2D ψ.val (x, z)) =
      -((ψ.dx.dx.mul ψ).boxIntegral + (ψ.dz.dz.mul ψ).boxIntegral) := by
    have hadd := (ψ.dx.dx.mul ψ).boxIntegral_add (ψ.dz.dz.mul ψ)
    rw [← hadd, PeriodicScalar2D.boxIntegral_def]
    simp_rw [← intervalIntegral.integral_neg]
    congr 1 with x
    congr 1 with z
    exact hlap (x, z)
  have hsum_rhs : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      ((partialX ψ.val (x, z)) ^ 2 + (partialZ ψ.val (x, z)) ^ 2)) =
      (ψ.dx.mul ψ.dx).boxIntegral + (ψ.dz.mul ψ.dz).boxIntegral := by
    have hadd := (ψ.dx.mul ψ.dx).boxIntegral_add (ψ.dz.mul ψ.dz)
    rw [← hadd, PeriodicScalar2D.boxIntegral_def]
    congr 1 with x
    congr 1 with z
    simp [PeriodicScalar2D.mul_apply, PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply, sq]
  rw [hsum_lhs, hsum_rhs, hx_term, hz_term]
  ring

/-- Instantaneous energy conservation law (`main.tex` line 234): for any periodic solution
`(ψ, η)` with time derivatives `(ψ_t, η_t)` satisfying `IsBoussinesqSolution`, the energy time
derivative `∫ (-ψ Δ ψ_t + N² η η_t)` vanishes identically. -/
theorem boussinesq_energy_conserved {L : ℝ} (N : ℝ)
    (ψ η ψ_t η_t : PeriodicScalar2D L)
    (hsol : IsBoussinesqSolution N ψ_t.val η_t.val ⟨ψ.val, η.val⟩) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z) +
        N ^ 2 * η.val (x, z) * η_t.val (x, z))) = 0 := by
  unfold IsBoussinesqSolution at hsol
  rcases hsol with ⟨h1, h2⟩
  have hlap_fun : ψ.laplacian.val = laplacian2D ψ.val := funext ψ.laplacian_apply
  have hpoint : ∀ p : ℝ × ℝ,
      -ψ.val p * laplacian2D ψ_t.val p + N ^ 2 * η.val p * η_t.val p =
        (ψ.mul (ψ.bracket ψ.laplacian)).val p +
        N ^ 2 * ((ψ.mul η.dx).val p + (η.mul ψ.dx).val p) -
        N ^ 2 * (η.mul (ψ.bracket η)).val p := by
    intro p
    have hp1 := h1 p
    have hp2 := h2 p
    dsimp only at hp1 hp2
    have hlap_eq : laplacian2D ψ_t.val p =
        -N ^ 2 * partialX η.val p - poissonBracket ψ.val (laplacian2D ψ.val) p := by linarith
    have heta_eq : η_t.val p = partialX ψ.val p - poissonBracket ψ.val η.val p := by linarith
    rw [hlap_eq, heta_eq]
    simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply,
      PeriodicScalar2D.dx_apply, hlap_fun]
    ring
  have h1_zero : (ψ.mul (ψ.bracket ψ.laplacian)).boxIntegral = 0 := by
    have hskew := ψ.poisson_skew_integral ψ ψ.laplacian
    have hself0 : (ψ.laplacian.mul (ψ.bracket ψ)).boxIntegral = 0 := by
      rw [PeriodicScalar2D.boxIntegral_def]
      simp [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply, poissonBracket_self]
    linarith
  have h2_zero : (ψ.mul η.dx).boxIntegral + (η.mul ψ.dx).boxIntegral = 0 := by
    have hibp := ψ.boxIntegral_ibp_x η
    have hcomm : (ψ.dx.mul η).boxIntegral = (η.mul ψ.dx).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  have h3_zero : (η.mul (ψ.bracket η)).boxIntegral = 0 := by
    have hskew := η.poisson_skew_integral ψ η
    linarith
  let A := ψ.mul (ψ.bracket ψ.laplacian)
  let B1 := ψ.mul η.dx
  let B2 := η.mul ψ.dx
  let C := η.mul (ψ.bracket η)
  have hsmB : ContDiff ℝ ⊤ (fun p ↦ N ^ 2 * (B1.val p + B2.val p)) :=
    ContDiff.mul contDiff_const (ContDiff.add B1.smooth B2.smooth)
  have hsmC : ContDiff ℝ ⊤ (fun p ↦ N ^ 2 * C.val p) :=
    ContDiff.mul contDiff_const C.smooth
  have htotal :
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
        (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z) +
          N ^ 2 * η.val (x, z) * η_t.val (x, z))) =
      A.boxIntegral + N ^ 2 * (B1.boxIntegral + B2.boxIntegral) - N ^ 2 * C.boxIntegral := by
    have hB : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * (B1.val (x, z) + B2.val (x, z))) =
        N ^ 2 * (B1.boxIntegral + B2.boxIntegral) := by
      rw [← B1.boxIntegral_add B2, PeriodicScalar2D.boxIntegral_def]
      simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
    have hC : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * C.val (x, z)) =
        N ^ 2 * C.boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def]
      simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
    rw [← hB, ← hC, PeriodicScalar2D.boxIntegral_def]
    have h12 : ∀ x, (∫ z in (0 : ℝ)..L,
        (A.val (x, z) + N ^ 2 * (B1.val (x, z) + B2.val (x, z)) - N ^ 2 * C.val (x, z))) =
        (∫ z in (0 : ℝ)..L, A.val (x, z)) +
        (∫ z in (0 : ℝ)..L, N ^ 2 * (B1.val (x, z) + B2.val (x, z))) -
        (∫ z in (0 : ℝ)..L, N ^ 2 * C.val (x, z)) := by
      intro x
      have i1 : IntervalIntegrable (fun z ↦ A.val (x, z)) volume 0 L :=
        (A.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      have i2 : IntervalIntegrable (fun z ↦ N ^ 2 * (B1.val (x, z) + B2.val (x, z))) volume 0 L :=
        (hsmB.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      have i3 : IntervalIntegrable (fun z ↦ N ^ 2 * C.val (x, z)) volume 0 L :=
        (hsmC.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    have houter : (∫ x in (0 : ℝ)..L,
        ((∫ z in (0 : ℝ)..L, A.val (x, z)) +
         (∫ z in (0 : ℝ)..L, N ^ 2 * (B1.val (x, z) + B2.val (x, z))) -
         (∫ z in (0 : ℝ)..L, N ^ 2 * C.val (x, z)))) =
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, A.val (x, z)) +
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * (B1.val (x, z) + B2.val (x, z))) -
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * C.val (x, z)) := by
      have o1 := continuous_box_outer_intervalIntegrable A.smooth.continuous L
      have o2 := continuous_box_outer_intervalIntegrable hsmB.continuous L
      have o3 := continuous_box_outer_intervalIntegrable hsmC.continuous L
      rw [intervalIntegral.integral_sub (o1.add o2) o3, intervalIntegral.integral_add o1 o2]
    calc (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
          (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z) +
            N ^ 2 * η.val (x, z) * η_t.val (x, z))) =
        ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
          (A.val (x, z) + N ^ 2 * (B1.val (x, z) + B2.val (x, z)) - N ^ 2 * C.val (x, z)) := by
          congr 1 with x; congr 1 with z; exact hpoint (x, z)
      _ = ∫ x in (0 : ℝ)..L,
          ((∫ z in (0 : ℝ)..L, A.val (x, z)) +
           (∫ z in (0 : ℝ)..L, N ^ 2 * (B1.val (x, z) + B2.val (x, z))) -
           (∫ z in (0 : ℝ)..L, N ^ 2 * C.val (x, z))) := by
          congr 1 with x; exact h12 x
      _ = _ := houter
  dsimp only [A, B1, B2, C] at htotal
  rw [htotal, h1_zero, h2_zero, h3_zero]
  ring

/-- Instantaneous pseudomomentum conservation law (`main.tex` line 234): for any periodic solution
`(ψ, η)` with time derivatives `(ψ_t, η_t)` satisfying `IsBoussinesqSolution`, the pseudomomentum
time derivative `∫ (η_t Δψ + η Δ ψ_t)` vanishes identically. -/
theorem boussinesq_pseudomomentum_conserved {L : ℝ} (N : ℝ)
    (ψ η ψ_t η_t : PeriodicScalar2D L)
    (hsol : IsBoussinesqSolution N ψ_t.val η_t.val ⟨ψ.val, η.val⟩) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (η_t.val (x, z) * laplacian2D ψ.val (x, z) +
        η.val (x, z) * laplacian2D ψ_t.val (x, z))) = 0 := by
  unfold IsBoussinesqSolution at hsol
  rcases hsol with ⟨h1, h2⟩
  have hdx : ψ.dx.val = partialX ψ.val := funext ψ.dx_apply
  have hdz : ψ.dz.val = partialZ ψ.val := funext ψ.dz_apply
  have hlap_fun : ψ.laplacian.val = laplacian2D ψ.val := funext ψ.laplacian_apply
  have hpoint : ∀ p : ℝ × ℝ,
      η_t.val p * laplacian2D ψ.val p + η.val p * laplacian2D ψ_t.val p =
        -((ψ.bracket η).mul ψ.laplacian).val p -
        (η.mul (ψ.bracket ψ.laplacian)).val p +
        (ψ.dx.mul ψ.laplacian).val p -
        N ^ 2 * (η.mul η.dx).val p := by
    intro p
    have hp1 := h1 p
    have hp2 := h2 p
    dsimp only at hp1 hp2
    have hlap_eq : laplacian2D ψ_t.val p =
        -N ^ 2 * partialX η.val p - poissonBracket ψ.val (laplacian2D ψ.val) p := by linarith
    have heta_eq : η_t.val p = partialX ψ.val p - poissonBracket ψ.val η.val p := by linarith
    rw [hlap_eq, heta_eq]
    simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply,
      PeriodicScalar2D.dx_apply, hlap_fun]
    ring
  have hbr_zero : ((ψ.bracket η).mul ψ.laplacian).boxIntegral +
      (η.mul (ψ.bracket ψ.laplacian)).boxIntegral = 0 := by
    have hskew := η.poisson_skew_integral ψ ψ.laplacian
    have hcomm : ((ψ.bracket η).mul ψ.laplacian).boxIntegral =
        (ψ.laplacian.mul (ψ.bracket η)).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  have hlap_dx_zero : (ψ.dx.mul ψ.laplacian).boxIntegral = 0 := by
    have h1x : (ψ.dx.mul ψ.dx.dx).boxIntegral = 0 := by
      have h := ψ.dx.boxIntegral_ibp_x ψ.dx
      have hcomm : (ψ.dx.dx.mul ψ.dx).boxIntegral = (ψ.dx.mul ψ.dx.dx).boxIntegral := by
        rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
        congr 1 with x; congr 1 with z; simp [mul_comm]
      linarith
    have h2x : (ψ.dx.mul ψ.dz.dz).boxIntegral = 0 := by
      have hibp1 := ψ.dx.boxIntegral_ibp_z ψ.dz
      have hibp2 := ψ.dz.boxIntegral_ibp_x ψ.dz
      have hcomm2 : (ψ.dx.dz.mul ψ.dz).boxIntegral = (ψ.dz.mul ψ.dz.dx).boxIntegral := by
        rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
        congr 1 with x; congr 1 with z
        simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply,
          hdx, hdz, partialX_partialZ_comm ψ.smooth (x, z)]
        ring
      have hcomm3 : (ψ.dz.dx.mul ψ.dz).boxIntegral = (ψ.dz.mul ψ.dz.dx).boxIntegral := by
        rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
        congr 1 with x; congr 1 with z; simp [mul_comm]
      linarith
    have hsplit : (ψ.dx.mul ψ.laplacian).boxIntegral =
        (ψ.dx.mul ψ.dx.dx).boxIntegral + (ψ.dx.mul ψ.dz.dz).boxIntegral := by
      have hadd := (ψ.dx.mul ψ.dx.dx).boxIntegral_add (ψ.dx.mul ψ.dz.dz)
      rw [← hadd, PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z
      simp [PeriodicScalar2D.mul_apply, PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply,
        hdx, hdz, laplacian2D_def, mul_add]
    rw [hsplit, h1x, h2x]
    ring
  have heta_dx_zero : (η.mul η.dx).boxIntegral = 0 := by
    have h := η.boxIntegral_ibp_x η
    have hcomm : (η.dx.mul η).boxIntegral = (η.mul η.dx).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  let A := (ψ.bracket η).mul ψ.laplacian
  let B := η.mul (ψ.bracket ψ.laplacian)
  let C := ψ.dx.mul ψ.laplacian
  let E := η.mul η.dx
  have hsmE : ContDiff ℝ ⊤ (fun p ↦ N ^ 2 * E.val p) :=
    ContDiff.mul contDiff_const E.smooth
  have htotal :
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
        (η_t.val (x, z) * laplacian2D ψ.val (x, z) +
          η.val (x, z) * laplacian2D ψ_t.val (x, z))) =
      -(A.boxIntegral + B.boxIntegral) + C.boxIntegral - N ^ 2 * E.boxIntegral := by
    have hE : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * E.val (x, z)) =
        N ^ 2 * E.boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def]
      simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
    have hinner : ∀ x, (∫ z in (0 : ℝ)..L,
        (-A.val (x, z) - B.val (x, z) + C.val (x, z) - N ^ 2 * E.val (x, z))) =
        (∫ z in (0 : ℝ)..L, -A.val (x, z)) - (∫ z in (0 : ℝ)..L, B.val (x, z)) +
        (∫ z in (0 : ℝ)..L, C.val (x, z)) -
        (∫ z in (0 : ℝ)..L, N ^ 2 * E.val (x, z)) := by
      intro x
      have i1n : IntervalIntegrable (fun z ↦ -A.val (x, z)) volume 0 L :=
        (A.smooth.neg.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      have i2 : IntervalIntegrable (fun z ↦ B.val (x, z)) volume 0 L :=
        (B.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      have i3 : IntervalIntegrable (fun z ↦ C.val (x, z)) volume 0 L :=
        (C.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      have i4 : IntervalIntegrable (fun z ↦ N ^ 2 * E.val (x, z)) volume 0 L :=
        (hsmE.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      rw [intervalIntegral.integral_sub ((i1n.sub i2).add i3) i4,
        intervalIntegral.integral_add (i1n.sub i2) i3,
        intervalIntegral.integral_sub i1n i2]
    have houter : (∫ x in (0 : ℝ)..L,
        ((∫ z in (0 : ℝ)..L, -A.val (x, z)) - (∫ z in (0 : ℝ)..L, B.val (x, z)) +
         (∫ z in (0 : ℝ)..L, C.val (x, z)) -
         (∫ z in (0 : ℝ)..L, N ^ 2 * E.val (x, z)))) =
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, -A.val (x, z)) -
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, B.val (x, z)) +
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, C.val (x, z)) -
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * E.val (x, z)) := by
      have o1n := continuous_box_outer_intervalIntegrable A.smooth.neg.continuous L
      have o2 := continuous_box_outer_intervalIntegrable B.smooth.continuous L
      have o3 := continuous_box_outer_intervalIntegrable C.smooth.continuous L
      have o4 := continuous_box_outer_intervalIntegrable hsmE.continuous L
      rw [intervalIntegral.integral_sub ((o1n.sub o2).add o3) o4,
        intervalIntegral.integral_add (o1n.sub o2) o3,
        intervalIntegral.integral_sub o1n o2]
    have hAneg : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, -A.val (x, z)) = -A.boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def]
      simp_rw [intervalIntegral.integral_neg]
    calc (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
          (η_t.val (x, z) * laplacian2D ψ.val (x, z) +
            η.val (x, z) * laplacian2D ψ_t.val (x, z))) =
        ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
          (-A.val (x, z) - B.val (x, z) + C.val (x, z) - N ^ 2 * E.val (x, z)) := by
          congr 1 with x; congr 1 with z; exact hpoint (x, z)
      _ = ∫ x in (0 : ℝ)..L,
          ((∫ z in (0 : ℝ)..L, -A.val (x, z)) - (∫ z in (0 : ℝ)..L, B.val (x, z)) +
           (∫ z in (0 : ℝ)..L, C.val (x, z)) -
           (∫ z in (0 : ℝ)..L, N ^ 2 * E.val (x, z))) := by
          congr 1 with x; exact hinner x
      _ = (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, -A.val (x, z)) -
          (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, B.val (x, z)) +
          (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, C.val (x, z)) -
          (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * E.val (x, z)) := houter
      _ = -(A.boxIntegral + B.boxIntegral) + C.boxIntegral - N ^ 2 * E.boxIntegral := by
          rw [hAneg, hE, ← PeriodicScalar2D.boxIntegral_def, ← PeriodicScalar2D.boxIntegral_def]
          ring
  dsimp only [A, B, C, E] at htotal
  rw [htotal, hbr_zero, hlap_dx_zero, heta_dx_zero]
  ring

end Papers.arxiv_2311_04183
