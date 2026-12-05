module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Joshua Burby, "A BBGKY-like
   Hierarchy for Quantum Field Theories", arXiv:2310.10940 (v1),
   https://arxiv.org/abs/2310.10940v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.WeylConjugation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Scalar Field RDM Dynamics and Quartic Hierarchy

Formalization of the relativistic bosonic Fock realization, smeared Lorentz canonical commutation
relations, free Klein–Gordon reduced density matrix (RDM) evolution, and quartic interacting scalar
RDM hierarchy in Section 4 of Michael Updike and Joshua Burby, *A BBGKY-like Hierarchy for Quantum
Field Theories*, `arXiv:2310.10940v1`, under standard Lean axioms.

All three-dimensional momenta live on `EuclideanSpace ℝ (Fin 3)`, one-particle mode wavepackets
live in $L^2(\mathbb{R}^3; \mathbb{C})$, bosonic Fock states and unbounded ladder and number
operators live on `SymmetricFock.SymFock (Lp ℂ 2 volume)`, and test wavepackets live in
`SchwartzMap`.

## Main declarations

* `Papers.arxiv_2310_10940.dispersionEnergy`, `Papers.arxiv_2310_10940.lorentzWeight`,
  `Papers.arxiv_2310_10940.lorentzAnnihilOp`, `Papers.arxiv_2310_10940.lorentzCreateOp`,
  `Papers.arxiv_2310_10940.lorentzAnnihilOp_lorentzCreateOp_comm`,
  `Papers.arxiv_2310_10940.lorentzIndexedCCR`,
  `Papers.arxiv_2310_10940.lorentzCoherentState`,
  `Papers.arxiv_2310_10940.smearedRDM_lorentzCoherentState`: relativistic dispersion, Lorentz
  measure weight, single- and multi-species smeared Lorentz CCR, and bosonic Fock coherent-state
  RDMs.
* `Papers.arxiv_2310_10940.freeKleinGordonOneParticleUnitary`,
  `Papers.arxiv_2310_10940.freeScalarFockUnitary`, `Papers.arxiv_2310_10940.freeScalarRDM`,
  `Papers.arxiv_2310_10940.hasDerivAt_freeScalarRDM`,
  `Papers.arxiv_2310_10940.erratum_free_scalar_rdm_printed_false`: free Klein–Gordon unitary
  evolution, repaired free scalar RDM ODE, and compiling counterexample to the printed ODE.
* `Papers.arxiv_2310_10940.commutator_fockFinAnnihil_quartic`,
  `Papers.arxiv_2310_10940.commutator_fockFinCreateAnnihil_quartic`,
  `Papers.arxiv_2310_10940.quarticRawContraction10_eq_quarticRDM10RHS`,
  `Papers.arxiv_2310_10940.quarticRawContraction11_eq_quarticRDM11RHS`,
  `Papers.arxiv_2310_10940.quarticRDM11RHS_diag_eq_zero`,
  `Papers.arxiv_2310_10940.erratum_quartic_measure_exponent_asymmetry`: quartic scalar Fock
  commutators, coupled RDM hierarchy equations, diagonal momentum occupation conservation, and
  $(2\pi)^2$ measure-exponent counterexample.

## Source correspondence

* `Arxiv_Draft.tex` (`arXiv:2310.10940v1`):
  * `\label{sec:4}`, lines 192–218: relativistic dispersion, Lorentz CCR, free
    scalar RDM evolution equation, and quartic interacting scalar RDM hierarchy equations.

## Formalization Notes

Two statement discrepancies in compiled Section 4 of `arXiv:2310.10940v1` are paired with repaired
statements and compiling counterexamples on genuine carriers:

1. **Free scalar RDM ODE (Section 4, lines 202–203)**: the compiled display writes 3-vectors
   $\mathbf{p}_j$ multiplied by $t$ instead of energies $E_{\mathbf{p}_j}$ with no factor of $t$
   (`erratum_free_scalar_rdm_printed_false`, repaired in `hasDerivAt_freeScalarRDM`).
2. **Quartic measure exponent (Section 4, line 210)**: the second integral prints $(2\pi)^2$
   instead of $(2\pi)^3$, scaling both contractions and hence the full RHS by $2\pi \ne 1$
   (`erratum_quartic_measure_exponent_asymmetry`, repaired in
   `quarticRawContraction10_eq_quarticRDM10RHS`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10940

open Complex Filter MeasureTheory PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace SchwartzMap Topology

/-! ### 1. Relativistic Dispersion, Lorentz Measure, and Bosonic Fock Realization -/

/-- Three-dimensional Euclidean momentum and position space $\mathbb{R}^3$. -/
abbrev Momentum3D : Type := EuclideanSpace ℝ (Fin 3)

/-- Canonical one-particle momentum Hilbert space $L^2(\mathbb{R}^3; \mathbb{C})$. -/
abbrev ModeSpace3D : Type := Lp (α := Momentum3D) ℂ 2 volume

/-- Bosonic symmetric Fock space $\mathcal{F}_s(L^2(\mathbb{R}^3; \mathbb{C}))$. -/
abbrev BosonicFock3D : Type := SymFock ModeSpace3D

private theorem finrank_momentum3D : Module.finrank ℝ Momentum3D = 3 :=
  finrank_euclideanSpace_fin

private theorem integral_neg_momentum3D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Momentum3D → E) : (∫ p : Momentum3D, f (-p)) = ∫ p : Momentum3D, f p := by
  have h := Measure.integral_comp_smul (volume : Measure Momentum3D) f (-1 : ℝ)
  rw [finrank_momentum3D] at h
  have habs : |((-1 : ℝ) ^ 3)⁻¹| = 1 := by norm_num
  rw [habs, one_smul] at h
  simpa only [neg_one_smul] using h

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Relativistic single-particle dispersion energy $E_{\mathbf{p}} = \sqrt{\|\mathbf{p}\|^2 + m^2}$.
-/
def dispersionEnergy (m : ℝ) (p : Momentum3D) : ℝ :=
  Real.sqrt (‖p‖ ^ 2 + m ^ 2)

theorem dispersionEnergy_def (m : ℝ) (p : Momentum3D) :
    dispersionEnergy m p = Real.sqrt (‖p‖ ^ 2 + m ^ 2) := (rfl)

@[simp, grind =]
theorem dispersionEnergy_neg (m : ℝ) (p : Momentum3D) :
    dispersionEnergy m (-p) = dispersionEnergy m p := by
  rw [dispersionEnergy_def, dispersionEnergy_def, norm_neg]

theorem dispersionEnergy_nonneg (m : ℝ) (p : Momentum3D) : 0 ≤ dispersionEnergy m p :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem dispersionEnergy_sq (m : ℝ) (p : Momentum3D) :
    dispersionEnergy m p ^ 2 = ‖p‖ ^ 2 + m ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp, grind =]
theorem dispersionEnergy_zero_momentum {m : ℝ} (hm : 0 ≤ m) : dispersionEnergy m 0 = m := by
  rw [dispersionEnergy_def, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hm]

/-- Lower bound $m \le E_{\mathbf{p}}$ for $m \ge 0$. -/
theorem le_dispersionEnergy {m : ℝ} (hm : 0 ≤ m) (p : Momentum3D) :
    m ≤ dispersionEnergy m p := by
  calc
    m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm).symm
    _ ≤ Real.sqrt (‖p‖ ^ 2 + m ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p‖])
    _ = dispersionEnergy m p := (dispersionEnergy_def m p).symm

/-- Upper bound $E_{\mathbf{p}} \le \|\mathbf{p}\| + |m|$. -/
theorem dispersionEnergy_le_norm_add_abs (m : ℝ) (p : Momentum3D) :
    dispersionEnergy m p ≤ ‖p‖ + |m| := by
  rw [dispersionEnergy_def, ← Real.sqrt_sq (by positivity : 0 ≤ ‖p‖ + |m|)]
  refine Real.sqrt_le_sqrt ?_
  have hsq : |m| ^ 2 = m ^ 2 := sq_abs m
  nlinarith [norm_nonneg p, abs_nonneg m]

/-- Strict positivity $0 < E_{\mathbf{p}}$ for $m > 0$. -/
theorem dispersionEnergy_pos {m : ℝ} (hm : 0 < m) (p : Momentum3D) :
    0 < dispersionEnergy m p :=
  lt_of_lt_of_le hm (le_dispersionEnergy hm.le p)

/-- Strict inequality $m < E_{\mathbf{p}}$ whenever $m > 0$ and $\mathbf{p} \ne 0$. -/
theorem lt_dispersionEnergy_of_ne_zero {m : ℝ} (hm : 0 < m) {p : Momentum3D} (hp : p ≠ 0) :
    m < dispersionEnergy m p := by
  have hp_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  calc
    m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
    _ < Real.sqrt (‖p‖ ^ 2 + m ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg m) (by linarith)
    _ = dispersionEnergy m p := (dispersionEnergy_def m p).symm

theorem continuous_dispersionEnergy (m : ℝ) : Continuous (dispersionEnergy m) := by
  change Continuous fun p : Momentum3D ↦ Real.sqrt (‖p‖ ^ 2 + m ^ 2)
  fun_prop

/-- Lorentz-invariant momentum measure density $((2\pi)^3 (2 E_{\mathbf{p}}))^{-1}$. -/
def lorentzWeight (m : ℝ) (p : Momentum3D) : ℝ :=
  ((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p))⁻¹

theorem lorentzWeight_def (m : ℝ) (p : Momentum3D) :
    lorentzWeight m p = ((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p))⁻¹ := (rfl)

@[simp, grind =]
theorem lorentzWeight_neg (m : ℝ) (p : Momentum3D) :
    lorentzWeight m (-p) = lorentzWeight m p := by
  rw [lorentzWeight_def, lorentzWeight_def, dispersionEnergy_neg]

theorem lorentzWeight_nonneg (m : ℝ) (p : Momentum3D) : 0 ≤ lorentzWeight m p :=
  inv_nonneg.mpr (mul_nonneg (by positivity)
    (mul_nonneg zero_le_two (dispersionEnergy_nonneg m p)))

/-- Strict positivity of `lorentzWeight m p` when $m > 0$. -/
theorem lorentzWeight_pos {m : ℝ} (hm : 0 < m) (p : Momentum3D) : 0 < lorentzWeight m p := by
  rw [lorentzWeight_def]
  have := dispersionEnergy_pos hm p
  positivity

/-- Uniform bound `lorentzWeight m p ≤ ((2π)³ (2m))⁻¹` for $m > 0$. -/
theorem lorentzWeight_le {m : ℝ} (hm : 0 < m) (p : Momentum3D) :
    lorentzWeight m p ≤ ((2 * Real.pi) ^ 3 * (2 * m))⁻¹ := by
  rw [lorentzWeight_def]
  exact inv_anti₀ (by positivity) (by gcongr; exact le_dispersionEnergy hm.le p)

theorem continuous_lorentzWeight {m : ℝ} (hm : 0 < m) : Continuous (lorentzWeight m) := by
  have hE : Continuous (dispersionEnergy m) := continuous_dispersionEnergy m
  change Continuous fun p : Momentum3D ↦ ((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p))⁻¹
  refine Continuous.inv₀ (by fun_prop) fun p ↦ ?_
  have := dispersionEnergy_pos hm p
  positivity

/-- Mode-normalization factor $(2\pi)^{3/2}\sqrt{2 E_{\mathbf{p}}}$. -/
def lorentzModeFactor (m : ℝ) (p : Momentum3D) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p))

theorem lorentzModeFactor_def (m : ℝ) (p : Momentum3D) :
    lorentzModeFactor m p = Real.sqrt ((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p)) := (rfl)

@[simp, grind =]
theorem lorentzModeFactor_sq (m : ℝ) (p : Momentum3D) :
    lorentzModeFactor m p ^ 2 = (2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p) :=
  Real.sq_sqrt (mul_nonneg (by positivity)
    (mul_nonneg zero_le_two (dispersionEnergy_nonneg m p)))

theorem lorentzModeFactor_mul_sqrt_lorentzWeight {m : ℝ} (hm : 0 < m) (p : Momentum3D) :
    lorentzModeFactor m p * Real.sqrt (lorentzWeight m p) = 1 := by
  rw [lorentzModeFactor_def, lorentzWeight_def, Real.sqrt_inv]
  have hE := dispersionEnergy_pos hm p
  exact mul_inv_cancel₀ (by positivity)

private theorem memLp_lorentzModeFactor_mul (m : ℝ) (f : 𝓢(Momentum3D, ℂ)) :
    MemLp (fun p : Momentum3D ↦ (lorentzModeFactor m p : ℂ) * f p) 2 volume := by
  have hc1 : Continuous (lorentzModeFactor m) := by
    have hE : Continuous (dispersionEnergy m) := continuous_dispersionEnergy m
    change Continuous fun p : Momentum3D ↦
      Real.sqrt ((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p))
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm
    (by fun_prop : Continuous fun p : Momentum3D ↦
      (lorentzModeFactor m p : ℂ) * f p).aestronglyMeasurable).mpr ?_
  let C : ℝ := (2 * Real.pi) ^ 3 * 2
  have h0 : Integrable (fun p : Momentum3D ↦ ‖f p‖ ^ 2) volume := by
    simpa using f.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have h1 : Integrable (fun p : Momentum3D ↦ ‖p‖ * ‖f p‖ ^ 2) volume := by
    simpa using f.integrable_norm_pow_mul_norm_sq (μ := volume) 1
  refine ((h1.add (h0.const_mul |m|)).const_mul C).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow,
    Real.norm_eq_abs, sq_abs, lorentzModeFactor_sq]
  calc
    (2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p) * ‖f p‖ ^ 2
      = C * (dispersionEnergy m p * ‖f p‖ ^ 2) := by dsimp [C]; ring
    _ ≤ C * ((‖p‖ + |m|) * ‖f p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (dispersionEnergy_le_norm_add_abs m p) (sq_nonneg _))
          (by dsimp [C]; positivity)
    _ = C * ((fun p ↦ ‖p‖ * ‖f p‖ ^ 2) + fun x ↦ |m| * ‖f x‖ ^ 2) p := by
        simp only [Pi.add_apply]; ring

/-- Canonical $L^2(\mathbb{R}^3)$ test vector $(2\pi)^{3/2}\sqrt{2E_{\mathbf{p}}}\, f(\mathbf{p})$.
-/
def lorentzTestToL2 (m : ℝ) (f : 𝓢(Momentum3D, ℂ)) : ModeSpace3D :=
  (memLp_lorentzModeFactor_mul m f).toLp (fun p ↦ (lorentzModeFactor m p : ℂ) * f p)

theorem coeFn_lorentzTestToL2 (m : ℝ) (f : 𝓢(Momentum3D, ℂ)) :
    (⇑(lorentzTestToL2 m f) : Momentum3D → ℂ) =ᵐ[volume]
      fun p ↦ (lorentzModeFactor m p : ℂ) * f p :=
  (memLp_lorentzModeFactor_mul m f).coeFn_toLp

/-- Smeared Lorentz-normalized annihilation operator $a_L(f)$ on `BosonicFock3D`. -/
@[expose]
def lorentzAnnihilOp (m : ℝ) (f : 𝓢(Momentum3D, ℂ)) : BosonicFock3D →ₗ.[ℂ] BosonicFock3D :=
  annihilOp (lorentzTestToL2 m f)

theorem lorentzAnnihilOp_def (m : ℝ) (f : 𝓢(Momentum3D, ℂ)) :
    lorentzAnnihilOp m f = annihilOp (lorentzTestToL2 m f) := rfl

/-- Smeared Lorentz-normalized creation operator $a_L^\dagger(g)$ on `BosonicFock3D`. -/
@[expose]
def lorentzCreateOp (m : ℝ) (g : 𝓢(Momentum3D, ℂ)) : BosonicFock3D →ₗ.[ℂ] BosonicFock3D :=
  createOp (lorentzTestToL2 m g)

theorem lorentzCreateOp_def (m : ℝ) (g : 𝓢(Momentum3D, ℂ)) :
    lorentzCreateOp m g = createOp (lorentzTestToL2 m g) := rfl

theorem inner_lorentzTestToL2 (m : ℝ) (f g : 𝓢(Momentum3D, ℂ)) :
    ⟪lorentzTestToL2 m f, lorentzTestToL2 m g⟫_ℂ =
      ∫ p : Momentum3D, (((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p) : ℝ) : ℂ) *
        conj (f p) * g p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lorentzTestToL2 m f, coeFn_lorentzTestToL2 m g] with p hfp hgp
  rw [hfp, hgp, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : ((lorentzModeFactor m p : ℂ) * (lorentzModeFactor m p : ℂ)) =
      (((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p) : ℝ) : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, lorentzModeFactor_sq]
  calc
    (lorentzModeFactor m p : ℂ) * g p * ((lorentzModeFactor m p : ℂ) * conj (f p))
      = ((lorentzModeFactor m p : ℂ) * (lorentzModeFactor m p : ℂ)) * conj (f p) * g p := by ring
    _ = _ := by rw [hsq]

/-- **Smeared Lorentz Canonical Commutation Relation**: on the domain of `numberOp`,
$[a_L(f), a_L^\dagger(g)]\Psi = \left(\int_{\mathbb{R}^3} (2\pi)^3 (2E_{\mathbf{p}})
\overline{f(\mathbf{p})} g(\mathbf{p})\, d^3\mathbf{p}\right)\Psi$. -/
theorem lorentzAnnihilOp_lorentzCreateOp_comm (m : ℝ) (f g : 𝓢(Momentum3D, ℂ))
    {Ψ : BosonicFock3D} (hΨ : Ψ ∈ (numberOp (H := ModeSpace3D)).domain) :
    lorentzAnnihilOp m f ⟨lorentzCreateOp m g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain (lorentzTestToL2 m g) hΨ⟩ -
      lorentzCreateOp m g ⟨lorentzAnnihilOp m f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain (lorentzTestToL2 m f) hΨ⟩ =
      (∫ p : Momentum3D, (((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p) : ℝ) : ℂ) *
        conj (f p) * g p) • Ψ := by
  dsimp only [lorentzAnnihilOp, lorentzCreateOp]
  rw [annihilOp_createOp_sub_createOp_annihilOp (lorentzTestToL2 m f) (lorentzTestToL2 m g) hΨ,
    inner_lorentzTestToL2]

/-- Multi-species $L^2$ test embedding into $L^2(\mathbb{R}^3; \mathbb{C}^I)$ for discrete quantum
numbers $I$. -/
def lorentzIndexedTestToL2 {I : Type*} [Fintype I] [DecidableEq I] (m : ℝ) (idx : I)
    (f : 𝓢(Momentum3D, ℂ)) : Lp (α := Momentum3D) (EuclideanSpace ℂ I) 2 volume :=
  ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
    (EuclideanSpace.single idx (1 : ℂ))).comp_memLp'
      (memLp_lorentzModeFactor_mul m f)).toLp _

private theorem coeFn_lorentzIndexedTestToL2 {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℝ) (idx : I) (f : 𝓢(Momentum3D, ℂ)) :
    (⇑(lorentzIndexedTestToL2 m idx f) : Momentum3D → EuclideanSpace ℂ I) =ᵐ[volume]
      fun p ↦ ((lorentzModeFactor m p : ℂ) * f p) • EuclideanSpace.single idx (1 : ℂ) :=
  ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
    (EuclideanSpace.single idx (1 : ℂ))).comp_memLp'
      (memLp_lorentzModeFactor_mul m f)).coeFn_toLp

/-- **Multi-Species Smeared Lorentz CCR**: discrete species indices `idx, idx' : I` produce the
Kronecker factor $\delta_{\mathrm{idx}, \mathrm{idx}'}$. -/
theorem lorentzIndexedCCR {I : Type*} [Fintype I] [DecidableEq I] (m : ℝ) (idx idx' : I)
    (f g : 𝓢(Momentum3D, ℂ))
    {Ψ : SymFock (Lp (α := Momentum3D) (EuclideanSpace ℂ I) 2 volume)}
    (hΨ : Ψ ∈ (numberOp (H := Lp (α := Momentum3D) (EuclideanSpace ℂ I) 2 volume)).domain) :
    let u := lorentzIndexedTestToL2 m idx f
    let v := lorentzIndexedTestToL2 m idx' g
    annihilOp u ⟨createOp v ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain v hΨ⟩ -
      createOp v ⟨annihilOp u ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain u hΨ⟩ =
      (if idx = idx' then
        (∫ p : Momentum3D, (((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p) : ℝ) : ℂ) *
          conj (f p) * g p)
       else 0) • Ψ := by
  intro u v
  rw [annihilOp_createOp_sub_createOp_annihilOp u v hΨ]
  congr 1
  rw [L2.inner_def]
  have hu := coeFn_lorentzIndexedTestToL2 m idx f
  have hv := coeFn_lorentzIndexedTestToL2 m idx' g
  have horth := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := I))
    idx idx'
  split_ifs with hidx
  · subst hidx
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with p hp hq
    rw [hp, hq, inner_smul_left, inner_smul_right, horth,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, map_mul, Complex.conj_ofReal]
    have hsq : ((lorentzModeFactor m p : ℂ) * (lorentzModeFactor m p : ℂ)) =
        (((2 * Real.pi) ^ 3 * (2 * dispersionEnergy m p) : ℝ) : ℂ) := by
      rw [← sq, ← Complex.ofReal_pow, lorentzModeFactor_sq]
    calc
      (lorentzModeFactor m p : ℂ) * conj (f p) * ((lorentzModeFactor m p : ℂ) * g p)
        = ((lorentzModeFactor m p : ℂ) * (lorentzModeFactor m p : ℂ)) * conj (f p) * g p := by
            ring
      _ = _ := by rw [hsq]
  · refine (integral_congr_ae ?_).trans (integral_zero Momentum3D ℂ)
    filter_upwards [hu, hv] with p hp hq
    rw [hp, hq, inner_smul_left, inner_smul_right, horth,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hidx h), mul_zero, mul_zero]

/-- Pointwise canonical $L^2(\mathbb{R}^3)$ mode amplitude
$\chi_\alpha(\mathbf{p}) = \sqrt{\mathrm{lorentzWeight}\; m\; \mathbf{p}}\, \alpha(\mathbf{p})$.
-/
def lorentzCoherentParamFun (m : ℝ) (α : Momentum3D → ℂ) (p : Momentum3D) : ℂ :=
  (Real.sqrt (lorentzWeight m p) : ℂ) * α p

theorem lorentzCoherentParamFun_def (m : ℝ) (α : Momentum3D → ℂ) (p : Momentum3D) :
    lorentzCoherentParamFun m α p = (Real.sqrt (lorentzWeight m p) : ℂ) * α p := (rfl)

theorem integrable_lorentzCoherentParamFun {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) : Integrable (lorentzCoherentParamFun m α) volume := by
  have hcont : Continuous (lorentzCoherentParamFun m α) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_lorentzWeight hm))).mul
      α.continuous
  refine (α.integrable.norm.const_mul (Real.sqrt (((2 * Real.pi) ^ 3 * (2 * m))⁻¹))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [lorentzCoherentParamFun_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (lorentzWeight_le hm p)) (norm_nonneg _)

theorem memLp_lorentzCoherentParamFun {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) : MemLp (lorentzCoherentParamFun m α) 2 volume := by
  have hcont : Continuous (lorentzCoherentParamFun m α) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_lorentzWeight hm))).mul
      α.continuous
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have h0 : Integrable (fun p : Momentum3D ↦ ‖α p‖ ^ 2) volume := by
    simpa using α.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  refine (h0.const_mul (((2 * Real.pi) ^ 3 * (2 * m))⁻¹)).mono'
    ((continuous_norm.comp hcont).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), lorentzCoherentParamFun_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (lorentzWeight_nonneg m p)]
  exact mul_le_mul_of_nonneg_right (lorentzWeight_le hm p) (sq_nonneg _)

/-- Canonical $L^2(\mathbb{R}^3)$ coherent-state parameter for a Schwartz Lorentz mode wavepacket
$\alpha$ ($m > 0$). -/
def lorentzCoherentParam (m : ℝ) (hm : 0 < m) (α : 𝓢(Momentum3D, ℂ)) : ModeSpace3D :=
  (memLp_lorentzCoherentParamFun hm α).toLp (lorentzCoherentParamFun m α)

theorem coeFn_lorentzCoherentParam (m : ℝ) (hm : 0 < m) (α : 𝓢(Momentum3D, ℂ)) :
    (⇑(lorentzCoherentParam m hm α) : Momentum3D → ℂ) =ᵐ[volume] lorentzCoherentParamFun m α :=
  (memLp_lorentzCoherentParamFun hm α).coeFn_toLp

theorem norm_sq_lorentzCoherentParam (m : ℝ) (hm : 0 < m) (α : 𝓢(Momentum3D, ℂ)) :
    ‖lorentzCoherentParam m hm α‖ ^ 2 =
      ∫ p : Momentum3D, lorentzWeight m p * ‖α p‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lorentzCoherentParam m hm α] with p hp
  rw [hp, lorentzCoherentParamFun_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (lorentzWeight_nonneg m p)]

/-- Normalized bosonic Fock coherent state $|\alpha\rangle \in \mathcal{F}_s(L^2(\mathbb{R}^3))$.
-/
def lorentzCoherentState (m : ℝ) (hm : 0 < m) (α : 𝓢(Momentum3D, ℂ)) : BosonicFock3D :=
  coherentState (lorentzCoherentParam m hm α)

theorem lorentzCoherentState_def (m : ℝ) (hm : 0 < m) (α : 𝓢(Momentum3D, ℂ)) :
    lorentzCoherentState m hm α = coherentState (lorentzCoherentParam m hm α) := (rfl)

theorem coherentState_mem_numberOpSqrt_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (χ : H) :
    coherentState χ ∈ (numberOpSqrt (H := H)).domain :=
  numberOp_domain_le_numberOpSqrt_domain (by
    rw [coherentState_def]; exact Submodule.smul_mem _ _ (expVec_mem_numberOp_domain χ))

theorem lorentzCoherentState_mem_numberOpSqrt_domain (m : ℝ) (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) :
    lorentzCoherentState m hm α ∈ (numberOpSqrt (H := ModeSpace3D)).domain :=
  coherentState_mem_numberOpSqrt_domain (lorentzCoherentParam m hm α)

theorem annihilOp_coherentState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f χ : H) :
    annihilOp f ⟨coherentState χ, coherentState_mem_numberOpSqrt_domain χ⟩ =
      ⟪f, χ⟫_ℂ • coherentState χ := by
  have hsub : (⟨coherentState χ, coherentState_mem_numberOpSqrt_domain χ⟩ :
      (numberOpSqrt (H := H)).domain) =
      Complex.exp (-((‖χ‖ ^ 2 : ℝ) : ℂ) / 2) • ⟨expVec χ, expVec_mem_numberOpSqrt_domain χ⟩ :=
    Subtype.ext (by
      change coherentState χ = Complex.exp (-((‖χ‖ ^ 2 : ℝ) : ℂ) / 2) • expVec χ
      exact coherentState_def χ)
  change annihilOpLinear f ⟨coherentState χ, coherentState_mem_numberOpSqrt_domain χ⟩ = _
  rw [hsub, map_smul]
  change Complex.exp (-((‖χ‖ ^ 2 : ℝ) : ℂ) / 2) •
    annihilOp f ⟨expVec χ, expVec_mem_numberOpSqrt_domain χ⟩ = _
  rw [annihilOp_expVec, smul_comm, ← coherentState_def]

/-- Exact eigenvalue equation $a_L(f)|\alpha\rangle =
\left(\int_{\mathbb{R}^3} \overline{f(\mathbf{p})} \alpha(\mathbf{p})\, d^3\mathbf{p}\right)
|\alpha\rangle$. -/
theorem lorentzAnnihilOp_lorentzCoherentState (m : ℝ) (hm : 0 < m)
    (f α : 𝓢(Momentum3D, ℂ)) :
    lorentzAnnihilOp m f ⟨lorentzCoherentState m hm α,
        lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩ =
      (∫ p : Momentum3D, conj (f p) * α p) • lorentzCoherentState m hm α := by
  dsimp only [lorentzAnnihilOp, lorentzCoherentState, lorentzCoherentState_mem_numberOpSqrt_domain]
  rw [annihilOp_coherentState]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lorentzTestToL2 m f, coeFn_lorentzCoherentParam m hm α] with p hfp hαp
  rw [hfp, hαp, lorentzCoherentParamFun_def, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hcancel : (lorentzModeFactor m p : ℂ) * (Real.sqrt (lorentzWeight m p) : ℂ) = 1 := by
    exact_mod_cast lorentzModeFactor_mul_sqrt_lorentzWeight hm p
  calc
    (Real.sqrt (lorentzWeight m p) : ℂ) * α p * ((lorentzModeFactor m p : ℂ) * conj (f p))
      = ((lorentzModeFactor m p : ℂ) * (Real.sqrt (lorentzWeight m p) : ℂ)) *
          (conj (f p) * α p) := by ring
    _ = conj (f p) * α p := by rw [hcancel, one_mul]

/-- The $(n, k)$-order reduced density matrix kernel
$\Gamma^{(n, k)}(\mathbf{p}; \overline{\mathbf{p}}) =
\big(\prod_{i=1}^k \overline{\alpha(\overline{\mathbf{p}}_i)}\big)
\big(\prod_{j=1}^n \alpha(\mathbf{p}_j)\big)$ of a coherent mode profile $\alpha$. -/
def coherentRDM {n k : ℕ} (α : Momentum3D → ℂ)
    (p : Fin n → Momentum3D) (pBar : Fin k → Momentum3D) : ℂ :=
  (∏ i : Fin k, conj (α (pBar i))) * (∏ j : Fin n, α (p j))

theorem coherentRDM_def {n k : ℕ} (α : Momentum3D → ℂ)
    (p : Fin n → Momentum3D) (pBar : Fin k → Momentum3D) :
    coherentRDM α p pBar = (∏ i : Fin k, conj (α (pBar i))) * (∏ j : Fin n, α (p j)) := (rfl)

/-- Iterated action of smeared Lorentz annihilation operators $a_L(f_0)\cdots a_L(f_{n-1})\Psi$
on `BosonicFock3D`. -/
def iteratedLorentzAnnihil (m : ℝ) :
    ∀ {n : ℕ}, (Fin n → 𝓢(Momentum3D, ℂ)) → BosonicFock3D → BosonicFock3D
  | 0, _, Ψ => Ψ
  | _ + 1, f, Ψ => by
      classical
      exact if hΨ : iteratedLorentzAnnihil m (Fin.tail f) Ψ ∈
          (numberOpSqrt (H := ModeSpace3D)).domain then
        lorentzAnnihilOp m (f 0) ⟨iteratedLorentzAnnihil m (Fin.tail f) Ψ, hΨ⟩
      else 0

/-- Smeared $(n, k)$-point reduced density matrix expectation on `BosonicFock3D`. -/
def smearedRDM (m : ℝ) {n k : ℕ} (Ψ : BosonicFock3D)
    (f : Fin n → 𝓢(Momentum3D, ℂ)) (g : Fin k → 𝓢(Momentum3D, ℂ)) : ℂ :=
  ⟪iteratedLorentzAnnihil m g Ψ, iteratedLorentzAnnihil m f Ψ⟫_ℂ

theorem smearedRDM_def (m : ℝ) {n k : ℕ} (Ψ : BosonicFock3D)
    (f : Fin n → 𝓢(Momentum3D, ℂ)) (g : Fin k → 𝓢(Momentum3D, ℂ)) :
    smearedRDM m Ψ f g = ⟪iteratedLorentzAnnihil m g Ψ, iteratedLorentzAnnihil m f Ψ⟫_ℂ := (rfl)

private theorem iteratedLorentzAnnihil_coherent_gen (m : ℝ) {n : ℕ} (χ : ModeSpace3D)
    (α' : Momentum3D → ℂ)
    (hinner : ∀ h : 𝓢(Momentum3D, ℂ),
      ⟪lorentzTestToL2 m h, χ⟫_ℂ = ∫ p : Momentum3D, conj (h p) * α' p)
    (f : Fin n → 𝓢(Momentum3D, ℂ)) :
    iteratedLorentzAnnihil m f (coherentState χ) =
      (∏ j : Fin n, ∫ p : Momentum3D, conj (f j p) * α' p) • coherentState χ := by
  classical
  induction n with
  | zero => simp [iteratedLorentzAnnihil]
  | succ r ih =>
    simp only [iteratedLorentzAnnihil]
    generalize hΦ : iteratedLorentzAnnihil m (Fin.tail f) (coherentState χ) = Φ
    rw [ih (Fin.tail f)] at hΦ
    subst hΦ
    set c : ℂ := ∏ j : Fin r, ∫ p : Momentum3D, conj (Fin.tail f j p) * α' p
    have hdom : c • coherentState χ ∈ (numberOpSqrt (H := ModeSpace3D)).domain :=
      Submodule.smul_mem _ c (coherentState_mem_numberOpSqrt_domain χ)
    split_ifs with hcond
    · have hsub : (⟨c • coherentState χ, hcond⟩ : (numberOpSqrt (H := ModeSpace3D)).domain) =
          c • ⟨coherentState χ, coherentState_mem_numberOpSqrt_domain χ⟩ :=
        Subtype.ext rfl
      change annihilOpLinear (lorentzTestToL2 m (f 0)) ⟨c • coherentState χ, hcond⟩ = _
      rw [hsub, map_smul]
      change c • annihilOp (lorentzTestToL2 m (f 0))
        ⟨coherentState χ, coherentState_mem_numberOpSqrt_domain χ⟩ = _
      rw [annihilOp_coherentState, hinner (f 0), smul_smul, Fin.prod_univ_succ, mul_comm]
      rfl
    · exact False.elim (hcond hdom)

private theorem smearedRDM_coherent_gen (m : ℝ) {n k : ℕ} (χ : ModeSpace3D)
    (α' : Momentum3D → ℂ)
    (hinner : ∀ h : 𝓢(Momentum3D, ℂ),
      ⟪lorentzTestToL2 m h, χ⟫_ℂ = ∫ p : Momentum3D, conj (h p) * α' p)
    (f : Fin n → 𝓢(Momentum3D, ℂ)) (g : Fin k → 𝓢(Momentum3D, ℂ)) :
    smearedRDM m (coherentState χ) f g =
      (∏ i : Fin k, ∫ p : Momentum3D, g i p * conj (α' p)) *
        (∏ j : Fin n, ∫ p : Momentum3D, conj (f j p) * α' p) := by
  rw [smearedRDM_def, iteratedLorentzAnnihil_coherent_gen m χ α' hinner f,
    iteratedLorentzAnnihil_coherent_gen m χ α' hinner g, inner_smul_left, inner_smul_right,
    inner_self_eq_ofReal_norm_sq, norm_coherentState, one_pow, Complex.ofReal_one, mul_one,
    map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; simp [mul_comm])

/-- Smeared $(n, k)$-point RDM of a bosonic Fock coherent state $|\alpha\rangle$ factorizes into
the product of smeared $\alpha$ and $\overline{\alpha}$ kernels. -/
theorem smearedRDM_lorentzCoherentState (m : ℝ) (hm : 0 < m) {n k : ℕ}
    (α : 𝓢(Momentum3D, ℂ)) (f : Fin n → 𝓢(Momentum3D, ℂ)) (g : Fin k → 𝓢(Momentum3D, ℂ)) :
    smearedRDM m (lorentzCoherentState m hm α) f g =
      (∏ i : Fin k, ∫ p : Momentum3D, g i p * conj (α p)) *
        (∏ j : Fin n, ∫ p : Momentum3D, conj (f j p) * α p) := by
  rw [lorentzCoherentState_def]
  refine smearedRDM_coherent_gen m (lorentzCoherentParam m hm α) α (fun h ↦ ?_) f g
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lorentzTestToL2 m h, coeFn_lorentzCoherentParam m hm α] with p hfp hαp
  rw [hfp, hαp, lorentzCoherentParamFun_def, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hcancel : (lorentzModeFactor m p : ℂ) * (Real.sqrt (lorentzWeight m p) : ℂ) = 1 := by
    exact_mod_cast lorentzModeFactor_mul_sqrt_lorentzWeight hm p
  calc
    (Real.sqrt (lorentzWeight m p) : ℂ) * α p * ((lorentzModeFactor m p : ℂ) * conj (h p))
      = ((lorentzModeFactor m p : ℂ) * (Real.sqrt (lorentzWeight m p) : ℂ)) *
          (conj (h p) * α p) := by ring
    _ = conj (h p) * α p := by rw [hcancel, one_mul]

/-! ### 2. Free Klein–Gordon Scalar Theory Evolution and RDM Differential Equation -/

private theorem memLp_freeKGPhase (m t : ℝ) (ψ : ModeSpace3D) :
    MemLp (fun p : Momentum3D ↦ Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I) *
      ψ p) 2 volume := by
  have hc : Continuous (fun p : Momentum3D ↦
      Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I)) := by
    have hE := continuous_dispersionEnergy m
    fun_prop
  refine (Lp.memLp ψ).norm.mono' (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, show -((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I =
      ((-(dispersionEnergy m p * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private def freeKGOneParticleIsometry (m t : ℝ) : ModeSpace3D →ₗᵢ[ℂ] ModeSpace3D where
  toFun ψ := (memLp_freeKGPhase m t ψ).toLp
    (fun p ↦ Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I) * ψ p)
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_freeKGPhase m t (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_freeKGPhase m t ψ₁).toLp _) ((memLp_freeKGPhase m t ψ₂).toLp _),
      (memLp_freeKGPhase m t ψ₁).coeFn_toLp, (memLp_freeKGPhase m t ψ₂).coeFn_toLp,
      Lp.coeFn_add ψ₁ ψ₂] with p hp1 hp2 hp3 hp4 hp5
    rw [hp1, hp2, Pi.add_apply, hp3, hp4, hp5, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_freeKGPhase m t (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_freeKGPhase m t ψ).toLp _),
      (memLp_freeKGPhase m t ψ).coeFn_toLp, Lp.coeFn_smul c ψ] with p hp1 hp2 hp3 hp4
    rw [RingHom.id_apply, hp1, hp2, Pi.smul_apply, hp3, hp4, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  norm_map' ψ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_freeKGPhase m t ψ).coeFn_toLp]
    congr 1
    refine eLpNorm_congr_norm_ae (memLp_freeKGPhase m t ψ).aestronglyMeasurable
      (Lp.aestronglyMeasurable ψ) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, show -((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I =
        ((-(dispersionEnergy m p * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem coeFn_freeKGOneParticleIsometry (m t : ℝ) (ψ : ModeSpace3D) :
    (⇑(freeKGOneParticleIsometry m t ψ) : Momentum3D → ℂ) =ᵐ[volume]
      fun p ↦ Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I) * ψ p :=
  (memLp_freeKGPhase m t ψ).coeFn_toLp

/-- One-particle unitary free Klein–Gordon time evolution
$(U_m(t)\psi)(\mathbf{p}) = e^{-i E_{\mathbf{p}} t} \psi(\mathbf{p})$ on $L^2(\mathbb{R}^3)$. -/
def freeKleinGordonOneParticleUnitary (m t : ℝ) : ModeSpace3D ≃ₗᵢ[ℂ] ModeSpace3D where
  toFun := freeKGOneParticleIsometry m t
  invFun := freeKGOneParticleIsometry m (-t)
  left_inv ψ := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_freeKGOneParticleIsometry m (-t) (freeKGOneParticleIsometry m t ψ),
      coeFn_freeKGOneParticleIsometry m t ψ] with p hp1 hp2
    rw [hp1, hp2, ← mul_assoc, ← Complex.exp_add]
    have h0 : -((dispersionEnergy m p * -t : ℝ) : ℂ) * Complex.I +
        -((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv ψ := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_freeKGOneParticleIsometry m t (freeKGOneParticleIsometry m (-t) ψ),
      coeFn_freeKGOneParticleIsometry m (-t) ψ] with p hp1 hp2
    rw [hp1, hp2, ← mul_assoc, ← Complex.exp_add]
    have h0 : -((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I +
        -((dispersionEnergy m p * -t : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  map_add' := (freeKGOneParticleIsometry m t).map_add
  map_smul' := (freeKGOneParticleIsometry m t).map_smul
  norm_map' := (freeKGOneParticleIsometry m t).norm_map

theorem coeFn_freeKleinGordonOneParticleUnitary (m t : ℝ) (ψ : ModeSpace3D) :
    (⇑(freeKleinGordonOneParticleUnitary m t ψ) : Momentum3D → ℂ) =ᵐ[volume]
      fun p ↦ Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I) * ψ p :=
  coeFn_freeKGOneParticleIsometry m t ψ

/-- Second-quantized unitary free Klein–Gordon evolution $\Gamma(U_m(t))$ on `BosonicFock3D`. -/
def freeScalarFockUnitary (m t : ℝ) : BosonicFock3D ≃ₗᵢ[ℂ] BosonicFock3D :=
  secondQuantUnitary (freeKleinGordonOneParticleUnitary m t)

theorem freeScalarFockUnitary_def (m t : ℝ) :
    freeScalarFockUnitary m t =
      secondQuantUnitary (freeKleinGordonOneParticleUnitary m t) := (rfl)

/-- Time-evolved coherent mode profile $\alpha(t, \mathbf{p}) = e^{-i E_{\mathbf{p}} t}
\alpha(\mathbf{p})$. -/
def freeScalarModeEvolve (m t : ℝ) (α : Momentum3D → ℂ) (p : Momentum3D) : ℂ :=
  Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I) * α p

theorem freeScalarModeEvolve_def (m t : ℝ) (α : Momentum3D → ℂ) (p : Momentum3D) :
    freeScalarModeEvolve m t α p =
      Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I) * α p := (rfl)

/-- Exact time-evolved smeared $(n, k)$-point RDM of a bosonic Fock coherent state under
$\Gamma(U_m(t))$. -/
theorem smearedRDM_freeScalarFockUnitary_coherent (m : ℝ) (hm : 0 < m) (t : ℝ) {n k : ℕ}
    (α : 𝓢(Momentum3D, ℂ)) (f : Fin n → 𝓢(Momentum3D, ℂ)) (g : Fin k → 𝓢(Momentum3D, ℂ)) :
    smearedRDM m (freeScalarFockUnitary m t (lorentzCoherentState m hm α)) f g =
      (∏ i : Fin k, ∫ p : Momentum3D, g i p * conj (freeScalarModeEvolve m t α p)) *
        (∏ j : Fin n, ∫ p : Momentum3D, conj (f j p) * freeScalarModeEvolve m t α p) := by
  have hst : freeScalarFockUnitary m t (lorentzCoherentState m hm α) =
      coherentState (freeKleinGordonOneParticleUnitary m t (lorentzCoherentParam m hm α)) := by
    rw [freeScalarFockUnitary_def, lorentzCoherentState_def, coherentState_def, coherentState_def,
      map_smul, secondQuantUnitary_expVec, (freeKleinGordonOneParticleUnitary m t).norm_map]
  rw [hst]
  refine smearedRDM_coherent_gen m _ (freeScalarModeEvolve m t α) (fun h ↦ ?_) f g
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lorentzTestToL2 m h,
    coeFn_freeKleinGordonOneParticleUnitary m t (lorentzCoherentParam m hm α),
    coeFn_lorentzCoherentParam m hm α] with p hp hχp hαp
  rw [hp, hχp, hαp, lorentzCoherentParamFun_def, freeScalarModeEvolve_def, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  have hcancel : (lorentzModeFactor m p : ℂ) * (Real.sqrt (lorentzWeight m p) : ℂ) = 1 := by
    exact_mod_cast lorentzModeFactor_mul_sqrt_lorentzWeight hm p
  calc
    Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt (lorentzWeight m p) : ℂ) * α p) *
        ((lorentzModeFactor m p : ℂ) * conj (h p))
      = ((lorentzModeFactor m p : ℂ) * (Real.sqrt (lorentzWeight m p) : ℂ)) *
          (conj (h p) *
            (Complex.exp (-((dispersionEnergy m p * t : ℝ) : ℂ) * Complex.I) * α p)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- Frequency generator $-i \sum_{j=1}^n E_{\mathbf{p}_j} + i \sum_{k=1}^r
E_{\overline{\mathbf{p}}_k}$ of the free Klein–Gordon RDM evolution. -/
def freeScalarFrequency {n r : ℕ} (m : ℝ)
    (p : Fin n → Momentum3D) (pBar : Fin r → Momentum3D) : ℂ :=
  -Complex.I * (∑ j : Fin n, (dispersionEnergy m (p j) : ℂ)) +
    Complex.I * (∑ k : Fin r, (dispersionEnergy m (pBar k) : ℂ))

theorem freeScalarFrequency_def {n r : ℕ} (m : ℝ)
    (p : Fin n → Momentum3D) (pBar : Fin r → Momentum3D) :
    freeScalarFrequency m p pBar =
      -Complex.I * (∑ j : Fin n, (dispersionEnergy m (p j) : ℂ)) +
        Complex.I * (∑ k : Fin r, (dispersionEnergy m (pBar k) : ℂ)) := (rfl)

/-- Exact Heisenberg-picture free Klein–Gordon evolution of an initial $(n, r)$-point reduced
density matrix kernel $\Gamma^{(n, r)}_0$. -/
def freeScalarRDM {n r : ℕ} (m : ℝ)
    (Γ₀ : (Fin n → Momentum3D) → (Fin r → Momentum3D) → ℂ)
    (t : ℝ) (p : Fin n → Momentum3D) (pBar : Fin r → Momentum3D) : ℂ :=
  Complex.exp ((t : ℂ) * freeScalarFrequency m p pBar) * Γ₀ p pBar

theorem freeScalarRDM_def {n r : ℕ} (m : ℝ)
    (Γ₀ : (Fin n → Momentum3D) → (Fin r → Momentum3D) → ℂ)
    (t : ℝ) (p : Fin n → Momentum3D) (pBar : Fin r → Momentum3D) :
    freeScalarRDM m Γ₀ t p pBar =
      Complex.exp ((t : ℂ) * freeScalarFrequency m p pBar) * Γ₀ p pBar := (rfl)

@[simp]
theorem freeScalarRDM_zero {n r : ℕ} (m : ℝ)
    (Γ₀ : (Fin n → Momentum3D) → (Fin r → Momentum3D) → ℂ)
    (p : Fin n → Momentum3D) (pBar : Fin r → Momentum3D) :
    freeScalarRDM m Γ₀ 0 p pBar = Γ₀ p pBar := by
  simp [freeScalarRDM_def]

/-- Coherent-state time-evolved kernel matches `freeScalarRDM`. -/
theorem coherentRDM_freeScalarModeEvolve {n r : ℕ} (m t : ℝ) (α : Momentum3D → ℂ)
    (p : Fin n → Momentum3D) (pBar : Fin r → Momentum3D) :
    coherentRDM (freeScalarModeEvolve m t α) p pBar =
      freeScalarRDM m (coherentRDM α) t p pBar := by
  rw [coherentRDM_def, freeScalarRDM_def, coherentRDM_def, freeScalarFrequency_def]
  let E₁ : ℂ := Complex.exp ((t : ℂ) * (Complex.I * ∑ k : Fin r, (dispersionEnergy m (pBar k) : ℂ)))
  let E₂ : ℂ := Complex.exp ((t : ℂ) * (-Complex.I * ∑ j : Fin n, (dispersionEnergy m (p j) : ℂ)))
  have h1 : (∏ i : Fin r, conj (freeScalarModeEvolve m t α (pBar i))) =
      E₁ * ∏ i : Fin r, conj (α (pBar i)) := by
    simp_rw [freeScalarModeEvolve_def, map_mul, ← Complex.exp_conj, Finset.prod_mul_distrib,
      ← Complex.exp_sum]
    congr 2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have h2 : (∏ j : Fin n, freeScalarModeEvolve m t α (p j)) =
      E₂ * ∏ j : Fin n, α (p j) := by
    simp_rw [freeScalarModeEvolve_def, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [h1, h2]
  have hexp : E₁ * E₂ =
      Complex.exp ((t : ℂ) * (-Complex.I * ∑ j : Fin n, (dispersionEnergy m (p j) : ℂ) +
        Complex.I * ∑ k : Fin r, (dispersionEnergy m (pBar k) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    E₁ * (∏ i : Fin r, conj (α (pBar i))) * (E₂ * (∏ j : Fin n, α (p j)))
      = (E₁ * E₂) * ((∏ i : Fin r, conj (α (pBar i))) * (∏ j : Fin n, α (p j))) := by ring
    _ = _ := by rw [hexp]

/-- **Repaired Free Scalar RDM Evolution Theorem**:
$$\frac{\partial}{\partial t}\Gamma^{(n,r)}(t; \mathbf{p}; \overline{\mathbf{p}}) =
\left(-i\sum_{j=1}^n E_{\mathbf{p}_j} + i\sum_{k=1}^r E_{\overline{\mathbf{p}}_k}\right)
\Gamma^{(n,r)}(t; \mathbf{p}; \overline{\mathbf{p}}).$$ -/
theorem hasDerivAt_freeScalarRDM {n r : ℕ} (m : ℝ)
    (Γ₀ : (Fin n → Momentum3D) → (Fin r → Momentum3D) → ℂ)
    (t : ℝ) (p : Fin n → Momentum3D) (pBar : Fin r → Momentum3D) :
    HasDerivAt (fun s : ℝ ↦ freeScalarRDM m Γ₀ s p pBar)
      (freeScalarFrequency m p pBar * freeScalarRDM m Γ₀ t p pBar) t := by
  let ω : ℂ := freeScalarFrequency m p pBar
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ω) ω t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ω
  have hfn : (fun s : ℝ ↦ freeScalarRDM m Γ₀ s p pBar) =
      fun s : ℝ ↦ Complex.exp ((s : ℂ) * ω) * Γ₀ p pBar :=
    funext fun s ↦ freeScalarRDM_def m Γ₀ s p pBar
  rw [hfn]
  refine (((Complex.hasDerivAt_exp ((t : ℂ) * ω)).comp t hlin).mul_const (Γ₀ p pBar)).congr_deriv ?_
  rw [freeScalarRDM_def]
  ring

theorem hasDerivAt_coherentRDM_freeScalarModeEvolve {n r : ℕ} (m t : ℝ)
    (α : Momentum3D → ℂ) (p : Fin n → Momentum3D) (pBar : Fin r → Momentum3D) :
    HasDerivAt (fun s : ℝ ↦ coherentRDM (freeScalarModeEvolve m s α) p pBar)
      (freeScalarFrequency m p pBar * coherentRDM (freeScalarModeEvolve m t α) p pBar) t := by
  have hfun : (fun s : ℝ ↦ coherentRDM (freeScalarModeEvolve m s α) p pBar) =
      fun s : ℝ ↦ freeScalarRDM m (coherentRDM α) s p pBar :=
    funext fun s ↦ coherentRDM_freeScalarModeEvolve m s α p pBar
  rw [hfun, coherentRDM_freeScalarModeEvolve m t α p pBar]
  exact hasDerivAt_freeScalarRDM m (coherentRDM α) t p pBar

/-- **Compiling Counterexample to the Printed Free Scalar RDM ODE**: for $m > 0$ and any Schwartz
coherent state $\alpha$ with $\alpha(\mathbf{p}) \ne 0$, the true derivative at $t = 0$ is
$-i E_{\mathbf{p}} \alpha(\mathbf{p}) \ne 0$ (refuting any factor multiplying by $t$), and at
$\mathbf{p} = 0$ the true generator is $-i m \ne 0$ whereas $\|\mathbf{p}\| = 0$. -/
theorem erratum_free_scalar_rdm_printed_false {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) {p : Momentum3D} (hα : α p ≠ 0) :
    (deriv (fun s : ℝ ↦
        coherentRDM (freeScalarModeEvolve m s α) (fun _ : Fin 1 ↦ p) Fin.elim0) 0 ≠ 0) ∧
    (∀ c : ℂ, deriv (fun s : ℝ ↦
        coherentRDM (freeScalarModeEvolve m s α) (fun _ : Fin 1 ↦ p) Fin.elim0) 0 ≠
        (c * (0 : ℝ)) *
          coherentRDM (freeScalarModeEvolve m 0 α) (fun _ : Fin 1 ↦ p) Fin.elim0) ∧
    (freeScalarFrequency m (fun _ : Fin 1 ↦ (0 : Momentum3D)) Fin.elim0 ≠
        -Complex.I * (‖(0 : Momentum3D)‖ : ℂ)) := by
  have hd := hasDerivAt_coherentRDM_freeScalarModeEvolve m 0 α (fun _ : Fin 1 ↦ p) Fin.elim0
  have hval : deriv (fun s : ℝ ↦
      coherentRDM (freeScalarModeEvolve m s α) (fun _ : Fin 1 ↦ p) Fin.elim0) 0 =
      -Complex.I * (dispersionEnergy m p : ℂ) * α p := by
    rw [hd.deriv, coherentRDM_freeScalarModeEvolve, freeScalarRDM_zero, freeScalarFrequency_def,
      coherentRDM_def]
    simp
  have hne : -Complex.I * (dispersionEnergy m p : ℂ) * α p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (dispersionEnergy_pos hm p).ne')) hα
  refine ⟨by rwa [hval], fun c ↦ ?_, ?_⟩
  · rw [hval, Complex.ofReal_zero, mul_zero, zero_mul]
    exact hne
  · rw [freeScalarFrequency_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero,
      dispersionEnergy_zero_momentum hm.le, norm_zero, Complex.ofReal_zero]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hm.ne')

/-! ### 3. Interacting Quartic Scalar Theory: Fock Commutators and Coupled RDM Equations -/

private theorem finiteParticle_mem_numberOp_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ψ : FiniteParticleSubmodule H) :
    (Ψ : SymFock H) ∈ (numberOp (H := H)).domain := by
  rw [mem_numberOp_domain_iff]
  have hfin : {n : ℕ | (Ψ : SymFock H) n ≠ 0}.Finite := mem_finiteParticleSubmodule_iff.mp Ψ.2
  have hsub : {n : ℕ | (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2 ≠ 0}.Finite :=
    hfin.subset fun n hn h0 ↦ hn (by simp [h0])
  exact summable_of_ne_finset_zero (s := hsub.toFinset) fun n hn ↦ by
    by_contra hne
    exact hn (hsub.mem_toFinset.mpr hne)

/-- Bosonic annihilation operator acting on the dense finite-particle subspace
$\mathcal{F}_{\mathrm{fin}}(H) \subset \mathcal{F}_s(H)$. -/
def fockFinAnnihil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : H) :
    FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ :=
    ⟨⟨fun n ↦ annihilSector n f ((Ψ : SymFock H) (n + 1)),
      memℓp_annihilOp f ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain
        (finiteParticle_mem_numberOp_domain Ψ)⟩⟩,
      mem_finiteParticleSubmodule_iff.mpr <|
        ((mem_finiteParticleSubmodule_iff.mp Ψ.2).image Nat.pred).subset fun n hn ↦ by
          refine ⟨n + 1, fun h0 ↦ hn ?_, rfl⟩
          change annihilSector n f ((Ψ : SymFock H) (n + 1)) = 0
          rw [h0, map_zero]⟩
  map_add' Ψ Φ := Subtype.ext <| lp.ext <| funext fun n ↦
    map_add (annihilSector n f) ((Ψ : SymFock H) (n + 1)) ((Φ : SymFock H) (n + 1))
  map_smul' c Ψ := Subtype.ext <| lp.ext <| funext fun n ↦
    map_smul (annihilSector n f) c ((Ψ : SymFock H) (n + 1))

/-- Bosonic creation operator acting on $\mathcal{F}_{\mathrm{fin}}(H)$. -/
def fockFinCreate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g : H) :
    FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ :=
    ⟨⟨createSeq g (Ψ : SymFock H),
      memℓp_createOp g ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain
        (finiteParticle_mem_numberOp_domain Ψ)⟩⟩,
      mem_finiteParticleSubmodule_iff.mpr <|
        ((mem_finiteParticleSubmodule_iff.mp Ψ.2).image Nat.succ).subset fun n hn ↦ by
          cases n with
          | zero => exact False.elim (hn rfl)
          | succ m =>
            refine ⟨m, fun h0 ↦ hn ?_, rfl⟩
            change createSector m g ((Ψ : SymFock H) m) = 0
            rw [h0, map_zero]⟩
  map_add' Ψ Φ := Subtype.ext <| lp.ext <| funext fun n ↦ by
    cases n with
    | zero => exact (add_zero 0).symm
    | succ m => exact map_add (createSector m g) ((Ψ : SymFock H) m) ((Φ : SymFock H) m)
  map_smul' c Ψ := Subtype.ext <| lp.ext <| funext fun n ↦ by
    cases n with
    | zero => exact (smul_zero c).symm
    | succ m => exact map_smul (createSector m g) c ((Ψ : SymFock H) m)

private theorem coe_fockFinAnnihil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) (Ψ : FiniteParticleSubmodule H) :
    (fockFinAnnihil f Ψ : SymFock H) =
      annihilOp f ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain
        (finiteParticle_mem_numberOp_domain Ψ)⟩ :=
  lp.ext <| funext fun n ↦ (annihilOp_apply f
    ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain (finiteParticle_mem_numberOp_domain Ψ)⟩ n).symm

private theorem coe_fockFinCreate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : H) (Ψ : FiniteParticleSubmodule H) :
    (fockFinCreate g Ψ : SymFock H) =
      createOp g ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain
        (finiteParticle_mem_numberOp_domain Ψ)⟩ :=
  lp.ext <| funext fun n ↦ by
    let u : (numberOpSqrt (H := H)).domain :=
      ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain (finiteParticle_mem_numberOp_domain Ψ)⟩
    cases n with
    | zero => exact (createOp_apply_zero g u).symm
    | succ m => exact (createOp_apply_succ g u m).symm

private theorem coe_fockFinAnnihil_create {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f g : H) (Ψ : FiniteParticleSubmodule H) :
    (fockFinAnnihil f (fockFinCreate g Ψ) : SymFock H) =
      annihilOp f ⟨createOp g ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain
        (finiteParticle_mem_numberOp_domain Ψ)⟩,
        createOp_mem_numberOpSqrt_domain g (finiteParticle_mem_numberOp_domain Ψ)⟩ :=
  (coe_fockFinAnnihil f (fockFinCreate g Ψ)).trans
    (congrArg (fun x ↦ annihilOp f x) (Subtype.ext (coe_fockFinCreate g Ψ)))

private theorem coe_fockFinCreate_annihil {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (g f : H) (Ψ : FiniteParticleSubmodule H) :
    (fockFinCreate g (fockFinAnnihil f Ψ) : SymFock H) =
      createOp g ⟨annihilOp f ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain
        (finiteParticle_mem_numberOp_domain Ψ)⟩,
        annihilOp_mem_numberOpSqrt_domain f (finiteParticle_mem_numberOp_domain Ψ)⟩ :=
  (coe_fockFinCreate g (fockFinAnnihil f Ψ)).trans
    (congrArg (fun x ↦ createOp g x) (Subtype.ext (coe_fockFinAnnihil f Ψ)))

private theorem coe_fockFinAnnihil_annihil {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f g : H) (Ψ : FiniteParticleSubmodule H) :
    (fockFinAnnihil f (fockFinAnnihil g Ψ) : SymFock H) =
      annihilOp f ⟨annihilOp g ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain
        (finiteParticle_mem_numberOp_domain Ψ)⟩,
        annihilOp_mem_numberOpSqrt_domain g (finiteParticle_mem_numberOp_domain Ψ)⟩ :=
  (coe_fockFinAnnihil f (fockFinAnnihil g Ψ)).trans
    (congrArg (fun x ↦ annihilOp f x) (Subtype.ext (coe_fockFinAnnihil g Ψ)))

private theorem coe_fockFinCreate_create {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f g : H) (Ψ : FiniteParticleSubmodule H) :
    (fockFinCreate f (fockFinCreate g Ψ) : SymFock H) =
      createOp f ⟨createOp g ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain
        (finiteParticle_mem_numberOp_domain Ψ)⟩,
        createOp_mem_numberOpSqrt_domain g (finiteParticle_mem_numberOp_domain Ψ)⟩ :=
  (coe_fockFinCreate f (fockFinCreate g Ψ)).trans
    (congrArg (fun x ↦ createOp f x) (Subtype.ext (coe_fockFinCreate g Ψ)))

theorem fockFinAnnihil_create_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g : H) :
    fockFinAnnihil f * fockFinCreate g - fockFinCreate g * fockFinAnnihil f =
      ⟪f, g⟫_ℂ • (1 : Module.End ℂ (FiniteParticleSubmodule H)) := by
  refine LinearMap.ext fun Ψ ↦ Subtype.ext ?_
  change (fockFinAnnihil f (fockFinCreate g Ψ) : SymFock H) -
      (fockFinCreate g (fockFinAnnihil f Ψ) : SymFock H) = ⟪f, g⟫_ℂ • (Ψ : SymFock H)
  rw [coe_fockFinAnnihil_create, coe_fockFinCreate_annihil]
  exact annihilOp_createOp_sub_createOp_annihilOp f g (finiteParticle_mem_numberOp_domain Ψ)

theorem fockFinAnnihil_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H) :
    fockFinAnnihil f * fockFinAnnihil g = fockFinAnnihil g * fockFinAnnihil f := by
  refine LinearMap.ext fun Ψ ↦ Subtype.ext ?_
  change (fockFinAnnihil f (fockFinAnnihil g Ψ) : SymFock H) =
      (fockFinAnnihil g (fockFinAnnihil f Ψ) : SymFock H)
  rw [coe_fockFinAnnihil_annihil f g Ψ, coe_fockFinAnnihil_annihil g f Ψ]
  exact annihilOp_comm_on_numberOp_domain f g (finiteParticle_mem_numberOp_domain Ψ)

theorem fockFinCreate_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H) :
    fockFinCreate f * fockFinCreate g = fockFinCreate g * fockFinCreate f := by
  refine LinearMap.ext fun Ψ ↦ Subtype.ext ?_
  change (fockFinCreate f (fockFinCreate g Ψ) : SymFock H) =
      (fockFinCreate g (fockFinCreate f Ψ) : SymFock H)
  rw [coe_fockFinCreate_create f g Ψ, coe_fockFinCreate_create g f Ψ]
  exact createOp_comm_on_numberOp_domain f g (finiteParticle_mem_numberOp_domain Ψ)

/-- Exact bosonic normal-ordered commutator of an annihilation operator with a quartic
normal-ordered interaction monomial on `FiniteParticleSubmodule H`. -/
theorem commutator_fockFinAnnihil_quartic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f q s : H) :
    fockFinAnnihil f * (fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) -
      (fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) *
        fockFinAnnihil f =
      ⟪f, q⟫_ℂ • (fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) +
      ⟪f, s⟫_ℂ • (fockFinCreate q * fockFinAnnihil q * fockFinAnnihil s) := by
  have hfq := eq_add_of_sub_eq' (fockFinAnnihil_create_comm f q)
  have hfs := eq_add_of_sub_eq' (fockFinAnnihil_create_comm f s)
  have hstep :
      fockFinAnnihil f *
          (fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) =
        fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s *
            fockFinAnnihil f +
          ⟪f, q⟫_ℂ • (fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) +
          ⟪f, s⟫_ℂ • (fockFinCreate q * fockFinAnnihil q * fockFinAnnihil s) := by
    calc
      _ = (fockFinAnnihil f * fockFinCreate q) * fockFinCreate s * fockFinAnnihil q *
            fockFinAnnihil s := by simp only [mul_assoc]
      _ = fockFinCreate q * (fockFinAnnihil f * fockFinCreate s) * fockFinAnnihil q *
            fockFinAnnihil s +
          ⟪f, q⟫_ℂ • (fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) := by
            rw [hfq]; simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc]
      _ = fockFinCreate q * fockFinCreate s * (fockFinAnnihil f * fockFinAnnihil q) *
            fockFinAnnihil s +
          ⟪f, s⟫_ℂ • (fockFinCreate q * fockFinAnnihil q * fockFinAnnihil s) +
          ⟪f, q⟫_ℂ • (fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) := by
            rw [hfs]
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      _ = fockFinCreate q * fockFinCreate s * fockFinAnnihil q *
            (fockFinAnnihil f * fockFinAnnihil s) +
          ⟪f, s⟫_ℂ • (fockFinCreate q * fockFinAnnihil q * fockFinAnnihil s) +
          ⟪f, q⟫_ℂ • (fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) := by
            rw [fockFinAnnihil_comm f q]; simp only [mul_assoc]
      _ = _ := by rw [fockFinAnnihil_comm f s]; simp only [mul_assoc]; abel
  rw [hstep, add_assoc, add_sub_cancel_left]

/-- Exact bosonic normal-ordered commutator of a creation operator with a quartic normal-ordered
monomial on `FiniteParticleSubmodule H`. -/
theorem commutator_fockFinCreate_quartic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (g q s : H) :
    fockFinCreate g * (fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) -
      (fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) *
        fockFinCreate g =
      -(⟪q, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil s)) -
      ⟪s, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil q) := by
  have hqg := eq_add_of_sub_eq' (fockFinAnnihil_create_comm q g)
  have hsg := eq_add_of_sub_eq' (fockFinAnnihil_create_comm s g)
  have hstep :
      (fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) *
          fockFinCreate g =
        fockFinCreate g *
            (fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) +
          ⟪q, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil s) +
          ⟪s, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil q) := by
    calc
      _ = fockFinCreate q * fockFinCreate s * fockFinAnnihil q *
            (fockFinAnnihil s * fockFinCreate g) := by simp only [mul_assoc]
      _ = fockFinCreate q * fockFinCreate s * (fockFinAnnihil q * fockFinCreate g) *
            fockFinAnnihil s +
          ⟪s, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil q) := by
            rw [hsg]; simp only [mul_add, mul_smul_comm, mul_one, mul_assoc]
      _ = fockFinCreate q * (fockFinCreate s * fockFinCreate g) * fockFinAnnihil q *
            fockFinAnnihil s +
          ⟪q, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil s) +
          ⟪s, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil q) := by
            rw [hqg]
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      _ = (fockFinCreate q * fockFinCreate g) * fockFinCreate s * fockFinAnnihil q *
            fockFinAnnihil s +
          ⟪q, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil s) +
          ⟪s, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil q) := by
            rw [fockFinCreate_comm s g]; simp only [mul_assoc]
      _ = _ := by rw [fockFinCreate_comm q g]; simp only [mul_assoc]
  rw [hstep]
  abel

/-- Exact bosonic normal-ordered commutator of $a^\dagger(g) a(f)$ with a quartic normal-ordered
monomial on `FiniteParticleSubmodule H`, directly normal-ordered with zero extra contraction
terms. -/
theorem commutator_fockFinCreateAnnihil_quartic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (g f q s : H) :
    let Q := fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s
    (fockFinCreate g * fockFinAnnihil f) * Q - Q * (fockFinCreate g * fockFinAnnihil f) =
      ⟪f, q⟫_ℂ • (fockFinCreate g * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil s) +
      ⟪f, s⟫_ℂ • (fockFinCreate g * fockFinCreate q * fockFinAnnihil q * fockFinAnnihil s) -
      ⟪q, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil s * fockFinAnnihil f) -
      ⟪s, g⟫_ℂ • (fockFinCreate q * fockFinCreate s * fockFinAnnihil q * fockFinAnnihil f) := by
  intro Q
  have hleib : (fockFinCreate g * fockFinAnnihil f) * Q -
      Q * (fockFinCreate g * fockFinAnnihil f) =
      fockFinCreate g * (fockFinAnnihil f * Q - Q * fockFinAnnihil f) +
      (fockFinCreate g * Q - Q * fockFinCreate g) * fockFinAnnihil f := by
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [hleib, commutator_fockFinAnnihil_quartic f q s, commutator_fockFinCreate_quartic g q s]
  simp only [mul_add, sub_mul, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

/-- Quartic RDM evolution right-hand side for $\partial_t \Gamma^{(1, 0)}(t; \mathbf{p})$. -/
def quarticRDM10RHS (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ21 : Momentum3D → Momentum3D → Momentum3D → ℂ) (p : Momentum3D) : ℂ :=
  -Complex.I * ∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ21 p q q * (h p q : ℂ)

theorem quarticRDM10RHS_def (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ21 : Momentum3D → Momentum3D → Momentum3D → ℂ) (p : Momentum3D) :
    quarticRDM10RHS m h Γ21 p =
      -Complex.I * ∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ21 p q q * (h p q : ℂ) := (rfl)

/-- Quartic RDM evolution right-hand side for $\partial_t \Gamma^{(1, 1)}(t; \mathbf{p};
\mathbf{p}')$. -/
def quarticRDM11RHS (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ22 : Momentum3D → Momentum3D → Momentum3D → Momentum3D → ℂ) (p p' : Momentum3D) : ℂ :=
  -Complex.I * ∫ q : Momentum3D,
    (lorentzWeight m q : ℂ) * Γ22 p q p' q * ((h p q - h p' q : ℝ) : ℂ)

theorem quarticRDM11RHS_def (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ22 : Momentum3D → Momentum3D → Momentum3D → Momentum3D → ℂ) (p p' : Momentum3D) :
    quarticRDM11RHS m h Γ22 p p' =
      -Complex.I * ∫ q : Momentum3D,
        (lorentzWeight m q : ℂ) * Γ22 p q p' q * ((h p q - h p' q : ℝ) : ℂ) := (rfl)

/-- Symmetrized two-contraction integral from $-i\mathrm{Tr}(\rho [a_{\mathbf{p}},
H_{\mathrm{int}}])$ with the repaired symmetric $(2\pi)^3$ Lorentz measure. -/
def quarticRawContraction10 (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ21 : Momentum3D → Momentum3D → Momentum3D → ℂ) (p : Momentum3D) : ℂ :=
  (-Complex.I / 2) *
    ((∫ s : Momentum3D, (lorentzWeight m s : ℂ) * Γ21 p s s * (h p s : ℂ)) +
     (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ21 q p q * (h q p : ℂ)))

theorem quarticRawContraction10_def (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ21 : Momentum3D → Momentum3D → Momentum3D → ℂ) (p : Momentum3D) :
    quarticRawContraction10 m h Γ21 p =
      (-Complex.I / 2) *
        ((∫ s : Momentum3D, (lorentzWeight m s : ℂ) * Γ21 p s s * (h p s : ℂ)) +
         (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ21 q p q * (h q p : ℂ))) := (rfl)

/-- **Quartic Hierarchy Equation for $\Gamma^{(1,0)}$**: under kernel symmetry
$h(\mathbf{q}, \mathbf{s}) = h(\mathbf{s}, \mathbf{q})$ and bosonic annihilation symmetry, the two
contractions from $[a_{\mathbf{p}}, H_{\mathrm{int}}]$ combine into `quarticRDM10RHS`. -/
theorem quarticRawContraction10_eq_quarticRDM10RHS (m : ℝ)
    {h : Momentum3D → Momentum3D → ℝ} (hh : ∀ q s, h q s = h s q)
    {Γ21 : Momentum3D → Momentum3D → Momentum3D → ℂ}
    (hΓ : ∀ p q r, Γ21 p q r = Γ21 q p r) (p : Momentum3D) :
    quarticRawContraction10 m h Γ21 p = quarticRDM10RHS m h Γ21 p := by
  rw [quarticRawContraction10_def, quarticRDM10RHS_def]
  have h2 : (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ21 q p q * (h q p : ℂ)) =
      ∫ s : Momentum3D, (lorentzWeight m s : ℂ) * Γ21 p s s * (h p s : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [hΓ q p q, hh q p])
  rw [h2]
  ring

/-- Symmetrized four-contraction integral from $-i\mathrm{Tr}(\rho [a^\dagger_{\mathbf{p}'}
a_{\mathbf{p}}, H_{\mathrm{int}}])$ with the repaired symmetric $(2\pi)^3$ measure. -/
def quarticRawContraction11 (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ22 : Momentum3D → Momentum3D → Momentum3D → Momentum3D → ℂ) (p p' : Momentum3D) : ℂ :=
  (-Complex.I / 2) *
    ((∫ s : Momentum3D, (lorentzWeight m s : ℂ) * Γ22 p s p' s * (h p s : ℂ)) +
     (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 q p p' q * (h q p : ℂ)) -
     (∫ s : Momentum3D, (lorentzWeight m s : ℂ) * Γ22 s p p' s * (h p' s : ℂ)) -
     (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 q p q p' * (h q p' : ℂ)))

theorem quarticRawContraction11_def (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ22 : Momentum3D → Momentum3D → Momentum3D → Momentum3D → ℂ) (p p' : Momentum3D) :
    quarticRawContraction11 m h Γ22 p p' =
      (-Complex.I / 2) *
        ((∫ s : Momentum3D, (lorentzWeight m s : ℂ) * Γ22 p s p' s * (h p s : ℂ)) +
         (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 q p p' q * (h q p : ℂ)) -
         (∫ s : Momentum3D, (lorentzWeight m s : ℂ) * Γ22 s p p' s * (h p' s : ℂ)) -
         (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 q p q p' * (h q p' : ℂ))) := (rfl)

/-- **Quartic Hierarchy Equation for $\Gamma^{(1,1)}$**: under kernel symmetry, bosonic symmetry of
$\Gamma^{(2,2)}$, and integrability, the four contractions combine into `quarticRDM11RHS`. -/
theorem quarticRawContraction11_eq_quarticRDM11RHS (m : ℝ)
    {h : Momentum3D → Momentum3D → ℝ} (hh : ∀ q s, h q s = h s q)
    {Γ22 : Momentum3D → Momentum3D → Momentum3D → Momentum3D → ℂ}
    (hΓa : ∀ p₁ p₂ q₁ q₂, Γ22 p₁ p₂ q₁ q₂ = Γ22 p₂ p₁ q₁ q₂)
    (hΓc : ∀ p₁ p₂ q₁ q₂, Γ22 p₁ p₂ q₁ q₂ = Γ22 p₁ p₂ q₂ q₁)
    (p p' : Momentum3D)
    (hint₁ : Integrable (fun q : Momentum3D ↦
      (lorentzWeight m q : ℂ) * Γ22 p q p' q * (h p q : ℂ)) volume)
    (hint₂ : Integrable (fun q : Momentum3D ↦
      (lorentzWeight m q : ℂ) * Γ22 p q p' q * (h p' q : ℂ)) volume) :
    quarticRawContraction11 m h Γ22 p p' = quarticRDM11RHS m h Γ22 p p' := by
  rw [quarticRawContraction11_def, quarticRDM11RHS_def]
  have h12 : (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 q p p' q * (h q p : ℂ)) =
      ∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 p q p' q * (h p q : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [hΓa q p p' q, hh q p])
  have h3 : (∫ s : Momentum3D, (lorentzWeight m s : ℂ) * Γ22 s p p' s * (h p' s : ℂ)) =
      ∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 p q p' q * (h p' q : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [hΓa q p p' q])
  have h4 : (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 q p q p' * (h q p' : ℂ)) =
      ∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 p q p' q * (h p' q : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [hΓa q p q p', hΓc p q q p', hh q p'])
  have hsub : (∫ q : Momentum3D,
      (lorentzWeight m q : ℂ) * Γ22 p q p' q * ((h p q - h p' q : ℝ) : ℂ)) =
      (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 p q p' q * (h p q : ℂ)) -
      (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ22 p q p' q * (h p' q : ℂ)) := by
    rw [← integral_sub hint₁ hint₂]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by dsimp only; push_cast; ring)
  rw [h12, h3, h4, hsub]
  ring

/-- Diagonal momentum occupation conservation: $\partial_t \Gamma^{(1,1)}(t; \mathbf{p};
\mathbf{p}) = 0$. -/
@[simp]
theorem quarticRDM11RHS_diag_eq_zero (m : ℝ) (h : Momentum3D → Momentum3D → ℝ)
    (Γ22 : Momentum3D → Momentum3D → Momentum3D → Momentum3D → ℂ) (p : Momentum3D) :
    quarticRDM11RHS m h Γ22 p p = 0 := by
  simp [quarticRDM11RHS_def]

/-- **Counterexample to the Printed $(2\pi)^2$ Measure Exponent**: if the second momentum measure
uses $(2\pi)^2 (2E_{\mathbf{s}})$ instead of $(2\pi)^3 (2E_{\mathbf{s}})$, both the $s$-integral
and the $q$-integral (via the $(2\pi)^3 / (2\pi)^2$ CCR contraction ratio) acquire a factor of
$2\pi$, so the contraction equals $2\pi \ne 1$ times `quarticRDM10RHS`. -/
theorem erratum_quartic_measure_exponent_asymmetry (m : ℝ)
    {h : Momentum3D → Momentum3D → ℝ} (hh : ∀ q s, h q s = h s q)
    {Γ21 : Momentum3D → Momentum3D → Momentum3D → ℂ}
    (hΓ : ∀ p q r, Γ21 p q r = Γ21 q p r) (p : Momentum3D)
    (hnz : quarticRDM10RHS m h Γ21 p ≠ 0) :
    let printedContraction10 :=
      (-Complex.I / 2) *
        ((∫ s : Momentum3D,
            ((((2 * Real.pi) ^ 2 * (2 * dispersionEnergy m s))⁻¹ : ℝ) : ℂ) *
              Γ21 p s s * (h p s : ℂ)) +
         (∫ q : Momentum3D,
            ((2 * Real.pi : ℝ) : ℂ) * (lorentzWeight m q : ℂ) * Γ21 q p q * (h q p : ℂ)))
    printedContraction10 = ((2 * Real.pi : ℝ) : ℂ) * quarticRDM10RHS m h Γ21 p ∧
      printedContraction10 ≠ quarticRDM10RHS m h Γ21 p := by
  intro printedContraction10
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfirst : (∫ s : Momentum3D,
      ((((2 * Real.pi) ^ 2 * (2 * dispersionEnergy m s))⁻¹ : ℝ) : ℂ) *
        Γ21 p s s * (h p s : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) *
        (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ21 p q q * (h p q : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only
    have hw : ((2 * Real.pi) ^ 2 * (2 * dispersionEnergy m q))⁻¹ =
        (2 * Real.pi) * lorentzWeight m q := by
      rw [lorentzWeight_def]
      rcases eq_or_ne (dispersionEnergy m q) 0 with hE | hE
      · simp [hE]
      · field_simp [hpi, hE]
    rw [hw]
    push_cast
    ring
  have hsecond : (∫ q : Momentum3D,
      ((2 * Real.pi : ℝ) : ℂ) * (lorentzWeight m q : ℂ) * Γ21 q p q * (h q p : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) *
        (∫ q : Momentum3D, (lorentzWeight m q : ℂ) * Γ21 p q q * (h p q : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [hΓ q p q, hh q p]
    ring
  have heq : printedContraction10 =
      ((2 * Real.pi : ℝ) : ℂ) * quarticRDM10RHS m h Γ21 p := by
    dsimp only [printedContraction10]
    rw [hfirst, hsecond, quarticRDM10RHS_def]
    ring
  refine ⟨heq, fun hcontra ↦ ?_⟩
  rw [heq] at hcontra
  have h1 : ((2 * Real.pi : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hnz (hcontra.trans (one_mul _).symm)
  linarith [Complex.ofReal_injective h1, Real.two_le_pi]

end Papers.arxiv_2310_10940

end
