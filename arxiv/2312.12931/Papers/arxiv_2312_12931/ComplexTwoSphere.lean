module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2312_12931.ShadowAlgebras
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The Complex Two-Sphere Model of $\Omega$ and Complex Stereographic Projection

Formalization of Section 5.1 (`\label{sub:complexsphere}`, `l.1009–1059` and
`\label{eq:complextwosphere}`, `l.449`) of Annika Moucha, *Spectral synthesis of the invariant
Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`), proved under standard Lean
axioms: $\mathbb{S}_{\mathbb{C}}^2 \subset \mathbb{C}^3$, the biholomorphism
$S : \Omega \simeq_\omega \mathbb{S}_{\mathbb{C}}^2$ and Fr\'echet isomorphism
$\mathcal{H}(\Omega) \simeq_L \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$, the real sphere
$\mathbb{S}_{\mathbb{R}}^2$ and Fubini--Study pullback measure identity, the Wick-rotated
hyperboloid sheets, and the complexified length $|\mathbf{z}|_{\mathbb{C}}$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric OnePoint PaperLib Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold Real Topology Uniformity

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. The complex two-sphere $\mathbb{S}_{\mathbb{C}}^2 \subset \mathbb{C}^3$ -/

/-- Symmetric $\mathbb{C}$-bilinear form $\langle \mathbf{z}, \mathbf{w} \rangle =
z_1 w_1 + z_2 w_2 + z_3 w_3$ on $\mathbb{C}^3$. -/
def complexDot3 (z w : Fin 3 → ℂ) : ℂ := z 0 * w 0 + z 1 * w 1 + z 2 * w 2
theorem complexDot3_def : complexDot3 = fun z w : Fin 3 → ℂ ↦
    z 0 * w 0 + z 1 * w 1 + z 2 * w 2 := by ext z w; rw [complexDot3]
theorem complexDot3_apply (z w : Fin 3 → ℂ) :
    complexDot3 z w = z 0 * w 0 + z 1 * w 1 + z 2 * w 2 := by rw [complexDot3]
theorem complexDot3_comm (z w : Fin 3 → ℂ) : complexDot3 z w = complexDot3 w z := by
  simp only [complexDot3_apply]; ring
@[simp] theorem complexDot3_zero_left (w : Fin 3 → ℂ) :
    complexDot3 0 w = 0 := by simp [complexDot3_apply]
@[simp] theorem complexDot3_zero_right (z : Fin 3 → ℂ) :
    complexDot3 z 0 = 0 := by simp [complexDot3_apply]
theorem complexDot3_add_left (z₁ z₂ w : Fin 3 → ℂ) :
    complexDot3 (z₁ + z₂) w = complexDot3 z₁ w + complexDot3 z₂ w := by
  simp only [complexDot3_apply, Pi.add_apply]; ring
theorem complexDot3_add_right (z w₁ w₂ : Fin 3 → ℂ) :
    complexDot3 z (w₁ + w₂) = complexDot3 z w₁ + complexDot3 z w₂ := by
  simp only [complexDot3_apply, Pi.add_apply]; ring
@[simp] theorem complexDot3_smul_left (c : ℂ) (z w : Fin 3 → ℂ) : complexDot3 (c • z) w =
    c * complexDot3 z w := by simp only [complexDot3_apply, Pi.smul_apply, smul_eq_mul]; ring
@[simp] theorem complexDot3_smul_right (c : ℂ) (z w : Fin 3 → ℂ) : complexDot3 z (c • w) =
    c * complexDot3 z w := by simp only [complexDot3_apply, Pi.smul_apply, smul_eq_mul]; ring
@[simp] theorem complexDot3_neg_left (z w : Fin 3 → ℂ) : complexDot3 (-z) w = -complexDot3 z w := by
  simp only [complexDot3_apply, Pi.neg_apply]; ring
@[simp] theorem complexDot3_neg_right (z w : Fin 3 → ℂ) :
    complexDot3 z (-w) = -complexDot3 z w := by simp only [complexDot3_apply, Pi.neg_apply]; ring
/-- Underlying set $\mathbb{S}_{\mathbb{C}}^2 = \{\mathbf{z} \in \mathbb{C}^3 \mid
z_1^2 + z_2^2 + z_3^2 = 1\}$. -/
def complexTwoSphereSet : Set (Fin 3 → ℂ) := {z | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1}
theorem complexTwoSphereSet_def : complexTwoSphereSet =
    {z : Fin 3 → ℂ | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1} := by rw [complexTwoSphereSet]
@[simp] theorem mem_complexTwoSphereSet_iff {z : Fin 3 → ℂ} :
    z ∈ complexTwoSphereSet ↔ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := Iff.rfl
theorem mem_complexTwoSphereSet_iff_complexDot3 {z : Fin 3 → ℂ} : z ∈ complexTwoSphereSet ↔
    complexDot3 z z = 1 := by simp only [mem_complexTwoSphereSet_iff, complexDot3_apply, sq]
theorem isClosed_complexTwoSphereSet : IsClosed complexTwoSphereSet := isClosed_eq
  ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2))
  continuous_const
/-- The norm on `complexTwoSphereSet` is unbounded above in `ℝ`. -/
theorem not_bddAbove_norm_complexTwoSphereSet :
    ¬ BddAbove ((fun z : Fin 3 → ℂ ↦ ‖z‖) '' complexTwoSphereSet) := by
  rintro ⟨C, hC⟩; obtain ⟨n, hn⟩ := exists_nat_gt C
  let z : Fin 3 → ℂ := ![1, (n : ℂ), Complex.I * (n : ℂ)]
  have hz : z ∈ complexTwoSphereSet := by
    rw [mem_complexTwoSphereSet_iff]; dsimp [z]; rw [mul_pow, Complex.I_sq]; ring
  linarith [hC ⟨z, hz, rfl⟩, show (n : ℝ) ≤ ‖z‖ by simpa [z] using norm_le_pi_norm z 1]
theorem not_isBounded_complexTwoSphereSet : ¬ Bornology.IsBounded complexTwoSphereSet := by
  intro hb; obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hb; let p₀ : Fin 3 → ℂ := ![0, 0, 1]
  refine not_bddAbove_norm_complexTwoSphereSet ⟨C + ‖p₀‖, fun _ ⟨z, hz, hx⟩ ↦ hx ▸ ?_⟩
  calc ‖z‖ = dist z 0 := (dist_zero_right z).symm
    _ ≤ dist z p₀ + dist p₀ 0 := dist_triangle z p₀ 0
    _ ≤ C + ‖p₀‖ := add_le_add (hC hz (by simp [p₀])) (by rw [dist_zero_right])
theorem not_isCompact_complexTwoSphereSet : ¬ IsCompact complexTwoSphereSet :=
  fun hK ↦ not_isBounded_complexTwoSphereSet hK.isBounded
/-- The complex two-sphere $\mathbb{S}_{\mathbb{C}}^2$ as a subtype of $\mathbb{C}^3$. -/
@[expose] def ComplexTwoSphere : Type := {z : Fin 3 → ℂ // z ∈ complexTwoSphereSet}
namespace ComplexTwoSphere
instance instTopologicalSpace : TopologicalSpace ComplexTwoSphere :=
  inferInstanceAs (TopologicalSpace {z : Fin 3 → ℂ // z ∈ complexTwoSphereSet})
instance instT2Space : T2Space ComplexTwoSphere :=
  inferInstanceAs (T2Space {z : Fin 3 → ℂ // z ∈ complexTwoSphereSet})
/-- Ambient coordinate vector in `Fin 3 → ℂ` of a point on `ComplexTwoSphere`. -/
@[expose, coe] def val (z : ComplexTwoSphere) : Fin 3 → ℂ := z.1
instance instCoeOut : CoeOut ComplexTwoSphere (Fin 3 → ℂ) := ⟨val⟩
/-- Construct a point of `ComplexTwoSphere` from an ambient vector in `complexTwoSphereSet`. -/
@[expose] def mk (z : Fin 3 → ℂ) (hz : z ∈ complexTwoSphereSet) : ComplexTwoSphere := ⟨z, hz⟩
theorem mem_complexTwoSphereSet (z : ComplexTwoSphere) :
    (z : Fin 3 → ℂ) ∈ complexTwoSphereSet := z.2
@[simp] theorem val_mk (z : Fin 3 → ℂ) (hz : z ∈ complexTwoSphereSet) :
    ((mk z hz : ComplexTwoSphere) : Fin 3 → ℂ) = z := rfl
@[simp] theorem mk_val (z : ComplexTwoSphere) :
    mk (z : Fin 3 → ℂ) z.mem_complexTwoSphereSet = z := rfl
theorem val_injective : Function.Injective ((↑) : ComplexTwoSphere → Fin 3 → ℂ) :=
  Subtype.coe_injective
@[ext] theorem ext {z w : ComplexTwoSphere} (h : (z : Fin 3 → ℂ) = (w : Fin 3 → ℂ)) : z = w :=
  val_injective h
@[simp] theorem sum_sq_eq_one (z : ComplexTwoSphere) :
    (z : Fin 3 → ℂ) 0 ^ 2 + (z : Fin 3 → ℂ) 1 ^ 2 + (z : Fin 3 → ℂ) 2 ^ 2 = 1 :=
  mem_complexTwoSphereSet_iff.mp z.2
@[simp] theorem complexDot3_self (z : ComplexTwoSphere) :
    complexDot3 (z : Fin 3 → ℂ) (z : Fin 3 → ℂ) = 1 :=
  mem_complexTwoSphereSet_iff_complexDot3.mp z.2
@[simp] theorem range_val :
    Set.range ((↑) : ComplexTwoSphere → Fin 3 → ℂ) = complexTwoSphereSet := by
  ext z; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
theorem continuous_val : Continuous ((↑) : ComplexTwoSphere → Fin 3 → ℂ) := continuous_subtype_val
theorem isEmbedding_val :
    Topology.IsEmbedding ((↑) : ComplexTwoSphere → Fin 3 → ℂ) := Topology.IsEmbedding.subtypeVal
theorem isClosedEmbedding_val : Topology.IsClosedEmbedding ((↑) : ComplexTwoSphere → Fin 3 → ℂ) :=
  isClosed_complexTwoSphereSet.isClosedEmbedding_subtypeVal
instance instNonempty : Nonempty ComplexTwoSphere := ⟨mk ![0, 0, 1] (by simp)⟩
instance instSecondCountableTopology : SecondCountableTopology ComplexTwoSphere :=
  isEmbedding_val.secondCountableTopology
instance instLocallyCompactSpace : LocallyCompactSpace ComplexTwoSphere :=
  isClosedEmbedding_val.locallyCompactSpace
instance instSigmaCompactSpace : SigmaCompactSpace ComplexTwoSphere := inferInstance
end ComplexTwoSphere

theorem not_compactSpace_complexTwoSphere : ¬ CompactSpace ComplexTwoSphere := fun _ ↦
  not_isCompact_complexTwoSphereSet <|
    ComplexTwoSphere.range_val ▸ isCompact_range ComplexTwoSphere.continuous_val

/-! ### 2. Complex stereographic projections $S : \Omega \to \mathbb{S}_{\mathbb{C}}^2$ and
$S^{-1} : \mathbb{S}_{\mathbb{C}}^2 \to \Omega$ -/

/-- Ambient coordinate formula for $S : \Omega \to \mathbb{C}^3$. -/
def omegaToComplexSphereCoords (p : OmegaDomain) : Fin 3 → ℂ :=
  p.fst.elim (p.snd.elim ![0, 0, 1] fun w ↦ ![-w⁻¹, Complex.I * w⁻¹, 1])
    (fun z ↦ p.snd.elim ![z⁻¹, Complex.I * z⁻¹, 1] fun w ↦
      ![(z - w) / (1 - z * w), -Complex.I * (z + w) / (1 - z * w), -(1 + z * w) / (1 - z * w)])
theorem omegaToComplexSphereCoords_def (p : OmegaDomain) :
    omegaToComplexSphereCoords p =
      p.fst.elim (p.snd.elim ![0, 0, 1] fun w ↦ ![-w⁻¹, Complex.I * w⁻¹, 1])
        (fun z ↦ p.snd.elim ![z⁻¹, Complex.I * z⁻¹, 1] fun w ↦
          ![(z - w) / (1 - z * w), -Complex.I * (z + w) / (1 - z * w),
            -(1 + z * w) / (1 - z * w)]) := by rw [omegaToComplexSphereCoords]
@[simp] theorem omegaToComplexSphereCoords_coeProdOmega (z w : ℂ) (hzw : z * w ≠ 1) :
    omegaToComplexSphereCoords (coeProdOmega z w hzw) = ![(z - w) / (1 - z * w),
      -Complex.I * (z + w) / (1 - z * w), -(1 + z * w) / (1 - z * w)] := by
  rw [omegaToComplexSphereCoords]; rfl
@[simp] theorem omegaToComplexSphereCoords_coe_infty (z : ℂ) (hz : z ≠ 0) :
    omegaToComplexSphereCoords (OmegaDomain.mk ((z : OnePoint ℂ), ∞)
      (mem_omegaSet_coe_infty_iff.mpr hz)) = ![z⁻¹, Complex.I * z⁻¹, 1] := by
  rw [omegaToComplexSphereCoords]; rfl
@[simp] theorem omegaToComplexSphereCoords_infty_coe (w : ℂ) (hw : w ≠ 0) :
    omegaToComplexSphereCoords (OmegaDomain.mk (∞, (w : OnePoint ℂ))
      (mem_omegaSet_infty_coe_iff.mpr hw)) = ![-w⁻¹, Complex.I * w⁻¹, 1] := by
  rw [omegaToComplexSphereCoords]; rfl
@[simp] theorem omegaToComplexSphereCoords_infty_infty :
    omegaToComplexSphereCoords (OmegaDomain.mk ((∞ : OnePoint ℂ), ∞) infty_infty_mem_omegaSet) =
      ![0, 0, 1] := by rw [omegaToComplexSphereCoords]; rfl
theorem omegaToComplexSphereCoords_of_snd_eq_infty {p : OmegaDomain}
    (hp : p.snd = (∞ : OnePoint ℂ)) : omegaToComplexSphereCoords p =
      ![OnePoint.invChart p.fst, Complex.I * OnePoint.invChart p.fst, 1] := by
  rw [omegaToComplexSphereCoords_def, hp]
  generalize p.fst = a; induction a using OnePoint.rec <;> simp [OnePoint.invChart_coe]
theorem omegaToComplexSphereCoords_of_fst_eq_infty {p : OmegaDomain}
    (hp : p.fst = (∞ : OnePoint ℂ)) : omegaToComplexSphereCoords p =
      ![-OnePoint.invChart p.snd, Complex.I * OnePoint.invChart p.snd, 1] := by
  rw [omegaToComplexSphereCoords_def, hp]
  generalize p.snd = b; induction b using OnePoint.rec <;> simp [OnePoint.invChart_coe]

/-- `omegaToComplexSphereCoords` maps `OmegaDomain` into `complexTwoSphereSet`. -/
theorem omegaToComplexSphereCoords_mem (p : OmegaDomain) :
    omegaToComplexSphereCoords p ∈ complexTwoSphereSet := by
  have hm : (p.fst, p.snd) ∈ omegaSet := p.mem_omegaSet
  rw [mem_complexTwoSphereSet_iff, omegaToComplexSphereCoords_def]
  generalize p.fst = a at hm ⊢; generalize p.snd = b at hm ⊢
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · simp
  · dsimp; rw [mul_pow, Complex.I_sq]; ring
  · dsimp; rw [mul_pow, Complex.I_sq]; ring
  · rename_i z w; have hden : 1 - z * w ≠ 0 := sub_ne_zero.mpr (mem_omegaSet_coe_coe_iff.mp hm).symm
    dsimp; field_simp [hden]; ring_nf; rw [Complex.I_sq]; ring

/-- The inverse complex stereographic projection $S : \Omega \to \mathbb{S}_{\mathbb{C}}^2$. -/
def omegaToComplexSphere (p : OmegaDomain) : ComplexTwoSphere :=
  ComplexTwoSphere.mk (omegaToComplexSphereCoords p) (omegaToComplexSphereCoords_mem p)
theorem omegaToComplexSphere_def (p : OmegaDomain) : omegaToComplexSphere p =
    ComplexTwoSphere.mk (omegaToComplexSphereCoords p) (omegaToComplexSphereCoords_mem p) := by
  rw [omegaToComplexSphere]
@[simp] theorem coe_omegaToComplexSphere (p : OmegaDomain) :
    (omegaToComplexSphere p : Fin 3 → ℂ) = omegaToComplexSphereCoords p := by
  rw [omegaToComplexSphere, ComplexTwoSphere.val_mk]
private lemma one_sub_inv_mul_inv_ne_zero {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : 1 - u * v ≠ 0) : 1 - u⁻¹ * v⁻¹ ≠ 0 := fun h0 ↦ huv <| by
  have hmul : u⁻¹ * v⁻¹ = 1 := (sub_eq_zero.mp h0).symm
  calc 1 - u * v = 1 - (u⁻¹ * v⁻¹) * (u * v) := by rw [hmul, one_mul]
    _ = 0 := by rw [show (u⁻¹ * v⁻¹) * (u * v) = (u⁻¹ * u) * (v⁻¹ * v) by ring,
        inv_mul_cancel₀ hu, inv_mul_cancel₀ hv, one_mul, sub_self]

/-- `omegaSwap` sends $(z_1, z_2, z_3)$ on $\mathbb{S}_{\mathbb{C}}^2$ to $(-z_1, z_2, z_3)$. -/
@[simp] theorem omegaToComplexSphereCoords_omegaSwap (p : OmegaDomain) :
    omegaToComplexSphereCoords (omegaSwap p) =
      ![-(omegaToComplexSphereCoords p 0), omegaToComplexSphereCoords p 1,
        omegaToComplexSphereCoords p 2] := by
  rw [omegaToComplexSphereCoords_def, omegaToComplexSphereCoords_def, fst_omegaSwap, snd_omegaSwap]
  generalize p.fst = a; generalize p.snd = b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    solve | simp | (ext i; fin_cases i <;> simp only [OnePoint.elim_some] <;> dsimp <;> ring)

/-- `omegaFlip` acts on $\mathbb{S}_{\mathbb{C}}^2$ as the antipodal map $\mathbf{z} \mapsto
-\mathbf{z}$. -/
@[simp] theorem omegaToComplexSphereCoords_omegaFlip (p : OmegaDomain) :
    omegaToComplexSphereCoords (omegaFlip p) = -omegaToComplexSphereCoords p := by
  have hm : (p.fst, p.snd) ∈ omegaSet := p.mem_omegaSet
  rw [omegaToComplexSphereCoords_def, omegaToComplexSphereCoords_def, fst_omegaFlip, snd_omegaFlip]
  generalize p.fst = a at hm ⊢; generalize p.snd = b at hm ⊢
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · simp
  · ext i; fin_cases i <;> simp [invOnePoint_coe (mem_omegaSet_infty_coe_iff.mp hm)]
  · ext i; fin_cases i <;> simp [invOnePoint_coe (mem_omegaSet_coe_infty_iff.mp hm)]
  · rename_i z w; by_cases hz : z = 0 <;> by_cases hw : w = 0
    · simp [hz, hw]
    · ext i; fin_cases i <;> simp [hz, invOnePoint_coe hw]
    · ext i; fin_cases i <;> simp [hw, invOnePoint_coe hz]
    · have hden1 : 1 - z * w ≠ 0 := sub_ne_zero.mpr (mem_omegaSet_coe_coe_iff.mp hm).symm
      have hden2 : 1 - w⁻¹ * z⁻¹ ≠ 0 := mul_comm z⁻¹ w⁻¹ ▸ one_sub_inv_mul_inv_ne_zero hz hw hden1
      rw [invOnePoint_coe hz, invOnePoint_coe hw, OnePoint.elim_some, OnePoint.elim_some]
      ext i; fin_cases i <;> simp only [Pi.neg_apply] <;> dsimp <;>
        (rw [← neg_div, div_eq_div_iff hden2 hden1]; field_simp [hz, hw]; ring)
theorem omegaToComplexSphereCoords_chart00Fun {p : ℂ × ℂ} (hp : p ∈ affineOmegaSet) :
    omegaToComplexSphereCoords (chart00Fun p) =
      ![(p.1 - p.2) / (1 - p.1 * p.2), -Complex.I * (p.1 + p.2) / (1 - p.1 * p.2),
        -(1 + p.1 * p.2) / (1 - p.1 * p.2)] := by
  rw [chart00Fun_apply hp, omegaToComplexSphereCoords_coeProdOmega]
theorem omegaToComplexSphereCoords_chart11Fun {p : ℂ × ℂ} (hp : p ∈ affineOmegaSet) :
    omegaToComplexSphereCoords (chart11Fun p) =
      ![(p.1 - p.2) / (1 - p.1 * p.2), Complex.I * (p.1 + p.2) / (1 - p.1 * p.2),
        (1 + p.1 * p.2) / (1 - p.1 * p.2)] := by
  have hp' : p.2 * p.1 ≠ 1 := mul_comm p.1 p.2 ▸ mem_affineOmegaSet_iff.mp hp
  have hflip : chart11Fun p = omegaFlip (coeProdOmega p.2 p.1 hp') := OmegaDomain.ext <| by
    rw [chart11Fun_apply hp, val_invChartProdOmega, ← invOnePoint_coe_eq_invChart_symm,
      ← invOnePoint_coe_eq_invChart_symm]; rfl
  rw [hflip, omegaToComplexSphereCoords_omegaFlip, omegaToComplexSphereCoords_coeProdOmega]
  ext i; fin_cases i <;> simp only [Pi.neg_apply] <;> dsimp <;> ring
theorem omegaToComplexSphereCoords_chart01Fun {p : ℂ × ℂ} (hp : p ∈ coeInvOmegaSet) :
    omegaToComplexSphereCoords (chart01Fun p) =
      ![(1 - p.1 * p.2) / (p.1 - p.2), Complex.I * (1 + p.1 * p.2) / (p.1 - p.2),
        (p.1 + p.2) / (p.1 - p.2)] := by
  rw [chart01Fun_apply hp, omegaToComplexSphereCoords_def, fst_coeInvProdOmega,
    snd_coeInvProdOmega, OnePoint.elim_some]
  rcases p with ⟨u, v⟩; have hsub : u - v ≠ 0 := sub_ne_zero.mpr (mem_coeInvOmegaSet_iff.mp hp)
  by_cases hv : v = 0
  · subst hv; ext i; fin_cases i <;> simp [div_eq_mul_inv, show u ≠ 0 by simpa using hsub]
  · rw [OnePoint.invChart_symm_of_ne_zero hv, OnePoint.elim_some]
    have hden2 : 1 - u * v⁻¹ ≠ 0 := fun h0 ↦ hsub <| by
      have hmul : u * v⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      calc u - v = u - (u * v⁻¹) * v := by rw [hmul, one_mul]
        _ = 0 := by rw [mul_assoc, inv_mul_cancel₀ hv, mul_one, sub_self]
    ext i; fin_cases i <;> dsimp <;> (rw [div_eq_div_iff hden2 hsub]; field_simp [hv]; ring)
theorem omegaToComplexSphereCoords_chart10Fun {p : ℂ × ℂ} (hp : p ∈ coeInvOmegaSet) :
    omegaToComplexSphereCoords (chart10Fun p) =
      ![(1 - p.1 * p.2) / (p.1 - p.2), -Complex.I * (1 + p.1 * p.2) / (p.1 - p.2),
        -(p.1 + p.2) / (p.1 - p.2)] := by
  have hp' : (p.2, p.1) ∈ coeInvOmegaSet :=
    mem_coeInvOmegaSet_iff.mpr (mem_coeInvOmegaSet_iff.mp hp).symm
  have hflip : chart10Fun p = omegaSwap (chart01Fun (p.2, p.1)) := OmegaDomain.ext <| by
    rw [chart10Fun_apply hp, chart01Fun_apply hp', omegaSwap_apply,
      val_invCoeProdOmega, fst_coeInvProdOmega, snd_coeInvProdOmega]
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (mem_coeInvOmegaSet_iff.mp hp)
  have hsub' : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (mem_coeInvOmegaSet_iff.mp hp).symm
  rw [hflip, omegaToComplexSphereCoords_omegaSwap, omegaToComplexSphereCoords_chart01Fun hp']
  ext i; fin_cases i <;> dsimp <;> (field_simp [hsub', hsub]; ring)
private lemma diffOn_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}
    {f g : E → ℂ} (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s)
    (hg0 : ∀ x ∈ s, g x ≠ 0) : DifferentiableOn ℂ (fun x ↦ f x / g x) s := fun x hx ↦ by
  simp only [div_eq_mul_inv]
  exact ((hf x hx).mul ((differentiableAt_inv (hg0 x hx)).comp_differentiableWithinAt x
    (hg x hx)) : DifferentiableWithinAt ℂ (fun y ↦ f y * (g y)⁻¹) s x)
private lemma chart_holo_div {s : Set (ℂ × ℂ)} {f g : ℂ × ℂ → ℂ} {h : OmegaDomain → ℂ}
    {φ : ℂ × ℂ → OmegaDomain} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg0 : ∀ p ∈ s, g p ≠ 0) (heq : ∀ p ∈ s, h (φ p) = f p / g p) :
    DifferentiableOn ℂ (h ∘ φ) s :=
  (diffOn_div hf.differentiableOn hg.differentiableOn hg0).congr fun p hp ↦ heq p hp

/-- `omegaToComplexSphereCoords` is complex-analytic (`ω`) on `OmegaDomain`. -/
theorem contMDiff_omegaToComplexSphereCoords :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 3 → ℂ) ω omegaToComplexSphereCoords := by
  rw [contMDiff_pi_module_iff]; intro i
  rw [← isHolomorphicOmega_iff_contMDiff, isHolomorphicOmega_iff_charts]
  have ha : ∀ p ∈ affineOmegaSet, 1 - p.1 * p.2 ≠ 0 :=
    fun _ hp ↦ sub_ne_zero.mpr (mem_affineOmegaSet_iff.mp hp).symm
  have hc : ∀ p ∈ coeInvOmegaSet, p.1 - p.2 ≠ 0 :=
    fun _ hp ↦ sub_ne_zero.mpr (mem_coeInvOmegaSet_iff.mp hp)
  have hsub := differentiable_fst.sub differentiable_snd (𝕜 := ℂ) (E := ℂ × ℂ)
  have hadd := differentiable_fst.add differentiable_snd (𝕜 := ℂ) (E := ℂ × ℂ)
  have hmul := differentiable_fst.mul differentiable_snd (𝕜 := ℂ) (E := ℂ × ℂ)
  have h1s := (differentiable_const 1).sub hmul; have h1a := (differentiable_const 1).add hmul
  let c00 := @omegaToComplexSphereCoords_chart00Fun
  let c11 := @omegaToComplexSphereCoords_chart11Fun
  let c01 := @omegaToComplexSphereCoords_chart01Fun
  let c10 := @omegaToComplexSphereCoords_chart10Fun
  fin_cases i
  · exact ⟨chart_holo_div hsub h1s ha fun _ hp ↦ by simp [c00 hp],
      chart_holo_div hsub h1s ha fun _ hp ↦ by simp [c11 hp],
      chart_holo_div h1s hsub hc fun _ hp ↦ by simp [c01 hp],
      chart_holo_div h1s hsub hc fun _ hp ↦ by simp [c10 hp]⟩
  · exact ⟨chart_holo_div (hadd.const_mul (-Complex.I)) h1s ha fun _ hp ↦ by simp [c00 hp],
      chart_holo_div (hadd.const_mul Complex.I) h1s ha fun _ hp ↦ by simp [c11 hp],
      chart_holo_div (h1a.const_mul Complex.I) hsub hc fun _ hp ↦ by simp [c01 hp],
      chart_holo_div (h1a.const_mul (-Complex.I)) hsub hc fun _ hp ↦ by simp [c10 hp]⟩
  · exact ⟨chart_holo_div h1a.neg h1s ha fun _ hp ↦ by simp [c00 hp],
      chart_holo_div h1a h1s ha fun _ hp ↦ by simp [c11 hp],
      chart_holo_div hadd hsub hc fun _ hp ↦ by simp [c01 hp],
      chart_holo_div hadd.neg hsub hc fun _ hp ↦ by simp [c10 hp]⟩

/-- `omegaToComplexSphere` is continuous from `OmegaDomain` to `ComplexTwoSphere`. -/
theorem continuous_omegaToComplexSphere : Continuous omegaToComplexSphere := by
  have heq : omegaToComplexSphere = fun p ↦ (⟨omegaToComplexSphereCoords p,
      omegaToComplexSphereCoords_mem p⟩ : {z : Fin 3 → ℂ // z ∈ complexTwoSphereSet}) := by
    ext p; rw [omegaToComplexSphere]; rfl
  rw [heq]; exact contMDiff_omegaToComplexSphereCoords.continuous.subtype_mk _

private lemma complexSphere_factor (z : ComplexTwoSphere) :
    ((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) *
      ((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) =
    (1 - (z : Fin 3 → ℂ) 2) * (1 + (z : Fin 3 → ℂ) 2) := by
  have hsq := z.sum_sq_eq_one
  calc _ = (z : Fin 3 → ℂ) 0 ^ 2 - Complex.I ^ 2 * (z : Fin 3 → ℂ) 1 ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; linear_combination hsq

private lemma complexSphere_eq_one_dichotomy {z : ComplexTwoSphere} (hz : (z : Fin 3 → ℂ) 2 = 1) :
    (z : Fin 3 → ℂ) 1 = Complex.I * (z : Fin 3 → ℂ) 0 ∨
      (z : Fin 3 → ℂ) 1 = -Complex.I * (z : Fin 3 → ℂ) 0 := by
  have hsq := z.sum_sq_eq_one; rw [hz, one_pow] at hsq
  have hprod : ((z : Fin 3 → ℂ) 1 - Complex.I * (z : Fin 3 → ℂ) 0) *
      ((z : Fin 3 → ℂ) 1 + Complex.I * (z : Fin 3 → ℂ) 0) = 0 := by
    calc _ = (z : Fin 3 → ℂ) 1 ^ 2 - Complex.I ^ 2 * (z : Fin 3 → ℂ) 0 ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; linear_combination hsq
  exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp (fun h ↦ by linear_combination h)

theorem complexSphereToOmega_mul_ne_one (z : ComplexTwoSphere) (hz : (z : Fin 3 → ℂ) 2 ≠ 1) :
    (((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) / (1 - (z : Fin 3 → ℂ) 2)) *
      (-((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) / (1 - (z : Fin 3 → ℂ) 2)) ≠ 1 := by
  have hden : 1 - (z : Fin 3 → ℂ) 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  intro hmul; rw [div_mul_div_comm, mul_neg, ← sq] at hmul
  have h1 := (div_eq_one_iff_eq (pow_ne_zero 2 hden)).mp hmul; rw [complexSphere_factor z] at h1
  exact hden ((mul_eq_zero.mp (by
    linear_combination -h1 : (1 - (z : Fin 3 → ℂ) 2) * 2 = 0)).resolve_right two_ne_zero)

/-- For `z : ComplexTwoSphere` with `z 2 ≠ -1`, inverted stereographic coordinates lie in
`affineOmegaSet`. -/
theorem complexSphereToOmega_inv_mul_ne_one (z : ComplexTwoSphere) (hz : (z : Fin 3 → ℂ) 2 ≠ -1) :
    (((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) / (1 + (z : Fin 3 → ℂ) 2)) *
      (-((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) / (1 + (z : Fin 3 → ℂ) 2)) ≠ 1 := by
  have hden : 1 + (z : Fin 3 → ℂ) 2 ≠ 0 := fun h ↦ hz (by linear_combination h)
  intro hmul; rw [div_mul_div_comm, mul_neg, ← sq, mul_comm ((z : Fin 3 → ℂ) 0 - _)] at hmul
  have h1 := (div_eq_one_iff_eq (pow_ne_zero 2 hden)).mp hmul; rw [complexSphere_factor z] at h1
  exact hden ((mul_eq_zero.mp (by
    linear_combination -h1 : (1 + (z : Fin 3 → ℂ) 2) * 2 = 0)).resolve_right two_ne_zero)

/-- Complex stereographic projection $S^{-1} : \mathbb{S}_{\mathbb{C}}^2 \to \Omega$. -/
def complexSphereToOmega (z : ComplexTwoSphere) : OmegaDomain := by
  classical
  exact if hz : (z : Fin 3 → ℂ) 2 ≠ 1 then coeProdOmega
    (((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) / (1 - (z : Fin 3 → ℂ) 2))
    (-((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) / (1 - (z : Fin 3 → ℂ) 2))
    (complexSphereToOmega_mul_ne_one z hz)
  else if (z : Fin 3 → ℂ) 1 = Complex.I * (z : Fin 3 → ℂ) 0 then
    OmegaDomain.mk (invOnePoint (((z : Fin 3 → ℂ) 0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ))
      (by simp [mem_omegaSet_iff])
  else OmegaDomain.mk ((∞ : OnePoint ℂ), invOnePoint ((-((z : Fin 3 → ℂ) 0) : ℂ) : OnePoint ℂ))
    (by simp [mem_omegaSet_iff])
theorem complexSphereToOmega_of_ne_one {z : ComplexTwoSphere} (hz : (z : Fin 3 → ℂ) 2 ≠ 1) :
    complexSphereToOmega z = coeProdOmega
      (((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) / (1 - (z : Fin 3 → ℂ) 2))
      (-((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) / (1 - (z : Fin 3 → ℂ) 2))
      (complexSphereToOmega_mul_ne_one z hz) := by
  classical rw [complexSphereToOmega, dite_eq_left_of_eq_true (eq_true hz)]
theorem complexSphereToOmega_of_eq_one_pos {z : ComplexTwoSphere}
    (hz3 : (z : Fin 3 → ℂ) 2 = 1) (hz2 : (z : Fin 3 → ℂ) 1 = Complex.I * (z : Fin 3 → ℂ) 0) :
    (complexSphereToOmega z : OnePoint ℂ × OnePoint ℂ) =
      (invOnePoint (((z : Fin 3 → ℂ) 0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)) := by
  classical rw [complexSphereToOmega, dite_eq_right_of_eq_false (eq_false (not_not.mpr hz3)),
    ite_eq_left_iff.mpr fun h ↦ absurd hz2 h, OmegaDomain.val_mk]
theorem complexSphereToOmega_of_eq_one_neg {z : ComplexTwoSphere}
    (hz3 : (z : Fin 3 → ℂ) 2 = 1) (hz2 : (z : Fin 3 → ℂ) 1 = -Complex.I * (z : Fin 3 → ℂ) 0) :
    (complexSphereToOmega z : OnePoint ℂ × OnePoint ℂ) =
      ((∞ : OnePoint ℂ), invOnePoint ((-((z : Fin 3 → ℂ) 0) : ℂ) : OnePoint ℂ)) := by
  classical rw [complexSphereToOmega, dite_eq_right_of_eq_false (eq_false (not_not.mpr hz3))]
  by_cases hpos : (z : Fin 3 → ℂ) 1 = Complex.I * (z : Fin 3 → ℂ) 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, OmegaDomain.val_mk]
    have hsum : 2 * Complex.I * (z : Fin 3 → ℂ) 0 = 0 := by linear_combination -hpos + hz2
    simp [(mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos, OmegaDomain.val_mk]

/-- Uniform inverted-chart formula for `complexSphereToOmega` on `{z | z 2 ≠ -1}`. -/
theorem complexSphereToOmega_of_ne_neg_one {z : ComplexTwoSphere} (hz : (z : Fin 3 → ℂ) 2 ≠ -1) :
    complexSphereToOmega z = invChartProdOmega
      (((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) / (1 + (z : Fin 3 → ℂ) 2))
      (-((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) / (1 + (z : Fin 3 → ℂ) 2))
      (complexSphereToOmega_inv_mul_ne_one z hz) := by
  apply OmegaDomain.ext; rw [val_invChartProdOmega, ← invOnePoint_coe_eq_invChart_symm,
    ← invOnePoint_coe_eq_invChart_symm]
  have h1p : 1 + (z : Fin 3 → ℂ) 2 ≠ 0 := fun h ↦ hz (by linear_combination h)
  by_cases hz1 : (z : Fin 3 → ℂ) 2 = 1
  · rcases complexSphere_eq_one_dichotomy hz1 with hpos | hneg
    · rw [complexSphereToOmega_of_eq_one_pos hz1 hpos,
        show ((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) / (1 + (z : Fin 3 → ℂ) 2) =
          (z : Fin 3 → ℂ) 0 by rw [hz1, hpos]; ring_nf; rw [Complex.I_sq]; ring,
        show -((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) / (1 + (z : Fin 3 → ℂ) 2) =
          0 by rw [hz1, hpos]; ring_nf; rw [Complex.I_sq]; ring, invOnePoint_zero]
    · rw [complexSphereToOmega_of_eq_one_neg hz1 hneg,
        show ((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) / (1 + (z : Fin 3 → ℂ) 2) =
          0 by rw [hz1, hneg]; ring_nf; rw [Complex.I_sq]; ring,
        show -((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) / (1 + (z : Fin 3 → ℂ) 2) =
          -((z : Fin 3 → ℂ) 0) by rw [hz1, hneg]; ring_nf; rw [Complex.I_sq]; ring,
        invOnePoint_zero]
  · rw [complexSphereToOmega_of_ne_one hz1, val_coeProdOmega]
    have h1m : 1 - (z : Fin 3 → ℂ) 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hfac := complexSphere_factor z
    have hprod_ne : ((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) *
        ((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) ≠ 0 := hfac ▸ mul_ne_zero h1m h1p
    have hplus := left_ne_zero_of_mul hprod_ne; have hminus := right_ne_zero_of_mul hprod_ne
    rw [invOnePoint_coe (div_ne_zero hminus h1p),
      invOnePoint_coe (div_ne_zero (neg_ne_zero.mpr hplus) h1p)]
    congr 1 <;> congr 1
    · rw [inv_div, div_eq_div_iff h1m hminus]; linear_combination hfac
    · rw [inv_div, div_eq_div_iff h1m (neg_ne_zero.mpr hplus)]; linear_combination hfac

private lemma invChart_invOnePoint_coe (w : ℂ) :
    OnePoint.invChart (invOnePoint (w : OnePoint ℂ)) = w := by
  by_cases hw : w = 0 <;> simp [hw, invOnePoint_coe, OnePoint.invChart_coe]

/-- Left inverse identity $S^{-1}(S(p)) = p$ on $\Omega$. -/
@[simp] theorem complexSphereToOmega_omegaToComplexSphere (p : OmegaDomain) :
    complexSphereToOmega (omegaToComplexSphere p) = p := by
  apply OmegaDomain.ext; have hm : (p.fst, p.snd) ∈ omegaSet := p.mem_omegaSet
  rw [show p = OmegaDomain.mk (p.fst, p.snd) hm from OmegaDomain.ext rfl]
  generalize p.fst = a at hm ⊢; generalize p.snd = b at hm ⊢
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · rw [complexSphereToOmega_of_eq_one_pos (by simp) (by simp)]; simp
  · rename_i w; have hw : w ≠ 0 := mem_omegaSet_infty_coe_iff.mp hm
    rw [complexSphereToOmega_of_eq_one_neg (by simp [omegaToComplexSphereCoords_infty_coe w hw])
      (by simp [omegaToComplexSphereCoords_infty_coe w hw])]
    simp [omegaToComplexSphereCoords_infty_coe w hw, invOnePoint_coe (inv_ne_zero hw)]
  · rename_i z; have hz : z ≠ 0 := mem_omegaSet_coe_infty_iff.mp hm
    rw [complexSphereToOmega_of_eq_one_pos (by simp [omegaToComplexSphereCoords_coe_infty z hz])
      (by simp [omegaToComplexSphereCoords_coe_infty z hz])]
    simp [omegaToComplexSphereCoords_coe_infty z hz, invOnePoint_coe (inv_ne_zero hz)]
  · rename_i z w; have hzw : z * w ≠ 1 := mem_omegaSet_coe_coe_iff.mp hm
    have hden : 1 - z * w ≠ 0 := sub_ne_zero.mpr hzw.symm
    rw [show OmegaDomain.mk ((z : OnePoint ℂ), (w : OnePoint ℂ)) hm = coeProdOmega z w hzw from
      OmegaDomain.ext rfl]
    have h3 : (omegaToComplexSphere (coeProdOmega z w hzw) : Fin 3 → ℂ) 2 ≠ 1 := by
      simp only [coe_omegaToComplexSphere, omegaToComplexSphereCoords_coeProdOmega]
      intro h1; have h0 : (-2 : ℂ) = 0 := by linear_combination (div_eq_one_iff_eq hden).mp h1
      norm_num at h0
    rw [complexSphereToOmega_of_ne_one h3, val_coeProdOmega, val_coeProdOmega]
    simp only [coe_omegaToComplexSphere, omegaToComplexSphereCoords_coeProdOmega]
    have h1m : 1 - (-(1 + z * w) / (1 - z * w)) ≠ 0 := fun h0 ↦ h3 <| by
      simpa [coe_omegaToComplexSphere, omegaToComplexSphereCoords_coeProdOmega] using
        (sub_eq_zero.mp h0).symm
    congr 1 <;> congr 1 <;> (dsimp; field_simp [hden, h1m]; ring_nf; rw [Complex.I_sq]; ring)

/-- Right inverse identity $S(S^{-1}(\mathbf{z})) = \mathbf{z}$ on $\mathbb{S}_{\mathbb{C}}^2$. -/
@[simp] theorem omegaToComplexSphere_complexSphereToOmega (z : ComplexTwoSphere) :
    omegaToComplexSphere (complexSphereToOmega z) = z := by
  apply ComplexTwoSphere.ext; rw [coe_omegaToComplexSphere]
  by_cases hz3 : (z : Fin 3 → ℂ) 2 = 1
  · rcases complexSphere_eq_one_dichotomy hz3 with hpos | hneg
    · have hp := complexSphereToOmega_of_eq_one_pos hz3 hpos
      rw [omegaToComplexSphereCoords_of_snd_eq_infty (congrArg Prod.snd hp),
        show (complexSphereToOmega z).fst = invOnePoint (((z : Fin 3 → ℂ) 0 : ℂ) : OnePoint ℂ)
          from congrArg Prod.fst hp, invChart_invOnePoint_coe]
      ext i; fin_cases i <;> simp [hpos, hz3]
    · have hp := complexSphereToOmega_of_eq_one_neg hz3 hneg
      rw [omegaToComplexSphereCoords_of_fst_eq_infty (congrArg Prod.fst hp),
        show (complexSphereToOmega z).snd =
          invOnePoint ((-((z : Fin 3 → ℂ) 0) : ℂ) : OnePoint ℂ) from congrArg Prod.snd hp,
        invChart_invOnePoint_coe]
      ext i; fin_cases i <;> solve | simp [hz3] | (dsimp; rw [hneg]; ring)
  · rw [complexSphereToOmega_of_ne_one hz3, omegaToComplexSphereCoords_coeProdOmega]
    have h1m : 1 - (z : Fin 3 → ℂ) 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz3)
    let a := ((z : Fin 3 → ℂ) 0 + Complex.I * (z : Fin 3 → ℂ) 1) / (1 - (z : Fin 3 → ℂ) 2)
    let b := -((z : Fin 3 → ℂ) 0 - Complex.I * (z : Fin 3 → ℂ) 1) / (1 - (z : Fin 3 → ℂ) 2)
    have hab : a * b = -(1 + (z : Fin 3 → ℂ) 2) / (1 - (z : Fin 3 → ℂ) 2) := by
      dsimp only [a, b]; rw [div_mul_div_comm, mul_neg, complexSphere_factor z]; field_simp [h1m]
    change ![(a - b) / (1 - a * b), -Complex.I * (a + b) / (1 - a * b),
      -(1 + a * b) / (1 - a * b)] = (z : Fin 3 → ℂ)
    rw [show 1 - a * b = 2 / (1 - (z : Fin 3 → ℂ) 2) by rw [hab]; field_simp [h1m]; ring,
      show -(1 + a * b) = 2 * (z : Fin 3 → ℂ) 2 / (1 - (z : Fin 3 → ℂ) 2) by
        rw [hab]; field_simp [h1m]; ring,
      show a - b = 2 * (z : Fin 3 → ℂ) 0 / (1 - (z : Fin 3 → ℂ) 2) by
        dsimp only [a, b]; field_simp [h1m]; ring,
      show -Complex.I * (a + b) = 2 * (z : Fin 3 → ℂ) 1 / (1 - (z : Fin 3 → ℂ) 2) by
        dsimp only [a, b]; field_simp [h1m]; ring_nf; rw [Complex.I_sq]; ring]
    ext i; fin_cases i <;> dsimp <;> field_simp [h1m]

private lemma diff_coord (i : Fin 3) : Differentiable ℂ (fun w : Fin 3 → ℂ ↦ w i) :=
  differentiable_apply i
private def ambientChartPos (w : Fin 3 → ℂ) : ℂ × ℂ :=
  ((w 0 + Complex.I * w 1) / (1 - w 2), -(w 0 - Complex.I * w 1) / (1 - w 2))
private def ambientChartNeg (w : Fin 3 → ℂ) : ℂ × ℂ :=
  ((w 0 - Complex.I * w 1) / (1 + w 2), -(w 0 + Complex.I * w 1) / (1 + w 2))
private def ambientChartPosDomain : Set (Fin 3 → ℂ) :=
  {w | w 2 ≠ 1 ∧ ambientChartPos w ∈ affineOmegaSet}
private def ambientChartNegDomain : Set (Fin 3 → ℂ) :=
  {w | w 2 ≠ -1 ∧ ambientChartNeg w ∈ affineOmegaSet}
private lemma differentiableOn_ambientChartPos :
    DifferentiableOn ℂ ambientChartPos {w : Fin 3 → ℂ | w 2 ≠ 1} := by
  have hd : ∀ w : Fin 3 → ℂ, w 2 ≠ 1 →
      ((fun _ : Fin 3 → ℂ ↦ (1 : ℂ)) - fun u : Fin 3 → ℂ ↦ u 2) w ≠ 0 :=
    fun _ hw h0 ↦ hw (by dsimp at h0; linear_combination -h0)
  exact (diffOn_div ((diff_coord 0).add ((diff_coord 1).const_mul Complex.I)).differentiableOn
    ((differentiableOn_const 1).sub (diff_coord 2).differentiableOn) hd).prodMk
    (diffOn_div ((diff_coord 0).sub ((diff_coord 1).const_mul Complex.I)).neg.differentiableOn
      ((differentiableOn_const 1).sub (diff_coord 2).differentiableOn) hd)
private lemma differentiableOn_ambientChartNeg :
    DifferentiableOn ℂ ambientChartNeg {w : Fin 3 → ℂ | w 2 ≠ -1} := by
  have hd : ∀ w : Fin 3 → ℂ, w 2 ≠ -1 →
      ((fun _ : Fin 3 → ℂ ↦ (1 : ℂ)) + fun u : Fin 3 → ℂ ↦ u 2) w ≠ 0 :=
    fun _ hw h0 ↦ hw (by dsimp at h0; linear_combination h0)
  exact (diffOn_div ((diff_coord 0).sub ((diff_coord 1).const_mul Complex.I)).differentiableOn
    ((differentiableOn_const 1).add (diff_coord 2).differentiableOn) hd).prodMk
    (diffOn_div ((diff_coord 0).add ((diff_coord 1).const_mul Complex.I)).neg.differentiableOn
      ((differentiableOn_const 1).add (diff_coord 2).differentiableOn) hd)
private lemma isOpen_ambientChartPosDomain : IsOpen ambientChartPosDomain :=
  differentiableOn_ambientChartPos.continuousOn.isOpen_inter_preimage
    (isOpen_ne.preimage (continuous_apply 2)) isOpen_affineOmegaSet
private lemma isOpen_ambientChartNegDomain : IsOpen ambientChartNegDomain :=
  differentiableOn_ambientChartNeg.continuousOn.isOpen_inter_preimage
    (isOpen_ne.preimage (continuous_apply 2)) isOpen_affineOmegaSet
private lemma chart00Fun_ambientChartPos {z : ComplexTwoSphere} (hz : (z : Fin 3 → ℂ) 2 ≠ 1) :
    chart00Fun (ambientChartPos (z : Fin 3 → ℂ)) = complexSphereToOmega z := by
  rw [chart00Fun_apply (complexSphereToOmega_mul_ne_one z hz), complexSphereToOmega_of_ne_one hz]
  rfl
private lemma chart11Fun_ambientChartNeg {z : ComplexTwoSphere} (hz : (z : Fin 3 → ℂ) 2 ≠ -1) :
    chart11Fun (ambientChartNeg (z : Fin 3 → ℂ)) = complexSphereToOmega z := by
  rw [chart11Fun_apply (complexSphereToOmega_inv_mul_ne_one z hz),
    complexSphereToOmega_of_ne_neg_one hz]; rfl

/-- `complexSphereToOmega` is continuous from `ComplexTwoSphere` to `OmegaDomain`. -/
theorem continuous_complexSphereToOmega : Continuous complexSphereToOmega := by
  rw [continuous_iff_continuousAt]; intro z₀
  by_cases hz₀ : (z₀ : Fin 3 → ℂ) 2 ≠ 1
  · refine (((continuousOn_chart00Fun.continuousAt (isOpen_affineOmegaSet.mem_nhds
        (complexSphereToOmega_mul_ne_one z₀ hz₀))).comp
        (differentiableOn_ambientChartPos.continuousOn.continuousAt
          ((isOpen_ne.preimage (continuous_apply 2)).mem_nhds hz₀))).comp
        ComplexTwoSphere.continuous_val.continuousAt).congr ?_
    filter_upwards [(isOpen_ne.preimage ((continuous_apply 2).comp
      ComplexTwoSphere.continuous_val)).mem_nhds hz₀] with z hz
    exact chart00Fun_ambientChartPos hz
  · push Not at hz₀; have hneg : (z₀ : Fin 3 → ℂ) 2 ≠ -1 := by rw [hz₀]; norm_num
    refine (((continuousOn_chart11Fun.continuousAt (isOpen_affineOmegaSet.mem_nhds
        (complexSphereToOmega_inv_mul_ne_one z₀ hneg))).comp
        (differentiableOn_ambientChartNeg.continuousOn.continuousAt
          ((isOpen_ne.preimage (continuous_apply 2)).mem_nhds hneg))).comp
        ComplexTwoSphere.continuous_val.continuousAt).congr ?_
    filter_upwards [(isOpen_ne.preimage ((continuous_apply 2).comp
      ComplexTwoSphere.continuous_val)).mem_nhds hneg] with z hz
    exact chart11Fun_ambientChartNeg hz
/-- Homeomorphism $S : \Omega \simeq_t \mathbb{S}_{\mathbb{C}}^2$. -/
def omegaHomeomorphComplexSphere : OmegaDomain ≃ₜ ComplexTwoSphere where
  toFun := omegaToComplexSphere; invFun := complexSphereToOmega
  left_inv := complexSphereToOmega_omegaToComplexSphere
  right_inv := omegaToComplexSphere_complexSphereToOmega
  continuous_toFun := continuous_omegaToComplexSphere
  continuous_invFun := continuous_complexSphereToOmega
@[simp] theorem omegaHomeomorphComplexSphere_apply (p : OmegaDomain) :
    omegaHomeomorphComplexSphere p = omegaToComplexSphere p := by
  rw [omegaHomeomorphComplexSphere]; rfl
@[simp] theorem omegaHomeomorphComplexSphere_symm_apply (z : ComplexTwoSphere) :
    omegaHomeomorphComplexSphere.symm z = complexSphereToOmega z := by
  rw [omegaHomeomorphComplexSphere]; rfl
/-- `ComplexTwoSphere` is a connected topological space. -/
instance instConnectedSpaceComplexTwoSphere : ConnectedSpace ComplexTwoSphere :=
  omegaHomeomorphComplexSphere.surjective.connectedSpace omegaHomeomorphComplexSphere.continuous
/-! ### 3. Complex $2$-manifold structure, biholomorphism, and
$\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$ -/

/-- Charted space structure on `ComplexTwoSphere` over `ModelProd ℂ ℂ`, transported from
`OmegaDomain` along `omegaHomeomorphComplexSphere`. -/
@[instance_reducible]
instance instChartedSpaceComplexTwoSphere : ChartedSpace (ModelProd ℂ ℂ) ComplexTwoSphere where
  atlas := (fun c ↦ omegaHomeomorphComplexSphere.symm.toOpenPartialHomeomorph.trans c) ''
    atlas (ModelProd ℂ ℂ) OmegaDomain
  chartAt z := omegaHomeomorphComplexSphere.symm.toOpenPartialHomeomorph.trans
    (chartAt (ModelProd ℂ ℂ) (omegaHomeomorphComplexSphere.symm z))
  mem_chart_source _ := by simp [mem_chart_source]
  chart_mem_atlas _ := ⟨chartAt (ModelProd ℂ ℂ) _, chart_mem_atlas (ModelProd ℂ ℂ) _, rfl⟩
private lemma chartAt_complexTwoSphere (z : ComplexTwoSphere) :
    chartAt (ModelProd ℂ ℂ) z = omegaHomeomorphComplexSphere.symm.toOpenPartialHomeomorph.trans
      (chartAt (ModelProd ℂ ℂ) (omegaHomeomorphComplexSphere.symm z)) := rfl
private lemma mem_atlas_complexTwoSphere_iff
    {e : OpenPartialHomeomorph ComplexTwoSphere (ModelProd ℂ ℂ)} :
    e ∈ atlas (ModelProd ℂ ℂ) ComplexTwoSphere ↔ ∃ c ∈ atlas (ModelProd ℂ ℂ) OmegaDomain,
      omegaHomeomorphComplexSphere.symm.toOpenPartialHomeomorph.trans c = e := Set.mem_image _ _ _

/-- Complex-analytic $2$-manifold structure on `ComplexTwoSphere`. -/
instance instIsManifoldComplexTwoSphere : IsManifold (𝓘(ℂ).prod 𝓘(ℂ)) ω ComplexTwoSphere where
  compatible := by
    intro e₁ e₂ he₁ he₂
    obtain ⟨c₁, hc₁, rfl⟩ := mem_atlas_complexTwoSphere_iff.mp he₁
    obtain ⟨c₂, hc₂, rfl⟩ := mem_atlas_complexTwoSphere_iff.mp he₂
    refine (contDiffGroupoid ω (𝓘(ℂ).prod 𝓘(ℂ))).mem_of_eqOnSource
      (StructureGroupoid.compatible (contDiffGroupoid ω (𝓘(ℂ).prod 𝓘(ℂ))) hc₁ hc₂)
      ⟨by ext u; simp, fun _ _ ↦ by simp⟩

/-- `omegaToComplexSphere` is complex-analytic (`ω`) as a map of complex $2$-manifolds. -/
theorem contMDiff_omegaToComplexSphere :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω omegaToComplexSphere := by
  intro p; let c := chartAt (ModelProd ℂ ℂ) p
  let ψ := omegaHomeomorphComplexSphere.symm.toOpenPartialHomeomorph.trans c
  have hψ_max := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ).prod 𝓘(ℂ)) (n := ω)
    (mem_atlas_complexTwoSphere_iff.mpr ⟨c, chart_mem_atlas (ModelProd ℂ ℂ) p, rfl⟩)
  have hc_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ).prod 𝓘(ℂ)) (n := ω) p
  have hp_src : p ∈ c.source := mem_chart_source (ModelProd ℂ ℂ) p
  have hcp_tgt : c p ∈ ψ.target := by
    change c p ∈ (omegaHomeomorphComplexSphere.symm.toOpenPartialHomeomorph.trans c).target
    rw [OpenPartialHomeomorph.trans_target]; exact ⟨c.mapsTo hp_src, by simp⟩
  refine ((contMDiffAt_symm_of_mem_maximalAtlas hψ_max hcp_tgt).comp p
    (contMDiffAt_of_mem_maximalAtlas hc_max hp_src)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hp_src] with q hq
  change omegaToComplexSphere q =
    (omegaHomeomorphComplexSphere.symm.toOpenPartialHomeomorph.trans c).symm (c q)
  rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, c.left_inv hq]; simp

/-- `complexSphereToOmega` is complex-analytic (`ω`) as a map of complex $2$-manifolds. -/
theorem contMDiff_complexSphereToOmega :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω complexSphereToOmega := by
  intro z; let p := omegaHomeomorphComplexSphere.symm z; let c := chartAt (ModelProd ℂ ℂ) p
  have hz_src : z ∈ (chartAt (ModelProd ℂ ℂ) z).source := mem_chart_source (ModelProd ℂ ℂ) z
  have htgt : (chartAt (ModelProd ℂ ℂ) z) z ∈ c.target := by
    rw [chartAt_complexTwoSphere]; exact c.mapsTo (mem_chart_source (ModelProd ℂ ℂ) p)
  refine ((contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ).prod 𝓘(ℂ)) (n := ω) p) htgt).comp z
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ).prod 𝓘(ℂ))
        (n := ω) z) hz_src)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (ModelProd ℂ ℂ) z).open_source.mem_nhds hz_src] with w hw
  rw [chartAt_complexTwoSphere, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff,
    Set.mem_preimage] at hw
  change complexSphereToOmega w = c.symm ((chartAt (ModelProd ℂ ℂ) z) w)
  rw [chartAt_complexTwoSphere, OpenPartialHomeomorph.trans_apply, c.left_inv hw.2]; rfl

/-- The complex-analytic biholomorphism $S : \Omega \simeq_\omega \mathbb{S}_{\mathbb{C}}^2$. -/
def omegaBiholomorphComplexSphere :
    OmegaDomain ≃ₘ^ω⟮𝓘(ℂ).prod 𝓘(ℂ), 𝓘(ℂ).prod 𝓘(ℂ)⟯ ComplexTwoSphere where
  toFun := omegaToComplexSphere; invFun := complexSphereToOmega
  left_inv := complexSphereToOmega_omegaToComplexSphere
  right_inv := omegaToComplexSphere_complexSphereToOmega
  contMDiff_toFun := contMDiff_omegaToComplexSphere
  contMDiff_invFun := contMDiff_complexSphereToOmega
@[simp] theorem omegaBiholomorphComplexSphere_apply (p : OmegaDomain) :
    omegaBiholomorphComplexSphere p = omegaToComplexSphere p := by
  rw [omegaBiholomorphComplexSphere]; rfl
@[simp] theorem omegaBiholomorphComplexSphere_symm_apply (z : ComplexTwoSphere) :
    omegaBiholomorphComplexSphere.symm z = complexSphereToOmega z := by
  rw [omegaBiholomorphComplexSphere]; rfl

/-- The ambient inclusion $\mathbb{S}_{\mathbb{C}}^2 \hookrightarrow \mathbb{C}^3$ is
complex-analytic (`ω`). -/
theorem contMDiff_coe_complexTwoSphere :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 3 → ℂ) ω ((↑) : ComplexTwoSphere → Fin 3 → ℂ) := by
  have heq : ((↑) : ComplexTwoSphere → Fin 3 → ℂ) =
      omegaToComplexSphereCoords ∘ complexSphereToOmega := by
    ext z i
    rw [Function.comp_apply, ← coe_omegaToComplexSphere, omegaToComplexSphere_complexSphereToOmega]
  rw [heq]; exact contMDiff_omegaToComplexSphereCoords.comp contMDiff_complexSphereToOmega

/-- Holomorphicity of `Q : ComplexTwoSphere → ℂ` on $\mathbb{S}_{\mathbb{C}}^2$. -/
def IsHolomorphicSphere (Q : ComplexTwoSphere → ℂ) : Prop :=
  MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) Q
theorem isHolomorphicSphere_def (Q : ComplexTwoSphere → ℂ) :
    IsHolomorphicSphere Q ↔ MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) Q := Iff.rfl
private lemma omega_order_ne_zero : (ω : ℕ∞ω) ≠ 0 := by simp
theorem isHolomorphicSphere_iff_contMDiff {Q : ComplexTwoSphere → ℂ} :
    IsHolomorphicSphere Q ↔ ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω Q := by
  rw [isHolomorphicSphere_def]
  exact (TauCeti.contMDiff_iff_mdifferentiable (I := 𝓘(ℂ).prod 𝓘(ℂ)) (I' := 𝓘(ℂ))
    (M := ComplexTwoSphere) (M' := ℂ) (f := Q) omega_order_ne_zero).symm
theorem IsHolomorphicSphere.continuous {Q : ComplexTwoSphere → ℂ} (hQ : IsHolomorphicSphere Q) :
    Continuous Q := by rw [isHolomorphicSphere_def] at hQ; exact hQ.continuous
@[simp] theorem isHolomorphicOmega_comp_omegaToComplexSphere_iff {Q : ComplexTwoSphere → ℂ} :
    IsHolomorphicOmega (Q ∘ omegaToComplexSphere) ↔ IsHolomorphicSphere Q := by
  rw [isHolomorphicOmega_iff_contMDiff, isHolomorphicSphere_iff_contMDiff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp contMDiff_omegaToComplexSphere⟩
  have heq : Q = (Q ∘ omegaToComplexSphere) ∘ complexSphereToOmega := by ext z; simp
  rw [heq]; exact h.comp contMDiff_complexSphereToOmega
@[simp] theorem isHolomorphicSphere_comp_complexSphereToOmega_iff {F : OmegaDomain → ℂ} :
    IsHolomorphicSphere (F ∘ complexSphereToOmega) ↔ IsHolomorphicOmega F := by
  rw [← isHolomorphicOmega_comp_omegaToComplexSphere_iff]
  have heq : (F ∘ complexSphereToOmega) ∘ omegaToComplexSphere = F := by ext p; simp
  rw [heq]

/-- Ambient holomorphic functions on neighborhoods of `complexTwoSphereSet` restrict to
holomorphic functions on `ComplexTwoSphere`. -/
theorem isHolomorphicSphere_of_differentiableOn {H : (Fin 3 → ℂ) → ℂ} {U : Set (Fin 3 → ℂ)}
    (hU : IsOpen U) (hsub : complexTwoSphereSet ⊆ U) (hH : DifferentiableOn ℂ H U) :
    IsHolomorphicSphere (fun z : ComplexTwoSphere ↦ H z) := fun z ↦
  (mdifferentiableAt_iff_differentiableAt.mpr
    (hH.differentiableAt (hU.mem_nhds (hsub z.mem_complexTwoSphereSet)))).comp z
    (contMDiff_coe_complexTwoSphere.mdifferentiable omega_order_ne_zero z)

/-- Intrinsic $\mathbb{C}^3$-submanifold characterization of holomorphicity on
$\mathbb{S}_{\mathbb{C}}^2$. -/
theorem isHolomorphicSphere_iff_locally_extendable {Q : ComplexTwoSphere → ℂ} :
    IsHolomorphicSphere Q ↔
      ∀ z₀ : ComplexTwoSphere, ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧ (z₀ : Fin 3 → ℂ) ∈ U ∧
        ∃ H : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ H U ∧
          ∀ z : ComplexTwoSphere, (z : Fin 3 → ℂ) ∈ U → Q z = H z := by
  refine ⟨fun hQ z₀ ↦ ?_, fun hloc ↦ ?_⟩
  · have hF := isHolomorphicOmega_comp_omegaToComplexSphere_iff.mpr hQ
    by_cases hz₀ : (z₀ : Fin 3 → ℂ) 2 ≠ 1
    · refine ⟨ambientChartPosDomain, isOpen_ambientChartPosDomain,
        ⟨hz₀, complexSphereToOmega_mul_ne_one z₀ hz₀⟩,
        (Q ∘ omegaToComplexSphere) ∘ chart00Fun ∘ ambientChartPos,
        hF.differentiableOn_chart00.comp
          (differentiableOn_ambientChartPos.mono fun _ hw ↦ hw.1) (fun _ hw ↦ hw.2),
        fun z hz ↦ by simp only [Function.comp_apply, chart00Fun_ambientChartPos hz.1,
          omegaToComplexSphere_complexSphereToOmega]⟩
    · push Not at hz₀; have hneg : (z₀ : Fin 3 → ℂ) 2 ≠ -1 := by rw [hz₀]; norm_num
      refine ⟨ambientChartNegDomain, isOpen_ambientChartNegDomain,
        ⟨hneg, complexSphereToOmega_inv_mul_ne_one z₀ hneg⟩,
        (Q ∘ omegaToComplexSphere) ∘ chart11Fun ∘ ambientChartNeg,
        hF.differentiableOn_chart11.comp
          (differentiableOn_ambientChartNeg.mono fun _ hw ↦ hw.1) (fun _ hw ↦ hw.2),
        fun z hz ↦ by simp only [Function.comp_apply, chart11Fun_ambientChartNeg hz.1,
          omegaToComplexSphere_complexSphereToOmega]⟩
  · rw [isHolomorphicSphere_def]; intro z₀; obtain ⟨U, hUo, hz₀U, H, hH, heq⟩ := hloc z₀
    have hHz : MDifferentiableAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ) H (z₀ : Fin 3 → ℂ) :=
      mdifferentiableAt_iff_differentiableAt.mpr (hH.differentiableAt (hUo.mem_nhds hz₀U))
    refine (hHz.comp z₀ (contMDiff_coe_complexTwoSphere.mdifferentiable
      omega_order_ne_zero z₀)).congr_of_eventuallyEq ?_
    filter_upwards [(hUo.preimage ComplexTwoSphere.continuous_val).mem_nhds hz₀U] with z hz
    exact heq z hz

/-- The $\mathbb{C}$-subalgebra $\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$ of holomorphic functions
on $\mathbb{S}_{\mathbb{C}}^2$ inside `C(ComplexTwoSphere, ℂ)`. -/
def holomorphicFunctionsSphere : Subalgebra ℂ C(ComplexTwoSphere, ℂ) where
  carrier := {Q : C(ComplexTwoSphere, ℂ) | IsHolomorphicSphere Q}
  mul_mem' hQ hR := fun z ↦ (hQ z).mul (hR z); one_mem' := mdifferentiable_const
  add_mem' hQ hR := fun z ↦ (hQ z).add (hR z); zero_mem' := mdifferentiable_const
  algebraMap_mem' _ := mdifferentiable_const
@[simp] theorem mem_holomorphicFunctionsSphere_iff {Q : C(ComplexTwoSphere, ℂ)} :
    Q ∈ holomorphicFunctionsSphere ↔ IsHolomorphicSphere Q := Iff.rfl
/-- Construct an element of `holomorphicFunctionsSphere` from `hQ : IsHolomorphicSphere Q`. -/
def mkHolomorphicSphere {Q : ComplexTwoSphere → ℂ} (hQ : IsHolomorphicSphere Q) :
    holomorphicFunctionsSphere :=
  ⟨⟨Q, IsHolomorphicSphere.continuous hQ⟩, mem_holomorphicFunctionsSphere_iff.mpr hQ⟩
@[simp] theorem coe_mkHolomorphicSphere {Q : ComplexTwoSphere → ℂ} (hQ : IsHolomorphicSphere Q)
    (z : ComplexTwoSphere) : ((mkHolomorphicSphere hQ : C(ComplexTwoSphere, ℂ)) z) = Q z := by
  rw [mkHolomorphicSphere]; rfl

/-- `C(ComplexTwoSphere, ℂ)` with the compact-open topology is a Fr\'echet space over `ℂ`. -/
instance instIsFrechetSpaceContinuousMapSphere : IsFrechetSpace ℂ C(ComplexTwoSphere, ℂ) :=
  IsFrechetSpace.mk inferInstance inferInstance
    (UniformSpace.firstCountableTopology C(ComplexTwoSphere, ℂ)) inferInstance inferInstance
private def omegaToSphereCM : C(OmegaDomain, ComplexTwoSphere) :=
  ⟨omegaToComplexSphere, continuous_omegaToComplexSphere⟩
private def sphereToOmegaCM : C(ComplexTwoSphere, OmegaDomain) :=
  ⟨complexSphereToOmega, continuous_complexSphereToOmega⟩

/-- `holomorphicFunctionsSphere` is closed in `C(ComplexTwoSphere, ℂ)`. -/
theorem isClosed_holomorphicFunctionsSphere :
    IsClosed (holomorphicFunctionsSphere : Set C(ComplexTwoSphere, ℂ)) := by
  let pull := ContinuousMap.compCLM ℂ ℂ omegaToSphereCM
  have heq : (holomorphicFunctionsSphere : Set C(ComplexTwoSphere, ℂ)) =
      pull ⁻¹' (holomorphicFunctionsOmega : Set C(OmegaDomain, ℂ)) := by
    ext Q; simp only [SetLike.mem_coe, Set.mem_preimage, mem_holomorphicFunctionsSphere_iff,
      mem_holomorphicFunctionsOmega_iff]
    exact isHolomorphicOmega_comp_omegaToComplexSphere_iff.symm
  rw [heq]; exact isClosed_holomorphicFunctionsOmega.preimage pull.continuous

/-- `holomorphicFunctionsSphere` is a Fr\'echet space over `ℂ` in the compact-open topology. -/
instance instIsFrechetSpaceHolomorphicSphere : IsFrechetSpace ℂ holomorphicFunctionsSphere :=
  IsFrechetSpace.submodule_of_isClosed (S := holomorphicFunctionsSphere.toSubmodule)
    isClosed_holomorphicFunctionsSphere

/-- Pullback/pushforward $\mathbb{C}$-algebra isomorphism
$\mathcal{H}(\Omega) \simeq_{\mathbb{C}} \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$. -/
def holomorphicOmegaAlgEquivSphere :
    holomorphicFunctionsOmega ≃ₐ[ℂ] holomorphicFunctionsSphere where
  toFun F := ⟨(F : C(OmegaDomain, ℂ)).comp sphereToOmegaCM, mem_holomorphicFunctionsSphere_iff.mpr
    (isHolomorphicSphere_comp_complexSphereToOmega_iff.mpr
      (mem_holomorphicFunctionsOmega_iff.mp F.2))⟩
  invFun Q := ⟨(Q : C(ComplexTwoSphere, ℂ)).comp omegaToSphereCM,
    mem_holomorphicFunctionsOmega_iff.mpr (isHolomorphicOmega_comp_omegaToComplexSphere_iff.mpr
      (mem_holomorphicFunctionsSphere_iff.mp Q.2))⟩
  left_inv _ := by ext p; simp [sphereToOmegaCM, omegaToSphereCM]
  right_inv _ := by ext z; simp [sphereToOmegaCM, omegaToSphereCM]
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl
@[simp] theorem holomorphicOmegaAlgEquivSphere_apply (F : holomorphicFunctionsOmega)
    (z : ComplexTwoSphere) :
    ((holomorphicOmegaAlgEquivSphere F : holomorphicFunctionsSphere) : C(ComplexTwoSphere, ℂ)) z =
      (F : C(OmegaDomain, ℂ)) (complexSphereToOmega z) := by
  rw [holomorphicOmegaAlgEquivSphere]; rfl
@[simp] theorem holomorphicOmegaAlgEquivSphere_symm_apply (Q : holomorphicFunctionsSphere)
    (p : OmegaDomain) :
    ((holomorphicOmegaAlgEquivSphere.symm Q : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
      (Q : C(ComplexTwoSphere, ℂ)) (omegaToComplexSphere p) := by
  rw [holomorphicOmegaAlgEquivSphere]; rfl

/-- Continuous linear equivalence (Fr\'echet isomorphism)
$\mathcal{H}(\Omega) \simeq_L \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$. -/
def holomorphicOmegaEquivSphere : holomorphicFunctionsOmega ≃L[ℂ] holomorphicFunctionsSphere where
  toLinearEquiv := holomorphicOmegaAlgEquivSphere.toLinearEquiv
  continuous_toFun := continuous_induced_rng.mpr
    ((ContinuousMap.compCLM ℂ ℂ sphereToOmegaCM).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr
    ((ContinuousMap.compCLM ℂ ℂ omegaToSphereCM).continuous.comp continuous_subtype_val)
@[simp] theorem holomorphicOmegaEquivSphere_apply (F : holomorphicFunctionsOmega)
    (z : ComplexTwoSphere) :
    ((holomorphicOmegaEquivSphere F : holomorphicFunctionsSphere) : C(ComplexTwoSphere, ℂ)) z =
      (F : C(OmegaDomain, ℂ)) (complexSphereToOmega z) := by rw [holomorphicOmegaEquivSphere]; rfl
@[simp] theorem holomorphicOmegaEquivSphere_symm_apply (Q : holomorphicFunctionsSphere)
    (p : OmegaDomain) :
    ((holomorphicOmegaEquivSphere.symm Q : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
      (Q : C(ComplexTwoSphere, ℂ)) (omegaToComplexSphere p) := by
  rw [holomorphicOmegaEquivSphere]; rfl

/-! ### 4. Real sphere $\mathbb{S}_{\mathbb{R}}^2$, normalized area measure, and hyperboloid -/

/-- Canonical Euclidean unit two-sphere $\mathbb{S}_{\mathbb{R}}^2 \subset \mathbb{R}^3$. -/
abbrev RealTwoSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- Dimension witness `finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1`. -/
theorem fact_finrank_euclideanSpace_three :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
attribute [scoped instance] fact_finrank_euclideanSpace_three

private lemma realTwoSphere_sum_sq (x : RealTwoSphere) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
  rw [mem_sphere_zero_iff_norm.mp x.2, one_pow, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

/-- Canonical inclusion $\mathbb{S}_{\mathbb{R}}^2 \hookrightarrow \mathbb{S}_{\mathbb{C}}^2$. -/
def realToComplexSphere (x : RealTwoSphere) : ComplexTwoSphere :=
  ComplexTwoSphere.mk (fun i ↦ (((x : EuclideanSpace ℝ (Fin 3)) i : ℝ) : ℂ)) (by
    rw [mem_complexTwoSphereSet_iff]; exact_mod_cast realTwoSphere_sum_sq x)
theorem realToComplexSphere_def (x : RealTwoSphere) : (realToComplexSphere x : Fin 3 → ℂ) =
    fun i ↦ (((x : EuclideanSpace ℝ (Fin 3)) i : ℝ) : ℂ) := by
  rw [realToComplexSphere, ComplexTwoSphere.val_mk]
@[simp] theorem coe_realToComplexSphere_apply (x : RealTwoSphere) (i : Fin 3) :
    (realToComplexSphere x : Fin 3 → ℂ) i = (((x : EuclideanSpace ℝ (Fin 3)) i : ℝ) : ℂ) := by
  rw [realToComplexSphere_def]
theorem realToComplexSphere_injective : Function.Injective realToComplexSphere := fun _ _ h ↦ by
  ext i
  exact Complex.ofReal_injective (by simpa using congrFun (congrArg ComplexTwoSphere.val h) i)
theorem continuous_realToComplexSphere : Continuous realToComplexSphere := by
  have heq : realToComplexSphere = fun x : RealTwoSphere ↦
      (⟨fun i ↦ (((x : EuclideanSpace ℝ (Fin 3)) i : ℝ) : ℂ),
        by rw [mem_complexTwoSphereSet_iff]; exact_mod_cast realTwoSphere_sum_sq x⟩ :
        {z : Fin 3 → ℂ // z ∈ complexTwoSphereSet}) := by
    ext x i; rw [coe_realToComplexSphere_apply]; rfl
  rw [heq]; exact (continuous_pi fun i ↦ Complex.continuous_ofReal.comp ((continuous_apply i).comp
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))).subtype_mk _
theorem isClosedEmbedding_realToComplexSphere : Topology.IsClosedEmbedding realToComplexSphere :=
  continuous_realToComplexSphere.isClosedEmbedding realToComplexSphere_injective

/-- North pole `(0, 0, 1)` on `RealTwoSphere`. -/
def sphereNorthPole : RealTwoSphere :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, ← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg _)]
    congr 1; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num⟩
@[simp] theorem coe_sphereNorthPole :
    (sphereNorthPole : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 1] := by
  rw [sphereNorthPole]
private lemma mem_northPole_orth_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ (ℝ ∙ (sphereNorthPole : EuclideanSpace ℝ (Fin 3)))ᗮ ↔ y 2 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]

/-- Real-linear isometry `ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (0, 0, 1))ᗮ` sending `a + i b` to `(a, b, 0)`. -/
def sphereEquatorIso : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (sphereNorthPole : EuclideanSpace ℝ (Fin 3)))ᗮ where
  toFun z := ⟨WithLp.toLp 2 ![z.re, z.im, 0], mem_northPole_orth_iff.mpr rfl⟩
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun y := ⟨y.1 0, y.1 1⟩; left_inv _ := Complex.ext rfl rfl
  right_inv y := by
    have hy2 : y.1 2 = 0 := mem_northPole_orth_iff.mp y.2; ext i; fin_cases i <;> simp [hy2]
  norm_map' z := by
    change ‖(WithLp.toLp 2 ![z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3))‖ = ‖z‖
    have hsq : ‖(WithLp.toLp 2 ![z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]; simp [Real.norm_eq_abs, sq]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z), hsq]
@[simp] theorem coe_sphereEquatorIso_apply (z : ℂ) :
    ((sphereEquatorIso z : (ℝ ∙ (sphereNorthPole : EuclideanSpace ℝ (Fin 3)))ᗮ) :
      EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![z.re, z.im, 0] := by rw [sphereEquatorIso]; rfl

/-- Explicit stereographic projection formula $\mathbb{S}_{\mathbb{R}}^2 \to
\widehat{\mathbb{C}}$. -/
def sphereStereoFun (x : RealTwoSphere) : OnePoint ℂ := by
  classical
  exact if (x : EuclideanSpace ℝ (Fin 3)) 2 = 1 then (∞ : OnePoint ℂ)
  else (((((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
      Complex.I * ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ)) /
    (1 - ((x : EuclideanSpace ℝ (Fin 3)) 2 : ℂ)) : ℂ) : OnePoint ℂ)

private lemma realTwoSphere_eq_northPole_iff {x : RealTwoSphere} :
    (x : EuclideanSpace ℝ (Fin 3)) 2 = 1 ↔ x = sphereNorthPole := by
  refine ⟨fun h2 ↦ ?_, fun hx ↦ by rw [hx, coe_sphereNorthPole]; rfl⟩
  have hsq := realTwoSphere_sum_sq x; rw [h2, one_pow] at hsq
  have h0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)]
  have h1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
    nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
  ext i; fin_cases i <;> simp [h0, h1, h2]
private lemma diffeomorphSphere_coe_coords (z : ℂ) :
    (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso (z : OnePoint ℂ) :
      EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![2 * z.re / (1 + ‖z‖ ^ 2),
        2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)] := by
  rw [OnePoint.coe_diffeomorphSphere_coe, coe_sphereEquatorIso_apply, coe_sphereNorthPole]
  ext i; fin_cases i <;> simp [div_eq_inv_mul]
private lemma sphereStereoFun_diffeomorphSphere (z : OnePoint ℂ) :
    sphereStereoFun (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso z) = z := by
  classical induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.diffeomorphSphere_infty sphereNorthPole sphereEquatorIso, sphereStereoFun,
      ite_eq_left_iff.mpr fun h ↦ absurd (realTwoSphere_eq_northPole_iff.mpr rfl) h]
  | coe z =>
    have hden : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hdenC : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden
    have h2ne : (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso (z : OnePoint ℂ) :
        EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
      rw [diffeomorphSphere_coe_coords]; change (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ≠ 1
      intro h1; linarith [(div_eq_one_iff_eq hden).mp h1]
    rw [sphereStereoFun, ite_eq_right_iff.mpr fun h ↦ absurd h h2ne, diffeomorphSphere_coe_coords]
    congr 1; dsimp; push_cast
    rw [show (1 : ℂ) - ((‖z‖ : ℂ) ^ 2 - 1) / (1 + (‖z‖ : ℂ) ^ 2) = 2 / (1 + (‖z‖ : ℂ) ^ 2) by
      field_simp [hdenC]; ring]
    field_simp [hdenC]; rw [mul_comm Complex.I, Complex.re_add_im]

theorem sphereStereoFun_eq_diffeomorphSphere_symm (x : RealTwoSphere) :
    sphereStereoFun x = (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso).symm x := by
  have hx := sphereStereoFun_diffeomorphSphere
    ((OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso).symm x)
  rwa [Diffeomorph.apply_symm_apply] at hx

/-- Standard stereographic projection $\mathbb{S}_{\mathbb{R}}^2 \simeq_\omega
\widehat{\mathbb{C}}$. -/
def sphereStereo : RealTwoSphere ≃ₘ^ω⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ OnePoint ℂ where
  toFun := sphereStereoFun; invFun := OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso
  left_inv x := by
    rw [sphereStereoFun_eq_diffeomorphSphere_symm]
    exact (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso).apply_symm_apply x
  right_inv := sphereStereoFun_diffeomorphSphere
  contMDiff_toFun := show ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ω sphereStereoFun from
    funext sphereStereoFun_eq_diffeomorphSphere_symm ▸
      (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso).symm.contMDiff
  contMDiff_invFun := (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso).contMDiff
theorem sphereStereo_apply (x : RealTwoSphere) :
    sphereStereo x = sphereStereoFun x := by rw [sphereStereo]; rfl
theorem sphereStereo_eq_diffeomorphSphere_symm :
    sphereStereo = (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso).symm :=
  Diffeomorph.ext fun x ↦ by rw [sphereStereo_apply, sphereStereoFun_eq_diffeomorphSphere_symm]
@[simp] theorem sphereStereo_symm_eq_diffeomorphSphere :
    sphereStereo.symm = OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso := by
  rw [sphereStereo]; exact Diffeomorph.ext fun _ ↦ rfl
@[simp] theorem sphereStereo_northPole : sphereStereo sphereNorthPole = (∞ : OnePoint ℂ) := by
  rw [sphereStereo_eq_diffeomorphSphere_symm, OnePoint.diffeomorphSphere_symm_self]
theorem sphereStereo_of_ne_one {x : RealTwoSphere} (hx : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) :
    sphereStereo x = (((((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        Complex.I * ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ)) /
      (1 - ((x : EuclideanSpace ℝ (Fin 3)) 2 : ℂ)) : ℂ) : OnePoint ℂ) := by
  classical rw [sphereStereo_apply, sphereStereoFun, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- $S(\ell_{\widehat{\mathbb{C}}}(z)) =
\mathrm{realToComplexSphere}(\mathrm{sphereStereo}^{-1}(z))$. -/
@[simp] theorem omegaToComplexSphere_ellHatC (z : OnePoint ℂ) :
    omegaToComplexSphere (ellHatC z) = realToComplexSphere (sphereStereo.symm z) := by
  apply ComplexTwoSphere.ext; rw [sphereStereo_symm_eq_diffeomorphSphere]
  induction z using OnePoint.rec with
  | infty =>
    rw [show ellHatC (∞ : OnePoint ℂ) = OmegaDomain.mk (∞, ∞) infty_infty_mem_omegaSet from rfl,
      coe_omegaToComplexSphere, omegaToComplexSphereCoords_infty_infty,
      OnePoint.diffeomorphSphere_infty sphereNorthPole sphereEquatorIso]
    ext i; fin_cases i <;> simp
  | coe z =>
    have hzw : z * (-conj z) ≠ 1 :=
      mem_omegaSet_coe_coe_iff.mp (ellHatC (z : OnePoint ℂ)).mem_omegaSet
    have hnorm : z * conj z = (‖z‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [show ellHatC (z : OnePoint ℂ) = coeProdOmega z (-conj z) hzw from rfl,
      coe_omegaToComplexSphere, omegaToComplexSphereCoords_coeProdOmega,
      show 1 - z * (-conj z) = 1 + (‖z‖ : ℂ) ^ 2 by linear_combination hnorm,
      show z - (-conj z) = 2 * (z.re : ℂ) by simpa using Complex.add_conj z,
      show -Complex.I * (z + (-conj z)) = 2 * (z.im : ℂ) by
        rw [← sub_eq_add_neg, show z - conj z = 2 * (z.im : ℂ) * Complex.I by
          simpa using Complex.sub_conj z]
        ring_nf; rw [Complex.I_sq]; ring,
      show -(1 + z * (-conj z)) = (‖z‖ : ℂ) ^ 2 - 1 by linear_combination hnorm]
    ext i; rw [coe_realToComplexSphere_apply, diffeomorphSphere_coe_coords]
    fin_cases i <;> dsimp <;> push_cast <;> rfl

/-- $S^{-1}$ restricts on $\mathbb{S}_{\mathbb{R}}^2$ to $\ell_{\widehat{\mathbb{C}}} \circ
\mathrm{sphereStereo}$. -/
@[simp] theorem complexSphereToOmega_realToComplexSphere (x : RealTwoSphere) :
    complexSphereToOmega (realToComplexSphere x) = ellHatC (sphereStereo x) := by
  apply omegaHomeomorphComplexSphere.injective
  simp only [omegaHomeomorphComplexSphere_apply, omegaToComplexSphere_complexSphereToOmega,
    omegaToComplexSphere_ellHatC, Diffeomorph.symm_apply_apply]
theorem complexSphereToOmega_realToComplexSphere_mem_rotDiagonal (x : RealTwoSphere) :
    complexSphereToOmega (realToComplexSphere x) ∈ rotDiagonal := by
  rw [complexSphereToOmega_realToComplexSphere, ← range_ellHatC]; exact ⟨sphereStereo x, rfl⟩
/-- $S(\mathrm{L}_{\widehat{\mathbb{C}}}) = \mathbb{S}_{\mathbb{R}}^2$ inside
$\mathbb{S}_{\mathbb{C}}^2$. -/
@[simp] theorem image_omegaToComplexSphere_rotDiagonal :
    omegaToComplexSphere '' rotDiagonal = Set.range realToComplexSphere := by
  rw [← range_ellHatC, ← Set.range_comp]; ext z
  simp only [Set.mem_range, Function.comp_apply, omegaToComplexSphere_ellHatC]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨sphereStereo.symm w, hw⟩,
    fun ⟨x, hx⟩ ↦ ⟨sphereStereo x, by rw [Diffeomorph.symm_apply_apply, hx]⟩⟩
/-- $S^{-1}(\mathbb{S}_{\mathbb{R}}^2) = \mathrm{L}_{\widehat{\mathbb{C}}}$ inside $\Omega$. -/
@[simp] theorem image_complexSphereToOmega_range_realToComplexSphere :
    complexSphereToOmega '' Set.range realToComplexSphere = rotDiagonal := by
  rw [← image_omegaToComplexSphere_rotDiagonal, ← Set.image_comp]; simp

private def latToRad (φ : ℝ) : ℝ := Real.cos φ / (1 - Real.sin φ)
private lemma latToRad_facts {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < Real.cos φ ∧ 0 < 1 - Real.sin φ ∧ 0 < latToRad φ := by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
  have h1s : 0 < 1 - Real.sin φ := by
    nlinarith [Real.cos_sq_add_sin_sq φ, Real.neg_one_le_sin φ, sq_pos_of_pos hcos]
  exact ⟨hcos, h1s, div_pos hcos h1s⟩
private lemma one_add_latToRad_sq {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    1 + latToRad φ ^ 2 = 2 / (1 - Real.sin φ) := by
  rw [latToRad]; field_simp [(latToRad_facts hφ).2.1.ne']
  linear_combination Real.cos_sq_add_sin_sq φ
private lemma hasDerivAt_latToRad {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt latToRad (1 / (1 - Real.sin φ)) φ := by
  have hden := (latToRad_facts hφ).2.1.ne'
  refine ((Real.hasDerivAt_cos φ).div ((Real.hasDerivAt_sin φ).const_sub 1) hden).congr_deriv ?_
  field_simp [hden]; linear_combination Real.cos_sq_add_sin_sq φ
private lemma monotoneOn_latToRad : MonotoneOn latToRad (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
  monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun _ hφ ↦ (hasDerivAt_latToRad hφ).continuousAt.continuousWithinAt)
    (fun _ hφ ↦ (hasDerivAt_latToRad (by
      simpa [interior_Ioo] using hφ)).differentiableAt.differentiableWithinAt)
    fun φ hφ ↦ by
      rw [interior_Ioo] at hφ; rw [(hasDerivAt_latToRad hφ).deriv]
      exact div_nonneg zero_le_one (latToRad_facts hφ).2.1.le
private lemma image_latToRad_Ioo : latToRad '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioi (0 : ℝ) := by
  ext r; refine ⟨fun ⟨_, hφ, hr⟩ ↦ hr ▸ (latToRad_facts hφ).2.2, fun hr ↦ ?_⟩
  rw [mem_Ioi] at hr; have hr2 : 0 < r ^ 2 + 1 := by positivity
  let s : ℝ := (r ^ 2 - 1) / (r ^ 2 + 1)
  have hs1 : -1 < s := by rw [lt_div_iff₀ hr2]; nlinarith [sq_pos_of_pos hr]
  have hs2 : s < 1 := by rw [div_lt_iff₀ hr2]; linarith
  refine ⟨Real.arcsin s, ⟨by rw [neg_div]; exact Real.neg_pi_div_two_lt_arcsin.mpr hs1,
    Real.arcsin_lt_pi_div_two.mpr hs2⟩, ?_⟩
  have hcos : Real.cos (Real.arcsin s) = 2 * r / (r ^ 2 + 1) := by
    rw [Real.cos_arcsin, show 1 - s ^ 2 = (2 * r / (r ^ 2 + 1)) ^ 2 by
      dsimp only [s]; field_simp [hr2.ne']; ring, Real.sqrt_sq (by positivity)]
  rw [latToRad, hcos, Real.sin_arcsin hs1.le hs2.le]; dsimp only [s]; field_simp [hr2.ne']; ring
private lemma sphereStereo_symm_polarCoord_latToRad {φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (θ : ℝ) :
    sphereStereo.symm ((Complex.polarCoord.symm (latToRad φ, θ) : ℂ) : OnePoint ℂ) =
      SphericalHarmonic.sphereParamSphere θ φ := by
  have hr := (latToRad_facts hφ).2.2; have h1s := (latToRad_facts hφ).2.1.ne'
  apply Subtype.ext; rw [sphereStereo_symm_eq_diffeomorphSphere, diffeomorphSphere_coe_coords,
    Complex.norm_polarCoord_symm, abs_of_pos hr,
    show (Complex.polarCoord.symm (latToRad φ, θ) : ℂ).re = latToRad φ * Real.cos θ by
      simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_im],
    show (Complex.polarCoord.symm (latToRad φ, θ) : ℂ).im = latToRad φ * Real.sin θ by
      simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_im, Complex.sin_ofReal_re],
    one_add_latToRad_sq hφ, SphericalHarmonic.coe_sphereParamSphere]
  ext i; fin_cases i
  · change 2 * (latToRad φ * Real.cos θ) / (2 / (1 - Real.sin φ)) = Real.cos φ * Real.cos θ
    rw [latToRad]; field_simp [h1s]
  · change 2 * (latToRad φ * Real.sin θ) / (2 / (1 - Real.sin φ)) = Real.cos φ * Real.sin θ
    rw [latToRad]; field_simp [h1s]
  · change (latToRad φ ^ 2 - 1) / (2 / (1 - Real.sin φ)) = Real.sin φ
    rw [show latToRad φ ^ 2 = 2 / (1 - Real.sin φ) - 1 by
      linear_combination one_add_latToRad_sq hφ]; field_simp [h1s]; ring

/-- **Stereographic integral identity on $\mathbb{S}_{\mathbb{R}}^2$**: integrating any continuous
`g : RealTwoSphere → ℂ` against `uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))` equals its
pullback integral on $\mathbb{C}$ against `OnePoint.fubiniStudyDensity`. -/
theorem integral_uniformSphereMeasure_eq_fubiniStudy {g : RealTwoSphere → ℂ} (hg : Continuous g) :
    ∫ x : RealTwoSphere, g x
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      ∫ z : ℂ, g (sphereStereo.symm (z : OnePoint ℂ)) * (OnePoint.fubiniStudyDensity z : ℂ) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hfin : IsFiniteMeasure (volume : Measure E3).toSphere :=
    ⟨by rw [SphericalHarmonic.toSphere_volume_fin_three_univ]; exact ENNReal.ofReal_lt_top⟩
  have hg_sph : Integrable g (volume : Measure E3).toSphere :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hlhs : ∫ x : RealTwoSphere, g x ∂(TauCeti.Probability.uniformSphereMeasure E3) =
      (4 * Real.pi)⁻¹ • ∫ φ in (-Real.pi / 2)..(Real.pi / 2), Real.cos φ •
        ∫ θ in (-Real.pi)..Real.pi, g (SphericalHarmonic.sphereParamSphere θ φ) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def,
      SphericalHarmonic.toSphere_volume_fin_three_univ, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), SphericalHarmonic.integral_toSphere_fin_three hg_sph]
  let F : ℂ → ℂ :=
    fun z ↦ g (sphereStereo.symm (z : OnePoint ℂ)) * (OnePoint.fubiniStudyDensity z : ℂ)
  have hF_cont : Continuous F := (hg.comp (sphereStereo.symm.continuous.comp
    OnePoint.continuous_coe)).mul (Complex.continuous_ofReal.comp
      (OnePoint.contDiff_fubiniStudyDensity (n := 1)).continuous)
  let gCM : C(RealTwoSphere, ℂ) := ⟨g, hg⟩
  have hF_int : Integrable F :=
    ((integrable_of_integral_eq_one OnePoint.integral_fubiniStudyDensity).const_mul ‖gCM‖).mono'
      hF_cont.aestronglyMeasurable <| Filter.Eventually.of_forall fun z ↦ by
        have hd := (OnePoint.fubiniStudyDensity_pos z).le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm gCM _) hd
  have hpolar_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (Complex.polarCoord.symm p))
      _root_.polarCoord.target := by
    refine ⟨(continuous_fst.smul (hF_cont.comp (Complex.equivRealProdCLM.symm.continuous.comp
      continuous_polarCoord_symm))).aestronglyMeasurable, ?_⟩
    have hcongr : ∀ p ∈ _root_.polarCoord.target, ‖p.1 • F (Complex.polarCoord.symm p)‖ₑ =
        ENNReal.ofReal p.1 • ‖F (Complex.polarCoord.symm p)‖ₑ := fun p hp ↦ by
      rw [← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hp.1, smul_eq_mul,
        ENNReal.ofReal_mul hp.1.le]
    rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun
      _root_.polarCoord.open_target.measurableSet hcongr,
      Complex.lintegral_comp_polarCoord_symm (fun z : ℂ ↦ ‖F z‖ₑ)]
    exact hF_int.2
  rw [hlhs, show (fun z : ℂ ↦ g (sphereStereo.symm (z : OnePoint ℂ)) *
      (OnePoint.fubiniStudyDensity z : ℂ)) = F from rfl, ← Complex.integral_comp_polarCoord_symm,
    _root_.polarCoord_target]
  rw [_root_.polarCoord_target, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hpolar_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hpolar_int]
  let hAng : ℝ → ℂ := fun φ ↦ ((4 * Real.pi)⁻¹ * Real.cos φ) •
    ∫ θ in (-Real.pi)..Real.pi, g (SphericalHarmonic.sphereParamSphere θ φ)
  have hrad_congr : ∀ φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2), (1 / (1 - Real.sin φ)) •
      (∫ θ in Ioo (-Real.pi) Real.pi,
        (latToRad φ) • F (Complex.polarCoord.symm (latToRad φ, θ))) = hAng φ := fun φ hφ ↦ by
    have hr := (latToRad_facts hφ).2.2; have h1s := (latToRad_facts hφ).2.1.ne'
    have hθ_eq : ∀ θ : ℝ, (latToRad φ) • F (Complex.polarCoord.symm (latToRad φ, θ)) =
        (latToRad φ * (Real.pi * (1 + latToRad φ ^ 2) ^ 2)⁻¹) •
          g (SphericalHarmonic.sphereParamSphere θ φ) := fun θ ↦ by
      simp only [F, sphereStereo_symm_polarCoord_latToRad hφ θ, OnePoint.fubiniStudyDensity_def,
        Complex.norm_polarCoord_symm, abs_of_pos hr, Complex.real_smul]; push_cast; ring
    simp_rw [hθ_eq, integral_smul, smul_smul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    congr 1; rw [one_add_latToRad_sq hφ, latToRad]; field_simp [h1s, Real.pi_ne_zero]; ring
  rw [← image_latToRad_Ioo, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun φ hφ ↦ (hasDerivAt_latToRad hφ).hasDerivWithinAt) monotoneOn_latToRad,
    setIntegral_congr_fun measurableSet_Ioo hrad_congr, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)]
  simp only [hAng, mul_smul, intervalIntegral.integral_smul]

/-- Variant of `integral_uniformSphereMeasure_eq_fubiniStudy` using
`OnePoint.diffeomorphSphere`. -/
theorem integral_uniformSphereMeasure_eq_diffeomorphSphere {g : RealTwoSphere → ℂ}
    (hg : Continuous g) :
    ∫ x : RealTwoSphere, g x
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      ∫ z : ℂ, g (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso (z : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity z : ℂ) := by
  simpa only [sphereStereo_symm_eq_diffeomorphSphere] using
    integral_uniformSphereMeasure_eq_fubiniStudy hg

/-- Two-sheeted real hyperboloid $\{\mathbf{x} \in \mathbb{R}^3 \mid
-x_1^2 - x_2^2 + x_3^2 = 1\}$. -/
def realHyperboloid : Set (Fin 3 → ℝ) := {x | -x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 = 1}
@[simp] theorem mem_realHyperboloid_iff {x : Fin 3 → ℝ} :
    x ∈ realHyperboloid ↔ -x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 = 1 := Iff.rfl

/-- Biholomorphic Wick rotation $(z_1, z_2, z_3) \mapsto (i z_1, i z_2, z_3)$ on
$\mathbb{C}^3$. -/
def wickRotation : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) := ContinuousLinearEquiv.equivOfInverse
  (ContinuousLinearMap.pi fun i ↦ (![Complex.I, Complex.I, 1] i) • ContinuousLinearMap.proj i)
  (ContinuousLinearMap.pi fun i ↦ (![-Complex.I, -Complex.I, 1] i) • ContinuousLinearMap.proj i)
  (fun _ ↦ by ext i; fin_cases i <;> simp [← mul_assoc])
  (fun _ ↦ by ext i; fin_cases i <;> simp [← mul_assoc])
@[simp] theorem wickRotation_apply (z : Fin 3 → ℂ) :
    wickRotation z = ![Complex.I * z 0, Complex.I * z 1, z 2] := by
  ext i; fin_cases i <;> simp [wickRotation]

/-- Embed `x ∈ realHyperboloid` into `ComplexTwoSphere` via `(i x_0, i x_1, x_2)`. -/
def realToWickSphere (x : Fin 3 → ℝ) (hx : x ∈ realHyperboloid) : ComplexTwoSphere :=
  ComplexTwoSphere.mk ![Complex.I * (x 0 : ℂ), Complex.I * (x 1 : ℂ), (x 2 : ℂ)] (by
    have h : -((x 0 : ℂ) ^ 2) - (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast mem_realHyperboloid_iff.mp hx
    rw [mem_complexTwoSphereSet_iff]; dsimp; rw [mul_pow, mul_pow, Complex.I_sq]
    linear_combination h)
@[simp] theorem coe_realToWickSphere (x : Fin 3 → ℝ) (hx : x ∈ realHyperboloid) :
    (realToWickSphere x hx : Fin 3 → ℂ) =
      ![Complex.I * (x 0 : ℂ), Complex.I * (x 1 : ℂ), (x 2 : ℂ)] := by
  rw [realToWickSphere, ComplexTwoSphere.val_mk]

/-- The Wick-rotated hyperboloid $H_{\mathbb{R}}^2 \subset \mathbb{S}_{\mathbb{C}}^2$. -/
def wickHyperboloid : Set ComplexTwoSphere :=
  {z | ∃ x, ∃ hx : x ∈ realHyperboloid, z = realToWickSphere x hx}
/-- Lower sheet $\{ \mathbf{z} \in H_{\mathbb{R}}^2 \mid x_3 \le -1 \}$ of `wickHyperboloid`. -/
def wickHyperboloidLower : Set ComplexTwoSphere :=
  {z | ∃ x, ∃ hx : x ∈ realHyperboloid, x 2 ≤ -1 ∧ z = realToWickSphere x hx}
/-- Upper sheet $\{ \mathbf{z} \in H_{\mathbb{R}}^2 \mid x_3 \ge 1 \}$ of `wickHyperboloid`. -/
def wickHyperboloidUpper : Set ComplexTwoSphere :=
  {z | ∃ x, ∃ hx : x ∈ realHyperboloid, 1 ≤ x 2 ∧ z = realToWickSphere x hx}
theorem wickHyperboloid_eq_union :
    wickHyperboloid = wickHyperboloidLower ∪ wickHyperboloidUpper := by
  ext z; refine ⟨fun ⟨x, hx, hz⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hx2 : 1 ≤ x 2 ^ 2 := by
      have h1 := mem_realHyperboloid_iff.mp hx; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rcases le_or_gt (x 2) 0 with hle | _
    · exact Or.inl ⟨x, hx, by nlinarith, hz⟩
    · exact Or.inr ⟨x, hx, by nlinarith, hz⟩
  · rcases h with ⟨x, hx, _, hz⟩ | ⟨x, hx, _, hz⟩ <;> exact ⟨x, hx, hz⟩

/-- Exterior of the closed unit disk $\widehat{\mathbb{C}} \setminus \overline{\mathbb{D}}$. -/
def outerOpenUnitDiskOnePoint : Set (OnePoint ℂ) := (closedDiskOnePoint 1)ᶜ
@[simp] theorem infty_mem_outerOpenUnitDiskOnePoint :
    (∞ : OnePoint ℂ) ∈ outerOpenUnitDiskOnePoint := by simp [outerOpenUnitDiskOnePoint]
@[simp] theorem coe_mem_outerOpenUnitDiskOnePoint_iff {z : ℂ} :
    (z : OnePoint ℂ) ∈ outerOpenUnitDiskOnePoint ↔ 1 < ‖z‖ := by
  simp [outerOpenUnitDiskOnePoint, mem_closedDiskOnePoint_iff]
/-- Exterior conjugate diagonal $\{(z, \bar{z}) \in \Omega \mid z \in
\widehat{\mathbb{C}} \setminus \overline{\mathbb{D}}\}$. -/
def outerDiagonal : Set OmegaDomain :=
  {p | p.fst ∈ outerOpenUnitDiskOnePoint ∧ p.snd = conjOnePoint p.fst}

private def wickStereoCoord (x : Fin 3 → ℝ) : ℂ :=
  (-(x 1 : ℂ) + Complex.I * (x 0 : ℂ)) / (1 - (x 2 : ℂ))
private lemma val_complexSphereToOmega_realToWickSphere {x : Fin 3 → ℝ} (hx : x ∈ realHyperboloid)
    (hx2 : x 2 ≠ 1) : (complexSphereToOmega (realToWickSphere x hx) : OnePoint ℂ × OnePoint ℂ) =
      ((wickStereoCoord x : OnePoint ℂ), ((conj (wickStereoCoord x) : ℂ) : OnePoint ℂ)) := by
  have hne1 : (realToWickSphere x hx : Fin 3 → ℂ) 2 ≠ 1 := by
    rw [coe_realToWickSphere]; exact fun h ↦ hx2 (Complex.ofReal_injective h)
  rw [complexSphereToOmega_of_ne_one hne1, val_coeProdOmega, coe_realToWickSphere]
  congr 1
  · congr 1; dsimp [wickStereoCoord]; ring_nf; rw [Complex.I_sq]; ring
  · congr 1; dsimp [wickStereoCoord]; simp [Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring
private lemma norm_sq_wickStereoCoord {x : Fin 3 → ℝ} (hx : x ∈ realHyperboloid) :
    ‖wickStereoCoord x‖ ^ 2 = (x 2 ^ 2 - 1) / (1 - x 2) ^ 2 := by
  have hre_im : wickStereoCoord x =
      (((-x 1 / (1 - x 2) : ℝ) : ℂ) + ((x 0 / (1 - x 2) : ℝ) : ℂ) * Complex.I) := by
    rw [wickStereoCoord]; push_cast; ring
  rw [hre_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, div_pow, div_pow, ← add_div]
  congr 1; linear_combination -mem_realHyperboloid_iff.mp hx
private def wickInvCoords (w : ℂ) : Fin 3 → ℝ :=
  ![2 * w.im / (1 - ‖w‖ ^ 2), -2 * w.re / (1 - ‖w‖ ^ 2), -(1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2)]
private lemma wickInvCoords_mem {w : ℂ} (hw : 1 - ‖w‖ ^ 2 ≠ 0) :
    wickInvCoords w ∈ realHyperboloid := by
  rw [mem_realHyperboloid_iff, wickInvCoords]; dsimp
  have hre_im : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  field_simp [hw]; linear_combination -4 * hre_im
private lemma realToWickSphere_wickInvCoords {w : ℂ} (hw : 1 - ‖w‖ ^ 2 ≠ 0)
    (hzw : w * conj w ≠ 1) :
    realToWickSphere (wickInvCoords w) (wickInvCoords_mem hw) =
      omegaToComplexSphere (coeProdOmega w (conj w) hzw) := by
  apply ComplexTwoSphere.ext
  rw [coe_realToWickSphere, coe_omegaToComplexSphere, omegaToComplexSphereCoords_coeProdOmega]
  have hmul : w * conj w = (‖w‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  ext i; fin_cases i <;> dsimp [wickInvCoords] <;> rw [hmul]
  · rw [Complex.sub_conj]; push_cast; ring
  · rw [Complex.add_conj]; push_cast; ring
  · push_cast; ring

/-- **Lower hyperboloid sheet theorem**: $S^{-1}$ maps `wickHyperboloidLower` onto `diagonal`. -/
theorem image_complexSphereToOmega_wickHyperboloidLower :
    complexSphereToOmega '' wickHyperboloidLower = diagonal := by
  rw [← range_ellDisc]; ext p; refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨x, hx, hx2, rfl⟩, rfl⟩
    have hw_lt : ‖wickStereoCoord x‖ < 1 := by
      have hsq : ‖wickStereoCoord x‖ ^ 2 < 1 := by
        rw [norm_sq_wickStereoCoord hx, div_lt_one (pow_pos (by linarith : 0 < 1 - x 2) 2)]
        nlinarith
      nlinarith [norm_nonneg (wickStereoCoord x)]
    refine ⟨Complex.UnitDisc.mk (wickStereoCoord x) hw_lt, OmegaDomain.ext ?_⟩
    rw [val_ellDisc, val_complexSphereToOmega_realToWickSphere hx (by linarith),
      Complex.UnitDisc.coe_mk]
  · rintro ⟨u, rfl⟩; let w : ℂ := u
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [u.norm_lt_one, norm_nonneg w]
    have hx := wickInvCoords_mem h1w.ne'
    have hx2 : wickInvCoords w 2 ≤ -1 := by
      dsimp [wickInvCoords]; rw [div_le_iff₀ h1w]; nlinarith [sq_nonneg ‖w‖]
    have hzw : w * conj w ≠ 1 := mem_omegaSet_coe_coe_iff.mp (ellDisc u).mem_omegaSet
    refine ⟨realToWickSphere (wickInvCoords w) hx, ⟨wickInvCoords w, hx, hx2, rfl⟩, ?_⟩
    rw [show ellDisc u = coeProdOmega w (conj w) hzw from rfl,
      realToWickSphere_wickInvCoords h1w.ne' hzw, complexSphereToOmega_omegaToComplexSphere]

/-- **Upper hyperboloid sheet theorem**: $S^{-1}$ maps `wickHyperboloidUpper` onto
`outerDiagonal`. -/
theorem image_complexSphereToOmega_wickHyperboloidUpper :
    complexSphereToOmega '' wickHyperboloidUpper = outerDiagonal := by
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨x, hx, hx2, rfl⟩, rfl⟩
    by_cases hx2_eq : x 2 = 1
    · have hsq := mem_realHyperboloid_iff.mp hx; rw [hx2_eq, one_pow] at hsq
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
      have hval := complexSphereToOmega_of_eq_one_pos
        (z := realToWickSphere x hx) (by simp [hx2_eq]) (by simp [hx0, hx1])
      rw [show (realToWickSphere x hx : Fin 3 → ℂ) 0 = 0 by simp [hx0], invOnePoint_zero] at hval
      rw [show complexSphereToOmega (realToWickSphere x hx) =
        OmegaDomain.mk (∞, ∞) infty_infty_mem_omegaSet from OmegaDomain.ext hval]
      exact ⟨infty_mem_outerOpenUnitDiskOnePoint, rfl⟩
    · have hw_gt : 1 < ‖wickStereoCoord x‖ := by
        have hx2_gt : 1 < x 2 := lt_of_le_of_ne hx2 (Ne.symm hx2_eq)
        have hsq : 1 < ‖wickStereoCoord x‖ ^ 2 := by
          rw [norm_sq_wickStereoCoord hx, one_lt_div (by nlinarith : 0 < (1 - x 2) ^ 2)]
          nlinarith
        nlinarith [norm_nonneg (wickStereoCoord x)]
      have hval := val_complexSphereToOmega_realToWickSphere hx hx2_eq
      have hfst : (complexSphereToOmega _).fst = _ := congrArg Prod.fst hval
      have hsnd : (complexSphereToOmega _).snd = _ := congrArg Prod.snd hval
      exact ⟨by rw [hfst, coe_mem_outerOpenUnitDiskOnePoint_iff]; exact hw_gt,
        by rw [hfst, hsnd, conjOnePoint_coe]⟩
  · rintro ⟨hfst, hsnd⟩; have hm : (p.fst, p.snd) ∈ omegaSet := p.mem_omegaSet
    rw [show p = OmegaDomain.mk (p.fst, p.snd) hm from OmegaDomain.ext rfl]
    generalize p.fst = a at hm hfst hsnd ⊢; generalize p.snd = b at hm hsnd ⊢; subst hsnd
    induction a using OnePoint.rec with
    | infty =>
      let x : Fin 3 → ℝ := ![0, 0, 1]; have hx : x ∈ realHyperboloid := by simp [realHyperboloid, x]
      refine ⟨realToWickSphere x hx, ⟨x, hx, le_rfl, rfl⟩, ?_⟩
      rw [show realToWickSphere x hx = omegaToComplexSphere (OmegaDomain.mk ((∞ : OnePoint ℂ),
          conjOnePoint ∞) hm) by apply ComplexTwoSphere.ext; ext i; fin_cases i <;> simp [x],
        complexSphereToOmega_omegaToComplexSphere]
    | coe w =>
      have hw : 1 < ‖w‖ := coe_mem_outerOpenUnitDiskOnePoint_iff.mp hfst
      have hw_sub : 0 < ‖w‖ ^ 2 - 1 := by nlinarith [norm_nonneg w]
      have h1w : 1 - ‖w‖ ^ 2 ≠ 0 := by linarith
      have hx := wickInvCoords_mem h1w
      have hx2 : 1 ≤ wickInvCoords w 2 := by
        dsimp [wickInvCoords]
        rw [show -(1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2) = (1 + ‖w‖ ^ 2) / (‖w‖ ^ 2 - 1) by
          field_simp [h1w, hw_sub.ne']; ring, one_le_div hw_sub]; linarith
      have hzw : w * conj w ≠ 1 := by simpa [conjOnePoint_coe, mem_omegaSet_coe_coe_iff] using hm
      refine ⟨realToWickSphere (wickInvCoords w) hx, ⟨wickInvCoords w, hx, hx2, rfl⟩, ?_⟩
      rw [show OmegaDomain.mk ((w : OnePoint ℂ), conjOnePoint (w : OnePoint ℂ)) hm =
          coeProdOmega w (conj w) hzw from OmegaDomain.ext (by simp [conjOnePoint_coe]),
        realToWickSphere_wickInvCoords h1w hzw, complexSphereToOmega_omegaToComplexSphere]

/-- Ambient-pair statement of the upper-sheet hyperboloid theorem. -/
theorem image_val_complexSphereToOmega_wickHyperboloidUpper :
    (OmegaDomain.val ∘ complexSphereToOmega) '' wickHyperboloidUpper =
      {q : OnePoint ℂ × OnePoint ℂ |
        ∃ z ∈ outerOpenUnitDiskOnePoint, q = (z, conjOnePoint z)} := by
  rw [Set.image_comp, image_complexSphereToOmega_wickHyperboloidUpper]
  ext q; refine ⟨fun ⟨p, ⟨hfst, hsnd⟩, hq⟩ ↦ hq ▸ ⟨p.fst, hfst, Prod.ext rfl hsnd⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  have hm : (z, conjOnePoint z) ∈ omegaSet := by
    induction z using OnePoint.rec with
    | infty => exact infty_infty_mem_omegaSet
    | coe w =>
      have hw : 1 < ‖w‖ := coe_mem_outerOpenUnitDiskOnePoint_iff.mp hz
      rw [conjOnePoint_coe, mem_omegaSet_coe_coe_iff]; intro h1
      have hn : ‖w * conj w‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, RCLike.norm_conj] at hn; nlinarith [norm_nonneg w]
  exact ⟨OmegaDomain.mk (z, conjOnePoint z) hm, ⟨hz, rfl⟩, rfl⟩

/-! ### 5. Complexified length $|\mathbf{z}|_{\mathbb{C}}$ -/

/-- Slit-plane domain $\{\mathbf{z} \in \mathbb{C}^3 \mid z_1^2 + z_2^2 + z_3^2 \in
\mathbb{C} \setminus (-\infty, 0]\}$. -/
def complexNormSqDomain : Set (Fin 3 → ℂ) := {z | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ∈ Complex.slitPlane}
theorem complexNormSqDomain_def : complexNormSqDomain =
    {z : Fin 3 → ℂ | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ∈ Complex.slitPlane} := by rw [complexNormSqDomain]
@[simp] theorem mem_complexNormSqDomain_iff {z : Fin 3 → ℂ} :
    z ∈ complexNormSqDomain ↔ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ∈ Complex.slitPlane := Iff.rfl
theorem isOpen_complexNormSqDomain : IsOpen complexNormSqDomain := Complex.isOpen_slitPlane.preimage
  ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2))
theorem complexTwoSphereSet_subset_complexNormSqDomain :
    complexTwoSphereSet ⊆ complexNormSqDomain := fun _ hz ↦
  mem_complexNormSqDomain_iff.mpr (mem_complexTwoSphereSet_iff.mp hz ▸ Complex.one_mem_slitPlane)

/-- Principal-branch complexified length $|\mathbf{z}|_{\mathbb{C}} =
\sqrt{z_1^2 + z_2^2 + z_3^2}$ on $\mathbb{C}^3$. -/
def complexLength (z : Fin 3 → ℂ) : ℂ := (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ ((2 : ℂ)⁻¹)
theorem complexLength_def (z : Fin 3 → ℂ) :
    complexLength z = (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ ((2 : ℂ)⁻¹) := by rw [complexLength]

private lemma re_cpow_half_pos_of_mem_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (w ^ ((2 : ℂ)⁻¹)).re := by
  have harg : w.arg ∈ Ioo (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg w,
    lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi hw)⟩
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw), Complex.exp_re,
    show (Complex.log w * (2 : ℂ)⁻¹).im = w.arg / 2 by
      rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num]
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]]
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith [harg.2]⟩)

/-- $|\mathbf{z}|_{\mathbb{C}}^2 = z_1^2 + z_2^2 + z_3^2$ on `complexNormSqDomain`. -/
@[simp] theorem complexLength_sq {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    complexLength z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  have hw := Complex.slitPlane_ne_zero (mem_complexNormSqDomain_iff.mp hz)
  rw [complexLength_def, Complex.cpow_def_of_ne_zero hw, sq, ← Complex.exp_add,
    show Complex.log _ * (2 : ℂ)⁻¹ + Complex.log _ * (2 : ℂ)⁻¹ = Complex.log _ by ring,
    Complex.exp_log hw]
theorem re_complexLength_pos {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    0 < (complexLength z).re :=
  re_cpow_half_pos_of_mem_slitPlane (mem_complexNormSqDomain_iff.mp hz)
theorem complexLength_ne_zero {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    complexLength z ≠ 0 := fun h0 ↦ by
  have h := re_complexLength_pos hz; rw [h0, Complex.zero_re] at h; exact lt_irrefl 0 h
theorem div_complexLength_mem_complexTwoSphereSet {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    (fun i ↦ z i / complexLength z) ∈ complexTwoSphereSet := by
  rw [mem_complexTwoSphereSet_iff, div_pow, div_pow, div_pow, ← add_div, ← add_div,
    ← complexLength_sq hz, div_self (pow_ne_zero 2 (complexLength_ne_zero hz))]
theorem differentiableOn_complexLength : DifferentiableOn ℂ complexLength complexNormSqDomain :=
  ((((diff_coord 0).pow 2).add ((diff_coord 1).pow 2)).add
    ((diff_coord 2).pow 2)).differentiableOn.cpow_const fun _ hz ↦
      mem_complexNormSqDomain_iff.mp hz
@[simp] theorem complexLength_of_mem_complexTwoSphereSet {σ : Fin 3 → ℂ}
    (hσ : σ ∈ complexTwoSphereSet) : complexLength σ = 1 := by
  rw [complexLength_def, mem_complexTwoSphereSet_iff.mp hσ, Complex.one_cpow]
theorem complexLength_coe (σ : ComplexTwoSphere) : complexLength (σ : Fin 3 → ℂ) = 1 :=
  complexLength_of_mem_complexTwoSphereSet σ.mem_complexTwoSphereSet

/-- Right-half-plane scaling $t \cdot \sigma \in \mathrm{complexNormSqDomain}$. -/
theorem smul_mem_complexNormSqDomain_of_re_pos {t : ℂ} (ht : 0 < t.re) {σ : Fin 3 → ℂ}
    (hσ : σ ∈ complexTwoSphereSet) : (t • σ) ∈ complexNormSqDomain := by
  rw [mem_complexNormSqDomain_iff, show (t • σ) 0 ^ 2 + (t • σ) 1 ^ 2 + (t • σ) 2 ^ 2 = t ^ 2 by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add,
        mem_complexTwoSphereSet_iff.mp hσ, mul_one], Complex.mem_slitPlane_iff]
  by_cases him : t.im = 0
  · exact Or.inl (by rw [sq, Complex.mul_re, him]; nlinarith)
  · exact Or.inr (by
      rw [sq, Complex.mul_im, show t.re * t.im + t.im * t.re = 2 * t.re * t.im by ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero ht.ne') him)

private lemma eq_of_sq_eq_of_re_pos {a b : ℂ} (hsq : a ^ 2 = b ^ 2) (ha : 0 < a.re)
    (hb : 0 < b.re) : a = b := by
  rcases mul_eq_zero.mp (show (a - b) * (a + b) = 0 by linear_combination hsq) with h | h
  · exact sub_eq_zero.mp h
  · exfalso; rw [eq_neg_of_add_eq_zero_left h, Complex.neg_re] at ha; linarith

/-- $|t \sigma|_{\mathbb{C}} = t$ for $\mathrm{Re}\, t > 0$ and $\sigma \in
\mathbb{S}_{\mathbb{C}}^2$. -/
@[simp] theorem complexLength_smul_of_re_pos {t : ℂ} (ht : 0 < t.re) {σ : Fin 3 → ℂ}
    (hσ : σ ∈ complexTwoSphereSet) : complexLength (t • σ) = t := by
  have hm := smul_mem_complexNormSqDomain_of_re_pos ht hσ
  refine eq_of_sq_eq_of_re_pos ?_ (re_complexLength_pos hm) ht
  rw [complexLength_sq hm]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add,
    mem_complexTwoSphereSet_iff.mp hσ, mul_one]

/-- Positive-real homogeneity $|r \mathbf{z}|_{\mathbb{C}} = r |\mathbf{z}|_{\mathbb{C}}$. -/
theorem complexLength_ofReal_smul {r : ℝ} (hr : 0 < r) {z : Fin 3 → ℂ}
    (hz : z ∈ complexNormSqDomain) : complexLength ((r : ℂ) • z) = (r : ℂ) * complexLength z := by
  have hm : ((r : ℂ) • z) ∈ complexNormSqDomain := by
    rw [mem_complexNormSqDomain_iff, show ((r : ℂ) • z) 0 ^ 2 + ((r : ℂ) • z) 1 ^ 2 +
          ((r : ℂ) • z) 2 ^ 2 = ((r ^ 2 : ℝ) : ℂ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) by
        simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring,
      Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact (Complex.mem_slitPlane_iff.mp (mem_complexNormSqDomain_iff.mp hz)).imp
      (mul_pos (sq_pos_of_pos hr)) (mul_ne_zero (sq_pos_of_pos hr).ne')
  refine eq_of_sq_eq_of_re_pos ?_ (re_complexLength_pos hm)
    (by rw [Complex.re_ofReal_mul]; exact mul_pos hr (re_complexLength_pos hz))
  rw [complexLength_sq hm, mul_pow, complexLength_sq hz]
  simp only [Pi.smul_apply, smul_eq_mul]; ring
end
end Papers.arxiv_2312_12931
end
