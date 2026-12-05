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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.Antipode

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Geometry of the Domain $\Omega$ and Fundamental Symmetries

Formalization of the geometric foundations of Sections 1–2 (together with the involutive
$\Omega$-symmetries $\mathcal{S}$ and $\mathcal{F}$) of Annika Moucha, *Spectral synthesis of the
invariant Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`): the domain
$\Omega = \{(z, w) \in \widehat{\mathbb{C}}^2 \mid z w \ne 1\}$ as a connected complex
$2$-manifold, its affine and inverted coordinate slices, and the involutions $\mathcal{S}$ and
$\mathcal{F}$.

## Main declarations

- `Papers.arxiv_2312_12931.invOnePoint`, `negOnePoint`, `conjOnePoint`, `negConjOnePoint`
- `Papers.arxiv_2312_12931.omegaSet`, `omegaOpens`, `OmegaDomain`
- `Papers.arxiv_2312_12931.coeProdOmega`, `contMDiff_coeProd`, `contMDiffOn_coeProd`,
  `contMDiffAt_omegaDomain_of_coe`, `affineSlice`, `invChartProdOmega`,
  `contMDiffAt_omegaDomain_of_invChart`, `omegaSwap`, `omegaFlip`

## Source correspondence

- `\label{eq:Omega}`: `omegaSet`, `omegaOpens`, `OmegaDomain`, `isOpen_omegaSet`,
  `isConnected_omegaSet`.
- `\label{eq:swap}` and `\label{lem:MoebiusGenerators}`: `omegaSwap`, `omegaFlip`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix OnePoint Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Involutions and arithmetic on the Riemann sphere -/

/-- The swap-and-invert matrix `[[0, 1], [1, 0]]` in `GL(2, ℂ)`. -/
@[expose] def invOnePointGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]) (by simp)
/-- The diagonal negation matrix `[[-1, 0], [0, 1]]` in `GL(2, ℂ)`. -/
@[expose] def negOnePointGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(-1 : ℂ), 0], ![0, 1]]) (by simp)

/-- Reciprocal on `OnePoint ℂ`: `0 ↦ ∞`, `∞ ↦ 0`, and `z ↦ z⁻¹` for `z ≠ 0`. -/
@[expose] def invOnePoint (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) fun z ↦ by
    classical exact if z = 0 then (∞ : OnePoint ℂ) else ((z⁻¹ : ℂ) : OnePoint ℂ)
theorem invOnePoint_def (x : OnePoint ℂ) :
    invOnePoint x = x.elim ((0 : ℂ) : OnePoint ℂ) fun z ↦
      by classical exact if z = 0 then (∞ : OnePoint ℂ) else ((z⁻¹ : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem invOnePoint_infty : invOnePoint (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem invOnePoint_zero : invOnePoint ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  simp [invOnePoint_def]
/-- Evaluation of `invOnePoint` at a nonzero finite complex number. -/
@[simp] theorem invOnePoint_coe {z : ℂ} (hz : z ≠ 0) :
    invOnePoint (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by simp [invOnePoint_def, hz]
/-- `invOnePoint` on finite complex numbers equals `OnePoint.invChart.symm`. -/
theorem invOnePoint_coe_eq_invChart_symm (z : ℂ) :
    invOnePoint (z : OnePoint ℂ) = OnePoint.invChart.symm z := by
  by_cases hz : z = 0 <;> simp [hz, invOnePoint_coe, OnePoint.invChart_symm_of_ne_zero]
@[simp] theorem invOnePoint_invChart_symm (w : ℂ) :
    invOnePoint (OnePoint.invChart.symm w) = (w : OnePoint ℂ) := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [OnePoint.invChart_symm_of_ne_zero hw, invOnePoint_coe (inv_ne_zero hw), inv_inv]

/-- `invOnePoint` agrees with the Möbius action of `invOnePointGL`. -/
theorem invOnePoint_eq_smul (x : OnePoint ℂ) : invOnePoint x = invOnePointGL • x := by
  induction x using OnePoint.rec with
  | infty => simp [invOnePointGL, smul_infty_eq_ite]
  | coe z => by_cases hz : z = 0 <;> simp [invOnePointGL, smul_some_eq_ite, hz]
@[simp] theorem invOnePoint_invOnePoint (x : OnePoint ℂ) : invOnePoint (invOnePoint x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, inv_ne_zero hz]
/-- `invOnePoint` is an involution on `OnePoint ℂ`. -/
theorem invOnePoint_involutive : Function.Involutive invOnePoint := invOnePoint_invOnePoint
/-- `invOnePoint` is injective on `OnePoint ℂ`. -/
theorem invOnePoint_injective : Function.Injective invOnePoint := invOnePoint_involutive.injective
/-- `invOnePoint` is bijective on `OnePoint ℂ`. -/
theorem invOnePoint_bijective : Function.Bijective invOnePoint := invOnePoint_involutive.bijective
@[simp] theorem invOnePoint_inj {x y : OnePoint ℂ} : invOnePoint x = invOnePoint y ↔ x = y :=
  invOnePoint_injective.eq_iff
@[simp] theorem invOnePoint_eq_infty_iff {x : OnePoint ℂ} :
    invOnePoint x = (∞ : OnePoint ℂ) ↔ x = ((0 : ℂ) : OnePoint ℂ) := by
  rw [← invOnePoint_zero, invOnePoint_inj]
@[simp] theorem invOnePoint_eq_zero_iff {x : OnePoint ℂ} :
    invOnePoint x = ((0 : ℂ) : OnePoint ℂ) ↔ x = (∞ : OnePoint ℂ) := by
  rw [← invOnePoint_infty, invOnePoint_inj]
@[simp] theorem invChart_invOnePoint (x : OnePoint ℂ) :
    OnePoint.invChart (invOnePoint x) = OnePoint.affineChart x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => by_cases hz : z = 0 <;> simp [hz, OnePoint.invChart_coe, OnePoint.affineChart_coe]
@[simp] theorem affineChart_invOnePoint (x : OnePoint ℂ) :
    OnePoint.affineChart (invOnePoint x) = OnePoint.invChart x := by
  rw [← invChart_invOnePoint, invOnePoint_invOnePoint]
/-- `invOnePoint` is complex-analytic (`ω`) on `OnePoint ℂ`. -/
theorem contMDiff_invOnePoint : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω invOnePoint := by
  rw [show invOnePoint = (invOnePointGL • ·) from funext invOnePoint_eq_smul]
  exact contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) invOnePointGL
/-- `invOnePoint` is continuous on `OnePoint ℂ`. -/
theorem continuous_invOnePoint : Continuous invOnePoint := contMDiff_invOnePoint.continuous

/-- Negation `z ↦ -z` on `OnePoint ℂ` (fixing `∞`). -/
@[expose] def negOnePoint (x : OnePoint ℂ) : OnePoint ℂ := OnePoint.map (-·) x
@[simp] theorem negOnePoint_infty : negOnePoint (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl
@[simp] theorem negOnePoint_coe (z : ℂ) :
    negOnePoint (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem negOnePoint_negOnePoint (x : OnePoint ℂ) : negOnePoint (negOnePoint x) = x := by
  induction x using OnePoint.rec <;> simp
/-- `negOnePoint` agrees with the Möbius action of `negOnePointGL`. -/
theorem negOnePoint_eq_smul (x : OnePoint ℂ) : negOnePoint x = negOnePointGL • x := by
  induction x using OnePoint.rec <;> simp [negOnePointGL, smul_infty_eq_ite, smul_some_eq_ite]
/-- `negOnePoint` is complex-analytic (`ω`) on `OnePoint ℂ`. -/
theorem contMDiff_negOnePoint : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω negOnePoint := by
  rw [show negOnePoint = (negOnePointGL • ·) from funext negOnePoint_eq_smul]
  exact contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) negOnePointGL
/-- `negOnePoint` is continuous on `OnePoint ℂ`. -/
theorem continuous_negOnePoint : Continuous negOnePoint := contMDiff_negOnePoint.continuous
@[simp] theorem negOnePoint_invOnePoint (x : OnePoint ℂ) :
    negOnePoint (invOnePoint x) = invOnePoint (negOnePoint x) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => by_cases hz : z = 0 <;> simp [hz, inv_neg]

/-- Complex conjugation `z ↦ conj z` on `OnePoint ℂ` (fixing `∞`). -/
@[expose] def conjOnePoint (x : OnePoint ℂ) : OnePoint ℂ := OnePoint.map (starRingEnd ℂ) x
@[simp] theorem conjOnePoint_infty : conjOnePoint (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl
@[simp] theorem conjOnePoint_coe (z : ℂ) :
    conjOnePoint (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem conjOnePoint_conjOnePoint (x : OnePoint ℂ) :
    conjOnePoint (conjOnePoint x) = x := by induction x using OnePoint.rec <;> simp
/-- `conjOnePoint` as a homeomorphism of `OnePoint ℂ`. -/
@[expose] def conjOnePointHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjCLE.toHomeomorph.onePointCongr
@[simp] theorem coe_conjOnePointHomeomorph (x : OnePoint ℂ) :
    conjOnePointHomeomorph x = conjOnePoint x := by induction x using OnePoint.rec <;> rfl
/-- `conjOnePoint` is continuous on `OnePoint ℂ`. -/
theorem continuous_conjOnePoint : Continuous conjOnePoint := by
  rw [show conjOnePoint = conjOnePointHomeomorph from
    funext fun x ↦ (coe_conjOnePointHomeomorph x).symm]
  exact conjOnePointHomeomorph.continuous
@[simp] theorem conjOnePoint_invOnePoint (x : OnePoint ℂ) :
    conjOnePoint (invOnePoint x) = invOnePoint (conjOnePoint x) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => by_cases hz : z = 0 <;> simp [hz]

/-- The negated conjugation `z ↦ -conj z` on `OnePoint ℂ` (fixing `∞`). -/
@[expose] def negConjOnePoint (x : OnePoint ℂ) : OnePoint ℂ := negOnePoint (conjOnePoint x)
theorem negConjOnePoint_def (x : OnePoint ℂ) :
    negConjOnePoint x = negOnePoint (conjOnePoint x) := rfl
@[simp] theorem negConjOnePoint_infty :
    negConjOnePoint (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl
@[simp] theorem negConjOnePoint_coe (z : ℂ) :
    negConjOnePoint (z : OnePoint ℂ) = ((-conj z : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem negConjOnePoint_negConjOnePoint (x : OnePoint ℂ) :
    negConjOnePoint (negConjOnePoint x) = x := by
  induction x using OnePoint.rec <;> simp [negConjOnePoint_def]
/-- `negConjOnePoint` is continuous on `OnePoint ℂ`. -/
theorem continuous_negConjOnePoint : Continuous negConjOnePoint :=
  continuous_negOnePoint.comp continuous_conjOnePoint
@[simp] theorem invOnePoint_negConjOnePoint (x : OnePoint ℂ) :
    invOnePoint (negConjOnePoint x) = OnePoint.antipode x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => by_cases hz : z = 0 <;> simp [hz, OnePoint.antipode_coe]
@[simp] theorem invOnePoint_antipode (x : OnePoint ℂ) :
    invOnePoint (OnePoint.antipode x) = negConjOnePoint x := by
  rw [← invOnePoint_negConjOnePoint, invOnePoint_invOnePoint]

/-! ### 2. The domain $\Omega \subset \widehat{\mathbb{C}}^2$ -/

/-- Underlying set $\Omega = \{(z, w) \in \widehat{\mathbb{C}}^2 \mid w \ne 1 / z\}$. -/
@[expose] def omegaSet : Set (OnePoint ℂ × OnePoint ℂ) := {p | p.2 ≠ invOnePoint p.1}
theorem mem_omegaSet_iff {p : OnePoint ℂ × OnePoint ℂ} :
    p ∈ omegaSet ↔ p.2 ≠ invOnePoint p.1 := Iff.rfl
@[simp] theorem mem_omegaSet_coe_coe_iff {z w : ℂ} :
    ((z : OnePoint ℂ), (w : OnePoint ℂ)) ∈ omegaSet ↔ z * w ≠ 1 := by
  rw [mem_omegaSet_iff]
  by_cases hz : z = 0
  · subst hz; simp
  · rw [invOnePoint_coe hz, Ne, OnePoint.coe_eq_coe]
    exact ⟨fun hw hzw ↦ hw (eq_inv_of_mul_eq_one_right hzw),
      fun hzw hw ↦ hzw (by rw [hw, mul_inv_cancel₀ hz])⟩
@[simp] theorem mem_omegaSet_coe_infty_iff {z : ℂ} :
    ((z : OnePoint ℂ), (∞ : OnePoint ℂ)) ∈ omegaSet ↔ z ≠ 0 := by
  rw [mem_omegaSet_iff]; by_cases hz : z = 0 <;> simp [hz]
@[simp] theorem mem_omegaSet_infty_coe_iff {w : ℂ} :
    ((∞ : OnePoint ℂ), (w : OnePoint ℂ)) ∈ omegaSet ↔ w ≠ 0 := by simp [mem_omegaSet_iff]
@[simp] theorem infty_infty_mem_omegaSet :
    ((∞ : OnePoint ℂ), (∞ : OnePoint ℂ)) ∈ omegaSet := by simp [mem_omegaSet_iff]
/-- Symmetry of membership in `omegaSet` under swapping coordinates. -/
theorem mem_omegaSet_comm {z w : OnePoint ℂ} : (z, w) ∈ omegaSet ↔ (w, z) ∈ omegaSet := by
  simp only [mem_omegaSet_iff]
  exact ⟨fun h hw ↦ h (by rw [hw, invOnePoint_invOnePoint]),
    fun h hw ↦ h (by rw [hw, invOnePoint_invOnePoint])⟩
/-- Any pair of complex numbers inside the open unit disk lies in `omegaSet`. -/
theorem mem_omegaSet_of_norm_lt_one {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ((z : OnePoint ℂ), (w : OnePoint ℂ)) ∈ omegaSet := by
  rw [mem_omegaSet_coe_coe_iff]; intro hzw
  have hnorm : ‖z * w‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg w]
  linarith [show ‖z * w‖ = 1 by rw [hzw, norm_one]]
/-- `omegaSet` is an open subset of `OnePoint ℂ × OnePoint ℂ`. -/
theorem isOpen_omegaSet : IsOpen omegaSet := by
  rw [show omegaSet = (fun p : OnePoint ℂ × OnePoint ℂ ↦ (p.2, invOnePoint p.1)) ⁻¹'
    (Set.diagonal (OnePoint ℂ))ᶜ from by ext p; simp [mem_omegaSet_iff]]
  exact isClosed_diagonal.isOpen_compl.preimage
    (continuous_snd.prodMk (continuous_invOnePoint.comp continuous_fst))

private theorem isPreconnected_compl_singleton_onePoint (a : OnePoint ℂ) :
    IsPreconnected ({a}ᶜ : Set (OnePoint ℂ)) := by
  have hne : ∃ b c : OnePoint ℂ, b ≠ c ∧ b ≠ a ∧ c ≠ a := by
    induction a using OnePoint.rec with
    | infty => exact ⟨(0 : ℂ), (1 : ℂ), by simp, by simp, by simp⟩
    | coe z => exact ⟨(∞ : OnePoint ℂ), ((z + 1 : ℂ) : OnePoint ℂ),
        by simp, OnePoint.infty_ne_coe z, by simp⟩
  obtain ⟨b, c, hbc, hba, hca⟩ := hne
  obtain ⟨g, _, _, hga⟩ :=
    OnePoint.exists_pgl_smul_eq_zero_one_infty (x := b) (y := c) (z := a) hbc hba hca
  have hcont (k : Matrix.ProjGenLinGroup (Fin 2) ℂ) : Continuous (fun x : OnePoint ℂ ↦ k • x) := by
    induction k using Matrix.ProjGenLinGroup.induction_on with
    | mk k => simpa using (continuous_const_smul k : Continuous (fun x : OnePoint ℂ ↦ k • x))
  have himg : (fun x : OnePoint ℂ ↦ g • x) '' ({a}ᶜ : Set (OnePoint ℂ)) =
      Set.range ((↑) : ℂ → OnePoint ℂ) := by
    rw [← OnePoint.compl_infty, Set.image_compl_eq (MulAction.bijective g)]; ext x; simp [hga]
  let f : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    { toEquiv := MulAction.toPerm g, continuous_toFun := hcont g, continuous_invFun := hcont g⁻¹ }
  have hpre : IsPreconnected (f '' ({a}ᶜ : Set (OnePoint ℂ))) := by
    rw [show ⇑f = (g • ·) from rfl, himg]; exact isPreconnected_range OnePoint.continuous_coe
  exact f.isPreconnected_image.mp hpre

/-- `omegaSet` is connected in `OnePoint ℂ × OnePoint ℂ`. -/
theorem isConnected_omegaSet : IsConnected omegaSet := by
  refine ⟨⟨((0 : ℂ), (0 : ℂ)), by simp⟩, ?_⟩
  let base : Set (OnePoint ℂ × OnePoint ℂ) := Set.range (fun z : ℂ ↦ ((z : OnePoint ℂ), (0 : ℂ)))
  let sliceZ (z : OnePoint ℂ) : Set (OnePoint ℂ × OnePoint ℂ) :=
    {z} ×ˢ ({invOnePoint z}ᶜ : Set (OnePoint ℂ))
  let sliceTwo : Set (OnePoint ℂ × OnePoint ℂ) :=
    ({invOnePoint ((2 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) ×ˢ {((2 : ℂ) : OnePoint ℂ)}
  have hsub (z : OnePoint ℂ) : sliceZ z ⊆ omegaSet := fun ⟨_, b⟩ ⟨ha, hb⟩ ↦ by
    rw [Set.mem_singleton_iff] at ha; rw [mem_omegaSet_iff, ha]; exact hb
  have hconn (z : OnePoint ℂ) : IsPreconnected (sliceZ z) :=
    isPreconnected_singleton.prod (isPreconnected_compl_singleton_onePoint (invOnePoint z))
  have h1 : IsPreconnected (base ∪ sliceZ (0 : ℂ)) :=
    (isPreconnected_range (OnePoint.continuous_coe.prodMk continuous_const)).union
      (((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)) ⟨0, rfl⟩ ⟨rfl, by simp⟩ (hconn _)
  have h2 : IsPreconnected ((base ∪ sliceZ (0 : ℂ)) ∪ sliceTwo) :=
    h1.union (((0 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ)) (Or.inr ⟨rfl, by simp⟩)
      ⟨by norm_num [invOnePoint_coe], rfl⟩
      ((isPreconnected_compl_singleton_onePoint _).prod isPreconnected_singleton)
  have h3 : IsPreconnected (((base ∪ sliceZ (0 : ℂ)) ∪ sliceTwo) ∪ sliceZ (∞ : OnePoint ℂ)) :=
    h2.union ((∞ : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ))
      (Or.inr ⟨by norm_num [invOnePoint_coe], rfl⟩) ⟨rfl, by simp⟩ (hconn _)
  have h4 : IsPreconnected (⋃ z : ℂ, ((((base ∪ sliceZ (0 : ℂ)) ∪ sliceTwo) ∪
      sliceZ (∞ : OnePoint ℂ)) ∪ sliceZ (z : OnePoint ℂ))) :=
    isPreconnected_iUnion ⟨((0 : ℂ), (0 : ℂ)), Set.mem_iInter.mpr fun _ ↦
        Or.inl (Or.inl (Or.inl (Or.inl ⟨0, rfl⟩)))⟩ fun z ↦
      h3.union (((z : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ))) (Or.inl (Or.inl (Or.inl ⟨z, rfl⟩)))
        ⟨rfl, fun h ↦ OnePoint.coe_ne_infty z (invOnePoint_eq_zero_iff.mp h.symm)⟩ (hconn _)
  have heq : omegaSet = ⋃ z : ℂ, ((((base ∪ sliceZ (0 : ℂ)) ∪ sliceTwo) ∪
      sliceZ (∞ : OnePoint ℂ)) ∪ sliceZ (z : OnePoint ℂ)) := by
    refine Subset.antisymm ?_ (iUnion_subset fun z ↦ union_subset
      (union_subset (union_subset (union_subset ?_ (hsub _)) ?_) (hsub _)) (hsub _))
    · rintro ⟨a, b⟩ hab; induction a using OnePoint.rec with
      | infty => exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr ⟨rfl, hab⟩)⟩
      | coe z => exact Set.mem_iUnion.mpr ⟨z, Or.inr ⟨rfl, hab⟩⟩
    · rintro _ ⟨w, rfl⟩; simp
    · rintro ⟨a, b⟩ ⟨ha, hb⟩; dsimp only at ha hb
      rw [mem_omegaSet_comm, mem_omegaSet_iff, hb]; exact ha
  rwa [heq]

/-- The open subset $\Omega \subset \widehat{\mathbb{C}}^2$. -/
@[expose] def omegaOpens : Opens (OnePoint ℂ × OnePoint ℂ) := ⟨omegaSet, isOpen_omegaSet⟩
@[simp] theorem mem_omegaOpens_iff {p : OnePoint ℂ × OnePoint ℂ} :
    p ∈ omegaOpens ↔ p ∈ omegaSet := Iff.rfl
/-- The complex $2$-manifold $\Omega = \{(z, w) \in \widehat{\mathbb{C}}^2 \mid z w \ne 1\}$. -/
@[expose] def OmegaDomain : Type := omegaOpens

namespace OmegaDomain
/-- Topological space structure on `OmegaDomain`. -/
instance : TopologicalSpace OmegaDomain := inferInstanceAs (TopologicalSpace omegaOpens)
/-- Hausdorff separation on `OmegaDomain`. -/
instance : T2Space OmegaDomain := inferInstanceAs (T2Space omegaOpens)
/-- Charted space structure on `OmegaDomain` over `ModelProd ℂ ℂ`. -/
@[instance_reducible] instance : ChartedSpace (ModelProd ℂ ℂ) OmegaDomain :=
  inferInstanceAs (ChartedSpace (ModelProd ℂ ℂ) omegaOpens)
/-- Complex-analytic manifold structure on `OmegaDomain`. -/
instance : IsManifold (𝓘(ℂ).prod 𝓘(ℂ)) ω OmegaDomain :=
  inferInstanceAs (IsManifold (𝓘(ℂ).prod 𝓘(ℂ)) ω omegaOpens)
/-- `OmegaDomain` is nonempty (witnessed by `(0, 0)`). -/
instance : Nonempty OmegaDomain := ⟨⟨((0 : ℂ), (0 : ℂ)), by simp⟩⟩
/-- `OmegaDomain` is connected. -/
instance : ConnectedSpace OmegaDomain := isConnected_iff_connectedSpace.mp isConnected_omegaSet
/-- Coercion from `OmegaDomain` to `OnePoint ℂ × OnePoint ℂ`. -/
@[expose, coe] def val (p : OmegaDomain) : OnePoint ℂ × OnePoint ℂ := (show omegaOpens from p).1
/-- Coercion instance from `OmegaDomain` to `OnePoint ℂ × OnePoint ℂ`. -/
instance : CoeOut OmegaDomain (OnePoint ℂ × OnePoint ℂ) := ⟨val⟩
/-- Construct an element of `OmegaDomain` from a pair in `omegaSet`. -/
@[expose] def mk (p : OnePoint ℂ × OnePoint ℂ) (hp : p ∈ omegaSet) : OmegaDomain :=
  (⟨p, hp⟩ : omegaOpens)
@[simp] theorem val_mk (p : OnePoint ℂ × OnePoint ℂ) (hp : p ∈ omegaSet) :
    (mk p hp : OnePoint ℂ × OnePoint ℂ) = p := rfl
/-- `OmegaDomain.val` is injective. -/
theorem val_injective : Function.Injective val := Subtype.val_injective
@[ext] theorem ext {p q : OmegaDomain} (h : (p : OnePoint ℂ × OnePoint ℂ) = q) : p = q :=
  val_injective h
/-- First coordinate of `p ∈ Ω`. -/
@[expose] def fst (p : OmegaDomain) : OnePoint ℂ := (p : OnePoint ℂ × OnePoint ℂ).1
/-- Second coordinate of `p ∈ Ω`. -/
@[expose] def snd (p : OmegaDomain) : OnePoint ℂ := (p : OnePoint ℂ × OnePoint ℂ).2
@[simp] theorem fst_mk (p : OnePoint ℂ × OnePoint ℂ) (hp : p ∈ omegaSet) :
    (mk p hp).fst = p.1 := rfl
@[simp] theorem snd_mk (p : OnePoint ℂ × OnePoint ℂ) (hp : p ∈ omegaSet) :
    (mk p hp).snd = p.2 := rfl
/-- Underlying pair of a point in `OmegaDomain` belongs to `omegaSet`. -/
theorem mem_omegaSet (p : OmegaDomain) : (p : OnePoint ℂ × OnePoint ℂ) ∈ omegaSet :=
  (show omegaOpens from p).2
/-- Second coordinate avoids the reciprocal of the first. -/
theorem snd_ne_invOnePoint_fst (p : OmegaDomain) : p.snd ≠ invOnePoint p.fst := p.mem_omegaSet
/-- First coordinate avoids the reciprocal of the second. -/
theorem fst_ne_invOnePoint_snd (p : OmegaDomain) : p.fst ≠ invOnePoint p.snd :=
  mem_omegaSet_comm.mp p.mem_omegaSet
@[simp] theorem mk_val (p : OmegaDomain) : mk p.val p.mem_omegaSet = p := rfl
/-- Inclusion of `OmegaDomain` into `OnePoint ℂ × OnePoint ℂ` is complex-analytic. -/
theorem contMDiff_val : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω val :=
  contMDiff_subtype_val (U := omegaOpens)
/-- Inclusion of `OmegaDomain` into `OnePoint ℂ × OnePoint ℂ` is continuous. -/
theorem continuous_val : Continuous val := contMDiff_val.continuous
/-- First coordinate map on `OmegaDomain` is complex-analytic. -/
theorem contMDiff_fst : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω fst :=
  _root_.contMDiff_fst.comp contMDiff_val
/-- Second coordinate map on `OmegaDomain` is complex-analytic. -/
theorem contMDiff_snd : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω snd :=
  _root_.contMDiff_snd.comp contMDiff_val
/-- First coordinate map on `OmegaDomain` is continuous. -/
theorem continuous_fst : Continuous fst := contMDiff_fst.continuous
/-- Second coordinate map on `OmegaDomain` is continuous. -/
theorem continuous_snd : Continuous snd := contMDiff_snd.continuous

section CompIff
variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℂ EM HM} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {f : M → OmegaDomain}
@[simp] theorem contMDiffAt_val_comp_iff {x : M} :
    ContMDiffAt I (𝓘(ℂ).prod 𝓘(ℂ)) n (val ∘ f) x ↔
      ContMDiffAt I (𝓘(ℂ).prod 𝓘(ℂ)) n f x :=
  TauCeti.ContMDiffAt.subtypeVal_comp_iff omegaOpens f x
@[simp] theorem contMDiff_val_comp_iff :
    ContMDiff I (𝓘(ℂ).prod 𝓘(ℂ)) n (val ∘ f) ↔ ContMDiff I (𝓘(ℂ).prod 𝓘(ℂ)) n f :=
  TauCeti.ContMDiff.subtypeVal_comp_iff omegaOpens f
end CompIff
end OmegaDomain

/-! ### 3. Affine and inverted coordinate slices -/

/-- The affine slice $\Omega \cap \mathbb{C}^2 = \{(z, w) \in \mathbb{C}^2 \mid z w \ne 1\}$. -/
@[expose] def affineOmegaSet : Set (ℂ × ℂ) := {p | p.1 * p.2 ≠ 1}
@[simp] theorem mem_affineOmegaSet_iff {p : ℂ × ℂ} : p ∈ affineOmegaSet ↔ p.1 * p.2 ≠ 1 := Iff.rfl
/-- `affineOmegaSet` is open in `ℂ × ℂ`. -/
theorem isOpen_affineOmegaSet : IsOpen affineOmegaSet :=
  isOpen_ne.preimage (continuous_fst.mul continuous_snd)
/-- The open subset $\Omega \cap \mathbb{C}^2$ of `ℂ × ℂ`. -/
@[expose] def affineOmegaOpens : Opens (ℂ × ℂ) := ⟨affineOmegaSet, isOpen_affineOmegaSet⟩
/-- Embed a pair `(z, w) ∈ ℂ × ℂ` with `z * w ≠ 1` into `OmegaDomain`. -/
@[expose] def coeProdOmega (z w : ℂ) (hzw : z * w ≠ 1) : OmegaDomain :=
  OmegaDomain.mk ((z : OnePoint ℂ), (w : OnePoint ℂ)) (mem_omegaSet_coe_coe_iff.mpr hzw)
@[simp] theorem val_coeProdOmega (z w : ℂ) (hzw : z * w ≠ 1) :
    (coeProdOmega z w hzw : OnePoint ℂ × OnePoint ℂ) = ((z : OnePoint ℂ), (w : OnePoint ℂ)) := rfl
@[simp] theorem fst_coeProdOmega (z w : ℂ) (hzw : z * w ≠ 1) :
    (coeProdOmega z w hzw).fst = (z : OnePoint ℂ) := rfl
@[simp] theorem snd_coeProdOmega (z w : ℂ) (hzw : z * w ≠ 1) :
    (coeProdOmega z w hzw).snd = (w : OnePoint ℂ) := rfl
/-- Canonical inclusion `ℂ × ℂ → OnePoint ℂ × OnePoint ℂ` is complex-analytic. -/
theorem contMDiff_coeProd :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p : ℂ × ℂ ↦ ((p.1 : OnePoint ℂ), (p.2 : OnePoint ℂ))) :=
  (OnePoint.contMDiff_coe.comp contDiff_fst.contMDiff).prodMk
    (OnePoint.contMDiff_coe.comp contDiff_snd.contMDiff)
/-- The affine inclusion `ℂ × ℂ → OnePoint ℂ × OnePoint ℂ` is `ω`-analytic on `affineOmegaSet`. -/
theorem contMDiffOn_coeProd :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p : ℂ × ℂ ↦ ((p.1 : OnePoint ℂ), (p.2 : OnePoint ℂ))) affineOmegaSet :=
  contMDiff_coeProd.contMDiffOn
/-- A map into `OmegaDomain` agreeing locally near `x` with `fun y ↦ ((f y).1, (f y).2)` for a
`C^n` map `f : E → ℂ × ℂ` is `C^n` at `x`. -/
theorem contMDiffAt_omegaDomain_of_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ × ℂ} {g : E → OmegaDomain} {x : E} {n : ℕ∞ω}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) n f x)
    (hg : (OmegaDomain.val ∘ g) =ᶠ[𝓝 x]
      fun y ↦ (((f y).1 : OnePoint ℂ), ((f y).2 : OnePoint ℂ))) :
    ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ)) n g x := by
  rw [← OmegaDomain.contMDiffAt_val_comp_iff]
  exact ((contMDiff_coeProd.of_le le_top).contMDiffAt.comp x hf).congr_of_eventuallyEq hg
/-- Affine slice embedding from `affineOmegaOpens` into `OmegaDomain`. -/
@[expose] def affineSlice (p : affineOmegaOpens) : OmegaDomain := coeProdOmega p.1.1 p.1.2 p.2
@[simp] theorem val_affineSlice (p : affineOmegaOpens) :
    (affineSlice p : OnePoint ℂ × OnePoint ℂ) = ((p.1.1 : OnePoint ℂ), (p.1.2 : OnePoint ℂ)) := rfl
/-- `affineSlice` is complex-analytic on `affineOmegaOpens`. -/
theorem contMDiff_affineSlice : ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω affineSlice := by
  rw [← OmegaDomain.contMDiff_val_comp_iff]; exact contMDiff_coeProd.comp contMDiff_subtype_val
/-- `affineSlice` is an open embedding into `OmegaDomain`. -/
theorem isOpenEmbedding_affineSlice : Topology.IsOpenEmbedding affineSlice :=
  Topology.IsOpenEmbedding.of_comp affineSlice isOpen_omegaSet.isOpenEmbedding_subtypeVal
    (((OnePoint.isOpenEmbedding_coe (X := ℂ)).prodMap (OnePoint.isOpenEmbedding_coe (X := ℂ))).comp
      isOpen_affineOmegaSet.isOpenEmbedding_subtypeVal)

/-- Embed `(u, v) ∈ ℂ × ℂ` with `u * v ≠ 1` into `OmegaDomain` via `(invChart.symm u,
invChart.symm v)` around `(∞, ∞)`. -/
@[expose] def invChartProdOmega (u v : ℂ) (huv : u * v ≠ 1) : OmegaDomain :=
  OmegaDomain.mk (OnePoint.invChart.symm u, OnePoint.invChart.symm v) (by
    rw [← invOnePoint_coe_eq_invChart_symm, ← invOnePoint_coe_eq_invChart_symm,
      mem_omegaSet_iff, invOnePoint_invOnePoint]
    exact fun h ↦ (mem_omegaSet_comm.mp (mem_omegaSet_coe_coe_iff.mpr huv)) h.symm)
@[simp] theorem val_invChartProdOmega (u v : ℂ) (huv : u * v ≠ 1) :
    (invChartProdOmega u v huv : OnePoint ℂ × OnePoint ℂ) =
      (OnePoint.invChart.symm u, OnePoint.invChart.symm v) := rfl
private theorem contMDiff_invChartProd :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p : ℂ × ℂ ↦ (OnePoint.invChart.symm p.1, OnePoint.invChart.symm p.2)) :=
  (OnePoint.contMDiff_invChart_symm.comp contDiff_fst.contMDiff).prodMk
    (OnePoint.contMDiff_invChart_symm.comp contDiff_snd.contMDiff)
/-- A map into `OmegaDomain` agreeing locally near `x` with `(invChart.symm (f y).1,
invChart.symm (f y).2)` for a `C^n` map `f : E → ℂ × ℂ` is `C^n` at `x`. -/
theorem contMDiffAt_omegaDomain_of_invChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ × ℂ} {g : E → OmegaDomain} {x : E} {n : ℕ∞ω}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) n f x)
    (hg : (OmegaDomain.val ∘ g) =ᶠ[𝓝 x]
      fun y ↦ (OnePoint.invChart.symm (f y).1, OnePoint.invChart.symm (f y).2)) :
    ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ)) n g x := by
  rw [← OmegaDomain.contMDiffAt_val_comp_iff]
  exact ((contMDiff_invChartProd.of_le le_top).contMDiffAt.comp x hf).congr_of_eventuallyEq hg
private theorem contMDiffAt_chart_comp {c : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (hc : c = OnePoint.affineChart ∨ c = OnePoint.invChart) {coord : OmegaDomain → OnePoint ℂ}
    (hcoord : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω coord) {p₀ : OmegaDomain}
    (hp : coord p₀ ∈ c.source) :
    ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun p ↦ c (coord p)) p₀ :=
  (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hp).comp p₀ (hcoord p₀)
/-- Affine chart on the first coordinate of `OmegaDomain` is complex-analytic off `∞`. -/
theorem contMDiffAt_affineChart_fst {p₀ : OmegaDomain} (hp : p₀.fst ≠ (∞ : OnePoint ℂ)) :
    ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun p : OmegaDomain ↦ OnePoint.affineChart p.fst) p₀ :=
  contMDiffAt_chart_comp (Or.inl rfl) OmegaDomain.contMDiff_fst (by simpa using hp)
/-- Affine chart on the second coordinate of `OmegaDomain` is complex-analytic off `∞`. -/
theorem contMDiffAt_affineChart_snd {p₀ : OmegaDomain} (hp : p₀.snd ≠ (∞ : OnePoint ℂ)) :
    ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun p : OmegaDomain ↦ OnePoint.affineChart p.snd) p₀ :=
  contMDiffAt_chart_comp (Or.inl rfl) OmegaDomain.contMDiff_snd (by simpa using hp)
/-- Inverted chart on the first coordinate of `OmegaDomain` is complex-analytic off `0`. -/
theorem contMDiffAt_invChart_fst {p₀ : OmegaDomain} (hp : p₀.fst ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun p : OmegaDomain ↦ OnePoint.invChart p.fst) p₀ :=
  contMDiffAt_chart_comp (Or.inr rfl) OmegaDomain.contMDiff_fst (by simpa using hp)
/-- Inverted chart on the second coordinate of `OmegaDomain` is complex-analytic off `0`. -/
theorem contMDiffAt_invChart_snd {p₀ : OmegaDomain} (hp : p₀.snd ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun p : OmegaDomain ↦ OnePoint.invChart p.snd) p₀ :=
  contMDiffAt_chart_comp (Or.inr rfl) OmegaDomain.contMDiff_snd (by simpa using hp)
/-- In the inverted chart around `(∞, ∞)`, `invChart p.fst * invChart p.snd ≠ 1` whenever both
coordinates are nonzero. -/
theorem invChart_fst_mul_snd_ne_one {p : OmegaDomain}
    (h1 : p.fst ≠ ((0 : ℂ) : OnePoint ℂ)) (h2 : p.snd ≠ ((0 : ℂ) : OnePoint ℂ)) :
    OnePoint.invChart p.fst * OnePoint.invChart p.snd ≠ 1 := by
  have hm : (p.fst, p.snd) ∈ omegaSet := p.mem_omegaSet
  generalize p.fst = a at h1 hm ⊢; generalize p.snd = b at h2 hm ⊢
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> first | (simp; done) |
    (rename_i z w
     have hz : z ≠ 0 := fun h ↦ h1 (by simp [h])
     have hw : w ≠ 0 := fun h ↦ h2 (by simp [h])
     simp only [OnePoint.invChart_coe]; intro hmul; apply mem_omegaSet_coe_coe_iff.mp hm
     calc z * w = 1 * (z * w) := (one_mul _).symm
       _ = (z⁻¹ * w⁻¹) * (z * w) := by rw [hmul]
       _ = (z⁻¹ * z) * (w⁻¹ * w) := by ring
       _ = 1 := by rw [inv_mul_cancel₀ hz, inv_mul_cancel₀ hw, mul_one])
/-- Reconstructing `p ∈ OmegaDomain` from its inverted coordinates when both coordinates are
nonzero. -/
theorem invChart_symm_invChart_fst_snd {p : OmegaDomain}
    (h1 : p.fst ≠ ((0 : ℂ) : OnePoint ℂ)) (h2 : p.snd ≠ ((0 : ℂ) : OnePoint ℂ)) :
    (OnePoint.invChart.symm (OnePoint.invChart p.fst),
      OnePoint.invChart.symm (OnePoint.invChart p.snd)) = p.val :=
  Prod.ext (OnePoint.invChart.left_inv (by simpa using h1))
    (OnePoint.invChart.left_inv (by simpa using h2))

/-! ### 4. Fundamental symmetries $\mathcal{S}$ and $\mathcal{F}$ on $\Omega$ -/

/-- The swap involution $\mathcal{S}(z, w) = (w, z)$ on $\Omega$. -/
@[expose] def omegaSwap : OmegaDomain ≃ₘ^ω⟮𝓘(ℂ).prod 𝓘(ℂ), 𝓘(ℂ).prod 𝓘(ℂ)⟯ OmegaDomain where
  toFun p := OmegaDomain.mk (p.snd, p.fst) (mem_omegaSet_comm.mp p.mem_omegaSet)
  invFun p := OmegaDomain.mk (p.snd, p.fst) (mem_omegaSet_comm.mp p.mem_omegaSet)
  left_inv _ := OmegaDomain.ext rfl
  right_inv _ := OmegaDomain.ext rfl
  contMDiff_toFun := OmegaDomain.contMDiff_val_comp_iff.mp
    (OmegaDomain.contMDiff_snd.prodMk OmegaDomain.contMDiff_fst)
  contMDiff_invFun := OmegaDomain.contMDiff_val_comp_iff.mp
    (OmegaDomain.contMDiff_snd.prodMk OmegaDomain.contMDiff_fst)
@[simp] theorem omegaSwap_apply (p : OmegaDomain) :
    (omegaSwap p : OnePoint ℂ × OnePoint ℂ) = (p.snd, p.fst) := rfl
@[simp] theorem fst_omegaSwap (p : OmegaDomain) : (omegaSwap p).fst = p.snd := rfl
@[simp] theorem snd_omegaSwap (p : OmegaDomain) : (omegaSwap p).snd = p.fst := rfl
@[simp] theorem omegaSwap_symm_eq : omegaSwap.symm = omegaSwap := rfl
@[simp] theorem omegaSwap_omegaSwap (p : OmegaDomain) : omegaSwap (omegaSwap p) = p :=
  OmegaDomain.ext rfl

/-- The flip involution $\mathcal{F}(z, w) = (1/w, 1/z)$ on $\Omega$. -/
@[expose] def omegaFlip : OmegaDomain ≃ₘ^ω⟮𝓘(ℂ).prod 𝓘(ℂ), 𝓘(ℂ).prod 𝓘(ℂ)⟯ OmegaDomain where
  toFun p := OmegaDomain.mk (invOnePoint p.snd, invOnePoint p.fst) (by
    rw [mem_omegaSet_iff, invOnePoint_invOnePoint]; exact p.snd_ne_invOnePoint_fst.symm)
  invFun p := OmegaDomain.mk (invOnePoint p.snd, invOnePoint p.fst) (by
    rw [mem_omegaSet_iff, invOnePoint_invOnePoint]; exact p.snd_ne_invOnePoint_fst.symm)
  left_inv p := OmegaDomain.ext (Prod.ext (invOnePoint_invOnePoint _) (invOnePoint_invOnePoint _))
  right_inv p := OmegaDomain.ext (Prod.ext (invOnePoint_invOnePoint _) (invOnePoint_invOnePoint _))
  contMDiff_toFun := OmegaDomain.contMDiff_val_comp_iff.mp
    ((contMDiff_invOnePoint.comp OmegaDomain.contMDiff_snd).prodMk
      (contMDiff_invOnePoint.comp OmegaDomain.contMDiff_fst))
  contMDiff_invFun := OmegaDomain.contMDiff_val_comp_iff.mp
    ((contMDiff_invOnePoint.comp OmegaDomain.contMDiff_snd).prodMk
      (contMDiff_invOnePoint.comp OmegaDomain.contMDiff_fst))
@[simp] theorem omegaFlip_apply (p : OmegaDomain) :
    (omegaFlip p : OnePoint ℂ × OnePoint ℂ) = (invOnePoint p.snd, invOnePoint p.fst) := rfl
@[simp] theorem fst_omegaFlip (p : OmegaDomain) : (omegaFlip p).fst = invOnePoint p.snd := rfl
@[simp] theorem snd_omegaFlip (p : OmegaDomain) : (omegaFlip p).snd = invOnePoint p.fst := rfl
@[simp] theorem omegaFlip_symm_eq : omegaFlip.symm = omegaFlip := rfl
@[simp] theorem omegaFlip_omegaFlip (p : OmegaDomain) : omegaFlip (omegaFlip p) = p :=
  OmegaDomain.ext (Prod.ext (invOnePoint_invOnePoint _) (invOnePoint_invOnePoint _))
/-- `omegaSwap` and `omegaFlip` commute on `OmegaDomain`. -/
theorem omegaSwap_omegaFlip (p : OmegaDomain) : omegaSwap (omegaFlip p) = omegaFlip (omegaSwap p) :=
  OmegaDomain.ext rfl

end

end Papers.arxiv_2312_12931

end
