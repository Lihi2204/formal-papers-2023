module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2306_00847.Basic

import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Cassels' Inhomogeneous Transference Principle for `arXiv:2306.00847v2`

This module formalizes Subsection 3.2 (`\label{thm_trasf}` and `\label{cor_trasf}`) of Taehyeong
Kim, *On a Kurzweil type theorem via ubiquity* (`arXiv:2306.00847v2`), together with self-contained
torus fundamental-domain volume preservation, Kneser/Dyson $e$-transform sumset bounds on
$(\mathbb{Z}/p\mathbb{Z})^d$, and dyadic grid mesh helpers used in the Section 4 ubiquity
construction:

- **Cassels' inhomogeneous transference principle (`cassels_transference`)**:
  proves that if $A \in M_{m,n}(\mathbb{R})$ ($m, n \ge 1$) has no nonzero integer solution
  $q \in \mathbb{Z}^n \setminus \{0\}$ to $\|A q\|_{\mathbb{Z}} < C$ and $\|q\| < X$, then for
  every $b \in \mathbb{R}^m$ there exists $q \in \mathbb{Z}^n$ with
  $\|A q - b\|_{\mathbb{Z}} \le \frac{1}{2}(h + 1) C$ and $\|q\| \le \frac{1}{2}(h + 1) X$,
  where $h = X^{-n} C^{-m}$.
- **Dyadic return-scale inhomogeneous transference (`return_scale_transference`)**: specializes
  Cassels' transference principle to a scale
  $\ell \in L(\varepsilon)$ of the $\varepsilon$-return set of $A$.

## Main declarations

- `torusProjIdx`, `volume_torusProjIdx_image_of_injOn`: quotient projection $\mathbb{R}^\iota \to
  (\mathbb{R}/\mathbb{Z})^\iota$ and volume preservation on injective measurable sets.
- `dyadicGridCube`, `pairwiseDisjoint_dyadicGridCube`, `dyadicGridCube_subset_Ico`,
  `iUnion_dyadicGridCube_eq`: half-open dyadic grid cubes partitioning $[0, 1)^d$.
- `cassels_transference`: Cassels' inhomogeneous transference principle.
- `return_scale_transference`: dyadic return-scale transference corollary.

## Source correspondence

- `main.tex` (`\label{thm_trasf}`,
  lines 626–652): `cassels_transference`, `return_scale_transference`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Pointwise Topology
open Filter Function MeasureTheory Set

noncomputable section

/-! ### Torus Quotient Volume Preservation and Dyadic Grid Partitions -/

/-- Canonical coordinatewise quotient projection `ℝ^ι → (ℝ ⧸ ℤ)^ι`. -/
def torusProjIdx {ι : Type*} (x : ι → ℝ) : UnitAddTorus ι :=
  fun k ↦ (x k : UnitAddCircle)

lemma torusProjIdx_sub {ι : Type*} (x y : ι → ℝ) :
    torusProjIdx (x - y) = torusProjIdx x - torusProjIdx y := by
  ext k; simp [torusProjIdx]

lemma continuous_torusProjIdx {ι : Type*} : Continuous (@torusProjIdx ι) :=
  continuous_pi fun k ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply k)

/-- If `torusProjIdx` is injective on a measurable set `V ⊆ ℝ^ι`, then the product Haar measure
of `torusProjIdx '' V` in `(ℝ ⧸ ℤ)^ι` equals the Lebesgue volume of `V`. -/
theorem volume_torusProjIdx_image_of_injOn {ι : Type*} [Fintype ι]
    {V : Set (ι → ℝ)} (hV_meas : MeasurableSet V)
    (hinj : Set.InjOn torusProjIdx V) :
    (volume : Measure (UnitAddTorus ι)) (torusProjIdx '' V) = volume V := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : ι ↦ (0 : ℝ))
  let W : (ι → ℤ) → Set (ι → ℝ) := fun z ↦
    {y : ι → ℝ | (∀ k, y k ∈ Set.Ioc (0 : ℝ) 1) ∧ y + (fun k ↦ (z k : ℝ)) ∈ V}
  have hW_sub : ∀ z : ι → ℤ, W z ⊆ {y : ι → ℝ | ∀ k, y k ∈ Set.Ioc (0 : ℝ) 1} :=
    fun z _ hy ↦ hy.1
  have hW_meas : ∀ z : ι → ℤ, MeasurableSet (W z) := fun z ↦ by
    have heq : W z = (Set.pi Set.univ fun _ : ι ↦ Set.Ioc (0 : ℝ) 1) ∩
        (fun y : ι → ℝ ↦ y + fun k ↦ (z k : ℝ)) ⁻¹' V := by
      ext y; simp [W]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).inter (measurable_add_const _ hV_meas)
  have hW_disj : Pairwise (Disjoint on W) := by
    intro z₁ z₂ hne
    change Disjoint (W z₁) (W z₂)
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hproj : torusProjIdx (y + fun k ↦ (z₁ k : ℝ)) =
        torusProjIdx (y + fun k ↦ (z₂ k : ℝ)) := by
      ext k
      simp only [torusProjIdx, Pi.add_apply, QuotientAddGroup.eq_iff_sub_mem,
        AddSubgroup.mem_zmultiples_iff]
      exact ⟨z₁ k - z₂ k, by simp [zsmul_eq_mul]⟩
    have heq := hinj hy₁.2 hy₂.2 hproj
    apply hne; ext k
    have hk := congr_fun heq k
    simp only [Pi.add_apply, add_right_inj, Int.cast_inj] at hk
    exact hk
  have hW_vol : ∀ z : ι → ℤ, volume (W z) = volume (V ∩ {x : ι → ℝ |
      ∀ k, x k - (z k : ℝ) ∈ Set.Ioc (0 : ℝ) 1}) := fun z ↦ by
    have hpre : (fun y : ι → ℝ ↦ y + fun k ↦ (z k : ℝ)) ⁻¹'
        (V ∩ {x : ι → ℝ | ∀ k, x k - (z k : ℝ) ∈ Set.Ioc (0 : ℝ) 1}) = W z := by
      ext y
      simp only [mem_preimage, mem_inter_iff, Pi.add_apply, add_sub_cancel_right, W,
        mem_ofPred_eq]
      exact and_comm
    rw [← hpre, measure_preimage_add_right]
  have hV_part : (⋃ z : ι → ℤ, V ∩ {x : ι → ℝ |
      ∀ k, x k - (z k : ℝ) ∈ Set.Ioc (0 : ℝ) 1}) = V := by
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ ?_
    refine mem_iUnion.2 ⟨fun k ↦ ⌈x k⌉ - 1, hx, fun k ↦ ?_⟩
    simp only [Int.cast_sub, Int.cast_one, Set.mem_Ioc]
    exact ⟨by linarith [Int.ceil_lt_add_one (x k)], by linarith [Int.le_ceil (x k)]⟩
  have hV_part_disj : Pairwise (Disjoint on fun z : ι → ℤ ↦
      V ∩ {x : ι → ℝ | ∀ k, x k - (z k : ℝ) ∈ Set.Ioc (0 : ℝ) 1}) := by
    intro z₁ z₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
    apply hne; ext k
    have h1 := hx₁ k; have h2 := hx₂ k
    rw [Set.mem_Ioc] at h1 h2
    have h1' : z₁ k < z₂ k + 1 := by
      exact_mod_cast (by linarith [h1.1, h2.2] : (z₁ k : ℝ) < z₂ k + 1)
    have h2' : z₂ k < z₁ k + 1 := by
      exact_mod_cast (by linarith [h2.1, h1.2] : (z₂ k : ℝ) < z₁ k + 1)
    omega
  have hV_part_meas : ∀ z : ι → ℤ,
      MeasurableSet (V ∩ {x : ι → ℝ | ∀ k, x k - (z k : ℝ) ∈ Set.Ioc (0 : ℝ) 1}) := fun z ↦ by
    have heq : {x : ι → ℝ | ∀ k, x k - (z k : ℝ) ∈ Set.Ioc (0 : ℝ) 1} =
        (fun x : ι → ℝ ↦ x - fun k ↦ (z k : ℝ)) ⁻¹'
          (Set.pi Set.univ fun _ : ι ↦ Set.Ioc (0 : ℝ) 1) := by ext x; simp
    rw [heq]
    exact hV_meas.inter ((measurable_sub_const _).comp measurable_id
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc))
  have himg_eq : torusProjIdx '' V =
      e ⁻¹' {y : {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)} |
        y.1 ∈ ⋃ z : ι → ℤ, W z} := by
    ext u
    simp only [mem_image, mem_preimage, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, hxV, rfl⟩
      let z : ι → ℤ := fun k ↦ ⌈x k⌉ - 1
      let y : ι → ℝ := fun k ↦ x k - (z k : ℝ)
      have hy_ioc : ∀ k, y k ∈ Set.Ioc (0 : ℝ) (0 + 1) := fun k ↦ by
        simp only [y, z, Int.cast_sub, Int.cast_one, zero_add, Set.mem_Ioc]
        exact ⟨by linarith [Int.ceil_lt_add_one (x k)], by linarith [Int.le_ceil (x k)]⟩
      have he_eq : e (torusProjIdx x) = ⟨y, hy_ioc⟩ := by
        apply e.symm.injective; ext k
        have hk' : (((e (torusProjIdx x)).1 k : ℝ) : UnitAddCircle) = (x k : UnitAddCircle) :=
          congr_fun (e.symm_apply_apply (torusProjIdx x)) k
        change (((e (torusProjIdx x)).1 k : ℝ) : UnitAddCircle) = (y k : UnitAddCircle)
        rw [hk', QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
        exact ⟨⌈x k⌉ - 1, by simp [y, z, zsmul_eq_mul]⟩
      rw [he_eq]
      refine ⟨z, fun k ↦ by simpa using hy_ioc k, ?_⟩
      convert hxV using 1; ext k; simp [y]
    · rintro ⟨z, hyW⟩
      refine ⟨(e u).1 + fun k ↦ (z k : ℝ), hyW.2, ?_⟩
      ext k
      have hk' : (((e u).1 k : ℝ) : UnitAddCircle) = u k := congr_fun (e.symm_apply_apply u) k
      change (((e u).1 k + (z k : ℝ) : ℝ) : UnitAddCircle) = u k
      rw [← hk', QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      exact ⟨z k, by simp [zsmul_eq_mul]⟩
  let ePi : UnitAddTorus ι ≃ᵐ (ι → Set.Ioc (0 : ℝ) (0 + 1)) :=
    MeasurableEquiv.piCongrRight fun _ : ι ↦ AddCircle.measurableEquivIoc 1 0
  have hePi_map : (volume : Measure (UnitAddTorus ι)).map ePi =
      Measure.pi fun _ : ι ↦ (volume : Measure ℝ).comap Subtype.val := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    change (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle).map
      (fun x k ↦ (AddCircle.measurableEquivIoc 1 0) (x k)) = _
    refine (Measure.pi_map_pi fun _ ↦
      (AddCircle.measurableEquivIoc 1 0).measurable.aemeasurable).trans ?_
    congr 1; funext _
    have hvol1 : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
      symm; simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    rw [hvol1]
    exact (AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := (0 : ℝ))).map_eq
  have : IsFiniteMeasure ((volume : Measure ℝ).comap
      (Subtype.val : Set.Ioc (0 : ℝ) (0 + 1) → ℝ)) :=
    ⟨by
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun _ ↦ measurableSet_Ioc.subtype_image) _ MeasurableSet.univ]
      have heq : Subtype.val '' (Set.univ : Set (Set.Ioc (0 : ℝ) (0 + 1))) = Set.Ioc 0 1 := by
        ext x; simp
      rw [heq, Real.volume_Ioc]; norm_num⟩
  let valDom : {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)} → ι → ℝ := Subtype.val
  have hvalDom_inj : Function.Injective valDom := Subtype.val_injective
  let eSub : {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)} ≃ᵐ
      Set.pi Set.univ (fun _ : ι ↦ Set.Ioc (0 : ℝ) (0 + 1)) :=
    { toEquiv := Equiv.subtypeEquivRight fun _ ↦ ⟨fun h k _ ↦ h k, fun h k ↦ h k trivial⟩
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  have hvalDom_img : ∀ U : Set {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)},
      MeasurableSet U → MeasurableSet (valDom '' U) := fun U hU ↦ by
    have himg : valDom '' U = Subtype.val '' (eSub '' U) := by
      ext x; simp only [valDom, mem_image, Subtype.exists]
      constructor
      · rintro ⟨a, ha, haU, rfl⟩; exact ⟨a, fun k _ ↦ ha k, ⟨a, ha, haU, rfl⟩, rfl⟩
      · rintro ⟨a, ha, ⟨b, hb, hbU, hbe⟩, rfl⟩
        have hab : b = a := congr_arg Subtype.val hbe
        subst hab; exact ⟨b, hb, hbU, rfl⟩
    rw [himg]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).subtype_image
      (eSub.measurableEmbedding.measurableSet_image.mpr hU)
  have hcomap_map : ((volume : Measure (ι → ℝ)).comap valDom).map
        MeasurableEquiv.subtypePiEquivPi =
      Measure.pi fun _ : ι ↦ (volume : Measure ℝ).comap Subtype.val := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hs_pre : MeasurableSet (MeasurableEquiv.subtypePiEquivPi ⁻¹' Set.pi Set.univ s) :=
      MeasurableEquiv.subtypePiEquivPi.measurable (MeasurableSet.univ_pi hs)
    rw [MeasurableEquiv.map_apply,
      Measure.comap_apply valDom hvalDom_inj hvalDom_img (volume : Measure (ι → ℝ)) hs_pre]
    have hval_pi : valDom '' (MeasurableEquiv.subtypePiEquivPi ⁻¹' Set.pi Set.univ s) =
        Set.pi Set.univ (fun k ↦ Subtype.val '' s k) := by
      ext x; simp only [valDom, mem_image, mem_preimage, mem_univ_pi]
      constructor
      · rintro ⟨⟨y, hy_ioc⟩, hy_s, rfl⟩ k; exact ⟨⟨y k, hy_ioc k⟩, hy_s k, rfl⟩
      · intro hx
        choose b hb_s hb_eq using hx
        refine ⟨⟨x, fun k ↦ hb_eq k ▸ (b k).2⟩, fun k ↦ ?_, rfl⟩
        have hev : MeasurableEquiv.subtypePiEquivPi ⟨x, fun k ↦ hb_eq k ▸ (b k).2⟩ k =
            ⟨x k, hb_eq k ▸ (b k).2⟩ := rfl
        have hbk : (⟨x k, hb_eq k ▸ (b k).2⟩ : Set.Ioc (0 : ℝ) (0 + 1)) = b k :=
          Subtype.ext (hb_eq k).symm
        rw [hev, hbk]; exact hb_s k
    rw [hval_pi, volume_pi_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (Measure.comap_apply _ Subtype.val_injective
      (fun _ ↦ measurableSet_Ioc.subtype_image) (volume : Measure ℝ) (hs k)).symm
  have hsub_meas : MeasurableSet
      {y : {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)} | y.1 ∈ ⋃ z : ι → ℤ, W z} :=
    measurable_subtype_coe (MeasurableSet.iUnion hW_meas)
  have hsub2_meas : MeasurableSet (MeasurableEquiv.subtypePiEquivPi.symm ⁻¹'
      {y : {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)} | y.1 ∈ ⋃ z : ι → ℤ, W z}) :=
    MeasurableEquiv.subtypePiEquivPi.symm.measurable hsub_meas
  have hpre_eq : e ⁻¹' {y : {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)} |
      y.1 ∈ ⋃ z : ι → ℤ, W z} =
      ePi ⁻¹' (MeasurableEquiv.subtypePiEquivPi.symm ⁻¹'
        {y : {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)} |
          y.1 ∈ ⋃ z : ι → ℤ, W z}) := rfl
  rw [himg_eq, hpre_eq, ← Measure.map_apply ePi.measurable hsub2_meas, hePi_map,
    ← hcomap_map, Measure.map_apply MeasurableEquiv.subtypePiEquivPi.measurable hsub2_meas,
    ← Set.preimage_comp, MeasurableEquiv.symm_comp_self, Set.preimage_id,
    Measure.comap_apply valDom hvalDom_inj hvalDom_img (volume : Measure (ι → ℝ)) hsub_meas]
  have hcoe_img : (Subtype.val : {x : ι → ℝ // ∀ k, x k ∈ Set.Ioc (0 : ℝ) (0 + 1)} → ι → ℝ) ''
      {y | y.1 ∈ ⋃ z : ι → ℤ, W z} = ⋃ z : ι → ℤ, W z := by
    ext y; simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
    rcases mem_iUnion.mp h with ⟨z, hz⟩
    intro k; simpa using hW_sub z hz k
  rw [hcoe_img, measure_iUnion hW_disj hW_meas]
  simp_rw [hW_vol]
  rw [← measure_iUnion hV_part_disj hV_part_meas, hV_part]

/-- Half-open dyadic grid cube `∏_{i} [a_i / 2^k, (a_i + 1) / 2^k)` in `ℝ^d`. -/
def dyadicGridCube {d : ℕ} (k : ℕ) (a : Fin d → Fin (2 ^ k)) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i : Fin d,
    ((a i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ x i ∧ x i < (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k}

theorem dyadicGridCube_def {d : ℕ} (k : ℕ) (a : Fin d → Fin (2 ^ k)) :
    dyadicGridCube k a =
      {x : Fin d → ℝ | ∀ i : Fin d,
        ((a i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ x i ∧ x i < (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k} :=
  rfl

lemma pairwiseDisjoint_dyadicGridCube {d : ℕ} (k : ℕ) :
    Pairwise (Disjoint on (@dyadicGridCube d k)) := by
  intro a₁ a₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne; ext i
  have h1 := hx₁ i; have h2 := hx₂ i
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt1 : ((a₁ i : ℕ) : ℝ) < (((a₂ i : ℕ) + 1 : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right h2k_pos).mp (h1.1.trans_lt h2.2)
  have hlt2 : ((a₂ i : ℕ) : ℝ) < (((a₁ i : ℕ) + 1 : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right h2k_pos).mp (h2.1.trans_lt h1.2)
  have h1' : (a₁ i : ℕ) < (a₂ i : ℕ) + 1 := by exact_mod_cast hlt1
  have h2' : (a₂ i : ℕ) < (a₁ i : ℕ) + 1 := by exact_mod_cast hlt2
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp h1') (Nat.lt_succ_iff.mp h2')

lemma dyadicGridCube_subset_Ico {d : ℕ} (k : ℕ) (a : Fin d → Fin (2 ^ k)) :
    dyadicGridCube k a ⊆ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
  intro x hx i _
  have hi := hx i
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have ha_le : (((a i : ℕ) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt (a i).isLt
  exact ⟨(div_nonneg (Nat.cast_nonneg _) h2k_pos.le).trans hi.1,
    hi.2.trans_le ((div_le_one h2k_pos).mpr ha_le)⟩

lemma iUnion_dyadicGridCube_eq {d : ℕ} (k : ℕ) :
    (⋃ a : Fin d → Fin (2 ^ k), dyadicGridCube k a) =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
  refine subset_antisymm (iUnion_subset fun a ↦ dyadicGridCube_subset_Ico k a) fun x hx ↦ ?_
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcoord : ∀ i : Fin d, ∃ n : Fin (2 ^ k),
      ((n : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ x i ∧ x i < (((n : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    intro i; obtain ⟨hx0, hx1⟩ := hx i trivial
    let n : ℕ := Nat.floor (x i * (2 : ℝ) ^ k)
    have hn_lt : n < 2 ^ k := by
      rw [Nat.floor_lt (mul_nonneg hx0 h2k_pos.le)]
      simpa using mul_lt_mul_of_pos_right hx1 h2k_pos
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ h2k_pos]; exact Nat.floor_le (mul_nonneg hx0 h2k_pos.le)
    · rw [lt_div_iff₀ h2k_pos]; push_cast; exact Nat.lt_floor_add_one _
  choose a ha using hcoord
  exact mem_iUnion.2 ⟨a, ha⟩

section TransferenceHelpers

private noncomputable def transferenceEquiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (C X : ℝ) (hC : C ≠ 0) (hX : X ≠ 0) :
    (Fin m ⊕ Fin n → ℝ) ≃ₗ[ℝ] (Fin m ⊕ Fin n → ℝ) where
  toFun z := Sum.elim
    (fun i ↦ C⁻¹ * (z (Sum.inl i) - ∑ j : Fin n, A i j * z (Sum.inr j)))
    (fun j ↦ X⁻¹ * z (Sum.inr j))
  invFun w := Sum.elim
    (fun i ↦ C * w (Sum.inl i) + ∑ j : Fin n, A i j * (X * w (Sum.inr j)))
    (fun j ↦ X * w (Sum.inr j))
  map_add' z₁ z₂ := by
    ext k; rcases k with i | j
    · simp only [Pi.add_apply, Sum.elim_inl, Finset.sum_add_distrib, mul_add]; ring
    · simp only [Pi.add_apply, Sum.elim_inr]; ring
  map_smul' r z := by
    ext k; rcases k with i | j
    · simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, RingHom.id_apply, mul_sub,
        Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun x _ ↦ by ring
    · simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inr, RingHom.id_apply]; ring
  left_inv z := by
    ext k; rcases k with i | j
    · simp only [Sum.elim_inl, Sum.elim_inr, mul_inv_cancel_left₀ hX, mul_inv_cancel_left₀ hC,
        sub_add_cancel]
    · simp only [Sum.elim_inr, mul_inv_cancel_left₀ hX]
  right_inv w := by
    ext k; rcases k with i | j
    · simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_right, inv_mul_cancel_left₀ hC]
    · simp only [Sum.elim_inr, inv_mul_cancel_left₀ hX]

private lemma det_transferenceEquiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {C X : ℝ} (hC : C ≠ 0) (hX : X ≠ 0) :
    LinearMap.det (transferenceEquiv A C X hC hX).toLinearMap = (C⁻¹) ^ m * (X⁻¹) ^ n := by
  let b := Pi.basisFun ℝ (Fin m ⊕ Fin n)
  rw [← LinearMap.det_toMatrix b]
  let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (C⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      (-(C⁻¹ • A)) (0 : Matrix (Fin n) (Fin m) ℝ) (X⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hmat : LinearMap.toMatrix b b (transferenceEquiv A C X hC hX).toLinearMap = M := by
    ext k₁ k₂; rcases k₁ with i₁ | j₁ <;> rcases k₂ with i₂ | j₂
    · simp [b, transferenceEquiv, M, Matrix.one_apply, eq_comm, Pi.single_apply]
    · simp only [b, transferenceEquiv, M, Matrix.fromBlocks_apply₁₂,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, zero_sub]
      rw [Finset.sum_eq_single j₂]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ j₂) hmem
    · simp [b, transferenceEquiv, M]
    · simp [b, transferenceEquiv, M, Matrix.one_apply, eq_comm, Pi.single_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, Matrix.det_one,
    Matrix.det_one, Fintype.card_fin, Fintype.card_fin]
  simp

private lemma kneser_zmod_pi :
    ∀ (d : ℕ) {p : ℕ} (_hp : p.Prime) [Fact p.Prime] (A B : Finset (Fin d → ZMod p)),
      A.Nonempty → B.Nonempty → A + B ≠ Finset.univ →
      A.card + B.card - p ^ (d - 1) ≤ (A + B).card
  | 0, p, _hp, _, A, B, hA, hB, hne => by
    exfalso; apply hne; ext g
    simp only [Finset.mem_univ, iff_true, Finset.mem_add]
    obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
    exact ⟨a, ha, b, hb, Subsingleton.elim _ _⟩
  | d' + 1, p, hp, _, A, B, hA, hB, hne => by
    suffices hstrong : ∀ (n_B : ℕ) (A B : Finset (Fin (d' + 1) → ZMod p)),
        B.card = n_B → A.Nonempty → B.Nonempty → A + B ≠ Finset.univ →
        A.card + B.card - p ^ d' ≤ (A + B).card from
      hstrong B.card A B rfl hA hB hne
    intro n_B
    induction n_B using Nat.strong_induction_on with
    | ind n_B ih =>
      rintro A B rfl hA hB hne
      obtain ⟨b₀, hb₀⟩ := hB
      let B₀ : Finset (Fin (d' + 1) → ZMod p) := -b₀ +ᵥ B
      have h0B₀ : (0 : Fin (d' + 1) → ZMod p) ∈ B₀ :=
        Finset.mem_vadd_finset.mpr ⟨b₀, hb₀, neg_add_cancel b₀⟩
      have hB₀_card : B₀.card = B.card := Finset.card_vadd_finset _ _
      have hsum_vadd : A + B₀ = -b₀ +ᵥ (A + B) := by
        ext x; simp only [B₀, Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add]
        constructor
        · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨a, ha, -b₀ + b, ⟨b, hb, rfl⟩, by abel⟩
      have hsum_card : (A + B₀).card = (A + B).card := by rw [hsum_vadd, Finset.card_vadd_finset]
      have hsum_ne : A + B₀ ≠ Finset.univ := by
        intro huniv; apply hne; ext x; simp only [Finset.mem_univ, iff_true]
        have hx : -b₀ + x ∈ A + B₀ := by rw [huniv]; exact Finset.mem_univ _
        rw [hsum_vadd, Finset.mem_vadd_finset] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        have hxy : y = x := by
          simpa [vadd_eq_add, add_neg_cancel_left] using congr_arg (fun z ↦ b₀ + z) hyx
        rwa [← hxy]
      rw [← hB₀_card, ← hsum_card]
      by_cases hB₀_eq : B₀ = {0}
      · have hAB : A + B₀ = A := by rw [hB₀_eq]; exact add_zero A
        have h1 : 1 ≤ p ^ d' := Nat.one_le_pow d' p hp.pos
        rw [hAB, hB₀_eq, Finset.card_singleton]; omega
      · have hex_b : ∃ b ∈ B₀, b ≠ 0 := by
          by_contra! hall; apply hB₀_eq
          exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h0B₀, hall⟩
        obtain ⟨b, hb_mem, hb_ne⟩ := hex_b
        by_cases hshift : ∃ a₀ ∈ A, a₀ + b ∉ A
        · obtain ⟨a₀, ha₀, ha₀b⟩ := hshift
          let A' := (Finset.addDysonETransform a₀ (A, B₀)).1
          let B' := (Finset.addDysonETransform a₀ (A, B₀)).2
          have h0B' : (0 : Fin (d' + 1) → ZMod p) ∈ B' := by
            simp only [B', Finset.addDysonETransform_snd, Finset.mem_inter,
              Finset.mem_vadd_finset, vadd_eq_add]
            exact ⟨h0B₀, a₀, ha₀, neg_add_cancel a₀⟩
          have hb_not_B' : b ∉ B' := by
            simp only [B', Finset.addDysonETransform_snd, Finset.mem_inter,
              Finset.mem_vadd_finset, vadd_eq_add, not_and]
            rintro _ ⟨a, ha, hab⟩; apply ha₀b
            have : a = a₀ + b := by
              simpa [add_neg_cancel_left] using congr_arg (fun z ↦ a₀ + z) hab
            rwa [← this]
          have hB'_lt : B'.card < B₀.card :=
            Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsub ↦ hb_not_B' (hsub hb_mem)⟩
          have hsub' : A' + B' ⊆ A + B₀ := Finset.addDysonETransform.subset (e := a₀) (x := (A, B₀))
          have hcard' : A'.card + B'.card = A.card + B₀.card :=
            Finset.addDysonETransform.card (e := a₀) (x := (A, B₀))
          have hne' : A' + B' ≠ Finset.univ := fun huniv ↦ hsum_ne
            (Finset.eq_univ_iff_forall.mpr fun x ↦ hsub' (huniv ▸ Finset.mem_univ x))
          have hih := ih B'.card (hB₀_card ▸ hB'_lt) A' B' rfl
            (hA.mono Finset.subset_union_left) ⟨0, h0B'⟩ hne'
          have hle_sum : (A' + B').card ≤ (A + B₀).card := Finset.card_le_card hsub'
          omega
        · push Not at hshift
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb_ne
          simp only [Pi.zero_apply] at hi₀
          let π : (Fin (d' + 1) → ZMod p) → (Fin d' → ZMod p) := fun g j ↦
            g (i₀.succAbove j) - (g i₀ * (b i₀)⁻¹) * b (i₀.succAbove j)
          let lift : (Fin d' → ZMod p) → ZMod p → (Fin (d' + 1) → ZMod p) := fun y t ↦
            i₀.insertNth (t * b i₀) (fun j ↦ y j + t * b (i₀.succAbove j))
          have hπ_add : ∀ g₁ g₂, π (g₁ + g₂) = π g₁ + π g₂ := fun g₁ g₂ ↦ by
            ext j; simp only [π, Pi.add_apply]; ring
          have hπ_lift : ∀ y t, π (lift y t) = y := fun y t ↦ by
            ext j; simp only [π, lift, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            rw [mul_assoc t (b i₀), mul_inv_cancel₀ hi₀, mul_one, add_sub_cancel_right]
          have hlift_π : ∀ g, lift (π g) (g i₀ * (b i₀)⁻¹) = g := fun g ↦ by
            ext j; refine i₀.succAboveCases ?_ ?_ j
            · simp only [lift, Fin.insertNth_apply_same]
              rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
            · intro k; simp only [π, lift, Fin.insertNth_apply_succAbove]; ring
          have hlift_smul : ∀ y t, lift y t = lift y 0 + t • b := fun y t ↦ by
            ext j; refine i₀.succAboveCases ?_ ?_ j
            · simp [lift]
            · intro k; simp [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hA_nat_smul : ∀ (m : ℕ) (a : Fin (d' + 1) → ZMod p),
              a ∈ A → a + (m : ZMod p) • b ∈ A := by
            intro m; induction m with
            | zero => intro a ha; simpa using ha
            | succ m ihm =>
              intro a ha; have h1 := hshift _ (ihm a ha)
              convert h1 using 1; push_cast; rw [add_smul, one_smul, add_assoc]
          have hA_smul : ∀ (a : Fin (d' + 1) → ZMod p), a ∈ A → ∀ t : ZMod p, a + t • b ∈ A := by
            intro a ha t; rw [← ZMod.natCast_zmod_val t]; exact hA_nat_smul t.val a ha
          have hA_mem_iff : ∀ g, g ∈ A ↔ π g ∈ A.image π := by
            intro g; refine ⟨fun hg ↦ Finset.mem_image_of_mem π hg, fun hmem ↦ ?_⟩
            obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp hmem
            have hg1 : g = lift (π a) (g i₀ * (b i₀)⁻¹) := by rw [hpa, hlift_π]
            have ha1 : lift (π a) 0 = a + (-(a i₀ * (b i₀)⁻¹)) • b := by
              have h0 := hlift_π a; rw [hlift_smul] at h0
              simpa [add_assoc, ← add_smul] using
                congr_arg (fun z ↦ z + (-(a i₀ * (b i₀)⁻¹)) • b) h0
            rw [hg1, hlift_smul, ha1, add_assoc, ← add_smul]; exact hA_smul a ha _
          have hAB_mem_iff : ∀ x, x ∈ A + B₀ ↔ π x ∈ (A + B₀).image π := by
            intro x; refine ⟨fun hx ↦ Finset.mem_image_of_mem π hx, fun hmem ↦ ?_⟩
            obtain ⟨y, hy, hpy⟩ := Finset.mem_image.mp hmem
            obtain ⟨a, ha, b', hb', rfl⟩ := Finset.mem_add.mp hy
            have hx1 : x = lift (π (a + b')) (x i₀ * (b i₀)⁻¹) := by rw [hpy, hlift_π]
            have hy1 : lift (π (a + b')) 0 = (a + b') + (-((a + b') i₀ * (b i₀)⁻¹)) • b := by
              have h0 := hlift_π (a + b'); rw [hlift_smul] at h0
              simpa [add_assoc, ← add_smul] using
                congr_arg (fun z ↦ z + (-((a + b') i₀ * (b i₀)⁻¹)) • b) h0
            rw [hx1, hlift_smul, hy1, add_assoc, ← add_smul]
            have hsum_eq : (a + b') +
                (-((a + b') i₀ * (b i₀)⁻¹) + x i₀ * (b i₀)⁻¹) • b =
                (a + (-((a + b') i₀ * (b i₀)⁻¹) + x i₀ * (b i₀)⁻¹) • b) + b' := by abel
            rw [hsum_eq]; exact Finset.add_mem_add (hA_smul a ha _) hb'
          have hlift_inj : ∀ y, Function.Injective (lift y) := fun y t₁ t₂ h12 ↦ by
            have := congr_fun h12 i₀
            simp only [lift, Fin.insertNth_apply_same] at this
            exact mul_right_cancel₀ hi₀ this
          have hfiber_card : ∀ S : Finset (Fin (d' + 1) → ZMod p),
              (∀ g, g ∈ S ↔ π g ∈ S.image π) → S.card = (S.image π).card * p := by
            intro S hS_iff
            have hS_eq : S = (S.image π).biUnion (fun y ↦ Finset.univ.image (lift y)) := by
              ext g; rw [hS_iff g]
              simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨fun h ↦ ⟨π g, h, g i₀ * (b i₀)⁻¹, hlift_π g⟩, ?_⟩
              rintro ⟨y, ⟨a, ha, rfl⟩, t, rfl⟩; exact ⟨a, ha, (hπ_lift (π a) t).symm⟩
            conv_lhs => rw [hS_eq]
            rw [Finset.card_biUnion]
            · simp_rw [Finset.card_image_of_injective _ (hlift_inj _), Finset.card_univ,
                ZMod.card, Finset.sum_const, smul_eq_mul]
            · intro y₁ _ y₂ _ hyne
              rw [Function.onFun, Finset.disjoint_left]; rintro g hg₁ hg₂
              obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hg₁
              obtain ⟨t₂, _, ht12⟩ := Finset.mem_image.mp hg₂
              apply hyne
              calc y₁ = π (lift y₁ t₁) := (hπ_lift y₁ t₁).symm
                _ = π (lift y₂ t₂) := by rw [ht12]
                _ = y₂ := hπ_lift y₂ t₂
          have hB₀_le : B₀.card ≤ (B₀.image π).card * p := by
            have hB₀_sub : B₀ ⊆ (B₀.image π).biUnion (fun y ↦ Finset.univ.image (lift y)) := by
              intro g hg
              simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨π g, ⟨g, hg, rfl⟩, g i₀ * (b i₀)⁻¹, hlift_π g⟩
            calc B₀.card ≤ ((B₀.image π).biUnion (fun y ↦ Finset.univ.image (lift y))).card :=
                  Finset.card_le_card hB₀_sub
              _ ≤ ∑ y ∈ B₀.image π, (Finset.univ.image (lift y)).card := Finset.card_biUnion_le
              _ = (B₀.image π).card * p := by
                  simp_rw [Finset.card_image_of_injective _ (hlift_inj _), Finset.card_univ,
                    ZMod.card, Finset.sum_const, smul_eq_mul]
          have himg_sum : (A + B₀).image π = A.image π + B₀.image π := by
            ext y; simp only [Finset.mem_image, Finset.mem_add]
            constructor
            · rintro ⟨_, ⟨a, ha, b', hb', rfl⟩, rfl⟩
              exact ⟨π a, ⟨a, ha, rfl⟩, π b', ⟨b', hb', rfl⟩, (hπ_add a b').symm⟩
            · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩
              exact ⟨a + b', ⟨a, ha, b', hb', rfl⟩, hπ_add a b'⟩
          have himg_ne : A.image π + B₀.image π ≠ Finset.univ := by
            intro huniv; apply hsum_ne; ext g; simp only [Finset.mem_univ, iff_true]
            rw [hAB_mem_iff g, himg_sum, huniv]; exact Finset.mem_univ _
          have hB₀_ne : B₀.Nonempty := ⟨0, h0B₀⟩
          have hrec := kneser_zmod_pi d' hp (A.image π) (B₀.image π)
            (hA.image π) (hB₀_ne.image π) himg_ne
          rw [hfiber_card A hA_mem_iff, hfiber_card (A + B₀) hAB_mem_iff, himg_sum]
          rcases d' with _ | d''
          · exfalso; apply himg_ne; ext y
            simp only [Finset.mem_univ, iff_true, Finset.mem_add]
            obtain ⟨a, ha⟩ := hA.image π; obtain ⟨b', hb'⟩ := hB₀_ne.image π
            exact ⟨a, ha, b', hb', Subsingleton.elim _ _⟩
          · have hmul : ((A.image π).card + (B₀.image π).card - p ^ d'') * p ≤
                (A.image π + B₀.image π).card * p := Nat.mul_le_mul_right p hrec
            have hpow_eq : p ^ d'' * p = p ^ (d'' + 1) := by ring
            have hsub_mul : ((A.image π).card + (B₀.image π).card) * p - p ^ (d'' + 1) ≤
                (A.image π + B₀.image π).card * p := by
              rw [← hpow_eq, ← Nat.mul_sub_right_distrib]; exact hmul
            rw [add_mul] at hsub_mul; omega

private lemma kneser_zmod_pi_nsmul {d p : ℕ} (hp : p.Prime) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k)
    {A : Finset (Fin d → ZMod p)} (hA : A.Nonempty)
    (hkA : p ^ d < k * A.card - (k - 1) * p ^ (d - 1)) :
    Finset.image (fun f : Fin k → (Fin d → ZMod p) ↦ ∑ r : Fin k, f r)
      (Fintype.piFinset fun _ : Fin k ↦ A) = Finset.univ := by
  have hcard_lb : ∀ (m : ℕ), 1 ≤ m →
      min (p ^ d) (m * A.card - (m - 1) * p ^ (d - 1)) ≤
        (Finset.image (fun f : Fin m → (Fin d → ZMod p) ↦ ∑ r : Fin m, f r)
          (Fintype.piFinset fun _ : Fin m ↦ A)).card := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hsub1 : A ⊆ Finset.image (fun f : Fin 1 → (Fin d → ZMod p) ↦ ∑ r : Fin 1, f r)
          (Fintype.piFinset fun _ : Fin 1 ↦ A) := fun a ha ↦
        Finset.mem_image.mpr ⟨fun _ ↦ a, Fintype.mem_piFinset.mpr fun _ ↦ ha, by simp⟩
      have h1 : (1 * A.card - (1 - 1) * p ^ (d - 1) : ℕ) = A.card := by simp
      rw [h1]; exact (min_le_right _ _).trans (Finset.card_le_card hsub1)
    | succ m hm ih =>
      let S_m := Finset.image (fun f : Fin m → (Fin d → ZMod p) ↦ ∑ r : Fin m, f r)
        (Fintype.piFinset fun _ : Fin m ↦ A)
      let S_succ := Finset.image (fun f : Fin (m + 1) → (Fin d → ZMod p) ↦ ∑ r : Fin (m + 1), f r)
        (Fintype.piFinset fun _ : Fin (m + 1) ↦ A)
      have hS_m_ne : S_m.Nonempty := by
        obtain ⟨a, ha⟩ := hA
        exact ⟨∑ _ : Fin m, a, Finset.mem_image.mpr
          ⟨fun _ ↦ a, Fintype.mem_piFinset.mpr fun _ ↦ ha, rfl⟩⟩
      have hsub : S_m + A ⊆ S_succ := by
        intro x hx; rw [Finset.mem_add] at hx
        obtain ⟨s, hs, a, ha, rfl⟩ := hx; rw [Finset.mem_image] at hs
        obtain ⟨f, hf, rfl⟩ := hs; rw [Finset.mem_image]
        refine ⟨Fin.snoc f a, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
        · refine Fin.lastCases ?_ ?_ i
          · simpa using ha
          · intro j; simpa using Fintype.mem_piFinset.mp hf j
        · rw [Fin.sum_univ_castSucc]; simp
      by_cases hadd_univ : S_m + A = Finset.univ
      · have hsucc_univ : S_succ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
          hsub (hadd_univ ▸ Finset.mem_univ x)
        have hsucc_card : S_succ.card = p ^ d := by rw [hsucc_univ]; simp
        rw [hsucc_card]; exact min_le_left _ _
      · have hkn := kneser_zmod_pi d hp S_m A hS_m_ne hA hadd_univ
        have hle_succ : (S_m + A).card ≤ S_succ.card := Finset.card_le_card hsub
        have hpow_le : p ^ (d - 1) ≤ p ^ d := pow_le_pow_right₀ hp.one_lt.le (Nat.sub_le d 1)
        by_cases hle_pd : p ^ d ≤ m * A.card - (m - 1) * p ^ (d - 1)
        · have hSm_ge : p ^ d ≤ S_m.card := (le_min le_rfl hle_pd).trans ih
          have hSm_le : S_m.card ≤ p ^ d :=
            (Finset.card_le_univ S_m).trans_eq (by simp)
          have hSm_univ : S_m = Finset.univ :=
            Finset.eq_univ_of_card S_m (by rw [le_antisymm hSm_le hSm_ge]; simp)
          exfalso; apply hadd_univ; ext x
          simp only [Finset.mem_univ, iff_true, Finset.mem_add]
          obtain ⟨a, ha⟩ := hA
          exact ⟨x - a, by rw [hSm_univ]; exact Finset.mem_univ _, a, ha, sub_add_cancel x a⟩
        · push Not at hle_pd
          have hSm_ge : m * A.card - (m - 1) * p ^ (d - 1) ≤ S_m.card :=
            (le_min hle_pd.le le_rfl).trans ih
          by_cases hA_le : A.card ≤ p ^ (d - 1)
          · obtain ⟨a₀, ha₀⟩ := hA
            have hA_le_succ : A.card ≤ S_succ.card := by
              let emb : (Fin d → ZMod p) → (Fin d → ZMod p) := fun a ↦ (∑ _ : Fin m, a₀) + a
              have hemb_inj : Function.Injective emb := add_right_injective _
              have hsubA : A.image emb ⊆ S_succ := by
                intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_image.mpr
                  ⟨Fin.snoc (fun _ ↦ a₀) a,
                    Fintype.mem_piFinset.mpr fun i ↦ Fin.lastCases (by simpa using ha)
                      (fun _ ↦ by simpa using ha₀) i,
                    by rw [Fin.sum_univ_castSucc]; simp [emb]⟩
              calc A.card = (A.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
                _ ≤ S_succ.card := Finset.card_le_card hsubA
            have hm_le : m * A.card ≤ m * p ^ (d - 1) := Nat.mul_le_mul_left m hA_le
            have hm_mul : (m + 1) * A.card = m * A.card + A.card := by rw [add_mul, one_mul]
            have h0 : (m + 1) * A.card - (m + 1 - 1) * p ^ (d - 1) ≤ A.card := by
              have hsub_eq : (m + 1 - 1) * p ^ (d - 1) = m * p ^ (d - 1) := by simp
              rw [hm_mul, hsub_eq]
              exact Nat.sub_le_iff_le_add'.mpr (Nat.add_le_add_right hm_le A.card)
            exact (min_le_right _ _).trans (h0.trans hA_le_succ)
          · have hA_gt : p ^ (d - 1) < A.card := Nat.lt_of_not_ge hA_le
            have hm_sub : (m + 1 - 1) * p ^ (d - 1) = (m - 1) * p ^ (d - 1) + p ^ (d - 1) := by
              have : m + 1 - 1 = (m - 1) + 1 := by omega
              rw [this, add_mul, one_mul]
            have hm_mul : (m + 1) * A.card = m * A.card + A.card := by rw [add_mul, one_mul]
            dsimp only [S_m, S_succ] at hkn hle_succ hSm_ge
            exact (min_le_right _ _).trans (by omega)
  have hge : p ^ d ≤ (Finset.image (fun f : Fin k → (Fin d → ZMod p) ↦ ∑ r : Fin k, f r)
      (Fintype.piFinset fun _ : Fin k ↦ A)).card :=
    (le_min le_rfl hkA.le).trans (hcard_lb k hk)
  have hle : (Finset.image (fun f : Fin k → (Fin d → ZMod p) ↦ ∑ r : Fin k, f r)
      (Fintype.piFinset fun _ : Fin k ↦ A)).card ≤ p ^ d :=
    (Finset.card_le_univ _).trans_eq (by simp)
  exact Finset.eq_univ_of_card _ (by rw [le_antisymm hle hge]; simp)

private lemma exists_prime_grid_subset_open {d : ℕ} (hd : 1 ≤ d)
    {U : Set (UnitAddTorus (Fin d))} (hU_open : IsOpen U)
    {θ r_mesh : ℝ} (_hθ0 : 0 ≤ θ) (hθ : θ < (volume : Measure (UnitAddTorus (Fin d))).real U)
    (hr_mesh : 0 < r_mesh) :
    ∃ (p : ℕ) (_hp : p.Prime) (_ : Fact p.Prime),
      (1 : ℝ) / (p : ℝ) < r_mesh ∧
      θ * ((p : ℝ) ^ d) <
        (Set.ncard {g : Fin d → ZMod p |
          (fun i : Fin d ↦ (((g i).val : ℝ) / (p : ℝ) : UnitAddCircle)) ∈ U} : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let goodCube : (k : ℕ) → (Fin d → Fin (2 ^ k)) → Prop := fun k a ↦
    torusProj '' closure (dyadicGridCube k a) ⊆ U
  let approxSet : ℕ → Set (UnitAddTorus (Fin d)) := fun k ↦
    ⋃ (a : Fin d → Fin (2 ^ k)) (_ : goodCube k a), torusProj '' dyadicGridCube k a
  have hmono : Monotone approxSet := by
    intro k₁ k₂ hk x hx
    rcases mem_iUnion₂.mp hx with ⟨a₁, ha₁_good, y, hy_cube, rfl⟩
    have hy_ico : y ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) :=
      dyadicGridCube_subset_Ico k₁ a₁ hy_cube
    rw [← iUnion_dyadicGridCube_eq k₂, mem_iUnion] at hy_ico
    obtain ⟨a₂, hy_cube₂⟩ := hy_ico
    refine mem_iUnion₂.2 ⟨a₂, ?_, y, hy_cube₂, rfl⟩
    refine Subset.trans (image_mono (closure_mono ?_)) ha₁_good
    intro z hz i
    have hz₂ := hz i; have hy₁ := hy_cube i; have hy₂ := hy_cube₂ i
    have hratio_pos : (0 : ℝ) < (2 : ℝ) ^ (k₂ - k₁) := by positivity
    have hpow_mul : (2 : ℝ) ^ k₂ = (2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₂ - k₁) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have ha_lo : (a₁ i : ℕ) * 2 ^ (k₂ - k₁) ≤ (a₂ i : ℕ) := by
      by_contra hlt; push Not at hlt
      have h1R : (((a₂ i : ℕ) + 1 : ℕ) : ℝ) ≤ ((a₁ i : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁) := by
        exact_mod_cast (by omega : (a₂ i : ℕ) + 1 ≤ (a₁ i : ℕ) * 2 ^ (k₂ - k₁))
      have hy_lt : y i < ((a₁ i : ℕ) : ℝ) / (2 : ℝ) ^ k₁ := by
        calc y i < (((a₂ i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k₂ := hy₂.2
          _ ≤ (((a₁ i : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁)) / ((2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₂ - k₁)) := by
              rw [← hpow_mul]; gcongr
          _ = ((a₁ i : ℕ) : ℝ) / (2 : ℝ) ^ k₁ := mul_div_mul_right _ _ hratio_pos.ne'
      linarith [hy₁.1]
    have ha_hi : (a₂ i : ℕ) + 1 ≤ ((a₁ i : ℕ) + 1) * 2 ^ (k₂ - k₁) := by
      by_contra hgt; push Not at hgt
      have h1R : (((a₁ i : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁) ≤ ((a₂ i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ((a₁ i : ℕ) + 1) * 2 ^ (k₂ - k₁) ≤ (a₂ i : ℕ))
      have hy_ge : (((a₁ i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k₁ ≤ y i := by
        calc (((a₁ i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k₁
            = ((((a₁ i : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁)) /
                ((2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₂ - k₁)) :=
              (mul_div_mul_right _ _ hratio_pos.ne').symm
          _ ≤ ((a₂ i : ℕ) : ℝ) / (2 : ℝ) ^ k₂ := by rw [hpow_mul]; gcongr
          _ ≤ y i := hy₂.1
      linarith [hy₁.2]
    have ha_loR : ((a₁ i : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁) ≤ ((a₂ i : ℕ) : ℝ) := by
      exact_mod_cast ha_lo
    have ha_hiR :
        (((a₂ i : ℕ) + 1 : ℕ) : ℝ) ≤ (((a₁ i : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁) := by
      exact_mod_cast ha_hi
    refine ⟨?_, ?_⟩
    · calc ((a₁ i : ℕ) : ℝ) / (2 : ℝ) ^ k₁
          = (((a₁ i : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁)) / ((2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₂ - k₁)) :=
            (mul_div_mul_right _ _ hratio_pos.ne').symm
        _ ≤ ((a₂ i : ℕ) : ℝ) / (2 : ℝ) ^ k₂ := by rw [hpow_mul]; gcongr
        _ ≤ z i := hz₂.1
    · calc z i < (((a₂ i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k₂ := hz₂.2
        _ ≤ ((((a₁ i : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁)) /
              ((2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₂ - k₁)) := by rw [← hpow_mul]; gcongr
        _ = (((a₁ i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k₁ := mul_div_mul_right _ _ hratio_pos.ne'
  have hunion : (⋃ k : ℕ, approxSet k) = U := by
    refine subset_antisymm ?_ fun u hu ↦ ?_
    · refine iUnion_subset fun k ↦ iUnion₂_subset fun a ha ↦ ?_
      exact (image_mono subset_closure).trans ha
    · obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp hU_open u hu
      let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (0 : ℝ))
      let y : Fin d → ℝ := fun i ↦ if (e u).1 i = 1 then 0 else (e u).1 i
      have hy_ico : y ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
        intro i _; have hi := (e u).2 i
        simp only [zero_add, Set.mem_Ioc] at hi; dsimp only [y]
        split_ifs with h1
        · exact ⟨le_rfl, zero_lt_one⟩
        · exact ⟨hi.1.le, lt_of_le_of_ne hi.2 h1⟩
      have hy_proj : torusProj y = u := by
        ext i; have hk' : (((e u).1 i : ℝ) : UnitAddCircle) = u i :=
          congr_fun (e.symm_apply_apply u) i
        simp only [torusProj_apply, y]
        split_ifs with h1
        · rw [← hk', h1, AddCircle.coe_period, AddCircle.coe_zero]
        · exact hk'
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / r₀) one_lt_two
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2k_inv : (2 : ℝ)⁻¹ ^ k < r₀ / 2 := by
        rw [inv_pow]; refine (inv_lt_comm₀ h2k_pos (half_pos hr₀)).mpr ?_
        have hinv : (r₀ / 2)⁻¹ = 2 / r₀ := inv_div r₀ 2; linarith
      have hy_ico' := hy_ico; rw [← iUnion_dyadicGridCube_eq k, mem_iUnion] at hy_ico'
      obtain ⟨a, ha_mem⟩ := hy_ico'
      refine mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨a, ?_, y, ha_mem, hy_proj⟩⟩
      rintro w ⟨z, hz_cl, rfl⟩; apply hball_sub
      rw [Metric.mem_ball, ← hy_proj, dist_torusProj_eq]
      refine (distIntVec_sub_le z y).trans_lt ?_
      rw [pi_norm_lt_iff hr₀]; intro i
      have hz_i : z i ∈ Set.Icc (((a i : ℕ) : ℝ) / (2 : ℝ) ^ k)
          ((((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
        have hsub_cl : closure (dyadicGridCube k a) ⊆
            Set.pi Set.univ (fun j : Fin d ↦ Set.Icc (((a j : ℕ) : ℝ) / (2 : ℝ) ^ k)
              ((((a j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) :=
          isClosed_set_pi (fun _ _ ↦ isClosed_Icc) |>.closure_subset_iff.mpr
            fun v hv j _ ↦ ⟨(hv j).1, (hv j).2.le⟩
        exact hsub_cl hz_cl i trivial
      have hy_i := ha_mem i
      have hwidth : (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k -
          ((a i : ℕ) : ℝ) / (2 : ℝ) ^ k = (2 : ℝ)⁻¹ ^ k := by
        push_cast; rw [inv_pow]; field_simp [h2k_pos.ne']; ring
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hz_i.1, hz_i.2, hy_i.1, hy_i.2]
  have htend_meas : Tendsto (fun k : ℕ ↦ (volume : Measure (UnitAddTorus (Fin d))).real
      (approxSet k)) atTop (nhds ((volume : Measure (UnitAddTorus (Fin d))).real U)) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop
      (μ := (volume : Measure (UnitAddTorus (Fin d)))) hmono
    rw [hunion] at h1
    exact ((ENNReal.continuousAt_toReal (measure_ne_top volume U)).tendsto).comp h1
  obtain ⟨k, hk_gt⟩ := eventually_atTop.mp (htend_meas.eventually (lt_mem_nhds hθ))
  have hk_gt' := hk_gt k le_rfl
  classical
  let F : Finset (Fin d → Fin (2 ^ k)) := Finset.univ.filter (fun a ↦ goodCube k a)
  have hinj_ico : Set.InjOn (@torusProj d)
      (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)) := by
    intro x hx y hy hxy; ext i
    have hxi := hx i trivial; have hyi := hy i trivial
    have hsub : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]; exact congr_fun hxy i
    rw [AddCircle.coe_eq_zero_iff] at hsub
    obtain ⟨m, hm⟩ := hsub; rw [zsmul_eq_mul, mul_one] at hm
    have h1 : m < 1 := by exact_mod_cast (by linarith [hxi.2, hyi.1] : (m : ℝ) < 1)
    have h2 : -1 < m := by exact_mod_cast (by linarith [hxi.1, hyi.2] : (-1 : ℝ) < (m : ℝ))
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm; linarith
  have hdisj_img : Pairwise (Disjoint on fun a : Fin d → Fin (2 ^ k) ↦
      torusProj '' dyadicGridCube k a) := by
    intro a₁ a₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro u ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
    have hx12 := hinj_ico (dyadicGridCube_subset_Ico k a₁ hx₁)
      (dyadicGridCube_subset_Ico k a₂ hx₂) hxeq.symm
    subst hx12; exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicGridCube k hne) hx₁ hx₂
  have hmeas_cube : ∀ a : Fin d → Fin (2 ^ k),
      MeasurableSet (torusProj '' dyadicGridCube k a) := fun a ↦ by
    let subCube : ℕ → Set (Fin d → ℝ) := fun m ↦
      Set.pi Set.univ fun i : Fin d ↦ Set.Icc (((a i : ℕ) : ℝ) / (2 : ℝ) ^ k)
        ((((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - 1 / ((m : ℝ) + 1))
    have hcube_union : dyadicGridCube k a = ⋃ m : ℕ, subCube m := by
      ext x; simp only [dyadicGridCube, subCube, mem_ofPred_eq, mem_iUnion, mem_univ_pi, mem_Icc]
      constructor
      · intro hx
        obtain ⟨m, hm⟩ := exists_nat_gt
          (1 / (Finset.univ.inf' Finset.univ_nonempty fun i : Fin d ↦
            (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - x i))
        have hgap_pos : 0 < Finset.univ.inf' Finset.univ_nonempty fun i : Fin d ↦
            (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - x i := by
          rw [Finset.lt_inf'_iff]; intro i _; exact sub_pos.mpr (hx i).2
        refine ⟨m, fun i ↦ ⟨(hx i).1, ?_⟩⟩
        have hgi : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin d ↦
            (((a j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - x j) ≤
            (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - x i :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have h1 : 1 / ((m : ℝ) + 1) ≤ (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - x i := by
          rw [div_le_iff₀ (by positivity)]
          have hm1 : 1 < (Finset.univ.inf' Finset.univ_nonempty fun j : Fin d ↦
              (((a j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - x j) * ((m : ℝ) + 1) := by
            have := (div_lt_iff₀ hgap_pos).mp hm; nlinarith
          nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]
        linarith
      · rintro ⟨m, hm⟩ i; refine ⟨(hm i).1, ?_⟩
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith [(hm i).2]
    rw [hcube_union, image_iUnion]
    exact MeasurableSet.iUnion fun m ↦
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).image continuous_torusProjIdx |>.measurableSet
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcube_vol : ∀ a : Fin d → Fin (2 ^ k),
      (volume : Measure (UnitAddTorus (Fin d))).real (torusProj '' dyadicGridCube k a) =
        ((2 : ℝ)⁻¹ ^ k) ^ d := by
    intro a
    have hcube_eq : dyadicGridCube k a = Set.pi Set.univ (fun i : Fin d ↦
        Set.Ico (((a i : ℕ) : ℝ) / (2 : ℝ) ^ k) ((((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) := by
      ext x; simp [dyadicGridCube]
    have hcube_meas : MeasurableSet (dyadicGridCube k a) := by
      rw [hcube_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have hvol1 := volume_torusProjIdx_image_of_injOn hcube_meas
      (hinj_ico.mono (dyadicGridCube_subset_Ico k a))
    have hvol_cube : volume (dyadicGridCube k a) = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ d) := by
      rw [hcube_eq, Real.volume_pi_Ico]
      have hterm : ∀ i : Fin d, ENNReal.ofReal
          ((((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - ((a i : ℕ) : ℝ) / (2 : ℝ) ^ k) =
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := fun i ↦ by
        congr 1; push_cast; rw [inv_pow]; field_simp [h2k_pos.ne']; ring
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ k)]
    change (volume : Measure (UnitAddTorus (Fin d))).real (torusProjIdx '' dyadicGridCube k a) = _
    rw [measureReal_def, hvol1, hvol_cube, ENNReal.toReal_ofReal (by positivity)]
  have hF_gt : θ < (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ d := by
    have happr_eq : approxSet k = ⋃ a ∈ F, torusProj '' dyadicGridCube k a := by
      ext u; simp [approxSet, F]
    have hsum_eq : (volume : Measure (UnitAddTorus (Fin d))).real (approxSet k) =
        (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ d := by
      rw [happr_eq, measureReal_def,
        measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj_img hne) (fun a _ ↦ hmeas_cube a),
        ENNReal.toReal_sum (fun a _ ↦ measure_ne_top volume _)]
      simp_rw [← measureReal_def, hcube_vol, Finset.sum_const, nsmul_eq_mul]
    rwa [← hsum_eq]
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := by
    by_contra! hle
    have hF0 : F.card = 0 := Nat.cast_nonpos.mp hle
    rw [hF0, Nat.cast_zero, zero_mul] at hF_gt; linarith
  have htend_p : Tendsto (fun p : ℕ ↦ (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ k - 1 / (p : ℝ)) ^ d)
      atTop (nhds ((F.card : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ d)) := by
    have h1 : Tendsto (fun p : ℕ ↦ (2 : ℝ)⁻¹ ^ k - 1 / (p : ℝ)) atTop
        (nhds ((2 : ℝ)⁻¹ ^ k - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)
    rw [sub_zero] at h1; exact tendsto_const_nhds.mul (h1.pow d)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_p.eventually (lt_mem_nhds hF_gt))
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes
    (max N₀ (max (2 ^ (k + 1)) (Nat.ceil (1 / r_mesh) + 2)))
  have hFact : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt_2k : (2 : ℝ) ^ k < (p : ℝ) := by
    have hle1 : 2 ^ (k + 1) ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp_ge)
    have hlt2k : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith [h2k_pos]
    have hle1R : (2 : ℝ) ^ (k + 1) ≤ (p : ℝ) := by exact_mod_cast hle1
    linarith
  refine ⟨p, hp, hFact, ?_, ?_⟩
  · have hle2 : Nat.ceil (1 / r_mesh) + 2 ≤ p :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hp_ge)
    have hlt_p : 1 / r_mesh < (p : ℝ) := by
      have : (Nat.ceil (1 / r_mesh) : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hle2
      linarith [Nat.le_ceil (1 / r_mesh)]
    have h1 : 1 < r_mesh * (p : ℝ) := by have := (div_lt_iff₀ hr_mesh).mp hlt_p; linarith
    exact (div_lt_iff₀ hp_pos).mpr h1
  · let ι_p : (Fin d → ZMod p) → UnitAddTorus (Fin d) := fun g i ↦
      (((g i).val : ℝ) / (p : ℝ) : UnitAddCircle)
    let box_p : (Fin d → Fin (2 ^ k)) → Finset (Fin d → ZMod p) := fun a ↦
      Fintype.piFinset fun i : Fin d ↦
        Finset.univ.filter fun t : ZMod p ↦
          ((a i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (t.val : ℝ) / (p : ℝ) ∧
            (t.val : ℝ) / (p : ℝ) < (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
    have hbox_sub : ∀ a ∈ F, box_p a ⊆ Finset.univ.filter (fun g : Fin d → ZMod p ↦ ι_p g ∈ U) := by
      intro a ha g hg; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ g, ?_⟩
      have hg_cube : (fun i : Fin d ↦ ((g i).val : ℝ) / (p : ℝ)) ∈ dyadicGridCube k a := fun i ↦
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2
      exact ((image_mono subset_closure).trans (Finset.mem_filter.mp ha).2)
        ⟨fun i ↦ ((g i).val : ℝ) / (p : ℝ), hg_cube, rfl⟩
    have hbox_disj : (F : Set (Fin d → Fin (2 ^ k))).PairwiseDisjoint box_p := by
      intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro g hg₁ hg₂
      have h1 : (fun i : Fin d ↦ ((g i).val : ℝ) / (p : ℝ)) ∈ dyadicGridCube k a₁ := fun i ↦
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg₁ i)).2
      have h2 : (fun i : Fin d ↦ ((g i).val : ℝ) / (p : ℝ)) ∈ dyadicGridCube k a₂ := fun i ↦
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg₂ i)).2
      exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicGridCube k hne) h1 h2
    have h1d_lb : ∀ (a_i : Fin (2 ^ k)),
        (2 : ℝ)⁻¹ ^ k * (p : ℝ) - 1 ≤
          ((Finset.univ.filter fun t : ZMod p ↦
            ((a_i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (t.val : ℝ) / (p : ℝ) ∧
              (t.val : ℝ) / (p : ℝ) < (((a_i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k).card : ℝ) := by
      intro a_i
      let L : ℝ := ((a_i : ℕ) : ℝ) / (2 : ℝ) ^ k * (p : ℝ)
      let R : ℝ := (((a_i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k * (p : ℝ)
      have hL_nn : 0 ≤ L := by positivity
      have hR_le : R ≤ (p : ℝ) := by
        dsimp only [R]
        have ha1 : (((a_i : ℕ) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.succ_le_of_lt a_i.isLt
        calc (((a_i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k * (p : ℝ)
            ≤ 1 * (p : ℝ) := mul_le_mul_of_nonneg_right ((div_le_one h2k_pos).mpr ha1) hp_pos.le
          _ = (p : ℝ) := one_mul _
      let m₁ : ℕ := Nat.ceil L; let m₂ : ℕ := Nat.ceil R
      have hm₁_le_m₂ : m₁ ≤ m₂ := Nat.ceil_mono (by
        dsimp only [L, R]; gcongr; exact_mod_cast Nat.le_succ (a_i : ℕ))
      have hm₂_le_p : m₂ ≤ p := Nat.ceil_le.mpr hR_le
      have hsub_ico : Finset.Ico m₁ m₂ ⊆ Finset.image ZMod.val
          (Finset.univ.filter fun t : ZMod p ↦
            ((a_i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (t.val : ℝ) / (p : ℝ) ∧
              (t.val : ℝ) / (p : ℝ) < (((a_i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
        intro n hn; rw [Finset.mem_Ico] at hn
        have hn_lt_p : n < p := hn.2.trans_le hm₂_le_p
        let t : ZMod p := (n : ZMod p)
        have ht_val : t.val = n := ZMod.val_cast_of_lt hn_lt_p
        refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_, ?_⟩, ht_val⟩
        · rw [ht_val, le_div_iff₀ hp_pos]; exact (Nat.ceil_le.mp hn.1)
        · rw [ht_val, div_lt_iff₀ hp_pos]; by_contra! hge
          have : m₂ ≤ n := Nat.ceil_le.mpr hge; omega
      have hcard_ico : m₂ - m₁ ≤
          (Finset.univ.filter fun t : ZMod p ↦
            ((a_i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (t.val : ℝ) / (p : ℝ) ∧
              (t.val : ℝ) / (p : ℝ) < (((a_i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k).card := by
        rw [← Finset.card_image_of_injective _ (ZMod.val_injective p), ← Nat.card_Ico m₁ m₂]
        exact Finset.card_le_card hsub_ico
      have hcard_R : (m₂ : ℝ) - (m₁ : ℝ) ≤
          ((Finset.univ.filter fun t : ZMod p ↦
            ((a_i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (t.val : ℝ) / (p : ℝ) ∧
              (t.val : ℝ) / (p : ℝ) < (((a_i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k).card : ℝ) := by
        have h1 : ((m₂ - m₁ : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hcard_ico
        rwa [Nat.cast_sub hm₁_le_m₂] at h1
      have hRL : R - L = (2 : ℝ)⁻¹ ^ k * (p : ℝ) := by
        dsimp only [R, L]; push_cast; rw [inv_pow]; field_simp [h2k_pos.ne']; ring
      have hm₁_lt : (m₁ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_nn
      have hm₂_ge : R ≤ (m₂ : ℝ) := Nat.le_ceil R; linarith
    have hbox_card : ∀ a ∈ F, ((2 : ℝ)⁻¹ ^ k - 1 / (p : ℝ)) ^ d * (p : ℝ) ^ d ≤
        ((box_p a).card : ℝ) := by
      intro a _
      have hnonneg_base : 0 ≤ (2 : ℝ)⁻¹ ^ k * (p : ℝ) - 1 := by
        rw [inv_pow, inv_mul_eq_div, sub_nonneg, le_div_iff₀ h2k_pos, one_mul]; exact hp_gt_2k.le
      have hprod_le : ∀ s : Finset (Fin d),
          ∏ _i ∈ s, ((2 : ℝ)⁻¹ ^ k * (p : ℝ) - 1) ≤
            ∏ i ∈ s, ((Finset.univ.filter fun t : ZMod p ↦
              ((a i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (t.val : ℝ) / (p : ℝ) ∧
                (t.val : ℝ) / (p : ℝ) < (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k).card : ℝ) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          exact mul_le_mul (h1d_lb (a i)) ih
            (Finset.prod_nonneg fun _ _ ↦ hnonneg_base)
            (le_trans hnonneg_base (h1d_lb (a i)))
      calc ((2 : ℝ)⁻¹ ^ k - 1 / (p : ℝ)) ^ d * (p : ℝ) ^ d
          = (((2 : ℝ)⁻¹ ^ k - 1 / (p : ℝ)) * (p : ℝ)) ^ d := (mul_pow _ _ d).symm
        _ = ((2 : ℝ)⁻¹ ^ k * (p : ℝ) - 1) ^ d := by congr 1; field_simp [hp_pos.ne']
        _ = ∏ _i : Fin d, ((2 : ℝ)⁻¹ ^ k * (p : ℝ) - 1) := by simp
        _ ≤ ∏ i : Fin d, ((Finset.univ.filter fun t : ZMod p ↦
              ((a i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (t.val : ℝ) / (p : ℝ) ∧
                (t.val : ℝ) / (p : ℝ) < (((a i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k).card : ℝ) :=
            hprod_le Finset.univ
        _ = ((box_p a).card : ℝ) := by dsimp only [box_p]; rw [Fintype.card_piFinset, Nat.cast_prod]
    have htot_le : (F.biUnion box_p).card ≤
        (Finset.univ.filter fun g : Fin d → ZMod p ↦ ι_p g ∈ U).card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr hbox_sub)
    have hbi_card : ((F.biUnion box_p).card : ℝ) = ∑ a ∈ F, ((box_p a).card : ℝ) := by
      rw [Finset.card_biUnion hbox_disj, Nat.cast_sum]
    have hN₀_p := hN₀ p ((le_max_left _ _).trans hp_ge)
    calc θ * (p : ℝ) ^ d
        < ((F.card : ℝ) * ((2 : ℝ)⁻¹ ^ k - 1 / (p : ℝ)) ^ d) * (p : ℝ) ^ d := by gcongr
      _ = ∑ _a ∈ F, ((2 : ℝ)⁻¹ ^ k - 1 / (p : ℝ)) ^ d * (p : ℝ) ^ d := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ F, ((box_p a).card : ℝ) := Finset.sum_le_sum hbox_card
      _ = ((F.biUnion box_p).card : ℝ) := hbi_card.symm
      _ ≤ ((Finset.univ.filter fun g : Fin d → ZMod p ↦ ι_p g ∈ U).card : ℝ) :=
            Nat.cast_le.mpr htot_le
      _ = (Set.ncard {g : Fin d → ZMod p |
            (fun i : Fin d ↦ (((g i).val : ℝ) / (p : ℝ) : UnitAddCircle)) ∈ U} : ℝ) := by
            congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext g; simp [ι_p]

private lemma torus_k_sumset_eq_univ {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk_pos : 1 ≤ k)
    {U_d W_d : Set (UnitAddTorus (Fin d))} (hUd_open : IsOpen U_d) (hWd_closed : IsClosed W_d)
    (hvol_gt : (1 : ℝ) < (k : ℝ) * (volume : Measure (UnitAddTorus (Fin d))).real U_d)
    (hsum_k_mem : ∀ f : Fin k → UnitAddTorus (Fin d),
      (∀ r : Fin k, f r ∈ U_d) → (∑ r : Fin k, f r) ∈ W_d) :
    W_d = Set.univ := by
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have htheta_lt : (1 + (k : ℝ) * (volume : Measure (UnitAddTorus (Fin d))).real U_d) /
      (2 * (k : ℝ)) < (volume : Measure (UnitAddTorus (Fin d))).real U_d := by
    have : 2 * (k : ℝ) * ((1 + (k : ℝ) * (volume : Measure (UnitAddTorus (Fin d))).real U_d) /
        (2 * (k : ℝ))) = 1 + (k : ℝ) * (volume : Measure (UnitAddTorus (Fin d))).real U_d := by
      field_simp [hkR_pos.ne']
    nlinarith
  by_contra hne_d
  have hopen_compl : IsOpen (Set.univ \ W_d) := isOpen_univ.sdiff hWd_closed
  obtain ⟨w_d, hw_d⟩ : (Set.univ \ W_d).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp; apply hne_d
    exact subset_antisymm (Set.subset_univ _) (Set.sdiff_eq_empty.mp hemp)
  obtain ⟨r_w, hr_w, hball_compl⟩ := Metric.isOpen_iff.mp hopen_compl w_d hw_d
  let u_vol : ℝ := (volume : Measure (UnitAddTorus (Fin d))).real U_d
  let r_mesh : ℝ := min r_w (((k : ℝ) * u_vol - 1) / (2 * (k : ℝ)))
  have hr_mesh : 0 < r_mesh := lt_min hr_w (by positivity)
  obtain ⟨p, hp, hNe, hrp_lt, hcard_gt⟩ :=
    exists_prime_grid_subset_open hd hUd_open (by positivity) htheta_lt hr_mesh
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let ι_p : (Fin d → ZMod p) → UnitAddTorus (Fin d) := fun g i ↦
    (((g i).val : ℝ) / (p : ℝ) : UnitAddCircle)
  have hι_add : ∀ g₁ g₂ : Fin d → ZMod p, ι_p (g₁ + g₂) = ι_p g₁ + ι_p g₂ := fun g₁ g₂ ↦ by
    ext i; simp only [ι_p, Pi.add_apply, ZMod.val_add]
    have hdiv : (((g₁ i).val + (g₂ i).val) % p : ℕ) +
        p * (((g₁ i).val + (g₂ i).val) / p) = (g₁ i).val + (g₂ i).val :=
      Nat.mod_add_div _ _
    have hdivR : ((((g₁ i).val + (g₂ i).val) % p : ℕ) : ℝ) +
        (p : ℝ) * ((((g₁ i).val + (g₂ i).val) / p : ℕ) : ℝ) =
        ((g₁ i).val : ℝ) + ((g₂ i).val : ℝ) := by exact_mod_cast hdiv
    rw [← AddCircle.coe_add, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-((((g₁ i).val + (g₂ i).val) / p : ℕ) : ℤ), ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]
    field_simp [hp_pos.ne']; linarith
  have hι_sum : ∀ (r_n : ℕ) (f : Fin r_n → (Fin d → ZMod p)),
      ι_p (∑ r : Fin r_n, f r) = ∑ r : Fin r_n, ι_p (f r) := by
    intro r_n; induction r_n with
    | zero => intro f; ext i; simp [ι_p]
    | succ r' ih =>
      intro f; rw [Fin.sum_univ_castSucc, hι_add, ih, Fin.sum_univ_castSucc]
  classical
  let A_p : Finset (Fin d → ZMod p) := Finset.univ.filter (fun g ↦ ι_p g ∈ U_d)
  have hAp_gt : ((1 + (k : ℝ) * u_vol) / (2 * (k : ℝ))) * (p : ℝ) ^ d < (A_p.card : ℝ) := by
    have hnc : Set.ncard {g : Fin d → ZMod p |
        (fun i : Fin d ↦ (((g i).val : ℝ) / (p : ℝ) : UnitAddCircle)) ∈ U_d} = A_p.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext g; simp [A_p, ι_p]
    rwa [hnc] at hcard_gt
  have hAp_ne : A_p.Nonempty := by
    have hpos : (0 : ℝ) < (A_p.card : ℝ) := (by positivity :
      (0 : ℝ) < ((1 + (k : ℝ) * u_vol) / (2 * (k : ℝ))) * (p : ℝ) ^ d).trans hAp_gt
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hkA : p ^ d < k * A_p.card - (k - 1) * p ^ (d - 1) := by
    have hkA_R : (p : ℝ) ^ d + ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (d - 1) <
        (k : ℝ) * (A_p.card : ℝ) := by
      have hmul_k : ((1 + (k : ℝ) * u_vol) / 2) * (p : ℝ) ^ d < (k : ℝ) * (A_p.card : ℝ) := by
        have := mul_lt_mul_of_pos_left hAp_gt hkR_pos
        have heq : (k : ℝ) * (((1 + (k : ℝ) * u_vol) / (2 * (k : ℝ))) * (p : ℝ) ^ d) =
            ((1 + (k : ℝ) * u_vol) / 2) * (p : ℝ) ^ d := by field_simp [hkR_pos.ne']
        rwa [heq] at this
      have hpow_split : (p : ℝ) ^ d = (p : ℝ) * (p : ℝ) ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd, pow_add, pow_one, mul_comm]
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hpd1_pos : (0 : ℝ) < (p : ℝ) ^ (d - 1) := by positivity
      have hk_lt_p : (k : ℝ) < (((k : ℝ) * u_vol - 1) / 2) * (p : ℝ) := by
        have h1 : (1 : ℝ) / (p : ℝ) < ((k : ℝ) * u_vol - 1) / (2 * (k : ℝ)) :=
          hrp_lt.trans_le (min_le_right _ _)
        have h2 : (1 : ℝ) < (((k : ℝ) * u_vol - 1) / (2 * (k : ℝ))) * (p : ℝ) :=
          (div_lt_iff₀ hp_pos).mp h1
        have h3 := mul_lt_mul_of_pos_left h2 hkR_pos
        have heq : (k : ℝ) * ((((k : ℝ) * u_vol - 1) / (2 * (k : ℝ))) * (p : ℝ)) =
            (((k : ℝ) * u_vol - 1) / 2) * (p : ℝ) := by field_simp [hkR_pos.ne']
        linarith
      have h1 : (p : ℝ) ^ d + ((k - 1 : ℕ) : ℝ) * (p : ℝ) ^ (d - 1) ≤
          (p : ℝ) ^ d + (k : ℝ) * (p : ℝ) ^ (d - 1) := by gcongr
      have h2 : (p : ℝ) ^ d + (k : ℝ) * (p : ℝ) ^ (d - 1) <
          ((1 + (k : ℝ) * u_vol) / 2) * (p : ℝ) ^ d := by rw [hpow_split]; nlinarith
      linarith
    have h1 : (p ^ d + (k - 1) * p ^ (d - 1) : ℕ) < k * A_p.card := by exact_mod_cast hkA_R
    omega
  have hsurj_p := kneser_zmod_pi_nsmul hp k hk_pos hAp_ne hkA
  let e0 := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (0 : ℝ))
  let g_w : Fin d → ZMod p := fun i ↦ (Nat.floor ((e0 w_d).1 i * (p : ℝ)) : ZMod p)
  have hgw_W : ι_p g_w ∈ W_d := by
    have hmem_img : g_w ∈ Finset.image (fun f : Fin k → (Fin d → ZMod p) ↦ ∑ r : Fin k, f r)
        (Fintype.piFinset fun _ : Fin k ↦ A_p) := by rw [hsurj_p]; exact Finset.mem_univ g_w
    obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp hmem_img
    rw [← hfeq, hι_sum k]
    exact hsum_k_mem (fun r ↦ ι_p (f r)) fun r ↦
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf r)).2
  have hgw_ball : ι_p g_w ∈ Metric.ball w_d r_w := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr_w]; intro i
    have hi_ioc := (e0 w_d).2 i; simp only [zero_add, Set.mem_Ioc] at hi_ioc
    have hwd_i : (((e0 w_d).1 i : ℝ) : UnitAddCircle) = w_d i :=
      congr_fun (e0.symm_apply_apply w_d) i
    by_cases htop : (e0 w_d).1 i = 1
    · have hfl_p : Nat.floor ((e0 w_d).1 i * (p : ℝ)) = p := by
        rw [htop, one_mul, Nat.floor_natCast]
      have hgw0 : g_w i = 0 := by dsimp only [g_w]; rw [hfl_p, ZMod.natCast_self]
      have hι0 : ι_p g_w i = 0 := by simp [ι_p, hgw0]
      have hw0 : w_d i = 0 := by rw [← hwd_i, htop, AddCircle.coe_period]
      rw [hι0, hw0, dist_self]; exact hr_w
    · have hi_lt1 : (e0 w_d).1 i < 1 := lt_of_le_of_ne hi_ioc.2 htop
      have hfl_lt_p : Nat.floor ((e0 w_d).1 i * (p : ℝ)) < p := by
        rw [Nat.floor_lt (mul_nonneg hi_ioc.1.le hp_pos.le)]
        calc (e0 w_d).1 i * (p : ℝ) < 1 * (p : ℝ) := mul_lt_mul_of_pos_right hi_lt1 hp_pos
          _ = (p : ℝ) := one_mul _
      have hval_eq : (g_w i).val = Nat.floor ((e0 w_d).1 i * (p : ℝ)) := by
        dsimp only [g_w]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hfl_lt_p]
      rw [← hwd_i, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      have hround_le : |((g_w i).val : ℝ) / (p : ℝ) - (e0 w_d).1 i -
          (round (((g_w i).val : ℝ) / (p : ℝ) - (e0 w_d).1 i) : ℝ)| ≤
          |((g_w i).val : ℝ) / (p : ℝ) - (e0 w_d).1 i| := by
        simpa using round_le (((g_w i).val : ℝ) / (p : ℝ) - (e0 w_d).1 i) 0
      have hdiff_nn : 0 ≤ (e0 w_d).1 i - ((g_w i).val : ℝ) / (p : ℝ) := by
        rw [hval_eq, sub_nonneg, div_le_iff₀ hp_pos]
        exact Nat.floor_le (mul_nonneg hi_ioc.1.le hp_pos.le)
      have hdiff_lt : (e0 w_d).1 i - ((g_w i).val : ℝ) / (p : ℝ) < (1 : ℝ) / (p : ℝ) := by
        have hlt1 : (e0 w_d).1 i * (p : ℝ) < (Nat.floor ((e0 w_d).1 i * (p : ℝ)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [hval_eq, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp_pos]; linarith
      have habs_lt : |((g_w i).val : ℝ) / (p : ℝ) - (e0 w_d).1 i| < (1 : ℝ) / (p : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg hdiff_nn]; exact hdiff_lt
      exact hround_le.trans_lt (habs_lt.trans (hrp_lt.trans_le (min_le_left _ _)))
  exact (hball_compl hgw_ball).2 hgw_W

end TransferenceHelpers

/-- **Cassels' inhomogeneous transference principle**: if there is no nonzero
`q ∈ ℤⁿ` with `‖A q‖_ℤ < C` and `‖q‖ < X`, then for every `b ∈ ℝᵐ` there exists `q ∈ ℤⁿ` with
`‖A q - b‖_ℤ ≤ (1 / 2)(h + 1) C` and `‖q‖ ≤ (1 / 2)(h + 1) X`, where `h = X^(-n) C^(-m)`. -/
theorem cassels_transference {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {C X : ℝ} (hC : 0 < C) (hX : 0 < X)
    (hno : ∀ q : Fin n → ℤ, q ≠ 0 → ‖q‖ < X →
      C ≤ distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))))
    (b : Fin m → ℝ) :
    ∃ q : Fin n → ℤ,
      distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) ≤
        (1 / 2) * (X ^ (-(n : ℝ)) * C ^ (-(m : ℝ)) + 1) * C ∧
      ‖q‖ ≤ (1 / 2) * (X ^ (-(n : ℝ)) * C ^ (-(m : ℝ)) + 1) * X := by
  let h : ℝ := X ^ (-(n : ℝ)) * C ^ (-(m : ℝ))
  have hh_pos : 0 < h := by positivity
  by_cases hC_gt : 1 < C
  · refine ⟨0, ?_, ?_⟩
    · have h0 : (A *ᵥ fun j : Fin n ↦ ((0 : Fin n → ℤ) j : ℝ)) - b = -b := by
        ext i; simp [Matrix.mulVec, dotProduct]
      rw [h0, distIntVec_neg]
      exact (distIntVec_le_half b).trans (by nlinarith)
    · simp only [norm_zero]; positivity
  push Not at hC_gt
  let T := transferenceEquiv A C X hC.ne' hX.ne'
  have hdet : LinearMap.det T.toLinearMap = h := by
    rw [det_transferenceEquiv]; dsimp only [h]
    rw [← Real.rpow_natCast C⁻¹ m, ← Real.rpow_natCast X⁻¹ n,
      Real.inv_rpow hC.le, Real.inv_rpow hX.le, ← Real.rpow_neg hC.le, ← Real.rpow_neg hX.le,
      mul_comm]
  have hlat_min : ∀ z : Fin m ⊕ Fin n → ℤ, z ≠ 0 →
      (1 : ℝ) ≤ ‖T (fun k ↦ (z k : ℝ))‖ := by
    intro z hz
    let p : Fin m → ℤ := fun i ↦ z (Sum.inl i)
    let q : Fin n → ℤ := fun j ↦ z (Sum.inr j)
    by_cases hq0 : q = 0
    · have hp0 : p ≠ 0 := by
        intro hp0; apply hz; ext k; rcases k with i | j
        · exact congr_fun hp0 i
        · exact congr_fun hq0 j
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hp0
      have hpi : (1 : ℝ) ≤ |(p i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      have hTi : C⁻¹ * |(p i : ℝ)| ≤ ‖T (fun k ↦ (z k : ℝ))‖ := by
        have h1 : ‖T (fun k ↦ (z k : ℝ)) (Sum.inl i)‖ ≤ ‖T (fun k ↦ (z k : ℝ))‖ :=
          norm_le_pi_norm _ (Sum.inl i)
        have hq_zero : ∀ j : Fin n, (z (Sum.inr j) : ℝ) = 0 := fun j ↦ by
          have := congr_fun hq0 j; simp [q] at this; simp [this]
        simpa [T, transferenceEquiv, hq_zero, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos hC, p] using h1
      have hC_inv : 1 ≤ C⁻¹ := (one_le_inv₀ hC).mpr hC_gt
      nlinarith
    · by_cases hqX : X ≤ ‖q‖
      · obtain ⟨j, hj⟩ : ∃ j : Fin n, X ≤ |(q j : ℝ)| := by
          by_contra! hall
          have hlt : ‖q‖ < X := (pi_norm_lt_iff hX).mpr fun j ↦ by
            simpa [Int.norm_eq_abs] using hall j
          exact not_lt_of_ge hqX hlt
        have hTj : X⁻¹ * |(q j : ℝ)| ≤ ‖T (fun k ↦ (z k : ℝ))‖ := by
          have h1 : ‖T (fun k ↦ (z k : ℝ)) (Sum.inr j)‖ ≤ ‖T (fun k ↦ (z k : ℝ))‖ :=
            norm_le_pi_norm _ (Sum.inr j)
          simpa [T, transferenceEquiv, Real.norm_eq_abs, abs_mul, abs_inv,
            abs_of_pos hX, q] using h1
        have hmul := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hX.le)
        rw [inv_mul_cancel₀ hX.ne'] at hmul; exact hmul.trans hTj
      · push Not at hqX
        have hdist := hno q hq0 hqX
        have hsub_le : distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) ≤
            ‖(A *ᵥ (fun j ↦ (q j : ℝ))) - (fun i ↦ (p i : ℝ))‖ := by
          rw [← distIntVec_sub_intCast (A *ᵥ (fun j ↦ (q j : ℝ))) p]; exact distIntVec_le_norm _
        have hC_le : C ≤ ‖(fun i ↦ (p i : ℝ)) - (A *ᵥ (fun j ↦ (q j : ℝ)))‖ := by
          rw [norm_sub_rev]; exact hdist.trans hsub_le
        obtain ⟨i, hi⟩ : ∃ i : Fin m, C ≤ |(p i : ℝ) - (A *ᵥ (fun j ↦ (q j : ℝ))) i| := by
          by_contra! hall
          have hlt : ‖(fun i ↦ (p i : ℝ)) - (A *ᵥ (fun j ↦ (q j : ℝ)))‖ < C :=
            (pi_norm_lt_iff hC).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hall i
          exact not_lt_of_ge hC_le hlt
        have hTi : C⁻¹ * |(p i : ℝ) - (A *ᵥ (fun j ↦ (q j : ℝ))) i| ≤
            ‖T (fun k ↦ (z k : ℝ))‖ := by
          have h1 : ‖T (fun k ↦ (z k : ℝ)) (Sum.inl i)‖ ≤ ‖T (fun k ↦ (z k : ℝ))‖ :=
            norm_le_pi_norm _ (Sum.inl i)
          simpa [T, transferenceEquiv, Real.norm_eq_abs, abs_mul, abs_inv,
            abs_of_pos hC, p, q, Matrix.mulVec, dotProduct] using h1
        have hmul := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hC.le)
        rw [inv_mul_cancel₀ hC.ne'] at hmul; exact hmul.trans hTi
  let E₀ : Set (Fin m ⊕ Fin n → ℝ) := {x | ∀ k, |x k| < 1 / 2}
  let V₀ : Set (Fin m ⊕ Fin n → ℝ) := T ⁻¹' E₀
  have hE₀_eq : E₀ = Set.pi Set.univ (fun _ : Fin m ⊕ Fin n ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp [E₀, abs_lt, neg_div]
  have hE₀_open : IsOpen E₀ := by
    rw [hE₀_eq]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hV₀_open : IsOpen V₀ := hE₀_open.preimage T.toContinuousLinearEquiv.continuous
  have hE₀_vol : volume E₀ = 1 := by rw [hE₀_eq, Real.volume_pi_Ioo]; norm_num
  have hV₀_vol : volume V₀ = ENNReal.ofReal h⁻¹ := by
    change volume (T.toLinearMap ⁻¹' E₀) = ENNReal.ofReal h⁻¹
    rw [Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin m ⊕ Fin n → ℝ)))
      (f := T.toLinearMap) (by rw [hdet]; exact hh_pos.ne'), hdet, abs_inv,
      abs_of_pos hh_pos, hE₀_vol, mul_one, ENNReal.ofReal_inv_of_pos hh_pos]
  have hinj_V₀ : Set.InjOn torusProjIdx V₀ := by
    intro x hx y hy hxy
    have hsub : torusProjIdx (x - y) = 0 := by rw [torusProjIdx_sub, hxy, sub_self]
    have hex_z : ∀ k : Fin m ⊕ Fin n, ∃ z : ℤ, x k - y k = (z : ℝ) := fun k ↦ by
      have hk := congr_fun hsub k
      simp only [torusProjIdx, Pi.zero_apply, AddCircle.coe_eq_zero_iff, zsmul_eq_mul,
        mul_one] at hk
      obtain ⟨z, hz⟩ := hk; exact ⟨z, hz.symm⟩
    choose z hz using hex_z
    have hz0 : z = 0 := by
      by_contra hzne; have hnorm_ge := hlat_min z hzne
      have hnorm_lt : ‖T (fun k ↦ (z k : ℝ))‖ < 1 := by
        have hvec : (fun k ↦ (z k : ℝ)) = x - y := funext fun k ↦ (hz k).symm
        rw [hvec, map_sub, pi_norm_lt_iff zero_lt_one]; intro k
        have hxk := hx k; have hyk := hy k
        rw [Pi.sub_apply, Real.norm_eq_abs]; exact (abs_sub _ _).trans_lt (by linarith)
      linarith
    ext k; have hk := hz k; rw [hz0, Pi.zero_apply, Int.cast_zero, sub_eq_zero] at hk; exact hk
  let U : Set (UnitAddTorus (Fin m ⊕ Fin n)) := torusProjIdx '' V₀
  have hU_vol : (volume : Measure (UnitAddTorus (Fin m ⊕ Fin n))) U = ENNReal.ofReal h⁻¹ := by
    rw [volume_torusProjIdx_image_of_injOn hV₀_open.measurableSet hinj_V₀, hV₀_vol]
  have hh_ge_one : 1 ≤ h := by
    have hle1 : ENNReal.ofReal h⁻¹ ≤ 1 := by
      rw [← hU_vol]; exact (measure_mono (Set.subset_univ U)).trans_eq measure_univ
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle1
    exact (inv_le_one₀ hh_pos).mp hle1
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]; rintro u ⟨v, hv, rfl⟩
    obtain ⟨r₀, hr₀, hball_v⟩ := Metric.isOpen_iff.mp hV₀_open v hv
    refine ⟨min r₀ (1 / 4), lt_min hr₀ (by norm_num), fun u' hu' ↦ ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (lt_min hr₀ (by norm_num))] at hu'
    have hcoord : ∀ k : Fin m ⊕ Fin n, ∃ δ : ℝ,
        (δ : UnitAddCircle) = u' k - torusProjIdx v k ∧ |δ| < min r₀ (1 / 4) := by
      intro k; have hk := hu' k; rw [dist_eq_norm] at hk
      obtain ⟨s₀, hs₀, hs₀_eq⟩ := AddCircle.eq_coe_Ioc (u' k - torusProjIdx v k)
      let δ : ℝ := if s₀ ≤ 1 / 2 then s₀ else s₀ - 1
      have hδ_coe : (δ : UnitAddCircle) = u' k - torusProjIdx v k := by
        dsimp only [δ]; split_ifs with h1
        · exact hs₀_eq
        · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, hs₀_eq]
      refine ⟨δ, hδ_coe, ?_⟩
      have hδ_lt' : |δ| < 1 / 4 := by
        have h1 : |δ| < min r₀ (1 / 4) := by
          have hnorm_eq : ‖(δ : UnitAddCircle)‖ = |δ| := by
            rw [UnitAddCircle.norm_eq]
            have hδ_bound : |δ| ≤ 1 / 2 := by
              dsimp only [δ]; split_ifs with h1
              · rw [abs_of_pos hs₀.1]; exact h1
              · rw [abs_of_nonpos (by linarith [hs₀.2])]; linarith [not_le.mp h1]
            have hr0 : round δ = 0 := round_eq_zero_iff.mpr
              ⟨by linarith [abs_le.mp hδ_bound], by
                have := (abs_le.mp hδ_bound).2
                by_cases hhalf : δ = 1 / 2
                · exfalso; rw [hhalf] at hδ_coe
                  have hnorm12 : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
                    rw [UnitAddCircle.norm_eq]; norm_num
                  rw [← hδ_coe, hnorm12] at hk; linarith [min_le_right r₀ (1 / 4)]
                · exact lt_of_le_of_ne this hhalf⟩
            simp [hr0]
          rw [← hnorm_eq, hδ_coe]; exact hk
        exact h1.trans_le (min_le_right _ _)
      have hnorm_eq : ‖(δ : UnitAddCircle)‖ = |δ| := by
        rw [UnitAddCircle.norm_eq]; obtain ⟨h1, h2⟩ := abs_lt.mp hδ_lt'
        have hr0 : round δ = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩; simp [hr0]
      rw [← hnorm_eq, hδ_coe]; exact hk
    choose δ hδ_eq hδ_lt using hcoord
    refine ⟨v + δ, hball_v ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr₀]; intro k
      rw [Real.norm_eq_abs]; exact (hδ_lt k).trans_le (min_le_left _ _)
    · ext k; simp only [torusProjIdx, Pi.add_apply, AddCircle.coe_add, hδ_eq k, add_sub_cancel]
  let k : ℕ := Nat.floor h + 1
  have hk_pos : 1 ≤ k := Nat.le_add_left 1 _
  have hk_gt_h : h < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one h
  have hk_le_h1 : (k : ℝ) ≤ h + 1 := by
    dsimp only [k]; push_cast; linarith [Nat.floor_le hh_pos.le]
  let K_closed : Set (Fin m ⊕ Fin n → ℝ) := {x | ∀ j, |x j| ≤ (k : ℝ) / 2}
  let W_closed : Set (UnitAddTorus (Fin m ⊕ Fin n)) := torusProjIdx '' (T ⁻¹' K_closed)
  have hW_closed_comp : IsCompact W_closed := by
    have hKc_eq : K_closed =
        Set.pi Set.univ (fun _ : Fin m ⊕ Fin n ↦ Set.Icc (-(k : ℝ) / 2) ((k : ℝ) / 2)) := by
      ext x; simp only [K_closed, mem_ofPred_eq, abs_le, neg_div, mem_univ_pi, mem_Icc]
    have hKc_comp : IsCompact K_closed := by
      rw [hKc_eq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact (T.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr hKc_comp).image
      continuous_torusProjIdx
  have hW_closed_univ : W_closed = Set.univ := by
    let d : ℕ := m + n
    by_cases hd0 : d = 0
    · ext w
      simp only [Set.mem_univ, iff_true]
      refine ⟨0, fun idx ↦ ?_, funext fun idx ↦ ?_⟩ <;>
        (rcases idx with ⟨_, hi⟩ | ⟨_, hj⟩ <;> omega)
    · have hd : 1 ≤ d := by omega
      let e_idx : Fin d ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
      let eTorus : UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin m ⊕ Fin n) :=
        MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n ↦ UnitAddCircle) e_idx
      let heTorus_homeo : Homeomorph (UnitAddTorus (Fin d)) (UnitAddTorus (Fin m ⊕ Fin n)) :=
        Homeomorph.piCongrLeft (Y := fun _ : Fin m ⊕ Fin n ↦ UnitAddCircle) e_idx
      have heTorus_mp : MeasurePreserving eTorus
          (volume : Measure (UnitAddTorus (Fin d)))
          (volume : Measure (UnitAddTorus (Fin m ⊕ Fin n))) := by
        rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
          TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
        exact measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n ↦ AddCircle.haarAddCircle) e_idx
      let U_d : Set (UnitAddTorus (Fin d)) := heTorus_homeo ⁻¹' U
      let W_d : Set (UnitAddTorus (Fin d)) := heTorus_homeo ⁻¹' W_closed
      have hUd_open : IsOpen U_d := heTorus_homeo.isOpen_preimage.mpr hU_open
      have hWd_closed : IsClosed W_d :=
        heTorus_homeo.isClosed_preimage.mpr hW_closed_comp.isClosed
      have hUd_vol : (volume : Measure (UnitAddTorus (Fin d))).real U_d = h⁻¹ := by
        have hpre_eq : (eTorus : UnitAddTorus (Fin d) → UnitAddTorus (Fin m ⊕ Fin n)) ⁻¹' U = U_d :=
          rfl
        rw [measureReal_def, ← hpre_eq,
          heTorus_mp.measure_preimage hU_open.measurableSet.nullMeasurableSet,
          ← measureReal_def, measureReal_def, hU_vol,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hh_pos.le)]
      have h1_lt : 1 < (k : ℝ) * (volume : Measure (UnitAddTorus (Fin d))).real U_d := by
        rw [hUd_vol, mul_comm, ← div_eq_inv_mul]; exact (one_lt_div hh_pos).mpr hk_gt_h
      have hWd_univ : W_d = Set.univ := by
        refine torus_k_sumset_eq_univ hd hk_pos hUd_open hWd_closed h1_lt fun f hf ↦ ?_
        choose v hvV hv_eq using hf
        have hsum_K : (∑ r : Fin k, v r) ∈ T ⁻¹' K_closed := by
          intro j; rw [map_sum, Finset.sum_apply]
          calc |∑ r : Fin k, T (v r) j|
              ≤ ∑ r : Fin k, |T (v r) j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r : Fin k, (1 / 2 : ℝ) := Finset.sum_le_sum fun r _ ↦ (hvV r j).le
            _ = (k : ℝ) / 2 := by simp [div_eq_mul_inv]
        have hproj_sum : torusProjIdx (∑ r : Fin k, v r) = heTorus_homeo (∑ r : Fin k, f r) := by
          ext idx
          have hhomeo_apply : ∀ g : UnitAddTorus (Fin d), heTorus_homeo g idx =
            g (e_idx.symm idx) :=
            fun g ↦ by rw [Homeomorph.piCongrLeft_apply]; simp
          rw [hhomeo_apply, Finset.sum_apply]
          simp only [torusProjIdx, Finset.sum_apply]
          let φ : ℝ →+ UnitAddCircle :=
            { toFun := fun t : ℝ ↦ (t : UnitAddCircle)
              map_zero' := AddCircle.coe_zero (1 : ℝ)
              map_add' := AddCircle.coe_add (1 : ℝ) }
          have hcoe_sum : ((∑ r : Fin k, v r idx : ℝ) : UnitAddCircle) =
              ∑ r : Fin k, (v r idx : UnitAddCircle) :=
            map_sum φ (fun r : Fin k ↦ v r idx) Finset.univ
          rw [hcoe_sum]
          refine Finset.sum_congr (M := UnitAddCircle) (s₁ := (Finset.univ : Finset (Fin k)))
            (s₂ := (Finset.univ : Finset (Fin k))) rfl fun r _ ↦ ?_
          have hvr := congr_fun (hv_eq r) idx
          dsimp only [torusProjIdx] at hvr
          rwa [hhomeo_apply] at hvr
        exact ⟨∑ r : Fin k, v r, hsum_K, hproj_sum⟩
      ext w; simp only [Set.mem_univ, iff_true]
      have hmem : heTorus_homeo.symm w ∈ W_d := by rw [hWd_univ]; exact Set.mem_univ _
      simpa [W_d] using hmem
  let y_star : Fin m ⊕ Fin n → ℝ := Sum.elim b (fun _ ↦ 0)
  have hmem_W : torusProjIdx y_star ∈ W_closed := by rw [hW_closed_univ]; exact Set.mem_univ _
  obtain ⟨v, hvK, hv_proj⟩ := hmem_W
  have hex_z : ∀ idx : Fin m ⊕ Fin n, ∃ z : ℤ, y_star idx - v idx = (z : ℝ) := fun idx ↦ by
    have hk := congr_fun hv_proj idx
    simp only [torusProjIdx, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one] at hk
    obtain ⟨z, hz⟩ := hk; exact ⟨-z, by push_cast; linarith⟩
  choose z hz using hex_z
  let p : Fin m → ℤ := fun i ↦ z (Sum.inl i)
  let q : Fin n → ℤ := fun j ↦ z (Sum.inr j)
  have hv_eq : v = y_star - fun idx ↦ (z idx : ℝ) := by
    ext idx; simp only [Pi.sub_apply]; linarith [hz idx]
  have hTv : ∀ idx : Fin m ⊕ Fin n, |T v idx| ≤ (h + 1) / 2 := fun idx ↦
    (hvK idx).trans (div_le_div_of_nonneg_right hk_le_h1 zero_le_two)
  refine ⟨-q, ?_, ?_⟩
  · rw [distIntVec_le_iff (by positivity)]; intro i
    have hvi := hTv (Sum.inl i)
    have hvi_eq : T v (Sum.inl i) =
        C⁻¹ * ((b i - (p i : ℝ)) + ((A *ᵥ (fun j ↦ (q j : ℝ))) i)) := by
      simp only [T, transferenceEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Sum.elim_inl, hv_eq, Pi.sub_apply, y_star, Sum.elim_inr, zero_sub, mul_neg,
        Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, p, q]
      ring
    rw [hvi_eq, abs_mul, abs_of_pos (inv_pos.mpr hC)] at hvi
    have hbound : |(A *ᵥ (fun j ↦ ((-q) j : ℝ)) - b) i - ((-p i : ℤ) : ℝ)| ≤
        (1 / 2) * (h + 1) * C := by
      have habs_eq : |(A *ᵥ (fun j ↦ ((-q) j : ℝ)) - b) i - ((-p i : ℤ) : ℝ)| =
          |(b i - (p i : ℝ)) + (A *ᵥ (fun j ↦ (q j : ℝ))) i| := by
        simp only [Pi.sub_apply, Pi.neg_apply, Int.cast_neg, Matrix.mulVec, dotProduct,
          mul_neg, Finset.sum_neg_distrib]
        rw [← abs_neg]; congr 1; ring
      rw [habs_eq]
      have hmul := mul_le_mul_of_nonneg_left hvi hC.le
      rw [mul_inv_cancel_left₀ hC.ne'] at hmul; linarith
    rw [UnitAddCircle.norm_eq]; exact (round_le _ (-p i)).trans hbound
  · rw [norm_neg, pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    have hvj := hTv (Sum.inr j)
    have hvj_eq : T v (Sum.inr j) = X⁻¹ * (-(q j : ℝ)) := by
      simp [T, transferenceEquiv, hv_eq, y_star, q]
    rw [hvj_eq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hX)] at hvj
    rw [Int.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left hvj hX.le
    rw [mul_inv_cancel_left₀ hX.ne'] at hmul; linarith

/-- **Dyadic return-scale inhomogeneous transference**: if `ℓ ∈ returnSet A ε`
with `ε > 0`, then for every `b ∈ ℝᵐ` there exists `q ∈ ℤⁿ` with
`‖A q - b‖_ℤ ≤ (1 / 2)(ε^(-m) + 1) ε 2^(-(n/m) ℓ)` and `‖q‖ ≤ (1 / 2)(ε^(-m) + 1) 2^ℓ`. -/
theorem return_scale_transference {m n : ℕ} (hm : 1 ≤ m) (_hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hℓ : ℓ ∈ returnSet A ε) (b : Fin m → ℝ) :
    ∃ q : Fin n → ℤ,
      distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) ≤
        (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) ∧
      ‖q‖ ≤ (1 / 2) * (ε ^ (-(m : ℝ)) + 1) * (2 : ℝ) ^ ℓ := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let C : ℝ := ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ))
  let X : ℝ := (2 : ℝ) ^ ℓ
  have hC_pos : 0 < C := by positivity
  have hX_pos : 0 < X := by positivity
  have hh_eq : X ^ (-(n : ℝ)) * C ^ (-(m : ℝ)) = ε ^ (-(m : ℝ)) := by
    dsimp only [C, X]
    rw [Real.mul_rpow hε.le (by positivity), ← Real.rpow_natCast (2 : ℝ) ℓ,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
      mul_comm (ε ^ (-(m : ℝ))), ← mul_assoc, ← Real.rpow_add zero_lt_two]
    have hexp : (ℓ : ℝ) * -(n : ℝ) + -(n : ℝ) / (m : ℝ) * (ℓ : ℝ) * -(m : ℝ) = 0 := by
      field_simp [hmR.ne']; ring
    rw [hexp, Real.rpow_zero, one_mul]
  obtain ⟨q, hq1, hq2⟩ := cassels_transference A hC_pos hX_pos
    (fun q hq0 hqX ↦ hℓ.2 q hq0 hqX) b
  rw [hh_eq] at hq1 hq2
  refine ⟨q, ?_, hq2⟩
  simpa [C, mul_assoc] using hq1

end

end Papers.arxiv_2306_00847
