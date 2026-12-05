module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.ColoredFan
public import Papers.arxiv_2311_09314.ColoredChow
public import Papers.arxiv_2311_09314.NormalComplex
public import Papers.arxiv_2311_09314.HallRadoMixedVolume

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Normal Complexes of the `π`-Colored Fan

Formalizes Section 3.2 (first half) of Clader, Damiolini, Eur, Huang, and Li, *Multimatroids and
Rational Curves with Cyclic Action* (`arXiv:2311.09314`, compiled source `CDEHLV2.tex`): the
geometric realization `coloredRealizedFan` of the `π`-colored fan `Σ^π` in `N^π_ℝ`, the chamber
decomposition (`eq:NCSigmapi`), the orthonormal chamber volume `volT` (`eq:VolT`), Lemma 3.5
(`lem:volT`), maximal chain indexing, and the total volume `volPi` (`eq:volpi`).

## Main declarations

- `coloredRealizedFan`, `coloredRealizedFan_maxCones`,
  `normalComplex_coloredRealizedFan_eq_biUnion` (`eq:NCSigmapi`).
- `barSpan`, `coordT`, `volT`, `volT_stdSimplex` (`eq:VolT`).
- `chainMem`, `chainSet`, `chainElem`, `chainMemEquiv`, `chainElemEquiv`.
- `coneSpan_eq_barSpan`, `coneNormVol_eq_volT` (`lem:volT`), `coordT_image_conePolytope_eq`,
  `volPi` (`eq:volpi`), `normalComplexVol_coloredRealizedFan_eq_volPi`.
-/

@[expose] public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan
open scoped InnerProductSpace

/-! ### 1. Algebraic & Measure Helpers -/

section Helpers

theorem inner_eBarSet_eq {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    [DecidableEq ι] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (m : NpiSpace π hfib) (S : Finset E) :
    ⟪m, eBarSet π hfib S⟫_ℝ = ∑ e ∈ S, ⟪m, eBar π hfib e⟫_ℝ := by
  change ⟪m, ∑ e ∈ S, eBar π hfib e⟫_ℝ = _
  rw [inner_sum]

theorem eBarSet_eq_sum {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (S : Finset E) :
    eBarSet π hfib S = ∑ e ∈ S, eBar π hfib e := rfl

theorem inner_eBarSet_eBar_of_subset {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    [DecidableEq ι] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {T : ColoredFinset π} {S : Finset E} (hST : S ⊆ T.1) {e : E} (he : e ∈ T.1) :
    ⟪eBarSet π hfib S, eBar π hfib e⟫_ℝ = if e ∈ S then 1 else 0 := by
  rw [eBarSet_eq_sum, sum_inner]
  by_cases heS : e ∈ S
  · simp only [heS, ↓reduceIte]
    rw [Finset.sum_eq_single e
      (fun x hx hne ↦ inner_eBar_of_ne_color π hfib fun h ↦ hne (T.isColored (hST hx) he h))
      (fun h ↦ absurd heS h), inner_eBar_self]
  · simp only [heS, ↓reduceIte]
    exact Finset.sum_eq_zero fun x hx ↦ inner_eBar_of_ne_color π hfib fun h ↦
      heS ((T.isColored (hST hx) he h) ▸ hx)

theorem sum_tail_diff_fin {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∑ k : Fin n with i ≤ k,
      (if hk : k.1 + 1 < n then f k - f ⟨k.1 + 1, hk⟩ else f k) = f i := by
  suffices h : ∀ d (i : Fin n), n - 1 - i.1 = d →
      ∑ k : Fin n with i ≤ k,
        (if hk : k.1 + 1 < n then f k - f ⟨k.1 + 1, hk⟩ else f k) = f i from
    h (n - 1 - i.1) i rfl
  intro d; induction d with
  | zero =>
    intro i hi
    have hnot : ¬ i.1 + 1 < n := by omega
    have hfil : Finset.univ.filter (fun k : Fin n ↦ i ≤ k) = {i} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]; omega
    rw [hfil, Finset.sum_singleton]
    simp only [hnot, ↓reduceDIte]
  | succ d ih =>
    intro i hi
    have hlt : i.1 + 1 < n := by omega
    let i' : Fin n := ⟨i.1 + 1, hlt⟩
    have hfil : Finset.univ.filter (fun k : Fin n ↦ i ≤ k) =
        insert i (Finset.univ.filter (fun k : Fin n ↦ i' ≤ k)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, i']; omega
    have hnot : i ∉ Finset.univ.filter (fun k : Fin n ↦ i' ≤ k) := by
      simp [Fin.le_def, i']
    rw [hfil, Finset.sum_insert hnot]
    simp only [hlt, ↓reduceDIte]
    rw [ih i' (by dsimp [i']; omega), sub_add_cancel]

theorem sum_smul_prefix_eq_sum_tail {M : Type*} [AddCommGroup M] [Module ℝ M]
    {n : ℕ} (c : Fin n → ℝ) (v : Fin n → M) :
    ∑ k : Fin n, c k • (∑ i : Fin n with i ≤ k, v i) =
      ∑ i : Fin n, (∑ k : Fin n with i ≤ k, c k) • v i := by
  simp only [Finset.sum_filter, Finset.smul_sum, Finset.sum_smul, smul_ite, smul_zero, ite_smul,
    zero_smul]
  exact Finset.sum_comm

theorem sum_prefix_succ_sub {n : ℕ} (g : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ i : Fin n with i.1 < k, (g (i.1 + 1) - g i.1) = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let kf : Fin n := ⟨k, hk⟩
    have hfil : Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
        insert kf (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, kf]; omega
    have hnot : kf ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < k) := by simp [kf]
    rw [hfil, Finset.sum_insert hnot, ih (Nat.le_of_succ_le hk)]; dsimp [kf]; ring

private lemma volume_image_piCongrLeft {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (S : Set (α → ℝ)) :
    MeasureTheory.volume ((Equiv.piCongrLeft (fun _ : β ↦ ℝ) e) '' S) =
      MeasureTheory.volume S := by
  let me : (α → ℝ) ≃ᵐ (β → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : β ↦ ℝ) e
  have hmp : MeasureTheory.MeasurePreserving me MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : β ↦ ℝ) e
  change MeasureTheory.volume (me '' S) = MeasureTheory.volume S
  rw [← hmp.map_eq, me.measurableEmbedding.map_apply, Set.preimage_image_eq S me.injective]

private lemma measure_biUnion_finset_eq_sum {α β : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset β) {f : β → Set α}
    (hmeas : ∀ b ∈ s, MeasurableSet (f b))
    (hinter : ∀ b₁ ∈ s, ∀ b₂ ∈ s, b₁ ≠ b₂ → μ (f b₁ ∩ f b₂) = 0) :
    μ (⋃ b ∈ s, f b) = ∑ b ∈ s, μ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hm_s : MeasurableSet (⋃ b ∈ s, f b) :=
      Finset.measurableSet_biUnion s fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
    have h0 : μ (f a ∩ ⋃ b ∈ s, f b) = 0 := by
      rw [Set.inter_iUnion₂]
      exact (MeasureTheory.measure_biUnion_null_iff s.countable_toSet).mpr fun b hb ↦ hinter a
        (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have hadd := MeasureTheory.measure_union_add_inter (μ := μ) (s := f a) (t := ⋃ b ∈ s, f b) hm_s
    rw [h0, add_zero] at hadd
    rw [hadd, ih (fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb))
      (fun b₁ hb₁ b₂ hb₂ hne ↦
        hinter b₁ (Finset.mem_insert_of_mem hb₁) b₂ (Finset.mem_insert_of_mem hb₂) hne)]

private noncomputable def stdSimplexRealizedFan (n : ℕ) :
    RealizedFan (Fin n) (EuclideanSpace ℝ (Fin n)) where
  fan :=
    { dim := n
      cones := Finset.univ
      empty_mem := Finset.mem_univ _
      singleton_mem _ := Finset.mem_univ _
      down_closed _ _ := Finset.mem_univ _
      card_le_dim {σ} _ := (Finset.card_le_univ σ).trans (Fintype.card_fin n).le
      pure _ := ⟨Finset.univ, Finset.mem_univ _, Finset.subset_univ _, by simp⟩
      linForms := ⊤
      simplicial _ c := ⟨c, trivial, fun _ _ ↦ rfl⟩ }
  ray i := EuclideanSpace.single i (1 : ℝ)
  cone_linIndep _ _ :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent.comp
      Subtype.val Subtype.coe_injective
  linForms_eq := by
    ext f
    refine ⟨fun _ ↦ ⟨WithLp.toLp 2 f, funext fun i ↦ ?_⟩, fun _ ↦ Submodule.mem_top⟩
    change ⟪WithLp.toLp 2 f, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = f i
    rw [EuclideanSpace.inner_single_right, one_mul]
    simp

/-- The standard `|α|`-simplex `conv(0, {e_a | a ∈ α}) ⊆ (α → ℝ)` has normalized volume
`|α|! * vol(Δ_α) = 1`. -/
theorem factorial_mul_volume_stdSimplex {α : Type*} [Fintype α] [DecidableEq α] :
    ((Fintype.card α).factorial : ℝ) *
        MeasureTheory.volume.real
          (convexHull ℝ (insert (0 : α → ℝ) (Set.range fun a : α ↦ Pi.single a (1 : ℝ)))) = 1 := by
  let n := Fintype.card α
  let F := stdSimplexRealizedFan n
  have huniv : (Finset.univ : Finset (Fin n)) ∈ F.fan.cones := by
    change (Finset.univ : Finset (Fin n)) ∈ Finset.univ
    exact Finset.mem_univ _
  have h1 := F.coneNormVol_unitSimplex (σ := (Finset.univ : Finset (Fin n))) huniv
  change (((Finset.univ : Finset (Fin n)).card.factorial : ℝ) *
      MeasureTheory.volume.real (F.coneCoord Finset.univ ''
        convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n))
          (Set.range (F.dualBasis huniv))))) = 1 at h1
  rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp,
    show F.coneCoord Finset.univ ∘ F.dualBasis huniv =
        fun v : ↥(Finset.univ : Finset (Fin n)) ↦ Pi.single v (1 : ℝ) from
      funext fun v ↦ F.coneCoord_dualBasis huniv v,
    Finset.card_univ, Fintype.card_fin] at h1
  let e : ↥(Finset.univ : Finset (Fin n)) ≃ α :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (Fintype.equivFin α).symm
  let p := Equiv.piCongrLeft (fun _ : α ↦ ℝ) e
  let pLM : (↥(Finset.univ : Finset (Fin n)) → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun f a ↦ f (e.symm a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hp_eq : ∀ f, p f = pLM f := fun f ↦ funext fun a ↦ by
    simpa [p, pLM] using
      Equiv.piCongrLeft_apply_apply (fun _ : α ↦ ℝ) e f (e.symm a)
  have hp_single : ∀ v, pLM (Pi.single v (1 : ℝ)) = Pi.single (e v) (1 : ℝ) := fun v ↦ by
    ext a
    change (Pi.single v (1 : ℝ) : ↥(Finset.univ : Finset (Fin n)) → ℝ) (e.symm a) =
      (Pi.single (e v) (1 : ℝ) : α → ℝ) a
    simp [Pi.single_apply, e.symm_apply_eq]
  have himg : p '' convexHull ℝ (insert (0 : ↥(Finset.univ : Finset (Fin n)) → ℝ)
        (Set.range fun v ↦ Pi.single v (1 : ℝ))) =
      convexHull ℝ (insert (0 : α → ℝ) (Set.range fun a : α ↦ Pi.single a (1 : ℝ))) := by
    rw [Set.image_congr fun f _ ↦ hp_eq f]
    rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
    congr 2; ext y; simp only [Set.mem_range, Function.comp_apply, hp_single]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩,
      fun ⟨a, ha⟩ ↦ ⟨e.symm a, by rw [Equiv.apply_symm_apply]; exact ha⟩⟩
  rw [← himg, MeasureTheory.measureReal_def, volume_image_piCongrLeft e]
  exact h1

end Helpers

/-! ### 2. Realized `π`-Colored Fan, Chambers, `barSpan`, `coordT`, and `volT` -/

section RealizedColoredFan

/-- The subspace `ℝ̄^T = span_ℝ {ē_e | e ∈ T} ⊆ N^π_ℝ` associated to a colored set `T`. -/
noncomputable def barSpan {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (T : ColoredFinset π) :
    Submodule ℝ (NpiSpace π hfib) :=
  Submodule.span ℝ (Set.range fun e : ↥T.1 ↦ eBar π hfib e.1)

/-- The orthonormal coordinate map `N^π_ℝ → ℝ^T` sending `m ↦ (e ↦ ⟪m, ē_e⟫)`. -/
noncomputable def coordT {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (T : ColoredFinset π) :
    NpiSpace π hfib →ₗ[ℝ] (↥T.1 → ℝ) where
  toFun m e := ⟪m, eBar π hfib e.1⟫_ℝ
  map_add' _ _ := by ext e; exact inner_add_left _ _ _
  map_smul' _ _ := by ext e; exact real_inner_smul_left _ _ _

@[simp] theorem coordT_apply {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (T : ColoredFinset π)
    (m : NpiSpace π hfib) (e : ↥T.1) :
    coordT π hfib T m e = ⟪m, eBar π hfib e.1⟫_ℝ := rfl

theorem coordT_eBar {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (T : ColoredFinset π) (e : ↥T.1) :
    coordT π hfib T (eBar π hfib e.1) = Pi.single e (1 : ℝ) := by
  have horth := (orthonormal_iff_ite.mp (orthonormal_eBar_of_isColored π hfib T))
  ext e'; rw [coordT_apply, horth e e', Pi.single_apply]; simp [eq_comm]

/-- The normalized volume `vol_T` on `ℝ̄^T` assigning volume `1` to the standard simplex
`conv(0, {ē_e | e ∈ T})` (`eq:VolT`). -/
noncomputable def volT {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (T : ColoredFinset π)
    (A : Set (NpiSpace π hfib)) : ℝ :=
  (T.1.card.factorial : ℝ) * MeasureTheory.volume.real (coordT π hfib T '' A)

/-- Normalization check (`eq:VolT`): the standard simplex `conv(0, {ē_e | e ∈ T})`
has `volT = 1`. -/
theorem volT_stdSimplex {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (T : ColoredFinset π) :
    volT π hfib T (convexHull ℝ (insert 0 (Set.range fun e : ↥T.1 ↦ eBar π hfib e.1))) = 1 := by
  rw [volT, LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
  have hcomp : coordT π hfib T ∘ (fun e : ↥T.1 ↦ eBar π hfib e.1) =
      fun e : ↥T.1 ↦ Pi.single e (1 : ℝ) := funext (coordT_eBar π hfib T)
  rw [hcomp, ← Fintype.card_coe T.1]
  exact factorial_mul_volume_stdSimplex

section FanRealization

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- The geometric realization of the `π`-colored simplicial fan `Σ^π` in `N^π_ℝ`
(Section 3.2). -/
noncomputable def coloredRealizedFan (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    RealizedFan (NonemptyColored π) (NpiSpace π hfib) where
  fan := coloredFan π hfib
  ray S := eBarSet π hfib S.1.1
  cone_linIndep _ hσ :=
    linearIndependent_eBarSet_chain π hfib ((mem_coloredFan_cones_iff π hfib).mp hσ)
  linForms_eq := coloredFan_linForms_eq π hfib

@[simp] theorem coloredRealizedFan_fan (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredRealizedFan π hfib).fan = coloredFan π hfib := rfl

@[simp] theorem coloredRealizedFan_ray (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) :
    (coloredRealizedFan π hfib).ray S = eBarSet π hfib S.1.1 := rfl

theorem coloredRealizedFan_maxCones (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredRealizedFan π hfib).maxCones = maxChains π := by
  ext σ; simp

/-- Chamber decomposition of the normal complex of `Σ^π` (`eq:NCSigmapi`). -/
theorem normalComplex_coloredRealizedFan_eq_biUnion (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (a : NonemptyColored π → ℝ) :
    (coloredRealizedFan π hfib).normalComplex a =
      ⋃ T ∈ maxColoredFinset π, ⋃ σ ∈ maxChainsWithTop π T,
        (coloredRealizedFan π hfib).conePolytope σ a := by
  rw [RealizedFan.normalComplex_def, coloredRealizedFan_maxCones,
    maxChains_eq_biUnion_maxChainsWithTop]
  ext m
  simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨σ, ⟨T, hT, hσT⟩, hm⟩ ↦
      ⟨T, mem_maxColoredFinset_iff.mpr
          (isMaxColored_iff_isColored_and_card_eq.mpr ⟨T.isColored, hT⟩),
        σ, hσT, hm⟩,
    fun ⟨T, hT, σ, hσT, hm⟩ ↦
      ⟨σ, ⟨T, (isMaxColored_iff_isColored_and_card_eq.mp (mem_maxColoredFinset_iff.mp hT)).2,
        hσT⟩, hm⟩⟩

end FanRealization
end RealizedColoredFan

/-! ### 3. Maximal Chain Indexing, Lemma 3.5 (`lem:volT`), and `volPi` (`eq:volpi`) -/

section ChainIndexing

variable {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]

/-- The unique element of a maximal colored chain `σ` having cardinality `k.1 + 1`. -/
noncomputable def chainMem {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : Fin (Fintype.card ι)) : NonemptyColored π :=
  (existsUnique_mem_card_of_mem_maxChains hσ (Nat.succ_pos k.1) k.2).choose

theorem chainMem_mem {π : E → ι} {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π)
    (k : Fin (Fintype.card ι)) : chainMem hσ k ∈ σ :=
  (existsUnique_mem_card_of_mem_maxChains hσ (Nat.succ_pos k.1) k.2).choose_spec.1.1

theorem chainMem_card {π : E → ι} {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π)
    (k : Fin (Fintype.card ι)) : (chainMem hσ k).1.1.card = k.1 + 1 :=
  (existsUnique_mem_card_of_mem_maxChains hσ (Nat.succ_pos k.1) k.2).choose_spec.1.2

theorem chainMem_unique {π : E → ι} {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π)
    {k : Fin (Fintype.card ι)} {S : NonemptyColored π} (hSσ : S ∈ σ)
    (hSc : S.1.1.card = k.1 + 1) : S = chainMem hσ k :=
  (existsUnique_mem_card_of_mem_maxChains hσ (Nat.succ_pos k.1) k.2).choose_spec.2 S ⟨hSσ, hSc⟩

/-- Bijection `Fin (Fintype.card ι) ≃ ↥σ` ordering a maximal colored chain `σ` by cardinality. -/
noncomputable def chainMemEquiv {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) : Fin (Fintype.card ι) ≃ ↥σ where
  toFun k := ⟨chainMem hσ k, chainMem_mem hσ k⟩
  invFun S := ⟨S.1.1.1.card - 1, by have := S.1.card_pos; have := S.1.card_le; omega⟩
  left_inv k := Fin.ext (by simp [chainMem_card hσ k])
  right_inv S := by
    have hc := S.1.card_pos
    refine Subtype.ext (chainMem_unique hσ S.2 ?_).symm
    dsimp only
    omega

/-- The `k`-th colored set `S_k` of a maximal chain `σ` (`S_0 = ⊥`, and `S_k ∈ σ` of card `k` for
`1 ≤ k ≤ n`). -/
noncomputable def chainSet {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : ℕ) : ColoredFinset π :=
  if h : 1 ≤ k ∧ k ≤ Fintype.card ι then (chainMem hσ ⟨k - 1, by omega⟩).1 else ⊥

@[simp] theorem chainSet_zero {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) : chainSet hσ 0 = ⊥ := by simp [chainSet]

theorem chainSet_succ {π : E → ι} {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π)
    (k : Fin (Fintype.card ι)) : chainSet hσ (k.1 + 1) = (chainMem hσ k).1 := by
  have h : 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ Fintype.card ι := ⟨Nat.succ_pos _, k.2⟩
  simp [chainSet, h]

theorem chainSet_card {π : E → ι} {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π)
    {k : ℕ} (hk : k ≤ Fintype.card ι) : (chainSet hσ k).1.card = k := by
  cases k with
  | zero => simp
  | succ k => rw [chainSet_succ hσ ⟨k, hk⟩]; exact chainMem_card hσ ⟨k, hk⟩

theorem chainSet_mono {π : E → ι} {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Fintype.card ι) : chainSet hσ i ≤ chainSet hσ j := by
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [chainSet_succ hσ ⟨i, by omega⟩, chainSet_succ hσ ⟨j, hj⟩, ColoredFinset.le_iff]
      have hch := (mem_maxChains_iff.mp hσ).1
      rcases hch _ (chainMem_mem hσ ⟨i, by omega⟩) _ (chainMem_mem hσ ⟨j, hj⟩) with h1 | h2
      · exact h1
      · have hci := chainMem_card hσ ⟨i, by omega⟩
        have hcj := chainMem_card hσ ⟨j, hj⟩
        dsimp only at hci hcj
        exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm.subset

theorem chainSet_top {π : E → ι} {T : ColoredFinset π} {σ : Finset (NonemptyColored π)}
    (hT : IsMaxColored π T.1) (hσT : σ ∈ maxChainsWithTop π T) :
    chainSet (mem_maxChainsWithTop_iff.mp hσT).1 (Fintype.card ι) = T := by
  have hσ := (mem_maxChainsWithTop_iff.mp hσT).1
  have hle := (mem_maxChainsWithTop_iff.mp hσT).2
  cases hn : Fintype.card ι with
  | zero =>
    rw [chainSet_zero]
    exact ColoredFinset.ext (Finset.card_eq_zero.mp (hT.card_eq.trans hn)).symm
  | succ m =>
    have hsub : (chainSet hσ (m + 1)).1 ⊆ T.1 := by
      rw [chainSet_succ hσ ⟨m, by omega⟩]
      exact hle _ (chainMem_mem hσ ⟨m, by omega⟩)
    exact ColoredFinset.ext (Finset.eq_of_subset_of_card_le hsub
      (by rw [chainSet_card hσ (by omega), hT.card_eq, hn]))

theorem card_sdiff_chainSet_succ {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : Fin (Fintype.card ι)) :
    ((chainSet hσ (k.1 + 1)).1 \ (chainSet hσ k.1).1).card = 1 := by
  rw [Finset.card_sdiff_of_subset (chainSet_mono hσ (Nat.le_succ k.1) k.2),
    chainSet_card hσ k.2, chainSet_card hσ (Nat.le_of_succ_le k.2)]
  omega

/-- The unique element `j_{k+1} ∈ S_{k+1} \ S_k` added at step `k` of a maximal chain `σ`. -/
noncomputable def chainElem {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : Fin (Fintype.card ι)) : E :=
  (Finset.card_eq_one.mp (card_sdiff_chainSet_succ hσ k)).choose

theorem chainSet_sdiff_eq_singleton {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : Fin (Fintype.card ι)) :
    (chainSet hσ (k.1 + 1)).1 \ (chainSet hσ k.1).1 = {chainElem hσ k} :=
  (Finset.card_eq_one.mp (card_sdiff_chainSet_succ hσ k)).choose_spec

theorem chainElem_mem_succ {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : Fin (Fintype.card ι)) :
    chainElem hσ k ∈ (chainSet hσ (k.1 + 1)).1 :=
  (Finset.mem_sdiff.mp (chainSet_sdiff_eq_singleton hσ k ▸ Finset.mem_singleton_self _)).1

theorem chainElem_notMem {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : Fin (Fintype.card ι)) :
    chainElem hσ k ∉ (chainSet hσ k.1).1 :=
  (Finset.mem_sdiff.mp (chainSet_sdiff_eq_singleton hσ k ▸ Finset.mem_singleton_self _)).2

theorem chainSet_succ_eq_insert {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : Fin (Fintype.card ι)) :
    (chainSet hσ (k.1 + 1)).1 = insert (chainElem hσ k) (chainSet hσ k.1).1 := by
  have h := Finset.sdiff_union_of_subset (chainSet_mono hσ (Nat.le_succ k.1) k.2)
  rw [chainSet_sdiff_eq_singleton hσ k, Finset.singleton_union] at h
  exact h.symm

theorem chainElem_injective {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) : Function.Injective (chainElem hσ) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact chainElem_notMem hσ j (hij ▸ chainSet_mono hσ hlt (Nat.le_of_succ_le j.2)
      (chainElem_mem_succ hσ i))
  · exact chainElem_notMem hσ i (hij.symm ▸ chainSet_mono hσ hgt (Nat.le_of_succ_le i.2)
      (chainElem_mem_succ hσ j))

theorem chainSet_eq_image_chainElem {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (chainSet hσ k).1 =
      (Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.1 < k)).image (chainElem hσ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let kf : Fin (Fintype.card ι) := ⟨k, hk⟩
    have hfil : Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.1 < k + 1) =
        insert kf (Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.1 < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, kf]; omega
    rw [chainSet_succ_eq_insert hσ kf, ih (Nat.le_of_succ_le hk), hfil, Finset.image_insert]

theorem chainMem_eq_image_chainElem {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChains π) (k : Fin (Fintype.card ι)) :
    (chainMem hσ k).1.1 =
      (Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i ≤ k)).image (chainElem hσ) := by
  rw [← chainSet_succ hσ k, chainSet_eq_image_chainElem hσ k.2]
  congr 1

/-- Bijection `Fin (Fintype.card ι) ≃ ↥T.1` induced by the step elements `j_1, …, j_n` of a maximal
chain `σ ∈ maxChainsWithTop π T`. -/
noncomputable def chainElemEquiv {π : E → ι} {T : ColoredFinset π} {σ : Finset (NonemptyColored π)}
    (hT : IsMaxColored π T.1) (hσT : σ ∈ maxChainsWithTop π T) :
    Fin (Fintype.card ι) ≃ ↥T.1 :=
  let hσ := (mem_maxChainsWithTop_iff.mp hσT).1
  let f : Fin (Fintype.card ι) → ↥T.1 := fun k ↦
    ⟨chainElem hσ k, (mem_maxChainsWithTop_iff.mp hσT).2 (chainMem hσ k) (chainMem_mem hσ k)
      (by rw [← chainSet_succ hσ k]; exact chainElem_mem_succ hσ k)⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ chainElem_injective hσ (congrArg Subtype.val h), by simp [hT.card_eq]⟩)

@[simp] theorem chainElemEquiv_coe {π : E → ι} {T : ColoredFinset π}
    {σ : Finset (NonemptyColored π)} (hT : IsMaxColored π T.1) (hσT : σ ∈ maxChainsWithTop π T)
    (k : Fin (Fintype.card ι)) :
    (chainElemEquiv hT hσT k).1 = chainElem (mem_maxChainsWithTop_iff.mp hσT).1 k := rfl

end ChainIndexing

section VolTAndVolPi

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- For any maximally colored `T` and any `σ ∈ maxChainsWithTop π T`, `coneSpan σ = barSpan T`. -/
theorem coneSpan_eq_barSpan (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {T : ColoredFinset π} (hT : IsMaxColored π T.1) {σ : Finset (NonemptyColored π)}
    (hσT : σ ∈ maxChainsWithTop π T) :
    (coloredRealizedFan π hfib).coneSpan σ = barSpan π hfib T := by
  have hσ := (mem_maxChainsWithTop_iff.mp hσT).1
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨S, rfl⟩
    change eBarSet π hfib S.1.1.1 ∈ barSpan π hfib T
    rw [eBarSet_eq_sum]
    exact Submodule.sum_mem _ fun e he ↦ Submodule.subset_span
      ⟨⟨e, (mem_maxChainsWithTop_iff.mp hσT).2 S.1 S.2 he⟩, rfl⟩
  · rintro _ ⟨e, rfl⟩
    let k := (chainElemEquiv hT hσT).symm e
    have hek : chainElem hσ k = e.1 := by
      rw [← chainElemEquiv_coe hT hσT k, Equiv.apply_symm_apply]
    have hmem : eBar π hfib (chainElem hσ k) ∈ (coloredRealizedFan π hfib).coneSpan σ := by
      have hsum : eBarSet π hfib (chainSet hσ (k.1 + 1)).1 =
          eBar π hfib (chainElem hσ k) + eBarSet π hfib (chainSet hσ k.1).1 := by
        rw [eBarSet_eq_sum, eBarSet_eq_sum, chainSet_succ_eq_insert hσ k,
          Finset.sum_insert (chainElem_notMem hσ k)]
      have hEq : eBar π hfib (chainElem hσ k) =
          eBarSet π hfib (chainSet hσ (k.1 + 1)).1 - eBarSet π hfib (chainSet hσ k.1).1 :=
        eq_sub_of_add_eq hsum.symm
      rw [hEq]; refine Submodule.sub_mem _ ?_ ?_
      · rw [chainSet_succ hσ k]
        exact Submodule.subset_span ⟨⟨chainMem hσ k, chainMem_mem hσ k⟩, rfl⟩
      · cases hk : k.1 with
        | zero =>
          rw [chainSet_zero, ColoredFinset.coe_bot, eBarSet_eq_sum, Finset.sum_empty]
          exact Submodule.zero_mem _
        | succ m =>
          rw [chainSet_succ hσ ⟨m, by omega⟩]
          exact Submodule.subset_span ⟨⟨chainMem hσ ⟨m, by omega⟩, chainMem_mem hσ ⟨m, by omega⟩⟩,
            rfl⟩
    rwa [hek] at hmem

/-- **Lemma 3.5 (`lem:volT`)**: for any maximally colored `T` and any maximal chain
`σ ∈ maxChainsWithTop π T`, the dual-lattice normalized volume `coneNormVol σ` coincides with
`volT T`. -/
theorem coneNormVol_eq_volT (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {T : ColoredFinset π} (hT : IsMaxColored π T.1) {σ : Finset (NonemptyColored π)}
    (hσT : σ ∈ maxChainsWithTop π T) (A : Set (NpiSpace π hfib)) :
    (coloredRealizedFan π hfib).coneNormVol σ A = volT π hfib T A := by
  have hσ := (mem_maxChainsWithTop_iff.mp hσT).1
  let n := Fintype.card ι
  let eσ : Fin n ≃ ↥σ := chainMemEquiv hσ
  let eT : Fin n ≃ ↥T.1 := chainElemEquiv hT hσT
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ if j ≤ i then 1 else 0
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' M
  have hL_apply : ∀ (y : Fin n → ℝ) (k : Fin n), L y k = ∑ i : Fin n with i ≤ k, y i := by
    intro y k
    change (M.mulVec y) k = _
    simp only [Matrix.mulVec, dotProduct, M, ite_mul, one_mul, zero_mul, Finset.sum_filter]
  have hdet : LinearMap.det L = 1 := by
    rw [LinearMap.det_toLin']
    have hlow : M.IsLowerTriangular := fun i j hij ↦ by
      change (if j ≤ i then (1 : ℝ) else 0) = 0
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hij)
    rw [Matrix.det_of_isLowerTriangular M hlow]
    exact Finset.prod_eq_one fun i _ ↦ by simp [M]
  let pσ := Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eσ.symm
  let pT := Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eT.symm
  have hfactor : ∀ m : NpiSpace π hfib,
      pσ ((coloredRealizedFan π hfib).coneCoord σ m) = L (pT (coordT π hfib T m)) := by
    intro m; funext k
    rw [hL_apply]
    have h1 : pσ ((coloredRealizedFan π hfib).coneCoord σ m) k =
        ⟪m, eBarSet π hfib (chainMem hσ k).1.1⟫_ℝ := by
      dsimp only [pσ]
      conv_lhs => rw [← eσ.symm_apply_apply k]
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    rw [h1, inner_eBarSet_eq, chainMem_eq_image_chainElem hσ k,
      Finset.sum_image (fun a _ b _ h ↦ chainElem_injective hσ h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : pT (coordT π hfib T m) i = ⟪m, eBar π hfib (chainElem hσ i)⟫_ℝ := by
      dsimp only [pT]
      conv_lhs => rw [← eT.symm_apply_apply i]
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    exact h2.symm
  have himg : pσ '' ((coloredRealizedFan π hfib).coneCoord σ '' A) =
      L '' (pT '' (coordT π hfib T '' A)) := by
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨pT (coordT π hfib T m), ⟨coordT π hfib T m, ⟨m, hm, rfl⟩, rfl⟩, (hfactor m).symm⟩
    · rintro ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(coloredRealizedFan π hfib).coneCoord σ m, ⟨m, hm, rfl⟩, hfactor m⟩
  have hvol : MeasureTheory.volume ((coloredRealizedFan π hfib).coneCoord σ '' A) =
      MeasureTheory.volume (coordT π hfib T '' A) := by
    rw [← volume_image_piCongrLeft eσ.symm, himg, MeasureTheory.Measure.addHaar_image_linearMap,
      hdet, abs_one, ENNReal.ofReal_one, one_mul, volume_image_piCongrLeft eT.symm]
  have hcard : σ.card = T.1.card := ((mem_maxChains_iff.mp hσ).2).trans hT.card_eq.symm
  change (σ.card.factorial : ℝ) * MeasureTheory.volume.real _ =
    (T.1.card.factorial : ℝ) * MeasureTheory.volume.real _
  rw [hcard, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hvol]

/-- Explicit coordinate description of `coordT T '' conePolytope σ a` for `σ ∈ maxChainsWithTop T`:
vectors `y : ↥T.1 → ℝ` nonnegative, antitone along the step order `eT`, and with prefix sums
bounded by `a`. -/
theorem coordT_image_conePolytope_eq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {T : ColoredFinset π} (hT : IsMaxColored π T.1) {σ : Finset (NonemptyColored π)}
    (hσT : σ ∈ maxChainsWithTop π T) (a : NonemptyColored π → ℝ) :
    coordT π hfib T '' (coloredRealizedFan π hfib).conePolytope σ a =
      {y : ↥T.1 → ℝ | (∀ k, 0 ≤ y (chainElemEquiv hT hσT k)) ∧
        (∀ i j, i ≤ j → y (chainElemEquiv hT hσT j) ≤ y (chainElemEquiv hT hσT i)) ∧
        (∀ k, ∑ i : Fin (Fintype.card ι) with i ≤ k, y (chainElemEquiv hT hσT i) ≤
          a (chainMem (mem_maxChainsWithTop_iff.mp hσT).1 k))} := by
  have hσ := (mem_maxChainsWithTop_iff.mp hσT).1
  let n := Fintype.card ι
  let eσ : Fin n ≃ ↥σ := chainMemEquiv hσ
  let eT : Fin n ≃ ↥T.1 := chainElemEquiv hT hσT
  have hinner_sum : ∀ (c : ↥σ → ℝ) (k : Fin n),
      coordT π hfib T (∑ S : ↥σ, c S • eBarSet π hfib S.1.1.1) (eT k) =
        ∑ r : Fin n with k ≤ r, c (eσ r) := by
    intro c k
    rw [coordT_apply, sum_inner, ← eσ.sum_comp]
    have hterm : ∀ r : Fin n, ⟪c (eσ r) • eBarSet π hfib (eσ r).1.1.1, eBar π hfib (eT k).1⟫_ℝ =
        if k ≤ r then c (eσ r) else 0 := fun r ↦ by
      rw [real_inner_smul_left, inner_eBarSet_eBar_of_subset π hfib
        ((mem_maxChainsWithTop_iff.mp hσT).2 (eσ r).1 (eσ r).2) (eT k).2]
      have hmem_iff : (eT k).1 ∈ (eσ r).1.1.1 ↔ k ≤ r := by
        change chainElem hσ k ∈ (chainMem hσ r).1.1 ↔ k ≤ r
        rw [chainMem_eq_image_chainElem hσ r, Finset.mem_image]
        exact ⟨fun ⟨i, hi, hEq⟩ ↦ (chainElem_injective hσ hEq) ▸ (Finset.mem_filter.mp hi).2,
          fun hkr ↦ ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩⟩
      simp [hmem_iff]
    simp_rw [hterm, Finset.sum_filter]
  have hray_sum : ∀ (m : NpiSpace π hfib) (k : Fin n),
      ⟪m, eBarSet π hfib (chainMem hσ k).1.1⟫_ℝ =
        ∑ i : Fin n with i ≤ k, coordT π hfib T m (eT i) := fun m k ↦ by
    rw [inner_eBarSet_eq, chainMem_eq_image_chainElem hσ k,
      Finset.sum_image (fun a _ b _ h ↦ chainElem_injective hσ h)]
    rfl
  dsimp only [eT] at hinner_sum hray_sum
  ext y; constructor
  · rintro ⟨m, ⟨⟨c, hc, rfl⟩, hle⟩, rfl⟩
    simp only [coloredRealizedFan_ray]
    refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, fun k ↦ ?_⟩
    · rw [hinner_sum]; exact Finset.sum_nonneg fun r _ ↦ hc _
    · rw [hinner_sum, hinner_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans (Finset.mem_filter.mp hr).2⟩)
        (fun r _ _ ↦ hc _)
    · rw [← hray_sum]; exact hle _ (chainMem_mem hσ k)
  · rintro ⟨hnn, hanti, hbd⟩
    let c : ↥σ → ℝ := fun S ↦
      let k := eσ.symm S
      if hk : k.1 + 1 < n then y (eT k) - y (eT ⟨k.1 + 1, hk⟩) else y (eT k)
    let m : NpiSpace π hfib := ∑ S : ↥σ, c S • eBarSet π hfib S.1.1.1
    have hcoord : coordT π hfib T m = y := by
      ext e; obtain ⟨k, rfl⟩ := eT.surjective e
      dsimp only [m]
      rw [show (chainElemEquiv hT hσT) k = eT k from rfl] at *
      rw [show eT k = chainElemEquiv hT hσT k from rfl, hinner_sum]
      have hce : ∀ r : Fin n, c (eσ r) =
          if hr : r.1 + 1 < n then y (eT r) - y (eT ⟨r.1 + 1, hr⟩) else y (eT r) :=
        fun r ↦ by simp [c]
      simp_rw [hce]; exact sum_tail_diff_fin (fun r ↦ y (eT r)) k
    refine ⟨m, ⟨⟨c, fun S ↦ ?_, rfl⟩, fun S hS ↦ ?_⟩, hcoord⟩
    · dsimp only [c]; split_ifs with hk
      · exact sub_nonneg.mpr (hanti _ _ (by simp [Fin.le_def]))
      · exact hnn _
    · obtain ⟨k, hk⟩ := eσ.surjective ⟨S, hS⟩
      have hSk : S = chainMem hσ k := (congrArg Subtype.val hk).symm
      rw [hSk]; change ⟪m, eBarSet π hfib (chainMem hσ k).1.1⟫_ℝ ≤ a (chainMem hσ k)
      rw [hray_sum, hcoord]; exact hbd k

private lemma isCompact_coordT_image_conePolytope (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {T : ColoredFinset π} (hT : IsMaxColored π T.1)
    {σ : Finset (NonemptyColored π)} (hσT : σ ∈ maxChainsWithTop π T)
    (a : NonemptyColored π → ℝ) :
    IsCompact (coordT π hfib T '' (coloredRealizedFan π hfib).conePolytope σ a) := by
  rw [coordT_image_conePolytope_eq π hfib hT hσT a]
  let hσ := (mem_maxChainsWithTop_iff.mp hσT).1
  let eT := chainElemEquiv hT hσT
  let box : Set (↥T.1 → ℝ) :=
    Set.univ.pi fun e ↦ Set.Icc (0 : ℝ) (max 0 (a (chainMem hσ (eT.symm e))))
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {y : ↥T.1 → ℝ | (∀ k, 0 ≤ y (eT k)) ∧
      (∀ i j, i ≤ j → y (eT j) ≤ y (eT i)) ∧
      (∀ k, ∑ i : Fin (Fintype.card ι) with i ≤ k, y (eT i) ≤ a (chainMem hσ k))} ⊆ box := by
    intro y ⟨hnn, _, hbd⟩ e _
    let k := eT.symm e
    have he : eT k = e := eT.apply_symm_apply e
    refine ⟨he ▸ hnn k, le_trans ?_ (le_max_right 0 _)⟩
    calc y e = y (eT k) := by rw [he]
      _ ≤ ∑ i : Fin (Fintype.card ι) with i ≤ k, y (eT i) :=
          Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
      _ ≤ a (chainMem hσ k) := hbd k
  have hclosed : IsClosed {y : ↥T.1 → ℝ | (∀ k, 0 ≤ y (eT k)) ∧
      (∀ i j, i ≤ j → y (eT j) ≤ y (eT i)) ∧
      (∀ k, ∑ i : Fin (Fintype.card ι) with i ≤ k, y (eT i) ≤ a (chainMem hσ k))} := by
    have h1 : IsClosed {y : ↥T.1 → ℝ | ∀ k, 0 ≤ y (eT k)} := by
      rw [show {y : ↥T.1 → ℝ | ∀ k, 0 ≤ y (eT k)} = ⋂ k, {y | 0 ≤ y (eT k)} by ext; simp]
      exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply (eT k))
    have h2 : IsClosed {y : ↥T.1 → ℝ | ∀ i j, i ≤ j → y (eT j) ≤ y (eT i)} := by
      rw [show {y : ↥T.1 → ℝ | ∀ i j, i ≤ j → y (eT j) ≤ y (eT i)} =
          ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {y | y (eT j) ≤ y (eT i)} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply (eT j)) (continuous_apply (eT i))
    have h3 : IsClosed {y : ↥T.1 → ℝ |
        ∀ k, ∑ i : Fin (Fintype.card ι) with i ≤ k, y (eT i) ≤ a (chainMem hσ k)} := by
      rw [show {y : ↥T.1 → ℝ |
          ∀ k, ∑ i : Fin (Fintype.card ι) with i ≤ k, y (eT i) ≤ a (chainMem hσ k)} =
          ⋂ k, {y | ∑ i : Fin (Fintype.card ι) with i ≤ k, y (eT i) ≤ a (chainMem hσ k)} by
        ext; simp]
      exact isClosed_iInter fun k ↦ isClosed_le
        (continuous_finsetSum _ fun i _ ↦ continuous_apply (eT i)) continuous_const
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma volume_inter_coordT_conePolytope_eq_zero (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {T : ColoredFinset π} (hT : IsMaxColored π T.1)
    {σ₁ σ₂ : Finset (NonemptyColored π)} (hσ₁ : σ₁ ∈ maxChainsWithTop π T)
    (hσ₂ : σ₂ ∈ maxChainsWithTop π T) (hne : σ₁ ≠ σ₂) (a : NonemptyColored π → ℝ) :
    MeasureTheory.volume
      ((coordT π hfib T '' (coloredRealizedFan π hfib).conePolytope σ₁ a) ∩
        (coordT π hfib T '' (coloredRealizedFan π hfib).conePolytope σ₂ a)) = 0 := by
  let e₁ := chainElemEquiv hT hσ₁; let e₂ := chainElemEquiv hT hσ₂
  have he_ne : e₁ ≠ e₂ := by
    intro hEq; apply hne
    have hch1 := (mem_maxChainsWithTop_iff.mp hσ₁).1
    have hch2 := (mem_maxChainsWithTop_iff.mp hσ₂).1
    have hstep : ∀ k, chainElem hch1 k = chainElem hch2 k := fun k ↦ by
      dsimp only [e₁, e₂] at hEq
      rw [← chainElemEquiv_coe hT hσ₁ k, ← chainElemEquiv_coe hT hσ₂ k, hEq]
    ext S; constructor <;> intro hS
    · obtain ⟨k, hk⟩ := (chainMemEquiv hch1).surjective ⟨S, hS⟩
      have hSk : S = chainMem hch1 k := (congrArg Subtype.val hk).symm
      have hEqS : S = chainMem hch2 k := Subtype.ext (ColoredFinset.ext (by
        rw [hSk, chainMem_eq_image_chainElem hch1 k,
          chainMem_eq_image_chainElem hch2 k, funext hstep]))
      exact hEqS ▸ chainMem_mem hch2 k
    · obtain ⟨k, hk⟩ := (chainMemEquiv hch2).surjective ⟨S, hS⟩
      have hSk : S = chainMem hch2 k := (congrArg Subtype.val hk).symm
      have hEqS : S = chainMem hch1 k := Subtype.ext (ColoredFinset.ext (by
        rw [hSk, chainMem_eq_image_chainElem hch2 k,
          chainMem_eq_image_chainElem hch1 k, funext hstep]))
      exact hEqS ▸ chainMem_mem hch1 k
  have hdiff_ne : (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ e₁ k ≠ e₂ k).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply he_ne; ext1 k
    by_contra hk
    have hmem : k ∈ Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ e₁ k ≠ e₂ k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty k hmem
  let k := (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ e₁ k ≠ e₂ k).min' hdiff_ne
  have hk_ne : e₁ k ≠ e₂ k := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
  have hk_min : ∀ i : Fin (Fintype.card ι), i < k → e₁ i = e₂ i := fun i hi ↦ by
    by_contra hne_i
    exact absurd (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩))
      (not_le.mpr hi)
  let u := e₁ k; let v := e₂ k
  have huv1 : k ≤ e₁.symm v := by
    by_contra hlt; push Not at hlt
    have heq := hk_min (e₁.symm v) hlt
    rw [e₁.apply_symm_apply] at heq
    exact (ne_of_lt hlt) (e₂.injective heq.symm)
  have huv2 : k ≤ e₂.symm u := by
    by_contra hlt; push Not at hlt
    have heq := hk_min (e₂.symm u) hlt
    rw [e₂.apply_symm_apply] at heq
    exact (ne_of_lt hlt) (e₁.injective heq)
  let L : (↥T.1 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y u - y v
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  refine MeasureTheory.measure_mono_null (t := (LinearMap.ker L : Set (↥T.1 → ℝ))) ?_
    (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ fun htop ↦ ?_)
  · rintro y ⟨hy1, hy2⟩
    rw [coordT_image_conePolytope_eq π hfib hT hσ₁ a] at hy1
    rw [coordT_image_conePolytope_eq π hfib hT hσ₂ a] at hy2
    have hle1 : y v ≤ y u := by
      have h1 := hy1.2.1 k (e₁.symm v) huv1
      dsimp only [u, v, e₁, e₂] at h1 ⊢
      rwa [Equiv.apply_symm_apply] at h1
    have hle2 : y u ≤ y v := by
      have h2 := hy2.2.1 k (e₂.symm u) huv2
      dsimp only [u, v, e₁, e₂] at h2 ⊢
      rwa [Equiv.apply_symm_apply] at h2
    change y u - y v = 0; linarith
  · have hmem : Pi.single u (1 : ℝ) ∈ LinearMap.ker L := htop ▸ trivial
    change (Pi.single u (1 : ℝ) : ↥T.1 → ℝ) u - (Pi.single u (1 : ℝ) : ↥T.1 → ℝ) v = 0 at hmem
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hk_ne.symm, sub_zero] at hmem
    exact one_ne_zero hmem

/-- The total normalized volume `vol_π(C_{Σ^π, *}(D))` grouped by maximally colored chambers
`T ∈ R_π^{max}` (`eq:volpi`). -/
noncomputable def volPi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (a : NonemptyColored π → ℝ) : ℝ :=
  ∑ T ∈ maxColoredFinset π,
    volT π hfib T
      (⋃ σ ∈ maxChainsWithTop π T, (coloredRealizedFan π hfib).conePolytope σ a)

/-- The chamber-grouped volume `volPi` agrees with `(coloredRealizedFan π hfib).normalComplexVol`
for every divisor `a` (`eq:volpi`). -/
theorem normalComplexVol_coloredRealizedFan_eq_volPi (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (a : NonemptyColored π → ℝ) :
    (coloredRealizedFan π hfib).normalComplexVol a = volPi π hfib a := by
  rw [RealizedFan.normalComplexVol_def, coloredRealizedFan_maxCones,
    maxChains_eq_biUnion_maxChainsWithTop,
    show Finset.univ.filter (fun T : ColoredFinset π ↦ T.1.card = Fintype.card ι) =
        maxColoredFinset π from by
      ext T; simp [mem_maxColoredFinset_iff, isMaxColored_iff_isColored_and_card_eq, T.isColored],
    Finset.sum_biUnion (fun T₁ _ T₂ _ hne ↦ maxChainsWithTop_disjoint hne), volPi]
  refine Finset.sum_congr rfl fun T hTmem ↦ ?_
  have hT : IsMaxColored π T.1 := (mem_maxColoredFinset_iff).mp hTmem
  have hsum : ∑ σ ∈ maxChainsWithTop π T,
        (coloredRealizedFan π hfib).coneNormVol σ
          ((coloredRealizedFan π hfib).conePolytope σ a) =
      ∑ σ ∈ maxChainsWithTop π T,
        volT π hfib T ((coloredRealizedFan π hfib).conePolytope σ a) :=
    Finset.sum_congr rfl fun σ hσT ↦ coneNormVol_eq_volT π hfib hT hσT _
  rw [hsum, volT, show ∑ σ ∈ maxChainsWithTop π T,
      volT π hfib T ((coloredRealizedFan π hfib).conePolytope σ a) =
    (T.1.card.factorial : ℝ) * ∑ σ ∈ maxChainsWithTop π T,
      MeasureTheory.volume.real
        (coordT π hfib T '' (coloredRealizedFan π hfib).conePolytope σ a) by
    rw [Finset.mul_sum]; rfl]
  congr 1
  rw [Set.image_iUnion₂, MeasureTheory.measureReal_def,
    measure_biUnion_finset_eq_sum (maxChainsWithTop π T)
      (fun σ hσT ↦ (isCompact_coordT_image_conePolytope π hfib hT hσT a).isClosed.measurableSet)
      (fun σ₁ hσ₁ σ₂ hσ₂ hne ↦
        volume_inter_coordT_conePolytope_eq_zero π hfib hT hσ₁ hσ₂ hne a),
    ENNReal.toReal_sum (fun σ hσT ↦
      (isCompact_coordT_image_conePolytope π hfib hT hσT a).measure_lt_top.ne)]
  rfl

end VolTAndVolPi

end Papers.arxiv_2311_09314
