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

public import Papers.arxiv_2311_09314.MultimatroidPolytope
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2311_09314.ColoredChow

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hall–Rado Mixed Volumes, Minkowski Simplex Expansion, and Volume Polynomials

Formalizes Lemma 5.10 (`lem:HallRado`), Proposition 5.6 (`cor:IPC(M)=Delta`), Lemma 4.10
(`lem:volispoly`), and Example 5.8 (`ex:IPCsum`) of Clader, Damiolini, Eur, Huang, and Li,
*Multimatroids and Rational Curves with Cyclic Action* (`arXiv:2311.09314`, compiled source
`CDEHLV2.tex`).

## Main declarations

- `euclideanSimplex`, `euclideanSimplexBody`, `mem_euclideanSimplex_iff`,
  `volumeReal_euclideanSimplex_univ`, `mixedVolume_euclideanSimplex` (`lem:HallRado`).
- `volumeReal_eq_sum_mixedVolume_of_add_eq`, `volumeReal_sum_smul_eq_sum_mixedVolume_fintype`.
- `maxColoredFinset`, `maxColoredEquiv`, `sum_hCoordEquiv_mul_simplexRank_eq_restrictRank`,
  `simplexCoeff_restrictRank_eq_sum_hCoordEquiv`,
  `polymatroid_add_negHCoordSimplexSum_eq_posHCoordSimplexSum`.
- `transversals`, `mixedVolume_colored_eq_ite`, `sum_mixedVolume_colored_eq_card_transversals`.
- `volPolymatroid`, `volIPCComb`, `volPoly`, `volPolyRk`, `eval_volPolyRk_eq_eval_volPoly`,
  `volIPCComb_eq_eval_volPoly` (`cor:IPC(M)=Delta`), `volIPCComb_eq_eval_volPolyRk`
  (`lem:volispoly`), `eval_volPoly_eq_sum_volumeReal_minkowskiSum`.
- `mixedVolume_euclideanSimplex_pos_witness`, `mixedVolume_euclideanSimplex_zero_witness`,
  `cubicalFiveFourSix_hCoordEquiv_witness`, `cubicalFiveFourSix_exIPCsum_witness` (`ex:IPCsum`).
-/

@[expose] public section

namespace Papers.arxiv_2311_09314

open MeasureTheory Multimatroid
open scoped ENNReal Pointwise

/-! ### 1. Euclidean Unit Simplices and Hall–Rado Mixed Volume (`lem:HallRado`) -/

section HallRado

/-- The coordinate unit simplex `Δ_S = conv({0} ∪ {e_i | i ∈ S})` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanSimplex {n : ℕ} (S : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ
    (insert (0 : EuclideanSpace ℝ (Fin n))
      ((fun i ↦ EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n))))

/-- Definitional equality for `euclideanSimplex`. -/
theorem euclideanSimplex_def {n : ℕ} (S : Finset (Fin n)) :
    euclideanSimplex S =
      convexHull ℝ
        (insert (0 : EuclideanSpace ℝ (Fin n))
          ((fun i ↦ EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n)))) := rfl

/-- Every `euclideanSimplex S` is convex over `ℝ`. -/
theorem convex_euclideanSimplex {n : ℕ} (S : Finset (Fin n)) :
    Convex ℝ (euclideanSimplex S) :=
  convex_convexHull ℝ _

/-- Every `euclideanSimplex S` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_euclideanSimplex {n : ℕ} (S : Finset (Fin n)) :
    IsCompact (euclideanSimplex S) :=
  ((S.finite_toSet.image _).insert 0).isCompact_convexHull ℝ

/-- Every `euclideanSimplex S` is nonempty (it contains `0`). -/
theorem nonempty_euclideanSimplex {n : ℕ} (S : Finset (Fin n)) :
    (euclideanSimplex S).Nonempty :=
  ⟨0, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩

/-- The unit simplex `Δ_S` bundled as a `ConvexBody (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def euclideanSimplexBody {n : ℕ} (S : Finset (Fin n)) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := euclideanSimplex S
  convex' := convex_euclideanSimplex S
  isCompact' := isCompact_euclideanSimplex S
  nonempty' := nonempty_euclideanSimplex S

/-- Coercion of `euclideanSimplexBody S` to `Set (EuclideanSpace ℝ (Fin n))`. -/
@[simp] theorem coe_euclideanSimplexBody {n : ℕ} (S : Finset (Fin n)) :
    (euclideanSimplexBody S : Set (EuclideanSpace ℝ (Fin n))) = euclideanSimplex S := rfl

/-- Inclusion monotonicity of `euclideanSimplexBody`. -/
theorem euclideanSimplexBody_mono {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) :
    euclideanSimplexBody S ≤ euclideanSimplexBody T :=
  convexHull_mono (Set.insert_subset_insert (Set.image_mono (Finset.coe_subset.mpr hST)))

/-- Coordinate characterization of `euclideanSimplex S`:
`x ∈ Δ_S ↔ (∀ i, 0 ≤ x_i) ∧ (∀ i ∉ S, x_i = 0) ∧ ∑ i, x_i ≤ 1`. -/
theorem mem_euclideanSimplex_iff {n : ℕ} (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ euclideanSimplex S ↔
      (∀ i, 0 ≤ x.ofLp i) ∧ (∀ i ∉ S, x.ofLp i = 0) ∧ ∑ i : Fin n, x.ofLp i ≤ 1 := by
  constructor
  · intro hx
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) |
        (∀ i, 0 ≤ y.ofLp i) ∧ (∀ i ∉ S, y.ofLp i = 0) ∧ ∑ i : Fin n, y.ofLp i ≤ 1} := by
      rintro y ⟨hy0, hysupp, hysum⟩ z ⟨hz0, hzsupp, hzsum⟩ a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy0 i)) (mul_nonneg hb (hz0 i)),
        fun i hi ↦ by
          change a * y.ofLp i + b * z.ofLp i = 0
          rw [hysupp i hi, hzsupp i hi, mul_zero, mul_zero, add_zero], ?_⟩
      change ∑ i : Fin n, (a * y.ofLp i + b * z.ofLp i) ≤ 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nlinarith
    refine convexHull_min ?_ hconv hx
    rintro y (rfl | ⟨i, hiS, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp⟩
    · refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
      · rw [PiLp.ofLp_single]; by_cases hji : j = i <;> simp [hji]
      · rw [PiLp.ofLp_single]
        by_cases hji : j = i
        · exact absurd (hji ▸ hiS) hj
        · exact Pi.single_eq_of_ne hji _
      · simp
  · rintro ⟨hx0, hxsupp, hxsum⟩
    let w : Option ↥S → ℝ := fun o ↦
      match o with
      | none => 1 - ∑ i : Fin n, x.ofLp i
      | some i => x.ofLp i.1
    let z : Option ↥S → EuclideanSpace ℝ (Fin n) := fun o ↦
      match o with
      | none => 0
      | some i => EuclideanSpace.single i.1 (1 : ℝ)
    have hsumS : ∑ i ∈ S.attach, x.ofLp i.1 = ∑ i : Fin n, x.ofLp i := by
      rw [Finset.sum_attach S (fun i ↦ x.ofLp i)]
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hxsupp i hi
    have hw0 : ∀ o ∈ (Finset.univ : Finset (Option ↥S)), 0 ≤ w o := fun o _ ↦ by
      cases o with
      | none => dsimp [w]; linarith
      | some i => exact hx0 i.1
    have hw1 : ∑ o ∈ (Finset.univ : Finset (Option ↥S)), w o = 1 := by
      rw [Fintype.sum_option]; dsimp [w]; rw [hsumS]; ring
    have hz : ∀ o ∈ (Finset.univ : Finset (Option ↥S)), z o ∈ euclideanSimplex S := fun o _ ↦ by
      cases o with
      | none => exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      | some i => exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨i.1, i.2, rfl⟩)
    have hcomb : ∑ o ∈ (Finset.univ : Finset (Option ↥S)), w o • z o = x := by
      rw [Fintype.sum_option]; dsimp [w, z]; rw [smul_zero, zero_add]
      ext j
      have hproj : ∀ s : Finset ↥S,
          (∑ i ∈ s, x.ofLp i.1 • EuclideanSpace.single i.1 (1 : ℝ)) j =
            ∑ i ∈ s, x.ofLp i.1 * (if j = i.1 then (1 : ℝ) else 0) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.single_apply, ih]
      change (∑ i : ↥S, x.ofLp i.1 • EuclideanSpace.single i.1 (1 : ℝ)) j = x.ofLp j
      rw [hproj Finset.univ]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro b _ hbj; simp [show j ≠ b.1 from fun h ↦ hbj (Subtype.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hxsupp j hj]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [show j ≠ b.1 from fun h ↦ hj (h ▸ b.2)]
    rw [← hcomb]
    exact (convex_euclideanSimplex S).sum_mem hw0 hw1 hz

private lemma measure_biUnion_finset_eq_sum {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) {f : β → Set α}
    (hmeas : ∀ b ∈ s, MeasurableSet (f b))
    (hinter : ∀ b₁ ∈ s, ∀ b₂ ∈ s, b₁ ≠ b₂ → μ (f b₁ ∩ f b₂) = 0) :
    μ (⋃ b ∈ s, f b) = ∑ b ∈ s, μ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hm_t : MeasurableSet (⋃ b ∈ t, f b) :=
      Finset.measurableSet_biUnion t fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
    have h0 : μ (f a ∩ ⋃ b ∈ t, f b) = 0 := by
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun b hb ↦ hinter a
        (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have hadd := measure_union_add_inter (μ := μ) (s := f a) (t := ⋃ b ∈ t, f b) hm_t
    rw [h0, add_zero] at hadd
    rw [hadd, ih (fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb))
      (fun b₁ hb₁ b₂ hb₂ hne ↦
        hinter b₁ (Finset.mem_insert_of_mem hb₁) b₂ (Finset.mem_insert_of_mem hb₂) hne)]

private lemma volume_orderSimplex_inter_eq_zero {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (hne : σ ≠ τ) :
    volume ({z : Fin n → ℝ | (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone (z ∘ σ)} ∩
      {z : Fin n → ℝ | (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone (z ∘ τ)}) = 0 := by
  let diag : Set (Fin n → ℝ) :=
    ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {z : Fin n → ℝ | z i = z j}
  have hsub : {z : Fin n → ℝ | (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone (z ∘ σ)} ∩
      {z : Fin n → ℝ | (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone (z ∘ τ)} ⊆ diag := by
    rintro z ⟨⟨_, hσ⟩, ⟨_, hτ⟩⟩
    by_contra hnot
    have hinj : Function.Injective z := fun i j hij ↦ by
      by_contra hne_ij
      exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
        Set.mem_iUnion.mpr ⟨hne_ij, hij⟩⟩⟩)
    have hσs : StrictMono (z ∘ σ) := hσ.strictMono_of_injective (hinj.comp σ.injective)
    have hτs : StrictMono (z ∘ τ) := hτ.strictMono_of_injective (hinj.comp τ.injective)
    have hcard_lt : ∀ (ρ : Equiv.Perm (Fin n)), StrictMono (z ∘ ρ) → ∀ k : Fin n,
        (Finset.univ.filter fun x : Fin n ↦ z x < z (ρ k)).card = (k : ℕ) := by
      intro ρ hρs k
      have hbij : (Finset.univ.filter fun x : Fin n ↦ z x < z (ρ k)).card =
          (Finset.univ.filter fun a : Fin n ↦ a < k).card :=
        Finset.card_bij (fun x _ ↦ ρ.symm x)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hρs.lt_iff_lt.mp (by simpa using (Finset.mem_filter.mp hx).2)⟩)
          (fun _ _ _ _ h ↦ ρ.symm.injective h)
          (fun a ha ↦ ⟨ρ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hρs (Finset.mem_filter.mp ha).2⟩, ρ.symm_apply_apply a⟩)
      rw [hbij, show (Finset.univ.filter fun a : Fin n ↦ a < k).card = (Finset.range (k : ℕ)).card
        from Finset.card_bij (fun a _ ↦ (a : ℕ))
          (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩),
        Finset.card_range]
    have hnotlt : ∀ (ρ₁ ρ₂ : Equiv.Perm (Fin n)), StrictMono (z ∘ ρ₁) → StrictMono (z ∘ ρ₂) →
        ∀ k : Fin n, ¬ z (ρ₁ k) < z (ρ₂ k) := fun ρ₁ ρ₂ h₁ h₂ k hlt ↦ by
      have hss : Finset.univ.filter (fun x : Fin n ↦ z x < z (ρ₁ k)) ⊂
          Finset.univ.filter (fun x : Fin n ↦ z x < z (ρ₂ k)) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_trans (Finset.mem_filter.mp hx).2 hlt⟩,
            fun h ↦ lt_irrefl _ (Finset.mem_filter.mp ((Finset.ext_iff.mp h (ρ₁ k)).mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))).2⟩
      have hltc := Finset.card_lt_card hss
      rw [hcard_lt ρ₁ h₁ k, hcard_lt ρ₂ h₂ k] at hltc
      exact lt_irrefl _ hltc
    exact hne (Equiv.ext fun k ↦ hinj <|
      le_antisymm (not_lt.mp (hnotlt τ σ hτs hσs k)) (not_lt.mp (hnotlt σ τ hσs hτs k)))
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z i - z j
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  have hker : {z : Fin n → ℝ | z i = z j} = (LinearMap.ker φ : Set (Fin n → ℝ)) := by
    ext z; simp [φ, sub_eq_zero]
  have hne_top : LinearMap.ker φ ≠ ⊤ := fun h ↦ by
    have hmem : Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) ∈ LinearMap.ker φ :=
      h.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp [φ, Pi.single_eq_of_ne (Ne.symm hij)] at hmem
  rw [hker]
  exact Measure.addHaar_submodule volume (LinearMap.ker φ) hne_top

/-- Volume of the full coordinate unit simplex `Δ_{[n]}` in `EuclideanSpace ℝ (Fin n)`:
`volume.real (euclideanSimplex Finset.univ) = (n!)⁻¹`. -/
theorem volumeReal_euclideanSimplex_univ (n : ℕ) :
    volume.real (euclideanSimplex (Finset.univ : Finset (Fin n))) = (n.factorial : ℝ)⁻¹ := by
  let Δ : Set (Fin n → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i : Fin n, y i ≤ 1}
  have hpre : euclideanSimplex (Finset.univ : Finset (Fin n)) =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Δ := by
    ext x; simp [mem_euclideanSimplex_iff, Δ]
  rw [Measure.real, hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv]
  let O : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ ↦
    {z | (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone (z ∘ σ)}
  let K : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  have hO_meas : ∀ σ : Equiv.Perm (Fin n), MeasurableSet (O σ) := fun σ ↦ by
    have hcl : IsClosed (O σ) := by
      have heq : O σ =
          (⋂ i : Fin n, {z : Fin n → ℝ | 0 ≤ z i} ∩ {z : Fin n → ℝ | z i ≤ 1}) ∩
          (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {z : Fin n → ℝ | z (σ i) ≤ z (σ j)}) := by
        ext z
        simp only [O, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc, Monotone,
          Function.comp_apply]
      rw [heq]
      exact (isClosed_iInter fun i ↦ (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_apply (σ i)) (continuous_apply (σ j)))
    exact hcl.measurableSet
  have hK_eq : K = ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), O σ := by
    ext z
    simp only [K, O, Set.mem_univ_pi, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨Tuple.sort z, hz, Tuple.monotone_sort z⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  have hO_vol : ∀ σ : Equiv.Perm (Fin n), volume (O σ) = volume (O 1) := fun σ ↦ by
    have hpreσ : O σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm) ⁻¹' O 1 := by
      ext z
      have hact : ∀ i : Fin n,
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm) z i = z (σ i) := fun i ↦ by
        change (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm z) i = z (σ i)
        simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ ℝ) σ.symm z (σ i)
      simp only [O, Set.mem_preimage, Set.mem_ofPred_eq, Equiv.Perm.coe_one, Function.comp_id]
      constructor
      · rintro ⟨hz, hmono⟩
        refine ⟨fun i ↦ hact i ▸ hz (σ i), fun i j hij ↦ ?_⟩
        rw [hact i, hact j]; exact hmono hij
      · rintro ⟨hz, hmono⟩
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · have hi := hz (σ.symm i); rwa [hact (σ.symm i), σ.apply_symm_apply] at hi
        · have hij' := hmono hij; rwa [hact i, hact j] at hij'
    rw [hpreσ, (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm).measure_preimage
      (hO_meas 1).nullMeasurableSet]
  have hK_vol : volume K = 1 := by
    change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) K = 1
    rw [Measure.pi_pi]; simp [Real.volume_Icc]
  have hL_vol : volume (O 1) = volume Δ := by
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if j ≤ i then (1 : ℝ) else 0
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' M
    have hL_apply : ∀ y i, L y i = ∑ j : Fin n with j ≤ i, y j := fun y i ↦ by
      simp [L, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_filter]
    have hdet : LinearMap.det L = 1 := by
      rw [LinearMap.det_toLin', Matrix.det_of_isLowerTriangular M (fun i j hij ↦ by
        have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
        simp [M, not_le.mpr hlt])]
      simp [M]
    have himg : L '' Δ = O 1 := by
      ext z
      simp only [Set.mem_image, Δ, O, Set.mem_ofPred_eq, Equiv.Perm.coe_one, Function.comp_id]
      constructor
      · rintro ⟨y, ⟨hy0, hysum⟩, rfl⟩
        refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
        · rw [hL_apply]; exact Finset.sum_nonneg fun k _ ↦ hy0 k
        · rw [hL_apply]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ ↦ hy0 k).trans hysum
        · rw [hL_apply, hL_apply]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hij⟩)
            fun k _ _ ↦ hy0 k
      · rintro ⟨hz, hmono⟩
        let y : Fin n → ℝ := fun i ↦
          if h : (i : ℕ) = 0 then z i else z i - z ⟨(i : ℕ) - 1, by omega⟩
        have hy0 : ∀ i : Fin n, 0 ≤ y i := fun i ↦ by
          dsimp only [y]
          split_ifs with h0
          · exact (hz i).1
          · exact sub_nonneg.mpr (hmono (Fin.mk_le_mk.mpr (by omega)))
        have hpart : ∀ (k : ℕ) (hk : k < n), ∑ j : Fin n with j ≤ ⟨k, hk⟩, y j = z ⟨k, hk⟩ := by
          intro k
          induction k with
          | zero =>
            intro hk
            have hf : Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.le_iff_val_le_val, Fin.ext_iff]; omega
            rw [hf, Finset.sum_singleton]; simp [y]
          | succ k ih =>
            intro hk
            have hf : Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨k + 1, hk⟩) =
                insert ⟨k + 1, hk⟩
                  (Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.le_iff_val_le_val, Fin.ext_iff]; omega
            have hnot : (⟨k + 1, hk⟩ : Fin n) ∉
                Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
              simp [Fin.le_iff_val_le_val]
            rw [hf, Finset.sum_insert hnot, ih (Nat.lt_of_succ_lt hk)]; simp [y]
        refine ⟨y, ⟨hy0, ?_⟩, funext fun i ↦ by rw [hL_apply]; exact hpart i.1 i.2⟩
        cases n with
        | zero => simp
        | succ m =>
          have hall : (Finset.univ : Finset (Fin (m + 1))) =
              Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ ⟨m, Nat.lt_succ_self m⟩) := by
            ext j; simp [Fin.le_iff_val_le_val]; omega
          rw [hall, hpart m (Nat.lt_succ_self m)]
          exact (hz ⟨m, Nat.lt_succ_self m⟩).2
    rw [← himg, Measure.addHaar_image_linearMap volume L Δ, hdet, abs_one, ENNReal.ofReal_one,
      one_mul]
  have hsum : volume K = (n.factorial : ℝ≥0∞) * volume Δ := by
    rw [hK_eq, measure_biUnion_finset_eq_sum Finset.univ (fun σ _ ↦ hO_meas σ)
      (fun σ _ τ _ hne ↦ volume_orderSimplex_inter_eq_zero hne)]
    simp [hO_vol, hL_vol, Fintype.card_perm]
  rw [hK_vol] at hsum
  have hreal : (1 : ℝ) = (n.factorial : ℝ) * (volume Δ).toReal := by
    have h := congrArg ENNReal.toReal hsum
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]; linarith

private lemma mixedVolume_smul_forall {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    Convex.mixedVolume (fun i ↦ ((c i • K i : ConvexBody _) : Set _)) =
      (∏ i : Fin n, c i) * Convex.mixedVolume (fun i ↦ (K i : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let step : ℕ → Fin n → ConvexBody E := fun k i ↦
    if (i : ℕ) < k then c i • K i else K i
  have hchain : ∀ k : ℕ, k ≤ n →
      Convex.mixedVolume (fun i ↦ (step k i : Set E)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), c i) *
          Convex.mixedVolume (fun i ↦ (K i : Set E)) := by
    intro k hk
    induction k with
    | zero => simp [step]
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      have hupd : (fun i ↦ (step (k + 1) i : Set E)) =
          Function.update (fun i ↦ (step k i : Set E)) idx
            ((c idx • step k idx : ConvexBody E) : Set E) := funext fun i ↦ by
        by_cases hi : i = idx
        · subst hi; simp [step, idx]
        · simp only [Function.update_of_ne hi, step]
          have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hnot : idx ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by simp [idx]
      rw [hupd, Convex.mixedVolume_update_smul (step k) idx (hc idx), ih (Nat.le_of_succ_le hk),
        hfilt, Finset.prod_insert hnot, mul_assoc]
  have hsn : (fun i ↦ (step n i : Set E)) = fun i ↦ ((c i • K i : ConvexBody E) : Set E) :=
    funext fun i ↦ by simp [step, i.isLt]
  have hfn : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n) = Finset.univ := by
    ext i; simp
  rw [← hsn, hchain n le_rfl, hfn]

private lemma sum_euclideanSimplex_singleton {n : ℕ} (I : Finset (Fin n)) :
    ∑ i ∈ I, euclideanSimplex ({i} : Finset (Fin n)) =
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ j : Fin n, x.ofLp j ∈ if j ∈ I then Set.Icc (0 : ℝ) 1 else {0}} := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    ext x
    change x = 0 ↔ ∀ j : Fin n, x.ofLp j = 0
    exact ⟨fun h ↦ by simp [h], fun h ↦ by ext j; exact h j⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, ih]
    ext x
    simp only [Set.mem_add, mem_euclideanSimplex_iff, Set.mem_ofPred_eq, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨y, ⟨hy0, hysupp, hysum⟩, z, hz, rfl⟩ j
      by_cases hja : j = a
      · subst hja
        have hzj : z.ofLp j = 0 := by simpa [ha] using hz j
        have hya : y.ofLp j ≤ 1 := by
          have hsing : ∑ i : Fin n, y.ofLp i = y.ofLp j :=
            Finset.sum_eq_single j (fun b _ hbj ↦ hysupp b hbj)
              (fun h ↦ absurd (Finset.mem_univ _) h)
          linarith
        simp only [true_or, ↓reduceIte, Set.mem_Icc]
        change 0 ≤ y.ofLp j + z.ofLp j ∧ y.ofLp j + z.ofLp j ≤ 1
        rw [hzj, add_zero]; exact ⟨hy0 j, hya⟩
      · have hyj : y.ofLp j = 0 := hysupp j hja
        simp only [hja, false_or]
        change y.ofLp j + z.ofLp j ∈ _
        rw [hyj, zero_add]; exact hz j
    · intro hx
      let y : EuclideanSpace ℝ (Fin n) := x.ofLp a • EuclideanSpace.single a (1 : ℝ)
      let z : EuclideanSpace ℝ (Fin n) := x - y
      have hxa : x.ofLp a ∈ Set.Icc (0 : ℝ) 1 := by simpa using hx a
      have hy_apply : ∀ i : Fin n, y.ofLp i = if i = a then x.ofLp a else 0 := fun i ↦ by
        change x.ofLp a * (EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i = _
        rw [PiLp.single_apply]; split_ifs <;> ring
      refine ⟨y, ⟨fun i ↦ by rw [hy_apply]; split_ifs; exacts [hxa.1, le_rfl],
          fun i hia ↦ by rw [hy_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hia], ?_⟩,
        z, ?_, add_sub_cancel y x⟩
      · simp_rw [hy_apply]; simpa using hxa.2
      · intro j
        by_cases hja : j = a
        · subst hja
          simp only [ha, ↓reduceIte, Set.mem_singleton_iff]
          change x.ofLp j - y.ofLp j = 0
          rw [hy_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self]
        · have hzj : z.ofLp j = x.ofLp j := by
            change x.ofLp j - y.ofLp j = x.ofLp j
            rw [hy_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hja, sub_zero]
          rw [hzj]; simpa [hja] using hx j

private lemma mixedVolume_euclideanSimplex_singletons (n : ℕ) :
    Convex.mixedVolume (fun i : Fin n ↦ euclideanSimplex ({i} : Finset (Fin n))) =
      (n.factorial : ℝ)⁻¹ := by
  rw [Convex.mixedVolume_def]
  have hvol : ∀ I : Finset (Fin n),
      volume.real (∑ i ∈ I, euclideanSimplex ({i} : Finset (Fin n))) =
        if I = Finset.univ then 1 else 0 := fun I ↦ by
    rw [sum_euclideanSimplex_singleton, Measure.real]
    have hpre : {x : EuclideanSpace ℝ (Fin n) |
          ∀ j : Fin n, x.ofLp j ∈ if j ∈ I then Set.Icc (0 : ℝ) 1 else {0}} =
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
          (Set.univ.pi fun j : Fin n ↦ if j ∈ I then Set.Icc (0 : ℝ) 1 else {0}) := by
      ext x; simp
    rw [hpre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv]
    change (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _).toReal = _
    rw [Measure.pi_pi]
    by_cases hI : I = Finset.univ
    · subst hI; simp [Real.volume_Icc]
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ I := by
        by_contra h; push Not at h
        exact hI (Finset.eq_univ_iff_forall.mpr h)
      have h0 : ∏ i : Fin n, volume (if i ∈ I then Set.Icc (0 : ℝ) 1 else {0}) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      simp [hI, h0]
  simp_rw [hvol]
  rw [Finset.sum_eq_single Finset.univ]
  · simp
  · intro I _ hI; simp [hI]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 5.10 (`lem:HallRado`)**: For subsets `S_1, ..., S_n ⊆ Fin n`, the normalized mixed
volume `n! * MV(Δ_{S_1}, ..., Δ_{S_n})` equals `1` if `(S_1, ..., S_n)` admits a system of distinct
representatives `f : Fin n ≃ Fin n` with `∀ i, f i ∈ S i`, and `0` otherwise. -/
theorem mixedVolume_euclideanSimplex {n : ℕ} (S : Fin n → Finset (Fin n)) :
    (n.factorial : ℝ) * Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) =
      if (∃ f : Fin n ≃ Fin n, ∀ i, f i ∈ S i) then 1 else 0 := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  by_cases hex : ∃ f : Fin n ≃ Fin n, ∀ i, f i ∈ S i
  · simp only [hex, ↓reduceIte]
    obtain ⟨f, hf⟩ := hex
    have hupper : Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) ≤ (n.factorial : ℝ)⁻¹ := by
      have hmono := Convex.mixedVolume_mono_forall
        (fun i ↦ euclideanSimplexBody (S i))
        (fun _ ↦ euclideanSimplexBody Finset.univ)
        (fun i ↦ euclideanSimplexBody_mono (Finset.subset_univ (S i)))
      rw [Convex.mixedVolume_const, coe_euclideanSimplexBody,
        volumeReal_euclideanSimplex_univ] at hmono
      exact hmono
    have hlower : (n.factorial : ℝ)⁻¹ ≤ Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) := by
      have hmono := Convex.mixedVolume_mono_forall
        (fun i ↦ euclideanSimplexBody ({f i} : Finset (Fin n)))
        (fun i ↦ euclideanSimplexBody (S i))
        (fun i ↦ euclideanSimplexBody_mono (Finset.singleton_subset_iff.mpr (hf i)))
      have hperm := Convex.mixedVolume_comp_equiv
        (fun i : Fin n ↦ euclideanSimplex ({i} : Finset (Fin n))) f
      simp only [coe_euclideanSimplexBody] at hmono
      rw [mixedVolume_euclideanSimplex_singletons] at hperm
      exact hperm.symm.le.trans hmono
    rw [le_antisymm hupper hlower, mul_inv_cancel₀ hfac]
  · simp only [hex, ↓reduceIte]
    have hnoinj : ¬ ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ i, f i ∈ S i := by
      rintro ⟨f, hinj, hf⟩
      exact hex ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
        hf⟩
    have hhall : ¬ ∀ I : Finset (Fin n), I.card ≤ (I.biUnion S).card :=
      fun h ↦ hnoinj ((Finset.all_card_le_biUnion_card_iff_exists_injective S).mp h)
    push Not at hhall
    obtain ⟨I, hlt⟩ := hhall
    let U : Finset (Fin n) := I.biUnion S
    let eLp : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
    let d : Fin n → ℝ := fun j ↦ if j ∈ U then 2 else 1
    let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      eLp.symm.toLinearMap.comp ((Matrix.toLin' (Matrix.diagonal d)).comp eLp.toLinearMap)
    have hT_apply : ∀ (x : EuclideanSpace ℝ (Fin n)) (j : Fin n),
        (T x).ofLp j = d j * x.ofLp j := fun x j ↦ by
      change (Matrix.mulVec (Matrix.diagonal d) x.ofLp) j = d j * x.ofLp j
      simp [Matrix.mulVec_diagonal]
    have hdet : LinearMap.det T = (2 : ℝ) ^ U.card := by
      have hconj := LinearMap.det_conj (Matrix.toLin' (Matrix.diagonal d)) eLp.symm
      change LinearMap.det (eLp.symm.toLinearMap.comp
        ((Matrix.toLin' (Matrix.diagonal d)).comp eLp.symm.symm.toLinearMap)) = (2 : ℝ) ^ U.card
      rw [hconj, LinearMap.det_toLin', Matrix.det_diagonal]
      have hprod : ∏ j : Fin n, d j = ∏ _j ∈ U, (2 : ℝ) := by
        rw [← Finset.prod_subset (Finset.subset_univ U) fun j _ hj ↦ by simp [d, hj]]
        exact Finset.prod_congr rfl fun j hj ↦ by simp [d, hj]
      rw [hprod, Finset.prod_const]
    let c : Fin n → ℝ := fun i ↦ if i ∈ I then 2 else 1
    let L : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      fun i ↦ c i • euclideanSimplexBody (S i)
    let R : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun i ↦
      { carrier := T '' euclideanSimplex (S i)
        convex' := (convex_euclideanSimplex (S i)).linear_image T
        isCompact' := (isCompact_euclideanSimplex (S i)).image T.continuous_of_finiteDimensional
        nonempty' := (nonempty_euclideanSimplex (S i)).image T }
    have hLR : ∀ i : Fin n, L i ≤ R i := fun i x hx ↦ by
      change x ∈ c i • euclideanSimplex (S i) at hx
      by_cases hi : i ∈ I
      · simp only [c, hi, ↓reduceIte] at hx
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
        refine ⟨y, hy, ?_⟩
        ext j
        change (T y).ofLp j = 2 * y.ofLp j
        rw [hT_apply]
        by_cases hj : j ∈ U
        · simp [d, hj]
        · have hjS : j ∉ S i := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
          rw [(mem_euclideanSimplex_iff (S i) y).mp hy |>.2.1 j hjS, mul_zero, mul_zero]
      · simp only [c, hi, ↓reduceIte, one_smul] at hx
        obtain ⟨hx0, hxsupp, hxsum⟩ := (mem_euclideanSimplex_iff (S i) x).mp hx
        let y : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun j : Fin n ↦ (d j)⁻¹ * x.ofLp j)
        have hdpos : ∀ j, (1 : ℝ) ≤ d j := fun j ↦ by dsimp [d]; split_ifs <;> norm_num
        have hy : y ∈ euclideanSimplex (S i) := by
          rw [mem_euclideanSimplex_iff]
          refine ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr (by linarith [hdpos j])) (hx0 j),
            fun j hj ↦ by change (d j)⁻¹ * x.ofLp j = 0; rw [hxsupp j hj, mul_zero], ?_⟩
          refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hxsum
          change (d j)⁻¹ * x.ofLp j ≤ x.ofLp j
          have hinv : (d j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hdpos j)
          nlinarith [hx0 j]
        refine ⟨y, hy, ?_⟩
        ext j
        change (T y).ofLp j = x.ofLp j
        rw [hT_apply]
        change d j * ((d j)⁻¹ * x.ofLp j) = x.ofLp j
        rw [← mul_assoc, mul_inv_cancel₀ (by linarith [hdpos j]), one_mul]
    have hmono := Convex.mixedVolume_mono_forall L R hLR
    have hLHS : Convex.mixedVolume (fun i ↦ (L i : Set _)) =
        (2 : ℝ) ^ I.card * Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) := by
      have hc0 : ∀ i, 0 ≤ c i := fun i ↦ by dsimp [c]; split_ifs <;> norm_num
      change Convex.mixedVolume
          (fun i ↦ ((c i • euclideanSimplexBody (S i) : ConvexBody _) : Set _)) =
        (2 : ℝ) ^ I.card * Convex.mixedVolume (fun i ↦ euclideanSimplex (S i))
      rw [mixedVolume_smul_forall _ hc0]
      have hprod : ∏ i : Fin n, c i = (2 : ℝ) ^ I.card :=
        calc ∏ i : Fin n, c i
            = ∏ i ∈ I, c i :=
              (Finset.prod_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [c, hi]).symm
          _ = ∏ _i ∈ I, (2 : ℝ) := Finset.prod_congr rfl fun i hi ↦ by simp [c, hi]
          _ = (2 : ℝ) ^ I.card := by rw [Finset.prod_const]
      rw [hprod]; rfl
    have hRHS : Convex.mixedVolume (fun i ↦ (R i : Set _)) =
        (2 : ℝ) ^ U.card * Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) := by
      change Convex.mixedVolume (fun i ↦ T '' euclideanSimplex (S i)) = _
      rw [Convex.mixedVolume_image_linearMap T, hdet, abs_of_nonneg (by positivity)]
    rw [hLHS, hRHS] at hmono
    have hmv0 : 0 ≤ Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) :=
      Convex.mixedVolume_nonneg (fun i ↦ euclideanSimplexBody (S i))
    have hpow : (2 : ℝ) ^ U.card < (2 : ℝ) ^ I.card := pow_lt_pow_right₀ (by norm_num) hlt
    have hzero : Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) = 0 := by nlinarith
    rw [hzero, mul_zero]

end HallRado

/-! ### 2. Signed Minkowski-Sum Multilinear Volume Expansion -/

section SignedMinkowski

private lemma mixedVolume_update_finset_sum_smul {n : ℕ} {α : Type*}
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (s : Finset α) (c : α → ℝ) (hc : ∀ u ∈ s, 0 ≤ c u)
    (K : α → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Convex.mixedVolume (Function.update (fun j ↦ (M j : Set _)) i
      ((∑ u ∈ s, c u • K u : ConvexBody _) : Set _)) =
    ∑ u ∈ s, c u * Convex.mixedVolume (Function.update (fun j ↦ (M j : Set _)) i
      (K u : Set _)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : ConvexBody E) = (0 : ℝ) • M i := by
      obtain ⟨y, hy⟩ := (M i).nonempty
      ext x
      simp only [ConvexBody.coe_zero, ConvexBody.coe_smul, Set.mem_zero, Set.mem_smul_set,
        zero_smul]
      exact ⟨fun h ↦ ⟨y, hy, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
    rw [h0, Convex.mixedVolume_update_smul M i le_rfl, zero_mul]
  | insert u t hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu,
      Convex.mixedVolume_update_add M i (c u • K u) (∑ v ∈ t, c v • K v),
      ih (fun v hv ↦ hc v (Finset.mem_insert_of_mem hv))]
    congr 1
    have hsmul := Convex.mixedVolume_update_smul (Function.update M i (K u)) i
      (hc u (Finset.mem_insert_self u t))
    simp only [Function.update_self] at hsmul
    have h1 : Function.update (fun j ↦ (Function.update M i (K u) j : Set E)) i
          ((c u • K u : ConvexBody E) : Set E) =
        Function.update (fun j ↦ (M j : Set E)) i
          ((c u • K u : ConvexBody E) : Set E) := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
    have h2 : (fun j ↦ (Function.update M i (K u) j : Set E)) =
        Function.update (fun j ↦ (M j : Set E)) i (K u : Set E) := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
    rwa [h1, h2] at hsmul

/-- **Signed Minkowski-Sum Multilinear Volume Expansion**: if a convex body `P` satisfies the
signed Minkowski sum relation `P + ∑ u, max (-a u) 0 • K u = ∑ u, max (a u) 0 • K u`, then
`volume.real P = ∑ f : Fin n → α, (∏ j, a (f j)) * MV(K (f 0), ..., K (f (n - 1)))`. -/
theorem volumeReal_eq_sum_mixedVolume_of_add_eq {n : ℕ} {α : Type*} [Fintype α]
    (P : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K : α → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (a : α → ℝ)
    (hadd : P + ∑ u : α, (max (-a u) 0) • K u = ∑ u : α, (max (a u) 0) • K u) :
    volume.real (P : Set (EuclideanSpace ℝ (Fin n))) =
      ∑ f : Fin n → α, (∏ j : Fin n, a (f j)) *
        Convex.mixedVolume (fun j ↦ (K (f j) : Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hslot : ∀ (M : Fin n → ConvexBody E) (i : Fin n),
      Convex.mixedVolume (Function.update (fun j ↦ (M j : Set E)) i (P : Set E)) =
        ∑ u : α, a u *
          Convex.mixedVolume (Function.update (fun j ↦ (M j : Set E)) i (K u : Set E)) := by
    intro M i
    have h1 := congrArg (fun X : ConvexBody E ↦
      Convex.mixedVolume (Function.update (fun j ↦ (M j : Set E)) i (X : Set E))) hadd
    rw [Convex.mixedVolume_update_add M i P (∑ u : α, (max (-a u) 0) • K u),
      mixedVolume_update_finset_sum_smul M i Finset.univ (fun u ↦ max (-a u) 0)
        (fun u _ ↦ le_max_right _ _) K,
      mixedVolume_update_finset_sum_smul M i Finset.univ (fun u ↦ max (a u) 0)
        (fun u _ ↦ le_max_right _ _) K] at h1
    have hdiff : ∀ u : α, max (a u) 0 - max (-a u) 0 = a u := fun u ↦ by
      rcases le_total 0 (a u) with h0 | h0
      · simp [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
      · simp [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
    have hsub : Convex.mixedVolume (Function.update (fun j ↦ (M j : Set E)) i (P : Set E)) =
        (∑ u : α, max (a u) 0 *
            Convex.mixedVolume (Function.update (fun j ↦ (M j : Set E)) i (K u : Set E))) -
          (∑ u : α, max (-a u) 0 *
            Convex.mixedVolume (Function.update (fun j ↦ (M j : Set E)) i (K u : Set E))) := by
      linarith
    rw [hsub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← sub_mul, hdiff u]
  have hind : ∀ k : ℕ, k ≤ n →
      volume.real (P : Set E) =
        ∑ f : Fin k → α, (∏ j : Fin k, a (f j)) *
          Convex.mixedVolume (fun i : Fin n ↦
            if hi : (i : ℕ) < k then (K (f ⟨i, hi⟩) : Set E) else (P : Set E)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceDIte, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Convex.mixedVolume_const]
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → α)]
      · intro b _ hb; exact absurd (Subsingleton.elim b Fin.elim0) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      let idx : Fin n := ⟨k, hk⟩
      have hexp : ∀ f : Fin k → α,
          (∏ j : Fin k, a (f j)) *
            Convex.mixedVolume (fun i : Fin n ↦
              if hi : (i : ℕ) < k then (K (f ⟨i, hi⟩) : Set E) else (P : Set E)) =
          ∑ u : α, (∏ j : Fin (k + 1), a (Fin.snoc (α := fun _ ↦ α) f u j)) *
            Convex.mixedVolume (fun i : Fin n ↦
              if hi : (i : ℕ) < k + 1 then
                (K (Fin.snoc (α := fun _ ↦ α) f u (⟨(i : ℕ), hi⟩ : Fin (k + 1))) : Set E)
              else (P : Set E)) := by
        intro f
        let M : Fin n → ConvexBody E := fun i ↦
          if hi : (i : ℕ) < k then K (f ⟨i, hi⟩) else P
        have hM_upd : (fun i : Fin n ↦
              if hi : (i : ℕ) < k then (K (f ⟨i, hi⟩) : Set E) else (P : Set E)) =
            Function.update (fun j ↦ (M j : Set E)) idx (P : Set E) := funext fun i ↦ by
          by_cases hi : i = idx
          · subst hi; simp [idx]
          · simp only [Function.update_of_ne hi, M]; split_ifs <;> rfl
        rw [hM_upd, hslot M idx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hprod : (∏ j : Fin k, a (f j)) * a u =
            ∏ j : Fin (k + 1), a (Fin.snoc (α := fun _ ↦ α) f u j) := by
          rw [Fin.prod_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        have hfun : Function.update (fun j ↦ (M j : Set E)) idx (K u : Set E) =
            fun i : Fin n ↦
              if hi : (i : ℕ) < k + 1 then
                (K (Fin.snoc (α := fun _ ↦ α) f u (⟨(i : ℕ), hi⟩ : Fin (k + 1))) : Set E)
              else (P : Set E) :=
          funext fun i ↦ by
            by_cases hi : i = idx
            · subst hi
              have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
              simp [idx, hlast, Fin.snoc_last]
            · simp only [Function.update_of_ne hi, M]
              have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
              by_cases hlt : (i : ℕ) < k
              · have hlt1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
                have hcast :
                    (⟨(i : ℕ), hlt1⟩ : Fin (k + 1)) = Fin.castSucc ⟨(i : ℕ), hlt⟩ := rfl
                simp only [hlt, hlt1, ↓reduceDIte]
                rw [hcast, Fin.snoc_castSucc]
              · have hnlt1 : ¬ (i : ℕ) < k + 1 := by omega
                simp only [hlt, hnlt1, ↓reduceDIte]
        rw [← mul_assoc, hprod, hfun]
      simp_rw [hexp]
      rw [← Fintype.sum_prod_type']
      let eSnoc : (Fin k → α) × α ≃ (Fin (k + 1) → α) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2
          invFun := fun g ↦ (Fin.init g, g (Fin.last k))
          left_inv := fun ⟨f, u⟩ ↦ Prod.ext (by simp) (by simp)
          right_inv := fun g ↦ Fin.snoc_init_self g }
      exact Fintype.sum_equiv eSnoc _ _ fun _ ↦ rfl
  rw [hind n le_rfl]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1; congr 1; funext i; simp [i.isLt]

/-- Positive-coefficient Minkowski polynomial expansion indexed by an arbitrary `[Fintype α]`. -/
theorem volumeReal_sum_smul_eq_sum_mixedVolume_fintype {n : ℕ} {α : Type*} [Fintype α]
    (K : α → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {a : α → ℝ} (ha : ∀ u, 0 ≤ a u) :
    volume.real ((∑ u : α, a u • K u : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) =
      ∑ f : Fin n → α, (∏ j : Fin n, a (f j)) *
        Convex.mixedVolume (fun j ↦ (K (f j) : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine volumeReal_eq_sum_mixedVolume_of_add_eq (∑ u : α, a u • K u) K a ?_
  have hneg : ∀ u : α, max (-a u) 0 • K u = (0 : ConvexBody _) := fun u ↦ by
    rw [max_eq_right (neg_nonpos.mpr (ha u))]
    obtain ⟨y, hy⟩ := (K u).nonempty
    ext x
    simp only [ConvexBody.coe_smul, ConvexBody.coe_zero, Set.mem_smul_set, zero_smul, Set.mem_zero]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨y, hy, h.symm⟩⟩
  have hpos : ∀ u : α, max (a u) 0 = a u := fun u ↦ max_eq_left (ha u)
  simp [hneg, hpos]

end SignedMinkowski

/-! ### 3. Coefficient Bridge (`cor:IPC(M)=Delta`), Transversals, and Volume Polynomials -/

section VolumePolynomial

variable {E ι : Type*}

/-- The finite set `R_π^{max}` of maximally `π`-colored subsets of `E`. -/
noncomputable def maxColoredFinset [Fintype E] (π : E → ι) : Finset (ColoredFinset π) := by
  classical
  exact Finset.univ.filter (fun T ↦ IsMaxColored π T.1)

/-- Membership characterization for `maxColoredFinset`. -/
@[simp] theorem mem_maxColoredFinset_iff [Fintype E] {π : E → ι} {T : ColoredFinset π} :
    T ∈ maxColoredFinset π ↔ IsMaxColored π T.1 := by
  classical
  simp [maxColoredFinset]

/-- Choice of bijection `Fin (Fintype.card ι) ≃ ↥T.1` for any maximally colored set `T`. -/
noncomputable def maxColoredEquiv [Fintype ι] {π : E → ι} (T : ColoredFinset π)
    (hT : IsMaxColored π T.1) : Fin (Fintype.card ι) ≃ ↥T.1 :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hT.card_eq])

/-- Hit-set expansion of `restrictRank rk T` directly in terms of `hCoordEquiv π (fun S ↦ rk S.1)`:
`∑ U, a_U * simplexRank (U ∩ T) B = rk (ofSubtype T B)`. -/
theorem sum_hCoordEquiv_mul_simplexRank_eq_restrictRank [Fintype E] [DecidableEq E]
    {π : E → ι} {rk : ColoredFinset π → ℝ} (hbot : rk ⊥ = 0)
    (T : ColoredFinset π) (B : Finset ↥T.1) :
    ∑ U : NonemptyColored π,
        hCoordEquiv π (fun S ↦ rk S.1) U *
          Multimatroid.simplexRank (Finset.univ.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1) B =
      Multimatroid.restrictRank rk T B := by
  let a : NonemptyColored π → ℝ := hCoordEquiv π (fun S ↦ rk S.1)
  by_cases hB : B.Nonempty
  · let SB : NonemptyColored π := ⟨ColoredFinset.ofSubtype T B, by
      obtain ⟨t, ht⟩ := hB
      exact ⟨t.1, Finset.mem_map.mpr ⟨t, ht, rfl⟩⟩⟩
    have hdisj : ∀ U : NonemptyColored π,
        (∀ t ∈ B, t.1 ∉ U.1.1) ↔ ¬ (SB.1.1 ∩ U.1.1).Nonempty := fun U ↦ by
      constructor
      · rintro hd ⟨e, he⟩
        obtain ⟨heB, heU⟩ := Finset.mem_inter.mp he
        obtain ⟨t, htB, rfl⟩ := Finset.mem_map.mp heB
        exact hd t htB heU
      · intro hnot t htB htU
        exact hnot ⟨t.1, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨t, htB, rfl⟩, htU⟩⟩
    have hsum : ∑ U : NonemptyColored π,
          a U * Multimatroid.simplexRank (Finset.univ.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1) B =
        ∑ U : NonemptyColored π with (SB.1.1 ∩ U.1.1).Nonempty, a U := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Multimatroid.simplexRank_apply]
      by_cases hne : (SB.1.1 ∩ U.1.1).Nonempty
      · have hnd : ¬ Disjoint B (T.1.attach.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1) := fun hd ↦
          (hdisj U).mp (fun t htB htU ↦ Finset.disjoint_left.mp hd htB
            (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, htU⟩)) hne
        simp [hne, hnd]
      · have hd : Disjoint B (T.1.attach.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1) :=
          Finset.disjoint_left.mpr fun t htB htU ↦
            (hdisj U).mpr hne t htB (Finset.mem_filter.mp htU).2
        simp [hne, hd]
    rw [hsum, ← hCoordEquiv_symm_apply π a SB]
    have hinv : (hCoordEquiv π).symm a SB = rk SB.1 :=
      congrFun ((hCoordEquiv π).symm_apply_apply (fun S ↦ rk S.1)) SB
    rw [hinv, Multimatroid.restrictRank_apply]
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe
    simp [Multimatroid.simplexRank_apply, Multimatroid.restrictRank_apply, hbot]

/-- Commutative-diagram coefficient identity in the proof of Proposition 5.6 (`cor:IPC(M)=Delta`,
`CDEHLV2.tex` L1510–1527): for any `rk` with `rk ⊥ = 0`, any `T : ColoredFinset π`, and any
nonempty `A : Finset ↥T.1`, `simplexCoeff (restrictRank rk T) A = ∑_{U ∩ T = A} a_U`. -/
theorem simplexCoeff_restrictRank_eq_sum_hCoordEquiv [Fintype E] [DecidableEq E]
    {π : E → ι} {rk : ColoredFinset π → ℝ} (hbot : rk ⊥ = 0)
    (T : ColoredFinset π) {A : Finset ↥T.1} (hA : A.Nonempty) :
    Multimatroid.simplexCoeff (Multimatroid.restrictRank rk T) A =
      ∑ U : NonemptyColored π with U.1.1 ∩ T.1 = A.map (.subtype _),
        hCoordEquiv π (fun S ↦ rk S.1) U := by
  let a : NonemptyColored π → ℝ := hCoordEquiv π (fun S ↦ rk S.1)
  let g : NonemptyColored π → Finset ↥T.1 := fun U ↦ Finset.univ.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1
  have hg_iff : ∀ (U : NonemptyColored π) (C : Finset ↥T.1),
      U.1.1 ∩ T.1 = C.map (.subtype _) ↔ g U = C := fun U C ↦ by
    constructor
    · intro h; ext t
      have ht : t.1 ∈ U.1.1 ∩ T.1 ↔ t.1 ∈ C.map (.subtype _) := by rw [h]
      simpa [g, t.2] using ht
    · intro h; ext e
      simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨heU, heT⟩ ↦ ⟨heT, h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heU⟩⟩,
        fun ⟨heT, heC⟩ ↦ ⟨(Finset.mem_filter.mp (h.symm ▸ heC : (⟨e, heT⟩ : ↥T.1) ∈ g U)).2, heT⟩⟩
  let b : Finset ↥T.1 → ℝ := fun C ↦
    if C.Nonempty then ∑ U : NonemptyColored π with g U = C, a U else 0
  have hb0 : b ∅ = 0 := by simp [b]
  have hba : ∀ B : Finset ↥T.1,
      ∑ C : Finset ↥T.1, b C * Multimatroid.simplexRank C B =
        Multimatroid.restrictRank rk T B := fun B ↦ by
    have hterm : ∀ C : Finset ↥T.1,
        b C * Multimatroid.simplexRank C B =
          ∑ U : NonemptyColored π with g U = C, a U * Multimatroid.simplexRank C B := fun C ↦ by
      by_cases hC : C.Nonempty
      · simp [b, hC, Finset.sum_mul]
      · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
        subst hCe; simp [b, Multimatroid.simplexRank_apply]
    simp_rw [hterm]
    have hfib : (∑ C : Finset ↥T.1,
          ∑ U : NonemptyColored π with g U = C, a U * Multimatroid.simplexRank C B) =
        ∑ U : NonemptyColored π, a U * Multimatroid.simplexRank (g U) B := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun U hU ↦ ?_
      rw [(Finset.mem_filter.mp hU).2]
    rw [hfib]
    exact sum_hCoordEquiv_mul_simplexRank_eq_restrictRank hbot T B
  have hAt := congrFun (Multimatroid.simplexCoeff_unique hb0 hba) A
  dsimp only [b] at hAt; simp only [hA, ↓reduceIte] at hAt
  rw [← hAt]
  exact Finset.sum_congr (by ext U; simp [hg_iff]) fun _ _ ↦ rfl

/-- Chamber-wise signed Minkowski simplex decomposition directly in terms of `hCoordEquiv`
(`eq:IPMT=MinkowskiSum`, `CDEHLV2.tex` L1503). -/
theorem polymatroid_add_negHCoordSimplexSum_eq_posHCoordSimplexSum [Fintype E] [DecidableEq E]
    {π : E → ι} {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk)
    (T : ColoredFinset π) :
    let a : NonemptyColored π → ℝ := hCoordEquiv π (fun S ↦ rk S.1)
    let g : NonemptyColored π → Finset ↥T.1 :=
      fun U ↦ Finset.univ.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1
    polymatroid (Multimatroid.restrictRank rk T) +
        ∑ U : NonemptyColored π, max (-a U) 0 • Multimatroid.unitSimplex (g U) =
      ∑ U : NonemptyColored π, max (a U) 0 • Multimatroid.unitSimplex (g U) := by
  intro a g
  have hneg : ∑ U : NonemptyColored π, max (-a U) 0 • Multimatroid.unitSimplex (g U) =
      polymatroid (fun B ↦ ∑ U : NonemptyColored π,
        max (-a U) 0 * Multimatroid.simplexRank (g U) B) := by
    simp_rw [Multimatroid.unitSimplex_eq_polymatroid]
    exact Multimatroid.finsetSum_smul_polymatroid Finset.univ
      (fun U _ ↦ le_max_right _ _) (fun U _ ↦ Multimatroid.isPolymatroidFn_simplexRank (g U))
  have hpos : ∑ U : NonemptyColored π, max (a U) 0 • Multimatroid.unitSimplex (g U) =
      polymatroid (fun B ↦ ∑ U : NonemptyColored π,
        max (a U) 0 * Multimatroid.simplexRank (g U) B) := by
    simp_rw [Multimatroid.unitSimplex_eq_polymatroid]
    exact Multimatroid.finsetSum_smul_polymatroid Finset.univ
      (fun U _ ↦ le_max_right _ _) (fun U _ ↦ Multimatroid.isPolymatroidFn_simplexRank (g U))
  have hfnNeg : IsPolymatroidFn (fun B ↦ ∑ U : NonemptyColored π,
      max (-a U) 0 * Multimatroid.simplexRank (g U) B) := by
    rw [isPolymatroidFn_iff]
    refine ⟨by simp, fun S₁ S₂ hS ↦ Finset.sum_le_sum fun U _ ↦
      mul_le_mul_of_nonneg_left ((Multimatroid.isPolymatroidFn_simplexRank (g U)).monotone hS)
        (le_max_right (-a U) 0), ?_⟩
    rw [TauCeti.isSubmodular_def]
    intro S₁ S₂
    change (∑ U : NonemptyColored π, max (-a U) 0 * Multimatroid.simplexRank (g U) (S₁ ∪ S₂)) +
        (∑ U : NonemptyColored π, max (-a U) 0 * Multimatroid.simplexRank (g U) (S₁ ∩ S₂)) ≤
      (∑ U : NonemptyColored π, max (-a U) 0 * Multimatroid.simplexRank (g U) S₁) +
        (∑ U : NonemptyColored π, max (-a U) 0 * Multimatroid.simplexRank (g U) S₂)
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun U _ ↦ by
      have hsub := mul_le_mul_of_nonneg_left
        ((Multimatroid.isPolymatroidFn_simplexRank (g U)).submodular.apply S₁ S₂)
        (le_max_right (-a U) 0)
      linarith
  have hfun : (fun B ↦ Multimatroid.restrictRank rk T B +
        ∑ U : NonemptyColored π, max (-a U) 0 * Multimatroid.simplexRank (g U) B) =
      (fun B ↦ ∑ U : NonemptyColored π, max (a U) 0 * Multimatroid.simplexRank (g U) B) := by
    funext B
    rw [← sum_hCoordEquiv_mul_simplexRank_eq_restrictRank hrk.map_bot T B,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    change a U * Multimatroid.simplexRank (g U) B +
        max (-a U) 0 * Multimatroid.simplexRank (g U) B =
      max (a U) 0 * Multimatroid.simplexRank (g U) B
    rw [← add_mul]
    congr 1
    rcases le_total 0 (a U) with h0 | h0
    · simp [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
    · simp [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
  rw [hneg, hpos, Multimatroid.polymatroid_add (hrk.isPolymatroidFn_restrict T) hfnNeg, hfun]

/-- The set `T_π(S_1, ..., S_n)` of maximally colored sets `T` admitting a bijection
`f : Fin n ≃ ↥T.1` with `f i ∈ S i` (`CDEHLV2.tex` L289 & L1571). -/
noncomputable def transversals [Fintype E] [Fintype ι] (π : E → ι)
    (S : Fin (Fintype.card ι) → ColoredFinset π) : Finset (ColoredFinset π) := by
  classical
  exact (maxColoredFinset π).filter
    (fun T ↦ ∃ f : Fin (Fintype.card ι) ≃ ↥T.1, ∀ i, (f i).1 ∈ (S i).1)

/-- Membership characterization for `transversals`. -/
@[simp] theorem mem_transversals_iff [Fintype E] [Fintype ι] {π : E → ι}
    {S : Fin (Fintype.card ι) → ColoredFinset π} {T : ColoredFinset π} :
    T ∈ transversals π S ↔
      IsMaxColored π T.1 ∧ ∃ f : Fin (Fintype.card ι) ≃ ↥T.1, ∀ i, (f i).1 ∈ (S i).1 := by
  classical
  simp [transversals]

/-- Single-chamber Hall–Rado evaluation for a colored tuple `(S_1, ..., S_n)` on any maximally
colored set `T` equipped with a coordinate bijection `e : Fin n ≃ ↥T.1`. -/
theorem mixedVolume_colored_eq_ite [DecidableEq E] [Fintype ι]
    {π : E → ι} {T : ColoredFinset π} (e : Fin (Fintype.card ι) ≃ ↥T.1)
    (S : Fin (Fintype.card ι) → ColoredFinset π) :
    ((Fintype.card ι).factorial : ℝ) *
        Convex.mixedVolume (fun i ↦
          euclideanSimplex (Finset.univ.filter fun j ↦ (e j).1 ∈ (S i).1)) =
      if (∃ f : Fin (Fintype.card ι) ≃ ↥T.1, ∀ i, (f i).1 ∈ (S i).1) then 1 else 0 := by
  classical
  rw [mixedVolume_euclideanSimplex]
  congr 1
  exact propext
    ⟨fun ⟨g, hg⟩ ↦ ⟨g.trans e, fun i ↦ (Finset.mem_filter.mp (hg i)).2⟩,
      fun ⟨f, hf⟩ ↦ ⟨f.trans e.symm, fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hf i⟩⟩⟩

/-- Sum of normalized Hall–Rado mixed volumes over all maximally colored sets equals
`|T_π(S_1, ..., S_n)|`. -/
theorem sum_mixedVolume_colored_eq_card_transversals [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) (S : Fin (Fintype.card ι) → ColoredFinset π)
    (eT : ∀ T ∈ maxColoredFinset π, Fin (Fintype.card ι) ≃ ↥T.1) :
    ∑ T ∈ (maxColoredFinset π).attach,
        ((Fintype.card ι).factorial : ℝ) *
          Convex.mixedVolume (fun i ↦
            euclideanSimplex (Finset.univ.filter fun j ↦ (eT T.1 T.2 j).1 ∈ (S i).1)) =
      ((transversals π S).card : ℝ) := by
  classical
  have hfilt : (maxColoredFinset π).filter
      (fun T : ColoredFinset π ↦ ∃ f : Fin (Fintype.card ι) ≃ ↥T.1, ∀ i, (f i).1 ∈ (S i).1) =
      transversals π S := by
    ext T
    simp only [Finset.mem_filter, mem_maxColoredFinset_iff, mem_transversals_iff]
  calc
    ∑ T ∈ (maxColoredFinset π).attach,
        ((Fintype.card ι).factorial : ℝ) *
          Convex.mixedVolume (fun i ↦
            euclideanSimplex (Finset.univ.filter fun j ↦ (eT T.1 T.2 j).1 ∈ (S i).1))
      = ∑ T ∈ (maxColoredFinset π).attach,
          if (∃ f : Fin (Fintype.card ι) ≃ ↥T.1.1, ∀ i, (f i).1 ∈ (S i).1) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun T _ ↦ mixedVolume_colored_eq_ite (eT T.1 T.2) S
    _ = ∑ T ∈ maxColoredFinset π,
          if (∃ f : Fin (Fintype.card ι) ≃ ↥T.1, ∀ i, (f i).1 ∈ (S i).1) then (1 : ℝ) else 0 :=
        Finset.sum_attach (maxColoredFinset π)
          (fun T ↦ if (∃ f : Fin (Fintype.card ι) ≃ ↥T.1, ∀ i, (f i).1 ∈ (S i).1)
            then (1 : ℝ) else 0)
    _ = ((transversals π S).card : ℝ) := by
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Combinatorial normalized volume `|T|! * volume.real (polymatroid (restrictRank rk T))` of the
chamber `T` of the independence polytopal complex. -/
noncomputable def volPolymatroid (π : E → ι) (rk : ColoredFinset π → ℝ) (T : ColoredFinset π) :
    ℝ :=
  (T.1.card.factorial : ℝ) *
    volume.real (polymatroid (Multimatroid.restrictRank rk T))

/-- Combinatorial normalized volume `Vol(IPC(M)) = ∑_{T ∈ R_π^{max}} Vol_T(IP(M(T)))`
(`eq:volIPC`, `CDEHLV2.tex` L1119). -/
noncomputable def volIPCComb [Fintype E] (π : E → ι) (rk : ColoredFinset π → ℝ) : ℝ :=
  ∑ T ∈ maxColoredFinset π, volPolymatroid π rk T

/-- Multivariate volume polynomial `V(a)` in the `h_S`-coordinates (`CDEHLV2.tex` L1531). -/
noncomputable def volPoly [Fintype E] [Fintype ι] (π : E → ι) :
    MvPolynomial (NonemptyColored π) ℝ :=
  ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
    MvPolynomial.C (((transversals π (fun i ↦ (f i).1)).card : ℝ)) *
      ∏ i : Fin (Fintype.card ι), MvPolynomial.X (f i)

/-- Multivariate volume polynomial in the rank coordinates `(rk(S))_{S ∈ R_π^×}` obtained by
substituting the `h_S`-coordinate transformation into `volPoly π` (`lem:volispoly`). -/
noncomputable def volPolyRk [Fintype E] [DecidableEq E] [Fintype ι] (π : E → ι) :
    MvPolynomial (NonemptyColored π) ℝ :=
  MvPolynomial.aeval
    (fun U : NonemptyColored π ↦
      ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1,
        ∑ S : NonemptyColored π with S.1.1 ⊆ T.1.1,
          MvPolynomial.C ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) *
            MvPolynomial.X S)
    (volPoly π)

/-- Evaluating `volPolyRk π` at `c` agrees with evaluating `volPoly π` at `hCoordEquiv π c`. -/
theorem eval_volPolyRk_eq_eval_volPoly [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) (c : NonemptyColored π → ℝ) :
    MvPolynomial.eval c (volPolyRk π) = MvPolynomial.eval (hCoordEquiv π c) (volPoly π) := by
  let g : NonemptyColored π → MvPolynomial (NonemptyColored π) ℝ := fun U ↦
    ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1,
      ∑ S : NonemptyColored π with S.1.1 ⊆ T.1.1,
        MvPolynomial.C ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) *
          MvPolynomial.X S
  have hcomp : (MvPolynomial.aeval c).comp (MvPolynomial.aeval g) =
      MvPolynomial.aeval (hCoordEquiv π c) := by
    refine MvPolynomial.algHom_ext fun U ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, g, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hCoordEquiv_apply]
  have h := congrArg (fun φ : MvPolynomial (NonemptyColored π) ℝ →ₐ[ℝ] ℝ ↦ φ (volPoly π)) hcomp
  rw [volPolyRk]
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using h

private lemma linearEquiv_image_finset_sum_smul {V W α : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (Φ : V ≃ₗ[ℝ] W) (s : Finset α) (c : α → ℝ) (A : α → Set V) :
    Φ '' (∑ u ∈ s, c u • A u) = ∑ u ∈ s, c u • (Φ '' A u) := by
  classical
  have himg_add : ∀ X Y : Set V, Φ '' (X + Y) = Φ '' X + Φ '' Y := fun X Y ↦ by
    ext w; simp only [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨Φ x, ⟨x, hx, rfl⟩, Φ y, ⟨y, hy, rfl⟩, (map_add Φ x y).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, map_add Φ x y⟩
  have himg_smul : ∀ (r : ℝ) (X : Set V), Φ '' (r • X) = r • (Φ '' X) := fun r X ↦ by
    ext w; simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Φ x, ⟨x, hx, rfl⟩, (map_smul Φ r x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r • x, ⟨x, hx, rfl⟩, map_smul Φ r x⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext w; simp only [Set.mem_image, Set.mem_zero]
    exact ⟨fun ⟨v, hv, h⟩ ↦ by rw [hv, map_zero] at h; exact h.symm,
      fun h ↦ ⟨0, rfl, by rw [map_zero, h]⟩⟩
  | insert u t hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu, himg_add, himg_smul, ih]

private lemma volPolymatroid_eq_sum_mixedVolume_colored [Fintype E] [DecidableEq E] [Fintype ι]
    {π : E → ι} {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk)
    (T : ColoredFinset π) (hT : IsMaxColored π T.1) (e : Fin (Fintype.card ι) ≃ ↥T.1) :
    volPolymatroid π rk T =
      ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
        (∏ j : Fin (Fintype.card ι), hCoordEquiv π (fun S ↦ rk S.1) (f j)) *
          (((Fintype.card ι).factorial : ℝ) *
            Convex.mixedVolume (fun j ↦
              euclideanSimplex (Finset.univ.filter fun k ↦ (e k).1 ∈ (f j).1.1))) := by
  let n := Fintype.card ι
  let a : NonemptyColored π → ℝ := hCoordEquiv π (fun S ↦ rk S.1)
  let g : NonemptyColored π → Finset ↥T.1 := fun U ↦ Finset.univ.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1
  let ePi : (↥T.1 → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  let Φ : (↥T.1 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ePi.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hΦ_apply : ∀ (y : ↥T.1 → ℝ) (j : Fin n), (Φ y).ofLp j = y (e j) := fun _ _ ↦ rfl
  have hΦ_vol : ∀ S : Set (↥T.1 → ℝ), volume.real (Φ '' S) = volume.real S := fun S ↦ by
    let m1 : (↥T.1 → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm
    let m : (↥T.1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
      m1.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ))
    have hm_eq : ∀ y : ↥T.1 → ℝ, m y = Φ y := fun y ↦ by
      ext j
      change (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm y) j = y (e j)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ ℝ) e.symm y (e j)
    have hmp : MeasurePreserving m volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.comp
        (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm)
    have hpre : Φ '' S = m.symm ⁻¹' S := by
      rw [show (Φ '' S) = (m '' S) from Set.image_congr fun y _ ↦ (hm_eq y).symm]
      exact m.toEquiv.image_eq_preimage_symm S
    rw [Measure.real, Measure.real, hpre, hmp.symm.measure_preimage_equiv]
  have hΦ_simplex : ∀ U : NonemptyColored π,
      Φ '' Multimatroid.unitSimplex (g U) =
        euclideanSimplex (Finset.univ.filter fun j : Fin n ↦ (e j).1 ∈ U.1.1) := fun U ↦ by
    rw [Multimatroid.unitSimplex_def, euclideanSimplex_def]
    change Φ.toLinearMap '' _ = _
    rw [LinearMap.image_convexHull]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, g, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, rfl | ⟨t, ht, rfl⟩, rfl⟩
      · exact Or.inl (map_zero Φ)
      · refine Or.inr ⟨e.symm t, by simpa using ht, ?_⟩
        ext j
        change (EuclideanSpace.single (e.symm t) (1 : ℝ)).ofLp j =
          (Φ (Pi.single t (1 : ℝ))).ofLp j
        rw [hΦ_apply, PiLp.ofLp_single]
        by_cases hj : j = e.symm t
        · subst hj; simp
        · have hne : e j ≠ t := fun h ↦ hj (by rw [← h, e.symm_apply_apply])
          simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne]
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Or.inl rfl, map_zero Φ⟩
      · refine ⟨Pi.single (e j) (1 : ℝ), Or.inr ⟨e j, hj, rfl⟩, ?_⟩
        ext k
        change (Φ (Pi.single (e j) (1 : ℝ))).ofLp k = (EuclideanSpace.single j (1 : ℝ)).ofLp k
        rw [hΦ_apply, PiLp.ofLp_single]
        by_cases hk : k = j
        · subst hk; simp
        · have hne : e k ≠ e j := fun h ↦ hk (e.injective h)
          simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
  let PT : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    { carrier := Φ '' polymatroid (Multimatroid.restrictRank rk T)
      convex' := (convex_polymatroid _).linear_image Φ.toLinearMap
      isCompact' := (isCompact_polymatroid _).image Φ.toLinearMap.continuous_of_finiteDimensional
      nonempty' := ⟨Φ 0, 0, (hrk.isPolymatroidFn_restrict T).zero_mem_polymatroid, rfl⟩ }
  let K : NonemptyColored π → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun U ↦
    euclideanSimplexBody (Finset.univ.filter fun j : Fin n ↦ (e j).1 ∈ U.1.1)
  have hadd_body : PT + ∑ U : NonemptyColored π, (max (-a U) 0) • K U =
      ∑ U : NonemptyColored π, (max (a U) 0) • K U := by
    have hraw := polymatroid_add_negHCoordSimplexSum_eq_posHCoordSimplexSum hrk T
    dsimp only at hraw
    have hpush := congrArg (fun S : Set (↥T.1 → ℝ) ↦ Φ '' S) hraw
    have himg_add : Φ '' (polymatroid (Multimatroid.restrictRank rk T) +
          ∑ U : NonemptyColored π,
            max (-a U) 0 • Multimatroid.unitSimplex
              (Finset.univ.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1)) =
        Φ '' polymatroid (Multimatroid.restrictRank rk T) +
          Φ '' (∑ U : NonemptyColored π,
            max (-a U) 0 • Multimatroid.unitSimplex
              (Finset.univ.filter fun t : ↥T.1 ↦ t.1 ∈ U.1.1)) := by
      ext w; simp only [Set.mem_image, Set.mem_add]
      constructor
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨Φ x, ⟨x, hx, rfl⟩, Φ y, ⟨y, hy, rfl⟩, (map_add Φ x y).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, map_add Φ x y⟩
    dsimp only [a] at himg_add ⊢
    rw [himg_add, linearEquiv_image_finset_sum_smul, linearEquiv_image_finset_sum_smul] at hpush
    dsimp only [g] at hΦ_simplex
    simp_rw [hΦ_simplex] at hpush
    apply ConvexBody.ext
    change (PT : Set (EuclideanSpace ℝ (Fin n))) +
        ((∑ U : NonemptyColored π, max (-a U) 0 • K U :
          ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      ((∑ U : NonemptyColored π, max (a U) 0 • K U :
        ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))
    rw [Convex.coe_finset_sum_convexBody, Convex.coe_finset_sum_convexBody]
    simp only [ConvexBody.coe_smul, K, coe_euclideanSimplexBody]
    exact hpush
  have hvol := volumeReal_eq_sum_mixedVolume_of_add_eq PT K a hadd_body
  have hvolPT : volume.real (PT : Set (EuclideanSpace ℝ (Fin n))) =
      volume.real (polymatroid (Multimatroid.restrictRank rk T)) := by
    change volume.real (Φ '' polymatroid (Multimatroid.restrictRank rk T)) = _
    exact hΦ_vol (polymatroid (Multimatroid.restrictRank rk T))
  rw [volPolymatroid, hT.card_eq, ← hvolPT, hvol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  dsimp only [a, K]
  simp only [coe_euclideanSimplexBody]
  ring

/-- **Proposition 5.6 (`cor:IPC(M)=Delta`)**: For every `ℝ`-multimatroid `rk` on `(E, π)`,
the combinatorial normalized volume `volIPCComb π rk` equals the evaluation of the volume
polynomial `volPoly π` at the `h_S`-coordinates `hCoordEquiv π (fun S ↦ rk S.1)`. -/
theorem volIPCComb_eq_eval_volPoly [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) :
    volIPCComb π rk = MvPolynomial.eval (hCoordEquiv π (fun S ↦ rk S.1)) (volPoly π) := by
  let eT : ∀ T ∈ maxColoredFinset π, Fin (Fintype.card ι) ≃ ↥T.1 :=
    fun T hT ↦ maxColoredEquiv T (mem_maxColoredFinset_iff.mp hT)
  calc
    volIPCComb π rk
      = ∑ T ∈ (maxColoredFinset π).attach, volPolymatroid π rk T.1 :=
        (Finset.sum_attach (maxColoredFinset π) (volPolymatroid π rk)).symm
    _ = ∑ T ∈ (maxColoredFinset π).attach,
          ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
            (∏ j : Fin (Fintype.card ι), hCoordEquiv π (fun S ↦ rk S.1) (f j)) *
              (((Fintype.card ι).factorial : ℝ) *
                Convex.mixedVolume (fun j ↦
                  euclideanSimplex (Finset.univ.filter fun k ↦ (eT T.1 T.2 k).1 ∈ (f j).1.1))) :=
        Finset.sum_congr rfl fun T _ ↦
          volPolymatroid_eq_sum_mixedVolume_colored hrk T.1 (mem_maxColoredFinset_iff.mp T.2)
            (eT T.1 T.2)
    _ = ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
          (∏ j : Fin (Fintype.card ι), hCoordEquiv π (fun S ↦ rk S.1) (f j)) *
            ∑ T ∈ (maxColoredFinset π).attach,
              ((Fintype.card ι).factorial : ℝ) *
                Convex.mixedVolume (fun j ↦
                  euclideanSimplex (Finset.univ.filter fun k ↦ (eT T.1 T.2 k).1 ∈ (f j).1.1)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
          (∏ j : Fin (Fintype.card ι), hCoordEquiv π (fun S ↦ rk S.1) (f j)) *
            ((transversals π (fun j ↦ (f j).1)).card : ℝ) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [sum_mixedVolume_colored_eq_card_transversals π (fun j ↦ (f j).1) eT]
    _ = MvPolynomial.eval (hCoordEquiv π (fun S ↦ rk S.1)) (volPoly π) := by
        simp only [volPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
        exact Finset.sum_congr rfl fun f _ ↦ mul_comm _ _

/-- **Lemma 4.10 (`lem:volispoly`)**: The combinatorial normalized volume `volIPCComb π rk` is a
polynomial function of the rank parameters `(rk S)_{S ∈ R_π^×}` on all `ℝ`-multimatroids. -/
theorem volIPCComb_eq_eval_volPolyRk [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) :
    volIPCComb π rk = MvPolynomial.eval (fun S ↦ rk S.1) (volPolyRk π) := by
  rw [eval_volPolyRk_eq_eval_volPoly, volIPCComb_eq_eval_volPoly π hrk]

/-- Explicit Minkowski-sum volume formula for `V(a)` (`CDEHLV2.tex` L1531) at any nonnegative
coefficient vector `a : NonemptyColored π → ℝ`. -/
theorem eval_volPoly_eq_sum_volumeReal_minkowskiSum [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) (eT : ∀ T ∈ maxColoredFinset π, Fin (Fintype.card ι) ≃ ↥T.1)
    {a : NonemptyColored π → ℝ} (ha : ∀ U, 0 ≤ a U) :
    MvPolynomial.eval a (volPoly π) =
      ∑ T ∈ (maxColoredFinset π).attach,
        ((Fintype.card ι).factorial : ℝ) *
          volume.real
            ((∑ U : NonemptyColored π,
                a U • euclideanSimplexBody
                  (Finset.univ.filter fun j ↦ (eT T.1 T.2 j).1 ∈ U.1.1) :
              ConvexBody (EuclideanSpace ℝ (Fin (Fintype.card ι)))) :
              Set (EuclideanSpace ℝ (Fin (Fintype.card ι)))) := by
  calc
    MvPolynomial.eval a (volPoly π)
      = ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
          (∏ j : Fin (Fintype.card ι), a (f j)) *
            ((transversals π (fun j ↦ (f j).1)).card : ℝ) := by
        simp only [volPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
        exact Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
    _ = ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
          (∏ j : Fin (Fintype.card ι), a (f j)) *
            ∑ T ∈ (maxColoredFinset π).attach,
              ((Fintype.card ι).factorial : ℝ) *
                Convex.mixedVolume (fun j ↦
                  euclideanSimplex (Finset.univ.filter fun k ↦ (eT T.1 T.2 k).1 ∈ (f j).1.1)) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [sum_mixedVolume_colored_eq_card_transversals π (fun j ↦ (f j).1) eT]
    _ = ∑ T ∈ (maxColoredFinset π).attach,
          ((Fintype.card ι).factorial : ℝ) *
            ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
              (∏ j : Fin (Fintype.card ι), a (f j)) *
                Convex.mixedVolume (fun j ↦
                  euclideanSimplex (Finset.univ.filter fun k ↦ (eT T.1 T.2 k).1 ∈ (f j).1.1)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        congr 1
        exact (volumeReal_sum_smul_eq_sum_mixedVolume_fintype
          (fun U : NonemptyColored π ↦
            euclideanSimplexBody (Finset.univ.filter fun j ↦ (eT T.1 T.2 j).1 ∈ U.1.1)) ha).symm

end VolumePolynomial

/-! ### 4. Concrete Witnesses (`lem:HallRado` & `ex:IPCsum`) -/

section Witnesses

/-- Positive Hall–Rado witness on `Fin 2`: `S = ![{1}, {0, 1}]` admits the matching
`Equiv.swap 0 1`, so `2! * MV(Δ_{S 0}, Δ_{S 1}) = 1`. -/
theorem mixedVolume_euclideanSimplex_pos_witness :
    let S : Fin 2 → Finset (Fin 2) := ![({1} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))]
    ((2 : ℕ).factorial : ℝ) * Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) = 1 := by
  intro S
  rw [mixedVolume_euclideanSimplex]
  have hex : ∃ f : Fin 2 ≃ Fin 2, ∀ i, f i ∈ S i :=
    ⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> decide⟩
  simp only [hex, ↓reduceIte]

/-- Negative Hall–Rado witness on `Fin 2`: `S = ![{0}, {0}]` violates Hall's condition, so
`2! * MV(Δ_{S 0}, Δ_{S 1}) = 0`. -/
theorem mixedVolume_euclideanSimplex_zero_witness :
    let S : Fin 2 → Finset (Fin 2) := ![({0} : Finset (Fin 2)), ({0} : Finset (Fin 2))]
    ((2 : ℕ).factorial : ℝ) * Convex.mixedVolume (fun i ↦ euclideanSimplex (S i)) = 0 := by
  intro S
  rw [mixedVolume_euclideanSimplex]
  have hno : ¬ ∃ f : Fin 2 ≃ Fin 2, ∀ i, f i ∈ S i := by
    rintro ⟨f, hf⟩
    have h01 : (0 : Fin 2) = 1 :=
      f.injective ((Finset.mem_singleton.mp (hf 0)).trans (Finset.mem_singleton.mp (hf 1)).symm)
    exact absurd h01 (by decide)
  simp only [hno, ↓reduceIte]

private def mkFin2Pair (b₀ b₁ : Bool) : NonemptyColored (Prod.snd : Bool × Fin 2 → Fin 2) :=
  ⟨⟨{(b₀, 0), (b₁, 1)}, by
    simp only [isColored_iff_forall, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) h <;> simp_all⟩, by simp⟩

private def fin2List : List (NonemptyColored (Prod.snd : Bool × Fin 2 → Fin 2)) :=
  [NonemptyColored.singleton Prod.snd (true, 0), NonemptyColored.singleton Prod.snd (false, 0),
   NonemptyColored.singleton Prod.snd (true, 1), NonemptyColored.singleton Prod.snd (false, 1),
   mkFin2Pair true true, mkFin2Pair true false, mkFin2Pair false true, mkFin2Pair false false]

private lemma mem_fin2List (U : NonemptyColored (Prod.snd : Bool × Fin 2 → Fin 2)) :
    U ∈ fin2List := by
  have hle : U.1.1.card ≤ 2 := by simpa using U.card_le
  have hpos : 0 < U.1.1.card := U.card_pos
  have hc : U.1.1.card = 1 ∨ U.1.1.card = 2 := by omega
  rcases hc with h1 | h2
  · obtain ⟨⟨b, i⟩, hi⟩ := Finset.card_eq_one.mp h1
    cases b <;> fin_cases i <;>
      exact by simp [fin2List, Subtype.ext_iff, ColoredFinset.ext_iff, hi]
  · have hmax : IsMaxColored (Prod.snd : Bool × Fin 2 → Fin 2) U.1.1 :=
      isMaxColored_iff_isColored_and_card_eq.mpr ⟨U.1.isColored, by simpa using h2⟩
    obtain ⟨⟨b₀, i₀⟩, ⟨hm0, hp0⟩, _⟩ := hmax.exists_unique_mem 0
    obtain ⟨⟨b₁, i₁⟩, ⟨hm1, hp1⟩, _⟩ := hmax.exists_unique_mem 1
    dsimp only at hp0 hp1; subst hp0; subst hp1
    have hsub : ({(b₀, (0 : Fin 2)), (b₁, (1 : Fin 2))} : Finset (Bool × Fin 2)) ⊆ U.1.1 :=
      Finset.insert_subset_iff.mpr ⟨hm0, Finset.singleton_subset_iff.mpr hm1⟩
    have hU : U.1.1 = {(b₀, (0 : Fin 2)), (b₁, (1 : Fin 2))} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (by simp), h2])).symm
    cases b₀ <;> cases b₁ <;>
      exact by simp [fin2List, mkFin2Pair, Subtype.ext_iff, ColoredFinset.ext_iff, hU]

private lemma univ_nonemptyColored_fin2 :
    (Finset.univ : Finset (NonemptyColored (Prod.snd : Bool × Fin 2 → Fin 2))) =
      fin2List.toFinset := by
  ext U; simp [mem_fin2List U]

private lemma fin2List_nodup : fin2List.Nodup := by
  have hval : (fin2List.map fun U ↦ U.1.1).Nodup := by decide
  exact List.Nodup.of_map _ hval

private lemma sum_nonemptyColored_fin2 {M : Type*} [AddCommMonoid M]
    (f : NonemptyColored (Prod.snd : Bool × Fin 2 → Fin 2) → M) :
    ∑ U : NonemptyColored (Prod.snd : Bool × Fin 2 → Fin 2), f U =
      (fin2List.map f).sum := by
  rw [univ_nonemptyColored_fin2, List.sum_toFinset _ fin2List_nodup]

/-- Explicit `h_S`-coordinate calculation for Example 5.8 (`ex:IPCsum`, `CDEHLV2.tex` L1460):
on `cubicalFiveFourSix`, the coefficients `a_U = hCoordEquiv Prod.snd cubicalFiveFourSix U` are
`-1` on color-`0` singletons, `-2` on color-`1` singletons, and `3` on size-`2` colored sets. -/
theorem cubicalFiveFourSix_hCoordEquiv_witness
    (U : NonemptyColored (Prod.snd : Bool × Fin 2 → Fin 2)) :
    hCoordEquiv (Prod.snd : Bool × Fin 2 → Fin 2) (fun S ↦ cubicalFiveFourSix S.1) U =
      if U.1.1.card = 2 then 3
      else if (0 : Fin 2) ∈ U.1.1.image Prod.snd then -1
      else -2 := by
  let π : Bool × Fin 2 → Fin 2 := Prod.snd
  let a : NonemptyColored π → ℝ := fun V ↦
    if V.1.1.card = 2 then 3
    else if (0 : Fin 2) ∈ V.1.1.image Prod.snd then -1
    else -2
  suffices h : hCoordEquiv π (fun S ↦ cubicalFiveFourSix S.1) = a from congrFun h U
  apply (hCoordEquiv π).injective.comp (hCoordEquiv π).symm.injective
  have hsymm : (hCoordEquiv π).symm a = fun S ↦ cubicalFiveFourSix S.1 := by
    funext S
    rw [hCoordEquiv_symm_apply, Finset.sum_filter, sum_nonemptyColored_fin2]
    have hmem := mem_fin2List S
    simp only [fin2List, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [a, fin2List, mkFin2Pair, cubicalFiveFourSix_apply] <;> norm_num
  rw [← hsymm, LinearEquiv.apply_symm_apply]

/-- Example 5.8 (`ex:IPCsum`, `CDEHLV2.tex` L1458–1470) decomposition witness on
`cubicalFiveFourSix`: at the maximal colored set `T = {(true, 0), (true, 1)}`, the chamber
coefficients recover `(2, 1, 3)` via `simplexCoeff_restrictRank_eq_sum_hCoordEquiv`, and the
polynomial volume evaluation `volIPCComb_eq_eval_volPolyRk` holds for `cubicalFiveFourSix`. -/
theorem cubicalFiveFourSix_exIPCsum_witness :
    let π : Bool × Fin 2 → Fin 2 := Prod.snd
    let T : ColoredFinset π :=
      ⟨{(true, 0), (true, 1)}, by
        simp only [isColored_iff_forall, Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl) y (rfl | rfl) h <;> simp_all [π]⟩
    let t0 : ↥T.1 := ⟨(true, 0), by simp [T]⟩
    let t1 : ↥T.1 := ⟨(true, 1), by simp [T]⟩
    Multimatroid.simplexCoeff (Multimatroid.restrictRank cubicalFiveFourSix T) {t0} = 2 ∧
      Multimatroid.simplexCoeff (Multimatroid.restrictRank cubicalFiveFourSix T) {t1} = 1 ∧
      Multimatroid.simplexCoeff (Multimatroid.restrictRank cubicalFiveFourSix T) {t0, t1} = 3 ∧
      volIPCComb π cubicalFiveFourSix =
        MvPolynomial.eval (fun S ↦ cubicalFiveFourSix S.1) (volPolyRk π) := by
  intro π T t0 t1
  have hbot : cubicalFiveFourSix ⊥ = 0 := isRealMultimatroid_cubicalFiveFourSix.map_bot
  have hT_eq : T = (mkFin2Pair true true).1 := rfl
  refine ⟨?_, ?_, ?_, volIPCComb_eq_eval_volPolyRk π isRealMultimatroid_cubicalFiveFourSix⟩
  · rw [simplexCoeff_restrictRank_eq_sum_hCoordEquiv hbot T (Finset.singleton_nonempty t0),
      Finset.sum_filter, sum_nonemptyColored_fin2]
    simp_rw [cubicalFiveFourSix_hCoordEquiv_witness]
    have hmap : ({t0} : Finset ↥T.1).map (.subtype _) = {(true, (0 : Fin 2))} := by simp [t0]
    rw [hmap, hT_eq]
    simp [fin2List, mkFin2Pair, Finset.ext_iff, Prod.forall, Bool.forall_bool, Fin.forall_fin_two]
    norm_num
  · rw [simplexCoeff_restrictRank_eq_sum_hCoordEquiv hbot T (Finset.singleton_nonempty t1),
      Finset.sum_filter, sum_nonemptyColored_fin2]
    simp_rw [cubicalFiveFourSix_hCoordEquiv_witness]
    have hmap : ({t1} : Finset ↥T.1).map (.subtype _) = {(true, (1 : Fin 2))} := by simp [t1]
    rw [hmap, hT_eq]
    simp [fin2List, mkFin2Pair, Finset.ext_iff, Prod.forall, Bool.forall_bool, Fin.forall_fin_two]
    norm_num
  · rw [simplexCoeff_restrictRank_eq_sum_hCoordEquiv hbot T (Finset.insert_nonempty t0 {t1}),
      Finset.sum_filter, sum_nonemptyColored_fin2]
    simp_rw [cubicalFiveFourSix_hCoordEquiv_witness]
    have hmap : ({t0, t1} : Finset ↥T.1).map (.subtype _) = {(true, (0 : Fin 2)), (true, 1)} := by
      ext x; simp [t0, t1]
    rw [hmap, hT_eq]
    have hneq : ({(true, (0 : Fin 2)), (true, 1)} : Finset (Bool × Fin 2)) ≠ {(true, 0)} ∧
        ({(true, (0 : Fin 2)), (true, 1)} : Finset (Bool × Fin 2)) ≠ {(false, 0)} ∧
        ({(true, (0 : Fin 2)), (true, 1)} : Finset (Bool × Fin 2)) ≠ {(false, 1)} ∧
        ¬ ({(true, (0 : Fin 2)), (true, 1)} : Finset (Bool × Fin 2)) ⊆ {(false, 0), (true, 1)} ∧
        ¬ ({(true, (0 : Fin 2)), (true, 1)} : Finset (Bool × Fin 2)) ⊆ {(false, 0), (false, 1)} :=
      by decide
    simp [fin2List, mkFin2Pair, hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2.1, hneq.2.2.2.2]

end Witnesses

end Papers.arxiv_2311_09314
