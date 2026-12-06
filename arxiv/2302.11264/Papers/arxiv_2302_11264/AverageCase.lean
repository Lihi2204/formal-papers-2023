module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodo Manthey, Jesse van Rhijn,
   "Approximation Ineffectiveness of a Tour-Untangling Heuristic", arXiv:2302.11264 (v1),
   https://arxiv.org/abs/2302.11264. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11264.AverageCaseLemmas

import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.StochasticGeometry.EuclideanTour.RectangleNice
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Average-Case $\Omega(\sqrt{n})$ X-Opt Approximation Ratio Lower Bound

Formalization of Theorem 3.3 (`Average Case`, lines 841–958) of Bodo
Manthey and Jesse van Rhijn, *"Approximation Ineffectiveness of a Tour-Untangling Heuristic"*
(`arXiv:2302.11264v1`), under standard Lean axioms:

* **Main theorem** (`theorem_averagecase`): for $n \ge 10000$ i.i.d.
  uniform points in $[0, 1]^2$, partitioning $[0, 1]^2$ into five boundary rectangles
  $C_1, \dots, C_5$ and $k = \lfloor n / 10 \rfloor$ vertical strips $S_1, \dots, S_k$ inside
  $C_6$ yields a six-block noncrossing tour of expected length $\Omega(n)$, giving
  $\mathbb{E}[\mathrm{worstXOpt}(X) / \mathrm{OPT}(X)] \ge c_0 \sqrt{n}$ for an explicit $c_0 > 0$.

## Main declarations

* `Papers.arxiv_2302_11264.theorem_averagecase`.

## Source correspondence

* `main.tex`, Section 3 (`Average Case`, lines 841–958,
  `arXiv:2302.11264v1`): Theorem 3.3.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open EuclideanGeometry (SegmentsNoncrossing)
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2302_11264

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev Rect := EuclideanGeometry.PlanarBox

/-! ### 1. Unit-square partition into 5 boundary rectangles and k vertical strips -/

section UnitSquarePartition

private noncomputable def euclidToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euclidToProd :
    MeasurePreserving euclidToProd (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (measurePreserving_finTwoArrow (volume : Measure ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private noncomputable def stripBound (k : ℕ) (s : Fin (k + 1)) : ℝ :=
  1 / 10 + (s : ℝ) * (4 / 5) / (k : ℝ)

private lemma stripBound_zero (k : ℕ) : stripBound k 0 = 1 / 10 := by simp [stripBound]

private lemma stripBound_last {k : ℕ} (hk : 1 ≤ k) : stripBound k (Fin.last k) = 9 / 10 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [stripBound, Fin.val_last]; field_simp [hk_ne]; norm_num

private lemma stripBound_strictMono {k : ℕ} (hk : 1 ≤ k) : StrictMono (stripBound k) :=
  fun i j hij ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmul : (i : ℝ) * (4 / 5) / (k : ℝ) < (j : ℝ) * (4 / 5) / (k : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)) hk_pos
    dsimp only [stripBound]; linarith

private lemma stripBound_mem_Icc {k : ℕ} (hk : 1 ≤ k) (s : Fin (k + 1)) :
    stripBound k s ∈ Set.Icc (1 / 10 : ℝ) (9 / 10) :=
  ⟨(stripBound_zero k).symm ▸ (stripBound_strictMono hk).monotone (Fin.zero_le s),
    (stripBound_last hk).symm ▸ (stripBound_strictMono hk).monotone (Fin.le_last s)⟩

private noncomputable def rectC1 : EuclideanGeometry.PlanarBox :=
  ⟨0, 1 / 10, 0, 1 / 10, by norm_num, by norm_num⟩
private noncomputable def rectC2 : Rect := ⟨9 / 10, 1, 0, 1 / 10, by norm_num, by norm_num⟩
private noncomputable def rectC3 : Rect := ⟨1 / 10, 9 / 10, 0, 1 / 10, by norm_num, by norm_num⟩
private noncomputable def rectC4 : Rect := ⟨0, 1 / 10, 1 / 10, 1, by norm_num, by norm_num⟩
private noncomputable def rectC5 : Rect := ⟨9 / 10, 1, 1 / 10, 1, by norm_num, by norm_num⟩
private noncomputable def rectC6 : Rect := ⟨1 / 10, 9 / 10, 1 / 10, 1, by norm_num, by norm_num⟩

private noncomputable def rectStrip (k : ℕ) (hk : 1 ≤ k) (i : Fin k) : Rect :=
  ⟨stripBound k i.castSucc, stripBound k i.succ, 1 / 10, 1,
    stripBound_strictMono hk (Fin.castSucc_lt_succ (i := i)), by norm_num⟩

private noncomputable def partRect (k : ℕ) (hk : 1 ≤ k) (r : Fin (5 + k)) : Rect :=
  if r.1 = 0 then rectC1 else if r.1 = 1 then rectC2 else if r.1 = 2 then rectC3
  else if r.1 = 3 then rectC4 else if r.1 = 4 then rectC5 else rectStrip k hk ⟨r.1 - 5, by omega⟩

private lemma partRect_castAdd {k : ℕ} (hk : 1 ≤ k) (r : Fin 5) :
    partRect k hk (r.castAdd k) = match r with
      | ⟨0, _⟩ => rectC1 | ⟨1, _⟩ => rectC2 | ⟨2, _⟩ => rectC3
      | ⟨3, _⟩ => rectC4 | ⟨4, _⟩ => rectC5 := by fin_cases r <;> simp [partRect]

private lemma partRect_natAdd {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    partRect k hk (Fin.natAdd 5 i) = rectStrip k hk i := by
  have hne : ∀ m ≤ 4, (Fin.natAdd 5 i).1 ≠ m := fun m hm ↦ by simp [Fin.val_natAdd]; omega
  simp only [partRect, hne 0 (by omega), hne 1 (by omega), hne 2 (by omega),
    hne 3 (by omega), hne 4 (by omega), ↓reduceIte]; congr 1; ext; simp [Fin.val_natAdd]

private lemma partRect_area_five {k : ℕ} (hk : 1 ≤ k) (r : Fin 5) :
    1 / 100 ≤ (partRect k hk (r.castAdd k)).area := by
  fin_cases r <;> · rw [partRect_castAdd, EuclideanGeometry.PlanarBox.area_def]
                    dsimp only [rectC1, rectC2, rectC3, rectC4, rectC5]; norm_num

private lemma partRect_area_strip {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (partRect k hk (Fin.natAdd 5 i)).area = (18 / 25 : ℝ) / (k : ℝ) := by
  rw [partRect_natAdd, EuclideanGeometry.PlanarBox.area_def]
  dsimp only [rectStrip, stripBound]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; field_simp [hk_ne]; ring

private lemma partRect_subset_unitCube {k : ℕ} (hk : 1 ≤ k) (r : Fin (5 + k)) :
    (partRect k hk r : Set R2) ⊆ EuclideanSpace.unitCube 2 := by
  intro p hp; rw [SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff] at hp
  rw [EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two]
  rcases Nat.lt_or_ge r.1 5 with hr | hr
  · generalize hr₀ : (⟨r.1, hr⟩ : Fin 5) = r₀
    rw [show r = r₀.castAdd k from Fin.ext (by rw [← hr₀]; rfl), partRect_castAdd] at hp
    fin_cases r₀ <;> dsimp only [rectC1, rectC2, rectC3, rectC4, rectC5] at hp <;>
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  · let i : Fin k := ⟨r.1 - 5, by omega⟩
    rw [show r = Fin.natAdd 5 i from Fin.ext (by simp [i]; omega), partRect_natAdd] at hp
    dsimp only [rectStrip] at hp
    have h0 := stripBound_mem_Icc hk i.castSucc; have h1 := stripBound_mem_Icc hk i.succ
    exact ⟨⟨by linarith [hp.1.1, h0.1], by linarith [hp.1.2, h1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

private lemma iUnion_partRect_eq_unitCube {k : ℕ} (hk : 1 ≤ k) :
    (⋃ r : Fin (5 + k), (partRect k hk r : Set R2)) = EuclideanSpace.unitCube 2 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun r ↦ partRect_subset_unitCube hk r) fun p hp ↦ ?_
  rw [EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two] at hp; rw [Set.mem_iUnion]
  have hfive : ∀ r : Fin 5,
      let R := partRect k hk (r.castAdd k)
      (R.xMin ≤ p 0 ∧ p 0 ≤ R.xMax) ∧ (R.yMin ≤ p 1 ∧ p 1 ≤ R.yMax) →
      ∃ i, p ∈ (partRect k hk i : Set _) := fun r h ↦ ⟨r.castAdd k, by
    rwa [SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff]⟩
  by_cases hy : p 1 ≤ 1 / 10
  · by_cases hx1 : p 0 ≤ 1 / 10
    · exact hfive 0 (by
        rw [partRect_castAdd]; dsimp only [rectC1]; exact ⟨⟨hp.1.1, hx1⟩, ⟨hp.2.1, hy⟩⟩)
    · by_cases hx2 : p 0 ≤ 9 / 10
      · exact hfive 2 (by
          rw [partRect_castAdd]; dsimp only [rectC3]
          exact ⟨⟨le_of_not_ge hx1, hx2⟩, ⟨hp.2.1, hy⟩⟩)
      · exact hfive 1 (by
          rw [partRect_castAdd]; dsimp only [rectC2]
          exact ⟨⟨le_of_not_ge hx2, hp.1.2⟩, ⟨hp.2.1, hy⟩⟩)
  · have hy' : 1 / 10 ≤ p 1 := le_of_not_ge hy
    by_cases hx1 : p 0 ≤ 1 / 10
    · exact hfive 3 (by
        rw [partRect_castAdd]; dsimp only [rectC4]; exact ⟨⟨hp.1.1, hx1⟩, ⟨hy', hp.2.2⟩⟩)
    · by_cases hx2 : 9 / 10 ≤ p 0
      · exact hfive 4 (by
          rw [partRect_castAdd]; dsimp only [rectC5]; exact ⟨⟨hx2, hp.1.2⟩, ⟨hy', hp.2.2⟩⟩)
      · have hx1' : 1 / 10 ≤ p 0 := le_of_not_ge hx1; have hx2' : p 0 < 9 / 10 := lt_of_not_ge hx2
        let t : ℝ := (p 0 - 1 / 10) * (k : ℝ) / (4 / 5)
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have ht0 : 0 ≤ t := by dsimp only [t]; positivity
        have htk : t < (k : ℝ) := by dsimp only [t]; rw [div_lt_iff₀ (by norm_num)]; nlinarith
        let i : Fin k := ⟨Nat.floor t, (Nat.floor_lt ht0).mpr htk⟩
        have ht_eq : t * (4 / 5) = (p 0 - 1 / 10) * (k : ℝ) := by dsimp only [t]; field_simp
        refine ⟨Fin.natAdd 5 i, ?_⟩
        rw [SetLike.mem_coe, partRect_natAdd hk i, EuclideanGeometry.PlanarBox.mem_iff]
        refine ⟨⟨?_, ?_⟩, ⟨hy', hp.2.2⟩⟩
        · dsimp only [rectStrip, stripBound, Fin.val_castSucc, i]
          have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le ht0) (by norm_num : (0 : ℝ) ≤ 4 / 5)
          have hmul : ((Nat.floor t : ℕ) : ℝ) * (4 / 5) / (k : ℝ) ≤ p 0 - 1 / 10 := by
            rw [div_le_iff₀ hk_pos]; linarith
          linarith
        · dsimp only [rectStrip, stripBound, Fin.val_succ, Nat.cast_add, Nat.cast_one, i]
          have h1 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one t).le
            (by norm_num : (0 : ℝ) ≤ 4 / 5)
          have hmul : p 0 - 1 / 10 ≤ (((Nat.floor t : ℕ) : ℝ) + 1) * (4 / 5) / (k : ℝ) := by
            rw [le_div_iff₀ hk_pos]; linarith
          push_cast; linarith

private lemma volume_coord_eq_zero (c : Fin 2) (t : ℝ) :
    (volume : Measure R2) {p | p c = t} = 0 := by
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [← show euclidToProd ⁻¹' (({t} : Set ℝ) ×ˢ Set.univ) = {p | p 0 = t} by
        ext; simp [euclidToProd],
      measurePreserving_euclidToProd.measure_preimage
        ((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  · rw [← show euclidToProd ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({t} : Set ℝ)) = {p | p 1 = t} by
        ext; simp [euclidToProd],
      measurePreserving_euclidToProd.measure_preimage
        (MeasurableSet.univ.prod (measurableSet_singleton t)).nullMeasurableSet,
      Measure.prod_prod, Real.volume_singleton, mul_zero]

private def rectSeparated (A B : Rect) : Prop :=
  A.xMax ≤ B.xMin ∨ B.xMax ≤ A.xMin ∨ A.yMax ≤ B.yMin ∨ B.yMax ≤ A.yMin

private lemma rectSeparated.symm {A B : Rect} (h : rectSeparated A B) : rectSeparated B A :=
  h.elim (Or.inr ∘ Or.inl) fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inr)
    (Or.inr ∘ Or.inr ∘ Or.inl)

private lemma volume_inter_eq_zero_of_separated {A B : Rect} (hsep : rectSeparated A B) :
    (volume : Measure R2) ((A : Set _) ∩ (B : Set _)) = 0 := by
  have hx : ∀ {X Y : Rect}, X.xMax ≤ Y.xMin →
      (volume : Measure R2) ((X : Set _) ∩ (Y : Set _)) = 0 := fun hle ↦
    measure_mono_null (fun p hp ↦ by
      rw [Set.mem_inter_iff, SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff,
        SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff] at hp
      exact le_antisymm hp.1.1.2 (hle.trans hp.2.1.1)) (volume_coord_eq_zero 0 _)
  have hy : ∀ {X Y : Rect}, X.yMax ≤ Y.yMin →
      (volume : Measure R2) ((X : Set _) ∩ (Y : Set _)) = 0 := fun hle ↦
    measure_mono_null (fun p hp ↦ by
      rw [Set.mem_inter_iff, SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff,
        SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff] at hp
      exact le_antisymm hp.1.2.2 (hle.trans hp.2.2.1)) (volume_coord_eq_zero 1 _)
  rcases hsep with h | h | h | h
  · exact hx h
  · rw [Set.inter_comm]; exact hx h
  · exact hy h
  · rw [Set.inter_comm]; exact hy h

private lemma rectSeparated_five_strip {k : ℕ} (hk : 1 ≤ k) (a : Fin 5) (i : Fin k) :
    rectSeparated (partRect k hk (a.castAdd k)) (partRect k hk (Fin.natAdd 5 i)) := by
  rw [partRect_castAdd, partRect_natAdd]
  have hs0 := stripBound_mem_Icc hk i.castSucc; have hs1 := stripBound_mem_Icc hk i.succ
  rw [Set.mem_Icc] at hs0 hs1
  fin_cases a <;> simp only [rectSeparated, rectC1, rectC2, rectC3, rectC4, rectC5, rectStrip]
  · exact Or.inl (by linarith [hs0.1])
  · exact Or.inr (Or.inl (by linarith [hs1.2]))
  · exact Or.inr (Or.inr (Or.inl (by norm_num)))
  · exact Or.inl (by linarith [hs0.1])
  · exact Or.inr (Or.inl (by linarith [hs1.2]))

private lemma rectSeparated_partRect {k : ℕ} (hk : 1 ≤ k) {r₁ r₂ : Fin (5 + k)} (hr : r₁ ≠ r₂) :
    rectSeparated (partRect k hk r₁) (partRect k hk r₂) := by
  rcases Nat.lt_or_ge r₁.1 5 with h1 | h1 <;> rcases Nat.lt_or_ge r₂.1 5 with h2 | h2
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 5, r₁ = a.castAdd k := ⟨⟨r₁.1, h1⟩, Fin.ext rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin 5, r₂ = b.castAdd k := ⟨⟨r₂.1, h2⟩, Fin.ext rfl⟩
    have hab : a ≠ b := fun h ↦ hr (congrArg (fun x : Fin 5 ↦ x.castAdd k) h)
    rw [partRect_castAdd, partRect_castAdd]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      (dsimp only [rectSeparated, rectC1, rectC2, rectC3, rectC4, rectC5]; norm_num)
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 5, r₁ = a.castAdd k := ⟨⟨r₁.1, h1⟩, Fin.ext rfl⟩
    rw [show r₂ = Fin.natAdd 5 ⟨r₂.1 - 5, by omega⟩ from Fin.ext (by simp; omega)]
    exact rectSeparated_five_strip hk a _
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 5, r₂ = b.castAdd k := ⟨⟨r₂.1, h2⟩, Fin.ext rfl⟩
    rw [show r₁ = Fin.natAdd 5 ⟨r₁.1 - 5, by omega⟩ from Fin.ext (by simp; omega)]
    exact (rectSeparated_five_strip hk b _).symm
  · let i : Fin k := ⟨r₁.1 - 5, by omega⟩; let j : Fin k := ⟨r₂.1 - 5, by omega⟩
    have hij : i ≠ j := fun h ↦ hr (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [i, j] at hv; omega))
    rw [show r₁ = Fin.natAdd 5 i from Fin.ext (by simp [i]; omega),
      show r₂ = Fin.natAdd 5 j from Fin.ext (by simp [j]; omega), partRect_natAdd, partRect_natAdd]
    dsimp only [rectSeparated, rectStrip]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inl ((stripBound_strictMono hk).monotone (Fin.succ_le_castSucc_iff.mpr hlt))
    · exact absurd heq hij
    · exact Or.inr (Or.inl ((stripBound_strictMono hk).monotone (Fin.succ_le_castSucc_iff.mpr hgt)))

private lemma volume_inter_partRect_eq_zero {k : ℕ} (hk : 1 ≤ k) (r₁ r₂ : Fin (5 + k))
    (hr : r₁ ≠ r₂) :
    (volume : Measure R2) ((partRect k hk r₁ : Set R2) ∩ (partRect k hk r₂ : Set R2)) = 0 :=
  volume_inter_eq_zero_of_separated (rectSeparated_partRect hk hr)

end UnitSquarePartition

/-! ### 3. Deterministic six-block noncrossing tour construction -/

section SixBlockTour

private noncomputable def coordLinear (c : Fin 2) : R2 →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj c).toLinearMap

@[simp]
private lemma coordLinear_apply (c : Fin 2) (p : R2) : coordLinear c p = p c := rfl

private lemma segmentsNoncrossing_of_coord_lt {c : Fin 2} {u₁ v₁ u₂ v₂ : R2}
    (hu₁₂ : u₁ c < u₂ c) (hu₁v₂ : u₁ c < v₂ c) (hv₁u₂ : v₁ c < u₂ c) (hv₁₂ : v₁ c < v₂ c) :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ :=
  (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt (coordLinear c)
    (by simp only [coordLinear_apply, max_lt_iff, lt_min_iff]
        exact ⟨⟨hu₁₂, hv₁u₂⟩, ⟨hu₁v₂, hv₁₂⟩⟩)).2

private lemma segmentsNoncrossing_of_separated_interior {A B : Rect} (hsep : rectSeparated A B)
    {u₁ v₁ u₂ v₂ : R2} (hu₁ : u₁ ∈ A.interior) (hv₁ : v₁ ∈ A.interior)
    (hu₂ : u₂ ∈ B.interior) (hv₂ : v₂ ∈ B.interior) : SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  simp only [EuclideanGeometry.PlanarBox.mem_interior_iff, Set.mem_Ioo] at hu₁ hv₁ hu₂ hv₂
  rcases hsep with h | h | h | h
  · exact segmentsNoncrossing_of_coord_lt (c := 0) (by linarith [hu₁.1.2, hu₂.1.1, h])
      (by linarith [hu₁.1.2, hv₂.1.1, h]) (by linarith [hv₁.1.2, hu₂.1.1, h])
      (by linarith [hv₁.1.2, hv₂.1.1, h])
  · exact (segmentsNoncrossing_of_coord_lt (c := 0) (by linarith [hu₂.1.2, hu₁.1.1, h])
      (by linarith [hu₂.1.2, hv₁.1.1, h]) (by linarith [hv₂.1.2, hu₁.1.1, h])
      (by linarith [hv₂.1.2, hv₁.1.1, h])).symm
  · exact segmentsNoncrossing_of_coord_lt (c := 1) (by linarith [hu₁.2.2, hu₂.2.1, h])
      (by linarith [hu₁.2.2, hv₂.2.1, h]) (by linarith [hv₁.2.2, hu₂.2.1, h])
      (by linarith [hv₁.2.2, hv₂.2.1, h])
  · exact (segmentsNoncrossing_of_coord_lt (c := 1) (by linarith [hu₂.2.2, hu₁.2.1, h])
      (by linarith [hu₂.2.2, hv₁.2.1, h]) (by linarith [hv₂.2.2, hu₁.2.1, h])
      (by linarith [hv₂.2.2, hv₁.2.1, h])).symm

private lemma mem_diff_of_separated_interior {A B : Rect} (hsep : rectSeparated A B)
    {p : R2} (hp : p ∈ A.interior) : p ∈ (A : Set R2) \ (B : Set R2) := by
  refine ⟨A.interior_subset hp, fun hpB ↦ ?_⟩
  rw [EuclideanGeometry.PlanarBox.mem_interior_iff] at hp
  rw [SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff] at hpB
  rcases hsep with h | h | h | h <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2,
    hpB.1.1, hpB.1.2, hpB.2.1, hpB.2.2]

private lemma endpoint_not_mem_other_edge {c : ℕ} (hc : 2 ≤ c)
    (w : Fin c → R2) (hw_inj : Function.Injective w)
    (hw_nc : ∀ j₁ j₂ : Fin (c - 1), j₁ ≠ j₂ →
      SegmentsNoncrossing (w ⟨j₁.1, by omega⟩) (w ⟨j₁.1 + 1, by omega⟩)
        (w ⟨j₂.1, by omega⟩) (w ⟨j₂.1 + 1, by omega⟩)) (j : Fin (c - 1)) :
    (w ⟨0, by omega⟩ ∉ segment ℝ (w ⟨j.1, by omega⟩) (w ⟨j.1 + 1, by omega⟩) ∨ j.1 = 0) ∧
    (w ⟨c - 1, by omega⟩ ∉ segment ℝ (w ⟨j.1, by omega⟩) (w ⟨j.1 + 1, by omega⟩) ∨
      j.1 + 1 = c - 1) := by
  have hj_lt := j.2
  have hv : ∀ {a b : ℕ} (ha : a < c) (hb : b < c), w ⟨a, ha⟩ = w ⟨b, hb⟩ → a = b :=
    fun _ _ h ↦ Fin.mk.inj (hw_inj h)
  refine ⟨if hj0 : j.1 = 0 then Or.inr hj0 else Or.inl fun hmem ↦ ?_,
    if hje : j.1 + 1 = c - 1 then Or.inr hje else Or.inl fun hmem ↦ ?_⟩
  · have hnc := hw_nc ⟨0, by omega⟩ j (fun h ↦ hj0 (congrArg Fin.val h).symm)
    rw [EuclideanGeometry.segmentsNoncrossing_iff] at hnc
    have hpair := (hnc ⟨left_mem_segment ℝ _ _, hmem⟩).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    exact hpair.elim (fun h ↦ hj0 (hv _ _ h).symm) (fun h ↦ by have := hv _ _ h; omega)
  · have hnc := hw_nc j ⟨c - 2, by omega⟩
      (fun h ↦ hje (by have hval : j.1 = c - 2 := congrArg Fin.val h; omega))
    rw [EuclideanGeometry.segmentsNoncrossing_iff] at hnc
    have hright : w ⟨c - 1, by omega⟩ ∈
        segment ℝ (w ⟨c - 2, by omega⟩) (w ⟨c - 2 + 1, by omega⟩) := by
      rw [show (⟨c - 2 + 1, by omega⟩ : Fin c) = ⟨c - 1, by omega⟩ from Fin.ext (by simp; omega)]
      exact right_mem_segment ℝ _ _
    have hpair := (hnc ⟨hmem, hright⟩).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    exact hpair.elim (fun h ↦ by have := hv _ _ h; omega) (fun h ↦ hje (hv _ _ h).symm)

private noncomputable def rectOfBlock (b : Fin 6) : Rect :=
  match b.1 with
  | 0 => rectC4 | 1 => rectC6 | 2 => rectC5 | 3 => rectC2 | 4 => rectC3 | _ => rectC1

private def next6 (b : Fin 6) : Fin 6 := ⟨(b.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩

private def inEdgeOfBlock (b : Fin 6) : EuclideanGeometry.RectEdge :=
  match b.1 with
  | 0 => .bottom | 1 => .left | 2 => .left | 3 => .top | 4 => .right | _ => .right

private def outEdgeOfBlock (b : Fin 6) : EuclideanGeometry.RectEdge :=
  match b.1 with
  | 0 => .right | 1 => .right | 2 => .bottom | 3 => .left | 4 => .left | _ => .top

private noncomputable def rectHull (A B : Rect) : Rect :=
  ⟨min A.xMin B.xMin, max A.xMax B.xMax, min A.yMin B.yMin, max A.yMax B.yMax,
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le A.hx (le_max_left _ _)),
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le A.hy (le_max_left _ _))⟩

private lemma left_interior_subset_rectHull (A B : Rect) : A.interior ⊆ (rectHull A B).interior :=
  fun _ hp ↦ by
    rw [EuclideanGeometry.PlanarBox.mem_interior_iff] at hp ⊢; dsimp only [rectHull]
    exact ⟨⟨(min_le_left _ _).trans_lt hp.1.1, hp.1.2.trans_le (le_max_left _ _)⟩,
      ⟨(min_le_left _ _).trans_lt hp.2.1, hp.2.2.trans_le (le_max_left _ _)⟩⟩

private lemma right_interior_subset_rectHull (A B : Rect) : B.interior ⊆ (rectHull A B).interior :=
  fun _ hp ↦ by
    rw [EuclideanGeometry.PlanarBox.mem_interior_iff] at hp ⊢; dsimp only [rectHull]
    exact ⟨⟨(min_le_right _ _).trans_lt hp.1.1, hp.1.2.trans_le (le_max_right _ _)⟩,
      ⟨(min_le_right _ _).trans_lt hp.2.1, hp.2.2.trans_le (le_max_right _ _)⟩⟩

private lemma inEdge_ne_outEdge (b : Fin 6) : inEdgeOfBlock b ≠ outEdgeOfBlock b := by
  fin_cases b <;> decide

private lemma sharesFullEdge_next (b : Fin 6) :
    (rectOfBlock (next6 b)).SharesFullEdge (rectOfBlock b) (outEdgeOfBlock b) := by
  fin_cases b <;>
    simp [rectOfBlock, next6, outEdgeOfBlock, rectC1, rectC2, rectC3, rectC4, rectC5, rectC6]

private lemma sharesFullEdge_prev (b : Fin 6) :
    (rectOfBlock b).SharesFullEdge (rectOfBlock (next6 b)) (inEdgeOfBlock (next6 b)) := by
  fin_cases b <;>
    simp [rectOfBlock, next6, inEdgeOfBlock, rectC1, rectC2, rectC3, rectC4, rectC5, rectC6]

private lemma rectSeparated_rectOfBlock {b₁ b₂ : Fin 6} (h : b₁ ≠ b₂) :
    rectSeparated (rectOfBlock b₁) (rectOfBlock b₂) := by
  fin_cases b₁ <;> fin_cases b₂ <;> first | exact absurd rfl h |
    (dsimp only [rectSeparated, rectOfBlock, rectC1, rectC2, rectC3, rectC4, rectC5, rectC6]
     norm_num)

private lemma rectSeparated_bridgeBox_block {b₁ b₂ : Fin 6} (h1 : b₂ ≠ b₁) (h2 : b₂ ≠ next6 b₁) :
    rectSeparated (rectHull (rectOfBlock b₁) (rectOfBlock (next6 b₁))) (rectOfBlock b₂) := by
  fin_cases b₁ <;> fin_cases b₂ <;> first | exact absurd rfl h1 | exact absurd rfl h2 |
    (dsimp only [rectSeparated, rectHull, next6, rectOfBlock,
      rectC1, rectC2, rectC3, rectC4, rectC5, rectC6]; norm_num)

private lemma rectSeparated_bridgeBox_bridgeBox {b₁ b₂ : Fin 6}
    (h1 : b₁ ≠ b₂) (h2 : b₂ ≠ next6 b₁) (h3 : b₁ ≠ next6 b₂) :
    rectSeparated (rectHull (rectOfBlock b₁) (rectOfBlock (next6 b₁)))
      (rectHull (rectOfBlock b₂) (rectOfBlock (next6 b₂))) := by
  fin_cases b₁ <;> fin_cases b₂ <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
      (dsimp only [rectSeparated, rectHull, next6, rectOfBlock,
        rectC1, rectC2, rectC3, rectC4, rectC5, rectC6]; norm_num)

private def blockOfKappa (k : ℕ) (r : Fin (5 + k)) : Fin 6 :=
  if r.1 = 0 then 5 else if r.1 = 1 then 3 else if r.1 = 2 then 4
  else if r.1 = 3 then 0 else if r.1 = 4 then 2 else 1

private def blockFive : Fin 6 → Fin 5
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2 | _ => 0

private lemma blockOfKappa_eq_blockFive {k : ℕ} (r : Fin (5 + k)) {b : Fin 6} (hb : b ≠ 1) :
    blockOfKappa k r = b ↔ r = (blockFive b).castAdd k := by
  fin_cases b <;> simp only [blockOfKappa, blockFive]
  all_goals first | exact absurd rfl hb |
    (rcases Nat.lt_or_ge r.1 5 with hr | hr
     · generalize hr₀ : (⟨r.1, hr⟩ : Fin 5) = r₀
       rw [show r = r₀.castAdd k from Fin.ext (by rw [← hr₀]; rfl)]
       fin_cases r₀ <;> simp [Fin.ext_iff]
     · have hge : ¬ r.1 = 0 ∧ ¬ r.1 = 1 ∧ ¬ r.1 = 2 ∧ ¬ r.1 = 3 ∧ ¬ r.1 = 4 := by omega
       simp [hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2, Fin.ext_iff])

private lemma blockOfKappa_eq_one {k : ℕ} (r : Fin (5 + k)) :
    blockOfKappa k r = 1 ↔ 5 ≤ r.1 := by
  simp only [blockOfKappa]
  rcases Nat.lt_or_ge r.1 5 with hr | hr
  · generalize hr₀ : (⟨r.1, hr⟩ : Fin 5) = r₀
    rw [show r = r₀.castAdd k from Fin.ext (by rw [← hr₀]; rfl)]
    fin_cases r₀ <;> simp [Fin.ext_iff]
  · have hge : ¬ r.1 = 0 ∧ ¬ r.1 = 1 ∧ ¬ r.1 = 2 ∧ ¬ r.1 = 3 ∧ ¬ r.1 = 4 := by omega
    simp [hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2, hr]

private lemma rectOfBlock_eq_five {k : ℕ} (hk : 1 ≤ k) {b : Fin 6} (hb : b ≠ 1) :
    rectOfBlock b = partRect k hk ((blockFive b).castAdd k) := by
  fin_cases b <;> first | exact absurd rfl hb | (rw [partRect_castAdd]; rfl)

private lemma partRect_interior_subset_block {k : ℕ} (hk : 1 ≤ k) (r : Fin (5 + k)) :
    (partRect k hk r).interior ⊆ (rectOfBlock (blockOfKappa k r)).interior := by
  rcases Nat.lt_or_ge r.1 5 with hr | hr
  · generalize hr₀ : (⟨r.1, hr⟩ : Fin 5) = r₀
    rw [show r = r₀.castAdd k from Fin.ext (by rw [← hr₀]; rfl)]
    fin_cases r₀ <;> simp [partRect_castAdd, blockOfKappa, rectOfBlock]
  · let i : Fin k := ⟨r.1 - 5, by omega⟩
    rw [show r = Fin.natAdd 5 i from Fin.ext (by simp [i]; omega), partRect_natAdd,
      (blockOfKappa_eq_one (Fin.natAdd 5 i)).mpr (by simp [Fin.val_natAdd])]
    intro p hp; rw [EuclideanGeometry.PlanarBox.mem_interior_iff] at hp ⊢
    have h0 := stripBound_mem_Icc hk i.castSucc; have h1 := stripBound_mem_Icc hk i.succ
    dsimp only [rectStrip, rectOfBlock, rectC6] at hp ⊢
    exact ⟨⟨h0.1.trans_lt hp.1.1, hp.1.2.trans_le h1.2⟩, hp.2⟩

private noncomputable def cellFinset {n m : ℕ} (κ : Fin n → Fin m) (r : Fin m) : Finset (Fin n) :=
  by classical exact Finset.univ.filter (fun j ↦ κ j = r)

private noncomputable def blockFinset {n k : ℕ} (κ : Fin n → Fin (5 + k)) (b : Fin 6) :
    Finset (Fin n) := by classical exact Finset.univ.filter (fun j ↦ blockOfKappa k (κ j) = b)

private noncomputable def cellOrderEquiv {n m : ℕ} (κ : Fin n → Fin m) (r : Fin m) :
    Fin (cellFinset κ r).card ≃ {j : Fin n // κ j = r} :=
  ((cellFinset κ r).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun j ↦ by simp [cellFinset])

private noncomputable def blockOrderEquiv {n k : ℕ} (κ : Fin n → Fin (5 + k)) (b : Fin 6) :
    Fin (blockFinset κ b).card ≃ {j : Fin n // blockOfKappa k (κ j) = b} :=
  ((blockFinset κ b).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun j ↦ by simp [blockFinset])

private noncomputable def stripPairSum {n k : ℕ} (κ : Fin n → Fin (5 + k))
    (x : Fin n → R2) : ℝ :=
  ∑ i : Fin k, if h : 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card then
    let emb := (cellFinset κ (Fin.natAdd 5 i)).orderEmbOfFin rfl
    |x (emb ⟨0, by omega⟩) 1 - x (emb ⟨1, by omega⟩) 1| else 0

private lemma stripPairSum_nonneg {n k : ℕ} (κ : Fin n → Fin (5 + k)) (x : Fin n → R2) :
    0 ≤ stripPairSum κ x := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

private lemma abs_coord1_sub_le_dist (p q : R2) : |p 1 - q 1| ≤ dist p q := by
  rw [← Real.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

private noncomputable def goodKappaSet (n k : ℕ) : Finset (Fin n → Fin (5 + k)) := by
  classical exact Finset.univ.filter fun κ ↦ ∀ r : Fin 5, 31 ≤ (cellFinset κ (r.castAdd k)).card

private def goodNicePred {n k : ℕ} (hk : 1 ≤ k) (κ : Fin n → Fin (5 + k)) (x : Fin n → R2) : Prop :=
  ∀ r : Fin 5, (partRect k hk (r.castAdd k)).IsNice
    (fun i : Fin (cellFinset κ (r.castAdd k)).card ↦ x (cellOrderEquiv κ (r.castAdd k) i).1)

private lemma isNice_of_equiv_pts {m₁ m₂ : ℕ} {R : Rect} {z₁ : Fin m₁ → R2} {z₂ : Fin m₂ → R2}
    (e : Fin m₁ ≃ Fin m₂) (he : ∀ i, z₂ (e i) = z₁ i) (hz : R.IsNice z₁) : R.IsNice z₂ := by
  obtain ⟨idx, hinj, hmin⟩ := hz
  refine ⟨e ∘ idx, e.injective.comp hinj, fun edge j hje ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  simp only [Function.comp_apply, he]; exact hmin edge i (fun h ↦ hje (congrArg e h))

private lemma exists_five_block_ordering {m : ℕ} (hm : 2 ≤ m)
    {B : Rect} {eIn eOut : EuclideanGeometry.RectEdge} (he : eIn ≠ eOut) (z : Fin m → R2)
    (hz_inj : Function.Injective z)
    (hz_col : ∀ u v w : Fin m, u ≠ v → u ≠ w → v ≠ w → ¬ Collinear ℝ ({z u, z v, z w} : Set R2))
    (hz_nice : B.IsNice z) :
    ∃ π : Equiv.Perm (Fin m),
      (∀ j : Fin m, Metric.infDist (z (π ⟨0, by omega⟩)) (B.edgeSet eIn) ≤
        Metric.infDist (z j) (B.edgeSet eIn)) ∧
      (∀ j : Fin m, Metric.infDist (z (π ⟨m - 1, by omega⟩)) (B.edgeSet eOut) ≤
        Metric.infDist (z j) (B.edgeSet eOut)) ∧
      (∀ j₁ j₂ : Fin (m - 1), j₁ ≠ j₂ →
        SegmentsNoncrossing (z (π ⟨j₁.1, by omega⟩)) (z (π ⟨j₁.1 + 1, by omega⟩))
          (z (π ⟨j₂.1, by omega⟩)) (z (π ⟨j₂.1 + 1, by omega⟩))) := by
  obtain ⟨idx, hidx_inj, hidx_min⟩ := hz_nice
  let fc : Fin ((m - 2) + 2) ≃ Fin m := finCongr (by omega)
  let w : Fin ((m - 2) + 2) → R2 := z ∘ fc
  have hw_inj : Function.Injective w := hz_inj.comp fc.injective
  have hw_col : ∀ i j k : Fin ((m - 2) + 2), i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({w i, w j, w k} : Set R2) :=
    fun i j k h1 h2 h3 ↦ hz_col (fc i) (fc j) (fc k)
      (fc.injective.ne h1) (fc.injective.ne h2) (fc.injective.ne h3)
  obtain ⟨σ, hσ0, hσlast, hσnc⟩ := EuclideanGeometry.exists_isNoncrossingPath hw_inj hw_col
    (fc.symm.injective.ne (hidx_inj.ne he))
  let π : Equiv.Perm (Fin m) := fc.symm.trans (σ.trans fc)
  have hπ0 : π ⟨0, by omega⟩ = idx eIn := by
    change fc (σ (fc.symm ⟨0, by omega⟩)) = idx eIn
    rw [show fc.symm ⟨0, by omega⟩ = 0 from Fin.ext rfl, hσ0]; exact fc.apply_symm_apply _
  have hπlast : π ⟨m - 1, by omega⟩ = idx eOut := by
    change fc (σ (fc.symm ⟨m - 1, by omega⟩)) = idx eOut
    rw [show fc.symm ⟨m - 1, by omega⟩ = Fin.last ((m - 2) + 1) from by ext; simp [fc]; omega,
      hσlast]; exact fc.apply_symm_apply _
  refine ⟨π, fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · rw [hπ0]; exact if hji : j = idx eIn then by rw [hji] else (hidx_min eIn j hji).le
  · rw [hπlast]; exact if hji : j = idx eOut then by rw [hji] else (hidx_min eOut j hji).le
  · let e₁ : Fin ((m - 2) + 1) := ⟨j₁.1, by omega⟩; let e₂ : Fin ((m - 2) + 1) := ⟨j₂.1, by omega⟩
    have hfc : ∀ (a : ℕ) (ha : a < m) (b : Fin ((m - 2) + 2)),
        b.1 = a → z (π ⟨a, ha⟩) = w (σ b) := fun a ha b hb ↦ by
      dsimp only [π, w, Function.comp_apply]; congr 1
      exact congrArg (fun t ↦ fc (σ t)) (Fin.ext (by dsimp only [fc]; simp [hb]))
    rw [hfc j₁.1 (by omega) e₁.castSucc rfl, hfc (j₁.1 + 1) (by omega) e₁.succ rfl,
      hfc j₂.1 (by omega) e₂.castSucc rfl, hfc (j₂.1 + 1) (by omega) e₂.succ rfl]
    exact hσnc.2 e₁ e₂ (fun h ↦ hj (Fin.ext (congrArg (Fin.val : Fin ((m - 2) + 1) → ℕ) h)))

private lemma stripPairSum_le_worstXOptLength {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {κ : Fin n → Fin (5 + k)} (hκ : κ ∈ goodKappaSet n k) {x : Fin n → R2}
    (hx_int : ∀ j : Fin n, x j ∈ (partRect k hk (κ j)).interior)
    (hx_inj : Function.Injective x)
    (hx_col : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → ¬ Collinear ℝ ({x u, x v, x w} : Set R2))
    (hx_strip : ∀ j : Fin n, ∀ s : Fin (k + 1), x j 0 ≠ stripBound k s)
    (hx_nice : goodNicePred hk κ x) : stripPairSum κ x ≤ worstXOptLength x := by
  classical
  by_cases hc1 : (blockFinset κ 1).card = 0
  · have hzero : stripPairSum κ x = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hsub : cellFinset κ (Fin.natAdd 5 i) ⊆ blockFinset κ 1 := fun j hj ↦ by
        simp only [cellFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [blockFinset, blockOfKappa_eq_one, hj, Fin.val_natAdd]
      have hle := (Finset.card_le_card hsub).trans_eq hc1; split_ifs with h2 <;> [omega; rfl]
    rw [hzero]; exact worstXOptLength_nonneg x
  · have hcard1_pos : 1 ≤ (blockFinset κ 1).card := Nat.pos_of_ne_zero hc1
    have hκ_five : ∀ r : Fin 5, 31 ≤ (cellFinset κ (r.castAdd k)).card :=
      (Finset.mem_filter.mp hκ).2
    let c : Fin 6 → ℕ := fun b ↦ (blockFinset κ b).card
    have hcb_ge : ∀ (b : Fin 6), b ≠ 1 → 2 ≤ c b := fun b hb1 ↦ by
      have hsub : cellFinset κ ((blockFive b).castAdd k) ⊆ blockFinset κ b := fun j hj ↦ by
        simp only [cellFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [blockFinset, blockOfKappa_eq_blockFive _ hb1, hj]
      exact le_trans (by have := hκ_five (blockFive b); omega) (Finset.card_le_card hsub)
    have hc_pos : ∀ b : Fin 6, 1 ≤ c b := fun b ↦
      if hb : b = 1 then hb ▸ hcard1_pos else by have := hcb_ge b hb; omega
    let e_base : (Σ b : Fin 6, Fin (c b)) ≃ Fin n :=
      (Equiv.sigmaCongrRight fun b ↦ blockOrderEquiv κ b).trans
        (Equiv.sigmaFiberEquiv fun j ↦ blockOfKappa k (κ j))
    have he_int : ∀ (b : Fin 6) (i : Fin (c b)), x (e_base ⟨b, i⟩) ∈ (rectOfBlock b).interior :=
      fun b i ↦ by
        have hsub := partRect_interior_subset_block hk (κ (e_base ⟨b, i⟩))
        have hblk : blockOfKappa k (κ (e_base ⟨b, i⟩)) = b := (blockOrderEquiv κ b i).2
        rw [hblk] at hsub; exact hsub (hx_int _)
    let M : ℕ := c 1 - 1
    let fc1 : Fin (M + 1) ≃ Fin (c 1) := finCongr (by dsimp only [M]; have := hc_pos 1; omega)
    let z1 : Fin (M + 1) → R2 := fun i ↦ x (e_base ⟨1, fc1 i⟩)
    have hz1_inj : Function.Injective z1 := fun i j h ↦ fc1.injective
      (Fin.ext (Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (e_base.injective (hx_inj h))).2)))
    have hz1_col : ∀ u v w : Fin (M + 1), u ≠ v → u ≠ w → v ≠ w →
        ¬ Collinear ℝ ({z1 u, z1 v, z1 w} : Set R2) :=
      fun u v w h1 h2 h3 ↦ hx_col _ _ _ (fun h ↦ h1 (hz1_inj (congrArg x h)))
        (fun h ↦ h2 (hz1_inj (congrArg x h))) (fun h ↦ h3 (hz1_inj (congrArg x h)))
    have hz1_int : ∀ u, z1 u ∈ rectC6.interior := fun u ↦ he_int 1 (fc1 u)
    obtain ⟨σ1, hσ1_min, hσ1_max, hσ1_nc, hσ1_strip, _⟩ :=
      EuclideanGeometry.exists_ordered_strips_block_path rectC6 (stripBound k)
        (stripBound_zero k) (stripBound_last hk) (stripBound_strictMono hk)
        z1 hz1_inj hz1_col hz1_int (fun u s ↦ hx_strip _ s)
    have hfive_ord : ∀ (b : Fin 6), b ≠ 1 → ∃ π : Equiv.Perm (Fin (c b)),
        (∀ j : Fin (c b), Metric.infDist (x (e_base ⟨b, π ⟨0, hc_pos b⟩⟩))
            ((rectOfBlock b).edgeSet (inEdgeOfBlock b)) ≤
          Metric.infDist (x (e_base ⟨b, j⟩)) ((rectOfBlock b).edgeSet (inEdgeOfBlock b))) ∧
        (∀ j : Fin (c b), Metric.infDist (x (e_base ⟨b, π ⟨c b - 1, by have := hc_pos b; omega⟩⟩))
            ((rectOfBlock b).edgeSet (outEdgeOfBlock b)) ≤
          Metric.infDist (x (e_base ⟨b, j⟩)) ((rectOfBlock b).edgeSet (outEdgeOfBlock b))) ∧
        (∀ j₁ j₂ : Fin (c b - 1), j₁ ≠ j₂ → SegmentsNoncrossing
          (x (e_base ⟨b, π ⟨j₁.1, by omega⟩⟩)) (x (e_base ⟨b, π ⟨j₁.1 + 1, by omega⟩⟩))
          (x (e_base ⟨b, π ⟨j₂.1, by omega⟩⟩)) (x (e_base ⟨b, π ⟨j₂.1 + 1, by omega⟩⟩))) := by
      intro b hb1; let zb : Fin (c b) → R2 := fun i ↦ x (e_base ⟨b, i⟩)
      have hzb_inj : Function.Injective zb := fun i j h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp (e_base.injective (hx_inj h))).2
      have hnice_b : (rectOfBlock b).IsNice zb := by
        rw [rectOfBlock_eq_five hk hb1]
        let eqIdx : Fin (cellFinset κ ((blockFive b).castAdd k)).card ≃ Fin (c b) :=
          (cellOrderEquiv κ ((blockFive b).castAdd k)).trans
            ((Equiv.subtypeEquivRight fun j ↦
              (blockOfKappa_eq_blockFive (κ j) hb1).symm).trans (blockOrderEquiv κ b).symm)
        refine isNice_of_equiv_pts eqIdx (fun i ↦ ?_) (hx_nice (blockFive b))
        change x (e_base ⟨b, eqIdx i⟩) = x (cellOrderEquiv κ ((blockFive b).castAdd k) i).1
        congr 1; dsimp only [e_base, eqIdx]; simp [Equiv.sigmaFiberEquiv, blockOrderEquiv]
      exact exists_five_block_ordering (hcb_ge b hb1) (inEdge_ne_outEdge b) zb hzb_inj
        (fun u v w h1 h2 h3 ↦ hx_col _ _ _ (fun h ↦ h1 (hzb_inj (congrArg x h)))
          (fun h ↦ h2 (hzb_inj (congrArg x h))) (fun h ↦ h3 (hzb_inj (congrArg x h)))) hnice_b
    let π1 : Equiv.Perm (Fin (c 1)) := fc1.symm.trans (σ1.trans fc1)
    let π : ∀ b : Fin 6, Equiv.Perm (Fin (c b)) := fun b ↦
      if hb : b = 1 then hb ▸ π1 else Classical.choose (hfive_ord b hb)
    let e : (Σ b : Fin 6, Fin (c b)) ≃ Fin n := (Equiv.sigmaCongrRight π).trans e_base
    have hπ1_eq : π 1 = π1 := by simp [π]
    have he_one : ∀ (a : ℕ) (ha : a < c 1) (u : Fin (M + 1)),
        u.1 = a → x (e ⟨1, ⟨a, ha⟩⟩) = z1 (σ1 u) := fun a ha u hu ↦ by
      have hsym : fc1.symm ⟨a, ha⟩ = u :=
        fc1.symm_apply_eq.mpr (Fin.ext (by simp only [fc1]; exact hu.symm))
      change x (e_base ⟨1, π 1 ⟨a, ha⟩⟩) = z1 (σ1 u); rw [hπ1_eq]; dsimp only [π1, z1]
      rw [Equiv.trans_apply, Equiv.trans_apply, hsym, Equiv.trans_apply]; rfl
    have he_five : ∀ {b : Fin 6} (hb : b ≠ 1) (i : Fin (c b)),
        x (e ⟨b, i⟩) = x (e_base ⟨b, Classical.choose (hfive_ord b hb) i⟩) := fun {b} hb i ↦ by
      change x (e_base ⟨b, π b i⟩) = _
      rw [show π b = Classical.choose (hfive_ord b hb) from dite_eq_right fun h ↦ absurd h hb]
    have hmin_in : ∀ (b : Fin 6) (j : Fin (c b)),
        Metric.infDist (x (e ⟨b, ⟨0, hc_pos b⟩⟩)) ((rectOfBlock b).edgeSet (inEdgeOfBlock b)) ≤
        Metric.infDist (x (e ⟨b, j⟩)) ((rectOfBlock b).edgeSet (inEdgeOfBlock b)) := fun b j ↦ by
      by_cases hb : b = 1
      · subst hb; rw [he_one 0 (hc_pos 1) 0 rfl, he_one j.1 j.2 (fc1.symm j) rfl,
          (rectOfBlock 1).infDist_edgeSet ((rectOfBlock 1).interior_subset (hz1_int (σ1 0))) _,
          (rectOfBlock 1).infDist_edgeSet
            ((rectOfBlock 1).interior_subset (hz1_int (σ1 (fc1.symm j)))) _]
        simp only [rectOfBlock, inEdgeOfBlock, Fin.val_one]; linarith [hσ1_min (σ1 (fc1.symm j))]
      · rw [he_five hb, he_five hb]
        exact (Classical.choose_spec (hfive_ord b hb)).1 (Classical.choose (hfive_ord b hb) j)
    have hmin_out : ∀ (b : Fin 6) (j : Fin (c b)),
        Metric.infDist (x (e ⟨b, ⟨c b - 1, by have := hc_pos b; omega⟩⟩))
          ((rectOfBlock b).edgeSet (outEdgeOfBlock b)) ≤
        Metric.infDist (x (e ⟨b, j⟩)) ((rectOfBlock b).edgeSet (outEdgeOfBlock b)) := fun b j ↦ by
      by_cases hb : b = 1
      · subst hb; rw [he_one (c 1 - 1) (by have := hc_pos 1; omega) (Fin.last M) rfl,
          he_one j.1 j.2 (fc1.symm j) rfl,
          (rectOfBlock 1).infDist_edgeSet
            ((rectOfBlock 1).interior_subset (hz1_int (σ1 (Fin.last M)))) _,
          (rectOfBlock 1).infDist_edgeSet
            ((rectOfBlock 1).interior_subset (hz1_int (σ1 (fc1.symm j)))) _]
        simp only [rectOfBlock, outEdgeOfBlock, Fin.val_one]; linarith [hσ1_max (σ1 (fc1.symm j))]
      · rw [he_five hb, he_five hb]
        exact (Classical.choose_spec (hfive_ord b hb)).2.1 (Classical.choose (hfive_ord b hb) j)
    have hintra : ∀ (r : Fin 6) (j₁ j₂ : Fin (c r - 1)), j₁ ≠ j₂ → SegmentsNoncrossing
        (x (e ⟨r, ⟨j₁.1, by omega⟩⟩)) (x (e ⟨r, ⟨j₁.1 + 1, by omega⟩⟩))
        (x (e ⟨r, ⟨j₂.1, by omega⟩⟩)) (x (e ⟨r, ⟨j₂.1 + 1, by omega⟩⟩)) := fun r j₁ j₂ hj ↦ by
      by_cases hr : r = 1
      · subst hr; let e₁ : Fin M := ⟨j₁.1, by dsimp only [M]; omega⟩
        let e₂ : Fin M := ⟨j₂.1, by dsimp only [M]; omega⟩
        rw [he_one j₁.1 (by omega) e₁.castSucc rfl, he_one (j₁.1 + 1) (by omega) e₁.succ rfl,
          he_one j₂.1 (by omega) e₂.castSucc rfl, he_one (j₂.1 + 1) (by omega) e₂.succ rfl]
        exact hσ1_nc.2 e₁ e₂ (fun h ↦ hj (Fin.ext (congrArg Fin.val h)))
      · rw [he_five hr, he_five hr, he_five hr, he_five hr]
        exact (Classical.choose_spec (hfive_ord r hr)).2.2 j₁ j₂ hj
    have he_int' : ∀ (b : Fin 6) (i : Fin (c b)), x (e ⟨b, i⟩) ∈ (rectOfBlock b).interior :=
      fun b i ↦ he_int b (π b i)
    have hinter : ∀ (r₁ r₂ : Fin 6), r₁ ≠ r₂ → ∀ (j₁ : Fin (c r₁ - 1)) (j₂ : Fin (c r₂ - 1)),
        SegmentsNoncrossing (x (e ⟨r₁, ⟨j₁.1, by omega⟩⟩)) (x (e ⟨r₁, ⟨j₁.1 + 1, by omega⟩⟩))
          (x (e ⟨r₂, ⟨j₂.1, by omega⟩⟩)) (x (e ⟨r₂, ⟨j₂.1 + 1, by omega⟩⟩)) :=
      fun r₁ r₂ hr j₁ j₂ ↦ segmentsNoncrossing_of_separated_interior (rectSeparated_rectOfBlock hr)
        (he_int' r₁ _) (he_int' r₁ _) (he_int' r₂ _) (he_int' r₂ _)
    have hbridge_intra : ∀ (r₁ r₂ : Fin 6) (j₂ : Fin (c r₂ - 1)), SegmentsNoncrossing
        (x (e ⟨r₁, ⟨c r₁ - 1, by have := hc_pos r₁; omega⟩⟩))
        (x (e ⟨next6 r₁, ⟨0, hc_pos (next6 r₁)⟩⟩))
        (x (e ⟨r₂, ⟨j₂.1, by omega⟩⟩)) (x (e ⟨r₂, ⟨j₂.1 + 1, by omega⟩⟩)) := by
      intro r₁ r₂ j₂
      have hend_of : ∀ (r : Fin 6) (j : Fin (c r - 1)),
          (x (e ⟨r, ⟨0, hc_pos r⟩⟩) ∉
            segment ℝ (x (e ⟨r, ⟨j.1, by omega⟩⟩)) (x (e ⟨r, ⟨j.1 + 1, by omega⟩⟩)) ∨ j.1 = 0) ∧
          (x (e ⟨r, ⟨c r - 1, by have := hc_pos r; omega⟩⟩) ∉
            segment ℝ (x (e ⟨r, ⟨j.1, by omega⟩⟩)) (x (e ⟨r, ⟨j.1 + 1, by omega⟩⟩)) ∨
              j.1 + 1 = c r - 1) := fun r j ↦ endpoint_not_mem_other_edge (by have := j.2; omega)
        (fun i : Fin (c r) ↦ x (e ⟨r, i⟩))
        (fun a b h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (e.injective (hx_inj h))).2) (hintra r) j
      by_cases h1 : r₁ = r₂
      · subst h1; have hcr1 := hc_pos r₁
        exact ((rectOfBlock r₁).segmentsNoncrossing_bridge_interior_segment
          (sharesFullEdge_next r₁) (mem_diff_of_separated_interior
            (rectSeparated_rectOfBlock (by fin_cases r₁ <;> decide)) (he_int' _ _))
          (he_int' _ _) (he_int' _ _) (he_int' _ _) (hmin_out r₁ _) (hmin_out r₁ _)
          ((hend_of r₁ j₂).2.elim Or.inl fun h ↦ Or.inr (Or.inr
            (congrArg (fun i : Fin (c r₁) ↦ x (e ⟨r₁, i⟩)) (Fin.ext h.symm))))).swap_left
      · by_cases h2 : r₂ = next6 r₁
        · subst h2
          exact (rectOfBlock (next6 r₁)).segmentsNoncrossing_bridge_interior_segment
            (sharesFullEdge_prev r₁) (mem_diff_of_separated_interior
              (rectSeparated_rectOfBlock (by fin_cases r₁ <;> decide)) (he_int' _ _))
            (he_int' _ _) (he_int' _ _) (he_int' _ _) (hmin_in (next6 r₁) _) (hmin_in (next6 r₁) _)
            ((hend_of (next6 r₁) j₂).1.elim Or.inl fun h ↦ Or.inr (Or.inl
              (congrArg (fun i : Fin (c (next6 r₁)) ↦ x (e ⟨next6 r₁, i⟩)) (Fin.ext h.symm))))
        · exact segmentsNoncrossing_of_separated_interior
            (rectSeparated_bridgeBox_block (Ne.symm h1) h2)
            (left_interior_subset_rectHull _ _ (he_int' _ _))
            (right_interior_subset_rectHull _ _ (he_int' _ _)) (he_int' _ _) (he_int' _ _)
    have hbridge_bridge : ∀ (r₁ r₂ : Fin 6), r₁ ≠ r₂ → SegmentsNoncrossing
        (x (e ⟨r₁, ⟨c r₁ - 1, by have := hc_pos r₁; omega⟩⟩))
        (x (e ⟨next6 r₁, ⟨0, hc_pos (next6 r₁)⟩⟩))
        (x (e ⟨r₂, ⟨c r₂ - 1, by have := hc_pos r₂; omega⟩⟩))
        (x (e ⟨next6 r₂, ⟨0, hc_pos (next6 r₂)⟩⟩)) := by
      have hadj : ∀ (r : Fin 6), SegmentsNoncrossing
          (x (e ⟨r, ⟨c r - 1, by have := hc_pos r; omega⟩⟩))
          (x (e ⟨next6 r, ⟨0, hc_pos (next6 r)⟩⟩))
          (x (e ⟨next6 r, ⟨c (next6 r) - 1, by have := hc_pos (next6 r); omega⟩⟩))
          (x (e ⟨next6 (next6 r), ⟨0, hc_pos (next6 (next6 r))⟩⟩)) := by
        intro r; by_cases hc2 : 2 ≤ c (next6 r)
        · have hne_pts : x (e ⟨next6 r, ⟨0, hc_pos (next6 r)⟩⟩) ≠
              x (e ⟨next6 r, ⟨c (next6 r) - 1, by have := hc_pos (next6 r); omega⟩⟩) :=
            hx_inj.ne (e.injective.ne (fun h ↦ by
              have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
              dsimp only at hv; omega))
          exact ((rectOfBlock (next6 r)).segmentsNoncrossing_bridges
            (inEdge_ne_outEdge (next6 r)) (sharesFullEdge_prev r) (sharesFullEdge_next (next6 r))
            (mem_diff_of_separated_interior (rectSeparated_rectOfBlock (by fin_cases r <;> decide))
              (he_int' _ _))
            (mem_diff_of_separated_interior (rectSeparated_rectOfBlock (by fin_cases r <;> decide))
              (he_int' _ _)) (he_int' _ _) (he_int' _ _) hne_pts
            (hmin_in (next6 r) _) (hmin_out (next6 r) _)).2.swap_right
        · have hnext1 : next6 r = 1 := by_contra fun hne ↦ hc2 (hcb_ge (next6 r) hne)
          have hr0 : r = 0 := by fin_cases r <;> simp [next6] at hnext1 ⊢
          subst hr0; have hc1_eq : c (next6 0) = 1 := by have := hc_pos (next6 0); omega
          rw [show (⟨c (next6 0) - 1, by have := hc_pos (next6 0); omega⟩ : Fin (c (next6 0))) =
            ⟨0, hc_pos (next6 0)⟩ from Fin.ext (by omega)]
          have hv0 := he_int' 0 ⟨c 0 - 1, by have := hc_pos 0; omega⟩
          have hp := he_int' (next6 0) ⟨0, hc_pos (next6 0)⟩
          have hv2 := he_int' (next6 (next6 0)) ⟨0, hc_pos (next6 (next6 0))⟩
          simp only [EuclideanGeometry.PlanarBox.mem_interior_iff, Set.mem_Ioo,
            next6, Fin.val_zero, rectOfBlock, rectC4, rectC6, rectC5] at hv0 hp hv2
          exact ((EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt_shared
            (coordLinear 0)
            (by simp only [coordLinear_apply, next6, Fin.val_zero]; linarith [hv0.1.2, hp.1.1])
            (by simp only [coordLinear_apply, next6, Fin.val_zero]
                linarith [hp.1.2, hv2.1.1])).2).swap_left
      intro r₁ r₂ hr; by_cases h12 : r₂ = next6 r₁
      · subst h12; exact hadj r₁
      · by_cases h21 : r₁ = next6 r₂
        · subst h21; exact (hadj r₂).symm
        · exact segmentsNoncrossing_of_separated_interior
            (rectSeparated_bridgeBox_bridgeBox hr h12 h21)
            (left_interior_subset_rectHull _ _ (he_int' _ _))
            (right_interior_subset_rectHull _ _ (he_int' _ _))
            (left_interior_subset_rectHull _ _ (he_int' _ _))
            (right_interior_subset_rectHull _ _ (he_int' _ _))
    obtain ⟨τ, hτ_nc, _⟩ := EuclideanGeometry.isNoncrossingTour_of_block_equiv
      hn (by omega : 1 ≤ 6) x hx_inj c hc_pos e hintra hinter hbridge_intra hbridge_bridge
    have hpath1_le_tour : EuclideanGeometry.pathLength z1 σ1 ≤
        ProbabilityTheory.cycleTourLength x τ := by
      have hsub_sum := Finset.single_le_sum (f := fun r : Fin 6 ↦ ∑ j : Fin (c r - 1),
          dist (x (e ⟨r, ⟨j.1, by omega⟩⟩)) (x (e ⟨r, ⟨j.1 + 1, by omega⟩⟩)))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.mem_univ 1)
      have hbridge_nn : 0 ≤ ∑ r : Fin 6, dist (x (e ⟨r, ⟨c r - 1, by have := hc_pos r; omega⟩⟩))
          (x (e ⟨⟨(r.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩,
            ⟨0, by have := hc_pos ⟨(r.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩; omega⟩⟩)) :=
        Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      have hpath_eq : EuclideanGeometry.pathLength z1 σ1 = ∑ j : Fin (c 1 - 1),
          dist (x (e ⟨1, ⟨j.1, by omega⟩⟩)) (x (e ⟨1, ⟨j.1 + 1, by omega⟩⟩)) := by
        rw [EuclideanGeometry.pathLength_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [he_one j.1 (by dsimp only [M] at j; omega) j.castSucc rfl,
          he_one (j.1 + 1) (by dsimp only [M] at j; omega) j.succ rfl]
      linarith
    have hstrip_le_path : stripPairSum κ x ≤ EuclideanGeometry.pathLength z1 σ1 := by
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
        (EuclideanGeometry.sum_stripPathLength_le_pathLength z1 σ1 (stripBound_strictMono hk))
      split_ifs with h2
      · let emb := (cellFinset κ (Fin.natAdd 5 i)).orderEmbOfFin rfl
        have hto_u : ∀ m : Fin (cellFinset κ (Fin.natAdd 5 i)).card,
            ∃ u : Fin (M + 1), z1 u = x (emb m) ∧
              z1 u 0 ∈ Set.Ioo (stripBound k i.castSucc) (stripBound k i.succ) := by
          intro m; have hκm : κ (emb m) = Fin.natAdd 5 i :=
            (Finset.mem_filter.mp ((cellFinset κ (Fin.natAdd 5 i)).orderEmbOfFin_mem rfl m)).2
          have hblkm : blockOfKappa k (κ (emb m)) = 1 :=
            (blockOfKappa_eq_one (κ (emb m))).mpr (by simp [hκm, Fin.val_natAdd])
          let u : Fin (M + 1) := fc1.symm ((blockOrderEquiv κ 1).symm ⟨emb m, hblkm⟩)
          have hzu : z1 u = x (emb m) := by
            dsimp only [z1, u]; rw [fc1.apply_symm_apply]; congr 1
            dsimp only [e_base]; simp [Equiv.sigmaFiberEquiv, blockOrderEquiv]
          have hmem_int := hx_int (emb m)
          rw [hκm, partRect_natAdd hk i, EuclideanGeometry.PlanarBox.mem_interior_iff]
            at hmem_int
          exact ⟨u, hzu, hzu ▸ hmem_int.1⟩
        obtain ⟨u0, hzu0, hu0⟩ := hto_u ⟨0, by omega⟩; obtain ⟨u1, hzu1, hu1⟩ := hto_u ⟨1, by omega⟩
        exact (abs_coord1_sub_le_dist _ _).trans
          ((by rw [hzu0, hzu1] : dist (x (emb ⟨0, by omega⟩)) (x (emb ⟨1, by omega⟩)) =
            dist (z1 u0) (z1 u1)).trans_le (hσ1_strip i u0 u1 hu0 hu1))
      · exact EuclideanGeometry.stripPathLength_nonneg z1 σ1 (stripBound k) i
    exact hstrip_le_path.trans (hpath1_le_tour.trans (cycleTourLength_le_worstXOptLength hτ_nc))

end SixBlockTour

/-! ### 4. Average-case $\Omega(\sqrt{n})$ X-opt approximation ratio lower bound -/

section AverageCaseBound

private lemma dist_le_optimalTourLength {n : ℕ} (hn : 3 ≤ n) (x : Fin n → R2) :
    dist (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) ≤ optimalTourLength x := by
  rw [optimalTourLength_def]
  obtain ⟨σ, hσ⟩ := ProbabilityTheory.exists_perm_euclideanTourLength_eq x
  rw [← hσ, ProbabilityTheory.cycleTourLength_def]
  let a : Fin n := σ.symm ⟨0, by omega⟩; let b : Fin n := σ.symm ⟨1, by omega⟩
  let step : ℕ → Fin n := fun t ↦ ⟨(a.1 + t) % n, Nat.mod_lt _ (by omega)⟩
  have hmod : ∀ t < n, (a.1 + t) % n = if a.1 + t < n then a.1 + t else a.1 + t - n := fun t ht ↦ by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hstep_succ : ∀ t, step (t + 1) = ⟨((step t).1 + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
    fun t ↦ Fin.ext (by dsimp only [step]; rw [Nat.mod_add_mod, Nat.add_assoc])
  have hwalk : ∀ m, dist (x (σ (step 0))) (x (σ (step m))) ≤ ∑ t ∈ Finset.range m,
      dist (x (σ (step t))) (x (σ ⟨((step t).1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← hstep_succ]
      exact (dist_triangle _ (x (σ (step m))) _).trans (add_le_add_left ih _)
  let d : ℕ := (b.1 + n - a.1) % n; have hd_lt : d < n := Nat.mod_lt _ (by omega)
  have had_eq : step d = b := by
    refine Fin.ext ?_; have ha := a.2; have hb := b.2; dsimp only [step, d]
    rcases le_or_gt a.1 b.1 with hle | hgt
    · rw [show (b.1 + n - a.1) % n = b.1 - a.1 by
          rw [show b.1 + n - a.1 = (b.1 - a.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)],
        show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt hb]
    · rw [Nat.mod_eq_of_lt (by omega : b.1 + n - a.1 < n),
        show a.1 + (b.1 + n - a.1) = b.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hinj : Set.InjOn step (Finset.range n) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have ha := a.2
    have ht₁' := Finset.mem_range.mp ht₁; have ht₂' := Finset.mem_range.mp ht₂
    have hv := congrArg Fin.val heq; dsimp only [step] at hv
    rw [hmod t₁ ht₁', hmod t₂ ht₂'] at hv
    split_ifs at hv <;> omega
  have h0 : σ (step 0) = ⟨0, by omega⟩ := by
    have : step 0 = a := Fin.ext (by simp [step, Nat.mod_eq_of_lt a.2]); simp [this, a]
  have hd : σ (step d) = ⟨1, by omega⟩ := by simp [had_eq, b]
  calc
    dist (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) = dist (x (σ (step 0))) (x (σ (step d))) := by
      rw [h0, hd]
    _ ≤ ∑ t ∈ Finset.range d,
          dist (x (σ (step t))) (x (σ ⟨((step t).1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) := hwalk d
    _ ≤ ∑ t ∈ Finset.range n,
          dist (x (σ (step t))) (x (σ ⟨((step t).1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd_lt.le) fun _ _ _ ↦ dist_nonneg
    _ = ∑ i ∈ (Finset.range n).image step,
          dist (x (σ i)) (x (σ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) :=
        (Finset.sum_image (g := step)
          (f := fun i : Fin n ↦ dist (x (σ i)) (x (σ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)))
          hinj).symm
    _ ≤ ∑ i : Fin n, dist (x (σ i)) (x (σ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ dist_nonneg

private lemma integrable_xOptApproxRatio {n : ℕ} (hn : 3 ≤ n) :
    Integrable (fun x : Fin n → R2 ↦ xOptApproxRatio x)
      (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2) := by
  let ν := EuclideanSpace.unitCubeMeasure 2; let P := Measure.pi fun _ : Fin n ↦ ν
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hmeas_ratio : Measurable (fun x : Fin n → R2 ↦ xOptApproxRatio x) :=
    Measurable.div (EuclideanGeometry.measurable_worstNoncrossingTourLength n)
      (ProbabilityTheory.measurable_euclideanTourLength n)
  let g : (Fin n → R2) → ℝ := fun x ↦ (dist (x i₀) (x i₁))⁻¹
  have hg_meas : Measurable g :=
    (Continuous.dist (continuous_apply i₀) (continuous_apply i₁)).measurable.inv
  have hg_fin : HasFiniteIntegral g P := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ inv_nonneg.mpr dist_nonneg),
      lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun _ ↦ inv_nonneg.mpr dist_nonneg)
        hg_meas.aemeasurable,
      ← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    refine ENNReal.add_lt_top.mpr
      ⟨(setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_lt (by simp), ?_⟩
    have hpair_bound : ∀ {r : ℝ}, 0 < r → P {x | dist (x i₀) (x i₁) < r} ≤
        ENNReal.ofReal (4 * r ^ 2) := fun {r} hr ↦ by
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hi01
      let S : Set (R2 × R2) := {q | dist q.1 q.2 < r}
      have hS : MeasurableSet S := (isOpen_lt (by fun_prop) continuous_const).measurableSet
      rw [show {x : Fin n → R2 | dist (x i₀) (x i₁) < r} = (fun x ↦ (x i₀, x i₁)) ⁻¹' S from rfl,
        hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
      refine (lintegral_mono fun p ↦ ?_).trans_eq
        (by dsimp only [ν]; rw [lintegral_const, measure_univ, mul_one])
      let box : Set (ℝ × ℝ) := Icc (p 0 - r) (p 0 + r) ×ˢ Icc (p 1 - r) (p 1 + r)
      have hsub : Prod.mk p ⁻¹' S ⊆ euclidToProd ⁻¹' box := fun q hq ↦ by
        have hqp : dist q p < r := by rw [dist_comm]; exact hq
        have hd0 : |q 0 - p 0| ≤ dist q p := by
          rw [← Real.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
          exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
        have hd0' : |q 0 - p 0| ≤ r := hd0.trans hqp.le
        have hd1 : |q 1 - p 1| ≤ r := (abs_coord1_sub_le_dist q p).trans hqp.le
        rw [abs_le] at hd0' hd1
        simp only [mem_preimage, box, mem_prod, mem_Icc, euclidToProd, MeasurableEquiv.coe_trans,
          Function.comp_apply, MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.toLp_symm_apply]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      calc
        ν (Prod.mk p ⁻¹' S) ≤ volume (euclidToProd ⁻¹' box) :=
          (measure_mono hsub).trans (Measure.restrict_le_self _)
        _ = ENNReal.ofReal (4 * r ^ 2) := by
          rw [measurePreserving_euclidToProd.measure_preimage
              (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
            Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
    have hIoi : Ioi (1 : ℝ) ⊆ ⋃ m : ℕ, Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := fun t ht ↦ by
      simp only [mem_Ioi] at ht; simp only [mem_iUnion, mem_Ico]
      have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
      refine ⟨⌊t⌋₊ - 1, ?_, ?_⟩
      · rw [show (⌊t⌋₊ - 1 + 1 : ℕ) = ⌊t⌋₊ by omega]; exact Nat.floor_le (by linarith)
      · rw [show ((⌊t⌋₊ - 1 + 2 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 by
          rw [show ⌊t⌋₊ - 1 + 2 = ⌊t⌋₊ + 1 by omega]; push_cast; ring]
        exact Nat.lt_floor_add_one t
    have hterm : ∀ m : ℕ, ∫⁻ t in Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ), P {x | t < g x} ≤
        ENNReal.ofReal (4 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) := fun m ↦ by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      calc
        ∫⁻ t in Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ), P {x | t < g x}
            ≤ ∫⁻ _ in Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ),
                ENNReal.ofReal (4 * (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2) := by
              refine setLIntegral_mono' measurableSet_Ico fun t ht ↦ ?_
              have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
              have hsub : {x : Fin n → R2 | t < g x} ⊆
                  {x | dist (x i₀) (x i₁) < ((m + 1 : ℕ) : ℝ)⁻¹} := fun x hx ↦ by
                change t < (dist (x i₀) (x i₁))⁻¹ at hx
                have hd_pos : 0 < dist (x i₀) (x i₁) := by
                  by_contra h0
                  have hd0 : dist (x i₀) (x i₁) = 0 := le_antisymm (not_lt.mp h0) dist_nonneg
                  rw [hd0, inv_zero] at hx; linarith
                exact ((lt_inv_comm₀ ht_pos hd_pos).mp hx).trans_le
                  (inv_anti₀ hm_pos ht.1)
              exact (measure_mono hsub).trans (hpair_bound (inv_pos.mpr hm_pos))
        _ = ENNReal.ofReal (4 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) := by
              rw [setLIntegral_const, Real.volume_Ico,
                show ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 by push_cast; ring,
                ENNReal.ofReal_one, mul_one, one_div, inv_pow]
    have hsum : Summable (fun m : ℕ ↦ 4 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 4
    calc
      ∫⁻ t in Ioi (1 : ℝ), P {x | t < g x}
          ≤ ∫⁻ t in ⋃ m : ℕ, Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ), P {x | t < g x} :=
            lintegral_mono_set hIoi
      _ ≤ ∑' m : ℕ, ∫⁻ t in Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ), P {x | t < g x} :=
            lintegral_iUnion_le _ _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (4 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' m : ℕ, 4 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine Integrable.mono'
    (Integrable.const_mul ⟨hg_meas.aestronglyMeasurable, hg_fin⟩ ((n : ℝ) * Real.sqrt 2))
    hmeas_ratio.aestronglyMeasurable ?_
  filter_upwards [EuclideanSpace.ae_mem_unitCube_pi 2 n,
    ProbabilityTheory.ae_injective_unitCubeMeasure_pi n] with x hx_cube hx_inj
  rw [Real.norm_of_nonneg (xOptApproxRatio_nonneg x), xOptApproxRatio_def, div_eq_mul_inv]
  exact mul_le_mul (worstXOptLength_le_mul_sqrt_two hx_cube)
    (inv_anti₀ (dist_pos.mpr (hx_inj.ne hi01)) (dist_le_optimalTourLength hn x))
    (inv_nonneg.mpr (optimalTourLength_pos_of_injective (by omega) hx_inj).le) (by positivity)

private lemma measurableSet_isNice {m : ℕ} (R : Rect) :
    MeasurableSet {z : Fin m → R2 | R.IsNice z} := by
  have heq : {z : Fin m → R2 | R.IsNice z} =
      ⋃ idx : EuclideanGeometry.RectEdge → Fin m,
        {z | Function.Injective idx ∧ ∀ e : EuclideanGeometry.RectEdge, ∀ j : Fin m, j ≠ idx e →
          Metric.infDist (z (idx e)) (R.edgeSet e) < Metric.infDist (z j) (R.edgeSet e)} := by
    ext z
    simp only [Set.mem_ofPred_eq, EuclideanGeometry.PlanarBox.isNice_iff, Set.mem_iUnion]
  rw [heq]; refine MeasurableSet.iUnion fun idx ↦ ?_
  by_cases hinj : Function.Injective idx
  · simp only [hinj, true_and, Set.ofPred_forall]
    refine MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hje : j = idx e
    · subst hje; simp
    · exact MeasurableSet.iInter fun _ ↦
        (isOpen_lt ((Metric.continuous_infDist_pt _).comp (continuous_apply (idx e)))
          ((Metric.continuous_infDist_pt _).comp (continuous_apply j))).measurableSet
  · simp [hinj]

private lemma ae_good_under_pi_partRect {n k : ℕ} (hk : 1 ≤ k) (κ : Fin n → Fin (5 + k)) :
    ∀ᵐ x ∂(Measure.pi fun j : Fin n ↦ (partRect k hk (κ j)).uniformMeasure),
      (∀ j : Fin n, x j ∈ (partRect k hk (κ j)).interior) ∧ Function.Injective x ∧
      (∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → ¬ Collinear ℝ ({x u, x v, x w} : Set R2)) ∧
      (∀ j : Fin n, ∀ s : Fin (k + 1), x j 0 ≠ stripBound k s) := by
  let R : Fin n → Rect := fun j ↦ partRect k hk (κ j)
  let P_κ := Measure.pi fun j : Fin n ↦ (R j).uniformMeasure
  let P := Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2
  let S : Finset ℝ := Finset.univ.image (fun s : Fin (k + 1) ↦ stripBound k s)
  have hint : ∀ᵐ x ∂P_κ, ∀ j : Fin n, x j ∈ (R j).interior := ae_all_iff.mpr fun j ↦ by
    filter_upwards [(measurePreserving_eval (fun i ↦ (R i).uniformMeasure)
      j).quasiMeasurePreserving.ae (R j).ae_mem_openBox] with x hx
    rwa [EuclideanGeometry.PlanarBox.mem_interior_iff]
  let Bad : Set (Fin n → R2) :=
    (⋃ u : Fin n, ⋃ v : Fin n, ⋃ (_ : u ≠ v), {x | x u = x v}) ∪
    ((⋃ u : Fin n, ⋃ v : Fin n, ⋃ w : Fin n, ⋃ (_ : u ≠ v), ⋃ (_ : u ≠ w),
        ⋃ (_ : v ≠ w), {x | EuclideanGeometry.planarCross (x v - x u) (x w - x u) = 0}) ∪
      (⋃ j : Fin n, ⋃ s : Fin (k + 1), {x | x j 0 = stripBound k s}))
  have hBad_meas : MeasurableSet Bad := by
    refine (MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)).union
      ((MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun w ↦
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ ?_
        ).union (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun s ↦
          measurableSet_eq_fun (by fun_prop) measurable_const))
    simp only [EuclideanGeometry.planarCross_def]
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hcolP : ∀ᵐ x ∂P, ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      ¬ Collinear ℝ ({x u, x v, x w} : Set R2) := by
    have h := EuclideanGeometry.PlanarBox.unitSquareBox.ae_not_collinear_pi n
    rwa [EuclideanGeometry.PlanarBox.uniformMeasure_unitSquareBox] at h
  have hstripP : ∀ᵐ x ∂P, ∀ j : Fin n, ∀ s : Fin (k + 1), x j 0 ≠ stripBound k s := by
    have h := EuclideanGeometry.PlanarBox.unitSquareBox.ae_coord_not_mem_finset_pi n S
    rw [EuclideanGeometry.PlanarBox.uniformMeasure_unitSquareBox] at h
    filter_upwards [h] with x hx j s hmem
    exact (hx j).1 (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hmem.symm⟩)
  have hPBad : P Bad = 0 := by
    rw [show Bad = {x | ¬ (x ∉ Bad)} from by ext; simp, ← ae_iff]
    filter_upwards [ProbabilityTheory.ae_injective_unitCubeMeasure_pi n, hcolP, hstripP] with
      x hinj hcol hstrip hnot
    simp only [Bad, mem_union, mem_iUnion, Set.mem_ofPred_eq] at hnot
    rcases hnot with ⟨u, v, huv, hxeq⟩ | ⟨u, v, w, huv, huw, hvw, hcr⟩ | ⟨j, s, hst⟩
    · exact huv (hinj hxeq)
    · exact ((EuclideanGeometry.planarCross_ne_zero_iff_not_collinear
        (x u) (x v) (x w)).mpr (hcol u v w huv huw hvw)) hcr
    · exact hstrip j s hst
  dsimp only [P] at hPBad
  rw [ProbabilityTheory.pi_unitCubeMeasure_eq_sum_rect_uniformMeasure
      (partRect k hk) (iUnion_partRect_eq_unitCube hk) (volume_inter_partRect_eq_zero hk),
    ← Measure.sum_fintype, Measure.sum_apply _ hBad_meas, tsum_fintype,
    Finset.sum_eq_zero_iff] at hPBad
  have hκ_term := hPBad κ (Finset.mem_univ κ)
  simp only [smul_apply, smul_eq_mul, mul_eq_zero] at hκ_term
  have hw_ne : (∏ j : Fin n, ENNReal.ofReal (R j).area) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ENNReal.ofReal_pos.mpr (R j).area_pos).ne'
  have hPκBad : ∀ᵐ x ∂P_κ, x ∉ Bad := by
    rw [ae_iff, show {x | ¬ x ∉ Bad} = Bad from by ext; simp]; exact hκ_term.resolve_left hw_ne
  filter_upwards [hint, hPκBad] with x hx_int hnotBad
  simp only [Bad, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hnotBad
  exact ⟨hx_int, fun u v hxeq ↦ by_contra fun huv ↦ hnotBad.1 u v huv hxeq,
    fun u v w huv huw hvw ↦ (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear
      (x u) (x v) (x w)).mp (hnotBad.2.1 u v w huv huw hvw), fun j s ↦ hnotBad.2.2 j s⟩

private lemma strip_cond_expect_ge {n k : ℕ} (hk : 1 ≤ k)
    {κ : Fin n → Fin (5 + k)} (hκ : κ ∈ goodKappaSet n k)
    (i : Fin k) (h2 : 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card) :
    let emb := (cellFinset κ (Fin.natAdd 5 i)).orderEmbOfFin rfl
    (1 / 31 : ℝ) * (3 / 10 : ℝ) ≤
      ∫ x, {y : Fin n → R2 | goodNicePred hk κ y}.indicator
        (fun y ↦ |y (emb ⟨0, by omega⟩) 1 - y (emb ⟨1, by omega⟩) 1|) x
        ∂(Measure.pi fun j : Fin n ↦ (partRect k hk (κ j)).uniformMeasure) := by
  intro emb
  let P_κ := Measure.pi fun j : Fin n ↦ (partRect k hk (κ j)).uniformMeasure
  let p : Fin n → Prop := fun j ↦ (κ j).1 < 5
  let P_five := Measure.pi fun j : {j : Fin n // p j} ↦ (partRect k hk (κ j.1)).uniformMeasure
  let P_strip := Measure.pi fun j : {j : Fin n // ¬ p j} ↦ (partRect k hk (κ j.1)).uniformMeasure
  let eqSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ R2) p
  have hmp_split : MeasurePreserving eqSplit P_κ (P_five.prod P_strip) :=
    measurePreserving_piEquivPiSubtypeProd (fun j : Fin n ↦ (partRect k hk (κ j)).uniformMeasure) p
  let idxFive : ∀ (r : Fin 5) (m : Fin (cellFinset κ (r.castAdd k)).card), {j : Fin n // p j} :=
    fun r m ↦ ⟨(cellOrderEquiv κ (r.castAdd k) m).1, by
      have hm := (cellOrderEquiv κ (r.castAdd k) m).2; simp [p, hm]⟩
  let E_five : Set ({j : Fin n // p j} → R2) :=
    {y₁ | ∀ r : Fin 5, (partRect k hk (r.castAdd k)).IsNice (fun m ↦ y₁ (idxFive r m))}
  have hE_five_meas : MeasurableSet E_five := by
    have heq : E_five = ⋂ r : Fin 5, (fun y₁ ↦ fun m ↦ y₁ (idxFive r m)) ⁻¹'
        {z | (partRect k hk (r.castAdd k)).IsNice z} := by ext y₁; simp [E_five]
    rw [heq]; exact MeasurableSet.iInter fun r ↦
      (measurableSet_isNice _).preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  let j0 : Fin n := emb ⟨0, by omega⟩; let j1 : Fin n := emb ⟨1, by omega⟩
  have hj0_κ : κ j0 = Fin.natAdd 5 i :=
    (Finset.mem_filter.mp ((cellFinset κ (Fin.natAdd 5 i)).orderEmbOfFin_mem rfl ⟨0, by omega⟩)).2
  have hj1_κ : κ j1 = Fin.natAdd 5 i :=
    (Finset.mem_filter.mp ((cellFinset κ (Fin.natAdd 5 i)).orderEmbOfFin_mem rfl ⟨1, by omega⟩)).2
  have hj0_np : ¬ p j0 := by simp [p, hj0_κ, Fin.val_natAdd]
  have hj1_np : ¬ p j1 := by simp [p, hj1_κ, Fin.val_natAdd]
  let f₁ : ({j : Fin n // p j} → R2) → ℝ := E_five.indicator (fun _ ↦ 1)
  let f₂ : ({j : Fin n // ¬ p j} → R2) → ℝ := fun y₂ ↦ |y₂ ⟨j0, hj0_np⟩ 1 - y₂ ⟨j1, hj1_np⟩ 1|
  have hnice_iff : ∀ y₁ y₂, eqSplit.symm (y₁, y₂) ∈
      {y : Fin n → R2 | goodNicePred hk κ y} ↔ y₁ ∈ E_five := fun y₁ y₂ ↦ by
    simp only [mem_ofPred_eq, goodNicePred, E_five]
    refine forall_congr' fun r ↦ iff_of_eq (congrArg _ (funext fun m ↦ ?_))
    simp [eqSplit, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, (idxFive r m).2, idxFive]
  have hfactor : ∀ z, {y : Fin n → R2 | goodNicePred hk κ y}.indicator
      (fun y ↦ |y j0 1 - y j1 1|) (eqSplit.symm z) = f₁ z.1 * f₂ z.2 := by
    rintro ⟨y₁, y₂⟩
    have hy0 : eqSplit.symm (y₁, y₂) j0 = y₂ ⟨j0, hj0_np⟩ := by
      simp [eqSplit, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hj0_np]
    have hy1 : eqSplit.symm (y₁, y₂) j1 = y₂ ⟨j1, hj1_np⟩ := by
      simp [eqSplit, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hj1_np]
    by_cases hy₁ : y₁ ∈ E_five
    · rw [indicator_of_mem ((hnice_iff y₁ y₂).mpr hy₁), hy0, hy1]
      simp [f₁, f₂, indicator_of_mem hy₁]
    · rw [indicator_of_notMem (fun h ↦ hy₁ ((hnice_iff y₁ y₂).mp h))]
      simp [f₁, indicator_of_notMem hy₁]
  have hint_prod_eq : (∫ x, {y : Fin n → R2 | goodNicePred hk κ y}.indicator
      (fun y ↦ |y j0 1 - y j1 1|) x ∂P_κ) = (∫ y₁, f₁ y₁ ∂P_five) * (∫ y₂, f₂ y₂ ∂P_strip) := by
    have hset_eq : {y : Fin n → R2 | goodNicePred hk κ y} =
        eqSplit ⁻¹' (E_five ×ˢ Set.univ) := by
      ext y; have h := hnice_iff (eqSplit y).1 (eqSplit y).2
      rw [eqSplit.symm_apply_apply] at h; simpa using h
    have hmeas_ind : Measurable ({y : Fin n → R2 | goodNicePred hk κ y}.indicator
        (fun y ↦ |y j0 1 - y j1 1|)) := by
      rw [hset_eq]; exact (Continuous.measurable (by fun_prop)).indicator
        ((hE_five_meas.prod MeasurableSet.univ).preimage eqSplit.measurable)
    rw [← hmp_split.symm.map_eq,
      integral_map hmp_split.symm.aemeasurable hmeas_ind.aestronglyMeasurable]
    simp_rw [hfactor]; exact MeasureTheory.integral_prod_mul f₁ f₂
  have hf₁_int : ∫ y₁, f₁ y₁ ∂P_five = P_five.real E_five := by
    simp [f₁, integral_indicator_const _ hE_five_meas]
  have hf₂_int : ∫ y₂, f₂ y₂ ∂P_strip = 3 / 10 := by
    let idx0 : {j : Fin n // ¬ p j} := ⟨j0, hj0_np⟩; let idx1 : {j : Fin n // ¬ p j} := ⟨j1, hj1_np⟩
    have hidx_ne : idx0 ≠ idx1 := fun h ↦ by
      have hv : j0 = j1 := congrArg (Subtype.val : {j : Fin n // ¬ p j} → Fin n) h
      have h01 := congrArg Fin.val (emb.injective hv); dsimp at h01; omega
    have hproj_meas : Measurable (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    have hlaw : ∀ (u : {j : Fin n // ¬ p j}), κ u.1 = Fin.natAdd 5 i →
        ProbabilityTheory.HasLaw (fun y₂ : {j : Fin n // ¬ p j} → R2 ↦ y₂ u 1)
          (TauCeti.Probability.uniformMeasure (1 / 10) 1) P_strip := fun u hu ↦ by
      have hmp_u := measurePreserving_eval
        (fun j : {j : Fin n // ¬ p j} ↦ (partRect k hk (κ j.1)).uniformMeasure) u
      have hlaw1 := (partRect k hk (κ u.1)).hasLaw_coord1_uniformMeasure
      rw [hu, partRect_natAdd] at hlaw1
      refine ⟨(hproj_meas.comp (measurable_pi_apply u)).aemeasurable, ?_⟩
      change Measure.map ((fun v : R2 ↦ v 1) ∘ Function.eval u) P_strip = _
      rw [← Measure.map_map hproj_meas (measurable_pi_apply u), hmp_u.map_eq, hu, partRect_natAdd]
      exact hlaw1.map_eq
    have hind : ProbabilityTheory.IndepFun (fun y₂ : {j : Fin n // ¬ p j} → R2 ↦ y₂ idx0 1)
        (fun y₂ : {j : Fin n // ¬ p j} → R2 ↦ y₂ idx1 1) P_strip :=
      (ProbabilityTheory.iIndepFun_pi fun _ ↦ hproj_meas.aemeasurable).indepFun hidx_ne
    have hres := ProbabilityTheory.integral_abs_sub_of_indepFun_uniformMeasure
      (by norm_num : (1 / 10 : ℝ) < 1) (hlaw idx0 hj0_κ) (hlaw idx1 hj1_κ) hind
    linarith
  have hnice_lb : 1 / 31 ≤ P_five.real E_five := by
    let badR : Fin 5 → Set ({j : Fin n // p j} → R2) :=
      fun r ↦ {y₁ | ¬ (partRect k hk (r.castAdd k)).IsNice (fun m ↦ y₁ (idxFive r m))}
    have hbad_le : ∀ r : Fin 5, P_five.real (badR r) ≤ 6 / 31 := fun r ↦ by
      let embR : Fin (cellFinset κ (r.castAdd k)).card ↪ {j : Fin n // p j} :=
        { toFun := idxFive r, inj' := fun _ _ h ↦ (cellOrderEquiv κ (r.castAdd k)).injective
            (Subtype.ext (congrArg (Subtype.val : {j : Fin n // p j} → Fin n) h)) }
      have hmpR := TauCeti.measurePreserving_pi_comp_embedding
        (fun j : {j : Fin n // p j} ↦ (partRect k hk (κ j.1)).uniformMeasure) embR
      have hrect_eq : (fun m ↦ (partRect k hk (κ (embR m).1)).uniformMeasure) =
          fun _ ↦ (partRect k hk (r.castAdd k)).uniformMeasure := by
        funext m; exact congrArg (fun q ↦ (partRect k hk q).uniformMeasure)
          (cellOrderEquiv κ (r.castAdd k) m).2
      rw [hrect_eq] at hmpR
      have hpre_eq : P_five (badR r) =
          (Measure.pi fun _ : Fin (cellFinset κ (r.castAdd k)).card ↦
            (partRect k hk (r.castAdd k)).uniformMeasure)
            {z | ¬ (partRect k hk (r.castAdd k)).IsNice z} := by
        rw [show {z | ¬ (partRect k hk (r.castAdd k)).IsNice z} =
            {z | (partRect k hk (r.castAdd k)).IsNice z}ᶜ from rfl,
          ← hmpR.measure_preimage (measurableSet_isNice _).compl.nullMeasurableSet]
        rfl
      rw [measureReal_def, hpre_eq, ← measureReal_def]
      have hcard31 : 31 ≤ (cellFinset κ (r.castAdd k)).card := (Finset.mem_filter.mp hκ).2 r
      have hfail := (partRect k hk (r.castAdd k)).measureReal_not_isNice_le
        (n := (cellFinset κ (r.castAdd k)).card) (by omega)
      exact hfail.trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hcard31))
    have huniv : P_five.real Set.univ ≤
        P_five.real E_five + P_five.real (⋃ r ∈ (Finset.univ : Finset (Fin 5)), badR r) := by
      refine (measureReal_mono fun y₁ _ ↦ ?_).trans (measureReal_union_le _ _)
      by_cases hy₁ : y₁ ∈ E_five
      · exact Or.inl hy₁
      · right; simp only [E_five, mem_ofPred_eq, not_forall] at hy₁
        obtain ⟨r, hr⟩ := hy₁; exact mem_iUnion₂.mpr ⟨r, Finset.mem_univ r, hr⟩
    have hunion_bad : P_five.real (⋃ r ∈ (Finset.univ : Finset (Fin 5)), badR r) ≤ 30 / 31 :=
      (measureReal_biUnion_finset_le Finset.univ badR).trans
        ((Finset.sum_le_sum fun r _ ↦ hbad_le r).trans_eq (by simp; norm_num))
    have hprob1 : P_five.real Set.univ = 1 := by simp [P_five]
    linarith
  rw [hint_prod_eq, hf₁_int, hf₂_int]; exact mul_le_mul_of_nonneg_right hnice_lb (by norm_num)

private lemma finset_sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (s₁ s₂ : Finset α) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ ↦ hf x; linarith

private lemma weight_cell_card_le {n k : ℕ} (hk : 1 ≤ k) (r : Fin (5 + k)) (k_th : ℕ)
    {c bnd : ℝ} (hc_pos : 0 < c) (hk_le : (k_th : ℝ) ≤ c)
    (hmean : c ≤ (n : ℝ) * (partRect k hk r).area) (hexp : Real.exp ((k_th : ℝ) - c / 2) ≤ bnd) :
    ∑ κ ∈ Finset.univ.filter fun κ : Fin n → Fin (5 + k) ↦ (cellFinset κ r).card ≤ k_th,
      ∏ j : Fin n, (partRect k hk (κ j)).area ≤ bnd := by
  classical
  set m : ℝ := (n : ℝ) * (partRect k hk r).area
  have hm_pos : 0 < m := lt_of_lt_of_le hc_pos hmean
  have hch := ProbabilityTheory.sum_rect_weight_filter_card_le_chernoff
    (partRect k hk) (iUnion_partRect_eq_unitCube hk) (volume_inter_partRect_eq_zero hk)
    r (k := k_th) (hk_le.trans hmean)
  have h1 : Real.exp (-((k_th : ℝ) ^ 2 / (2 * m))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h2 : Real.exp (-(m / 2)) ≤ Real.exp (-(c / 2)) := Real.exp_le_exp.mpr (by linarith)
  have heq : Real.exp (k_th : ℝ) * Real.exp (-((k_th : ℝ) ^ 2 / (2 * (n : ℝ) *
      (partRect k hk r).area))) * Real.exp (-((n : ℝ) * (partRect k hk r).area / 2)) =
      Real.exp (k_th : ℝ) * Real.exp (-((k_th : ℝ) ^ 2 / (2 * m))) * Real.exp (-(m / 2)) := by
    dsimp only [m]; ring_nf
  refine hch.trans (heq.trans_le ?_)
  calc Real.exp (k_th : ℝ) * Real.exp (-((k_th : ℝ) ^ 2 / (2 * m))) * Real.exp (-(m / 2))
      ≤ Real.exp (k_th : ℝ) * 1 * Real.exp (-(c / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) h2
          (Real.exp_pos _).le (by positivity)
    _ = Real.exp ((k_th : ℝ) - c / 2) := by rw [mul_one, ← Real.exp_add]; congr 1
    _ ≤ bnd := hexp

private lemma weight_goodKappaSet_ge {n k : ℕ} (hn : 10000 ≤ n) (hk : 1 ≤ k) :
    3 / 4 ≤ ∑ κ ∈ goodKappaSet n k, ∏ j : Fin n, (partRect k hk (κ j)).area := by
  classical
  let w : (Fin n → Fin (5 + k)) → ℝ := fun κ ↦ ∏ j : Fin n, (partRect k hk (κ j)).area
  have hw_nn : ∀ κ, 0 ≤ w κ := fun κ ↦
    Finset.prod_nonneg fun j _ ↦ (partRect k hk (κ j)).area_pos.le
  have hw_tot : ∑ κ : Fin n → Fin (5 + k), w κ = 1 := by
    rw [← Fintype.prod_sum fun (_j : Fin n) (r : Fin (5 + k)) ↦ (partRect k hk r).area]
    simp [ProbabilityTheory.sum_rect_area_eq_one
      (partRect k hk) (iUnion_partRect_eq_unitCube hk) (volume_inter_partRect_eq_zero hk)]
  let badFive : Fin 5 → Finset (Fin n → Fin (5 + k)) := fun r ↦
    Finset.univ.filter fun κ ↦ (cellFinset κ (r.castAdd k)).card ≤ 30
  have hbadFive_le : ∀ r : Fin 5, ∑ κ ∈ badFive r, w κ ≤ 1 / 20 := fun r ↦ by
    have harea := partRect_area_five hk r
    have hn_ge : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine weight_cell_card_le hk (r.castAdd k) 30 (c := 100)
      (by norm_num) (by norm_num) (by nlinarith) ?_
    have h1 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      calc (2 : ℝ) ^ 20 = (1 + (1 : ℝ)) ^ 20 := by norm_num
        _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 1) 20
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show ((30 : ℕ) : ℝ) - 100 / 2 = -(20 : ℝ) by norm_num, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith [h1])
  have hsub_u : (Finset.univ : Finset (Fin n → Fin (5 + k))) ⊆
      goodKappaSet n k ∪ (badFive 0 ∪ (badFive 1 ∪ (badFive 2 ∪ (badFive 3 ∪ badFive 4)))) := by
    intro κ _; by_cases hκ : κ ∈ goodKappaSet n k
    · exact Finset.mem_union_left _ hκ
    · refine Finset.mem_union_right _ ?_
      simp only [goodKappaSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hκ
      obtain ⟨r, _⟩ := hκ
      have hmem : κ ∈ badFive r := Finset.mem_filter.mpr ⟨Finset.mem_univ κ, by omega⟩
      fin_cases r <;> simp at hmem ⊢ <;> simp [hmem]
  have hle1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun κ _ _ ↦ hw_nn κ).trans
    (finset_sum_union_le_of_nonneg hw_nn _ _)
  have hle2 := finset_sum_union_le_of_nonneg hw_nn
    (badFive 0) (badFive 1 ∪ (badFive 2 ∪ (badFive 3 ∪ badFive 4)))
  have hle3 := finset_sum_union_le_of_nonneg hw_nn (badFive 1) (badFive 2 ∪ (badFive 3 ∪ badFive 4))
  have hle4 := finset_sum_union_le_of_nonneg hw_nn (badFive 2) (badFive 3 ∪ badFive 4)
  have hle5 := finset_sum_union_le_of_nonneg hw_nn (badFive 3) (badFive 4)
  have hb0 := hbadFive_le 0; have hb1 := hbadFive_le 1; have hb2 := hbadFive_le 2
  have hb3 := hbadFive_le 3; have hb4 := hbadFive_le 4; linarith

private lemma weight_strip_ge {n k : ℕ} (hn : 10000 ≤ n) (hk : 1 ≤ k) (hk_le : k ≤ n / 10)
    (i : Fin k) :
    13 / 20 ≤ ∑ κ ∈ goodKappaSet n k with 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card,
      ∏ j : Fin n, (partRect k hk (κ j)).area := by
  classical
  let w : (Fin n → Fin (5 + k)) → ℝ := fun κ ↦ ∏ j : Fin n, (partRect k hk (κ j)).area
  have hw_nn : ∀ κ, 0 ≤ w κ := fun κ ↦
    Finset.prod_nonneg fun j _ ↦ (partRect k hk (κ j)).area_pos.le
  let badS := Finset.univ.filter fun κ : Fin n → Fin (5 + k) ↦
    (cellFinset κ (Fin.natAdd 5 i)).card ≤ 1
  have hbadS_le : ∑ κ ∈ badS, w κ ≤ 1 / 10 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_le_r : (k : ℝ) ≤ (n : ℝ) / 10 := by
      have hmul : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 * k ≤ n)
      linarith
    have hmean : 36 / 5 ≤ (n : ℝ) * (partRect k hk (Fin.natAdd 5 i)).area := by
      rw [partRect_area_strip hk i, ← mul_div_assoc, le_div_iff₀ hk_pos]
      linarith [mul_le_mul_of_nonneg_left hk_le_r (by norm_num : (0 : ℝ) ≤ 36 / 5)]
    refine weight_cell_card_le hk (Fin.natAdd 5 i) 1 (c := 36 / 5)
      (by norm_num) (by norm_num) hmean ?_
    have h1 : (63 / 50 : ℝ) ^ 10 ≤ Real.exp (13 / 5) := by
      calc (63 / 50 : ℝ) ^ 10 = (13 / 50 + (1 : ℝ)) ^ 10 := by norm_num
        _ ≤ (Real.exp (13 / 50)) ^ 10 :=
          pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (13 / 50)) 10
        _ = Real.exp (13 / 5) := by rw [← Real.exp_nat_mul]; norm_num
    rw [show ((1 : ℕ) : ℝ) - (36 / 5) / 2 = -(13 / 5 : ℝ) by norm_num, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith [h1])
  have hsub_g : goodKappaSet n k ⊆
      (goodKappaSet n k).filter (fun κ ↦ 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card) ∪ badS := by
    intro κ hκ; by_cases h2 : 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hκ, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ κ, by omega⟩)
  have hw_good := weight_goodKappaSet_ge hn hk
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub_g fun κ _ _ ↦ hw_nn κ).trans
    (finset_sum_union_le_of_nonneg hw_nn _ _)
  linarith

/-- **Average-case $\Omega(\sqrt{n})$ X-opt approximation ratio lower bound**
(`arXiv:2302.11264v1`, Theorem 3.3): there exists an absolute constant
`c₀ > 0` such that for all `n ≥ 10000` points sampled independently and uniformly from `[0, 1]^2`,
the expected worst-case X-opt approximation ratio is at least `c₀ * √n`. -/
theorem theorem_averagecase :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {n : ℕ}, 10000 ≤ n →
      c₀ * Real.sqrt (n : ℝ) ≤
        ∫ x : Fin n → EuclideanSpace ℝ (Fin 2), xOptApproxRatio x
          ∂(Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2) := by
  refine ⟨1 / 200000, by norm_num, fun {n} hn ↦ ?_⟩
  let k : ℕ := n / 10; have hk : 1 ≤ k := by dsimp only [k]; omega
  let P := Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2
  have hint_wc : Integrable worstXOptLength P := by
    refine Integrable.mono' (integrable_const ((n : ℝ) * Real.sqrt 2))
      (EuclideanGeometry.measurable_worstNoncrossingTourLength n).aestronglyMeasurable ?_
    filter_upwards [EuclideanSpace.ae_mem_unitCube_pi 2 n] with x hx
    rw [Real.norm_of_nonneg (worstXOptLength_nonneg x)]; exact worstXOptLength_le_mul_sqrt_two hx
  have hratio_ge_wc :
      (∫ x, worstXOptLength x ∂P) / (9 * Real.sqrt (n : ℝ)) ≤ ∫ x, xOptApproxRatio x ∂P := by
    rw [div_eq_inv_mul, ← integral_const_mul]
    refine integral_mono_ae (hint_wc.const_mul _) (integrable_xOptApproxRatio (by omega)) ?_
    filter_upwards [EuclideanSpace.ae_mem_unitCube_pi 2 n,
      ProbabilityTheory.ae_injective_unitCubeMeasure_pi n] with x hx_cube hx_inj
    rw [xOptApproxRatio_def, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (worstXOptLength_nonneg x)
      (optimalTourLength_pos_of_injective (by omega) hx_inj)
      (ProbabilityTheory.euclideanTourLength_le_nine_mul_sqrt (by omega) hx_cube)
  let P_κ : (Fin n → Fin (5 + k)) → Measure (Fin n → R2) :=
    fun κ ↦ Measure.pi fun j : Fin n ↦ (partRect k hk (κ j)).uniformMeasure
  let w : (Fin n → Fin (5 + k)) → ℝ := fun κ ↦ ∏ j : Fin n, (partRect k hk (κ j)).area
  have hw_nn : ∀ κ, 0 ≤ w κ := fun κ ↦
    Finset.prod_nonneg fun j _ ↦ (partRect k hk (κ j)).area_pos.le
  have hmix := ProbabilityTheory.integral_pi_unitCubeMeasure_eq_sum
    (partRect k hk) (iUnion_partRect_eq_unitCube hk) (volume_inter_partRect_eq_zero hk) hint_wc
  have hper_kappa : ∀ κ ∈ goodKappaSet n k,
      ∑ i : Fin k,
        (if 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card then (1 / 31 : ℝ) * (3 / 10 : ℝ) else 0) ≤
      ∫ x, worstXOptLength x ∂P_κ κ := fun κ hκ ↦ by
    let E_nice : Set (Fin n → R2) := {x | goodNicePred hk κ x}
    have hE_meas : MeasurableSet E_nice := by
      have heq : E_nice = ⋂ r : Fin 5,
          (fun x : Fin n → R2 ↦ fun i : Fin (cellFinset κ (r.castAdd k)).card ↦
            x (cellOrderEquiv κ (r.castAdd k) i).1) ⁻¹'
          {z | (partRect k hk (r.castAdd k)).IsNice z} := by ext x; simp [E_nice, goodNicePred]
      rw [heq]; exact MeasurableSet.iInter fun r ↦
        (measurableSet_isNice _).preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hint_wc_κ : Integrable worstXOptLength (P_κ κ) :=
      ProbabilityTheory.integrable_pi_rect_uniformMeasure (partRect k hk)
        (iUnion_partRect_eq_unitCube hk) (volume_inter_partRect_eq_zero hk) hint_wc κ
    have hint_ind : Integrable (E_nice.indicator (stripPairSum κ)) (P_κ κ) := by
      refine Integrable.mono' (hint_wc_κ.add (integrable_const 1))
        ((Finset.measurable_sum Finset.univ fun i _ ↦ by
          split_ifs
          · exact Continuous.measurable (by fun_prop)
          · exact measurable_const).aestronglyMeasurable.indicator hE_meas) ?_
      filter_upwards [ae_good_under_pi_partRect hk κ] with x hx
      rw [Real.norm_of_nonneg (indicator_nonneg (fun y _ ↦ stripPairSum_nonneg κ y) x)]
      by_cases hxn : x ∈ E_nice
      · rw [indicator_of_mem hxn]
        exact (stripPairSum_le_worstXOptLength hk (by omega) hκ hx.1 hx.2.1 hx.2.2.1
          hx.2.2.2 hxn).trans (le_add_of_nonneg_right zero_le_one)
      · rw [indicator_of_notMem hxn]; dsimp only [Pi.add_apply]
        linarith [worstXOptLength_nonneg x]
    have hle_wc :
        ∫ x, E_nice.indicator (stripPairSum κ) x ∂P_κ κ ≤ ∫ x, worstXOptLength x ∂P_κ κ := by
      refine integral_mono_ae hint_ind hint_wc_κ ?_
      filter_upwards [ae_good_under_pi_partRect hk κ] with x hx
      by_cases hxn : x ∈ E_nice
      · rw [indicator_of_mem hxn]
        exact stripPairSum_le_worstXOptLength hk (by omega) hκ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hxn
      · rw [indicator_of_notMem hxn]; exact worstXOptLength_nonneg x
    let term : Fin k → (Fin n → R2) → ℝ := fun i y ↦
      if h : 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card then
        let emb := (cellFinset κ (Fin.natAdd 5 i)).orderEmbOfFin rfl
        |y (emb ⟨0, by omega⟩) 1 - y (emb ⟨1, by omega⟩) 1| else 0
    have hsum_ind : ∫ x, E_nice.indicator (stripPairSum κ) x ∂P_κ κ =
        ∑ i : Fin k, ∫ x, E_nice.indicator (term i) x ∂P_κ κ := by
      have heq_fn : E_nice.indicator (stripPairSum κ) =
          fun x ↦ ∑ i : Fin k, E_nice.indicator (term i) x := by
        ext x; by_cases hxn : x ∈ E_nice <;> simp [hxn, stripPairSum, term]
      rw [heq_fn, MeasureTheory.integral_finsetSum]
      intro i _; dsimp only [term]; split_ifs with h2
      · let emb := (cellFinset κ (Fin.natAdd 5 i)).orderEmbOfFin rfl
        refine (Integrable.mono' (integrable_const 2) (by fun_prop) ?_).indicator hE_meas
        filter_upwards [ae_good_under_pi_partRect hk κ] with y hy
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have hb0 := (EuclideanSpace.mem_unitCube_iff.mp
          (partRect_subset_unitCube hk (κ (emb ⟨0, by omega⟩))
            ((partRect k hk (κ (emb ⟨0, by omega⟩))).interior_subset
              (hy.1 (emb ⟨0, by omega⟩))))) 1
        have hb1 := (EuclideanSpace.mem_unitCube_iff.mp
          (partRect_subset_unitCube hk (κ (emb ⟨1, by omega⟩))
            ((partRect k hk (κ (emb ⟨1, by omega⟩))).interior_subset
              (hy.1 (emb ⟨1, by omega⟩))))) 1
        rw [mem_Icc] at hb0 hb1
        have habs : |y (emb ⟨0, by omega⟩) 1 - y (emb ⟨1, by omega⟩) 1| ≤ 2 :=
          abs_le.mpr ⟨by linarith [hb0.1, hb1.2], by linarith [hb0.2, hb1.1]⟩
        linarith
      · simp
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hsum_ind.symm.trans_le hle_wc)
    dsimp only [term]; split_ifs with h2
    · exact strip_cond_expect_ge hk hκ i h2
    · simp
  have hwc_lb : (13 / 204600 : ℝ) * (n : ℝ) ≤ ∫ x, worstXOptLength x ∂P := by
    classical
    have hdrop : ∑ κ ∈ goodKappaSet n k, w κ * ∫ x, worstXOptLength x ∂P_κ κ ≤
        ∑ κ : Fin n → Fin (5 + k), w κ * ∫ x, worstXOptLength x ∂P_κ κ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun κ _ _ ↦
        mul_nonneg (hw_nn κ) (integral_nonneg fun x ↦ worstXOptLength_nonneg x)
    have hsum_exch : ∑ i : Fin k, (13 / 20 : ℝ) * ((1 / 31 : ℝ) * (3 / 10 : ℝ)) ≤
        ∑ κ ∈ goodKappaSet n k, w κ * ∑ i : Fin k,
          (if 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card
            then (1 / 31 : ℝ) * (3 / 10 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hrew : ∑ κ ∈ goodKappaSet n k, w κ *
          (if 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card then (1 / 31 : ℝ) * (3 / 10 : ℝ) else 0) =
          (∑ κ ∈ goodKappaSet n k with 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card, w κ) *
            ((1 / 31 : ℝ) * (3 / 10 : ℝ)) := by
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_; split_ifs <;> ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right (weight_strip_ge hn hk le_rfl i) (by norm_num)
    have hk_r : (n : ℝ) ≤ 11 * (k : ℝ) := by exact_mod_cast (by dsimp only [k]; omega : n ≤ 11 * k)
    calc (13 / 204600 : ℝ) * (n : ℝ)
        ≤ (k : ℝ) * ((13 / 20 : ℝ) * ((1 / 31 : ℝ) * (3 / 10 : ℝ))) := by linarith
      _ = ∑ _i : Fin k, (13 / 20 : ℝ) * ((1 / 31 : ℝ) * (3 / 10 : ℝ)) := by simp
      _ ≤ ∑ κ ∈ goodKappaSet n k, w κ * ∑ i : Fin k,
            (if 2 ≤ (cellFinset κ (Fin.natAdd 5 i)).card
              then (1 / 31 : ℝ) * (3 / 10 : ℝ) else 0) := hsum_exch
      _ ≤ ∑ κ ∈ goodKappaSet n k, w κ * ∫ x, worstXOptLength x ∂P_κ κ :=
            Finset.sum_le_sum fun κ hκ ↦ mul_le_mul_of_nonneg_left (hper_kappa κ hκ) (hw_nn κ)
      _ ≤ ∫ x, worstXOptLength x ∂P := hdrop.trans_eq hmix.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc (1 / 200000 : ℝ) * Real.sqrt (n : ℝ)
      ≤ ((13 / 204600 : ℝ) * (n : ℝ)) / (9 * Real.sqrt (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity), show (1 / 200000 : ℝ) * Real.sqrt (n : ℝ) *
          (9 * Real.sqrt (n : ℝ)) = (9 / 200000 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))
          by ring, Real.mul_self_sqrt hn_pos.le]; nlinarith
    _ ≤ (∫ x, worstXOptLength x ∂P) / (9 * Real.sqrt (n : ℝ)) :=
          div_le_div_of_nonneg_right hwc_lb (by positivity)
    _ ≤ ∫ x, xOptApproxRatio x ∂P := hratio_ge_wc

end AverageCaseBound

end Papers.arxiv_2302_11264
