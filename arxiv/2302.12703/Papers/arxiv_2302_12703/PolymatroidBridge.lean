module

public import Papers.arxiv_2302_12703.DiscretePolymatroid
public import PaperLib.Combinatorics.Polymatroid.Bases
public import PaperLib.Combinatorics.Polymatroid.Equiv

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Herzog, Takayuki Hibi, "Reflexive
   polytopes and discrete polymatroids", arXiv:2302.12703 (v1), https://arxiv.org/abs/2302.12703v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12703/README.md.
-/

/-!
# Equivalence of Discrete Polymatroids with `Polymatroid` and `BasePolymatroid`

Establishes the mutual inverse correspondence between discrete polymatroids `P ⊆ Fin d → ℕ`,
classical nonnegative polymatroids `Polymatroid (Fin d)` with ground set `Set.univ`, and signed
integer base polymatroids `BasePolymatroid (Fin d)`, deriving simultaneous chain tightness and
symmetric base exchange.

## Main declarations

- `Papers.arxiv_2302_12703.toPolymatroid`, `Papers.arxiv_2302_12703.ofPolymatroid`,
  `Papers.arxiv_2302_12703.toPolymatroid_discreteSet`,
  `Papers.arxiv_2302_12703.isDiscretePolymatroid_ofPolymatroid`,
  `Papers.arxiv_2302_12703.groundRank_ofPolymatroid`: bijection between discrete polymatroids on
  `Fin d` and rank functions of `Polymatroid (Fin d)` on `Set.univ`.
- `Papers.arxiv_2302_12703.toBasePolymatroid`,
  `Papers.arxiv_2302_12703.toBasePolymatroid_basesFinset`: bridge to `BasePolymatroid (Fin d)`.
- `Papers.arxiv_2302_12703.IsDiscretePolymatroid.exists_base_forall_sum_eq_chain` and
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.isBasePolymatroidSet`: simultaneous chain
  tightness and symmetric base exchange for `discreteBases P`.

## Source correspondence

- `main.tex` (`arXiv:2302.12703v1`, Section 1, lines 293, 361–366):
  correspondence between discrete polymatroids and submodular ground set rank functions, following
  J. Herzog and T. Hibi, *Discrete polymatroids*, J. Algebraic Combin. 16 (2002), 239–268
  (Theorem 3.4 and Theorem 4.1).

## Formalization Notes

None.
-/

public section

open Set Finset Function

namespace Papers.arxiv_2302_12703

section PolymatroidEquiv

/-- Classical `Polymatroid (Fin d)` associated to a discrete polymatroid `P` via `groundRank P`. -/
noncomputable def toPolymatroid {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) : Polymatroid (Fin d) :=
  Polymatroid.ofSetRank Set.univ Set.finite_univ
    (fun S ↦ groundRank P S.toFinite.toFinset)
    (by simp)
    (fun X Y hXY _ ↦ groundRank_mono P (by
      intro i hi; rw [Set.Finite.mem_toFinset] at hi ⊢; exact hXY hi))
    (fun X Y _ _ ↦ by
      have h1 : (X ∩ Y).toFinite.toFinset = X.toFinite.toFinset ∩ Y.toFinite.toFinset := by
        ext i; simp
      have h2 : (X ∪ Y).toFinite.toFinset = X.toFinite.toFinset ∪ Y.toFinite.toFinset := by
        ext i; simp
      rw [h1, h2]
      exact hP.groundRank_submod _ _)

/-- Ground set of `toPolymatroid hP` is `Set.univ`. -/
@[simp, grind =] theorem toPolymatroid_ground {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) : (toPolymatroid hP).E = Set.univ := by rfl

/-- Rank function of `toPolymatroid hP` on finite sets agrees with `groundRank P`. -/
@[simp, grind =] theorem toPolymatroid_rk {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (X : Finset (Fin d)) :
    (toPolymatroid hP).rk (X : Set (Fin d)) = groundRank P X := by
  simp only [toPolymatroid, Polymatroid.ofSetRank_rk, Set.inter_univ]
  congr 1; ext i; simp

/-- The discrete independent set `(toPolymatroid hP).discreteSet` coincides with `P`. -/
@[simp, grind =] theorem toPolymatroid_discreteSet {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) :
    (toPolymatroid hP).discreteSet = (P : Set (Fin d → ℕ)) := by
  ext u
  rw [Polymatroid.mem_discreteSet_iff, toPolymatroid_ground, Finset.mem_coe]
  simp only [toPolymatroid_rk]
  exact ⟨fun h ↦ hP.mem_of_forall_sum_le_groundRank h.2,
    fun hu ↦ ⟨fun _ he ↦ (he (Set.mem_univ _)).elim, fun X ↦ sum_le_groundRank hu X⟩⟩

/-- Convert a `Polymatroid (Fin d)` to the finite set of integer vectors in `pm.discreteSet`. -/
noncomputable def ofPolymatroid {d : ℕ} (pm : Polymatroid (Fin d)) : Finset (Fin d → ℕ) := by
  classical
  exact (Fintype.piFinset fun i : Fin d ↦ Finset.range (pm.rk {i} + 1)).filter
    fun u ↦ u ∈ pm.discreteSet

/-- Membership characterization for `ofPolymatroid pm`. -/
@[simp, grind =] theorem mem_ofPolymatroid_iff {d : ℕ} {pm : Polymatroid (Fin d)}
    {u : Fin d → ℕ} : u ∈ ofPolymatroid pm ↔ u ∈ pm.discreteSet := by
  classical
  simp only [ofPolymatroid, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun hu i ↦ pm.discreteSet_apply_le_rk_singleton hu i

/-- `ofPolymatroid pm` is a discrete polymatroid whenever `pm.E = Set.univ`. -/
theorem isDiscretePolymatroid_ofPolymatroid {d : ℕ} (pm : Polymatroid (Fin d))
    (hE : pm.E = Set.univ) : IsDiscretePolymatroid (ofPolymatroid pm) := by
  rw [isDiscretePolymatroid_def]
  refine ⟨⟨0, mem_ofPolymatroid_iff.mpr pm.zero_mem_discreteSet⟩,
    fun u hu v hvu ↦ mem_ofPolymatroid_iff.mpr ?_, fun u hu v hv hlt ↦ ?_⟩
  · rw [mem_ofPolymatroid_iff] at hu
    refine ⟨fun i hi ↦ (hE ▸ hi) (Set.mem_univ i) |>.elim, fun X ↦ ?_⟩
    exact (Finset.sum_le_sum fun i _ ↦ hvu i).trans (hu.2 X)
  · rw [mem_ofPolymatroid_iff] at hu hv
    classical
    let U := Finset.univ.powerset.filter fun S ↦ ∑ i ∈ S, u i = pm.rk (S : Set (Fin d))
    let T := U.biUnion id
    have hT_tight : ∑ i ∈ T, u i = pm.rk (T : Set (Fin d)) := by
      have aux : ∀ F : Finset (Finset (Fin d)), F ⊆ U →
          ∑ i ∈ F.biUnion id, u i = pm.rk ((F.biUnion id : Finset (Fin d)) : Set (Fin d)) := by
        intro F hFU
        induction F using Finset.induction_on with
        | empty => simp
        | @insert A F' _ ih =>
          rw [Finset.biUnion_insert]
          have hA : ∑ i ∈ A, u i = pm.rk (A : Set (Fin d)) :=
            (Finset.mem_filter.mp (hFU (Finset.mem_insert_self A F'))).2
          have hF' := ih (fun X hX ↦ hFU (Finset.mem_insert_of_mem hX))
          have hsub := pm.rk_submod (A : Set (Fin d))
            ((F'.biUnion id : Finset (Fin d)) : Set (Fin d))
          have hI : ∑ i ∈ A ∩ F'.biUnion id, u i ≤
              pm.rk ((A : Set (Fin d)) ∩ (F'.biUnion id : Finset (Fin d))) := by
            rw [← Finset.coe_inter]; exact hu.2 _
          have hU' : ∑ i ∈ A ∪ F'.biUnion id, u i ≤
              pm.rk ((A : Set (Fin d)) ∪ (F'.biUnion id : Finset (Fin d))) := by
            rw [← Finset.coe_union]; exact hu.2 _
          have hadd := Finset.sum_union_inter (f := u) (s₁ := A) (s₂ := F'.biUnion id)
          simp only [id_eq] at hF' hsub hI hU' hadd ⊢
          rw [Finset.coe_union]
          omega
      exact aux U (Finset.Subset.refl U)
    have h_univ_sub : ∑ i ∈ T, v i ≤ ∑ i ∈ T, u i := by
      rw [hT_tight]; exact hv.2 T
    have hex : ∃ i ∈ Finset.univ \ T, u i < v i := by
      by_contra! hle
      have hcompl : ∑ i ∈ Finset.univ \ T, v i ≤ ∑ i ∈ Finset.univ \ T, u i :=
        Finset.sum_le_sum fun i hi ↦ hle i hi
      have h1 := Finset.sum_union_inter (f := v) (s₁ := T) (s₂ := Finset.univ \ T)
      have h2 := Finset.sum_union_inter (f := u) (s₁ := T) (s₂ := Finset.univ \ T)
      have hdisj : T ∩ (Finset.univ \ T) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        disjoint_sdiff_self_right
      have hunion : T ∪ (Finset.univ \ T) = Finset.univ := by ext i; simp
      rw [hdisj, hunion, Finset.sum_empty, add_zero] at h1 h2
      omega
    obtain ⟨i, hiT, hi_lt⟩ := hex
    have hiT' : i ∉ T := (Finset.mem_sdiff.mp hiT).2
    refine ⟨i, hi_lt, mem_ofPolymatroid_iff.mpr
      ⟨fun e he ↦ (hE ▸ he) (Set.mem_univ e) |>.elim, fun X ↦ ?_⟩⟩
    by_cases hiX : i ∈ X
    · have hnt : ∑ j ∈ X, u j ≠ pm.rk (X : Set (Fin d)) := fun heq ↦ by
        have hXU : X ∈ U :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ X), heq⟩
        exact hiT' (Finset.subset_biUnion_of_mem id hXU hiX)
      have hlt_rk : ∑ j ∈ X, u j < pm.rk (X : Set (Fin d)) := lt_of_le_of_ne (hu.2 X) hnt
      have hsum : ∑ j ∈ X, (u + unitVec d i) j = (∑ j ∈ X, u j) + 1 := by
        simp [Finset.sum_add_distrib, hiX]
      omega
    · have hsum : ∑ j ∈ X, (u + unitVec d i) j = ∑ j ∈ X, u j := by
        simp [Finset.sum_add_distrib, hiX]
      rw [hsum]
      exact hu.2 X

/-- Ground rank of `ofPolymatroid pm` agrees with `pm.rk` when `pm.E = Set.univ`. -/
@[simp, grind =] theorem groundRank_ofPolymatroid {d : ℕ} (pm : Polymatroid (Fin d))
    (hE : pm.E = Set.univ) (X : Finset (Fin d)) :
    groundRank (ofPolymatroid pm) X = pm.rk (X : Set (Fin d)) := by
  refine le_antisymm ?_ ?_
  · rw [groundRank_def]
    exact Finset.sup_le fun u hu ↦ (mem_ofPolymatroid_iff.mp hu).2 X
  · obtain ⟨a, ha, hasum⟩ :=
      pm.exists_mem_bases_sum_eq_rk (hE ▸ Set.subset_univ (X : Set (Fin d)))
    have ha_mem : a ∈ ofPolymatroid pm :=
      mem_ofPolymatroid_iff.mpr (pm.bases_subset_discreteSet ha)
    have hfin_eq :
        (pm.finite_ground.subset (hE ▸ Set.subset_univ (X : Set (Fin d)))).toFinset = X := by
      ext i; simp
    rw [hfin_eq] at hasum
    exact hasum ▸ sum_le_groundRank ha_mem X

/-- Signed `BasePolymatroid` associated to a discrete polymatroid `P`, with
`basesFinset = (discreteBases P).image natToInt`. -/
noncomputable def toBasePolymatroid {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) : BasePolymatroid (Fin d) :=
  (toPolymatroid hP).toBasePolymatroid

/-- Ground set of `toBasePolymatroid hP` is `Finset.univ`. -/
@[simp, grind =] theorem toBasePolymatroid_E {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) : (toBasePolymatroid hP).E = Finset.univ := by
  ext i; simp [toBasePolymatroid]

/-- Rank of `toBasePolymatroid hP` equals `(groundRank P X : ℤ)`. -/
@[simp, grind =] theorem toBasePolymatroid_rk {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (X : Finset (Fin d)) :
    (toBasePolymatroid hP).rk X = (groundRank P X : ℤ) := by
  simp [toBasePolymatroid]

/-- Base finset of `toBasePolymatroid hP` is `(discreteBases P).image natToInt`. -/
@[simp, grind =] theorem toBasePolymatroid_basesFinset {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) :
    (toBasePolymatroid hP).basesFinset = (discreteBases P).image natToInt := by
  ext a
  rw [BasePolymatroid.mem_basesFinset_iff, BasePolymatroid.isBase_def, toBasePolymatroid_E,
    Finset.mem_image]
  constructor
  · rintro ⟨-, hsub, htot⟩
    have hbase : (toPolymatroid hP).toBasePolymatroid.IsBase a :=
      (BasePolymatroid.isBase_def (toBasePolymatroid hP) a).mpr
        ⟨fun _ he ↦ by
            change _ ∉ (toBasePolymatroid hP).E at he
            rw [toBasePolymatroid_E] at he; simp at he,
          fun X hX ↦ by
            change X ⊆ (toBasePolymatroid hP).E at hX
            rw [toBasePolymatroid_E] at hX
            exact hsub X hX,
          by
            rw [toBasePolymatroid_E]
            exact htot⟩
    have hnn : ∀ i : Fin d, 0 ≤ a i := Polymatroid.toBasePolymatroid_isBase_nonneg hbase
    let u : Fin d → ℕ := fun i ↦ (a i).toNat
    have hau : natToInt u = a := funext fun i ↦ by
      rw [natToInt_apply]; exact Int.toNat_of_nonneg (hnn i)
    refine ⟨u, mem_discreteBases_iff.mpr ⟨hP.mem_of_forall_sum_le_groundRank fun X ↦ ?_, ?_⟩, hau⟩
    · have hX := hsub X (Finset.subset_univ X)
      rw [toBasePolymatroid_rk, ← hau] at hX
      simpa only [natToInt_apply, ← Nat.cast_sum, Nat.cast_le] using hX
    · have ht := htot
      rw [toBasePolymatroid_rk, ← hau] at ht
      simpa only [natToInt_apply, ← Nat.cast_sum, Nat.cast_inj] using ht
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨huP, hutot⟩ := mem_discreteBases_iff.mp hu
    refine ⟨fun _ he ↦ by simp at he, fun X _ ↦ ?_, ?_⟩
    · rw [toBasePolymatroid_rk]
      simpa only [natToInt_apply, ← Nat.cast_sum, Nat.cast_le] using sum_le_groundRank huP X
    · rw [toBasePolymatroid_rk]
      simpa only [natToInt_apply, ← Nat.cast_sum, Nat.cast_inj] using hutot

/-- Simultaneous chain tightness for discrete polymatroids: for any monotone chain
`S : Fin m → Finset (Fin d)`, there is a base `b ∈ discreteBases P` simultaneously attaining
`∑ i ∈ S r, b i = groundRank P (S r)` for all `r : Fin m`. -/
theorem IsDiscretePolymatroid.exists_base_forall_sum_eq_chain {d m : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (S : Fin m → Finset (Fin d)) (hmono : Monotone S) :
    ∃ b ∈ discreteBases P, ∀ r : Fin m, ∑ i ∈ S r, b i = groundRank P (S r) := by
  obtain ⟨a, ha, htight⟩ := (toBasePolymatroid hP).exists_isBase_forall_isTight_chain S hmono
    fun _ ↦ by rw [toBasePolymatroid_E]; exact Finset.subset_univ _
  rw [toBasePolymatroid_basesFinset] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  refine ⟨b, hb, fun r ↦ ?_⟩
  have hr := (htight r).2
  rw [toBasePolymatroid_rk] at hr
  simpa only [natToInt_apply, ← Nat.cast_sum, Nat.cast_inj] using hr

/-- Symmetric base exchange for discrete polymatroids: `(discreteBases P).image natToInt` forms a
base polymatroid set on `Finset.univ`. -/
theorem IsDiscretePolymatroid.isBasePolymatroidSet {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) :
    BasePolymatroid.IsBasePolymatroidSet Finset.univ ((discreteBases P).image natToInt) := by
  rw [← toBasePolymatroid_basesFinset hP, ← toBasePolymatroid_E hP]
  exact (toBasePolymatroid hP).isBasePolymatroidSet_basesFinset

end PolymatroidEquiv

end Papers.arxiv_2302_12703
