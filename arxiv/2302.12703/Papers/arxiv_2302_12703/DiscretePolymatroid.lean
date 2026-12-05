module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope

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
# Discrete Polymatroids, Bases, Base Exchange, and Submodularity

Formalizes discrete polymatroids on `Fin d`, their ground set rank function, maximal bases, the
discrete base exchange lemma, rank submodularity, and rank-inequality membership recovery.

## Main declarations

- `Papers.arxiv_2302_12703.natToInt`, `Papers.arxiv_2302_12703.natToEuclidean`,
  `Papers.arxiv_2302_12703.unitVec`: lattice coordinate embeddings and canonical unit vectors.
- `Papers.arxiv_2302_12703.IsDiscretePolymatroid`: discrete polymatroids as nonempty, downward
  closed finite subsets of `Fin d → ℕ` satisfying the integer augmentation axiom.
- `Papers.arxiv_2302_12703.groundRank`: ground set rank function
  `ρ_P(X) = max_{u ∈ P} ∑_{i ∈ X} u_i`.
- `Papers.arxiv_2302_12703.discreteBases`: maximal-sum elements (bases) of a discrete polymatroid,
  with order-maximality characterization `IsDiscretePolymatroid.mem_discreteBases_iff_maximal` and
  stepwise base exchange `IsDiscretePolymatroid.basis_exchange_step`.
- `Papers.arxiv_2302_12703.IsDiscretePolymatroid.groundRank_submod` and
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.mem_of_forall_sum_le_groundRank`: submodularity
  of `groundRank` and complete recovery of `P` from its rank inequalities.

## Source correspondence

- `main.tex` (`arXiv:2302.12703v1`, Section 1, line 293, and
  Section 2, line 377): canonical unit vectors `e_i`, discrete polymatroids, ground set rank
  function `ρ_P`, bases, and cited background from J. Herzog and T. Hibi, *Discrete polymatroids*,
  J. Algebraic Combin. 16 (2002), 239–268 (Definition 2.1, Theorem 2.3, and Theorem 3.4).

## Formalization Notes

None.
-/

public section

open Set Finset Function

namespace Papers.arxiv_2302_12703

/-! ### 1. Coordinate embeddings and canonical unit vectors -/

section Embeddings

/-- Cast a nonnegative integer lattice coordinate vector `Fin d → ℕ` to `Fin d → ℤ`. -/
def natToInt {d : ℕ} (u : Fin d → ℕ) : Fin d → ℤ := fun i ↦ (u i : ℤ)

/-- Definitional unfolding of `natToInt`. -/
theorem natToInt_def {d : ℕ} (u : Fin d → ℕ) : natToInt u = fun i ↦ (u i : ℤ) := by rfl

/-- Coordinatewise evaluation of `natToInt`. -/
@[simp, grind =] theorem natToInt_apply {d : ℕ} (u : Fin d → ℕ) (i : Fin d) :
    natToInt u i = (u i : ℤ) := by rfl

/-- Injectivity of `natToInt`. -/
theorem natToInt_injective (d : ℕ) : Function.Injective (natToInt (d := d)) :=
  fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)

/-- Equality characterization for `natToInt`. -/
@[simp, grind =] theorem natToInt_eq_iff {d : ℕ} {u v : Fin d → ℕ} :
    natToInt u = natToInt v ↔ u = v := (natToInt_injective d).eq_iff

/-- Embed a nonnegative lattice vector `Fin d → ℕ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def natToEuclidean {d : ℕ} (u : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) :=
  AlgebraicGeometry.intToEuclidean d (natToInt u)

/-- Definitional unfolding of `natToEuclidean`. -/
theorem natToEuclidean_def {d : ℕ} (u : Fin d → ℕ) :
    natToEuclidean u = AlgebraicGeometry.intToEuclidean d (natToInt u) := by rfl

/-- Coordinatewise evaluation of `natToEuclidean`. -/
@[simp, grind =] theorem natToEuclidean_apply {d : ℕ} (u : Fin d → ℕ) (i : Fin d) :
    (natToEuclidean u) i = (u i : ℝ) := by simp [natToEuclidean_def]

/-- Injectivity of `natToEuclidean`. -/
theorem natToEuclidean_injective (d : ℕ) : Function.Injective (natToEuclidean (d := d)) :=
  (AlgebraicGeometry.intToEuclidean_injective d).comp (natToInt_injective d)

/-- Equality characterization for `natToEuclidean`. -/
@[simp, grind =] theorem natToEuclidean_eq_iff {d : ℕ} {u v : Fin d → ℕ} :
    natToEuclidean u = natToEuclidean v ↔ u = v := (natToEuclidean_injective d).eq_iff

/-- `natToEuclidean 0 = 0`. -/
@[simp, grind =] theorem natToEuclidean_zero (d : ℕ) : natToEuclidean (0 : Fin d → ℕ) = 0 := by
  ext i; simp

/-- Additivity of `natToEuclidean`. -/
@[simp] theorem natToEuclidean_add {d : ℕ} (u v : Fin d → ℕ) :
    natToEuclidean (u + v) = natToEuclidean u + natToEuclidean v := by
  ext i; simp

/-- The `i`-th canonical unit vector `e_i` in `Fin d → ℕ`. -/
def unitVec (d : ℕ) (i : Fin d) : Fin d → ℕ := Pi.single i 1

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def (d : ℕ) (i : Fin d) : unitVec d i = Pi.single i 1 := by rfl

/-- Coordinatewise evaluation of `unitVec`. -/
@[simp, grind =] theorem unitVec_apply (d : ℕ) (i j : Fin d) :
    unitVec d i j = if j = i then 1 else 0 := by
  by_cases hji : j = i <;> simp [unitVec_def, hji]

/-- Embedding `unitVec d i` into `EuclideanSpace ℝ (Fin d)` gives `EuclideanSpace.single i 1`. -/
@[simp] theorem natToEuclidean_unitVec (d : ℕ) (i : Fin d) :
    natToEuclidean (unitVec d i) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [natToEuclidean_apply, unitVec_apply, PiLp.single_apply]
  split_ifs <;> simp

end Embeddings

/-! ### 2. Discrete polymatroids, bases, and rank function -/

section DiscretePolymatroid

/-- A finite set `P ⊆ Fin d → ℕ` is a discrete polymatroid if it is nonempty, downward closed under
the coordinatewise order, and satisfies the integer augmentation property: whenever `u, v ∈ P`
satisfy `∑ i, u i < ∑ i, v i`, there exists `i` with `u i < v i` and `u + unitVec d i ∈ P`. -/
def IsDiscretePolymatroid {d : ℕ} (P : Finset (Fin d → ℕ)) : Prop :=
  P.Nonempty ∧
    (∀ u ∈ P, ∀ v : Fin d → ℕ, (∀ i, v i ≤ u i) → v ∈ P) ∧
    (∀ u ∈ P, ∀ v ∈ P, (∑ i, u i) < (∑ i, v i) →
      ∃ i : Fin d, u i < v i ∧ u + unitVec d i ∈ P)

/-- Definitional unfolding of `IsDiscretePolymatroid`. -/
theorem isDiscretePolymatroid_def {d : ℕ} (P : Finset (Fin d → ℕ)) :
    IsDiscretePolymatroid P ↔
      P.Nonempty ∧
      (∀ u ∈ P, ∀ v : Fin d → ℕ, (∀ i, v i ≤ u i) → v ∈ P) ∧
      (∀ u ∈ P, ∀ v ∈ P, (∑ i, u i) < (∑ i, v i) →
        ∃ i : Fin d, u i < v i ∧ u + unitVec d i ∈ P) := by rfl

/-- Characterization of `IsDiscretePolymatroid`. -/
@[grind =] theorem isDiscretePolymatroid_iff {d : ℕ} {P : Finset (Fin d → ℕ)} :
    IsDiscretePolymatroid P ↔
      P.Nonempty ∧
      (∀ u ∈ P, ∀ v : Fin d → ℕ, (∀ i, v i ≤ u i) → v ∈ P) ∧
      (∀ u ∈ P, ∀ v ∈ P, (∑ i, u i) < (∑ i, v i) →
        ∃ i : Fin d, u i < v i ∧ u + unitVec d i ∈ P) := by rfl

/-- Every discrete polymatroid contains the zero vector `0`. -/
theorem IsDiscretePolymatroid.zero_mem {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) : (0 : Fin d → ℕ) ∈ P := by
  obtain ⟨u, hu⟩ := hP.1
  exact hP.2.1 u hu 0 (fun _ ↦ Nat.zero_le _)

/-- Downward closure of a discrete polymatroid. -/
theorem IsDiscretePolymatroid.mem_of_le {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {u v : Fin d → ℕ} (hu : u ∈ P) (hvu : ∀ i, v i ≤ u i) :
    v ∈ P := hP.2.1 u hu v hvu

/-- Augmentation property of a discrete polymatroid. -/
theorem IsDiscretePolymatroid.augment {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {u v : Fin d → ℕ} (hu : u ∈ P) (hv : v ∈ P)
    (hsum : (∑ i, u i) < ∑ i, v i) : ∃ i : Fin d, u i < v i ∧ u + unitVec d i ∈ P :=
  hP.2.2 u hu v hv hsum

/-- The ground set rank function `groundRank P X = max_{u ∈ P} ∑ i ∈ X, u i`. -/
def groundRank {d : ℕ} (P : Finset (Fin d → ℕ)) (X : Finset (Fin d)) : ℕ :=
  P.sup (fun u ↦ ∑ i ∈ X, u i)

/-- Definitional unfolding of `groundRank`. -/
theorem groundRank_def {d : ℕ} (P : Finset (Fin d → ℕ)) (X : Finset (Fin d)) :
    groundRank P X = P.sup (fun u ↦ ∑ i ∈ X, u i) := by rfl

/-- The empty subset has ground rank `0`. -/
@[simp, grind =] theorem groundRank_empty {d : ℕ} (P : Finset (Fin d → ℕ)) :
    groundRank P ∅ = 0 := by simp [groundRank_def]

/-- Ground rank is monotone in the subset `X`. -/
theorem groundRank_mono {d : ℕ} (P : Finset (Fin d → ℕ)) : Monotone (groundRank P) :=
  fun _ _ hXY ↦ Finset.sup_mono_fun fun _ _ ↦ Finset.sum_le_sum_of_subset hXY

/-- Every element `u ∈ P` satisfies `∑ i ∈ X, u i ≤ groundRank P X`. -/
theorem sum_le_groundRank {d : ℕ} {P : Finset (Fin d → ℕ)} {u : Fin d → ℕ} (hu : u ∈ P)
    (X : Finset (Fin d)) : ∑ i ∈ X, u i ≤ groundRank P X :=
  Finset.le_sup (f := fun v ↦ ∑ i ∈ X, v i) hu

/-- If `P` is nonempty, every subset `X` attains `groundRank P X` at some `u ∈ P`. -/
theorem exists_mem_sum_eq_groundRank {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : P.Nonempty)
    (X : Finset (Fin d)) : ∃ u ∈ P, ∑ i ∈ X, u i = groundRank P X := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup P hP (fun v ↦ ∑ i ∈ X, v i)
  exact ⟨u, hu, hmax.symm⟩

/-- The finite set of bases of `P`, consisting of all `u ∈ P` attaining maximum coordinate sum
`groundRank P Finset.univ`. -/
def discreteBases {d : ℕ} (P : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  P.filter (fun u ↦ ∑ i, u i = groundRank P Finset.univ)

/-- Definitional unfolding of `discreteBases`. -/
theorem discreteBases_def {d : ℕ} (P : Finset (Fin d → ℕ)) :
    discreteBases P = P.filter (fun u ↦ ∑ i, u i = groundRank P Finset.univ) := by rfl

/-- Membership characterization for `discreteBases P`. -/
@[simp, grind =] theorem mem_discreteBases_iff {d : ℕ} {P : Finset (Fin d → ℕ)} {u : Fin d → ℕ} :
    u ∈ discreteBases P ↔ u ∈ P ∧ ∑ i, u i = groundRank P Finset.univ := by
  simp [discreteBases_def]

/-- Every base belongs to `P`. -/
theorem discreteBases_subset {d : ℕ} (P : Finset (Fin d → ℕ)) : discreteBases P ⊆ P :=
  Finset.filter_subset _ P

/-- Every discrete polymatroid has a nonempty set of bases. -/
theorem IsDiscretePolymatroid.discreteBases_nonempty {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) : (discreteBases P).Nonempty := by
  obtain ⟨u, hu, hsum⟩ := exists_mem_sum_eq_groundRank hP.1 Finset.univ
  exact ⟨u, mem_discreteBases_iff.mpr ⟨hu, hsum⟩⟩

/-- Every element `u ∈ P` of a discrete polymatroid is componentwise bounded by a base
`b ∈ discreteBases P`. -/
theorem IsDiscretePolymatroid.exists_base_ge {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {u : Fin d → ℕ} (hu : u ∈ P) :
    ∃ b ∈ discreteBases P, ∀ i, u i ≤ b i := by
  have aux : ∀ n : ℕ, ∀ w ∈ P, groundRank P Finset.univ - (∑ i, w i) = n →
      (∀ i, u i ≤ w i) → ∃ b ∈ discreteBases P, ∀ i, u i ≤ b i := by
    intro n
    induction n with
    | zero =>
      intro w hw hdiff hle
      have hsum_le : ∑ i, w i ≤ groundRank P Finset.univ := sum_le_groundRank hw Finset.univ
      exact ⟨w, mem_discreteBases_iff.mpr ⟨hw, by omega⟩, hle⟩
    | succ n ih =>
      intro w hw hdiff hle
      obtain ⟨v, hv, hvsum⟩ := exists_mem_sum_eq_groundRank hP.1 Finset.univ
      have hlt : ∑ i, w i < ∑ i, v i := by omega
      obtain ⟨i₀, _, hw'⟩ := hP.augment hw hv hlt
      refine ih (w + unitVec d i₀) hw' ?_ fun j ↦ (hle j).trans (by simp)
      have hadd : ∑ j, (w + unitVec d i₀) j = (∑ j, w j) + 1 := by
        simp [Finset.sum_add_distrib]
      have hle' : ∑ j, (w + unitVec d i₀) j ≤ groundRank P Finset.univ :=
        sum_le_groundRank hw' Finset.univ
      omega
  exact aux (groundRank P Finset.univ - ∑ i, u i) u hu rfl (fun _ ↦ le_rfl)

/-- An element `u ∈ P` of a discrete polymatroid belongs to `discreteBases P` if and only if it is
maximal in `P` with respect to the coordinatewise order. -/
theorem IsDiscretePolymatroid.mem_discreteBases_iff_maximal {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {u : Fin d → ℕ} (hu : u ∈ P) :
    u ∈ discreteBases P ↔ ∀ v ∈ P, (∀ i, u i ≤ v i) → v = u := by
  refine ⟨fun hb v hv huv ↦ funext fun i ↦ ?_, fun hmax ↦ ?_⟩
  · by_contra hne
    have hlt : u i < v i := lt_of_le_of_ne (huv i) (Ne.symm hne)
    have hsum_lt : ∑ j, u j < ∑ j, v j :=
      Finset.sum_lt_sum (fun j _ ↦ huv j) ⟨i, Finset.mem_univ i, hlt⟩
    have := sum_le_groundRank hv Finset.univ
    have := (mem_discreteBases_iff.mp hb).2
    omega
  · obtain ⟨b, hb, hub⟩ := hP.exists_base_ge hu
    have := hmax b (discreteBases_subset P hb) hub
    rwa [this] at hb

/-- Every subset `X` attains `groundRank P X` at a base `b ∈ discreteBases P`. -/
theorem IsDiscretePolymatroid.exists_base_sum_eq_groundRank {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (X : Finset (Fin d)) :
    ∃ b ∈ discreteBases P, ∑ i ∈ X, b i = groundRank P X := by
  obtain ⟨u, hu, husum⟩ := exists_mem_sum_eq_groundRank hP.1 X
  obtain ⟨b, hb, hub⟩ := hP.exists_base_ge hu
  refine ⟨b, hb, le_antisymm (sum_le_groundRank (discreteBases_subset P hb) X) ?_⟩
  rw [← husum]
  exact Finset.sum_le_sum fun i _ ↦ hub i

/-- Base exchange for discrete polymatroids: for bases `a, b ∈ discreteBases P` and a coordinate `i`
with `b i < a i`, there exists `j` with `a j < b j` such that updating `b` by `+1` at `i` and `-1`
at `j` yields a base in `discreteBases P`. -/
theorem IsDiscretePolymatroid.basis_exchange_step {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {a b : Fin d → ℕ} (ha : a ∈ discreteBases P)
    (hb : b ∈ discreteBases P) {i : Fin d} (hbi : b i < a i) :
    ∃ j : Fin d, a j < b j ∧
      (fun k ↦ if k = i then b i + 1 else if k = j then b j - 1 else b k) ∈ discreteBases P := by
  have haP : a ∈ P := discreteBases_subset P ha
  have hbP : b ∈ P := discreteBases_subset P hb
  let w₀ : Fin d → ℕ := (fun k ↦ min (a k) (b k)) + unitVec d i
  have hw₀_le_a : ∀ k, w₀ k ≤ a k := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [w₀, Nat.min_eq_right hbi.le]; omega
    · simp [w₀, hki]
  have hw₀_P : w₀ ∈ P := hP.mem_of_le haP hw₀_le_a
  have hstep : ∀ (n : ℕ) (w : Fin d → ℕ), w ∈ P →
      (groundRank P Finset.univ - ∑ k, w k = n) →
      (w i = b i + 1) → (∀ k ≠ i, w k ≤ b k) → (∀ k ≠ i, min (a k) (b k) ≤ w k) →
      ∃ b' ∈ discreteBases P, b' i = b i + 1 ∧
        (∀ k ≠ i, b' k ≤ b k) ∧ (∀ k ≠ i, min (a k) (b k) ≤ b' k) := by
    intro n
    induction n with
    | zero =>
      intro w hw hdiff hwi hw_le hw_ge
      have hle_rk := sum_le_groundRank hw Finset.univ
      exact ⟨w, mem_discreteBases_iff.mpr ⟨hw, by omega⟩, hwi, hw_le, hw_ge⟩
    | succ n ih =>
      intro w hw hdiff hwi hw_le hw_ge
      have hlt : ∑ k, w k < ∑ k, b k := by
        have := (mem_discreteBases_iff.mp hb).2; omega
      obtain ⟨r, hwr, hwrP⟩ := hP.augment hw hbP hlt
      have hri : r ≠ i := fun h ↦ by subst h; omega
      refine ih (w + unitVec d r) hwrP ?_ ?_ ?_ ?_
      · have hadd : ∑ k, (w + unitVec d r) k = (∑ k, w k) + 1 := by
          simp [Finset.sum_add_distrib]
        have hle_rk := sum_le_groundRank hwrP Finset.univ
        omega
      · simp [hri.symm, hwi]
      · intro k hki
        by_cases hkr : k = r
        · subst hkr; simp only [Pi.add_apply, unitVec_apply, ↓reduceIte]; omega
        · simp [hkr, hw_le k hki]
      · intro k hki
        exact (hw_ge k hki).trans (by simp)
  obtain ⟨b', hb', hb'i, hb'le, hb'ge⟩ := hstep (groundRank P Finset.univ - ∑ k, w₀ k) w₀ hw₀_P rfl
    (by simp [w₀, Nat.min_eq_right hbi.le])
    (fun k hki ↦ by simp [w₀, hki])
    (fun k hki ↦ by simp [w₀, hki])
  have hsum_diff : ∑ k ∈ Finset.univ.erase i, b' k + 1 = ∑ k ∈ Finset.univ.erase i, b k := by
    have hb'_sum := (mem_discreteBases_iff.mp hb').2
    have hb_sum := (mem_discreteBases_iff.mp hb).2
    rw [← Finset.add_sum_erase Finset.univ b' (Finset.mem_univ i), hb'i] at hb'_sum
    rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)] at hb_sum
    omega
  have hex_j : ∃ j ∈ Finset.univ.erase i, b' j < b j := by
    by_contra! hall
    have hle := Finset.sum_le_sum hall
    omega
  obtain ⟨j, hj_mem, hjb⟩ := hex_j
  have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
  have haj : a j < b j := by
    by_contra! hba
    have := hb'ge j hji
    rw [Nat.min_eq_right hba] at this
    omega
  have hall_other : ∀ k, k ≠ i → k ≠ j → b' k = b k := by
    intro k hki hkj
    by_contra hne
    have hklt : b' k < b k := lt_of_le_of_ne (hb'le k hki) hne
    have hsum1 : ∑ m ∈ (Finset.univ.erase i).erase j, b' m <
        ∑ m ∈ (Finset.univ.erase i).erase j, b m := by
      refine Finset.sum_lt_sum
        (fun m hm ↦ hb'le m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1)
        ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩, hklt⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) b' hj_mem,
      ← Finset.add_sum_erase (Finset.univ.erase i) b hj_mem] at hsum_diff
    omega
  have hbj_eq : b' j = b j - 1 := by
    have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, b' m =
        ∑ m ∈ (Finset.univ.erase i).erase j, b m :=
      Finset.sum_congr rfl fun m hm ↦
        hall_other m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1
    rw [← Finset.add_sum_erase (Finset.univ.erase i) b' hj_mem,
      ← Finset.add_sum_erase (Finset.univ.erase i) b hj_mem, hrest] at hsum_diff
    omega
  refine ⟨j, haj, ?_⟩
  convert hb' using 1
  ext k
  by_cases hki : k = i
  · subst hki; simp [hb'i]
  · by_cases hkj : k = j
    · subst hkj; simp [hji, hbj_eq]
    · simp [hki, hkj, hall_other k hki hkj]

/-- Submodularity of `groundRank`: for any discrete polymatroid `P` and subsets `X, Y`,
`groundRank P (X ∩ Y) + groundRank P (X ∪ Y) ≤ groundRank P X + groundRank P Y`. -/
theorem IsDiscretePolymatroid.groundRank_submod {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (X Y : Finset (Fin d)) :
    groundRank P (X ∩ Y) + groundRank P (X ∪ Y) ≤ groundRank P X + groundRank P Y := by
  obtain ⟨a, ha, haI⟩ := hP.exists_base_sum_eq_groundRank (X ∩ Y)
  let BU := (discreteBases P).filter (fun b ↦ ∑ i ∈ X ∪ Y, b i = groundRank P (X ∪ Y))
  obtain ⟨b₀, hb₀, hb₀U⟩ := hP.exists_base_sum_eq_groundRank (X ∪ Y)
  have hBU : BU.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hb₀U⟩⟩
  obtain ⟨b, hbBU, hbmin⟩ :=
    BU.exists_min_image (fun c ↦ ∑ e : Fin d, (natToInt a e - natToInt c e).natAbs) hBU
  obtain ⟨hb, hbU⟩ := Finset.mem_filter.mp hbBU
  have hbI : ∑ i ∈ X ∩ Y, b i = groundRank P (X ∩ Y) := by
    refine le_antisymm (sum_le_groundRank (discreteBases_subset P hb) (X ∩ Y)) ?_
    rw [← haI]
    by_contra! hlt
    obtain ⟨i, hiXY, hbi⟩ := Finset.exists_lt_of_sum_lt hlt
    have hiU : i ∈ X ∪ Y := Finset.mem_union_left Y (Finset.mem_inter.mp hiXY).1
    obtain ⟨j, haj, hb'⟩ := hP.basis_exchange_step ha hb hbi
    let b' : Fin d → ℕ := fun k ↦ if k = i then b i + 1 else if k = j then b j - 1 else b k
    change b' ∈ discreteBases P at hb'
    have hjU : j ∈ X ∪ Y := by
      by_contra hjU
      have hle := sum_le_groundRank (discreteBases_subset P hb') (X ∪ Y)
      have hsum_b' : ∑ k ∈ X ∪ Y, b' k = (∑ k ∈ X ∪ Y, b k) + 1 := by
        have hsub : ∀ k ∈ X ∪ Y, b' k = b k + (if k = i then 1 else 0) := fun k hk ↦ by
          have hkj : k ≠ j := fun h ↦ hjU (h ▸ hk)
          by_cases hki : k = i
          · subst hki; simp [b']
          · simp [b', hki, hkj]
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [hiU]
      omega
    have hji : j ≠ i := fun h ↦ by subst h; omega
    have hbj_pos : 1 ≤ b j := by omega
    have hb'U : ∑ k ∈ X ∪ Y, b' k = groundRank P (X ∪ Y) := by
      have hsub : ∀ k ∈ X ∪ Y,
          (b' k : ℤ) = (b k : ℤ) + (if k = i then 1 else 0) - (if k = j then 1 else 0) :=
        fun k _ ↦ by
          by_cases hki : k = i
          · subst hki; simp [b', hji.symm]
          · by_cases hkj : k = j
            · subst hkj; simp [b', hki]; omega
            · simp [b', hki, hkj]
      have hsum_int : (∑ k ∈ X ∪ Y, (b' k : ℤ)) =
          ∑ k ∈ X ∪ Y, ((b k : ℤ) + (if k = i then 1 else 0) - (if k = j then 1 else 0)) :=
        Finset.sum_congr rfl hsub
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_int
      simp only [Finset.sum_ite_eq', hiU, hjU, ↓reduceIte] at hsum_int
      have hleft : (∑ k ∈ X ∪ Y, (b' k : ℤ)) = ((∑ k ∈ X ∪ Y, b' k : ℕ) : ℤ) := by push_cast; rfl
      have hright : (∑ k ∈ X ∪ Y, (b k : ℤ)) = ((∑ k ∈ X ∪ Y, b k : ℕ) : ℤ) := by push_cast; rfl
      rw [hleft, hright, hbU] at hsum_int
      omega
    have hb'BU : b' ∈ BU := Finset.mem_filter.mpr ⟨hb', hb'U⟩
    have hmin := hbmin b' hb'BU
    have hi_erase : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ (fun e ↦ (natToInt a e - natToInt b' e).natAbs)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i)
        (fun e ↦ (natToInt a e - natToInt b' e).natAbs) hi_erase,
      ← Finset.add_sum_erase Finset.univ (fun e ↦ (natToInt a e - natToInt b e).natAbs)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i)
        (fun e ↦ (natToInt a e - natToInt b e).natAbs) hi_erase] at hmin
    have hrest : ∑ e ∈ (Finset.univ.erase i).erase j,
        (natToInt a e - natToInt b' e).natAbs =
        ∑ e ∈ (Finset.univ.erase i).erase j, (natToInt a e - natToInt b e).natAbs :=
      Finset.sum_congr rfl fun e he ↦ by
        have hej : e ≠ j := (Finset.mem_erase.mp he).1
        have hei : e ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        simp [b', hei, hej]
    have hci : (natToInt a i - natToInt b' i).natAbs + 1 =
        (natToInt a i - natToInt b i).natAbs := by
      simp [b', natToInt_apply]; omega
    have hcj : (natToInt a j - natToInt b' j).natAbs + 1 =
        (natToInt a j - natToInt b j).natAbs := by
      simp [b', hji, natToInt_apply]; omega
    omega
  calc
    groundRank P (X ∩ Y) + groundRank P (X ∪ Y)
      = ∑ i ∈ X ∩ Y, b i + ∑ i ∈ X ∪ Y, b i := by rw [← hbI, ← hbU]
    _ = ∑ i ∈ X, b i + ∑ i ∈ Y, b i := by rw [add_comm, Finset.sum_union_inter]
    _ ≤ groundRank P X + groundRank P Y :=
      add_le_add (sum_le_groundRank (discreteBases_subset P hb) X)
        (sum_le_groundRank (discreteBases_subset P hb) Y)

/-- Rank-inequality membership recovery: every nonnegative integer vector `u` satisfying
`∑ i ∈ X, u i ≤ groundRank P X` for all `X` belongs to the discrete polymatroid `P`. -/
theorem IsDiscretePolymatroid.mem_of_forall_sum_le_groundRank {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {u : Fin d → ℕ}
    (hu : ∀ X : Finset (Fin d), ∑ i ∈ X, u i ≤ groundRank P X) : u ∈ P := by
  suffices aux : ∀ n : ℕ, ∀ v : Fin d → ℕ, ∑ i, v i = n →
      (∀ X : Finset (Fin d), ∑ i ∈ X, v i ≤ groundRank P X) → v ∈ P from aux (∑ i, u i) u rfl hu
  intro n
  induction n with
  | zero =>
    intro v hv _
    have hv0 : v = 0 := funext fun i ↦ by
      have := Finset.single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
    subst hv0; exact hP.zero_mem
  | succ n ih =>
    intro v hvsum hv
    by_contra hvP
    have hpred : ∀ k : Fin d, 0 < v k →
        (fun m ↦ if m = k then v k - 1 else v m) ∈ P := fun k hk ↦ by
      let v' : Fin d → ℕ := fun m ↦ if m = k then v k - 1 else v m
      refine ih v' ?_ fun X ↦ ?_
      · have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ k)
        have hsplit' := Finset.add_sum_erase Finset.univ v' (Finset.mem_univ k)
        have hcongr : ∑ m ∈ Finset.univ.erase k, v' m = ∑ m ∈ Finset.univ.erase k, v m :=
          Finset.sum_congr rfl fun m hm ↦ by simp [v', (Finset.mem_erase.mp hm).1]
        have hv'k : v' k = v k - 1 := by simp [v']
        rw [hcongr, hv'k] at hsplit'
        omega
      · exact (Finset.sum_le_sum fun m _ ↦ by
          by_cases hmk : m = k <;> simp [v', hmk]).trans (hv X)
    let D : Finset (Fin d) := Finset.univ.filter fun k ↦
      ∃ a ∈ discreteBases P, a k + 1 = v k ∧ ∀ m ≠ k, v m ≤ a m
    have hDne : D.Nonempty := by
      have hexk : ∃ k : Fin d, 0 < v k := by
        by_contra! h0
        have : ∑ k : Fin d, v k = 0 := Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (h0 k)
        omega
      obtain ⟨k, hk⟩ := hexk
      obtain ⟨a, ha, hle⟩ := hP.exists_base_ge (hpred k hk)
      have hak : a k < v k := by
        by_contra! hvk
        exact hvP (hP.mem_of_le (discreteBases_subset P ha) fun m ↦ by
          by_cases hmk : m = k
          · exact hmk ▸ hvk
          · simpa [hmk] using hle m)
      have hak0 : a k + 1 = v k := by have := hle k; simp at this; omega
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, a, ha, hak0,
        fun m hmk ↦ by simpa [hmk] using hle m⟩⟩
    have hD_cov : ∃ c ∈ discreteBases P, ∀ m ∈ D, v m ≤ c m := by
      let CD := (discreteBases P).filter fun c ↦ ∑ m ∈ D, c m = groundRank P D
      obtain ⟨c₀, hc₀, hc₀D⟩ := hP.exists_base_sum_eq_groundRank D
      have hCDne : CD.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, hc₀D⟩⟩
      obtain ⟨c, hcCD, hcmin⟩ := CD.exists_min_image (fun c ↦ ∑ m ∈ D, (v m - c m)) hCDne
      obtain ⟨hc, hcD⟩ := Finset.mem_filter.mp hcCD
      by_cases hdone : ∀ m ∈ D, v m ≤ c m
      · exact ⟨c, hc, hdone⟩
      · exfalso
        push Not at hdone
        obtain ⟨i, hiD, hci⟩ := hdone
        have hsum_ge : ∑ m ∈ D, v m ≤ ∑ m ∈ D, c m := by rw [hcD]; exact hv D
        have hex_k : ∃ k₀ ∈ D, v k₀ < c k₀ := by
          by_contra! hle
          have hlt := Finset.sum_lt_sum hle ⟨i, hiD, hci⟩
          omega
        obtain ⟨k₀, hk₀D, hvk₀⟩ := hex_k
        have hk₀i : k₀ ≠ i := fun h ↦ by subst h; omega
        obtain ⟨a, ha, hak₀, ha_ge⟩ := (Finset.mem_filter.mp hk₀D).2
        have hcia : c i < a i := lt_of_lt_of_le hci (ha_ge i hk₀i.symm)
        obtain ⟨j, haj, hc'⟩ := hP.basis_exchange_step ha hc hcia
        let c' : Fin d → ℕ := fun m ↦ if m = i then c i + 1 else if m = j then c j - 1 else c m
        change c' ∈ discreteBases P at hc'
        have hjD : j ∈ D := by
          by_contra hjD
          have hle := sum_le_groundRank (discreteBases_subset P hc') D
          have hsum_c' : ∑ m ∈ D, c' m = (∑ m ∈ D, c m) + 1 := by
            have hsub : ∀ m ∈ D, c' m = c m + (if m = i then 1 else 0) := fun m hm ↦ by
              have hmj : m ≠ j := fun h ↦ hjD (h ▸ hm)
              by_cases hmi : m = i
              · subst hmi; simp [c']
              · simp [c', hmi, hmj]
            rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp [hiD]
          omega
        have hc'D : ∑ m ∈ D, c' m = groundRank P D := by
          have hji : j ≠ i := fun h ↦ by subst h; omega
          have hcj_pos : 1 ≤ c j := by omega
          have hsub : ∀ m ∈ D,
              (c' m : ℤ) = (c m : ℤ) + (if m = i then 1 else 0) - (if m = j then 1 else 0) :=
            fun m _ ↦ by
              by_cases hmi : m = i
              · subst hmi; simp [c', hji.symm]
              · by_cases hmj : m = j
                · subst hmj; simp [c', hmi]; omega
                · simp [c', hmi, hmj]
          have hsum_int : (∑ m ∈ D, (c' m : ℤ)) =
              ∑ m ∈ D, ((c m : ℤ) + (if m = i then 1 else 0) - (if m = j then 1 else 0)) :=
            Finset.sum_congr rfl hsub
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_int
          simp only [Finset.sum_ite_eq', hiD, hjD, ↓reduceIte] at hsum_int
          have hleft : (∑ m ∈ D, (c' m : ℤ)) = ((∑ m ∈ D, c' m : ℕ) : ℤ) := by push_cast; rfl
          have hright : (∑ m ∈ D, (c m : ℤ)) = ((∑ m ∈ D, c m : ℕ) : ℤ) := by push_cast; rfl
          rw [hleft, hright, hcD] at hsum_int
          omega
        have hc'CD : c' ∈ CD := Finset.mem_filter.mpr ⟨hc', hc'D⟩
        have hmin := hcmin c' hc'CD
        have hvj : v j ≤ c j - 1 := by
          by_cases hjk : j = k₀
          · subst hjk; omega
          · have := ha_ge j hjk; omega
        have hij : i ≠ j := fun h ↦ by subst h; omega
        have hj_er : j ∈ D.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjD⟩
        rw [← Finset.add_sum_erase D (fun m ↦ v m - c' m) hiD,
          ← Finset.add_sum_erase (D.erase i) (fun m ↦ v m - c' m) hj_er,
          ← Finset.add_sum_erase D (fun m ↦ v m - c m) hiD,
          ← Finset.add_sum_erase (D.erase i) (fun m ↦ v m - c m) hj_er] at hmin
        have hrest : ∑ m ∈ (D.erase i).erase j, (v m - c' m) =
            ∑ m ∈ (D.erase i).erase j, (v m - c m) :=
          Finset.sum_congr rfl fun m hm ↦ by
            have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
            have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [c', hmi, hmj]
        have hci' : (v i - c' i) + 1 = v i - c i := by simp [c']; omega
        have hcj' : v j - c' j = v j - c j := by simp [c', hij.symm]; omega
        omega
    let BC := (discreteBases P).filter fun b ↦ ∀ m ∈ D, v m ≤ b m
    obtain ⟨c₀, hc₀, hc₀_cov⟩ := hD_cov
    have hBCne : BC.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, hc₀_cov⟩⟩
    obtain ⟨b, hbBC, hbmin⟩ := BC.exists_min_image (fun b ↦ ∑ m : Fin d, (v m - b m)) hBCne
    obtain ⟨hb, hb_cov⟩ := Finset.mem_filter.mp hbBC
    by_cases hdone : ∀ m : Fin d, v m ≤ b m
    · exact hvP (hP.mem_of_le (discreteBases_subset P hb) hdone)
    · push Not at hdone
      obtain ⟨r, hbr⟩ := hdone
      have hrD : r ∉ D := fun hrD ↦ absurd (hb_cov r hrD) (not_le.mpr hbr)
      obtain ⟨i, hiD⟩ := hDne
      have hri : r ≠ i := fun h ↦ hrD (h ▸ hiD)
      obtain ⟨a, ha, hai, ha_ge⟩ := (Finset.mem_filter.mp hiD).2
      have hbra : b r < a r := lt_of_lt_of_le hbr (ha_ge r hri)
      obtain ⟨j, haj, hb'⟩ := hP.basis_exchange_step ha hb hbra
      let b' : Fin d → ℕ := fun m ↦ if m = r then b r + 1 else if m = j then b j - 1 else b m
      change b' ∈ discreteBases P at hb'
      by_cases hcov' : ∀ m ∈ D, v m ≤ b' m
      · have hmin := hbmin b' (Finset.mem_filter.mpr ⟨hb', hcov'⟩)
        have hrj : r ≠ j := fun h ↦ by subst h; omega
        have hjm : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrj.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ v k - b' k) (Finset.mem_univ r),
          ← Finset.add_sum_erase (Finset.univ.erase r) (fun k ↦ v k - b' k) hjm,
          ← Finset.add_sum_erase Finset.univ (fun k ↦ v k - b k) (Finset.mem_univ r),
          ← Finset.add_sum_erase (Finset.univ.erase r) (fun k ↦ v k - b k) hjm] at hmin
        have hrest : ∑ k ∈ (Finset.univ.erase r).erase j, (v k - b' k) =
            ∑ k ∈ (Finset.univ.erase r).erase j, (v k - b k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [b', hkr, hkj]
        have hvj' : v j ≤ b' j := by
          by_cases hjD : j ∈ D
          · exact hcov' j hjD
          · have hji : j ≠ i := fun h ↦ hjD (h ▸ hiD)
            have := ha_ge j hji
            simp only [b', hrj.symm, ↓reduceIte]
            omega
        have hcj : v j - b' j = 0 := Nat.sub_eq_zero_of_le hvj'
        have hcj0 : v j - b j = 0 := Nat.sub_eq_zero_of_le (hvj'.trans (by simp [b', hrj.symm]))
        have hcr : (v r - b' r) + 1 = v r - b r := by simp [b']; omega
        omega
      · push Not at hcov'
        obtain ⟨m₀, hm₀D, hm₀⟩ := hcov'
        have hm₀r : m₀ ≠ r := fun h ↦ hrD (h ▸ hm₀D)
        have hm₀j : m₀ = j := by
          by_contra hm₀j
          have hbb : b' m₀ = b m₀ := by simp [b', hm₀r, hm₀j]
          have hcm : v m₀ ≤ b m₀ := hb_cov m₀ hm₀D
          change b' m₀ < v m₀ at hm₀
          omega
        have hm₀_cov : v j ≤ b j := hm₀j ▸ hb_cov m₀ hm₀D
        have hjD : j ∈ D := hm₀j ▸ hm₀D
        have hjr : j ≠ r := hm₀j ▸ hm₀r
        rw [hm₀j] at hm₀
        have hji : j = i := by
          by_contra hji
          have := ha_ge j hji
          simp only [b', hjr, ↓reduceIte] at hm₀
          omega
        have hbj_eq : b j = v j := by simp only [b', hjr, ↓reduceIte] at hm₀; omega
        have haj_lt : a j < b j := by
          have hbji : b i = v i := hji ▸ hbj_eq
          rw [hji]; omega
        obtain ⟨k, hbk, ha'⟩ := hP.basis_exchange_step hb ha haj_lt
        let a' : Fin d → ℕ := fun m ↦ if m = j then a j + 1 else if m = k then a k - 1 else a m
        change a' ∈ discreteBases P at ha'
        have hkj : k ≠ j := fun h ↦ by subst h; omega
        by_cases hlt_ak : v k < a k
        · exact hvP (hP.mem_of_le (discreteBases_subset P ha') fun m ↦ by
            by_cases hmj : m = j
            · simp only [a', hmj, ↓reduceIte]; rw [hji]; omega
            · by_cases hmk : m = k
              · simp only [a', hmk, hkj, ↓reduceIte]; omega
              · simp only [a', hmj, hmk, ↓reduceIte]; exact ha_ge m (hji ▸ hmj))
        · have hak_eq : a k = v k := le_antisymm (not_lt.mp hlt_ak) (ha_ge k (hji ▸ hkj))
          have hbk_lt : b k < v k := hak_eq ▸ hbk
          have hk_mem_D : k ∈ D := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, a', ha', ?_, ?_⟩
            · simp [a', hkj, hak_eq]; omega
            · intro m hmk
              by_cases hmj : m = j
              · simp only [a', hmj, ↓reduceIte]; rw [hji]; omega
              · simp only [a', hmj, hmk, ↓reduceIte]; exact ha_ge m (hji ▸ hmj)
          exact absurd (hb_cov k hk_mem_D) (not_le.mpr hbk_lt)

end DiscretePolymatroid

end Papers.arxiv_2302_12703
