module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Akina Kuperus, Natasha
   Morrison, Ashna Wright, "Improved Bounds for Cross-Sperner Systems", arXiv:2302.02516,
   https://arxiv.org/abs/2302.02516, DOI: https://doi.org/10.37236/11860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2302_02516.Defs

import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Tactic

/-!
# Comparability Number Lower Bounds

This module proves the convexity invariance of the comparability number $c(\mathcal{F})$,
deduces the lower bound $c(n, m) \ge 2^{n/2 + 1} \sqrt{m} - m$ from the Harris–Kleitman
inequality, and establishes the cross-Sperner pair comparability bound
$|\mathcal{G}| + c(\mathcal{F}) \le 2^{|\alpha|}$ as well as the exact comparability number of
singleton families.

## Main declarations

- `Papers.arxiv_2302_02516.compNum_convexHull`: convexity closure preserves $c(\mathcal{F})$.
- `Papers.arxiv_2302_02516.harris_kleitman_upset_downset`: the Harris–Kleitman inequality for
  an upset and a downset in $\mathcal{P}(\alpha)$.
- `Papers.arxiv_2302_02516.compNum_ge`:
  $c(\mathcal{F}) \ge 2^{|\alpha|/2 + 1} \sqrt{|\mathcal{F}|} - |\mathcal{F}|$.
- `Papers.arxiv_2302_02516.minCompNum_ge`: $c(n, m) \ge 2^{n/2 + 1} \sqrt{m} - m$ for
  $m \le 2^n$.
- `Papers.arxiv_2302_02516.IsCrossSpernerPair.card_add_compNum_le`,
  `Papers.arxiv_2302_02516.IsCrossSpernerPair.card_add_minCompNum_le`:
  $|\mathcal{G}| + c(\mathcal{F}) \le 2^{|\alpha|}$ and
  $|\mathcal{F}| + |\mathcal{G}| \le |\mathcal{F}| + 2^n - c(n, |\mathcal{F}|)$.
- `Papers.arxiv_2302_02516.compNum_singleton`: $c(\{A\}) = 2^{|\alpha| - |A|} + 2^{|A|} - 1$.

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Section 2 (line 203): `IsCrossSpernerPair.card_add_compNum_le`,
  `IsCrossSpernerPair.card_add_minCompNum_le`.
- Section 2: `compNum_convexHull`.
- Section 2: `harris_kleitman_upset_downset`.
- Section 2: `minCompNum_ge`, `compNum_ge`.
- Section 2 (Case 1 of , line 266): `card_upsetClosure_singleton`,
  `card_downsetClosure_singleton`, `compNum_singleton`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

open Finset

section Comparability

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The upward closure $\mathcal{U}_{\mathcal{F}}$ is an upper set. -/
lemma isUpperSet_upsetClosure (ℱ : Finset (Finset α)) :
    IsUpperSet (upsetClosure ℱ : Set (Finset α)) := by
  intro X Y hXY hX
  rw [mem_coe, mem_upsetClosure] at hX ⊢
  obtain ⟨A, hA, hAX⟩ := hX
  exact ⟨A, hA, hAX.trans hXY⟩

/-- The downward closure $\mathcal{D}_{\mathcal{F}}$ is a lower set. -/
lemma isLowerSet_downsetClosure (ℱ : Finset (Finset α)) :
    IsLowerSet (downsetClosure ℱ : Set (Finset α)) := by
  intro X Y hYX hX
  rw [mem_coe, mem_downsetClosure] at hX ⊢
  obtain ⟨A, hA, hXA⟩ := hX
  exact ⟨A, hA, hYX.trans hXA⟩

/-- Every family is contained in its upward closure. -/
lemma subset_upsetClosure (ℱ : Finset (Finset α)) : ℱ ⊆ upsetClosure ℱ :=
  fun A hA ↦ mem_upsetClosure.mpr ⟨A, hA, Subset.rfl⟩

/-- Every family is contained in its downward closure. -/
lemma subset_downsetClosure (ℱ : Finset (Finset α)) : ℱ ⊆ downsetClosure ℱ :=
  fun A hA ↦ mem_downsetClosure.mpr ⟨A, hA, Subset.rfl⟩

/-- Every family is contained in its poset convex hull. -/
lemma subset_posetConvexHull (ℱ : Finset (Finset α)) : ℱ ⊆ posetConvexHull ℱ :=
  subset_inter (subset_upsetClosure ℱ) (subset_downsetClosure ℱ)

/-- Upward closure is monotone with respect to inclusion. -/
lemma upsetClosure_mono {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    upsetClosure ℱ ⊆ upsetClosure 𝒢 := fun _ hX ↦ by
  obtain ⟨A, hA, hAX⟩ := mem_upsetClosure.mp hX
  exact mem_upsetClosure.mpr ⟨A, h hA, hAX⟩

/-- Downward closure is monotone with respect to inclusion. -/
lemma downsetClosure_mono {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    downsetClosure ℱ ⊆ downsetClosure 𝒢 := fun _ hX ↦ by
  obtain ⟨A, hA, hXA⟩ := mem_downsetClosure.mp hX
  exact mem_downsetClosure.mpr ⟨A, h hA, hXA⟩

/-- The comparable set `compSet` is monotone with respect to inclusion. -/
lemma compSet_mono {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    compSet ℱ ⊆ compSet 𝒢 := by
  rw [compSet_def, compSet_def]
  exact union_subset_union (upsetClosure_mono h) (downsetClosure_mono h)

/-- The comparability number $c(\mathcal{F})$ is monotone with respect to inclusion. -/
lemma compNum_mono {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    compNum ℱ ≤ compNum 𝒢 := by
  rw [compNum_def, compNum_def]
  exact card_le_card (compSet_mono h)

/-- Inclusion-exclusion formula for the comparability number:
$c(\mathcal{F}) + |\mathcal{U}_{\mathcal{F}} \cap \mathcal{D}_{\mathcal{F}}| =
|\mathcal{U}_{\mathcal{F}}| + |\mathcal{D}_{\mathcal{F}}|$. -/
lemma compNum_add_card_posetConvexHull (ℱ : Finset (Finset α)) :
    compNum ℱ + #(posetConvexHull ℱ) = #(upsetClosure ℱ) + #(downsetClosure ℱ) := by
  rw [compNum_def, compSet_def, posetConvexHull_def]
  exact card_union_add_card_inter (upsetClosure ℱ) (downsetClosure ℱ)

/-- The upward closure of the convex hull equals the upward closure of $\mathcal{F}$. -/
lemma upsetClosure_posetConvexHull (ℱ : Finset (Finset α)) :
    upsetClosure (posetConvexHull ℱ) = upsetClosure ℱ := by
  ext X
  simp only [mem_upsetClosure, mem_posetConvexHull]
  exact ⟨fun ⟨Z, ⟨⟨A, hA, hAZ⟩, _⟩, hZX⟩ ↦ ⟨A, hA, hAZ.trans hZX⟩,
    fun ⟨A, hA, hAX⟩ ↦ ⟨A, ⟨⟨A, hA, Subset.rfl⟩, ⟨A, hA, Subset.rfl⟩⟩, hAX⟩⟩

/-- The downward closure of the convex hull equals the downward closure of $\mathcal{F}$. -/
lemma downsetClosure_posetConvexHull (ℱ : Finset (Finset α)) :
    downsetClosure (posetConvexHull ℱ) = downsetClosure ℱ := by
  ext X
  simp only [mem_downsetClosure, mem_posetConvexHull]
  exact ⟨fun ⟨Z, ⟨_, ⟨B, hB, hZB⟩⟩, hXZ⟩ ↦ ⟨B, hB, hXZ.trans hZB⟩,
    fun ⟨A, hA, hXA⟩ ↦ ⟨A, ⟨⟨A, hA, Subset.rfl⟩, ⟨A, hA, Subset.rfl⟩⟩, hXA⟩⟩

/-- Adding all sets between pairs of members of $\mathcal{F}$ preserves the comparable set. -/
lemma compSet_posetConvexHull (ℱ : Finset (Finset α)) :
    compSet (posetConvexHull ℱ) = compSet ℱ := by
  rw [compSet_def, upsetClosure_posetConvexHull, downsetClosure_posetConvexHull, ← compSet_def]

/-- Adding all sets $Z$ with $X \subseteq Z \subseteq Y$ ($X, Y \in \mathcal{F}$) preserves the
comparability number $c(\mathcal{F})$. -/
theorem compNum_convexHull (ℱ : Finset (Finset α)) :
    compNum (ℱ ∪ univ.filter fun Z ↦ ∃ X ∈ ℱ, ∃ Y ∈ ℱ, X ⊆ Z ∧ Z ⊆ Y) = compNum ℱ := by
  have hEq : ℱ ∪ univ.filter (fun Z ↦ ∃ X ∈ ℱ, ∃ Y ∈ ℱ, X ⊆ Z ∧ Z ⊆ Y) = posetConvexHull ℱ := by
    ext Z
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_posetConvexHull]
    exact ⟨fun h ↦ h.elim (fun hZ ↦ ⟨⟨Z, hZ, Subset.rfl⟩, ⟨Z, hZ, Subset.rfl⟩⟩)
        (fun ⟨X, hX, Y, hY, hXZ, hZY⟩ ↦ ⟨⟨X, hX, hXZ⟩, ⟨Y, hY, hZY⟩⟩),
      fun ⟨⟨X, hX, hXZ⟩, ⟨Y, hY, hZY⟩⟩ ↦ Or.inr ⟨X, hX, Y, hY, hXZ, hZY⟩⟩
  rw [hEq, compNum_def, compSet_posetConvexHull, ← compNum_def]

/-- The convex hull of $\mathcal{F}$ is itself convex. -/
lemma posetConvexHull_idem (ℱ : Finset (Finset α)) :
    posetConvexHull (posetConvexHull ℱ) = posetConvexHull ℱ := by
  rw [posetConvexHull_def, upsetClosure_posetConvexHull, downsetClosure_posetConvexHull,
    ← posetConvexHull_def]

/-- Every family $\mathcal{F}$ of size $m$ can be replaced by a convex family $\mathcal{F}'$ of the
same size $m$ with $c(\mathcal{F}') \le c(\mathcal{F})$. -/
lemma exists_convex_card_eq_compNum_le (ℱ : Finset (Finset α)) :
    ∃ ℱ' : Finset (Finset α),
      posetConvexHull ℱ' = ℱ' ∧ #ℱ' = #ℱ ∧ compNum ℱ' ≤ compNum ℱ := by
  have hStep : ∀ k : ℕ, ∀ 𝒞 : Finset (Finset α),
      posetConvexHull 𝒞 = 𝒞 → #ℱ ≤ #𝒞 → #𝒞 - #ℱ = k → compNum 𝒞 ≤ compNum ℱ →
      ∃ ℱ' : Finset (Finset α),
        posetConvexHull ℱ' = ℱ' ∧ #ℱ' = #ℱ ∧ compNum ℱ' ≤ compNum ℱ := by
    intro k
    induction k with
    | zero =>
      intro 𝒞 hconv hle hsub hcomp
      exact ⟨𝒞, hconv, by omega, hcomp⟩
    | succ k ih =>
      intro 𝒞 hconv hle hsub hcomp
      have h𝒞ne : 𝒞.Nonempty := card_pos.mp (by omega)
      obtain ⟨M, hM, hMmax⟩ := 𝒞.exists_maximal h𝒞ne
      set 𝒞' := 𝒞.erase M
      have hconv' : posetConvexHull 𝒞' = 𝒞' := by
        refine Subset.antisymm ?_ (subset_posetConvexHull 𝒞')
        intro Z hZ
        have hZ𝒞 : Z ∈ 𝒞 := by
          rw [← hconv, posetConvexHull_def]
          exact inter_subset_inter (upsetClosure_mono (erase_subset M 𝒞))
            (downsetClosure_mono (erase_subset M 𝒞)) hZ
        refine mem_erase.mpr ⟨?_, hZ𝒞⟩
        rintro rfl
        obtain ⟨_, ⟨Y, hY, hMY⟩⟩ := mem_posetConvexHull.mp hZ
        have hYmem := mem_erase.mp hY
        have hYM : Y ⊆ Z := hMmax hYmem.2 hMY
        exact hYmem.1 (Subset.antisymm hYM hMY)
      have hcard' : #𝒞' = #𝒞 - 1 := card_erase_of_mem hM
      exact ih 𝒞' hconv' (by omega) (by omega)
        ((compNum_mono (erase_subset M 𝒞)).trans hcomp)
  refine hStep (#(posetConvexHull ℱ) - #ℱ) (posetConvexHull ℱ)
    (posetConvexHull_idem ℱ) (card_le_card (subset_posetConvexHull ℱ)) rfl ?_
  rw [compNum_def, compSet_posetConvexHull, ← compNum_def]

/-- **Harris–Kleitman inequality** in normalized form: for an upset
$\mathcal{U}$ and a downset $\mathcal{D}$ in $\mathcal{P}(\alpha)$,
$|\mathcal{U} \cap \mathcal{D}| / 2^{|\alpha|} \le (|\mathcal{U}| / 2^{|\alpha|}) \cdot
(|\mathcal{D}| / 2^{|\alpha|})$. -/
theorem harris_kleitman_upset_downset {𝒰 𝒟 : Finset (Finset α)}
    (h𝒰 : IsUpperSet (𝒰 : Set (Finset α))) (h𝒟 : IsLowerSet (𝒟 : Set (Finset α))) :
    (#(𝒰 ∩ 𝒟) : ℝ) / (2 : ℝ) ^ Fintype.card α ≤
      ((#𝒰 : ℝ) / (2 : ℝ) ^ Fintype.card α) * ((#𝒟 : ℝ) / (2 : ℝ) ^ Fintype.card α) := by
  have hNat : 2 ^ Fintype.card α * #(𝒰 ∩ 𝒟) ≤ #𝒰 * #𝒟 := h𝒰.card_inter_le_finset h𝒟
  have hReal : (2 : ℝ) ^ Fintype.card α * (#(𝒰 ∩ 𝒟) : ℝ) ≤ (#𝒰 : ℝ) * (#𝒟 : ℝ) := by
    exact_mod_cast hNat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ hpos (mul_pos hpos hpos)]
  nlinarith

private lemma two_mul_sqrt_two_pow_mul (n : ℕ) (x : ℝ) :
    2 * Real.sqrt ((2 : ℝ) ^ n * x) = (2 : ℝ) ^ ((n : ℝ) / 2 + 1) * Real.sqrt x := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_mul (by positivity), ← div_eq_mul_one_div,
    Real.rpow_add (by positivity), Real.rpow_one]
  ring

/-- Lower bound on $|\mathcal{U}_{\mathcal{F}}| + |\mathcal{D}_{\mathcal{F}}|$ for any family
$\mathcal{F} \subseteq \mathcal{P}(\alpha)$:
$|\mathcal{U}_{\mathcal{F}}| + |\mathcal{D}_{\mathcal{F}}| \ge
2^{|\alpha|/2 + 1} \sqrt{|\mathcal{F}|}$. -/
lemma card_upsetClosure_add_card_downsetClosure_ge (ℱ : Finset (Finset α)) :
    (2 : ℝ) ^ ((Fintype.card α : ℝ) / 2 + 1) * Real.sqrt (#ℱ : ℝ) ≤
      (#(upsetClosure ℱ) : ℝ) + (#(downsetClosure ℱ) : ℝ) := by
  have hHK : (2 : ℝ) ^ Fintype.card α * (#ℱ : ℝ) ≤
      (#(upsetClosure ℱ) : ℝ) * (#(downsetClosure ℱ) : ℝ) := by
    have hNat := (isUpperSet_upsetClosure ℱ).card_inter_le_finset (isLowerSet_downsetClosure ℱ)
    have hSub : #ℱ ≤ #(upsetClosure ℱ ∩ downsetClosure ℱ) := by
      rw [← posetConvexHull_def]
      exact card_le_card (subset_posetConvexHull ℱ)
    have hLe : 2 ^ Fintype.card α * #ℱ ≤ #(upsetClosure ℱ) * #(downsetClosure ℱ) :=
      (Nat.mul_le_mul_left _ hSub).trans hNat
    exact_mod_cast hLe
  have hu : (0 : ℝ) ≤ #(upsetClosure ℱ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ #(downsetClosure ℱ) := Nat.cast_nonneg _
  have hsq :
      0 ≤ (Real.sqrt (#(upsetClosure ℱ) : ℝ) - Real.sqrt (#(downsetClosure ℱ) : ℝ)) ^ 2 :=
    sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hd, mul_assoc, ← Real.sqrt_mul hu] at hsq
  have hSqrt := Real.sqrt_le_sqrt hHK
  have hPow := two_mul_sqrt_two_pow_mul (Fintype.card α) (#ℱ : ℝ)
  linarith

/-- Lower bound on the comparability number of any family $\mathcal{F} \subseteq
\mathcal{P}(\alpha)$:
$c(\mathcal{F}) \ge 2^{|\alpha|/2 + 1} \sqrt{|\mathcal{F}|} - |\mathcal{F}|$. -/
theorem compNum_ge (ℱ : Finset (Finset α)) :
    (2 : ℝ) ^ ((Fintype.card α : ℝ) / 2 + 1) * Real.sqrt (#ℱ : ℝ) - (#ℱ : ℝ) ≤
      (compNum ℱ : ℝ) := by
  obtain ⟨ℱ', hconv, hcard, hcomp⟩ := exists_convex_card_eq_compNum_le ℱ
  have hUD := card_upsetClosure_add_card_downsetClosure_ge ℱ'
  have hIE : (compNum ℱ' : ℝ) + (#ℱ' : ℝ) =
      (#(upsetClosure ℱ') : ℝ) + (#(downsetClosure ℱ') : ℝ) := by
    have h := compNum_add_card_posetConvexHull ℱ'
    rw [hconv] at h
    exact_mod_cast h
  have hcompR : (compNum ℱ' : ℝ) ≤ (compNum ℱ : ℝ) := by exact_mod_cast hcomp
  rw [← hcard]
  linarith

/-- Every family $\mathcal{F} \subseteq \mathcal{P}(\mathrm{Fin}\ n)$ satisfies
$c(n, |\mathcal{F}|) \le c(\mathcal{F})$. -/
lemma minCompNum_le_compNum {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    minCompNum n #ℱ ≤ compNum ℱ := by
  have hne : (univ.filter fun 𝒢 : Finset (Finset (Fin n)) ↦ #𝒢 = #ℱ).Nonempty :=
    ⟨ℱ, by simp⟩
  simp only [minCompNum_def, hne, ↓reduceDIte]
  exact inf'_le compNum (by simp : ℱ ∈ univ.filter fun 𝒢 : Finset (Finset (Fin n)) ↦ #𝒢 = #ℱ)

/-- Lower bound on the minimum comparability number: for $m \le 2^n$,
$c(n, m) \ge 2^{n/2 + 1} \sqrt{m} - m$. -/
theorem minCompNum_ge {n m : ℕ} (hm2 : m ≤ 2 ^ n) :
    (2 : ℝ) ^ ((n : ℝ) / 2 + 1) * Real.sqrt (m : ℝ) - (m : ℝ) ≤ (minCompNum n m : ℝ) := by
  obtain ⟨ℱ, hℱcard, hℱeq⟩ := exists_compNum_eq_minCompNum hm2
  rw [← hℱeq]
  have h := compNum_ge ℱ
  simpa [Fintype.card_fin, hℱcard] using h

/-- For a cross-Sperner pair $(\mathcal{F}, \mathcal{G})$, $\mathcal{G}$ is disjoint from
`compSet ℱ`, so $|\mathcal{G}| \le 2^{|\alpha|} - c(\mathcal{F})$. -/
lemma IsCrossSpernerPair.disjoint_compSet {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) : Disjoint 𝒢 (compSet ℱ) := by
  rw [disjoint_left]
  intro B hB hBcomp
  obtain ⟨A, hA, hAB | hBA⟩ := mem_compSet.mp hBcomp
  · exact h.not_subset_left hA hB hAB
  · exact h.not_subset_right hA hB hBA

/-- For a cross-Sperner pair $(\mathcal{F}, \mathcal{G})$,
$|\mathcal{G}| + c(\mathcal{F}) \le 2^{|\alpha|}$. -/
lemma IsCrossSpernerPair.card_add_compNum_le {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) : #𝒢 + compNum ℱ ≤ 2 ^ Fintype.card α := by
  have hcard := card_le_univ (𝒢 ∪ compSet ℱ)
  rw [card_union_of_disjoint h.disjoint_compSet, Fintype.card_finset, ← compNum_def] at hcard
  exact hcard

/-- For a cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ in $\mathcal{P}(\mathrm{Fin}\ n)$,
$|\mathcal{F}| + |\mathcal{G}| \le |\mathcal{F}| + 2^n - c(n, |\mathcal{F}|)$ (Section 2,
line 203). -/
lemma IsCrossSpernerPair.card_add_minCompNum_le {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))}
    (h : IsCrossSpernerPair ℱ 𝒢) : #ℱ + #𝒢 ≤ #ℱ + 2 ^ n - minCompNum n #ℱ := by
  have h1 : #𝒢 + compNum ℱ ≤ 2 ^ n := by
    simpa [Fintype.card_fin] using h.card_add_compNum_le
  have h2 : minCompNum n #ℱ ≤ compNum ℱ := minCompNum_le_compNum ℱ
  omega

/-- Exact size of the upward closure of a singleton family $\{A\}$ is $2^{|\alpha| - |A|}$. -/
lemma card_upsetClosure_singleton (A : Finset α) :
    #(upsetClosure {A}) = 2 ^ (Fintype.card α - #A) := by
  have hEq : upsetClosure ({A} : Finset (Finset α)) = (Aᶜ.powerset).image (fun T ↦ A ∪ T) := by
    ext X
    simp only [mem_upsetClosure, mem_singleton, exists_eq_left, mem_image, mem_powerset]
    constructor
    · intro hAX
      refine ⟨X \ A, fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2, union_sdiff_of_subset hAX⟩
    · rintro ⟨T, _, rfl⟩
      exact subset_union_left
  rw [hEq, card_image_of_injOn, card_powerset, card_compl]
  intro T₁ hT₁ T₂ hT₂ hU
  rw [mem_coe, mem_powerset] at hT₁ hT₂
  have hd₁ : Disjoint T₁ A := (disjoint_compl_right.mono_right hT₁).symm
  have hd₂ : Disjoint T₂ A := (disjoint_compl_right.mono_right hT₂).symm
  have h1 : (A ∪ T₁) \ A = T₁ := by rw [union_sdiff_left, hd₁.sdiff_eq_left]
  have h2 : (A ∪ T₂) \ A = T₂ := by rw [union_sdiff_left, hd₂.sdiff_eq_left]
  have hU' : A ∪ T₁ = A ∪ T₂ := hU
  rw [← h1, hU', h2]

/-- Exact size of the downward closure of a singleton family $\{A\}$ is $2^{|A|}$. -/
lemma card_downsetClosure_singleton (A : Finset α) :
    #(downsetClosure {A}) = 2 ^ #A := by
  have hEq : downsetClosure ({A} : Finset (Finset α)) = A.powerset := by
    ext X
    simp
  rw [hEq, card_powerset]

/-- Exact comparability number of a singleton family $\{A\}$:
$c(\{A\}) = 2^{|\alpha| - |A|} + 2^{|A|} - 1$. -/
lemma compNum_singleton (A : Finset α) :
    compNum {A} = 2 ^ (Fintype.card α - #A) + 2 ^ #A - 1 := by
  have h := compNum_add_card_posetConvexHull ({A} : Finset (Finset α))
  have hConv : posetConvexHull ({A} : Finset (Finset α)) = {A} := by
    ext X
    simp only [mem_posetConvexHull, mem_singleton, exists_eq_left]
    exact ⟨fun ⟨h1, h2⟩ ↦ Subset.antisymm h2 h1, fun hX ↦ hX ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
  rw [hConv, card_singleton, card_upsetClosure_singleton, card_downsetClosure_singleton] at h
  omega

end Comparability

end Papers.arxiv_2302_02516
