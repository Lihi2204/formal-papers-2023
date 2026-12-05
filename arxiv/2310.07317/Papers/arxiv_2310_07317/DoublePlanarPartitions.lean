module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Aicardi, "Fuss-Catalan
   Triangles", arXiv:2310.07317 (v1), https://arxiv.org/abs/2310.07317v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07317.FirstBoxSplitting
public import Papers.arxiv_2310_07317.TriangleFormula

/-!
# Double Planar Partitions and Box Enumeration (`arXiv:2310.07317v1`, Section 3.1)

Formalization of the Section 3.1 Proposition of Francesca Aicardi, *"Fuss-Catalan Triangles"*
(`arXiv:2310.07317v1`), proving that the Fuss–Catalan triangle entry $T^3(n, k)$ counts the number
of double planar partitions in $\mathcal{P}\mathcal{P}_n$ whose diagrams of arcs and ties have
$n - k$ boxes, together with the $A^3_n$ cardinality corollary and Lean counterexamples witnessing
the Section 3.1 proof errata (equation (`incon`) and Figure 2 (`F2`)).

## Main declarations

- `card_doublePlanarPartition_boxCount_eq`: Proposition of Section 3.1,
  `Fintype.card { D : DoublePlanarPartition n // boxCount D = n - k } = fussCatalanTriangle 3 n k`
  for `k ≤ n`.
- `card_doublePlanarPartition_boxCount_add_eq`: unconditional `boxCount D + k = n` form.
- `sum_card_doublePlanarPartition_boxCount`: $A^3_n$ sum corollary via Proposition `P3`.
- `card_doublePlanarPartition_boxCount_zero_of_pos`: counterexample to (`incon`) ($F^n_0 = 1$)
  for `n > 0`.
- `card_doublePlanarPartition_four_restrict_bot`: counterexample on genuine `DoublePlanarPartition`
  fibers showing `(⊥, ⊥) : DoublePlanarPartition 3` (`j = 3`) has only `2` extensions to `k = 1`
  box on `Fin 4`, rather than `j - k + 2 = 4` as claimed in Figure 2 (`F2`).

## Source correspondence

- `fusscatalantrianglesK.tex` (Section 3.1, Proposition,
  `\ref{incon}`, Figure `\ref{F2}`): `card_doublePlanarPartition_boxCount_eq`,
  `sum_card_doublePlanarPartition_boxCount`, `card_doublePlanarPartition_boxCount_zero_of_pos`,
  `card_doublePlanarPartition_four_restrict_bot`.

## Formalization Notes

- Equation (`incon`) writes $F^n_0 = 1$ unconditionally, contradicting the preceding sentence and
  `F'(n, n) = 0`; the true count is `0` for `n > 0`
  (`card_doublePlanarPartition_boxCount_zero_of_pos`).
- The Figure 2 (`F2`) proof claim that each `j`-box diagram in $\mathcal{P}\mathcal{P}_{n-1}$
  extends in `j - k + 2` ways to a `k`-box diagram in $\mathcal{P}\mathcal{P}_n$ fails fiberwise
  (`card_doublePlanarPartition_four_restrict_bot`: `2 ≠ 4` at `n = 4, j = 3, k = 1`), though the
  Proposition itself holds by first-box splitting and power-series inversion.
-/

public section

namespace Papers.arxiv_2310_07317

open Finset PowerSeries

/-! ### Proof of the Section 3.1 Proposition and Corollary -/

section BoxEnumeration

private lemma card_doublePlanarPartition_one_box_zero :
    Fintype.card { D : DoublePlanarPartition 0 // boxCount D = 1 } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun D ↦ by have h := D.2; simp at h⟩

private lemma oneBoxSeries_eq_X_mul_sq :
    (PowerSeries.mk fun m ↦
        (Fintype.card { D : DoublePlanarPartition m // boxCount D = 1 } : ℤ)) =
      X * ((raneyCatalanSeries 3).map (Nat.castRingHom ℤ)) ^ 2 := by
  let F : ℤ⟦X⟧ := (raneyCatalanSeries 3).map (Nat.castRingHom ℤ)
  let B : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
    (Fintype.card { D : DoublePlanarPartition m // boxCount D = 1 } : ℤ)
  change B = X * F ^ 2
  have hF_coeff : ∀ m, coeff m F = (Fintype.card (DoublePlanarPartition m) : ℤ) := fun m ↦ by
    dsimp only [F]
    rw [coeff_map, Nat.coe_castRingHom, coeff_raneyCatalanSeries, card_doublePlanarPartition]
  have hB_coeff : ∀ m, coeff m B =
      (Fintype.card { D : DoublePlanarPartition m // boxCount D = 1 } : ℤ) := fun m ↦ by
    dsimp only [B]
    exact coeff_mk m _
  have hB0 : coeff 0 B = 0 := by
    rw [hB_coeff 0, card_doublePlanarPartition_one_box_zero, Nat.cast_zero]
  have hFB : F = 1 + B * F := by
    ext m
    cases m with
    | zero =>
      have hBF0 : coeff 0 (B * F) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, hB0, zero_mul]
      rw [hF_coeff 0, map_add, coeff_one, ite_eq_left rfl, hBF0, add_zero,
        card_doublePlanarPartition, Nat.raneyCatalan_zero_right, Nat.cast_one]
    | succ m =>
      have hcard := Fintype.card_congr (firstBoxSplitEquiv m)
      rw [Fintype.card_sigma] at hcard
      simp only [Fintype.card_prod] at hcard
      rw [hF_coeff (m + 1), hcard, map_add, coeff_one, ite_eq_right (by omega), zero_add,
        coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ coeff x B * coeff y F)]
      push_cast
      rw [sum_range_succ', hB0, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [hB_coeff (a.1 + 1), Nat.succ_sub_succ_eq_sub, hF_coeff (m - a.1)]
  have hF_eq : F = 1 + X * F ^ 3 := by
    simpa [F, map_add, map_mul, map_pow] using
      congrArg (map (Nat.castRingHom ℤ)) (raneyCatalanSeries_eq_one_add_X_mul_pow 3)
  have hunitF : IsUnit F := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff,
      hF_coeff 0, card_doublePlanarPartition]
    simp
  have hmul : B * F = (X * F ^ 2) * F := by
    calc
      B * F = F - 1 := by linear_combination -hFB
      _ = X * F ^ 3 := by linear_combination hF_eq
      _ = (X * F ^ 2) * F := by ring
  exact hunitF.mul_right_cancel hmul

private lemma card_doublePlanarPartition_box_eq_coeff (r n : ℕ) :
    (Fintype.card { D : DoublePlanarPartition n // boxCount D = r } : ℤ) =
      coeff n ((PowerSeries.mk fun m ↦
        (Fintype.card { D : DoublePlanarPartition m // boxCount D = 1 } : ℤ)) ^ r) := by
  let B : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
    (Fintype.card { D : DoublePlanarPartition m // boxCount D = 1 } : ℤ)
  have hB_coeff : ∀ m, coeff m B =
      (Fintype.card { D : DoublePlanarPartition m // boxCount D = 1 } : ℤ) := fun m ↦ by
    dsimp only [B]
    exact coeff_mk m _
  have hB0 : coeff 0 B = 0 := by
    rw [hB_coeff 0, card_doublePlanarPartition_one_box_zero, Nat.cast_zero]
  change (Fintype.card { D : DoublePlanarPartition n // boxCount D = r } : ℤ) = coeff n (B ^ r)
  induction r generalizing n with
  | zero =>
    cases n with
    | zero =>
      have hcard0 : Fintype.card { D : DoublePlanarPartition 0 // boxCount D = 0 } = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨(⊥, ⊥), le_rfl⟩, boxCount_zero _⟩, fun D ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      rw [hcard0]
      simp
    | succ n =>
      have : IsEmpty { D : DoublePlanarPartition (n + 1) // boxCount D = 0 } :=
        ⟨fun D ↦ by have h := one_le_boxCount (Nat.succ_pos n) D.1; omega⟩
      simp [Fintype.card_eq_zero]
  | succ r ih =>
    cases n with
    | zero =>
      have h0 : IsEmpty { D : DoublePlanarPartition 0 // boxCount D = r + 1 } :=
        ⟨fun D ↦ by have h := boxCount_zero D.1; omega⟩
      have hBB0 : coeff 0 (B * B ^ r) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, hB0, zero_mul]
      rw [Fintype.card_eq_zero, Nat.cast_zero, pow_succ', hBB0]
    | succ n =>
      have hcard := Fintype.card_congr (firstBoxSplitBoxEquiv n r)
      rw [Fintype.card_sigma] at hcard
      simp only [Fintype.card_prod] at hcard
      rw [hcard, pow_succ', coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ coeff x B * coeff y (B ^ r))]
      push_cast
      rw [sum_range_succ', hB0, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [hB_coeff (a.1 + 1), Nat.succ_sub_succ_eq_sub, ih (n - a.1)]

/-- For `k ≤ n`, the Fuss–Catalan triangle entry $T^3(n, k)$ counts double planar partitions in
$\mathcal{P}\mathcal{P}_n$ whose diagrams of arcs and ties have $n - k$ boxes. -/
theorem card_doublePlanarPartition_boxCount_eq {n k : ℕ} (hk : k ≤ n) :
    Fintype.card { D : DoublePlanarPartition n // boxCount D = n - k } =
      fussCatalanTriangle 3 n k := by
  let F : ℤ⟦X⟧ := (raneyCatalanSeries 3).map (Nat.castRingHom ℤ)
  have hZ : (Fintype.card { D : DoublePlanarPartition n // boxCount D = n - k } : ℤ) =
      (fussCatalanTriangle 3 n k : ℤ) := by
    rw [card_doublePlanarPartition_box_eq_coeff (n - k) n, oneBoxSeries_eq_X_mul_sq]
    change coeff n ((X * F ^ 2) ^ (n - k)) = _
    rw [mul_pow, ← pow_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le n k),
      show n - (n - k) = k by omega, show 2 * (n - k) = (3 - 1) * (n - k) by ring,
      fussCatalanTriangle_eq_coeff_raneyCatalanSeries_pow (p := 3) (by decide) hk]
    dsimp only [F]
    rw [← map_pow, coeff_map]
    rfl
  exact Int.ofNat.inj hZ

/-- Unconditional box-count identity: `boxCount D + k = n` is counted by
`fussCatalanTriangle 3 n k` for every `n, k : ℕ`. -/
theorem card_doublePlanarPartition_boxCount_add_eq (n k : ℕ) :
    Fintype.card { D : DoublePlanarPartition n // boxCount D + k = n } =
      fussCatalanTriangle 3 n k := by
  by_cases hk : k ≤ n
  · have hEqv : { D : DoublePlanarPartition n // boxCount D + k = n } ≃
        { D : DoublePlanarPartition n // boxCount D = n - k } :=
      Equiv.subtypeEquivRight fun D ↦ by omega
    rw [Fintype.card_congr hEqv, card_doublePlanarPartition_boxCount_eq hk]
  · have hlt : n < k := Nat.lt_of_not_ge hk
    have hemp : IsEmpty { D : DoublePlanarPartition n // boxCount D + k = n } :=
      ⟨fun D ↦ by have h := D.2; omega⟩
    rw [Fintype.card_eq_zero, fussCatalanTriangle_eq_zero_of_lt 3 hlt]

/-- Summing the box-count distribution of `DoublePlanarPartition n` recovers
`Nat.raneyCatalan 3 n`. -/
theorem sum_card_doublePlanarPartition_boxCount (n : ℕ) :
    ∑ k ∈ range (n + 1), Fintype.card { D : DoublePlanarPartition n // boxCount D = n - k } =
      Nat.raneyCatalan 3 n := by
  have hsum : ∑ k ∈ range (n + 1),
      Fintype.card { D : DoublePlanarPartition n // boxCount D = n - k } =
      ∑ k ∈ range (n + 1), fussCatalanTriangle 3 n k := by
    refine sum_congr rfl fun k hk ↦ ?_
    exact card_doublePlanarPartition_boxCount_eq (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [hsum, sum_fussCatalanTriangle_eq_raneyCatalan (p := 3) (by decide) n]

end BoxEnumeration

/-! ### Section 3.1 Errata Counterexamples (`incon` and Figure `F2`) -/

section ErrataCounterexamples

private lemma eq_of_sameBlock_iff {n : ℕ} {P Q : Finpartition (univ : Finset (Fin n))}
    (h : ∀ x y : Fin n, P.SameBlock x y ↔ Q.SameBlock x y) : P = Q := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [← Finpartition.sameBlock_iff_mem_part, ← Finpartition.sameBlock_iff_mem_part]
  exact h y x

/-- Zero-box vanishing: for every `n > 0`, no double planar partition of `Fin n` has zero boxes
(showing the `0`-box count is `0`, not `1`). -/
theorem card_doublePlanarPartition_boxCount_zero_of_pos {n : ℕ} (hn : 0 < n) :
    Fintype.card { D : DoublePlanarPartition n // boxCount D = 0 } = 0 := by
  have hemp : IsEmpty { D : DoublePlanarPartition n // boxCount D = 0 } :=
    ⟨fun D ↦ by have h := one_le_boxCount hn D.1; omega⟩
  exact Fintype.card_eq_zero

/-- The discrete `3`-box witness `D₀ = (⊥, ⊥) : DoublePlanarPartition 3` has `boxCount D₀ = 3`. -/
theorem boxCount_bot_three :
    boxCount (⟨(⊥, ⊥), le_rfl⟩ : DoublePlanarPartition 3) = 3 := by
  rw [boxCount_eq_card_outerBlocks]
  have heq : (⊥ : Finpartition (univ : Finset (Fin 3))).outerBlocks =
      (⊥ : Finpartition (univ : Finset (Fin 3))).parts :=
    Finpartition.outerBlocks_eq_parts_of_isIntervalPartition
      (Finpartition.isIntervalPartition_bot _)
  have hcard := card_standardArcs_add_card_parts (⊥ : Finpartition (univ : Finset (Fin 3)))
  rw [standardArcs_bot, card_empty, zero_add] at hcard
  change (⊥ : Finpartition (univ : Finset (Fin 3))).outerBlocks.card = 3
  rw [heq, hcard]

private noncomputable def extBot3Arc : DoublePlanarPartition 4 :=
  ⟨(⟨Finpartition.pairPartition univ 0 3 (by decide),
      Finpartition.isNoncrossing_pairPartition (by decide)⟩,
    ⟨Finpartition.pairPartition univ 0 3 (by decide),
      Finpartition.isNoncrossing_pairPartition (by decide)⟩), le_rfl⟩

private noncomputable def extBot3Tie : DoublePlanarPartition 4 :=
  ⟨(⊥,
    ⟨Finpartition.pairPartition univ 0 3 (by decide),
      Finpartition.isNoncrossing_pairPartition (by decide)⟩), bot_le⟩

private lemma sameBlock_pairPartition03_iff (x y : Fin 4) :
    (Finpartition.pairPartition (univ : Finset (Fin 4)) 0 3 (by decide)).SameBlock x y ↔
      x = y ∨ (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) := by
  constructor
  · intro h
    obtain ⟨B, hB, hxB, hyB⟩ := (Finpartition.sameBlock_iff _ x y).mp h
    rcases (Finpartition.mem_parts_pairPartition
        (hij := (by decide : ({0, 3} : Finset (Fin 4)) ⊆ univ))).mp hB with
        rfl | ⟨k, -, rfl⟩
    · simp only [mem_insert, mem_singleton] at hxB hyB
      rcases hxB with rfl | rfl <;> rcases hyB with rfl | rfl <;> tauto
    · simp only [mem_singleton] at hxB hyB
      exact Or.inl (hxB.trans hyB.symm)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Finpartition.sameBlock_refl _ (mem_univ _)
    · refine (Finpartition.sameBlock_iff _ 0 3).mpr ⟨{0, 3}, ?_, by simp, by simp⟩
      exact (Finpartition.mem_parts_pairPartition
        (hij := (by decide : ({0, 3} : Finset (Fin 4)) ⊆ univ))).mpr (Or.inl rfl)
    · refine (Finpartition.sameBlock_iff _ 3 0).mpr ⟨{0, 3}, ?_, by simp, by simp⟩
      exact (Finpartition.mem_parts_pairPartition
        (hij := (by decide : ({0, 3} : Finset (Fin 4)) ⊆ univ))).mpr (Or.inl rfl)

private lemma extBot3Arc_ne_extBot3Tie : extBot3Arc ≠ extBot3Tie := by
  intro h
  have h1 : extBot3Arc.1.1 = extBot3Tie.1.1 := congrArg (fun D ↦ D.1.1) h
  have h2 : (extBot3Arc.1.1.1 : Finpartition (univ : Finset (Fin 4))).SameBlock 0 3 :=
    (sameBlock_pairPartition03_iff 0 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h3 : (extBot3Tie.1.1.1 : Finpartition (univ : Finset (Fin 4))).SameBlock 0 3 :=
    h1 ▸ h2
  exact Finpartition.not_sameBlock_bot_of_ne (by decide : (0 : Fin 4) ≠ 3) h3

private lemma boxCount_extBot3Arc : boxCount extBot3Arc = 1 := by
  rw [boxCount_eq_one_iff_isNCPrime (by decide)]
  refine (Finpartition.isNCPrime_iff _).mpr ⟨extBot3Arc.1.2.2, fun hV ↦ ?_⟩
  have hmin : (univ : Finset (Fin 4)).min' hV = 0 :=
    le_antisymm (min'_le _ 0 (mem_univ 0)) (Fin.zero_le _)
  have hmax : (univ : Finset (Fin 4)).max' hV = 3 :=
    le_antisymm (Fin.le_last _) (le_max' _ 3 (mem_univ 3))
  rw [hmin, hmax]
  exact (sameBlock_pairPartition03_iff 0 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private lemma boxCount_extBot3Tie : boxCount extBot3Tie = 1 := by
  rw [boxCount_eq_one_iff_isNCPrime (by decide)]
  refine (Finpartition.isNCPrime_iff _).mpr ⟨extBot3Tie.1.2.2, fun hV ↦ ?_⟩
  have hmin : (univ : Finset (Fin 4)).min' hV = 0 :=
    le_antisymm (min'_le _ 0 (mem_univ 0)) (Fin.zero_le _)
  have hmax : (univ : Finset (Fin 4)).max' hV = 3 :=
    le_antisymm (Fin.le_last _) (le_max' _ 3 (mem_univ 3))
  rw [hmin, hmax]
  exact (sameBlock_pairPartition03_iff 0 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private lemma sameBlock_pairPartition03_castSucc_iff (i j : Fin 3) :
    (Finpartition.pairPartition (univ : Finset (Fin 4)) 0 3 (by decide)).SameBlock
      i.castSucc j.castSucc ↔ (⊥ : Finpartition (univ : Finset (Fin 3))).SameBlock i j := by
  rw [sameBlock_pairPartition03_iff]
  constructor
  · rintro (hij | ⟨_, hj⟩ | ⟨hi, _⟩)
    · obtain rfl : i = j := Fin.castSucc_injective 3 hij
      exact Finpartition.sameBlock_refl _ (mem_univ _)
    · have hjlt : j.castSucc.1 < 3 := j.2
      rw [hj] at hjlt
      exact absurd hjlt (by decide)
    · have hilt : i.castSucc.1 < 3 := i.2
      rw [hi] at hilt
      exact absurd hilt (by decide)
  · intro h
    by_cases hij : i = j
    · exact Or.inl (congrArg Fin.castSucc hij)
    · exact absurd h (Finpartition.not_sameBlock_bot_of_ne hij)

private lemma restrict_extBot3Arc :
    restrictDoublePlanar 3 extBot3Arc = ⟨(⊥, ⊥), le_rfl⟩ := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · refine eq_of_sameBlock_iff fun i j ↦ ?_
    rw [sameBlock_restrictDoublePlanar_fst]
    exact sameBlock_pairPartition03_castSucc_iff i j
  · refine eq_of_sameBlock_iff fun i j ↦ ?_
    rw [sameBlock_restrictDoublePlanar_snd]
    exact sameBlock_pairPartition03_castSucc_iff i j

private lemma restrict_extBot3Tie :
    restrictDoublePlanar 3 extBot3Tie = ⟨(⊥, ⊥), le_rfl⟩ := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · refine eq_of_sameBlock_iff fun i j ↦ ?_
    rw [sameBlock_restrictDoublePlanar_fst]
    change (⊥ : Finpartition (univ : Finset (Fin 4))).SameBlock i.castSucc j.castSucc ↔ _
    constructor
    · intro h
      by_cases hij : i = j
      · subst hij; exact Finpartition.sameBlock_refl _ (mem_univ _)
      · exact absurd h
          (Finpartition.not_sameBlock_bot_of_ne (fun h' ↦ hij (Fin.castSucc_injective 3 h')))
    · intro h
      by_cases hij : i = j
      · subst hij; exact Finpartition.sameBlock_refl _ (mem_univ _)
      · exact absurd h (Finpartition.not_sameBlock_bot_of_ne hij)
  · refine eq_of_sameBlock_iff fun i j ↦ ?_
    rw [sameBlock_restrictDoublePlanar_snd]
    exact sameBlock_pairPartition03_castSucc_iff i j

private lemma eq_pairPartition03_of_sameBlock {P : Finpartition (univ : Finset (Fin 4))}
    (h03 : P.SameBlock 0 3) (h13 : ¬ P.SameBlock 1 3) (h23 : ¬ P.SameBlock 2 3)
    (hbot : ∀ x y : Fin 3, x ≠ y → ¬ P.SameBlock x.castSucc y.castSucc) :
    P = Finpartition.pairPartition univ 0 3 (by decide) := by
  refine eq_of_sameBlock_iff fun x y ↦ ?_
  rw [sameBlock_pairPartition03_iff]
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · by_cases hx3 : x.1 < 3
      · by_cases hy3 : y.1 < 3
        · exact absurd h (hbot ⟨x.1, hx3⟩ ⟨y.1, hy3⟩
            fun heq ↦ hxy (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) heq)))
        · have hy_eq : y = 3 := Fin.ext (by omega)
          subst hy_eq
          have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx3 with hx2 | hx2
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hx2 with hx1 | hx1
              · left; exact Fin.ext (by omega)
              · right; left; exact Fin.ext hx1
            · right; right; exact Fin.ext hx2
          rcases hx_cases with rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact absurd h h13
          · exact absurd h h23
      · have hx_eq : x = 3 := Fin.ext (by omega)
        subst hx_eq
        have hy3 : y.1 < 3 := by omega
        have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hy3 with hy2 | hy2
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hy2 with hy1 | hy1
            · left; exact Fin.ext (by omega)
            · right; left; exact Fin.ext hy1
          · right; right; exact Fin.ext hy2
        rcases hy_cases with rfl | rfl | rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact absurd h.symm h13
        · exact absurd h.symm h23
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact P.sameBlock_refl (mem_univ _)
    · exact h03
    · exact h03.symm

private lemma eq_bot4_of_not_sameBlock {P : Finpartition (univ : Finset (Fin 4))}
    (h03 : ¬ P.SameBlock 0 3) (h13 : ¬ P.SameBlock 1 3) (h23 : ¬ P.SameBlock 2 3)
    (hbot : ∀ x y : Fin 3, x ≠ y → ¬ P.SameBlock x.castSucc y.castSucc) :
    P = ⊥ := by
  refine eq_of_sameBlock_iff fun x y ↦ ?_
  constructor
  · intro h
    by_cases hxy : x = y
    · subst hxy; exact Finpartition.sameBlock_refl _ (mem_univ _)
    · exfalso
      by_cases hx3 : x.1 < 3
      · by_cases hy3 : y.1 < 3
        · exact hbot ⟨x.1, hx3⟩ ⟨y.1, hy3⟩
            (fun heq ↦ hxy (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) heq))) h
        · have hy_eq : y = 3 := Fin.ext (by omega)
          subst hy_eq
          have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx3 with hx2 | hx2
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hx2 with hx1 | hx1
              · left; exact Fin.ext (by omega)
              · right; left; exact Fin.ext hx1
            · right; right; exact Fin.ext hx2
          rcases hx_cases with rfl | rfl | rfl
          · exact h03 h
          · exact h13 h
          · exact h23 h
      · have hx_eq : x = 3 := Fin.ext (by omega)
        subst hx_eq
        have hy3 : y.1 < 3 := by omega
        have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hy3 with hy2 | hy2
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hy2 with hy1 | hy1
            · left; exact Fin.ext (by omega)
            · right; left; exact Fin.ext hy1
          · right; right; exact Fin.ext hy2
        rcases hy_cases with rfl | rfl | rfl
        · exact h03 h.symm
        · exact h13 h.symm
        · exact h23 h.symm
  · intro h
    by_cases hxy : x = y
    · subst hxy; exact P.sameBlock_refl (mem_univ _)
    · exact absurd h (Finpartition.not_sameBlock_bot_of_ne hxy)

/-- Fiberwise extension counterexample: the discrete `3`-box diagram `(⊥, ⊥)` on `Fin 3`
(`j = 3`) has exactly `2` extensions to a `1`-box (`k = 1`) diagram on `Fin 4`, rather than
`j - k + 2 = 4`. -/
theorem card_doublePlanarPartition_four_restrict_bot :
    Fintype.card
      { D : DoublePlanarPartition 4 //
        boxCount D = 1 ∧ restrictDoublePlanar 3 D = ⟨(⊥, ⊥), le_rfl⟩ } = 2 := by
  let P : DoublePlanarPartition 4 → Prop := fun D ↦
    boxCount D = 1 ∧ restrictDoublePlanar 3 D = ⟨(⊥, ⊥), le_rfl⟩
  have hmem : ∀ D : { D : DoublePlanarPartition 4 // P D },
      D.1 = extBot3Arc ∨ D.1 = extBot3Tie := by
    rintro ⟨D, hbox, hres⟩
    have hprime : D.1.2.1.IsNCPrime :=
      (boxCount_eq_one_iff_isNCPrime (by decide) D).mp hbox
    have hV : (univ : Finset (Fin 4)).Nonempty := ⟨0, mem_univ 0⟩
    have h03 : D.1.2.1.SameBlock 0 3 := by
      have hmin : (univ : Finset (Fin 4)).min' hV = 0 :=
        le_antisymm (min'_le _ 0 (mem_univ 0)) (Fin.zero_le _)
      have hmax : (univ : Finset (Fin 4)).max' hV = 3 :=
        le_antisymm (Fin.le_last _) (le_max' _ 3 (mem_univ 3))
      simpa [hmin, hmax] using hprime.sameBlock_min'_max' hV
    have hbot2 : ∀ x y : Fin 3, x ≠ y → ¬ D.1.2.1.SameBlock x.castSucc y.castSucc := by
      intro x y hxy hsame
      have hres2 : (restrictDoublePlanar 3 D).1.2.1 = ⊥ := by
        simpa [TauCeti.NoncrossingPartition.coe_bot] using congrArg (fun E ↦ E.1.2.1) hres
      have hs : (restrictDoublePlanar 3 D).1.2.1.SameBlock x y :=
        (sameBlock_restrictDoublePlanar_snd D x y).mpr hsame
      rw [hres2] at hs
      exact Finpartition.not_sameBlock_bot_of_ne hxy hs
    have hbot1 : ∀ x y : Fin 3, x ≠ y → ¬ D.1.1.1.SameBlock x.castSucc y.castSucc :=
      fun x y hxy hsame ↦ hbot2 x y hxy (hsame.mono D.2)
    have h13_2 : ¬ D.1.2.1.SameBlock 1 3 := fun h ↦
      hbot2 0 1 (by decide) (h03.trans h.symm)
    have h23_2 : ¬ D.1.2.1.SameBlock 2 3 := fun h ↦
      hbot2 0 2 (by decide) (h03.trans h.symm)
    have hP2 : D.1.2.1 = Finpartition.pairPartition univ 0 3 (by decide) :=
      eq_pairPartition03_of_sameBlock h03 h13_2 h23_2 hbot2
    have h13_1 : ¬ D.1.1.1.SameBlock 1 3 := fun h ↦ h13_2 (h.mono D.2)
    have h23_1 : ¬ D.1.1.1.SameBlock 2 3 := fun h ↦ h23_2 (h.mono D.2)
    by_cases h03_1 : D.1.1.1.SameBlock 0 3
    · left
      exact Subtype.ext (Prod.ext
        (Subtype.ext (eq_pairPartition03_of_sameBlock h03_1 h13_1 h23_1 hbot1))
        (Subtype.ext hP2))
    · right
      exact Subtype.ext (Prod.ext
        (Subtype.ext (eq_bot4_of_not_sameBlock h03_1 h13_1 h23_1 hbot1))
        (Subtype.ext hP2))
  let a₁ : { D : DoublePlanarPartition 4 // P D } :=
    ⟨extBot3Arc, boxCount_extBot3Arc, restrict_extBot3Arc⟩
  let a₂ : { D : DoublePlanarPartition 4 // P D } :=
    ⟨extBot3Tie, boxCount_extBot3Tie, restrict_extBot3Tie⟩
  have heqv : { D : DoublePlanarPartition 4 // P D } ≃ Bool := by
    classical
    exact
      { toFun := fun D ↦ if D.1 = extBot3Arc then true else false
        invFun := fun b ↦ if b then a₁ else a₂
        left_inv := fun D ↦ by
          rcases hmem D with h | h
          · exact Subtype.ext (by simp [h, a₁])
          · exact Subtype.ext (by simp [h, extBot3Arc_ne_extBot3Tie.symm, a₂])
        right_inv := fun b ↦ by
          cases b <;> simp [a₁, a₂, extBot3Arc_ne_extBot3Tie.symm] }
  change Fintype.card { D : DoublePlanarPartition 4 // P D } = 2
  rw [Fintype.card_congr heqv, Fintype.card_bool]

end ErrataCounterexamples

end Papers.arxiv_2310_07317
