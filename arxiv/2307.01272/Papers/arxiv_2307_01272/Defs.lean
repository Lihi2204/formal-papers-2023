module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James A. Sellers,
"An Elementary Proof of a Conjecture of Saikia on Congruences for t-Colored Overpartitions",
arXiv:2307.01272 (v1), https://arxiv.org/abs/2307.01272v1 (published in Boletin de la Sociedad
Matematica Mexicana 30 (2024), Article 2). Original paper copyright (c) 2023 James A. Sellers,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.DyadicTheta

/-!
# Enumerative Carrier and Generating Series for $t$-Colored Overpartitions

Genuine combinatorial carrier, color-decomposition equivalences, Cauchy-convolution recurrences,
small-value evaluations, Euler pentagonal quotient identities, and infinite dyadic Ramanujan theta
product representations for $t$-colored overpartitions of a nonnegative integer $n$ and their
counting function $\overline{p}_{-t}(n)$.

## Main declarations

- `ColoredOverpartition`: genuine enumerative structure representing a $t$-colored overpartition of
  $n$ by a multiset of positive-size colored parts `(size, color) ∈ ℕ × Fin t` summing to `n` and a
  subset of distinct occurring `(size, color)` pairs whose first occurrence is overlined.
- `ColoredOverpartition.equivTupleOverpartitions`, `ColoredOverpartition.instFintype`,
  `ColoredOverpartition.count`: canonical bijection decomposing a $t$-colored overpartition of $n$
  by color into a bounded size tuple and $t$ ordinary overpartitions, induced `Fintype` instance,
  and counting function $\overline{p}_{-t}(n)$.
- `ColoredOverpartition.instUniqueZero`, `ColoredOverpartition.count_zero`,
  `ColoredOverpartition.instIsEmptyZeroColors`, `ColoredOverpartition.count_zero_left_of_pos`,
  `ColoredOverpartition.equivOverpartitionsOne`, `ColoredOverpartition.count_one`,
  `ColoredOverpartition.equivSucc`, `ColoredOverpartition.count_succ_antidiagonal`,
  `ColoredOverpartition.count_succ_range`: base cases, single-color equivalence with ordinary
  overpartitions, one-color splitting equivalence, and Cauchy-convolution recurrences.
- `ColoredOverpartition.overpartitionCount_four`, `ColoredOverpartition.overpartitionCount_five`,
  `ColoredOverpartition.overpartitionCount_six`, `ColoredOverpartition.overpartitionCount_seven`,
  `ColoredOverpartition.count_one_four`, `ColoredOverpartition.count_two_one`,
  `ColoredOverpartition.count_three_one`, `ColoredOverpartition.count_three_two`,
  `ColoredOverpartition.count_three_three`, `ColoredOverpartition.count_three_four`,
  `ColoredOverpartition.count_three_five`, `ColoredOverpartition.count_three_six`,
  `ColoredOverpartition.count_three_seven`: exact concrete benchmark evaluations of
  $\overline{p}(n)$ and $\overline{p}_{-t}(n)$.
- `ColoredOverpartition.generatingSeries`,
  `ColoredOverpartition.generatingSeries_eq_overpartitionSeries_pow`,
  `ColoredOverpartition.generatingSeries_mul_pentagonalSeries_pow`,
  `ColoredOverpartition.generatingSeries_eq_expand_two_pow_mul_ringInverse`,
  `ColoredOverpartition.generatingSeries_eq_mul_ringInverse_pow`,
  `ColoredOverpartition.generatingSeries_eq_div_pentagonalSeries_pow`,
  `ColoredOverpartition.generatingSeries_eq_div_pentagonalSeries_sq_pow`: ordinary generating series
  $\sum_{n \ge 0} \overline{p}_{-t}(n) X^n$ and its $q$-Pochhammer quotient identities
  $f_2^t / f_1^{2t} = (f_2 / f_1^2)^t$ over commutative rings and fields.
- `ColoredOverpartition.overpartitionSeries_eq_tprod_dyadicRamanujanPhiFactor`,
  `ColoredOverpartition.generatingSeries_eq_tprod_dyadicRamanujanPhiFactor_pow`,
  `ColoredOverpartition.generatingSeries_eq_prod_range_pow_mul_tprod_add_pow`,
  `ColoredOverpartition.generatingSeries_eq_prod_range_pow_mul_expand`: infinite dyadic Ramanujan
  theta product representation $\bigl(\prod_{i \ge 0} \varphi(X^{2^i})^{2^i}\bigr)^t$ and finite
  dyadic prefix-tail factorizations.

## Source correspondence

Formalizes the foundational definitions and generating-function identities of
`arXiv:2307.01272v1` (`main.tex`):

- Section 1 (`main.tex`, lines 83–106, equation `(1)` / `\label{originalgenfn}`):
  `ColoredOverpartition`, `ColoredOverpartition.equivTupleOverpartitions`,
  `ColoredOverpartition.count`, `ColoredOverpartition.equivOverpartitionsOne`,
  `ColoredOverpartition.equivSucc`, `ColoredOverpartition.count_succ_antidiagonal`,
  `ColoredOverpartition.count_succ_range`, `ColoredOverpartition.overpartitionCount_four`,
  `ColoredOverpartition.count_one_four`, `ColoredOverpartition.generatingSeries`,
  `ColoredOverpartition.generatingSeries_eq_overpartitionSeries_pow`,
  `ColoredOverpartition.generatingSeries_mul_pentagonalSeries_pow`,
  `ColoredOverpartition.generatingSeries_eq_expand_two_pow_mul_ringInverse`,
  `ColoredOverpartition.generatingSeries_eq_mul_ringInverse_pow`,
  `ColoredOverpartition.generatingSeries_eq_div_pentagonalSeries_pow`,
  `ColoredOverpartition.generatingSeries_eq_div_pentagonalSeries_sq_pow`.
- Section 2 (`main.tex`, lines 195–210):
  `ColoredOverpartition.overpartitionSeries_eq_tprod_dyadicRamanujanPhiFactor`,
  `ColoredOverpartition.generatingSeries_eq_tprod_dyadicRamanujanPhiFactor_pow`,
  `ColoredOverpartition.generatingSeries_eq_prod_range_pow_mul_tprod_add_pow`,
  `ColoredOverpartition.generatingSeries_eq_prod_range_pow_mul_expand`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01272

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-- A `t`-colored overpartition of `n`, consisting of a multiset `parts` of positive-size colored
parts `(size, color) ∈ ℕ × Fin t` summing to `n` together with a finite set `overlined` of distinct
`(size, color)` pairs occurring in `parts` whose first occurrence is overlined. -/
@[ext]
structure ColoredOverpartition (t n : ℕ) where
  /-- Multiset of colored parts `(size, color) ∈ ℕ × Fin t`. -/
  parts : Multiset (ℕ × Fin t)
  /-- Every colored part has positive size. -/
  parts_pos : ∀ x ∈ parts, 0 < x.1
  /-- The sizes of all colored parts sum to `n`. -/
  parts_sum : (parts.map Prod.fst).sum = n
  /-- Distinct `(size, color)` pairs whose first occurrence is overlined. -/
  overlined : Finset (ℕ × Fin t)
  /-- Every overlined `(size, color)` pair occurs in `parts`. -/
  overlined_subset : overlined ⊆ parts.toFinset

namespace ColoredOverpartition

/-! ### Private Multiset and Finset Color-Decomposition Helpers -/

private theorem count_map_fst_filter_color {t : ℕ} (s : Multiset (ℕ × Fin t)) (c : Fin t)
    (a : ℕ) : ((s.filter fun x ↦ x.2 = c).map Prod.fst).count a = s.count (a, c) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rcases x with ⟨b, d⟩; rw [Multiset.filter_cons]
    by_cases hd : d = c
    · subst hd; simp [Multiset.count_cons, ih]
    · rw [ite_eq_right hd, zero_add, ih, Multiset.count_cons_of_ne]
      exact fun h ↦ hd (Prod.mk.inj h).2.symm

private theorem sum_color_parts_eq_sum_map_fst {t : ℕ} (s : Multiset (ℕ × Fin t)) :
    (∑ i : Fin t, ((s.filter fun x ↦ x.2 = i).map Prod.fst).sum) = (s.map Prod.fst).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rcases x with ⟨a, c⟩
    have hstep :
        (fun i : Fin t ↦ ((((a, c) ::ₘ s).filter fun y ↦ y.2 = i).map Prod.fst).sum) =
          fun i ↦ (if c = i then a else 0) + ((s.filter fun y ↦ y.2 = i).map Prod.fst).sum := by
      funext i; rw [Multiset.filter_cons]; by_cases hci : c = i <;> simp [hci]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ c,
      ite_eq_left (Finset.mem_univ c), ih, Multiset.map_cons, Multiset.sum_cons]

private theorem count_sum_map_color {t : ℕ} (M : Fin t → Multiset ℕ) (a : ℕ) (c : Fin t) :
    (∑ i : Fin t, (M i).map (·, i)).count (a, c) = (M c).count a := by
  rw [Multiset.count_sum', Finset.sum_eq_single c]
  · exact Multiset.count_map_eq_count' (·, c) (M c) (fun _ _ h ↦ (Prod.mk.inj h).1) a
  · intro i _ hic; refine Multiset.count_eq_zero_of_notMem fun hmem ↦ ?_
    obtain ⟨_, _, hb⟩ := Multiset.mem_map.mp hmem; exact hic (Prod.mk.inj hb).2
  · exact fun hc ↦ absurd (Finset.mem_univ c) hc

private theorem sum_map_fst_sum_map_color {t : ℕ} (M : Fin t → Multiset ℕ) :
    ((∑ i : Fin t, (M i).map (·, i)).map Prod.fst).sum = ∑ i : Fin t, (M i).sum := by
  suffices ∀ A : Finset (Fin t),
      ((∑ i ∈ A, (M i).map (·, i)).map Prod.fst).sum = ∑ i ∈ A, (M i).sum from this Finset.univ
  intro A; induction A using Finset.cons_induction with
  | empty => simp
  | cons i A _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_map, Function.comp_def, Multiset.map_id']

private theorem mem_image_fst_filter_color {t : ℕ} (S : Finset (ℕ × Fin t)) (c : Fin t) (a : ℕ) :
    a ∈ (S.filter fun x ↦ x.2 = c).image Prod.fst ↔ (a, c) ∈ S := by
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨h, rfl⟩, rfl⟩ ↦ h, fun h ↦ ⟨a, c, ⟨h, rfl⟩, rfl⟩⟩

private theorem mem_biUnion_image_color {t : ℕ} (T : Fin t → Finset ℕ) (a : ℕ) (c : Fin t) :
    (a, c) ∈ Finset.univ.biUnion (fun i : Fin t ↦ (T i).image (·, i)) ↔ a ∈ T c := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨_, _, hb, hp⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact hb,
    fun ha ↦ ⟨c, a, ha, rfl⟩⟩

private def initParts {t : ℕ} (s : Multiset (ℕ × Fin (t + 1))) : Multiset (ℕ × Fin t) :=
  ∑ i : Fin t, ((s.filter fun x ↦ x.2 = i.castSucc).map Prod.fst).map (·, i)

private theorem count_initParts {t : ℕ} (s : Multiset (ℕ × Fin (t + 1))) (a : ℕ) (i : Fin t) :
    (initParts s).count (a, i) = s.count (a, i.castSucc) := by
  rw [initParts, count_sum_map_color, count_map_fst_filter_color]

private theorem sum_initParts_add_last {t : ℕ} (s : Multiset (ℕ × Fin (t + 1))) :
    ((initParts s).map Prod.fst).sum +
        ((s.filter fun x ↦ x.2 = Fin.last t).map Prod.fst).sum = (s.map Prod.fst).sum := by
  rw [initParts, sum_map_fst_sum_map_color,
    ← Fin.sum_univ_castSucc (f := fun j ↦ ((s.filter fun x ↦ x.2 = j).map Prod.fst).sum),
    sum_color_parts_eq_sum_map_fst]

private def initOverlined {t : ℕ} (S : Finset (ℕ × Fin (t + 1))) : Finset (ℕ × Fin t) :=
  Finset.univ.biUnion fun i : Fin t ↦
    ((S.filter fun x ↦ x.2 = i.castSucc).image Prod.fst).image (·, i)

private theorem mem_initOverlined {t : ℕ} (S : Finset (ℕ × Fin (t + 1))) (a : ℕ) (i : Fin t) :
    (a, i) ∈ initOverlined S ↔ (a, i.castSucc) ∈ S := by
  rw [initOverlined, mem_biUnion_image_color, mem_image_fst_filter_color]

private theorem count_map_castSucc_eq {t : ℕ} (s : Multiset (ℕ × Fin t)) (a : ℕ) (i : Fin t) :
    (s.map (Prod.map id Fin.castSucc)).count (a, i.castSucc) = s.count (a, i) :=
  Multiset.count_map_eq_count' _ s
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Fin.castSucc_injective t (Prod.mk.inj h).2))
    (a, i)

private theorem count_map_castSucc_last {t : ℕ} (s : Multiset (ℕ × Fin t)) (a : ℕ) :
    (s.map (Prod.map id Fin.castSucc)).count (a, Fin.last t) = 0 :=
  Multiset.count_eq_zero_of_notMem fun hm ↦ by
    obtain ⟨⟨_, i⟩, _, hp⟩ := Multiset.mem_map.mp hm
    exact Fin.castSucc_ne_last i (Prod.mk.inj hp).2

private theorem count_map_last_eq {t : ℕ} (s : Multiset ℕ) (a : ℕ) :
    (s.map (·, Fin.last t)).count (a, Fin.last t) = s.count a :=
  Multiset.count_map_eq_count' (·, Fin.last t) s (fun _ _ h ↦ (Prod.mk.inj h).1) a

private theorem count_map_last_castSucc {t : ℕ} (s : Multiset ℕ) (a : ℕ) (i : Fin t) :
    (s.map (·, Fin.last t)).count (a, i.castSucc) = 0 :=
  Multiset.count_eq_zero_of_notMem fun hm ↦ by
    obtain ⟨_, _, hp⟩ := Multiset.mem_map.mp hm
    exact Fin.castSucc_ne_last i (Prod.mk.inj hp).2.symm

private theorem mem_image_castSucc_iff {t : ℕ} (A : Finset (ℕ × Fin t)) (a : ℕ) (i : Fin t) :
    (a, i.castSucc) ∈ A.image (Prod.map id Fin.castSucc) ↔ (a, i) ∈ A := by
  simp only [Finset.mem_image, Prod.exists]
  refine ⟨fun ⟨b, j, hj, hp⟩ ↦ ?_, fun h ↦ ⟨a, i, h, rfl⟩⟩
  obtain ⟨rfl, hc⟩ := Prod.mk.inj (show (b, j.castSucc) = (a, i.castSucc) from hp)
  exact Fin.castSucc_injective t hc ▸ hj

private theorem notMem_image_castSucc_last {t : ℕ} (A : Finset (ℕ × Fin t)) (a : ℕ) :
    (a, Fin.last t) ∉ A.image (Prod.map id Fin.castSucc) := by
  simp only [Finset.mem_image, Prod.exists, not_exists, not_and]
  exact fun _ i _ hp ↦ Fin.castSucc_ne_last i (Prod.mk.inj hp).2

private theorem mem_image_last_iff {t : ℕ} (B : Finset ℕ) (a : ℕ) :
    (a, Fin.last t) ∈ B.image (·, Fin.last t) ↔ a ∈ B := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨_, hb, hp⟩ ↦ (Prod.mk.inj hp).1 ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

private theorem notMem_image_last_castSucc {t : ℕ} (B : Finset ℕ) (a : ℕ) (i : Fin t) :
    (a, i.castSucc) ∉ B.image (·, Fin.last t) := by
  simp only [Finset.mem_image, not_exists, not_and]
  exact fun _ _ hp ↦ Fin.castSucc_ne_last i (Prod.mk.inj hp).2.symm

private theorem sigma_tuple_ext {t n : ℕ}
    {x y : Σ v : {v : Fin t → Fin (n + 1) // ∑ i, (v i : ℕ) = n},
      ∀ i : Fin t, {x // x ∈ Nat.Partition.overpartitions (v.1 i)}}
    (hv : ∀ i : Fin t, (x.1.1 i : ℕ) = (y.1.1 i : ℕ))
    (hp : ∀ i : Fin t, (x.2 i).1.1.parts = (y.2 i).1.1.parts)
    (ho : ∀ i : Fin t, (x.2 i).1.2 = (y.2 i).1.2) : x = y := by
  obtain ⟨v₁, f₁⟩ := x; obtain ⟨v₂, f₂⟩ := y; dsimp only at hv hp ho
  have hv_eq : v₁ = v₂ := Subtype.ext (funext fun i ↦ Fin.ext (hv i)); subst hv_eq
  exact congrArg (Sigma.mk v₁)
    (funext fun i ↦ Subtype.ext (Prod.ext (Nat.Partition.ext (hp i)) (ho i)))

private theorem sigma_succ_ext {t n : ℕ}
    {x y : Σ k : Fin (n + 1),
      ColoredOverpartition t k.1 × {z // z ∈ Nat.Partition.overpartitions (n - k.1)}}
    (hk : (x.1 : ℕ) = (y.1 : ℕ)) (hq_parts : x.2.1.parts = y.2.1.parts)
    (hq_over : x.2.1.overlined = y.2.1.overlined)
    (hr_parts : x.2.2.1.1.parts = y.2.2.1.1.parts)
    (hr_over : x.2.2.1.2 = y.2.2.1.2) : x = y := by
  obtain ⟨k₁, q₁, r₁⟩ := x; obtain ⟨k₂, q₂, r₂⟩ := y
  dsimp only at hk hq_parts hq_over hr_parts hr_over
  have hk_eq : k₁ = k₂ := Fin.ext hk; subst hk_eq
  exact congrArg (Sigma.mk k₁)
    (Prod.ext (ColoredOverpartition.ext hq_parts hq_over)
      (Subtype.ext (Prod.ext (Nat.Partition.ext hr_parts) hr_over)))

/-! ### Decidable Equality, Tuple Decomposition, and Counting Function -/

/-- Decidable equality on `ColoredOverpartition t n`. -/
instance instDecidableEq (t n : ℕ) : DecidableEq (ColoredOverpartition t n) := fun p q ↦
  decidable_of_iff (p.parts = q.parts ∧ p.overlined = q.overlined)
    ⟨fun ⟨hp, ho⟩ ↦ ColoredOverpartition.ext hp ho, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Canonical bijection decomposing a `t`-colored overpartition of `n` by color `i : Fin t` into a
bounded size vector `v : {v : Fin t → Fin (n + 1) // ∑ i, (v i : ℕ) = n}` and a `t`-tuple of
overpartitions `∀ i : Fin t, {x // x ∈ Nat.Partition.overpartitions (v.1 i)}`. -/
def equivTupleOverpartitions (t n : ℕ) :
    ColoredOverpartition t n ≃
      Σ v : {v : Fin t → Fin (n + 1) // ∑ i, (v i : ℕ) = n},
        ∀ i : Fin t, {x // x ∈ Nat.Partition.overpartitions (v.1 i)} where
  toFun p :=
    have hsum : (∑ i : Fin t, ((p.parts.filter fun x ↦ x.2 = i).map Prod.fst).sum) = n :=
      (sum_color_parts_eq_sum_map_fst p.parts).trans p.parts_sum
    let v : {v : Fin t → Fin (n + 1) // ∑ i, (v i : ℕ) = n} :=
      ⟨fun i ↦ ⟨((p.parts.filter fun x ↦ x.2 = i).map Prod.fst).sum,
        Nat.lt_succ_of_le <|
          (Finset.single_le_sum (f := fun j : Fin t ↦
              ((p.parts.filter fun x ↦ x.2 = j).map Prod.fst).sum)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum⟩, hsum⟩
    ⟨v, fun i ↦
      ⟨(⟨(p.parts.filter fun x ↦ x.2 = i).map Prod.fst,
          fun ha ↦ by
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
            exact p.parts_pos x (Multiset.mem_of_mem_filter hx),
          rfl⟩,
        (p.overlined.filter fun x ↦ x.2 = i).image Prod.fst),
      by
        rw [Nat.Partition.mem_overpartitions, Nat.Partition.isOverpartition_iff]
        intro a ha
        have hac : (a, i) ∈ p.overlined := (mem_image_fst_filter_color p.overlined i a).mp ha
        have hmem : (a, i) ∈ p.parts := Multiset.mem_toFinset.mp (p.overlined_subset hac)
        exact Multiset.mem_toFinset.mpr
          (Multiset.mem_map.mpr ⟨(a, i), Multiset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)⟩⟩
  invFun y :=
    { parts := ∑ i : Fin t, (y.2 i).1.1.parts.map (·, i)
      parts_pos := fun x hx ↦ by
        obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hi
        exact (y.2 i).1.1.parts_pos ha
      parts_sum := by
        rw [sum_map_fst_sum_map_color]
        calc (∑ i : Fin t, (y.2 i).1.1.parts.sum)
            = ∑ i : Fin t, (y.1.1 i : ℕ) :=
                Finset.sum_congr rfl fun i _ ↦ (y.2 i).1.1.parts_sum
          _ = n := y.1.2
      overlined := Finset.univ.biUnion fun i : Fin t ↦ (y.2 i).1.2.image (·, i)
      overlined_subset := fun ⟨a, c⟩ hx ↦ by
        have ha : a ∈ (y.2 c).1.2 :=
          (mem_biUnion_image_color (fun i ↦ (y.2 i).1.2) a c).mp hx
        have hsub := Nat.Partition.mem_overpartitions.mp (y.2 c).2
        have hpart : a ∈ (y.2 c).1.1.parts := Multiset.mem_toFinset.mp (hsub ha)
        refine Multiset.mem_toFinset.mpr (Multiset.mem_sum.mpr ?_)
        exact ⟨c, Finset.mem_univ c, Multiset.mem_map.mpr ⟨a, hpart, rfl⟩⟩ }
  left_inv p := by
    refine ColoredOverpartition.ext ?_ ?_
    · refine Multiset.ext.mpr fun ⟨a, c⟩ ↦ ?_
      dsimp only
      rw [count_sum_map_color, count_map_fst_filter_color]
    · ext ⟨a, c⟩
      dsimp only
      rw [mem_biUnion_image_color, mem_image_fst_filter_color]
  right_inv y := by
    obtain ⟨⟨v, hv⟩, f⟩ := y
    have hparts : ∀ i : Fin t,
        (((∑ j : Fin t, (f j).1.1.parts.map (·, j)).filter fun x ↦ x.2 = i).map Prod.fst) =
          (f i).1.1.parts := fun i ↦
      Multiset.ext.mpr fun a ↦ by rw [count_map_fst_filter_color, count_sum_map_color]
    refine sigma_tuple_ext ?_ hparts fun i ↦ ?_
    · intro i
      dsimp only
      rw [hparts i, (f i).1.1.parts_sum]
    · ext a
      dsimp only
      rw [mem_image_fst_filter_color, mem_biUnion_image_color]

@[simp] theorem equivTupleOverpartitions_apply_fst_coe (t n : ℕ) (p : ColoredOverpartition t n)
    (i : Fin t) :
    (((equivTupleOverpartitions t n p).1.1 i : Fin (n + 1)) : ℕ) =
      ((p.parts.filter fun x ↦ x.2 = i).map Prod.fst).sum := by dsimp [equivTupleOverpartitions]

@[simp] theorem equivTupleOverpartitions_apply_snd_parts (t n : ℕ) (p : ColoredOverpartition t n)
    (i : Fin t) :
    ((equivTupleOverpartitions t n p).2 i).1.1.parts =
      (p.parts.filter fun x ↦ x.2 = i).map Prod.fst := by dsimp [equivTupleOverpartitions]

@[simp] theorem equivTupleOverpartitions_apply_snd_overlined (t n : ℕ)
    (p : ColoredOverpartition t n) (i : Fin t) :
    ((equivTupleOverpartitions t n p).2 i).1.2 =
      (p.overlined.filter fun x ↦ x.2 = i).image Prod.fst := by dsimp [equivTupleOverpartitions]

@[simp] theorem equivTupleOverpartitions_symm_apply_parts (t n : ℕ)
    (y : Σ v : {v : Fin t → Fin (n + 1) // ∑ i, (v i : ℕ) = n},
      ∀ i : Fin t, {x // x ∈ Nat.Partition.overpartitions (v.1 i)}) :
    ((equivTupleOverpartitions t n).symm y).parts =
      ∑ i : Fin t, (y.2 i).1.1.parts.map (·, i) := by dsimp [equivTupleOverpartitions]

@[simp] theorem equivTupleOverpartitions_symm_apply_overlined (t n : ℕ)
    (y : Σ v : {v : Fin t → Fin (n + 1) // ∑ i, (v i : ℕ) = n},
      ∀ i : Fin t, {x // x ∈ Nat.Partition.overpartitions (v.1 i)}) :
    ((equivTupleOverpartitions t n).symm y).overlined =
      Finset.univ.biUnion fun i : Fin t ↦ (y.2 i).1.2.image (·, i) := by
  dsimp [equivTupleOverpartitions]

/-- Finite enumeration of `ColoredOverpartition t n` induced by `equivTupleOverpartitions`. -/
instance instFintype (t n : ℕ) : Fintype (ColoredOverpartition t n) :=
  Fintype.ofEquiv _ (equivTupleOverpartitions t n).symm

/-- Number $\overline{p}_{-t}(n)$ of `t`-colored overpartitions of `n`. -/
def count (t n : ℕ) : ℕ := Fintype.card (ColoredOverpartition t n)

theorem count_def (t n : ℕ) : count t n = Fintype.card (ColoredOverpartition t n) := by
  dsimp [count]

/-! ### Base Cases, Single-Color Equivalence, and Color-Splitting Recurrence -/

/-- For every `t`, there is a unique `t`-colored overpartition of `0`, namely the empty one. -/
instance instUniqueZero (t : ℕ) : Unique (ColoredOverpartition t 0) where
  default :=
    { parts := 0
      parts_pos := fun x hx ↦ absurd hx (Multiset.notMem_zero x)
      parts_sum := rfl
      overlined := ∅
      overlined_subset := Finset.empty_subset _ }
  uniq p := by
    have hp : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
      have hpos := p.parts_pos x hx
      have hle : x.1 ≤ (p.parts.map Prod.fst).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hx)
      rw [p.parts_sum] at hle; omega
    have ho : p.overlined = ∅ := by
      have hsub := p.overlined_subset
      rw [hp, Multiset.toFinset_zero] at hsub
      exact Finset.subset_empty.mp hsub
    exact ColoredOverpartition.ext hp ho

@[simp] theorem default_zero_parts (t : ℕ) : (default : ColoredOverpartition t 0).parts = 0 := by
  dsimp [default]

@[simp] theorem default_zero_overlined (t : ℕ) :
    (default : ColoredOverpartition t 0).overlined = ∅ := by dsimp [default]

/-- For every `t`, the number $\overline{p}_{-t}(0)$ of `t`-colored overpartitions of `0` is `1`.
-/
@[simp, grind =]
theorem count_zero (t : ℕ) : count t 0 = 1 := by
  rw [count_def]
  exact Fintype.card_unique

/-- For every positive integer `n`, there are no `0`-colored overpartitions of `n`. -/
theorem instIsEmptyZeroColors {n : ℕ} (hn : 0 < n) : IsEmpty (ColoredOverpartition 0 n) :=
  ⟨fun p ↦ by
    have hp : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x _ ↦ Fin.elim0 x.2
    have hsum := p.parts_sum
    rw [hp, Multiset.map_zero, Multiset.sum_zero] at hsum
    omega⟩

/-- Typeclass witness of emptiness of `ColoredOverpartition 0 n` when `[NeZero n]`. -/
instance instIsEmptyZeroColorsNeZero (n : ℕ) [NeZero n] : IsEmpty (ColoredOverpartition 0 n) :=
  instIsEmptyZeroColors (Nat.pos_of_ne_zero (NeZero.ne n))

/-- For every positive integer `n`, $\overline{p}_{0}(n) = 0$. -/
theorem count_zero_left_of_pos {n : ℕ} (hn : 0 < n) : count 0 n = 0 := by
  have := instIsEmptyZeroColors hn
  rw [count_def]
  exact Fintype.card_eq_zero

/-- Canonical bijection between `1`-colored overpartitions of `n` and ordinary overpartitions of
`n`. -/
def equivOverpartitionsOne (n : ℕ) :
    ColoredOverpartition 1 n ≃ {x // x ∈ Nat.Partition.overpartitions n} where
  toFun p :=
    ⟨(⟨p.parts.map Prod.fst,
        fun ha ↦ by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
          exact p.parts_pos x hx,
        p.parts_sum⟩,
      p.overlined.image Prod.fst),
    by
      rw [Nat.Partition.mem_overpartitions, Nat.Partition.isOverpartition_iff]
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact Multiset.mem_toFinset.mpr
        (Multiset.mem_map_of_mem Prod.fst (Multiset.mem_toFinset.mp (p.overlined_subset hx)))⟩
  invFun y :=
    { parts := y.1.1.parts.map (·, 0)
      parts_pos := fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
        exact y.1.1.parts_pos ha
      parts_sum := by
        rw [Multiset.map_map, Function.comp_def, Multiset.map_id', y.1.1.parts_sum]
      overlined := y.1.2.image (·, 0)
      overlined_subset := fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have hpart : a ∈ y.1.1.parts :=
          Multiset.mem_toFinset.mp ((Nat.Partition.mem_overpartitions.mp y.2) ha)
        exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨a, hpart, rfl⟩) }
  left_inv p := by
    refine ColoredOverpartition.ext ?_ ?_
    · dsimp only
      rw [Multiset.map_map, Function.comp_def]
      conv_rhs => rw [← Multiset.map_id p.parts]
      exact Multiset.map_congr rfl fun ⟨a, c⟩ _ ↦ Prod.ext rfl (Subsingleton.elim 0 c)
    · ext ⟨a, c⟩
      simp [Subsingleton.elim c 0]
  right_inv y := by
    obtain ⟨⟨p, S⟩, hy⟩ := y
    refine Subtype.ext (Prod.ext (Nat.Partition.ext ?_) ?_)
    · dsimp only
      rw [Multiset.map_map, Function.comp_def, Multiset.map_id']
    · ext a
      simp

@[simp] theorem equivOverpartitionsOne_apply_fst_parts (n : ℕ) (p : ColoredOverpartition 1 n) :
    (equivOverpartitionsOne n p).1.1.parts = p.parts.map Prod.fst := by
  dsimp [equivOverpartitionsOne]

@[simp] theorem equivOverpartitionsOne_apply_snd (n : ℕ) (p : ColoredOverpartition 1 n) :
    (equivOverpartitionsOne n p).1.2 = p.overlined.image Prod.fst := by
  dsimp [equivOverpartitionsOne]

@[simp] theorem equivOverpartitionsOne_symm_apply_parts (n : ℕ)
    (y : {x // x ∈ Nat.Partition.overpartitions n}) :
    ((equivOverpartitionsOne n).symm y).parts = y.1.1.parts.map (·, 0) := by
  dsimp [equivOverpartitionsOne]

@[simp] theorem equivOverpartitionsOne_symm_apply_overlined (n : ℕ)
    (y : {x // x ∈ Nat.Partition.overpartitions n}) :
    ((equivOverpartitionsOne n).symm y).overlined = y.1.2.image (·, 0) := by
  dsimp [equivOverpartitionsOne]

/-- For `t = 1`, the `1`-colored overpartition count $\overline{p}_{-1}(n)$ equals the ordinary
overpartition count $\overline{p}(n)$. -/
@[simp, grind =]
theorem count_one (n : ℕ) : count 1 n = Nat.Partition.overpartitionCount n := by
  rw [count_def, Nat.Partition.overpartitionCount_def, ← Fintype.card_coe]
  exact Fintype.card_congr (equivOverpartitionsOne n)

/-- Canonical bijection splitting a `(t + 1)`-colored overpartition of `n` into the `t`-colored
overpartition formed by its parts of color `< t` (summing to `k ≤ n`) and the ordinary
overpartition of `n - k` formed by its parts of color `Fin.last t`. -/
def equivSucc (t n : ℕ) :
    ColoredOverpartition (t + 1) n ≃
      Σ k : Fin (n + 1),
        ColoredOverpartition t k.1 × {x // x ∈ Nat.Partition.overpartitions (n - k.1)} where
  toFun p :=
    have hsplit :
        ((initParts p.parts).map Prod.fst).sum +
          ((p.parts.filter fun x ↦ x.2 = Fin.last t).map Prod.fst).sum = n :=
      (sum_initParts_add_last p.parts).trans p.parts_sum
    let k : Fin (n + 1) := ⟨((initParts p.parts).map Prod.fst).sum, Nat.lt_succ_of_le (by omega)⟩
    ⟨k,
      { parts := initParts p.parts
        parts_pos := fun ⟨a, i⟩ hx ↦ by
          have hc : (initParts p.parts).count (a, i) ≠ 0 := Multiset.count_ne_zero.mpr hx
          rw [count_initParts] at hc
          exact p.parts_pos (a, i.castSucc) (Multiset.count_ne_zero.mp hc)
        parts_sum := rfl
        overlined := initOverlined p.overlined
        overlined_subset := fun ⟨a, i⟩ hx ↦ by
          have hmem : (a, i.castSucc) ∈ p.parts :=
            Multiset.mem_toFinset.mp
              (p.overlined_subset ((mem_initOverlined p.overlined a i).mp hx))
          have hc : (initParts p.parts).count (a, i) ≠ 0 := by
            rw [count_initParts]
            exact Multiset.count_ne_zero.mpr hmem
          exact Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hc) },
      ⟨(⟨(p.parts.filter fun x ↦ x.2 = Fin.last t).map Prod.fst,
          fun ha ↦ by
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
            exact p.parts_pos x (Multiset.mem_of_mem_filter hx),
          by have hk : (k : ℕ) = ((initParts p.parts).map Prod.fst).sum := rfl
             omega⟩,
        (p.overlined.filter fun x ↦ x.2 = Fin.last t).image Prod.fst),
      by
        rw [Nat.Partition.mem_overpartitions, Nat.Partition.isOverpartition_iff]
        intro a ha
        have hac : (a, Fin.last t) ∈ p.overlined :=
          (mem_image_fst_filter_color p.overlined (Fin.last t) a).mp ha
        have hmem : (a, Fin.last t) ∈ p.parts := Multiset.mem_toFinset.mp (p.overlined_subset hac)
        exact Multiset.mem_toFinset.mpr
          (Multiset.mem_map.mpr ⟨(a, Fin.last t), Multiset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)⟩⟩
  invFun y :=
    have hk_le : y.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.2
    { parts := y.2.1.parts.map (Prod.map id Fin.castSucc) + y.2.2.1.1.parts.map (·, Fin.last t)
      parts_pos := fun x hx ↦ by
        rcases Multiset.mem_add.mp hx with hx | hx
        · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          exact y.2.1.parts_pos z hz
        · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
          exact y.2.2.1.1.parts_pos ha
      parts_sum := by
        rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
        have h1 : (Prod.fst ∘ Prod.map (id : ℕ → ℕ) (Fin.castSucc (n := t))) = Prod.fst :=
          funext fun ⟨_, _⟩ ↦ rfl
        have h2 : (Prod.fst ∘ fun a : ℕ ↦ (a, Fin.last t)) = (id : ℕ → ℕ) :=
          funext fun _ ↦ rfl
        rw [h1, h2, Multiset.map_id, y.2.1.parts_sum, y.2.2.1.1.parts_sum,
          Nat.add_sub_of_le hk_le]
      overlined :=
        y.2.1.overlined.image (Prod.map id Fin.castSucc) ∪ y.2.2.1.2.image (·, Fin.last t)
      overlined_subset := fun x hx ↦ by
        rw [Multiset.mem_toFinset, Multiset.mem_add]
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          exact Or.inl (Multiset.mem_map_of_mem _
            (Multiset.mem_toFinset.mp (y.2.1.overlined_subset hz)))
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          have hpart : a ∈ y.2.2.1.1.parts :=
            Multiset.mem_toFinset.mp ((Nat.Partition.mem_overpartitions.mp y.2.2.2) ha)
          exact Or.inr (Multiset.mem_map.mpr ⟨a, hpart, rfl⟩) }
  left_inv p := by
    refine ColoredOverpartition.ext ?_ ?_
    · refine Multiset.ext.mpr fun ⟨a, d⟩ ↦ ?_
      dsimp only
      rw [Multiset.count_add]
      induction d using Fin.lastCases with
      | last =>
        rw [count_map_castSucc_last, zero_add, count_map_last_eq, count_map_fst_filter_color]
      | cast i =>
        rw [count_map_last_castSucc, add_zero, count_map_castSucc_eq, count_initParts]
    · ext ⟨a, d⟩
      dsimp only
      rw [Finset.mem_union]
      induction d using Fin.lastCases with
      | last =>
        rw [or_iff_right (notMem_image_castSucc_last _ a), mem_image_last_iff,
          mem_image_fst_filter_color]
      | cast i =>
        rw [or_iff_left (notMem_image_last_castSucc _ a i), mem_image_castSucc_iff,
          mem_initOverlined]
  right_inv y := by
    obtain ⟨k, q, ⟨⟨r, S⟩, hrS⟩⟩ := y
    have hinit_parts :
        initParts (q.parts.map (Prod.map id Fin.castSucc) + r.parts.map (·, Fin.last t)) =
          q.parts :=
      Multiset.ext.mpr fun ⟨a, i⟩ ↦ by
        rw [count_initParts, Multiset.count_add, count_map_last_castSucc, add_zero,
          count_map_castSucc_eq]
    have hlast_parts :
        (((q.parts.map (Prod.map id Fin.castSucc) + r.parts.map (·, Fin.last t)).filter
          fun z ↦ z.2 = Fin.last t).map Prod.fst) = r.parts :=
      Multiset.ext.mpr fun a ↦ by
        rw [count_map_fst_filter_color, Multiset.count_add, count_map_castSucc_last, zero_add,
          count_map_last_eq]
    refine sigma_succ_ext (by dsimp only; rw [hinit_parts, q.parts_sum]) hinit_parts ?_
      hlast_parts ?_
    · ext ⟨a, i⟩
      dsimp only
      rw [mem_initOverlined, Finset.mem_union, or_iff_left (notMem_image_last_castSucc S a i),
        mem_image_castSucc_iff]
    · ext a
      dsimp only
      rw [mem_image_fst_filter_color, Finset.mem_union,
        or_iff_right (notMem_image_castSucc_last q.overlined a), mem_image_last_iff]

@[simp] theorem equivSucc_apply_fst_coe (t n : ℕ) (p : ColoredOverpartition (t + 1) n) :
    ((equivSucc t n p).1 : ℕ) =
      ∑ i : Fin t, ((p.parts.filter fun x ↦ x.2 = i.castSucc).map Prod.fst).sum := by
  dsimp [equivSucc, initParts]; exact sum_map_fst_sum_map_color _

@[simp] theorem equivSucc_apply_snd_fst_parts (t n : ℕ) (p : ColoredOverpartition (t + 1) n) :
    (equivSucc t n p).2.1.parts =
      ∑ i : Fin t, ((p.parts.filter fun x ↦ x.2 = i.castSucc).map Prod.fst).map (·, i) := by
  dsimp [equivSucc]; rfl

@[simp] theorem equivSucc_apply_snd_fst_overlined (t n : ℕ) (p : ColoredOverpartition (t + 1) n) :
    (equivSucc t n p).2.1.overlined =
      Finset.univ.biUnion fun i : Fin t ↦
        ((p.overlined.filter fun x ↦ x.2 = i.castSucc).image Prod.fst).image (·, i) := by
  dsimp [equivSucc]; rfl

@[simp] theorem equivSucc_apply_snd_snd_fst_parts (t n : ℕ) (p : ColoredOverpartition (t + 1) n) :
    (equivSucc t n p).2.2.1.1.parts =
      (p.parts.filter fun x ↦ x.2 = Fin.last t).map Prod.fst := by dsimp [equivSucc]

@[simp] theorem equivSucc_apply_snd_snd_snd (t n : ℕ) (p : ColoredOverpartition (t + 1) n) :
    (equivSucc t n p).2.2.1.2 =
      (p.overlined.filter fun x ↦ x.2 = Fin.last t).image Prod.fst := by dsimp [equivSucc]

@[simp] theorem equivSucc_symm_apply_parts (t n : ℕ)
    (y : Σ k : Fin (n + 1),
      ColoredOverpartition t k.1 × {x // x ∈ Nat.Partition.overpartitions (n - k.1)}) :
    ((equivSucc t n).symm y).parts =
      y.2.1.parts.map (Prod.map id Fin.castSucc) + y.2.2.1.1.parts.map (·, Fin.last t) := by
  dsimp [equivSucc]

@[simp] theorem equivSucc_symm_apply_overlined (t n : ℕ)
    (y : Σ k : Fin (n + 1),
      ColoredOverpartition t k.1 × {x // x ∈ Nat.Partition.overpartitions (n - k.1)}) :
    ((equivSucc t n).symm y).overlined =
      y.2.1.overlined.image (Prod.map id Fin.castSucc) ∪ y.2.2.1.2.image (·, Fin.last t) := by
  dsimp [equivSucc]

/-- Cauchy-convolution recurrence over `Finset.range (n + 1)` expressing $\overline{p}_{-(t+1)}(n)$
in terms of $\overline{p}_{-t}(k)$ and $\overline{p}(n - k)$. -/
theorem count_succ_range (t n : ℕ) :
    count (t + 1) n =
      ∑ k ∈ Finset.range (n + 1), count t k * Nat.Partition.overpartitionCount (n - k) := by
  rw [count_def, Fintype.card_congr (equivSucc t n), Fintype.card_sigma]
  simp only [Fintype.card_prod, ← count_def, Fintype.card_coe,
    ← Nat.Partition.overpartitionCount_def]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ count t k * Nat.Partition.overpartitionCount (n - k)) (n + 1)

/-- Cauchy-convolution recurrence over `Finset.antidiagonal n` expressing
$\overline{p}_{-(t+1)}(n)$ in terms of $\overline{p}_{-t}(x_1)$ and $\overline{p}(x_2)$. -/
theorem count_succ_antidiagonal (t n : ℕ) :
    count (t + 1) n =
      ∑ x ∈ Finset.antidiagonal n, count t x.1 * Nat.Partition.overpartitionCount x.2 := by
  rw [count_succ_range, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ count t a * Nat.Partition.overpartitionCount b)]

/-! ### Concrete Benchmark Evaluations -/

private theorem overpartitionSeries_mul_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    Nat.Partition.overpartitionSeries R *
        PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) = 1 := by
  refine (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  rw [mul_assoc, PowerSeries.rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries,
    Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq, one_mul]

private noncomputable def phiNegCoeff (m : ℕ) : ℤ :=
  (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)).coeff m

@[simp] private theorem phiNegCoeff_zero : phiNegCoeff 0 = 1 := by
  simp [phiNegCoeff, PowerSeries.coeff_rescale]

@[simp] private theorem phiNegCoeff_one : phiNegCoeff 1 = -2 := by
  rw [phiNegCoeff, PowerSeries.coeff_rescale, show (1 : ℕ) = 1 ^ 2 from rfl,
    PowerSeries.coeff_ramanujanPhi_sq ℤ one_ne_zero]; norm_num

@[simp] private theorem phiNegCoeff_four : phiNegCoeff 4 = 2 := by
  rw [phiNegCoeff, PowerSeries.coeff_rescale, show (4 : ℕ) = 2 ^ 2 from rfl,
    PowerSeries.coeff_ramanujanPhi_sq ℤ (by decide)]; norm_num

private theorem phiNegCoeff_eq_zero_of_not_isSquare {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1)
    (h4 : m ≠ 4) (h9 : m < 9) : phiNegCoeff m = 0 := by
  have hm : ¬ IsSquare m := by
    rintro ⟨k, rfl⟩
    rcases k with _ | _ | _ | k
    · exact h0 rfl
    · exact h1 rfl
    · exact h4 rfl
    · nlinarith
  rw [phiNegCoeff, PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi_eq_zero ℤ hm,
    mul_zero]

@[simp] private theorem phiNegCoeff_two : phiNegCoeff 2 = 0 :=
  phiNegCoeff_eq_zero_of_not_isSquare (by decide) (by decide) (by decide) (by decide)
@[simp] private theorem phiNegCoeff_three : phiNegCoeff 3 = 0 :=
  phiNegCoeff_eq_zero_of_not_isSquare (by decide) (by decide) (by decide) (by decide)
@[simp] private theorem phiNegCoeff_five : phiNegCoeff 5 = 0 :=
  phiNegCoeff_eq_zero_of_not_isSquare (by decide) (by decide) (by decide) (by decide)
@[simp] private theorem phiNegCoeff_six : phiNegCoeff 6 = 0 :=
  phiNegCoeff_eq_zero_of_not_isSquare (by decide) (by decide) (by decide) (by decide)
@[simp] private theorem phiNegCoeff_seven : phiNegCoeff 7 = 0 :=
  phiNegCoeff_eq_zero_of_not_isSquare (by decide) (by decide) (by decide) (by decide)

private theorem sum_overpartitionCount_mul_phiNegCoeff_eq_zero {n : ℕ} (hn : n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
      (Nat.Partition.overpartitionCount k : ℤ) * phiNegCoeff (n - k)) = 0 := by
  have h := congrArg (PowerSeries.coeff n)
    (overpartitionSeries_mul_rescale_neg_one_ramanujanPhi ℤ)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right hn,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (Nat.Partition.overpartitionSeries ℤ).coeff a *
        (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)).coeff b)] at h
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans h
  rw [Nat.Partition.coeff_overpartitionSeries, phiNegCoeff]

/-- Exact evaluation $\overline{p}(4) = 14$ of the number of ordinary overpartitions of `4`. -/
theorem overpartitionCount_four : Nat.Partition.overpartitionCount 4 = 14 := by
  have h := sum_overpartitionCount_mul_phiNegCoeff_eq_zero (show (4 : ℕ) ≠ 0 by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tsub_zero, Nat.reduceSub,
    phiNegCoeff_zero, phiNegCoeff_one, phiNegCoeff_two, phiNegCoeff_three, phiNegCoeff_four,
    Nat.Partition.overpartitionCount_zero, Nat.Partition.overpartitionCount_three] at h
  omega

/-- Exact evaluation $\overline{p}(5) = 24$ of the number of ordinary overpartitions of `5`. -/
theorem overpartitionCount_five : Nat.Partition.overpartitionCount 5 = 24 := by
  have h := sum_overpartitionCount_mul_phiNegCoeff_eq_zero (show (5 : ℕ) ≠ 0 by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tsub_zero, Nat.reduceSub,
    phiNegCoeff_zero, phiNegCoeff_one, phiNegCoeff_two, phiNegCoeff_three, phiNegCoeff_four,
    phiNegCoeff_five, Nat.Partition.overpartitionCount_one, overpartitionCount_four] at h
  omega

/-- Exact evaluation $\overline{p}(6) = 40$ of the number of ordinary overpartitions of `6`. -/
theorem overpartitionCount_six : Nat.Partition.overpartitionCount 6 = 40 := by
  have h := sum_overpartitionCount_mul_phiNegCoeff_eq_zero (show (6 : ℕ) ≠ 0 by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tsub_zero, Nat.reduceSub,
    phiNegCoeff_zero, phiNegCoeff_one, phiNegCoeff_two, phiNegCoeff_three, phiNegCoeff_four,
    phiNegCoeff_five, phiNegCoeff_six, Nat.Partition.overpartitionCount_two,
    overpartitionCount_five] at h
  omega

/-- Exact evaluation $\overline{p}(7) = 64$ of the number of ordinary overpartitions of `7`. -/
theorem overpartitionCount_seven : Nat.Partition.overpartitionCount 7 = 64 := by
  have h := sum_overpartitionCount_mul_phiNegCoeff_eq_zero (show (7 : ℕ) ≠ 0 by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tsub_zero, Nat.reduceSub,
    phiNegCoeff_zero, phiNegCoeff_one, phiNegCoeff_two, phiNegCoeff_three, phiNegCoeff_four,
    phiNegCoeff_five, phiNegCoeff_six, phiNegCoeff_seven, Nat.Partition.overpartitionCount_three,
    overpartitionCount_six] at h
  omega

private theorem count_two_vals :
    count 2 1 = 4 ∧ count 2 2 = 12 ∧ count 2 3 = 32 ∧ count 2 4 = 76 ∧ count 2 5 = 168 ∧
      count 2 6 = 352 ∧ count 2 7 = 704 := by
  simp only [count_succ_range 1, Finset.sum_range_succ, Finset.sum_range_zero, tsub_zero,
    Nat.reduceSub, count_one, Nat.Partition.overpartitionCount_zero,
    Nat.Partition.overpartitionCount_one, Nat.Partition.overpartitionCount_two,
    Nat.Partition.overpartitionCount_three, overpartitionCount_four, overpartitionCount_five,
    overpartitionCount_six, overpartitionCount_seven]
  decide

private theorem count_three_vals :
    count 3 1 = 6 ∧ count 3 2 = 24 ∧ count 3 3 = 80 ∧ count 3 4 = 234 ∧ count 3 5 = 624 ∧
      count 3 6 = 1552 ∧ count 3 7 = 3648 := by
  rcases count_two_vals with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only [count_succ_range 2, Finset.sum_range_succ, Finset.sum_range_zero, tsub_zero,
    Nat.reduceSub, count_zero, h1, h2, h3, h4, h5, h6, h7,
    Nat.Partition.overpartitionCount_zero, Nat.Partition.overpartitionCount_one,
    Nat.Partition.overpartitionCount_two, Nat.Partition.overpartitionCount_three,
    overpartitionCount_four, overpartitionCount_five, overpartitionCount_six,
    overpartitionCount_seven]
  decide

/-- Exact evaluation $\overline{p}_{-1}(4) = 14$. -/
theorem count_one_four : count 1 4 = 14 := by rw [count_one, overpartitionCount_four]

/-- Exact evaluation $\overline{p}_{-2}(1) = 4$. -/
theorem count_two_one : count 2 1 = 4 := count_two_vals.1

/-- Exact evaluation $\overline{p}_{-3}(1) = 6$. -/
theorem count_three_one : count 3 1 = 6 := count_three_vals.1

/-- Exact evaluation $\overline{p}_{-3}(2) = 24$. -/
theorem count_three_two : count 3 2 = 24 := count_three_vals.2.1

/-- Exact evaluation $\overline{p}_{-3}(3) = 80$. -/
theorem count_three_three : count 3 3 = 80 := count_three_vals.2.2.1

/-- Exact evaluation $\overline{p}_{-3}(4) = 234$. -/
theorem count_three_four : count 3 4 = 234 := count_three_vals.2.2.2.1

/-- Exact evaluation $\overline{p}_{-3}(5) = 624$. -/
theorem count_three_five : count 3 5 = 624 := count_three_vals.2.2.2.2.1

/-- Exact evaluation $\overline{p}_{-3}(6) = 1552$. -/
theorem count_three_six : count 3 6 = 1552 := count_three_vals.2.2.2.2.2.1

/-- Exact evaluation $\overline{p}_{-3}(7) = 3648$. -/
theorem count_three_seven : count 3 7 = 3648 := count_three_vals.2.2.2.2.2.2

/-! ### Ordinary Generating Series and $q$-Pochhammer Quotient Identities -/

section GeneratingSeriesSemiring

/-- Ordinary generating series $\sum_{n \ge 0} \overline{p}_{-t}(n) X^n \in R[\![X]\!]$ of
`t`-colored overpartitions over a semiring `R`. -/
noncomputable def generatingSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (count t n : R)

theorem generatingSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    generatingSeries R t = PowerSeries.mk fun n ↦ (count t n : R) := by
  dsimp [generatingSeries]

@[simp, grind =]
theorem coeff_generatingSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (generatingSeries R t).coeff n = (count t n : R) := by
  rw [generatingSeries_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_generatingSeries (R : Type*) [Semiring R] (t : ℕ) :
    (generatingSeries R t).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem generatingSeries_zero (R : Type*) [Semiring R] : generatingSeries R 0 = 1 := by
  ext n
  rw [coeff_generatingSeries, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, count_zero_left_of_pos (Nat.pos_of_ne_zero hn)]

@[simp]
theorem generatingSeries_one (R : Type*) [Semiring R] :
    generatingSeries R 1 = Nat.Partition.overpartitionSeries R := by
  ext n
  simp

/-- One-color step factorization
`generatingSeries R (t + 1) = generatingSeries R t * Nat.Partition.overpartitionSeries R`
over any semiring `R`. -/
theorem generatingSeries_succ (R : Type*) [Semiring R] (t : ℕ) :
    generatingSeries R (t + 1) = generatingSeries R t * Nat.Partition.overpartitionSeries R := by
  ext n
  rw [coeff_generatingSeries, PowerSeries.coeff_mul, count_succ_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_generatingSeries, Nat.Partition.coeff_overpartitionSeries]

@[simp]
theorem map_generatingSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (t : ℕ) :
    PowerSeries.map φ (generatingSeries R t) = generatingSeries S t :=
  PowerSeries.ext fun _ ↦ by simp

/-- Power identity expressing the generating series of `t`-colored overpartitions as the `t`-th
power of the ordinary overpartition generating series:
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n = \bigl(\sum_{n \ge 0} \overline{p}(n) X^n\bigr)^t$. -/
theorem generatingSeries_eq_overpartitionSeries_pow (R : Type*) [Semiring R] (t : ℕ) :
    generatingSeries R t = Nat.Partition.overpartitionSeries R ^ t := by
  induction t with
  | zero => rw [generatingSeries_zero, pow_zero]
  | succ t ih => rw [generatingSeries_succ, ih, pow_succ]

end GeneratingSeriesSemiring

section PentagonalQuotientCommRing
variable (R : Type*) [CommRing R]

/-- Denominator-free Euler pentagonal relation
$\bigl(\sum_{n \ge 0} \overline{p}_{-t}(n) X^n\bigr) f_1^{2t} = f_2^t$ in $R[\![X]\!]$ over any
commutative ring `R`. -/
theorem generatingSeries_mul_pentagonalSeries_pow (t : ℕ) :
    generatingSeries R t * PowerSeries.pentagonalSeries R ^ (2 * t) =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ t := by
  rw [generatingSeries_eq_overpartitionSeries_pow, pow_mul, ← mul_pow,
    Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq]

/-- Unit-inverse quotient representation
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n = f_2^t \cdot \mathrm{Ring.inverse}(f_1^{2t})$ over any
commutative ring `R`. -/
theorem generatingSeries_eq_expand_two_pow_mul_ringInverse (t : ℕ) :
    generatingSeries R t =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ t *
        Ring.inverse (PowerSeries.pentagonalSeries R ^ (2 * t)) := by
  have hU : IsUnit (PowerSeries.pentagonalSeries R ^ (2 * t)) :=
    (PowerSeries.isUnit_pentagonalSeries R).pow (2 * t)
  rw [← generatingSeries_mul_pentagonalSeries_pow, mul_assoc, Ring.mul_inverse_cancel _ hU,
    mul_one]

/-- Powered unit-inverse quotient representation
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n = \bigl(f_2 \cdot \mathrm{Ring.inverse}(f_1^2)\bigr)^t$
over any commutative ring `R`. -/
theorem generatingSeries_eq_mul_ringInverse_pow (t : ℕ) :
    generatingSeries R t =
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
        Ring.inverse (PowerSeries.pentagonalSeries R ^ 2)) ^ t := by
  have h1 : Nat.Partition.overpartitionSeries R =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
        Ring.inverse (PowerSeries.pentagonalSeries R ^ 2) := by
    rw [← Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq, mul_assoc,
      Ring.mul_inverse_cancel _ ((PowerSeries.isUnit_pentagonalSeries R).pow 2), mul_one]
  rw [generatingSeries_eq_overpartitionSeries_pow, h1]

end PentagonalQuotientCommRing

section PentagonalQuotientField
variable (K : Type*) [Field K]

/-- Over a field `K`, quotient identity
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n = f_2^t \cdot (f_1^{2t})^{-1}$ in $K[\![X]\!]$. -/
theorem generatingSeries_eq_div_pentagonalSeries_pow (t : ℕ) :
    generatingSeries K t =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries K) ^ t *
        (PowerSeries.pentagonalSeries K ^ (2 * t))⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr
    (generatingSeries_mul_pentagonalSeries_pow K t)

/-- Over a field `K`, powered quotient identity
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n = \bigl(f_2 \cdot (f_1^2)^{-1}\bigr)^t$ in $K[\![X]\!]$.
-/
theorem generatingSeries_eq_div_pentagonalSeries_sq_pow (t : ℕ) :
    generatingSeries K t =
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries K) *
        (PowerSeries.pentagonalSeries K ^ 2)⁻¹) ^ t := by
  have h1 : Nat.Partition.overpartitionSeries K =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries K) *
        (PowerSeries.pentagonalSeries K ^ 2)⁻¹ :=
    (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr
      (Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq K)
  rw [generatingSeries_eq_overpartitionSeries_pow, h1]

end PentagonalQuotientField

/-! ### Infinite Dyadic Ramanujan Theta Product Representations -/

section DyadicProduct
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Infinite dyadic Ramanujan theta product representation of the ordinary overpartition generating
series: $\sum_{n \ge 0} \overline{p}(n) X^n = \prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i}$ in
`PowerSeries.WithPiTopology` over any Hausdorff topological commutative ring `R`. -/
theorem overpartitionSeries_eq_tprod_dyadicRamanujanPhiFactor :
    Nat.Partition.overpartitionSeries R = ∏' i : ℕ, PowerSeries.dyadicRamanujanPhiFactor R i := by
  refine ((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul_right_cancel ?_
  rw [Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq, mul_comm,
    PowerSeries.pentagonalSeries_sq_mul_tprod_dyadicRamanujanPhiFactor]

/-- Infinite dyadic Ramanujan theta product representation of the `t`-colored overpartition
generating series:
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n =
\bigl(\prod_{i = 0}^{\infty} \varphi(X^{2^i})^{2^i}\bigr)^t$ in `PowerSeries.WithPiTopology` over
any Hausdorff topological commutative ring `R`. -/
theorem generatingSeries_eq_tprod_dyadicRamanujanPhiFactor_pow (t : ℕ) :
    generatingSeries R t = (∏' i : ℕ, PowerSeries.dyadicRamanujanPhiFactor R i) ^ t := by
  rw [generatingSeries_eq_overpartitionSeries_pow,
    overpartitionSeries_eq_tprod_dyadicRamanujanPhiFactor]

/-- Prefix-tail factorization of `generatingSeries R t` at dyadic cutoff `k`:
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n =
\bigl(\prod_{i = 0}^{k - 1} \varphi(X^{2^i})^{2^i}\bigr)^t
\bigl(\prod_{j = 0}^{\infty} \varphi(X^{2^{j + k}})^{2^{j + k}}\bigr)^t$. -/
theorem generatingSeries_eq_prod_range_pow_mul_tprod_add_pow (t k : ℕ) :
    generatingSeries R t =
      (∏ i ∈ Finset.range k, PowerSeries.dyadicRamanujanPhiFactor R i) ^ t *
        (∏' j : ℕ, PowerSeries.dyadicRamanujanPhiFactor R (j + k)) ^ t := by
  rw [generatingSeries_eq_tprod_dyadicRamanujanPhiFactor_pow,
    PowerSeries.tprod_dyadicRamanujanPhiFactor_eq_prod_range_mul R k, mul_pow]

end DyadicProduct

/-- Topology-free dyadic prefix-tail factorization over any commutative ring `R`:
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n =
\bigl(\prod_{i = 0}^{k - 1} \varphi(X^{2^i})^{2^i}\bigr)^t \cdot
\bigl(\sum_{m \ge 0} \overline{p}_{-(2^k t)}(m) X^{2^k m}\bigr)$ in $R[\![X]\!]$. -/
theorem generatingSeries_eq_prod_range_pow_mul_expand (R : Type*) [CommRing R] (t k : ℕ) :
    generatingSeries R t =
      (∏ i ∈ Finset.range k, PowerSeries.dyadicRamanujanPhiFactor R i) ^ t *
        PowerSeries.expand (2 ^ k) (pow_ne_zero k (NeZero.ne 2))
          (generatingSeries R (2 ^ k * t)) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [generatingSeries_eq_prod_range_pow_mul_tprod_add_pow R t k,
    PowerSeries.tprod_dyadicRamanujanPhiFactor_add_eq_expand_pow R k, ← pow_mul, ← map_pow,
    ← generatingSeries_eq_tprod_dyadicRamanujanPhiFactor_pow]

end ColoredOverpartition

end Papers.arxiv_2307_01272
