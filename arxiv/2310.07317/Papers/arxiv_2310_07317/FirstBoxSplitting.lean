module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Aicardi, "Fuss-Catalan
   Triangles", arXiv:2310.07317 (v2), https://arxiv.org/abs/2310.07317v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07317.ArcDiagrams

/-!
# Restriction and First-Box Splitting of Double Planar Partitions (`arXiv:2310.07317v2`, §3.1)

Formalization of monotone-embedding restriction and the first-box interval splitting decomposition
for double planar partitions $\mathcal{P}\mathcal{P}_n$ used in the Section 3.1 Proposition of
Francesca Aicardi, *"Fuss-Catalan Triangles"* (`arXiv:2310.07317v2`).

## Main declarations

- `restrictDoublePlanarByEmb`, `restrictDoublePlanar`: restriction of double planar partitions along
  strictly monotone embeddings `Fin m ↪ Fin n`, together with `sameBlock_restrictDoublePlanar_fst`
  and `sameBlock_restrictDoublePlanar_snd`.
- `firstBoxSplitEquiv`, `firstBoxSplitBoxEquiv`: first-box interval splitting equivalences on
  `DoublePlanarPartition (n + 1)`.

## Source correspondence

- `fusscatalantrianglesK.tex` (Section 3.1, Proposition):
  `restrictDoublePlanar`, `firstBoxSplitEquiv`, `firstBoxSplitBoxEquiv`.

## Formalization Notes

None (see `Papers/arxiv_2310_07317/DoublePlanarPartitions.lean` for Section 3.1 errata).
-/

public section

namespace Papers.arxiv_2310_07317

open Finset

/-! ### Restriction Along Monotone Embeddings -/

section Restriction

private noncomputable def restrictFinpartition {m n : ℕ} (f : Fin m ↪ Fin n)
    (P : Finpartition (univ : Finset (Fin n))) : Finpartition (univ : Finset (Fin m)) where
  parts := (P.parts.image fun B ↦ B.preimage f f.injective.injOn).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp (mem_erase.mp hA).2
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp (mem_erase.mp hB).2
    have hne : A₀ ≠ B₀ := fun h ↦ hAB (by subst h; rfl)
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact Finset.disjoint_left.mp (P.disjoint hA₀ hB₀ hne)
      (mem_preimage.mp hxA) (mem_preimage.mp hxB)
  sup_parts := by
    ext x
    simp only [mem_sup, id_eq, mem_univ, iff_true]
    refine ⟨(P.part (f x)).preimage f f.injective.injOn, mem_erase.mpr ⟨?_, mem_image.mpr
      ⟨P.part (f x), P.part_mem.mpr (mem_univ _), rfl⟩⟩,
      mem_preimage.mpr (P.mem_part (mem_univ _))⟩
    intro heq
    have hmem : x ∈ (∅ : Finset (Fin m)) := heq ▸ mem_preimage.mpr (P.mem_part (mem_univ _))
    exact notMem_empty x hmem
  bot_notMem := notMem_erase ∅ _

private lemma sameBlock_restrictFinpartition {m n : ℕ} (f : Fin m ↪ Fin n)
    (P : Finpartition (univ : Finset (Fin n))) (i j : Fin m) :
    (restrictFinpartition f P).SameBlock i j ↔ P.SameBlock (f i) (f j) := by
  simp only [Finpartition.sameBlock_iff]
  constructor
  · rintro ⟨A, hA, hiA, hjA⟩
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_erase.mp hA).2
    exact ⟨B, hB, mem_preimage.mp hiA, mem_preimage.mp hjA⟩
  · rintro ⟨B, hB, hiB, hjB⟩
    refine ⟨B.preimage f f.injective.injOn, mem_erase.mpr ⟨?_, mem_image.mpr ⟨B, hB, rfl⟩⟩,
      mem_preimage.mpr hiB, mem_preimage.mpr hjB⟩
    intro heq
    have : i ∈ (∅ : Finset (Fin m)) := heq ▸ mem_preimage.mpr hiB
    exact notMem_empty i this

private lemma isNoncrossing_restrictFinpartition {m n : ℕ} {f : Fin m ↪ Fin n} (hf : StrictMono f)
    {P : Finpartition (univ : Finset (Fin n))} (hP : P.IsNoncrossing) :
    (restrictFinpartition f P).IsNoncrossing := by
  rw [Finpartition.isNoncrossing_iff_sameBlock]
  intro a _ b _ c _ d _ hab hbc hcd hac hbd
  rw [sameBlock_restrictFinpartition] at hac hbd ⊢
  exact (Finpartition.isNoncrossing_iff_sameBlock.mp hP) (f a) (mem_univ _) (f b) (mem_univ _)
    (f c) (mem_univ _) (f d) (mem_univ _) (hf hab) (hf hbc) (hf hcd) hac hbd

private lemma restrictFinpartition_le {m n : ℕ} (f : Fin m ↪ Fin n)
    {P Q : Finpartition (univ : Finset (Fin n))} (hPQ : P ≤ Q) :
    restrictFinpartition f P ≤ restrictFinpartition f Q := by
  rw [Finpartition.le_iff_sameBlock]
  intro i _ j _ hij
  rw [sameBlock_restrictFinpartition] at hij ⊢
  exact hij.mono hPQ

/-- Restrict a double planar partition of `Fin n` along a strictly monotone embedding
`f : Fin m ↪ Fin n`. -/
noncomputable def restrictDoublePlanarByEmb {m n : ℕ} (f : Fin m ↪ Fin n) (hf : StrictMono f)
    (D : DoublePlanarPartition n) : DoublePlanarPartition m :=
  ⟨(⟨restrictFinpartition f D.1.1.1, isNoncrossing_restrictFinpartition hf D.1.1.2⟩,
    ⟨restrictFinpartition f D.1.2.1, isNoncrossing_restrictFinpartition hf D.1.2.2⟩),
    restrictFinpartition_le f D.2⟩

/-- Same-block characterization for the first component of `restrictDoublePlanarByEmb`. -/
theorem sameBlock_restrictDoublePlanarByEmb_fst {m n : ℕ} (f : Fin m ↪ Fin n)
    (hf : StrictMono f) (D : DoublePlanarPartition n) (i j : Fin m) :
    (restrictDoublePlanarByEmb f hf D).1.1.1.SameBlock i j ↔
      D.1.1.1.SameBlock (f i) (f j) :=
  sameBlock_restrictFinpartition f D.1.1.1 i j

/-- Same-block characterization for the second component of `restrictDoublePlanarByEmb`. -/
theorem sameBlock_restrictDoublePlanarByEmb_snd {m n : ℕ} (f : Fin m ↪ Fin n)
    (hf : StrictMono f) (D : DoublePlanarPartition n) (i j : Fin m) :
    (restrictDoublePlanarByEmb f hf D).1.2.1.SameBlock i j ↔
      D.1.2.1.SameBlock (f i) (f j) :=
  sameBlock_restrictFinpartition f D.1.2.1 i j

/-- Restrict a double planar partition of `Fin (n + 1)` to `Fin n` by deleting the last vertex. -/
noncomputable def restrictDoublePlanar (n : ℕ) (D : DoublePlanarPartition (n + 1)) :
    DoublePlanarPartition n :=
  restrictDoublePlanarByEmb Fin.castSuccEmb Fin.strictMono_castSucc D

/-- Same-block characterization for the first component of `restrictDoublePlanar`. -/
theorem sameBlock_restrictDoublePlanar_fst {n : ℕ} (D : DoublePlanarPartition (n + 1))
    (i j : Fin n) :
    (restrictDoublePlanar n D).1.1.1.SameBlock i j ↔
      D.1.1.1.SameBlock i.castSucc j.castSucc :=
  sameBlock_restrictFinpartition Fin.castSuccEmb D.1.1.1 i j

/-- Same-block characterization for the second component of `restrictDoublePlanar`. -/
theorem sameBlock_restrictDoublePlanar_snd {n : ℕ} (D : DoublePlanarPartition (n + 1))
    (i j : Fin n) :
    (restrictDoublePlanar n D).1.2.1.SameBlock i j ↔
      D.1.2.1.SameBlock i.castSucc j.castSucc :=
  sameBlock_restrictFinpartition Fin.castSuccEmb D.1.2.1 i j

end Restriction

/-! ### First-Box Interval Splitting -/

section Splitting

private lemma eq_of_sameBlock_iff {n : ℕ} {P Q : Finpartition (univ : Finset (Fin n))}
    (h : ∀ x y : Fin n, P.SameBlock x y ↔ Q.SameBlock x y) : P = Q := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [← Finpartition.sameBlock_iff_mem_part, ← Finpartition.sameBlock_iff_mem_part]
  exact h y x

private def leftEmb (a n : ℕ) (ha : a ≤ n) : Fin (a + 1) ↪ Fin (n + 1) :=
  Fin.castLEEmb (Nat.succ_le_succ ha)

private lemma strictMono_leftEmb (a n : ℕ) (ha : a ≤ n) : StrictMono (leftEmb a n ha) :=
  fun _ _ h ↦ h

private lemma leftEmb_val_lt {a n : ℕ} (ha : a ≤ n) (i : Fin (a + 1)) :
    (leftEmb a n ha i).1 < a + 1 :=
  i.2

private def rightEmb (a n : ℕ) : Fin (n - a) ↪ Fin (n + 1) where
  toFun i := ⟨a + 1 + i.1, by omega⟩
  inj' i j h := Fin.ext (by simp only [Fin.mk.injEq] at h; omega)

private lemma rightEmb_val (a n : ℕ) (i : Fin (n - a)) :
    (rightEmb a n i).1 = a + 1 + i.1 := rfl

private lemma strictMono_rightEmb (a n : ℕ) : StrictMono (rightEmb a n) := by
  intro i j hij
  rw [Fin.lt_def, rightEmb_val, rightEmb_val]
  omega

private lemma rightEmb_val_ge (a n : ℕ) (i : Fin (n - a)) : a + 1 ≤ (rightEmb a n i).1 := by
  rw [rightEmb_val]
  omega

private def IsSplitAt (M : ℕ) {N : ℕ} (P : Finpartition (univ : Finset (Fin N))) : Prop :=
  ∀ x y : Fin N, P.SameBlock x y → (x.1 < M ↔ y.1 < M)

private lemma isSplitAt_part_zero_max {n : ℕ} (P : Finpartition (univ : Finset (Fin (n + 1))))
    (hP : P.IsNoncrossing) :
    let B₀ := P.part 0
    let hB₀ : B₀.Nonempty := ⟨0, P.mem_part (mem_univ 0)⟩
    IsSplitAt ((B₀.max' hB₀).1 + 1) P := by
  intro B₀ hB₀ x y hxy
  set m := B₀.max' hB₀
  suffices aux : ∀ u v : Fin (n + 1), P.SameBlock u v → u.1 < m.1 + 1 → v.1 < m.1 + 1 from
    ⟨aux x y hxy, aux y x hxy.symm⟩
  intro u v huv hu
  by_contra hv
  have hvm : m < v := Fin.lt_def.mpr (by omega)
  have hum : u ≤ m := Fin.le_def.mpr (by omega)
  by_cases huB : u ∈ B₀
  · have hvB : v ∈ B₀ := by
      have hp : P.part u = B₀ := (P.sameBlock_iff_part_eq (mem_univ 0)).mp
        ((P.sameBlock_iff_mem_part u 0).mpr huB)
      exact hp ▸ (P.sameBlock_iff_mem_part v u).mp huv.symm
    exact absurd (B₀.le_max' v hvB) hvm.not_ge
  · have h0u : (0 : Fin (n + 1)) < u := lt_of_le_of_ne (Fin.zero_le u) fun h ↦
      huB (h ▸ P.mem_part (mem_univ 0))
    have hum_lt : u < m := lt_of_le_of_ne hum fun h ↦ huB (h ▸ B₀.max'_mem hB₀)
    have h0m : P.SameBlock 0 m := ((P.sameBlock_iff_mem_part m 0).mpr (B₀.max'_mem hB₀)).symm
    have h0u_same : P.SameBlock 0 u := (Finpartition.isNoncrossing_iff_sameBlock.mp hP)
      0 (mem_univ _) u (mem_univ _) m (mem_univ _) v (mem_univ _) h0u hum_lt hvm h0m huv
    exact huB ((P.sameBlock_iff_mem_part u 0).mp h0u_same.symm)

private def joinFinpartition {a n : ℕ} (ha : a ≤ n)
    (P₁ : Finpartition (univ : Finset (Fin (a + 1))))
    (P₂ : Finpartition (univ : Finset (Fin (n - a)))) :
    Finpartition (univ : Finset (Fin (n + 1))) where
  parts := P₁.parts.image (Finset.map (leftEmb a n ha)) ∪
    P₂.parts.image (Finset.map (rightEmb a n))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases mem_union.mp hA with hA₁ | hA₂ <;> rcases mem_union.mp hB with hB₁ | hB₂
    · obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hA₁
      obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB₁
      obtain ⟨i, hiA, rfl⟩ := mem_map.mp hxA
      obtain ⟨j, hjB, hij⟩ := mem_map.mp hxB
      obtain rfl : j = i := (leftEmb a n ha).injective hij
      have hne : A₀ ≠ B₀ := fun h ↦ hAB (by subst h; rfl)
      exact Finset.disjoint_left.mp (P₁.disjoint hA₀ hB₀ hne) hiA hjB
    · obtain ⟨A₀, -, rfl⟩ := mem_image.mp hA₁
      obtain ⟨B₀, -, rfl⟩ := mem_image.mp hB₂
      obtain ⟨i, -, rfl⟩ := mem_map.mp hxA
      obtain ⟨j, -, hij⟩ := mem_map.mp hxB
      have h1 := leftEmb_val_lt ha i
      have h2 := rightEmb_val_ge a n j
      have hval : (rightEmb a n j).1 = (leftEmb a n ha i).1 := congrArg Fin.val hij
      omega
    · obtain ⟨A₀, -, rfl⟩ := mem_image.mp hA₂
      obtain ⟨B₀, -, rfl⟩ := mem_image.mp hB₁
      obtain ⟨i, -, rfl⟩ := mem_map.mp hxA
      obtain ⟨j, -, hij⟩ := mem_map.mp hxB
      have h1 := rightEmb_val_ge a n i
      have h2 := leftEmb_val_lt ha j
      have hval : (leftEmb a n ha j).1 = (rightEmb a n i).1 := congrArg Fin.val hij
      omega
    · obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hA₂
      obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB₂
      obtain ⟨i, hiA, rfl⟩ := mem_map.mp hxA
      obtain ⟨j, hjB, hij⟩ := mem_map.mp hxB
      obtain rfl : j = i := (rightEmb a n).injective hij
      have hne : A₀ ≠ B₀ := fun h ↦ hAB (by subst h; rfl)
      exact Finset.disjoint_left.mp (P₂.disjoint hA₀ hB₀ hne) hiA hjB
  sup_parts := by
    ext x
    simp only [mem_sup, id_eq, mem_univ, iff_true]
    by_cases hx : x.1 < a + 1
    · let i : Fin (a + 1) := ⟨x.1, hx⟩
      refine ⟨(P₁.part i).map (leftEmb a n ha),
        mem_union_left _ (mem_image.mpr ⟨P₁.part i, P₁.part_mem.mpr (mem_univ _), rfl⟩),
        mem_map.mpr ⟨i, P₁.mem_part (mem_univ _), Fin.ext rfl⟩⟩
    · let j : Fin (n - a) := ⟨x.1 - (a + 1), by omega⟩
      refine ⟨(P₂.part j).map (rightEmb a n),
        mem_union_right _ (mem_image.mpr ⟨P₂.part j, P₂.part_mem.mpr (mem_univ _), rfl⟩),
        mem_map.mpr ⟨j, P₂.mem_part (mem_univ _),
          Fin.ext (by rw [rightEmb_val]; dsimp [j]; omega)⟩⟩
  bot_notMem := by
    intro h
    rcases mem_union.mp h with h₁ | h₂
    · obtain ⟨B, hB, hmap⟩ := mem_image.mp h₁
      obtain ⟨i, hi⟩ := P₁.nonempty_of_mem_parts hB
      have hmem : leftEmb a n ha i ∈ B.map (leftEmb a n ha) := mem_map.mpr ⟨i, hi, rfl⟩
      rw [hmap] at hmem
      exact notMem_empty _ hmem
    · obtain ⟨B, hB, hmap⟩ := mem_image.mp h₂
      obtain ⟨j, hj⟩ := P₂.nonempty_of_mem_parts hB
      have hmem : rightEmb a n j ∈ B.map (rightEmb a n) := mem_map.mpr ⟨j, hj, rfl⟩
      rw [hmap] at hmem
      exact notMem_empty _ hmem

private lemma sameBlock_joinFinpartition {a n : ℕ} (ha : a ≤ n)
    (P₁ : Finpartition (univ : Finset (Fin (a + 1))))
    (P₂ : Finpartition (univ : Finset (Fin (n - a)))) (x y : Fin (n + 1)) :
    (joinFinpartition ha P₁ P₂).SameBlock x y ↔
      (∃ i j : Fin (a + 1), leftEmb a n ha i = x ∧ leftEmb a n ha j = y ∧ P₁.SameBlock i j) ∨
      (∃ i j : Fin (n - a), rightEmb a n i = x ∧ rightEmb a n j = y ∧ P₂.SameBlock i j) := by
  simp only [Finpartition.sameBlock_iff, joinFinpartition, mem_union, mem_image]
  constructor
  · rintro ⟨C, hC, hxC, hyC⟩
    rcases hC with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩
    · obtain ⟨i, hiB, rfl⟩ := mem_map.mp hxC
      obtain ⟨j, hjB, rfl⟩ := mem_map.mp hyC
      exact Or.inl ⟨i, j, rfl, rfl, B, hB, hiB, hjB⟩
    · obtain ⟨i, hiB, rfl⟩ := mem_map.mp hxC
      obtain ⟨j, hjB, rfl⟩ := mem_map.mp hyC
      exact Or.inr ⟨i, j, rfl, rfl, B, hB, hiB, hjB⟩
  · rintro (⟨i, j, rfl, rfl, B, hB, hiB, hjB⟩ | ⟨i, j, rfl, rfl, B, hB, hiB, hjB⟩)
    · exact ⟨B.map (leftEmb a n ha), Or.inl ⟨B, hB, rfl⟩,
        mem_map.mpr ⟨i, hiB, rfl⟩, mem_map.mpr ⟨j, hjB, rfl⟩⟩
    · exact ⟨B.map (rightEmb a n), Or.inr ⟨B, hB, rfl⟩,
        mem_map.mpr ⟨i, hiB, rfl⟩, mem_map.mpr ⟨j, hjB, rfl⟩⟩

private lemma sameBlock_joinFinpartition_left {a n : ℕ} (ha : a ≤ n)
    (P₁ : Finpartition (univ : Finset (Fin (a + 1))))
    (P₂ : Finpartition (univ : Finset (Fin (n - a)))) (i j : Fin (a + 1)) :
    (joinFinpartition ha P₁ P₂).SameBlock (leftEmb a n ha i) (leftEmb a n ha j) ↔
      P₁.SameBlock i j := by
  rw [sameBlock_joinFinpartition]
  constructor
  · rintro (⟨i', j', hi, hj, hsame⟩ | ⟨i', _, hi, _, _⟩)
    · obtain rfl := (leftEmb a n ha).injective hi
      obtain rfl := (leftEmb a n ha).injective hj
      exact hsame
    · have h1 := rightEmb_val_ge a n i'
      have h2 := leftEmb_val_lt ha i
      have hval : (rightEmb a n i').1 = (leftEmb a n ha i).1 := congrArg Fin.val hi
      omega
  · intro h; exact Or.inl ⟨i, j, rfl, rfl, h⟩

private lemma sameBlock_joinFinpartition_right {a n : ℕ} (ha : a ≤ n)
    (P₁ : Finpartition (univ : Finset (Fin (a + 1))))
    (P₂ : Finpartition (univ : Finset (Fin (n - a)))) (i j : Fin (n - a)) :
    (joinFinpartition ha P₁ P₂).SameBlock (rightEmb a n i) (rightEmb a n j) ↔
      P₂.SameBlock i j := by
  rw [sameBlock_joinFinpartition]
  constructor
  · rintro (⟨i', _, hi, _, _⟩ | ⟨i', j', hi, hj, hsame⟩)
    · have h1 := leftEmb_val_lt ha i'
      have h2 := rightEmb_val_ge a n i
      have hval : (leftEmb a n ha i').1 = (rightEmb a n i).1 := congrArg Fin.val hi
      omega
    · obtain rfl := (rightEmb a n).injective hi
      obtain rfl := (rightEmb a n).injective hj
      exact hsame
  · intro h; exact Or.inr ⟨i, j, rfl, rfl, h⟩

private lemma isNoncrossing_joinFinpartition {a n : ℕ} (ha : a ≤ n)
    {P₁ : Finpartition (univ : Finset (Fin (a + 1)))}
    {P₂ : Finpartition (univ : Finset (Fin (n - a)))}
    (hP₁ : P₁.IsNoncrossing) (hP₂ : P₂.IsNoncrossing) :
    (joinFinpartition ha P₁ P₂).IsNoncrossing := by
  rw [Finpartition.isNoncrossing_iff_sameBlock]
  intro x _ y _ z _ w _ hxy hyz hzw hxz hyw
  rw [sameBlock_joinFinpartition] at hxz hyw ⊢
  rcases hxz with ⟨i₁, k₁, rfl, rfl, hxz'⟩ | ⟨i₁, k₁, rfl, rfl, hxz'⟩
  · rcases hyw with ⟨j₁, l₁, rfl, rfl, hyw'⟩ | ⟨j₁, _, rfl, _, _⟩
    · refine Or.inl ⟨i₁, j₁, rfl, rfl,
        (Finpartition.isNoncrossing_iff_sameBlock.mp hP₁) i₁ (mem_univ _) j₁ (mem_univ _)
          k₁ (mem_univ _) l₁ (mem_univ _) ?_ ?_ ?_ hxz' hyw'⟩
      · exact (strictMono_leftEmb a n ha).lt_iff_lt.mp hxy
      · exact (strictMono_leftEmb a n ha).lt_iff_lt.mp hyz
      · exact (strictMono_leftEmb a n ha).lt_iff_lt.mp hzw
    · have hj_ge := rightEmb_val_ge a n j₁
      have hk_lt := leftEmb_val_lt ha k₁
      have hyz_val : (rightEmb a n j₁).1 < (leftEmb a n ha k₁).1 := hyz
      omega
  · rcases hyw with ⟨j₁, _, rfl, _, _⟩ | ⟨j₁, l₁, rfl, rfl, hyw'⟩
    · have hi_ge := rightEmb_val_ge a n i₁
      have hj_lt := leftEmb_val_lt ha j₁
      have hxy_val : (rightEmb a n i₁).1 < (leftEmb a n ha j₁).1 := hxy
      omega
    · refine Or.inr ⟨i₁, j₁, rfl, rfl,
        (Finpartition.isNoncrossing_iff_sameBlock.mp hP₂) i₁ (mem_univ _) j₁ (mem_univ _)
          k₁ (mem_univ _) l₁ (mem_univ _) ?_ ?_ ?_ hxz' hyw'⟩
      · exact (strictMono_rightEmb a n).lt_iff_lt.mp hxy
      · exact (strictMono_rightEmb a n).lt_iff_lt.mp hyz
      · exact (strictMono_rightEmb a n).lt_iff_lt.mp hzw

private lemma joinFinpartition_le {a n : ℕ} (ha : a ≤ n)
    {P₁ Q₁ : Finpartition (univ : Finset (Fin (a + 1)))}
    {P₂ Q₂ : Finpartition (univ : Finset (Fin (n - a)))}
    (h₁ : P₁ ≤ Q₁) (h₂ : P₂ ≤ Q₂) :
    joinFinpartition ha P₁ P₂ ≤ joinFinpartition ha Q₁ Q₂ := by
  rw [Finpartition.le_iff_sameBlock]
  intro x _ y _ hxy
  rw [sameBlock_joinFinpartition] at hxy ⊢
  rcases hxy with ⟨i, j, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩
  · exact Or.inl ⟨i, j, rfl, rfl, h.mono h₁⟩
  · exact Or.inr ⟨i, j, rfl, rfl, h.mono h₂⟩

private lemma isInnerBlock_joinFinpartition_left {a n : ℕ} (ha : a ≤ n)
    (P₁ : Finpartition (univ : Finset (Fin (a + 1))))
    (P₂ : Finpartition (univ : Finset (Fin (n - a))))
    {B : Finset (Fin (a + 1))} (hB : B ∈ P₁.parts) :
    (joinFinpartition ha P₁ P₂).IsInnerBlock (B.map (leftEmb a n ha)) ↔ P₁.IsInnerBlock B := by
  rw [Finpartition.isInnerBlock_iff, Finpartition.isInnerBlock_iff]
  constructor
  · rintro ⟨-, j, hjB, i, -, k, -, hij, hjk, hik, hnkj⟩
    obtain ⟨j₀, hj₀, rfl⟩ := mem_map.mp hjB
    rw [sameBlock_joinFinpartition] at hik
    rcases hik with ⟨i₀, k₀, rfl, rfl, hik₀⟩ | ⟨i₀, _, rfl, _, _⟩
    · refine ⟨hB, j₀, hj₀, i₀, mem_univ _, k₀, mem_univ _,
        (strictMono_leftEmb a n ha).lt_iff_lt.mp hij,
        (strictMono_leftEmb a n ha).lt_iff_lt.mp hjk, hik₀, fun hkj ↦ hnkj ?_⟩
      exact (sameBlock_joinFinpartition_left ha P₁ P₂ k₀ j₀).mpr hkj
    · have hi_ge := rightEmb_val_ge a n i₀
      have hj_lt := leftEmb_val_lt ha j₀
      have hij_val : (rightEmb a n i₀).1 < (leftEmb a n ha j₀).1 := hij
      omega
  · rintro ⟨-, j₀, hj₀, i₀, -, k₀, -, hij, hjk, hik, hnkj⟩
    refine ⟨mem_union_left _ (mem_image.mpr ⟨B, hB, rfl⟩), leftEmb a n ha j₀,
      mem_map.mpr ⟨j₀, hj₀, rfl⟩, leftEmb a n ha i₀, mem_univ _, leftEmb a n ha k₀, mem_univ _,
      strictMono_leftEmb a n ha hij, strictMono_leftEmb a n ha hjk,
      (sameBlock_joinFinpartition_left ha P₁ P₂ i₀ k₀).mpr hik, fun hkj ↦ hnkj ?_⟩
    exact (sameBlock_joinFinpartition_left ha P₁ P₂ k₀ j₀).mp hkj

private lemma isInnerBlock_joinFinpartition_right {a n : ℕ} (ha : a ≤ n)
    (P₁ : Finpartition (univ : Finset (Fin (a + 1))))
    (P₂ : Finpartition (univ : Finset (Fin (n - a))))
    {B : Finset (Fin (n - a))} (hB : B ∈ P₂.parts) :
    (joinFinpartition ha P₁ P₂).IsInnerBlock (B.map (rightEmb a n)) ↔ P₂.IsInnerBlock B := by
  rw [Finpartition.isInnerBlock_iff, Finpartition.isInnerBlock_iff]
  constructor
  · rintro ⟨-, j, hjB, i, -, k, -, hij, hjk, hik, hnkj⟩
    obtain ⟨j₀, hj₀, rfl⟩ := mem_map.mp hjB
    rw [sameBlock_joinFinpartition] at hik
    rcases hik with ⟨_, k₀, _, rfl, _⟩ | ⟨i₀, k₀, rfl, rfl, hik₀⟩
    · have hk_lt := leftEmb_val_lt ha k₀
      have hj_ge := rightEmb_val_ge a n j₀
      have hjk_val : (rightEmb a n j₀).1 < (leftEmb a n ha k₀).1 := hjk
      omega
    · refine ⟨hB, j₀, hj₀, i₀, mem_univ _, k₀, mem_univ _,
        (strictMono_rightEmb a n).lt_iff_lt.mp hij,
        (strictMono_rightEmb a n).lt_iff_lt.mp hjk, hik₀, fun hkj ↦ hnkj ?_⟩
      exact (sameBlock_joinFinpartition_right ha P₁ P₂ k₀ j₀).mpr hkj
  · rintro ⟨-, j₀, hj₀, i₀, -, k₀, -, hij, hjk, hik, hnkj⟩
    refine ⟨mem_union_right _ (mem_image.mpr ⟨B, hB, rfl⟩), rightEmb a n j₀,
      mem_map.mpr ⟨j₀, hj₀, rfl⟩, rightEmb a n i₀, mem_univ _, rightEmb a n k₀, mem_univ _,
      strictMono_rightEmb a n hij, strictMono_rightEmb a n hjk,
      (sameBlock_joinFinpartition_right ha P₁ P₂ i₀ k₀).mpr hik, fun hkj ↦ hnkj ?_⟩
    exact (sameBlock_joinFinpartition_right ha P₁ P₂ k₀ j₀).mp hkj

private lemma outerBlocks_joinFinpartition {a n : ℕ} (ha : a ≤ n)
    (P₁ : Finpartition (univ : Finset (Fin (a + 1))))
    (P₂ : Finpartition (univ : Finset (Fin (n - a)))) :
    (joinFinpartition ha P₁ P₂).outerBlocks =
      P₁.outerBlocks.image (Finset.map (leftEmb a n ha)) ∪
        P₂.outerBlocks.image (Finset.map (rightEmb a n)) := by
  ext C
  simp only [Finpartition.mem_outerBlocks_iff, Finpartition.isOuterBlock_iff, mem_union, mem_image]
  change C ∈ P₁.parts.image (Finset.map (leftEmb a n ha)) ∪
      P₂.parts.image (Finset.map (rightEmb a n)) ∧
      ¬(joinFinpartition ha P₁ P₂).IsInnerBlock C ↔ _
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩, hnot⟩
    · refine Or.inl ⟨B, ⟨hB, fun hin ↦ hnot ?_⟩, rfl⟩
      exact (isInnerBlock_joinFinpartition_left ha P₁ P₂ hB).mpr hin
    · refine Or.inr ⟨B, ⟨hB, fun hin ↦ hnot ?_⟩, rfl⟩
      exact (isInnerBlock_joinFinpartition_right ha P₁ P₂ hB).mpr hin
  · rintro (⟨B, ⟨hB, hnot⟩, rfl⟩ | ⟨B, ⟨hB, hnot⟩, rfl⟩)
    · refine ⟨Or.inl ⟨B, hB, rfl⟩, fun hin ↦ hnot ?_⟩
      exact (isInnerBlock_joinFinpartition_left ha P₁ P₂ hB).mp hin
    · refine ⟨Or.inr ⟨B, hB, rfl⟩, fun hin ↦ hnot ?_⟩
      exact (isInnerBlock_joinFinpartition_right ha P₁ P₂ hB).mp hin

private lemma card_outerBlocks_joinFinpartition {a n : ℕ} (ha : a ≤ n)
    (P₁ : Finpartition (univ : Finset (Fin (a + 1))))
    (P₂ : Finpartition (univ : Finset (Fin (n - a)))) :
    (joinFinpartition ha P₁ P₂).outerBlocks.card = P₁.outerBlocks.card + P₂.outerBlocks.card := by
  rw [outerBlocks_joinFinpartition, card_union_of_disjoint,
    card_image_of_injective _ (Finset.map_injective _),
    card_image_of_injective _ (Finset.map_injective _)]
  rw [Finset.disjoint_left]
  intro C hC₁ hC₂
  obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hC₁
  obtain ⟨B₂, -, heq⟩ := mem_image.mp hC₂
  obtain ⟨i, hi⟩ := P₁.nonempty_of_mem_parts (P₁.outerBlocks_subset_parts hB₁)
  have hmem : leftEmb a n ha i ∈ B₂.map (rightEmb a n) := heq ▸ mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨j, -, hij⟩ := mem_map.mp hmem
  have h1 := rightEmb_val_ge a n j
  have h2 := leftEmb_val_lt ha i
  have hval : (rightEmb a n j).1 = (leftEmb a n ha i).1 := congrArg Fin.val hij
  omega

private def joinDoublePlanar {a n : ℕ} (ha : a ≤ n) (D₁ : DoublePlanarPartition (a + 1))
    (D₂ : DoublePlanarPartition (n - a)) : DoublePlanarPartition (n + 1) :=
  ⟨(⟨joinFinpartition ha D₁.1.1.1 D₂.1.1.1, isNoncrossing_joinFinpartition ha D₁.1.1.2 D₂.1.1.2⟩,
    ⟨joinFinpartition ha D₁.1.2.1 D₂.1.2.1, isNoncrossing_joinFinpartition ha D₁.1.2.2 D₂.1.2.2⟩),
    joinFinpartition_le ha D₁.2 D₂.2⟩

private lemma boxCount_joinDoublePlanar {a n : ℕ} (ha : a ≤ n)
    (D₁ : DoublePlanarPartition (a + 1)) (D₂ : DoublePlanarPartition (n - a)) :
    boxCount (joinDoublePlanar ha D₁ D₂) = boxCount D₁ + boxCount D₂ := by
  simp only [boxCount_eq_card_outerBlocks]
  exact card_outerBlocks_joinFinpartition ha D₁.1.2.1 D₂.1.2.1

/-- A double planar partition on `Fin m` (`m > 0`) has `1` box iff its coarser partition `P₂` is
noncrossing-prime (connects `0` and `m - 1`). -/
theorem boxCount_eq_one_iff_isNCPrime {m : ℕ} (hm : 0 < m) (D : DoublePlanarPartition m) :
    boxCount D = 1 ↔ D.1.2.1.IsNCPrime := by
  have hV : (univ : Finset (Fin m)).Nonempty := card_pos.mp (by simpa using hm)
  rw [boxCount_eq_card_outerBlocks]
  constructor
  · intro hcard
    refine (Finpartition.isNCPrime_iff _).mpr ⟨D.1.2.2, fun _ ↦ ?_⟩
    have hmin : IsExposed D (univ.min' hV) := (isExposed_iff D _).mpr fun e _ ⟨he1, _⟩ ↦
      absurd (univ.min'_le e.1 (mem_univ _)) he1.not_ge
    have hmax : IsExposed D (univ.max' hV) := (isExposed_iff D _).mpr fun e _ ⟨_, he2⟩ ↦
      absurd (univ.le_max' e.2 (mem_univ _)) he2.not_ge
    have hp1 : D.1.2.1.part (univ.min' hV) ∈ D.1.2.1.outerBlocks :=
      (D.1.2.1.mem_outerBlocks_iff _).mpr hmin.isOuterBlock_part
    have hp2 : D.1.2.1.part (univ.max' hV) ∈ D.1.2.1.outerBlocks :=
      (D.1.2.1.mem_outerBlocks_iff _).mpr hmax.isOuterBlock_part
    have hpeq := Finset.card_le_one.mp hcard.le _ hp1 _ hp2
    exact (D.1.2.1.sameBlock_iff_part_eq (mem_univ _)).mpr hpeq
  · intro hprime
    rw [D.1.2.1.outerBlocks_eq_singleton_outerBlockPrime hprime hV, card_singleton]

private lemma sigma_pair_subtype_eq {n : ℕ} {x y : Fin (n + 1)} (hxy : x = y)
    {D₁ : { E : DoublePlanarPartition (x.1 + 1) // boxCount E = 1 }}
    {D₁' : { E : DoublePlanarPartition (y.1 + 1) // boxCount E = 1 }}
    {D₂ : DoublePlanarPartition (n - x.1)} {D₂' : DoublePlanarPartition (n - y.1)}
    (h₁ : D₁.1 ≍ D₁'.1) (h₂ : D₂ ≍ D₂') :
    (⟨x, D₁, D₂⟩ : Σ a : Fin (n + 1),
      { E : DoublePlanarPartition (a.1 + 1) // boxCount E = 1 } ×
        DoublePlanarPartition (n - a.1)) = ⟨y, D₁', D₂'⟩ := by
  subst hxy
  obtain ⟨D₁, _⟩ := D₁
  obtain ⟨D₁', _⟩ := D₁'
  cases eq_of_heq h₁
  cases eq_of_heq h₂
  rfl

private lemma heq_of_eq_rec_left {n : ℕ} {a b : Fin (n + 1)} (hab : a = b)
    {D : DoublePlanarPartition (n + 1)} {D₁ : DoublePlanarPartition (b.1 + 1)}
    (h : restrictDoublePlanarByEmb (leftEmb b.1 n (Fin.is_le b))
      (strictMono_leftEmb b.1 n _) D = D₁) :
    restrictDoublePlanarByEmb (leftEmb a.1 n (Fin.is_le a))
      (strictMono_leftEmb a.1 n _) D ≍ D₁ := by
  subst hab
  exact heq_of_eq h

private lemma heq_of_eq_rec_right {n : ℕ} {a b : Fin (n + 1)} (hab : a = b)
    {D : DoublePlanarPartition (n + 1)} {D₂ : DoublePlanarPartition (n - b.1)}
    (h : restrictDoublePlanarByEmb (rightEmb b.1 n) (strictMono_rightEmb b.1 n) D = D₂) :
    restrictDoublePlanarByEmb (rightEmb a.1 n) (strictMono_rightEmb a.1 n) D ≍ D₂ := by
  subst hab
  exact heq_of_eq h

/-- First-box interval splitting equivalence: every double planar partition of `Fin (n + 1)`
splits uniquely at the rightmost endpoint `a` of the block of `P₂` containing `0` into a `1`-box
double planar partition of `Fin (a + 1)` and an arbitrary double planar partition of
`Fin (n - a)`. -/
noncomputable def firstBoxSplitEquiv (n : ℕ) :
    DoublePlanarPartition (n + 1) ≃
      Σ a : Fin (n + 1),
        { D₁ : DoublePlanarPartition (a.1 + 1) // boxCount D₁ = 1 } ×
          DoublePlanarPartition (n - a.1) where
  toFun D :=
    let B₀ := D.1.2.1.part 0
    have hB₀ : B₀.Nonempty := ⟨0, D.1.2.1.mem_part (mem_univ 0)⟩
    let a : Fin (n + 1) := B₀.max' hB₀
    let D₁ : DoublePlanarPartition (a.1 + 1) :=
      restrictDoublePlanarByEmb (leftEmb a.1 n (Fin.is_le a)) (strictMono_leftEmb a.1 n _) D
    let D₂ : DoublePlanarPartition (n - a.1) :=
      restrictDoublePlanarByEmb (rightEmb a.1 n) (strictMono_rightEmb a.1 n) D
    have hD₁ : boxCount D₁ = 1 := by
      rw [boxCount_eq_one_iff_isNCPrime (Nat.succ_pos a.1)]
      refine (Finpartition.isNCPrime_iff _).mpr ⟨D₁.1.2.2, fun hV ↦ ?_⟩
      have hmin : (univ : Finset (Fin (a.1 + 1))).min' hV = 0 :=
        le_antisymm (min'_le _ 0 (mem_univ 0)) (Fin.zero_le _)
      have hmax : (univ : Finset (Fin (a.1 + 1))).max' hV = Fin.last a.1 :=
        le_antisymm (Fin.le_last _) (le_max' _ (Fin.last a.1) (mem_univ _))
      rw [hmin, hmax]
      exact (sameBlock_restrictFinpartition (leftEmb a.1 n _) D.1.2.1 0 (Fin.last a.1)).mpr
        ((D.1.2.1.sameBlock_iff_mem_part _ 0).mpr (B₀.max'_mem hB₀)).symm
    ⟨a, ⟨D₁, hD₁⟩, D₂⟩
  invFun p := joinDoublePlanar (Fin.is_le p.1) p.2.1.1 p.2.2
  left_inv D := by
    dsimp only
    set B₀ := D.1.2.1.part 0
    have hB₀ : B₀.Nonempty := ⟨0, D.1.2.1.mem_part (mem_univ 0)⟩
    set a : Fin (n + 1) := B₀.max' hB₀
    have hsplit2 : IsSplitAt (a.1 + 1) D.1.2.1 := isSplitAt_part_zero_max D.1.2.1 D.1.2.2
    have hsplit1 : IsSplitAt (a.1 + 1) D.1.1.1 :=
      fun x y hxy ↦ hsplit2 x y (hxy.mono D.2)
    have aux : ∀ (P : Finpartition (univ : Finset (Fin (n + 1)))) (hs : IsSplitAt (a.1 + 1) P),
        joinFinpartition (Fin.is_le a)
          (restrictFinpartition (leftEmb a.1 n (Fin.is_le a)) P)
          (restrictFinpartition (rightEmb a.1 n) P) = P := by
      intro P hs
      refine eq_of_sameBlock_iff fun x y ↦ ?_
      rw [sameBlock_joinFinpartition]
      constructor
      · rintro (⟨i, j, rfl, rfl, hij⟩ | ⟨i, j, rfl, rfl, hij⟩)
        · exact (sameBlock_restrictFinpartition _ P i j).mp hij
        · exact (sameBlock_restrictFinpartition _ P i j).mp hij
      · intro hxy
        by_cases hy : y.1 < a.1 + 1
        · have hx : x.1 < a.1 + 1 := (hs x y hxy).mpr hy
          exact Or.inl ⟨⟨x.1, hx⟩, ⟨y.1, hy⟩, Fin.ext rfl, Fin.ext rfl,
            (sameBlock_restrictFinpartition _ P _ _).mpr hxy⟩
        · have hx : ¬ x.1 < a.1 + 1 := fun hx' ↦ hy ((hs x y hxy).mp hx')
          have hx_eq : rightEmb a.1 n ⟨x.1 - (a.1 + 1), by omega⟩ = x :=
            Fin.ext (by rw [rightEmb_val]; dsimp only; omega)
          have hy_eq : rightEmb a.1 n ⟨y.1 - (a.1 + 1), by omega⟩ = y :=
            Fin.ext (by rw [rightEmb_val]; dsimp only; omega)
          refine Or.inr ⟨⟨x.1 - (a.1 + 1), by omega⟩, ⟨y.1 - (a.1 + 1), by omega⟩,
            hx_eq, hy_eq, (sameBlock_restrictFinpartition _ P _ _).mpr ?_⟩
          rw [hx_eq, hy_eq]
          exact hxy
    exact Subtype.ext (Prod.ext
      (Subtype.ext (aux D.1.1.1 hsplit1))
      (Subtype.ext (aux D.1.2.1 hsplit2)))
  right_inv p := by
    rcases p with ⟨a, ⟨D₁, hD₁⟩, D₂⟩
    dsimp only
    let D := joinDoublePlanar (Fin.is_le a) D₁ D₂
    have hprime : D₁.1.2.1.IsNCPrime :=
      (boxCount_eq_one_iff_isNCPrime (Nat.succ_pos a.1) D₁).mp hD₁
    have hV₁ : (univ : Finset (Fin (a.1 + 1))).Nonempty := ⟨0, mem_univ 0⟩
    have h0a : D₁.1.2.1.SameBlock 0 (Fin.last a.1) := by
      have hmin : (univ : Finset (Fin (a.1 + 1))).min' hV₁ = 0 :=
        le_antisymm (min'_le _ 0 (mem_univ 0)) (Fin.zero_le _)
      have hmax : (univ : Finset (Fin (a.1 + 1))).max' hV₁ = Fin.last a.1 :=
        le_antisymm (Fin.le_last _) (le_max' _ (Fin.last a.1) (mem_univ _))
      simpa [hmin, hmax] using hprime.sameBlock_min'_max' hV₁
    have ha_max : (D.1.2.1.part 0).max' ⟨0, D.1.2.1.mem_part (mem_univ 0)⟩ = a := by
      refine le_antisymm ?_ ?_
      · refine max'_le _ _ _ fun x hx ↦ ?_
        have h0x : D.1.2.1.SameBlock 0 x := ((D.1.2.1.sameBlock_iff_mem_part x 0).mpr hx).symm
        change (joinFinpartition (Fin.is_le a) D₁.1.2.1 D₂.1.2.1).SameBlock 0 x at h0x
        rw [sameBlock_joinFinpartition] at h0x
        rcases h0x with ⟨_, j, _, rfl, _⟩ | ⟨i, _, hi, _, _⟩
        · exact Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.2)
        · have hge := rightEmb_val_ge a.1 n i
          have hval : (rightEmb a.1 n i).1 = (0 : Fin (n + 1)).1 := congrArg Fin.val hi
          rw [Fin.val_zero] at hval
          omega
      · refine le_max' _ _ ?_
        rw [← D.1.2.1.sameBlock_iff_mem_part]
        change (joinFinpartition (Fin.is_le a) D₁.1.2.1 D₂.1.2.1).SameBlock
          (leftEmb a.1 n (Fin.is_le a) (Fin.last a.1)) (leftEmb a.1 n (Fin.is_le a) 0)
        rw [sameBlock_joinFinpartition_left]
        exact h0a.symm
    have heq_left : ∀ (P₁ : Finpartition (univ : Finset (Fin (a.1 + 1))))
        (P₂ : Finpartition (univ : Finset (Fin (n - a.1)))),
        restrictFinpartition (leftEmb a.1 n (Fin.is_le a)) (joinFinpartition (Fin.is_le a) P₁ P₂) =
          P₁ := fun P₁ P₂ ↦ eq_of_sameBlock_iff fun i j ↦ by
      rw [sameBlock_restrictFinpartition, sameBlock_joinFinpartition_left]
    have heq_right : ∀ (P₁ : Finpartition (univ : Finset (Fin (a.1 + 1))))
        (P₂ : Finpartition (univ : Finset (Fin (n - a.1)))),
        restrictFinpartition (rightEmb a.1 n) (joinFinpartition (Fin.is_le a) P₁ P₂) = P₂ :=
      fun P₁ P₂ ↦ eq_of_sameBlock_iff fun i j ↦ by
        rw [sameBlock_restrictFinpartition, sameBlock_joinFinpartition_right]
    have hD₁_eq : restrictDoublePlanarByEmb (leftEmb a.1 n (Fin.is_le a))
        (strictMono_leftEmb a.1 n _) D = D₁ :=
      Subtype.ext (Prod.ext (Subtype.ext (heq_left _ _)) (Subtype.ext (heq_left _ _)))
    have hD₂_eq : restrictDoublePlanarByEmb (rightEmb a.1 n)
        (strictMono_rightEmb a.1 n) D = D₂ :=
      Subtype.ext (Prod.ext (Subtype.ext (heq_right _ _)) (Subtype.ext (heq_right _ _)))
    exact sigma_pair_subtype_eq ha_max
      (heq_of_eq_rec_left ha_max hD₁_eq) (heq_of_eq_rec_right ha_max hD₂_eq)

private lemma boxCount_firstBoxSplitEquiv (n : ℕ) (D : DoublePlanarPartition (n + 1)) :
    boxCount D = 1 + boxCount (firstBoxSplitEquiv n D).2.2 := by
  calc
    boxCount D = boxCount ((firstBoxSplitEquiv n).symm (firstBoxSplitEquiv n D)) := by
      rw [Equiv.symm_apply_apply]
    _ = boxCount (firstBoxSplitEquiv n D).2.1.1 + boxCount (firstBoxSplitEquiv n D).2.2 :=
      boxCount_joinDoublePlanar _ _ _
    _ = 1 + boxCount (firstBoxSplitEquiv n D).2.2 := by
      rw [(firstBoxSplitEquiv n D).2.1.2]

private lemma firstBoxSplitBoxEquiv_right_inv_aux {n r : ℕ} {x y : Fin (n + 1)}
    {A₁ : { E : DoublePlanarPartition (x.1 + 1) // boxCount E = 1 }}
    {B₁ : { E : DoublePlanarPartition (y.1 + 1) // boxCount E = 1 }}
    {A₂ : DoublePlanarPartition (n - x.1)} (hA₂ : boxCount A₂ = r)
    {B₂ : DoublePlanarPartition (n - y.1)} (hB₂ : boxCount B₂ = r)
    (h : (⟨x, A₁, A₂⟩ : Σ a : Fin (n + 1),
      { E : DoublePlanarPartition (a.1 + 1) // boxCount E = 1 } ×
        DoublePlanarPartition (n - a.1)) = ⟨y, B₁, B₂⟩) :
    (⟨x, A₁, ⟨A₂, hA₂⟩⟩ : Σ a : Fin (n + 1),
      { E : DoublePlanarPartition (a.1 + 1) // boxCount E = 1 } ×
        { E : DoublePlanarPartition (n - a.1) // boxCount E = r }) =
      ⟨y, B₁, ⟨B₂, hB₂⟩⟩ := by
  cases h
  rfl

/-- Box-graded version of `firstBoxSplitEquiv` for `r + 1` boxes on `Fin (n + 1)`. -/
noncomputable def firstBoxSplitBoxEquiv (n r : ℕ) :
    { D : DoublePlanarPartition (n + 1) // boxCount D = r + 1 } ≃
      Σ a : Fin (n + 1),
        { D₁ : DoublePlanarPartition (a.1 + 1) // boxCount D₁ = 1 } ×
          { D₂ : DoublePlanarPartition (n - a.1) // boxCount D₂ = r } where
  toFun D :=
    let p := firstBoxSplitEquiv n D.1
    have hp : boxCount p.2.2 = r := by
      have hbox := boxCount_firstBoxSplitEquiv n D.1
      dsimp only [p]
      rw [D.2] at hbox
      omega
    ⟨p.1, p.2.1, ⟨p.2.2, hp⟩⟩
  invFun p :=
    ⟨(firstBoxSplitEquiv n).symm ⟨p.1, p.2.1, p.2.2.1⟩, by
      change boxCount (joinDoublePlanar (Fin.is_le p.1) p.2.1.1 p.2.2.1) = r + 1
      rw [boxCount_joinDoublePlanar, p.2.1.2, p.2.2.2]
      ring⟩
  left_inv D := Subtype.ext ((firstBoxSplitEquiv n).left_inv D.1)
  right_inv p := by
    rcases p with ⟨a, D₁, ⟨D₂, hD₂⟩⟩
    exact firstBoxSplitBoxEquiv_right_inv_aux _ _ ((firstBoxSplitEquiv n).right_inv ⟨a, D₁, D₂⟩)

end Splitting

end Papers.arxiv_2310_07317
