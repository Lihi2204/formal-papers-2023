/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v1), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.SignConstrainedBinaryPolyhedra

/-!
# Strong-Hierarchy Extended $\Omega$ Polyhedra (`arxiv-2303.18158`)

This module instantiates the extended convex-hull characterization of $\Omega(\mathcal{Z})$ from
`Papers.arxiv_2303_18158.SignConstrainedBinaryPolyhedra` to strong-hierarchy binary constraints
(`sections/application.tex` `\label{conv:Omega:strong:hierarchy}`
and `sections/appendix.tex`), together with the compiling $d = 1$
counterexample and sharp repair.

## Main declarations

- `Papers.arxiv_2303_18158.erratum_lemma15_dim_one`: compiling counterexample in dimension
  $d = 1$ ($m = 0$) showing that omitting $\tilde z^0_m \le 1 - \sum_k w_k$ leaves $\tilde z^0_0$
  unbounded above.
- `Papers.arxiv_2303_18158.convexHull_omegaSet_strongHierarchyBinarySet`: extended convex-hull
  characterization of $\mathrm{conv}(\Omega(\mathrm{strongHierarchyBinarySet}\;m))$ valid for
  all $m \in \mathbb{N}$.
- `Papers.arxiv_2303_18158.convexHull_omegaSet_strongHierarchyBinarySet_of_pos`: literal
  extended description for $m \ge 1$ ($d \ge 2$).

## Source correspondence

- `sections/application.tex` `\label{conv:Omega:strong:hierarchy}` (ll. 694–710) and
  `sections/appendix.tex` (ll. 292–297): `Papers.arxiv_2303_18158.erratum_lemma15_dim_one`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_strongHierarchyBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_strongHierarchyBinarySet_of_pos`.

## Formalization Notes

1. `sections/application.tex` Lemma 15 (`\label{conv:Omega:strong:hierarchy}`, ll. 698–708): when
   $d = 1$ ($m = 0$), the index set $[d - 1]$ is empty, leaving $\tilde z^0_d$ unbounded above
   instead of bounded by $1 - \mathbf{1}^\top w$ (`erratum_lemma15_dim_one`; exact for $d \ge 2$
   in `convexHull_omegaSet_strongHierarchyBinarySet_of_pos` and repaired for all $d \ge 1$ in
   `convexHull_omegaSet_strongHierarchyBinarySet`).
-/

public section

namespace Papers.arxiv_2303_18158

open scoped Matrix Pointwise

/-- Counterexample in dimension $d = 1$ ($m = 0$) showing that when $\mathrm{Fin}\,m$ is empty,
omitting the explicit upper bound $\tilde z^0_m \le 1 - \sum_i w_i$ leaves $\tilde z^0_0$
unbounded above and admits $(0, 2) \notin
\mathrm{conv}(\Omega(\mathrm{strongHierarchyBinarySet}\;0))$. -/
theorem erratum_lemma15_dim_one :
    let q : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 2)
    let z0 : Fin 1 → ℝ := 2
    let zTil : Fin 1 → Fin 1 → ℝ := 0
    ((∀ i : Fin 1, 0 ≤ q.1 i) ∧ 0 ≤ z0 (Fin.last 0) ∧ ∑ i : Fin 1, q.1 i ≤ 1 ∧
      q.2 = z0 + ∑ i : Fin 1, zTil i ∧
      (∀ j : Fin 0, z0 (Fin.last 0) ≤ z0 j.castSucc ∧ z0 j.castSucc ≤ 1 - ∑ i, q.1 i) ∧
      (∀ i : Fin 0, zTil i.castSucc i.castSucc = q.1 i.castSucc) ∧
      (∀ i j : Fin 0, 0 ≤ zTil i.castSucc (Fin.last 0) ∧
        zTil i.castSucc (Fin.last 0) ≤ zTil i.castSucc j.castSucc ∧
        zTil i.castSucc j.castSucc ≤ q.1 i.castSucc) ∧
      ∀ j : Fin 1, zTil (Fin.last 0) j = q.1 (Fin.last 0)) ∧
    q ∉ convexHull ℝ (omegaSet (strongHierarchyBinarySet 0)) := by
  intro q z0 zTil
  refine ⟨⟨fun _ ↦ le_rfl, by simp [z0], by simp [q], by ext; simp [q, z0, zTil],
    fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ ↦ rfl⟩, ?_⟩
  intro hmem
  have hsub : convexHull ℝ (omegaSet (strongHierarchyBinarySet 0)) ⊆
      {r : (Fin 1 → ℝ) × (Fin 1 → ℝ) | r.2 0 ≤ 1} := by
    refine convexHull_min (fun r hr ↦ ?_) ?_
    · rcases (mem_strongHierarchyBinarySet_iff.mp (mem_omegaSet_iff.mp hr).2.1).1 0 with h | h <;>
        simp [h]
    · rintro r₁ hr₁ r₂ hr₂ a b ha hb hab
      change a * r₁.2 0 + b * r₂.2 0 ≤ 1
      dsimp at hr₁ hr₂
      nlinarith
  have h21 : (2 : ℝ) ≤ 1 := hsub hmem
  norm_num at h21

private lemma convexHull_strongHierarchy_aux (m : ℕ) :
    convexHull ℝ (strongHierarchyBinarySet m) =
      {z : Fin (m + 1) → ℝ | (∀ k, 0 ≤ z k ∧ z k ≤ 1) ∧
        ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc} ∧
    ∀ i : Fin m, convexHull ℝ (strongHierarchyBinarySet m \ {z | z i.castSucc = 0}) =
      {z : Fin (m + 1) → ℝ | (∀ k, 0 ≤ z k ∧ z k ≤ 1) ∧ z i.castSucc = 1 ∧
        ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc} := by
  let As : Matrix (Fin m) (Fin (m + 1)) SignType := Matrix.of fun j c ↦
    if c = Fin.last m then 1 else if c = j.castSucc then -1 else 0
  let A : Matrix (Fin m) (Fin (m + 1)) ℤ := As.map SignType.cast
  have hA : A.IsTotallyUnimodular := by
    refine isTotallyUnimodular_of_row_signed (fun r c ↦ ⟨As r c, rfl⟩)
      (fun j c₁ c₂ h1 h2 ↦ ?_) (fun j c₁ c₂ h1 h2 ↦ ?_)
    · by_cases hc1 : c₁ = Fin.last m <;> by_cases hc2 : c₂ = Fin.last m <;>
        by_cases hj1 : c₁ = j.castSucc <;> by_cases hj2 : c₂ = j.castSucc <;>
        simp [A, As, hc1, hc2, hj1, hj2] at h1 h2 ⊢
    · by_cases hc1 : c₁ = Fin.last m <;> by_cases hc2 : c₂ = Fin.last m <;>
        by_cases hj1 : c₁ = j.castSucc <;> by_cases hj2 : c₂ = j.castSucc <;>
        simp [A, As, hc1, hc2, hj1, hj2] at h1 h2 ⊢
  have hmulA (z : Fin (m + 1) → ℝ) :
      A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun _ ↦ ((0 : ℤ) : ℝ)) ↔
        ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc := by
    simp only [Pi.le_def, A, As, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Int.cast_zero]
    refine forall_congr' fun j ↦ ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj, SignType.coe_one,
      Int.cast_one, one_mul, apply_ite SignType.cast, apply_ite (Int.cast : ℤ → ℝ),
      SignType.coe_neg, SignType.coe_zero, Int.cast_neg, Int.cast_zero, ite_mul, neg_mul, zero_mul,
      Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · have hset : strongHierarchyBinarySet m =
        {z | (∀ k, z k = 0 ∨ z k = 1) ∧
          A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun _ ↦ ((0 : ℤ) : ℝ)} := by
      ext z; simp only [mem_strongHierarchyBinarySet_iff, Set.mem_ofPred_eq, hmulA z]
    rw [hset, convexHull_binary_le_eq_of_isTotallyUnimodular hA (fun _ ↦ 0)]
    ext z; simp only [Set.mem_ofPred_eq, hmulA z]
  · let Bs : Matrix (Unit ⊕ Fin m) (Fin (m + 1)) SignType := Matrix.of fun r c ↦
      match r with
      | Sum.inl () => if c = i.castSucc then -1 else 0
      | Sum.inr j => As j c
    let B : Matrix (Unit ⊕ Fin m) (Fin (m + 1)) ℤ := Bs.map SignType.cast
    let b : Unit ⊕ Fin m → ℤ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
    have hB : B.IsTotallyUnimodular := by
      refine isTotallyUnimodular_of_row_signed (fun r c ↦ ⟨Bs r c, rfl⟩)
        (fun r c₁ c₂ h1 h2 ↦ ?_) (fun r c₁ c₂ h1 h2 ↦ ?_)
      · rcases r with ⟨⟨⟩⟩ | j
        · exfalso; by_cases hi1 : c₁ = i.castSucc <;> simp [B, Bs, hi1] at h1
        · by_cases hc1 : c₁ = Fin.last m <;> by_cases hc2 : c₂ = Fin.last m <;>
            by_cases hj1 : c₁ = j.castSucc <;> by_cases hj2 : c₂ = j.castSucc <;>
            simp [B, Bs, As, hc1, hc2, hj1, hj2] at h1 h2 ⊢
      · rcases r with ⟨⟨⟩⟩ | j
        · by_cases hi1 : c₁ = i.castSucc <;> by_cases hi2 : c₂ = i.castSucc <;>
            simp [B, Bs, hi1, hi2] at h1 h2 ⊢
        · by_cases hc1 : c₁ = Fin.last m <;> by_cases hc2 : c₂ = Fin.last m <;>
            by_cases hj1 : c₁ = j.castSucc <;> by_cases hj2 : c₂ = j.castSucc <;>
            simp [B, Bs, As, hc1, hc2, hj1, hj2] at h1 h2 ⊢
    have hmulB (z : Fin (m + 1) → ℝ) :
        B.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun r ↦ (b r : ℝ)) ↔
          1 ≤ z i.castSucc ∧ ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc := by
      have hinl : (B.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inl ()) ≤ (b (Sum.inl ()) : ℝ) ↔
          1 ≤ z i.castSucc := by
        simp only [B, Bs, b, Sum.elim_inl, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Matrix.of_apply, apply_ite SignType.cast, apply_ite (Int.cast : ℤ → ℝ), SignType.coe_neg,
          SignType.coe_one, SignType.coe_zero, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_mul,
          neg_mul, one_mul, zero_mul, Finset.sum_ite_eq' Finset.univ i.castSucc, Finset.mem_univ,
          ↓reduceIte]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hinr : (∀ j : Fin m, (B.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr j) ≤
          (b (Sum.inr j) : ℝ)) ↔ ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc :=
        hmulA z
      simp only [Pi.le_def, Sum.forall, Unique.forall_iff, hinl, hinr]
    have hset : strongHierarchyBinarySet m \ {z | z i.castSucc = 0} =
        {z | (∀ k, z k = 0 ∨ z k = 1) ∧
          B.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun r ↦ (b r : ℝ)} := by
      ext z
      simp only [Set.mem_sdiff, mem_strongHierarchyBinarySet_iff, Set.mem_ofPred_eq, hmulB z]
      refine ⟨fun ⟨⟨hz01, hle⟩, hne0⟩ ↦ ⟨hz01, ?_, hle⟩,
        fun ⟨hz01, h1, hle⟩ ↦ ⟨⟨hz01, hle⟩, by linarith⟩⟩
      rcases hz01 i.castSucc with h0 | h1 <;> [exact False.elim (hne0 h0); linarith]
    rw [hset, convexHull_binary_le_eq_of_isTotallyUnimodular hB b]
    ext z
    simp only [Set.mem_ofPred_eq, hmulB z]
    refine ⟨fun ⟨hz01, h1, hle⟩ ↦
        ⟨hz01, le_antisymm (hz01 i.castSucc).2 h1, hle⟩,
      fun ⟨hz01, heq1, hle⟩ ↦ ⟨hz01, heq1.ge, hle⟩⟩

/-- Extended convex-hull characterization of
$\mathrm{conv}(\Omega(\mathrm{strongHierarchyBinarySet}\;m))$ valid for all $m \in \mathbb{N}$
($d = m + 1 \ge 1$), including the explicit upper bound $\tilde z^0_m \le 1 - \sum_k w_k$
needed when $m = 0$. -/
theorem convexHull_omegaSet_strongHierarchyBinarySet (m : ℕ) :
    convexHull ℝ (omegaSet (strongHierarchyBinarySet m)) =
      {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
        (∀ k, 0 ≤ q.1 k) ∧ ∑ k, q.1 k ≤ 1 ∧
        ∃ (z0 : Fin (m + 1) → ℝ) (zTil : Fin (m + 1) → Fin (m + 1) → ℝ),
          0 ≤ z0 (Fin.last m) ∧ z0 (Fin.last m) ≤ 1 - ∑ k, q.1 k ∧
          q.2 = z0 + ∑ k, zTil k ∧
          (∀ j : Fin m, z0 (Fin.last m) ≤ z0 j.castSucc ∧ z0 j.castSucc ≤ 1 - ∑ k, q.1 k) ∧
          (∀ i : Fin m, zTil i.castSucc i.castSucc = q.1 i.castSucc) ∧
          (∀ i j : Fin m, 0 ≤ zTil i.castSucc (Fin.last m) ∧
            zTil i.castSucc (Fin.last m) ≤ zTil i.castSucc j.castSucc ∧
            zTil i.castSucc j.castSucc ≤ q.1 i.castSucc) ∧
          ∀ j : Fin (m + 1), zTil (Fin.last m) j = q.1 (Fin.last m)} := by
  obtain ⟨hconv_Z, hconv_cast⟩ := convexHull_strongHierarchy_aux m
  have hconv_last :
      convexHull ℝ (strongHierarchyBinarySet m \ {z | z (Fin.last m) = 0}) = {1} := by
    have hset : strongHierarchyBinarySet m \ {z | z (Fin.last m) = 0} = {1} := by
      ext z
      simp only [Set.mem_sdiff, mem_strongHierarchyBinarySet_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨hz01, hle⟩, hne0⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hlast1 : z (Fin.last m) = 1 := (hz01 (Fin.last m)).resolve_left hne0
        ext k
        cases k using Fin.lastCases with
        | last => exact hlast1
        | cast j =>
          rcases hz01 j.castSucc with h0 | h1 <;> [linarith [hle j]; exact h1]
      · subst h; exact ⟨⟨fun _ ↦ .inr rfl, fun _ ↦ le_rfl⟩, by simp⟩
    rw [hset, convexHull_singleton]
  have hZslice (k : Fin (m + 1)) :
      (strongHierarchyBinarySet m \ {z | z k = 0}).Nonempty :=
    ⟨1, mem_strongHierarchyBinarySet_iff.mpr ⟨fun _ ↦ .inr rfl, fun _ ↦ le_rfl⟩, by simp⟩
  rw [convexHull_omegaSet_lifted
    (fun _ hz ↦ (mem_strongHierarchyBinarySet_iff.mp hz).1) hZslice]
  ext q
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hq0 ↦ and_congr_right fun hsum ↦ exists_congr fun z0 ↦
    exists_congr fun zTil ↦ ?_
  have hz0_iff : z0 ∈ (1 - ∑ k, q.1 k) • convexHull ℝ (strongHierarchyBinarySet m) ↔
      0 ≤ z0 (Fin.last m) ∧ z0 (Fin.last m) ≤ 1 - ∑ k, q.1 k ∧
        ∀ j : Fin m, z0 (Fin.last m) ≤ z0 j.castSucc ∧ z0 j.castSucc ≤ 1 - ∑ k, q.1 k := by
    rw [hconv_Z]
    have hs : 0 ≤ 1 - ∑ k, q.1 k := sub_nonneg.mpr hsum
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hu01, hule⟩, rfl⟩
      refine ⟨mul_nonneg hs (hu01 (Fin.last m)).1,
        by dsimp; nlinarith [(hu01 (Fin.last m)).2], fun j ↦ ⟨?_, ?_⟩⟩
      · exact mul_le_mul_of_nonneg_left (hule j) hs
      · dsimp; nlinarith [(hu01 j.castSucc).2]
    · rintro ⟨h0_last, hlast_hi, hj_bounds⟩
      rcases eq_or_lt_of_le hs with hs0 | hs_pos
      · refine ⟨0, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩, ?_⟩
        ext k
        cases k using Fin.lastCases with
        | last => dsimp; linarith
        | cast j =>
          have hlo := (hj_bounds j).1
          have hhi := (hj_bounds j).2
          dsimp; linarith
      · refine ⟨(1 - ∑ k, q.1 k)⁻¹ • z0, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, smul_inv_smul₀ hs_pos.ne' z0⟩
        · cases k using Fin.lastCases with
          | last =>
            exact ⟨mul_nonneg (inv_nonneg.mpr hs) h0_last,
              (inv_mul_le_iff₀ hs_pos).mpr (by linarith)⟩
          | cast j =>
            exact ⟨mul_nonneg (inv_nonneg.mpr hs) (h0_last.trans (hj_bounds j).1),
              (inv_mul_le_iff₀ hs_pos).mpr (by linarith [(hj_bounds j).2])⟩
        · exact mul_le_mul_of_nonneg_left (hj_bounds j).1 (inv_nonneg.mpr hs)
  have hzTil_iff :
      (∀ k, zTil k ∈ (q.1 k) • convexHull ℝ (strongHierarchyBinarySet m \ {z | z k = 0})) ↔
        (∀ i : Fin m, zTil i.castSucc i.castSucc = q.1 i.castSucc) ∧
        (∀ i j : Fin m, 0 ≤ zTil i.castSucc (Fin.last m) ∧
          zTil i.castSucc (Fin.last m) ≤ zTil i.castSucc j.castSucc ∧
          zTil i.castSucc j.castSucc ≤ q.1 i.castSucc) ∧
        ∀ j : Fin (m + 1), zTil (Fin.last m) j = q.1 (Fin.last m) := by
    rw [Fin.forall_fin_succ']
    simp only [hconv_cast, hconv_last]
    refine ⟨fun ⟨hcast, hlast⟩ ↦ ⟨fun i ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_⟩,
      fun ⟨hdiag, hij, hlast⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · obtain ⟨u, ⟨_, hui, _⟩, hu_eq⟩ := hcast i
      have h := congrFun hu_eq.symm i.castSucc
      simpa [hui] using h
    · obtain ⟨u, ⟨hu01, _, hule⟩, hu_eq⟩ := hcast i
      rw [← hu_eq]
      exact ⟨mul_nonneg (hq0 i.castSucc) (hu01 (Fin.last m)).1,
        mul_le_mul_of_nonneg_left (hule j) (hq0 i.castSucc),
        by dsimp; nlinarith [(hu01 j.castSucc).2, hq0 i.castSucc]⟩
    · obtain ⟨u, hu1, hu_eq⟩ := hlast
      rw [Set.mem_singleton_iff] at hu1; subst hu1
      simpa using congrFun hu_eq.symm j
    · rcases eq_or_lt_of_le (hq0 i.castSucc) with hw0 | hw_pos
      · refine ⟨Pi.single i.castSucc 1, ⟨fun k ↦ ?_, by simp, fun j ↦ ?_⟩, ?_⟩
        · by_cases hk : k = i.castSucc <;> simp [hk]
        · rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
          by_cases hj : j = i <;> simp [hj]
        · ext k
          cases k using Fin.lastCases with
          | last =>
            have h0 := (hij i i).1
            have h1 := (hij i i).2.1
            have h2 := (hij i i).2.2
            simp only [← hw0, zero_smul, Pi.zero_apply] at h2 ⊢
            linarith
          | cast j =>
            have h0 := (hij i j).1
            have h1 := (hij i j).2.1
            have h2 := (hij i j).2.2
            simp only [← hw0, zero_smul, Pi.zero_apply] at h2 ⊢
            linarith
      · refine ⟨(q.1 i.castSucc)⁻¹ • zTil i.castSucc,
          ⟨fun k ↦ ?_, ?_, fun j ↦ ?_⟩, smul_inv_smul₀ hw_pos.ne' _⟩
        · cases k using Fin.lastCases with
          | last =>
            exact ⟨mul_nonneg (inv_nonneg.mpr hw_pos.le) (hij i i).1,
              (inv_mul_le_iff₀ hw_pos).mpr (by linarith [(hij i i).2.1, (hij i i).2.2])⟩
          | cast j =>
            exact ⟨mul_nonneg (inv_nonneg.mpr hw_pos.le) ((hij i j).1.trans (hij i j).2.1),
              (inv_mul_le_iff₀ hw_pos).mpr (by linarith [(hij i j).2.2])⟩
        · simp [hdiag i, inv_mul_cancel₀ hw_pos.ne']
        · exact mul_le_mul_of_nonneg_left (hij i j).2.1 (inv_nonneg.mpr hw_pos.le)
    · refine ⟨1, rfl, ?_⟩
      ext j; simp [hlast j]
  rw [hz0_iff, hzTil_iff]
  tauto

/-- Literal extended convex-hull characterization of
$\mathrm{conv}(\Omega(\mathrm{strongHierarchyBinarySet}\;m))$ for $m \ge 1$ ($d = m + 1 \ge 2$),
where $\mathrm{Fin}\,m$ is nonempty and automatically implies $\tilde z^0_m \le 1 - \sum_k w_k$. -/
theorem convexHull_omegaSet_strongHierarchyBinarySet_of_pos {m : ℕ} (hm : 1 ≤ m) :
    convexHull ℝ (omegaSet (strongHierarchyBinarySet m)) =
      {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
        (∀ k, 0 ≤ q.1 k) ∧ ∑ k, q.1 k ≤ 1 ∧
        ∃ (z0 : Fin (m + 1) → ℝ) (zTil : Fin (m + 1) → Fin (m + 1) → ℝ),
          0 ≤ z0 (Fin.last m) ∧
          q.2 = z0 + ∑ k, zTil k ∧
          (∀ j : Fin m, z0 (Fin.last m) ≤ z0 j.castSucc ∧ z0 j.castSucc ≤ 1 - ∑ k, q.1 k) ∧
          (∀ i : Fin m, zTil i.castSucc i.castSucc = q.1 i.castSucc) ∧
          (∀ i j : Fin m, 0 ≤ zTil i.castSucc (Fin.last m) ∧
            zTil i.castSucc (Fin.last m) ≤ zTil i.castSucc j.castSucc ∧
            zTil i.castSucc j.castSucc ≤ q.1 i.castSucc) ∧
          ∀ j : Fin (m + 1), zTil (Fin.last m) j = q.1 (Fin.last m)} := by
  rw [convexHull_omegaSet_strongHierarchyBinarySet m]
  let j₀ : Fin m := ⟨0, hm⟩
  ext q
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun z0 ↦
    exists_congr fun zTil ↦ ⟨fun ⟨h0, _, hq, hj, hd, hij, hl⟩ ↦ ⟨h0, hq, hj, hd, hij, hl⟩,
      fun ⟨h0, hq, hj, hd, hij, hl⟩ ↦ ⟨h0, (hj j₀).1.trans (hj j₀).2, hq, hj, hd, hij, hl⟩⟩

end Papers.arxiv_2303_18158
