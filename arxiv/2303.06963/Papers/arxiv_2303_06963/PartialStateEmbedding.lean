module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.PolytopeStates
public import PaperLib.Algebra.MVAlgebra.Completeness

/-!
# Section 2.3 (cont.): Partial MV-Embeddings of Hyperstates into Standard States

Formalizes the partial-embedding construction of Section 2.3 of Flaminio and Ugolini (*Encoding de
Finetti's coherence within Łukasiewicz logic and MV-algebras*, `arXiv:2303.06963`):
- `IsPartialMVEmbedding`: partial MV-algebra embedding on a subset preserving `0`, `1`, and
  existing `¬` and `⊕` instances.
- `lemmaKey1_of_groupState`: generalized partial embedding from any nontrivial totally ordered
  abelian group `(G, u)` into `[0, 1]` via Fourier–Motzkin rational elimination and `imagePolytope`.
- `lemmaKey1`: specialization to hyperstates `[0, 1]* → [0, 1]`.

## Main declarations

- `Papers.arxiv_2303_06963.IsPartialMVEmbedding`
- `Papers.arxiv_2303_06963.lemmaKey1_of_groupState`
- `Papers.arxiv_2303_06963.lemmaKey1`

## Source correspondence

- Lemma 2.16 (, `main.tex:339-344`): `IsPartialMVEmbedding`,
  `lemmaKey1_of_groupState`, `lemmaKey1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section PartialEmbedding

/-- Partial MV-algebra embedding on a subset `X ⊆ A`: injective on `X`, mapping `0 ↦ 0`,
`1 ↦ 1`, and preserving `¬ x` and `x ⊕ y` whenever operands and results lie in `X`. -/
def IsPartialMVEmbedding {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (X : Set A) (lam : A → B) : Prop :=
  Set.InjOn lam X ∧
    (MVAlgebra.mvZero ∈ X → lam MVAlgebra.mvZero = MVAlgebra.mvZero) ∧
    (MVAlgebra.mvOne ∈ X → lam MVAlgebra.mvOne = MVAlgebra.mvOne) ∧
    (∀ x ∈ X, MVAlgebra.mvNeg x ∈ X → lam (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (lam x)) ∧
    (∀ x ∈ X, ∀ y ∈ X, MVAlgebra.mvAdd x y ∈ X →
      lam (MVAlgebra.mvAdd x y) = MVAlgebra.mvAdd (lam x) (lam y))

private def basisVec {m : ℕ} (k : Fin m) : Fin m → ℤ := fun i ↦ if i = k then 1 else 0

private lemma sum_basisVec {G : Type*} [AddCommGroup G] {m : ℕ} (k : Fin m) (x : Fin m → G) :
    ∑ i : Fin m, basisVec k i • x i = x k := by simp [basisVec]

private lemma sum_sub_vec {G : Type*} [AddCommGroup G] {m : ℕ} (a b : Fin m → ℤ) (x : Fin m → G) :
    ∑ i : Fin m, (a - b) i • x i = ∑ i, a i • x i - ∑ i, b i • x i := by
  have h (i : Fin m) : (a - b) i • x i = a i • x i - b i • x i := by
    rw [Pi.sub_apply, sub_zsmul]; abel
  simp_rw [h, Finset.sum_sub_distrib]

private lemma sum_add_vec {G : Type*} [AddCommGroup G] {m : ℕ} (a b : Fin m → ℤ) (x : Fin m → G) :
    ∑ i : Fin m, (a + b) i • x i = ∑ i, a i • x i + ∑ i, b i • x i := by
  simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

/-- Over any nontrivial totally ordered abelian group `(G, u)`, any `G`-state on `Free(n)`
partially embeds along an injective partial MV-homomorphism on any finite set `X₀` into `[0, 1]`
and agrees with a standard `[0, 1]`-state `s` on a finite tuple `f`. -/
theorem lemmaKey1_of_groupState {n t : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (hu : 0 < u)
    (sG : GroupState (MVAlgebra.FreeMVAlgebra (Fin n)) G u)
    (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n)) (X0 : Finset (Set.Icc (0 : G) u)) :
    ∃ (X : Finset (Set.Icc (0 : G) u)) (lam : Set.Icc (0 : G) u → unitInterval)
      (s : MVState (MVAlgebra.FreeMVAlgebra (Fin n))),
      X0 ⊆ X ∧ (∀ j : Fin t, sG (f j) ∈ X) ∧
        IsPartialMVEmbedding (X : Set (Set.Icc (0 : G) u)) lam ∧
        ∀ j : Fin t, s (f j) = lam (sG (f j)) := by
  classical
  let X : Finset (Set.Icc (0 : G) u) :=
    insert MVAlgebra.mvZero (insert MVAlgebra.mvOne (X0 ∪ Finset.univ.image fun j ↦ sG (f j)))
  let L : List (Set.Icc (0 : G) u) := X.toList
  have hX_mem (y : Set.Icc (0 : G) u) : y ∈ X ↔ y ∈ L := Finset.mem_toList.symm
  let K := L.length
  let xVec : Fin (K + 1) → G := Fin.cons u fun a : Fin K ↦ (L.get a).1
  obtain ⟨SH, hSH⟩ := McNaughton.isRationalPolytope_iff_exists_polyhedronOfForms.mp
    (isRationalPolytope_imagePolytope f)
  have hj_mem (j : Fin t) : sG (f j) ∈ L :=
    (hX_mem _).mp (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
  let idx (j : Fin t) : Fin K := ⟨L.idxOf (sG (f j)), List.idxOf_lt_length_iff.mpr (hj_mem j)⟩
  have hidx (j : Fin t) : L.get (idx j) = sG (f j) := by
    simp [idx, List.get_eq_getElem, List.getElem_idxOf]
  let eqZero : List (Fin (K + 1) → ℤ) :=
    ((Finset.univ : Finset (Fin K)).filter fun a ↦ (L.get a).1 = 0).toList.map
      fun a ↦ basisVec a.succ
  let eqOne : List (Fin (K + 1) → ℤ) :=
    ((Finset.univ : Finset (Fin K)).filter fun a ↦ (L.get a).1 = u).toList.map
      fun a ↦ basisVec 0 - basisVec a.succ
  let eqNeg : List (Fin (K + 1) → ℤ) :=
    ((Finset.univ : Finset (Fin K × Fin K)).filter
      fun p ↦ MVAlgebra.mvNeg (L.get p.1) = L.get p.2).toList.map
      fun p ↦ basisVec 0 - basisVec p.1.succ - basisVec p.2.succ
  let eqAdd : List (Fin (K + 1) → ℤ) :=
    ((Finset.univ : Finset (Fin K × Fin K × Fin K)).filter
      fun p ↦ MVAlgebra.mvAdd (L.get p.1) (L.get p.2.1) = L.get p.2.2 ∧
        (L.get p.1).1 + (L.get p.2.1).1 ≤ u).toList.map
      fun p ↦ basisVec p.1.succ + basisVec p.2.1.succ - basisVec p.2.2.succ
  let eqSame : List (Fin (K + 1) → ℤ) :=
    ((Finset.univ : Finset (Fin K × Fin K)).filter
      fun p ↦ L.get p.1 = L.get p.2).toList.map
      fun p ↦ basisVec p.1.succ - basisVec p.2.succ
  let gtLt : List (Fin (K + 1) → ℤ) :=
    ((Finset.univ : Finset (Fin K × Fin K)).filter
      fun p ↦ L.get p.1 < L.get p.2).toList.map
      fun p ↦ basisVec p.2.succ - basisVec p.1.succ
  let gtAdd : List (Fin (K + 1) → ℤ) :=
    ((Finset.univ : Finset (Fin K × Fin K × Fin K)).filter
      fun p ↦ MVAlgebra.mvAdd (L.get p.1) (L.get p.2.1) = L.get p.2.2 ∧
        u < (L.get p.1).1 + (L.get p.2.1).1).toList.map
      fun p ↦ basisVec p.1.succ + basisVec p.2.1.succ - basisVec 0
  let eqAddTop : List (Fin (K + 1) → ℤ) :=
    ((Finset.univ : Finset (Fin K × Fin K × Fin K)).filter
      fun p ↦ MVAlgebra.mvAdd (L.get p.1) (L.get p.2.1) = L.get p.2.2 ∧
        u < (L.get p.1).1 + (L.get p.2.1).1).toList.map
      fun p ↦ basisVec p.2.2.succ - basisVec 0
  let formVec (h : McNaughton.IntAffineForm t) : Fin (K + 1) → ℤ :=
    Fin.cons (-h.const) fun a : Fin K ↦ -∑ j : Fin t with idx j = a, h.coeffs j
  let geSH : List (Fin (K + 1) → ℤ) := SH.toList.map formVec
  let geBnd : List (Fin (K + 1) → ℤ) :=
    (List.finRange K).map (fun a ↦ basisVec a.succ) ++
    (List.finRange K).map (fun a ↦ basisVec 0 - basisVec a.succ)
  have hx_eqs : ∀ c ∈ eqZero ++ eqOne ++ eqNeg ++ eqAdd ++ eqSame ++ eqAddTop,
      ∑ i : Fin (K + 1), c i • xVec i = 0 := by
    intro c hc
    simp only [eqZero, eqOne, eqNeg, eqAdd, eqSame, eqAddTop, List.mem_append, List.mem_map,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with (((((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · rw [sum_basisVec]; exact ha
    · rw [sum_sub_vec, sum_basisVec, sum_basisVec]; exact sub_eq_zero.mpr ha.symm
    · rw [sum_sub_vec, sum_sub_vec, sum_basisVec, sum_basisVec, sum_basisVec]
      have hneg : ((L.get p.2).1 : G) = u - (L.get p.1).1 := by
        rw [← hp, coe_mvNeg_icc]
      change u - (L.get p.1).1 - (L.get p.2).1 = 0
      rw [hneg]; abel
    · rw [sum_sub_vec, sum_add_vec, sum_basisVec, sum_basisVec, sum_basisVec]
      have hadd : ((L.get p.2.2).1 : G) = (L.get p.1).1 + (L.get p.2.1).1 := by
        rw [← hp.1, coe_mvAdd_icc, inf_eq_left.mpr hp.2]
      change (L.get p.1).1 + (L.get p.2.1).1 - (L.get p.2.2).1 = 0
      rw [hadd]; abel
    · rw [sum_sub_vec, sum_basisVec, sum_basisVec]
      change (L.get p.1).1 - (L.get p.2).1 = 0
      rw [hp, sub_self]
    · rw [sum_sub_vec, sum_basisVec, sum_basisVec]
      have hadd : ((L.get p.2.2).1 : G) = u := by
        rw [← hp.1, coe_mvAdd_icc, inf_eq_right.mpr hp.2.le]
      change (L.get p.2.2).1 - u = 0
      rw [hadd, sub_self]
  have hx_ges : ∀ b ∈ geBnd ++ geSH, 0 ≤ ∑ i : Fin (K + 1), b i • xVec i := by
    intro b hb
    simp only [geBnd, geSH, List.mem_append, List.mem_map, List.mem_finRange, Finset.mem_toList,
      true_and] at hb
    rcases hb with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨h, hh, rfl⟩
    · rw [sum_basisVec]; exact (L.get a).2.1
    · rw [sum_sub_vec, sum_basisVec, sum_basisVec]; exact sub_nonneg.mpr (L.get a).2.2
    · have hpol := groupState_evalGroup_polytope_le sG f h fun y hy ↦
        ((hSH ▸ hy).2 h hh)
      rw [Fin.sum_univ_succ]
      simp only [formVec, Fin.cons_zero, Fin.cons_succ, xVec, neg_zsmul]
      have hsum_j : ∑ a : Fin K, -((∑ j : Fin t with idx j = a, h.coeffs j) • (L.get a).1) =
          -∑ j : Fin t, h.coeffs j • (sG (f j) : G) := by
        have h1 (a : Fin K) : (∑ j : Fin t with idx j = a, h.coeffs j) • (L.get a).1 =
            ∑ j : Fin t with idx j = a, h.coeffs j • (sG (f j) : G) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← (Finset.mem_filter.mp hj).2, hidx j]
        simp_rw [h1, Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_fiberwise Finset.univ idx fun j ↦ h.coeffs j • (sG (f j) : G)
      rw [hsum_j, ← neg_add]
      rw [McNaughton.IntAffineForm.evalGroup_def] at hpol
      exact neg_nonneg.mpr hpol
  have hx_gts : ∀ d ∈ gtLt ++ gtAdd, 0 < ∑ i : Fin (K + 1), d i • xVec i := by
    intro d hd
    simp only [gtLt, gtAdd, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] at hd
    rcases hd with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [sum_sub_vec, sum_basisVec, sum_basisVec]
      exact sub_pos.mpr hp
    · rw [sum_sub_vec, sum_add_vec, sum_basisVec, sum_basisVec, sum_basisVec]
      exact sub_pos.mpr hp.2
  obtain ⟨q, hq0, hq_eq, hq_ge, hq_gt⟩ :=
    Order.exists_rat_unit_solution_le_of_linearOrderedAddCommGroup
      (eqZero ++ eqOne ++ eqNeg ++ eqAdd ++ eqSame ++ eqAddTop)
      (geBnd ++ geSH) (gtLt ++ gtAdd)
      ⟨xVec, hu, hx_eqs, hx_ges, hx_gts⟩
  simp_rw [← zsmul_eq_mul] at hq_eq hq_ge hq_gt
  have hqbnd (a : Fin K) : 0 ≤ (q a.succ : ℝ) ∧ (q a.succ : ℝ) ≤ 1 := by
    have hlo := hq_ge (basisVec a.succ) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)))
    have hhi := hq_ge (basisVec 0 - basisVec a.succ)
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)))
    rw [sum_basisVec] at hlo
    rw [sum_sub_vec, sum_basisVec, sum_basisVec, hq0] at hhi
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast (sub_nonneg.mp hhi)⟩
  let lam : Set.Icc (0 : G) u → unitInterval := fun y ↦
    if hy : y ∈ L then
      let a : Fin K := ⟨L.idxOf y, List.idxOf_lt_length_iff.mpr hy⟩
      ⟨(q a.succ : ℝ), (hqbnd a).1, (hqbnd a).2⟩
    else MVAlgebra.mvZero
  have hlam_get (a : Fin K) :
      lam (L.get a) = ⟨(q a.succ : ℝ), (hqbnd a).1, (hqbnd a).2⟩ := by
    have hm : L.get a ∈ L := List.get_mem _ _
    let b : Fin K := ⟨L.idxOf (L.get a), List.idxOf_lt_length_iff.mpr hm⟩
    have hb_eq : L.get b = L.get a := by simp [b, List.get_eq_getElem, List.getElem_idxOf]
    have hqs : q b.succ = q a.succ := by
      have hc := hq_eq (basisVec b.succ - basisVec a.succ) (by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_map.mpr ⟨(b, a), Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_eq⟩), rfl⟩)
      rw [sum_sub_vec, sum_basisVec, sum_basisVec] at hc
      exact sub_eq_zero.mp hc
    dsimp only [lam]; simp only [hm, ↓reduceDIte]
    exact Subtype.ext (congrArg (Rat.cast (K := ℝ)) hqs)
  have hpart : IsPartialMVEmbedding (X : Set (Set.Icc (0 : G) u)) lam := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hlam
      obtain ⟨a₁, ha₁⟩ := List.mem_iff_get.mp ((hX_mem y₁).mp hy₁)
      obtain ⟨a₂, ha₂⟩ := List.mem_iff_get.mp ((hX_mem y₂).mp hy₂)
      subst ha₁; subst ha₂
      have heq_r := congrArg Subtype.val hlam
      rw [hlam_get a₁, hlam_get a₂] at heq_r
      have hqeq : q a₁.succ = q a₂.succ := Rat.cast_injective heq_r
      rcases lt_trichotomy (L.get a₁) (L.get a₂) with hlt | heq | hgt
      · exfalso
        have hc := hq_gt (basisVec a₂.succ - basisVec a₁.succ) (by
          refine List.mem_append_left _ (List.mem_map.mpr ⟨(a₁, a₂), ?_, rfl⟩)
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
        rw [sum_sub_vec, sum_basisVec, sum_basisVec] at hc
        linarith
      · exact heq
      · exfalso
        have hc := hq_gt (basisVec a₁.succ - basisVec a₂.succ) (by
          refine List.mem_append_left _ (List.mem_map.mpr ⟨(a₂, a₁), ?_, rfl⟩)
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
        rw [sum_sub_vec, sum_basisVec, sum_basisVec] at hc
        linarith
    · intro hz
      obtain ⟨a, ha⟩ := List.mem_iff_get.mp ((hX_mem _).mp hz)
      have hmem : basisVec a.succ ∈ eqZero ++ eqOne ++ eqNeg ++ eqAdd ++ eqSame ++ eqAddTop := by
        simp only [eqZero, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, by rw [ha, coe_mvZero_icc], rfl⟩))))
      have hc := hq_eq (basisVec a.succ) hmem
      rw [sum_basisVec] at hc
      rw [← ha, hlam_get a]; apply Subtype.ext; rw [coe_mvZero_icc]; simp [hc]
    · intro ho
      obtain ⟨a, ha⟩ := List.mem_iff_get.mp ((hX_mem _).mp ho)
      have hmem : basisVec 0 - basisVec a.succ ∈
          eqZero ++ eqOne ++ eqNeg ++ eqAdd ++ eqSame ++ eqAddTop := by
        simp only [eqOne, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, by rw [ha, coe_mvOne_icc], rfl⟩))))
      have hc := hq_eq (basisVec 0 - basisVec a.succ) hmem
      rw [sum_sub_vec, sum_basisVec, sum_basisVec, hq0] at hc
      have hq1 : q a.succ = 1 := (sub_eq_zero.mp hc).symm
      rw [← ha, hlam_get a]; apply Subtype.ext
      change (q a.succ : ℝ) = ((MVAlgebra.mvOne : unitInterval) : ℝ)
      rw [coe_mvOne_icc, hq1, Rat.cast_one]
    · intro y hy hny
      obtain ⟨a₁, ha₁⟩ := List.mem_iff_get.mp ((hX_mem y).mp hy)
      obtain ⟨a₂, ha₂⟩ := List.mem_iff_get.mp ((hX_mem _).mp hny)
      have hc := hq_eq (basisVec 0 - basisVec a₁.succ - basisVec a₂.succ) (by
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨(a₁, a₂), ?_, rfl⟩))))
        exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [ha₁, ha₂]⟩))
      rw [sum_sub_vec, sum_sub_vec, sum_basisVec, sum_basisVec, sum_basisVec, hq0] at hc
      rw [← ha₂, ← ha₁, hlam_get a₂, hlam_get a₁]
      apply Subtype.ext; rw [coe_mvNeg_icc]
      change (q a₂.succ : ℝ) = 1 - (q a₁.succ : ℝ)
      exact_mod_cast (by linarith : q a₂.succ = 1 - q a₁.succ)
    · intro y₁ hy₁ y₂ hy₂ hadd
      obtain ⟨a₁, ha₁⟩ := List.mem_iff_get.mp ((hX_mem y₁).mp hy₁)
      obtain ⟨a₂, ha₂⟩ := List.mem_iff_get.mp ((hX_mem y₂).mp hy₂)
      obtain ⟨a₃, ha₃⟩ := List.mem_iff_get.mp ((hX_mem _).mp hadd)
      rw [← ha₃, ← ha₁, ← ha₂, hlam_get a₃, hlam_get a₁, hlam_get a₂]
      by_cases hsum : (L.get a₁).1 + (L.get a₂).1 ≤ u
      · have hc := hq_eq (basisVec a₁.succ + basisVec a₂.succ - basisVec a₃.succ) (by
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨(a₁, a₂, a₃), ?_, rfl⟩)))
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨by rw [ha₁, ha₂, ha₃], hsum⟩⟩))
        rw [sum_sub_vec, sum_add_vec, sum_basisVec, sum_basisVec, sum_basisVec] at hc
        have hq3 : q a₃.succ ≤ 1 := by exact_mod_cast (hqbnd a₃).2
        have hqsum : q a₁.succ + q a₂.succ ≤ 1 := by linarith [sub_eq_zero.mp hc, hq3]
        apply Subtype.ext; rw [coe_mvAdd_icc]
        change (q a₃.succ : ℝ) = ((q a₁.succ : ℝ) + (q a₂.succ : ℝ)) ⊓ 1
        rw [inf_eq_left.mpr (by exact_mod_cast hqsum)]
        exact_mod_cast (sub_eq_zero.mp hc).symm
      · have hgt : u < (L.get a₁).1 + (L.get a₂).1 := lt_of_not_ge hsum
        have hcgt := hq_gt (basisVec a₁.succ + basisVec a₂.succ - basisVec 0) (by
          refine List.mem_append_right _ (List.mem_map.mpr ⟨(a₁, a₂, a₃), ?_, rfl⟩)
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨by rw [ha₁, ha₂, ha₃], hgt⟩⟩))
        have hctop := hq_eq (basisVec a₃.succ - basisVec 0) (by
          refine List.mem_append_right _ (List.mem_map.mpr ⟨(a₁, a₂, a₃), ?_, rfl⟩)
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨by rw [ha₁, ha₂, ha₃], hgt⟩⟩))
        rw [sum_sub_vec, sum_add_vec, sum_basisVec, sum_basisVec, sum_basisVec, hq0] at hcgt
        rw [sum_sub_vec, sum_basisVec, sum_basisVec, hq0] at hctop
        apply Subtype.ext; rw [coe_mvAdd_icc]
        change (q a₃.succ : ℝ) = ((q a₁.succ : ℝ) + (q a₂.succ : ℝ)) ⊓ 1
        rw [inf_eq_right.mpr (by exact_mod_cast (sub_pos.mp hcgt).le)]
        exact_mod_cast (sub_eq_zero.mp hctop)
  let pVec : Fin t → ℝ := fun j ↦ (lam (sG (f j)) : ℝ)
  have hp_mem : pVec ∈ imagePolytope f := by
    rw [hSH]
    refine ⟨fun j ↦ (lam (sG (f j))).2, fun h hh ↦ ?_⟩
    have hc := hq_ge (formVec h) (List.mem_append_right _ (List.mem_map.mpr
      ⟨h, Finset.mem_toList.mpr hh, rfl⟩))
    rw [Fin.sum_univ_succ] at hc
    simp only [formVec, Fin.cons_zero, Fin.cons_succ, hq0, zsmul_eq_mul, Int.cast_neg,
      Int.cast_sum, mul_one] at hc
    have hsum_j : ∑ a : Fin K, -(∑ j : Fin t with idx j = a, (h.coeffs j : ℚ)) * q a.succ =
        -∑ j : Fin t, (h.coeffs j : ℚ) * q (idx j).succ := by
      have h1 (a : Fin K) :
          -(∑ j : Fin t with idx j = a, (h.coeffs j : ℚ)) * q a.succ =
            ∑ j : Fin t with idx j = a, -((h.coeffs j : ℚ) * q (idx j).succ) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
      simp_rw [h1, Finset.sum_neg_distrib]; congr 1
      exact Finset.sum_fiberwise Finset.univ idx fun j ↦ (h.coeffs j : ℚ) * q (idx j).succ
    rw [hsum_j] at hc
    have hc_r : (h.const : ℝ) + ∑ j : Fin t, (h.coeffs j : ℝ) * (q (idx j).succ : ℝ) ≤ 0 := by
      exact_mod_cast (by linarith :
        (h.const : ℚ) + ∑ j : Fin t, (h.coeffs j : ℚ) * q (idx j).succ ≤ 0)
    rw [McNaughton.IntAffineForm.evalReal_def]
    refine le_of_eq_of_le ?_ hc_r
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; dsimp only [pVec]; rw [← hidx j, hlam_get (idx j)]
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hp_mem
  choose x_of hx_of using fun i : ι ↦ Set.mem_range.mp (hz i)
  let s : MVState (MVAlgebra.FreeMVAlgebra (Fin n)) :=
    { toFun := fun a ↦
        ⟨∑ i : ι, w i * ((MVAlgebra.FreeMVAlgebra.evalCube a (x_of i) : unitInterval) : ℝ),
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (MVAlgebra.FreeMVAlgebra.evalCube a _).2.1,
          (Finset.sum_le_sum fun i _ ↦
            mul_le_of_le_one_right (hw0 i) (MVAlgebra.FreeMVAlgebra.evalCube a _).2.2).trans_eq hw1⟩
      map_mvOne' := Subtype.ext (by simp [hw1])
      map_add_of_mul_eq_zero' := fun {a b} hab ↦ by
        have hadd_i (i : ι) :
            ((MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.mvAdd a b) (x_of i) :
              unitInterval) : ℝ) =
              ((MVAlgebra.FreeMVAlgebra.evalCube a (x_of i) : unitInterval) : ℝ) +
                ((MVAlgebra.FreeMVAlgebra.evalCube b (x_of i) : unitInterval) : ℝ) := by
          have hm : MVAlgebra.mvMul (MVAlgebra.FreeMVAlgebra.evalCube a (x_of i))
              (MVAlgebra.FreeMVAlgebra.evalCube b (x_of i)) = MVAlgebra.mvZero := by
            rw [← MVAlgebra.FreeMVAlgebra.evalCube_mvMul, hab,
              MVAlgebra.FreeMVAlgebra.evalCube_mvZero]
          have hle : ((MVAlgebra.FreeMVAlgebra.evalCube a (x_of i) : unitInterval) : ℝ) +
              (MVAlgebra.FreeMVAlgebra.evalCube b (x_of i) : ℝ) ≤ 1 := by
            have hc := congrArg Subtype.val hm
            rw [coe_mvMul_icc, coe_mvZero_icc] at hc
            exact sub_nonpos.mp (sup_eq_right.mp hc)
          rw [MVAlgebra.FreeMVAlgebra.evalCube_mvAdd, coe_mvAdd_icc, inf_eq_left.mpr hle]
        simp_rw [hadd_i, mul_add, Finset.sum_add_distrib] }
  refine ⟨X, lam, s, fun _ hy ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ hy)),
    fun j ↦ (hX_mem _).mpr (hj_mem j), hpart, fun j ↦ Subtype.ext ?_⟩
  change ∑ i : ι, w i * ((MVAlgebra.FreeMVAlgebra.evalCube (f j) (x_of i) : unitInterval) : ℝ) =
    (lam (sG (f j)) : ℝ)
  have hj_comb := congrFun hcomb j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pVec] at hj_comb
  rw [← hj_comb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hx_of i]; rfl

/-- For any finite family `f₁, ..., f_t ∈ Free(n)` and any hyperstate `s* : Free(n) → [0, 1]*`,
there exist a finite `X ⊆ [0, 1]*`, a partial MV-embedding `λ : X → [0, 1]`, and a standard state
`s : Free(n) → [0, 1]` satisfying `s(f_j) = λ(s*(f_j))` for all `j`. -/
theorem lemmaKey1 {n t : ℕ} (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n))
    (sStar : HyperState (MVAlgebra.FreeMVAlgebra (Fin n))) :
    ∃ (X : Finset HyperUnitInterval) (lam : HyperUnitInterval → unitInterval)
      (s : MVState (MVAlgebra.FreeMVAlgebra (Fin n))),
      (∀ j : Fin t, sStar (f j) ∈ X) ∧
        IsPartialMVEmbedding (X : Set HyperUnitInterval) lam ∧
        ∀ j : Fin t, s (f j) = lam (sStar (f j)) := by
  obtain ⟨X, lam, s, _, hmem, hpart, heq⟩ :=
    lemmaKey1_of_groupState (u := (1 : ℝ*)) zero_lt_one sStar f ∅
  exact ⟨X, lam, s, hmem, hpart, heq⟩

end PartialEmbedding

end Papers.arxiv_2303_06963
