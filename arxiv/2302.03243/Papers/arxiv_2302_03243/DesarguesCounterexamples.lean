module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "The Extension of the
   Desargues Theorem, the Converse, Symmetry and Enumeration", arXiv:2302.03243v1,
   https://arxiv.org/abs/2302.03243v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03243.SimplexDesargues
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Intended-domain witnesses and explicit counterexamples for the boundary hypotheses of Section 3,
Remark 4.2, and Section 8 of Aiden A. Bruen, *"The Extension of the Desargues Theorem, the
Converse, Symmetry and Enumeration"* (`arXiv:2302.03243v1`), under standard Lean axioms.

## Main declarations

* `exists_inPerspectiveFromPoint_fin_four_rat`: explicit pair of disjoint `3`-simplexes in
  `ℙ ℚ (Fin 4 → ℚ)` in perspective from `[1, 1, 1, 1]` avoiding all vertices of both simplexes.
* `erratum_one_counterexample`: over any `[DivisionRing K]`, two vertex- and edge-disjoint
  triangles in `ℙ K (Fin 3 → K)` whose corresponding edges meet yet admit no perspectivity center.
* `erratum_two_counterexample`: over `ℚ` at `n = 3`, two disjoint `3`-simplexes in perspective
  from `B 0` having an edge meet at `A 1` and with `B 0 ∈ simplexFace B 1`.
* `erratum_three_pg32_witness`: over `ZMod 2` at `n = 3` (`PG(3, 2)`), an explicit pair of
  disjoint `3`-simplexes in perspective from `V₀ ∉ Set.range A ∪ Set.range B` whose corresponding
  edges intersect.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 3: non-vacuity witness
  `exists_inPerspectiveFromPoint_fin_four_rat` and repaired boundary analyses for Theorem 3.1,
  Theorem 3.4(a), Theorem 3.5, and Theorem 8.1.
* Section 4, Remark 4.2: `erratum_three_pg32_witness`.

## Formalization Notes

* Erratum #1 (Section 3, Theorem 3.1 & Theorem 3.5, `arXiv:2302.03243v1`): `n = 2` counterexample
  over every division ring (`erratum_one_counterexample`).
* Erratum #2 (Section 3, Theorem 3.4(a), Theorem 3.5, & Section 8 Theorem 8.1): when
  `V₀ ∈ Set.range B` (`V₀ = B 0`), edge meets can lie in `Set.range A` and `V₀` can lie on a face
  of `B` even though `DisjointSimplexes A B` holds (`erratum_two_counterexample`).
* Erratum #3 (Section 4, Remark 4.2, `arXiv:2302.03243v1`): Remark 4.2 claims that Theorem 3.1
  fails at `n = 3` over `GF(2)`; however, Theorem 3.1 holds at `n = 3` over `ZMod 2` and is
  non-vacuously witnessed in `PG(3, 2)` (`erratum_three_pg32_witness`).
-/

public section

namespace Papers.arxiv_2302_03243

open Projectivization
open scoped LinearAlgebra.Projectivization

section WitnessesAndCounterexamples

private def basisVec (K : Type*) [DivisionRing K] {m : ℕ} (i : Fin m) : Fin m → K :=
  Pi.single i 1

private lemma basisVec_ne_zero (K : Type*) [DivisionRing K] {m : ℕ} (i : Fin m) :
    basisVec K i ≠ 0 := fun h ↦ by
  have hi := congrFun h i; simp [basisVec] at hi

private def basisSimplex (K : Type*) [DivisionRing K] (n : ℕ) :
    Fin (n + 1) → ℙ K (Fin (n + 1) → K) :=
  fun i ↦ Projectivization.mk K (basisVec K i) (basisVec_ne_zero K i)

private lemma isSimplex_of_li {K : Type*} [DivisionRing K] {n : ℕ}
    {bvec : Fin (n + 1) → (Fin (n + 1) → K)} (hbvec : ∀ i, bvec i ≠ 0)
    (hli : LinearIndependent K bvec) :
    IsSimplex (fun i ↦ Projectivization.mk K (bvec i) (hbvec i)) := by
  let B : Fin (n + 1) → ℙ K (Fin (n + 1) → K) := fun i ↦ Projectivization.mk K (bvec i) (hbvec i)
  refine isSimplex_iff.mpr ⟨Independent.mk bvec hbvec hli, ?_⟩
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_span_eq_span_rep,
    Projectivization.Subspace.submodule.map_top]
  have htop : Submodule.span K (Set.range bvec) = ⊤ := by
    have hrk := finrank_span_eq_card hli
    have hfull : Module.finrank K (Fin (n + 1) → K) = n + 1 := by
      rw [Module.finrank_eq_card_basis (Pi.basisFun K (Fin (n + 1))), Fintype.card_fin]
    exact Submodule.eq_top_of_finrank_eq (by rw [hrk, Fintype.card_fin, hfull])
  rw [← htop]
  refine le_antisymm (by rw [htop]; exact le_top) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K (bvec i) (hbvec i)
  rw [show bvec i = u⁻¹ • (B i).rep by rw [← hu, inv_smul_smul]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨B i, ⟨i, rfl⟩, rfl⟩)

private lemma isSimplex_basisSimplex (K : Type*) [DivisionRing K] (n : ℕ) :
    IsSimplex (basisSimplex K n) := by
  refine isSimplex_of_li (basisVec_ne_zero K) ?_
  convert (Pi.basisFun K (Fin (n + 1))).linearIndependent using 1
  ext i j; simp [basisVec, Pi.basisFun_apply]

private lemma mem_submodule_simplexFace_basisSimplex_coord_zero {K : Type*} [DivisionRing K] {n : ℕ}
    {m : Fin (n + 1)} {v : Fin (n + 1) → K}
    (hm : v ∈ (simplexFace (basisSimplex K n) m).submodule) : v m = 0 := by
  rw [simplexFace_eq_simplexSubspan, submodule_simplexSubspan] at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K (basisVec K j) (basisVec_ne_zero K j)
    have hjne : m ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hrep : (basisSimplex K n j).rep m = (u : K) * basisVec K j m := by
      rw [basisSimplex, ← hu]; rfl
    change (basisSimplex K n j).rep m = 0
    rw [hrep, basisVec, Pi.single_eq_of_ne hjne, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [Pi.smul_apply, hx, smul_eq_mul, mul_zero]

private lemma mem_simplexFace_basisSimplex_coord_zero {K : Type*} [DivisionRing K] {n : ℕ}
    {m : Fin (n + 1)} {v : Fin (n + 1) → K} (hv : v ≠ 0)
    (hm : Projectivization.mk K v hv ∈ simplexFace (basisSimplex K n) m) : v m = 0 :=
  mem_submodule_simplexFace_basisSimplex_coord_zero
    ((Projectivization.Subspace.mem_submodule_iff _ hv).mpr (by simpa using hm))

private lemma mk_mem_joinLine_of_vec {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {v a b : V} (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (α β : K)
    (heq : v = α • a + β • b) :
    Projectivization.mk K v hv ∈
      joinLine (Projectivization.mk K a ha) (Projectivization.mk K b hb) := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hv, submodule_joinLine,
    Projectivization.submodule_eq, Projectivization.submodule_eq, Submodule.mem_sup, heq]
  obtain ⟨uA, huA⟩ := exists_smul_eq_mk_rep K a ha
  obtain ⟨uB, huB⟩ := exists_smul_eq_mk_rep K b hb
  refine ⟨α • a, Submodule.mem_span_singleton.mpr ⟨α * (uA⁻¹ : Kˣ), ?_⟩,
    β • b, Submodule.mem_span_singleton.mpr ⟨β * (uB⁻¹ : Kˣ), ?_⟩, rfl⟩
  · rw [mul_smul, ← Units.smul_def, ← huA, inv_smul_smul]
  · rw [mul_smul, ← Units.smul_def, ← huB, inv_smul_smul]

private lemma mem_joinLine_decomp' {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {a b p : ℙ K V} (hp : p ∈ joinLine a b) : ∃ α β : K, p.rep = α • a.rep + β • b.rep := by
  have hp' : p.rep ∈ (joinLine a b).submodule :=
    (Projectivization.Subspace.mem_submodule_iff _ (rep_ne_zero p)).mpr (by simpa using hp)
  rw [submodule_joinLine, Projectivization.submodule_eq, Projectivization.submodule_eq,
    Submodule.mem_sup] at hp'
  obtain ⟨u, hu, v, hv, huv⟩ := hp'
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨α, β, huv.symm⟩

private lemma disjointSimplexes_of_pos_rat {n : ℕ} (hn : 1 ≤ n)
    {bvec : Fin (n + 1) → (Fin (n + 1) → ℚ)} (hbvec : ∀ i, bvec i ≠ 0)
    (hpos : ∀ i k, 0 < bvec i k)
    (hB : IsSimplex (fun i ↦ Projectivization.mk ℚ (bvec i) (hbvec i))) :
    DisjointSimplexes (basisSimplex ℚ n) (fun i ↦ Projectivization.mk ℚ (bvec i) (hbvec i)) := by
  let A := basisSimplex ℚ n
  let B : Fin (n + 1) → ℙ ℚ (Fin (n + 1) → ℚ) := fun i ↦ Projectivization.mk ℚ (bvec i) (hbvec i)
  have hA : IsSimplex A := isSimplex_basisSimplex ℚ n
  have hnot : ∀ i m : Fin (n + 1), B i ∉ simplexFace A m := fun i m hm ↦ by
    have h0 := mem_simplexFace_basisSimplex_coord_zero (hbvec i) hm
    linarith [hpos i m, h0]
  refine disjointSimplexes_iff.mpr ⟨fun i j hij ↦ ?_, fun j k hjk ↦ ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1), i ≠ m :=
      ⟨if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
        split_ifs with hi
        · simp [hi, Fin.ext_iff]
        · exact hi⟩
    have hmem : B j ∈ simplexFace A m := by
      change Projectivization.mk ℚ (bvec j) (hbvec j) ∈ simplexFace A m
      rw [← hij]
      exact hA.mem_simplexFace_self_iff.mpr hm
    exact hnot j m hmem
  · obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), i ≠ k :=
      ⟨if k = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
        split_ifs with hk
        · simp [hk, Fin.ext_iff]
        · exact fun h ↦ hk h.symm⟩
    exact hnot i j (hjk ▸ hB.mem_simplexFace_self_iff.mpr hi)

/-- Intended-domain witness (`n = 3` over `ℚ`): an explicit pair of disjoint `3`-simplexes in
`ℙ ℚ (Fin 4 → ℚ)` in perspective from `V₀ = [1, 1, 1, 1]` with `V₀ ∉ Set.range A` and
`V₀ ∉ Set.range B`. -/
theorem exists_inPerspectiveFromPoint_fin_four_rat :
    ∃ (A B : Fin 4 → ℙ ℚ (Fin 4 → ℚ)) (V₀ : ℙ ℚ (Fin 4 → ℚ)),
      IsSimplex A ∧ IsSimplex B ∧ DisjointSimplexes A B ∧
        InPerspectiveFromPoint A B V₀ ∧ V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B := by
  let A := basisSimplex ℚ 3
  have hA : IsSimplex A := isSimplex_basisSimplex ℚ 3
  let v0 : Fin 4 → ℚ := fun _ ↦ 1
  have hv0 : v0 ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [v0] at this
  let V₀ := Projectivization.mk ℚ v0 hv0
  let bvec : Fin 4 → (Fin 4 → ℚ) := fun i ↦ v0 + basisVec ℚ i
  have hbvec : ∀ i, bvec i ≠ 0 := fun i h ↦ by
    have := congrFun h i
    simp only [bvec, basisVec, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, v0] at this
    norm_num at this
  let B : Fin 4 → ℙ ℚ (Fin 4 → ℚ) := fun i ↦ Projectivization.mk ℚ (bvec i) (hbvec i)
  have hli : LinearIndependent ℚ bvec := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    have hcoord : ∀ k, (∑ i : Fin 4, c i) + c k = 0 := fun k ↦ by
      have hk := congrFun hsum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bvec, v0, basisVec, Pi.add_apply,
        Pi.zero_apply] at hk
      have hsing : (∑ i : Fin 4, c i * (1 + (Pi.single i (1 : ℚ) : Fin 4 → ℚ) k)) =
          (∑ i : Fin 4, c i) + c k := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik.symm])
          (fun hk' ↦ (hk' (Finset.mem_univ k)).elim)]
        simp
      linarith
    have hsum0 : ∑ i : Fin 4, c i = 0 := by
      have hsum4 : ∑ i : Fin 4, c i = c 0 + c 1 + c 2 + c 3 := by
        simp [Fin.sum_univ_four, add_assoc]
      linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    intro k; linarith [hcoord k]
  have hB : IsSimplex B := isSimplex_of_li hbvec hli
  have hbpos : ∀ i k : Fin 4, 0 < bvec i k := fun i k ↦ by
    by_cases h : k = i <;> simp [bvec, v0, basisVec, h]
  have hdisj := disjointSimplexes_of_pos_rat (by decide : 1 ≤ 3) hbvec hbpos hB
  have hpersp : InPerspectiveFromPoint A B V₀ := inPerspectiveFromPoint_iff.mpr fun i ↦
    mk_mem_joinLine_of_vec hv0 (basisVec_ne_zero ℚ i) (hbvec i) (-1) 1
      (by ext r; simp [bvec, v0, basisVec])
  have hVA : V₀ ∉ Set.range A := by
    rintro ⟨i, hi⟩
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp hi.symm
    let m : Fin 4 := if i = 0 then 1 else 0
    have hm : m ≠ i := by fin_cases i <;> decide
    have h0 := congrFun hu m; simp [v0, basisVec, Pi.single_eq_of_ne hm] at h0
  have hVB : V₀ ∉ Set.range B := by
    rintro ⟨i, hi⟩
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp hi.symm
    let m : Fin 4 := if i = 0 then 1 else 0
    have hm : m ≠ i := by fin_cases i <;> decide
    have h0 := congrFun hu m; have h1 := congrFun hu i
    simp [v0, bvec, basisVec, Pi.single_eq_of_ne hm] at h0 h1; linarith
  exact ⟨A, B, V₀, hA, hB, hdisj, hpersp, hVA, hVB⟩

/-- Planar (`n = 2`) counterexample over every division ring `K`: two vertex- and face-disjoint
triangles in `ℙ K (Fin 3 → K)` whose corresponding edges meet yet admit no perspectivity center.
-/
theorem erratum_one_counterexample (K : Type*) [DivisionRing K] :
    ∃ A B : Fin 3 → ℙ K (Fin 3 → K),
      IsSimplex A ∧ IsSimplex B ∧ DisjointSimplexes A B ∧
        (∀ i j : Fin 3, i ≠ j →
          ((joinLine (A i) (A j) : Set (ℙ K (Fin 3 → K))) ∩ joinLine (B i) (B j)).Nonempty) ∧
        ¬ ∃ V₀ : ℙ K (Fin 3 → K), InPerspectiveFromPoint A B V₀ := by
  let A := basisSimplex K 2
  have hA : IsSimplex A := isSimplex_basisSimplex K 2
  let bvec : Fin 3 → (Fin 3 → K) := ![![1, 1, 0], ![1, 1, 1], ![1, 0, 1]]
  have hbvec : ∀ i, bvec i ≠ 0 := fun i h ↦ by
    have := congrFun h 0; fin_cases i <;> simp [bvec] at this
  let B : Fin 3 → ℙ K (Fin 3 → K) := fun i ↦ Projectivization.mk K (bvec i) (hbvec i)
  have hli : LinearIndependent K bvec := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    have h0 := congrFun hsum 0; have h1 := congrFun hsum 1; have h2 := congrFun hsum 2
    simp only [Fin.sum_univ_three, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, bvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      mul_one] at h0 h1 h2
    have h0' : c 0 + c 1 + c 2 = 0 := by simpa using h0
    have h1' : c 0 + c 1 = 0 := by simpa using h1
    have h2' : c 1 + c 2 = 0 := by simpa using h2
    have hc2 : c 2 = 0 := by
      rw [← add_zero (c 2), ← zero_add (c 2), ← h1', add_assoc]
      simpa [add_comm] using h0'
    have hc1 : c 1 = 0 := by rw [hc2, add_zero] at h2'; exact h2'
    have hc0 : c 0 = 0 := by rw [hc1, add_zero] at h1'; exact h1'
    intro i; fin_cases i <;> assumption
  have hB : IsSimplex B := isSimplex_of_li hbvec hli
  have hpt : ∀ i j : Fin 3, A i ≠ B j := fun i j hij ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hij.symm
    have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
    fin_cases i <;> fin_cases j <;> simp [basisVec, bvec] at h0 h1 h2
  have hface : ∀ j k : Fin 3, simplexFace A j ≠ simplexFace B k := fun j k hjk ↦ by
    have coord_zero : ∀ i : Fin 3, i ≠ k → bvec i j = 0 := fun i hik ↦
      mem_simplexFace_basisSimplex_coord_zero (hbvec i) (hjk ▸ hB.mem_simplexFace_self_iff.mpr hik)
    fin_cases k <;> fin_cases j
    · exact one_ne_zero (coord_zero 1 (by decide))
    · exact one_ne_zero (coord_zero 1 (by decide))
    · exact one_ne_zero (coord_zero 1 (by decide))
    · exact one_ne_zero (coord_zero 0 (by decide))
    · exact one_ne_zero (coord_zero 0 (by decide))
    · exact one_ne_zero (coord_zero 2 (by decide))
    · exact one_ne_zero (coord_zero 0 (by decide))
    · exact one_ne_zero (coord_zero 0 (by decide))
    · exact one_ne_zero (coord_zero 1 (by decide))
  have hmeets : ∀ i j : Fin 3, i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K (Fin 3 → K))) ∩ joinLine (B i) (B j)).Nonempty :=
    fun i j hij ↦ Projectivization.Subspace.nonempty_inter_of_finrank_lt_add (by
      have hfull : Module.finrank K (Fin 3 → K) = 3 := by
        rw [Module.finrank_eq_card_basis (Pi.basisFun K (Fin 3)), Fintype.card_fin]
      rw [hfull, finrank_submodule_joinLine_eq_two_iff.mpr (hA.injective.ne hij),
        finrank_submodule_joinLine_eq_two_iff.mpr (hB.injective.ne hij)]; norm_num)
  refine ⟨A, B, hA, hB, disjointSimplexes_iff.mpr ⟨hpt, hface⟩, hmeets, ?_⟩
  rintro ⟨V₀, hV₀⟩
  have hrepA : ∀ i, ∃ u : Kˣ, (A i).rep = (u : K) • basisVec K i := fun i ↦ by
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K (basisVec K i) (basisVec_ne_zero K i)
    exact ⟨u, hu.symm⟩
  have hrepB : ∀ i, ∃ u : Kˣ, (B i).rep = (u : K) • bvec i := fun i ↦ by
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K (bvec i) (hbvec i)
    exact ⟨u, hu.symm⟩
  have h2 : V₀.rep 2 = 0 := by
    obtain ⟨α, β, h⟩ := mem_joinLine_decomp' (hV₀.mem_joinLine 0)
    obtain ⟨uA, huA⟩ := hrepA 0; obtain ⟨uB, huB⟩ := hrepB 0
    have hr := congrFun h 2; rw [huA, huB] at hr; simpa [basisVec, bvec] using hr
  have h1 : V₀.rep 1 = 0 := by
    obtain ⟨α, β, h⟩ := mem_joinLine_decomp' (hV₀.mem_joinLine 2)
    obtain ⟨uA, huA⟩ := hrepA 2; obtain ⟨uB, huB⟩ := hrepB 2
    have hr := congrFun h 1; rw [huA, huB] at hr; simpa [basisVec, bvec] using hr
  have h0 : V₀.rep 0 = 0 := by
    obtain ⟨α, β, h⟩ := mem_joinLine_decomp' (hV₀.mem_joinLine 1)
    obtain ⟨uA, huA⟩ := hrepA 1; obtain ⟨uB, huB⟩ := hrepB 1
    have r0 := congrFun h 0; have r2 := congrFun h 2
    rw [huA, huB] at r0 r2
    have r0' : V₀.rep 0 = β * (uB : K) := by simpa [basisVec, bvec] using r0
    have r2' : V₀.rep 2 = β * (uB : K) := by simpa [basisVec, bvec] using r2
    exact r0'.trans (r2'.symm.trans h2)
  apply V₀.rep_ne_zero; ext m; fin_cases m <;> assumption

/-- Counterexample (`n = 3` over `ℚ`) when `V₀ ∈ Set.range B` (`V₀ = B 0`): two disjoint
`3`-simplexes in perspective from `B 0` satisfy `A 1 ∈ joinLine (A 0) (A 1) ⊓ joinLine (B 0) (B 1)`
(refuting edge-meet disjointness from `A`) and `B 0 ∈ simplexFace B 1` (refuting face avoidance of
`V₀` under `DisjointSimplexes`). -/
theorem erratum_two_counterexample :
    ∃ (A B : Fin 4 → ℙ ℚ (Fin 4 → ℚ)),
      IsSimplex A ∧ IsSimplex B ∧ DisjointSimplexes A B ∧
        InPerspectiveFromPoint A B (B 0) ∧
        A 1 ∈ joinLine (A 0) (A 1) ⊓ joinLine (B 0) (B 1) ∧
        B 0 ∈ simplexFace B 1 := by
  let A := basisSimplex ℚ 3
  have hA : IsSimplex A := isSimplex_basisSimplex ℚ 3
  let bvec : Fin 4 → (Fin 4 → ℚ) := ![![1, 1, 1, 1], ![1, 2, 1, 1], ![1, 1, 3, 1], ![1, 1, 1, 4]]
  have hbvec : ∀ i, bvec i ≠ 0 := fun i h ↦ by
    have := congrFun h 0; fin_cases i <;> norm_num [bvec] at this
  let B : Fin 4 → ℙ ℚ (Fin 4 → ℚ) := fun i ↦ Projectivization.mk ℚ (bvec i) (hbvec i)
  have hli : LinearIndependent ℚ bvec := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    have h0 := congrFun hsum 0; have h1 := congrFun hsum 1
    have h2 := congrFun hsum 2; have h3 := congrFun hsum 3
    simp only [Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, bvec] at h0 h1 h2 h3
    have h0' : c 0 + c 1 + c 2 + c 3 = 0 := by simpa using h0
    have h1' : c 0 + 2 * c 1 + c 2 + c 3 = 0 := by simpa [mul_comm] using h1
    have h2' : c 0 + c 1 + 3 * c 2 + c 3 = 0 := by simpa [mul_comm] using h2
    have h3' : c 0 + c 1 + c 2 + 4 * c 3 = 0 := by simpa [mul_comm] using h3
    intro i; fin_cases i <;> dsimp <;> linarith
  have hB : IsSimplex B := isSimplex_of_li hbvec hli
  have hbpos : ∀ i k : Fin 4, 0 < bvec i k := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> norm_num [bvec]
  have hdisj := disjointSimplexes_of_pos_rat (by decide : 1 ≤ 3) hbvec hbpos hB
  have hpersp : InPerspectiveFromPoint A B (B 0) := inPerspectiveFromPoint_iff.mpr fun i ↦ by
    fin_cases i
    · exact mem_joinLine_right _ _
    · exact mk_mem_joinLine_of_vec (hbvec 0) (basisVec_ne_zero ℚ 1) (hbvec 1) (-1) 1
        (by ext r; fin_cases r <;> dsimp <;> norm_num [bvec, basisVec])
    · exact mk_mem_joinLine_of_vec (hbvec 0) (basisVec_ne_zero ℚ 2) (hbvec 2) (-2) 1
        (by ext r; fin_cases r <;> dsimp <;> norm_num [bvec, basisVec])
    · exact mk_mem_joinLine_of_vec (hbvec 0) (basisVec_ne_zero ℚ 3) (hbvec 3) (-3) 1
        (by ext r; fin_cases r <;> dsimp <;> norm_num [bvec, basisVec])
  refine ⟨A, B, hA, hB, hdisj, hpersp, ⟨mem_joinLine_right _ _, ?_⟩,
    hB.mem_simplexFace_self_iff.mpr (by decide)⟩
  exact mk_mem_joinLine_of_vec (basisVec_ne_zero ℚ 1) (hbvec 0) (hbvec 1) (-1) 1
    (by ext r; fin_cases r <;> dsimp <;> norm_num [bvec, basisVec])

/-- Explicit `PG(3, 2)` witness over `ZMod 2` (`n = 3`) constructing two disjoint `3`-simplexes
in perspective from `V₀ ∉ Set.range A ∪ Set.range B` whose corresponding edges intersect pairwise,
confirming the `n = 3`, `|F| = 2` case holds non-vacuously. -/
theorem erratum_three_pg32_witness :
    ∃ (A B : Fin 4 → ℙ (ZMod 2) (Fin 4 → ZMod 2)) (V₀ : ℙ (ZMod 2) (Fin 4 → ZMod 2)),
      IsSimplex A ∧ IsSimplex B ∧ DisjointSimplexes A B ∧
        InPerspectiveFromPoint A B V₀ ∧ V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B ∧
        ∀ i j : Fin 4, i ≠ j →
          ((joinLine (A i) (A j) : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩
            joinLine (B i) (B j)).Nonempty := by
  let A := basisSimplex (ZMod 2) 3
  have hA : IsSimplex A := isSimplex_basisSimplex (ZMod 2) 3
  let v0 : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
  have hv0 : v0 ≠ 0 := fun h ↦ by
    have := congrFun h 0; revert this; decide
  let V₀ := Projectivization.mk (ZMod 2) v0 hv0
  let bvec : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ v0 + basisVec (ZMod 2) i
  have hbvec : ∀ i, bvec i ≠ 0 := fun i h ↦ by
    fin_cases i
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 0) (by decide)
  let B : Fin 4 → ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
    fun i ↦ Projectivization.mk (ZMod 2) (bvec i) (hbvec i)
  have hb0 : bvec 0 = ![0, 1, 1, 1] := by ext r; fin_cases r <;> decide
  have hb1 : bvec 1 = ![1, 0, 1, 1] := by ext r; fin_cases r <;> decide
  have hb2 : bvec 2 = ![1, 1, 0, 1] := by ext r; fin_cases r <;> decide
  have hb3 : bvec 3 = ![1, 1, 1, 0] := by ext r; fin_cases r <;> decide
  have hli : LinearIndependent (ZMod 2) bvec := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    have h0 := congrFun hsum 0; have h1 := congrFun hsum 1
    have h2 := congrFun hsum 2; have h3 := congrFun hsum 3
    simp only [Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, hb0, hb1, hb2, hb3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero] at h0 h1 h2 h3
    have htwo : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
    have hsum0 : c 0 + c 1 + c 2 + c 3 = 0 := by
      have hid : c 0 + c 1 + c 2 + c 3 =
          ((c 1 + c 2 + c 3) + (c 0 + c 2 + c 3) + (c 0 + c 1 + c 3) + (c 0 + c 1 + c 2)) -
            ((c 0 + c 0) + (c 1 + c 1) + (c 2 + c 2) + (c 3 + c 3)) := by ring
      rw [hid, h0, h1, h2, h3]
      simp [htwo]
    have hc0 : c 0 = 0 := by
      have h : c 0 = (c 0 + c 1 + c 2 + c 3) - (c 1 + c 2 + c 3) := by ring
      rw [h, hsum0, h0, sub_zero]
    have hc1 : c 1 = 0 := by
      have h : c 1 = (c 0 + c 1 + c 2 + c 3) - (c 0 + c 2 + c 3) := by ring
      rw [h, hsum0, h1, sub_zero]
    have hc2 : c 2 = 0 := by
      have h : c 2 = (c 0 + c 1 + c 2 + c 3) - (c 0 + c 1 + c 3) := by ring
      rw [h, hsum0, h2, sub_zero]
    have hc3 : c 3 = 0 := by
      have h : c 3 = (c 0 + c 1 + c 2 + c 3) - (c 0 + c 1 + c 2) := by ring
      rw [h, hsum0, h3, sub_zero]
    intro i; fin_cases i <;> assumption
  have hB : IsSimplex B := isSimplex_of_li hbvec hli
  have hb_one : ∀ i k : Fin 4, i ≠ k → bvec i k = 1 := fun i k hik ↦ by
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | decide
  have hpt : ∀ i j : Fin 4, A i ≠ B j := fun i j hij ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ _ _).mp hij.symm
    obtain ⟨m, hmi, hmj⟩ : ∃ m : Fin 4, m ≠ i ∧ m ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    have hm := congrFun hu m
    have hbv : bvec j m = 1 := hb_one j m hmj.symm
    have hbv0 : basisVec (ZMod 2) i m = 0 := by
      simp [basisVec, Pi.single_eq_of_ne hmi]
    simp only [Pi.smul_apply, hbv0, hbv, smul_zero] at hm
    exact absurd hm (by decide)
  have hface : ∀ j k : Fin 4, simplexFace A j ≠ simplexFace B k := fun j k hjk ↦ by
    obtain ⟨i, hik, hij⟩ : ∃ i : Fin 4, i ≠ k ∧ i ≠ j := by
      fin_cases k <;> fin_cases j <;> decide
    have hmem : B i ∈ simplexFace A j := hjk ▸ hB.mem_simplexFace_self_iff.mpr hik
    have h0 := mem_simplexFace_basisSimplex_coord_zero (hbvec i) hmem
    have h1 := hb_one i j hij
    rw [h0] at h1; exact absurd h1 (by decide)
  have hdisj : DisjointSimplexes A B := disjointSimplexes_iff.mpr ⟨hpt, hface⟩
  have hpersp : InPerspectiveFromPoint A B V₀ := inPerspectiveFromPoint_iff.mpr fun i ↦
    mk_mem_joinLine_of_vec hv0 (basisVec_ne_zero (ZMod 2) i) (hbvec i) 1 1 (by
      ext r; fin_cases i <;> fin_cases r <;> decide)
  have hVA : V₀ ∉ Set.range A := by
    rintro ⟨i, hi⟩
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ _ _).mp hi.symm
    obtain ⟨m, hmi⟩ : ∃ m : Fin 4, m ≠ i := by fin_cases i <;> decide
    have hm := congrFun hu m
    have hv0m : v0 m = 1 := by fin_cases m <;> decide
    have hbm : basisVec (ZMod 2) i m = 0 := by simp [basisVec, Pi.single_eq_of_ne hmi]
    simp only [Pi.smul_apply, hv0m, hbm, smul_zero] at hm
    exact absurd hm (by decide)
  have hVB : V₀ ∉ Set.range B := by
    rintro ⟨i, hi⟩
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ _ _).mp hi.symm
    have hi0 := congrFun hu i
    have hv0i : v0 i = 1 := by fin_cases i <;> decide
    have hbi : bvec i i = 0 := by fin_cases i <;> decide
    simp only [Pi.smul_apply, hv0i, hbi, smul_zero] at hi0
    exact absurd hi0 (by decide)
  have hmeets : ∀ i j : Fin 4, i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩
        joinLine (B i) (B j)).Nonempty :=
    fun i j hij ↦ hpersp.edge_inter_nonempty hA hB (fun k ↦ hdisj.ne_point k k) hij
  exact ⟨A, B, V₀, hA, hB, hdisj, hpersp, hVA, hVB, hmeets⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2302_03243
