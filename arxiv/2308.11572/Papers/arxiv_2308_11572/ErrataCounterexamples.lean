module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11572.SchurRing
public import Papers.arxiv_2308_11572.SmallValencyTwoToSeven
public import Papers.arxiv_2308_11572.SmallValencyEight
public import Papers.arxiv_2308_11572.SmallValencyNine
public import Papers.arxiv_2308_11572.SmallValencyTen

/-!
# Counterexamples and Witnesses for Source Discrepancies (`arXiv:2308.11572v1`)

Machine-checked counterexamples and parameter witnesses paired 1-to-1 with the items documented in
`README.md#formalization-notes` for Mojtaba Jazaeri, *Neumaier Cayley graphs*
(`arXiv:2308.11572v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.11572».counterexample_eq_4_2_and_theorem_4_5`: refutes the unshifted
  coefficients on `S \ C` and `C \ {1}` on `L_2(3)` (`ZMod 3 × ZMod 3`).
- `Papers.«arxiv-2308.11572».counterexample_example_4_6_group_order`: refutes `|Z_m^n| = n * m`
  for `n = 3, m = 2` (`2^3 = 8 ≠ 6`) while `completeEquipartiteGraph 3 2` has `6` vertices and
  `a = 2 < c = 3`.
- `Papers.«arxiv-2308.11572».counterexample_sdiff_clique_sq`: refutes the unshifted formula for
  `(subsetSum ℤ (S \ C))^2` on `L_2(3)`.
- `Papers.«arxiv-2308.11572».counterexample_proposition_4_7_literal_compl`: shows `{1}` and
  `univ \ S` overlap at `1` (`1 ∉ S`), refuting pairwise disjointness of `{{1}, C \ {1}, S \ C,
  G \ S}` on `L_2(3)`.
- `Papers.«arxiv-2308.11572».counterexample_valency_eight_c_five`: shows `(25, 8, 3; 1, 5)`,
  `(15, 8, 4; 2, 5)`, and `(10, 8, 6; 4, 5)` satisfy `(c - 1) * (k - l - 1) = (n - k - 1) * a`
  and are realized by `L_2(5)`, `T(6)`, and `K_{2,2,2,2,2}`.
- `Papers.«arxiv-2308.11572».counterexample_valency_nine_fourteen_and_sixteen`: verifies that
  `(14, 9, 6; 3, 7)` satisfies `(c - 1) * (k - l - 1) = (n - k - 1) * a` (`6 * 2 = 4 * 3`) while no
  `(14, 9, 6; 3, 7)`-Neumaier graph exists, and that `(16, 9, 4; 2, 4)` admits the strongly regular
  Neumaier Cayley realization `(H(2, 4))ᶜ` alongside the strictly Neumaier `D_{16}` realization.
- `Papers.«arxiv-2308.11572».counterexample_valency_ten_twentyseven`: shows `(27, 10, 1; 1, 3)`
  satisfies both double-counting equations and is realized by strongly regular Neumaier Cayley
  graphs over `Heis_3` and `Z_9 ⋊ Z_3`.
- `Papers.«arxiv-2308.11572».counterexample_valency_ten_fifteen_and_fourteen`: shows `(15, 10, 6;
  3, 5)` satisfies the edge lower bound (`70 ≤ 75`) while `(14, 10, 7; 4, 7)` satisfies
  `(c - 1) * (k - l - 1) = (n - k - 1) * a` (`6 * 2 = 3 * 4`), yet neither parameter tuple is
  realized by any Neumaier graph.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (`arXiv:2308.11572v1`):
- Section 4.1, Equation (4.2) & Theorem 4.5 (lines 252–268):
  `counterexample_eq_4_2_and_theorem_4_5`.
- Section 4.1, Example 4.6 (lines 269–271): `counterexample_example_4_6_group_order`.
- Section 4.1, display identity for `\overline{S \setminus C}^2` (lines 273–279):
  `counterexample_sdiff_clique_sq`.
- Section 4.1, Proposition 4.7 (lines 300–302): `counterexample_proposition_4_7_literal_compl`.
- Section 4.3, valency `k = 8, c = 5` (line 344): `counterexample_valency_eight_c_five`.
- Section 4.3, valency `k = 9` (line 347): `counterexample_valency_nine_fourteen_and_sixteen`.
- Section 4.3, valency `k = 10, n = 27` (line 349): `counterexample_valency_ten_twentyseven`.
- Section 4.3, valency `k = 10`, `(15, 10, 6; 3, 5)` and `(14, 10, 7; 4, 7)` (lines 351 & 375):
  `counterexample_valency_ten_fifteen_and_fourteen`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-- On the strongly regular Neumaier Cayley graph `L_2(3)` over `Multiplicative (ZMod 3 × ZMod 3)`
(`|G| = 9`, `|S| = 4`, `l = 1`, `μ = 2`, `a = 1`, `c = 3`, `1 ∉ S`, `1 ∈ C`), the unshifted linear
combination `(μ - a) \overline{G \setminus (S \cup \{1\})} + (l - a) \overline{S \setminus C} +
(l + 1 - c) \overline{C \setminus \{1\}} + (|S| + 1 - c) \cdot 1` disagrees with
`\overline{S}\,\overline{S \setminus C}` at `(1, 0) ∈ S \ C`. -/
theorem counterexample_eq_4_2_and_theorem_4_5 :
    IsNeumaierWith
        (rightCayley (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3)))) 9 4 1 1 3 ∧
      (rightCayley (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3)))).IsSRGWith
        9 4 1 2 ∧
      (rightCayley
        (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3)))).IsRegularCliqueWith
        (subgroupFinset zmodThreeSqRowSubgroup) 3 1 ∧
      (1 : Multiplicative (ZMod 3 × ZMod 3)) ∈ subgroupFinset zmodThreeSqRowSubgroup ∧
      (1 : Multiplicative (ZMod 3 × ZMod 3)) ∉ zmodThreeSqFinset ∧
      subsetSum ℤ zmodThreeSqFinset *
          subsetSum ℤ (zmodThreeSqFinset \ subgroupFinset zmodThreeSqRowSubgroup) ≠
        ((2 : ℤ) - 1) • subsetSum ℤ (Finset.univ \ insert 1 zmodThreeSqFinset) +
          ((1 : ℤ) - 1) •
            subsetSum ℤ (zmodThreeSqFinset \ subgroupFinset zmodThreeSqRowSubgroup) +
          ((1 : ℤ) + 1 - 3) • subsetSum ℤ ((subgroupFinset zmodThreeSqRowSubgroup).erase 1) +
          ((4 : ℤ) + 1 - 3) • 1 := by
  obtain ⟨hN, hSRG, h1, hS, _⟩ := witness_zmod_three_prod
  obtain ⟨hC, _, _⟩ := witness_schurRing_l2_three
  have h1C : (1 : Multiplicative (ZMod 3 × ZMod 3)) ∈ subgroupFinset zmodThreeSqRowSubgroup :=
    one_mem_subgroupFinset zmodThreeSqRowSubgroup
  refine ⟨hN, hSRG, hC, h1C, h1, fun hlit ↦ ?_⟩
  have hcardS : zmodThreeSqFinset.card = 4 := by decide
  have hrep := eq_4_2_repaired (hcardS.symm ▸ hN) (hcardS.symm ▸ hSRG) h1 hS hC h1C
  rw [hcardS] at hrep
  let g₀ : Multiplicative (ZMod 3 × ZMod 3) := Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))
  have hg₀_S : g₀ ∈ zmodThreeSqFinset := by decide
  have hg₀_notC : g₀ ∉ subgroupFinset zmodThreeSqRowSubgroup := by
    rw [mem_subgroupFinset]; change (1 : ZMod 3) ≠ 0; decide
  have hg₀_SC : g₀ ∈ zmodThreeSqFinset \ subgroupFinset zmodThreeSqRowSubgroup :=
    Finset.mem_sdiff.mpr ⟨hg₀_S, hg₀_notC⟩
  have hg₀_ne1 : g₀ ≠ 1 := by decide
  have hg₀_not_er : g₀ ∉ (subgroupFinset zmodThreeSqRowSubgroup).erase 1 :=
    fun h ↦ hg₀_notC (Finset.mem_erase.mp h).2
  have hg₀_not_compl : g₀ ∉ Finset.univ \ insert 1 zmodThreeSqFinset := fun h ↦
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hg₀_S)
  have hdiff := congrArg
    (fun x : MonoidAlgebra ℤ (Multiplicative (ZMod 3 × ZMod 3)) ↦ x.coeff g₀)
    (hrep.symm.trans hlit)
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MonoidAlgebra.coeff_smul_apply, coeff_subsetSum, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul,
    hg₀_not_compl, hg₀_SC, hg₀_not_er, hg₀_ne1.symm, ↓reduceIte] at hdiff
  omega

/-- For `n = 3` parts of size `m = 2`, `completeEquipartiteGraph 3 2` (`K_{2, 2, 2}`) has
`3 * 2 = 6` vertices and Neumaier parameters `(6, 4, 2; 2, 3)` (`a = 2 < c = 3`), whereas
`(ZMod 2)^3` has cardinality `8 ≠ 6`. -/
theorem counterexample_example_4_6_group_order :
    IsNeumaierWith (completeEquipartiteGraph 3 2) 6 4 2 2 3 ∧
      ¬ IsNeumaierWith (completeEquipartiteGraph 3 2) 6 4 2 3 2 ∧
      Fintype.card (Fin 3 → ZMod 2) = 8 ∧
      Fintype.card (Fin 3 → ZMod 2) ≠ Fintype.card (Fin 3 × Fin 2) := by
  obtain ⟨_, hN, _⟩ := example_4_6_completeEquipartite (n := 3) (m := 2) (by decide) (by decide)
  refine ⟨by simpa using hN, fun hbad ↦ ?_, by decide, by decide⟩
  have hlt := hbad.a_lt_c
  omega

/-- On `L_2(3)` over `Multiplicative (ZMod 3 × ZMod 3)` (`|S| = 4, l = 1, μ = 2, a = 1, c = 3`),
the unshifted expansion with coefficients `(l - 2a)` on `S \ C` and `(l + 1 - c)` on `C \ {1}`
disagrees with `subsetSum ℤ (S \ C) ^ 2` at `g₀ = (1, 0) ∈ S \ C`. -/
theorem counterexample_sdiff_clique_sq :
    subsetSum ℤ (zmodThreeSqFinset \ subgroupFinset zmodThreeSqRowSubgroup) ^ 2 ≠
      ((2 : ℤ) - 2 * 1) • subsetSum ℤ (Finset.univ \ insert 1 zmodThreeSqFinset) +
        ((1 : ℤ) - 2 * 1) •
          subsetSum ℤ (zmodThreeSqFinset \ subgroupFinset zmodThreeSqRowSubgroup) +
        ((1 : ℤ) + 1 - 3) • subsetSum ℤ ((subgroupFinset zmodThreeSqRowSubgroup).erase 1) +
        ((4 : ℤ) + 1 - 3) • 1 := by
  obtain ⟨hN, hSRG, h1, hS, _⟩ := witness_zmod_three_prod
  obtain ⟨hC, _, _⟩ := witness_schurRing_l2_three
  intro hlit
  have hcardS : zmodThreeSqFinset.card = 4 := by decide
  have hrep := sdiff_clique_sq_repaired (hcardS.symm ▸ hN) (hcardS.symm ▸ hSRG) h1 hS hC
  rw [hcardS] at hrep
  let g₀ : Multiplicative (ZMod 3 × ZMod 3) := Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))
  have hg₀_S : g₀ ∈ zmodThreeSqFinset := by decide
  have hg₀_notC : g₀ ∉ subgroupFinset zmodThreeSqRowSubgroup := by
    rw [mem_subgroupFinset]; change (1 : ZMod 3) ≠ 0; decide
  have hg₀_SC : g₀ ∈ zmodThreeSqFinset \ subgroupFinset zmodThreeSqRowSubgroup :=
    Finset.mem_sdiff.mpr ⟨hg₀_S, hg₀_notC⟩
  have hg₀_ne1 : g₀ ≠ 1 := by decide
  have hg₀_not_er : g₀ ∉ (subgroupFinset zmodThreeSqRowSubgroup).erase 1 :=
    fun h ↦ hg₀_notC (Finset.mem_erase.mp h).2
  have hg₀_not_compl : g₀ ∉ Finset.univ \ insert 1 zmodThreeSqFinset := fun h ↦
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hg₀_S)
  have hdiff := congrArg
    (fun x : MonoidAlgebra ℤ (Multiplicative (ZMod 3 × ZMod 3)) ↦ x.coeff g₀)
    (hrep.symm.trans hlit)
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MonoidAlgebra.coeff_smul_apply, coeff_subsetSum, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul,
    hg₀_not_compl, hg₀_SC, hg₀_not_er, hg₀_ne1.symm, ↓reduceIte] at hdiff
  omega

/-- Because `1 ∉ S`, the 4-set family `{{1}, C \ {1}, S \ C, G \ S}` is not a Schur partition on
`L_2(3)` (`{1}` and `univ \ S` both contain `1`). -/
theorem counterexample_proposition_4_7_literal_compl :
    ¬ IsSchurPartition ℤ
      ({ {1}, (subgroupFinset zmodThreeSqRowSubgroup).erase 1,
         zmodThreeSqFinset \ subgroupFinset zmodThreeSqRowSubgroup,
         Finset.univ \ zmodThreeSqFinset } :
        Finset (Finset (Multiplicative (ZMod 3 × ZMod 3)))) := by
  intro hP
  have hne : ({(1 : Multiplicative (ZMod 3 × ZMod 3))} : Finset _) ≠
      Finset.univ \ zmodThreeSqFinset := by decide
  have hdis := hP.2.2.1 (by simp) (by simp) hne
  exact Finset.disjoint_left.mp hdis (Finset.mem_singleton_self 1) (by decide)

/-- All three valency-`8`, clique-size-`5` parameter tuples `(25, 8, 3; 1, 5)`, `(15, 8, 4; 2, 5)`,
and `(10, 8, 6; 4, 5)` satisfy `(c - 1) * (k - l - 1) = (n - k - 1) * a`, and all three are
realized by strongly regular Neumaier graphs (`L_2(5)` Cayley, `T(6)` non-Cayley, and
`K_{2, 2, 2, 2, 2}` Cayley). -/
theorem counterexample_valency_eight_c_five :
    ((5 - 1) * (8 - 3 - 1) = (25 - 8 - 1) * 1 ∧
      IsNeumaierWith (squareGridGraph (Fin 5)) 25 8 3 1 5) ∧
    ((5 - 1) * (8 - 4 - 1) = (15 - 8 - 1) * 2 ∧
      IsNeumaierWith (johnsonGraph (Fin 6) 2) 15 8 4 2 5) ∧
    ((5 - 1) * (8 - 6 - 1) = (10 - 8 - 1) * 4 ∧
      IsNeumaierWith (completeEquipartiteGraph 5 2) 10 8 6 4 5) := by
  obtain ⟨_, h25, _⟩ := example_4_6_lattice (n := 5) (by decide)
  obtain ⟨h15, _⟩ := witness_johnson_fin6
  obtain ⟨_, h10, _⟩ := example_4_6_completeEquipartite (n := 5) (m := 2) (by decide) (by decide)
  exact ⟨⟨by decide, by simpa using h25⟩, ⟨by decide, h15⟩, ⟨by decide, by simpa using h10⟩⟩

/-- At valency `9`, `(14, 9, 6; 3, 7)` satisfies `(7 - 1) * (9 - 6 - 1) = (14 - 9 - 1) * 3` while
no `(14, 9, 6; 3, 7)`-Neumaier graph exists, and `(16, 9, 4; 2, 4)` admits the strongly regular
Neumaier Cayley graph `(uniformHammingGraph 2 4)ᶜ` alongside the strictly Neumaier Cayley graph on
`DihedralGroup 8`. -/
theorem counterexample_valency_nine_fourteen_and_sixteen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (7 - 1) * (9 - 6 - 1) = (14 - 9 - 1) * 3 ∧
      ¬ IsNeumaierWith G 14 9 6 3 7 ∧
      IsNeumaierWith (uniformHammingGraph 2 4)ᶜ 16 9 4 2 4 ∧
      (uniformHammingGraph 2 4)ᶜ.IsSRGWith 16 9 4 6 ∧
      IsNeumaierWith (rightCayley (dihedral8CayleySet : Set (DihedralGroup 8))) 16 9 4 2 4 ∧
      ¬ (rightCayley (dihedral8CayleySet : Set (DihedralGroup 8))).IsStronglyRegular := by
  obtain ⟨hH_N, hH_srg, _⟩ := witness_hamming24_compl_srg_neumaier
  obtain ⟨hD_N, hD_nsrg⟩ := witness_dihedral8_strict_neumaier
  refine ⟨by decide, fun h14 ↦ ?_, hH_N, hH_srg, hD_N, hD_nsrg⟩
  have hl := l_eq_of_compl_clique_of_isNeumaierWith h14 (by decide)
  omega

/-- At valency `10`, `(27, 10, 1; 1, 3)` satisfies both double-counting equations
`(10 + 1 - 3) * (1 - 1) = (3 - 1) * (1 + 2 - 3)` and `(3 - 1) * (10 - 1 - 1) = (27 - 10 - 1) * 1`,
and is realized by strongly regular Neumaier Cayley graphs over both `Heis3` and
`Z9SemidirectZ3`. -/
theorem counterexample_valency_ten_twentyseven :
    (10 + 1 - 3) * (1 - 1) = (3 - 1) * (1 + 2 - 3) ∧
      (3 - 1) * (10 - 1 - 1) = (27 - 10 - 1) * 1 ∧
      IsNeumaierWith (rightCayley (heis3S : Set Heis3)) 27 10 1 1 3 ∧
      (rightCayley (heis3S : Set Heis3)).IsSRGWith 27 10 1 5 ∧
      IsNeumaierWith (rightCayley (z9SemidirectZ3S : Set Z9SemidirectZ3)) 27 10 1 1 3 := by
  obtain ⟨hH_N, hH_srg⟩ := witness_heis3_twentyseven_ten_one
  obtain ⟨hZ_N, _⟩ := witness_zmod9_semidirect_twentyseven_ten_one
  exact ⟨by decide, by decide, hH_N, hH_srg, hZ_N⟩

/-- At valency `10`, `(15, 10, 6; 3, 5)` satisfies the edge lower bound (`70 ≤ (15 * 10) / 2 = 75`)
and `(14, 10, 7; 4, 7)` satisfies `(7 - 1) * (10 - 7 - 1) = (14 - 10 - 1) * 4`, while neither
parameter tuple is realized by any Neumaier graph. -/
theorem counterexample_valency_ten_fifteen_and_fourteen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    10 * (10 - 6) + (10 + 1 - 5) * (3 - 1) + ((10 + 1 - 5) * (6 + 1 - 3)) / 2 +
        ((5 - 1) * (5 - 2)) / 2 ≤ (15 * 10) / 2 ∧
      ¬ IsNeumaierWith G 15 10 6 3 5 ∧
      (7 - 1) * (10 - 7 - 1) = (14 - 10 - 1) * 4 ∧
      ¬ IsNeumaierWith G 14 10 7 4 7 := by
  refine ⟨by decide, not_isNeumaierWith_fifteen_ten_six, by decide, fun h14 ↦ ?_⟩
  have hdvd := six_dvd_mul_of_isEdgeRegularWith h14.isEdgeRegularWith
  omega

end Papers.arxiv_2308_11572
