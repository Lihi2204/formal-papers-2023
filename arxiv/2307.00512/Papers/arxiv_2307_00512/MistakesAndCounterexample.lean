module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoran Kong, "A Correction on a Proof of a
   Combinatorial Property of the Set of Minimal Vectors in Root Lattices $\mathbb{A}_n$",
   arXiv:2307.00512v1, https://arxiv.org/abs/2307.00512v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_00512/README.md.
-/

public import Papers.arxiv_2307_00512.Defs
public import TauCeti.LinearAlgebra.IntegralLattice.Norm
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.ZeroSum

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Finite

/-!
# Root Lattice `A_n`, Martinet's Proof Mistakes, and Sharp Errata

This module formalizes Section 1 (the Korkine–Zolotareff basis, norm-1 exclusion, lattice minimum
`2`, minimal-vector shell `S(A_n)`, Proposition 6.1.1, and joint hypothesis satisfaction on
`TauCeti.IntegralLattice.zeroSumLattice`) and Section 3 (the three mistakes in Martinet's original
proof and Kong's counterexample, plus a sharp repair for a sign error in Section 3.3) of
`arXiv:2307.00512v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_00512.korkineZolotareffBasis`: the Korkine–Zolotareff `ℤ`-basis
  `e_i = ε_0 - ε_{i+1}` of `TauCeti.IntegralLattice.zeroSumLattice n`.
* `Papers.arxiv_2307_00512.vectorsOfNorm_one_zeroSumLattice`,
  `Papers.arxiv_2307_00512.minimum_zeroSumLattice`,
  `Papers.arxiv_2307_00512.vectorsOfNorm_two_zeroSumLattice_eq`,
  `Papers.arxiv_2307_00512.vectorsOfNorm_minimum_zeroSumLattice_eq`: emptiness of the norm-1
  shell, lattice minimum `2` (`n ≠ 0`), and identification of the minimal-vector shell of
  `zeroSumLattice n` with `typeASetOfBasis (korkineZolotareffBasis n)`.
* `Papers.arxiv_2307_00512.zeroSumLattice_span_eq_top_of_linearIndependent`: Proposition 6.1.1
  showing any `n` linearly independent norm-2 vectors in `zeroSumLattice n` span the lattice.
* `Papers.arxiv_2307_00512.zeroSumLattice_satisfies_typeAHypotheses`: joint satisfaction of all
  combinatorial hypotheses for every `n : ℕ`.
* `Papers.arxiv_2307_00512.halfSystem_proj_not_halfSystem` and properties of `projectedSet`:
  Section 3.1 half-system projection counterexample and Kong's `S'` repair.
* `Papers.arxiv_2307_00512.shearBasis`,
  `Papers.arxiv_2307_00512.shearBasis_mem_three_nonzero`,
  `Papers.arxiv_2307_00512.shearBasis_counterexample_zeroSumLattice`: Section 3.2 `p_{i,j}`
  non-stabilization.
* `Papers.arxiv_2307_00512.twistedBasis`, `Papers.arxiv_2307_00512.twistedProjErrataSet`,
  `Papers.arxiv_2307_00512.twistedProjExtra`,
  `Papers.arxiv_2307_00512.projectedSet_twistedBasis_eq`: Section 3.3 twisted-basis
  counterexample, disproof of the literal `e_i - e_j` formula, and sharp `e_i + e_j` decomposition.

## Source correspondence

* `main.tex` (`arXiv:2307.00512v1`):
  - Section 1 (`main.tex:44-62`): `korkineZolotareffBasis`, `vectorsOfNorm_two_zeroSumLattice_eq`,
    `zeroSumLattice_span_eq_top_of_linearIndependent`, `zeroSumLattice_satisfies_typeAHypotheses`.
  - Section 3.1 (`main.tex:171-176`): `halfSystem_proj_not_halfSystem` and `projectedSet` lemmas.
  - Section 3.2 (`main.tex:184-186`): `shearBasis`, `shearBasis_mem_three_nonzero`.
  - Section 3.3 (, `main.tex:189-214`): `twistedBasis`,
    `twistedBasis_typeASet_eq`, `projectedSet_twistedBasis_eq`, `twinSet_twistedBasis_eq`.

## Formalization Notes

* `main.tex:211` states `\mathcal{S}_2 = \{\pm (e_i - e_j) \mid 2 \leqslant i \leqslant r,\;
  r+1 \leqslant j \leqslant n\}` and asserts `\mathcal{S}' = \mathcal{S}_1 \cup \mathcal{S}_2`.
  For `n = 3`, `r = 2`, `e_2 - e_3 \notin \mathcal{S}'` whereas `e_2 + e_3 \in \mathcal{S}'`; the
  true extra set is `\{\pm (e_i + e_j) \mid 2 \leqslant i \leqslant r,\; r+1 \leqslant j
  \leqslant n\}`.
-/

public section

namespace Papers.arxiv_2307_00512

open TauCeti TauCeti.IntegralLattice

section ZeroSumModel

private theorem coe_sum_zsmul_zeroSum {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) (v : ι → zeroSumLattice n) (j : Fin (n + 1)) :
    (((∑ i ∈ s, c i • v i : zeroSumLattice n) :
        singleParityCheckCode ℚ (Fin (n + 1))) : Fin (n + 1) → ℚ) j =
      ∑ i ∈ s, (c i : ℚ) *
        ((v i : singleParityCheckCode ℚ (Fin (n + 1))) : Fin (n + 1) → ℚ) j := by
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [zsmul_eq_mul]

private def zeroSumIntMap (n : ℕ) (y : singleParityCheckCode ℤ (Fin (n + 1))) :
    zeroSumLattice n :=
  ⟨⟨fun i ↦ (y.1 i : ℚ), by
      rw [mem_singleParityCheckCode]
      exact_mod_cast (mem_singleParityCheckCode ℤ (Fin (n + 1))).mp y.2⟩,
    (mem_zeroSumLattice_carrier_iff n _).mpr fun i ↦ ⟨y.1 i, rfl⟩⟩

private theorem zeroSumIntMap_sum_zsmul {n : ℕ} (c : Fin n → ℤ)
    (w : Fin n → singleParityCheckCode ℤ (Fin (n + 1))) :
    zeroSumIntMap n (∑ k : Fin n, c k • w k) = ∑ k : Fin n, c k • zeroSumIntMap n (w k) := by
  apply Subtype.ext; apply Subtype.ext; funext j
  rw [coe_sum_zsmul_zeroSum]
  change ((∑ k : Fin n, c k • w k : singleParityCheckCode ℤ (Fin (n + 1))).1 j : ℚ) = _
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul]
  rfl

private noncomputable def zeroSumIntInv (n : ℕ) (x : zeroSumLattice n) :
    singleParityCheckCode ℤ (Fin (n + 1)) :=
  let z : Fin (n + 1) → ℤ :=
    fun i ↦ Classical.choose ((mem_zeroSumLattice_carrier_iff n x.1).mp x.2 i)
  have hz : ∀ i, (x.1 : Fin (n + 1) → ℚ) i = z i :=
    fun i ↦ Classical.choose_spec ((mem_zeroSumLattice_carrier_iff n x.1).mp x.2 i)
  ⟨z, by
    rw [mem_singleParityCheckCode]
    have hq := (mem_singleParityCheckCode ℚ (Fin (n + 1))).mp x.1.2
    exact_mod_cast (by simpa only [hz] using hq : ∑ i : Fin (n + 1), (z i : ℚ) = 0)⟩

private theorem zeroSumIntMap_zeroSumIntInv {n : ℕ} (x : zeroSumLattice n) :
    zeroSumIntMap n (zeroSumIntInv n x) = x := by
  apply Subtype.ext; apply Subtype.ext; funext i
  exact (Classical.choose_spec ((mem_zeroSumLattice_carrier_iff n x.1).mp x.2 i)).symm

private def kzInt (n : ℕ) (i : Fin n) : singleParityCheckCode ℤ (Fin (n + 1)) :=
  ⟨Pi.single 0 1 - Pi.single i.succ 1, by
    rw [mem_singleParityCheckCode]; simp [Finset.sum_sub_distrib]⟩

private def kzVec (n : ℕ) (i : Fin n) : zeroSumLattice n := zeroSumIntMap n (kzInt n i)

private theorem coe_kzVec (n : ℕ) (i : Fin n) :
    ((kzVec n i : singleParityCheckCode ℚ (Fin (n + 1))) : Fin (n + 1) → ℚ) =
      Pi.single 0 1 - Pi.single i.succ 1 := by
  funext j; change ((kzInt n i).1 j : ℚ) = _
  simp only [kzInt, Pi.sub_apply, Pi.single_apply]; split_ifs <;> norm_num

private theorem linearIndependent_kzVec (n : ℕ) : LinearIndependent ℤ (kzVec n) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  have hcoord : (((∑ i : Fin n, c i • kzVec n i : zeroSumLattice n) :
      singleParityCheckCode ℚ (Fin (n + 1))) : Fin (n + 1) → ℚ) k.succ = 0 := by rw [hc]; rfl
  rw [coe_sum_zsmul_zeroSum] at hcoord
  have hsum : ∑ i : Fin n, (c i : ℚ) * ((kzVec n i :
      singleParityCheckCode ℚ (Fin (n + 1))) : Fin (n + 1) → ℚ) k.succ = -(c k : ℚ) := by
    rw [Finset.sum_eq_single k (fun i _ hi ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    · simp [coe_kzVec, Fin.succ_ne_zero k]
    · simp [coe_kzVec, Fin.succ_ne_zero k, Fin.succ_inj, hi.symm]
  exact Int.cast_injective (α := ℚ) (neg_eq_zero.mp (hsum.symm.trans hcoord))

/-- The Korkine–Zolotareff `ℤ`-basis `e_i = ε_0 - ε_{i+1}` of
`TauCeti.IntegralLattice.zeroSumLattice n`. -/
noncomputable def korkineZolotareffBasis (n : ℕ) :
    Module.Basis (Fin n) ℤ (zeroSumLattice n) :=
  Module.Basis.mk (linearIndependent_kzVec n) fun x _ ↦ by
    set z := zeroSumIntInv n x
    have hsum : ∑ j : Fin (n + 1), (z : Fin (n + 1) → ℤ) j = 0 :=
      (mem_singleParityCheckCode ℤ (Fin (n + 1))).mp z.2
    have hz0 : (z : Fin (n + 1) → ℤ) 0 = -∑ i : Fin n, (z : Fin (n + 1) → ℤ) i.succ := by
      rw [Fin.sum_univ_succ] at hsum; omega
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ -(z : Fin (n + 1) → ℤ) i.succ, ?_⟩
    conv_rhs => rw [← zeroSumIntMap_zeroSumIntInv x]
    change ∑ i : Fin n, (-(z : Fin (n + 1) → ℤ) i.succ) • zeroSumIntMap n (kzInt n i) =
      zeroSumIntMap n z
    rw [← zeroSumIntMap_sum_zsmul]; congr 1; ext j
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    induction j using Fin.cases with
    | zero =>
      have h0 : ∀ i : Fin n, (kzInt n i : Fin (n + 1) → ℤ) 0 = 1 :=
        fun i ↦ by simp [kzInt, (Fin.succ_ne_zero i).symm]
      simp [h0, hz0, Finset.sum_neg_distrib]
    | succ k =>
      have hk : ∀ i : Fin n, (kzInt n i : Fin (n + 1) → ℤ) k.succ = if i = k then -1 else 0 :=
        fun i ↦ by
          by_cases hik : i = k
          · subst hik; simp [kzInt, Fin.succ_ne_zero i]
          · simp [kzInt, Fin.succ_ne_zero k, Fin.succ_inj, hik]
      simp only [hk]
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp

/-- Coordinate formula for the Korkine–Zolotareff basis in `Fin (n + 1) → ℚ`. -/
@[simp]
theorem coe_korkineZolotareffBasis (n : ℕ) (i : Fin n) :
    ((korkineZolotareffBasis n i : singleParityCheckCode ℚ (Fin (n + 1))) :
      Fin (n + 1) → ℚ) = Pi.single 0 1 - Pi.single i.succ 1 := by
  simp [korkineZolotareffBasis, coe_kzVec]

private theorem exists_single_sub_single_of_mem_vectorsOfNorm_two {n : ℕ}
    {x : zeroSumLattice n} (hx : x ∈ (zeroSumLattice n).vectorsOfNorm 2) :
    ∃ p q : Fin (n + 1), p ≠ q ∧
      ((x : singleParityCheckCode ℚ (Fin (n + 1))) : Fin (n + 1) → ℚ) =
        Pi.single p 1 - Pi.single q 1 := by
  choose z hz using (mem_zeroSumLattice_carrier_iff n x.1).mp x.2
  have hsumz : ∑ i : Fin (n + 1), z i = 0 := by
    have hq := (mem_singleParityCheckCode ℚ (Fin (n + 1))).mp x.1.2
    exact_mod_cast (by simpa only [hz] using hq : ∑ i : Fin (n + 1), (z i : ℚ) = 0)
  have hsqz : ∑ i : Fin (n + 1), z i ^ 2 = 2 := by
    rw [mem_vectorsOfNorm, norm_apply, zeroSumLattice_form, zeroSumForm_apply, dotProduct] at hx
    exact_mod_cast (by simpa only [hz, sq] using hx : ∑ i : Fin (n + 1), (z i : ℚ) ^ 2 = 2)
  have hmem : ∀ i : Fin (n + 1), z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i ↦ by
    have hle : z i ^ 2 ≤ 2 :=
      hsqz ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
    have hlo : -1 ≤ z i := by by_contra h; nlinarith
    have hhi : z i ≤ 1 := by by_contra h; nlinarith
    omega
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ z i ≠ 0
  have hcard : S.card = 2 := by
    have hsum_card : (S.card : ℤ) = ∑ i : Fin (n + 1), z i ^ 2 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by rcases hmem i with h | h | h <;> simp [h]
    omega
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard
  have hzero : ∀ j : Fin (n + 1), j ≠ a → j ≠ b → z j = 0 := fun j hja hjb ↦ by
    by_contra hj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hSab] at hjS; simp [hja, hjb] at hjS
  have haS : a ∈ S := by rw [hSab]; exact Finset.mem_insert_self a {b}
  have ha_ne : z a ≠ 0 := (Finset.mem_filter.mp haS).2
  have hsum_ab : z a + z b = 0 := by
    have hsplit : ∑ i : Fin (n + 1), z i = ∑ i ∈ S, z i :=
      (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)).symm
    rwa [hsplit, hSab, Finset.sum_pair hab] at hsumz
  obtain ⟨p, q, hpq, hp, hq, hpq0⟩ : ∃ p q : Fin (n + 1),
      p ≠ q ∧ z p = 1 ∧ z q = -1 ∧ (∀ j, j ≠ p → j ≠ q → z j = 0) := by
    rcases hmem a with ha | ha | ha
    · exact ⟨b, a, hab.symm, by omega, ha, fun j hjb hja ↦ hzero j hja hjb⟩
    · exact (ha_ne ha).elim
    · exact ⟨a, b, hab, ha, by omega, hzero⟩
  refine ⟨p, q, hpq, funext fun j ↦ ?_⟩
  rw [hz j, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  by_cases hjp : j = p <;> by_cases hjq : j = q
  · exact absurd (hjp.symm.trans hjq) hpq
  · simp [hjp, hp, hpq]
  · simp [hjq, hq, hpq.symm]
  · simp [hjp, hjq, hpq0 j hjp hjq]

private theorem norm_two_of_single_sub_single {n : ℕ} {x : zeroSumLattice n}
    {p q : Fin (n + 1)} (hpq : p ≠ q)
    (hx : ((x : singleParityCheckCode ℚ (Fin (n + 1))) : Fin (n + 1) → ℚ) =
      Pi.single p 1 - Pi.single q 1) :
    x ∈ (zeroSumLattice n).vectorsOfNorm 2 := by
  rw [mem_vectorsOfNorm, norm_apply, zeroSumLattice_form, zeroSumForm_apply, hx,
    dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_single, dotProduct_single,
    dotProduct_single, dotProduct_single, Pi.single_eq_same, Pi.single_eq_same,
    Pi.single_eq_of_ne hpq, Pi.single_eq_of_ne hpq.symm]
  norm_num

/-- The norm-2 shell of `zeroSumLattice n` equals the `typeASetOfBasis` of the
Korkine–Zolotareff basis. -/
theorem vectorsOfNorm_two_zeroSumLattice_eq (n : ℕ) :
    (zeroSumLattice n).vectorsOfNorm 2 = typeASetOfBasis (korkineZolotareffBasis n) := by
  ext x; constructor
  · intro hx
    obtain ⟨p, q, hpq, hpq_eq⟩ := exists_single_sub_single_of_mem_vectorsOfNorm_two hx
    rw [mem_typeASetOfBasis_iff]
    induction p using Fin.cases with
    | zero =>
      induction q using Fin.cases with
      | zero => exact absurd rfl hpq
      | succ j =>
        exact Or.inl ⟨j, Or.inl (Subtype.ext (Subtype.ext (hpq_eq.trans
          (coe_korkineZolotareffBasis n j).symm)))⟩
    | succ i =>
      induction q using Fin.cases with
      | zero =>
        refine Or.inl ⟨i, Or.inr (Subtype.ext (Subtype.ext ?_))⟩
        simp only [Submodule.coe_neg, coe_korkineZolotareffBasis, hpq_eq, neg_sub]
      | succ j =>
        have hij : i ≠ j := fun h ↦ hpq (congrArg Fin.succ h)
        have heq : x = korkineZolotareffBasis n j - korkineZolotareffBasis n i := by
          apply Subtype.ext; apply Subtype.ext
          simp only [Submodule.coe_sub, coe_korkineZolotareffBasis, hpq_eq]; ring
        rw [heq]; exact (mem_typeASetOfBasis_iff _ _).mp (sub_mem_typeASetOfBasis _ hij.symm)
  · intro hx
    rw [mem_typeASetOfBasis_iff] at hx
    rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
    · exact norm_two_of_single_sub_single (Fin.succ_ne_zero i).symm
        (coe_korkineZolotareffBasis n i)
    · exact norm_two_of_single_sub_single (Fin.succ_ne_zero i) (by
        simp only [Submodule.coe_neg, coe_korkineZolotareffBasis, neg_sub])
    · exact norm_two_of_single_sub_single (fun h ↦ hij.ne' (Fin.succ_injective _ h)) (by
        simp only [Submodule.coe_sub, coe_korkineZolotareffBasis]; ring)
    · exact norm_two_of_single_sub_single (fun h ↦ hij.ne (Fin.succ_injective _ h)) (by
        simp only [Submodule.coe_neg, Submodule.coe_sub, coe_korkineZolotareffBasis]; ring)

/-- The norm-2 shell of `zeroSumLattice n` has cardinality `n * (n + 1)`. -/
theorem ncard_vectorsOfNorm_two_zeroSumLattice (n : ℕ) :
    ((zeroSumLattice n).vectorsOfNorm 2).ncard = n * (n + 1) := by
  rw [vectorsOfNorm_two_zeroSumLattice_eq,
    ncard_typeASetOfBasis (korkineZolotareffBasis n).linearIndependent]

/-- There is no vector of norm `1` in `zeroSumLattice n`. -/
theorem vectorsOfNorm_one_zeroSumLattice (n : ℕ) :
    (zeroSumLattice n).vectorsOfNorm 1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [mem_vectorsOfNorm] at hx
  have h2 := (isPosDef_zeroSumLattice n).two_le_integralNorm (isEven_zeroSumLattice n) hx0
  have h1 : (zeroSumLattice n).integralNorm x = 1 := by
    simpa using ((zeroSumLattice n).mem_vectorsOfNorm_intCast (n := 1)).mp (by simpa using hx)
  omega

/-- For any positive rank `n ≠ 0`, the minimum nonzero norm of `zeroSumLattice n` is `2`. -/
theorem minimum_zeroSumLattice {n : ℕ} (hn : n ≠ 0) :
    (zeroSumLattice n).minimum = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hmem : korkineZolotareffBasis (m + 1) 0 ∈ (zeroSumLattice (m + 1)).vectorsOfNorm 2 := by
    rw [vectorsOfNorm_two_zeroSumLattice_eq]
    exact apply_mem_typeASetOfBasis _ 0
  have hnorm : (zeroSumLattice (m + 1)).integralNorm (korkineZolotareffBasis (m + 1) 0) = 2 := by
    simpa using
      ((zeroSumLattice (m + 1)).mem_vectorsOfNorm_natCast (n := 2)).mp (by simpa using hmem)
  exact (isPosDef_zeroSumLattice (m + 1)).minimum_eq_two (isEven_zeroSumLattice (m + 1)) hnorm

/-- For `n ≠ 0`, the minimal-vector shell
`(zeroSumLattice n).vectorsOfNorm (zeroSumLattice n).minimum` coincides with
`typeASetOfBasis (korkineZolotareffBasis n)`. -/
theorem vectorsOfNorm_minimum_zeroSumLattice_eq {n : ℕ} (hn : n ≠ 0) :
    (zeroSumLattice n).vectorsOfNorm (zeroSumLattice n).minimum =
      typeASetOfBasis (korkineZolotareffBasis n) := by
  rw [minimum_zeroSumLattice hn, Nat.cast_ofNat, vectorsOfNorm_two_zeroSumLattice_eq]

private theorem zeroSum_edge_span_eq_top (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      Fintype.card V = n + 1 →
      ∀ (p q : Fin n → V), (∀ k, p k ≠ q k) →
      ∀ (w : Fin n → singleParityCheckCode ℤ V),
        (∀ k, (w k : V → ℤ) = Pi.single (p k) 1 - Pi.single (q k) 1) →
        LinearIndependent ℤ w →
        Submodule.span ℤ (Set.range w) = ⊤ := by
  induction n with
  | zero =>
    intro V _ _ hcard p q _ w _ _
    rw [eq_top_iff]; intro y _
    obtain ⟨u₀, hu₀⟩ := Fintype.card_eq_one_iff.mp hcard
    have hy0 : y = 0 := by
      ext u; rw [hu₀ u]
      have hsum := (mem_singleParityCheckCode ℤ V).mp y.2
      rwa [Finset.sum_eq_single u₀ (fun v _ hv ↦ absurd (hu₀ v) hv)
        (fun h ↦ absurd (Finset.mem_univ u₀) h)] at hsum
    rw [hy0]; exact Submodule.zero_mem _
  | succ m ih =>
    intro V _ _ hcard p q hpq w hw hli
    let inc : V → Finset (Fin (m + 1)) := fun u ↦ Finset.univ.filter fun k ↦ u = p k ∨ u = q k
    have hdeg_sum : ∑ u : V, (inc u).card = 2 * (m + 1) := by
      simp only [inc, Finset.card_filter]; rw [Finset.sum_comm]
      calc ∑ k : Fin (m + 1), ∑ u : V, (if u = p k ∨ u = q k then 1 else 0)
          = ∑ k : Fin (m + 1), ({p k, q k} : Finset V).card :=
            Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.card_filter]; congr 1; ext u; simp
        _ = ∑ _k : Fin (m + 1), 2 := Finset.sum_congr rfl fun k _ ↦ Finset.card_pair (hpq k)
        _ = 2 * (m + 1) := by simp [mul_comm]
    have hex_u0 : ∃ u₀ : V, (inc u₀).card < 2 := by
      by_contra h; push Not at h
      have hle : ∑ _u : V, 2 ≤ ∑ u : V, (inc u).card := Finset.sum_le_sum fun u _ ↦ h u
      rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, hdeg_sum] at hle; omega
    obtain ⟨u₀, hu₀⟩ := hex_u0
    interval_cases hdeg : (inc u₀).card
    · exfalso
      have hw0 : ∀ k : Fin (m + 1), (w k : V → ℤ) u₀ = 0 := fun k ↦ by
        have hmem : k ∉ inc u₀ := by rw [Finset.card_eq_zero.mp hdeg]; simp
        simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hmem
        rw [hw k, Pi.sub_apply, Pi.single_eq_of_ne hmem.1, Pi.single_eq_of_ne hmem.2, sub_zero]
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u₁, hu₁⟩ := exists_ne u₀
      let U' := {u : V // u ≠ u₀ ∧ u ≠ u₁}
      have hcardU' : Fintype.card U' = m := by
        have hsub : (Finset.univ.filter fun u : V ↦ u ≠ u₀ ∧ u ≠ u₁) =
            Finset.univ \ ({u₀, u₁} : Finset V) := by ext u; simp [Finset.mem_sdiff, not_or]
        rw [Fintype.card_subtype, hsub, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Finset.card_pair hu₁.symm, hcard]; omega
      let res : singleParityCheckCode ℤ V →ₗ[ℤ] (U' → ℤ) :=
        { toFun := fun y u ↦ (y : V → ℤ) u.1,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hres_li : LinearIndependent ℤ (res ∘ w) := by
        refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
        let z : singleParityCheckCode ℤ V := ∑ k : Fin (m + 1), c k • w k
        have hzU' : ∀ u : V, u ≠ u₀ → u ≠ u₁ → (z : V → ℤ) u = 0 := fun u hu0 hu1 ↦ by
          simpa [res, z, Finset.sum_apply] using congrFun hc ⟨u, hu0, hu1⟩
        have hzu0 : (z : V → ℤ) u₀ = 0 := by simp [z, Finset.sum_apply, hw0]
        have hzu1 : (z : V → ℤ) u₁ = 0 := by
          have hsumz := (mem_singleParityCheckCode ℤ V).mp z.2
          rw [Finset.sum_eq_single u₁ (fun u _ hu ↦ by
            by_cases hu0 : u = u₀; · subst hu0; exact hzu0
            · exact hzU' u hu0 hu) (fun h ↦ absurd (Finset.mem_univ u₁) h)] at hsumz
          exact hsumz
        have hz0 : z = 0 := by
          ext u
          by_cases hu0 : u = u₀; · subst hu0; exact hzu0
          · by_cases hu1 : u = u₁; · subst hu1; exact hzu1
            · exact hzU' u hu0 hu1
        exact Fintype.linearIndependent_iff.mp hli c hz0
      have hle := (Pi.basisFun ℤ U').card_le_card_of_linearIndependent hres_li
      rw [Fintype.card_fin, hcardU'] at hle; omega
    · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hdeg
      have hinc_iff : ∀ k : Fin (m + 1), (u₀ = p k ∨ u₀ = q k) ↔ k = k₀ := fun k ↦ by
        have h1 : k ∈ inc u₀ ↔ k ∈ ({k₀} : Finset (Fin (m + 1))) := by rw [hk₀]
        simpa [inc] using h1
      have hw_ne : ∀ k : Fin (m + 1), k ≠ k₀ → (w k : V → ℤ) u₀ = 0 := fun k hkk0 ↦ by
        have hnot := not_or.mp fun h ↦ hkk0 ((hinc_iff k).mp h)
        rw [hw k, Pi.sub_apply, Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, sub_zero]
      let s : ℤ := (w k₀ : V → ℤ) u₀
      have hs_sq : s * s = 1 := by
        rcases (hinc_iff k₀).mpr rfl with h | h
        · have hs : s = 1 := by
            dsimp only [s]
            rw [hw k₀, Pi.sub_apply, h, Pi.single_eq_same, Pi.single_eq_of_ne (hpq k₀), sub_zero]
          rw [hs]; norm_num
        · have hs : s = -1 := by
            dsimp only [s]
            rw [hw k₀, Pi.sub_apply, h, Pi.single_eq_same,
              Pi.single_eq_of_ne (hpq k₀).symm, zero_sub]
          rw [hs]; norm_num
      let V' := {u : V // u ≠ u₀}
      have hcardV' : Fintype.card V' = m + 1 := by
        have hsub : (Finset.univ.filter fun u : V ↦ u ≠ u₀) = Finset.univ.erase u₀ := by
          ext u; simp [Finset.mem_erase]
        rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_univ u₀),
          Finset.card_univ, hcard]; omega
      let mkV' (y : singleParityCheckCode ℤ V) (hy : (y : V → ℤ) u₀ = 0) :
          singleParityCheckCode ℤ V' :=
        ⟨fun u ↦ (y : V → ℤ) u.1, by
          rw [mem_singleParityCheckCode]
          have hsum := (mem_singleParityCheckCode ℤ V).mp y.2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀), hy, zero_add] at hsum
          rw [← hsum]; symm
          exact Finset.sum_subtype (Finset.univ.erase u₀) (fun _ ↦ by simp [Finset.mem_erase])
            (fun u ↦ (y : V → ℤ) u)⟩
      let p' : Fin m → V' := fun k' ↦ ⟨p (k₀.succAbove k'), fun h ↦
        (Fin.succAbove_ne k₀ k') ((hinc_iff _).mp (Or.inl h.symm))⟩
      let q' : Fin m → V' := fun k' ↦ ⟨q (k₀.succAbove k'), fun h ↦
        (Fin.succAbove_ne k₀ k') ((hinc_iff _).mp (Or.inr h.symm))⟩
      let w' : Fin m → singleParityCheckCode ℤ V' :=
        fun k' ↦ mkV' (w (k₀.succAbove k')) (hw_ne _ (Fin.succAbove_ne k₀ k'))
      have hw' : ∀ k', (w' k' : V' → ℤ) = Pi.single (p' k') 1 - Pi.single (q' k') 1 := fun k' ↦ by
        ext ⟨u, hu⟩; dsimp only [w', mkV', p', q', V']
        rw [hw (k₀.succAbove k'), Pi.sub_apply, Pi.sub_apply, Pi.single_apply, Pi.single_apply,
          Pi.single_apply, Pi.single_apply]
        simp only [Subtype.mk.injEq]
      have hw'_li : LinearIndependent ℤ w' := by
        refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
        have hsum_V : ∑ k' : Fin m, c k' • w (k₀.succAbove k') = 0 := by
          ext u; by_cases hu : u = u₀
          · subst hu; simp [Finset.sum_apply, hw_ne _ (Fin.succAbove_ne k₀ _)]
          · simpa [w', mkV', Finset.sum_apply] using
              congrFun (congrArg (fun a : singleParityCheckCode ℤ V' ↦ (a : V' → ℤ)) hc) ⟨u, hu⟩
        exact Fintype.linearIndependent_iff.mp
          (hli.comp k₀.succAbove (Fin.succAbove_right_injective)) c hsum_V
      have hspan' := ih V' hcardV' p' q'
        (fun k' h ↦ hpq (k₀.succAbove k') (congrArg Subtype.val h)) w' hw' hw'_li
      rw [eq_top_iff]; intro y _
      let a : ℤ := s * (y : V → ℤ) u₀
      let y' : singleParityCheckCode ℤ V := y - a • w k₀
      have hy'u0 : (y' : V → ℤ) u₀ = 0 := by
        change (y : V → ℤ) u₀ - s * (y : V → ℤ) u₀ * s = 0
        calc (y : V → ℤ) u₀ - s * (y : V → ℤ) u₀ * s
            = (y : V → ℤ) u₀ * (1 - s * s) := by ring
          _ = 0 := by rw [hs_sq, sub_self, mul_zero]
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
        (hspan' ▸ Submodule.mem_top : mkV' y' hy'u0 ∈ Submodule.span ℤ (Set.range w'))
      have hy'_eq : y' = ∑ k' : Fin m, d k' • w (k₀.succAbove k') := by
        ext u; by_cases hu : u = u₀
        · subst hu; rw [hy'u0]; simp [Finset.sum_apply, hw_ne _ (Fin.succAbove_ne k₀ _)]
        · simpa [mkV', w', Finset.sum_apply] using
            (congrFun (congrArg (fun a : singleParityCheckCode ℤ V' ↦ (a : V' → ℤ)) hd)
              ⟨u, hu⟩).symm
      rw [show y = a • w k₀ + ∑ k' : Fin m, d k' • w (k₀.succAbove k') by
        rw [← hy'_eq]; simp [y']]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k₀)))
        (Submodule.sum_mem _ fun k' _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

/-- Any `n` `ℤ`-linearly independent norm-2 vectors in `zeroSumLattice n` span the whole
lattice over `ℤ`. -/
theorem zeroSumLattice_span_eq_top_of_linearIndependent {n : ℕ}
    (v : Fin n → zeroSumLattice n) (hv : ∀ i, v i ∈ (zeroSumLattice n).vectorsOfNorm 2)
    (hli : LinearIndependent ℤ v) :
    Submodule.span ℤ (Set.range v) = ⊤ := by
  choose p q hpq hv_eq using
    fun k ↦ exists_single_sub_single_of_mem_vectorsOfNorm_two (hv k)
  let w : Fin n → singleParityCheckCode ℤ (Fin (n + 1)) := fun k ↦
    ⟨Pi.single (p k) 1 - Pi.single (q k) 1, by
      rw [mem_singleParityCheckCode]; simp [Finset.sum_sub_distrib]⟩
  have hw : ∀ k, (w k : Fin (n + 1) → ℤ) = Pi.single (p k) 1 - Pi.single (q k) 1 := fun _ ↦ rfl
  have hequiv_w : ∀ k, zeroSumIntMap n (w k) = v k := fun k ↦ by
    apply Subtype.ext; apply Subtype.ext; funext j
    change ((w k).1 j : ℚ) = _
    rw [hv_eq k, hw k, Pi.sub_apply, Pi.sub_apply, Pi.single_apply,
      Pi.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have hw_li : LinearIndependent ℤ w := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hvc : ∑ k : Fin n, c k • v k = 0 := by
      simp_rw [← hequiv_w, ← zeroSumIntMap_sum_zsmul, hc]
      apply Subtype.ext; apply Subtype.ext; funext j; rfl
    exact Fintype.linearIndependent_iff.mp hli c hvc
  have hspan_w := zeroSum_edge_span_eq_top n (Fin (n + 1)) (Fintype.card_fin (n + 1)) p q hpq w
    hw hw_li
  rw [eq_top_iff]; intro x _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (hspan_w ▸ Submodule.mem_top : zeroSumIntInv n x ∈ Submodule.span ℤ (Set.range w))
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨c, ?_⟩
  simp_rw [← hequiv_w, ← zeroSumIntMap_sum_zsmul, hc, zeroSumIntMap_zeroSumIntInv]

/-- Joint non-vacuity: for every `n : ℕ`, `zeroSumLattice n` and its norm-2 shell satisfy all
hypotheses of the combinatorial characterization theorem. -/
theorem zeroSumLattice_satisfies_typeAHypotheses (n : ℕ) :
    Module.finrank ℤ (zeroSumLattice n) = n ∧
      (0 : zeroSumLattice n) ∉ (zeroSumLattice n).vectorsOfNorm 2 ∧
      (∀ x ∈ (zeroSumLattice n).vectorsOfNorm 2, -x ∈ (zeroSumLattice n).vectorsOfNorm 2) ∧
      Module.finrank ℤ (Submodule.span ℤ ((zeroSumLattice n).vectorsOfNorm 2)) = n ∧
      n * (n + 1) ≤ ((zeroSumLattice n).vectorsOfNorm 2).ncard ∧
      (∀ v : Fin n → zeroSumLattice n,
        (∀ i, v i ∈ (zeroSumLattice n).vectorsOfNorm 2) →
        LinearIndependent ℤ v → Submodule.span ℤ (Set.range v) = ⊤) := by
  have hrank : Module.finrank ℤ (zeroSumLattice n) = n := by
    rw [Module.finrank_eq_card_basis (korkineZolotareffBasis n), Fintype.card_fin]
  refine ⟨hrank, ?_, fun x hx ↦ (neg_mem_vectorsOfNorm_iff x).mpr hx, ?_, ?_, ?_⟩
  · rw [vectorsOfNorm_two_zeroSumLattice_eq]
    exact zero_notMem_typeASetOfBasis (korkineZolotareffBasis n).linearIndependent
  · have htop : Submodule.span ℤ ((zeroSumLattice n).vectorsOfNorm 2) = ⊤ := by
      rw [eq_top_iff]; intro x _
      rw [← (korkineZolotareffBasis n).sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [vectorsOfNorm_two_zeroSumLattice_eq]; exact apply_mem_typeASetOfBasis _ i
    rw [htop, finrank_top, hrank]
  · rw [ncard_vectorsOfNorm_two_zeroSumLattice]
  · exact fun v hv hli ↦ zeroSumLattice_span_eq_top_of_linearIndependent v hv hli

end ZeroSumModel

section Section3_1_HalfSystemProjection

private theorem isHalfSystem_posHalf {M : Type*} [AddCommGroup M] {n : ℕ}
    (B : Module.Basis (Fin n) ℤ M) :
    IsHalfSystem (typeASetOfBasis B)
      (Set.range B ∪ {x | ∃ i j : Fin n, i < j ∧ x = B i - B j}) := by
  let H : Set M := Set.range B ∪ {x | ∃ i j : Fin n, i < j ∧ x = B i - B j}
  rw [isHalfSystem_def]
  refine ⟨?_, ?_, ?_⟩
  · rintro x (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact apply_mem_typeASetOfBasis B i
    · exact sub_mem_typeASetOfBasis B hij.ne
  · intro x hx
    rw [mem_typeASetOfBasis_iff] at hx
    rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (by rw [neg_neg]; exact Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, j, hij, rfl⟩)
    · exact Or.inr (by rw [neg_neg]; exact Or.inr ⟨i, j, hij, rfl⟩)
  · intro x hx hnx
    have hsum : ∀ y ∈ H, ∑ k : Fin n, B.repr y k = 0 ∨ ∑ k : Fin n, B.repr y k = 1 := by
      rintro y (⟨i, rfl⟩ | ⟨i, j, _, rfl⟩) <;> [exact Or.inr (by simp); exact Or.inl (by simp)]
    rcases hx with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · have hs : ∑ k : Fin n, B.repr (-B i) k = -1 := by simp
      rcases hsum (-B i) hnx with h | h <;> omega
    · rcases hnx with ⟨i', hi'⟩ | ⟨i', j', hi'j', hne⟩
      · have hs : ∑ k : Fin n, B.repr (-(B i - B j)) k = 0 := by simp
        have hs' : ∑ k : Fin n, B.repr (B i') k = 1 := by simp
        rw [hi', hs] at hs'; omega
      · have hci := congrArg (fun m ↦ B.repr m i) hne
        have hci' := congrArg (fun m ↦ B.repr m i') hne
        simp only [map_neg, map_sub, Finsupp.coe_neg, Finsupp.coe_sub, Pi.neg_apply,
          Pi.sub_apply, Module.Basis.repr_self_apply] at hci hci'
        have hlt : i' ≤ i := by
          by_contra h; push Not at h; simp [hij.ne', h.ne', (h.trans hi'j').ne'] at hci
        have hlt2 : i ≤ i' := by
          by_contra h; push Not at h; simp [h.ne', (h.trans hij).ne', hi'j'.ne'] at hci'
        obtain rfl : i = i' := le_antisymm hlt2 hlt
        simp [hij.ne', hi'j'.ne'] at hci

private theorem posHalf_repr_zero {M : Type*} [AddCommGroup M] {m : ℕ}
    (B : Module.Basis (Fin (m + 1)) ℤ M) :
    ∀ x ∈ (Set.range B ∪ {x | ∃ i j : Fin (m + 1), i < j ∧ x = B i - B j}),
      B.repr x 0 = 0 ∨ B.repr x 0 = 1 := by
  rintro x (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · by_cases hi : i = 0
    · subst hi; simp
    · simp [Ne.symm hi]
  · have hj0 : j ≠ 0 := fun h ↦ by subst h; exact absurd hij (Fin.not_lt_zero _)
    simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, Module.Basis.repr_self_apply]
    by_cases hi : i = 0 <;> simp [hi, hj0]

/-- Counterexample to projecting a half-system directly: on `zeroSumLattice (m + 2)` with the
Korkine–Zolotareff basis, there exists a half-system `H` with `0`-th coordinates in `{0, 1}`
whose projection contains both `tailBasis B 0` and `-tailBasis B 0`, and therefore is not a
half-system of `projectedSet B S`. -/
theorem halfSystem_proj_not_halfSystem (m : ℕ) :
    let M := zeroSumLattice (m + 2)
    let B := korkineZolotareffBasis (m + 2)
    let S := typeASetOfBasis B
    ∃ H : Set M, IsHalfSystem S H ∧
      (∀ x ∈ H, B.repr x 0 = 0 ∨ B.repr x 0 = 1) ∧
      tailBasis B 0 ∈ tailProj B '' (H \ {B 0}) ∧
      -tailBasis B 0 ∈ tailProj B '' (H \ {B 0}) ∧
      ¬ IsHalfSystem (projectedSet B S) (tailProj B '' (H \ {B 0})) := by
  intro M B S
  let H : Set M := Set.range B ∪ {x | ∃ i j : Fin (m + 2), i < j ∧ x = B i - B j}
  have hpos : tailBasis B 0 ∈ tailProj B '' (H \ {B 0}) :=
    ⟨B 1, ⟨Or.inl ⟨1, rfl⟩, fun h ↦ Fin.zero_ne_one (B.injective h.symm)⟩, tailProj_succ B 0⟩
  have hneg : -tailBasis B 0 ∈ tailProj B '' (H \ {B 0}) :=
    ⟨B 0 - B 1, ⟨Or.inr ⟨0, 1, Fin.zero_lt_one, rfl⟩,
      fun h ↦ B.linearIndependent.ne_zero 1 (sub_eq_self.mp h)⟩,
      by rw [map_sub, tailProj_zero, zero_sub]; exact congrArg Neg.neg (tailProj_succ B 0)⟩
  refine ⟨H, isHalfSystem_posHalf B, posHalf_repr_zero B, hpos, hneg, fun hhs ↦ ?_⟩
  rw [isHalfSystem_def] at hhs; exact hhs.2.2 (tailBasis B 0) hpos hneg

section ProjectedSetProperties

variable {M : Type*} [AddCommGroup M]

/-- Zero does not belong to `projectedSet B S`. -/
theorem zero_notMem_projectedSet {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (S : Set M) :
    (0 : submodTail B) ∉ projectedSet B S := by
  intro h; rw [mem_projectedSet_iff] at h; exact h.1 rfl

/-- If `S` is symmetric, then `projectedSet B S` is symmetric. -/
theorem neg_mem_projectedSet {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (hneg : ∀ x ∈ S, -x ∈ S) {x : submodTail B} (hx : x ∈ projectedSet B S) :
    -x ∈ projectedSet B S := by
  rw [mem_projectedSet_iff] at hx ⊢
  refine ⟨neg_ne_zero.mpr hx.1, ?_⟩
  rcases hx.2 with hxS | hxS | hxS
  · exact Or.inl (hneg _ hxS)
  · exact Or.inr (Or.inr (by
      simpa only [show -((x : M) + B 0) = (-x : submodTail B) - B 0 by
        rw [Submodule.coe_neg]; abel] using hneg _ hxS))
  · exact Or.inr (Or.inl (by
      simpa only [show -((x : M) - B 0) = (-x : submodTail B) + B 0 by
        rw [Submodule.coe_neg]; abel] using hneg _ hxS))

/-- Every `m` `ℤ`-linearly independent vectors in `projectedSet B S` span `submodTail B`
whenever `S` satisfies the generating property and contains `B 0`. -/
theorem span_projectedSet_eq_top_of_linearIndependent {m : ℕ}
    (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M} (hB0 : B 0 ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {u : Fin m → submodTail B} (hu : ∀ i, u i ∈ projectedSet B S)
    (hli : LinearIndependent ℤ u) :
    Submodule.span ℤ (Set.range u) = ⊤ := by
  have hex : ∀ i : Fin m, ∃ c : ℤ, (u i : M) + c • B 0 ∈ S := fun i ↦ by
    rcases (mem_projectedSet_iff B S (u i)).mp (hu i) with ⟨_, h | h | h⟩
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa [sub_eq_add_neg] using h⟩
  choose c hc using hex
  let v : Fin (m + 1) → M := Fin.cases (B 0) (fun i ↦ (u i : M) + c i • B 0)
  have hvS : ∀ j : Fin (m + 1), v j ∈ S := Fin.cases hB0 hc
  have hv_li : LinearIndependent ℤ v := Fintype.linearIndependent_iff.mpr fun a ha ↦ by
    have hproj : ∑ i : Fin m, a i.succ • u i = 0 := by
      have hp := congrArg (tailProj B) ha
      rw [map_zero, map_sum, Fin.sum_univ_succ] at hp
      simpa [v, tailProj_zero, tailProj_coe_submodTail] using hp
    have hasucc : ∀ i : Fin m, a i.succ = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i ↦ a i.succ) hproj
    rw [Fin.sum_univ_succ] at ha
    have ha0 : a 0 = 0 := by
      simpa using congrArg (fun z ↦ B.repr z 0) (by simpa [v, hasucc] using ha : a 0 • B 0 = 0)
    exact Fin.cases ha0 hasucc
  have hv_span := hgen v hvS hv_li
  rw [eq_top_iff]; intro x _
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (hv_span ▸ Submodule.mem_top : (x : M) ∈ Submodule.span ℤ (Set.range v))
  rw [Submodule.mem_span_range_iff_exists_fun]; refine ⟨fun i ↦ b i.succ, ?_⟩
  have hp := congrArg (tailProj B) hb
  rw [map_sum, Fin.sum_univ_succ, tailProj_coe_submodTail] at hp
  simpa [v, tailProj_zero, tailProj_coe_submodTail] using hp

/-- If every `B i.succ` lies in `S`, then `projectedSet B S` spans `submodTail B` and has
`ℤ`-finrank `m`. -/
theorem finrank_span_projectedSet {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (hBsucc : ∀ i : Fin m, B i.succ ∈ S) :
    Module.finrank ℤ (Submodule.span ℤ (projectedSet B S)) = m := by
  let _ := instFreeSubmodTail B
  let _ := instFiniteSubmodTail B
  have htop : Submodule.span ℤ (projectedSet B S) = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [← (tailBasis B).sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [mem_projectedSet_iff]
    exact ⟨(tailBasis B).linearIndependent.ne_zero i,
      Or.inl (by simpa [coe_tailBasis] using hBsucc i)⟩
  rw [htop, finrank_top, finrank_submodTail]

/-- If `S` is symmetric, then `projectedSet B S` admits a half-system. -/
theorem exists_isHalfSystem_projectedSet {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M)
    {S : Set M} (hneg : ∀ x ∈ S, -x ∈ S) :
    ∃ H' : Set (submodTail B), IsHalfSystem (projectedSet B S) H' :=
  exists_isHalfSystem (zero_notMem_projectedSet B S) (fun _ hx ↦ neg_mem_projectedSet B hneg hx)
    (fun _ hx ↦ @ne_neg_of_ne_zero (submodTail B) _ (instFreeSubmodTail B) _ hx)

end ProjectedSetProperties

end Section3_1_HalfSystemProjection

section Section3_2_ShearNonStabilization

variable {M : Type*} [AddCommGroup M]

private noncomputable def shearEquiv {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    (i j : Fin n) (hij : i ≠ j) : M ≃ₗ[ℤ] M :=
  let T : M →ₗ[ℤ] M := B.constr ℤ (fun k ↦ if k = j then B i - B j else B k)
  have hT : ∀ k : Fin n, T (B k) = if k = j then B i - B j else B k := fun k ↦ by
    dsimp only [T]; rw [Module.Basis.constr_basis]
  have hinv : T.comp T = LinearMap.id := by
    apply B.ext; intro k
    rw [LinearMap.comp_apply, LinearMap.id_apply, hT k]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_sub, hT i, hT k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      abel
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), hT k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
  LinearEquiv.ofLinearMap T T hinv hinv

private theorem shearEquiv_apply {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    (i j k : Fin n) (hij : i ≠ j) :
    shearEquiv B i j hij (B k) = if k = j then B i - B j else B k := by
  change B.constr ℤ (fun k ↦ if k = j then B i - B j else B k) (B k) = _
  rw [Module.Basis.constr_basis]

private theorem shearEquiv_symm_eq {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    (i j : Fin n) (hij : i ≠ j) : (shearEquiv B i j hij).symm = shearEquiv B i j hij := rfl

/-- The shear basis `p_{i,j}(B)` mapping `j ↦ B i - B j` and fixing `B k` for `k ≠ j`. -/
noncomputable def shearBasis {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    (i j : Fin n) (hij : i ≠ j) : Module.Basis (Fin n) ℤ M := B.map (shearEquiv B i j hij)

/-- Evaluation of `shearBasis B i j hij` at `j`. -/
@[simp]
theorem shearBasis_apply_self {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    (i j : Fin n) (hij : i ≠ j) : shearBasis B i j hij j = B i - B j := by
  rw [shearBasis, Module.Basis.map_apply, shearEquiv_apply]; simp

/-- Evaluation of `shearBasis B i j hij` at `k ≠ j`. -/
@[simp]
theorem shearBasis_apply_ne {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    {i j k : Fin n} (hij : i ≠ j) (hkj : k ≠ j) : shearBasis B i j hij k = B k := by
  rw [shearBasis, Module.Basis.map_apply, shearEquiv_apply]; simp [hkj]

/-- General evaluation formula for `shearBasis B i j hij`. -/
theorem shearBasis_apply {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    (i j k : Fin n) (hij : i ≠ j) :
    shearBasis B i j hij k = if k = j then B i - B j else B k := by
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

private theorem notMem_typeASetOfBasis_of_three_repr_ne_zero {n : ℕ}
    (B : Module.Basis (Fin n) ℤ M) {x : M} {i j l : Fin n}
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hi : B.repr x i ≠ 0) (hj : B.repr x j ≠ 0) (hl : B.repr x l ≠ 0) :
    x ∉ typeASetOfBasis B := by
  intro hx; rw [mem_typeASetOfBasis_iff] at hx
  have hsupp : ∃ u v : Fin n, ∀ k, B.repr x k ≠ 0 → k = u ∨ k = v := by
    rcases hx with ⟨u, rfl | rfl⟩ | ⟨u, v, _, rfl | rfl⟩
    · exact ⟨u, u, fun k hk ↦ Or.inl (by_contra fun h ↦ hk (by simp [Ne.symm h]))⟩
    · exact ⟨u, u, fun k hk ↦ Or.inl (by_contra fun h ↦ hk (by simp [Ne.symm h]))⟩
    · exact ⟨u, v, fun k hk ↦ by_contra fun h ↦ by
        simp only [not_or] at h; exact hk (by simp [Ne.symm h.1, Ne.symm h.2])⟩
    · exact ⟨u, v, fun k hk ↦ by_contra fun h ↦ by
        simp only [not_or] at h; exact hk (by simp [Ne.symm h.1, Ne.symm h.2])⟩
  obtain ⟨u, v, huv⟩ := hsupp
  rcases huv i hi with rfl | rfl <;> rcases huv j hj with rfl | rfl <;>
    rcases huv l hl with rfl | rfl
  all_goals first | exact hij rfl | exact hli rfl | exact hlj rfl

/-- For pairwise distinct `i, j, l`, `B l - B j` belongs to `typeASetOfBasis B`, has three
nonzero coordinates `(l ↦ 1, i ↦ -1, j ↦ 1)` in `shearBasis B i j hij`, and therefore does not
belong to `typeASetOfBasis (shearBasis B i j hij)`. -/
theorem shearBasis_mem_three_nonzero {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    {i j l : Fin n} (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    B l - B j ∈ typeASetOfBasis B ∧
      (shearBasis B i j hij).repr (B l - B j) l = 1 ∧
      (shearBasis B i j hij).repr (B l - B j) i = -1 ∧
      (shearBasis B i j hij).repr (B l - B j) j = 1 ∧
      B l - B j ∉ typeASetOfBasis (shearBasis B i j hij) ∧
      typeASetOfBasis (shearBasis B i j hij) ≠ typeASetOfBasis B := by
  have hmem : B l - B j ∈ typeASetOfBasis B := sub_mem_typeASetOfBasis B hlj
  have hrepr : ∀ k : Fin n, (shearBasis B i j hij).repr (B l - B j) k =
      B.repr (B l - B i + B j) k := fun k ↦ by
    rw [shearBasis, Module.Basis.map_repr]; dsimp
    rw [shearEquiv_symm_eq, map_sub, shearEquiv_apply B i j l hij, shearEquiv_apply B i j j hij,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlj), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    congr 1; abel_nf
  have hl1 : (shearBasis B i j hij).repr (B l - B j) l = 1 := by rw [hrepr]; simp [hli, hlj]
  have hi1 : (shearBasis B i j hij).repr (B l - B j) i = -1 := by rw [hrepr]; simp [hli.symm, hij]
  have hj1 : (shearBasis B i j hij).repr (B l - B j) j = 1 := by
    rw [hrepr]; simp [hlj.symm, hij.symm]
  have hnot := notMem_typeASetOfBasis_of_three_repr_ne_zero (shearBasis B i j hij) hij hli hlj
    (by rw [hi1]; decide) (by rw [hj1]; decide) (by rw [hl1]; decide)
  exact ⟨hmem, hl1, hi1, hj1, hnot, fun heq ↦ hnot (heq ▸ hmem)⟩

/-- Concrete non-stabilization counterexample on `zeroSumLattice 4` with the
Korkine–Zolotareff basis and indices `i = 1, j = 2, l = 3`. -/
theorem shearBasis_counterexample_zeroSumLattice :
    let B := korkineZolotareffBasis 4
    let B' := shearBasis B 1 2 (by decide)
    B 3 - B 2 ∈ (zeroSumLattice 4).vectorsOfNorm 2 ∧
      B 3 - B 2 ∉ typeASetOfBasis B' ∧
      typeASetOfBasis B' ≠ (zeroSumLattice 4).vectorsOfNorm 2 := by
  intro B B'
  have h := shearBasis_mem_three_nonzero B (i := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide)
  rw [vectorsOfNorm_two_zeroSumLattice_eq]
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Section3_2_ShearNonStabilization

section Section3_3_TwistedBasisAndErrata

variable {M : Type*} [AddCommGroup M]

private noncomputable def twistedEquiv {n : ℕ} (f : Module.Basis (Fin n) ℤ M) (r : ℕ) :
    M ≃ₗ[ℤ] M :=
  let T : M →ₗ[ℤ] M := f.constr ℤ fun k ↦
    if k.val = 0 ∨ k.val < r then f k
    else f ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ - f k
  have hT : ∀ k : Fin n, T (f k) = if k.val = 0 ∨ k.val < r then f k
      else f ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ - f k := fun k ↦ by
    dsimp only [T]; rw [Module.Basis.constr_basis]
  have hinv : T.comp T = LinearMap.id := by
    apply f.ext; intro k
    rw [LinearMap.comp_apply, LinearMap.id_apply, hT k]
    split_ifs with hk
    · rw [hT k, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    · have h0 : ((⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ : Fin n).val = 0 ∨
          (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ : Fin n).val < r) := Or.inl rfl
      rw [map_sub, hT _, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), hT k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      abel
  LinearEquiv.ofLinearMap T T hinv hinv

private theorem twistedEquiv_apply {n : ℕ} (f : Module.Basis (Fin n) ℤ M) (r : ℕ) (k : Fin n) :
    twistedEquiv f r (f k) =
      if k.val = 0 ∨ k.val < r then f k
      else f ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ - f k := by
  change f.constr ℤ (fun k ↦ if k.val = 0 ∨ k.val < r then f k
      else f ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ - f k) (f k) = _
  rw [Module.Basis.constr_basis]

/-- Twisted basis `e` associated with `f` and cut-off `r`: `e k = f k` for `k < r` (and `k = 0`)
and `e k = f 0 - f k` for `r ≤ k` (`k ≠ 0`). -/
noncomputable def twistedBasis {n : ℕ} (f : Module.Basis (Fin n) ℤ M) (r : ℕ) :
    Module.Basis (Fin n) ℤ M := f.map (twistedEquiv f r)

/-- Evaluation of `twistedBasis f r` at `0`. -/
theorem twistedBasis_apply_zero {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    twistedBasis f r 0 = f 0 := by
  rw [twistedBasis, Module.Basis.map_apply, twistedEquiv_apply]; simp

/-- Evaluation of `twistedBasis f r` at indices below the cut-off `r`. -/
theorem twistedBasis_apply_lt {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} {k : Fin (m + 1)} (hk : k.val < r) : twistedBasis f r k = f k := by
  rw [twistedBasis, Module.Basis.map_apply, twistedEquiv_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hk) h)]

/-- Evaluation of `twistedBasis f r` at indices at or above the cut-off `r` (when `1 ≤ r`). -/
theorem twistedBasis_apply_ge {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} (hr : 1 ≤ r) {k : Fin (m + 1)} (hk : r ≤ k.val) :
    twistedBasis f r k = f 0 - f k := by
  have hnot : ¬ (k.val = 0 ∨ k.val < r) := not_or.mpr ⟨by omega, Nat.not_lt.mpr hk⟩
  rw [twistedBasis, Module.Basis.map_apply, twistedEquiv_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]; rfl

/-- Exact table representation of `typeASetOfBasis f` in coordinates of `e = twistedBasis f r`. -/
theorem twistedBasis_typeASet_eq {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} (hr : 1 ≤ r) :
    let e := twistedBasis f r
    typeASetOfBasis f =
      {x | ∃ i : Fin (m + 1), x = e i ∨ x = -e i} ∪
      {x | ∃ i : Fin (m + 1), 0 < i ∧ (x = e 0 - e i ∨ x = -(e 0 - e i))} ∪
      {x | ∃ i j : Fin (m + 1), 0 < i ∧ i < j ∧ (j.val < r ∨ r ≤ i.val) ∧
        (x = e i - e j ∨ x = -(e i - e j))} ∪
      {x | ∃ i j : Fin (m + 1), 0 < i ∧ i.val < r ∧ r ≤ j.val ∧
        (x = e 0 - e i - e j ∨ x = -(e 0 - e i - e j))} := by
  intro e
  have he0 : e 0 = f 0 := twistedBasis_apply_zero f r
  have hf_lt : ∀ {i : Fin (m + 1)}, i.val < r → f i = e i :=
    fun h ↦ (twistedBasis_apply_lt f h).symm
  have hf_ge : ∀ {i : Fin (m + 1)}, r ≤ i.val → f i = e 0 - e i := fun {i} h ↦ by
    rw [he0, show e i = f 0 - f i from twistedBasis_apply_ge f hr h, sub_sub_cancel]
  ext x; constructor
  · intro hx
    rw [mem_typeASetOfBasis_iff] at hx
    rcases hx with ⟨i, hi⟩ | ⟨i, j, hij, hij'⟩
    · by_cases hir : i.val < r
      · rw [hf_lt hir] at hi; exact Or.inl (Or.inl (Or.inl ⟨i, hi⟩))
      · have hi0 : 0 < i := Fin.pos_iff_ne_zero.mpr (fun h ↦ by subst h; simp at hir; omega)
        rw [hf_ge (Nat.le_of_not_lt hir)] at hi; exact Or.inl (Or.inl (Or.inr ⟨i, hi0, hi⟩))
    · by_cases hi0 : i = 0
      · subst hi0; by_cases hjr : j.val < r
        · rw [← he0, hf_lt hjr] at hij'; exact Or.inl (Or.inl (Or.inr ⟨j, hij, hij'⟩))
        · rw [show f 0 - f j = e j from (twistedBasis_apply_ge f hr (Nat.le_of_not_lt hjr)).symm]
            at hij'
          exact Or.inl (Or.inl (Or.inl ⟨j, hij'⟩))
      · have hipos : 0 < i := Fin.pos_iff_ne_zero.mpr hi0
        by_cases hir : i.val < r <;> by_cases hjr : j.val < r
        · rw [hf_lt hir, hf_lt hjr] at hij'
          exact Or.inl (Or.inr ⟨i, j, hipos, hij, Or.inl hjr, hij'⟩)
        · have hsub : f i - f j = -(e 0 - e i - e j) := by
            rw [hf_lt hir, hf_ge (Nat.le_of_not_lt hjr)]; abel
          rw [hsub, neg_neg] at hij'
          exact Or.inr ⟨i, j, hipos, hir, Nat.le_of_not_lt hjr, hij'.symm⟩
        · exact absurd (Nat.lt_trans hij hjr) hir
        · have hsub : f i - f j = -(e i - e j) := by
            rw [hf_ge (Nat.le_of_not_lt hir), hf_ge (Nat.le_of_not_lt hjr)]; abel
          rw [hsub, neg_neg] at hij'
          exact Or.inl (Or.inr ⟨i, j, hipos, hij, Or.inr (Nat.le_of_not_lt hir), hij'.symm⟩)
  · have hpm : ∀ {y : M}, (x = y ∨ x = -y) → y ∈ typeASetOfBasis f → x ∈ typeASetOfBasis f := by
      rintro y (rfl | rfl) hy <;> [exact hy; exact neg_mem_typeASetOfBasis f hy]
    rintro (((⟨i, hi⟩ | ⟨i, hi0, hi⟩) | ⟨i, j, _, hij, hblk, hij'⟩) |
        ⟨i, j, _, hir, hjr, hij'⟩)
    · refine hpm hi ?_
      by_cases hir : i.val < r
      · rw [← hf_lt hir]; exact apply_mem_typeASetOfBasis f i
      · rw [show e i = f 0 - f i from twistedBasis_apply_ge f hr (Nat.le_of_not_lt hir)]
        exact sub_mem_typeASetOfBasis f (fun h ↦ by subst h; simp at hir; omega)
    · refine hpm hi ?_
      by_cases hir : i.val < r
      · rw [he0, ← hf_lt hir]; exact sub_mem_typeASetOfBasis f hi0.ne
      · rw [← hf_ge (Nat.le_of_not_lt hir)]; exact apply_mem_typeASetOfBasis f i
    · refine hpm hij' ?_
      rcases hblk with hjr | hir
      · rw [← hf_lt (Nat.lt_trans hij hjr), ← hf_lt hjr]; exact sub_mem_typeASetOfBasis f hij.ne
      · rw [show e i = f 0 - f i from twistedBasis_apply_ge f hr hir,
          show e j = f 0 - f j from twistedBasis_apply_ge f hr (hir.trans hij.le),
          show (f 0 - f i) - (f 0 - f j) = f j - f i by abel]
        exact sub_mem_typeASetOfBasis f hij.ne'
    · refine hpm hij' ?_
      rw [he0, ← hf_lt hir, show e j = f 0 - f j from twistedBasis_apply_ge f hr hjr,
        show f 0 - f i - (f 0 - f j) = f j - f i by abel]
      exact sub_mem_typeASetOfBasis f (by intro h; have := congrArg Fin.val h; omega)

/-- The block-diagonal submodule root subset `S_1 ⊆ submodTail e`. -/
def twistedSubmodTailSet {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    Set (submodTail e) :=
  {x | ∃ k : Fin m, x = tailBasis e k ∨ x = -tailBasis e k} ∪
    {x | ∃ k l : Fin m, k < l ∧ (l.succ.val < r ∨ r ≤ k.succ.val) ∧
      (x = tailBasis e k - tailBasis e l ∨ x = -(tailBasis e k - tailBasis e l))}

/-- Definitional unfolding of `twistedSubmodTailSet`. -/
theorem twistedSubmodTailSet_def {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    twistedSubmodTailSet e r =
      {x | ∃ k : Fin m, x = tailBasis e k ∨ x = -tailBasis e k} ∪
        {x | ∃ k l : Fin m, k < l ∧ (l.succ.val < r ∨ r ≤ k.succ.val) ∧
          (x = tailBasis e k - tailBasis e l ∨ x = -(tailBasis e k - tailBasis e l))} := by
  rfl

/-- Membership characterization for `twistedSubmodTailSet`. -/
@[simp]
theorem mem_twistedSubmodTailSet_iff {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (r : ℕ) (x : submodTail e) :
    x ∈ twistedSubmodTailSet e r ↔
      (∃ k : Fin m, x = tailBasis e k ∨ x = -tailBasis e k) ∨
        (∃ k l : Fin m, k < l ∧ (l.succ.val < r ∨ r ≤ k.succ.val) ∧
          (x = tailBasis e k - tailBasis e l ∨ x = -(tailBasis e k - tailBasis e l))) := by
  rw [twistedSubmodTailSet_def]; rfl

/-- The cross-block difference set `{±(e_i - e_j)}` contrasting with `twistedProjExtra`. -/
def twistedProjErrataSet {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    Set (submodTail e) :=
  {x | ∃ k l : Fin m, k.succ.val < r ∧ r ≤ l.succ.val ∧
    (x = tailBasis e k - tailBasis e l ∨ x = -(tailBasis e k - tailBasis e l))}

/-- Definitional unfolding of `twistedProjErrataSet`. -/
theorem twistedProjErrataSet_def {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    twistedProjErrataSet e r =
      {x | ∃ k l : Fin m, k.succ.val < r ∧ r ≤ l.succ.val ∧
        (x = tailBasis e k - tailBasis e l ∨ x = -(tailBasis e k - tailBasis e l))} := by
  rfl

/-- Membership characterization for `twistedProjErrataSet`. -/
@[simp]
theorem mem_twistedProjErrataSet_iff {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (r : ℕ) (x : submodTail e) :
    x ∈ twistedProjErrataSet e r ↔
      ∃ k l : Fin m, k.succ.val < r ∧ r ≤ l.succ.val ∧
        (x = tailBasis e k - tailBasis e l ∨ x = -(tailBasis e k - tailBasis e l)) := by
  rw [twistedProjErrataSet_def]; rfl

/-- The corrected cross-block sum set `{±(e_i + e_j)}`. -/
def twistedProjExtra {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    Set (submodTail e) :=
  {x | ∃ k l : Fin m, k.succ.val < r ∧ r ≤ l.succ.val ∧
    (x = tailBasis e k + tailBasis e l ∨ x = -(tailBasis e k + tailBasis e l))}

/-- Definitional unfolding of `twistedProjExtra`. -/
theorem twistedProjExtra_def {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    twistedProjExtra e r =
      {x | ∃ k l : Fin m, k.succ.val < r ∧ r ≤ l.succ.val ∧
        (x = tailBasis e k + tailBasis e l ∨ x = -(tailBasis e k + tailBasis e l))} := by
  rfl

/-- Membership characterization for `twistedProjExtra`. -/
@[simp]
theorem mem_twistedProjExtra_iff {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (r : ℕ) (x : submodTail e) :
    x ∈ twistedProjExtra e r ↔
      ∃ k l : Fin m, k.succ.val < r ∧ r ≤ l.succ.val ∧
        (x = tailBasis e k + tailBasis e l ∨ x = -(tailBasis e k + tailBasis e l)) := by
  rw [twistedProjExtra_def]; rfl

private theorem repr_zero_eq_zero_of_mem_submodTail {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℤ M) (x : submodTail e) : e.repr (x : M) 0 = 0 :=
  (mem_submodTail_iff e _).mp x.2

/-- The intersection of `typeASetOfBasis f` with `submodTail (twistedBasis f r)` is
`twistedSubmodTailSet (twistedBasis f r) r`. -/
theorem twistedBasis_inter_submodTail {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} (hr : 1 ≤ r) :
    {x : submodTail (twistedBasis f r) | (x : M) ∈ typeASetOfBasis f} =
      twistedSubmodTailSet (twistedBasis f r) r := by
  ext x; rw [Set.mem_ofPred_eq, mem_twistedSubmodTailSet_iff]; constructor
  · intro hx
    rw [twistedBasis_typeASet_eq f hr] at hx
    have hx0 := repr_zero_eq_zero_of_mem_submodTail (twistedBasis f r) x
    rcases hx with (((⟨i, hi⟩ | ⟨i, hi0, hi⟩) | ⟨i, j, hipos, hij, hblk, hij'⟩) |
        ⟨i, j, hipos, _, _, hij'⟩)
    · induction i using Fin.cases with
      | zero => rcases hi with h | h <;> (rw [h] at hx0; simp at hx0)
      | succ k =>
        refine Or.inl ⟨k, ?_⟩
        rcases hi with h | h
        · exact Or.inl (Subtype.ext (by rw [h, coe_tailBasis]))
        · exact Or.inr (Subtype.ext (by rw [Submodule.coe_neg, coe_tailBasis, h]))
    · rcases hi with h | h <;> (rw [h] at hx0; simp [hi0.ne'] at hx0)
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hipos.ne'
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr (hipos.trans hij).ne'
      refine Or.inr ⟨k, l, Fin.succ_lt_succ_iff.mp hij, hblk, ?_⟩
      rcases hij' with h | h
      · exact Or.inl (Subtype.ext (by simp [coe_tailBasis, h]))
      · exact Or.inr (Subtype.ext (by simp [coe_tailBasis, h]))
    · have hjpos : (0 : Fin (m + 1)) < j := by omega
      rcases hij' with h | h <;> (rw [h] at hx0; simp [hipos.ne', hjpos.ne'] at hx0)
  · rintro (⟨k, rfl | rfl⟩ | ⟨k, l, hkl, hblk, rfl | rfl⟩) <;> rw [twistedBasis_typeASet_eq f hr]
    · exact Or.inl (Or.inl (Or.inl ⟨k.succ, Or.inl (coe_tailBasis _ k)⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨k.succ, Or.inr (by simp [coe_tailBasis])⟩))
    · exact Or.inl (Or.inr ⟨k.succ, l.succ, Fin.succ_pos k, Fin.succ_lt_succ_iff.mpr hkl,
        hblk, Or.inl (by simp [coe_tailBasis])⟩)
    · exact Or.inl (Or.inr ⟨k.succ, l.succ, Fin.succ_pos k, Fin.succ_lt_succ_iff.mpr hkl,
        hblk, Or.inr (by simp [coe_tailBasis])⟩)

private theorem mem_twisted_add_zero_iff {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} (hr : 1 ≤ r) (x : submodTail (twistedBasis f r)) :
    (x : M) + twistedBasis f r 0 ∈ typeASetOfBasis f ↔
      x = 0 ∨ (∃ k : Fin m, x = -tailBasis (twistedBasis f r) k) ∨
        (∃ k l : Fin m, k.succ.val < r ∧ r ≤ l.succ.val ∧
          x = -(tailBasis (twistedBasis f r) k + tailBasis (twistedBasis f r) l)) := by
  constructor
  · intro hxS
    have hx0 : (twistedBasis f r).repr ((x : M) + twistedBasis f r 0) 0 = 1 := by
      simp [repr_zero_eq_zero_of_mem_submodTail (twistedBasis f r) x]
    rw [twistedBasis_typeASet_eq f hr] at hxS
    rcases hxS with (((⟨i, hi⟩ | ⟨i, hi0, hi⟩) | ⟨i, j, hipos, hij, _, hij'⟩) |
        ⟨i, j, hipos, hir, hjr, hij'⟩)
    · induction i using Fin.cases with
      | zero =>
        rcases hi with h | h
        · exact Or.inl (Subtype.ext (by
            calc (x : M) = ((x : M) + twistedBasis f r 0) - twistedBasis f r 0 := by abel
              _ = twistedBasis f r 0 - twistedBasis f r 0 := by rw [h]
              _ = 0 := by abel))
        · rw [h] at hx0; simp at hx0
      | succ k => rcases hi with h | h <;> (rw [h] at hx0; simp [Fin.succ_ne_zero] at hx0)
    · rcases hi with h | h
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi0.ne'
        refine Or.inr (Or.inl ⟨k, Subtype.ext ?_⟩)
        rw [Submodule.coe_neg, coe_tailBasis]
        calc (x : M) = ((x : M) + twistedBasis f r 0) - twistedBasis f r 0 := by abel
          _ = (twistedBasis f r 0 - twistedBasis f r k.succ) - twistedBasis f r 0 := by rw [h]
          _ = -twistedBasis f r k.succ := by abel
      · rw [h] at hx0; simp [hi0.ne'] at hx0
    · rcases hij' with h | h <;> (rw [h] at hx0; simp [hipos.ne', (hipos.trans hij).ne'] at hx0)
    · have hjpos : (0 : Fin (m + 1)) < j := by omega
      rcases hij' with h | h
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hipos.ne'
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hjpos.ne'
        refine Or.inr (Or.inr ⟨k, l, hir, hjr, Subtype.ext ?_⟩)
        rw [Submodule.coe_neg, Submodule.coe_add, coe_tailBasis, coe_tailBasis]
        calc (x : M) = ((x : M) + twistedBasis f r 0) - twistedBasis f r 0 := by abel
          _ = (twistedBasis f r 0 - twistedBasis f r k.succ - twistedBasis f r l.succ) -
              twistedBasis f r 0 := by rw [h]
          _ = -(twistedBasis f r k.succ + twistedBasis f r l.succ) := by abel
      · rw [h] at hx0; simp [hipos.ne', hjpos.ne'] at hx0
  · rintro (rfl | ⟨k, rfl⟩ | ⟨k, l, hir, hjr, rfl⟩) <;> rw [twistedBasis_typeASet_eq f hr]
    · exact Or.inl (Or.inl (Or.inl ⟨0, Or.inl (by simp)⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨k.succ, Fin.succ_pos k, Or.inl (by
        simp [coe_tailBasis]; abel)⟩))
    · exact Or.inr ⟨k.succ, l.succ, Fin.succ_pos k, hir, hjr, Or.inl (by
        simp [coe_tailBasis]; abel)⟩

/-- Repaired decomposition of `projectedSet (twistedBasis f r) (typeASetOfBasis f)` as the
union of `twistedSubmodTailSet` and `twistedProjExtra`. -/
theorem projectedSet_twistedBasis_eq {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} (hr : 1 ≤ r) :
    projectedSet (twistedBasis f r) (typeASetOfBasis f) =
      twistedSubmodTailSet (twistedBasis f r) r ∪ twistedProjExtra (twistedBasis f r) r := by
  ext x; rw [mem_projectedSet_iff, Set.mem_union, mem_twistedProjExtra_iff]; constructor
  · rintro ⟨hxne, hxS | hxS | hxS⟩
    · left; rw [← twistedBasis_inter_submodTail f hr]; exact hxS
    · rcases (mem_twisted_add_zero_iff f hr x).mp hxS with
        rfl | ⟨k, rfl⟩ | ⟨k, l, hk, hl, rfl⟩
      · exact False.elim (hxne rfl)
      · exact Or.inl ((mem_twistedSubmodTailSet_iff _ _ _).mpr (Or.inl ⟨k, Or.inr rfl⟩))
      · exact Or.inr ⟨k, l, hk, hl, Or.inr rfl⟩
    · have hnx : ((-x : submodTail (twistedBasis f r)) : M) + twistedBasis f r 0 ∈
          typeASetOfBasis f := by
        have h := neg_mem_typeASetOfBasis f hxS
        rwa [show -((x : M) - twistedBasis f r 0) =
          ((-x : submodTail (twistedBasis f r)) : M) + twistedBasis f r 0 by
            rw [Submodule.coe_neg]; abel] at h
      rcases (mem_twisted_add_zero_iff f hr (-x)).mp hnx with
        hx0 | ⟨k, hxk⟩ | ⟨k, l, hk, hl, hxkl⟩
      · exact False.elim (hxne (neg_eq_zero.mp hx0))
      · exact Or.inl ((mem_twistedSubmodTailSet_iff _ _ _).mpr
          (Or.inl ⟨k, Or.inl (neg_inj.mp hxk)⟩))
      · exact Or.inr ⟨k, l, hk, hl, Or.inl (neg_inj.mp hxkl)⟩
  · rintro (hx1 | ⟨k, l, hkr, hrl, rfl | rfl⟩)
    · have hmem : (x : M) ∈ typeASetOfBasis f := by
        rw [← Set.mem_ofPred_eq (p := fun y : submodTail (twistedBasis f r) ↦
          (y : M) ∈ typeASetOfBasis f), twistedBasis_inter_submodTail f hr]
        exact hx1
      refine ⟨fun hx0 ↦ zero_notMem_typeASetOfBasis f.linearIndependent ?_, Or.inl hmem⟩
      simpa [hx0] using hmem
    · refine ⟨fun h0 ↦ ?_, Or.inr (Or.inr ?_)⟩
      · have hc := congrArg (fun z : submodTail (twistedBasis f r) ↦
          (tailBasis (twistedBasis f r)).repr z k) h0
        have hkl : k ≠ l := fun h ↦ by subst h; omega
        simp [hkl.symm] at hc
      · have hnx := (mem_twisted_add_zero_iff f hr (-(tailBasis (twistedBasis f r) k +
          tailBasis (twistedBasis f r) l))).mpr (Or.inr (Or.inr ⟨k, l, hkr, hrl, rfl⟩))
        have h := neg_mem_typeASetOfBasis f hnx
        rwa [Submodule.coe_neg, neg_add_rev, neg_neg, ← sub_eq_neg_add] at h
    · refine ⟨fun h0 ↦ ?_, Or.inr (Or.inl ?_)⟩
      · have hc := congrArg (fun z : submodTail (twistedBasis f r) ↦
          (tailBasis (twistedBasis f r)).repr z k) h0
        have hkl : k ≠ l := fun h ↦ by subst h; omega
        simp [hkl.symm] at hc
      · exact (mem_twisted_add_zero_iff f hr _).mpr (Or.inr (Or.inr ⟨k, l, hkr, hrl, rfl⟩))

/-- `twistedSubmodTailSet e r` and `twistedProjExtra e r` are disjoint. -/
theorem disjoint_twistedSubmodTailSet_twistedProjExtra {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    Disjoint (twistedSubmodTailSet e r) (twistedProjExtra e r) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  have hsum1 : ∑ i : Fin m, (tailBasis e).repr x i = 1 ∨
      ∑ i : Fin m, (tailBasis e).repr x i = -1 ∨
      ∑ i : Fin m, (tailBasis e).repr x i = 0 := by
    rw [mem_twistedSubmodTailSet_iff] at hx1
    rcases hx1 with ⟨k, rfl | rfl⟩ | ⟨k, l, _, _, rfl | rfl⟩ <;> simp
  have hsum2 : ∑ i : Fin m, (tailBasis e).repr x i = 2 ∨
      ∑ i : Fin m, (tailBasis e).repr x i = -2 := by
    rw [mem_twistedProjExtra_iff] at hx2
    rcases hx2 with ⟨k, l, _, _, rfl | rfl⟩ <;> simp [Finset.sum_add_distrib]
  rcases hsum1 with h | h | h <;> rcases hsum2 with h2 | h2 <;> omega

/-- No element of `twistedProjExtra (twistedBasis f r) r` belongs to `typeASetOfBasis f`. -/
theorem twistedProjExtra_notMem {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} (hr : 1 ≤ r) {x : submodTail (twistedBasis f r)}
    (hx : x ∈ twistedProjExtra (twistedBasis f r) r) :
    (x : M) ∉ typeASetOfBasis f := by
  intro hmem
  have hx1 : x ∈ twistedSubmodTailSet (twistedBasis f r) r := by
    rw [← twistedBasis_inter_submodTail f hr]; exact hmem
  exact Set.disjoint_left.mp (disjoint_twistedSubmodTailSet_twistedProjExtra _ r) hx1 hx

/-- The cardinality of `twistedProjExtra e r` is `2 * (r - 1) * (m + 1 - r)`. -/
theorem ncard_twistedProjExtra {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) (r : ℕ) :
    (twistedProjExtra e r).ncard = 2 * (r - 1) * (m + 1 - r) := by
  let A := {k : Fin m // k.succ.val < r}
  let B := {l : Fin m // r ≤ l.succ.val}
  let g : Bool × A × B → submodTail e := fun ⟨b, k, l⟩ ↦
    if b then tailBasis e k.1 + tailBasis e l.1 else -(tailBasis e k.1 + tailBasis e l.1)
  have hrange : Set.range g = twistedProjExtra e r := by
    ext x; rw [mem_twistedProjExtra_iff]; constructor
    · rintro ⟨⟨b, ⟨k, hk⟩, ⟨l, hl⟩⟩, rfl⟩; refine ⟨k, l, hk, hl, ?_⟩; cases b <;> simp [g]
    · rintro ⟨k, l, hk, hl, rfl | rfl⟩
      · exact ⟨(true, ⟨k, hk⟩, ⟨l, hl⟩), rfl⟩
      · exact ⟨(false, ⟨k, hk⟩, ⟨l, hl⟩), rfl⟩
  have hinj : Function.Injective g := by
    rintro ⟨b₁, ⟨k₁, hk₁⟩, ⟨l₁, hl₁⟩⟩ ⟨b₂, ⟨k₂, hk₂⟩, ⟨l₂, hl₂⟩⟩ heq
    have hsum := congrArg (fun z : submodTail e ↦ ∑ i : Fin m, (tailBasis e).repr z i) heq
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp [g, Finset.sum_add_distrib] at hsum ⊢
    subst hb
    have hkl₁ : k₁ ≠ l₁ := fun h ↦ by subst h; omega
    have hk1_ne : (tailBasis e).repr (g (b₁, ⟨k₁, hk₁⟩, ⟨l₁, hl₁⟩)) k₁ ≠ 0 := by
      cases b₁ <;> simp [g, hkl₁]
    have hl1_ne : (tailBasis e).repr (g (b₁, ⟨k₁, hk₁⟩, ⟨l₁, hl₁⟩)) l₁ ≠ 0 := by
      cases b₁ <;> simp [g, hkl₁.symm]
    have hsupp2 : ∀ {i : Fin m}, (tailBasis e).repr (g (b₁, ⟨k₂, hk₂⟩, ⟨l₂, hl₂⟩)) i ≠ 0 →
        i = k₂ ∨ i = l₂ := fun {i} hi ↦ by
      by_contra h; rw [not_or] at h
      cases b₁ <;> simp [g, Ne.symm h.1, Ne.symm h.2] at hi
    rw [heq] at hk1_ne hl1_ne
    have hk_eq : k₁ = k₂ := (hsupp2 hk1_ne).resolve_right (fun h ↦ by subst h; omega)
    have hl_eq : l₁ = l₂ := (hsupp2 hl1_ne).resolve_left (fun h ↦ by subst h; omega)
    subst hk_eq; subst hl_eq; rfl
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  let eA : A ≃ Fin (min m (r - 1)) :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨k.1, lt_min k.isLt (by simp only [Fin.val_succ] at hk; omega)⟩
      invFun := fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩, by
        have := lt_of_lt_of_le i.isLt (min_le_right _ _); simp only [Fin.val_succ]; omega⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eB : B ≃ {l : Fin m // ¬ l.val < r - 1} :=
    { toFun := fun ⟨l, hl⟩ ↦ ⟨l, by simp only [Fin.val_succ] at hl; omega⟩
      invFun := fun ⟨l, hl⟩ ↦ ⟨l, by simp only [Fin.val_succ]; omega⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcardA : Fintype.card A = min m (r - 1) := by rw [Fintype.card_congr eA, Fintype.card_fin]
  have hcardB : Fintype.card B = m - min m (r - 1) := by
    rw [Fintype.card_congr eB, Fintype.card_subtype_compl]
    have hcard_lt : Fintype.card {l : Fin m // l.val < r - 1} = min m (r - 1) := by
      refine (Fintype.card_congr (α := {l : Fin m // l.val < r - 1}) (β := Fin (min m (r - 1)))
        ⟨fun ⟨l, hl⟩ ↦ ⟨l.1, lt_min l.isLt hl⟩,
         fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩,
           lt_of_lt_of_le i.isLt (min_le_right _ _)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_fin _)
    rw [hcard_lt, Fintype.card_fin]
  rw [hcardA, hcardB, mul_assoc]
  rcases r with _ | r'
  · simp
  · by_cases hrm : r' ≤ m
    · simp only [Nat.add_sub_cancel]
      rw [Nat.min_eq_right hrm, show m - r' = m + 1 - (r' + 1) by omega]
    · simp only [Nat.add_sub_cancel]
      rw [Nat.min_eq_left (by omega), Nat.sub_self, show m + 1 - (r' + 1) = 0 by omega]; simp

private theorem projectedSet_twistedBasis_errata_aux (f : Module.Basis (Fin 3) ℤ M) :
    let e := twistedBasis f 2
    tailBasis e 0 - tailBasis e 1 ∈ twistedProjErrataSet e 2 ∧
      tailBasis e 0 - tailBasis e 1 ∉ projectedSet e (typeASetOfBasis f) ∧
      tailBasis e 0 + tailBasis e 1 ∈ projectedSet e (typeASetOfBasis f) ∧
      tailBasis e 0 + tailBasis e 1 ∉ twistedSubmodTailSet e 2 ∪ twistedProjErrataSet e 2 ∧
      projectedSet e (typeASetOfBasis f) ≠
        twistedSubmodTailSet e 2 ∪ twistedProjErrataSet e 2 := by
  intro e
  let x := tailBasis e 0 - tailBasis e 1
  let y := tailBasis e 0 + tailBasis e 1
  let sum2 : submodTail e → ℤ := fun z ↦ (tailBasis e).repr z 0 + (tailBasis e).repr z 1
  have hsum_neg : ∀ z, sum2 (-z) = -sum2 z := fun z ↦ by
    simp only [sum2, map_neg, Finsupp.coe_neg, Pi.neg_apply]; omega
  have hsum_add : ∀ z₁ z₂, sum2 (z₁ + z₂) = sum2 z₁ + sum2 z₂ := fun z₁ z₂ ↦ by
    simp only [sum2, map_add, Finsupp.coe_add, Pi.add_apply]; omega
  have hsum_sub : ∀ z₁ z₂, sum2 (z₁ - z₂) = sum2 z₁ - sum2 z₂ := fun z₁ z₂ ↦ by
    simp only [sum2, map_sub, Finsupp.coe_sub, Pi.sub_apply]; omega
  have hsum_b : ∀ k : Fin 2, sum2 (tailBasis e k) = 1 := fun k ↦ by fin_cases k <;> simp [sum2]
  have hsum_x : sum2 x = 0 := by dsimp only [x]; rw [hsum_sub, hsum_b, hsum_b]; norm_num
  have hsum_y : sum2 y = 2 := by dsimp only [y]; rw [hsum_add, hsum_b, hsum_b]; norm_num
  have hx_err : x ∈ twistedProjErrataSet e 2 := ⟨0, 1, by decide, by decide, Or.inl rfl⟩
  have htail : ∀ z ∈ twistedSubmodTailSet e 2, sum2 z = 1 ∨ sum2 z = -1 := fun z hz ↦ by
    rw [mem_twistedSubmodTailSet_iff] at hz
    rcases hz with ⟨k, rfl | rfl⟩ | ⟨k, l, hkl, hblk, _⟩
    · exact Or.inl (hsum_b k)
    · exact Or.inr (by rw [hsum_neg, hsum_b])
    · fin_cases k <;> fin_cases l <;> simp at hkl hblk
  have hextra : ∀ z ∈ twistedProjExtra e 2, sum2 z = 2 ∨ sum2 z = -2 := fun z hz ↦ by
    rw [mem_twistedProjExtra_iff] at hz
    rcases hz with ⟨k, l, _, _, rfl | rfl⟩
    · exact Or.inl (by rw [hsum_add, hsum_b, hsum_b]; norm_num)
    · exact Or.inr (by rw [hsum_neg, hsum_add, hsum_b, hsum_b]; norm_num)
  have hx_not_proj : x ∉ projectedSet e (typeASetOfBasis f) := by
    rw [projectedSet_twistedBasis_eq f (by decide)]
    rintro (hx1 | hx2)
    · rcases htail x hx1 with h | h <;> rw [hsum_x] at h <;> omega
    · rcases hextra x hx2 with h | h <;> rw [hsum_x] at h <;> omega
  have hy_proj : y ∈ projectedSet e (typeASetOfBasis f) := by
    rw [projectedSet_twistedBasis_eq f (by decide)]
    exact Or.inr ⟨0, 1, by decide, by decide, Or.inl rfl⟩
  have hy_not_err : y ∉ twistedSubmodTailSet e 2 ∪ twistedProjErrataSet e 2 := by
    rintro (hy1 | hy2)
    · rcases htail y hy1 with h | h <;> rw [hsum_y] at h <;> omega
    · rw [mem_twistedProjErrataSet_iff] at hy2
      rcases hy2 with ⟨k, l, _, _, h | h⟩
      · have hs := congrArg sum2 h; rw [hsum_y, hsum_sub, hsum_b, hsum_b] at hs; omega
      · have hs := congrArg sum2 h; rw [hsum_y, hsum_neg, hsum_sub, hsum_b, hsum_b] at hs; omega
  exact ⟨hx_err, hx_not_proj, hy_proj, hy_not_err, fun heq ↦ hy_not_err (heq ▸ hy_proj)⟩

/-- Disproof of the literal `S_2 = {±(e_i - e_j)}` formula on `zeroSumLattice 3` (`n = 3, r = 2`):
`tailBasis e 0 - tailBasis e 1` lies in `twistedProjErrataSet e 2` but not in `projectedSet`,
while `tailBasis e 0 + tailBasis e 1` lies in `projectedSet` but not in
`twistedSubmodTailSet e 2 ∪ twistedProjErrataSet e 2`. -/
theorem projectedSet_twistedBasis_errata_counterexample :
    let f := korkineZolotareffBasis 3
    let e := twistedBasis f 2
    tailBasis e 0 - tailBasis e 1 ∈ twistedProjErrataSet e 2 ∧
      tailBasis e 0 - tailBasis e 1 ∉ projectedSet e (typeASetOfBasis f) ∧
      tailBasis e 0 + tailBasis e 1 ∈ projectedSet e (typeASetOfBasis f) ∧
      tailBasis e 0 + tailBasis e 1 ∉ twistedSubmodTailSet e 2 ∪ twistedProjErrataSet e 2 ∧
      projectedSet e (typeASetOfBasis f) ≠ twistedSubmodTailSet e 2 ∪ twistedProjErrataSet e 2 :=
  projectedSet_twistedBasis_errata_aux (korkineZolotareffBasis 3)

/-- Exact characterization of the `m` twin-system representatives `{ -e_{i+1} }` for the twisted
basis `e = twistedBasis f r` (`1 ≤ r`). -/
theorem twinSet_twistedBasis_eq {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} (hr : 1 ≤ r) :
    twinSet (twistedBasis f r) (typeASetOfBasis f) =
      Set.range (fun k : Fin m ↦ -tailBasis (twistedBasis f r) k) := by
  ext x; rw [mem_twinSet_iff, Set.mem_range]; constructor
  · rintro ⟨hxS, h0xS⟩
    rw [add_comm ((twistedBasis f r) 0)] at h0xS
    rcases (mem_twisted_add_zero_iff f hr x).mp h0xS with
      rfl | ⟨k, rfl⟩ | ⟨k, l, hkr, hrl, rfl⟩
    · exact False.elim (zero_notMem_typeASetOfBasis f.linearIndependent hxS)
    · exact ⟨k, rfl⟩
    · exact False.elim (twistedProjExtra_notMem f hr ⟨k, l, hkr, hrl, Or.inr rfl⟩ hxS)
  · rintro ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Submodule.coe_neg, coe_tailBasis, twistedBasis_typeASet_eq f hr]
      exact Or.inl (Or.inl (Or.inl ⟨k.succ, Or.inr rfl⟩))
    · rw [add_comm ((twistedBasis f r) 0)]
      exact (mem_twisted_add_zero_iff f hr (-tailBasis (twistedBasis f r) k)).mpr
        (Or.inr (Or.inl ⟨k, rfl⟩))

/-- The number of twin pairs for `twistedBasis f r` (`1 ≤ r`) is `m`. -/
theorem ncard_twinSet_twistedBasis {m : ℕ} (f : Module.Basis (Fin (m + 1)) ℤ M)
    {r : ℕ} (hr : 1 ≤ r) :
    (twinSet (twistedBasis f r) (typeASetOfBasis f)).ncard = m := by
  rw [twinSet_twistedBasis_eq f hr, Set.ncard_range_of_injective]
  · simp
  · exact neg_injective.comp (tailBasis (twistedBasis f r)).injective

end Section3_3_TwistedBasisAndErrata

end Papers.arxiv_2307_00512
