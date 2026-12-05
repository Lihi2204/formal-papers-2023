module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, Matteo Vannacci,
   "Commuting and product-zero probability in finite rings", arXiv:2307.12633,
   https://arxiv.org/abs/2307.12633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Commutator.BoundedCentralizer
public import PaperLib.GroupTheory.Commutator.CommutingProbability
public import PaperLib.GroupTheory.SubsetProduct.Eberhard
public import PaperLib.RingTheory.Noncommutative.Commutativity.Probability
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.IdealOperations

import Mathlib.GroupTheory.IndexNormal

/-!
# Commuting Probability in Finite Groups, Lie Rings, and Associative Rings

This module formalizes the commuting-probability results of Pavel Shumyatsky and Matteo Vannacci,
*"Commuting and product-zero probability in finite rings"* (`arXiv:2307.12633v1`, Introduction and
Section 2), together with explicit quantitative bounds and non-abelian witnesses under standard
Lean axioms:

## Main declarations

- **Gustafson's `5 / 8` theorem and boundary counterexample** (Introduction):
  - `gustafson_isMulCommutative_of_five_eighths_lt`: if `5 / 8 < commProb G` for a finite group `G`,
    then `G` is abelian (`IsMulCommutative G`).
  - `dihedralGroup_four_ge_five_eighths_not_isMulCommutative`: `DihedralGroup 4` is non-abelian
    with `5 / 8 ≤ commProb (DihedralGroup 4)`, witnessing the strict inequality `5 / 8 < commProb G`
    needed in Gustafson's theorem.
- **P. M. Neumann's 1989 theorem for finite groups** (Introduction):
  - `pNeumannIndexBound`, `pNeumannCommutatorBound`, `pNeumannBound` (with `_def` API lemmas).
  - `pNeumann_finite_group_explicit` and `pNeumann_finite_group_exists_bound`: any finite group `G`
    with `ε ≤ (commProb G : ℝ)` (`0 < ε`) admits a normal subgroup `T` with `T.index` and
    `Nat.card ↥(_root_.commutator T)` both bounded explicitly in terms of `ε`.
- **Bounded centralizer index in Lie rings** (Section 2, Proposition 2.1):
  - `lieCommutatorBound`, `lieCommutatorBound_def`, `lieCommutatorBound_zero`,
    `lieCommutatorBound_one`, `lieCommutatorBound_mono`.
  - `finite_and_natCard_commutator_top_le_of_forall_index_centralizer_le` and
    `natCard_commutator_top_le_of_forall_index_centralizer_le`: if `(LieRing.centralizer {x}).index`
    is finite and at most `n` for every `x : L`, then `⁅(⊤ : LieIdeal ℤ L), (⊤ : LieIdeal ℤ L)⁆`
    is finite of cardinality at most `lieCommutatorBound n = n ^ (n ^ n + 1)`.
- **Eberhard's symmetric generation lemma** (Section 2, Lemma 2.2):
  - `eberhard_subgroup_closure_eq_pow` and `eberhard_addSubgroup_closure_eq_nsmul`.
- **Main theorem for finite Lie rings** (Section 1 & Section 2, Theorem 1.1):
  - `lieChainBound`, `lieChainBound_def`, `lieCommProbBound`, `lieCommProbBound_def`.
  - `thm_commuting_explicit`, `thm_commuting_exists_bound`, `thm_commuting_exists_bound_ge`:
    any finite Lie ring `L` with commuting probability `ε > 0` contains a Lie ideal `D` whose
    additive index `[L : D]` and derived ideal cardinality `|[D, D]|` are bounded by `f ε`.
- **P. M. Neumann's theorem for finite rings** (Section 1, Corollary 1.2):
  - `cor_commuting_nonUnital_explicit`, `cor_commuting_explicit`, `cor_commuting_exists_bound`.
- **Quantitative converse and non-abelian finite witnesses** (Section 1, Converse remark):
  - `lieRing_commProb_ge_of_ideal_index_and_commutator_le` and
    `ring_commProb_ge_of_lieIdeal_index_and_commutator_le`: lower bounds on `LieRing.commProb L`
    and `_root_.commProb R` from an ideal of bounded index and bounded derived ideal.
  - `matrix_fin_two_zmod_two_commProb_witness`: joint witness on
    `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## Source correspondence

- `main.tex` (`arXiv:2307.12633v1`):
  - Introduction (`main.tex:102-104`, Gustafson's theorem):
    `gustafson_isMulCommutative_of_five_eighths_lt`,
    `dihedralGroup_four_ge_five_eighths_not_isMulCommutative`.
  - Introduction (`main.tex:107-109`, P. M. Neumann's 1989 theorem):
    `pNeumannIndexBound`, `pNeumannCommutatorBound`, `pNeumannBound`,
    `pNeumann_finite_group_explicit`, `pNeumann_finite_group_exists_bound`.
  - Section 2, Proposition 2.1 (`\label{prop:bounded_square_lie}`, `main.tex:147-157`):
    `lieCommutatorBound`, `finite_and_natCard_commutator_top_le_of_forall_index_centralizer_le`,
    `natCard_commutator_top_le_of_forall_index_centralizer_le`.
  - Section 2, Lemma 2.2 (`\label{lem:eberhard}`, `main.tex:161-163`):
    `eberhard_subgroup_closure_eq_pow`, `eberhard_addSubgroup_closure_eq_nsmul`.
  - Section 1 & Section 2, Theorem 1.1 (`\label{thm:commuting}`, `main.tex:120-122`, `166-179`):
    `lieChainBound`, `lieCommProbBound`, `thm_commuting_explicit`, `thm_commuting_exists_bound`,
    `thm_commuting_exists_bound_ge`.
  - Section 1, Corollary 1.2 (`\label{cor:commuting}`, `main.tex:126-128`):
    `cor_commuting_nonUnital_explicit`, `cor_commuting_explicit`, `cor_commuting_exists_bound`.
  - Section 1, Converse remark (`main.tex:139`):
    `lieRing_commProb_ge_of_ideal_index_and_commutator_le`,
    `ring_commProb_ge_of_lieIdeal_index_and_commutator_le`,
    `matrix_fin_two_zmod_two_commProb_witness`.

## Formalization Notes

- `main.tex:103` states Gustafson's theorem with the non-strict inequality `cp(G) >= 5/8`; for
  `DihedralGroup 4`, `commProb (DihedralGroup 4) = 5 / 8 >= 5 / 8` while `DihedralGroup 4` is
  non-abelian (`dihedralGroup_four_ge_five_eighths_not_isMulCommutative`). The sharp hypothesis is
  `5 / 8 < commProb G` (`gustafson_isMulCommutative_of_five_eighths_lt`).
-/

public section

open PaperLib
open scoped commutatorElement IsMulCommutative Nat Pointwise

namespace Papers.arxiv_2307_12633

/-! ### 1. Gustafson's `5 / 8` Theorem and Sharpness Counterexample -/

/-- Gustafson's `5 / 8` theorem (Introduction, `main.tex:102-104`): any finite group `G` whose
commuting probability satisfies `5 / 8 < commProb G` is abelian. -/
theorem gustafson_isMulCommutative_of_five_eighths_lt {G : Type*} [Group G] [Finite G]
    (h : (5 / 8 : ℚ) < commProb G) : IsMulCommutative G :=
  five_eighths_lt_commProb_iff_isMulCommutative.mp h

/-- Sharpness counterexample to the non-strict `cp(G) ≥ 5/8` phrasing in `main.tex:103`:
the dihedral group `DihedralGroup 4` of order `8` has `commProb (DihedralGroup 4) = 5 / 8 ≥ 5 / 8`,
yet is non-abelian. -/
theorem dihedralGroup_four_ge_five_eighths_not_isMulCommutative :
    (5 / 8 : ℚ) ≤ commProb (DihedralGroup 4) ∧ ¬ IsMulCommutative (DihedralGroup 4) := by
  refine ⟨by rw [DihedralGroup.commProb_four], fun hcomm ↦ ?_⟩
  have hlt : (5 / 8 : ℚ) < commProb (DihedralGroup 4) :=
    five_eighths_lt_commProb_iff_isMulCommutative.mpr hcomm
  rw [DihedralGroup.commProb_four] at hlt
  exact lt_irrefl _ hlt

/-! ### 2. P. M. Neumann's 1989 Theorem for Finite Groups -/

/-- Explicit index bound `(⌊2 / ε⌋₊)!` for the normal subgroup in P. M. Neumann's 1989 theorem. -/
@[expose] noncomputable def pNeumannIndexBound (ε : ℝ) : ℕ :=
  (⌊2 / ε⌋₊)!

/-- Definitional unfolding of `pNeumannIndexBound`. -/
theorem pNeumannIndexBound_def (ε : ℝ) : pNeumannIndexBound ε = (⌊2 / ε⌋₊)! := rfl

/-- Explicit derived-subgroup order bound `Group.bNeumannBound (⌊2 / ε⌋₊ ^ (3 * ⌊2 / ε⌋₊))`
in P. M. Neumann's 1989 theorem. -/
@[expose] noncomputable def pNeumannCommutatorBound (ε : ℝ) : ℕ :=
  Group.bNeumannBound (⌊2 / ε⌋₊ ^ (3 * ⌊2 / ε⌋₊))

/-- Definitional unfolding of `pNeumannCommutatorBound`. -/
theorem pNeumannCommutatorBound_def (ε : ℝ) :
    pNeumannCommutatorBound ε = Group.bNeumannBound (⌊2 / ε⌋₊ ^ (3 * ⌊2 / ε⌋₊)) := rfl

/-- Unified explicit `ε`-bound `max (pNeumannIndexBound ε) (pNeumannCommutatorBound ε)` for
P. M. Neumann's 1989 theorem. -/
@[expose] noncomputable def pNeumannBound (ε : ℝ) : ℕ :=
  max (pNeumannIndexBound ε) (pNeumannCommutatorBound ε)

/-- Definitional unfolding of `pNeumannBound`. -/
theorem pNeumannBound_def (ε : ℝ) :
    pNeumannBound ε = max (pNeumannIndexBound ε) (pNeumannCommutatorBound ε) := rfl

private lemma card_commutingPairs_group_eq_sum_card_centralizer
    (G : Type*) [Group G] [Fintype G] :
    Nat.card { p : G × G // Commute p.1 p.2 } =
      ∑ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  have heqv : { p : G × G // Commute p.1 p.2 } ≃ Σ x : G, Subgroup.centralizer ({x} : Set G) :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, Subgroup.mem_centralizer_iff.mpr fun _ hz ↦
        (Set.mem_singleton_iff.mp hz) ▸ p.2⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.1), Subgroup.mem_centralizer_iff.mp q.2.2 q.1 rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_sigma]

private lemma centralizer_singleton_inv (G : Type*) [Group G] (x : G) :
    Subgroup.centralizer ({x⁻¹} : Set G) = Subgroup.centralizer ({x} : Set G) := by
  ext z
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc x * z = x * ((z * x⁻¹) * x) := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = x * ((x⁻¹ * z) * x) := by rw [h]
      _ = (x * x⁻¹) * (z * x) := by rw [mul_assoc, mul_assoc]
      _ = z * x := by rw [mul_inv_cancel, one_mul]
  · calc x⁻¹ * z = x⁻¹ * ((z * x) * x⁻¹) := by rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = x⁻¹ * ((x * z) * x⁻¹) := by rw [h]
      _ = (x⁻¹ * x) * (z * x⁻¹) := by rw [mul_assoc, mul_assoc]
      _ = z * x⁻¹ := by rw [inv_mul_cancel, one_mul]

private lemma centralizer_list_prod_ge {G : Type*} [Group G] (l : List G) :
    (⨅ x ∈ l, Subgroup.centralizer ({x} : Set G)) ≤ Subgroup.centralizer ({l.prod} : Set G) := by
  induction l with
  | nil =>
    intro z _
    rw [List.prod_nil, Subgroup.mem_centralizer_iff]
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact (Commute.one_left z).eq
  | cons a xs ih =>
    intro z hz
    have hza_mem : z ∈ Subgroup.centralizer ({a} : Set G) := by
      have h1 := Subgroup.mem_iInf.mp hz a
      exact Subgroup.mem_iInf.mp h1 List.mem_cons_self
    have hzxs_mem : z ∈ ⨅ x ∈ xs, Subgroup.centralizer ({x} : Set G) := by
      refine Subgroup.mem_iInf.mpr fun x ↦ Subgroup.mem_iInf.mpr fun hx ↦ ?_
      have h1 := Subgroup.mem_iInf.mp hz x
      exact Subgroup.mem_iInf.mp h1 (List.mem_cons_of_mem a hx)
    have hza : Commute a z := Subgroup.mem_centralizer_iff.mp hza_mem a rfl
    have hzxs : Commute xs.prod z := Subgroup.mem_centralizer_iff.mp (ih hzxs_mem) xs.prod rfl
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    rw [List.prod_cons]
    exact (hza.mul_left hzxs).eq

private lemma index_subgroupOf_le_index {G : Type*} [Group G] [Finite G] (K T : Subgroup G) :
    (K.subgroupOf T).index ≤ K.index := by
  let embQuot : (T ⧸ K.subgroupOf T) → (G ⧸ K) :=
    Quotient.lift (fun u : T ↦ (QuotientGroup.mk (u : G) : G ⧸ K)) fun u₁ u₂ hrel ↦ by
      have hmem : u₁⁻¹ * u₂ ∈ K.subgroupOf T := QuotientGroup.eq.mp (Quotient.sound hrel)
      exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp hmem)
  have hemb_inj : Function.Injective embQuot := by
    refine Quotient.ind₂ fun u₁ u₂ h ↦ ?_
    have hmem : u₁⁻¹ * u₂ ∈ K.subgroupOf T :=
      Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp h)
    exact QuotientGroup.eq.mpr hmem
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective embQuot hemb_inj

private lemma mul_card_lt_card_bounded_centralizer {G : Type*} [Group G] [Finite G]
    {ε : ℝ} (hε : 0 < ε) (hcp : ε ≤ (commProb G : ℝ)) :
    (ε / 2) * (Nat.card G : ℝ) <
      (Nat.card ({ x : G | (Subgroup.centralizer ({x} : Set G)).index ≤ ⌊2 / ε⌋₊ } : Set G) :
        ℝ) := by
  classical
  let _ := Fintype.ofFinite G
  let r : ℕ := ⌊2 / ε⌋₊
  let X : Set G := { x : G | (Subgroup.centralizer ({x} : Set G)).index ≤ r }
  have hG_pos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Finite.card_pos
  have hcp_le_one : ε ≤ 1 := hcp.trans (by exact_mod_cast commProb_le_one G)
  have hsum_eq :
      (commProb G : ℝ) * (Nat.card G : ℝ) ^ 2 =
        ∑ x : G, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ) := by
    have hden : ((Nat.card G : ℚ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
    have hq : (commProb G : ℚ) * (Nat.card G : ℚ) ^ 2 =
        ∑ x : G, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℚ) := by
      rw [commProb_def, div_mul_cancel₀ _ hden, card_commutingPairs_group_eq_sum_card_centralizer,
        Nat.cast_sum]
    exact_mod_cast hq
  have hnotX_lt : ∀ x : G, x ∉ X →
      (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ) < (ε / 2) * (Nat.card G : ℝ) := by
    intro x hx
    have hidx_gt : r + 1 ≤ (Subgroup.centralizer ({x} : Set G)).index := by
      change ¬ (Subgroup.centralizer ({x} : Set G)).index ≤ r at hx
      omega
    have hlag : Nat.card (Subgroup.centralizer ({x} : Set G)) *
        (Subgroup.centralizer ({x} : Set G)).index = Nat.card G :=
      Subgroup.card_mul_index (Subgroup.centralizer ({x} : Set G))
    have hcent_pos : (0 : ℝ) < (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ) :=
      Nat.cast_pos.mpr Finite.card_pos
    have hfloor : (2 / ε) < (r : ℝ) + 1 := Nat.lt_floor_add_one (2 / ε)
    have hprod_lt : (2 / ε) * (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ) <
        (Nat.card G : ℝ) := by
      calc
        (2 / ε) * (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ)
          < ((r : ℝ) + 1) * (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ) := by gcongr
        _ ≤ ((Subgroup.centralizer ({x} : Set G)).index : ℝ) *
              (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ) := by
            have hcast : ((r + 1 : ℕ) : ℝ) ≤ ((Subgroup.centralizer ({x} : Set G)).index : ℝ) := by
              exact_mod_cast hidx_gt
            push_cast at hcast
            exact mul_le_mul_of_nonneg_right hcast hcent_pos.le
        _ = (Nat.card G : ℝ) := by
            have hlagR : (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ) *
                ((Subgroup.centralizer ({x} : Set G)).index : ℝ) = (Nat.card G : ℝ) := by
              exact_mod_cast hlag
            linarith
    have hmul := mul_lt_mul_of_pos_left hprod_lt (half_pos hε)
    have hcancel : (ε / 2) * ((2 / ε) * (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ)) =
        (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ) := by
      field_simp [hε.ne']
    linarith
  by_cases hX_all : ∀ x : G, x ∈ X
  · have hX_eq : X = Set.univ := Set.eq_univ_of_forall hX_all
    have hcardX : (Nat.card X : ℝ) = (Nat.card G : ℝ) := by
      rw [hX_eq, Nat.card_coe_set_eq, Set.ncard_univ]
    rw [hcardX]
    nlinarith
  · push Not at hX_all
    obtain ⟨x₀, hx₀⟩ := hX_all
    let FX : Finset G := Finset.univ.filter (fun x ↦ x ∈ X)
    have hFX_card : (FX.card : ℝ) = (Nat.card X : ℝ) := by
      have hnat : FX.card = Nat.card X := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
        congr 1
        ext x
        simp [FX]
      exact_mod_cast hnat
    have hFX_le_G : (FX.card : ℝ) ≤ (Nat.card G : ℝ) := by
      have hle : FX.card ≤ Fintype.card G := Finset.card_le_univ FX
      rw [← Nat.card_eq_fintype_card] at hle
      exact_mod_cast hle
    have hsplit :
        (∑ x : G, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ)) =
          (∑ x ∈ FX, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ)) +
            (∑ x ∈ Finset.univ \ FX, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ FX)]
    have hsum_in :
        (∑ x ∈ FX, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ)) ≤
          (FX.card : ℝ) * (Nat.card G : ℝ) := by
      calc
        (∑ x ∈ FX, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ))
          ≤ ∑ _ ∈ FX, (Nat.card G : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            exact_mod_cast Finite.card_subtype_le _
        _ = (FX.card : ℝ) * (Nat.card G : ℝ) := by simp
    have hcompl_card : ((Finset.univ \ FX).card : ℝ) = (Nat.card G : ℝ) - (FX.card : ℝ) := by
      have hle_nat : FX.card ≤ Nat.card G := by
        have hle : FX.card ≤ Fintype.card G := Finset.card_le_univ FX
        rwa [← Nat.card_eq_fintype_card] at hle
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ FX),
        Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_sub hle_nat]
    have hx₀_mem : x₀ ∈ Finset.univ \ FX := by
      simp [FX, hx₀]
    have hsum_out :
        (∑ x ∈ Finset.univ \ FX, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ)) <
          ((Nat.card G : ℝ) - (FX.card : ℝ)) * ((ε / 2) * (Nat.card G : ℝ)) := by
      calc
        (∑ x ∈ Finset.univ \ FX, (Nat.card (Subgroup.centralizer ({x} : Set G)) : ℝ))
          < ∑ _ ∈ Finset.univ \ FX, ((ε / 2) * (Nat.card G : ℝ)) := by
            refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨x₀, hx₀_mem, hnotX_lt x₀ hx₀⟩
            have hx_notX : x ∉ X := by
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, FX] at hx
              exact hx
            exact (hnotX_lt x hx_notX).le
        _ = ((Finset.univ \ FX).card : ℝ) * ((ε / 2) * (Nat.card G : ℝ)) := by simp
        _ = ((Nat.card G : ℝ) - (FX.card : ℝ)) * ((ε / 2) * (Nat.card G : ℝ)) := by
            rw [hcompl_card]
    have hmain_lt :
        ε * (Nat.card G : ℝ) ^ 2 <
          (FX.card : ℝ) * (Nat.card G : ℝ) +
            ((Nat.card G : ℝ) - (FX.card : ℝ)) * ((ε / 2) * (Nat.card G : ℝ)) := by
      have hε_sq : ε * (Nat.card G : ℝ) ^ 2 ≤ (commProb G : ℝ) * (Nat.card G : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcp (sq_nonneg _)
      linarith
    have hfactor :
        ((FX.card : ℝ) * (Nat.card G : ℝ) +
            ((Nat.card G : ℝ) - (FX.card : ℝ)) * ((ε / 2) * (Nat.card G : ℝ))) -
          ε * (Nat.card G : ℝ) ^ 2 =
        (Nat.card G : ℝ) * ((1 - ε / 2) * (FX.card : ℝ) - (ε / 2) * (Nat.card G : ℝ)) := by
      ring
    have hdiff_pos :
        0 < (Nat.card G : ℝ) * ((1 - ε / 2) * (FX.card : ℝ) - (ε / 2) * (Nat.card G : ℝ)) := by
      linarith
    have hinner_pos : 0 < (1 - ε / 2) * (FX.card : ℝ) - (ε / 2) * (Nat.card G : ℝ) :=
      pos_of_mul_pos_right hdiff_pos hG_pos.le
    have hFX_nonneg : (0 : ℝ) ≤ (FX.card : ℝ) := Nat.cast_nonneg _
    rw [← hFX_card]
    nlinarith

/-- P. M. Neumann's 1989 theorem for finite groups (Introduction, `main.tex:107-109`,
`\cite[Theorem~1]{neumann}`), with explicit bounds `pNeumannIndexBound ε` and
`pNeumannCommutatorBound ε`: if `G` is a finite group with `ε ≤ (commProb G : ℝ)` (`0 < ε`), then
there exists a normal subgroup `T` of `G` with `T.index ≤ pNeumannIndexBound ε` and
`Nat.card ↥(_root_.commutator T) ≤ pNeumannCommutatorBound ε`. -/
theorem pNeumann_finite_group_explicit {G : Type*} [Group G] [Finite G]
    {ε : ℝ} (hε : 0 < ε) (hcp : ε ≤ (commProb G : ℝ)) :
    ∃ T : Subgroup G, T.Normal ∧ T.index ≤ pNeumannIndexBound ε ∧
      Nat.card ↥(_root_.commutator T) ≤ pNeumannCommutatorBound ε := by
  let r : ℕ := ⌊2 / ε⌋₊
  let X : Set G := { x : G | (Subgroup.centralizer ({x} : Set G)).index ≤ r }
  have hcp_le_one : ε ≤ 1 := hcp.trans (by exact_mod_cast commProb_le_one G)
  have hr_ge_one : 1 ≤ r := by
    have htwo_le : (2 : ℝ) ≤ 2 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have htwo_floor : 2 ≤ r := Nat.le_floor htwo_le
    omega
  have h1X : (1 : G) ∈ X := by
    change (Subgroup.centralizer ({(1 : G)} : Set G)).index ≤ r
    have htop : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
      ext z
      simp [Subgroup.mem_centralizer_iff]
    rw [htop, Subgroup.index_top]
    exact hr_ge_one
  have hsymX : X⁻¹ = X := by
    ext x
    simp only [Set.mem_inv, Set.mem_ofPred_eq, X, centralizer_singleton_inv]
  have hX_card : (ε / 2) * (Nat.card G : ℝ) < (Nat.card X : ℝ) :=
    mul_card_lt_card_bounded_centralizer hε hcp
  obtain ⟨hH_idx, hH_eq⟩ :=
    Subgroup.index_closure_le_and_closure_eq_pow_of_mul_card_lt h1X hsymX hε hX_card
  let H : Subgroup G := Subgroup.closure X
  have hH_cent : ∀ h ∈ H, (Subgroup.centralizer ({h} : Set G)).index ≤ r ^ (3 * r) := by
    intro h hh
    have hh_pow : h ∈ X ^ (3 * r) := by
      rw [← hH_eq]
      exact hh
    rcases Set.mem_pow.mp hh_pow with ⟨f, rfl⟩
    let l : List G := List.ofFn fun i : Fin (3 * r) ↦ (f i : G)
    have hle_iInf :
        (Subgroup.centralizer ({l.prod} : Set G)).index ≤
          (⨅ i : Fin (3 * r), Subgroup.centralizer ({(f i : G)} : Set G)).index := by
      refine Subgroup.index_antitone ?_
      refine le_trans ?_ (centralizer_list_prod_ge l)
      refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      exact iInf_le (fun j : Fin (3 * r) ↦ Subgroup.centralizer ({(f j : G)} : Set G)) i
    calc
      (Subgroup.centralizer ({l.prod} : Set G)).index
        ≤ (⨅ i : Fin (3 * r), Subgroup.centralizer ({(f i : G)} : Set G)).index := hle_iInf
      _ ≤ ∏ i : Fin (3 * r), (Subgroup.centralizer ({(f i : G)} : Set G)).index :=
          Subgroup.index_iInf_le _
      _ ≤ ∏ _ : Fin (3 * r), r := Finset.prod_le_prod fun i _ ↦ (f i).2
      _ = r ^ (3 * r) := by simp
  let T : Subgroup G := H.normalCore
  refine ⟨T, H.normalCore_normal, ?_, ?_⟩
  · rw [pNeumannIndexBound_def]
    exact H.index_normalCore_le_factorial_index.trans (Nat.factorial_le hH_idx)
  · rw [pNeumannCommutatorBound_def]
    refine Group.natCard_commutator_le_of_forall_index_centralizer_le fun t ↦ ?_
    have hcent_eq :
        Subgroup.centralizer ({t} : Set T) =
          (Subgroup.centralizer ({(t : G)} : Set G)).subgroupOf T := by
      ext u
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
        Subgroup.mem_subgroupOf]
      exact ⟨fun h ↦ congrArg (Subtype.val : T → G) h, fun h ↦ Subtype.ext h⟩
    rw [hcent_eq]
    exact (index_subgroupOf_le_index _ T).trans (hH_cent t.1 (H.normalCore_le t.2))

/-- P. M. Neumann's 1989 theorem in existential bound form (Introduction, `main.tex:107-109`):
for every `ε > 0`, there exists `B : ℕ` such that every finite group `G` with `ε ≤ (commProb G : ℝ)`
has a normal subgroup `T` with `T.index ≤ B` and `Nat.card ↥(_root_.commutator T) ≤ B`. -/
theorem pNeumann_finite_group_exists_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (G : Type*) [Group G] [Finite G], ε ≤ (commProb G : ℝ) →
      ∃ T : Subgroup G, T.Normal ∧ T.index ≤ B ∧ Nat.card ↥(_root_.commutator T) ≤ B := by
  refine ⟨pNeumannBound ε, fun G _ _ hcp ↦ ?_⟩
  obtain ⟨T, hTnorm, hTidx, hTcomm⟩ := pNeumann_finite_group_explicit hε hcp
  exact ⟨T, hTnorm, hTidx.trans (le_max_left _ _), hTcomm.trans (le_max_right _ _)⟩

/-! ### 3. Bounded Centralizer Index in Lie Rings (Proposition 2.1) -/

/-- Explicit commutator-ideal cardinality bound `n ^ (n ^ n + 1)` in Proposition 2.1. -/
@[expose] def lieCommutatorBound (n : ℕ) : ℕ :=
  n ^ (n ^ n + 1)

/-- Definitional unfolding of `lieCommutatorBound`. -/
theorem lieCommutatorBound_def (n : ℕ) : lieCommutatorBound n = n ^ (n ^ n + 1) := rfl

/-- `lieCommutatorBound 0 = 0`. -/
@[simp] theorem lieCommutatorBound_zero : lieCommutatorBound 0 = 0 := rfl

/-- `lieCommutatorBound 1 = 1`. -/
@[simp] theorem lieCommutatorBound_one : lieCommutatorBound 1 = 1 := by
  simp [lieCommutatorBound]

/-- Monotonicity of `lieCommutatorBound`. -/
theorem lieCommutatorBound_mono : Monotone lieCommutatorBound := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hb_pos : 0 < b := lt_of_lt_of_le (Nat.pos_of_ne_zero ha0) hab
    rw [lieCommutatorBound_def, lieCommutatorBound_def]
    have hexp : a ^ a + 1 ≤ b ^ b + 1 :=
      Nat.add_le_add_right ((Nat.pow_le_pow_left hab a).trans (Nat.pow_le_pow_right hb_pos hab)) 1
    exact (Nat.pow_le_pow_left hab _).trans (Nat.pow_le_pow_right hb_pos hexp)

private lemma exists_max_lie_centralizer_index {L : Type*} [LieRing L] {n : ℕ}
    (h : ∀ x : L, (LieRing.centralizer ({x} : Set L)).FiniteIndex ∧
      (LieRing.centralizer ({x} : Set L)).index ≤ n) :
    ∃ a : L, 1 ≤ (LieRing.centralizer ({a} : Set L)).index ∧
      (LieRing.centralizer ({a} : Set L)).index ≤ n ∧
      ∀ y : L, (LieRing.centralizer ({y} : Set L)).index ≤
        (LieRing.centralizer ({a} : Set L)).index := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 n).filter
    (fun k ↦ ∃ x : L, (LieRing.centralizer ({x} : Set L)).index = k)
  have h0_idx : (LieRing.centralizer ({(0 : L)} : Set L)).index = 1 := by
    rw [LieRing.centralizer_singleton_zero, AddSubgroup.index_top]
  have h1_mem : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, 0, h0_idx⟩
    rw [← h0_idx]
    exact (h 0).2
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  obtain ⟨a, ha_idx⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  refine ⟨a, ?_, ha_idx ▸ (h a).2, fun y ↦ ?_⟩
  · rw [ha_idx]
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).1).1
  · have hy_pos : 1 ≤ (LieRing.centralizer ({y} : Set L)).index :=
      (h y).1.index_ne_zero.bot_lt
    have hy_mem : (LieRing.centralizer ({y} : Set L)).index ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_pos, (h y).2⟩, y, rfl⟩
    rw [ha_idx]
    exact Finset.le_max' S _ hy_mem

private lemma finite_and_natCard_sup_le {L : Type*} [AddCommGroup L]
    {A B : AddSubgroup L} (hA : Finite A) (hB : Finite B) :
    Finite ↥(A ⊔ B) ∧ Nat.card ↥(A ⊔ B) ≤ Nat.card A * Nat.card B := by
  let f : A × B → ↥(A ⊔ B) :=
    fun p ↦ ⟨(p.1 : L) + (p.2 : L), AddSubgroup.add_mem_sup p.1.2 p.2.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    let M : AddSubgroup L :=
      { carrier := { x : L | ∃ a ∈ A, ∃ b ∈ B, a + b = x }
        zero_mem' := ⟨0, A.zero_mem, 0, B.zero_mem, zero_add 0⟩
        add_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ + a₂, A.add_mem ha₁ ha₂, b₁ + b₂, B.add_mem hb₁ hb₂, add_add_add_comm _ _ _ _⟩
        neg_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨-a, A.neg_mem ha, -b, B.neg_mem hb,
            by rw [neg_add_rev, add_comm]⟩ }
    have hle : A ⊔ B ≤ M := by
      refine sup_le ?_ ?_
      · intro a ha
        exact ⟨a, ha, 0, B.zero_mem, add_zero a⟩
      · intro b hb
        exact ⟨0, A.zero_mem, b, hb, zero_add b⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hle hz
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hprod : Finite (A × B) := inferInstance
  refine ⟨Finite.of_surjective f hsurj, ?_⟩
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_surjective f hsurj

private lemma iSup_fin_succ_eq {L : Type*} [AddCommGroup L]
    {k : ℕ} (A : Fin (k + 1) → AddSubgroup L) :
    (⨆ i : Fin (k + 1), A i) = A 0 ⊔ ⨆ i : Fin k, A i.succ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ ?_
    refine Fin.cases ?_ ?_ i
    · exact le_sup_left
    · intro j
      exact le_sup_of_le_right (le_iSup (fun m : Fin k ↦ A m.succ) j)
  · refine sup_le (le_iSup A 0) ?_
    exact iSup_le fun j ↦ le_iSup A j.succ

private lemma finite_and_natCard_iSup_fin_le {L : Type*} [AddCommGroup L]
    {k : ℕ} (A : Fin k → AddSubgroup L) (hfin : ∀ i, Finite (A i)) :
    Finite ↥(⨆ i : Fin k, A i) ∧
      Nat.card ↥(⨆ i : Fin k, A i) ≤ ∏ i : Fin k, Nat.card (A i) := by
  induction k with
  | zero =>
    have hbot : (⨆ i : Fin 0, A i) = ⊥ := by simp
    rw [hbot]
    refine ⟨inferInstance, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨hfin_tail, hcard_tail⟩ := ih (fun i ↦ A i.succ) (fun i ↦ hfin i.succ)
    obtain ⟨hfin_sup, hcard_sup⟩ := finite_and_natCard_sup_le (hfin 0) hfin_tail
    rw [iSup_fin_succ_eq, Fin.prod_univ_succ]
    exact ⟨hfin_sup, hcard_sup.trans (Nat.mul_le_mul_left _ hcard_tail)⟩

/-- Proposition 2.1 (`\label{prop:bounded_square_lie}`, `main.tex:147-157`) on an arbitrary
(not necessarily finite) Lie ring `L`: if for every `x : L`, the centralizer
`LieRing.centralizer {x}` has finite index at most `n` in `L`, then the derived Lie ideal
`⁅(⊤ : LieIdeal ℤ L), (⊤ : LieIdeal ℤ L)⁆` is finite and has cardinality at most
`lieCommutatorBound n = n ^ (n ^ n + 1)`. -/
theorem finite_and_natCard_commutator_top_le_of_forall_index_centralizer_le
    {L : Type*} [LieRing L] {n : ℕ}
    (h : ∀ x : L, (LieRing.centralizer ({x} : Set L)).FiniteIndex ∧
      (LieRing.centralizer ({x} : Set L)).index ≤ n) :
    Finite ↥(⁅(⊤ : LieIdeal ℤ L), (⊤ : LieIdeal ℤ L)⁆ : LieIdeal ℤ L) ∧
      Nat.card ↥(⁅(⊤ : LieIdeal ℤ L), (⊤ : LieIdeal ℤ L)⁆ : LieIdeal ℤ L) ≤
        lieCommutatorBound n := by
  classical
  obtain ⟨a, hm_pos, hm_le_n, hmax⟩ := exists_max_lie_centralizer_index h
  have hn_pos : 1 ≤ n := hm_pos.trans hm_le_n
  let m : ℕ := (LieRing.centralizer ({a} : Set L)).index
  have hfin_ba : Finite (LieRing.bracketRange a) :=
    (LieRing.finiteIndex_centralizer_singleton_iff a).mp (h a).1
  have hcard_ba : Nat.card (LieRing.bracketRange a) = m :=
    (LieRing.index_centralizer_singleton a).symm
  let e : Fin m ≃ LieRing.bracketRange a := (Finite.equivFinOfCardEq hcard_ba).symm
  have hex_b : ∀ i : Fin m, ∃ y : L, ⁅y, a⁆ = (e i : L) :=
    fun i ↦ LieRing.mem_bracketRange_iff.mp (e i).2
  let b : Fin m → L := fun i ↦ Classical.choose (hex_b i)
  have hb_spec : ∀ i : Fin m, ⁅b i, a⁆ = (e i : L) :=
    fun i ↦ Classical.choose_spec (hex_b i)
  let C : AddSubgroup L := ⨅ i : Fin m, LieRing.centralizer ({b i} : Set L)
  have hC_fi : C.FiniteIndex :=
    AddSubgroup.finiteIndex_iInf fun i ↦ (h (b i)).1
  have hC_idx : C.index ≤ n ^ n := by
    calc
      C.index ≤ ∏ i : Fin m, (LieRing.centralizer ({b i} : Set L)).index :=
        AddSubgroup.index_iInf_le _
      _ ≤ ∏ _ : Fin m, n := Finset.prod_le_prod fun i _ ↦ (h (b i)).2
      _ = n ^ m := by simp
      _ ≤ n ^ n := Nat.pow_le_pow_right hn_pos hm_le_n
  have hLC_le : ∀ x ∈ C, LieRing.bracketRange x ≤ LieRing.bracketRange a := by
    intro x hx
    have hfin_bax : Finite (LieRing.bracketRange (a + x)) :=
      (LieRing.finiteIndex_centralizer_singleton_iff (a + x)).mp (h (a + x)).1
    have hcard_bax_le : Nat.card (LieRing.bracketRange (a + x)) ≤ m := by
      rw [← LieRing.index_centralizer_singleton]
      exact hmax (a + x)
    have hmem_bax : ∀ i : Fin m, (e i : L) ∈ LieRing.bracketRange (a + x) := by
      intro i
      have hbi_x : x ∈ LieRing.centralizer ({b i} : Set L) :=
        AddSubgroup.mem_iInf.mp hx i
      have hzero : ⁅b i, x⁆ = 0 := LieRing.mem_centralizer_singleton_iff.mp hbi_x
      refine LieRing.mem_bracketRange_iff.mpr ⟨b i, ?_⟩
      rw [lie_add, hzero, add_zero, hb_spec i]
    let ι : LieRing.bracketRange a → LieRing.bracketRange (a + x) :=
      fun v ↦ ⟨(v : L), by
        have hv : (v : L) = (e (e.symm v) : L) :=
          congrArg (Subtype.val : LieRing.bracketRange a → L) (e.apply_symm_apply v).symm
        rw [hv]
        exact hmem_bax (e.symm v)⟩
    have hι_inj : Function.Injective ι := by
      intro u v huv
      exact Subtype.ext (congrArg (Subtype.val : LieRing.bracketRange (a + x) → L) huv)
    have hcard_eq : Nat.card (LieRing.bracketRange a) = Nat.card (LieRing.bracketRange (a + x)) :=
      le_antisymm (Nat.card_le_card_of_injective ι hι_inj) (hcard_bax_le.trans hcard_ba.ge)
    have hι_bij : Function.Bijective ι :=
      (Nat.bijective_iff_injective_and_card ι).mpr ⟨hι_inj, hcard_eq⟩
    intro z hz
    obtain ⟨w, rfl⟩ := LieRing.mem_bracketRange_iff.mp hz
    have hwa_mem : ⁅w, a⁆ ∈ LieRing.bracketRange a := ⟨w, rfl⟩
    have hwax_mem : ⁅w, a + x⁆ ∈ LieRing.bracketRange (a + x) := ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := hι_bij.2 ⟨⁅w, a + x⁆, hwax_mem⟩
    have hv_val : (v : L) = ⁅w, a + x⁆ :=
      congrArg (Subtype.val : LieRing.bracketRange (a + x) → L) hv
    have hdiff : ⁅w, x⁆ = (v : L) - ⁅w, a⁆ := by
      rw [hv_val, lie_add, add_sub_cancel_left]
    rw [hdiff]
    exact (LieRing.bracketRange a).sub_mem v.2 hwa_mem
  let s : ℕ := C.index
  have hfin_quot : Finite (L ⧸ C) := C.finiteIndex_iff_finite_quotient.mp hC_fi
  have hcard_quot : Nat.card (L ⧸ C) = s := rfl
  let qEquiv : Fin s ≃ L ⧸ C := (Finite.equivFinOfCardEq hcard_quot).symm
  have hex_rep : ∀ j : Fin s, ∃ t : L, QuotientAddGroup.mk t = qEquiv j :=
    fun j ↦ QuotientAddGroup.mk_surjective (qEquiv j)
  let t : Fin s → L := fun j ↦ Classical.choose (hex_rep j)
  have ht_spec : ∀ j : Fin s, QuotientAddGroup.mk (t j) = qEquiv j :=
    fun j ↦ Classical.choose_spec (hex_rep j)
  have hcoset : ∀ y : L, ∃ c ∈ C, ∃ j : Fin s, y = c + t j := by
    intro y
    let j : Fin s := qEquiv.symm (QuotientAddGroup.mk y)
    have hmk : (QuotientAddGroup.mk y : L ⧸ C) = QuotientAddGroup.mk (t j) := by
      rw [ht_spec j]
      exact (qEquiv.apply_symm_apply _).symm
    have hsub : -t j + y ∈ C := QuotientAddGroup.eq.mp hmk.symm
    refine ⟨-t j + y, hsub, j, ?_⟩
    abel
  let K : AddSubgroup L := LieRing.bracketRange a ⊔ ⨆ j : Fin s, LieRing.bracketRange (t j)
  have hK_lie : ∀ (w : L) {z : L}, z ∈ K → ⁅w, z⁆ ∈ K := by
    intro w z hz
    obtain ⟨c, hc, j, rfl⟩ := hcoset w
    rw [add_lie]
    refine K.add_mem ?_ ?_
    · have hzc : ⁅z, c⁆ ∈ LieRing.bracketRange c := ⟨z, rfl⟩
      have hcz : ⁅c, z⁆ = -⁅z, c⁆ := by rw [← lie_skew]
      rw [hcz]
      exact K.neg_mem ((le_sup_left : LieRing.bracketRange a ≤ K) (hLC_le c hc hzc))
    · have hzt : ⁅z, t j⁆ ∈ LieRing.bracketRange (t j) := ⟨z, rfl⟩
      have htz : ⁅t j, z⁆ = -⁅z, t j⁆ := by rw [← lie_skew]
      rw [htz]
      exact K.neg_mem ((le_sup_of_le_right
        (le_iSup (fun i : Fin s ↦ LieRing.bracketRange (t i)) j)) hzt)
  let K_ideal : LieIdeal ℤ L :=
    { K.toIntSubmodule with
      lie_mem := fun {w z} hz ↦ hK_lie w hz }
  have hcomm_le_K : (⁅(⊤ : LieIdeal ℤ L), (⊤ : LieIdeal ℤ L)⁆ : LieIdeal ℤ L) ≤ K_ideal := by
    rw [LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨c, hc, j, hy⟩ := hcoset (y : L)
    change ⁅(x : L), (y : L)⁆ ∈ K
    rw [hy, lie_add]
    exact K.add_mem
      ((le_sup_left : LieRing.bracketRange a ≤ K) (hLC_le c hc ⟨(x : L), rfl⟩))
      ((le_sup_of_le_right
        (le_iSup (fun i : Fin s ↦ LieRing.bracketRange (t i)) j)) ⟨(x : L), rfl⟩)
  have hfin_iSup : Finite ↥(⨆ j : Fin s, LieRing.bracketRange (t j)) ∧
      Nat.card ↥(⨆ j : Fin s, LieRing.bracketRange (t j)) ≤
        ∏ j : Fin s, Nat.card (LieRing.bracketRange (t j)) :=
    finite_and_natCard_iSup_fin_le (fun j ↦ LieRing.bracketRange (t j))
      (fun j ↦ (LieRing.finiteIndex_centralizer_singleton_iff (t j)).mp (h (t j)).1)
  obtain ⟨hfin_K, hcard_K⟩ := finite_and_natCard_sup_le hfin_ba hfin_iSup.1
  have hcard_K_le : Nat.card K ≤ lieCommutatorBound n := by
    calc
      Nat.card K
        ≤ Nat.card (LieRing.bracketRange a) *
            Nat.card ↥(⨆ j : Fin s, LieRing.bracketRange (t j)) := hcard_K
      _ ≤ n * ∏ j : Fin s, Nat.card (LieRing.bracketRange (t j)) :=
          Nat.mul_le_mul (hcard_ba.trans_le hm_le_n) hfin_iSup.2
      _ ≤ n * ∏ _ : Fin s, n := by
          refine Nat.mul_le_mul_left n (Finset.prod_le_prod fun j _ ↦ ?_)
          rw [← LieRing.index_centralizer_singleton]
          exact (h (t j)).2
      _ = n ^ (s + 1) := by
          simp [pow_succ']
      _ ≤ n ^ (n ^ n + 1) :=
          Nat.pow_le_pow_right hn_pos (Nat.add_le_add_right hC_idx 1)
  let emb : ↥(⁅(⊤ : LieIdeal ℤ L), (⊤ : LieIdeal ℤ L)⁆ : LieIdeal ℤ L) → ↥K :=
    fun u ↦ ⟨u.1, hcomm_le_K u.2⟩
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    exact Subtype.ext (congrArg (Subtype.val : ↥K → L) huv)
  exact ⟨Finite.of_injective emb hemb_inj,
    (Nat.card_le_card_of_injective emb hemb_inj).trans hcard_K_le⟩

/-- Finite-Lie-ring specialization of Proposition 2.1:
if `L` is a finite Lie ring and `(LieRing.centralizer {x}).index ≤ n` for all `x : L`, then
`Nat.card ↥(⁅(⊤ : LieIdeal ℤ L), (⊤ : LieIdeal ℤ L)⁆) ≤ lieCommutatorBound n`. -/
theorem natCard_commutator_top_le_of_forall_index_centralizer_le
    {L : Type*} [LieRing L] [Finite L] {n : ℕ}
    (h : ∀ x : L, (LieRing.centralizer ({x} : Set L)).index ≤ n) :
    Nat.card ↥(⁅(⊤ : LieIdeal ℤ L), (⊤ : LieIdeal ℤ L)⁆ : LieIdeal ℤ L) ≤
      lieCommutatorBound n :=
  (finite_and_natCard_commutator_top_le_of_forall_index_centralizer_le
    fun x ↦ ⟨inferInstance, h x⟩).2

/-! ### 4. Eberhard's Symmetric Generation Lemma (Lemma 2.2) -/

/-- Eberhard's symmetric product-set generation lemma (`\label{lem:eberhard}`,
`\cite[Lemma~2.1]{eberhard}`): for a finite group `G` and symmetric subset `X` containing `1`,
if `Nat.card G < (r + 1) * Nat.card X`, then `(Subgroup.closure X : Set G) = X ^ (3 * r)`. -/
theorem eberhard_subgroup_closure_eq_pow {G : Type*} [Group G] [Finite G]
    {X : Set G} (h1 : (1 : G) ∈ X) (hsym : X⁻¹ = X) {r : ℕ}
    (hr : Nat.card G < (r + 1) * Nat.card X) :
    (Subgroup.closure X : Set G) = X ^ (3 * r) :=
  Subgroup.closure_eq_pow_three_mul_of_card_lt h1 hsym hr

/-- Additive form of Eberhard's symmetric generation lemma:
for a finite additive group `A` and symmetric subset `X` containing `0`, if
`Nat.card A < (r + 1) * Nat.card X`, then `(AddSubgroup.closure X : Set A) = (3 * r) • X`. -/
theorem eberhard_addSubgroup_closure_eq_nsmul {A : Type*} [AddGroup A] [Finite A]
    {X : Set A} (h0 : (0 : A) ∈ X) (hsym : -X = X) {r : ℕ}
    (hr : Nat.card A < (r + 1) * Nat.card X) :
    (AddSubgroup.closure X : Set A) = (3 * r) • X :=
  AddSubgroup.closure_eq_nsmul_three_mul_of_card_lt h0 hsym hr

/-! ### 5. Main Theorem for Finite Lie Rings (Theorem 1.1) -/

/-- Iterative bracket-range cardinality bound along the `k`-step Lie-ideal closure chain. -/
@[expose] def lieChainBound (r : ℕ) : ℕ → ℕ
  | 0 => r ^ (3 * r)
  | k + 1 => (lieChainBound r k ^ 2) ^ (3 * r)

/-- Definitional unfolding of `lieChainBound` at `0` and `k + 1`. -/
theorem lieChainBound_def (r : ℕ) :
    lieChainBound r 0 = r ^ (3 * r) ∧
      ∀ k : ℕ, lieChainBound r (k + 1) = (lieChainBound r k ^ 2) ^ (3 * r) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Explicit bound `lieCommProbBound ε` for both `[L : D]` and `|[D, D]|` in Theorem 1.1. -/
@[expose] noncomputable def lieCommProbBound (ε : ℝ) : ℕ :=
  let r := ⌊2 / ε⌋₊
  max r (lieCommutatorBound (lieChainBound r r))

/-- Definitional unfolding of `lieCommProbBound`. -/
theorem lieCommProbBound_def (ε : ℝ) :
    lieCommProbBound ε =
      max ⌊2 / ε⌋₊ (lieCommutatorBound (lieChainBound ⌊2 / ε⌋₊ ⌊2 / ε⌋₊)) := rfl

private def lieIdealChain {L : Type*} [LieRing L] (B : AddSubgroup L) : ℕ → AddSubgroup L
  | 0 => B
  | k + 1 =>
    AddSubgroup.closure
      ((lieIdealChain B k : Set L) ∪ { z : L | ∃ x : L, ∃ y ∈ lieIdealChain B k, ⁅x, y⁆ = z })

private lemma lieIdealChain_mono_step {L : Type*} [LieRing L] (B : AddSubgroup L) (k : ℕ) :
    lieIdealChain B k ≤ lieIdealChain B (k + 1) := by
  intro x hx
  exact AddSubgroup.subset_closure (Or.inl hx)

private lemma lieIdealChain_mono {L : Type*} [LieRing L] (B : AddSubgroup L) :
    Monotone (lieIdealChain B) :=
  monotone_nat_of_le_succ (lieIdealChain_mono_step B)

private lemma one_le_lieChainBound {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    1 ≤ lieChainBound r k := by
  induction k with
  | zero => exact Nat.one_le_pow _ _ hr
  | succ k ih =>
    rw [lieChainBound]
    exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ ih)

private lemma lieChainBound_mono {r : ℕ} (hr : 1 ≤ r) :
    Monotone (lieChainBound r) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hexp : 1 ≤ 2 * (3 * r) := by omega
  calc
    lieChainBound r k ≤ (lieChainBound r k) ^ (2 * (3 * r)) := Nat.le_self_pow (by omega) _
    _ = ((lieChainBound r k) ^ 2) ^ (3 * r) := pow_mul _ 2 (3 * r)

private lemma bracketRange_neg {L : Type*} [LieRing L] (x : L) :
    LieRing.bracketRange (-x) = LieRing.bracketRange x := by
  ext z
  simp only [LieRing.mem_bracketRange_iff, lie_neg]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨-w, by rw [neg_lie, hw]⟩,
    fun ⟨w, hw⟩ ↦ ⟨-w, by rw [neg_lie, hw, neg_neg]⟩⟩

private lemma natCard_bracketRange_lie_le_sq {L : Type*} [LieRing L] [Finite L]
    (x y : L) :
    Nat.card (LieRing.bracketRange ⁅x, y⁆) ≤
      (Nat.card (LieRing.bracketRange y)) ^ 2 := by
  let g : LieRing.bracketRange y × LieRing.bracketRange y → L :=
    fun p ↦ (p.1 : L) - ⁅(p.2 : L), x⁆
  have hsub : (LieRing.bracketRange ⁅x, y⁆ : Set L) ⊆ Set.range g := by
    rintro _ ⟨w, rfl⟩
    refine ⟨(⟨⁅⁅w, x⁆, y⁆, ⁅w, x⁆, rfl⟩, ⟨⁅w, y⁆, w, rfl⟩), ?_⟩
    change ⁅⁅w, x⁆, y⁆ - ⁅⁅w, y⁆, x⁆ = ⁅w, ⁅x, y⁆⁆
    rw [leibniz_lie w x y, ← lie_skew ⁅w, y⁆ x, sub_neg_eq_add]
  let emb : LieRing.bracketRange ⁅x, y⁆ → Set.range g :=
    fun u ↦ ⟨u.1, hsub u.2⟩
  have hemb_inj : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Set.range g → L) h)
  calc
    Nat.card (LieRing.bracketRange ⁅x, y⁆)
      ≤ Nat.card (Set.range g) := Nat.card_le_card_of_injective emb hemb_inj
    _ ≤ Nat.card (LieRing.bracketRange y × LieRing.bracketRange y) :=
        Nat.card_le_card_of_surjective (Set.rangeFactorization g) Set.rangeFactorization_surjective
    _ = (Nat.card (LieRing.bracketRange y)) ^ 2 := by
        rw [Nat.card_prod, sq]

private lemma natCard_bracketRange_sum_fin_le {L : Type*} [LieRing L] [Finite L]
    {k : ℕ} (f : Fin k → L) :
    Nat.card (LieRing.bracketRange (∑ i : Fin k, f i)) ≤
      ∏ i : Fin k, Nat.card (LieRing.bracketRange (f i)) := by
  have hle : LieRing.bracketRange (∑ i : Fin k, f i) ≤ ⨆ i : Fin k, LieRing.bracketRange (f i) := by
    intro z hz
    obtain ⟨w, rfl⟩ := LieRing.mem_bracketRange_iff.mp hz
    rw [lie_sum]
    exact AddSubgroup.sum_mem _ fun i _ ↦
      le_iSup (fun j : Fin k ↦ LieRing.bracketRange (f j)) i ⟨w, rfl⟩
  obtain ⟨_, hcard⟩ := finite_and_natCard_iSup_fin_le (fun i ↦ LieRing.bracketRange (f i))
    (fun _ ↦ inferInstance)
  let TSup := ↥(⨆ i : Fin k, LieRing.bracketRange (f i))
  let emb : LieRing.bracketRange (∑ i : Fin k, f i) → TSup :=
    fun u ↦ ⟨u.1, hle u.2⟩
  have hemb_inj : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : TSup → L) h)
  exact (Nat.card_le_card_of_injective emb hemb_inj).trans hcard

private lemma mul_card_lt_card_bounded_bracketRange {L : Type*} [LieRing L] [Finite L]
    {ε : ℝ} (hε : 0 < ε) (hcp : ε ≤ (LieRing.commProb L : ℝ)) :
    (ε / 2) * (Nat.card L : ℝ) <
      (Nat.card ({ x : L | Nat.card (LieRing.bracketRange x) ≤ ⌊2 / ε⌋₊ } : Set L) : ℝ) := by
  classical
  let _ := Fintype.ofFinite L
  let r : ℕ := ⌊2 / ε⌋₊
  let X : Set L := { x : L | Nat.card (LieRing.bracketRange x) ≤ r }
  have hL_pos : (0 : ℝ) < (Nat.card L : ℝ) := Nat.cast_pos.mpr Finite.card_pos
  have hcp_le_one : ε ≤ 1 := hcp.trans (by exact_mod_cast LieRing.commProb_le_one (L := L))
  have hsum_eq :
      (LieRing.commProb L : ℝ) * (Nat.card L : ℝ) ^ 2 =
        ∑ x : L, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) := by
    have hq : ((Nat.card L : ℚ) ^ 2 * LieRing.commProb L : ℚ) =
        ∑ x : L, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℚ) :=
      LieRing.card_sq_mul_commProb_eq_sum_card_centralizer
    have hr : ((Nat.card L : ℝ) ^ 2) * (LieRing.commProb L : ℝ) =
        ∑ x : L, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) := by
      exact_mod_cast hq
    linarith
  have hnotX_lt : ∀ x : L, x ∉ X →
      (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) < (ε / 2) * (Nat.card L : ℝ) := by
    intro x hx
    have hidx_gt : r + 1 ≤ (LieRing.centralizer ({x} : Set L)).index := by
      rw [LieRing.index_centralizer_singleton]
      change ¬ Nat.card (LieRing.bracketRange x) ≤ r at hx
      omega
    have hlag : Nat.card (LieRing.centralizer ({x} : Set L)) *
        (LieRing.centralizer ({x} : Set L)).index = Nat.card L :=
      AddSubgroup.card_mul_index (LieRing.centralizer ({x} : Set L))
    have hcent_pos : (0 : ℝ) < (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) :=
      Nat.cast_pos.mpr Finite.card_pos
    have hfloor : (2 / ε) < (r : ℝ) + 1 := Nat.lt_floor_add_one (2 / ε)
    have hprod_lt : (2 / ε) * (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) <
        (Nat.card L : ℝ) := by
      calc
        (2 / ε) * (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ)
          < ((r : ℝ) + 1) * (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) := by gcongr
        _ ≤ ((LieRing.centralizer ({x} : Set L)).index : ℝ) *
              (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) := by
            have hcast : ((r + 1 : ℕ) : ℝ) ≤ ((LieRing.centralizer ({x} : Set L)).index : ℝ) := by
              exact_mod_cast hidx_gt
            push_cast at hcast
            exact mul_le_mul_of_nonneg_right hcast hcent_pos.le
        _ = (Nat.card L : ℝ) := by
            have hlagR : (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) *
                ((LieRing.centralizer ({x} : Set L)).index : ℝ) = (Nat.card L : ℝ) := by
              exact_mod_cast hlag
            linarith
    have hmul := mul_lt_mul_of_pos_left hprod_lt (half_pos hε)
    have hcancel : (ε / 2) * ((2 / ε) * (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ)) =
        (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ) := by
      field_simp [hε.ne']
    linarith
  by_cases hX_all : ∀ x : L, x ∈ X
  · have hX_eq : X = Set.univ := Set.eq_univ_of_forall hX_all
    have hcardX : (Nat.card X : ℝ) = (Nat.card L : ℝ) := by
      rw [hX_eq, Nat.card_coe_set_eq, Set.ncard_univ]
    rw [hcardX]
    nlinarith
  · push Not at hX_all
    obtain ⟨x₀, hx₀⟩ := hX_all
    let FX : Finset L := Finset.univ.filter (fun x ↦ x ∈ X)
    have hFX_card : (FX.card : ℝ) = (Nat.card X : ℝ) := by
      have hnat : FX.card = Nat.card X := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
        congr 1
        ext x
        simp [FX]
      exact_mod_cast hnat
    have hFX_le_L : (FX.card : ℝ) ≤ (Nat.card L : ℝ) := by
      have hle : FX.card ≤ Fintype.card L := Finset.card_le_univ FX
      rw [← Nat.card_eq_fintype_card] at hle
      exact_mod_cast hle
    have hsplit :
        (∑ x : L, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ)) =
          (∑ x ∈ FX, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ)) +
            (∑ x ∈ Finset.univ \ FX, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ FX)]
    have hsum_in :
        (∑ x ∈ FX, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ)) ≤
          (FX.card : ℝ) * (Nat.card L : ℝ) := by
      calc
        (∑ x ∈ FX, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ))
          ≤ ∑ _ ∈ FX, (Nat.card L : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            exact_mod_cast Finite.card_subtype_le _
        _ = (FX.card : ℝ) * (Nat.card L : ℝ) := by simp
    have hcompl_card : ((Finset.univ \ FX).card : ℝ) = (Nat.card L : ℝ) - (FX.card : ℝ) := by
      have hle_nat : FX.card ≤ Nat.card L := by
        have hle : FX.card ≤ Fintype.card L := Finset.card_le_univ FX
        rwa [← Nat.card_eq_fintype_card] at hle
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ FX),
        Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_sub hle_nat]
    have hx₀_mem : x₀ ∈ Finset.univ \ FX := by
      simp [FX, hx₀]
    have hsum_out :
        (∑ x ∈ Finset.univ \ FX, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ)) <
          ((Nat.card L : ℝ) - (FX.card : ℝ)) * ((ε / 2) * (Nat.card L : ℝ)) := by
      calc
        (∑ x ∈ Finset.univ \ FX, (Nat.card (LieRing.centralizer ({x} : Set L)) : ℝ))
          < ∑ _ ∈ Finset.univ \ FX, ((ε / 2) * (Nat.card L : ℝ)) := by
            refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨x₀, hx₀_mem, hnotX_lt x₀ hx₀⟩
            have hx_notX : x ∉ X := by
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, FX] at hx
              exact hx
            exact (hnotX_lt x hx_notX).le
        _ = ((Finset.univ \ FX).card : ℝ) * ((ε / 2) * (Nat.card L : ℝ)) := by simp
        _ = ((Nat.card L : ℝ) - (FX.card : ℝ)) * ((ε / 2) * (Nat.card L : ℝ)) := by
            rw [hcompl_card]
    have hmain_lt :
        ε * (Nat.card L : ℝ) ^ 2 <
          (FX.card : ℝ) * (Nat.card L : ℝ) +
            ((Nat.card L : ℝ) - (FX.card : ℝ)) * ((ε / 2) * (Nat.card L : ℝ)) := by
      have hε_sq : ε * (Nat.card L : ℝ) ^ 2 ≤ (LieRing.commProb L : ℝ) * (Nat.card L : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcp (sq_nonneg _)
      linarith
    have hfactor :
        ((FX.card : ℝ) * (Nat.card L : ℝ) +
            ((Nat.card L : ℝ) - (FX.card : ℝ)) * ((ε / 2) * (Nat.card L : ℝ))) -
          ε * (Nat.card L : ℝ) ^ 2 =
        (Nat.card L : ℝ) * ((1 - ε / 2) * (FX.card : ℝ) - (ε / 2) * (Nat.card L : ℝ)) := by
      ring
    have hdiff_pos :
        0 < (Nat.card L : ℝ) * ((1 - ε / 2) * (FX.card : ℝ) - (ε / 2) * (Nat.card L : ℝ)) := by
      linarith
    have hinner_pos : 0 < (1 - ε / 2) * (FX.card : ℝ) - (ε / 2) * (Nat.card L : ℝ) :=
      pos_of_mul_pos_right hdiff_pos hL_pos.le
    have hFX_nonneg : (0 : ℝ) ≤ (FX.card : ℝ) := Nat.cast_nonneg _
    rw [← hFX_card]
    nlinarith

/-- Quantitative explicit version of Theorem 1.1 (`\label{thm:commuting}`, `main.tex:120-122`):
if `L` is a finite Lie ring and `0 < ε` satisfies `ε ≤ (LieRing.commProb L : ℝ)`, then there
exists a Lie ideal `D : LieIdeal ℤ L` with `D.toAddSubgroup.index ≤ lieCommProbBound ε` and
`Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤ lieCommProbBound ε`. -/
theorem thm_commuting_explicit {L : Type*} [LieRing L] [Finite L]
    {ε : ℝ} (hε : 0 < ε) (hcp : ε ≤ (LieRing.commProb L : ℝ)) :
    ∃ D : LieIdeal ℤ L,
      D.toAddSubgroup.index ≤ lieCommProbBound ε ∧
        Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤ lieCommProbBound ε := by
  let r : ℕ := ⌊2 / ε⌋₊
  let X : Set L := { x : L | Nat.card (LieRing.bracketRange x) ≤ r }
  have hcp_le_one : ε ≤ 1 := hcp.trans (by exact_mod_cast LieRing.commProb_le_one (L := L))
  have hr_ge_one : 1 ≤ r := by
    have htwo_le : (2 : ℝ) ≤ 2 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have htwo_floor : 2 ≤ r := Nat.le_floor htwo_le
    omega
  have h0X : (0 : L) ∈ X := by
    change Nat.card (LieRing.bracketRange (0 : L)) ≤ r
    rw [← LieRing.index_centralizer_singleton, LieRing.centralizer_singleton_zero,
      AddSubgroup.index_top]
    exact hr_ge_one
  have hsymX : -X = X := by
    ext x
    simp only [Set.mem_neg, Set.mem_ofPred_eq, X, bracketRange_neg]
  have hX_card : (ε / 2) * (Nat.card L : ℝ) < (Nat.card X : ℝ) :=
    mul_card_lt_card_bounded_bracketRange hε hcp
  obtain ⟨hB_idx, _⟩ :=
    AddSubgroup.index_closure_le_and_closure_eq_nsmul_of_mul_card_lt h0X hsymX hε hX_card
  have hX_lt_card : Nat.card L < (r + 1) * Nat.card X := by
    have htwo_div_lt : (2 / ε) < (r : ℝ) + 1 := Nat.lt_floor_add_one (2 / ε)
    have hX_pos : (0 : ℝ) < (Nat.card X : ℝ) := by
      have hne : X.Nonempty := ⟨0, h0X⟩
      have hpos : 0 < Nat.card X := by
        rw [Nat.card_coe_set_eq]
        exact hne.ncard_pos
      exact_mod_cast hpos
    have hdiv_lt : (Nat.card L : ℝ) < (2 / ε) * (Nat.card X : ℝ) := by
      have hmul_ε : ε * (Nat.card L : ℝ) < ε * ((2 / ε) * (Nat.card X : ℝ)) := by
        have hcancel : ε * ((2 / ε) * (Nat.card X : ℝ)) = 2 * (Nat.card X : ℝ) := by
          field_simp [hε.ne']
        linarith
      exact lt_of_mul_lt_mul_left hmul_ε hε.le
    have hmul_lt_real : (Nat.card L : ℝ) < ((r + 1 : ℕ) : ℝ) * (Nat.card X : ℝ) := by
      calc
        (Nat.card L : ℝ) < (2 / ε) * (Nat.card X : ℝ) := hdiv_lt
        _ < ((r : ℝ) + 1) * (Nat.card X : ℝ) := by gcongr
        _ = ((r + 1 : ℕ) : ℝ) * (Nat.card X : ℝ) := by push_cast; rfl
    exact_mod_cast hmul_lt_real
  let B : AddSubgroup L := AddSubgroup.closure X
  have hchain_bound : ∀ k : ℕ, ∀ y ∈ lieIdealChain B k,
      Nat.card (LieRing.bracketRange y) ≤ lieChainBound r k := by
    intro k
    induction k with
    | zero =>
      intro b hb
      obtain ⟨f, hfX, rfl⟩ :=
        AddSubgroup.exists_fin_univ_sum_eq_of_mem_closure h0X hsymX hX_lt_card hb
      calc
        Nat.card (LieRing.bracketRange (∑ i : Fin (3 * r), f i))
          ≤ ∏ i : Fin (3 * r), Nat.card (LieRing.bracketRange (f i)) :=
              natCard_bracketRange_sum_fin_le f
        _ ≤ ∏ _ : Fin (3 * r), r := Finset.prod_le_prod fun i _ ↦ hfX i
        _ = r ^ (3 * r) := by simp
        _ = lieChainBound r 0 := rfl
    | succ k ih =>
      let Y : Set L :=
        (lieIdealChain B k : Set L) ∪ { z : L | ∃ x : L, ∃ y ∈ lieIdealChain B k, ⁅x, y⁆ = z }
      have h0Y : (0 : L) ∈ Y := Or.inl (lieIdealChain B k).zero_mem
      have hsymY : -Y = Y := by
        ext z
        simp only [Set.mem_neg, Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, Y]
        refine ⟨?_, ?_⟩
        · rintro (hz | ⟨x, y, hy, hxy⟩)
          · exact Or.inl (by simpa using (lieIdealChain B k).neg_mem hz)
          · exact Or.inr ⟨-x, y, hy, by rw [neg_lie, hxy, neg_neg]⟩
        · rintro (hz | ⟨x, y, hy, hxy⟩)
          · exact Or.inl ((lieIdealChain B k).neg_mem hz)
          · exact Or.inr ⟨-x, y, hy, by rw [neg_lie, hxy]⟩
      have hBk_idx : (lieIdealChain B k).index ≤ r :=
        (AddSubgroup.index_antitone (lieIdealChain_mono B (Nat.zero_le k))).trans hB_idx
      have hY_lt : Nat.card L < (r + 1) * Nat.card Y := by
        have hDk_pos : 0 < Nat.card (lieIdealChain B k) := Finite.card_pos
        have hDk_le_Y : Nat.card (lieIdealChain B k) ≤ Nat.card Y := by
          rw [Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard Set.subset_union_left
        calc
          Nat.card L = Nat.card (lieIdealChain B k) * (lieIdealChain B k).index :=
            (AddSubgroup.card_mul_index (lieIdealChain B k)).symm
          _ ≤ Nat.card (lieIdealChain B k) * r := Nat.mul_le_mul_left _ hBk_idx
          _ = r * Nat.card (lieIdealChain B k) := mul_comm _ _
          _ < (r + 1) * Nat.card (lieIdealChain B k) := by nlinarith
          _ ≤ (r + 1) * Nat.card Y := Nat.mul_le_mul_left _ hDk_le_Y
      have hY_bound : ∀ u ∈ Y, Nat.card (LieRing.bracketRange u) ≤ (lieChainBound r k) ^ 2 := by
        rintro u (hu | ⟨x, y, hy, rfl⟩)
        · have hM1 : 1 ≤ lieChainBound r k := one_le_lieChainBound hr_ge_one k
          calc
            Nat.card (LieRing.bracketRange u) ≤ lieChainBound r k := ih u hu
            _ ≤ (lieChainBound r k) ^ 2 := by nlinarith
        · exact (natCard_bracketRange_lie_le_sq x y).trans (Nat.pow_le_pow_left (ih y hy) 2)
      intro w hw
      obtain ⟨f, hfY, rfl⟩ :=
        AddSubgroup.exists_fin_univ_sum_eq_of_mem_closure h0Y hsymY hY_lt hw
      calc
        Nat.card (LieRing.bracketRange (∑ i : Fin (3 * r), f i))
          ≤ ∏ i : Fin (3 * r), Nat.card (LieRing.bracketRange (f i)) :=
              natCard_bracketRange_sum_fin_le f
        _ ≤ ∏ _ : Fin (3 * r), (lieChainBound r k) ^ 2 :=
              Finset.prod_le_prod fun i _ ↦ hY_bound (f i) (hfY i)
        _ = ((lieChainBound r k) ^ 2) ^ (3 * r) := by simp
        _ = lieChainBound r (k + 1) := rfl
  have hex_stab : ∃ k ≤ r, lieIdealChain B (k + 1) = lieIdealChain B k := by
    let idx : Fin (r + 1) → Fin r := fun k ↦
      ⟨(lieIdealChain B k.1).index - 1, by
        have hpos : 1 ≤ (lieIdealChain B k.1).index := AddSubgroup.index_pos
        have hle : (lieIdealChain B k.1).index ≤ r :=
          (AddSubgroup.index_antitone (lieIdealChain_mono B (Nat.zero_le k.1))).trans hB_idx
        omega⟩
    have hcard_lt : Fintype.card (Fin r) < Fintype.card (Fin (r + 1)) := by simp
    obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard_lt
    have hidx_eq : (lieIdealChain B k₁.1).index = (lieIdealChain B k₂.1).index := by
      have hsub_eq : (lieIdealChain B k₁.1).index - 1 = (lieIdealChain B k₂.1).index - 1 :=
        congrArg Fin.val heq
      have hpos₁ : 1 ≤ (lieIdealChain B k₁.1).index := AddSubgroup.index_pos
      have hpos₂ : 1 ≤ (lieIdealChain B k₂.1).index := AddSubgroup.index_pos
      omega
    let k : ℕ := min k₁.1 k₂.1
    let m : ℕ := max k₁.1 k₂.1
    have hlt_km : k < m := by
      have hne_val : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne hne
      omega
    have hk_le_r : k ≤ r := by
      have : k₁.1 ≤ r := Nat.lt_succ_iff.mp k₁.2
      omega
    have hidx_km : (lieIdealChain B k).index = (lieIdealChain B m).index := by
      rcases le_total k₁.1 k₂.1 with h12 | h21
      · simp [k, m, Nat.min_eq_left h12, Nat.max_eq_right h12, hidx_eq]
      · simp [k, m, Nat.min_eq_right h21, Nat.max_eq_left h21, hidx_eq]
    have hstep_idx : (lieIdealChain B (k + 1)).index = (lieIdealChain B k).index := by
      refine le_antisymm (AddSubgroup.index_antitone (lieIdealChain_mono_step B k)) ?_
      rw [hidx_km]
      exact AddSubgroup.index_antitone (lieIdealChain_mono B (Nat.succ_le_of_lt hlt_km))
    refine ⟨k, hk_le_r, ?_⟩
    have hcard_eq : Nat.card (lieIdealChain B k) = Nat.card (lieIdealChain B (k + 1)) := by
      have h1 := AddSubgroup.card_mul_index (lieIdealChain B k)
      have h2 := AddSubgroup.card_mul_index (lieIdealChain B (k + 1))
      rw [hstep_idx] at h2
      have hpos_idx : 0 < (lieIdealChain B k).index := AddSubgroup.index_pos
      exact Nat.eq_of_mul_eq_mul_right hpos_idx (h1.trans h2.symm)
    exact (AddSubgroup.eq_of_le_of_card_ge (lieIdealChain_mono_step B k) hcard_eq.ge).symm
  obtain ⟨k, hk_le_r, hstab⟩ := hex_stab
  let D : LieIdeal ℤ L :=
    { (lieIdealChain B k).toIntSubmodule with
      lie_mem := fun {x y} hy ↦ by
        change ⁅x, y⁆ ∈ lieIdealChain B k
        rw [← hstab]
        exact AddSubgroup.subset_closure (Or.inr ⟨x, y, hy, rfl⟩) }
  have hD_idx : D.toAddSubgroup.index ≤ r :=
    (AddSubgroup.index_antitone (lieIdealChain_mono B (Nat.zero_le k))).trans hB_idx
  have hD_cent : ∀ d : D,
      (LieRing.centralizer ({d} : Set D)).index ≤ lieChainBound r r := by
    intro d
    rw [LieRing.index_centralizer_singleton]
    let emb : LieRing.bracketRange d → LieRing.bracketRange (d : L) :=
      fun u ↦ ⟨(u : L), by
        obtain ⟨w, hw⟩ := LieRing.mem_bracketRange_iff.mp u.2
        exact LieRing.mem_bracketRange_iff.mpr ⟨(w : L), congrArg (Subtype.val : D → L) hw⟩⟩
    have hemb_inj : Function.Injective emb :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : LieRing.bracketRange (d : L) → L) h))
    calc
      Nat.card (LieRing.bracketRange d)
        ≤ Nat.card (LieRing.bracketRange (d : L)) := Nat.card_le_card_of_injective emb hemb_inj
      _ ≤ lieChainBound r k := hchain_bound k d.1 d.2
      _ ≤ lieChainBound r r := lieChainBound_mono hr_ge_one hk_le_r
  have hcommD_top :
      Nat.card ↥(⁅(⊤ : LieIdeal ℤ D), (⊤ : LieIdeal ℤ D)⁆ : LieIdeal ℤ D) ≤
        lieCommutatorBound (lieChainBound r r) :=
    natCard_commutator_top_le_of_forall_index_centralizer_le hD_cent
  let J_add : AddSubgroup L :=
    { carrier :=
        { z : L | ∃ u ∈ (⁅(⊤ : LieIdeal ℤ D), (⊤ : LieIdeal ℤ D)⁆ : LieIdeal ℤ D), (u : L) = z }
      zero_mem' := ⟨0, Submodule.zero_mem _, rfl⟩
      add_mem' := by
        rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
        exact ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂, rfl⟩
      neg_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨-u, Submodule.neg_mem _ hu, rfl⟩ }
  have hJ_lie : ∀ (w : L) {z : L}, z ∈ J_add → ⁅w, z⁆ ∈ J_add := by
    intro w z hz
    rcases hz with ⟨u, hu, rfl⟩
    induction hu using LieSubmodule.lieSpan_induction with
    | mem v hv =>
      rcases hv with ⟨a, b, rfl⟩
      let wa : D := ⟨⁅w, (a.1 : L)⁆, D.lie_mem a.1.2⟩
      let wb : D := ⟨⁅w, (b.1 : L)⁆, D.lie_mem b.1.2⟩
      refine ⟨⁅wa, b.1⁆ + ⁅a.1, wb⁆,
        Submodule.add_mem _ (LieSubmodule.lie_mem_lie trivial trivial)
          (LieSubmodule.lie_mem_lie trivial trivial), ?_⟩
      exact (leibniz_lie w (a.1 : L) (b.1 : L)).symm
    | zero =>
      exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      obtain ⟨v₁, hv₁, h1⟩ := ih₁
      obtain ⟨v₂, hv₂, h2⟩ := ih₂
      refine ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, ?_⟩
      change (v₁ : L) + (v₂ : L) = ⁅w, (u₁ : L) + (u₂ : L)⁆
      rw [lie_add, h1, h2]
    | smul c u₁ _ ih =>
      obtain ⟨v₁, hv₁, h1⟩ := ih
      refine ⟨c • v₁, Submodule.smul_mem _ c hv₁, ?_⟩
      change c • (v₁ : L) = ⁅w, c • (u₁ : L)⁆
      rw [lie_smul, h1]
    | lie d u₁ _ ih =>
      obtain ⟨v₁, hv₁, h1⟩ := ih
      let wd : D := ⟨⁅w, (d : L)⁆, D.lie_mem d.2⟩
      refine ⟨⁅wd, u₁⁆ + ⁅d, v₁⁆,
        Submodule.add_mem _
          (LieSubmodule.lie_mem_lie (trivial : wd ∈ (⊤ : LieIdeal ℤ D))
            (trivial : u₁ ∈ (⊤ : LieIdeal ℤ D)))
          (LieSubmodule.lie_mem_lie (trivial : d ∈ (⊤ : LieIdeal ℤ D))
            (trivial : v₁ ∈ (⊤ : LieIdeal ℤ D))), ?_⟩
      change ⁅⁅w, (d : L)⁆, (u₁ : L)⁆ + ⁅(d : L), (v₁ : L)⁆ = ⁅w, ⁅(d : L), (u₁ : L)⁆⁆
      rw [h1]
      exact (leibniz_lie w (d : L) (u₁ : L)).symm
  let J : LieIdeal ℤ L :=
    { J_add.toIntSubmodule with
      lie_mem := fun {w z} hz ↦ hJ_lie w hz }
  have hcomm_le_J : (⁅D, D⁆ : LieIdeal ℤ L) ≤ J := by
    rw [LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨⁅a, b⁆, LieSubmodule.lie_mem_lie trivial trivial, rfl⟩
  have hcomm_le_topD :
      Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤
        Nat.card ↥(⁅(⊤ : LieIdeal ℤ D), (⊤ : LieIdeal ℤ D)⁆ : LieIdeal ℤ D) := by
    have hex_lift : ∀ x : ↥(⁅D, D⁆ : LieIdeal ℤ L),
        ∃ u : ↥(⁅(⊤ : LieIdeal ℤ D), (⊤ : LieIdeal ℤ D)⁆ : LieIdeal ℤ D), (u.1 : L) = x.1 := by
      intro x
      rcases hcomm_le_J x.2 with ⟨u, hu, hux⟩
      exact ⟨⟨u, hu⟩, hux⟩
    let lift : ↥(⁅D, D⁆ : LieIdeal ℤ L) →
        ↥(⁅(⊤ : LieIdeal ℤ D), (⊤ : LieIdeal ℤ D)⁆ : LieIdeal ℤ D) :=
      fun x ↦ Classical.choose (hex_lift x)
    have hlift_inj : Function.Injective lift := by
      intro x₁ x₂ h
      have h1 : ((lift x₁).1 : L) = x₁.1 := Classical.choose_spec (hex_lift x₁)
      have h2 : ((lift x₂).1 : L) = x₂.1 := Classical.choose_spec (hex_lift x₂)
      exact Subtype.ext (h1.symm.trans ((congrArg (fun u ↦ (u.1 : L)) h).trans h2))
    exact Nat.card_le_card_of_injective lift hlift_inj
  refine ⟨D, hD_idx.trans (le_max_left _ _), ?_⟩
  rw [lieCommProbBound_def]
  exact (hcomm_le_topD.trans hcommD_top).trans (le_max_right _ _)

/-- Theorem 1.1 (`\label{thm:commuting}`, `main.tex:120-122`): there exists a function
`f : ℝ → ℕ` such that for every finite Lie ring `L` and `ε : ℝ` with `(LieRing.commProb L : ℝ) = ε`,
there exists a Lie ideal `D : LieIdeal ℤ L` with `D.toAddSubgroup.index ≤ f ε` and
`Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤ f ε`. -/
theorem thm_commuting_exists_bound :
    ∃ f : ℝ → ℕ, ∀ (L : Type*) [LieRing L] [Finite L] (ε : ℝ),
      (LieRing.commProb L : ℝ) = ε →
      ∃ D : LieIdeal ℤ L, D.toAddSubgroup.index ≤ f ε ∧
        Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤ f ε := by
  refine ⟨lieCommProbBound, fun L _ _ ε hε_eq ↦ ?_⟩
  have hε_pos : 0 < ε := by
    rw [← hε_eq]
    exact_mod_cast LieRing.commProb_pos (L := L)
  exact thm_commuting_explicit hε_pos hε_eq.ge

/-- Lower-bound variant of Theorem 1.1: there exists `f : ℝ → ℕ` such that
for all `ε > 0` and all finite Lie rings `L` with `ε ≤ (LieRing.commProb L : ℝ)`, there exists a
Lie ideal `D : LieIdeal ℤ L` with `D.toAddSubgroup.index ≤ f ε` and
`Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤ f ε`. -/
theorem thm_commuting_exists_bound_ge :
    ∃ f : ℝ → ℕ, ∀ (L : Type*) [LieRing L] [Finite L] (ε : ℝ),
      0 < ε → ε ≤ (LieRing.commProb L : ℝ) →
      ∃ D : LieIdeal ℤ L, D.toAddSubgroup.index ≤ f ε ∧
        Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤ f ε :=
  ⟨lieCommProbBound, fun _ _ _ _ hε hcp ↦ thm_commuting_explicit hε hcp⟩

/-! ### 6. P. M. Neumann's Theorem for Finite Rings (Corollary 1.2) -/

/-- Explicit version of Corollary 1.2 (`\label{cor:commuting}`, `main.tex:126-128`) for finite
non-unital associative rings `R`. -/
theorem cor_commuting_nonUnital_explicit {R : Type*} [NonUnitalRing R] [Finite R]
    {ε : ℝ} (hε : 0 < ε) (hcp : ε ≤ (_root_.commProb R : ℝ)) :
    let _ : LieRing R := LieRing.ofNonUnitalRing R
    ∃ D : LieIdeal ℤ R,
      D.toAddSubgroup.index ≤ lieCommProbBound ε ∧
        Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ R) ≤ lieCommProbBound ε := by
  let _ : LieRing R := LieRing.ofNonUnitalRing R
  have hcp' : ε ≤ (LieRing.commProb R : ℝ) := by
    rw [Ring.commProb_eq_lieRing_commProb R]
    exact hcp
  exact thm_commuting_explicit hε hcp'

/-- Explicit version of Corollary 1.2 (`\label{cor:commuting}`, `main.tex:126-128`) for finite
unital associative rings `R`. -/
theorem cor_commuting_explicit {R : Type*} [Ring R] [Finite R]
    {ε : ℝ} (hε : 0 < ε) (hcp : ε ≤ (_root_.commProb R : ℝ)) :
    let _ : LieRing R := LieRing.ofNonUnitalRing R
    ∃ D : LieIdeal ℤ R,
      D.toAddSubgroup.index ≤ lieCommProbBound ε ∧
        Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ R) ≤ lieCommProbBound ε :=
  cor_commuting_nonUnital_explicit hε hcp

/-- Corollary 1.2 (`\label{cor:commuting}`, `main.tex:126-128`): there exists a function `f : ℝ → ℕ`
such that for every finite ring `R` and `ε : ℝ` with `(_root_.commProb R : ℝ) = ε`, there exists a
Lie ideal `D : LieIdeal ℤ R` with `D.toAddSubgroup.index ≤ f ε` and
`Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ R) ≤ f ε`. -/
theorem cor_commuting_exists_bound :
    ∃ f : ℝ → ℕ, ∀ (R : Type*) [Ring R] [Finite R] (ε : ℝ),
      (_root_.commProb R : ℝ) = ε →
      let _ : LieRing R := LieRing.ofNonUnitalRing R
      ∃ D : LieIdeal ℤ R, D.toAddSubgroup.index ≤ f ε ∧
        Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ R) ≤ f ε := by
  refine ⟨lieCommProbBound, fun R _ _ ε hε_eq ↦ ?_⟩
  have hε_pos : 0 < ε := by
    rw [← hε_eq]
    exact_mod_cast commProb_pos R
  exact cor_commuting_explicit hε_pos hε_eq.ge

/-! ### 7. Quantitative Converse and Non-Abelian Finite Witnesses -/

/-- Quantitative converse to Theorem 1.1 (`main.tex:139`): if a finite Lie ring `L` admits a Lie
ideal `D : LieIdeal ℤ L` with `D.toAddSubgroup.index ≤ M` and
`Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤ K` (`1 ≤ M`, `1 ≤ K`), then
`(1 : ℚ) / ((M : ℚ) ^ 2 * (K : ℚ)) ≤ LieRing.commProb L`. -/
theorem lieRing_commProb_ge_of_ideal_index_and_commutator_le
    {L : Type*} [LieRing L] [Finite L] (D : LieIdeal ℤ L) {M K : ℕ}
    (hM1 : 1 ≤ M) (hK1 : 1 ≤ K)
    (hM : D.toAddSubgroup.index ≤ M)
    (hK : Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) ≤ K) :
    (1 : ℚ) / ((M : ℚ) ^ 2 * (K : ℚ)) ≤ LieRing.commProb L := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite D
  have hD_le_cent : ∀ d : D,
      Nat.card D ≤
        Nat.card (LieRing.centralizer ({(d : L)} : Set L)) *
          Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) := by
    intro d
    let ad : D →+ ↥(⁅D, D⁆ : LieIdeal ℤ L) :=
      { toFun := fun y ↦ ⟨⁅(d : L), (y : L)⁆, LieSubmodule.lie_mem_lie d.2 y.2⟩
        map_zero' := Subtype.ext (lie_zero _)
        map_add' := fun y₁ y₂ ↦ Subtype.ext (lie_add _ _ _) }
    let embKer : ad.ker → LieRing.centralizer ({(d : L)} : Set L) :=
      fun y ↦ ⟨(y.1 : L), LieRing.mem_centralizer_singleton_iff.mpr
        (congrArg (Subtype.val : ↥(⁅D, D⁆ : LieIdeal ℤ L) → L) y.2)⟩
    have hembKer_inj : Function.Injective embKer :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : LieRing.centralizer ({(d : L)} : Set L) → L) h))
    let embQuot : (D ⧸ ad.ker) → ↥(⁅D, D⁆ : LieIdeal ℤ L) :=
      fun q ↦ (QuotientAddGroup.quotientKerEquivRange ad q : ↥(⁅D, D⁆ : LieIdeal ℤ L))
    have hembQuot_inj : Function.Injective embQuot :=
      Subtype.val_injective.comp (QuotientAddGroup.quotientKerEquivRange ad).injective
    calc
      Nat.card D = Nat.card ad.ker * ad.ker.index := (AddSubgroup.card_mul_index ad.ker).symm
      _ ≤ Nat.card (LieRing.centralizer ({(d : L)} : Set L)) *
            Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) :=
          Nat.mul_le_mul (Nat.card_le_card_of_injective embKer hembKer_inj)
            (Nat.card_le_card_of_injective embQuot hembQuot_inj)
  have hsum_D :
      (∑ d : D, Nat.card (LieRing.centralizer ({(d : L)} : Set L))) ≤
        ∑ x : L, Nat.card (LieRing.centralizer ({x} : Set L)) := by
    have hinj : Function.Injective (Subtype.val : D → L) := Subtype.val_injective
    have himg :
        (∑ x ∈ Finset.univ.image (Subtype.val : D → L),
          Nat.card (LieRing.centralizer ({x} : Set L))) =
          ∑ d : D, Nat.card (LieRing.centralizer ({(d : L)} : Set L)) :=
      Finset.sum_image fun _ _ _ _ h ↦ hinj h
    rw [← himg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hD_sq :
      (Nat.card D) ^ 2 ≤
        Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } *
          Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) := by
    calc
      (Nat.card D) ^ 2 = ∑ _ : D, Nat.card D := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, sq]
      _ ≤ ∑ d : D, (Nat.card (LieRing.centralizer ({(d : L)} : Set L)) *
            Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L)) :=
          Finset.sum_le_sum fun d _ ↦ hD_le_cent d
      _ = (∑ d : D, Nat.card (LieRing.centralizer ({(d : L)} : Set L))) *
            Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ x : L, Nat.card (LieRing.centralizer ({x} : Set L))) *
            Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) :=
          Nat.mul_le_mul_right _ hsum_D
      _ = Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } *
            Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L) := by
          rw [LieRing.card_commutingPairs_eq_sum_card_centralizer]
  have hL_sq :
      (Nat.card L) ^ 2 ≤
        Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } * (M ^ 2 * K) := by
    have hcard_D_eq : Nat.card D = Nat.card D.toAddSubgroup := rfl
    calc
      (Nat.card L) ^ 2 = (Nat.card D * D.toAddSubgroup.index) ^ 2 := by
        rw [hcard_D_eq, AddSubgroup.card_mul_index D.toAddSubgroup]
      _ = (Nat.card D) ^ 2 * (D.toAddSubgroup.index) ^ 2 := mul_pow _ _ 2
      _ ≤ (Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } *
            Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ L)) * M ^ 2 :=
          Nat.mul_le_mul hD_sq (Nat.pow_le_pow_left hM 2)
      _ ≤ (Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } * K) * M ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
      _ = Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } * (M ^ 2 * K) := by ring
  have hL_pos : (0 : ℚ) < (Nat.card L : ℚ) := Nat.cast_pos.mpr Finite.card_pos
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
  have hden1 : (0 : ℚ) < (M : ℚ) ^ 2 * (K : ℚ) := mul_pos (sq_pos_of_pos hM_pos) hK_pos
  have hden2 : (0 : ℚ) < (Nat.card L : ℚ) ^ 2 := sq_pos_of_pos hL_pos
  rw [LieRing.commProb_def, div_le_div_iff₀ hden1 hden2]
  have hL_sq_rat :
      ((Nat.card L : ℚ) ^ 2) ≤
        (Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } : ℚ) * ((M : ℚ) ^ 2 * (K : ℚ)) := by
    exact_mod_cast hL_sq
  linarith

/-- Quantitative converse to Corollary 1.2 (`main.tex:139`): if a finite non-unital ring `R`
admits a Lie ideal `D : LieIdeal ℤ R` (with respect to `LieRing.ofNonUnitalRing R`) with
`D.toAddSubgroup.index ≤ M` and `Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ R) ≤ K` (`1 ≤ M`, `1 ≤ K`),
then `(1 : ℚ) / ((M : ℚ) ^ 2 * (K : ℚ)) ≤ _root_.commProb R`. -/
theorem ring_commProb_ge_of_lieIdeal_index_and_commutator_le
    {R : Type*} [NonUnitalRing R] [Finite R] {M K : ℕ}
    (hM1 : 1 ≤ M) (hK1 : 1 ≤ K) :
    let _ : LieRing R := LieRing.ofNonUnitalRing R
    ∀ D : LieIdeal ℤ R,
      D.toAddSubgroup.index ≤ M →
      Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ R) ≤ K →
      (1 : ℚ) / ((M : ℚ) ^ 2 * (K : ℚ)) ≤ _root_.commProb R := by
  intro instLie D hM hK
  rw [← Ring.commProb_eq_lieRing_commProb R]
  exact @lieRing_commProb_ge_of_ideal_index_and_commutator_le R instLie _ D M K hM1 hK1 hM hK

/-- Concrete non-abelian finite witness on `Matrix (Fin 2) (Fin 2) (ZMod 2)`:
it is non-commutative, has commuting probability strictly in `(0, 1)`, and satisfies the
conclusion of Corollary 1.2 with `D = ⊤` (`index = 1`) and
`Nat.card ↥(⁅(⊤ : LieIdeal ℤ _), ⊤⁆) ≤ 16`. -/
theorem matrix_fin_two_zmod_two_commProb_witness :
    let _ : LieRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      LieRing.ofNonUnitalRing (Matrix (Fin 2) (Fin 2) (ZMod 2))
    ¬ IsMulCommutative (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      (0 : ℚ) < _root_.commProb (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      _root_.commProb (Matrix (Fin 2) (Fin 2) (ZMod 2)) < 1 ∧
      ∃ D : LieIdeal ℤ (Matrix (Fin 2) (Fin 2) (ZMod 2)),
        D.toAddSubgroup.index = 1 ∧
          Nat.card ↥(⁅D, D⁆ : LieIdeal ℤ (Matrix (Fin 2) (Fin 2) (ZMod 2))) ≤ 16 := by
  let _ : LieRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    LieRing.ofNonUnitalRing (Matrix (Fin 2) (Fin 2) (ZMod 2))
  refine ⟨Matrix.not_isMulCommutative_fin_two_zmod_two,
    Matrix.commProb_fin_two_zmod_two_mem_Ioo.1,
    Matrix.commProb_fin_two_zmod_two_mem_Ioo.2,
    ⊤, AddSubgroup.index_top, ?_⟩
  have hle : Nat.card ↥(⁅(⊤ : LieIdeal ℤ (Matrix (Fin 2) (Fin 2) (ZMod 2))),
      (⊤ : LieIdeal ℤ (Matrix (Fin 2) (Fin 2) (ZMod 2)))⁆ :
        LieIdeal ℤ (Matrix (Fin 2) (Fin 2) (ZMod 2))) ≤
      Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Finite.card_subtype_le _
  have hcard16 : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact hle.trans hcard16.le

end Papers.arxiv_2307_12633
