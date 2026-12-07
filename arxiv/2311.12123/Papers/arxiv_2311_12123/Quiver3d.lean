module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.HallAlgebra.FramedQuiver
public import PaperLib.RepresentationTheory.Quiver.FramedMoment
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2311_12123.CoulombSpectrum
public import Papers.arxiv_2311_12123.IrregularHitchin
public import TauCeti.Algebra.Lie.GeneralLinear.NilpotentOrbit
public import TauCeti.Combinatorics.Enumerative.Partition.ColumnSquares
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.Combinatorics.Quiver.Line

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Quiver Gauge Theories, Mirrors, and Reductions
Formalizes the 3d $\mathcal{N}=4$ linear and star-shaped quiver gauge theories in Sections 2.4,
3.3, and Appendix A of Beem--Martone--Sacchi--Singh--Stedman (`arXiv:2311.12123v2`), on canonical
`Quiver`, `TauCeti.LineQuiver`, `Quiver.nakajimaExpectedDim`, `TauCeti.AugmentedQuiver`,
`Nat.Partition`, `LieAlgebra.SpecialLinear.sl`, and `Matrix.SpecialLinearGroup` carriers.
## Source correspondence (`main.tex`, `arXiv:2311.12123v2`)
- Appendix A (`app:Trhosigma`, L3149--3255): `two_mul_titsForm_lineQuiver`, `tRhoSigmaFlavor`,
  `tRhoSigmaGaugeInt`, `tRhoSigma_excess`, `tRhoSigma_isBalanced_iff`,
  `tRhoSigma_balanced_run_of_count`, `tRhoSigma_higgsDim_eq`,
  `tRhoSigma_higgsDim_eq_nilpotentOrbit_sub`, `tRhoSigma_augmentedQuiver_titsForm`,
  `tRhoSigma_coulombDim_eq`, `tRhoSigma_mirror_dims`, `tSuN_*`, `slNilpotentCone`.
- Section 3.3 (`uglyduality`, L1592--1610): `IsGoodNode`, `IsBalancedNode`, `IsUglyNode`,
  `monopoleRCharge`, `uglyDuality_dims`.
- Section 2.4.1 (`fig:3dmirrnkp`, `fig:3dmirrnkn`, L539--808): `UnitaryQuiver`,
  `UnitaryQuiver.OrientedVertex`, `MirrorGtVertex`, `mirrorQuiverGt`, `MirrorLtVertex`,
  `mirrorQuiverLt`.
- Section 2.4.2 (`eq:par3dred`, `3dbNkg0`, `3dbNkl0`, L810--990): `typeI3dRedPartition`,
  `typeI3dRedFreeHypers`, `typeI3dRedFreeHypers_eq_mirror`, `GaugeGroupKind`, `MixedGaugeNode`,
  `typeI3dRedQuiverGt`, `typeI3dRedQuiverLt`, `typeI3dRedQuiver_coprime_ranks_eq`.
## Source notes
- L3194 (`erratum_L3194_dominance_order_counterexample`): $\sigma^T < \rho$ vs $\rho < \sigma^T$.
- L3234 (`erratum_L3234_nilpotentCone_SL_empty`):
  $SL(N,\mathbb{C})$ vs $\mathfrak{sl}_N(\mathbb{C})$.
- L703 (`erratum_L703_tailA_junction_counterexample`):
  $\mathfrak{u}(N-\nu-1)$ vs $\mathfrak{u}(N-\mu-1)$.
-/

public section
namespace Papers.arxiv_2311_12123
open scoped BigOperators
open TauCeti.DoubledQuiver (OrientedQuiver)

/-! ### 1. Appendix A: Linear Quivers `T_ρ^σ(su(N))` -/

section LinearQuiver
private theorem lineQuiver_card_hom (n : ℕ) (a b : TauCeti.LineQuiver n) :
    Fintype.card (a ⟶ b) = if ((OrientedQuiver.vertexEquiv _ _).symm a).val + 1 =
        ((OrientedQuiver.vertexEquiv _ _).symm b).val then 1 else 0 := by
  rw [Fintype.card_eq_nat_card]; split_ifs with h
  · obtain ⟨e⟩ := (TauCeti.LineQuiver.nonempty_hom_iff a b).mpr h
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨e⟩⟩
  · exact @Nat.card_of_isEmpty _ ⟨fun e ↦ h ((TauCeti.LineQuiver.nonempty_hom_iff a b).mp ⟨e⟩)⟩
private theorem sum_lineQuiver_eq_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    (∑ a : TauCeti.LineQuiver n, g ((OrientedQuiver.vertexEquiv _ _).symm a).val) =
      ∑ k ∈ Finset.range n, g k := by
  rw [← (OrientedQuiver.vertexEquiv _ _ : Fin n ≃ TauCeti.LineQuiver n).sum_comp]
  simp only [Equiv.symm_apply_apply]; exact Fin.sum_univ_eq_sum_range g n
/-- Polarized Tits form identity on `TauCeti.LineQuiver n` for `f : ℕ → ℤ` vanishing at `0` and
`n + 1`: `2 * titsForm = ∑ k ∈ range (n + 1), (f (k + 1) - f k) ^ 2`. -/
theorem two_mul_titsForm_lineQuiver (n : ℕ) (f : ℕ → ℤ)
    (hf0 : f 0 = 0) (hfn : f (n + 1) = 0) :
    2 * TauCeti.titsForm (TauCeti.LineQuiver n)
        (fun a ↦ f (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1)) =
      ∑ k ∈ Finset.range (n + 1), (f (k + 1) - f k) ^ 2 := by
  rw [Quiver.titsForm_eq_gaugeDim_sub_repSpaceDim, Quiver.gaugeDim_apply,
    Quiver.repSpaceDim_apply, sum_lineQuiver_eq_range n (fun k ↦ f (k + 1) * f (k + 1))]
  have hinner : ∀ a : TauCeti.LineQuiver n, (∑ b : TauCeti.LineQuiver n,
      (Fintype.card (a ⟶ b) : ℤ) * (f (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1) *
        f (((OrientedQuiver.vertexEquiv _ _).symm b).val + 1))) =
      f (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1) *
        f (((OrientedQuiver.vertexEquiv _ _).symm a).val + 2) := fun a ↦ by
    let e : Fin n ≃ TauCeti.LineQuiver n := OrientedQuiver.vertexEquiv _ _
    simp only [lineQuiver_card_hom]
    by_cases hlt : (e.symm a).val + 1 < n
    · have hval : (e.symm (e ⟨(e.symm a).val + 1, hlt⟩)).val = (e.symm a).val + 1 :=
        congrArg Fin.val (e.symm_apply_apply _)
      rw [Finset.sum_eq_single (e ⟨(e.symm a).val + 1, hlt⟩)
        (fun b _ hne ↦ by
          have hne' : (e.symm a).val + 1 ≠ (e.symm b).val :=
            fun h ↦ hne (e.symm.injective (Fin.ext (h.symm.trans hval.symm)))
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne' h).elim), Nat.cast_zero, zero_mul])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hval.symm).elim), hval, Nat.cast_one, one_mul]
    · rw [Finset.sum_eq_zero fun b _ ↦ by
          have hne' : (e.symm a).val + 1 ≠ (e.symm b).val := by have := (e.symm b).isLt; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne' h).elim), Nat.cast_zero, zero_mul],
        show (e.symm a).val + 2 = n + 1 by have := (e.symm a).isLt; omega, hfn, mul_zero]
  simp_rw [hinner, sum_lineQuiver_eq_range n (fun k ↦ f (k + 1) * f (k + 2))]
  rw [Finset.sum_congr rfl fun _ _ ↦ (sq _).symm]
  simp_rw [show ∀ k, (f (k + 1) - f k) ^ 2 = f (k + 1) ^ 2 + f k ^ 2 - 2 * (f k * f (k + 1)) from
    fun _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_range_succ (f := fun k ↦ f (k + 1) ^ 2), hfn, zero_pow two_ne_zero, add_zero,
    Finset.sum_range_succ' (f := fun k ↦ f k ^ 2), hf0, zero_pow two_ne_zero, add_zero,
    Finset.sum_range_succ' (f := fun k ↦ f k * f (k + 1)), hf0, zero_mul, add_zero]; ring

end LinearQuiver

section TRhoSigma

/-- Flavor rank `M_{L - i} = k_i = σ.parts.count i` of $T_\rho^\sigma(\mathfrak{su}(N))$. -/
def tRhoSigmaFlavor {N : ℕ} (σ : Nat.Partition N) (i : ℕ) : ℕ := σ.parts.count i
theorem tRhoSigmaFlavor_def {N : ℕ} (σ : Nat.Partition N) (i : ℕ) :
    tRhoSigmaFlavor σ i = σ.parts.count i := by rfl
/-- Signed gauge rank `N_{L - i}` of $T_\rho^\sigma(\mathfrak{su}(N))$ (`eq:quiverTrhosigmaSUN`). -/
def tRhoSigmaGaugeInt {N : ℕ} (ρ σ : Nat.Partition N) (i : ℕ) : ℤ :=
  (((ρ.parts.sort (· ≥ ·)).drop i).sum : ℤ) -
    ∑ j ∈ Finset.Icc (i + 1) N, ((j - i : ℕ) : ℤ) * (σ.parts.count j : ℤ)
theorem tRhoSigmaGaugeInt_def {N : ℕ} (ρ σ : Nat.Partition N) (i : ℕ) :
    tRhoSigmaGaugeInt ρ σ i = (((ρ.parts.sort (· ≥ ·)).drop i).sum : ℤ) -
      ∑ j ∈ Finset.Icc (i + 1) N, ((j - i : ℕ) : ℤ) * (σ.parts.count j : ℤ) := by rfl
private theorem sum_Icc_sub_mul_count_aux (s : Multiset ℕ) (N i : ℕ) (hs : ∀ x ∈ s, x ≤ N) :
    (∑ j ∈ Finset.Icc (i + 1) N, (j - i) * s.count j) = (s.map (· - i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.sum_cons,
      ← ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))]
    rw [Finset.sum_congr rfl fun j _ ↦ show (j - i) * (a ::ₘ s).count j =
        (if j = a then j - i else 0) + (j - i) * s.count j from by
          rw [Multiset.count_cons]; by_cases hja : j = a <;> simp [hja, mul_add, add_comm],
      Finset.sum_add_distrib]; congr 1
    by_cases hia : i + 1 ≤ a
    · rw [Finset.sum_eq_single a (fun j _ hne ↦ by simp [hne])
        (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hia, ha⟩)).elim)]; simp
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; exact ite_eq_right_iff.mpr fun h ↦ by omega]; omega
private theorem boxesUpToCol_add_sum_sub {N : ℕ} (σ : Nat.Partition N) (i : ℕ) :
    boxesUpToCol σ i + (σ.parts.map (· - i)).sum = N := by
  rw [boxesUpToCol_def, ← Multiset.sum_map_add,
    show σ.parts.map (fun x ↦ min i x + (x - i)) = σ.parts from by
      conv_rhs => rw [← Multiset.map_id σ.parts]
      exact Multiset.map_congr rfl fun x _ ↦ by dsimp; omega, σ.parts_sum]
private theorem card_parts_pos_of_pos {N : ℕ} (hN : 0 < N) (ρ : Nat.Partition N) :
    1 ≤ ρ.parts.card := by
  by_contra h0; have := ρ.parts_sum
  rw [Multiset.card_eq_zero.mp (by omega : ρ.parts.card = 0), Multiset.sum_zero] at this; omega
/-- Key identity: `tRhoSigmaGaugeInt ρ σ i = boxesUpToCol σ i - ((ρSorted).take i).sum`. -/
theorem tRhoSigmaGaugeInt_eq_boxes_sub {N : ℕ} (ρ σ : Nat.Partition N) (i : ℕ) :
    tRhoSigmaGaugeInt ρ σ i =
      (boxesUpToCol σ i : ℤ) - (((ρ.parts.sort (· ≥ ·)).take i).sum : ℤ) := by
  rw [tRhoSigmaGaugeInt_def]
  have hdrop : ((ρ.parts.sort (· ≥ ·)).take i).sum + ((ρ.parts.sort (· ≥ ·)).drop i).sum = N := by
    rw [← List.sum_append, List.take_append_drop, Nat.Partition.sum_sort_parts]
  have hsub : (∑ j ∈ Finset.Icc (i + 1) N, ((j - i : ℕ) : ℤ) * (σ.parts.count j : ℤ)) =
      ((σ.parts.map (· - i)).sum : ℤ) := by
    rw [← sum_Icc_sub_mul_count_aux σ.parts N i (fun _ hx ↦ Nat.Partition.le_of_mem_parts hx),
      Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  have := boxesUpToCol_add_sum_sub σ i; rw [hsub]; omega
@[simp] theorem tRhoSigmaGaugeInt_zero {N : ℕ} (ρ σ : Nat.Partition N) :
    tRhoSigmaGaugeInt ρ σ 0 = 0 := by simp [tRhoSigmaGaugeInt_eq_boxes_sub]
/-- At `i ≥ ρ.parts.card`, `tRhoSigmaGaugeInt ρ σ i = boxesUpToCol σ i - N`. -/
theorem tRhoSigmaGaugeInt_of_card_le {N : ℕ} (ρ σ : Nat.Partition N) {i : ℕ}
    (hi : ρ.parts.card ≤ i) :
    tRhoSigmaGaugeInt ρ σ i = (boxesUpToCol σ i : ℤ) - (N : ℤ) := by
  rw [tRhoSigmaGaugeInt_eq_boxes_sub, List.take_of_length_le (by simpa using hi),
    Nat.Partition.sum_sort_parts]
/-- Dominance characterization: `(∀ i, 0 ≤ tRhoSigmaGaugeInt ρ σ i) ↔ σ.conjugate.Dominates ρ`. -/
theorem tRhoSigmaGaugeInt_nonneg_iff_dominates {N : ℕ} (ρ σ : Nat.Partition N) :
    (∀ i : ℕ, 0 ≤ tRhoSigmaGaugeInt ρ σ i) ↔ σ.conjugate.Dominates ρ := by
  rw [Nat.Partition.dominates_iff]; refine forall_congr' fun i ↦ ?_
  rw [tRhoSigmaGaugeInt_eq_boxes_sub, ← boxesUpToCol_eq_sum_conjugate σ i]; omega
/-- Bounded-index dominance characterization (`1 ≤ i ≤ ρ.parts.card`). -/
theorem tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates {N : ℕ} (ρ σ : Nat.Partition N) :
    (∀ i, 1 ≤ i → i ≤ ρ.parts.card → 0 ≤ tRhoSigmaGaugeInt ρ σ i) ↔ σ.conjugate.Dominates ρ := by
  rw [← tRhoSigmaGaugeInt_nonneg_iff_dominates]; refine ⟨fun h i ↦ ?_, fun h i _ _ ↦ h i⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rcases le_or_gt i ρ.parts.card with hle | hgt
    · exact h i hi hle
    · rcases Nat.eq_zero_or_pos ρ.parts.card with hc0 | hcpos
      · have hN0 : N = 0 := by rw [← ρ.parts_sum, Multiset.card_eq_zero.mp hc0, Multiset.sum_zero]
        subst hN0; rw [tRhoSigmaGaugeInt_of_card_le ρ σ (by omega), boxesUpToCol_def,
          Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero σ.card_parts_le)]; simp
      · have hL := h ρ.parts.card hcpos le_rfl
        rw [tRhoSigmaGaugeInt_of_card_le ρ σ le_rfl] at hL
        rw [tRhoSigmaGaugeInt_of_card_le ρ σ hgt.le]; have := boxesUpToCol_mono σ hgt.le; omega
/-- Under `σ.conjugate.Dominates ρ`, `boxesUpToCol σ ρ.parts.card = N`. -/
theorem boxesUpToCol_card_eq_of_dominates {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) : boxesUpToCol σ ρ.parts.card = N := by
  have hge := (tRhoSigmaGaugeInt_nonneg_iff_dominates ρ σ).mpr hdom ρ.parts.card
  rw [tRhoSigmaGaugeInt_of_card_le ρ σ le_rfl] at hge
  have := boxesUpToCol_le_N σ ρ.parts.card; omega
/-- Under `σ.conjugate.Dominates ρ`, every part of `σ` is at most `ρ.parts.card`. -/
theorem mem_parts_le_card_of_dominates {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) {s : ℕ} (hs : s ∈ σ.parts) : s ≤ ρ.parts.card := by
  have := boxesUpToCol_card_eq_of_dominates hdom; have := boxesUpToCol_add_sum_sub σ ρ.parts.card
  have hsub0 : (σ.parts.map (· - ρ.parts.card)).sum = 0 := by omega
  have := hsub0 ▸ Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨s, hs, rfl⟩); omega
/-- Under `σ.conjugate.Dominates ρ`, the boundary value `tRhoSigmaGaugeInt ρ σ L` vanishes. -/
theorem tRhoSigmaGaugeInt_card_eq_zero {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) : tRhoSigmaGaugeInt ρ σ ρ.parts.card = 0 := by
  rw [tRhoSigmaGaugeInt_of_card_le ρ σ le_rfl, boxesUpToCol_card_eq_of_dominates hdom, sub_self]
/-- Strict dominance `σ.conjugate.StrictlyDominates ρ` guarantees a strictly positive gauge rank. -/
theorem exists_tRhoSigmaGaugeInt_pos_of_strictlyDominates {N : ℕ} {ρ σ : Nat.Partition N}
    (hstrict : σ.conjugate.StrictlyDominates ρ) :
    ∃ i, 1 ≤ i ∧ i ≤ ρ.parts.card - 1 ∧ 0 < tRhoSigmaGaugeInt ρ σ i := by
  obtain ⟨hdom, hne⟩ := Nat.Partition.strictlyDominates_iff.mp hstrict
  by_contra hall; push Not at hall
  refine hne (hdom.antisymm (Nat.Partition.dominates_iff.mpr fun i ↦ ?_))
  have hnn := (tRhoSigmaGaugeInt_nonneg_iff_dominates ρ σ).mpr hdom i
  have hi : tRhoSigmaGaugeInt ρ σ i = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rcases le_or_gt i (ρ.parts.card - 1) with hle | hgt
      · have := hall i hi hle; omega
      · rw [tRhoSigmaGaugeInt_of_card_le ρ σ (by omega)]
        have := le_antisymm (boxesUpToCol_le_N σ i)
          ((boxesUpToCol_card_eq_of_dominates hdom).symm.trans_le (boxesUpToCol_mono σ (by omega)))
        omega
  rw [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_eq_sum_conjugate σ i] at hi; omega
private theorem boxesUpToCol_succ_sub {N : ℕ} (σ : Nat.Partition N) (i : ℕ) :
    boxesUpToCol σ (i + 1) = boxesUpToCol σ i + (σ.parts.filter (i < ·)).card := by
  rw [boxesUpToCol_eq_sum_range_filter, boxesUpToCol_eq_sum_range_filter, Finset.sum_range_succ]
private theorem card_filter_pred_lt_eq_count_add {N : ℕ} (σ : Nat.Partition N) {i : ℕ}
    (hi : 1 ≤ i) :
    (σ.parts.filter (i - 1 < ·)).card = σ.parts.count i + (σ.parts.filter (i < ·)).card := by
  suffices ∀ s : Multiset ℕ, (s.filter (i - 1 < ·)).card = s.count i + (s.filter (i < ·)).card from
    this σ.parts
  intro s; induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons, Multiset.count_cons]
    rcases lt_trichotomy a i with hlt | rfl | hgt
    · simp [show ¬(i - 1 < a) by omega, show ¬(i = a) by omega, show ¬(i < a) by omega, ih]
    · simp [show a - 1 < a by omega, ih]; omega
    · simp [show i - 1 < a by omega, show ¬(i = a) by omega, hgt, ih]; omega
private theorem sum_take_succ_eq {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k]! := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
    List.sum_singleton, getElem!_pos l k hk]
private theorem sum_list_eq_sum_range_getElem (l : List ℕ) :
    l.sum = ∑ k ∈ Finset.range l.length, l[k]! := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]; simp [add_comm]
/-- Fundamental hypermultiplet count `Nf(L - i)` in $T_\rho^\sigma(\mathfrak{su}(N))$. -/
def tRhoSigmaQuiverFlavorInt {N : ℕ} (ρ σ : Nat.Partition N) (i : ℕ) : ℤ :=
  (if i + 1 ≤ ρ.parts.card - 1 then tRhoSigmaGaugeInt ρ σ (i + 1) else 0) +
    (if 1 ≤ i - 1 then tRhoSigmaGaugeInt ρ σ (i - 1) else 0) + (tRhoSigmaFlavor σ i : ℤ)
theorem tRhoSigmaQuiverFlavorInt_def {N : ℕ} (ρ σ : Nat.Partition N) (i : ℕ) :
    tRhoSigmaQuiverFlavorInt ρ σ i =
      (if i + 1 ≤ ρ.parts.card - 1 then tRhoSigmaGaugeInt ρ σ (i + 1) else 0) +
        (if 1 ≤ i - 1 then tRhoSigmaGaugeInt ρ σ (i - 1) else 0) + (tRhoSigmaFlavor σ i : ℤ) := by
  rfl
/-- Exact quiver excess formula at `1 ≤ i ≤ L - 1`, including the boundary term at `i = L - 1`. -/
theorem tRhoSigma_excess_general {N : ℕ} (ρ σ : Nat.Partition N) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ ρ.parts.card - 1) :
    tRhoSigmaQuiverFlavorInt ρ σ i - 2 * tRhoSigmaGaugeInt ρ σ i =
      (((ρ.parts.sort (· ≥ ·))[i - 1]! : ℕ) : ℤ) - (((ρ.parts.sort (· ≥ ·))[i]! : ℕ) : ℤ) +
        (if i = ρ.parts.card - 1 then (N : ℤ) - (boxesUpToCol σ ρ.parts.card : ℤ) else 0) := by
  have hlen : (ρ.parts.sort (· ≥ ·)).length = ρ.parts.card := Multiset.length_sort _
  have htake1 : ((ρ.parts.sort (· ≥ ·)).take i).sum =
      ((ρ.parts.sort (· ≥ ·)).take (i - 1)).sum + (ρ.parts.sort (· ≥ ·))[i - 1]! := by
    simpa [Nat.sub_add_cancel hi₁] using sum_take_succ_eq (l := ρ.parts.sort (· ≥ ·)) (k := i - 1)
      (by omega)
  have htake2 := sum_take_succ_eq (l := ρ.parts.sort (· ≥ ·)) (k := i) (by omega)
  have hbox1 : boxesUpToCol σ i = boxesUpToCol σ (i - 1) + (σ.parts.filter (i - 1 < ·)).card := by
    simpa [Nat.sub_add_cancel hi₁] using boxesUpToCol_succ_sub σ (i - 1)
  have hbox2 := boxesUpToCol_succ_sub σ i; have hcnt := card_filter_pred_lt_eq_count_add σ hi₁
  have hex : tRhoSigmaGaugeInt ρ σ (i + 1) + tRhoSigmaGaugeInt ρ σ (i - 1) +
      (tRhoSigmaFlavor σ i : ℤ) - 2 * tRhoSigmaGaugeInt ρ σ i =
      (((ρ.parts.sort (· ≥ ·))[i - 1]! : ℕ) : ℤ) - (((ρ.parts.sort (· ≥ ·))[i]! : ℕ) : ℤ) := by
    simp only [tRhoSigmaGaugeInt_eq_boxes_sub, tRhoSigmaFlavor_def]; omega
  rw [tRhoSigmaQuiverFlavorInt_def,
    show (if 1 ≤ i - 1 then tRhoSigmaGaugeInt ρ σ (i - 1) else 0) =
      tRhoSigmaGaugeInt ρ σ (i - 1) from by rcases i with _ | _ | i <;> simp at hi₁ ⊢]
  by_cases htop : i = ρ.parts.card - 1
  · have hL : tRhoSigmaGaugeInt ρ σ (i + 1) = (boxesUpToCol σ ρ.parts.card : ℤ) - (N : ℤ) := by
      rw [tRhoSigmaGaugeInt_of_card_le ρ σ (by omega), show i + 1 = ρ.parts.card by omega]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ (h htop).elim)]; omega
  · rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ (htop h).elim)]; omega
/-- Exact excess under `σ.conjugate.Dominates ρ`: `Nf(L - i) - 2 * N_{L - i} = ρ_i - ρ_{i+1}`. -/
theorem tRhoSigma_excess {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ ρ.parts.card - 1) :
    tRhoSigmaQuiverFlavorInt ρ σ i - 2 * tRhoSigmaGaugeInt ρ σ i =
      (((ρ.parts.sort (· ≥ ·))[i - 1]! : ℕ) : ℤ) -
        (((ρ.parts.sort (· ≥ ·))[i]! : ℕ) : ℤ) := by
  rw [tRhoSigma_excess_general ρ σ hi₁ hi₂, boxesUpToCol_card_eq_of_dominates hdom]; simp
/-- Every gauge node of $T_\rho^\sigma(\mathfrak{su}(N))$ satisfies `2 * N_{L - i} ≤ Nf(L - i)`. -/
theorem tRhoSigma_good_node {N : ℕ} (ρ σ : Nat.Partition N) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ ρ.parts.card - 1) :
    2 * tRhoSigmaGaugeInt ρ σ i ≤ tRhoSigmaQuiverFlavorInt ρ σ i := by
  have hex := tRhoSigma_excess_general ρ σ hi₁ hi₂
  have hlen : (ρ.parts.sort (· ≥ ·)).length = ρ.parts.card := Multiset.length_sort _
  have hge : (ρ.parts.sort (· ≥ ·))[i]! ≤ (ρ.parts.sort (· ≥ ·))[i - 1]! := by
    rw [getElem!_pos _ (i - 1) (by omega), getElem!_pos _ i (by omega)]
    exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort ρ.parts (· ≥ ·))
      (i - 1) i (by omega) (by omega) (by omega)
  have hbox := boxesUpToCol_le_N σ ρ.parts.card; split_ifs at hex <;> omega
/-- Balance criterion for $T_\rho^\sigma(\mathfrak{su}(N))$ under `σ.conjugate.Dominates ρ`:
node `L - i` is balanced iff `ρ_i = ρ_{i + 1}`. -/
theorem tRhoSigma_isBalanced_iff {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ ρ.parts.card - 1) :
    tRhoSigmaQuiverFlavorInt ρ σ i = 2 * tRhoSigmaGaugeInt ρ σ i ↔
      (ρ.parts.sort (· ≥ ·))[i - 1]! = (ρ.parts.sort (· ≥ ·))[i]! := by
  have := tRhoSigma_excess hdom hi₁ hi₂; omega
private theorem exists_contiguous_run_of_pairwise_ge {l : List ℕ}
    (hp : l.Pairwise (· ≥ ·)) {n : ℕ} (hc : 1 ≤ l.count n) :
    ∃ a, a + l.count n ≤ l.length ∧ ∀ j < l.count n, l[a + j]! = n := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨hrel, hpxs⟩ := List.pairwise_cons.mp hp
    by_cases hxn : x = n
    · subst hxn; refine ⟨0, by simpa using List.count_le_length, fun j hj ↦ ?_⟩
      rcases j with _ | j
      · simp
      · have hlt : j < xs.count x := by simp at hj; omega
        have hjl : j < xs.length := lt_of_lt_of_le hlt List.count_le_length
        rw [zero_add, getElem!_pos (x :: xs) (j + 1) (by simp; omega), List.getElem_cons_succ]
        have hle1 : xs[j] ≤ x := hrel _ (List.getElem_mem hjl)
        by_contra hne
        have hdrop0 : (xs.drop j).count x = 0 := List.count_eq_zero.mpr fun hm ↦ by
          obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hm; rw [List.getElem_drop] at hget
          rcases Nat.eq_zero_or_pos t with rfl | _
          · simp only [add_zero] at hget; omega
          · have := List.pairwise_iff_getElem.mp hpxs j (j + t) hjl (by simp at ht; omega)
              (by omega); omega
        have : xs.count x = (xs.take j).count x + (xs.drop j).count x := by
          rw [← List.count_append, List.take_append_drop]
        have : (xs.take j).count x ≤ j := List.count_le_length.trans (by simp); omega
    · have hcxs : (x :: xs).count n = xs.count n := by
        rw [List.count_cons, beq_false_of_ne hxn]; simp
      rw [hcxs] at hc ⊢; obtain ⟨a, ha, hrun⟩ := ih hpxs hc
      refine ⟨a + 1, by simp; omega, fun j hj ↦ ?_⟩
      rw [show a + 1 + j = (a + j) + 1 by omega,
        getElem!_pos (x :: xs) ((a + j) + 1) (by simp; omega), List.getElem_cons_succ,
        ← getElem!_pos xs (a + j) (by omega)]; exact hrun j hj
/-- Balanced-node Coulomb symmetry run (`eq:symmTrhosigmaSUN`, L3202): each part `n` of
multiplicity `l = ρ.parts.count n ≥ 1` gives `l - 1` consecutive balanced gauge nodes. -/
theorem tRhoSigma_balanced_run_of_count {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) {n : ℕ} (hl : 1 ≤ ρ.parts.count n) :
    ∃ a, a + ρ.parts.count n ≤ ρ.parts.card ∧
      ∀ j, j < ρ.parts.count n - 1 →
        tRhoSigmaQuiverFlavorInt ρ σ (a + j + 1) = 2 * tRhoSigmaGaugeInt ρ σ (a + j + 1) := by
  have hcnt : (ρ.parts.sort (· ≥ ·)).count n = ρ.parts.count n := by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  have hlen : (ρ.parts.sort (· ≥ ·)).length = ρ.parts.card := Multiset.length_sort _
  obtain ⟨a, ha, hrun⟩ := exists_contiguous_run_of_pairwise_ge
    (Multiset.pairwise_sort ρ.parts (· ≥ ·)) (hcnt ▸ hl)
  rw [hcnt, hlen] at ha; rw [hcnt] at hrun
  refine ⟨a, ha, fun j hj ↦ ?_⟩
  rw [tRhoSigma_isBalanced_iff hdom (by omega) (by omega), show a + j + 1 - 1 = a + j by omega,
    hrun j (by omega), show a + j + 1 = a + (j + 1) by omega, hrun (j + 1) (by omega)]
/-- Gauge dimension vector of $T_\rho^\sigma(\mathfrak{su}(N))$. -/
def tRhoSigmaDimVec {N : ℕ} (ρ σ : Nat.Partition N) :
    TauCeti.LineQuiver (ρ.parts.card - 1) → ℤ :=
  fun a ↦ tRhoSigmaGaugeInt ρ σ (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1)
@[simp] theorem tRhoSigmaDimVec_def {N : ℕ} (ρ σ : Nat.Partition N)
    (a : TauCeti.LineQuiver (ρ.parts.card - 1)) :
    tRhoSigmaDimVec ρ σ a =
      tRhoSigmaGaugeInt ρ σ (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1) := by rfl
/-- Framing dimension vector of $T_\rho^\sigma(\mathfrak{su}(N))$. -/
def tRhoSigmaFramingVec {N : ℕ} (ρ σ : Nat.Partition N) :
    TauCeti.LineQuiver (ρ.parts.card - 1) → ℤ :=
  fun a ↦ (tRhoSigmaFlavor σ (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1) : ℤ)
@[simp] theorem tRhoSigmaFramingVec_def {N : ℕ} (ρ σ : Nat.Partition N)
    (a : TauCeti.LineQuiver (ρ.parts.card - 1)) :
    tRhoSigmaFramingVec ρ σ a =
      (tRhoSigmaFlavor σ (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1) : ℤ) := by rfl
private theorem sum_range_mul_sub_succ {L : ℕ} (v s : ℕ → ℤ) (hv0 : v 0 = 0) (hvL : v L = 0) :
    (∑ k ∈ Finset.range L, v (k + 1) * (s k - s (k + 1))) =
      ∑ k ∈ Finset.range L, (v (k + 1) - v k) * s k := by
  rcases L with _ | L
  · simp
  · simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_range_succ, hvL, zero_mul, add_zero, Finset.sum_range_succ', hv0, zero_mul,
      add_zero]
/-- Nakajima complex Higgs branch dimension (`eq:MTsigmarho`): under `σ.conjugate.Dominates ρ`,
`Quiver.nakajimaExpectedDim = ∑ (σ^T)_j^2 - ∑ ρ_j^2 = dim_ℂ (O_{ρ^T} ∩ S_σ)`. -/
theorem tRhoSigma_higgsDim_eq {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) :
    Quiver.nakajimaExpectedDim (TauCeti.LineQuiver (ρ.parts.card - 1))
        (tRhoSigmaDimVec ρ σ) (tRhoSigmaFramingVec ρ σ) =
      ((σ.conjugate.parts.map (fun x : ℕ ↦ x ^ 2)).sum : ℤ) -
        ((ρ.parts.map (fun x : ℕ ↦ x ^ 2)).sum : ℤ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty (TauCeti.LineQuiver (ρ.parts.card - 1)) :=
      ⟨fun a ↦ by have := ((OrientedQuiver.vertexEquiv _ _).symm a).isLt; simp at this⟩
    simp [Quiver.nakajimaExpectedDim_apply, Quiver.nakajimaDefect_apply,
      Quiver.framingPairing_apply, TauCeti.titsForm_def]
  · set L := ρ.parts.card
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel (card_parts_pos_of_pos hN ρ)
    let v : ℕ → ℤ := fun k ↦ tRhoSigmaGaugeInt ρ σ k
    let s : ℕ → ℤ := fun k ↦ ((σ.parts.filter (k < ·)).card : ℤ)
    let r : ℕ → ℤ := fun k ↦ (((ρ.parts.sort (· ≥ ·))[k]! : ℕ) : ℤ)
    have hv0 : v 0 = 0 := tRhoSigmaGaugeInt_zero ρ σ
    have hvL : v L = 0 := tRhoSigmaGaugeInt_card_eq_zero hdom
    have hdiff : ∀ k ∈ Finset.range L, v (k + 1) - v k = s k - r k := fun k hk ↦ by
      rw [Finset.mem_range] at hk; have hlen := Multiset.length_sort (s := ρ.parts) (r := (· ≥ ·))
      have := sum_take_succ_eq (l := ρ.parts.sort (· ≥ ·)) (k := k) (by omega)
      have := boxesUpToCol_succ_sub σ k; simp only [v, s, r, tRhoSigmaGaugeInt_eq_boxes_sub]; omega
    have hflav : ∀ k ∈ Finset.range L, (tRhoSigmaFlavor σ (k + 1) : ℤ) = s k - s (k + 1) :=
      fun k _ ↦ by
        have := card_filter_pred_lt_eq_count_add σ (i := k + 1) (by omega)
        simp only [Nat.add_sub_cancel, tRhoSigmaFlavor_def, s] at this ⊢; omega
    have htits : TauCeti.titsPolarForm (TauCeti.LineQuiver (L - 1)) (tRhoSigmaDimVec ρ σ)
        (tRhoSigmaDimVec ρ σ) = ∑ k ∈ Finset.range L, (s k - r k) ^ 2 := by
      rw [TauCeti.titsPolarForm_def, ← TauCeti.titsForm_def, ← two_mul]
      exact (two_mul_titsForm_lineQuiver (L - 1) v hv0 (by rwa [hL1])).trans
        (by rw [hL1]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hdiff k hk])
    have hfp : Quiver.framingPairing (TauCeti.LineQuiver (L - 1)) (tRhoSigmaDimVec ρ σ)
        (tRhoSigmaFramingVec ρ σ) = ∑ k ∈ Finset.range L, (s k - r k) * s k := by
      rw [Quiver.framingPairing_apply]
      simp only [tRhoSigmaDimVec_def, tRhoSigmaFramingVec_def]
      rw [sum_lineQuiver_eq_range (L - 1)
          (fun k ↦ v (k + 1) * (tRhoSigmaFlavor σ (k + 1) : ℤ)),
        show (∑ k ∈ Finset.range (L - 1), v (k + 1) * (tRhoSigmaFlavor σ (k + 1) : ℤ)) =
          ∑ k ∈ Finset.range L, v (k + 1) * (tRhoSigmaFlavor σ (k + 1) : ℤ) from by
            conv_rhs => rw [← hL1, Finset.sum_range_succ, hL1, hvL, zero_mul, add_zero],
        Finset.sum_congr rfl (fun k hk ↦ by rw [hflav k hk]), sum_range_mul_sub_succ v s hv0 hvL]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hdiff k hk]
    have hsum_s : (∑ k ∈ Finset.range L, s k ^ 2) =
        ((σ.conjugate.parts.map (fun x : ℕ ↦ x ^ 2)).sum : ℤ) := by
      rw [Nat.Partition.sum_map_conjugate_parts σ (fun x : ℕ ↦ x ^ 2) (by norm_num)
        (fun _ hx ↦ mem_parts_le_card_of_dominates hdom hx), Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [s]
    have hsum_r : (∑ k ∈ Finset.range L, r k ^ 2) =
        ((ρ.parts.map (fun x : ℕ ↦ x ^ 2)).sum : ℤ) := by
      have hlen : (ρ.parts.sort (· ≥ ·)).length = L := Multiset.length_sort _
      rw [show (ρ.parts.map (fun x : ℕ ↦ x ^ 2)).sum =
          ((ρ.parts.sort (· ≥ ·)).map (fun x : ℕ ↦ x ^ 2)).sum
          from by rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq],
        sum_list_eq_sum_range_getElem]
      simp only [List.length_map, hlen, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk; dsimp only [r]
      rw [getElem!_pos _ k (by omega), getElem!_pos _ k (by simp [hlen, hk]),
        List.getElem_map, Nat.cast_pow]
    rw [Quiver.nakajimaExpectedDim_eq_two_framingPairing_sub_titsPolarForm, hfp, htits,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← hsum_s, ← hsum_r, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Nilpotent-orbit dimension bridge (`eq:MTsigmarho`): for nilpotent `xρ, xσ ∈ sl_N(ℂ)` with
Jordan partitions `ρ.conjugate` and `σ`, `nakajimaExpectedDim = dim_ℂ O_{ρ^T} - dim_ℂ O_σ`. -/
theorem tRhoSigma_higgsDim_eq_nilpotentOrbit_sub {N : ℕ} (hN : 0 < N)
    {ρ σ : Nat.Partition N} (hdom : σ.conjugate.Dominates ρ)
    (xρ xσ : LieAlgebra.SpecialLinear.sl (Fin N) ℂ)
    (hxρ : IsNilpotent (Matrix.toLinAlgEquiv' (xρ : Matrix (Fin N) (Fin N) ℂ)))
    (hxσ : IsNilpotent (Matrix.toLinAlgEquiv' (xσ : Matrix (Fin N) (Fin N) ℂ)))
    (hJρ : (Module.End.jordanPartition
      (Matrix.toLinAlgEquiv' (xρ : Matrix (Fin N) (Fin N) ℂ)) hxρ).parts = ρ.conjugate.parts)
    (hJσ : (Module.End.jordanPartition
      (Matrix.toLinAlgEquiv' (xσ : Matrix (Fin N) (Fin N) ℂ)) hxσ).parts = σ.parts) :
    Quiver.nakajimaExpectedDim (TauCeti.LineQuiver (ρ.parts.card - 1))
        (tRhoSigmaDimVec ρ σ) (tRhoSigmaFramingVec ρ σ) =
      (Module.finrank ℂ (LinearMap.range
        (LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) xρ)) : ℤ) -
      (Module.finrank ℂ (LinearMap.range
        (LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) xσ)) : ℤ) := by
  have hnC : (Fintype.card (Fin N) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr hN.ne'
  have hdimρ := TauCeti.finrank_range_ad_sl_add_sum_sq_conjugate_parts hnC xρ hxρ
  have hdimσ := TauCeti.finrank_range_ad_sl_add_sum_sq_conjugate_parts hnC xσ hxσ
  have hcast : ∀ {n₁ n₂ : ℕ} (p₁ : n₁.Partition) (p₂ : n₂.Partition),
      p₁.parts = p₂.parts → p₁.conjugate.parts = p₂.conjugate.parts := fun p₁ p₂ hp ↦ by
    have : _ = _ := p₁.parts_sum.symm.trans (hp ▸ p₂.parts_sum)
    subst this; rw [Nat.Partition.ext hp]
  rw [hcast _ _ hJρ, Nat.Partition.conjugate_conjugate, Fintype.card_fin] at hdimρ
  rw [hcast _ _ hJσ, Fintype.card_fin] at hdimσ; rw [tRhoSigma_higgsDim_eq hdom]; omega
/-- Crawley-Boevey augmentation bridge: `2 * (1 - titsForm_aug) = nakajimaExpectedDim`. -/
theorem tRhoSigma_augmentedQuiver_titsForm {N : ℕ} (ρ σ : Nat.Partition N) :
    2 * (1 - TauCeti.titsForm
        (TauCeti.AugmentedQuiver (TauCeti.LineQuiver (ρ.parts.card - 1))
          (fun a ↦ tRhoSigmaFlavor σ (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1)))
        (fun x ↦ Option.elim
          (TauCeti.AugmentedQuiver.optionEquiv
            (fun a ↦ tRhoSigmaFlavor σ (((OrientedQuiver.vertexEquiv _ _).symm a).val + 1)) x)
          1 (tRhoSigmaDimVec ρ σ))) =
      Quiver.nakajimaExpectedDim (TauCeti.LineQuiver (ρ.parts.card - 1))
        (tRhoSigmaDimVec ρ σ) (tRhoSigmaFramingVec ρ σ) := by
  rw [TauCeti.titsForm_augmentedQuiver, Quiver.nakajimaExpectedDim_apply,
    Quiver.nakajimaDefect_apply]
  change 2 * (1 - (1 + TauCeti.titsForm _ _ -
    Quiver.framingPairing _ _ (tRhoSigmaFramingVec ρ σ))) = _; ring
private theorem two_mul_sum_sub_succ_eq {N : ℕ} (τ : Nat.Partition N) (M : ℕ)
    (hτ : ∀ x ∈ τ.parts, x ≤ M + 1) :
    2 * (∑ i ∈ Finset.range M, (τ.parts.map (· - (i + 1))).sum) + N =
      (τ.parts.map (fun x : ℕ ↦ x ^ 2)).sum := by
  have hcomm : (∑ i ∈ Finset.range M, (τ.parts.map (· - (i + 1))).sum) =
      (τ.parts.map fun x ↦ ∑ i ∈ Finset.range M, (x - (i + 1))).sum := by
    clear hτ; induction M with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih, ← Multiset.sum_map_add]
  have hterm : ∀ x ∈ τ.parts, 2 * (∑ i ∈ Finset.range M, (x - (i + 1))) + x = x ^ 2 := fun x hx ↦ by
    have hle : x - 1 ≤ M := by have := hτ x hx; omega
    rw [(Finset.sum_subset (Finset.range_subset_range.mpr hle)
      fun i _ hnot ↦ by rw [Finset.mem_range] at hnot; omega).symm]
    clear hx hτ hle; induction x with
    | zero => simp
    | succ x ih =>
      rcases x with _ | x
      · simp
      · simp only [Nat.add_sub_cancel] at ih ⊢
        rw [Finset.sum_range_succ']; simp only [zero_add, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl fun i _ ↦ (by omega : x + 2 - (i + 1 + 1) = x + 1 - (i + 1))]
        have : (x + 1 + 1) ^ 2 = (x + 1) ^ 2 + 2 * (x + 1) + 1 := by ring
        omega
  rw [hcomm, ← Multiset.map_congr rfl hterm, Multiset.sum_map_add, Multiset.sum_map_mul_left,
    Multiset.map_id', τ.parts_sum]
/-- Coulomb branch dimension (`eq:MTsigmarho`): under `σ.conjugate.Dominates ρ`, twice the sum of
gauge ranks equals `∑ (ρ^T)_j^2 - ∑ σ_j^2 = dim_ℂ (O_{σ^T} ∩ S_ρ)`. -/
theorem tRhoSigma_coulombDim_eq {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) :
    2 * (∑ a : TauCeti.LineQuiver (ρ.parts.card - 1), tRhoSigmaDimVec ρ σ a) =
      ((ρ.conjugate.parts.map (fun x : ℕ ↦ x ^ 2)).sum : ℤ) -
        ((σ.parts.map (fun x : ℕ ↦ x ^ 2)).sum : ℤ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty (TauCeti.LineQuiver (ρ.parts.card - 1)) :=
      ⟨fun a ↦ by have := ((OrientedQuiver.vertexEquiv _ _).symm a).isLt; simp at this⟩
    simp
  · have hL1 : ρ.parts.card - 1 + 1 = ρ.parts.card :=
      Nat.sub_add_cancel (card_parts_pos_of_pos hN ρ)
    have hrefl : ρ.conjugate.conjugate.Dominates ρ := by rw [Nat.Partition.conjugate_conjugate]
    have hterm : ∀ k : ℕ, tRhoSigmaGaugeInt ρ σ (k + 1) =
        ((ρ.conjugate.parts.map (· - (k + 1))).sum : ℤ) -
          ((σ.parts.map (· - (k + 1))).sum : ℤ) := fun k ↦ by
      have := boxesUpToCol_add_sum_sub ρ.conjugate (k + 1)
      have := boxesUpToCol_add_sum_sub σ (k + 1)
      have h3 := boxesUpToCol_eq_sum_conjugate ρ.conjugate (k + 1)
      rw [Nat.Partition.conjugate_conjugate] at h3
      rw [tRhoSigmaGaugeInt_eq_boxes_sub, ← h3]; omega
    simp only [tRhoSigmaDimVec_def]
    rw [sum_lineQuiver_eq_range (ρ.parts.card - 1) (fun k ↦ tRhoSigmaGaugeInt ρ σ (k + 1)),
      Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_sub_distrib,
      ← Nat.cast_sum, ← Nat.cast_sum]
    have := two_mul_sum_sub_succ_eq ρ.conjugate (ρ.parts.card - 1)
      (fun _ hx ↦ hL1.symm ▸ mem_parts_le_card_of_dominates hrefl hx)
    have := two_mul_sum_sub_succ_eq σ (ρ.parts.card - 1)
      (fun _ hx ↦ hL1.symm ▸ mem_parts_le_card_of_dominates hdom hx)
    omega
/-- 3d mirror symmetry dimension exchange for $T_\rho^\sigma(\mathfrak{su}(N)) \leftrightarrow
T_\sigma^\rho(\mathfrak{su}(N))$ (Appendix A, L3214). -/
theorem tRhoSigma_mirror_dims {N : ℕ} {ρ σ : Nat.Partition N}
    (hdom : σ.conjugate.Dominates ρ) :
    Quiver.nakajimaExpectedDim (TauCeti.LineQuiver (ρ.parts.card - 1))
        (tRhoSigmaDimVec ρ σ) (tRhoSigmaFramingVec ρ σ) =
      2 * (∑ a : TauCeti.LineQuiver (σ.parts.card - 1), tRhoSigmaDimVec σ ρ a) ∧
    2 * (∑ a : TauCeti.LineQuiver (ρ.parts.card - 1), tRhoSigmaDimVec ρ σ a) =
      Quiver.nakajimaExpectedDim (TauCeti.LineQuiver (σ.parts.card - 1))
        (tRhoSigmaDimVec σ ρ) (tRhoSigmaFramingVec σ ρ) := by
  have hdom' : ρ.conjugate.Dominates σ := by
    simpa [Nat.Partition.conjugate_conjugate] using hdom.conjugate
  rw [tRhoSigma_higgsDim_eq hdom, tRhoSigma_coulombDim_eq hdom',
    tRhoSigma_coulombDim_eq hdom, tRhoSigma_higgsDim_eq hdom']; exact ⟨rfl, rfl⟩
private theorem conjugate_ones (N : ℕ) :
    (TauCeti.Nat.Partition.ones N).conjugate = Nat.Partition.indiscrete N := by
  rw [← Nat.Partition.sum_sq_conjugate_parts_eq_self_iff, Nat.Partition.conjugate_conjugate,
    TauCeti.Nat.Partition.ones_parts]; simp
private theorem sort_ones (N : ℕ) :
    (TauCeti.Nat.Partition.ones N).parts.sort (· ≥ ·) = List.replicate N 1 := by
  rw [TauCeti.Nat.Partition.ones_parts, ← Multiset.coe_replicate, Multiset.coe_sort]
  exact List.mergeSort_of_pairwise (List.pairwise_replicate.mpr (Or.inr (by decide)))
private theorem ones_dominates_self (N : ℕ) :
    (TauCeti.Nat.Partition.ones N).conjugate.Dominates (TauCeti.Nat.Partition.ones N) := by
  rw [conjugate_ones]; exact Nat.Partition.indiscrete_dominates _
/-- Gauge ranks of $T(\mathfrak{su}(N))$ (`eq:quiverTSUN`): `N - i` for `1 ≤ i ≤ N`. -/
theorem tSuN_gauge_eq {N i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) :
    tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones N) (TauCeti.Nat.Partition.ones N) i =
      ((N - i : ℕ) : ℤ) := by
  rw [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_ones,
    ite_eq_right_iff.mpr (fun h ↦ by omega), sort_ones, List.take_replicate,
    List.sum_replicate, smul_eq_mul, mul_one, min_eq_left hi₂]; omega
/-- Framing ranks of $T(\mathfrak{su}(N))$: `N` at node `i = 1` and `0` elsewhere. -/
theorem tSuN_flavor_eq (N i : ℕ) :
    tRhoSigmaFlavor (TauCeti.Nat.Partition.ones N) i = if i = 1 then N else 0 := by
  rw [tRhoSigmaFlavor_def, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate]
  by_cases h : i = 1 <;> simp [h, eq_comm]
/-- Every gauge node of $T(\mathfrak{su}(N))$ is balanced. -/
theorem tSuN_balanced {N i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N - 1) :
    tRhoSigmaQuiverFlavorInt (TauCeti.Nat.Partition.ones N) (TauCeti.Nat.Partition.ones N) i =
      2 * tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones N) (TauCeti.Nat.Partition.ones N) i := by
  have hc : (TauCeti.Nat.Partition.ones N).parts.card = N := by
    simp [TauCeti.Nat.Partition.ones_parts]
  rw [tRhoSigma_isBalanced_iff (ones_dominates_self N) hi₁ (by rw [hc]; exact hi₂), sort_ones,
    getElem!_pos _ (i - 1) (by simp; omega), getElem!_pos _ i (by simp; omega)]; simp
/-- Complex Higgs branch dimension of $T(\mathfrak{su}(N))$ equals `N * (N - 1)`. -/
theorem tSuN_higgsDim (N : ℕ) :
    Quiver.nakajimaExpectedDim
        (TauCeti.LineQuiver ((TauCeti.Nat.Partition.ones N).parts.card - 1))
        (tRhoSigmaDimVec (TauCeti.Nat.Partition.ones N) (TauCeti.Nat.Partition.ones N))
        (tRhoSigmaFramingVec (TauCeti.Nat.Partition.ones N) (TauCeti.Nat.Partition.ones N)) =
      (N : ℤ) * ((N : ℤ) - 1) := by
  rw [tRhoSigma_higgsDim_eq (ones_dominates_self N), conjugate_ones]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [Nat.Partition.indiscrete_parts hN.ne', TauCeti.Nat.Partition.ones_parts]
    simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_replicate,
      Multiset.sum_replicate, one_pow, smul_eq_mul, mul_one, Nat.cast_pow]; ring
/-- Quaternionic Coulomb branch dimension of $T(\mathfrak{su}(N))$ equals `N * (N - 1) / 2`. -/
theorem tSuN_coulombDim (N : ℕ) :
    2 * (∑ a : TauCeti.LineQuiver ((TauCeti.Nat.Partition.ones N).parts.card - 1),
      tRhoSigmaDimVec (TauCeti.Nat.Partition.ones N) (TauCeti.Nat.Partition.ones N) a) =
      (N : ℤ) * ((N : ℤ) - 1) := by
  rw [← (tRhoSigma_mirror_dims (ones_dominates_self N)).1, tSuN_higgsDim]
/-- Counterexample for Appendix A (line 3194, arXiv:2311.12123v2): `σ^T < ρ` fails goodness on
`N = 3`, `ρ = [2, 1]`, `σ = [3]` (`gauge = -1`), whereas `T(su(2))` satisfies
`σ^T.StrictlyDominates ρ`. -/
theorem erratum_L3194_dominance_order_counterexample :
    (TauCeti.Nat.Partition.singletonSecondRow 1).StrictlyDominates
        (Nat.Partition.indiscrete 3).conjugate ∧
      tRhoSigmaGaugeInt (TauCeti.Nat.Partition.singletonSecondRow 1)
        (Nat.Partition.indiscrete 3) 1 = -1 ∧
    (TauCeti.Nat.Partition.ones 2).conjugate.StrictlyDominates (TauCeti.Nat.Partition.ones 2) ∧
      tRhoSigmaGaugeInt (TauCeti.Nat.Partition.ones 2) (TauCeti.Nat.Partition.ones 2) 1 = 1 := by
  have hconj3 : (Nat.Partition.indiscrete 3).conjugate = TauCeti.Nat.Partition.ones 3 := by
    rw [← conjugate_ones 3, Nat.Partition.conjugate_conjugate]
  refine ⟨?_, ?_, ?_, by rw [tSuN_gauge_eq (by omega) (by omega)]; norm_num⟩
  · rw [hconj3, Nat.Partition.strictlyDominates_iff]
    refine ⟨Nat.Partition.dominates_iff.mpr fun k ↦ by
        rw [TauCeti.Nat.Partition.sort_parts_singletonSecondRow 1, sort_ones 3]
        rcases k with _ | _ | _ | k <;> simp, fun h ↦ by
      have := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
      simp [TauCeti.Nat.Partition.singletonSecondRow_parts,
        TauCeti.Nat.Partition.ones_parts] at this⟩
  · rw [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_indiscrete,
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow 1]; norm_num
  · rw [conjugate_ones 2, Nat.Partition.strictlyDominates_iff]
    refine ⟨Nat.Partition.indiscrete_dominates _, fun h ↦ by
      have := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
      simp [TauCeti.Nat.Partition.ones_parts] at this⟩
/-- Genuine nilpotent cone of $\mathfrak{sl}_N(\mathbb{C})$: traceless matrices with `M ^ N = 0`. -/
def slNilpotentCone (N : ℕ) : Set (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) :=
  {M : LieAlgebra.SpecialLinear.sl (Fin N) ℂ | (M : Matrix (Fin N) (Fin N) ℂ) ^ N = 0}
theorem slNilpotentCone_def (N : ℕ) :
    slNilpotentCone N =
      {M : LieAlgebra.SpecialLinear.sl (Fin N) ℂ | (M : Matrix (Fin N) (Fin N) ℂ) ^ N = 0} := by rfl
/-- Counterexample for Appendix A (line 3234, arXiv:2311.12123v2):
`{M ∈ SL(N, ℂ) | M ^ N = 0}` is empty for every `N ≥ 1` because `det(M) = 1` forces
`det(M ^ N) = 1 ≠ 0`. -/
theorem erratum_L3234_nilpotentCone_SL_empty {N : ℕ} (hN : 1 ≤ N) :
    {M : Matrix.SpecialLinearGroup (Fin N) ℂ | (M : Matrix (Fin N) (Fin N) ℂ) ^ N = 0} = ∅ := by
  ext M; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hpow
  have hdet : Matrix.det ((M : Matrix (Fin N) (Fin N) ℂ) ^ N) = 1 := by
    rw [Matrix.det_pow, M.prop, one_pow]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; rw [hpow, Matrix.det_zero] at hdet; exact zero_ne_one hdet
/-- Repaired Appendix A (line 3234) nilpotent cone witness: for `N ≥ 2`, `slNilpotentCone N`
contains the principal Jordan block `J` with `J ^ N = 0` and `J ^ (N - 1) ≠ 0`. -/
theorem slNilpotentCone_exists_principal {N : ℕ} (hN : 2 ≤ N) :
    ∃ M ∈ slNilpotentCone N, (M : Matrix (Fin N) (Fin N) ℂ) ^ (N - 1) ≠ 0 := by
  let J : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0
  have hmem : J ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ := by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [J, Matrix.diag]
  have hpow : ∀ k (i j : Fin N), (J ^ k) i j = if i.val + k = j.val then 1 else 0 := fun k ↦ by
    induction k with
    | zero => intro i j; simp [Matrix.one_apply, Fin.ext_iff]
    | succ k ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      have htm : ∀ r : Fin N, (J ^ k) i r * J r j =
          if i.val + k = r.val ∧ r.val + 1 = j.val then 1 else 0 := fun r ↦ by
        rw [ih i r]; simp only [J, Matrix.of_apply]
        by_cases h1 : i.val + k = r.val <;> by_cases h2 : r.val + 1 = j.val <;> simp [h1, h2]
      simp_rw [htm]
      by_cases hij : i.val + (k + 1) = j.val
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hij).elim),
          Finset.sum_eq_single (⟨i.val + k, by omega⟩ : Fin N)
            (fun r _ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext h.1.symm)).elim)
            (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
        exact ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, by dsimp; omega⟩).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
        exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  refine ⟨⟨J, hmem⟩, by
      rw [slNilpotentCone_def, Set.mem_ofPred_eq]; ext i j; change (J ^ N) i j = 0
      rw [hpow N i j]; exact ite_eq_right_iff.mpr fun h ↦ by omega, fun h0 ↦ ?_⟩
  have hval := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨N - 1, by omega⟩
  change (J ^ (N - 1)) ⟨0, by omega⟩ ⟨N - 1, by omega⟩ = 0 at hval
  rw [hpow (N - 1), ite_eq_left_iff.mpr (fun h ↦ (h (by simp)).elim)] at hval
  exact one_ne_zero hval

end TRhoSigma

/-! ### 2. Gaiotto--Witten Node Balance and Ugly Duality (`uglyduality`, L1606) -/

section UglyDuality

/-- A unitary gauge node `u(Nc)` with `Nf` flavors is *good* if `2 * Nc ≤ Nf`. -/
def IsGoodNode (Nc Nf : ℕ) : Prop := 2 * Nc ≤ Nf
theorem isGoodNode_iff (Nc Nf : ℕ) : IsGoodNode Nc Nf ↔ 2 * Nc ≤ Nf := Iff.rfl
/-- A unitary gauge node `u(Nc)` with `Nf` flavors is *balanced* if `Nf = 2 * Nc`. -/
def IsBalancedNode (Nc Nf : ℕ) : Prop := Nf = 2 * Nc
theorem isBalancedNode_iff (Nc Nf : ℕ) : IsBalancedNode Nc Nf ↔ Nf = 2 * Nc := Iff.rfl
/-- A unitary gauge node `u(Nc)` with `Nf` flavors is *ugly* if `Nf + 1 = 2 * Nc`. -/
def IsUglyNode (Nc Nf : ℕ) : Prop := Nf + 1 = 2 * Nc
theorem isUglyNode_iff (Nc Nf : ℕ) : IsUglyNode Nc Nf ↔ Nf + 1 = 2 * Nc := Iff.rfl
/-- UV $R$-charge $\Delta = \frac{1}{2}(N_f - 2 N_c + 2)$ of a fundamental monopole operator. -/
def monopoleRCharge (Nc Nf : ℕ) : ℚ := ((Nf : ℚ) - 2 * (Nc : ℚ) + 2) / 2
theorem monopoleRCharge_def (Nc Nf : ℕ) :
    monopoleRCharge Nc Nf = ((Nf : ℚ) - 2 * (Nc : ℚ) + 2) / 2 := by rfl
/-- Ugly duality (`uglyduality`, L1606): for `1 ≤ N`, `u(N) + (2N - 1)F` is ugly (`Δ = 1 / 2`)
and dual to good `u(N - 1) + (2N - 1)F + 1` twisted hyper with identical complex Higgs dimension
`2 * N * (N - 1)` and Coulomb dimension `N`. -/
theorem uglyDuality_dims {N : ℕ} (hN : 1 ≤ N) :
    IsUglyNode N (2 * N - 1) ∧ monopoleRCharge N (2 * N - 1) = 1 / 2 ∧
    IsGoodNode (N - 1) (2 * N - 1) ∧
    Quiver.nakajimaExpectedDim (TauCeti.LineQuiver 1)
        (fun _ ↦ (N : ℤ)) (fun _ ↦ ((2 * N - 1 : ℕ) : ℤ)) =
      Quiver.nakajimaExpectedDim (TauCeti.LineQuiver 1)
        (fun _ ↦ ((N - 1 : ℕ) : ℤ)) (fun _ ↦ ((2 * N - 1 : ℕ) : ℤ)) ∧
    Quiver.nakajimaExpectedDim (TauCeti.LineQuiver 1)
        (fun _ ↦ (N : ℤ)) (fun _ ↦ ((2 * N - 1 : ℕ) : ℤ)) = 2 * (N : ℤ) * ((N : ℤ) - 1) ∧
    N = (N - 1) + 1 := by
  have hdim : ∀ c : ℤ, Quiver.nakajimaExpectedDim (TauCeti.LineQuiver 1)
      (fun _ ↦ c) (fun _ ↦ ((2 * N - 1 : ℕ) : ℤ)) = 2 * (c * ((2 * N - 1 : ℕ) : ℤ) - c * c) :=
    fun c ↦ by
      rw [Quiver.nakajimaExpectedDim_apply, Quiver.nakajimaDefect_apply,
        Quiver.titsForm_eq_gaugeDim_sub_repSpaceDim, Quiver.framingPairing_apply,
        Quiver.gaugeDim_apply, Quiver.repSpaceDim_apply]
      let e : Fin 1 ≃ TauCeti.LineQuiver 1 := OrientedQuiver.vertexEquiv _ _
      have h1 : ∀ f : TauCeti.LineQuiver 1 → ℤ, (∑ a : TauCeti.LineQuiver 1, f a) = f (e 0) :=
        fun f ↦ Finset.sum_eq_single (e 0)
          (fun b _ hne ↦ (hne (e.symm.injective (Fin.ext (by omega)))).elim)
          (fun hm ↦ (hm (Finset.mem_univ _)).elim)
      simp only [h1, lineQuiver_card_hom]; norm_num
  have hc1 : ((2 * N - 1 : ℕ) : ℤ) = 2 * (N : ℤ) - 1 := by omega
  have hc2 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  have hcQ : ((2 * N - 1 : ℕ) : ℚ) = 2 * (N : ℚ) - 1 := by exact_mod_cast hc1
  refine ⟨by rw [isUglyNode_iff]; omega, by rw [monopoleRCharge_def, hcQ]; ring,
    by rw [isGoodNode_iff]; omega, by rw [hdim, hdim, hc1, hc2]; ring,
    by rw [hdim, hc1]; ring, by omega⟩

end UglyDuality

/-! ### 3. Section 2.4.1: General 3d Mirror Quivers (`fig:3dmirrnkp`, `fig:3dmirrnkn`) -/

section MirrorQuivers3d

/-- A 3d $\mathcal{N}=4$ unitary quiver gauge theory with gauge ranks `rank`, symmetric edge
multiplicities `mult` (vanishing on the diagonal), framing ranks `framing`, and `hFree`
decoupled free hypermultiplets. -/
structure UnitaryQuiver (V : Type*) where
  /-- Gauge rank $N_c(a)$ of the unitary node $\mathfrak{u}(N_c(a))$. -/
  rank : V → ℕ
  /-- Symmetric bifundamental hypermultiplet multiplicity between vertices. -/
  mult : V → V → ℕ
  /-- Symmetry of edge multiplicities. -/
  mult_symm : ∀ a b, mult a b = mult b a
  /-- Absence of adjoint self-loops. -/
  mult_diag : ∀ a, mult a a = 0
  /-- Fundamental flavor rank attached to vertex `a`. -/
  framing : V → ℕ
  /-- Number of decoupled free hypermultiplets $\widetilde{H}_{\mathrm{free}}$. -/
  hFree : ℕ
/-- Dedicated vertex wrapper equipping an undirected `UnitaryQuiver V` (for `[LinearOrder V]`)
with a canonical `Quiver.{0}` orientation `a ⟶ b` for `a < b`. -/
@[ext] structure UnitaryQuiver.OrientedVertex {V : Type*} (Q : UnitaryQuiver V) where
  /-- Underlying vertex of the unitary quiver. -/
  val : V
/-- Canonical bijection between `Q.OrientedVertex` and `V`. -/
def UnitaryQuiver.OrientedVertex.equivVal {V : Type*} (Q : UnitaryQuiver V) :
    Q.OrientedVertex ≃ V := ⟨fun a ↦ a.val, fun v ↦ ⟨v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Decidable equality on `Q.OrientedVertex`. -/
instance instDecidableEqOrientedVertex {V : Type*} [DecidableEq V] (Q : UnitaryQuiver V) :
    DecidableEq Q.OrientedVertex := fun a b ↦
  decidable_of_iff (a.val = b.val) ⟨by cases a; cases b; rintro rfl; rfl, by rintro rfl; rfl⟩
/-- Finite vertex type instance on `Q.OrientedVertex`. -/
instance instFintypeOrientedVertex {V : Type*} [Fintype V] (Q : UnitaryQuiver V) :
    Fintype Q.OrientedVertex := Fintype.ofEquiv V (UnitaryQuiver.OrientedVertex.equivVal Q).symm
/-- Canonical quiver orientation of `Q : UnitaryQuiver V` (`Q.mult a b` arrows for `a < b`). -/
instance instQuiverOrientedVertex {V : Type*} [LinearOrder V] (Q : UnitaryQuiver V) :
    Quiver.{0} Q.OrientedVertex where
  Hom a b := Fin (if a.val < b.val then Q.mult a.val b.val else 0)
/-- Finiteness of arrow types in `Q.OrientedVertex`. -/
instance instFintypeHomOrientedVertex {V : Type*} [LinearOrder V] (Q : UnitaryQuiver V)
    (a b : Q.OrientedVertex) : Fintype (a ⟶ b) := inferInstanceAs (Fintype (Fin _))
/-- Total flavor count $N_f(a) = w_a + \sum_b \mathrm{mult}(a, b)\,N_c(b)$ at vertex `a`. -/
def UnitaryQuiver.flavorCount {V : Type*} [Fintype V] (Q : UnitaryQuiver V) (a : V) : ℕ :=
  Q.framing a + ∑ b : V, Q.mult a b * Q.rank b
theorem UnitaryQuiver.flavorCount_def {V : Type*} [Fintype V] (Q : UnitaryQuiver V) (a : V) :
    Q.flavorCount a = Q.framing a + ∑ b : V, Q.mult a b * Q.rank b := by rfl
/-- Balance predicate `N_f(a) = 2 * N_c(a)` at a vertex `a` of `Q`. -/
def UnitaryQuiver.IsBalanced {V : Type*} [Fintype V] (Q : UnitaryQuiver V) (a : V) : Prop :=
  Q.flavorCount a = 2 * Q.rank a
theorem UnitaryQuiver.isBalanced_iff {V : Type*} [Fintype V] (Q : UnitaryQuiver V) (a : V) :
    Q.IsBalanced a ↔ Q.flavorCount a = 2 * Q.rank a := Iff.rfl
/-- Sum of unitary gauge ranks $\sum_a N_c(a)$. -/
def UnitaryQuiver.totalRank {V : Type*} [Fintype V] (Q : UnitaryQuiver V) : ℕ := ∑ a : V, Q.rank a
theorem UnitaryQuiver.totalRank_def {V : Type*} [Fintype V] (Q : UnitaryQuiver V) :
    Q.totalRank = ∑ a : V, Q.rank a := by rfl
/-- Quaternionic Coulomb branch dimension $\sum_a N_c(a) - 1$ after decoupling overall `u(1)`. -/
def UnitaryQuiver.coulombDim {V : Type*} [Fintype V] (Q : UnitaryQuiver V) : ℕ := Q.totalRank - 1
theorem UnitaryQuiver.coulombDim_def {V : Type*} [Fintype V] (Q : UnitaryQuiver V) :
    Q.coulombDim = Q.totalRank - 1 := by rfl
/-- Nakajima expected dimension on `Q.OrientedVertex` expressed in terms of `Q.flavorCount`. -/
theorem UnitaryQuiver.nakajimaExpectedDim_orientedVertex {V : Type*} [LinearOrder V] [Fintype V]
    (Q : UnitaryQuiver V) :
    Quiver.nakajimaExpectedDim Q.OrientedVertex
        (fun a ↦ (Q.rank a.val : ℤ)) (fun a ↦ (Q.framing a.val : ℤ)) =
      ∑ a : V, (Q.rank a : ℤ) *
        ((Q.flavorCount a : ℤ) + (Q.framing a : ℤ) - 2 * (Q.rank a : ℤ)) := by
  rw [Quiver.nakajimaExpectedDim_eq_two_framingPairing_sub_titsPolarForm,
    TauCeti.titsPolarForm_def, ← TauCeti.titsForm_def, ← two_mul,
    Quiver.titsForm_eq_gaugeDim_sub_repSpaceDim, Quiver.framingPairing_apply,
    Quiver.gaugeDim_apply, Quiver.repSpaceDim_apply]
  have hpull : ∀ f : V → ℤ, (∑ a : Q.OrientedVertex, f a.val) = ∑ a : V, f a := fun f ↦
    ((UnitaryQuiver.OrientedVertex.equivVal Q).symm.sum_comp (fun a ↦ f a.val)).symm
  have hcard : ∀ a b : Q.OrientedVertex,
      (Fintype.card (a ⟶ b) : ℤ) = if a.val < b.val then (Q.mult a.val b.val : ℤ) else 0 :=
    fun a b ↦ by change (Fintype.card (Fin _) : ℤ) = _; rw [Fintype.card_fin, apply_ite Nat.cast,
      Nat.cast_zero]
  simp_rw [hcard]
  have hrep0 : (∑ a : Q.OrientedVertex, ∑ b : Q.OrientedVertex,
      (if a.val < b.val then (Q.mult a.val b.val : ℤ) else 0) *
        ((Q.rank a.val : ℤ) * (Q.rank b.val : ℤ))) =
      ∑ a : V, ∑ b : V, (if a < b then (Q.mult a b : ℤ) else 0) *
        ((Q.rank a : ℤ) * (Q.rank b : ℤ)) := by
    rw [← hpull (fun a ↦ ∑ b : V,
      (if a < b then (Q.mult a b : ℤ) else 0) * ((Q.rank a : ℤ) * (Q.rank b : ℤ)))]
    exact Finset.sum_congr rfl fun a _ ↦ hpull (fun b ↦
      (if a.val < b then (Q.mult a.val b : ℤ) else 0) * ((Q.rank a.val : ℤ) * (Q.rank b : ℤ)))
  have hrep : 2 * (∑ a : V, ∑ b : V,
      (if a < b then (Q.mult a b : ℤ) else 0) * ((Q.rank a : ℤ) * (Q.rank b : ℤ))) =
      ∑ a : V, ∑ b : V, (Q.mult a b : ℤ) * ((Q.rank a : ℤ) * (Q.rank b : ℤ)) := by
    rw [two_mul]; conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.asymm]
    · simp [Q.mult_diag a]
    · simp only [h, h.asymm, ↓reduceIte, zero_mul, zero_add, Q.mult_symm a b]; ring
  rw [hpull (fun a ↦ (Q.rank a : ℤ) * (Q.framing a : ℤ)),
    hpull (fun a ↦ (Q.rank a : ℤ) * (Q.rank a : ℤ)), hrep0, mul_sub, sub_sub_eq_add_sub, hrep,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [UnitaryQuiver.flavorCount_def, Nat.cast_add, Nat.cast_sum, mul_sub, mul_add, mul_add,
    Finset.mul_sum, Finset.sum_congr rfl fun b _ ↦ show (Q.mult a b : ℤ) *
      ((Q.rank a : ℤ) * (Q.rank b : ℤ)) = (Q.rank a : ℤ) * ((Q.mult a b * Q.rank b : ℕ) : ℤ) by
        push_cast; ring]
  ring
private theorem sum_chain_adj {n : ℕ} (i : Fin n) (f : ℕ → ℕ) :
    (∑ j : Fin n, (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) * f j.val) =
      (if 0 < i.val then f (i.val - 1) else 0) + (if i.val + 1 < n then f (i.val + 1) else 0) := by
  simp_rw [show ∀ j : Fin n, (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) * f j.val =
      (if j.val + 1 = i.val then f j.val else 0) + (if i.val + 1 = j.val then f j.val else 0) from
    fun j ↦ by by_cases h1 : i.val + 1 = j.val <;> by_cases h2 : j.val + 1 = i.val <;>
      simp [h1, h2]; omega, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : 0 < i.val
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)
        (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext (by dsimp; omega))).elim)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp [hi, show i.val - 1 + 1 = i.val by omega]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · by_cases hi : i.val + 1 < n
    · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin n)
        (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext h.symm)).elim)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp [hi]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
private theorem sum_top_eq {n : ℕ} (P : Prop) [Decidable P] (f : ℕ → ℕ) :
    (∑ j : Fin n, (if P ∧ j.val + 1 = n then 1 else 0) * f j.val) =
      if P ∧ 0 < n then f (n - 1) else 0 := by
  by_cases h : P ∧ 0 < n
  · rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)
      (fun j _ hne ↦ by
        rw [ite_eq_right_iff.mpr fun hc ↦ (hne (Fin.ext (by dsimp; omega))).elim, zero_mul])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp [h.1, h.2, show n - 1 + 1 = n by omega]
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right_iff.mpr fun hc ↦ (h ⟨hc.1, by omega⟩).elim, zero_mul]
private theorem two_mul_sum_fin_succ (n : ℕ) : 2 * (∑ i : Fin n, (i.val + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring
private theorem two_mul_div_two_mul_sub_one {m a b : ℕ} (hcop : Nat.Coprime b a) :
    2 * (m * (a - 1) * (b - a - 1) / 2) = m * (a - 1) * (b - a - 1) := by
  have h2 : 2 ∣ (a - 1) * (b - a - 1) := by
    rcases Nat.eq_zero_or_pos a with rfl | _
    · simp
    · by_cases ha : a % 2 = 1
      · exact dvd_mul_of_dvd_left ⟨(a - 1) / 2, by omega⟩ _
      · have hb : b % 2 = 1 := by
          by_contra hbe
          have h2d : 2 ∣ Nat.gcd b a := Nat.dvd_gcd ⟨b / 2, by omega⟩ ⟨a / 2, by omega⟩
          rw [hcop.gcd_eq_one] at h2d; omega
        exact dvd_mul_of_dvd_right ⟨(b - a - 1) / 2, by omega⟩ _
  rcases h2 with ⟨t, ht⟩
  have : m * (a - 1) * (b - a - 1) = 2 * (m * t) := by rw [mul_assoc, ht]; ring
  omega
/-- Vertex set of the 3d mirror quiver for `p ≥ b` (`fig:3dmirrnkp`, `fig:3dmirrIkp`). -/
inductive MirrorGtVertex (m N b : ℕ) where
  /-- One of the `m` $\mathfrak{u}(1)$ vertices of the complete graph. -/
  | complete (i : Fin m)
  /-- Tail A vertex $\mathfrak{u}(i + 1)$ (`0 ≤ i < N - 1`). -/
  | tailA (i : Fin (N - 1))
  /-- Tail B vertex $\mathfrak{u}(i + 1)$ (`0 ≤ i < N - b`). -/
  | tailB (i : Fin (N - b))
/-- Canonical integer encoding of `MirrorGtVertex m N b`. -/
def MirrorGtVertex.toNat {m N b : ℕ} : MirrorGtVertex m N b → ℕ
  | .complete i => i.val | .tailA i => m + i.val | .tailB i => m + (N - 1) + i.val
/-- Injectivity of `MirrorGtVertex.toNat`. -/
theorem MirrorGtVertex.toNat_injective (m N b : ℕ) :
    Function.Injective (MirrorGtVertex.toNat (m := m) (N := N) (b := b)) := fun x y h ↦ by
  cases x <;> cases y <;> simp only [MirrorGtVertex.toNat] at h <;>
    first | exact congrArg _ (Fin.ext (by omega)) | omega
/-- Canonical linear order (and compatible `DecidableEq`) on `MirrorGtVertex m N b`. -/
instance instLinearOrderMirrorGtVertex (m N b : ℕ) : LinearOrder (MirrorGtVertex m N b) :=
  LinearOrder.lift' MirrorGtVertex.toNat (MirrorGtVertex.toNat_injective m N b)
/-- Equivalence between `MirrorGtVertex m N b` and `(Fin m ⊕ Fin (N - 1)) ⊕ Fin (N - b)`. -/
def MirrorGtVertex.equivSum (m N b : ℕ) :
    MirrorGtVertex m N b ≃ (Fin m ⊕ Fin (N - 1)) ⊕ Fin (N - b) :=
  ⟨fun | .complete i => .inl (.inl i) | .tailA i => .inl (.inr i) | .tailB i => .inr i,
   fun | .inl (.inl i) => .complete i | .inl (.inr i) => .tailA i | .inr i => .tailB i,
   fun x ↦ by cases x <;> rfl, fun x ↦ by rcases x with (i | i) | i <;> rfl⟩
/-- Finite vertex type instance on `MirrorGtVertex m N b`. -/
instance instFintypeMirrorGtVertex (m N b : ℕ) : Fintype (MirrorGtVertex m N b) :=
  Fintype.ofEquiv _ (MirrorGtVertex.equivSum m N b).symm
private theorem sum_mirrorGtVertex {m N b : ℕ} (f : MirrorGtVertex m N b → ℕ) :
    (∑ v : MirrorGtVertex m N b, f v) = (∑ i : Fin m, f (.complete i)) +
      (∑ i : Fin (N - 1), f (.tailA i)) + (∑ i : Fin (N - b), f (.tailB i)) := by
  rw [← (MirrorGtVertex.equivSum m N b).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl
/-- 3d mirror quiver for $D_p^b(\mathfrak{sl}_N, [1^N])$ when $p \ge b$ (`fig:3dmirrnkp`). -/
def mirrorQuiverGt {N : ℕ} (d : IrregularHitchinDatum N) :
    UnitaryQuiver (MirrorGtVertex d.m N d.b) where
  rank | .complete _ => 1 | .tailA i => i.val + 1 | .tailB i => i.val + 1
  mult
    | .complete i, .complete j => if i ≠ j then d.n * (d.q - d.n) else 0
    | .complete _, .tailA i | .tailA i, .complete _ => if i.val + 1 = N - 1 then d.n else 0
    | .complete _, .tailB i | .tailB i, .complete _ => if i.val + 1 = N - d.b then d.q - d.n else 0
    | .tailA i, .tailA j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
    | .tailB i, .tailB j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
    | .tailA i, .tailB j | .tailB j, .tailA i =>
        if i.val + 1 = N - 1 ∧ j.val + 1 = N - d.b then 1 else 0
  mult_symm a b := by cases a <;> cases b <;> simp [ne_comm, or_comm]
  mult_diag a := by cases a <;> simp
  framing _ := 0
  hFree := d.m * (d.n - 1) * (d.q - d.n - 1) / 2
@[simp] theorem mirrorQuiverGt_hFree {N : ℕ} (d : IrregularHitchinDatum N) :
    (mirrorQuiverGt d).hFree = d.m * (d.n - 1) * (d.q - d.n - 1) / 2 := by rfl
@[simp] theorem mirrorQuiverGt_rank_complete {N : ℕ} (d : IrregularHitchinDatum N) (i : Fin d.m) :
    (mirrorQuiverGt d).rank (.complete i) = 1 := by rfl
@[simp] theorem mirrorQuiverGt_rank_tailA {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin (N - 1)) : (mirrorQuiverGt d).rank (.tailA i) = i.val + 1 := by rfl
@[simp] theorem mirrorQuiverGt_rank_tailB {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin (N - d.b)) : (mirrorQuiverGt d).rank (.tailB i) = i.val + 1 := by rfl
@[simp] theorem mirrorQuiverGt_mult_complete_complete {N : ℕ} (d : IrregularHitchinDatum N)
    (i j : Fin d.m) :
    (mirrorQuiverGt d).mult (.complete i) (.complete j) =
      if i ≠ j then d.n * (d.q - d.n) else 0 := by rfl
@[simp] theorem mirrorQuiverGt_mult_complete_tailA {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin d.m) (j : Fin (N - 1)) :
    (mirrorQuiverGt d).mult (.complete i) (.tailA j) =
      if j.val + 1 = N - 1 then d.n else 0 := by rfl
@[simp] theorem mirrorQuiverGt_mult_complete_tailB {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin d.m) (j : Fin (N - d.b)) :
    (mirrorQuiverGt d).mult (.complete i) (.tailB j) =
      if j.val + 1 = N - d.b then d.q - d.n else 0 := by rfl
/-- Every one of the `N - 1` nodes in Tail A of `mirrorQuiverGt d` is balanced (L625). -/
theorem mirrorQuiverGt_tailA_balanced {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin (N - 1)) : (mirrorQuiverGt d).IsBalanced (.tailA i) := by
  rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def]
  change 0 + ∑ v, (mirrorQuiverGt d).mult (.tailA i) v * (mirrorQuiverGt d).rank v = 2 * (i.val + 1)
  rw [zero_add, sum_mirrorGtVertex]; dsimp only [mirrorQuiverGt]
  rw [sum_chain_adj i (fun k ↦ k + 1), sum_top_eq (i.val + 1 = N - 1) (fun k ↦ k + 1)]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hb := d.b_def; have hble := d.b_le; split_ifs <;> omega
/-- All `N - b - 1` strictly lower nodes in Tail B of `mirrorQuiverGt d` are balanced (L625). -/
theorem mirrorQuiverGt_tailB_lower_balanced {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin (N - d.b)) (hi : i.val + 1 < N - d.b) :
    (mirrorQuiverGt d).IsBalanced (.tailB i) := by
  rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def]
  change 0 + ∑ v, (mirrorQuiverGt d).mult (.tailB i) v * (mirrorQuiverGt d).rank v = 2 * (i.val + 1)
  rw [zero_add, sum_mirrorGtVertex]; dsimp only [mirrorQuiverGt]
  rw [sum_chain_adj i (fun k ↦ k + 1)]
  simp only [hi.ne, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
  split_ifs <;> omega
/-- Type I specialization (`fig:3dmirrIkp`, L658): when `b = N`, Tail B is empty. -/
theorem mirrorQuiverGt_typeI_tailB_isEmpty {N : ℕ} (d : IrregularHitchinDatum N)
    (hI : d.IsTypeI) : IsEmpty (Fin (N - d.b)) := by
  rw [IrregularHitchinDatum.isTypeI_iff] at hI; exact ⟨fun i ↦ by have := i.isLt; omega⟩
/-- Exact Coulomb branch dimension of `mirrorQuiverGt d` (after decoupling the overall
$\mathfrak{u}(1)$): `2 * coulombDim = 2 * (m - 1) + N * (N - 1) + (N - b) * (N - b + 1)`. -/
theorem mirrorQuiverGt_coulombDim {N : ℕ} (d : IrregularHitchinDatum N) :
    2 * (mirrorQuiverGt d).coulombDim =
      2 * (d.m - 1) + N * (N - 1) + (N - d.b) * (N - d.b + 1) := by
  rw [UnitaryQuiver.coulombDim_def, UnitaryQuiver.totalRank_def]
  change 2 * ((∑ v, (mirrorQuiverGt d).rank v) - 1) = _
  rw [sum_mirrorGtVertex]; dsimp only [mirrorQuiverGt]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hA := two_mul_sum_fin_succ (N - 1); have hB := two_mul_sum_fin_succ (N - d.b)
  have hm := d.hm; rw [Nat.sub_add_cancel d.N_pos, Nat.mul_comm (N - 1) N] at hA; omega
/-- Exactness of the half-integer factor in $\widetilde{H}_{\mathrm{free}}$ for `mirrorQuiverGt`:
`2 * hFree = m * (n - 1) * (q - n - 1)`. -/
theorem mirrorQuiverGt_hFree_even {N : ℕ} (d : IrregularHitchinDatum N) :
    2 * (mirrorQuiverGt d).hFree = d.m * (d.n - 1) * (d.q - d.n - 1) :=
  two_mul_div_two_mul_sub_one d.coprime_q_n
/-- Vertex set of the 3d mirror quiver for `p < b` (`fig:3dmirrnkn`, `fig:3dmirrIkn`). -/
inductive MirrorLtVertex (m N b μ : ℕ) where
  /-- One of the `m` $\mathfrak{u}(1)$ vertices of the complete graph. -/
  | complete (i : Fin m)
  /-- Tail A vertex $\mathfrak{u}(i + 1)$ (`0 ≤ i < N - μ - 1`). -/
  | tailA (i : Fin (N - μ - 1))
  /-- Upper Tail B vertex $\mathfrak{u}((j + 1)(p - 1) + (N - b))$ (`0 ≤ j < μ`). -/
  | tailBUpper (j : Fin μ)
  /-- Lower Tail B vertex $\mathfrak{u}(i + 1)$ (`0 ≤ i < N - b`). -/
  | tailBLower (i : Fin (N - b))
/-- Canonical integer encoding of `MirrorLtVertex m N b μ`. -/
def MirrorLtVertex.toNat {m N b μ : ℕ} : MirrorLtVertex m N b μ → ℕ
  | .complete i => i.val | .tailA i => m + i.val
  | .tailBUpper j => m + (N - μ - 1) + j.val | .tailBLower i => m + (N - μ - 1) + μ + i.val
/-- Injectivity of `MirrorLtVertex.toNat`. -/
theorem MirrorLtVertex.toNat_injective (m N b μ : ℕ) :
    Function.Injective (MirrorLtVertex.toNat (m := m) (N := N) (b := b) (μ := μ)) := fun x y h ↦ by
  cases x <;> cases y <;> simp only [MirrorLtVertex.toNat] at h <;>
    first | exact congrArg _ (Fin.ext (by omega)) | omega
/-- Canonical linear order (and compatible `DecidableEq`) on `MirrorLtVertex m N b μ`. -/
instance instLinearOrderMirrorLtVertex (m N b μ : ℕ) : LinearOrder (MirrorLtVertex m N b μ) :=
  LinearOrder.lift' MirrorLtVertex.toNat (MirrorLtVertex.toNat_injective m N b μ)
/-- Equivalence between `MirrorLtVertex m N b μ` and
`(Fin m ⊕ Fin (N - μ - 1)) ⊕ (Fin μ ⊕ Fin (N - b))`. -/
def MirrorLtVertex.equivSum (m N b μ : ℕ) :
    MirrorLtVertex m N b μ ≃ (Fin m ⊕ Fin (N - μ - 1)) ⊕ (Fin μ ⊕ Fin (N - b)) :=
  ⟨fun | .complete i => .inl (.inl i) | .tailA i => .inl (.inr i)
       | .tailBUpper j => .inr (.inl j) | .tailBLower i => .inr (.inr i),
   fun | .inl (.inl i) => .complete i | .inl (.inr i) => .tailA i
       | .inr (.inl j) => .tailBUpper j | .inr (.inr i) => .tailBLower i,
   fun x ↦ by cases x <;> rfl, fun x ↦ by rcases x with (i | i) | (j | i) <;> rfl⟩
/-- Finite vertex type instance on `MirrorLtVertex m N b μ`. -/
instance instFintypeMirrorLtVertex (m N b μ : ℕ) : Fintype (MirrorLtVertex m N b μ) :=
  Fintype.ofEquiv _ (MirrorLtVertex.equivSum m N b μ).symm
private theorem sum_mirrorLtVertex {m N b μ : ℕ} (f : MirrorLtVertex m N b μ → ℕ) :
    (∑ v : MirrorLtVertex m N b μ, f v) =
      ((∑ i : Fin m, f (.complete i)) + (∑ i : Fin (N - μ - 1), f (.tailA i))) +
      ((∑ j : Fin μ, f (.tailBUpper j)) + (∑ i : Fin (N - b), f (.tailBLower i))) := by
  rw [← (MirrorLtVertex.equivSum m N b μ).symm.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl
/-- 3d mirror quiver for $D_p^b(\mathfrak{sl}_N, [1^N])$ when $p < b$ (`fig:3dmirrnkn`),
with $\mu = \lfloor n / q \rfloor$ and $\nu = n \bmod q$. -/
def mirrorQuiverLt {N : ℕ} (d : IrregularHitchinDatum N) :
    UnitaryQuiver (MirrorLtVertex d.m N d.b (d.n / d.q)) where
  rank
    | .complete _ => 1 | .tailA i => i.val + 1
    | .tailBUpper j => (j.val + 1) * (d.p - 1) + (N - d.b) | .tailBLower i => i.val + 1
  mult
    | .complete i, .complete j => if i ≠ j then (d.n % d.q) * (d.q - d.n % d.q) else 0
    | .complete _, .tailA i | .tailA i, .complete _ =>
        if i.val + 1 = N - d.n / d.q - 1 then d.n % d.q else 0
    | .complete _, .tailBUpper j | .tailBUpper j, .complete _ =>
        if j.val + 1 = d.n / d.q then d.q - d.n % d.q else 0
    | .tailA i, .tailA j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
    | .tailA i, .tailBUpper j | .tailBUpper j, .tailA i =>
        if i.val + 1 = N - d.n / d.q - 1 ∧ j.val + 1 = d.n / d.q then 1 else 0
    | .tailBUpper j, .tailBUpper k => if j.val + 1 = k.val ∨ k.val + 1 = j.val then 1 else 0
    | .tailBUpper j, .tailBLower i | .tailBLower i, .tailBUpper j =>
        if j.val = 0 ∧ i.val + 1 = N - d.b then 1 else 0
    | .tailBLower i, .tailBLower j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
    | _, _ => 0
  mult_symm a b := by cases a <;> cases b <;> simp [ne_comm, or_comm]
  mult_diag a := by cases a <;> simp
  framing _ := 0
  hFree := d.m * (d.n % d.q - 1) * (d.q - d.n % d.q - 1) / 2
@[simp] theorem mirrorQuiverLt_hFree {N : ℕ} (d : IrregularHitchinDatum N) :
    (mirrorQuiverLt d).hFree = d.m * (d.n % d.q - 1) * (d.q - d.n % d.q - 1) / 2 := by rfl
@[simp] theorem mirrorQuiverLt_rank_complete {N : ℕ} (d : IrregularHitchinDatum N) (i : Fin d.m) :
    (mirrorQuiverLt d).rank (.complete i) = 1 := by rfl
@[simp] theorem mirrorQuiverLt_rank_tailA {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin (N - d.n / d.q - 1)) : (mirrorQuiverLt d).rank (.tailA i) = i.val + 1 := by rfl
@[simp] theorem mirrorQuiverLt_rank_tailBUpper {N : ℕ} (d : IrregularHitchinDatum N)
    (j : Fin (d.n / d.q)) :
    (mirrorQuiverLt d).rank (.tailBUpper j) = (j.val + 1) * (d.p - 1) + (N - d.b) := by rfl
@[simp] theorem mirrorQuiverLt_rank_tailBLower {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin (N - d.b)) : (mirrorQuiverLt d).rank (.tailBLower i) = i.val + 1 := by rfl
@[simp] theorem mirrorQuiverLt_mult_complete_complete {N : ℕ} (d : IrregularHitchinDatum N)
    (i j : Fin d.m) :
    (mirrorQuiverLt d).mult (.complete i) (.complete j) =
      if i ≠ j then (d.n % d.q) * (d.q - d.n % d.q) else 0 := by rfl
@[simp] theorem mirrorQuiverLt_mult_complete_tailA {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin d.m) (j : Fin (N - d.n / d.q - 1)) :
    (mirrorQuiverLt d).mult (.complete i) (.tailA j) =
      if j.val + 1 = N - d.n / d.q - 1 then d.n % d.q else 0 := by rfl
@[simp] theorem mirrorQuiverLt_mult_complete_tailBUpper {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin d.m) (j : Fin (d.n / d.q)) :
    (mirrorQuiverLt d).mult (.complete i) (.tailBUpper j) =
      if j.val + 1 = d.n / d.q then d.q - d.n % d.q else 0 := by rfl
private theorem mirrorLt_params {N : ℕ} (d : IrregularHitchinDatum N)
    (hp : d.p < d.b) (hp2 : 2 ≤ d.p) :
    1 ≤ d.n / d.q ∧ d.n / d.q + 2 ≤ N ∧ d.b = d.n / d.q * d.p + d.m * (d.n % d.q) := by
  have hp' := d.p_def; have hb' := d.b_def; have hm := d.hm; have hble := d.b_le
  have hqn : d.q < d.n := by nlinarith
  have hdiv := Nat.div_add_mod d.n d.q
  refine ⟨Nat.div_pos hqn.le d.q_pos, ?_, by rw [hb', hp']; nlinarith⟩
  by_cases hq1 : d.q = 1
  · have : 2 ≤ d.m := by rw [hq1, mul_one] at hp'; omega
    have : d.n / d.q = d.n := by rw [hq1, Nat.div_one]
    nlinarith
  · have hq2 : 2 ≤ d.q := by have := d.q_pos; omega
    have := Nat.mul_le_mul_right (d.n / d.q) hq2; have : d.n ≤ N := by nlinarith
    omega
/-- All `N - μ - 1` nodes in Tail A of `mirrorQuiverLt d` are balanced (L754). -/
theorem mirrorQuiverLt_tailA_balanced {N : ℕ} (d : IrregularHitchinDatum N)
    (hp : d.p < d.b) (hp2 : 2 ≤ d.p) (i : Fin (N - d.n / d.q - 1)) :
    (mirrorQuiverLt d).IsBalanced (.tailA i) := by
  obtain ⟨hμpos, hμN, hb_eq⟩ := mirrorLt_params d hp hp2
  rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def]
  change 0 + ∑ v, (mirrorQuiverLt d).mult (.tailA i) v * (mirrorQuiverLt d).rank v = 2 * (i.val + 1)
  rw [zero_add, sum_mirrorLtVertex]; dsimp only [mirrorQuiverLt]
  rw [sum_chain_adj i (fun k ↦ k + 1),
    sum_top_eq (i.val + 1 = N - d.n / d.q - 1) (fun k ↦ (k + 1) * (d.p - 1) + (N - d.b))]
  simp only [mul_one, zero_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hble := d.b_le; have hμ1 : d.n / d.q - 1 + 1 = d.n / d.q := Nat.sub_add_cancel hμpos
  have : d.n / d.q * (d.p - 1) + d.n / d.q = d.n / d.q * d.p := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d.p)]
  split_ifs <;> simp only [hμ1] at * <;> omega
/-- All `μ` upper nodes in Tail B of `mirrorQuiverLt d` are balanced (L754--761). -/
theorem mirrorQuiverLt_tailBUpper_balanced {N : ℕ} (d : IrregularHitchinDatum N)
    (hp : d.p < d.b) (hp2 : 2 ≤ d.p) (j : Fin (d.n / d.q)) :
    (mirrorQuiverLt d).IsBalanced (.tailBUpper j) := by
  obtain ⟨hμpos, hμN, hb_eq⟩ := mirrorLt_params d hp hp2
  rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def]
  change 0 + ∑ v, (mirrorQuiverLt d).mult (.tailBUpper j) v * (mirrorQuiverLt d).rank v =
    2 * ((j.val + 1) * (d.p - 1) + (N - d.b))
  rw [zero_add, sum_mirrorLtVertex]; dsimp only [mirrorQuiverLt]
  have hTA : (∑ i : Fin (N - d.n / d.q - 1),
      (if i.val + 1 = N - d.n / d.q - 1 ∧ j.val + 1 = d.n / d.q then 1 else 0) * (i.val + 1)) =
      if j.val + 1 = d.n / d.q then N - d.n / d.q - 1 else 0 := by
    simpa [and_comm, show 0 < N - d.n / d.q - 1 by omega,
      Nat.sub_add_cancel (show 1 ≤ N - d.n / d.q - 1 by omega)] using
      sum_top_eq (n := N - d.n / d.q - 1) (j.val + 1 = d.n / d.q) (fun k ↦ k + 1)
  rw [hTA, sum_chain_adj j (fun k ↦ (k + 1) * (d.p - 1) + (N - d.b)),
    sum_top_eq (j.val = 0) (fun k ↦ k + 1)]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlow : (if 0 < j.val then (j.val - 1 + 1) * (d.p - 1) + (N - d.b) else 0) +
      (if j.val = 0 ∧ 0 < N - d.b then N - d.b - 1 + 1 else 0) = j.val * (d.p - 1) + (N - d.b) := by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · by_cases hnb : 0 < N - d.b <;> simp [hj0, hnb] <;> omega
    · simp [hjpos, hjpos.ne', Nat.sub_add_cancel hjpos]
  have hhi : d.m * (if j.val + 1 = d.n / d.q then d.q - d.n % d.q else 0) +
      (if j.val + 1 = d.n / d.q then N - d.n / d.q - 1 else 0) +
      (if j.val + 1 < d.n / d.q then (j.val + 1 + 1) * (d.p - 1) + (N - d.b) else 0) =
      (j.val + 2) * (d.p - 1) + (N - d.b) := by
    by_cases htop : j.val + 1 = d.n / d.q
    · simp only [htop, ↓reduceIte, lt_self_iff_false, add_zero]
      have hble := d.b_le
      have : d.m * (d.q - d.n % d.q) + d.m * (d.n % d.q) = d.p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_lt d.n d.q_pos).le, d.p_def]
      have : d.n / d.q * (d.p - 1) + d.n / d.q = d.n / d.q * d.p := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d.p)]
      have : (j.val + 2) * (d.p - 1) = d.n / d.q * (d.p - 1) + (d.p - 1) := by
        rw [show j.val + 2 = d.n / d.q + 1 by omega, Nat.add_mul, one_mul]
      omega
    · have hlt : j.val + 1 < d.n / d.q := by have := j.isLt; omega
      simp [htop, hlt]
  have : (j.val * (d.p - 1) + (N - d.b)) + ((j.val + 2) * (d.p - 1) + (N - d.b)) =
      2 * ((j.val + 1) * (d.p - 1) + (N - d.b)) := by ring
  omega
/-- Total length of the connected balanced $\mathfrak{su}(N)$ chain across Tail A and upper
Tail B equals `(N - μ - 1) + μ = N - 1` (L763). -/
theorem mirrorQuiverLt_suN_chain_card {N : ℕ} (d : IrregularHitchinDatum N)
    (hp : d.p < d.b) (hp2 : 2 ≤ d.p) : (N - d.n / d.q - 1) + d.n / d.q = N - 1 := by
  obtain ⟨_, hμN, _⟩ := mirrorLt_params d hp hp2; omega
/-- All `N - b - 1` strictly lower nodes in Tail B of `mirrorQuiverLt d` are balanced (L754). -/
theorem mirrorQuiverLt_tailBLower_balanced {N : ℕ} (d : IrregularHitchinDatum N)
    (i : Fin (N - d.b)) (hi : i.val + 1 < N - d.b) :
    (mirrorQuiverLt d).IsBalanced (.tailBLower i) := by
  rw [UnitaryQuiver.isBalanced_iff, UnitaryQuiver.flavorCount_def]
  change 0 + ∑ v, (mirrorQuiverLt d).mult (.tailBLower i) v * (mirrorQuiverLt d).rank v =
    2 * (i.val + 1)
  rw [zero_add, sum_mirrorLtVertex]; dsimp only [mirrorQuiverLt]
  rw [sum_chain_adj i (fun k ↦ k + 1)]
  simp only [hi.ne, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
  split_ifs <;> omega
/-- Type I specialization (`fig:3dmirrIkn`, L807): when `b = N`, lower Tail B is empty. -/
theorem mirrorQuiverLt_typeI_tailBLower_isEmpty {N : ℕ} (d : IrregularHitchinDatum N)
    (hI : d.IsTypeI) : IsEmpty (Fin (N - d.b)) := by
  rw [IrregularHitchinDatum.isTypeI_iff] at hI; exact ⟨fun i ↦ by have := i.isLt; omega⟩
/-- Exactness of the half-integer factor in $\widetilde{H}_{\mathrm{free}}$ for `mirrorQuiverLt`:
`2 * hFree = m * (ν - 1) * (q - ν - 1)`. -/
theorem mirrorQuiverLt_hFree_even {N : ℕ} (d : IrregularHitchinDatum N) :
    2 * (mirrorQuiverLt d).hFree = d.m * (d.n % d.q - 1) * (d.q - d.n % d.q - 1) := by
  refine two_mul_div_two_mul_sub_one (Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_))
  have h1 := Nat.gcd_dvd_left d.q (d.n % d.q); have h2 := Nat.gcd_dvd_right d.q (d.n % d.q)
  have hn : Nat.gcd d.q (d.n % d.q) ∣ d.n := by
    conv_rhs => rw [← Nat.div_add_mod d.n d.q]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
  exact d.coprime_q_n.gcd_eq_one ▸ Nat.dvd_gcd h1 hn
/-- Counterexample for Section 2.4.1 (step 4, line 703, arXiv:2311.12123v2): on
$D_3^5(\mathfrak{sl}_6, [1^6])$ ($m = 1, q = 3, n = 5, \mu = 1, \nu = 2$), joining Tail B to
$\mathfrak{u}(N - \nu - 1) = \mathfrak{u}(3)$ instead of $\mathfrak{u}(N - \mu - 1) =
\mathfrak{u}(4)$ breaks goodness at $\mathfrak{u}(4)$ (`Nf = 5 < 8`) and balance at
$\mathfrak{u}(3)$ (`Nf = 9 ≠ 6`). -/
theorem erratum_L703_tailA_junction_counterexample :
    ∃ (d : IrregularHitchinDatum 6) (Qbad : UnitaryQuiver (MirrorLtVertex d.m 6 d.b (d.n / d.q))),
      d.p = 3 ∧ d.b = 5 ∧ d.n / d.q = 1 ∧ d.n % d.q = 2 ∧
      (∀ i, (mirrorQuiverLt d).IsBalanced (.tailA i)) ∧
      (∃ iTop iInt : Fin (6 - d.n / d.q - 1),
        Qbad.rank (.tailA iTop) = 4 ∧ Qbad.flavorCount (.tailA iTop) = 5 ∧
        Qbad.rank (.tailA iInt) = 3 ∧ Qbad.flavorCount (.tailA iInt) = 9) := by
  let d : IrregularHitchinDatum 6 :=
    ⟨5, 1, -2, by omega, by omega, by omega, by omega, by decide, TauCeti.Nat.Partition.ones 6⟩
  have hn : d.n = 5 := rfl; have hm : d.m = 1 := rfl; have hb : d.b = 5 := by rw [d.b_def]; rfl
  have hq : d.q = 3 := by
    have h := d.q_coe_eq_qInt; rw [d.qInt_def] at h; change (d.q : ℤ) = (5 : ℤ) + (-2) at h; omega
  have hp : d.p = 3 := by rw [d.p_def, hq]; rfl
  have hμ : d.n / d.q = 1 := by rw [hn, hq]
  have hν : d.n % d.q = 2 := by rw [hn, hq]
  let Qbad : UnitaryQuiver (MirrorLtVertex d.m 6 d.b (d.n / d.q)) :=
    { rank := (mirrorQuiverLt d).rank
      mult := fun a b ↦ match a, b with
        | .tailA i, .tailBUpper j | .tailBUpper j, .tailA i =>
            if i.val + 1 = 6 - d.n % d.q - 1 ∧ j.val + 1 = d.n / d.q then 1 else 0
        | x, y => (mirrorQuiverLt d).mult x y
      mult_symm := fun a b ↦ by
        cases a <;> cases b <;> dsimp only [mirrorQuiverLt] <;> simp [ne_comm, or_comm]
      mult_diag := fun a ↦ by cases a <;> dsimp only [mirrorQuiverLt] <;> simp
      framing := fun _ ↦ 0, hFree := (mirrorQuiverLt d).hFree }
  have hfl : ∀ i : Fin (6 - d.n / d.q - 1), Qbad.flavorCount (.tailA i) =
      (if i.val + 1 = 4 then 2 else 0) +
        ((if 0 < i.val then i.val else 0) + (if i.val + 1 < 4 then i.val + 2 else 0)) +
        (if i.val + 1 = 3 then 3 else 0) := fun i ↦ by
    rw [UnitaryQuiver.flavorCount_def]; change 0 + ∑ v, Qbad.mult (.tailA i) v * Qbad.rank v = _
    rw [zero_add, sum_mirrorLtVertex]; dsimp only [Qbad, mirrorQuiverLt]
    rw [sum_chain_adj i (fun k ↦ k + 1),
      sum_top_eq (i.val + 1 = 6 - d.n % d.q - 1) (fun k ↦ (k + 1) * (d.p - 1) + (6 - d.b))]
    simp only [mul_one, zero_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hμ, hν, hp, hb, hm]; split_ifs <;> omega
  exact ⟨d, Qbad, hp, hb, hμ, hν, mirrorQuiverLt_tailA_balanced d (by omega) (by omega),
    ⟨⟨3, by omega⟩, ⟨2, by omega⟩, rfl, by rw [hfl]; norm_num, rfl, by rw [hfl]; norm_num⟩⟩

end MirrorQuivers3d

/-! ### 4. Section 2.4.2: Direct 3d Reduction of Type I Theories (`3dbNkg0`, `3dbNkl0`) -/

section TypeIReduction3d

/-- Quotient parameter `x = ⌊N / p⌋` (`eq:par3dred`, L818). -/
def typeI3dRedX (p N : ℕ) : ℕ := N / p
theorem typeI3dRedX_def (p N : ℕ) : typeI3dRedX p N = N / p := by rfl
/-- Multiplicity parameter `m_A = q * (x + 1) - n` (`eq:par3dred`, L818). -/
def typeI3dRedMA (q n x : ℕ) : ℕ := q * (x + 1) - n
theorem typeI3dRedMA_def (q n x : ℕ) : typeI3dRedMA q n x = q * (x + 1) - n := by rfl
/-- Multiplicity parameter `m_B = n - q * x` (`eq:par3dred`, L818). -/
def typeI3dRedMB (q n x : ℕ) : ℕ := n - q * x
theorem typeI3dRedMB_def (q n x : ℕ) : typeI3dRedMB q n x = n - q * x := by rfl
/-- Parameter identities (`eq:par3dred`): for `0 < q` and `x = n / q`, `mA + mB = q`, `1 ≤ mA`,
`mB < q`, `mB = n % q`, `mA = q - n % q`, and `mB * (x + 1) + mA * x = n`. -/
theorem typeI3dRed_params {q n : ℕ} (hq : 0 < q) :
    typeI3dRedMA q n (n / q) + typeI3dRedMB q n (n / q) = q ∧
    1 ≤ typeI3dRedMA q n (n / q) ∧ typeI3dRedMB q n (n / q) < q ∧
    typeI3dRedMB q n (n / q) = n % q ∧ typeI3dRedMA q n (n / q) = q - n % q ∧
    typeI3dRedMB q n (n / q) * (n / q + 1) + typeI3dRedMA q n (n / q) * (n / q) = n := by
  have hdiv := Nat.div_add_mod n q; have hmod := Nat.mod_lt n hq
  rw [typeI3dRedMA_def, typeI3dRedMB_def]
  have hmul : q * (n / q + 1) = q * (n / q) + q := Nat.mul_add_one q (n / q)
  have hB : n - q * (n / q) = n % q := by omega
  have hA : q * (n / q + 1) - n = q - n % q := by omega
  refine ⟨by omega, by omega, by omega, hB, hA, ?_⟩
  rw [hB, hA, mul_add_one, add_right_comm, ← add_mul, Nat.add_sub_of_le hmod.le, hdiv]
/-- Partition $\rho$ for the coprime Type I direct 3d reduction (`3dbNkg0GCD1`, `eq:rhoIkl0`):
$[1^N]$ when $N \le q$, and $[(x+1)^{m_B}, x^{m_A}]$ with $x = \lfloor N/q \rfloor$ when $q < N$. -/
def typeI3dRedPartition (q N : ℕ) (hq : 0 < q) : Nat.Partition N :=
  if hle : N ≤ q then TauCeti.Nat.Partition.ones N
  else
    let x := N / q; let mA := typeI3dRedMA q N x; let mB := typeI3dRedMB q N x
    { parts := Multiset.replicate mB (x + 1) + Multiset.replicate mA x
      parts_pos := fun ha ↦ by
        rcases Multiset.mem_add.mp ha with h | h
        · rw [(Multiset.mem_replicate.mp h).2]; exact Nat.succ_pos _
        · rw [(Multiset.mem_replicate.mp h).2]; exact Nat.div_pos (by omega) hq
      parts_sum := by
        rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
          smul_eq_mul]
        exact (typeI3dRed_params hq).2.2.2.2.2 }
/-- When `N ≤ q`, `typeI3dRedPartition q N` is `[1^N]`. -/
theorem typeI3dRedPartition_of_le {q N : ℕ} (hq : 0 < q) (hle : N ≤ q) :
    typeI3dRedPartition q N hq = TauCeti.Nat.Partition.ones N := by
  simp [typeI3dRedPartition, hle]
/-- When `q ≤ N`, `(typeI3dRedPartition q N).parts = [(x+1)^{mB}, x^{mA}]` (including `q = N`). -/
theorem typeI3dRedPartition_parts_of_le {q N : ℕ} (hq : 0 < q) (hle : q ≤ N) :
    (typeI3dRedPartition q N hq).parts =
      Multiset.replicate (typeI3dRedMB q N (N / q)) (N / q + 1) +
        Multiset.replicate (typeI3dRedMA q N (N / q)) (N / q) := by
  by_cases heq : N = q
  · subst heq
    rw [typeI3dRedPartition_of_le hq le_rfl, TauCeti.Nat.Partition.ones_parts,
      typeI3dRedMB_def, typeI3dRedMA_def, Nat.div_self hq]
    simp [show N * (1 + 1) - N = N by omega]
  · simp [typeI3dRedPartition, show ¬(N ≤ q) by omega]
/-- Free twisted hypermultiplet count $\widetilde{H}_{\mathrm{free}}$ in the Type I direct 3d
reduction (L880 for `N ≤ p`, L949 for `p < N`). -/
def typeI3dRedFreeHypers (p N : ℕ) : ℕ :=
  let m := Nat.gcd N p; let n := N / m; let q := p / m; let x := typeI3dRedX p N
  if N ≤ p then m * (n - 1) * (q - n - 1) / 2
  else m * (typeI3dRedMB q n x - 1) * (typeI3dRedMA q n x - 1) / 2
theorem typeI3dRedFreeHypers_def (p N : ℕ) :
    typeI3dRedFreeHypers p N =
      let m := Nat.gcd N p; let n := N / m; let q := p / m; let x := typeI3dRedX p N
      if N ≤ p then m * (n - 1) * (q - n - 1) / 2
      else m * (typeI3dRedMB q n x - 1) * (typeI3dRedMA q n x - 1) / 2 := by rfl
/-- Exact match between the Type I direct-reduction free-hypermultiplet count and the 3d mirror
free-hypermultiplet count (`mirrorQuiverGt` for `N ≤ d.p`, `mirrorQuiverLt` for `d.p < N`). -/
theorem typeI3dRedFreeHypers_eq_mirror {N : ℕ} (d : IrregularHitchinDatum N) (hI : d.IsTypeI) :
    (N ≤ d.p → typeI3dRedFreeHypers d.p N = (mirrorQuiverGt d).hFree) ∧
    (d.p < N → typeI3dRedFreeHypers d.p N = (mirrorQuiverLt d).hFree) := by
  rw [IrregularHitchinDatum.isTypeI_iff] at hI
  have hm : Nat.gcd N d.p = d.m := (congrArg (fun k ↦ Nat.gcd k d.p) hI.symm).trans d.gcd_b_p
  have hn : N / d.m = d.n :=
    (congrArg (· / d.m) hI.symm).trans (by rw [d.b_def, Nat.mul_div_cancel_left _ d.hm])
  have hq : d.p / d.m = d.q := by rw [d.p_def, Nat.mul_div_cancel_left _ d.hm]
  have hx : N / d.p = d.n / d.q :=
    (congrArg (· / d.p) hI.symm).trans (by rw [d.b_def, d.p_def, Nat.mul_div_mul_left _ _ d.hm])
  refine ⟨fun hle ↦ by simp [typeI3dRedFreeHypers, hm, hn, hq, hle, mirrorQuiverGt], fun hlt ↦ ?_⟩
  have hnot : ¬(N ≤ d.p) := by omega
  obtain ⟨_, _, _, hB, hA, _⟩ := typeI3dRed_params (n := d.n) d.q_pos
  simp [typeI3dRedFreeHypers, typeI3dRedX_def, hm, hn, hq, hx, hnot, hB, hA, mirrorQuiverLt]
/-- Gauge algebra kind (`u` vs `su`) of a node in a mixed linear quiver (`3dbNkg0`, `3dbNkl0`). -/
inductive GaugeGroupKind where
  /-- Unitary gauge node $\mathfrak{u}(r)$. -/
  | unitary
  /-- Special unitary gauge node $\mathfrak{su}(r)$. -/
  | specialUnitary
  deriving DecidableEq
/-- A single node `(kind, rank)` of a mixed unitary/special-unitary linear quiver. -/
@[ext] structure MixedGaugeNode where
  /-- Unitary or special unitary gauge factor. -/
  kind : GaugeGroupKind
  /-- Rank `r` of $\mathfrak{u}(r)$ or $\mathfrak{su}(r)$. -/
  rank : ℕ
  deriving DecidableEq
/-- Unitary tail segment $\Xi[Y] = \mathfrak{u}(Y+(m_A-1)x) - \cdots - \mathfrak{u}(Y+x)$
(Section 2.4.2, L951--961). -/
def typeI3dRedXi (Y mA x : ℕ) : List MixedGaugeNode :=
  (List.range (mA - 1)).map fun j ↦ ⟨.unitary, Y + (mA - 1 - j) * x⟩
theorem typeI3dRedXi_def (Y mA x : ℕ) :
    typeI3dRedXi Y mA x = (List.range (mA - 1)).map fun j ↦ ⟨.unitary, Y + (mA - 1 - j) * x⟩ := by
  rfl
/-- Mixed linear quiver for the Type I direct 3d reduction when $p \ge N$ (`3dbNkg0`, L827--878). -/
def typeI3dRedQuiverGt (p N : ℕ) : List MixedGaugeNode :=
  let m := Nat.gcd N p; let n := N / m; let q := p / m
  (List.range m).flatMap fun r ↦
    let Y := (m - 1 - r) * n
    (List.range (n - 1)).map (fun j ↦ ⟨.unitary, Y + (n - 1 - j)⟩) ++
      if r + 1 < m then List.replicate (q - n) ⟨.unitary, Y⟩ ++ [⟨.specialUnitary, Y⟩] else []
/-- Mixed linear quiver for the Type I direct 3d reduction when $p \le N$ (`3dbNkl0`, L904--962). -/
def typeI3dRedQuiverLt (p N : ℕ) : List MixedGaugeNode :=
  let m := Nat.gcd N p; let n := N / m; let q := p / m
  let x := typeI3dRedX p N; let mA := typeI3dRedMA q n x; let mB := typeI3dRedMB q n x
  (List.range m).flatMap fun r ↦
    let Y := (m - 1 - r) * n
    (List.range mB).map (fun j ↦ ⟨.unitary, Y + n - (j + 1) * (x + 1)⟩) ++
      typeI3dRedXi Y mA x ++ if r + 1 < m then [⟨.specialUnitary, Y⟩] else []
private theorem countP_flatMap_range_if {m : ℕ} (f : ℕ → List MixedGaugeNode)
    (hf : ∀ r < m, (f r).countP (fun g ↦ g.kind == .specialUnitary) = if r + 1 < m then 1 else 0) :
    ((List.range m).flatMap f).countP (fun g ↦ g.kind == .specialUnitary) = m - 1 := by
  rw [List.countP_flatMap, show (List.range m).map
      ((List.countP fun g : MixedGaugeNode ↦ g.kind == .specialUnitary) ∘ f) =
      (List.range m).map (fun r ↦ if r + 1 < m then 1 else 0) from
    List.map_congr_left fun r hr ↦ hf r (List.mem_range.mp hr)]
  rcases m with _ | m
  · simp
  · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h1 : (List.range m).map (fun r ↦ if r + 1 < m + 1 then 1 else 0) = List.replicate m 1 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi; simp [hi]
    rw [h1, List.sum_replicate, smul_eq_mul, mul_one]; simp
/-- The $p \ge N$ Type I direct-reduction quiver has exactly `gcd N p - 1` `su` nodes (L882). -/
theorem typeI3dRedQuiverGt_suCount (p N : ℕ) :
    (typeI3dRedQuiverGt p N).countP (fun g ↦ g.kind == .specialUnitary) = Nat.gcd N p - 1 := by
  refine countP_flatMap_range_if _ fun r _ ↦ ?_
  rw [List.countP_append, List.countP_map, List.countP_eq_zero.mpr (by simp), zero_add]
  split_ifs <;> simp [List.countP_replicate]
/-- The $p \le N$ Type I direct-reduction quiver has exactly `gcd N p - 1` `su` nodes (L964). -/
theorem typeI3dRedQuiverLt_suCount (p N : ℕ) :
    (typeI3dRedQuiverLt p N).countP (fun g ↦ g.kind == .specialUnitary) = Nat.gcd N p - 1 := by
  refine countP_flatMap_range_if _ fun r _ ↦ ?_
  rw [List.countP_append, List.countP_append, typeI3dRedXi_def, List.countP_map, List.countP_map,
    List.countP_eq_zero.mpr (by simp), List.countP_eq_zero.mpr (by simp), zero_add, zero_add]
  split_ifs <;> simp
/-- Coincidence at $p = N$ (L821 and footnote L902): both direct-reduction quiver prescriptions
produce the exact same list of `N - 1` special-unitary nodes `[su(N-1), ..., su(1)]`. -/
theorem typeI3dRedQuiver_eq_of_eq {N : ℕ} (hN : 0 < N) :
    typeI3dRedQuiverGt N N = typeI3dRedQuiverLt N N := by
  simp only [typeI3dRedQuiverGt, typeI3dRedQuiverLt, Nat.gcd_self, Nat.div_self hN,
    typeI3dRedX_def, typeI3dRedMA_def, typeI3dRedMB_def, typeI3dRedXi_def]
  simp
private theorem sort_typeI3dRedPartition {q N : ℕ} (hq : 0 < q) (hle : q ≤ N) :
    (typeI3dRedPartition q N hq).parts.sort (· ≥ ·) =
      List.replicate (typeI3dRedMB q N (N / q)) (N / q + 1) ++
        List.replicate (typeI3dRedMA q N (N / q)) (N / q) := by
  rw [typeI3dRedPartition_parts_of_le hq hle, ← Multiset.coe_replicate, ← Multiset.coe_replicate,
    Multiset.coe_add, Multiset.coe_sort]
  refine List.mergeSort_of_pairwise (List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)),
      List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)), fun a ha b hb ↦ by
        rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
        exact decide_eq_true (Nat.le_succ _)⟩)
/-- Coprime Type I direct-reduction theorem (`3dbNkg0GCD1`, `3dbNkl0GCD1`, `eq:rhoIkl0`): when
`gcd N p = 1`, both `typeI3dRedQuiverGt` (for `N ≤ p`) and `typeI3dRedQuiverLt` (for `p ≤ N`) have
length `(typeI3dRedPartition p N).parts.card - 1`, purely unitary nodes, and node ranks matching
`tRhoSigmaGaugeInt (typeI3dRedPartition p N) [1^N] (i + 1)`. -/
theorem typeI3dRedQuiver_coprime_ranks_eq {p N : ℕ} (hp : 0 < p) (hcop : Nat.gcd N p = 1) :
    (N ≤ p → (typeI3dRedQuiverGt p N).length = (typeI3dRedPartition p N hp).parts.card - 1 ∧
      ∀ (i : ℕ) (hi : i < (typeI3dRedQuiverGt p N).length),
        (typeI3dRedQuiverGt p N)[i].kind = .unitary ∧
        ((typeI3dRedQuiverGt p N)[i].rank : ℤ) = tRhoSigmaGaugeInt
          (typeI3dRedPartition p N hp) (TauCeti.Nat.Partition.ones N) (i + 1)) ∧
    (p ≤ N → (typeI3dRedQuiverLt p N).length = (typeI3dRedPartition p N hp).parts.card - 1 ∧
      ∀ (i : ℕ) (hi : i < (typeI3dRedQuiverLt p N).length),
        (typeI3dRedQuiverLt p N)[i].kind = .unitary ∧
        ((typeI3dRedQuiverLt p N)[i].rank : ℤ) = tRhoSigmaGaugeInt
          (typeI3dRedPartition p N hp) (TauCeti.Nat.Partition.ones N) (i + 1)) := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hq : typeI3dRedQuiverGt p N =
        (List.range (N - 1)).map fun j ↦ ⟨.unitary, N - 1 - j⟩ := by
      simp [typeI3dRedQuiverGt, hcop]
    rw [hq, typeI3dRedPartition_of_le hp hle, TauCeti.Nat.Partition.ones_parts]
    refine ⟨by simp, fun i hi ↦ ?_⟩
    simp only [List.length_map, List.length_range] at hi
    rw [List.getElem_map, List.getElem_range]
    refine ⟨rfl, ?_⟩
    rw [tSuN_gauge_eq (by omega) (by omega)]; exact congrArg Nat.cast (by dsimp; omega)
  · set x := N / p; set mA := typeI3dRedMA p N x; set mB := typeI3dRedMB p N x
    obtain ⟨hAB, hmA1, _, _, _, hsum⟩ := typeI3dRed_params (n := N) hp
    have hAB' : mA + mB = p := hAB
    have hmA1' : 1 ≤ mA := hmA1
    have hsum' : mB * (x + 1) + mA * x = N := hsum
    have hq : typeI3dRedQuiverLt p N =
        (List.range mB).map (fun j ↦ (⟨.unitary, N - (j + 1) * (x + 1)⟩ : MixedGaugeNode)) ++
          (List.range (mA - 1)).map (fun j ↦ (⟨.unitary, (mA - 1 - j) * x⟩ : MixedGaugeNode)) := by
      simp [typeI3dRedQuiverLt, typeI3dRedXi_def, typeI3dRedX_def, hcop, x, mA, mB]
    have hcard : (typeI3dRedPartition p N hp).parts.card = p := by
      rw [typeI3dRedPartition_parts_of_le hp hle]; simp only [Multiset.card_add,
        Multiset.card_replicate]; omega
    rw [hq, hcard]
    refine ⟨by simp; omega, fun i hi ↦ ?_⟩
    have hlen : i < mB + (mA - 1) := by simpa using hi
    have hgauge : tRhoSigmaGaugeInt (typeI3dRedPartition p N hp)
        (TauCeti.Nat.Partition.ones N) (i + 1) =
        (N : ℤ) - (((List.replicate mB (x + 1) ++ List.replicate mA x).take (i + 1)).sum : ℤ) := by
      rw [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_ones,
        ite_eq_right_iff.mpr (fun h ↦ by omega), sort_typeI3dRedPartition hp hle]
    rw [hgauge]
    by_cases hlt : i < mB
    · have hi1 : i < ((List.range mB).map
          (fun j ↦ (⟨.unitary, N - (j + 1) * (x + 1)⟩ : MixedGaugeNode))).length := by
        simpa using hlt
      rw [List.getElem_append_left hi1, List.getElem_map, List.getElem_range]
      refine ⟨rfl, ?_⟩
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left (by omega : i + 1 ≤ mB), List.sum_replicate, smul_eq_mul]
      have hleN : (i + 1) * (x + 1) ≤ N := by
        have := Nat.mul_le_mul_right (x + 1) (show i + 1 ≤ mB by omega); omega
      exact (Nat.cast_sub hleN).trans (by rfl)
    · have hi1 : ¬(i < ((List.range mB).map
          (fun j ↦ (⟨.unitary, N - (j + 1) * (x + 1)⟩ : MixedGaugeNode))).length) := by
        simpa using hlt
      rw [List.getElem_append_right (not_lt.mp hi1), List.getElem_map, List.getElem_range]
      refine ⟨rfl, ?_⟩
      simp only [List.length_map, List.length_range]
      rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_replicate,
        List.take_replicate, min_eq_left (by omega : i + 1 - mB ≤ mA), List.sum_append,
        List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
      have heqN : (mA - 1 - (i - mB)) * x + (mB * (x + 1) + (i + 1 - mB) * x) = N := by
        have : (mA - 1 - (i - mB)) * x + (i + 1 - mB) * x = mA * x := by
          rw [← add_mul, show mA - 1 - (i - mB) + (i + 1 - mB) = mA by omega]
        omega
      dsimp; rw [← heqN]; push_cast; ring

end TypeIReduction3d

end Papers.arxiv_2311_12123
