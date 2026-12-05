module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "On extremal
   problems on multigraphs", arXiv:2301.10430, https://arxiv.org/abs/2301.10430, DOI:
   https://doi.org/10.1007/s00373-024-02850-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.MultigraphProductTuran
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity

/-!
# Partition Optimization for Turán Multigraphs `T_{2,2}(a, n)`

This module proves the Section 2 partition optimization results of Ran Gu and Shuaichao Wang
("On extremal problems on multigraphs", `arXiv:2301.10430`), computing the edge sums and products
in `T_{2,2}(a, n)`, verifying `Σ_{2,2}(a, 5) = 10a + 4`, establishing monotonicity and the limit
`lim_{a → ∞} F(a) = 3` for `F(a) = ln(1 - 3/(a+1)) / ln(1 - 1/(a+1))`, proving Lemmas `\label{MS}`
and `\label{l2}`, and evaluating `Π_{2,2}(a, 5)`, `Π_{2,2}(a, 6)`, and `Π_{2,2}(a, 7)`.

## Source correspondence

- `MULTIGRAPH.tex`:
  - Line 162: `sigma_two_two_five` (`Σ_{2,2}(a, 5) = 10a + 4`).
  - Lemma 2 (`\label{MS}`, L186–238): `turan22Prod_eq_turanMaxProd_iff`,
    `isTuranMultigraph_prod_eq_max_iff`, `turanMaxProd_two_two_eq_of_mem_Ioc`.
  - Lemma 3 (`\label{l2}`, L240–249): `turan22Prod_two_eq_turanMaxProd_iff`,
    `isTuranMultigraph_partZero_card_two_eq_max_iff`.
  - Lines 251–252: `logRatioF`, `logRatioF_strictAntiOn`, `three_lt_logRatioF`,
    `logRatioF_three_lt_five`, `logRatioF_lt_five`, `tendsto_logRatioF_atTop`.
  - Lines 300–303, 434–447, 455–456: `pi_two_two_five`, `pi_two_two_six_three_four`,
    `pi_two_two_six_ge_five`, `pi_two_two_seven`.

## Formalization Notes

None in this module (Lemma 1 `\label{gg}` erratum is recorded in `SmallCasesAndAsymptotics.lean`).
-/

namespace Papers.arxiv_2301_10430

public section

open Finset Filter Topology ExtremalMultigraph TauCeti.UniformHypergraph

/-! ### 1. Exact Sums and Products on `T_{2,2}(a, n)` -/

/-- The total edge multiplicity of a multigraph in `T_{2,2}(a, n)` whose first part `V₀` has size
`x`: `(a - 2) * C(x, 2) + a * C(n - x, 2) + (a + 1) * x * (n - x)`. -/
def turan22Edges (a n x : ℕ) : ℕ :=
  (a - 2) * x.choose 2 + a * (n - x).choose 2 + (a + 1) * (x * (n - x))

/-- Evaluates `turan22Edges`. -/
@[simp] lemma turan22Edges_apply (a n x : ℕ) :
    turan22Edges a n x =
      (a - 2) * x.choose 2 + a * (n - x).choose 2 + (a + 1) * (x * (n - x)) := by rfl

/-- The multiplicity product of a multigraph in `T_{2,2}(a, n)` whose first part `V₀` has size
`x`: `(a - 2) ^ C(x, 2) * a ^ C(n - x, 2) * (a + 1) ^ (x * (n - x))`. -/
def turan22Prod (a n x : ℕ) : ℕ :=
  (a - 2) ^ x.choose 2 * a ^ (n - x).choose 2 * (a + 1) ^ (x * (n - x))

/-- Evaluates `turan22Prod`. -/
@[simp] lemma turan22Prod_apply (a n x : ℕ) :
    turan22Prod a n x =
      (a - 2) ^ x.choose 2 * a ^ (n - x).choose 2 * (a + 1) ^ (x * (n - x)) := by rfl

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k * k := by
  rcases k with _ | k
  · simp
  · rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k,
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]
    ring

/-- The number of pairs in `Fin n` splits across any `x ≤ n` as
`C(x, 2) + C(n - x, 2) + x * (n - x) = C(n, 2)`. -/
lemma choose_two_split {n x : ℕ} (hx : x ≤ n) :
    x.choose 2 + (n - x).choose 2 + x * (n - x) = n.choose 2 := by
  have h1 := two_mul_choose_two_add x
  have h2 := two_mul_choose_two_add (n - x)
  have h3 := two_mul_choose_two_add n
  zify [hx] at h1 h2 h3 ⊢
  nlinarith

private lemma turan22_pair_partition {n : ℕ} (c : Fin n → Fin 2) :
    let V₀ := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0)
    let V₁ := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 1)
    let p₀ := V₀.powersetCard 2
    let p₁ := V₁.powersetCard 2
    let pC := (V₀ ×ˢ V₁).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))
    p₀ ∪ p₁ ∪ pC = (Finset.univ : Finset (Fin n)).powersetCard 2 ∧
      Disjoint p₀ p₁ ∧ Disjoint (p₀ ∪ p₁) pC ∧
      #V₀ + #V₁ = n ∧ #pC = #V₀ * #V₁ := by
  dsimp only
  set V₀ := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0)
  set V₁ := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 1)
  set p₀ := V₀.powersetCard 2
  set p₁ := V₁.powersetCard 2
  set pC := (V₀ ×ˢ V₁).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))
  have hV_disj : Disjoint V₀ V₁ := Finset.disjoint_filter.mpr fun v _ h0 h1 ↦ by
    have : (0 : Fin 2) = 1 := h0.symm.trans h1; exact absurd this (by decide)
  have hV_union : V₀ ∪ V₁ = Finset.univ := by
    ext v; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, V₀, V₁]
    by_cases h0 : c v = 0
    · exact Or.inl h0
    · refine Or.inr (Fin.ext ?_)
      have hlt := (c v).isLt
      have hval0 : (c v).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      omega
  have hV_card : #V₀ + #V₁ = n := by
    rw [← card_union_of_disjoint hV_disj, hV_union, card_univ, Fintype.card_fin]
  have hp₀₁ : Disjoint p₀ p₁ := disjoint_left.mpr fun e he₀ he₁ ↦ by
    obtain ⟨hsub₀, hc2⟩ := mem_powersetCard.mp he₀
    obtain ⟨hsub₁, -⟩ := mem_powersetCard.mp he₁
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #e)
    exact disjoint_left.mp hV_disj (hsub₀ hx) (hsub₁ hx)
  have hp₀₁C : Disjoint (p₀ ∪ p₁) pC := disjoint_left.mpr fun e he01 heC ↦ by
    rcases mem_image.mp heC with ⟨⟨u, v⟩, huv, rfl⟩
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    rcases mem_union.mp he01 with he₀ | he₁
    · exact disjoint_left.mp hV_disj ((mem_powersetCard.mp he₀).1 (mem_insert_of_mem
        (mem_singleton_self v))) hv
    · exact disjoint_left.mp hV_disj hu ((mem_powersetCard.mp he₁).1 (mem_insert_self u {v}))
  have hpC_card : #pC = #V₀ * #V₁ := by
    rw [← card_product V₀ V₁]
    refine card_image_of_injOn fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq ↦ ?_
    obtain ⟨hu₁, hv₁⟩ := mem_product.mp h₁
    obtain ⟨hu₂, hv₂⟩ := mem_product.mp h₂
    have hEq' : ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} := hEq
    have hu : u₁ = u₂ := by
      have hmem : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := hEq' ▸ mem_insert_self u₁ {v₁}
      rcases mem_insert.mp hmem with rfl | hmem'
      · rfl
      · rw [mem_singleton] at hmem'
        exact absurd (hmem' ▸ hu₁) (disjoint_right.mp hV_disj hv₂)
    have hv : v₁ = v₂ := by
      have hmem : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) :=
        hEq' ▸ mem_insert_of_mem (mem_singleton_self v₁)
      rcases mem_insert.mp hmem with hmem' | hmem'
      · exact absurd (hmem' ▸ hv₁) (disjoint_left.mp hV_disj hu₂)
      · exact mem_singleton.mp hmem'
    exact Prod.ext hu hv
  refine ⟨?_, hp₀₁, hp₀₁C, hV_card, hpC_card⟩
  ext e
  simp only [mem_union, mem_powersetCard, subset_univ, true_and, p₀, p₁, pC]
  constructor
  · rintro ((⟨-, hc⟩ | ⟨-, hc⟩) | hC)
    · exact hc
    · exact hc
    · rcases mem_image.mp hC with ⟨⟨u, v⟩, huv, rfl⟩
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      exact card_pair (fun h ↦ disjoint_left.mp hV_disj hu (h ▸ hv))
  · intro hc
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hc
    have hx : x ∈ V₀ ∪ V₁ := hV_union ▸ mem_univ x
    have hy : y ∈ V₀ ∪ V₁ := hV_union ▸ mem_univ y
    rcases mem_union.mp hx with hx0 | hx1 <;> rcases mem_union.mp hy with hy0 | hy1
    · left; left; exact ⟨insert_subset hx0 (singleton_subset_iff.mpr hy0), card_pair hxy⟩
    · right; exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx0, hy1⟩, rfl⟩
    · right; exact mem_image.mpr ⟨(y, x), mem_product.mpr ⟨hy0, hx1⟩, pair_comm y x⟩
    · left; right; exact ⟨insert_subset hx1 (singleton_subset_iff.mpr hy1), card_pair hxy⟩

private lemma turanWeight_two_two_on_parts {n a : ℕ} (c : Fin n → Fin 2) :
    let V₀ := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0)
    let V₁ := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 1)
    let p₀ := V₀.powersetCard 2
    let p₁ := V₁.powersetCard 2
    let pC := (V₀ ×ˢ V₁).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))
    (∀ e ∈ p₀, turanWeight 2 2 a c e = a - 2) ∧
      (∀ e ∈ p₁, turanWeight 2 2 a c e = a) ∧
      (∀ e ∈ pC, turanWeight 2 2 a c e = a + 1) := by
  dsimp only
  set V₀ := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0)
  set V₁ := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 1)
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp he
    rw [turanWeight_def]
    have h0 : ∀ z ∈ e, (c z).val = 0 := fun z hz ↦ by rw [(mem_filter.mp (hsub hz)).2]; rfl
    simp only [hcard, ↓reduceDIte, eq_true h0, ↓reduceIte]
  · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp he
    rw [turanWeight_def]
    obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < #e)
    have hx1 := (mem_filter.mp (hsub hx₀)).2
    have hnot0 : ¬∀ z ∈ e, (c z).val = 0 := fun h ↦ by
      have := h x₀ hx₀; rw [hx1] at this; norm_num at this
    have heq : ∀ z ∈ e, ∀ w ∈ e, c z = c w := fun z hz w hw ↦
      (mem_filter.mp (hsub hz)).2.trans (mem_filter.mp (hsub hw)).2.symm
    simp only [hcard, ↓reduceDIte, eq_false hnot0, eq_true heq, ↓reduceIte]
  · rcases mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    have hu0 := (mem_filter.mp hu).2
    have hv1 := (mem_filter.mp hv).2
    have huv_ne : u ≠ v := fun h ↦ by
      have : (0 : Fin 2) = 1 := hu0.symm.trans (h ▸ hv1); exact absurd this (by decide)
    rw [turanWeight_pair huv_ne]
    simp [hu0, hv1]

/-- Exact edge sum of `turanWeight 2 2 a c` in terms of `#V₀ = #{v | c v = 0}`. -/
theorem uniformTotalWeight_turanWeight_two_two {n a : ℕ} (c : Fin n → Fin 2) :
    let x := #((Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0))
    uniformTotalWeight 2 (turanWeight 2 2 a c) = turan22Edges a n x := by
  obtain ⟨hunion, hp₀₁, hp₀₁C, hV_card, hpC_card⟩ := turan22_pair_partition c
  obtain ⟨hw₀, hw₁, hwC⟩ := turanWeight_two_two_on_parts (a := a) c
  have hV₁ := Nat.eq_sub_of_add_eq' hV_card
  dsimp only
  rw [uniformTotalWeight_def, ← hunion, sum_union hp₀₁C, sum_union hp₀₁,
    sum_congr rfl hw₀, sum_congr rfl hw₁, sum_congr rfl hwC,
    sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    card_powersetCard, card_powersetCard, hpC_card, hV₁, turan22Edges_apply]
  ring

/-- Exact multiplicity product of `turanWeight 2 2 a c` in terms of `#V₀ = #{v | c v = 0}`. -/
theorem uniformTotalProd_turanWeight_two_two {n a : ℕ} (c : Fin n → Fin 2) :
    let x := #((Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0))
    uniformTotalProd 2 (turanWeight 2 2 a c) = turan22Prod a n x := by
  obtain ⟨hunion, hp₀₁, hp₀₁C, hV_card, hpC_card⟩ := turan22_pair_partition c
  obtain ⟨hw₀, hw₁, hwC⟩ := turanWeight_two_two_on_parts (a := a) c
  have hV₁ := Nat.eq_sub_of_add_eq' hV_card
  dsimp only
  rw [uniformTotalProd_def, ← hunion, prod_union hp₀₁C, prod_union hp₀₁,
    prod_congr rfl hw₀, prod_congr rfl hw₁, prod_congr rfl hwC,
    prod_const, prod_const, prod_const,
    card_powersetCard, card_powersetCard, hpC_card, hV₁, turan22Prod_apply]

/-- For every `x ≤ n`, there exists a 2-partition `c : Fin n → Fin 2` with `#{v | c v = 0} = x`. -/
lemma exists_partition_card_zero {n x : ℕ} (hx : x ≤ n) :
    ∃ c : Fin n → Fin 2, #((Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0)) = x := by
  let c : Fin n → Fin 2 := fun i ↦ if i.val < x then 0 else 1
  refine ⟨c, ?_⟩
  have hfilt : (Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0) =
      (Finset.univ : Finset (Fin n)).filter (fun v ↦ v.val < x) := by
    ext v; simp [c]
  rw [hfilt]
  have hbij : #((Finset.univ : Finset (Fin n)).filter (fun v ↦ v.val < x)) = #(Finset.range x) :=
    card_bij (fun v _ ↦ v.val) (fun _ hv ↦ mem_range.mpr (mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (mem_range.mp hk) hx⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
  rw [hbij, card_range]

/-- `Σ_{2,2}(a, n)` equals the maximum of `turan22Edges a n x` over `x ≤ n`. -/
theorem turanMaxEdges_two_two_eq_sup (a n : ℕ) :
    turanMaxEdges 2 2 a n = (Finset.range (n + 1)).sup (turan22Edges a n) := by
  rw [turanMaxEdges_def]
  refine le_antisymm (csSup_le ?_ ?_) ?_
  · obtain ⟨c, _⟩ := exists_partition_card_zero (Nat.zero_le n)
    exact ⟨_, turanWeight 2 2 a c, isTuranMultigraph_turanWeight 2 2 a c, rfl⟩
  · rintro m ⟨w, hw, rfl⟩
    obtain ⟨c, hc⟩ := (isTuranMultigraph_def _ _ _ _).mp hw
    have hwt : uniformTotalWeight 2 w = uniformTotalWeight 2 (turanWeight 2 2 a c) := by
      rw [uniformTotalWeight_def, uniformTotalWeight_def]
      exact sum_congr rfl fun e he ↦ hc e (mem_powersetCard.mp he).2
    rw [hwt, uniformTotalWeight_turanWeight_two_two]
    exact le_sup (mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using card_filter_le (Finset.univ : Finset (Fin n)) (fun v ↦ c v = 0))))
  · rw [Finset.sup_le_iff]
    intro x hx
    obtain ⟨c, hc⟩ := exists_partition_card_zero (Nat.lt_succ_iff.mp (mem_range.mp hx))
    have hm : turan22Edges a n x ∈
        {m : ℕ | ∃ w : Finset (Fin n) → ℕ,
          IsTuranMultigraph 2 2 a w ∧ uniformTotalWeight 2 w = m} :=
      ⟨turanWeight 2 2 a c, isTuranMultigraph_turanWeight 2 2 a c, by
        rw [uniformTotalWeight_turanWeight_two_two, hc]⟩
    exact le_csSup (bddAbove_turanMaxEdges_set 2 2 a n) hm

/-- `Π_{2,2}(a, n)` equals the maximum of `turan22Prod a n x` over `x ≤ n`. -/
theorem turanMaxProd_two_two_eq_sup (a n : ℕ) :
    turanMaxProd 2 2 a n = (Finset.range (n + 1)).sup (turan22Prod a n) := by
  rw [turanMaxProd_def]
  refine le_antisymm (csSup_le ?_ ?_) ?_
  · obtain ⟨c, _⟩ := exists_partition_card_zero (Nat.zero_le n)
    exact ⟨_, turanWeight 2 2 a c, isTuranMultigraph_turanWeight 2 2 a c, rfl⟩
  · rintro m ⟨w, hw, rfl⟩
    obtain ⟨c, hc⟩ := (isTuranMultigraph_def _ _ _ _).mp hw
    have hprod : uniformTotalProd 2 w = uniformTotalProd 2 (turanWeight 2 2 a c) := by
      rw [uniformTotalProd_def, uniformTotalProd_def]
      exact prod_congr rfl fun e he ↦ hc e (mem_powersetCard.mp he).2
    rw [hprod, uniformTotalProd_turanWeight_two_two]
    exact le_sup (mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using card_filter_le (Finset.univ : Finset (Fin n)) (fun v ↦ c v = 0))))
  · rw [Finset.sup_le_iff]
    intro x hx
    obtain ⟨c, hc⟩ := exists_partition_card_zero (Nat.lt_succ_iff.mp (mem_range.mp hx))
    have hm : turan22Prod a n x ∈
        {m : ℕ | ∃ w : Finset (Fin n) → ℕ,
          IsTuranMultigraph 2 2 a w ∧ uniformTotalProd 2 w = m} :=
      ⟨turanWeight 2 2 a c, isTuranMultigraph_turanWeight 2 2 a c, by
        rw [uniformTotalProd_turanWeight_two_two, hc]⟩
    exact le_csSup (bddAbove_turanMaxProd_set 2 2 a n) hm

/-- Verification that `Σ_{2,2}(a, 5) = 10a + 4` for `a ≥ 2`. -/
theorem sigma_two_two_five {a : ℕ} (ha : 2 ≤ a) :
    turanMaxEdges 2 2 a 5 = 10 * a + 4 := by
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  have hc3 : (3 : ℕ).choose 2 = 3 := by decide
  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
  have hc5 : (5 : ℕ).choose 2 = 10 := by decide
  rw [turanMaxEdges_two_two_eq_sup]
  refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
  · rw [mem_range] at hx
    rcases x with _ | _ | _ | _ | _ | _ | x
    · rw [turan22Edges_apply, hc5]; simp; omega
    · rw [turan22Edges_apply, hc4]; simp; omega
    · rw [turan22Edges_apply, hc2, hc3]; simp; omega
    · rw [turan22Edges_apply, hc2, hc3]; simp; omega
    · rw [turan22Edges_apply, hc4]; simp; omega
    · rw [turan22Edges_apply, hc5]; simp; omega
    · omega
  · calc 10 * a + 4 = turan22Edges a 5 1 := by
          rw [turan22Edges_apply, hc4]; simp; ring
      _ ≤ (Finset.range (5 + 1)).sup (turan22Edges a 5) :=
          le_sup (show (1 : ℕ) ∈ range 6 by decide)

/-! ### 2. Analysis of `F(a) = ln(1 - 3/(a+1)) / ln(1 - 1/(a+1))` -/

/-- The logarithmic ratio function `F(a) = ln(1 - 3/(a+1)) / ln(1 - 1/(a+1))` governing the
optimal part size in `T_{2,2}(a, n)`. -/
noncomputable def logRatioF (a : ℝ) : ℝ :=
  Real.log (1 - 3 / (a + 1)) / Real.log (1 - 1 / (a + 1))

/-- Definitional unfolding of `logRatioF`. -/
lemma logRatioF_def (a : ℝ) :
    logRatioF a = Real.log (1 - 3 / (a + 1)) / Real.log (1 - 1 / (a + 1)) := by rfl

/-- Evaluation of `logRatioF a`. -/
@[simp] lemma logRatioF_apply (a : ℝ) :
    logRatioF a = Real.log (1 - 3 / (a + 1)) / Real.log (1 - 1 / (a + 1)) := by rfl

lemma logRatioF_eq_div {a : ℝ} (ha : 2 < a) :
    logRatioF a = Real.log ((a - 2) / (a + 1)) / Real.log (a / (a + 1)) := by
  have ha1 : a + 1 ≠ 0 := by linarith
  rw [logRatioF_apply]
  congr 2 <;> field_simp <;> ring

lemma log_num_neg {a : ℝ} (ha : 2 < a) : Real.log (1 - 3 / (a + 1)) < 0 := by
  refine Real.log_neg (by rw [sub_pos, div_lt_one (by linarith)]; linarith) ?_
  rw [sub_lt_self_iff]
  positivity

lemma log_den_neg {a : ℝ} (ha : 0 < a) : Real.log (1 - 1 / (a + 1)) < 0 := by
  refine Real.log_neg (by rw [sub_pos, div_lt_one (by linarith)]; linarith) ?_
  rw [sub_lt_self_iff]
  positivity

/-- For all `a > 2`, `3 < F(a)`. -/
theorem three_lt_logRatioF {a : ℝ} (ha : 2 < a) : 3 < logRatioF a := by
  have hden := log_den_neg (by linarith : 0 < a)
  rw [logRatioF_apply, lt_div_iff_of_neg hden]
  have h01 : 0 < 1 - 3 / (a + 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h02 : 0 < 1 - 1 / (a + 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [show (3 : ℝ) * Real.log (1 - 1 / (a + 1)) = Real.log ((1 - 1 / (a + 1)) ^ 3) from by
    rw [Real.log_pow]; norm_num]
  refine Real.log_lt_log h01 ?_
  have h1 : 1 - 3 / (a + 1) = (a - 2) / (a + 1) := by field_simp; ring
  have h2 : (1 - 1 / (a + 1)) ^ 3 = (a / (a + 1)) ^ 3 := by
    congr 1; field_simp; ring
  rw [h1, h2, div_pow, div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-- For all `a ≥ 3`, `F(a)` is strictly decreasing (`StrictAntiOn logRatioF (Set.Ici 3)`). -/
theorem logRatioF_strictAntiOn : StrictAntiOn logRatioF (Set.Ici (3 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 3) ?_ ?_
  · refine ContinuousOn.div ?_ ?_ fun a ha ↦ (log_den_neg (by linarith [Set.mem_Ici.mp ha])).ne
    · refine ContinuousOn.log ?_ fun a ha ↦ ?_
      · refine continuousOn_const.sub
          (continuousOn_const.div (continuousOn_id.add continuousOn_const)
            fun a ha ↦ by linarith [Set.mem_Ici.mp ha])
      · have := Set.mem_Ici.mp ha
        have : 0 < 1 - 3 / (a + 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
        exact this.ne'
    · refine ContinuousOn.log ?_ fun a ha ↦ ?_
      · refine continuousOn_const.sub
          (continuousOn_const.div (continuousOn_id.add continuousOn_const)
            fun a ha ↦ by linarith [Set.mem_Ici.mp ha])
      · have := Set.mem_Ici.mp ha
        have : 0 < 1 - 1 / (a + 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
        exact this.ne'
  · intro a ha
    rw [interior_Ici] at ha
    have ha3 : 3 < a := Set.mem_Ioi.mp ha
    have ha0 : 0 < a := by linarith
    have ha2 : 0 < a - 2 := by linarith
    let g : ℝ → ℝ := fun x ↦ Real.log (1 - 3 / (x + 1))
    let h : ℝ → ℝ := fun x ↦ Real.log (1 - 1 / (x + 1))
    have hha1 : a + 1 ≠ 0 := by linarith
    have hnum_pos : 0 < 1 - 3 / (a + 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hden_pos : 0 < 1 - 1 / (a + 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hg_at : HasDerivAt g (3 / ((a - 2) * (a + 1))) a := by
      have h1 : HasDerivAt (fun x ↦ 1 - 3 / (x + 1)) (3 / (a + 1) ^ 2) a := by
        have hd := (hasDerivAt_const a (1 : ℝ)).fun_sub
          ((hasDerivAt_const a (3 : ℝ)).fun_div ((hasDerivAt_id a).fun_add (hasDerivAt_const a 1))
            hha1)
        exact hd.congr_deriv (by dsimp; ring)
      refine (h1.log hnum_pos.ne').congr_deriv ?_
      have hsub : 1 - 3 / (a + 1) = (a - 2) / (a + 1) := by field_simp [hha1]; ring
      rw [hsub]; field_simp [hha1, ha2.ne']
    have hh_at : HasDerivAt h (1 / (a * (a + 1))) a := by
      have h1 : HasDerivAt (fun x ↦ 1 - 1 / (x + 1)) (1 / (a + 1) ^ 2) a := by
        have hd := (hasDerivAt_const a (1 : ℝ)).fun_sub
          ((hasDerivAt_const a (1 : ℝ)).fun_div ((hasDerivAt_id a).fun_add (hasDerivAt_const a 1))
            hha1)
        exact hd.congr_deriv (by dsimp; ring)
      refine (h1.log hden_pos.ne').congr_deriv ?_
      have hsub : 1 - 1 / (a + 1) = a / (a + 1) := by field_simp [hha1]; ring
      rw [hsub]; field_simp [hha1, ha0.ne']
    have hden_nz : h a ≠ 0 := (log_den_neg ha0).ne
    have hF_deriv : HasDerivAt logRatioF
        ((3 / ((a - 2) * (a + 1)) * h a - g a * (1 / (a * (a + 1)))) / (h a) ^ 2) a :=
      hg_at.div hh_at hden_nz
    rw [hF_deriv.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero hden_nz)
    have hconv := Real.strictConvexOn_mul_log
    have hx₀ : 1 - 3 / (a + 1) ∈ Set.Ici (0 : ℝ) := hnum_pos.le
    have hx₂ : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    have hne : 1 - 3 / (a + 1) ≠ (1 : ℝ) := by
      intro heq; have : 3 / (a + 1) = 0 := by linarith
      exact (div_pos (by norm_num) (by linarith : 0 < a + 1)).ne' this
    have hmix := hconv.2 hx₀ hx₂ hne (show (0 : ℝ) < 1 / 3 by norm_num)
      (show (0 : ℝ) < 2 / 3 by norm_num) (by norm_num)
    have hid_x : (1 / 3 : ℝ) • (1 - 3 / (a + 1)) + (2 / 3 : ℝ) • (1 : ℝ) = 1 - 1 / (a + 1) := by
      simp only [smul_eq_mul]; ring
    rw [hid_x] at hmix
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hmix
    have hlhs : 1 - 1 / (a + 1) = a / (a + 1) := by field_simp; ring
    have hrhs : 1 - 3 / (a + 1) = (a - 2) / (a + 1) := by field_simp; ring
    have hkey : a * h a < (1 / 3 : ℝ) * (a - 2) * g a := by
      have hmul : (a + 1) * ((1 - 1 / (a + 1)) * h a) <
          (a + 1) * ((1 / 3 : ℝ) * ((1 - 3 / (a + 1)) * g a)) :=
        mul_lt_mul_of_pos_left hmix (by linarith)
      have hl : (a + 1) * ((1 - 1 / (a + 1)) * h a) = a * h a := by
        rw [hlhs]; field_simp
      have hr : (a + 1) * ((1 / 3 : ℝ) * ((1 - 3 / (a + 1)) * g a)) =
          (1 / 3 : ℝ) * (a - 2) * g a := by
        rw [hrhs]; field_simp
      linarith
    have hpos_coeff : (0 : ℝ) < a * (a - 2) * (a + 1) := by positivity
    have hneg_mul :
        (a * (a - 2) * (a + 1)) * (3 / ((a - 2) * (a + 1)) * h a - g a * (1 / (a * (a + 1)))) <
          0 := by
      have hid1 : (a * (a - 2) * (a + 1)) *
          (3 / ((a - 2) * (a + 1)) * h a - g a * (1 / (a * (a + 1)))) =
          3 * a * h a - (a - 2) * g a := by
        field_simp
      rw [hid1]
      linarith
    exact neg_of_mul_neg_right hneg_mul hpos_coeff.le

/-- `F(3) < 5` (indeed `4 < F(3) < 5`). -/
theorem logRatioF_three_lt_five : logRatioF 3 < 5 := by
  have hden := log_den_neg (by norm_num : (0 : ℝ) < 3)
  rw [logRatioF_apply, div_lt_iff_of_neg hden]
  rw [show (5 : ℝ) * Real.log (1 - 1 / (3 + 1)) = Real.log ((1 - 1 / (3 + 1)) ^ 5) from by
    rw [Real.log_pow]; norm_num]
  refine Real.log_lt_log (by norm_num) (by norm_num)

/-- `4 < F(4)`. -/
theorem four_lt_logRatioF_four : 4 < logRatioF 4 := by
  have hden := log_den_neg (by norm_num : (0 : ℝ) < 4)
  rw [logRatioF_apply, lt_div_iff_of_neg hden]
  rw [show (4 : ℝ) * Real.log (1 - 1 / (4 + 1)) = Real.log ((1 - 1 / (4 + 1)) ^ 4) from by
    rw [Real.log_pow]; norm_num]
  refine Real.log_lt_log (by norm_num) (by norm_num)

/-- `F(5) < 4`. -/
theorem logRatioF_five_lt_four : logRatioF 5 < 4 := by
  have hden := log_den_neg (by norm_num : (0 : ℝ) < 5)
  rw [logRatioF_apply, div_lt_iff_of_neg hden]
  rw [show (4 : ℝ) * Real.log (1 - 1 / (5 + 1)) = Real.log ((1 - 1 / (5 + 1)) ^ 4) from by
    rw [Real.log_pow]; norm_num]
  refine Real.log_lt_log (by norm_num) (by norm_num)

/-- For all `a ≥ 3`, `F(a) < 5`. -/
theorem logRatioF_lt_five {a : ℝ} (ha : 3 ≤ a) : logRatioF a < 5 :=
  (logRatioF_strictAntiOn.antitoneOn (by simp) ha ha).trans_lt logRatioF_three_lt_five

/-- `lim_{a → ∞} F(a) = 3`. -/
theorem tendsto_logRatioF_atTop : Tendsto logRatioF atTop (𝓝 3) := by
  have hlo : ∀ᶠ a : ℝ in atTop, 3 * (a / (a + 1)) ≤ logRatioF a := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with a ha
    have ha0 : 0 < a := by linarith
    have ha1 : 0 < a + 1 := by linarith
    have ha2 : 0 < a - 2 := by linarith
    have hx0_pos : 0 < (a - 2) / (a + 1) := div_pos ha2 ha1
    have hnum_lb : 3 / (a + 1) ≤ -Real.log ((a - 2) / (a + 1)) := by
      have h := Real.log_le_sub_one_of_pos hx0_pos
      have hid : (a - 2) / (a + 1) - 1 = -(3 / (a + 1)) := by field_simp; ring
      linarith
    have hden_ub : -Real.log (a / (a + 1)) ≤ 1 / a := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha1 ha0)
      have hdiv : Real.log ((a + 1) / a) = -Real.log (a / (a + 1)) := by
        rw [Real.log_div ha1.ne' ha0.ne', Real.log_div ha0.ne' ha1.ne']; ring
      have hid : (a + 1) / a - 1 = 1 / a := by field_simp; ring
      linarith
    have hden_pos : 0 < -Real.log (a / (a + 1)) := by
      have hlt : Real.log (a / (a + 1)) < 0 := by
        rw [← show (1 - 1 / (a + 1) : ℝ) = a / (a + 1) by field_simp; ring]
        exact log_den_neg ha0
      linarith
    have hnum_nonneg : 0 ≤ -Real.log ((a - 2) / (a + 1)) :=
      (div_nonneg (by norm_num) ha1.le).trans hnum_lb
    rw [logRatioF_eq_div (by linarith), show Real.log ((a - 2) / (a + 1)) / Real.log (a / (a + 1)) =
        (-Real.log ((a - 2) / (a + 1))) / (-Real.log (a / (a + 1))) by ring]
    calc 3 * (a / (a + 1)) = (3 / (a + 1)) / (1 / a) := by field_simp
      _ ≤ (-Real.log ((a - 2) / (a + 1))) / (1 / a) := by gcongr
      _ ≤ (-Real.log ((a - 2) / (a + 1))) / (-Real.log (a / (a + 1))) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_ub
  have hhi : ∀ᶠ a : ℝ in atTop, logRatioF a ≤ 3 * ((a + 1) / (a - 2)) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with a ha
    have ha0 : 0 < a := by linarith
    have ha1 : 0 < a + 1 := by linarith
    have ha2 : 0 < a - 2 := by linarith
    have hnum_ub : -Real.log ((a - 2) / (a + 1)) ≤ 3 / (a - 2) := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha1 ha2)
      have hdiv : Real.log ((a + 1) / (a - 2)) = -Real.log ((a - 2) / (a + 1)) := by
        rw [Real.log_div ha1.ne' ha2.ne', Real.log_div ha2.ne' ha1.ne']; ring
      have hid : (a + 1) / (a - 2) - 1 = 3 / (a - 2) := by field_simp; ring
      linarith
    have hden_lb : 1 / (a + 1) ≤ -Real.log (a / (a + 1)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha0 ha1)
      have hid : a / (a + 1) - 1 = -(1 / (a + 1)) := by field_simp; ring
      linarith
    have hden_pos : 0 < -Real.log (a / (a + 1)) := by
      have hlt : Real.log (a / (a + 1)) < 0 := by
        rw [← show (1 - 1 / (a + 1) : ℝ) = a / (a + 1) by field_simp; ring]
        exact log_den_neg ha0
      linarith
    rw [logRatioF_eq_div (by linarith), show Real.log ((a - 2) / (a + 1)) / Real.log (a / (a + 1)) =
        (-Real.log ((a - 2) / (a + 1))) / (-Real.log (a / (a + 1))) by ring]
    calc (-Real.log ((a - 2) / (a + 1))) / (-Real.log (a / (a + 1)))
        ≤ (3 / (a - 2)) / (-Real.log (a / (a + 1))) := by gcongr
      _ ≤ (3 / (a - 2)) / (1 / (a + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
      _ = 3 * ((a + 1) / (a - 2)) := by field_simp
  have ht1 : Tendsto (fun a : ℝ ↦ 3 * (a / (a + 1))) atTop (𝓝 3) := by
    have ht : Tendsto (fun a : ℝ ↦ 1 / (1 + 1 / a)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
        (by norm_num)
    simp only [add_zero, div_one] at ht
    have hEq : (fun a : ℝ ↦ 3 * (a / (a + 1))) =ᶠ[atTop] fun a : ℝ ↦ 3 * (1 / (1 + 1 / a)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      field_simp
    simpa using (ht.const_mul 3).congr' hEq.symm
  have ht2 : Tendsto (fun a : ℝ ↦ 3 * ((a + 1) / (a - 2))) atTop (𝓝 3) := by
    have ht : Tendsto (fun a : ℝ ↦ (1 + 1 / a) / (1 - 2 / a)) atTop (𝓝 ((1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).div
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    simp only [add_zero, sub_zero, div_one] at ht
    have hEq : (fun a : ℝ ↦ 3 * ((a + 1) / (a - 2))) =ᶠ[atTop]
        fun a : ℝ ↦ 3 * ((1 + 1 / a) / (1 - 2 / a)) := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
      have ha0 : a ≠ 0 := by linarith
      have ha2 : a - 2 ≠ 0 := by linarith
      field_simp
    simpa using (ht.const_mul 3).congr' hEq.symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht2 hlo hhi

/-! ### 3. Unimodality, Lemma `\label{MS}`, Lemma `\label{l2}`, and Exact `Π_{2,2}` Values -/

private lemma turan22Prod_adj_factor {a n k : ℕ} (hk : k + 1 ≤ n) :
    let M := (a - 2) ^ k.choose 2 * a ^ (n - k - 1).choose 2 * (a + 1) ^ (k * (n - k - 1))
    turan22Prod a n k = M * (a ^ (n - k - 1) * (a + 1) ^ k) ∧
      turan22Prod a n (k + 1) = M * ((a - 2) ^ k * (a + 1) ^ (n - k - 1)) := by
  have hk_choose : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  set m := n - k - 1
  have hm : n - k = m + 1 := by omega
  have hnk_choose : (n - k).choose 2 = m.choose 2 + m := by
    rw [hm, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hk_mul : k * (n - k) = k * m + k := by
    rw [hm, mul_add, mul_one]
  have hnk_mul : (k + 1) * (n - (k + 1)) = k * m + m := by
    rw [show n - (k + 1) = m by omega, add_mul, one_mul]
  refine ⟨?_, ?_⟩
  · rw [turan22Prod_apply, hnk_choose, hk_mul, pow_add, pow_add]; ring
  · rw [turan22Prod_apply, hk_choose, hnk_mul, show n - (k + 1) = m by omega, pow_add, pow_add]
    ring

private lemma pow_three_mul_cancel {a b u v : ℕ} (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v)
    (heq : 3 ^ a * u = 3 ^ b * v) : a = b ∧ u = v := by
  have hle : ∀ x y p q : ℕ, ¬ 3 ∣ q → 3 ^ x * p = 3 ^ y * q → x ≤ y := by
    intro x y p q hq h
    by_contra hlt
    have hyx : y + 1 ≤ x := by omega
    have hdvd : 3 ^ (y + 1) ∣ 3 ^ y * q := h ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hyx) p
    rw [pow_succ] at hdvd
    exact hq ((Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) y)).mp hdvd)
  have hab : a = b := le_antisymm (hle a b u v hv heq) (hle b a v u hu heq.symm)
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) a) heq⟩

/-- For integers `a ≥ 3` and `m, k ≥ 1`, `a ^ m * (a + 1) ^ k ≠ (a - 2) ^ k * (a + 1) ^ m`. -/
lemma turan22_ratio_ne_one {a m k : ℕ} (ha : 3 ≤ a) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    a ^ m * (a + 1) ^ k ≠ (a - 2) ^ k * (a + 1) ^ m := by
  intro heq
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · have hmul : a ^ m * (a + 1) ^ k = (a - 2) ^ k * (a + 1) ^ (m - k) * (a + 1) ^ k := by
      rw [heq, mul_assoc, ← pow_add, show m - k + k = m by omega]
    have h1 : a ^ m = (a - 2) ^ k * (a + 1) ^ (m - k) :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) k) hmul
    have hdvd : a + 1 ∣ a ^ m := by
      rw [h1, show m - k = (m - k - 1) + 1 by omega, pow_succ]
      exact ⟨(a - 2) ^ k * (a + 1) ^ (m - k - 1), by ring⟩
    have hcop : Nat.Coprime (a ^ m) (a + 1) :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)).pow_left m
    rw [← mul_one (a ^ m)] at hdvd
    have := Nat.eq_one_of_dvd_one (hcop.symm.dvd_of_dvd_mul_left hdvd)
    omega
  · have h1 : a ^ k = (a - 2) ^ k :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) k) heq
    have hlt : (a - 2) ^ k < a ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  · have hmul : a ^ m * (a + 1) ^ (k - m) * (a + 1) ^ m = (a - 2) ^ k * (a + 1) ^ m := by
      rw [mul_assoc, ← pow_add, show k - m + m = k by omega, heq]
    have h1 : a ^ m * (a + 1) ^ (k - m) = (a - 2) ^ k :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) m) hmul
    have hdvd_nat : a + 1 ∣ (a - 2) ^ k := by
      refine ⟨a ^ m * (a + 1) ^ (k - m - 1), ?_⟩
      rw [← h1, show (a + 1) ^ (k - m) = (a + 1) * (a + 1) ^ (k - m - 1) by
        rw [← pow_succ', show k - m - 1 + 1 = k - m by omega]]
      ring
    have hdvdZ : ((a + 1 : ℕ) : ℤ) ∣ ((-3 : ℤ) ^ k) := by
      have hd1 : ((a + 1 : ℕ) : ℤ) ∣ ((a - 2 : ℕ) : ℤ) ^ k := by exact_mod_cast hdvd_nat
      have hd2 : ((a + 1 : ℕ) : ℤ) ∣ ((a - 2 : ℕ) : ℤ) - (-3 : ℤ) := by
        refine ⟨1, ?_⟩
        zify [show 2 ≤ a by omega]
        ring
      have hd3 : ((a + 1 : ℕ) : ℤ) ∣ ((a - 2 : ℕ) : ℤ) ^ k - (-3 : ℤ) ^ k :=
        hd2.trans (sub_dvd_pow_sub_pow _ _ k)
      simpa using hd1.sub hd3
    have hdvdN : a + 1 ∣ 3 ^ k := by
      have h' := Int.natCast_dvd.mp hdvdZ
      simpa [Int.natAbs_pow] using h'
    obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvdN
    have hs2 : 2 ≤ s := by
      rcases s with _ | _ | s
      · omega
      · omega
      · exact Nat.le_add_left 2 s
    have ha_eq : a = 3 ^ s - 1 := by omega
    have ha2_eq : a - 2 = 3 * (3 ^ (s - 1) - 1) := by
      have hpow : 3 ^ s = 3 * 3 ^ (s - 1) := by
        rw [← pow_succ', show s - 1 + 1 = s by omega]
      omega
    have hpow_eq : 3 ^ (s * (k - m)) * (3 ^ s - 1) ^ m = 3 ^ k * (3 ^ (s - 1) - 1) ^ k := by
      calc 3 ^ (s * (k - m)) * (3 ^ s - 1) ^ m
          = (3 ^ s - 1) ^ m * (3 ^ s) ^ (k - m) := by rw [pow_mul, mul_comm]
        _ = a ^ m * (a + 1) ^ (k - m) := by rw [hs, ha_eq]
        _ = (a - 2) ^ k := h1
        _ = 3 ^ k * (3 ^ (s - 1) - 1) ^ k := by rw [ha2_eq, mul_pow]
    have hcop1 : ¬ 3 ∣ (3 ^ s - 1) ^ m := fun h ↦ by
      have h3 : 3 ∣ 3 ^ s - 1 := Nat.prime_three.dvd_of_dvd_pow h
      have hpow3 : 3 ∣ 3 ^ s := dvd_pow_self 3 (by omega)
      exact absurd ((Nat.dvd_sub_iff_right (Nat.one_le_pow s 3 (by decide)) hpow3).mp h3)
        (by decide)
    have hcop2 : ¬ 3 ∣ (3 ^ (s - 1) - 1) ^ k := fun h ↦ by
      have h3 : 3 ∣ 3 ^ (s - 1) - 1 := Nat.prime_three.dvd_of_dvd_pow h
      have hpow3 : 3 ∣ 3 ^ (s - 1) := dvd_pow_self 3 (by omega)
      exact absurd ((Nat.dvd_sub_iff_right (Nat.one_le_pow (s - 1) 3 (by decide)) hpow3).mp h3)
        (by decide)
    obtain ⟨hsk, hrem⟩ := pow_three_mul_cancel hcop1 hcop2 hpow_eq
    have hsm : s * m = (s - 1) * k := by
      have : s * (k - m) + s * m = s * k := by
        rw [← mul_add, show k - m + m = k by omega]
      zify [show m ≤ k by omega, show 1 ≤ s by omega] at this hsk ⊢
      nlinarith
    have hpow_s : ((3 ^ s - 1) ^ (s - 1)) ^ k = ((3 ^ (s - 1) - 1) ^ s) ^ k := by
      calc ((3 ^ s - 1) ^ (s - 1)) ^ k = (3 ^ s - 1) ^ ((s - 1) * k) := by rw [← pow_mul]
        _ = (3 ^ s - 1) ^ (s * m) := by rw [hsm]
        _ = ((3 ^ s - 1) ^ m) ^ s := by rw [mul_comm, pow_mul]
        _ = ((3 ^ (s - 1) - 1) ^ k) ^ s := by rw [hrem]
        _ = ((3 ^ (s - 1) - 1) ^ s) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
    have hfin : (3 ^ s - 1) ^ (s - 1) = (3 ^ (s - 1) - 1) ^ s :=
      Nat.pow_left_injective (by omega) hpow_s
    have hpow3s : 3 ^ s = 3 * 3 ^ (s - 1) := by
      rw [← pow_succ', show s - 1 + 1 = s by omega]
    have hlt_base : 3 * (3 ^ (s - 1) - 1) < 3 ^ s - 1 := by
      have hp1 : 1 ≤ 3 ^ (s - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hlt_pow : (3 ^ (s - 1) - 1) ^ s < (3 ^ s - 1) ^ (s - 1) := by
      calc (3 ^ (s - 1) - 1) ^ s
          = (3 ^ (s - 1) - 1) * (3 ^ (s - 1) - 1) ^ (s - 1) := by
            rw [← pow_succ', show s - 1 + 1 = s by omega]
        _ < 3 ^ (s - 1) * (3 ^ (s - 1) - 1) ^ (s - 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega)
              (pow_pos (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right
                (by decide) (by omega : 1 ≤ s - 1)))) _)
        _ = (3 * (3 ^ (s - 1) - 1)) ^ (s - 1) := by rw [mul_pow]
        _ < (3 ^ s - 1) ^ (s - 1) := Nat.pow_lt_pow_left hlt_base (by omega)
    omega

private lemma turan22_step_lt_iff {a n k : ℕ} (ha : 3 ≤ a) (hk : k + 1 ≤ n) :
    turan22Prod a n k < turan22Prod a n (k + 1) ↔
      (k : ℝ) * logRatioF a + k + 1 < n := by
  obtain ⟨hf0, hf1⟩ := turan22Prod_adj_factor (a := a) (n := n) (k := k) hk
  set M := (a - 2) ^ k.choose 2 * a ^ (n - k - 1).choose 2 * (a + 1) ^ (k * (n - k - 1))
  have hM : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) (pow_pos (by omega) _)
  rw [hf0, hf1, mul_lt_mul_iff_right₀ hM]
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have ha3R : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by linarith
  have ha2 : (0 : ℝ) < (a : ℝ) - 2 := by linarith
  have hr_pos : 0 < ((a : ℝ) / ((a : ℝ) + 1)) ^ (n - k - 1) := by positivity
  have hl_pos : 0 < (((a : ℝ) - 2) / ((a : ℝ) + 1)) ^ k := by positivity
  have hden_neg : Real.log ((a : ℝ) / ((a : ℝ) + 1)) < 0 := by
    rw [← show (1 - 1 / ((a : ℝ) + 1)) = (a : ℝ) / ((a : ℝ) + 1) by field_simp; ring]
    exact log_den_neg ha0
  have hcast : a ^ (n - k - 1) * (a + 1) ^ k < (a - 2) ^ k * (a + 1) ^ (n - k - 1) ↔
      ((a : ℝ) / ((a : ℝ) + 1)) ^ (n - k - 1) < (((a : ℝ) - 2) / ((a : ℝ) + 1)) ^ k := by
    rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsub : ((a : ℝ) - 2) = ((a - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hadd : ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) := by norm_cast
    rw [hsub, hadd]
    exact_mod_cast Iff.rfl
  rw [hcast, ← Real.log_lt_log_iff hr_pos hl_pos, Real.log_pow, Real.log_pow,
    logRatioF_eq_div (by linarith)]
  have hn_cast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hk]; push_cast; ring
  rw [hn_cast, ← div_lt_iff_of_neg hden_neg]
  have hdiv : ((k : ℝ) * Real.log (((a : ℝ) - 2) / ((a : ℝ) + 1))) /
      Real.log ((a : ℝ) / ((a : ℝ) + 1)) =
      (k : ℝ) * (Real.log (((a : ℝ) - 2) / ((a : ℝ) + 1)) /
        Real.log ((a : ℝ) / ((a : ℝ) + 1))) := by ring
  rw [hdiv]
  constructor <;> intro h <;> linarith

private lemma turan22_step_le_iff {a n k : ℕ} (ha : 3 ≤ a) (hk : k + 1 ≤ n) :
    turan22Prod a n (k + 1) ≤ turan22Prod a n k ↔
      (n : ℝ) ≤ (k : ℝ) * logRatioF a + k + 1 := by
  rw [← not_lt, ← not_lt, not_iff_not]
  exact turan22_step_lt_iff ha hk

private lemma turan22_step_lt_of_ge {a n k : ℕ} (ha : 3 ≤ a) (hn2 : 2 ≤ n) (hk : k + 1 ≤ n)
    (hle : (n : ℝ) ≤ (k : ℝ) * logRatioF a + k + 1) :
    turan22Prod a n (k + 1) < turan22Prod a n k := by
  have hleP : turan22Prod a n (k + 1) ≤ turan22Prod a n k :=
    (turan22_step_le_iff ha hk).mpr hle
  refine lt_of_le_of_ne hleP ?_
  obtain ⟨hf0, hf1⟩ := turan22Prod_adj_factor (a := a) (n := n) (k := k) hk
  set M := (a - 2) ^ k.choose 2 * a ^ (n - k - 1).choose 2 * (a + 1) ^ (k * (n - k - 1))
  have hM : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) (pow_pos (by omega) _)
  rw [hf0, hf1]
  intro hEq
  rcases (mul_eq_mul_left_iff.mp hEq) with h | hM0
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, zero_mul, zero_add] at hle
      have hn1 : n ≤ 1 := by exact_mod_cast hle
      omega
    · rcases eq_or_ne (n - k - 1) 0 with hnk0 | hnk_pos
      · rw [hnk0] at h
        simp only [pow_zero, one_mul, mul_one] at h
        have hlt : (a - 2) ^ k < (a + 1) ^ k :=
          Nat.pow_lt_pow_left (by omega) hk0
        exact hlt.ne h
      · exact turan22_ratio_ne_one ha (Nat.pos_of_ne_zero hnk_pos) (Nat.pos_of_ne_zero hk0) h.symm
  · omega

/-- Partition-optimality criterion: for integers `a ≥ 3`, `n ≥ 5`, and `x ≤ n`, `turan22Prod a n x`
maximizes `P(G)` over `G ∈ T_{2,2}(a, n)` if and only if
`(x - 1) * F(a) + x < n ≤ x * F(a) + x + 1`. -/
theorem turan22Prod_eq_turanMaxProd_iff {a n x : ℕ} (ha : 3 ≤ a) (hn : 5 ≤ n) (hx : x ≤ n) :
    turan22Prod a n x = turanMaxProd 2 2 a n ↔
      ((x : ℝ) - 1) * logRatioF a + x < n ∧ (n : ℝ) ≤ x * logRatioF a + x + 1 := by
  have hF_pos : 0 < logRatioF (a : ℝ) := by
    have ha2 : (2 : ℝ) < a := by exact_mod_cast (by omega : 2 < a)
    linarith [three_lt_logRatioF ha2]
  have hmono_left : ∀ j < x, ((x : ℝ) - 1) * logRatioF a + x < n →
      turan22Prod a n j < turan22Prod a n x := by
    intro j hj hlt
    have hk_bound : ∀ k, k < x → turan22Prod a n k < turan22Prod a n (k + 1) := fun k hkx ↦ by
      refine (turan22_step_lt_iff ha (by omega)).mpr ?_
      have hk_le : (k : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ x - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ x)] at hk_le
      norm_num at hk_le
      nlinarith
    have hchain : ∀ d, 1 ≤ d → j + d ≤ x → turan22Prod a n j < turan22Prod a n (j + d) := by
      intro d hd1 hd
      induction d with
      | zero => omega
      | succ d ih =>
        rcases eq_or_ne d 0 with rfl | hd0
        · exact hk_bound j (by omega)
        · exact (ih (by omega) (by omega)).trans (hk_bound (j + d) (by omega))
    simpa [show j + (x - j) = x by omega] using hchain (x - j) (by omega) (by omega)
  have hanti_right : ∀ j, x < j → j ≤ n → (n : ℝ) ≤ x * logRatioF a + x + 1 →
      turan22Prod a n j < turan22Prod a n x := by
    intro j hxj hjn hle
    have hk_bound : ∀ k, x ≤ k → k + 1 ≤ n →
        turan22Prod a n (k + 1) < turan22Prod a n k := fun k hxk hkn ↦ by
      refine turan22_step_lt_of_ge ha (by omega) hkn ?_
      have hk_ge : (x : ℝ) ≤ k := by exact_mod_cast hxk
      nlinarith
    have hchain : ∀ d, x + d ≤ n → 1 ≤ d → turan22Prod a n (x + d) < turan22Prod a n x := by
      intro d hd hd1
      induction d with
      | zero => omega
      | succ d ih =>
        rcases eq_or_ne d 0 with rfl | hd0
        · exact hk_bound x le_rfl (by omega)
        · exact (hk_bound (x + d) (by omega) (by omega)).trans (ih (by omega) (by omega))
    simpa [show x + (j - x) = j by omega] using hchain (j - x) (by omega) (by omega)
  constructor
  · intro heq
    rw [turanMaxProd_two_two_eq_sup] at heq
    have hsup : ∀ k ≤ n, turan22Prod a n k ≤ turan22Prod a n x := fun k hk ↦
      heq ▸ le_sup (mem_range.mpr (Nat.lt_succ_of_le hk))
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      subst hx0
      have h01 := (turan22_step_lt_iff ha (by omega : 1 ≤ n)).mpr (by
        simp only [Nat.cast_zero, zero_mul, zero_add]; exact_mod_cast (by omega : 1 < n))
      simp only [zero_add] at h01
      have := hsup 1 (by omega)
      omega
    have hx_ne_n : x ≠ n := by
      intro hxn
      subst hxn
      have hn1 := hsup (x - 1) (by omega)
      have hn1_step : turan22Prod a x x < turan22Prod a x (x - 1) := by
        have h' := turan22_step_lt_of_ge (a := a) (n := x) (k := x - 1) ha
          (by omega) (by omega : x - 1 + 1 ≤ x)
          (by
            have ha2 : (2 : ℝ) < a := by exact_mod_cast (by omega : 2 < a)
            have hF3 := three_lt_logRatioF ha2
            have hnR : (5 : ℝ) ≤ x := by exact_mod_cast hn
            have hnm1 : ((x - 1 : ℕ) : ℝ) = x - 1 := by
              rw [Nat.cast_sub (by omega)]; norm_num
            rw [hnm1]
            nlinarith)
        simpa [show x - 1 + 1 = x by omega] using h'
      omega
    have hlow : ((x : ℝ) - 1) * logRatioF a + x < n := by
      have hstep := hsup (x - 1) (by omega)
      by_contra hnot
      push Not at hnot
      have hlt : turan22Prod a n x < turan22Prod a n (x - 1) := by
        have h' : (n : ℝ) ≤ ((x - 1 : ℕ) : ℝ) * logRatioF a + (x - 1 : ℕ) + 1 := by
          have hxm : ((x - 1 : ℕ) : ℝ) = x - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ x)]; norm_num
          rw [hxm]; linarith
        simpa [show x - 1 + 1 = x by omega] using
          turan22_step_lt_of_ge ha (by omega) (by omega : x - 1 + 1 ≤ n) h'
      omega
    have hhi : (n : ℝ) ≤ x * logRatioF a + x + 1 := by
      have hstep := hsup (x + 1) (by omega)
      exact (turan22_step_le_iff ha (by omega : x + 1 ≤ n)).mp hstep
    exact ⟨hlow, hhi⟩
  · rintro ⟨hlow, hhi⟩
    rw [turanMaxProd_two_two_eq_sup]
    refine le_antisymm (le_sup (mem_range.mpr (Nat.lt_succ_of_le hx))) (Finset.sup_le fun k hk ↦ ?_)
    have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases lt_trichotomy k x with hkx | rfl | hxk
    · exact (hmono_left k hkx hlow).le
    · exact le_rfl
    · exact (hanti_right k hxk hkn hhi).le

/-- Partition-optimality criterion for a canonical `T_{2,2}(a, n)` multigraph `w` with
partition `c : Fin n → Fin 2` and `x = #{v | c v = 0}`. -/
theorem isTuranMultigraph_prod_eq_max_iff {a n : ℕ} (ha : 3 ≤ a) (hn : 5 ≤ n)
    (c : Fin n → Fin 2) :
    let x := #((Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0))
    uniformTotalProd 2 (turanWeight 2 2 a c) = turanMaxProd 2 2 a n ↔
      ((x : ℝ) - 1) * logRatioF a + x < n ∧ (n : ℝ) ≤ x * logRatioF a + x + 1 := by
  dsimp only
  rw [uniformTotalProd_turanWeight_two_two c]
  exact turan22Prod_eq_turanMaxProd_iff ha hn (by
    simpa using card_filter_le (Finset.univ : Finset (Fin n)) (fun v ↦ c v = 0))

/-- Explicit evaluation of `Π_{2,2}(a, n)` when `n ∈ ((x-1)F(a)+x, x F(a)+x+1]`. -/
theorem turanMaxProd_two_two_eq_of_mem_Ioc {a n x : ℕ} (ha : 3 ≤ a) (hn : 5 ≤ n) (hx : x ≤ n)
    (hlow : ((x : ℝ) - 1) * logRatioF a + x < n) (hhi : (n : ℝ) ≤ x * logRatioF a + x + 1) :
    turanMaxProd 2 2 a n =
      (a - 2) ^ x.choose 2 * a ^ (n - x).choose 2 * (a + 1) ^ (x * (n - x)) := by
  rw [← (turan22Prod_eq_turanMaxProd_iff ha hn hx).mpr ⟨hlow, hhi⟩, turan22Prod_apply]

/-- Among all multigraphs in `T_{2,2}(a, n)`, the multiplicity product is maximized at
`|V₀| = 2` if and only if `F(a) + 2 < n ≤ 2 * F(a) + 3`. -/
theorem turan22Prod_two_eq_turanMaxProd_iff {a n : ℕ} (ha : 3 ≤ a) (hn : 5 ≤ n) :
    turan22Prod a n 2 = turanMaxProd 2 2 a n ↔
      logRatioF a + 2 < n ∧ (n : ℝ) ≤ 2 * logRatioF a + 3 := by
  rw [turan22Prod_eq_turanMaxProd_iff (a := a) (n := n) (x := 2) ha hn (by omega)]
  simp only [Nat.cast_ofNat]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- A canonical `T_{2,2}(a, n)` multigraph with `|V₀| = 2` achieves `Π_{2,2}(a, n)` if and
only if `F(a) + 2 < n ≤ 2 * F(a) + 3`. -/
theorem isTuranMultigraph_partZero_card_two_eq_max_iff {a n : ℕ} (ha : 3 ≤ a) (hn : 5 ≤ n)
    (c : Fin n → Fin 2)
    (hc : #((Finset.univ : Finset (Fin n)).filter (fun v ↦ c v = 0)) = 2) :
    uniformTotalProd 2 (turanWeight 2 2 a c) = turanMaxProd 2 2 a n ↔
      logRatioF a + 2 < n ∧ (n : ℝ) ≤ 2 * logRatioF a + 3 := by
  rw [uniformTotalProd_turanWeight_two_two c, hc]
  exact turan22Prod_two_eq_turanMaxProd_iff ha hn

/-- Exact evaluation `Π_{2,2}(a, 5) = (a + 1)^4 * a^6` for `a ≥ 3`. -/
theorem pi_two_two_five {a : ℕ} (ha : 3 ≤ a) :
    turanMaxProd 2 2 a 5 = (a + 1) ^ 4 * a ^ 6 := by
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hF3 := three_lt_logRatioF (by linarith : (2 : ℝ) < a)
  have hlow : ((1 : ℕ) - 1 : ℝ) * logRatioF a + (1 : ℕ) < (5 : ℕ) := by norm_num
  have hhi : ((5 : ℕ) : ℝ) ≤ (1 : ℕ) * logRatioF a + (1 : ℕ) + 1 := by
    simp only [Nat.cast_one, Nat.cast_ofNat]; linarith
  have h5 := turanMaxProd_two_two_eq_of_mem_Ioc (a := a) (n := 5) (x := 1) ha (by decide)
    (by decide) hlow hhi
  rw [h5, show (1 : ℕ).choose 2 = 0 by decide, show (5 - 1 : ℕ).choose 2 = 6 by decide,
    show 1 * (5 - 1) = 4 by decide]
  ring

/-- Exact evaluation `Π_{2,2}(a, 6) = (a + 1)^5 * a^10` for `a ∈ {3, 4}`. -/
theorem pi_two_two_six_three_four {a : ℕ} (ha : 3 ≤ a) (ha4 : a ≤ 4) :
    turanMaxProd 2 2 a 6 = (a + 1) ^ 5 * a ^ 10 := by
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have ha4R : (a : ℝ) ≤ 4 := by exact_mod_cast ha4
  have hF_ge : 4 < logRatioF a := by
    have hanti := logRatioF_strictAntiOn.antitoneOn
      (Set.mem_Ici.mpr haR) (Set.mem_Ici.mpr (by norm_num : (3 : ℝ) ≤ 4)) ha4R
    exact lt_of_lt_of_le four_lt_logRatioF_four hanti
  have hlow : ((1 : ℕ) - 1 : ℝ) * logRatioF a + (1 : ℕ) < (6 : ℕ) := by norm_num
  have hhi : ((6 : ℕ) : ℝ) ≤ (1 : ℕ) * logRatioF a + (1 : ℕ) + 1 := by
    simp only [Nat.cast_one, Nat.cast_ofNat]; linarith
  have h6 := turanMaxProd_two_two_eq_of_mem_Ioc (a := a) (n := 6) (x := 1) ha (by decide)
    (by decide) hlow hhi
  rw [h6, show (1 : ℕ).choose 2 = 0 by decide, show (6 - 1 : ℕ).choose 2 = 10 by decide,
    show 1 * (6 - 1) = 5 by decide]
  ring

/-- Exact evaluation `Π_{2,2}(a, 6) = (a - 2) * (a + 1)^8 * a^6` for `a ≥ 5`. -/
theorem pi_two_two_six_ge_five {a : ℕ} (ha : 5 ≤ a) :
    turanMaxProd 2 2 a 6 = (a - 2) * (a + 1) ^ 8 * a ^ 6 := by
  have ha5R : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have hF3 := three_lt_logRatioF (by linarith : (2 : ℝ) < a)
  have hF_lt : logRatioF a < 4 := by
    have hanti := logRatioF_strictAntiOn.antitoneOn
      (Set.mem_Ici.mpr (by norm_num : (3 : ℝ) ≤ 5)) (Set.mem_Ici.mpr (by linarith)) ha5R
    exact lt_of_le_of_lt hanti logRatioF_five_lt_four
  have hlow : ((2 : ℕ) - 1 : ℝ) * logRatioF a + (2 : ℕ) < (6 : ℕ) := by
    simp only [Nat.cast_ofNat]; linarith
  have hhi : ((6 : ℕ) : ℝ) ≤ (2 : ℕ) * logRatioF a + (2 : ℕ) + 1 := by
    simp only [Nat.cast_ofNat]; linarith
  have h6 := turanMaxProd_two_two_eq_of_mem_Ioc (a := a) (n := 6) (x := 2) (by omega) (by decide)
    (by decide) hlow hhi
  rw [h6, show (2 : ℕ).choose 2 = 1 by decide, show (6 - 2 : ℕ).choose 2 = 6 by decide,
    show 2 * (6 - 2) = 8 by decide]
  ring

/-- Exact evaluation `Π_{2,2}(a, 7) = (a - 2) * a^10 * (a + 1)^10` for `a ≥ 3`. -/
theorem pi_two_two_seven {a : ℕ} (ha : 3 ≤ a) :
    turanMaxProd 2 2 a 7 = (a - 2) * a ^ 10 * (a + 1) ^ 10 := by
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hF3 := three_lt_logRatioF (by linarith : (2 : ℝ) < a)
  have hF5 := logRatioF_lt_five haR
  have hlow : logRatioF a + 2 < ((7 : ℕ) : ℝ) := by simp only [Nat.cast_ofNat]; linarith
  have hhi : ((7 : ℕ) : ℝ) ≤ 2 * logRatioF a + 3 := by simp only [Nat.cast_ofNat]; linarith
  have h7 := (turan22Prod_two_eq_turanMaxProd_iff ha (by decide : 5 ≤ 7)).mpr ⟨hlow, hhi⟩
  rw [← h7, turan22Prod_apply, show (2 : ℕ).choose 2 = 1 by decide,
    show (7 - 2 : ℕ).choose 2 = 10 by decide, show 2 * (7 - 2) = 10 by decide]
  ring

end

end Papers.arxiv_2301_10430
