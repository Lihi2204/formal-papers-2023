module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_84.SmallSensitiveBlock
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of Conjecture 1 and Conjecture 32 (Claim 33)

This module proves **Claim 33** (`aaronsonAmbainis_iff_smallCoalition`) of "Fractional Certificates
for Bounded Functions" (`lipics-itcs-2023-84`): Conjecture 1 (Aaronson–Ambainis) and Conjecture 32
(the small-coalition conditional-variance formulation) are equivalent, proved self-containedly
via Lemma 14 (`bs_le_four_mul_sq_degree`).
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators

/-! ## Subcubes, Restrictions, and Conditional Variance Helpers -/

/-- Project `y : BitString n` onto `subcube B b` by fixing coordinates in `B` to `b`. -/
@[expose] def projSubcube {n : ℕ} (B : Finset (Fin n)) (b y : BitString n) : BitString n :=
  fun i => if i ∈ B then b i else y i

@[simp] theorem projSubcube_apply {n : ℕ} (B : Finset (Fin n)) (b y : BitString n) (i : Fin n) :
    projSubcube B b y i = if i ∈ B then b i else y i := rfl

/-- Restriction of `f` to the subcube `x_B = b`, viewed as a function on `BitString n`. -/
@[expose] def restrictFn {n : ℕ} (f : BitString n → ℝ) (B : Finset (Fin n))
    (b : BitString n) : BitString n → ℝ :=
  fun y => f (projSubcube B b y)

theorem restrictFn_apply {n : ℕ} (f : BitString n → ℝ) (B : Finset (Fin n))
    (b y : BitString n) :
    restrictFn f B b y = f (projSubcube B b y) := rfl

theorem projSubcube_mem_subcube {n : ℕ} (B : Finset (Fin n)) (b y : BitString n) :
    projSubcube B b y ∈ subcube B b := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
  simp [projSubcube, hi]

theorem restrictFn_isBoundedCube {n : ℕ} {f : BitString n → ℝ} (hf : IsBoundedCube f)
    (B : Finset (Fin n)) (b : BitString n) : IsBoundedCube (restrictFn f B b) :=
  fun y => hf (projSubcube B b y)

theorem restrictFn_hasDegreeLe {n d : ℕ} {f : BitString n → ℝ} (hdeg : HasDegreeLe f d)
    (B : Finset (Fin n)) (b : BitString n) : HasDegreeLe (restrictFn f B b) d := by
  classical
  let L : ((BitString n) → ℝ) →ₗ[ℝ] ((BitString n) → ℝ) :=
    { toFun := fun g y => g (projSubcube B b y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change L f ∈ lowDegree ℝ (Fin n) d
  have hle : lowDegree ℝ (Fin n) d ≤ (lowDegree ℝ (Fin n) d).comap L := by
    rw [lowDegree, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    change (fun y : BitString n => monomial ℝ S (projSubcube B b y)) ∈ lowDegree ℝ (Fin n) d
    have hmon : (fun y : BitString n => monomial ℝ S (projSubcube B b y)) =
        (∏ i ∈ S ∩ B, bitVal ℝ (b i)) • monomial ℝ (S \ B) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul, monomial]
      rw [← Finset.prod_sdiff (Finset.inter_subset_left : S ∩ B ⊆ S)]
      have hsdiff : S \ (S ∩ B) = S \ B := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [hsdiff, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [projSubcube, (Finset.mem_inter.mp hi).2]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [projSubcube, (Finset.mem_sdiff.mp hi).2]
    rw [hmon]
    exact Submodule.smul_mem _ _
      (monomial_mem_lowDegree ((Finset.card_le_card Finset.sdiff_subset).trans hS))
  exact hle hdeg

theorem card_subcube {n : ℕ} (B : Finset (Fin n)) (b : BitString n) :
    #(subcube B b) = 2 ^ (n - #B) := by
  classical
  have hcard : #(subcube B b) = Fintype.card {y : BitString n // y ∈ subcube B b} :=
    (Fintype.card_coe (subcube B b)).symm
  rw [hcard]
  have e : {y : BitString n // y ∈ subcube B b} ≃ ({i : Fin n // i ∉ B} → Bool) :=
    { toFun := fun y j => y.1 j.1
      invFun := fun u =>
        ⟨fun i => if h : i ∈ B then b i else u ⟨i, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩⟩
      left_inv := fun y => by
        ext i
        by_cases h : i ∈ B
        · simp [h, (Finset.mem_filter.mp y.2).2 i h]
        · simp [h]
      right_inv := fun u => by
        funext j
        simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

theorem expect_subcube_eq_expect_proj {n : ℕ} (B : Finset (Fin n)) (b : BitString n)
    (φ : BitString n → ℝ) :
    𝔼 x ∈ subcube B b, φ x = 𝔼 y : BitString n, φ (projSubcube B b y) := by
  classical
  have hsum : ∑ y : BitString n, φ (projSubcube B b y) =
      (2 : ℝ) ^ #B * ∑ x ∈ subcube B b, φ x := by
    have hmaps : ∀ y ∈ (Finset.univ : Finset (BitString n)), projSubcube B b y ∈ subcube B b :=
      fun y _ => projSubcube_mem_subcube B b y
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun y => φ (projSubcube B b y))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxf := (Finset.mem_filter.mp hx).2
    have hfib : (Finset.univ : Finset (BitString n)).filter (fun y => projSubcube B b y = x) =
        subcube Bᶜ x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_subcube, Finset.mem_compl]
      constructor
      · intro hy i hi
        have := congrFun hy i
        simpa [projSubcube, hi] using this
      · intro hy
        funext i
        by_cases hi : i ∈ B
        · simp [projSubcube, hi, hxf i hi]
        · simp [projSubcube, hi, hy i hi]
    have hconst : ∑ y ∈ (Finset.univ : Finset (BitString n)).filter
        (fun y => projSubcube B b y = x), φ (projSubcube B b y) =
        ∑ y ∈ subcube Bᶜ x, φ x := by
      rw [hfib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : ∀ i ∉ B, y i = x i := by
        intro i hi
        exact mem_subcube.mp hy i (Finset.mem_compl.mpr hi)
      congr 1
      funext i
      by_cases hi : i ∈ B
      · simp [projSubcube, hi, hxf i hi]
      · simp [projSubcube, hi, hy' i hi]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_subcube, Finset.card_compl, Fintype.card_fin]
    have hle : #B ≤ n := by simpa using Finset.card_le_univ B
    have hsub : n - (n - #B) = #B := by omega
    rw [hsub]
    push_cast
    ring
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hsum, card_subcube]
  have hcard_univ : (#(Finset.univ : Finset (BitString n)) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard_univ]
  have hle : #B ≤ n := by simpa using Finset.card_le_univ B
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ #B * (2 : ℝ) ^ (n - #B) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  push_cast
  field_simp

theorem condVar_eq_cubeVar_restrictFn {n : ℕ} (f : BitString n → ℝ) (B : Finset (Fin n))
    (b : BitString n) :
    condVar f B b = cubeVar (restrictFn f B b) := by
  rw [condVar_eq, cubeVar_eq]
  dsimp only [restrictFn]
  have hmean : 𝔼 x ∈ subcube B b, f x = 𝔼 y : BitString n, f (projSubcube B b y) :=
    expect_subcube_eq_expect_proj B b f
  rw [hmean]
  exact expect_subcube_eq_expect_proj B b fun x =>
    (f x - 𝔼 y : BitString n, f (projSubcube B b y)) ^ 2

theorem expect_sq_sub_mean_le {α : Type*} [Fintype α] [Nonempty α] (φ : α → ℝ) (c : ℝ) :
    𝔼 x : α, (φ x - 𝔼 y : α, φ y) ^ 2 ≤ 𝔼 x : α, (φ x - c) ^ 2 := by
  set μ : ℝ := 𝔼 y : α, φ y
  have hid : (𝔼 x : α, (φ x - c) ^ 2) =
      (𝔼 x : α, (φ x - μ) ^ 2) + (μ - c) ^ 2 := by
    have hexp : ∀ x : α, (φ x - c) ^ 2 =
        (φ x - μ) ^ 2 + 2 * (μ - c) * (φ x - μ) + (μ - c) ^ 2 := fun x => by ring
    simp_rw [hexp, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
      ← Finset.mul_expect]
    have hzero : 𝔼 x : α, (φ x - μ) = 0 := by
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
      ring
    rw [hzero]
    ring
  linarith [sq_nonneg (μ - c)]

theorem condVar_le_expect_subcube_sq {n : ℕ} (f : BitString n → ℝ) (B : Finset (Fin n))
    (b : BitString n) (c : ℝ) :
    condVar f B b ≤ 𝔼 x ∈ subcube B b, (f x - c) ^ 2 := by
  rw [condVar_eq_cubeVar_restrictFn, expect_subcube_eq_expect_proj]
  exact expect_sq_sub_mean_le (restrictFn f B b) c

/-! ## Claim 33: Equivalence of Aaronson–Ambainis and Small Coalition Conjectures -/

private theorem subcube_split_expect {n : ℕ} (P : Finset (Fin n)) (b : BitString n)
    (i : Fin n) (hi : i ∉ P) (h : BitString n → ℝ) :
    2 * (𝔼 x ∈ subcube P b, h x) =
      (𝔼 x ∈ subcube (insert i P) (Function.update b i false), h x) +
        (𝔼 x ∈ subcube (insert i P) (Function.update b i true), h x) := by
  classical
  let S0 := subcube (insert i P) (Function.update b i false)
  let S1 := subcube (insert i P) (Function.update b i true)
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x h0 h1 => by
    have hx0 := (Finset.mem_filter.mp h0).2 i (Finset.mem_insert_self i P)
    have hx1 := (Finset.mem_filter.mp h1).2 i (Finset.mem_insert_self i P)
    simp only [Function.update_self] at hx0 hx1
    rw [hx0] at hx1
    exact Bool.false_ne_true hx1
  have hunion : S0 ∪ S1 = subcube P b := by
    ext x
    simp only [S0, S1, Finset.mem_union, mem_subcube, Finset.mem_insert, forall_eq_or_imp]
    constructor
    · rintro (⟨_, hP⟩ | ⟨_, hP⟩) j hj
      · have hne : j ≠ i := fun hjeq => hi (hjeq ▸ hj)
        simpa [hne] using hP j hj
      · have hne : j ≠ i := fun hjeq => hi (hjeq ▸ hj)
        simpa [hne] using hP j hj
    · intro hP
      cases hx : x i
      · left
        refine ⟨by simp, fun j hj => ?_⟩
        have hne : j ≠ i := fun hjeq => hi (hjeq ▸ hj)
        simp [hne, hP j hj]
      · right
        refine ⟨by simp, fun j hj => ?_⟩
        have hne : j ≠ i := fun hjeq => hi (hjeq ▸ hj)
        simp [hne, hP j hj]
  have hsum : ∑ x ∈ subcube P b, h x = (∑ x ∈ S0, h x) + (∑ x ∈ S1, h x) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hP_lt : #P < n := by
    have hsub : insert i P ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hi, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hc0 : (#S0 : ℝ) = (#(subcube P b) : ℝ) / 2 := by
    rw [card_subcube, card_subcube, Finset.card_insert_of_notMem hi]
    have hpow : n - #P = (n - (#P + 1)) + 1 := by omega
    rw [hpow, pow_succ]
    push_cast
    ring
  have hc1 : (#S1 : ℝ) = (#(subcube P b) : ℝ) / 2 := by
    rw [card_subcube, card_subcube, Finset.card_insert_of_notMem hi]
    have hpow : n - #P = (n - (#P + 1)) + 1 := by omega
    rw [hpow, pow_succ]
    push_cast
    ring
  have hcpos : (0 : ℝ) < (#(subcube P b) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (subcube_nonempty P b)
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card]
  dsimp only [S0, S1] at hsum hc0 hc1
  rw [hsum, hc0, hc1]
  field_simp

private theorem exists_leaf_subcube_le_expect {n : ℕ} (T : DecisionTree (Fin n) ℝ) :
    ∀ (P : Finset (Fin n)) (b : BitString n) (h : BitString n → ℝ),
      ∃ (B : Finset (Fin n)) (b' : BitString n) (c : ℝ),
        P ⊆ B ∧ (∀ j ∈ P, b' j = b j) ∧ #(B \ P) ≤ T.depth ∧
        (∀ y ∈ subcube B b', T.eval y = c) ∧
        𝔼 y ∈ subcube B b', h y ≤ 𝔼 x ∈ subcube P b, h x := by
  classical
  induction T with
  | leaf c =>
    intro P b h
    refine ⟨P, b, c, subset_rfl, fun _ _ => rfl, by simp, fun _ _ => rfl, le_rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    intro P b h
    by_cases hi : i ∈ P
    · cases hbi : b i
      · obtain ⟨B, b', c, hPB, hagree, hdepth, heval, hexp⟩ := ih₀ P b h
        refine ⟨B, b', c, hPB, hagree, hdepth.trans ?_, fun y hy => ?_, hexp⟩
        · simp [DecisionTree.depth]; omega
        · have hyi : y i = false := by
            rw [(Finset.mem_filter.mp hy).2 i (hPB hi), hagree i hi, hbi]
          simpa [DecisionTree.eval, hyi] using heval y hy
      · obtain ⟨B, b', c, hPB, hagree, hdepth, heval, hexp⟩ := ih₁ P b h
        refine ⟨B, b', c, hPB, hagree, hdepth.trans ?_, fun y hy => ?_, hexp⟩
        · simp [DecisionTree.depth]; omega
        · have hyi : y i = true := by
            rw [(Finset.mem_filter.mp hy).2 i (hPB hi), hagree i hi, hbi]
          simpa [DecisionTree.eval, hyi] using heval y hy
    · have hsplit := subcube_split_expect P b i hi h
      rcases le_or_gt
        (𝔼 x ∈ subcube (insert i P) (Function.update b i false), h x)
        (𝔼 x ∈ subcube P b, h x) with h0 | h0
      · obtain ⟨B, b', c, hPB, hagree, hdepth, heval, hexp⟩ :=
          ih₀ (insert i P) (Function.update b i false) h
        have hiB : i ∈ B := hPB (Finset.mem_insert_self i P)
        have hbi' : b' i = false := by simpa using hagree i (Finset.mem_insert_self i P)
        refine ⟨B, b', c, (Finset.subset_insert i P).trans hPB, ?_, ?_, ?_,
          hexp.trans h0⟩
        · intro j hj
          have hne : j ≠ i := fun hjeq => hi (hjeq ▸ hj)
          simpa [hne] using hagree j (Finset.mem_insert_of_mem hj)
        · have hsub : B \ P ⊆ insert i (B \ insert i P) := by
            intro j hj
            rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjP⟩
            by_cases hji : j = i
            · subst hji; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hjB, by simp [hjP, hji]⟩)
          have hcard : #(B \ P) ≤ #(B \ insert i P) + 1 :=
            (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          simp only [DecisionTree.depth]
          omega
        · intro y hy
          have hyi : y i = false := by rw [(Finset.mem_filter.mp hy).2 i hiB, hbi']
          simpa [DecisionTree.eval, hyi] using heval y hy
      · have h1 : 𝔼 x ∈ subcube (insert i P) (Function.update b i true), h x ≤
            𝔼 x ∈ subcube P b, h x := by linarith
        obtain ⟨B, b', c, hPB, hagree, hdepth, heval, hexp⟩ :=
          ih₁ (insert i P) (Function.update b i true) h
        have hiB : i ∈ B := hPB (Finset.mem_insert_self i P)
        have hbi' : b' i = true := by simpa using hagree i (Finset.mem_insert_self i P)
        refine ⟨B, b', c, (Finset.subset_insert i P).trans hPB, ?_, ?_, ?_,
          hexp.trans h1⟩
        · intro j hj
          have hne : j ≠ i := fun hjeq => hi (hjeq ▸ hj)
          simpa [hne] using hagree j (Finset.mem_insert_of_mem hj)
        · have hsub : B \ P ⊆ insert i (B \ insert i P) := by
            intro j hj
            rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjP⟩
            by_cases hji : j = i
            · subst hji; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hjB, by simp [hjP, hji]⟩)
          have hcard : #(B \ P) ≤ #(B \ insert i P) + 1 :=
            (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          simp only [DecisionTree.depth]
          omega
        · intro y hy
          have hyi : y i = true := by rw [(Finset.mem_filter.mp hy).2 i hiB, hbi']
          simpa [DecisionTree.eval, hyi] using heval y hy

/-- **Claim 33 (forward direction)**: Conjecture 1 (Aaronson–Ambainis) implies Conjecture 32
(small-coalition variance formulation). -/
theorem aaronsonAmbainis_implies_smallCoalition :
    AaronsonAmbainisConjecture → SmallCoalitionConjecture := by
  rintro ⟨C, K, hCpos, hAA⟩
  refine ⟨C, K, hCpos, fun {n d} f hf hdeg {ε} hε => ?_⟩
  obtain ⟨T, hdepth, herr⟩ := hAA f hf hdeg hε
  obtain ⟨B, b, c, _, _, hcardB, heval, hexp⟩ :=
    exists_leaf_subcube_le_expect T ∅ (fun _ => false) (fun x => |f x - T.eval x|)
  simp only [Finset.sdiff_empty] at hcardB
  have hsub_univ : subcube (∅ : Finset (Fin n)) (fun _ => false) = Finset.univ := by
    ext x
    simp
  rw [hsub_univ] at hexp
  let c' : ℝ := min 1 (max 0 c)
  have hc'0 : 0 ≤ c' := le_min (by norm_num) (le_max_left _ _)
  have hc'1 : c' ≤ 1 := min_le_left _ _
  have hpt : ∀ y ∈ subcube B b, (f y - c') ^ 2 ≤ |f y - T.eval y| := by
    intro y hy
    rw [heval y hy]
    have hfy0 : 0 ≤ f y := (hf y).1
    have hfy1 : f y ≤ 1 := (hf y).2
    have habs_le : |f y - c'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hclamp : |f y - c'| ≤ |f y - c| := by
      rcases le_total c 0 with hc0 | hc0
      · have hc'_eq : c' = 0 := by simp [c', max_eq_left hc0]
        rw [hc'_eq, sub_zero, abs_of_nonneg hfy0]
        exact (by linarith : f y ≤ f y - c).trans (le_abs_self (f y - c))
      · rcases le_total c 1 with hc1 | hc1
        · have hc'_eq : c' = c := by simp [c', max_eq_right hc0, min_eq_right hc1]
          rw [hc'_eq]
        · have hc'_eq : c' = 1 := by simp [c', max_eq_right hc0, min_eq_left hc1]
          rw [hc'_eq, abs_of_nonpos (sub_nonpos.mpr hfy1)]
          exact (by linarith : -(f y - 1) ≤ -(f y - c)).trans (neg_le_abs _)
    calc
      (f y - c') ^ 2 = |f y - c'| ^ 2 := (sq_abs _).symm
      _ ≤ |f y - c'| := by nlinarith [abs_nonneg (f y - c')]
      _ ≤ |f y - c| := hclamp
  have hvar_le : condVar f B b ≤ ε := by
    calc
      condVar f B b ≤ 𝔼 y ∈ subcube B b, (f y - c') ^ 2 := condVar_le_expect_subcube_sq f B b c'
      _ ≤ 𝔼 y ∈ subcube B b, |f y - T.eval y| := Finset.expect_le_expect hpt
      _ ≤ 𝔼 x : BitString n, |f x - T.eval x| := hexp
      _ ≤ ε := herr
  refine ⟨B, b, ?_, hvar_le⟩
  exact (Nat.cast_le.mpr hcardB).trans hdepth

/-- Average block sensitivity `𝔼_x BS(f, x)`. -/
@[expose] noncomputable def avgBs {n : ℕ} (f : BitString n → ℝ) : ℝ :=
  𝔼 x : BitString n, bsAt f x

theorem avgBs_nonneg {n : ℕ} (f : BitString n → ℝ) : 0 ≤ avgBs f :=
  Finset.expect_nonneg fun x _ => bsAt_nonneg f x

theorem avgBs_le_four_mul_sq_degree {n d : ℕ} {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) :
    avgBs f ≤ 4 * (d : ℝ) ^ 2 := by
  refine (Finset.expect_le Finset.univ_nonempty fun x _ => bsAt_le_bs f x).trans ?_
  exact bs_le_four_mul_sq_degree hf hdeg

private theorem bsAt_restrictFn_eq_of_eq_outside {n : ℕ} (g : BitString n → ℝ)
    (B : Finset (Fin n)) (x y y' : BitString n) (hy : ∀ i ∉ B, y' i = y i) :
    bsAt (restrictFn g B x) y = bsAt (restrictFn g B x) y' := by
  classical
  have hval : ∀ z z' : BitString n, (∀ i ∉ B, z' i = z i) →
      restrictFn g B x z = restrictFn g B x z' := by
    intro z z' hz
    unfold restrictFn
    congr 1
    funext i
    by_cases hi : i ∈ B
    · simp [projSubcube, hi]
    · simp [projSubcube, hi, hz i hi]
  rw [bsAt_eq, bsAt_eq]
  congr 1
  ext r
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F, hF, Finset.sum_congr rfl fun A _ => ?_⟩
    rw [hval y y' hy, hval (flipBlock A y) (flipBlock A y') fun i hi => ?_]
    by_cases hA : i ∈ A
    · simp [flipBlock_apply_of_mem hA, hy i hi]
    · simp [flipBlock_apply_of_notMem hA, hy i hi]
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F, hF, Finset.sum_congr rfl fun A _ => ?_⟩
    rw [hval y y' hy, hval (flipBlock A y) (flipBlock A y') fun i hi => ?_]
    by_cases hA : i ∈ A
    · simp [flipBlock_apply_of_mem hA, hy i hi]
    · simp [flipBlock_apply_of_notMem hA, hy i hi]

private theorem bsAt_restrictFn_add_diff_le_bsAt {n : ℕ} (g : BitString n → ℝ)
    (B : Finset (Fin n)) (b₀ x : BitString n) :
    bsAt (restrictFn g B x) x + |g x - g (projSubcube B b₀ x)| ≤ bsAt g x := by
  classical
  rw [bsAt_eq, bsAt_eq]
  have hrec := Finset.max'_mem
    ((disjointFamilies n).image fun F => ∑ A ∈ F, |restrictFn g B x x -
      restrictFn g B x (flipBlock A x)|)
    (Finset.image_nonempty.mpr (disjointFamilies_nonempty n))
  rcases Finset.mem_image.mp hrec with ⟨F, hF_mem, hF_eq⟩
  rw [← hF_eq]
  have hF_disj : (F : Set (Block n)).PairwiseDisjoint id := (Finset.mem_filter.mp hF_mem).2
  let Fnz : Finset (Block n) := F.filter fun A => (A \ B).Nonempty
  have hsum_F : ∑ A ∈ F, |restrictFn g B x x - restrictFn g B x (flipBlock A x)| =
      ∑ A ∈ Fnz, |g x - g (flipBlock (A \ B) x)| := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun A => (A \ B).Nonempty)]
    have hzero : ∑ A ∈ F.filter (fun A => ¬(A \ B).Nonempty),
        |restrictFn g B x x - restrictFn g B x (flipBlock A x)| = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      have hAB : A \ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hA).2
      have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hAB
      have hpx : projSubcube B x (flipBlock A x) = projSubcube B x x := by
        funext i
        by_cases hi : i ∈ B
        · simp [projSubcube, hi]
        · have hiA : i ∉ A := fun hiA => hi (hsub hiA)
          simp [projSubcube, hi, flipBlock_apply_of_notMem hiA]
      simp [restrictFn, hpx]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h1 : restrictFn g B x x = g x := by
      unfold restrictFn
      congr 1
      funext i
      by_cases hi : i ∈ B <;> simp [projSubcube, hi]
    have h2 : restrictFn g B x (flipBlock A x) = g (flipBlock (A \ B) x) := by
      unfold restrictFn
      congr 1
      funext i
      by_cases hi : i ∈ B
      · simp [projSubcube, hi]
      · by_cases hiA : i ∈ A
        · have hiAB : i ∈ A \ B := Finset.mem_sdiff.mpr ⟨hiA, hi⟩
          simp [projSubcube, hi, flipBlock_apply_of_mem hiA, flipBlock_apply_of_mem hiAB]
        · have hiAB : i ∉ A \ B := by simp [hiA]
          simp [projSubcube, hi, flipBlock_apply_of_notMem hiA, flipBlock_apply_of_notMem hiAB]
    rw [h1, h2]
  rw [hsum_F]
  let F' : Finset (Block n) := Fnz.image (fun A => A \ B)
  have hinj : Set.InjOn (fun A => A \ B) (Fnz : Set (Block n)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    by_contra hne
    have hdisj := hF_disj (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 hne
    have hne₁ := (Finset.mem_filter.mp hA₁).2
    rcases hne₁ with ⟨i, hi⟩
    have hiA₁ : i ∈ A₁ := (Finset.mem_sdiff.mp hi).1
    have hi' : i ∈ A₂ \ B := by
      have : i ∈ A₁ \ B := hi
      dsimp only at heq
      rwa [← heq]
    have hiA₂ : i ∈ A₂ := (Finset.mem_sdiff.mp hi').1
    exact Finset.disjoint_left.mp hdisj hiA₁ hiA₂
  have hsum_F' : ∑ A ∈ Fnz, |g x - g (flipBlock (A \ B) x)| =
      ∑ C ∈ F', |g x - g (flipBlock C x)| := by
    symm
    exact Finset.sum_image fun A₁ hA₁ A₂ hA₂ heq => hinj hA₁ hA₂ heq
  rw [hsum_F']
  let A₀ : Block n := B.filter fun i => x i ≠ b₀ i
  have hflipA₀ : flipBlock A₀ x = projSubcube B b₀ x := by
    funext i
    by_cases hiB : i ∈ B
    · by_cases hxb : x i = b₀ i
      · have hiA₀ : i ∉ A₀ := by simp [A₀, hiB, hxb]
        simp [projSubcube, hiB, hxb, flipBlock_apply_of_notMem hiA₀]
      · have hiA₀ : i ∈ A₀ := Finset.mem_filter.mpr ⟨hiB, hxb⟩
        rw [flipBlock_apply_of_mem hiA₀]
        simp only [projSubcube, hiB, ↓reduceIte]
        cases hx : x i <;> cases hb : b₀ i <;> simp_all
    · have hiA₀ : i ∉ A₀ := by simp [A₀, hiB]
      simp [projSubcube, hiB, flipBlock_apply_of_notMem hiA₀]
  by_cases hA₀_eq : A₀ = ∅
  · have hproj_eq : projSubcube B b₀ x = x := by rw [← hflipA₀, hA₀_eq, flipBlock_empty]
    rw [hproj_eq, sub_self, abs_zero, add_zero]
    have hF'_disj : F' ∈ disjointFamilies n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨A₁, hA₁, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨A₂, hA₂, rfl⟩
      have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
      have hd := hF_disj (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 hAne
      exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hd
    exact Finset.le_max'
      ((disjointFamilies n).image fun F => ∑ B ∈ F, |g x - g (flipBlock B x)|)
      (∑ C ∈ F', |g x - g (flipBlock C x)|)
      (Finset.mem_image_of_mem _ hF'_disj)
  · have hA₀_notMem : A₀ ∉ F' := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨A, _, heq⟩
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hA₀_eq
      have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
      have hiAB : i ∈ A \ B := heq ▸ hi
      exact (Finset.mem_sdiff.mp hiAB).2 hiB
    let F'' := insert A₀ F'
    have hF''_disj : F'' ∈ disjointFamilies n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hA₀_notMem]
      refine ⟨?_, ?_⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        rcases Finset.mem_image.mp hC₁ with ⟨A₁, hA₁, rfl⟩
        rcases Finset.mem_image.mp hC₂ with ⟨A₂, hA₂, rfl⟩
        have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
        exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
          (hF_disj (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 hAne)
      · intro C hC
        rcases Finset.mem_image.mp hC with ⟨A, _, rfl⟩
        exact Finset.disjoint_left.mpr fun i hiA₀ hiAB =>
          (Finset.mem_sdiff.mp hiAB).2 (Finset.mem_filter.mp hiA₀).1
    have hle := Finset.le_max'
      ((disjointFamilies n).image fun F => ∑ B ∈ F, |g x - g (flipBlock B x)|)
      (∑ C ∈ F'', |g x - g (flipBlock C x)|)
      (Finset.mem_image_of_mem _ hF''_disj)
    have hsum_ins := Finset.sum_insert (f := fun C => |g x - g (flipBlock C x)|) hA₀_notMem
    calc
      ∑ C ∈ F', |g x - g (flipBlock C x)| + |g x - g (projSubcube B b₀ x)|
          = ∑ C ∈ F'', |g x - g (flipBlock C x)| := by
            dsimp only [F'']
            rw [hsum_ins, hflipA₀, add_comm]
      _ ≤ _ := hle

private theorem expect_prod_bitString {n : ℕ} (F : BitString n × BitString n → ℝ) :
    (𝔼 p : BitString n × BitString n, F p) = 𝔼 x : BitString n, 𝔼 y : BitString n, F (x, y) := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  rw [← div_div, sum_div]

private theorem sq_expect_le_expect_sq {α : Type*} [Fintype α] [Nonempty α] (φ : α → ℝ) :
    (𝔼 x : α, φ x) ^ 2 ≤ 𝔼 x : α, (φ x) ^ 2 := by
  set μ := 𝔼 x : α, φ x
  have hnonneg : 0 ≤ 𝔼 x : α, (φ x - μ) ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hexp : (𝔼 x : α, (φ x - μ) ^ 2) = (𝔼 x : α, (φ x) ^ 2) - μ ^ 2 := by
    have hsub : ∀ x : α, (φ x - μ) ^ 2 = (φ x) ^ 2 - 2 * μ * φ x + μ ^ 2 := fun x => by ring
    simp_rw [hsub, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
      Finset.expect_const Finset.univ_nonempty]
    change (𝔼 x : α, (φ x) ^ 2) - 2 * μ * μ + μ ^ 2 = (𝔼 x : α, (φ x) ^ 2) - μ ^ 2
    ring
  linarith

private theorem expect_avgBs_restrictFn_add_le {n : ℕ} (g : BitString n → ℝ)
    (B : Finset (Fin n)) (b₀ : BitString n) :
    (𝔼 u : BitString n, avgBs (restrictFn g B u)) +
        (𝔼 x : BitString n, |g x - g (projSubcube B b₀ x)|) ≤
      avgBs g := by
  have hexp_inv : (𝔼 u : BitString n, avgBs (restrictFn g B u)) =
      𝔼 x : BitString n, bsAt (restrictFn g B x) x := by
    let e : BitString n × BitString n ≃ BitString n × BitString n :=
      { toFun := fun p => (projSubcube B p.1 p.2, projSubcube B p.2 p.1)
        invFun := fun p => (projSubcube B p.1 p.2, projSubcube B p.2 p.1)
        left_inv := fun ⟨x, z⟩ => by
          ext i <;> by_cases hi : i ∈ B <;> simp [projSubcube, hi]
        right_inv := fun ⟨x, z⟩ => by
          ext i <;> by_cases hi : i ∈ B <;> simp [projSubcube, hi] }
    have hleft : (𝔼 u : BitString n, avgBs (restrictFn g B u)) =
        𝔼 p : BitString n × BitString n, bsAt (restrictFn g B p.1) p.2 := by
      unfold avgBs
      exact (expect_prod_bitString (fun p => bsAt (restrictFn g B p.1) p.2)).symm
    have heqv : (𝔼 p : BitString n × BitString n, bsAt (restrictFn g B p.1) p.2) =
        𝔼 p : BitString n × BitString n, bsAt (restrictFn g B (e p).1) (e p).2 :=
      (Fintype.expect_equiv e
        (fun p => bsAt (restrictFn g B (e p).1) (e p).2)
        (fun p => bsAt (restrictFn g B p.1) p.2)
        (fun _ => rfl)).symm
    have hright : (𝔼 p : BitString n × BitString n, bsAt (restrictFn g B (e p).1) (e p).2) =
        𝔼 x : BitString n, bsAt (restrictFn g B x) x := by
      have hcongr : ∀ p : BitString n × BitString n,
          bsAt (restrictFn g B (e p).1) (e p).2 = bsAt (restrictFn g B p.1) p.1 := by
        rintro ⟨x, z⟩
        have hr : restrictFn g B (projSubcube B x z) = restrictFn g B x := by
          funext y
          dsimp only [restrictFn]
          congr 1
          funext i
          by_cases hi : i ∈ B <;> simp [projSubcube, hi]
        change bsAt (restrictFn g B (projSubcube B x z)) (projSubcube B z x) =
          bsAt (restrictFn g B x) x
        rw [hr]
        exact bsAt_restrictFn_eq_of_eq_outside g B x (projSubcube B z x) x fun i hi => by
          simp [projSubcube, hi]
      simp_rw [hcongr]
      rw [expect_prod_bitString]
      simp [Finset.expect_const Finset.univ_nonempty]
    exact hleft.trans (heqv.trans hright)
  rw [hexp_inv, avgBs, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ => bsAt_restrictFn_add_diff_le_bsAt g B b₀ x

private theorem expect_abs_sub_projSubcube_ge {n : ℕ} {g : BitString n → ℝ}
    (hg : IsBoundedCube g) (B : Finset (Fin n)) (b₀ : BitString n) :
    cubeVar g - Real.sqrt (condVar g B b₀) ≤ 𝔼 x : BitString n, |g x - g (projSubcube B b₀ x)| := by
  set μ : ℝ := 𝔼 y ∈ subcube B b₀, g y
  have hvar_le : cubeVar g ≤ 𝔼 x : BitString n, |g x - μ| := by
    have hμ0 : 0 ≤ μ := Finset.expect_nonneg fun y _ => (hg y).1
    have hμ1 : μ ≤ 1 := Finset.expect_le (subcube_nonempty B b₀) fun y _ => (hg y).2
    calc
      cubeVar g ≤ 𝔼 x : BitString n, (g x - μ) ^ 2 := expect_sq_sub_mean_le g μ
      _ ≤ 𝔼 x : BitString n, |g x - μ| := by
        refine Finset.expect_le_expect fun x _ => ?_
        have hbd : |g x - μ| ≤ 1 := abs_le.mpr ⟨by linarith [(hg x).1], by linarith [(hg x).2]⟩
        rw [← sq_abs]
        nlinarith [abs_nonneg (g x - μ)]
  have hproj_le : 𝔼 x : BitString n, |g (projSubcube B b₀ x) - μ| ≤
      Real.sqrt (condVar g B b₀) := by
    have hcs : (𝔼 x : BitString n, |g (projSubcube B b₀ x) - μ|) ^ 2 ≤ condVar g B b₀ := by
      have hsq := sq_expect_le_expect_sq (fun x : BitString n => |g (projSubcube B b₀ x) - μ|)
      rw [condVar_eq_cubeVar_restrictFn, cubeVar_eq]
      dsimp only [restrictFn]
      have hmean : (𝔼 y : BitString n, g (projSubcube B b₀ y)) = μ :=
        (expect_subcube_eq_expect_proj B b₀ g).symm
      rw [hmean]
      simpa [sq_abs] using hsq
    have hnonneg : 0 ≤ 𝔼 x : BitString n, |g (projSubcube B b₀ x) - μ| :=
      Finset.expect_nonneg fun _ _ => abs_nonneg _
    simpa [Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hcs
  have htri : 𝔼 x : BitString n, |g x - μ| ≤
      (𝔼 x : BitString n, |g x - g (projSubcube B b₀ x)|) +
        𝔼 x : BitString n, |g (projSubcube B b₀ x) - μ| := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => abs_sub_le _ _ _
  linarith

private theorem expect_abs_sub_mean_le_sqrt_cubeVar {n : ℕ} (g : BitString n → ℝ) :
    𝔼 y : BitString n, |g y - 𝔼 z : BitString n, g z| ≤ Real.sqrt (cubeVar g) := by
  have hcs : (𝔼 y : BitString n, |g y - 𝔼 z : BitString n, g z|) ^ 2 ≤ cubeVar g := by
    have hsq := sq_expect_le_expect_sq (fun y : BitString n => |g y - 𝔼 z : BitString n, g z|)
    rw [cubeVar_eq]
    simpa [sq_abs] using hsq
  have hnonneg : 0 ≤ 𝔼 y : BitString n, |g y - 𝔼 z : BitString n, g z| :=
    Finset.expect_nonneg fun _ _ => abs_nonneg _
  simpa [Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hcs

private theorem exists_tree_smallCoalition_step {n d : ℕ} (f : BitString n → ℝ)
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) {ε : ℝ} (hε : 0 < ε)
    {M : ℕ}
    (hcoal : ∀ (g : BitString n → ℝ), IsBoundedCube g → HasDegreeLe g d →
      ε ^ 2 / 4 < cubeVar g →
      ∃ (B : Finset (Fin n)) (b : BitString n), #B ≤ M ∧ condVar g B b ≤ ε ^ 4 / 64) :
    ∀ (R : ℕ) (P : Finset (Fin n)) (a : BitString n),
      ∃ T : DecisionTree (Fin n) ℝ,
        T.depth ≤ R * M ∧
        ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
          (𝔼 y : BitString n,
            |restrictFn f P a y - T.eval (projSubcube P a y)|) ≤ ε / 2 + p ∧
          (R : ℝ) * (ε ^ 2 / 8) * p ≤ avgBs (restrictFn f P a) := by
  classical
  intro R
  induction R with
  | zero =>
    intro P a
    refine ⟨DecisionTree.leaf (𝔼 y : BitString n, restrictFn f P a y), by simp, 1, zero_le_one,
      le_rfl, ?_, ?_⟩
    · have h0 : 0 ≤ 𝔼 y : BitString n, restrictFn f P a y :=
        Finset.expect_nonneg fun y _ => (restrictFn_isBoundedCube hf P a y).1
      have h1 : 𝔼 y : BitString n, restrictFn f P a y ≤ 1 :=
        Finset.expect_le Finset.univ_nonempty fun y _ => (restrictFn_isBoundedCube hf P a y).2
      have hle : 𝔼 y : BitString n,
          |restrictFn f P a y - 𝔼 z : BitString n, restrictFn f P a z| ≤ 1 := by
        refine Finset.expect_le Finset.univ_nonempty fun y _ => abs_le.mpr ⟨?_, ?_⟩
        · linarith [(restrictFn_isBoundedCube hf P a y).1]
        · linarith [(restrictFn_isBoundedCube hf P a y).2]
      simp_rw [DecisionTree.eval_leaf]
      linarith
    · simpa using avgBs_nonneg (restrictFn f P a)
  | succ R ih =>
    intro P a
    set g : BitString n → ℝ := restrictFn f P a
    have hg_bd : IsBoundedCube g := restrictFn_isBoundedCube hf P a
    have hg_deg : HasDegreeLe g d := restrictFn_hasDegreeLe hdeg P a
    by_cases hvar : cubeVar g ≤ ε ^ 2 / 4
    · refine ⟨DecisionTree.leaf (𝔼 y : BitString n, g y), by simp, 0, le_rfl, zero_le_one,
        ?_, ?_⟩
      · have hrt : Real.sqrt (cubeVar g) ≤ ε / 2 := by
          have hsq : Real.sqrt (cubeVar g) ≤ Real.sqrt ((ε / 2) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
          rwa [Real.sqrt_sq (by positivity)] at hsq
        have herr := (expect_abs_sub_mean_le_sqrt_cubeVar g).trans hrt
        simpa [DecisionTree.eval] using herr
      · simpa using avgBs_nonneg g
    · have hvar_gt : ε ^ 2 / 4 < cubeVar g := lt_of_not_ge hvar
      obtain ⟨B, b₀, hBM, hcond⟩ := hcoal g hg_bd hg_deg hvar_gt
      let a' : BitString n → BitString n := fun u j =>
        if j ∈ B then (if j ∈ P then a j else u j) else a j
      have hchild : ∀ v : BitString n,
          ∃ T : DecisionTree (Fin n) ℝ,
            T.depth ≤ R * M ∧
            ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
              (𝔼 w : BitString n, |restrictFn f (P ∪ B) v w -
                T.eval (projSubcube (P ∪ B) v w)|) ≤ ε / 2 + p ∧
              (R : ℝ) * (ε ^ 2 / 8) * p ≤ avgBs (restrictFn f (P ∪ B) v) :=
        fun v => ih (P ∪ B) v
      choose k hk_depth p_u hp0 hp1 herr_u hpot_u using hchild
      let T := DecisionTree.graft B.toList k a
      have hT_depth : T.depth ≤ (R + 1) * M := by
        have hgd := DecisionTree.depth_graft_le B.toList k a hk_depth
        rw [Finset.length_toList] at hgd
        change T.depth ≤ #B + R * M at hgd
        have hmul : (R + 1) * M = M + R * M := by ring
        omega
      let p := 𝔼 u : BitString n, p_u (a' u)
      have hp_0 : 0 ≤ p := Finset.expect_nonneg fun u _ => hp0 (a' u)
      have hp_1 : p ≤ 1 := Finset.expect_le Finset.univ_nonempty fun u _ => hp1 (a' u)
      have h_a'eq : ∀ y : BitString n,
          (fun j => if j ∈ B then projSubcube P a y j else a j) = a' y := by
        intro y
        funext j
        by_cases hjB : j ∈ B <;> by_cases hjP : j ∈ P <;> simp [a', projSubcube, hjB, hjP]
      have h_proj_eq : ∀ u w : BitString n,
          projSubcube P a (projSubcube B u w) = projSubcube (P ∪ B) (a' u) w := by
        intro u w
        funext j
        by_cases hjB : j ∈ B <;> by_cases hjP : j ∈ P <;>
          simp [a', projSubcube, hjB, hjP, Finset.mem_union]
      have h_rf_eq : ∀ u w : BitString n,
          restrictFn f (P ∪ B) (a' u) w = restrictFn g B u w := by
        intro u w
        unfold restrictFn g
        congr 1
        funext j
        by_cases hjB : j ∈ B <;> by_cases hjP : j ∈ P <;>
          simp [a', projSubcube, hjB, hjP, Finset.mem_union]
      have h_a'u : ∀ u w : BitString n, a' (projSubcube B u w) = a' u := by
        intro u w
        funext j
        by_cases hjB : j ∈ B <;> by_cases hjP : j ∈ P <;> simp [a', projSubcube, hjB, hjP]
      have h_split_err : (𝔼 y : BitString n, |g y - T.eval (projSubcube P a y)|) =
          𝔼 u : BitString n, 𝔼 w : BitString n,
            |restrictFn f (P ∪ B) (a' u) w -
              (k (a' u)).eval (projSubcube (P ∪ B) (a' u) w)| := by
        let e : BitString n × BitString n ≃ BitString n × BitString n :=
          { toFun := fun q => (projSubcube B q.1 q.2, projSubcube B q.2 q.1)
            invFun := fun q => (projSubcube B q.1 q.2, projSubcube B q.2 q.1)
            left_inv := fun ⟨x, z⟩ => by
              ext i <;> by_cases hi : i ∈ B <;> simp [projSubcube, hi]
            right_inv := fun ⟨x, z⟩ => by
              ext i <;> by_cases hi : i ∈ B <;> simp [projSubcube, hi] }
        have hLHS : (𝔼 y : BitString n, |g y - T.eval (projSubcube P a y)|) =
            𝔼 q : BitString n × BitString n,
              |g (projSubcube B q.1 q.2) - T.eval (projSubcube P a (projSubcube B q.1 q.2))| := by
          have he : (𝔼 q : BitString n × BitString n,
                |g q.1 - T.eval (projSubcube P a q.1)|) =
              𝔼 q : BitString n × BitString n,
                |g (e q).1 - T.eval (projSubcube P a (e q).1)| :=
            (Fintype.expect_equiv e
              (fun q => |g (e q).1 - T.eval (projSubcube P a (e q).1)|)
              (fun q => |g q.1 - T.eval (projSubcube P a q.1)|)
              (fun _ => rfl)).symm
          have hconst : (𝔼 y : BitString n, |g y - T.eval (projSubcube P a y)|) =
              𝔼 q : BitString n × BitString n, |g q.1 - T.eval (projSubcube P a q.1)| := by
            rw [expect_prod_bitString]
            simp [Finset.expect_const Finset.univ_nonempty]
          exact hconst.trans he
        rw [hLHS, expect_prod_bitString]
        refine Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun w _ => ?_
        dsimp only
        have hTeval : T.eval (projSubcube P a (projSubcube B u w)) =
            (k (a' u)).eval (projSubcube (P ∪ B) (a' u) w) := by
          change (DecisionTree.graft B.toList k a).eval (projSubcube P a (projSubcube B u w)) = _
          rw [DecisionTree.eval_graft]
          have hmem : ∀ j : Fin n, j ∈ B.toList ↔ j ∈ B := fun j => Finset.mem_toList
          have hfn :
              (fun j => if j ∈ B.toList then projSubcube P a (projSubcube B u w) j else a j) =
                a' u := by
            funext j
            simp only [hmem]
            rw [← h_a'u u w, ← h_a'eq (projSubcube B u w)]
          rw [hfn, h_proj_eq u w]
        have hgr : g (projSubcube B u w) = restrictFn g B u w := rfl
        rw [hTeval, hgr, h_rf_eq u w]
      have herr : (𝔼 y : BitString n, |g y - T.eval (projSubcube P a y)|) ≤ ε / 2 + p := by
        rw [h_split_err]
        calc
          𝔼 u : BitString n, 𝔼 w : BitString n,
              |restrictFn f (P ∪ B) (a' u) w - (k (a' u)).eval (projSubcube (P ∪ B) (a' u) w)|
              ≤ 𝔼 u : BitString n, (ε / 2 + p_u (a' u)) :=
                Finset.expect_le_expect fun u _ => herr_u (a' u)
          _ = ε / 2 + p := by
                rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      have hdrop : (𝔼 u : BitString n, avgBs (restrictFn g B u)) + ε ^ 2 / 8 ≤ avgBs g := by
        have hcond_sqrt : Real.sqrt (condVar g B b₀) ≤ ε ^ 2 / 8 := by
          have hsq : Real.sqrt (condVar g B b₀) ≤ Real.sqrt ((ε ^ 2 / 8) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
          rwa [Real.sqrt_sq (by positivity)] at hsq
        have h1 := expect_avgBs_restrictFn_add_le g B b₀
        have h2 := expect_abs_sub_projSubcube_ge hg_bd B b₀
        linarith
      have havg_eq : ∀ u : BitString n,
          avgBs (restrictFn f (P ∪ B) (a' u)) = avgBs (restrictFn g B u) := by
        intro u
        congr 1
        funext w
        exact h_rf_eq u w
      have hpot : ((R + 1 : ℕ) : ℝ) * (ε ^ 2 / 8) * p ≤ avgBs g := by
        have hRp : (R : ℝ) * (ε ^ 2 / 8) * p ≤ 𝔼 u : BitString n, avgBs (restrictFn g B u) := by
          calc
            (R : ℝ) * (ε ^ 2 / 8) * p =
                𝔼 u : BitString n, ((R : ℝ) * (ε ^ 2 / 8) * p_u (a' u)) := by
              simp [p, Finset.mul_expect]
            _ ≤ 𝔼 u : BitString n, avgBs (restrictFn f (P ∪ B) (a' u)) :=
              Finset.expect_le_expect fun u _ => hpot_u (a' u)
            _ = 𝔼 u : BitString n, avgBs (restrictFn g B u) :=
              Finset.expect_congr rfl fun u _ => havg_eq u
        have hstep_p : (ε ^ 2 / 8) * p ≤ ε ^ 2 / 8 :=
          mul_le_of_le_one_right (by positivity) hp_1
        push_cast
        linarith
      exact ⟨T, hT_depth, p, hp_0, hp_1, herr, hpot⟩

/-- **Claim 33 (backward direction)**: Conjecture 32 (small-coalition variance formulation)
implies Conjecture 1 (Aaronson–Ambainis). -/
theorem smallCoalition_implies_aaronsonAmbainis :
    SmallCoalitionConjecture → AaronsonAmbainisConjecture := by
  rintro ⟨C₀, K₀, hC₀pos, hSC⟩
  let C : ℝ := max (65 * 65 ^ K₀ * C₀) 1
  let K : ℕ := 5 + 4 * K₀
  refine ⟨C, K, by positivity, fun {n d} f hf hdeg {ε} hε => ?_⟩
  by_cases hε1 : 1 ≤ ε
  · refine ⟨DecisionTree.leaf 0, ?_, ?_⟩
    · simp only [DecisionTree.depth_leaf, Nat.cast_zero]
      positivity
    · refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
      rw [DecisionTree.eval_leaf, sub_zero, abs_of_nonneg (hf x).1]
      exact (hf x).2.trans hε1
  · have hε_lt1 : ε < 1 := lt_of_not_ge hε1
    set D : ℝ := (d : ℝ) + 1 / ε + 1
    have hD1 : 1 ≤ D := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have : (0 : ℝ) < 1 / ε := by positivity
      linarith
    have hd_le_D : (d : ℝ) ≤ D := by
      have : (0 : ℝ) < 1 / ε := by positivity
      linarith
    have heinv_le_D : 1 / ε ≤ D := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    have hδ_le_D4 : (d : ℝ) + 1 / (ε ^ 4 / 64) + 1 ≤ 65 * D ^ 4 := by
      have h1 : 1 / (ε ^ 4 / 64) = 64 * (1 / ε) ^ 4 := by field_simp
      rw [h1]
      have hd1_le_D4 : (d : ℝ) + 1 ≤ D ^ 4 := by
        have hlin : (d : ℝ) + 1 ≤ D := by
          have : (0 : ℝ) < 1 / ε := by positivity
          linarith
        exact hlin.trans (le_self_pow₀ hD1 (by norm_num))
      have h4 : (1 / ε) ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ (by positivity) heinv_le_D 4
      linarith
    set M : ℕ := Nat.floor (C₀ * (65 * D ^ 4) ^ K₀)
    have hcoal : ∀ (g : BitString n → ℝ), IsBoundedCube g → HasDegreeLe g d →
        ε ^ 2 / 4 < cubeVar g →
        ∃ (B : Finset (Fin n)) (b : BitString n), #B ≤ M ∧ condVar g B b ≤ ε ^ 4 / 64 := by
      intro g hg_bd hg_deg _
      obtain ⟨B, b, hB, hcond⟩ := hSC g hg_bd hg_deg (by positivity : 0 < ε ^ 4 / 64)
      refine ⟨B, b, ?_, hcond⟩
      have hB_le : (#B : ℝ) ≤ C₀ * (65 * D ^ 4) ^ K₀ := by
        refine hB.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hC₀pos.le
        exact pow_le_pow_left₀ (by positivity) hδ_le_D4 K₀
      exact Nat.le_floor hB_le
    let d₁ : ℝ := max (d : ℝ) 1
    have hd₁_ge1 : 1 ≤ d₁ := le_max_right _ _
    set R : ℕ := Nat.ceil (64 * d₁ ^ 2 / ε ^ 3)
    have hR_ge : 64 * d₁ ^ 2 / ε ^ 3 ≤ (R : ℝ) := Nat.le_ceil _
    have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR_ge
    obtain ⟨T, hT_depth, p, _, _, herr, hpot⟩ :=
      exists_tree_smallCoalition_step f hf hdeg hε hcoal R ∅ (fun _ => false)
    have hproj : ∀ y : BitString n, projSubcube (∅ : Finset (Fin n)) (fun _ => false) y = y := by
      intro y; funext i; simp [projSubcube]
    have hrf : restrictFn f ∅ (fun _ => false) = f := by
      funext y; simp [restrictFn, hproj]
    simp_rw [hproj, hrf] at herr hpot
    have havg_bd : avgBs f ≤ 4 * d₁ ^ 2 := by
      refine (avgBs_le_four_mul_sq_degree hf hdeg).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg d) (le_max_left _ _) 2) (by norm_num)
    have hp_le : p ≤ ε / 2 := by
      have hmul_pos : 0 < (R : ℝ) * (ε ^ 2 / 8) := by positivity
      have hstep : (R : ℝ) * (ε ^ 2 / 8) * p ≤ (R : ℝ) * (ε ^ 2 / 8) * (ε / 2) := by
        calc
          (R : ℝ) * (ε ^ 2 / 8) * p ≤ avgBs f := hpot
          _ ≤ 4 * d₁ ^ 2 := havg_bd
          _ = (64 * d₁ ^ 2 / ε ^ 3) * (ε ^ 2 / 8) * (ε / 2) := by field_simp; ring
          _ ≤ (R : ℝ) * (ε ^ 2 / 8) * (ε / 2) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hR_ge (by positivity)) (by positivity)
      exact le_of_mul_le_mul_left hstep hmul_pos
    refine ⟨T, ?_, by linarith⟩
    have hR_ub : (R : ℝ) ≤ 65 * D ^ 5 := by
      have hceil_lt : (R : ℝ) < 64 * d₁ ^ 2 / ε ^ 3 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hd₁_le_D : d₁ ≤ D := max_le hd_le_D hD1
      have h1 : d₁ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hd₁_le_D 2
      have h2 : (1 / ε) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) heinv_le_D 3
      have hprod : 64 * d₁ ^ 2 / ε ^ 3 ≤ 64 * D ^ 5 := by
        have hmul : d₁ ^ 2 * (1 / ε) ^ 3 ≤ D ^ 2 * D ^ 3 :=
          mul_le_mul h1 h2 (pow_nonneg (div_nonneg zero_le_one hε.le) 3) (sq_nonneg D)
        calc
          64 * d₁ ^ 2 / ε ^ 3 = 64 * (d₁ ^ 2 * (1 / ε) ^ 3) := by field_simp
          _ ≤ 64 * (D ^ 2 * D ^ 3) := by nlinarith
          _ = 64 * D ^ 5 := by ring
      have h1D : (1 : ℝ) ≤ D ^ 5 := one_le_pow₀ hD1
      linarith
    have hM_ub : (M : ℝ) ≤ C₀ * 65 ^ K₀ * D ^ (4 * K₀) := by
      have hfl : (M : ℝ) ≤ C₀ * (65 * D ^ 4) ^ K₀ := Nat.floor_le (by positivity)
      have heq : C₀ * (65 * D ^ 4) ^ K₀ = C₀ * 65 ^ K₀ * D ^ (4 * K₀) := by
        rw [mul_pow, ← pow_mul]
        ring
      linarith
    calc
      (T.depth : ℝ) ≤ (R * M : ℕ) := by exact_mod_cast hT_depth
      _ = (R : ℝ) * (M : ℝ) := by push_cast; ring
      _ ≤ (65 * D ^ 5) * (C₀ * 65 ^ K₀ * D ^ (4 * K₀)) :=
          mul_le_mul hR_ub hM_ub (Nat.cast_nonneg M) (by positivity)
      _ = (65 * 65 ^ K₀ * C₀) * D ^ (5 + 4 * K₀) := by rw [pow_add]; ring
      _ ≤ C * D ^ K := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **Claim 33**: Conjecture 1 (Aaronson–Ambainis) and Conjecture 32 (small-coalition variance)
are logically equivalent. -/
theorem aaronsonAmbainis_iff_smallCoalition :
    AaronsonAmbainisConjecture ↔ SmallCoalitionConjecture :=
  ⟨aaronsonAmbainis_implies_smallCoalition, smallCoalition_implies_aaronsonAmbainis⟩

end Papers.lipics_itcs_2023_84
