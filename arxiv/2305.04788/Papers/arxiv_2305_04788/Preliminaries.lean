module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Jugal Garg, Kurt Mehlhorn, Ruta Mehta, "Fair and Efficient Allocation of Indivisible Chores
   with Surplus", arXiv:2305.04788, https://arxiv.org/abs/2305.04788. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04788.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Preliminaries: Welfare, Payment-EF1, and CEEI Existence for Chores

This module formalizes Section 2 of *Fair and Efficient Allocation of Indivisible Chores with
Surplus* (`arXiv:2305.04788`), together with an unconditional proof under standard Lean axioms
that a Competitive Equilibrium with Equal Incomes (CEEI) exists for every positive additive
chore instance (cited from Bogomolnaia et al. 2017 at `main.tex:233`).

## Main results

* `Papers.arxiv_2305_04788.fisherEquilibrium_isChoreFPO`: Proposition 1 (`\label{PO-prop}`,
  `main.tex:236-250`) under the sharp positive-MPB hypothesis (`∀ i, 0 < mpb hm F.disutility p i`).
* `Papers.arxiv_2305_04788.fisherEquilibrium_not_isChoreFPO_of_zero_mpb`: counterexample
  witness showing that literal Proposition 1 fails when an agent has `mpb = 0`.
* `Papers.arxiv_2305_04788.isChoreEF1_of_isPEF1_of_fisherEquilibrium`: Proposition 2
  (`\label{pef1-prop}`, `main.tex:267-280`, Lemma 3.5 of Ebadian et al. 2022).
* `Papers.arxiv_2305_04788.exists_ceei_of_pos`: unconditional existence of an exact CEEI
  (hence a `(1 - ε)`-CEEI for every `ε ∈ [0, 1]`) for any positive additive chore instance.
-/

public section

namespace Papers.arxiv_2305_04788

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Proposition 1: Fisher equilibrium implies fPO (and zero-MPB witness) -/

/-- Proposition 1 (`main.tex:236-250`): given additive disutilities, any
Fisher equilibrium `⟨x, p⟩` with strictly positive minimum pain-per-buck (`0 < mpb_i` for every
agent `i`) is fractionally Pareto optimal (`fPO`). -/
theorem fisherEquilibrium_isChoreFPO {n m : ℕ} (hm : 0 < m) {F : ChoreFisherMarket n m}
    {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (heq : IsFisherEquilibrium hm F x p)
    (hmpb : ∀ i : Fin n, 0 < mpb hm F.disutility p i) :
    IsChoreFPO F.disutility x := by
  refine ⟨heq.isFractional, ?_⟩
  rintro ⟨y, hy, hle, j, hlt⟩
  have hsum_x : ∀ i : Fin n,
      fracDisutility F.disutility x i / mpb hm F.disutility p i = income p x i := by
    intro i
    rw [fracDisutility_eq_mpb_mul_income hm heq i, mul_div_cancel_left₀ _ (hmpb i).ne']
  have hsum_le :
      ∑ i : Fin n, fracDisutility F.disutility x i / mpb hm F.disutility p i ≤
        ∑ i : Fin n, fracDisutility F.disutility y i / mpb hm F.disutility p i := by
    calc
      ∑ i : Fin n, fracDisutility F.disutility x i / mpb hm F.disutility p i
          = ∑ i : Fin n, income p x i := Finset.sum_congr rfl fun i _ ↦ hsum_x i
      _ = ∑ c : Fin m, p c := sum_income_eq_sum_price heq.isFractional p
      _ = ∑ i : Fin n, income p y i := (sum_income_eq_sum_price hy p).symm
      _ ≤ ∑ i : Fin n, fracDisutility F.disutility y i / mpb hm F.disutility p i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [le_div_iff₀ (hmpb i), mul_comm]
        exact mpb_mul_income_le_fracDisutility hm F.disutility heq.price_pos hy i
  have hsum_lt :
      ∑ i : Fin n, fracDisutility F.disutility y i / mpb hm F.disutility p i <
        ∑ i : Fin n, fracDisutility F.disutility x i / mpb hm F.disutility p i := by
    refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, ?_⟩
    · intro i _
      exact div_le_div_of_nonneg_right (hle i) (hmpb i).le
    · exact div_lt_div_of_pos_right hlt (hmpb j)
  linarith

/-- Corollary of Proposition 1: when every agent has strictly positive disutility for every
chore, every Fisher equilibrium is `fPO`. -/
theorem fisherEquilibrium_isChoreFPO_of_pos {n m : ℕ} (hm : 0 < m) {F : ChoreFisherMarket n m}
    {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (heq : IsFisherEquilibrium hm F x p)
    (hpos : ∀ i c, 0 < F.disutility.weight i c) :
    IsChoreFPO F.disutility x :=
  fisherEquilibrium_isChoreFPO hm heq fun i ↦ mpb_pos_of_weight_pos hm (hpos i) heq.price_pos

/-- Counterexample witnessing that literal Proposition 1 (`\label{PO-prop}`, `main.tex:236-239`)
fails without a positive-MPB / positive-disutility guard: with 2 agents, 2 chores, liabilities
`ℓ = (1, 1)`, disutilities `d_0 = (0, 0)` and `d_1 = (1, 2)`, and prices `p = (1, 1)`, assigning
chore `1` to agent `0` and chore `0` to agent `1` is a Fisher equilibrium that is not even
Pareto optimal (giving both chores to agent `0` strictly improves agent `1` at zero cost to
agent `0`). -/
theorem fisherEquilibrium_not_isChoreFPO_of_zero_mpb :
    ∃ (F : ChoreFisherMarket 2 2) (x : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
      IsFisherEquilibrium (by decide : 0 < 2) F x p ∧ ¬ IsChoreFPO F.disutility x := by
  let d : AdditiveValuation 2 2 ℝ :=
    { weight := fun i c ↦
        if i = 0 then 0 else if c = 0 then 1 else 2
      weight_nonneg := fun i c ↦ by
        split_ifs <;> norm_num }
  let F : ChoreFisherMarket 2 2 :=
    { disutility := d
      liability := fun _ ↦ 1
      liability_pos := fun _ ↦ zero_lt_one }
  let x : Fin 2 → Fin 2 → ℝ := fun i c ↦
    if (i = 0 ∧ c = 1) ∨ (i = 1 ∧ c = 0) then 1 else 0
  let p : Fin 2 → ℝ := fun _ ↦ 1
  have hm : 0 < 2 := by decide
  have hmpb0 : mpb hm d p 0 = 0 := by
    apply mpb_eq_of_le_of_exists hm d p 0
    · intro c; rw [le_painPerBuck_iff d (by norm_num [p] : 0 < p c)]; simp [d, p]
    · exact ⟨0, (painPerBuck_eq_iff d (by norm_num [p] : p 0 ≠ 0)).mpr (by simp [d, p])⟩
  have hmpb1 : mpb hm d p 1 = 1 := by
    apply mpb_eq_of_le_of_exists hm d p 1
    · intro c
      rw [le_painPerBuck_iff d (by norm_num [p] : 0 < p c)]
      fin_cases c <;> simp [d, p]
    · exact ⟨0, (painPerBuck_eq_iff d (by norm_num [p] : p 0 ≠ 0)).mpr (by simp [d, p])⟩
  have heq : IsFisherEquilibrium hm F x p := by
    refine ⟨fun _ ↦ zero_lt_one, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i c
      dsimp only [x]
      split_ifs <;> norm_num
    · intro c
      fin_cases c <;> simp [x]
    · intro i
      rw [income_fin_two]
      fin_cases i <;> simp [x, p, F]
    · intro i c hic
      fin_cases i <;> fin_cases c
      · simp [x] at hic
      · exact (painPerBuck_eq_iff F.disutility (by norm_num [p] : p 1 ≠ 0)).mpr
          (by simp [d, p, hmpb0, F])
      · exact (painPerBuck_eq_iff F.disutility (by norm_num [p] : p 0 ≠ 0)).mpr
          (by simp [d, p, hmpb1, F])
      · simp [x] at hic
  refine ⟨F, x, p, heq, ?_⟩
  intro hpo
  apply hpo.2
  let y : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨y, ⟨?_, ?_⟩, ?_, 1, ?_⟩
  · intro i c
    dsimp only [y]
    split_ifs <;> norm_num
  · intro c
    simp [y]
  · intro i
    rw [fracDisutility_fin_two, fracDisutility_fin_two]
    fin_cases i <;> simp [d, x, y, F]
  · rw [fracDisutility_fin_two, fracDisutility_fin_two]
    simp [d, x, y, F]

/-! ### Proposition 2: pEF1 + Fisher equilibrium implies EF1 -/

/-- Proposition 2 (`main.tex:267-280`, Lemma 3.5 of Ebadian et al. 2022):
if a complete integral allocation `A` is `pEF1` with respect to payment vector `p` and
`⟨A, p⟩` is a Fisher equilibrium, then `A` is `EF1`. -/
theorem isChoreEF1_of_isPEF1_of_fisherEquilibrium {n m : ℕ} (hm : 0 < m)
    {F : ChoreFisherMarket n m} {A : BundleAllocation n m} {p : Fin m → ℝ}
    (hpef1 : IsPEF1 p A)
    (heq : IsFisherEquilibrium hm F (integralToFractional A) p) :
    IsChoreEF1 F.disutility A := by
  intro i j
  rcases hpef1 i j with hempty | ⟨c, hc, hple⟩
  · left
    rw [hempty, AdditiveValuation.bundleVal_empty]
    exact Finset.sum_nonneg fun c' _ ↦ F.disutility.weight_nonneg i c'
  · right
    refine ⟨c, hc, ?_⟩
    have hleft :
        F.disutility.bundleVal i ((A.bundle i).erase c) =
          mpb hm F.disutility p i * bundlePayment p ((A.bundle i).erase c) :=
      bundleVal_eq_mpb_mul_bundlePayment hm F.disutility heq.price_pos i _ fun c' hc' ↦
        heq.mpb_only i c' (integralToFractional_pos_iff.mpr (Finset.mem_of_mem_erase hc'))
    have hright :
        mpb hm F.disutility p i * bundlePayment p (A.bundle j) ≤
          F.disutility.bundleVal i (A.bundle j) :=
      mpb_mul_bundlePayment_le_bundleVal hm F.disutility heq.price_pos i (A.bundle j)
    have hmpb_nn : 0 ≤ mpb hm F.disutility p i := mpb_nonneg hm F.disutility heq.price_pos i
    calc
      F.disutility.bundleVal i ((A.bundle i).erase c)
          = mpb hm F.disutility p i * bundlePayment p ((A.bundle i).erase c) := hleft
      _ ≤ mpb hm F.disutility p i * bundlePayment p (A.bundle j) :=
          mul_le_mul_of_nonneg_left hple hmpb_nn
      _ ≤ F.disutility.bundleVal i (A.bundle j) := hright

/-! ### Unconditional existence of exact CEEI for positive additive chore instances -/

/-- Purely algebraic quadratic lower bound for finite products `∏ i ∈ s, (1 + t * a i)`. -/
private lemma exists_prod_one_add_quad_lb {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (∀ i ∈ s, t * |a i| ≤ 1 / 2) →
      1 + t * (∑ i ∈ s, a i) - C * t ^ 2 ≤ ∏ i ∈ s, (1 + t * a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
  | @insert x s hx ih =>
    obtain ⟨C, hC_nn, hC⟩ := ih
    let S := ∑ i ∈ s, a i
    refine ⟨|a x| * |S| + 2 * C, by positivity, fun t ht hbound ↦ ?_⟩
    have hx_b : t * |a x| ≤ 1 / 2 := hbound x (Finset.mem_insert_self x s)
    have hs_b : ∀ i ∈ s, t * |a i| ≤ 1 / 2 := fun i hi ↦
      hbound i (Finset.mem_insert_of_mem hi)
    have h1x_nn : 0 ≤ 1 + t * a x := by
      have hle : -(t * |a x|) ≤ t * a x := by
        have := neg_abs_le (a x)
        nlinarith
      linarith
    have hih := hC t ht hs_b
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hmul : (1 + t * a x) * (1 + t * S - C * t ^ 2) ≤
        (1 + t * a x) * ∏ i ∈ s, (1 + t * a i) :=
      mul_le_mul_of_nonneg_left hih h1x_nn
    have haxS : -(|a x| * |S|) ≤ a x * S := by
      have h1 : |a x * S| = |a x| * |S| := abs_mul (a x) S
      linarith [neg_abs_le (a x * S)]
    have htax : t * a x ≤ 1 := by
      have h1 : t * a x ≤ t * |a x| := mul_le_mul_of_nonneg_left (le_abs_self _) ht
      linarith
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hrem : (-(|a x| * |S|) - 2 * C) * t ^ 2 ≤ (a x * S - C * (1 + t * a x)) * t ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ ht2_nn
      nlinarith
    have hexpand :
        (1 + t * a x) * (1 + t * S - C * t ^ 2) =
          1 + t * (a x + S) + (a x * S - C * (1 + t * a x)) * t ^ 2 := by
      ring
    linarith

/-- Auxiliary: if `u > 0` and `∑ i, h i / u i > 0`, then for some small `t > 0`,
`∀ i, 0 < u i + t * h i` and `∏ i, u i < ∏ i, (u i + t * h i)`. -/
private lemma exists_pos_step_prod_gt {n : ℕ} {u h : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hs : 0 < ∑ i : Fin n, h i / u i) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 < u i + t * h i) ∧ ∏ i, u i < ∏ i, (u i + t * h i) := by
  let a : Fin n → ℝ := fun i ↦ h i / u i
  obtain ⟨C, hC_nn, hC⟩ := exists_prod_one_add_quad_lb Finset.univ a
  let M : ℝ := ∑ i : Fin n, |a i|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let S : ℝ := ∑ i : Fin n, a i
  have hS_pos : 0 < S := hs
  let t : ℝ := min (1 / (2 * (1 + M))) (S / (2 * (C + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le1 : t ≤ 1 / (2 * (1 + M)) := min_le_left _ _
  have ht_le2 : t ≤ S / (2 * (C + 1)) := min_le_right _ _
  have hbound : ∀ i ∈ (Finset.univ : Finset (Fin n)), t * |a i| ≤ 1 / 2 := by
    intro i _
    have hai_le : |a i| ≤ 1 + M := by
      have h1 : |a i| ≤ M :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)
      linarith
    have hM1_pos : 0 < 1 + M := by linarith
    calc
      t * |a i| ≤ (1 / (2 * (1 + M))) * (1 + M) :=
        mul_le_mul ht_le1 hai_le (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hM1_pos.ne']
  have h1a_pos : ∀ i : Fin n, 0 < 1 + t * a i := by
    intro i
    have hbi := hbound i (Finset.mem_univ i)
    have hneg : -(t * |a i|) ≤ t * a i := by nlinarith [neg_abs_le (a i)]
    linarith
  have hv_pos : ∀ i : Fin n, 0 < u i + t * h i := by
    intro i
    have heq : u i + t * h i = u i * (1 + t * a i) := by
      dsimp only [a]
      field_simp [(hu i).ne']
    rw [heq]
    exact mul_pos (hu i) (h1a_pos i)
  have hprod_gt_one : 1 < ∏ i : Fin n, (1 + t * a i) := by
    have hlb := hC t ht_pos.le hbound
    have hCt_lt : C * t < S := by
      have hC1_pos : 0 < C + 1 := by linarith
      have h1 : C * t ≤ C * (S / (2 * (C + 1))) := mul_le_mul_of_nonneg_left ht_le2 hC_nn
      have h2 : C * (S / (2 * (C + 1))) < S := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      exact h1.trans_lt h2
    have hquad_pos : 0 < t * S - C * t ^ 2 := by
      have : t * S - C * t ^ 2 = t * (S - C * t) := by ring
      rw [this]
      exact mul_pos ht_pos (by linarith)
    linarith
  refine ⟨t, ht_pos, hv_pos, ?_⟩
  have hprod_eq : ∏ i : Fin n, (u i + t * h i) =
      (∏ i : Fin n, u i) * ∏ i : Fin n, (1 + t * a i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [a]
    field_simp [(hu i).ne']
  have hpu_pos : 0 < ∏ i : Fin n, u i := Finset.prod_pos fun i _ ↦ hu i
  rw [hprod_eq]
  exact lt_mul_of_one_lt_right hpu_pos hprod_gt_one

/-- Unconditional existence of an exact CEEI (`ℓ_i = 1` for all `i`) for every positive additive
chore instance (`0 < n`, `0 < m`, `∀ i c, 0 < d.weight i c`), proved under standard Lean axioms
by maximizing the Nash product `∏ i, u i` on the compact lower non-dominated disutility set
(following Bogomolnaia et al. 2017, cited at `main.tex:233`). -/
theorem exists_ceei_of_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (d : AdditiveValuation n m ℝ) (hd : ∀ i c, 0 < d.weight i c) :
    ∃ (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ),
      IsFisherEquilibrium hm ⟨d, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩ x p := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  -- Step 1: Compactness of the feasible fractional allocation polytope Δ
  let Δ : Set (Fin n → Fin m → ℝ) := {x | IsFractionalAllocation x}
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ ↦ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)) := by
    intro x hx i _ c _
    refine ⟨hx.nonneg i c, ?_⟩
    have hle : x i c ≤ ∑ j : Fin n, x j c :=
      Finset.single_le_sum (fun j _ ↦ hx.nonneg j c) (Finset.mem_univ i)
    linarith [hx.clears c]
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {x : Fin n → Fin m → ℝ | ∀ i c, 0 ≤ x i c} := by
      have : {x : Fin n → Fin m → ℝ | ∀ i c, 0 ≤ x i c} =
          ⋂ i : Fin n, ⋂ c : Fin m, (fun x : Fin n → Fin m → ℝ ↦ x i c) ⁻¹' Set.Ici 0 := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun c ↦
        isClosed_Ici.preimage ((continuous_apply c).comp (continuous_apply i))
    have h2 : IsClosed {x : Fin n → Fin m → ℝ | ∀ c, ∑ i : Fin n, x i c = 1} := by
      have : {x : Fin n → Fin m → ℝ | ∀ c, ∑ i : Fin n, x i c = 1} =
          ⋂ c : Fin m, (fun x : Fin n → Fin m → ℝ ↦ ∑ i : Fin n, x i c) ⁻¹' {1} := by
        ext x; simp
      rw [this]
      refine isClosed_iInter fun c ↦ isClosed_singleton.preimage ?_
      have hcont : ∀ s : Finset (Fin n),
          Continuous (fun x : Fin n → Fin m → ℝ ↦ ∑ i ∈ s, x i c) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact Continuous.add
            (show Continuous (fun x : Fin n → Fin m → ℝ ↦ x i c) from
              (continuous_apply c).comp (continuous_apply i))
            ih
      exact hcont Finset.univ
    have hΔ_eq : Δ = {x | ∀ i c, 0 ≤ x i c} ∩ {x | ∀ c, ∑ i : Fin n, x i c = 1} := by
      ext x; exact ⟨fun h ↦ ⟨h.nonneg, h.clears⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩
    rw [hΔ_eq]
    exact h1.inter h2
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hΔ_closed hΔ_sub
  -- Step 2: Compact lower non-dominated disutility set S₀ ⊆ B
  let M_tot : Fin n → ℝ := fun i ↦ ∑ c : Fin m, d.weight i c
  let B : Set (Fin n → ℝ) := Set.pi Set.univ (fun i ↦ Set.Icc (0 : ℝ) (M_tot i))
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let S₀ : Set (Fin n → ℝ) := {u ∈ B | ¬ ∃ x ∈ Δ, ∀ i, fracDisutility d x i < u i}
  have hS₀_closed : IsClosed S₀ := by
    have hopen : IsOpen {u : Fin n → ℝ | ∃ x ∈ Δ, ∀ i, fracDisutility d x i < u i} := by
      have : {u : Fin n → ℝ | ∃ x ∈ Δ, ∀ i, fracDisutility d x i < u i} =
          ⋃ x ∈ Δ, ⋂ i : Fin n, (fun u : Fin n → ℝ ↦ u i) ⁻¹' Set.Ioi (fracDisutility d x i) := by
        ext u; simp
      rw [this]
      exact isOpen_biUnion fun x _ ↦
        isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
    exact hB_compact.isClosed.inter hopen.isClosed_compl
  have hS₀_compact : IsCompact S₀ := hB_compact.of_isClosed_subset hS₀_closed (fun _ hu ↦ hu.1)
  -- Step 3: Strictly positive point u₀ ∈ S₀
  let dmin : ℝ := (Finset.univ : Finset (Fin n × Fin m)).inf' Finset.univ_nonempty
    (fun p ↦ d.weight p.1 p.2)
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hd p.1 p.2
  have hdmin_le : ∀ i c, dmin ≤ d.weight i c := fun i c ↦
    Finset.inf'_le (fun p : Fin n × Fin m ↦ d.weight p.1 p.2) (Finset.mem_univ (i, c))
  let η : ℝ := (m : ℝ) / (n : ℝ) * dmin
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη_pos : 0 < η := mul_pos (div_pos hm_pos hn_pos) hdmin_pos
  let u₀ : Fin n → ℝ := fun _ ↦ η
  have hu₀_mem : u₀ ∈ S₀ := by
    refine ⟨?_, ?_⟩
    · intro i _
      refine ⟨hη_pos.le, ?_⟩
      have h1 : η ≤ (m : ℝ) * dmin := by
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hdiv : (m : ℝ) / (n : ℝ) ≤ m := div_le_self hm_pos.le h1n
        exact mul_le_mul_of_nonneg_right hdiv hdmin_pos.le
      have h2 : (m : ℝ) * dmin ≤ M_tot i := by
        calc
          (m : ℝ) * dmin = ∑ _c : Fin m, dmin := by simp
          _ ≤ ∑ c : Fin m, d.weight i c := Finset.sum_le_sum fun c _ ↦ hdmin_le i c
      exact h1.trans h2
    · rintro ⟨x, hx, hlt⟩
      have hsum_lt : ∑ i : Fin n, fracDisutility d x i < (m : ℝ) * dmin := by
        calc
          ∑ i : Fin n, fracDisutility d x i < ∑ _i : Fin n, η :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
          _ = (n : ℝ) * η := by simp
          _ = (m : ℝ) * dmin := by dsimp only [η]; field_simp [hn_pos.ne']
      have hsum_ge : (m : ℝ) * dmin ≤ ∑ i : Fin n, fracDisutility d x i := by
        calc
          (m : ℝ) * dmin = ∑ _c : Fin m, dmin := by simp
          _ = ∑ c : Fin m, (∑ i : Fin n, x i c) * dmin := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [hx.clears c, one_mul]
          _ = ∑ i : Fin n, ∑ c : Fin m, x i c * dmin := by
              simp_rw [Finset.sum_mul]
              exact Finset.sum_comm
          _ ≤ ∑ i : Fin n, fracDisutility d x i := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (hdmin_le i c) (hx.nonneg i c)
      linarith
  -- Step 4: Maximize the Nash product f(u) = ∏ i, u i on S₀
  let f : (Fin n → ℝ) → ℝ := fun u ↦ ∏ i : Fin n, u i
  have hf_cont : Continuous f := by
    have hcont : ∀ s : Finset (Fin n), Continuous (fun u : Fin n → ℝ ↦ ∏ i ∈ s, u i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact (continuous_apply i).mul ih
    exact hcont Finset.univ
  obtain ⟨u, hu_mem, hu_max⟩ := hS₀_compact.exists_isMaxOn ⟨u₀, hu₀_mem⟩ hf_cont.continuousOn
  have hfu_pos : 0 < f u := by
    have hfu0 : 0 < f u₀ := Finset.prod_pos fun _ _ ↦ hη_pos
    have hle : f u₀ ≤ f u := hu_max hu₀_mem
    linarith
  have hu_pos : ∀ i : Fin n, 0 < u i := by
    intro i
    have hnn : 0 ≤ u i := (hu_mem.1 i (Set.mem_univ i)).1
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hf0 : f u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
      linarith
    · exact hpos
  -- Step 5: Every strictly positive v with f v > f u is strictly dominated by some x ∈ Δ
  have hdom_of_gt : ∀ v : Fin n → ℝ, (∀ i, 0 < v i) → f u < f v →
      ∃ x ∈ Δ, ∀ i, fracDisutility d x i < v i := by
    intro v hv_pos hfv
    by_cases hvB : v ∈ B
    · by_contra hno
      have hvS : v ∈ S₀ := ⟨hvB, hno⟩
      have hle : f v ≤ f u := hu_max hvS
      linarith
    · simp only [B, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall] at hvB
      obtain ⟨i₀, hi₀⟩ := hvB
      have hgt : M_tot i₀ < v i₀ := by
        have hnn : 0 ≤ v i₀ := (hv_pos i₀).le
        exact not_le.mp fun hle ↦ hi₀ ⟨hnn, hle⟩
      let x₀ : Fin n → Fin m → ℝ := fun i _ ↦ if i = i₀ then 1 else 0
      refine ⟨x₀, ⟨?_, ?_⟩, ?_⟩
      · intro i c; dsimp only [x₀]; split_ifs <;> norm_num
      · intro c; simp [x₀]
      · intro i
        rw [fracDisutility_const_agent]
        by_cases hi : i = i₀
        · subst hi; simpa [M_tot] using hgt
        · simpa [hi] using hv_pos i
  -- Step 6: First-order optimality: ∀ x ∈ Δ, (n : ℝ) ≤ ∑ i, fracDisutility d x i / u i
  have hfirst_order : ∀ x ∈ Δ, (n : ℝ) ≤ ∑ i : Fin n, fracDisutility d x i / u i := by
    intro x₀ hx₀
    by_contra hlt
    push Not at hlt
    have hγ_pos : 0 < ∑ i : Fin n, (u i - fracDisutility d x₀ i) / u i := by
      have hsplit : ∑ i : Fin n, (u i - fracDisutility d x₀ i) / u i =
          (n : ℝ) - ∑ i : Fin n, fracDisutility d x₀ i / u i := by
        simp_rw [sub_div]
        rw [Finset.sum_sub_distrib]
        congr 1
        calc
          ∑ i : Fin n, u i / u i = ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ div_self (hu_pos i).ne'
          _ = (n : ℝ) := by simp
      linarith
    let W : ℝ := ∑ i : Fin n, (1 : ℝ) / u i
    have hW_pos : 0 < W :=
      Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hu_pos i)) Finset.univ_nonempty
    let γ : ℝ := ∑ i : Fin n, (u i - fracDisutility d x₀ i) / u i
    let ε : ℝ := γ / (2 * W)
    have hε_pos : 0 < ε := div_pos hγ_pos (by positivity)
    let h : Fin n → ℝ := fun i ↦ u i - fracDisutility d x₀ i - ε
    have hs_pos : 0 < ∑ i : Fin n, h i / u i := by
      have hsum_h : ∑ i : Fin n, h i / u i = γ - ε * W := by
        have hterm : ∀ i : Fin n,
            h i / u i = (u i - fracDisutility d x₀ i) / u i - ε * ((1 : ℝ) / u i) := fun i ↦ by
          dsimp only [h]
          ring
        calc
          ∑ i : Fin n, h i / u i
              = ∑ i : Fin n, ((u i - fracDisutility d x₀ i) / u i - ε * ((1 : ℝ) / u i)) :=
                Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = γ - ∑ i : Fin n, ε * ((1 : ℝ) / u i) := by rw [Finset.sum_sub_distrib]
          _ = γ - ε * W := by rw [← Finset.mul_sum]
      rw [hsum_h]
      have hεW : ε * W = γ / 2 := by
        dsimp only [ε]
        field_simp [hW_pos.ne']
      linarith
    obtain ⟨t, ht_pos, hvt_pos, hfv_gt⟩ := exists_pos_step_prod_gt hu_pos hs_pos
    obtain ⟨x₁, hx₁, hx₁_lt⟩ := hdom_of_gt (fun i ↦ u i + t * h i) hvt_pos hfv_gt
    have ht1_pos : 0 < 1 + t := by linarith
    let x₂ : Fin n → Fin m → ℝ :=
      fun i c ↦ (t / (1 + t)) * x₀ i c + (1 / (1 + t)) * x₁ i c
    have hx₂_mem : x₂ ∈ Δ := by
      refine ⟨?_, ?_⟩
      · intro i c
        exact add_nonneg
          (mul_nonneg (div_nonneg ht_pos.le ht1_pos.le) (hx₀.nonneg i c))
          (mul_nonneg (div_nonneg zero_le_one ht1_pos.le) (hx₁.nonneg i c))
      · intro c
        simp only [x₂, Finset.sum_add_distrib, ← Finset.mul_sum, hx₀.clears c, hx₁.clears c,
          mul_one]
        field_simp [ht1_pos.ne']
        ring
    have hx₂_lt : ∀ i : Fin n, fracDisutility d x₂ i < u i := by
      intro i
      have hlin : fracDisutility d x₂ i =
          (t / (1 + t)) * fracDisutility d x₀ i + (1 / (1 + t)) * fracDisutility d x₁ i :=
        fracDisutility_add_smul d (t / (1 + t)) (1 / (1 + t)) x₀ x₁ i
      rw [hlin]
      have hstep := hx₁_lt i
      have hbound :
          (t / (1 + t)) * fracDisutility d x₀ i + (1 / (1 + t)) * fracDisutility d x₁ i <
            (t / (1 + t)) * fracDisutility d x₀ i + (1 / (1 + t)) * (u i + t * h i) := by
        have h1t_pos : 0 < 1 / (1 + t) := one_div_pos.mpr ht1_pos
        linarith [mul_lt_mul_of_pos_left hstep h1t_pos]
      have hid :
          (t / (1 + t)) * fracDisutility d x₀ i + (1 / (1 + t)) * (u i + t * h i) =
            u i - (t * ε) / (1 + t) := by
        dsimp only [h]
        field_simp [ht1_pos.ne']
        ring
      have hte_pos : 0 < (t * ε) / (1 + t) := div_pos (mul_pos ht_pos hε_pos) ht1_pos
      linarith
    exact hu_mem.2 ⟨x₂, hx₂_mem, hx₂_lt⟩
  -- Step 7: Extract x* ∈ Δ with fracDisutility d x* i = u i
  have hex_seq : ∀ k : ℕ, ∃ x ∈ Δ, ∀ i, fracDisutility d x i < u i + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    refine hdom_of_gt (fun i ↦ u i + 1 / ((k : ℝ) + 1)) (fun i ↦ by linarith [hu_pos i]) ?_
    exact Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ hu_pos i)
      (fun i _ ↦ by linarith) Finset.univ_nonempty
  choose seq hseq_mem hseq_lt using hex_seq
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hφ_tendsto⟩ := hΔ_compact.tendsto_subseq hseq_mem
  have hxStar_le : ∀ i : Fin n, fracDisutility d xStar i ≤ u i := by
    intro i
    have hD_cont : Continuous (fun x : Fin n → Fin m → ℝ ↦ fracDisutility d x i) := by
      have hcont : ∀ s : Finset (Fin m),
          Continuous (fun x : Fin n → Fin m → ℝ ↦ ∑ c ∈ s, x i c * d.weight i c) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert c s hc ih =>
          simp_rw [Finset.sum_insert hc]
          exact Continuous.add
            (show Continuous (fun x : Fin n → Fin m → ℝ ↦ x i c * d.weight i c) from
              Continuous.mul
                (show Continuous (fun x : Fin n → Fin m → ℝ ↦ x i c) from
                  (continuous_apply c).comp (continuous_apply i))
                continuous_const)
            ih
      exact hcont Finset.univ
    have hlim1 : Filter.Tendsto (fun k ↦ fracDisutility d (seq (φ k)) i) Filter.atTop
        (nhds (fracDisutility d xStar i)) :=
      (hD_cont.tendsto xStar).comp hφ_tendsto
    have hlim2 : Filter.Tendsto (fun k ↦ u i + 1 / ((φ k : ℝ) + 1)) Filter.atTop
        (nhds (u i)) := by
      have hnat : Filter.Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hnat
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto hlim1 hlim2
      (Filter.Eventually.of_forall fun k ↦ (hseq_lt (φ k) i).le)
  have hxStar_eq : ∀ i : Fin n, fracDisutility d xStar i = u i := by
    have hsum_ge := hfirst_order xStar hxStar_mem
    have hle_one : ∀ i : Fin n, fracDisutility d xStar i / u i ≤ 1 := fun i ↦
      (div_le_one (hu_pos i)).mpr (hxStar_le i)
    have hsum_eq : ∑ i : Fin n, fracDisutility d xStar i / u i = ∑ _i : Fin n, (1 : ℝ) := by
      have hle_sum : ∑ i : Fin n, fracDisutility d xStar i / u i ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hle_one i
      have hcard : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
      linarith
    intro i
    have hEq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle_one j)).mp hsum_eq i (Finset.mem_univ i)
    exact (div_eq_one_iff_eq (hu_pos i).ne').mp hEq
  -- Step 8: Define equilibrium prices p c = min_i (d_i(c) / u_i) and verify CEEI
  let p : Fin m → ℝ := fun c ↦
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ d.weight i c / u i)
  have hp_pos : ∀ c : Fin m, 0 < p c := by
    intro c
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hd i c) (hu_pos i)
  have hp_le : ∀ i c, p c ≤ d.weight i c / u i := fun i c ↦
    Finset.inf'_le (fun j : Fin n ↦ d.weight j c / u j) (Finset.mem_univ i)
  have hsum_p_ge : (n : ℝ) ≤ ∑ c : Fin m, p c := by
    have hmin_ex : ∀ c : Fin m, ∃ i : Fin n, d.weight i c / u i = p c := fun c ↦ by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : Fin n ↦ d.weight i c / u i)
      exact ⟨i, hi.symm⟩
    choose best hbest using hmin_ex
    let xmin : Fin n → Fin m → ℝ := fun i c ↦ if i = best c then 1 else 0
    have hxmin_mem : xmin ∈ Δ := by
      refine ⟨?_, ?_⟩
      · intro i c; dsimp only [xmin]; split_ifs <;> norm_num
      · intro c; simp [xmin]
    have hval : ∑ i : Fin n, fracDisutility d xmin i / u i = ∑ c : Fin m, p c := by
      rw [sum_fracDisutility_assign_div]
      exact Finset.sum_congr rfl fun c _ ↦ hbest c
    rw [← hval]
    exact hfirst_order xmin hxmin_mem
  have hterm_le : ∀ (i : Fin n) (c : Fin m),
      xStar i c * p c ≤ xStar i c * (d.weight i c / u i) := fun i c ↦
    mul_le_mul_of_nonneg_left (hp_le i c) (hxStar_mem.nonneg i c)
  have hdouble_eq :
      ∑ i : Fin n, ∑ c : Fin m, xStar i c * p c =
        ∑ i : Fin n, ∑ c : Fin m, xStar i c * (d.weight i c / u i) := by
    have hLHS : ∑ i : Fin n, ∑ c : Fin m, xStar i c * p c = ∑ c : Fin m, p c :=
      sum_income_eq_sum_price hxStar_mem p
    have hRHS : ∑ i : Fin n, ∑ c : Fin m, xStar i c * (d.weight i c / u i) = (n : ℝ) := by
      calc
        ∑ i : Fin n, ∑ c : Fin m, xStar i c * (d.weight i c / u i)
            = ∑ i : Fin n, fracDisutility d xStar i / u i :=
              Finset.sum_congr rfl fun i _ ↦ (fracDisutility_div d xStar i (u i)).symm
        _ = ∑ i : Fin n, u i / u i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hxStar_eq i]
        _ = (n : ℝ) := by
              simp_rw [div_self (hu_pos _).ne']
              simp
    have hle_tot : ∑ i : Fin n, ∑ c : Fin m, xStar i c * p c ≤
        ∑ i : Fin n, ∑ c : Fin m, xStar i c * (d.weight i c / u i) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ hterm_le i c
    linarith
  have hterm_eq : ∀ (i : Fin n) (c : Fin m),
      xStar i c * p c = xStar i c * (d.weight i c / u i) := by
    intro i c
    have hi_eq := (Finset.sum_eq_sum_iff_of_le
      (fun j _ ↦ Finset.sum_le_sum fun c' _ ↦ hterm_le j c')).mp hdouble_eq i (Finset.mem_univ i)
    exact (Finset.sum_eq_sum_iff_of_le (fun c' _ ↦ hterm_le i c')).mp hi_eq c (Finset.mem_univ c)
  have hinc_one : ∀ i : Fin n, income p xStar i = 1 := by
    intro i
    calc
      income p xStar i = ∑ c : Fin m, xStar i c * p c := rfl
      _ = ∑ c : Fin m, xStar i c * (d.weight i c / u i) :=
          Finset.sum_congr rfl fun c _ ↦ hterm_eq i c
      _ = fracDisutility d xStar i / u i := (fracDisutility_div d xStar i (u i)).symm
      _ = u i / u i := by rw [hxStar_eq i]
      _ = 1 := div_self (hu_pos i).ne'
  have hmpb_eq_u : ∀ i : Fin n, mpb hm d p i = u i := by
    intro i
    apply mpb_eq_of_le_of_exists hm d p i
    · intro c
      rw [le_painPerBuck_iff d (hp_pos c)]
      have h1 := hp_le i c
      rw [le_div_iff₀ (hu_pos i)] at h1
      linarith
    · have hex_c : ∃ c : Fin m, 0 < xStar i c := by
        by_contra hno
        push Not at hno
        have h0 : income p xStar i = 0 := by
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hxc0 : xStar i c = 0 := le_antisymm (hno c) (hxStar_mem.nonneg i c)
          simp [hxc0]
        linarith [hinc_one i]
      obtain ⟨c, hc_pos⟩ := hex_c
      refine ⟨c, ?_⟩
      have hpc : p c = d.weight i c / u i := mul_left_cancel₀ hc_pos.ne' (hterm_eq i c)
      rw [painPerBuck_eq_iff d (hp_pos c).ne', hpc]
      field_simp [(hu_pos i).ne']
  refine ⟨xStar, p, ⟨hp_pos, hxStar_mem, hinc_one, ?_⟩⟩
  intro i c hc_pos
  rw [hmpb_eq_u i, painPerBuck_eq_iff d (hp_pos c).ne']
  have hpc : p c = d.weight i c / u i := mul_left_cancel₀ hc_pos.ne' (hterm_eq i c)
  rw [hpc]
  field_simp [(hu_pos i).ne']

end Papers.arxiv_2305_04788
