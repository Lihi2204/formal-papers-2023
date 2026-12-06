module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.Regimes

/-!
# Examples for Comonotonicity and Active Regimes in Singleton Congestion Games

This module formalizes the concrete Section 4 and Appendix A examples and counterexamples from
Roberto Cominetti, Valerio Dose, and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic
Congestion Games"* (`arXiv:2308.00434v2`), complementing `Papers.arxiv_2308_00434.Regimes`.

## Main declarations

- `Papers.arxiv_2308_00434.allEquivRel`, `Papers.arxiv_2308_00434.greenRel`,
  `Papers.arxiv_2308_00434.orangeRel`: indifference and strict weak orders on `Fin 2`.
- `Papers.arxiv_2308_00434.remark6Game`,
  `Papers.arxiv_2308_00434.not_isComonotonic_remark6Game`: Remark 16 counterexample to
  comonotonicity under non-unique single-commodity equilibria.
- `Papers.arxiv_2308_00434.thm6CounterexampleGame`,
  `Papers.arxiv_2308_00434.not_isSubregionBoundaryPoint_thm6CounterexampleGame`,
  `Papers.arxiv_2308_00434.isSingleBreakPoint_thm6CounterexampleGame`: Theorem 12(c) counterexample
  showing a break-point hyperplane point need not be a relative boundary point inside `Γ^≾`.
- `Papers.arxiv_2308_00434.example1Game`, `Papers.arxiv_2308_00434.example1SingleGame`,
  `Papers.arxiv_2308_00434.mem_costOrderRegion_greenRel_example1Game_iff`,
  `Papers.arxiv_2308_00434.mem_costOrderRegion_orangeRel_example1Game_iff`,
  `Papers.arxiv_2308_00434.mem_costOrderRegion_allEquivRel_example1Game_iff`,
  `Papers.arxiv_2308_00434.remark4_erratum_counterexample`,
  `Papers.arxiv_2308_00434.remark5_cross_class_counterexample`: Example 11 (affine costs, break
  points at `1` and `3`, purple/green/orange regions, and Remarks 14–15 counterexamples).
- `Papers.arxiv_2308_00434.example2Game`, `Papers.arxiv_2308_00434.example2SingleGame`,
  `Papers.arxiv_2308_00434.activeResources_example2SingleGame_of_Ico`,
  `Papers.arxiv_2308_00434.activeResources_example2SingleGame_of_le`,
  `Papers.arxiv_2308_00434.mem_costOrderRegion_greenRel_example2Game_iff`: Example 13 (quadratic
  costs, break points at `1` and `1 + √2`, and purple/green region decompositions).
- `Papers.arxiv_2308_00434.example3Game`,
  `Papers.arxiv_2308_00434.prod_singletonResources_example3Game`,
  `Papers.arxiv_2308_00434.ncard_range_activeRegime_example3Game`: Example 32 realizing all
  `2^(m + 1) - 1` nonempty active regimes (Remark 17 bound attainment).

## Source correspondence

- Section 4 & Appendix A: Remarks 14–17, Theorem 12(c), Example 11, Example 13, and Example 32.

## Formalization Notes

- In Theorem 12(c), the reverse inclusion requires local variation
  of `∑_{h ∈ C} μ'^h` inside `Γ^≾`; `thm6CounterexampleGame` provides an explicit strictly
  increasing counterexample when that condition fails.
- In Remark 14, strict monotonicity of
  costs yields strict increase of equilibrium loads only on active resources
  (`remark4_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
open CongestionGame

/-! ### Universal Indifference Order `allEquivRel` -/

/-- The trivial weak order on `H` in which all commodities are mutually indifferent. -/
def allEquivRel {H : Type*} : H → H → Prop := fun _ _ ↦ True

theorem allEquivRel_def {H : Type*} (h₁ h₂ : H) : allEquivRel h₁ h₂ ↔ True := Iff.rfl

instance instDecidableRelAllEquivRel {H : Type*} : DecidableRel (@allEquivRel H) :=
  fun h₁ h₂ ↦ decidable_of_iff True (allEquivRel_def h₁ h₂).symm

theorem isWeakOrder_allEquivRel {H : Type*} : IsWeakOrder (@allEquivRel H) :=
  (isWeakOrder_def _).mpr ⟨fun _ _ _ _ _ ↦ trivial, fun _ _ ↦ Or.inl trivial⟩

theorem isCostClass_univ_allEquivRel {H : Type*} [Fintype H] [Nonempty H] :
    IsCostClass (@allEquivRel H) Finset.univ :=
  let ⟨h₀⟩ := ‹Nonempty H›
  (isCostClass_def _ _).mpr ⟨⟨h₀, Finset.mem_univ h₀⟩, h₀, Finset.mem_univ h₀,
    fun h ↦ ⟨fun _ ↦ (relEquiv_def _ _ _).mpr ⟨trivial, trivial⟩, fun _ ↦ Finset.mem_univ h⟩⟩

@[simp] theorem not_relStrict_allEquivRel {H : Type*} (h₁ h₂ : H) :
    ¬ relStrict (@allEquivRel H) h₁ h₂ := by rw [relStrict_def]; simp [allEquivRel]

theorem CongestionGame.IsSingletonGame.mem_costClassResources_allEquivRel_univ_iff
    {R H : Type*} [Fintype H] [Nonempty H] [DecidableEq R] {G : CongestionGame R H}
    (hG : G.IsSingletonGame) (r : R) :
    r ∈ G.costClassResources allEquivRel Finset.univ ↔ ∃ h : H, {r} ∈ G.strategies h := by
  obtain ⟨h₀⟩ := ‹Nonempty H›; rw [G.mem_costClassResources_iff]
  simp only [Finset.mem_univ, true_and, not_relStrict_allEquivRel,
    ← hG.singleton_mem_strategies_iff, and_iff_left_iff_imp]
  rintro _ ⟨_, hfalse, _⟩; exact hfalse h₀ trivial

/-! ### Two-Commodity Strict Weak Orders (`greenRel` and `orangeRel`) -/

/-- Weak order on `Fin 2` ranking commodity `0` strictly below commodity `1` (`0 ≺ 1`). -/
def greenRel : Fin 2 → Fin 2 → Prop := fun a b ↦ a ≤ b

theorem greenRel_def : greenRel = fun a b ↦ a ≤ b := by rfl

@[simp] theorem greenRel_apply (a b : Fin 2) : greenRel a b ↔ a ≤ b := by rfl

instance instDecidableRelGreenRel : DecidableRel greenRel :=
  fun a b ↦ decidable_of_iff (a ≤ b) (greenRel_apply a b).symm

theorem isWeakOrder_greenRel : IsWeakOrder greenRel :=
  (isWeakOrder_def _).mpr ⟨fun _ _ _ ↦ le_trans, le_total⟩

@[simp] theorem relStrict_greenRel_iff (a b : Fin 2) : relStrict greenRel a b ↔ a = 0 ∧ b = 1 := by
  rw [relStrict_def]; fin_cases a <;> fin_cases b <;> decide

theorem isCostClass_greenRel_singleton (h : Fin 2) : IsCostClass greenRel {h} := by
  rw [isCostClass_def]
  refine ⟨⟨h, Finset.mem_singleton_self h⟩, h, Finset.mem_singleton_self h, fun h' ↦ ?_⟩
  rw [Finset.mem_singleton, relEquiv_def]; fin_cases h <;> fin_cases h' <;> decide

/-- Weak order on `Fin 2` ranking commodity `1` strictly below commodity `0` (`1 ≺ 0`). -/
def orangeRel : Fin 2 → Fin 2 → Prop := fun a b ↦ b ≤ a

theorem orangeRel_def : orangeRel = fun a b ↦ b ≤ a := by rfl

@[simp] theorem orangeRel_apply (a b : Fin 2) : orangeRel a b ↔ b ≤ a := by rfl

instance instDecidableRelOrangeRel : DecidableRel orangeRel :=
  fun a b ↦ decidable_of_iff (b ≤ a) (orangeRel_apply a b).symm

theorem isWeakOrder_orangeRel : IsWeakOrder orangeRel :=
  (isWeakOrder_def _).mpr ⟨fun _ _ _ hab hbc ↦ le_trans hbc hab, fun a b ↦ le_total b a⟩

@[simp] theorem relStrict_orangeRel_iff (a b : Fin 2) :
    relStrict orangeRel a b ↔ a = 1 ∧ b = 0 := by
  rw [relStrict_def]; fin_cases a <;> fin_cases b <;> decide

theorem isCostClass_orangeRel_singleton (h : Fin 2) : IsCostClass orangeRel {h} := by
  rw [isCostClass_def]
  refine ⟨⟨h, Finset.mem_singleton_self h⟩, h, Finset.mem_singleton_self h, fun h' ↦ ?_⟩
  rw [Finset.mem_singleton, relEquiv_def]; fin_cases h <;> fin_cases h' <;> decide

theorem mem_costOrderRegion_allEquivRel_fin2_iff {R : Type*} [DecidableEq R]
    (G : CongestionGame R (Fin 2)) (μ : Fin 2 → ℝ) :
    μ ∈ G.costOrderRegion allEquivRel ↔ IsDemand μ ∧ G.eqCost μ 0 = G.eqCost μ 1 := by
  rw [G.mem_costOrderRegion_iff]; refine and_congr_right fun _ ↦
    ⟨fun h ↦ le_antisymm ((h 0 1).mpr trivial) ((h 1 0).mpr trivial),
      fun heq h h' ↦ by fin_cases h <;> fin_cases h' <;> simp [allEquivRel, heq]⟩

theorem mem_costOrderRegion_greenRel_fin2_iff {R : Type*} [DecidableEq R]
    (G : CongestionGame R (Fin 2)) (μ : Fin 2 → ℝ) :
    μ ∈ G.costOrderRegion greenRel ↔ IsDemand μ ∧ G.eqCost μ 0 < G.eqCost μ 1 := by
  rw [G.mem_costOrderRegion_iff]; refine and_congr_right fun _ ↦ ⟨fun h ↦ lt_iff_le_not_ge.mpr
    ⟨(h 0 1).mpr (by decide), fun h10 ↦ by have : (1 : Fin 2) ≤ 0 := (h 1 0).mp h10; omega⟩,
    fun hlt h h' ↦ by fin_cases h <;> fin_cases h' <;> simp [hlt, hlt.le]⟩

theorem mem_costOrderRegion_orangeRel_fin2_iff {R : Type*} [DecidableEq R]
    (G : CongestionGame R (Fin 2)) (μ : Fin 2 → ℝ) :
    μ ∈ G.costOrderRegion orangeRel ↔ IsDemand μ ∧ G.eqCost μ 1 < G.eqCost μ 0 := by
  rw [G.mem_costOrderRegion_iff]; refine and_congr_right fun _ ↦ ⟨fun h ↦ lt_iff_le_not_ge.mpr
    ⟨(h 1 0).mpr (by decide), fun h01 ↦ by have : (1 : Fin 2) ≤ 0 := (h 0 1).mp h01; omega⟩,
    fun hlt h h' ↦ by fin_cases h <;> fin_cases h' <;> simp [hlt, hlt.le]⟩

private theorem twoComm3Res_singletonResources_zero (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs0 : G.strategies 0 = {{0}, {1}}) :
    G.singletonResources 0 = {0, 1} := by
  ext r; rw [← hG.singleton_mem_strategies_iff, hs0]; fin_cases r <;> decide

private theorem twoComm3Res_singletonResources_one (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs1 : G.strategies 1 = {{1}, {2}}) :
    G.singletonResources 1 = {1, 2} := by
  ext r; rw [← hG.singleton_mem_strategies_iff, hs1]; fin_cases r <;> decide

private theorem twoComm3Res_costClassResources_allEquivRel (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs0 : G.strategies 0 = {{0}, {1}})
    (hs1 : G.strategies 1 = {{1}, {2}}) :
    G.costClassResources allEquivRel Finset.univ = Finset.univ := by
  ext r; rw [hG.mem_costClassResources_allEquivRel_univ_iff]; simp only [Finset.mem_univ, iff_true]
  fin_cases r <;> [exact ⟨0, by rw [hs0]; simp⟩; exact ⟨0, by rw [hs0]; simp⟩;
    exact ⟨1, by rw [hs1]; simp⟩]

private theorem twoComm3Res_eqCost_pair (G : CongestionGame (Fin 3) (Fin 2)) (h : Fin 2)
    (a b : Fin 3) (hs : G.strategies h = {{a}, {b}}) (μ : Fin 2 → ℝ) :
    G.eqCost μ h = min (G.eqResourceCost μ a) (G.eqResourceCost μ b) := by
  rw [G.eqCost_def, Finset.inf'_congr (G.strategies_nonempty h) hs (fun _ _ ↦ rfl)
    (t := ({{a}, {b}} : Finset (Finset (Fin 3)))) (g := fun s ↦ ∑ r ∈ s, G.eqResourceCost μ r),
    Finset.inf'_insert (Finset.singleton_nonempty _), Finset.inf'_singleton]; simp

private theorem twoComm3Res_costClassResources_greenRel_zero (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs0 : G.strategies 0 = {{0}, {1}})
    (hs1 : G.strategies 1 = {{1}, {2}}) : G.costClassResources greenRel {0} = {0} := by
  ext r; rw [G.mem_costClassResources_iff]; simp only [Finset.mem_singleton, exists_eq_left,
    forall_eq, relStrict_greenRel_iff, true_and, twoComm3Res_singletonResources_zero G hG hs0,
    twoComm3Res_singletonResources_one G hG hs1]; fin_cases r <;> simp

private theorem twoComm3Res_costClassResources_greenRel_one (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs1 : G.strategies 1 = {{1}, {2}}) :
    G.costClassResources greenRel {1} = {1, 2} := by
  ext r; rw [G.mem_costClassResources_iff]; simp only [Finset.mem_singleton, exists_eq_left,
    forall_eq, relStrict_greenRel_iff, twoComm3Res_singletonResources_one G hG hs1]
  fin_cases r <;> simp

private theorem twoComm3Res_purple_bridge (G : CongestionGame (Fin 3) (Fin 2))
    (G₀ : CongestionGame (Fin 3) Unit) (hG : G.IsSingletonGame)
    (hs0 : G.strategies 0 = {{0}, {1}}) (hs1 : G.strategies 1 = {{1}, {2}})
    (hG₀ : G₀.IsFullSingletonSingleGame) (hcost : G₀.cost = G.cost)
    {μ : Fin 2 → ℝ} (hμ : μ ∈ G.costOrderRegion allEquivRel) :
    G.eqCost μ 0 = G₀.eqCost (fun _ ↦ μ 0 + μ 1) () ∧
      G.eqCost μ 1 = G₀.eqCost (fun _ ↦ μ 0 + μ 1) () ∧ G.activeResources μ 0 =
        ({0, 1} : Finset (Fin 3)).filter (· ∈ G₀.activeResources (fun _ ↦ μ 0 + μ 1) ()) ∧
      G.activeResources μ 1 =
        ({1, 2} : Finset (Fin 3)).filter (· ∈ G₀.activeResources (fun _ ↦ μ 0 + μ 1) ()) := by
  have hne :=
    G.costClassResources_nonempty_of_mem_costOrderRegion hG isCostClass_univ_allEquivRel hμ
  let G_C := G.costClassGame allEquivRel Finset.univ hne
  have hfull := G.isFullSingletonSingleGame_costClassGame allEquivRel Finset.univ hne
  have hr_mem (r : Fin 3) : r ∈ G.costClassResources allEquivRel Finset.univ := by
    rw [twoComm3Res_costClassResources_allEquivRel G hG hs0 hs1]; exact Finset.mem_univ r
  let m : Unit → ℝ := costClassDemand Finset.univ μ
  have hm : m = fun _ ↦ μ 0 + μ 1 := by ext ⟨⟩; simp [m, Fin.sum_univ_two]
  have hy := G_C.isEquilibriumLoad_eqLoad
    (((G.mem_costOrderRegion_iff allEquivRel μ).mp hμ).1.costClassDemand Finset.univ)
  have hy' : G₀.IsEquilibriumLoad m (fun r ↦ G_C.eqLoad m ⟨r, hr_mem r⟩) := by
    rw [hG₀.isEquilibriumLoad_iff]
    have hy_iff := (hfull.isEquilibriumLoad_iff m (G_C.eqLoad m)).mp hy
    refine ⟨fun r ↦ hy_iff.1 ⟨r, hr_mem r⟩, ?_, fun r hpos r' ↦ ?_⟩
    · rw [← hy_iff.2.1]; exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv hr_mem)
        (fun r ↦ G_C.eqLoad m r) _ fun ⟨_, _⟩ ↦ rfl).symm
    · simpa [G_C, hcost] using hy_iff.2.2 ⟨r, hr_mem r⟩ hpos ⟨r', hr_mem r'⟩
  have hres (r) : G_C.eqResourceCost m r = G₀.eqResourceCost m r.1 := by
    rw [G_C.eqResourceCost_eq_of_isEquilibriumLoad hy r,
      G₀.eqResourceCost_eq_of_isEquilibriumLoad hy' r.1, costClassGame_cost, hcost]
  have heq_cost : G_C.eqCost m () = G₀.eqCost m () := le_antisymm
    (by obtain ⟨r, _, hr⟩ :=
          hG₀.isSingletonGame.exists_mem_singletonResources_eqResourceCost_eq_eqCost m ()
        exact (hfull.isSingletonGame.eqCost_le_eqResourceCost m (r := ⟨r, hr_mem r⟩)
          (by simp)).trans ((hres ⟨r, hr_mem r⟩).trans hr).le)
    (by obtain ⟨r, _, hr⟩ :=
          hfull.isSingletonGame.exists_mem_singletonResources_eqResourceCost_eq_eqCost m ()
        exact (hG₀.isSingletonGame.eqCost_le_eqResourceCost m (r := r.1)
          (by simp [hG₀.singletonResources_eq_univ])).trans ((hres r).symm.trans hr).le)
  have hact_eq (h : Fin 2) : G.activeResources μ h = (G.singletonResources h).filter
      (· ∈ G₀.activeResources (fun _ ↦ μ 0 + μ 1) ()) := by
    rw [G.activeResources_eq_filter_costClassGame hG isWeakOrder_allEquivRel
      isCostClass_univ_allEquivRel hμ hne (Finset.mem_univ h)]
    ext r; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
      Subtype.exists]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨a, ha, hact, rfl⟩; rw [hfull.mem_activeResources_iff] at hact
      rwa [← hm, hG₀.mem_activeResources_iff, ← hres ⟨a, ha⟩, ← heq_cost]
    · intro hact; refine ⟨r, hr_mem r, ?_, rfl⟩; rw [← hm, hG₀.mem_activeResources_iff] at hact
      rwa [hfull.mem_activeResources_iff, hres ⟨r, hr_mem r⟩, heq_cost]
  have hc (h : Fin 2) : G.eqCost μ h = G₀.eqCost (fun _ ↦ μ 0 + μ 1) () := by
    rw [← hm, ← heq_cost]; exact (G.costClassGame_eqCost_eq hG isWeakOrder_allEquivRel
      isCostClass_univ_allEquivRel hμ hne (Finset.mem_univ h)).symm
  exact ⟨hc 0, hc 1, by rw [hact_eq 0, twoComm3Res_singletonResources_zero G hG hs0],
    by rw [hact_eq 1, twoComm3Res_singletonResources_one G hG hs1]⟩

private theorem twoComm3Res_isEquilibriumLoad (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs0 : G.strategies 0 = {{0}, {1}})
    (hs1 : G.strategies 1 = {{1}, {2}}) {μ : Fin 2 → ℝ} (g00 g01 g11 g12 : ℝ)
    (hg00 : 0 ≤ g00) (hg01 : 0 ≤ g01) (hg11 : 0 ≤ g11) (hg12 : 0 ≤ g12)
    (hsum0 : g00 + g01 = μ 0) (hsum1 : g11 + g12 = μ 1)
    (hc00 : 0 < g00 → G.cost 0 g00 ≤ G.cost 1 (g01 + g11))
    (hc01 : 0 < g01 → G.cost 1 (g01 + g11) ≤ G.cost 0 g00)
    (hc11 : 0 < g11 → G.cost 1 (g01 + g11) ≤ G.cost 2 g12)
    (hc12 : 0 < g12 → G.cost 2 g12 ≤ G.cost 1 (g01 + g11)) :
    G.IsEquilibriumLoad μ ![g00, g01 + g11, g12] := by
  let g : Fin 2 → Fin 3 → ℝ := fun h r ↦ match h, r with
    | 0, 0 => g00 | 0, 1 => g01 | 1, 1 => g11 | 1, 2 => g12 | _, _ => 0
  refine hG.isEquilibriumLoad_of_table g
    (fun h r ↦ by fin_cases h <;> fin_cases r <;> simp [g, hg00, hg01, hg11, hg12])
    (fun h r hs ↦ by rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
      first | rfl | exact absurd (by rw [hs0]; simp) hs | exact absurd (by rw [hs1]; simp) hs)
    (fun h ↦ by fin_cases h <;> simp [g, Fin.sum_univ_three, hsum0, hsum1])
    (fun r ↦ by fin_cases r <;> simp [g, Fin.sum_univ_two]) fun h r hpos r' hr' ↦ ?_
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    dsimp [g] at hpos <;> [skip; skip; exact False.elim (lt_irrefl 0 hpos);
      exact False.elim (lt_irrefl 0 hpos); skip; skip]
  · rw [hs0] at hr'; rcases (by simpa using hr' : r' = 0 ∨ r' = 1) with rfl | rfl <;>
      [exact le_rfl; exact hc00 hpos]
  · rw [hs0] at hr'; rcases (by simpa using hr' : r' = 0 ∨ r' = 1) with rfl | rfl <;>
      [exact hc01 hpos; exact le_rfl]
  · rw [hs1] at hr'; rcases (by simpa using hr' : r' = 1 ∨ r' = 2) with rfl | rfl <;>
      [exact le_rfl; exact hc11 hpos]
  · rw [hs1] at hr'; rcases (by simpa using hr' : r' = 1 ∨ r' = 2) with rfl | rfl <;>
      [exact hc12 hpos; exact le_rfl]

private theorem twoComm3Res_green_setup (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs0 : G.strategies 0 = {{0}, {1}})
    (hs1 : G.strategies 1 = {{1}, {2}}) {μ : Fin 2 → ℝ} (hmem : μ ∈ G.costOrderRegion greenRel) :
    G.eqLoad μ 0 = μ 0 ∧ G.eqLoad μ 1 + G.eqLoad μ 2 = μ 1 ∧ G.eqCost μ 0 = G.cost 0 (μ 0) ∧
      G.eqCost μ 1 = min (G.cost 1 (G.eqLoad μ 1)) (G.cost 2 (G.eqLoad μ 2)) ∧
      (0 < G.eqLoad μ 1 → G.cost 1 (G.eqLoad μ 1) ≤ G.cost 2 (G.eqLoad μ 2)) ∧
      (0 < G.eqLoad μ 2 → G.cost 2 (G.eqLoad μ 2) ≤ G.cost 1 (G.eqLoad μ 1)) := by
  have hx := G.isEquilibriumLoad_eqLoad ((G.mem_costOrderRegion_iff greenRel μ).mp hmem).1
  have hcR0 := twoComm3Res_costClassResources_greenRel_zero G hG hs0 hs1
  have hcR1 := twoComm3Res_costClassResources_greenRel_one G hG hs1
  have hx0 : G.eqLoad μ 0 = μ 0 := by
    simpa [hcR0] using G.sum_costClassResources_eq_sum_demand hG isWeakOrder_greenRel
      (isCostClass_greenRel_singleton 0) hmem hx
  have hx12 : G.eqLoad μ 1 + G.eqLoad μ 2 = μ 1 := by
    simpa [hcR1, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using
      G.sum_costClassResources_eq_sum_demand hG isWeakOrder_greenRel
        (isCostClass_greenRel_singleton 1) hmem hx
  have hres := G.eqResourceCost_eq_of_isEquilibriumLoad hx
  have hlt := ((mem_costOrderRegion_greenRel_fin2_iff G μ).mp hmem).2
  have hc1 : G.eqCost μ 1 = min (G.cost 1 (G.eqLoad μ 1)) (G.cost 2 (G.eqLoad μ 2)) := by
    rw [twoComm3Res_eqCost_pair G 1 1 2 hs1 μ, hres 1, hres 2]
  have h01 : G.eqCost μ 0 < G.cost 1 (G.eqLoad μ 1) := hlt.trans_le (hc1 ▸ min_le_left _ _)
  have hc0 : G.eqCost μ 0 = G.cost 0 (μ 0) := by
    rw [twoComm3Res_eqCost_pair G 0 0 1 hs0 μ, hres 0, hres 1, hx0] at h01 ⊢
    exact min_eq_left (by by_contra! hgt; rw [min_eq_right hgt.le] at h01; exact lt_irrefl _ h01)
  have hne1 : (G.costClassResources greenRel {1}).Nonempty := by rw [hcR1]; simp
  have hmin1 := ((G.isFullSingletonSingleGame_costClassGame greenRel {1}
    hne1).isEquilibriumLoad_iff _ _).mp (G.isEquilibriumLoad_costClassGame hG isWeakOrder_greenRel
      (isCostClass_greenRel_singleton 1) hmem hne1 hx) |>.2.2
  refine ⟨hx0, hx12, hc0, hc1, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · simpa [costClassGame_cost] using hmin1 ⟨1, by rw [hcR1]; simp⟩ h1 ⟨2, by rw [hcR1]; simp⟩
  · simpa [costClassGame_cost] using hmin1 ⟨2, by rw [hcR1]; simp⟩ h2 ⟨1, by rw [hcR1]; simp⟩

private theorem twoComm3Res_green_res_core (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs0 : G.strategies 0 = {{0}, {1}})
    (hs1 : G.strategies 1 = {{1}, {2}}) {μ : Fin 2 → ℝ} {y₁ y₂ : ℝ}
    (hy : G.IsEquilibriumLoad μ ![μ 0, y₁, y₂]) (h01 : G.cost 0 (μ 0) < G.cost 1 y₁) :
    G.eqCost μ 0 = G.cost 0 (μ 0) ∧ G.activeResources μ 0 = {0} ∧
      G.eqCost μ 1 = min (G.cost 1 y₁) (G.cost 2 y₂) ∧
      ∀ r, G.eqResourceCost μ r = G.cost r ((![μ 0, y₁, y₂] : Fin 3 → ℝ) r) := by
  have hres := G.eqResourceCost_eq_of_isEquilibriumLoad hy
  have hc0 : G.eqCost μ 0 = G.cost 0 (μ 0) := by
    rw [twoComm3Res_eqCost_pair G 0 0 1 hs0 μ, hres 0, hres 1]; exact min_eq_left h01.le
  refine ⟨hc0, ?_, by rw [twoComm3Res_eqCost_pair G 1 1 2 hs1 μ, hres 1, hres 2]; rfl, hres⟩
  ext r; rw [hG.mem_activeResources_iff, hc0, hres r, twoComm3Res_singletonResources_zero G hG hs0]
  fin_cases r <;> simp [h01.ne']

private theorem twoComm3Res_green_res_one (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs0 : G.strategies 0 = {{0}, {1}})
    (hs1 : G.strategies 1 = {{1}, {2}}) {μ : Fin 2 → ℝ} {y₁ : ℝ}
    (hy : G.IsEquilibriumLoad μ ![μ 0, y₁, 0])
    (h01 : G.cost 0 (μ 0) < G.cost 1 y₁) (h12 : G.cost 1 y₁ < G.cost 2 0) :
    G.eqCost μ 0 = G.cost 0 (μ 0) ∧ G.eqCost μ 1 = G.cost 1 y₁ ∧
      G.activeResources μ 0 = {0} ∧ G.activeResources μ 1 = {1} := by
  obtain ⟨hc0, ha0, hc1, hres⟩ := twoComm3Res_green_res_core G hG hs0 hs1 hy h01
  rw [min_eq_left h12.le] at hc1; refine ⟨hc0, hc1, ha0, ?_⟩
  ext r; rw [hG.mem_activeResources_iff, hc1, hres r, twoComm3Res_singletonResources_one G hG hs1]
  fin_cases r <;> simp [h12.ne']

private theorem twoComm3Res_green_res_pair (G : CongestionGame (Fin 3) (Fin 2))
    (hG : G.IsSingletonGame) (hs0 : G.strategies 0 = {{0}, {1}})
    (hs1 : G.strategies 1 = {{1}, {2}}) {μ : Fin 2 → ℝ} {y₁ y₂ : ℝ}
    (hy : G.IsEquilibriumLoad μ ![μ 0, y₁, y₂])
    (h01 : G.cost 0 (μ 0) < G.cost 1 y₁) (h12 : G.cost 1 y₁ = G.cost 2 y₂) :
    G.eqCost μ 0 = G.cost 0 (μ 0) ∧ G.eqCost μ 1 = G.cost 1 y₁ ∧
      G.activeResources μ 0 = {0} ∧ G.activeResources μ 1 = {1, 2} := by
  obtain ⟨hc0, ha0, hc1, hres⟩ := twoComm3Res_green_res_core G hG hs0 hs1 hy h01
  rw [← h12, min_self] at hc1; refine ⟨hc0, hc1, ha0, ?_⟩
  ext r; rw [hG.mem_activeResources_iff, hc1, hres r, twoComm3Res_singletonResources_one G hG hs1]
  fin_cases r <;> simp [h12]

/-! ### Remark 16: Failure of Comonotonicity under Non-Unique Single-Commodity Equilibria -/

/-- The congestion game of Remark 16 with 3 resources (`c_0(x) = 1`, `c_1(x) = x`, `c_2(x) = 1`)
and 2 commodities (`R^0 = {0, 1}`, `R^1 = {1, 2}`). -/
def remark6Game : CongestionGame (Fin 3) (Fin 2) where
  cost r x := match r with | 0 => 1 | 1 => x | 2 => 1
  cost_continuousOn r := by fin_cases r <;> dsimp <;> fun_prop
  cost_monotoneOn r := by
    fin_cases r <;> [exact monotoneOn_const; exact monotoneOn_id; exact monotoneOn_const]
  cost_nonneg r _ hx := by fin_cases r <;> dsimp <;> [norm_num; exact hx; norm_num]
  strategies h := match h with | 0 => {{0}, {1}} | 1 => {{1}, {2}}
  strategies_nonempty h := by fin_cases h <;> exact Finset.insert_nonempty _ _
  strategy_nonempty h s hs := by fin_cases h <;> (dsimp at hs; fin_cases hs <;> simp)

@[simp] theorem remark6Game_cost (r : Fin 3) (x : ℝ) :
    remark6Game.cost r x = match r with | 0 => 1 | 1 => x | 2 => 1 := by rfl

@[simp] theorem remark6Game_strategies (h : Fin 2) :
    remark6Game.strategies h = match h with | 0 => {{0}, {1}} | 1 => {{1}, {2}} := by rfl

theorem isSingletonGame_remark6Game : remark6Game.IsSingletonGame := by
  rw [isSingletonGame_def]; intro h s hs
  fin_cases h <;> (rw [remark6Game_strategies] at hs; fin_cases hs <;> rfl)

@[simp] theorem costClassResources_remark6Game :
    remark6Game.costClassResources allEquivRel Finset.univ = Finset.univ :=
  twoComm3Res_costClassResources_allEquivRel remark6Game isSingletonGame_remark6Game rfl rfl

theorem isEquilibriumLoad_remark6Game_two_zero :
    remark6Game.IsEquilibriumLoad ![2, 0] ![1, 1, 0] := by
  simpa using twoComm3Res_isEquilibriumLoad remark6Game isSingletonGame_remark6Game rfl rfl
    1 1 0 0 zero_le_one zero_le_one le_rfl le_rfl (by norm_num) (by norm_num) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun h ↦ False.elim (lt_irrefl 0 h)) (fun h ↦ False.elim (lt_irrefl 0 h))

theorem isEquilibriumLoad_remark6Game_zero_two :
    remark6Game.IsEquilibriumLoad ![0, 2] ![0, 1, 1] := by
  simpa using twoComm3Res_isEquilibriumLoad remark6Game isSingletonGame_remark6Game rfl rfl
    0 0 1 1 le_rfl le_rfl zero_le_one zero_le_one (by norm_num) (by norm_num)
    (fun h ↦ False.elim (lt_irrefl 0 h)) (fun h ↦ False.elim (lt_irrefl 0 h))
    (fun _ ↦ by simp) (fun _ ↦ by simp)

private theorem remark6Game_mem_region_of_eqLoad {μ y : _} (hdem : IsDemand μ)
    (hy : remark6Game.IsEquilibriumLoad μ y) (h1 : ∀ r : Fin 3, remark6Game.cost r (y r) = 1) :
    μ ∈ remark6Game.costOrderRegion allEquivRel := by
  have hres (r : Fin 3) : remark6Game.eqResourceCost μ r = 1 :=
    (remark6Game.eqResourceCost_eq_of_isEquilibriumLoad hy r).trans (h1 r)
  have hcost (h : Fin 2) : remark6Game.eqCost μ h = 1 := by
    obtain ⟨r, _, _⟩ := isSingletonGame_remark6Game
      |>.exists_mem_singletonResources_eqResourceCost_eq_eqCost μ h; linarith [hres r]
  exact (remark6Game.mem_costOrderRegion_iff allEquivRel μ).mpr
    ⟨hdem, fun h h' ↦ by simp [hcost, allEquivRel]⟩

theorem two_zero_mem_costOrderRegion_remark6Game :
    (![2, 0] : Fin 2 → ℝ) ∈ remark6Game.costOrderRegion allEquivRel :=
  remark6Game_mem_region_of_eqLoad ((isDemand_def _).mpr fun h ↦ by fin_cases h <;> norm_num)
    isEquilibriumLoad_remark6Game_two_zero (fun r ↦ by fin_cases r <;> simp)

theorem zero_two_mem_costOrderRegion_remark6Game :
    (![0, 2] : Fin 2 → ℝ) ∈ remark6Game.costOrderRegion allEquivRel :=
  remark6Game_mem_region_of_eqLoad ((isDemand_def _).mpr fun h ↦ by fin_cases h <;> norm_num)
    isEquilibriumLoad_remark6Game_zero_two (fun r ↦ by fin_cases r <;> simp)

private theorem remark6Game_eqLoad_aux {μ y : _}
    (hmem : μ ∈ remark6Game.costOrderRegion allEquivRel)
    (hy : remark6Game.IsEquilibriumLoad μ y) :
    remark6Game.eqLoad μ 1 = y 1 ∧
      remark6Game.eqLoad μ 0 + remark6Game.eqLoad μ 1 + remark6Game.eqLoad μ 2 = μ 0 + μ 1 ∧
      (μ 1 = 0 → remark6Game.eqLoad μ 2 = 0) ∧ (μ 0 = 0 → remark6Game.eqLoad μ 0 = 0) := by
  have hx := remark6Game.isEquilibriumLoad_eqLoad
    ((remark6Game.mem_costOrderRegion_iff allEquivRel μ).mp hmem).1
  have hsum := remark6Game.sum_costClassResources_eq_sum_demand isSingletonGame_remark6Game
    isWeakOrder_allEquivRel isCostClass_univ_allEquivRel hmem hx
  rw [costClassResources_remark6Game, Fin.sum_univ_three, Fin.sum_univ_two] at hsum
  obtain ⟨f, hf, hfl⟩ := (remark6Game.isEquilibriumLoad_def _ _).mp hx
  refine ⟨by simpa using remark6Game.cost_eq_of_isEquilibriumLoad hx hy 1,
    hsum, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hfl, isSingletonGame_remark6Game.flowLoad_eq_sum_singleton hf.isFeasibleFlow 2,
      Fin.sum_univ_two, hf.isFeasibleFlow.eq_zero_of_not_mem (by simp),
      hf.isFeasibleFlow.eq_zero_of_demand_zero h {2}, add_zero]
  · rw [← hfl, isSingletonGame_remark6Game.flowLoad_eq_sum_singleton hf.isFeasibleFlow 0,
      Fin.sum_univ_two, hf.isFeasibleFlow.eq_zero_of_demand_zero h {0},
      hf.isFeasibleFlow.eq_zero_of_not_mem (by simp), add_zero]

theorem eqLoad_remark6Game_two_zero : remark6Game.eqLoad ![2, 0] = ![1, 1, 0] := by
  obtain ⟨hx1, hsum, hx2, _⟩ := remark6Game_eqLoad_aux
    two_zero_mem_costOrderRegion_remark6Game isEquilibriumLoad_remark6Game_two_zero
  have h2 := hx2 rfl
  ext r; fin_cases r <;> [ (dsimp at hsum hx1 h2 ⊢; linarith); exact hx1; exact h2 ]

theorem eqLoad_remark6Game_zero_two : remark6Game.eqLoad ![0, 2] = ![0, 1, 1] := by
  obtain ⟨hx1, hsum, _, hx0⟩ := remark6Game_eqLoad_aux
    zero_two_mem_costOrderRegion_remark6Game isEquilibriumLoad_remark6Game_zero_two
  have h0 := hx0 rfl
  ext r; fin_cases r <;> [ exact h0; exact hx1; (dsimp at hsum h0 hx1 ⊢; linarith) ]

/-- Remark 16: In `remark6Game`, the equilibrium loads on `costClassResources` are not comonotonic
on `remark6Game.costOrderRegion allEquivRel`, because between `μ = ![2, 0]` and `μ' = ![0, 2]` the
load on resource `0` decreases from `1` to `0` while the load on resource `2` increases from `0` to
`1`. -/
theorem not_isComonotonic_remark6Game :
    ¬ IsComonotonic
      (fun (r : {r : Fin 3 // r ∈ remark6Game.costClassResources allEquivRel Finset.univ})
        (μ : remark6Game.costOrderRegion allEquivRel) ↦ remark6Game.eqLoad μ.1 r.1) := by
  rw [isComonotonic_def]; intro hcom
  have hprod := hcom ⟨0, by simp⟩ ⟨2, by simp⟩ ⟨![2, 0], two_zero_mem_costOrderRegion_remark6Game⟩
    ⟨![0, 2], zero_two_mem_costOrderRegion_remark6Game⟩
  dsimp at hprod; rw [eqLoad_remark6Game_two_zero, eqLoad_remark6Game_zero_two] at hprod
  norm_num at hprod

/-! ### Theorem 12(c) Counterexample to the Unguarded Reverse Inclusion -/

/-- Counterexample game for the unguarded reverse inclusion of Theorem 12(c): 2 resources with
strictly increasing costs `c_0(x) = x + 1`, `c_1(x) = x + 2` and 2 commodities with
`S^0 = {{0}, {1}}`, `S^1 = {{1}}`. -/
def thm6CounterexampleGame : CongestionGame (Fin 2) (Fin 2) where
  cost r x := match r with | 0 => x + 1 | 1 => x + 2
  cost_continuousOn r := by fin_cases r <;> dsimp <;> fun_prop
  cost_monotoneOn r := by fin_cases r <;> (intro x _ y _ hxy; dsimp; linarith)
  cost_nonneg r _ hx := by fin_cases r <;> (dsimp; linarith)
  strategies h := match h with | 0 => {{0}, {1}} | 1 => {{1}}
  strategies_nonempty h := by
    fin_cases h <;> [exact Finset.insert_nonempty _ _; exact Finset.singleton_nonempty _]
  strategy_nonempty h s hs := by fin_cases h <;> (dsimp at hs; fin_cases hs <;> simp)

@[simp] theorem thm6CounterexampleGame_cost (r : Fin 2) (x : ℝ) :
    thm6CounterexampleGame.cost r x = match r with | 0 => x + 1 | 1 => x + 2 := by rfl

@[simp] theorem thm6CounterexampleGame_strategies (h : Fin 2) :
    thm6CounterexampleGame.strategies h = match h with | 0 => {{0}, {1}} | 1 => {{1}} := by rfl

theorem thm6CounterexampleGame_cost_strictMonoOn (r : Fin 2) :
    StrictMonoOn (thm6CounterexampleGame.cost r) (Set.Ici 0) := by
  fin_cases r <;> (intro x _ y _ hxy; simp [hxy])

theorem isSingletonGame_thm6CounterexampleGame : thm6CounterexampleGame.IsSingletonGame := by
  rw [isSingletonGame_def]; intro h s hs
  fin_cases h <;> (rw [thm6CounterexampleGame_strategies] at hs; fin_cases hs <;> rfl)

@[simp] theorem costClassResources_thm6CounterexampleGame :
    thm6CounterexampleGame.costClassResources allEquivRel Finset.univ = Finset.univ := by
  ext r; rw [isSingletonGame_thm6CounterexampleGame.mem_costClassResources_allEquivRel_univ_iff]
  simp only [Finset.mem_univ, iff_true]; fin_cases r <;> exact ⟨0, by simp⟩

theorem costClassResources_thm6CounterexampleGame_nonempty :
    (thm6CounterexampleGame.costClassResources allEquivRel Finset.univ).Nonempty := by simp

theorem isEquilibriumLoad_thm6CounterexampleGame_one_zero :
    thm6CounterexampleGame.IsEquilibriumLoad ![1, 0] ![1, 0] := by
  refine isSingletonGame_thm6CounterexampleGame.isEquilibriumLoad_of_table
    (fun h r ↦ if h = 0 ∧ r = 0 then 1 else 0) (fun h r ↦ by split_ifs <;> norm_num)
    (fun h r hs ↦ by split_ifs with hif; · rcases hif with ⟨rfl, rfl⟩; simp at hs
                     · rfl)
    (fun h ↦ by fin_cases h <;> (rw [Fin.sum_univ_two]; norm_num))
    (fun r ↦ by fin_cases r <;> (rw [Fin.sum_univ_two]; norm_num))
    (fun _ r _ r' _ ↦ by fin_cases r <;> fin_cases r' <;> norm_num)

theorem one_zero_mem_costOrderRegion_thm6CounterexampleGame :
    (![1, 0] : Fin 2 → ℝ) ∈ thm6CounterexampleGame.costOrderRegion allEquivRel := by
  have hres (r : Fin 2) : thm6CounterexampleGame.eqResourceCost ![1, 0] r = 2 := by
    rw [thm6CounterexampleGame.eqResourceCost_eq_of_isEquilibriumLoad
      isEquilibriumLoad_thm6CounterexampleGame_one_zero]; fin_cases r <;> norm_num
  have hcost (h : Fin 2) : thm6CounterexampleGame.eqCost ![1, 0] h = 2 := by
    obtain ⟨r, _, _⟩ := isSingletonGame_thm6CounterexampleGame
      |>.exists_mem_singletonResources_eqResourceCost_eq_eqCost ![1, 0] h; linarith [hres r]
  exact (thm6CounterexampleGame.mem_costOrderRegion_iff allEquivRel ![1, 0]).mpr
    ⟨(isDemand_def _).mpr fun h ↦ by fin_cases h <;> norm_num,
      fun h h' ↦ by simp [hcost, allEquivRel]⟩

/-- In `thm6CounterexampleGame`, the active regime is identically `0 ↦ {0, 1}, 1 ↦ {1}` across
the entire region `thm6CounterexampleGame.costOrderRegion allEquivRel`. -/
theorem activeRegime_eq_on_costOrderRegion_thm6CounterexampleGame {μ : Fin 2 → ℝ}
    (hμ : μ ∈ thm6CounterexampleGame.costOrderRegion allEquivRel) :
    thm6CounterexampleGame.activeRegime μ = fun h ↦ match h with | 0 => {0, 1} | 1 => {1} := by
  have hsing := isSingletonGame_thm6CounterexampleGame
  have hR1 (r : Fin 2) : r ∈ thm6CounterexampleGame.singletonResources 1 ↔ r = 1 := by
    simp [← hsing.singleton_mem_strategies_iff]
  have hR0 (r : Fin 2) : r ∈ thm6CounterexampleGame.singletonResources 0 := by
    rw [← hsing.singleton_mem_strategies_iff, thm6CounterexampleGame_strategies]
    fin_cases r <;> simp
  have heq_cost1 : thm6CounterexampleGame.eqCost μ 1 = thm6CounterexampleGame.eqResourceCost μ 1 :=
    by obtain ⟨r, hr, heq⟩ := hsing.exists_mem_singletonResources_eqResourceCost_eq_eqCost μ 1
       rw [(hR1 r).mp hr] at heq; exact heq.symm
  have heq01 : thm6CounterexampleGame.eqCost μ 0 = thm6CounterexampleGame.eqCost μ 1 :=
    (eqCost_eq_iff_relEquiv_of_mem_costOrderRegion hμ 0 1).mpr
      ((relEquiv_def _ _ _).mpr ⟨trivial, trivial⟩)
  have hres0_eq :
      thm6CounterexampleGame.eqResourceCost μ 0 = thm6CounterexampleGame.eqCost μ 0 := by
    apply le_antisymm _ (hsing.eqCost_le_eqResourceCost μ (hR0 0))
    obtain ⟨f, hf, hfl⟩ := (thm6CounterexampleGame.isEquilibriumLoad_def _ _).mp
      (thm6CounterexampleGame.isEquilibriumLoad_eqLoad
        ((thm6CounterexampleGame.mem_costOrderRegion_iff allEquivRel μ).mp hμ).1)
    rcases eq_or_lt_of_le (hf.isFeasibleFlow.nonneg 0 {0}) with hzero | hpos
    · have hx0 : thm6CounterexampleGame.eqLoad μ 0 = 0 := by
        rw [← hfl, hsing.flowLoad_eq_sum_singleton hf.isFeasibleFlow 0, Fin.sum_univ_two, ← hzero,
          hf.isFeasibleFlow.eq_zero_of_not_mem (by simp), add_zero]
      have hx1_nn := thm6CounterexampleGame.eqLoad_nonneg μ 1
      rw [thm6CounterexampleGame.eqResourceCost_def, hx0, heq01, heq_cost1,
        thm6CounterexampleGame.eqResourceCost_def]; simp; linarith
    · linarith [((hsing.mem_activeResources_iff μ 0 0).mp
        (hsing.mem_activeResources_of_flow_pos hf hpos).1).2, heq01, heq_cost1]
  ext h r; rw [thm6CounterexampleGame.activeRegime_apply, hsing.mem_activeResources_iff]
  fin_cases h <;> [ fin_cases r <;> simp [hR0, hres0_eq, heq01, heq_cost1];
    fin_cases r <;> simp [hR1, heq_cost1] ]

/-- Despite `∑ h, (![1, 0] : Fin 2 → ℝ) h = 1` being a break point of `G_C`, `![1, 0]` is not a
sub-region boundary point inside `thm6CounterexampleGame.costOrderRegion allEquivRel`. -/
theorem not_isSubregionBoundaryPoint_thm6CounterexampleGame :
    ¬ thm6CounterexampleGame.IsSubregionBoundaryPoint allEquivRel ![1, 0] := by
  rw [isSubregionBoundaryPoint_def]
  rintro ⟨hμ₀, hbd⟩; obtain ⟨μ', hμ', _, hne⟩ := hbd 1 one_pos
  exact hne ((activeRegime_eq_on_costOrderRegion_thm6CounterexampleGame hμ').trans
    (activeRegime_eq_on_costOrderRegion_thm6CounterexampleGame hμ₀).symm)

/-- In `thm6CounterexampleGame`, the aggregate demand `∑ h, (![1, 0] : Fin 2 → ℝ) h = 1` is a
break point of the restricted single-commodity game `G_C`. -/
theorem isSingleBreakPoint_thm6CounterexampleGame :
    IsSingleBreakPoint (thm6CounterexampleGame.costClassGame allEquivRel Finset.univ
        costClassResources_thm6CounterexampleGame_nonempty)
      (∑ h : Fin 2, (![1, 0] : Fin 2 → ℝ) h) := by
  let G_C := thm6CounterexampleGame.costClassGame allEquivRel Finset.univ
    costClassResources_thm6CounterexampleGame_nonempty
  have hfull := thm6CounterexampleGame.isFullSingletonSingleGame_costClassGame allEquivRel
    Finset.univ costClassResources_thm6CounterexampleGame_nonempty
  have hsum1 : (∑ h : Fin 2, (![1, 0] : Fin 2 → ℝ) h) = 1 := by rw [Fin.sum_univ_two]; norm_num
  rw [hsum1]; refine isSingleBreakPoint_of_left (a := 1 / 2) (by norm_num) (by norm_num)
    fun m hm_ge hm_lt1 ↦ ?_; have hm_pos : 0 < m := by linarith
  have hy1 : G_C.IsEquilibriumLoad (fun _ ↦ 1) (fun r ↦ (![1, 0] : Fin 2 → ℝ) r.1) := by
    have hcd : costClassDemand Finset.univ (![1, 0] : Fin 2 → ℝ) = fun _ ↦ 1 := by
      ext ⟨⟩; simp [hsum1]
    rw [← hcd]; exact thm6CounterexampleGame.isEquilibriumLoad_costClassGame
      isSingletonGame_thm6CounterexampleGame isWeakOrder_allEquivRel isCostClass_univ_allEquivRel
      one_zero_mem_costOrderRegion_thm6CounterexampleGame _
      isEquilibriumLoad_thm6CounterexampleGame_one_zero
  have hym : G_C.IsEquilibriumLoad (fun _ ↦ m) (fun r ↦ (![m, 0] : Fin 2 → ℝ) r.1) := by
    rw [hfull.isEquilibriumLoad_iff]
    refine ⟨fun ⟨r, _⟩ ↦ by fin_cases r <;> simp [hm_pos.le], ?_, ?_⟩
    · change ∑ r ∈ (thm6CounterexampleGame.costClassResources allEquivRel Finset.univ).attach,
        (![m, 0] : Fin 2 → ℝ) r.1 = m
      rw [Finset.sum_attach _ (![m, 0] : Fin 2 → ℝ), costClassResources_thm6CounterexampleGame,
        Fin.sum_univ_two]; norm_num
    · rintro ⟨r, _⟩ hpos ⟨r', _⟩; fin_cases r <;>
        [fin_cases r' <;> [rfl; (simp; linarith)]; (dsimp at hpos; linarith)]
  let R_C := thm6CounterexampleGame.costClassResources allEquivRel Finset.univ
  let r₀ : {r // r ∈ R_C} := ⟨0, by simp [R_C]⟩; let r₁ : {r // r ∈ R_C} := ⟨1, by simp [R_C]⟩
  have h1_mem : r₁ ∈ G_C.activeResources (fun _ ↦ 1) () := by
    rw [hfull.mem_activeResources_iff_of_isEquilibriumLoad hy1 (r₀ := r₀) (by simp [r₀])]
    simp [r₀, r₁]; norm_num
  have h1_not_mem : r₁ ∉ G_C.activeResources (fun _ ↦ m) () := by
    rw [hfull.mem_activeResources_iff_of_isEquilibriumLoad hym (r₀ := r₀)
      (by simp [r₀, hm_pos])]; simp [r₀, r₁]; linarith
  exact fun heq ↦ h1_not_mem (heq ▸ h1_mem)

/-! ### Example 11: Affine Singleton Congestion Game and Break Points -/

/-- Example 11: Singleton congestion game with 3 resources (`c_0(x) = x + 1`, `c_1(x) = x`,
`c_2(x) = x + 2`) and 2 commodities (`R^0 = {0, 1}`, `R^1 = {1, 2}`). -/
def example1Game : CongestionGame (Fin 3) (Fin 2) where
  cost r x := match r with | 0 => x + 1 | 1 => x | 2 => x + 2
  cost_continuousOn r := by fin_cases r <;> dsimp <;> fun_prop
  cost_monotoneOn r := by fin_cases r <;> (intro x _ y _ hxy; dsimp; linarith)
  cost_nonneg r _ hx := by fin_cases r <;> (dsimp; linarith)
  strategies h := match h with | 0 => {{0}, {1}} | 1 => {{1}, {2}}
  strategies_nonempty h := by fin_cases h <;> exact Finset.insert_nonempty _ _
  strategy_nonempty h s hs := by fin_cases h <;> (dsimp at hs; fin_cases hs <;> simp)

/-- The single-commodity full-singleton game of Example 11 on `{0, 1, 2}` corresponding to the
cost class `C = {0, 1}`. -/
def example1SingleGame : CongestionGame (Fin 3) Unit :=
  { cost := example1Game.cost, cost_continuousOn := example1Game.cost_continuousOn,
    cost_monotoneOn := example1Game.cost_monotoneOn, cost_nonneg := example1Game.cost_nonneg,
    strategies := fun _ ↦ Finset.univ.image (fun r ↦ {r}),
    strategies_nonempty := fun _ ↦ ⟨{0}, by simp⟩,
    strategy_nonempty := fun _ _ hs ↦ let ⟨_, _, h⟩ := Finset.mem_image.mp hs; h ▸ by simp }

@[simp] theorem example1SingleGame_cost (r : Fin 3) (x : ℝ) :
    example1SingleGame.cost r x = match r with | 0 => x + 1 | 1 => x | 2 => x + 2 := by rfl

theorem isFullSingletonSingleGame_example1SingleGame :
    example1SingleGame.IsFullSingletonSingleGame := (isFullSingletonSingleGame_def _).mpr rfl

private theorem fullSingle_eqCost_of_min {R₀ : Type*} [Fintype R₀] [DecidableEq R₀]
    {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame) {m : ℝ} {y : R₀ → ℝ}
    (hy : G₀.IsEquilibriumLoad (fun _ ↦ m) y) {r₀ : R₀}
    (hmin : ∀ r, G₀.cost r₀ (y r₀) ≤ G₀.cost r (y r)) :
    G₀.eqCost (fun _ ↦ m) () = G₀.cost r₀ (y r₀) := by
  have h := (hG₀.mem_activeResources_iff_of_min hy hmin r₀).mpr rfl
  rw [hG₀.mem_activeResources_iff] at h; rw [← h, G₀.eqResourceCost_eq_of_isEquilibriumLoad hy r₀]

private theorem fullSingle3_min1 {G₀ : CongestionGame (Fin 3) Unit}
    (hG₀ : G₀.IsFullSingletonSingleGame) {m y₀ y₁ y₂ : ℝ}
    (h0 : 0 ≤ y₀) (h1 : 0 ≤ y₁) (h2 : 0 ≤ y₂) (hs : y₀ + y₁ + y₂ = m)
    (hc0 : 0 < y₀ → G₀.cost 0 y₀ = G₀.cost 1 y₁)
    (hc2 : 0 < y₂ → G₀.cost 2 y₂ = G₀.cost 1 y₁)
    (h01 : G₀.cost 1 y₁ ≤ G₀.cost 0 y₀) (h12 : G₀.cost 1 y₁ ≤ G₀.cost 2 y₂) :
    G₀.IsEquilibriumLoad (fun _ ↦ m) ![y₀, y₁, y₂] ∧
      ∀ r, G₀.cost 1 ((![y₀, y₁, y₂] : Fin 3 → ℝ) 1) ≤
        G₀.cost r ((![y₀, y₁, y₂] : Fin 3 → ℝ) r) := by
  have hmin : ∀ r, G₀.cost 1 y₁ ≤ G₀.cost r ((![y₀, y₁, y₂] : Fin 3 → ℝ) r) := fun r ↦ by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
      [exact h01; exact le_rfl; exact h12]
  refine ⟨?_, hmin⟩; rw [hG₀.isEquilibriumLoad_iff]
  refine ⟨fun r ↦ by rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> assumption,
    by rw [Fin.sum_univ_three]; exact hs, fun r hpos r' ↦ ?_⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    [exact (hc0 hpos).le.trans (hmin r'); exact hmin r'; exact (hc2 hpos).le.trans (hmin r')]

private theorem fullSingle3_eq_one {G₀ : CongestionGame (Fin 3) Unit}
    (hG₀ : G₀.IsFullSingletonSingleGame) {m y₁ : ℝ} (h1 : 0 ≤ y₁) (hs : y₁ = m)
    (h01 : G₀.cost 1 y₁ < G₀.cost 0 0) (h12 : G₀.cost 1 y₁ < G₀.cost 2 0) :
    G₀.activeResources (fun _ ↦ m) () = {1} ∧ G₀.eqCost (fun _ ↦ m) () = G₀.cost 1 y₁ := by
  obtain ⟨hy, hmin⟩ := fullSingle3_min1 hG₀ (m := m) le_rfl h1 le_rfl (by linarith)
    (fun h ↦ False.elim (lt_irrefl 0 h)) (fun h ↦ False.elim (lt_irrefl 0 h)) h01.le h12.le
  refine ⟨?_, fullSingle_eqCost_of_min hG₀ hy hmin⟩
  ext r; rw [hG₀.mem_activeResources_iff_of_min hy hmin]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp [h01.ne', h12.ne']

private theorem fullSingle3_eq_pair {G₀ : CongestionGame (Fin 3) Unit}
    (hG₀ : G₀.IsFullSingletonSingleGame) {m y₀ y₁ : ℝ} (h0 : 0 ≤ y₀) (h1 : 0 ≤ y₁)
    (hs : y₀ + y₁ = m) (h01 : G₀.cost 0 y₀ = G₀.cost 1 y₁) (h12 : G₀.cost 1 y₁ < G₀.cost 2 0) :
    G₀.activeResources (fun _ ↦ m) () = {0, 1} ∧ G₀.eqCost (fun _ ↦ m) () = G₀.cost 1 y₁ := by
  obtain ⟨hy, hmin⟩ := fullSingle3_min1 hG₀ (m := m) h0 h1 le_rfl (by linarith) (fun _ ↦ h01)
    (fun h ↦ False.elim (lt_irrefl 0 h)) h01.symm.le h12.le
  refine ⟨?_, fullSingle_eqCost_of_min hG₀ hy hmin⟩
  ext r; rw [hG₀.mem_activeResources_iff_of_min hy hmin]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp [h01, h12.ne']

private theorem fullSingle3_eq_univ {G₀ : CongestionGame (Fin 3) Unit}
    (hG₀ : G₀.IsFullSingletonSingleGame) {m v y₀ y₁ y₂ : ℝ} (h0 : 0 ≤ y₀) (h1 : 0 ≤ y₁)
    (h2 : 0 ≤ y₂) (hs : y₀ + y₁ + y₂ = m) (hc0 : G₀.cost 0 y₀ = v) (hc1 : G₀.cost 1 y₁ = v)
    (hc2 : G₀.cost 2 y₂ = v) :
    G₀.activeResources (fun _ ↦ m) () = {0, 1, 2} ∧ G₀.eqCost (fun _ ↦ m) () = v := by
  obtain ⟨hy, hmin⟩ := fullSingle3_min1 hG₀ (m := m) h0 h1 h2 hs (fun _ ↦ hc0.trans hc1.symm)
    (fun _ ↦ hc2.trans hc1.symm) (by rw [hc1, hc0]) (by rw [hc1, hc2])
  refine ⟨?_, (fullSingle_eqCost_of_min hG₀ hy hmin).trans hc1⟩
  ext r; rw [hG₀.mem_activeResources_iff_of_min hy hmin]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp [hc0, hc1, hc2]

private theorem example1SingleGame_lt_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    example1SingleGame.activeResources (fun _ ↦ m) () = {1} ∧
      example1SingleGame.eqCost (fun _ ↦ m) () = m :=
  fullSingle3_eq_one isFullSingletonSingleGame_example1SingleGame hm₀ rfl
    (by simp; linarith) (by simp; linarith)

private theorem example1SingleGame_Ico {m : ℝ} (hm₁ : 1 ≤ m) (hm₃ : m < 3) :
    example1SingleGame.activeResources (fun _ ↦ m) () = {0, 1} ∧
      example1SingleGame.eqCost (fun _ ↦ m) () = (1 + m) / 2 := by
  have h := fullSingle3_eq_pair isFullSingletonSingleGame_example1SingleGame
    (y₀ := (m - 1) / 2) (y₁ := (m + 1) / 2) (by linarith) (by linarith) (by ring)
    (by simp only [example1SingleGame_cost]; ring)
    (by simp only [example1SingleGame_cost]; linarith)
  exact ⟨h.1, h.2.trans (by simp only [example1SingleGame_cost]; ring)⟩

private theorem example1SingleGame_three_le {m : ℝ} (hm₃ : 3 ≤ m) :
    example1SingleGame.activeResources (fun _ ↦ m) () = {0, 1, 2} ∧
      example1SingleGame.eqCost (fun _ ↦ m) () = 1 + m / 3 :=
  fullSingle3_eq_univ isFullSingletonSingleGame_example1SingleGame (y₀ := m / 3)
    (y₁ := m / 3 + 1) (y₂ := m / 3 - 1) (by linarith) (by linarith) (by linarith) (by ring)
    (by simp; ring) (by simp; ring) (by simp; ring)

theorem activeResources_example1SingleGame_of_lt_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    example1SingleGame.activeResources (fun _ ↦ m) () = {1} := (example1SingleGame_lt_one hm₀ hm₁).1

theorem activeResources_example1SingleGame_of_Ico {m : ℝ} (hm₁ : 1 ≤ m) (hm₃ : m < 3) :
    example1SingleGame.activeResources (fun _ ↦ m) () = {0, 1} := (example1SingleGame_Ico hm₁ hm₃).1

theorem activeResources_example1SingleGame_of_three_le {m : ℝ} (hm₃ : 3 ≤ m) :
    example1SingleGame.activeResources (fun _ ↦ m) () = {0, 1, 2} :=
  (example1SingleGame_three_le hm₃).1

theorem isSingleBreakPoint_example1SingleGame_one : IsSingleBreakPoint example1SingleGame 1 :=
  isSingleBreakPoint_of_left le_rfl zero_lt_one fun m hm₀ hm₁ ↦ by
    rw [activeResources_example1SingleGame_of_lt_one hm₀ hm₁,
      activeResources_example1SingleGame_of_Ico le_rfl (by norm_num)]; decide

theorem isSingleBreakPoint_example1SingleGame_three : IsSingleBreakPoint example1SingleGame 3 :=
  isSingleBreakPoint_of_left zero_le_one (by norm_num) fun m hm₁ hm₃ ↦ by
    rw [activeResources_example1SingleGame_of_Ico hm₁ hm₃,
      activeResources_example1SingleGame_of_three_le le_rfl]; decide

@[simp] theorem example1Game_cost (r : Fin 3) (x : ℝ) :
    example1Game.cost r x = match r with | 0 => x + 1 | 1 => x | 2 => x + 2 := by rfl

@[simp] theorem example1Game_strategies (h : Fin 2) :
    example1Game.strategies h = match h with | 0 => {{0}, {1}} | 1 => {{1}, {2}} := by rfl

theorem isSingletonGame_example1Game : example1Game.IsSingletonGame := by
  rw [isSingletonGame_def]; intro h s hs
  fin_cases h <;> (rw [example1Game_strategies] at hs; fin_cases hs <;> rfl)

theorem example1Game_cost_strictMonoOn (r : Fin 3) :
    StrictMonoOn (example1Game.cost r) (Set.Ici 0) := by
  fin_cases r <;> (intro x _ y _ hxy; simp [hxy])

@[simp] theorem costClassResources_example1Game_allEquivRel :
    example1Game.costClassResources allEquivRel Finset.univ = Finset.univ :=
  twoComm3Res_costClassResources_allEquivRel example1Game isSingletonGame_example1Game rfl rfl

@[simp] theorem costClassResources_example1Game_greenRel_zero :
    example1Game.costClassResources greenRel {0} = {0} :=
  twoComm3Res_costClassResources_greenRel_zero example1Game isSingletonGame_example1Game rfl rfl

@[simp] theorem costClassResources_example1Game_greenRel_one :
    example1Game.costClassResources greenRel {1} = {1, 2} :=
  twoComm3Res_costClassResources_greenRel_one example1Game isSingletonGame_example1Game rfl

@[simp] theorem costClassResources_example1Game_orangeRel_zero :
    example1Game.costClassResources orangeRel {0} = {0, 1} := by
  ext r; rw [example1Game.mem_costClassResources_iff]; simp only [Finset.mem_singleton,
    exists_eq_left, forall_eq, relStrict_orangeRel_iff,
    twoComm3Res_singletonResources_zero example1Game isSingletonGame_example1Game rfl]
  fin_cases r <;> simp

@[simp] theorem costClassResources_example1Game_orangeRel_one :
    example1Game.costClassResources orangeRel {1} = {2} := by
  ext r; rw [example1Game.mem_costClassResources_iff]; simp only [Finset.mem_singleton,
    exists_eq_left, forall_eq, relStrict_orangeRel_iff, true_and,
    twoComm3Res_singletonResources_zero example1Game isSingletonGame_example1Game rfl,
    twoComm3Res_singletonResources_one example1Game isSingletonGame_example1Game rfl]
  fin_cases r <;> simp

theorem eqCost_example1SingleGame_of_lt_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    example1SingleGame.eqCost (fun _ ↦ m) () = m := (example1SingleGame_lt_one hm₀ hm₁).2

theorem eqCost_example1SingleGame_of_Ico {m : ℝ} (hm₁ : 1 ≤ m) (hm₃ : m < 3) :
    example1SingleGame.eqCost (fun _ ↦ m) () = (1 + m) / 2 := (example1SingleGame_Ico hm₁ hm₃).2

theorem eqCost_example1SingleGame_of_three_le {m : ℝ} (hm₃ : 3 ≤ m) :
    example1SingleGame.eqCost (fun _ ↦ m) () = 1 + m / 3 := (example1SingleGame_three_le hm₃).2

private theorem example1Game_isEquilibriumLoad_green_two_le {μ : Fin 2 → ℝ} (hμ : IsDemand μ)
    (h2 : 2 ≤ μ 1) (hlt : 2 * μ 0 < μ 1) :
    example1Game.IsEquilibriumLoad μ ![μ 0, (μ 1 + 2) / 2, (μ 1 - 2) / 2] := by
  simpa using twoComm3Res_isEquilibriumLoad example1Game isSingletonGame_example1Game rfl rfl
    (μ 0) 0 ((μ 1 + 2) / 2) ((μ 1 - 2) / 2) (hμ.nonneg 0) le_rfl (by linarith) (by linarith)
    (add_zero _) (by ring) (fun _ ↦ by simp; linarith) (fun h ↦ False.elim (lt_irrefl 0 h))
    (fun _ ↦ by simp; linarith) (fun _ ↦ by simp; linarith)

private theorem example1Game_green_lt_two_res {μ : Fin 2 → ℝ} (hdem : IsDemand μ)
    (h2 : μ 1 < 2) (hlt : μ 0 + 1 < μ 1) :
    example1Game.eqCost μ 0 = μ 0 + 1 ∧ example1Game.eqCost μ 1 = μ 1 ∧
      example1Game.activeResources μ 0 = {0} ∧ example1Game.activeResources μ 1 = {1} :=
  twoComm3Res_green_res_one example1Game isSingletonGame_example1Game rfl rfl (by
    simpa using twoComm3Res_isEquilibriumLoad example1Game isSingletonGame_example1Game rfl rfl
      (μ 0) 0 (μ 1) 0 (hdem.nonneg 0) le_rfl (hdem.nonneg 1) le_rfl (add_zero _) (add_zero _)
      (fun _ ↦ by simp; linarith) (fun h ↦ False.elim (lt_irrefl 0 h))
      (fun _ ↦ by simp; linarith) (fun h ↦ False.elim (lt_irrefl 0 h)))
    (by simp; linarith) (by simp; linarith)

private theorem example1Game_green_two_le_res {μ : Fin 2 → ℝ} (hdem : IsDemand μ)
    (h2 : 2 ≤ μ 1) (hlt : 2 * μ 0 < μ 1) :
    example1Game.eqCost μ 0 = μ 0 + 1 ∧ example1Game.eqCost μ 1 = (μ 1 + 2) / 2 ∧
      example1Game.activeResources μ 0 = {0} ∧ example1Game.activeResources μ 1 = {1, 2} :=
  twoComm3Res_green_res_pair example1Game isSingletonGame_example1Game rfl rfl
    (example1Game_isEquilibriumLoad_green_two_le hdem h2 hlt) (by simp; linarith) (by simp; ring)

/-- Explicit characterization of the green region `eqCost μ 0 < eqCost μ 1` in Example 11. -/
theorem mem_costOrderRegion_greenRel_example1Game_iff (μ : Fin 2 → ℝ) :
    μ ∈ example1Game.costOrderRegion greenRel ↔
      IsDemand μ ∧ ((μ 0 + 1 < μ 1 ∧ μ 1 < 2) ∨ (2 ≤ μ 1 ∧ 2 * μ 0 < μ 1)) := by
  rw [mem_costOrderRegion_greenRel_fin2_iff]; constructor
  · rintro ⟨hdem, hlt⟩; refine ⟨hdem, ?_⟩
    obtain ⟨hx0, hx12, hc0, hc1_eq, h12, h21⟩ := twoComm3Res_green_setup example1Game
      isSingletonGame_example1Game rfl rfl
      ((mem_costOrderRegion_greenRel_fin2_iff example1Game μ).mpr ⟨hdem, hlt⟩)
    simp only [example1Game_cost] at hc0 hc1_eq h12 h21; rcases lt_or_ge (μ 1) 2 with h2 | h2
    · left; have hx2 : example1Game.eqLoad μ 2 = 0 := by
        by_contra hne
        have := h21 (lt_of_le_of_ne (example1Game.eqLoad_nonneg μ 2) (Ne.symm hne))
        linarith [example1Game.eqLoad_nonneg μ 2]
      rw [hc1_eq, show example1Game.eqLoad μ 1 = μ 1 by linarith, hx2, zero_add,
        min_eq_left h2.le] at hlt; exact ⟨by linarith, h2⟩
    · right; have hc1 : example1Game.eqCost μ 1 = (μ 1 + 2) / 2 := by
        rcases eq_or_lt_of_le (example1Game.eqLoad_nonneg μ 2) with hzero | hpos
        · have hle := h12 (by linarith); rw [← hzero, zero_add] at hle
          rw [hc1_eq, min_eq_left (by linarith)]; linarith
        · have hle21 := h21 hpos; have hle12 := h12 (by linarith)
          rw [hc1_eq, min_eq_left hle12]; linarith
      exact ⟨h2, by linarith⟩
  · rintro ⟨hdem, ⟨hlt, h2⟩ | ⟨h2, hlt⟩⟩
    · obtain ⟨hc0, hc1, _⟩ := example1Game_green_lt_two_res hdem h2 hlt; exact ⟨hdem, by linarith⟩
    · obtain ⟨hc0, hc1, _⟩ := example1Game_green_two_le_res hdem h2 hlt; exact ⟨hdem, by linarith⟩

/-- Explicit characterization of the orange region `eqCost μ 1 < eqCost μ 0` in Example 11. -/
theorem mem_costOrderRegion_orangeRel_example1Game_iff (μ : Fin 2 → ℝ) :
    μ ∈ example1Game.costOrderRegion orangeRel ↔ IsDemand μ ∧ 3 < μ 0 ∧ 2 * μ 1 < μ 0 - 3 := by
  rw [mem_costOrderRegion_orangeRel_fin2_iff]; constructor
  · rintro ⟨hdem, hlt⟩; refine ⟨hdem, ?_⟩
    have hx := example1Game.isEquilibriumLoad_eqLoad hdem
    have hmem := (mem_costOrderRegion_orangeRel_fin2_iff example1Game μ).mpr ⟨hdem, hlt⟩
    have hx2 : example1Game.eqLoad μ 2 = μ 1 := by
      simpa using example1Game.sum_costClassResources_eq_sum_demand isSingletonGame_example1Game
        isWeakOrder_orangeRel (isCostClass_orangeRel_singleton 1) hmem hx
    have hx01 : example1Game.eqLoad μ 0 + example1Game.eqLoad μ 1 = μ 0 := by
      simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using
        example1Game.sum_costClassResources_eq_sum_demand isSingletonGame_example1Game
          isWeakOrder_orangeRel (isCostClass_orangeRel_singleton 0) hmem hx
    have hres := example1Game.eqResourceCost_eq_of_isEquilibriumLoad hx
    have hc0m : example1Game.eqCost μ 0 =
        min (example1Game.eqLoad μ 0 + 1) (example1Game.eqLoad μ 1) := by
      rw [twoComm3Res_eqCost_pair example1Game 0 0 1 rfl μ, hres 0, hres 1]; rfl
    have hle0 : example1Game.eqCost μ 0 ≤ example1Game.eqLoad μ 1 := hc0m ▸ min_le_right _ _
    have hle0c : example1Game.eqCost μ 0 ≤ example1Game.eqLoad μ 0 + 1 := hc0m ▸ min_le_left _ _
    have hc1 : example1Game.eqCost μ 1 = μ 1 + 2 := by
      have h11 : example1Game.eqCost μ 1 < example1Game.eqLoad μ 1 := hlt.trans_le hle0
      rw [twoComm3Res_eqCost_pair example1Game 1 1 2 rfl μ, hres 1, hres 2, example1Game_cost,
        example1Game_cost, hx2] at h11 ⊢; dsimp at h11 ⊢
      exact min_eq_right
        (by by_contra! hlt'; rw [min_eq_left hlt'.le] at h11; exact lt_irrefl _ h11)
    have hnn1 := hdem.nonneg 1
    have hpos0 : 0 < example1Game.eqLoad μ 0 := by linarith
    have hpos1 : 0 < example1Game.eqLoad μ 1 := by linarith
    have hmin0 := ((example1Game.isFullSingletonSingleGame_costClassGame orangeRel {0}
      (by simp)).isEquilibriumLoad_iff _ _).mp (example1Game.isEquilibriumLoad_costClassGame
        isSingletonGame_example1Game isWeakOrder_orangeRel (isCostClass_orangeRel_singleton 0)
        hmem (by simp) hx) |>.2.2
    have hle01 := hmin0 ⟨0, by simp⟩ hpos0 ⟨1, by simp⟩
    have hle10 := hmin0 ⟨1, by simp⟩ hpos1 ⟨0, by simp⟩
    simp only [costClassGame_cost, example1Game_cost] at hle01 hle10
    have hc0 : example1Game.eqCost μ 0 = (μ 0 + 1) / 2 := by
      rw [hc0m, min_eq_left hle01]; linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hdem, h3, hlt⟩; refine ⟨hdem, ?_⟩
    have hy : example1Game.IsEquilibriumLoad μ ![(μ 0 - 1) / 2, (μ 0 + 1) / 2, μ 1] := by
      simpa using twoComm3Res_isEquilibriumLoad example1Game isSingletonGame_example1Game rfl rfl
        ((μ 0 - 1) / 2) ((μ 0 + 1) / 2) 0 (μ 1) (by linarith) (by linarith) le_rfl (hdem.nonneg 1)
        (by ring) (zero_add _) (fun _ ↦ by simp; linarith) (fun _ ↦ by simp; linarith)
        (fun h ↦ False.elim (lt_irrefl 0 h)) (fun _ ↦ by simp; linarith)
    have hres := example1Game.eqResourceCost_eq_of_isEquilibriumLoad hy
    rw [twoComm3Res_eqCost_pair example1Game 0 0 1 rfl μ,
      twoComm3Res_eqCost_pair example1Game 1 1 2 rfl μ, hres 0, hres 1, hres 2]
    simp only [example1Game_cost, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (μ 0 - 1) / 2 + 1 = (μ 0 + 1) / 2 by ring, min_self, min_eq_right (by linarith)]
    linarith

/-- Explicit characterization of the purple region `eqCost μ 0 = eqCost μ 1` in Example 11. -/
theorem mem_costOrderRegion_allEquivRel_example1Game_iff (μ : Fin 2 → ℝ) :
    μ ∈ example1Game.costOrderRegion allEquivRel ↔
      IsDemand μ ∧ (μ 1 ≤ if μ 1 < 2 then μ 0 + 1 else 2 * μ 0) ∧ μ 0 ≤ 2 * μ 1 + 3 := by
  rw [mem_costOrderRegion_allEquivRel_fin2_iff]; constructor
  · rintro ⟨hdem, heq⟩; refine ⟨hdem, ?_, ?_⟩
    · by_contra! hgt
      have hmem : μ ∈ example1Game.costOrderRegion greenRel :=
        (mem_costOrderRegion_greenRel_example1Game_iff μ).mpr
          ⟨hdem, by split_ifs at hgt with h2 <;> [exact Or.inl ⟨hgt, h2⟩;
            exact Or.inr ⟨not_lt.mp h2, hgt⟩]⟩
      rw [mem_costOrderRegion_greenRel_fin2_iff] at hmem; linarith
    · by_contra! hgt; have := hdem.nonneg 1; have hmem :=
        (mem_costOrderRegion_orangeRel_example1Game_iff μ).mpr ⟨hdem, by linarith, by linarith⟩
      rw [mem_costOrderRegion_orangeRel_fin2_iff] at hmem; linarith
  · rintro ⟨hdem, hle1, hle2⟩; refine ⟨hdem, ?_⟩
    rcases lt_trichotomy (example1Game.eqCost μ 0) (example1Game.eqCost μ 1) with hlt | heq | hgt
    · rcases ((mem_costOrderRegion_greenRel_example1Game_iff μ).mp
        ((mem_costOrderRegion_greenRel_fin2_iff example1Game μ).mpr ⟨hdem, hlt⟩)).2 with
        ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs at hle1 <;> linarith
    · exact heq
    · have := (mem_costOrderRegion_orangeRel_example1Game_iff μ).mp
        ((mem_costOrderRegion_orangeRel_fin2_iff example1Game μ).mpr ⟨hdem, hgt⟩); linarith

private theorem example1Game_purple_of {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example1Game.costOrderRegion allEquivRel) {A B C : Finset (Fin 3)} {v : ℝ}
    (hact : example1SingleGame.activeResources (fun _ ↦ μ 0 + μ 1) () = A)
    (heq : example1SingleGame.eqCost (fun _ ↦ μ 0 + μ 1) () = v)
    (hB : ({0, 1} : Finset (Fin 3)).filter (· ∈ A) = B)
    (hC : ({1, 2} : Finset (Fin 3)).filter (· ∈ A) = C) :
    example1Game.activeResources μ 0 = B ∧ example1Game.activeResources μ 1 = C ∧
      example1Game.eqCost μ 0 = v ∧ example1Game.eqCost μ 1 = v := by
  obtain ⟨hc0, hc1, ha0, ha1⟩ := twoComm3Res_purple_bridge example1Game example1SingleGame
    isSingletonGame_example1Game rfl rfl isFullSingletonSingleGame_example1SingleGame rfl hμ
  exact ⟨by rw [ha0, hact, hB], by rw [ha1, hact, hC], hc0.trans heq, hc1.trans heq⟩

theorem activeResources_example1Game_purple_lt_one {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example1Game.costOrderRegion allEquivRel) (hm : μ 0 + μ 1 < 1) :
    example1Game.activeResources μ 0 = {1} ∧ example1Game.activeResources μ 1 = {1} ∧
      example1Game.eqCost μ 0 = μ 0 + μ 1 ∧ example1Game.eqCost μ 1 = μ 0 + μ 1 :=
  have hdem := ((example1Game.mem_costOrderRegion_iff allEquivRel μ).mp hμ).1
  have hnn : 0 ≤ μ 0 + μ 1 := add_nonneg (hdem.nonneg 0) (hdem.nonneg 1)
  example1Game_purple_of hμ (activeResources_example1SingleGame_of_lt_one hnn hm)
    (eqCost_example1SingleGame_of_lt_one hnn hm) (by decide) (by decide)

theorem activeResources_example1Game_purple_Ico {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example1Game.costOrderRegion allEquivRel)
    (hm₁ : 1 ≤ μ 0 + μ 1) (hm₃ : μ 0 + μ 1 < 3) :
    example1Game.activeResources μ 0 = {0, 1} ∧ example1Game.activeResources μ 1 = {1} ∧
      example1Game.eqCost μ 0 = (1 + (μ 0 + μ 1)) / 2 ∧
      example1Game.eqCost μ 1 = (1 + (μ 0 + μ 1)) / 2 :=
  example1Game_purple_of hμ (activeResources_example1SingleGame_of_Ico hm₁ hm₃)
    (eqCost_example1SingleGame_of_Ico hm₁ hm₃) (by decide) (by decide)

theorem activeResources_example1Game_purple_three_le {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example1Game.costOrderRegion allEquivRel) (hm₃ : 3 ≤ μ 0 + μ 1) :
    example1Game.activeResources μ 0 = {0, 1} ∧ example1Game.activeResources μ 1 = {1, 2} ∧
      example1Game.eqCost μ 0 = 1 + (μ 0 + μ 1) / 3 ∧
      example1Game.eqCost μ 1 = 1 + (μ 0 + μ 1) / 3 :=
  example1Game_purple_of hμ (activeResources_example1SingleGame_of_three_le hm₃)
    (eqCost_example1SingleGame_of_three_le hm₃) (by decide) (by decide)

theorem activeResources_example1Game_green_zero {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example1Game.costOrderRegion greenRel) :
    example1Game.activeResources μ 0 = {0} ∧ example1Game.eqCost μ 0 = μ 0 + 1 := by
  obtain ⟨hdem, ⟨hlt, h2⟩ | ⟨h2, hlt⟩⟩ := (mem_costOrderRegion_greenRel_example1Game_iff μ).mp hμ
  · obtain ⟨hc0, _, ha0, _⟩ := example1Game_green_lt_two_res hdem h2 hlt; exact ⟨ha0, hc0⟩
  · obtain ⟨hc0, _, ha0, _⟩ := example1Game_green_two_le_res hdem h2 hlt; exact ⟨ha0, hc0⟩

theorem activeResources_example1Game_green_one_lt_two {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example1Game.costOrderRegion greenRel) (h2 : μ 1 < 2) :
    example1Game.activeResources μ 1 = {1} ∧ example1Game.eqCost μ 1 = μ 1 := by
  obtain ⟨hdem, ⟨hlt, _⟩ | ⟨_, _⟩⟩ := (mem_costOrderRegion_greenRel_example1Game_iff μ).mp hμ
  · obtain ⟨_, hc1, _, ha1⟩ := example1Game_green_lt_two_res hdem h2 hlt; exact ⟨ha1, hc1⟩
  · exact False.elim (by linarith)

theorem activeResources_example1Game_green_one_two_le {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example1Game.costOrderRegion greenRel) (h2 : 2 ≤ μ 1) :
    example1Game.activeResources μ 1 = {1, 2} ∧ example1Game.eqCost μ 1 = (μ 1 + 2) / 2 := by
  obtain ⟨hdem, ⟨_, _⟩ | ⟨_, hlt⟩⟩ := (mem_costOrderRegion_greenRel_example1Game_iff μ).mp hμ
  · exact False.elim (by linarith)
  · obtain ⟨_, hc1, _, ha1⟩ := example1Game_green_two_le_res hdem h2 hlt; exact ⟨ha1, hc1⟩

/-- Remark 14 counterexample on `example1Game`: even with strictly increasing costs and
`μ₁, μ₂ ∈ example1Game.costOrderRegion allEquivRel` satisfying `∑ h, μ₁ h < ∑ h, μ₂ h`, the load on
inactive resource `0 ∈ R_C` stays identically `0` rather than strictly increasing. -/
theorem remark4_erratum_counterexample :
    let μ₁ : Fin 2 → ℝ := ![0.1, 0.1]; let μ₂ : Fin 2 → ℝ := ![0.25, 0.25]
    μ₁ ∈ example1Game.costOrderRegion allEquivRel ∧
      μ₂ ∈ example1Game.costOrderRegion allEquivRel ∧ ∑ h : Fin 2, μ₁ h < ∑ h : Fin 2, μ₂ h ∧
      (∀ r : Fin 3, StrictMonoOn (example1Game.cost r) (Set.Ici 0)) ∧
      example1Game.eqLoad μ₁ 0 = 0 ∧ example1Game.eqLoad μ₂ 0 = 0 := by
  dsimp; let μ₁ : Fin 2 → ℝ := ![0.1, 0.1]; let μ₂ : Fin 2 → ℝ := ![0.25, 0.25]
  have hdem₁ : IsDemand μ₁ := (isDemand_def _).mpr fun h ↦ by fin_cases h <;> norm_num [μ₁]
  have hdem₂ : IsDemand μ₂ := (isDemand_def _).mpr fun h ↦ by fin_cases h <;> norm_num [μ₂]
  have heq0 (μ : Fin 2 → ℝ) (hdem : IsDemand μ) (hlt : μ 0 + μ 1 < 1) :
      example1Game.eqLoad μ 0 = 0 := by
    have hy := twoComm3Res_isEquilibriumLoad example1Game isSingletonGame_example1Game rfl rfl
      0 (μ 0) (μ 1) 0 le_rfl (hdem.nonneg 0) (hdem.nonneg 1) le_rfl (zero_add _) (add_zero _)
      (fun h0 ↦ False.elim (lt_irrefl 0 h0)) (fun _ ↦ by simp; linarith)
      (fun _ ↦ by simp; linarith) (fun h0 ↦ False.elim (lt_irrefl 0 h0))
    have h := example1Game.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn
      example1Game_cost_strictMonoOn (x := ![0, μ 0 + μ 1, 0]) (by simpa using hy); rw [h]; rfl
  refine ⟨(mem_costOrderRegion_allEquivRel_example1Game_iff μ₁).mpr
      ⟨hdem₁, by dsimp [μ₁]; split_ifs <;> norm_num, by dsimp [μ₁]; norm_num⟩,
    (mem_costOrderRegion_allEquivRel_example1Game_iff μ₂).mpr
      ⟨hdem₂, by dsimp [μ₂]; split_ifs <;> norm_num, by dsimp [μ₂]; norm_num⟩,
    by rw [Fin.sum_univ_two]; norm_num [μ₁, μ₂], example1Game_cost_strictMonoOn,
    heq0 μ₁ hdem₁ (by norm_num [μ₁]), heq0 μ₂ hdem₂ (by norm_num [μ₂])⟩

/-- Remark 15 cross-class counterexample on `example1Game`: inside `costOrderRegion greenRel`, when
the demand of `C₀ = {0}` increases (`0.5 → 1`) while `C₁ = {1}` decreases (`4 → 3`), the loads on
`0 ∈ R_{C₀}` and `1 ∈ R_{C₁}` move in opposite directions. -/
theorem remark5_cross_class_counterexample :
    let μ₁ : Fin 2 → ℝ := ![0.5, 4]; let μ₂ : Fin 2 → ℝ := ![1, 3]
    0 ∈ example1Game.costClassResources greenRel {0} ∧
      1 ∈ example1Game.costClassResources greenRel {1} ∧
      μ₁ ∈ example1Game.costOrderRegion greenRel ∧ μ₂ ∈ example1Game.costOrderRegion greenRel ∧
      (example1Game.eqLoad μ₁ 0 - example1Game.eqLoad μ₂ 0) *
        (example1Game.eqLoad μ₁ 1 - example1Game.eqLoad μ₂ 1) < 0 := by
  dsimp; let μ₁ : Fin 2 → ℝ := ![0.5, 4]; let μ₂ : Fin 2 → ℝ := ![1, 3]
  have hdem₁ : IsDemand μ₁ := (isDemand_def _).mpr fun h ↦ by fin_cases h <;> norm_num [μ₁]
  have hdem₂ : IsDemand μ₂ := (isDemand_def _).mpr fun h ↦ by fin_cases h <;> norm_num [μ₂]
  have hl₁ : example1Game.eqLoad μ₁ = ![0.5, 3, 1] := by
    simpa [μ₁, show (4 + 2 : ℝ) / 2 = 3 by norm_num, show (4 - 2 : ℝ) / 2 = 1 by norm_num] using
      example1Game.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn example1Game_cost_strictMonoOn
        (example1Game_isEquilibriumLoad_green_two_le hdem₁ (by norm_num [μ₁]) (by norm_num [μ₁]))
  have hl₂ : example1Game.eqLoad μ₂ = ![1, 2.5, 0.5] := by
    simpa [μ₂, show (3 + 2 : ℝ) / 2 = 2.5 by norm_num, show (3 - 2 : ℝ) / 2 = 0.5 by norm_num] using
      example1Game.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn example1Game_cost_strictMonoOn
        (example1Game_isEquilibriumLoad_green_two_le hdem₂ (by norm_num [μ₂]) (by norm_num [μ₂]))
  refine ⟨by simp, by simp, (mem_costOrderRegion_greenRel_example1Game_iff μ₁).mpr
      ⟨hdem₁, Or.inr ⟨by norm_num [μ₁], by norm_num [μ₁]⟩⟩,
    (mem_costOrderRegion_greenRel_example1Game_iff μ₂).mpr
      ⟨hdem₂, Or.inr ⟨by norm_num [μ₂], by norm_num [μ₂]⟩⟩, by rw [hl₁, hl₂]; norm_num⟩

/-! ### Example 13: Quadratic Singleton Congestion Game and Break Points -/

/-- Example 13: Singleton congestion game with quadratic costs `c_0(x) = x^2 + 1`, `c_1(x) = x^2`,
`c_2(x) = x^2 + 2` and 2 commodities (`R^0 = {0, 1}`, `R^1 = {1, 2}`). -/
def example2Game : CongestionGame (Fin 3) (Fin 2) where
  cost r x := match r with | 0 => x ^ 2 + 1 | 1 => x ^ 2 | 2 => x ^ 2 + 2
  cost_continuousOn r := by fin_cases r <;> dsimp <;> fun_prop
  cost_monotoneOn r := by
    fin_cases r <;> (intro x hx y hy hxy; dsimp; change 0 ≤ x at hx; nlinarith)
  cost_nonneg r _ _ := by fin_cases r <;> (dsimp; positivity)
  strategies h := match h with | 0 => {{0}, {1}} | 1 => {{1}, {2}}
  strategies_nonempty h := by fin_cases h <;> exact Finset.insert_nonempty _ _
  strategy_nonempty h s hs := by fin_cases h <;> (dsimp at hs; fin_cases hs <;> simp)

/-- The single-commodity full-singleton game of Example 13 on `{0, 1, 2}` corresponding to the
cost class `C = {0, 1}`. -/
def example2SingleGame : CongestionGame (Fin 3) Unit :=
  { cost := example2Game.cost, cost_continuousOn := example2Game.cost_continuousOn,
    cost_monotoneOn := example2Game.cost_monotoneOn, cost_nonneg := example2Game.cost_nonneg,
    strategies := fun _ ↦ Finset.univ.image (fun r ↦ {r}),
    strategies_nonempty := fun _ ↦ ⟨{0}, by simp⟩,
    strategy_nonempty := fun _ _ hs ↦ let ⟨_, _, h⟩ := Finset.mem_image.mp hs; h ▸ by simp }

@[simp] theorem example2SingleGame_cost (r : Fin 3) (x : ℝ) : example2SingleGame.cost r x =
    match r with | 0 => x ^ 2 + 1 | 1 => x ^ 2 | 2 => x ^ 2 + 2 := by rfl

theorem isFullSingletonSingleGame_example2SingleGame :
    example2SingleGame.IsFullSingletonSingleGame := (isFullSingletonSingleGame_def _).mpr rfl

private theorem example2SingleGame_ico_lt {m : ℝ} (hm₁ : 1 ≤ m) (hm₂ : m < 1 + Real.sqrt 2) :
    ((m ^ 2 + 1) / (2 * m)) ^ 2 < 2 := by
  have hm0 := zero_lt_one.trans_le hm₁; have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsub := sq_lt_sq' (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
    (by linarith : m - 1 < Real.sqrt 2)
  have hprod : (m ^ 2 - 2 * m - 1) * (m ^ 2 + 2 * m - 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
  rw [div_pow, div_lt_iff₀ (by positivity)]
  linarith [hprod, show (m ^ 2 - 2 * m - 1) * (m ^ 2 + 2 * m - 1) =
    (m ^ 2 + 1) ^ 2 - 8 * m ^ 2 by ring]

private theorem example2SingleGame_lt_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    example2SingleGame.activeResources (fun _ ↦ m) () = {1} ∧
      example2SingleGame.eqCost (fun _ ↦ m) () = m ^ 2 :=
  fullSingle3_eq_one isFullSingletonSingleGame_example2SingleGame hm₀ rfl
    (by simp only [example2SingleGame_cost]; nlinarith)
    (by simp only [example2SingleGame_cost]; nlinarith)

private theorem example2SingleGame_Ico {m : ℝ} (hm₁ : 1 ≤ m) (hm₂ : m < 1 + Real.sqrt 2) :
    example2SingleGame.activeResources (fun _ ↦ m) () = {0, 1} ∧
      example2SingleGame.eqCost (fun _ ↦ m) () = ((m ^ 2 + 1) / (2 * m)) ^ 2 := by
  have hm0 := zero_lt_one.trans_le hm₁; have hy1_lt := example2SingleGame_ico_lt hm₁ hm₂
  exact fullSingle3_eq_pair isFullSingletonSingleGame_example2SingleGame
    (y₀ := (m ^ 2 - 1) / (2 * m)) (y₁ := (m ^ 2 + 1) / (2 * m))
    (div_nonneg (by nlinarith) (by positivity)) (div_nonneg (by positivity) (by positivity))
    (by field_simp; ring) (by simp only [example2SingleGame_cost]; field_simp; ring)
    (by simp only [example2SingleGame_cost]; nlinarith)

theorem activeResources_example2SingleGame_of_lt_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    example2SingleGame.activeResources (fun _ ↦ m) () = {1} := (example2SingleGame_lt_one hm₀ hm₁).1

theorem activeResources_example2SingleGame_of_Ico {m : ℝ} (hm₁ : 1 ≤ m)
    (hm₂ : m < 1 + Real.sqrt 2) : example2SingleGame.activeResources (fun _ ↦ m) () = {0, 1} :=
  (example2SingleGame_Ico hm₁ hm₂).1

theorem activeResources_example2SingleGame_one :
    example2SingleGame.activeResources (fun _ ↦ 1) () = {0, 1} :=
  activeResources_example2SingleGame_of_Ico le_rfl
    (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])

theorem activeResources_example2SingleGame_of_le {m : ℝ} (hm : 1 + Real.sqrt 2 ≤ m) :
    example2SingleGame.activeResources (fun _ ↦ m) () = {0, 1, 2} := by
  let φ : ℝ → ℝ := fun c ↦ Real.sqrt (c - 1) + Real.sqrt c + Real.sqrt (c - 2)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm_pos : 0 < m := by linarith [Real.sqrt_nonneg 2]
  have h2m : 2 ≤ m ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hφ2 : φ 2 ≤ m := by dsimp [φ]; norm_num; exact hm
  have hφm : m ≤ φ (m ^ 2) := by
    simp only [φ, Real.sqrt_sq hm_pos.le]
    linarith [Real.sqrt_nonneg (m ^ 2 - 1), Real.sqrt_nonneg (m ^ 2 - 2)]
  obtain ⟨c, hcIcc, hφc⟩ :=
    intermediate_value_Icc h2m (Continuous.continuousOn (by fun_prop)) ⟨hφ2, hφm⟩
  exact (fullSingle3_eq_univ isFullSingletonSingleGame_example2SingleGame (v := c)
    (by positivity) (by positivity) (by positivity) hφc
    (by simp only [example2SingleGame_cost]; rw [Real.sq_sqrt (by linarith [hcIcc.1])]; ring)
    (by simp only [example2SingleGame_cost]; exact Real.sq_sqrt (by linarith [hcIcc.1]))
    (by simp only [example2SingleGame_cost]; rw [Real.sq_sqrt (by linarith [hcIcc.1])]; ring)).1

theorem activeResources_example2SingleGame_one_add_sqrt_two :
    example2SingleGame.activeResources (fun _ ↦ 1 + Real.sqrt 2) () = {0, 1, 2} :=
  activeResources_example2SingleGame_of_le le_rfl

theorem eqCost_example2SingleGame_of_lt_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    example2SingleGame.eqCost (fun _ ↦ m) () = m ^ 2 := (example2SingleGame_lt_one hm₀ hm₁).2

theorem eqCost_example2SingleGame_of_Ico {m : ℝ} (hm₁ : 1 ≤ m) (hm₂ : m < 1 + Real.sqrt 2) :
    example2SingleGame.eqCost (fun _ ↦ m) () = ((m ^ 2 + 1) / (2 * m)) ^ 2 :=
  (example2SingleGame_Ico hm₁ hm₂).2

theorem isSingleBreakPoint_example2SingleGame_one : IsSingleBreakPoint example2SingleGame 1 :=
  isSingleBreakPoint_of_left le_rfl zero_lt_one fun m hm₀ hm₁ ↦ by
    rw [activeResources_example2SingleGame_of_lt_one hm₀ hm₁,
      activeResources_example2SingleGame_one]; decide

theorem isSingleBreakPoint_example2SingleGame_one_add_sqrt_two :
    IsSingleBreakPoint example2SingleGame (1 + Real.sqrt 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine isSingleBreakPoint_of_left zero_le_one (by linarith) fun m hm₁ hm₂ heq ↦ ?_
  have h2_mem : (2 : Fin 3) ∈ example2SingleGame.activeResources (fun _ ↦ m) () := by
    rw [heq, activeResources_example2SingleGame_one_add_sqrt_two]; decide
  have hm_dem : IsDemand (fun _ : Unit ↦ m) := (isDemand_def _).mpr fun _ ↦ by linarith
  rw [isFullSingletonSingleGame_example2SingleGame.mem_activeResources_iff_cost_zero_le hm_dem]
    at h2_mem; have hy := example2SingleGame.isEquilibriumLoad_eqLoad hm_dem
  have hc := (isFullSingletonSingleGame_example2SingleGame.cost_eq_eqCost_of_pos hy).1
  have hsum := ((isFullSingletonSingleGame_example2SingleGame.isEquilibriumLoad_iff _ _).mp hy).2.1
  rw [Fin.sum_univ_three] at hsum; have hnn := example2SingleGame.eqLoad_nonneg (fun _ ↦ m)
  have hc0 := hc 0; have hc1 := hc 1; simp only [example2SingleGame_cost] at h2_mem hc0 hc1
  have hy0_ge : 1 ≤ example2SingleGame.eqLoad (fun _ ↦ m) 0 := by nlinarith [hnn 0, hnn 2]
  have hy1_ge : Real.sqrt 2 ≤ example2SingleGame.eqLoad (fun _ ↦ m) 1 := by
    nlinarith [hnn 1, hnn 2]
  linarith [hnn 2]

@[simp] theorem example2Game_cost (r : Fin 3) (x : ℝ) :
    example2Game.cost r x = match r with | 0 => x ^ 2 + 1 | 1 => x ^ 2 | 2 => x ^ 2 + 2 := by rfl

@[simp] theorem example2Game_strategies (h : Fin 2) :
    example2Game.strategies h = match h with | 0 => {{0}, {1}} | 1 => {{1}, {2}} := by rfl

theorem isSingletonGame_example2Game : example2Game.IsSingletonGame := by
  rw [isSingletonGame_def]; intro h s hs
  fin_cases h <;> (rw [example2Game_strategies] at hs; fin_cases hs <;> rfl)

theorem example2Game_cost_strictMonoOn (r : Fin 3) :
    StrictMonoOn (example2Game.cost r) (Set.Ici 0) := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    (intro x hx y hy hxy; simp only [example2Game_cost]; change 0 ≤ x at hx; nlinarith)

@[simp] theorem costClassResources_example2Game_allEquivRel :
    example2Game.costClassResources allEquivRel Finset.univ = Finset.univ :=
  twoComm3Res_costClassResources_allEquivRel example2Game isSingletonGame_example2Game rfl rfl

@[simp] theorem costClassResources_example2Game_greenRel_zero :
    example2Game.costClassResources greenRel {0} = {0} :=
  twoComm3Res_costClassResources_greenRel_zero example2Game isSingletonGame_example2Game rfl rfl

@[simp] theorem costClassResources_example2Game_greenRel_one :
    example2Game.costClassResources greenRel {1} = {1, 2} :=
  twoComm3Res_costClassResources_greenRel_one example2Game isSingletonGame_example2Game rfl

private theorem example2Game_purple_of {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example2Game.costOrderRegion allEquivRel) {A B C : Finset (Fin 3)}
    (hact : example2SingleGame.activeResources (fun _ ↦ μ 0 + μ 1) () = A)
    (hB : ({0, 1} : Finset (Fin 3)).filter (· ∈ A) = B)
    (hC : ({1, 2} : Finset (Fin 3)).filter (· ∈ A) = C) :
    example2Game.activeResources μ 0 = B ∧ example2Game.activeResources μ 1 = C := by
  obtain ⟨_, _, ha0, ha1⟩ := twoComm3Res_purple_bridge example2Game example2SingleGame
    isSingletonGame_example2Game rfl rfl isFullSingletonSingleGame_example2SingleGame rfl hμ
  exact ⟨by rw [ha0, hact, hB], by rw [ha1, hact, hC]⟩

theorem activeResources_example2Game_purple_lt_one {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example2Game.costOrderRegion allEquivRel) (hm : μ 0 + μ 1 < 1) :
    example2Game.activeResources μ 0 = {1} ∧ example2Game.activeResources μ 1 = {1} :=
  have hdem := ((example2Game.mem_costOrderRegion_iff allEquivRel μ).mp hμ).1
  example2Game_purple_of hμ (activeResources_example2SingleGame_of_lt_one
    (add_nonneg (hdem.nonneg 0) (hdem.nonneg 1)) hm) (by decide) (by decide)

theorem activeResources_example2Game_purple_Ico {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example2Game.costOrderRegion allEquivRel)
    (hm₁ : 1 ≤ μ 0 + μ 1) (hm₂ : μ 0 + μ 1 < 1 + Real.sqrt 2) :
    example2Game.activeResources μ 0 = {0, 1} ∧ example2Game.activeResources μ 1 = {1} :=
  example2Game_purple_of hμ (activeResources_example2SingleGame_of_Ico hm₁ hm₂)
    (by decide) (by decide)

theorem activeResources_example2Game_purple_le {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example2Game.costOrderRegion allEquivRel) (hm : 1 + Real.sqrt 2 ≤ μ 0 + μ 1) :
    example2Game.activeResources μ 0 = {0, 1} ∧ example2Game.activeResources μ 1 = {1, 2} :=
  example2Game_purple_of hμ (activeResources_example2SingleGame_of_le hm) (by decide) (by decide)

private theorem example2Game_green_lt_sqrt_two_res {μ : Fin 2 → ℝ} (hdem : IsDemand μ)
    (h2 : μ 1 < Real.sqrt 2) (hlt : μ 0 ^ 2 + 1 < μ 1 ^ 2) :
    example2Game.eqCost μ 0 = μ 0 ^ 2 + 1 ∧ example2Game.eqCost μ 1 = μ 1 ^ 2 ∧
      example2Game.activeResources μ 0 = {0} ∧ example2Game.activeResources μ 1 = {1} := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt2 : μ 1 ^ 2 < 2 := by nlinarith [hdem.nonneg 1]
  exact twoComm3Res_green_res_one example2Game isSingletonGame_example2Game rfl rfl (by
    simpa using twoComm3Res_isEquilibriumLoad example2Game isSingletonGame_example2Game rfl rfl
      (μ 0) 0 (μ 1) 0 (hdem.nonneg 0) le_rfl (hdem.nonneg 1) le_rfl (add_zero _) (add_zero _)
      (fun _ ↦ by simp only [example2Game_cost]; linarith) (fun h ↦ False.elim (lt_irrefl 0 h))
      (fun _ ↦ by simp only [example2Game_cost]; nlinarith) (fun h ↦ False.elim (lt_irrefl 0 h)))
    (by simp only [example2Game_cost]; exact hlt) (by simp only [example2Game_cost]; nlinarith)

private theorem example2Game_green_sqrt_two_le_res {μ : Fin 2 → ℝ} (hdem : IsDemand μ)
    (h2 : Real.sqrt 2 ≤ μ 1) (hlt : 4 * μ 1 ^ 2 * (μ 0 ^ 2 + 1) < (μ 1 ^ 2 + 2) ^ 2) :
    example2Game.eqCost μ 0 = μ 0 ^ 2 + 1 ∧
      example2Game.eqCost μ 1 = ((μ 1 ^ 2 + 2) / (2 * μ 1)) ^ 2 ∧
      example2Game.activeResources μ 0 = {0} ∧ example2Game.activeResources μ 1 = {1, 2} := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hμ1_pos : 0 < μ 1 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have h2_le : 2 ≤ μ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have heq12 : ((μ 1 ^ 2 + 2) / (2 * μ 1)) ^ 2 = ((μ 1 ^ 2 - 2) / (2 * μ 1)) ^ 2 + 2 := by
    field_simp; ring
  have h0_lt : μ 0 ^ 2 + 1 < ((μ 1 ^ 2 + 2) / (2 * μ 1)) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]; linarith
  exact twoComm3Res_green_res_pair example2Game isSingletonGame_example2Game rfl rfl (by
    simpa using twoComm3Res_isEquilibriumLoad example2Game isSingletonGame_example2Game rfl rfl
      (μ 0) 0 ((μ 1 ^ 2 + 2) / (2 * μ 1)) ((μ 1 ^ 2 - 2) / (2 * μ 1))
      (hdem.nonneg 0) le_rfl (by positivity) (div_nonneg (by linarith) (by positivity))
      (add_zero _) (by field_simp; ring)
      (fun _ ↦ by simpa using h0_lt.le) (fun h ↦ False.elim (lt_irrefl 0 h))
      (fun _ ↦ by simpa using heq12.le) (fun _ ↦ by simpa using heq12.symm.le))
    (by simp only [example2Game_cost]; exact h0_lt) (by simp only [example2Game_cost]; exact heq12)

/-- Explicit characterization of the green region `eqCost μ 0 < eqCost μ 1` in Example 13. -/
theorem mem_costOrderRegion_greenRel_example2Game_iff (μ : Fin 2 → ℝ) :
    μ ∈ example2Game.costOrderRegion greenRel ↔
      IsDemand μ ∧ ((μ 0 ^ 2 + 1 < μ 1 ^ 2 ∧ μ 1 < Real.sqrt 2) ∨
        (Real.sqrt 2 ≤ μ 1 ∧ 4 * μ 1 ^ 2 * (μ 0 ^ 2 + 1) < (μ 1 ^ 2 + 2) ^ 2)) := by
  rw [mem_costOrderRegion_greenRel_fin2_iff]; constructor
  · rintro ⟨hdem, hlt⟩; refine ⟨hdem, ?_⟩
    obtain ⟨hx0, hx12, hc0, hc1_eq, h12, h21⟩ := twoComm3Res_green_setup example2Game
      isSingletonGame_example2Game rfl rfl
      ((mem_costOrderRegion_greenRel_fin2_iff example2Game μ).mpr ⟨hdem, hlt⟩)
    simp only [example2Game_cost] at hc0 hc1_eq h12 h21
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rcases lt_or_ge (μ 1) (Real.sqrt 2) with h2 | h2
    · left; have hlt2 : μ 1 ^ 2 < 2 := by nlinarith [hdem.nonneg 1]
      have hx2 : example2Game.eqLoad μ 2 = 0 := by
        by_contra hne
        have := h21 (lt_of_le_of_ne (example2Game.eqLoad_nonneg μ 2) (Ne.symm hne))
        nlinarith [example2Game.eqLoad_nonneg μ 1, example2Game.eqLoad_nonneg μ 2]
      rw [hc1_eq, show example2Game.eqLoad μ 1 = μ 1 by linarith, hx2,
        show (0 : ℝ) ^ 2 + 2 = 2 by norm_num, min_eq_left hlt2.le] at hlt; exact ⟨by linarith, h2⟩
    · right; have h2_le : 2 ≤ μ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
      have hμ1_pos : 0 < μ 1 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      have hpos1 : 0 < example2Game.eqLoad μ 1 := by
        by_contra! hle0; have hx1z := le_antisymm hle0 (example2Game.eqLoad_nonneg μ 1)
        have := h21 (by linarith); rw [hx1z] at this; nlinarith
      have hmul : 4 * μ 1 ^ 2 * example2Game.eqCost μ 1 = (μ 1 ^ 2 + 2) ^ 2 := by
        rcases eq_or_lt_of_le (example2Game.eqLoad_nonneg μ 2) with hzero | hpos2
        · have hle := h12 hpos1; rw [← hzero] at hle; have hsq2 : μ 1 ^ 2 = 2 := by nlinarith
          have hc1 : example2Game.eqCost μ 1 = 2 := by
            rw [hc1_eq, ← hzero, show example2Game.eqLoad μ 1 = μ 1 by linarith, hsq2]; norm_num
          rw [hc1, hsq2]; norm_num
        · have heq12 := le_antisymm (h12 hpos1) (h21 hpos2)
          have hlin : μ 1 ^ 2 + 2 = 2 * μ 1 * example2Game.eqLoad μ 1 := by nlinarith
          rw [hc1_eq, ← heq12, min_self, hlin]; ring
      exact ⟨h2, by nlinarith⟩
  · rintro ⟨hdem, ⟨hlt, h2⟩ | ⟨h2, hlt⟩⟩
    · have h := example2Game_green_lt_sqrt_two_res hdem h2 hlt; exact ⟨hdem, h.1 ▸ h.2.1 ▸ hlt⟩
    · obtain ⟨hc0, hc1, _⟩ := example2Game_green_sqrt_two_le_res hdem h2 hlt
      have hμ1_pos : 0 < μ 1 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      refine ⟨hdem, ?_⟩; rw [hc0, hc1, div_pow, lt_div_iff₀ (by positivity)]; linarith

theorem activeResources_example2Game_green_zero {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example2Game.costOrderRegion greenRel) :
    example2Game.activeResources μ 0 = {0} ∧ example2Game.eqCost μ 0 = μ 0 ^ 2 + 1 := by
  obtain ⟨hdem, ⟨hlt, h2⟩ | ⟨h2, hlt⟩⟩ := (mem_costOrderRegion_greenRel_example2Game_iff μ).mp hμ
  · obtain ⟨hc0, _, ha0, _⟩ := example2Game_green_lt_sqrt_two_res hdem h2 hlt; exact ⟨ha0, hc0⟩
  · obtain ⟨hc0, _, ha0, _⟩ := example2Game_green_sqrt_two_le_res hdem h2 hlt; exact ⟨ha0, hc0⟩

theorem activeResources_example2Game_green_one_lt_sqrt_two {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example2Game.costOrderRegion greenRel) (h2 : μ 1 < Real.sqrt 2) :
    example2Game.activeResources μ 1 = {1} ∧ example2Game.eqCost μ 1 = μ 1 ^ 2 := by
  obtain ⟨hdem, ⟨hlt, _⟩ | ⟨_, _⟩⟩ := (mem_costOrderRegion_greenRel_example2Game_iff μ).mp hμ
  · obtain ⟨_, hc1, _, ha1⟩ := example2Game_green_lt_sqrt_two_res hdem h2 hlt; exact ⟨ha1, hc1⟩
  · exact False.elim (by linarith)

theorem activeResources_example2Game_green_one_sqrt_two_le {μ : Fin 2 → ℝ}
    (hμ : μ ∈ example2Game.costOrderRegion greenRel) (h2 : Real.sqrt 2 ≤ μ 1) :
    example2Game.activeResources μ 1 = {1, 2} ∧
      example2Game.eqCost μ 1 = ((μ 1 ^ 2 + 2) / (2 * μ 1)) ^ 2 := by
  obtain ⟨hdem, ⟨_, _⟩ | ⟨_, hlt⟩⟩ := (mem_costOrderRegion_greenRel_example2Game_iff μ).mp hμ
  · exact False.elim (by linarith)
  · obtain ⟨_, hc1, _, ha1⟩ := example2Game_green_sqrt_two_le_res hdem h2 hlt; exact ⟨ha1, hc1⟩

/-! ### Example 32: Attainment of All `2^(m + 1) - 1` Nonempty Active Regimes -/

/-- Example 32: Multi-commodity parallel routing game with `m + 1` resources
(`c_i(x) = x + (i + 1)`) and `m + 2` commodities where commodity `i < m + 1` uses only `{i}` and
commodity `m + 1` can use all resources. -/
def example3Game (m : ℕ) : CongestionGame (Fin (m + 1)) (Fin (m + 2)) where
  cost i x := x + (i.1 + 1 : ℝ)
  cost_continuousOn _ := by fun_prop
  cost_monotoneOn _ := fun _ _ _ _ hxy ↦ by linarith
  cost_nonneg _ _ hx := by positivity
  strategies := Fin.lastCases (Finset.univ.image (fun i : Fin (m + 1) ↦ {i})) (fun i ↦ {{i}})
  strategies_nonempty := Fin.lastCases (by rw [Fin.lastCases_last]; exact ⟨{0}, by simp⟩)
    (fun i ↦ by rw [Fin.lastCases_castSucc]; exact Finset.singleton_nonempty _)
  strategy_nonempty := Fin.lastCases
    (by rw [Fin.lastCases_last]; intro _ hs; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; simp)
    (fun i s hs ↦ by rw [Fin.lastCases_castSucc, Finset.mem_singleton] at hs; exact hs ▸ by simp)

@[simp] theorem example3Game_cost (m : ℕ) (i : Fin (m + 1)) (x : ℝ) :
    (example3Game m).cost i x = x + (i.1 + 1 : ℝ) := by rfl

@[simp] theorem example3Game_strategies_castSucc (m : ℕ) (i : Fin (m + 1)) :
    (example3Game m).strategies (Fin.castSucc i) = {{i}} := by
  unfold example3Game; dsimp; rw [Fin.lastCases_castSucc]

@[simp] theorem example3Game_strategies_last (m : ℕ) :
    (example3Game m).strategies (Fin.last (m + 1)) = Finset.univ.image (fun i ↦ {i}) := by
  unfold example3Game; dsimp; rw [Fin.lastCases_last]

theorem isSingletonGame_example3Game (m : ℕ) : (example3Game m).IsSingletonGame := by
  rw [isSingletonGame_def]; refine Fin.lastCases ?_ ?_
  · intro s hs; rw [example3Game_strategies_last, Finset.mem_image] at hs
    rcases hs with ⟨i, _, rfl⟩; exact Finset.card_singleton i
  · intro i s hs; rw [example3Game_strategies_castSucc, Finset.mem_singleton] at hs
    rw [hs]; exact Finset.card_singleton i

/-- Target equilibrium cost `i_max + 1` for nonempty `ρ ⊆ Fin (m + 1)` in Example 32. -/
def example3MaxCost (m : ℕ) (ρ : Finset (Fin (m + 1))) (hρ : ρ.Nonempty) : ℝ :=
  ((ρ.max' hρ).1 + 1 : ℝ)

/-- Demand profile `μ` realizing active regime `ρ` for the last commodity in Example 32. -/
def example3Demand (m : ℕ) (ρ : Finset (Fin (m + 1))) (hρ : ρ.Nonempty) : Fin (m + 2) → ℝ :=
  Fin.lastCases (∑ i ∈ ρ, (example3MaxCost m ρ hρ - (i.1 + 1 : ℝ)))
    (fun i ↦ if i ∈ ρ then 0 else example3MaxCost m ρ hρ)

/-- The equilibrium load profile `x` for `example3Demand m ρ hρ` in Example 32. -/
def example3Load (m : ℕ) (ρ : Finset (Fin (m + 1))) (hρ : ρ.Nonempty) (i : Fin (m + 1)) : ℝ :=
  if i ∈ ρ then example3MaxCost m ρ hρ - (i.1 + 1 : ℝ) else example3MaxCost m ρ hρ

private theorem example3MaxCost_ge (m : ℕ) (ρ : Finset (Fin (m + 1))) (hρ : ρ.Nonempty)
    {i : Fin (m + 1)} (hi : i ∈ ρ) : (i.1 + 1 : ℝ) ≤ example3MaxCost m ρ hρ := by
  unfold example3MaxCost
  exact_mod_cast Nat.add_le_add_right (Fin.le_def.mp (Finset.le_max' ρ i hi)) 1

theorem isDemand_example3Demand (m : ℕ) (ρ : Finset (Fin (m + 1))) (hρ : ρ.Nonempty) :
    IsDemand (example3Demand m ρ hρ) := by
  rw [isDemand_def]; refine Fin.lastCases ?_ ?_
  · unfold example3Demand; rw [Fin.lastCases_last]
    exact Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (example3MaxCost_ge m ρ hρ hi)
  · intro i; unfold example3Demand; rw [Fin.lastCases_castSucc]
    split_ifs <;> [exact le_rfl; (unfold example3MaxCost; positivity)]

theorem isEquilibriumLoad_example3Game (m : ℕ) (ρ : Finset (Fin (m + 1))) (hρ : ρ.Nonempty) :
    (example3Game m).IsEquilibriumLoad (example3Demand m ρ hρ) (example3Load m ρ hρ) := by
  let M := example3MaxCost m ρ hρ; let g : Fin (m + 2) → Fin (m + 1) → ℝ :=
    Fin.lastCases (fun i ↦ if i ∈ ρ then M - (i.1 + 1 : ℝ) else 0)
      (fun j i ↦ if i = j then (if j ∈ ρ then 0 else M) else 0)
  have hcost (i : Fin (m + 1)) : (example3Game m).cost i (example3Load m ρ hρ i) =
      if i ∈ ρ then M else M + (i.1 + 1 : ℝ) := by
    rw [example3Game_cost]; unfold example3Load; split_ifs <;> ring
  refine (isSingletonGame_example3Game m).isEquilibriumLoad_of_table g ?_ ?_ ?_ ?_ ?_
  · refine Fin.lastCases (fun i ↦ ?_) (fun j i ↦ ?_) <;> dsimp [g]
    · rw [Fin.lastCases_last]; split_ifs with hi <;>
        [exact sub_nonneg.mpr (example3MaxCost_ge m ρ hρ hi); exact le_rfl]
    · rw [Fin.lastCases_castSucc]; split_ifs <;>
        [exact le_rfl; (unfold M example3MaxCost; positivity); exact le_rfl]
  · refine Fin.lastCases (fun i hs ↦ by simp at hs) (fun j i hs ↦ ?_)
    dsimp [g]; rw [Fin.lastCases_castSucc]
    rw [example3Game_strategies_castSucc, Finset.mem_singleton, Finset.singleton_inj] at hs
    simp [hs]
  · refine Fin.lastCases ?_ (fun j ↦ by dsimp [g, example3Demand]; simp [M])
    dsimp [g, example3Demand]; rw [Fin.lastCases_last, Fin.lastCases_last, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  · intro i; rw [Fin.sum_univ_castSucc]; dsimp [g, example3Load]
    simp_rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring
  · refine Fin.lastCases (fun i hpos i' _ ↦ ?_) (fun j i hpos i' hi' ↦ ?_) <;> dsimp [g] at hpos
    · rw [Fin.lastCases_last] at hpos; have hi : i ∈ ρ := by by_contra hni; simp [hni] at hpos
      rw [hcost i, ite_eq_left_iff.mpr fun hni ↦ False.elim (hni hi), hcost i']
      split_ifs <;> [exact le_rfl; linarith [show (0 : ℝ) < i'.1 + 1 by positivity]]
    · rw [Fin.lastCases_castSucc] at hpos
      have hij : i = j := by by_contra hne; simp [hne] at hpos
      rw [example3Game_strategies_castSucc, Finset.mem_singleton, Finset.singleton_inj] at hi'
      rw [hij, hi']

/-- In Example 32, for every nonempty `ρ ⊆ Fin (m + 1)` and every commodity `i < m + 1`, the set of
active resources of `Fin.castSucc i` at `example3Demand m ρ hρ` is `{i}`. -/
theorem activeResources_example3Game_castSucc (m : ℕ) (ρ : Finset (Fin (m + 1))) (hρ : ρ.Nonempty)
    (i : Fin (m + 1)) :
    (example3Game m).activeResources (example3Demand m ρ hρ) (Fin.castSucc i) = {i} := by
  have hsing := isSingletonGame_example3Game m
  have hR (r) : r ∈ (example3Game m).singletonResources (Fin.castSucc i) ↔ r = i := by
    simp [← hsing.singleton_mem_strategies_iff]
  obtain ⟨r₀, hr₀⟩ := hsing.activeResources_nonempty (example3Demand m ρ hρ) (Fin.castSucc i)
  obtain rfl : r₀ = i := (hR r₀).mp ((hsing.mem_activeResources_iff _ _ r₀).mp hr₀).1
  ext r; exact ⟨fun hr ↦ Finset.mem_singleton.mpr ((hR r).mp
    ((hsing.mem_activeResources_iff _ _ r).mp hr).1), fun hr ↦ by rwa [Finset.mem_singleton.mp hr]⟩

/-- In Example 32, for every nonempty subset `ρ ⊆ Fin (m + 1)`, the set of active resources of the
last commodity `Fin.last (m + 1)` at `example3Demand m ρ hρ` is `ρ`. -/
theorem activeResources_example3Game_last (m : ℕ) (ρ : Finset (Fin (m + 1))) (hρ : ρ.Nonempty) :
    (example3Game m).activeResources (example3Demand m ρ hρ) (Fin.last (m + 1)) = ρ := by
  have hsing := isSingletonGame_example3Game m; have hx := isEquilibriumLoad_example3Game m ρ hρ
  let M := example3MaxCost m ρ hρ
  have hres (i : Fin (m + 1)) : (example3Game m).eqResourceCost (example3Demand m ρ hρ) i =
      if i ∈ ρ then M else M + (i.1 + 1 : ℝ) := by
    rw [(example3Game m).eqResourceCost_eq_of_isEquilibriumLoad hx i, example3Game_cost]
    unfold example3Load; split_ifs <;> ring
  have hR_last (i : Fin (m + 1)) :
      i ∈ (example3Game m).singletonResources (Fin.last (m + 1)) := by
    rw [← hsing.singleton_mem_strategies_iff, example3Game_strategies_last]; simp
  have heqCost : (example3Game m).eqCost (example3Demand m ρ hρ) (Fin.last (m + 1)) = M := by
    apply le_antisymm
    · obtain ⟨i₀, hi₀⟩ := id hρ
      have hle := hsing.eqCost_le_eqResourceCost (example3Demand m ρ hρ) (hR_last i₀)
      rwa [hres i₀, ite_eq_left_iff.mpr fun hni ↦ False.elim (hni hi₀)] at hle
    · obtain ⟨i₁, _, heq₁⟩ := hsing.exists_mem_singletonResources_eqResourceCost_eq_eqCost
        (example3Demand m ρ hρ) (Fin.last (m + 1))
      rw [← heq₁, hres i₁]; split_ifs <;>
        [exact le_rfl; linarith [show (0 : ℝ) < i₁.1 + 1 by positivity]]
  ext i; rw [hsing.mem_activeResources_iff, hres i, heqCost]; simp only [hR_last i, true_and]
  refine ⟨fun h ↦ ?_, fun hi ↦ ite_eq_left_iff.mpr fun hni ↦ False.elim (hni hi)⟩
  by_contra hni; rw [ite_eq_right_iff.mpr fun hi ↦ False.elim (hni hi)] at h
  linarith [show (0 : ℝ) < i.1 + 1 by positivity]

/-- Example 32: the Remark 17 product bound evaluates to `2 ^ (m + 1) - 1`. -/
theorem prod_singletonResources_example3Game (m : ℕ) :
    ∏ h : Fin (m + 2), (2 ^ ((example3Game m).singletonResources h).card - 1) =
      2 ^ (m + 1) - 1 := by
  have hsing := isSingletonGame_example3Game m
  have hc (i : Fin (m + 1)) : (example3Game m).singletonResources (Fin.castSucc i) = {i} := by
    ext r; simp [← hsing.singleton_mem_strategies_iff]
  have hl : (example3Game m).singletonResources (Fin.last (m + 1)) = Finset.univ := by
    ext r; rw [← hsing.singleton_mem_strategies_iff, example3Game_strategies_last]; simp
  rw [Fin.prod_univ_castSucc, hl, Finset.card_univ, Fintype.card_fin]; simp [hc]

/-- In Example 32, all `2 ^ (m + 1) - 1` nonempty active regimes are realized over nonnegative
demands, attaining the Remark 17 upper bound. -/
theorem ncard_range_activeRegime_on_demand_example3Game (m : ℕ) :
    Nat.card (Set.range (fun μ : {d : Fin (m + 2) → ℝ // IsDemand d} ↦
      (example3Game m).activeRegime μ.1)) = 2 ^ (m + 1) - 1 := by
  refine le_antisymm (((example3Game m).ncard_range_activeRegime_on_demand_le_prod
    (isSingletonGame_example3Game m)).trans_eq (prod_singletonResources_example3Game m)) ?_
  let P := (Finset.univ : Finset (Fin (m + 1))).powerset.erase ∅
  let ι : P → Set.range (fun μ : {d : Fin (m + 2) → ℝ // IsDemand d} ↦
      (example3Game m).activeRegime μ.1) := fun ⟨ρ, hρ⟩ ↦
    ⟨(example3Game m).activeRegime
      (example3Demand m ρ (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hρ).1)),
      ⟨⟨_, isDemand_example3Demand m ρ _⟩, rfl⟩⟩
  have hι : Function.Injective ι := fun ⟨ρ₁, _⟩ ⟨ρ₂, _⟩ heq ↦ Subtype.ext (by
    have hval := congrArg (fun x ↦ x.1 (Fin.last (m + 1))) heq
    simpa [ι, CongestionGame.activeRegime_apply, activeResources_example3Game_last] using hval)
  exact ((Nat.card_eq_fintype_card.trans (Fintype.card_coe P)).trans
    (by rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      Finset.card_powerset, Finset.card_univ, Fintype.card_fin])).symm.trans_le
    (Nat.card_le_card_of_injective ι hι)

/-- Example 32 (Remark 17 attainment): `Nat.card (Set.range (example3Game m).activeRegime)` equals
`2 ^ (m + 1) - 1`. -/
theorem ncard_range_activeRegime_example3Game (m : ℕ) :
    Nat.card (Set.range (example3Game m).activeRegime) = 2 ^ (m + 1) - 1 := by
  refine le_antisymm (((example3Game m).ncard_range_activeRegime_le_prod
    (isSingletonGame_example3Game m)).trans_eq (prod_singletonResources_example3Game m)) ?_
  let ι : Set.range (fun μ : {d : Fin (m + 2) → ℝ // IsDemand d} ↦
        (example3Game m).activeRegime μ.1) → Set.range (example3Game m).activeRegime :=
    fun ⟨S, hS⟩ ↦ ⟨S, by rcases hS with ⟨μ, h⟩; exact ⟨μ.1, h⟩⟩
  exact (ncard_range_activeRegime_on_demand_example3Game m).symm.trans_le
    (Nat.card_le_card_of_injective ι fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (by simpa [ι] using congrArg Subtype.val h))

attribute [nolint defsWithUnderscore] allEquivRel instDecidableRelAllEquivRel greenRel
  instDecidableRelGreenRel orangeRel instDecidableRelOrangeRel remark6Game thm6CounterexampleGame
  example1Game example1SingleGame example2Game example2SingleGame example3Game example3MaxCost
  example3Demand example3Load

end Papers.arxiv_2308_00434
