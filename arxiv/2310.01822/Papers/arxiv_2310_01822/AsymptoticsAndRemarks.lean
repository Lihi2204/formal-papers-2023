module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Simón Piga, Bjarne Schülke,
   "Simplicial Tur\'an problems", arXiv:2310.01822, https://arxiv.org/abs/2310.01822. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01822.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTriangle
import PaperLib.Combinatorics.TrianglePacking.Multipartite
import PaperLib.Combinatorics.TrianglePacking.ZykovSymmetrization
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Simplicial Turán Results and Concluding Remarks

Asymptotic extremal theorems, Hajnal-family bounds, and hypergraph-clique reductions for Conlon,
Piga, and Schülke's *Simplicial Turán problems* (`arXiv:2310.01822`), formalized under standard
Lean axioms.

## Main declarations

- `balancedTripartiteSimplicialComplex`,
  `not_embeds_bollobasSimplicialComplex_balancedTripartiteSimplicialComplex`, `theorem_bollobas`.
- `fourSimplexPlusVertex`, `linkFourCycle17Complex`, `prop_hajnalFamily_five_two`,
  `familyExtremalNumber_hajnalFamily_five_two_le`.
- `observation_graphCliques`.
- `observation_cliques`, `extremalNumber_cliqueComplex_three_one`,
  `uniformGenExtremalNumber_one_two_three`, `not_observation_cliques_one_three`.

## Source correspondence

`main.tex`: Section 1 & Section 5, Section
6.

## Formalization Notes

- Observation 6.8 (`\label{obs:cliques}`, `main.tex:1397–1420` in `arXiv:2310.01822`): at `k = 1`,
  `t = 3` (`t ≥ k + 2`), `extremalNumber_cliqueComplex_three_one` (`= 4`),
  `uniformGenExtremalNumber_one_two_three` (`= 1`), and `not_observation_cliques_one_three` show
  why `2 ≤ k` is required (`observation_cliques`; see `README.md#formalization-notes`).
-/

public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2310_01822

/-! ### 1. Shared Complex, Counting, and Binomial Helpers -/

private lemma ofGenerators_isEmbed_of_forall {W V : Type*} [DecidableEq W] [DecidableEq V]
    {G : Finset (Finset W)} {H : SimplicialComplex V} {f : W → V}
    (hinj : Function.Injective f) (hG : ∀ g ∈ G, g.image f ∈ H.faces) :
    (SimplicialComplex.ofGenerators G).IsEmbed H f :=
  ⟨hinj, fun _ he ↦ let ⟨g, hg, hsub⟩ := SimplicialComplex.mem_ofGenerators_iff.mp he
    H.subset_mem (Finset.image_subset_image hsub) (hG g hg)⟩

private lemma edgeCount_eq_sum_layerCount_of_le {n : ℕ}
    (H : SimplicialComplex (Fin n)) (d : ℕ) (hd : ∀ e ∈ H.faces, #e ≤ d) :
    H.edgeCount = ∑ k ∈ Finset.range (d + 1), H.layerCount k := by
  let M := max n d
  have h1 : ∑ k ∈ Finset.range (n + 1), H.layerCount k =
      ∑ k ∈ Finset.range (M + 1), H.layerCount k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact H.layerCount_eq_zero_of_gt_card (by rw [Fintype.card_fin]; omega)
  have h2 : ∑ k ∈ Finset.range (d + 1), H.layerCount k =
      ∑ k ∈ Finset.range (M + 1), H.layerCount k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [SimplicialComplex.layerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hcard; have := hd e he; omega
  rw [H.edgeCount_eq_sum_layerCount, Fintype.card_fin] at *
  exact h1.trans h2.symm

private lemma nat_choose_le_pow (n i : ℕ) : n.choose i ≤ n ^ i := by
  have hprod : n.descFactorial i ≤ n ^ i := by
    rw [Nat.descFactorial_eq_prod_range]
    calc ∏ j ∈ Finset.range i, (n - j)
        ≤ ∏ _j ∈ Finset.range i, n := Finset.prod_le_prod fun j _ ↦ Nat.sub_le n j
      _ = n ^ i := by rw [Finset.prod_const, Finset.card_range]
  have hfac : n.choose i ≤ i.factorial * n.choose i :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos i)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at hfac
  exact hfac.trans hprod

private lemma cast_choose_three (n : ℕ) :
    (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · simp
  · simp [show Nat.choose 1 3 = 0 by decide]
  · have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h1
      simp only [Nat.factorial] at h1; nlinarith
    have hreal : (6 * (n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [hn, (by omega : 1 ≤ n)] at hreal; linarith

private lemma tendsto_range_prod_one_sub (t : ℕ) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [Finset.prod_range_succ]
    simpa only [mul_one, sub_zero] using
      ih.mul ((tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).const_sub 1)

private lemma tendsto_choose_div_pow (t : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose t : ℝ) / (n : ℝ) ^ t)
      atTop (𝓝 ((t.factorial : ℝ)⁻¹)) := by
  have hfac := (tendsto_range_prod_one_sub t).const_mul (t.factorial : ℝ)⁻¹
  rw [mul_one] at hfac
  refine hfac.congr' ?_
  filter_upwards [eventually_ge_atTop (max t 1)] with n hn
  have hnt : t ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdesc_nat : t.factorial * n.choose t = ∏ i ∈ Finset.range t, (n - i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hdesc_real : (t.factorial : ℝ) * (n.choose t : ℝ) =
      ∏ i ∈ Finset.range t, ((n : ℝ) - (i : ℝ)) := by
    have hcast : ((t.factorial * n.choose t : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range t, (n - i) : ℕ) : ℝ) := congrArg Nat.cast hdesc_nat
    push_cast at hcast
    rw [hcast]
    exact Finset.prod_congr rfl fun i hi ↦ Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hnt)
  have hdiv_prod : (∏ i ∈ Finset.range t, ((n : ℝ) - (i : ℝ))) / (n : ℝ) ^ t =
      ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (n : ℝ)) := by
    have hpow : (n : ℝ) ^ t = ∏ _i ∈ Finset.range t, (n : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [sub_div, div_self hn_pos.ne']
  have hfac_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  rw [← hdiv_prod, ← hdesc_real]
  field_simp [hfac_ne]

private lemma card_filter_mod_eq_ge (n m : ℕ) (hm : 0 < m) (r : Fin m) :
    n / m ≤ #(Finset.univ.filter fun x : Fin n ↦ x.val % m = r.val) := by
  let f : Fin (n / m) → Fin n := fun q ↦ ⟨m * q.val + r.val, by
    have hq := q.isLt; have hr := r.isLt
    have h1 : m * q.val + r.val < m * (n / m) := by nlinarith
    exact h1.trans_le (Nat.mul_div_le n m)⟩
  have hinj : Function.Injective f := fun q₁ q₂ hEq ↦ by
    apply Fin.ext
    have hval := congrArg Fin.val hEq
    dsimp [f] at hval
    exact Nat.eq_of_mul_eq_mul_left hm (by omega)
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter fun x : Fin n ↦ x.val % m = r.val := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [f]; rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  calc n / m = #(Finset.univ : Finset (Fin (n / m))) := (Fintype.card_fin _).symm
    _ = #(Finset.univ.image f) := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ #(Finset.univ.filter fun x : Fin n ↦ x.val % m = r.val) := Finset.card_le_card hsub

/-- The balanced complete `m`-partite `k`-uniform hypergraph on `Fin n`, whose edges are all
`k`-subsets with pairwise distinct vertex residues modulo `m`. -/
def balancedPartiteUniform (k n m : ℕ) : TauCeti.UniformHypergraph k (Fin n) where
  edges := (Finset.univ.powersetCard k).filter fun e ↦
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % m ≠ y.val % m
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private lemma mem_balancedPartiteUniform_edges_iff {k n m : ℕ} {e : Finset (Fin n)} :
    e ∈ (balancedPartiteUniform k n m).edges ↔
      #e = k ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % m ≠ y.val % m := by
  simp [balancedPartiteUniform]

private lemma card_transversal_powerset_ge (k n m : ℕ) (hm : 0 < m) :
    (n / m) ^ m ≤
      #(((Finset.univ : Finset (Fin n)).powersetCard m).filter
        fun S ↦ S.powersetCard k ⊆ (balancedPartiteUniform k n m).edges) := by
  let P : Fin m → Finset (Fin n) := fun r ↦
    Finset.univ.filter fun x : Fin n ↦ x.val % m = r.val
  let T : Finset (Fin m → Fin n) := Fintype.piFinset P
  let mkSet : (Fin m → Fin n) → Finset (Fin n) := fun g ↦ Finset.univ.image g
  have hg_inj : ∀ g ∈ T, Function.Injective g := fun g hg r₁ r₂ hEq ↦ by
    have h1 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg r₁)).2
    have h2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg r₂)).2
    rw [hEq] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hmap_sub : T.image mkSet ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard m).filter
        fun S ↦ S.powersetCard k ⊆ (balancedPartiteUniform k n m).edges := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨g, hg, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ (hg_inj g hg), Finset.card_univ, Fintype.card_fin]
    · intro e he
      rcases Finset.mem_powersetCard.mp he with ⟨heSub, heCard⟩
      refine mem_balancedPartiteUniform_edges_iff.mpr ⟨heCard, fun x hx y hy hxy ↦ ?_⟩
      rcases Finset.mem_image.mp (heSub hx) with ⟨rx, _, rfl⟩
      rcases Finset.mem_image.mp (heSub hy) with ⟨ry, _, rfl⟩
      have hrx_ry : rx ≠ ry := fun h ↦ hxy (congrArg g h)
      have hx_mod := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg rx)).2
      have hy_mod := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg ry)).2
      rw [hx_mod, hy_mod]
      exact Fin.val_injective.ne hrx_ry
  have hmk_inj : Set.InjOn mkSet (T : Set (Fin m → Fin n)) := fun g₁ hg₁ g₂ hg₂ hEq ↦ by
    funext r
    have hmem : g₁ r ∈ mkSet g₂ := hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
    rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
    have h1 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg₁ r)).2
    have h2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg₂ r')).2
    have hrr' : r = r' := Fin.ext (by rw [← h1, ← h2, hr'])
    subst hrr'; exact hr'.symm
  have hcard_T : (n / m) ^ m ≤ #T := by
    rw [Fintype.card_piFinset]
    calc (n / m) ^ m = ∏ _r : Fin m, (n / m) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ r : Fin m, #(P r) := Finset.prod_le_prod
          fun r _ ↦ card_filter_mod_eq_ge n m hm r
  exact hcard_T.trans ((Finset.card_image_of_injOn hmk_inj).symm.trans_le
    (Finset.card_le_card hmap_sub))

/-! ### 2. Section 5: Asymptotic Extremal Number of the Bollobás Complex -/

/-- The `2`-dimensional balanced tripartite simplicial complex on `Fin n` whose faces are all
subsets of size at most `3` intersecting each residue class modulo `3` in at most one vertex. -/
def balancedTripartiteSimplicialComplex (n : ℕ) : SimplicialComplex (Fin n) where
  faces := Finset.univ.filter fun e : Finset (Fin n) ↦
    #e ≤ 3 ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % 3 ≠ y.val % 3
  isLowerSet a b hba ha := by
    rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, (Finset.card_le_card hba).trans ha.2.1,
      fun x hx y hy hxy ↦ ha.2.2 x (hba hx) y (hba hy) hxy⟩

/-- Membership characterization for `balancedTripartiteSimplicialComplex`. -/
@[simp, grind =]
lemma mem_balancedTripartiteSimplicialComplex_faces_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (balancedTripartiteSimplicialComplex n).faces ↔
      #e ≤ 3 ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % 3 ≠ y.val % 3 := by
  simp [balancedTripartiteSimplicialComplex]

private lemma layer_three_balancedTripartiteSimplicialComplex (n : ℕ) :
    (balancedTripartiteSimplicialComplex n).layer 3 =
      TauCeti.UniformHypergraph.balancedTripartite3 n := by
  ext e
  rw [SimplicialComplex.mem_layer_edges_iff,
    TauCeti.UniformHypergraph.mem_balancedTripartite3_edges_iff,
    mem_balancedTripartiteSimplicialComplex_faces_iff]
  exact ⟨fun ⟨⟨_, hmod⟩, hcard⟩ ↦ ⟨hcard, hmod⟩, fun ⟨hcard, hmod⟩ ↦ ⟨⟨hcard.le, hmod⟩, hcard⟩⟩

/-- `balancedTripartiteSimplicialComplex n` is free of `bollobasSimplicialComplex`. -/
theorem not_embeds_bollobasSimplicialComplex_balancedTripartiteSimplicialComplex (n : ℕ) :
    ¬ bollobasSimplicialComplex.Embeds (balancedTripartiteSimplicialComplex n) := by
  rw [embeds_bollobasSimplicialComplex_iff]
  rintro ⟨f, hinj, h012, h123, h03⟩
  have hmod : ∀ i j : Fin 4, i ≠ j → (f i).val % 3 ≠ (f j).val % 3 := by
    intro i j hij
    have hpair_mem : ({f i, f j} : Finset (Fin n)) ∈
        (balancedTripartiteSimplicialComplex n).faces := by
      have hsub : ({f i, f j} : Finset (Fin n)) ⊆ {f 0, f 1, f 2} ∨
          ({f i, f j} : Finset (Fin n)) ⊆ {f 1, f 2, f 3} ∨
          ({f i, f j} : Finset (Fin n)) ⊆ {f 0, f 3} := by
        fin_cases i <;> fin_cases j <;> simp_all [Finset.insert_subset_iff]
      rcases hsub with h | h | h
      · exact (balancedTripartiteSimplicialComplex n).subset_mem h h012
      · exact (balancedTripartiteSimplicialComplex n).subset_mem h h123
      · exact (balancedTripartiteSimplicialComplex n).subset_mem h h03
    exact (mem_balancedTripartiteSimplicialComplex_faces_iff.mp hpair_mem).2
      (f i) (by simp) (f j) (by simp) (hinj.ne hij)
  let c : Fin 4 → Fin 3 := fun i ↦ ⟨(f i).val % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i, _, j, _, hij, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by decide : #(Finset.univ : Finset (Fin 3)) < #(Finset.univ : Finset (Fin 4)))
    (fun i _ ↦ Finset.mem_univ (c i))
  exact hmod i j hij (congrArg Fin.val hc)

/-- Asymptotic extremal number of the Bollobás simplicial complex (`2 / 9 ± ε` times
`n.choose 3`). -/
theorem theorem_bollobas (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((2 / 9 : ℝ) - ε) * (n.choose 3 : ℝ) ≤
          (SimplicialComplex.extremalNumber n bollobasSimplicialComplex : ℝ) ∧
        (SimplicialComplex.extremalNumber n bollobasSimplicialComplex : ℝ) ≤
          ((2 / 9 : ℝ) + ε) * (n.choose 3 : ℝ) := by
  have hlim := TauCeti.UniformHypergraph.tendsto_balancedTripartiteCount_div_choose
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₁, hN₁⟩ := hlim ε hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((1200 : ℝ) / ε)
  refine ⟨max (max N₁ N₂) 4, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hdist := hN₁ n hn1
    rw [Real.dist_eq, abs_lt] at hdist
    have hch_pos : (0 : ℝ) < (n.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hcount_le : TauCeti.UniformHypergraph.balancedTripartiteCount n ≤
        SimplicialComplex.extremalNumber n bollobasSimplicialComplex := by
      have hc1 : TauCeti.UniformHypergraph.balancedTripartiteCount n =
          (balancedTripartiteSimplicialComplex n).layerCount 3 := by
        rw [← TauCeti.UniformHypergraph.card_edges_balancedTripartite3,
          ← layer_three_balancedTripartiteSimplicialComplex,
          SimplicialComplex.card_layer_edges_eq_layerCount]
      have hc2 : (balancedTripartiteSimplicialComplex n).layerCount 3 ≤
          (balancedTripartiteSimplicialComplex n).edgeCount :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hc3 := SimplicialComplex.edgeCount_le_extremalNumber
        (not_embeds_bollobasSimplicialComplex_balancedTripartiteSimplicialComplex n)
      rw [Fintype.card_fin] at hc3
      exact hc1 ▸ hc2.trans hc3
    have hmul : ((2 / 9 : ℝ) - ε) * (n.choose 3 : ℝ) ≤
        (TauCeti.UniformHypergraph.balancedTripartiteCount n : ℝ) := by
      have hsub : (2 / 9 : ℝ) - ε ≤
          (TauCeti.UniformHypergraph.balancedTripartiteCount n : ℝ) / (n.choose 3 : ℝ) := by
        linarith
      exact (le_div_iff₀ hch_pos).mp hsub
    exact hmul.trans (Nat.cast_le.mpr hcount_le)
  · have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hne : bollobasSimplicialComplex.faces.Nonempty :=
      ⟨{0, 1, 2}, SimplicialComplex.mem_ofGenerators_of_mem (by simp)⟩
    obtain ⟨H, hHfree, hHcard⟩ :=
      SimplicialComplex.exists_not_embeds_edgeCount_eq_extremalNumber (n := n) hne
    rw [← hHcard]
    by_contra! hgt
    have hle3 : ∀ e ∈ H.faces, #e ≤ 3 := fun e he ↦ by
      by_contra! hge4
      obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #e)
      let eqv : Fin 4 ≃ s := (Fintype.equivFinOfCardEq (by simp [hsCard])).symm
      let f : Fin 4 → Fin n := Subtype.val ∘ eqv
      have hinj : Function.Injective f := Subtype.val_injective.comp eqv.injective
      have hmem : ∀ A : Finset (Fin 4), A.image f ∈ H.faces := fun A ↦
        H.subset_mem (fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ (eqv i).2)
          (H.subset_mem hsSub he)
      refine hHfree ((embeds_bollobasSimplicialComplex_iff H).mpr ⟨f, hinj, ?_, ?_, ?_⟩)
      · simpa [Finset.image_insert] using hmem {0, 1, 2}
      · simpa [Finset.image_insert] using hmem {1, 2, 3}
      · simpa [Finset.image_insert] using hmem {0, 3}
    have hsum : H.edgeCount =
        H.layerCount 0 + H.layerCount 1 + H.layerCount 2 + H.layerCount 3 := by
      rw [edgeCount_eq_sum_layerCount_of_le H 3 hle3]
      simp [Finset.sum_range_succ, add_assoc]
    have hnR4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hch3_ge : (n : ℝ) ^ 3 / 24 ≤ (n.choose 3 : ℝ) := by
      rw [cast_choose_three]
      have h1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      have h2 : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by linarith
      have h0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
      have hm1 : (n : ℝ) * ((n : ℝ) / 2) ≤ (n : ℝ) * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left h1 h0
      have hm2 : (n : ℝ) * ((n : ℝ) / 2) * ((n : ℝ) / 2) ≤
          (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
        mul_le_mul hm1 h2 (by positivity) (mul_nonneg h0 (by linarith))
      linarith
    have hn_gt : (1200 : ℝ) / ε < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hn2)
    have h25_lt : 25 * (n : ℝ) ^ 2 < (ε / 2) * (n.choose 3 : ℝ) := by
      have hεn : (1200 : ℝ) < ε * (n : ℝ) := by
        have h := (div_lt_iff₀ hε).mp hn_gt; linarith
      have hpow : 1200 * (n : ℝ) ^ 2 < ε * (n : ℝ) ^ 3 := by
        have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
        calc 1200 * (n : ℝ) ^ 2 < (ε * (n : ℝ)) * (n : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right hεn hn2_pos
          _ = ε * (n : ℝ) ^ 3 := by ring
      have h24 : 25 * (n : ℝ) ^ 2 < (ε / 2) * ((n : ℝ) ^ 3 / 24) := by linarith
      exact h24.trans_le (mul_le_mul_of_nonneg_left hch3_ge (by positivity))
    have hlow_nat : H.layerCount 0 + H.layerCount 1 + H.layerCount 2 ≤ n ^ 2 := by
      have hc0 : H.layerCount 0 ≤ 1 := H.layerCount_zero_le_one
      have hc1 : H.layerCount 1 ≤ n := by simpa using H.layerCount_le_choose 1
      have hc2 : H.layerCount 2 ≤ n.choose 2 := by simpa using H.layerCount_le_choose 2
      have hch2 : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, mul_comm 2 _]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      nlinarith [Nat.sub_le n 1]
    have hlow_lt : ((H.layerCount 0 + H.layerCount 1 + H.layerCount 2 : ℕ) : ℝ) <
        (ε / 2) * (n.choose 3 : ℝ) := by
      have h1 : ((H.layerCount 0 + H.layerCount 1 + H.layerCount 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast hlow_nat
      nlinarith
    have hH_cast : (H.edgeCount : ℝ) =
        ((H.layerCount 0 + H.layerCount 1 + H.layerCount 2 : ℕ) : ℝ) + (H.layerCount 3 : ℝ) := by
      exact_mod_cast hsum
    have hL3_gt : (2 / 9 : ℝ) * (n.choose 3 : ℝ) + 25 * (n : ℝ) ^ 2 <
        (#(H.layer 3).edges : ℝ) := by
      rw [SimplicialComplex.card_layer_edges_eq_layerCount]; linarith
    have hupper := by
      open TauCeti.UniformHypergraph in
      exact card_edges_le_two_ninths_choose_three_add_of_not_embeds_generalizedTriangle
        (H.layer 3)
    rw [Fintype.card_fin] at hupper
    have hF5 : TauCeti.UniformHypergraph.generalizedTriangle.Embeds (H.layer 3) := by
      by_contra hnf5; linarith [hupper hnf5]
    obtain ⟨a, b, c, d, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3⟩ :=
      (TauCeti.UniformHypergraph.embeds_generalizedTriangle_iff (H.layer 3)).mp hF5
    let f : Fin 4 → Fin n := ![c, a, b, d]
    have hinj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
        first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
    have h1' : ({c, a, b} : Finset (Fin n)) ∈ H.faces := by
      have hmem := (SimplicialComplex.mem_layer_edges_iff.mp h1).1
      rwa [show ({c, a, b} : Finset (Fin n)) = {a, b, c} by ext x; simp; tauto]
    have h2' : ({a, b, d} : Finset (Fin n)) ∈ H.faces :=
      (SimplicialComplex.mem_layer_edges_iff.mp h2).1
    have h3' : ({c, d} : Finset (Fin n)) ∈ H.faces :=
      H.subset_mem (by simp [Finset.insert_subset_iff])
        (SimplicialComplex.mem_layer_edges_iff.mp h3).1
    exact hHfree ((embeds_bollobasSimplicialComplex_iff H).mpr ⟨f, hinj, h1', h2', h3'⟩)

/-! ### 3. Section 6: Hajnal's Family $\mathcal{F}(5, 2)$ and $LC_4^{(3)}$ Reduction -/

/-- A `4`-simplex `{0, 1, 2, 3}` together with a disjoint singleton vertex `{4}`, having `17`
faces in `Fin 5`. -/
def fourSimplexPlusVertex : SimplicialComplex (Fin 5) :=
  SimplicialComplex.ofGenerators {{0, 1, 2, 3}, {4}}

/-- `fourSimplexPlusVertex` belongs to `hajnalFamily 5 2` (`17` faces). -/
theorem fourSimplexPlusVertex_mem_hajnalFamily : fourSimplexPlusVertex ∈ hajnalFamily 5 2 := by
  rw [mem_hajnalFamily_iff, SimplicialComplex.edgeCount_def, fourSimplexPlusVertex]
  decide

private lemma embeds_fourSimplexPlusVertex_of_card_four {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V} {e : Finset V} (heH : e ∈ H.faces) (he4 : 4 ≤ #e)
    {v : V} (hv_not : v ∉ e) (hv_sing : ({v} : Finset V) ∈ H.faces) :
    fourSimplexPlusVertex.Embeds H := by
  obtain ⟨e', he'Sub, he'Card⟩ := Finset.exists_subset_card_eq he4
  let eqv : Fin 4 ≃ e' := (Fintype.equivFinOfCardEq (by simp [he'Card])).symm
  let f : Fin 5 → V := fun i ↦ if hi : i.val < 4 then (eqv ⟨i.val, hi⟩).1 else v
  have hinj : Function.Injective f := fun i j hij ↦ by
    dsimp only [f] at hij
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4 <;>
      simp only [hi, hj, ↓reduceDIte] at hij
    · have hEq : (⟨i.val, hi⟩ : Fin 4) = ⟨j.val, hj⟩ := eqv.injective (Subtype.ext hij)
      exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hEq)
    · exact absurd (hij ▸ he'Sub (eqv ⟨i.val, hi⟩).2) hv_not
    · exact absurd (hij.symm ▸ he'Sub (eqv ⟨j.val, hj⟩).2) hv_not
    · exact Fin.ext (by omega)
  refine ⟨f, ofGenerators_isEmbed_of_forall hinj fun g hg ↦ ?_⟩
  rcases (by simpa using hg : g = {0, 1, 2, 3} ∨ g = {4}) with rfl | rfl
  · refine H.subset_mem (he'Sub.trans' fun x hx ↦ ?_) heH
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi4 : i.val < 4 := by
      rcases (by simpa using hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        decide
    simp [f, hi4]
  · simpa [f] using hv_sing

/-- A `17`-face simplicial complex on `Fin 5` obtained from a `4`-cycle in the link of `0`
(`{0,1,2}`, `{0,2,3}`, `{0,3,4}`, and `{1,4}`). -/
def linkFourCycle17Complex : SimplicialComplex (Fin 5) :=
  SimplicialComplex.ofGenerators {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {1, 4}}

/-- `linkFourCycle17Complex` belongs to `hajnalFamily 5 2` (`17` faces). -/
theorem linkFourCycle17Complex_mem_hajnalFamily : linkFourCycle17Complex ∈ hajnalFamily 5 2 := by
  rw [mem_hajnalFamily_iff, SimplicialComplex.edgeCount_def, linkFourCycle17Complex]
  decide

private lemma embeds_linkFourCycle17Complex_of_linkFourCycle {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V} {f : Fin 5 → V} (hinj : Function.Injective f)
    (h12 : ({f 0, f 1, f 2} : Finset V) ∈ H.faces)
    (h23 : ({f 0, f 2, f 3} : Finset V) ∈ H.faces)
    (h34 : ({f 0, f 3, f 4} : Finset V) ∈ H.faces)
    (h41 : ({f 0, f 4, f 1} : Finset V) ∈ H.faces) :
    linkFourCycle17Complex.Embeds H := by
  refine ⟨f, ofGenerators_isEmbed_of_forall hinj fun g hg ↦ ?_⟩
  rcases (by simpa using hg :
      g = {0, 1, 2} ∨ g = {0, 2, 3} ∨ g = {0, 3, 4} ∨ g = {1, 4}) with
    rfl | rfl | rfl | rfl
  · simpa [Finset.image_insert] using h12
  · simpa [Finset.image_insert] using h23
  · simpa [Finset.image_insert] using h34
  · simpa [Finset.image_insert] using
      H.subset_mem (by simp [Finset.insert_subset_iff]) h41

/-- Upper bound `\mathrm{ex}(n, \mathcal{F}(5, 2)) \le \frac{1}{2}(n^{5/2} + 3n^2)` for all
`n ≥ 5`. -/
theorem prop_hajnalFamily_five_two (n : ℕ) (hn : 5 ≤ n) :
    (SimplicialComplex.familyExtremalNumber n (hajnalFamily 5 2) : ℝ) ≤
      (1 / 2 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 2) + 3 * (n : ℝ) ^ 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hle : SimplicialComplex.familyExtremalNumber 5 (hajnalFamily 5 2) ≤ 32 := by
      rw [SimplicialComplex.familyExtremalNumber_def]
      refine csSup_le ⟨0, SimplicialComplex.emptySimplicialComplex (Fin 5),
        fun F hF ↦ SimplicialComplex.not_embeds_emptySimplicialComplex_of_nonempty
          (nonempty_faces_of_mem_hajnalFamily hF), rfl⟩ ?_
      rintro m ⟨H, _, rfl⟩
      simpa using H.edgeCount_le_two_pow
    have hrhs : (32 : ℝ) ≤
        (1 / 2 : ℝ) * (((5 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) + 3 * ((5 : ℕ) : ℝ) ^ 2) := by
      have hsq : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hr5 : (5 : ℝ) ^ ((5 : ℝ) / 2) = 25 * Real.sqrt 5 := by
        rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          show (5 : ℝ) ^ (2 : ℝ) = 25 by norm_num, ← Real.sqrt_eq_rpow]
      rw [Nat.cast_ofNat, hr5]; norm_num; linarith
    exact (Nat.cast_le.mpr hle).trans hrhs
  | succ n hn ih =>
    obtain ⟨H, hHfree, hHcard⟩ :=
      SimplicialComplex.exists_not_embeds_edgeCount_eq_familyExtremalNumber (n := n + 1)
        fun _ hF ↦ nonempty_faces_of_mem_hajnalFamily hF
    rw [← hHcard]
    by_contra! hgt
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm6 : (6 : ℝ) ≤ m := by
      simp only [m]; exact_mod_cast (by omega : 6 ≤ n + 1)
    have hm_pos : 0 < m := by linarith
    have hn_eq : (n : ℝ) = m - 1 := by simp [m]
    have hdeg_gt : ∀ v : Fin (n + 1),
        (1 / 2 : ℝ) * (m ^ ((3 : ℝ) / 2) + 3 * m - 2) < (H.vertDegree v : ℝ) := by
      intro v
      by_contra! hdv
      have hdel_free : ∀ F ∈ hajnalFamily 5 2, ¬ F.Embeds (H.deleteVert v) := fun F hF hE ↦
        hHfree F hF hE.of_induce
      have hdel_le := SimplicialComplex.edgeCount_le_familyExtremalNumber hdel_free
      have hcard_erase : Fintype.card ↥(Finset.univ.erase v) = n := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin]
        omega
      rw [hcard_erase] at hdel_le
      have hdel_real : ((H.deleteVert v).edgeCount : ℝ) ≤
          (1 / 2 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 2) + 3 * (n : ℝ) ^ 2) :=
        (Nat.cast_le.mpr hdel_le).trans ih
      have hsplit : (H.edgeCount : ℝ) ≤
          ((H.deleteVert v).edgeCount : ℝ) + (H.vertDegree v : ℝ) + 1 := by
        exact_mod_cast H.edgeCount_le_deleteVert_add_vertDegree_add_one v
      have hrpow_diff : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ m ^ ((5 : ℝ) / 2) - m ^ ((3 : ℝ) / 2) := by
        have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ m ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
        have hn52 : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
        have hm52 : m ^ ((5 : ℝ) / 2) = m * m ^ ((3 : ℝ) / 2) := by
          rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
        have hmul := mul_le_mul_of_nonneg_left h32 (Nat.cast_nonneg n)
        have hfact : m * m ^ ((3 : ℝ) / 2) - m ^ ((3 : ℝ) / 2) = (n : ℝ) * m ^ ((3 : ℝ) / 2) := by
          rw [hn_eq]; ring
        linarith
      have hsq_diff : 3 * (n : ℝ) ^ 2 ≤ 3 * m ^ 2 - 3 * m := by rw [hn_eq]; nlinarith
      linarith
    have hsing : ∀ v : Fin (n + 1), ({v} : Finset (Fin (n + 1))) ∈ H.faces := fun v ↦ by
      have hm32 : 0 ≤ m ^ ((3 : ℝ) / 2) := by positivity
      have hpos_deg : 0 < H.vertDegree v :=
        Nat.cast_pos.mp (by linarith [hdeg_gt v] : (0 : ℝ) < (H.vertDegree v : ℝ))
      rw [SimplicialComplex.vertDegree_def, Finset.card_pos] at hpos_deg
      rcases hpos_deg with ⟨e, he⟩
      exact H.subset_mem (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp he).2.1)
        (Finset.mem_filter.mp he).1
    have hle3 : ∀ e ∈ H.faces, #e ≤ 3 := fun e he ↦ by
      by_contra! hge4
      obtain ⟨e', he'Sub, he'Card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #e)
      have hsdiff_ne : (Finset.univ \ e').Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ e'),
          Finset.card_univ, Fintype.card_fin, he'Card]
        omega
      rcases hsdiff_ne with ⟨v, hv⟩
      exact hHfree fourSimplexPlusVertex fourSimplexPlusVertex_mem_hajnalFamily
        (embeds_fourSimplexPlusVertex_of_card_four (H.subset_mem he'Sub he)
          (by omega) (Finset.mem_sdiff.mp hv).2 (hsing v))
    let v : Fin (n + 1) := 0
    have hdeg_split : H.vertDegree v = H.vertUniformDegree 2 v + H.vertUniformDegree 3 v :=
      H.vertDegree_eq_add_of_forall_card_le_three v hle3
    have hdeg2_le : H.vertUniformDegree 2 v ≤ n := by
      rw [← H.card_vertNeighbors_eq_vertUniformDegree]
      have hsub : H.vertNeighbors v ⊆ Finset.univ.erase v := fun w hw ↦
        Finset.mem_erase.mpr ⟨(SimplicialComplex.mem_vertNeighbors_iff.mp hw).1, Finset.mem_univ w⟩
      calc #(H.vertNeighbors v) ≤ #(Finset.univ.erase v) := Finset.card_le_card hsub
        _ = n := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin]; omega
    have hlink_gt : (1 / 2 : ℝ) * (m ^ ((3 : ℝ) / 2) + m) <
        ((H.linkGraph v).edgeFinset.card : ℝ) := by
      rw [H.card_linkGraph_edgeFinset v]
      have h1 : (H.vertDegree v : ℝ) =
          (H.vertUniformDegree 2 v : ℝ) + (H.vertUniformDegree 3 v : ℝ) := by
        exact_mod_cast hdeg_split
      have h2 : (H.vertUniformDegree 2 v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdeg2_le
      linarith [hdeg_gt v]
    have hcard_link : Fintype.card {w : Fin (n + 1) // w ≠ v} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    have hn_pos : 1 ≤ Fintype.card {w : Fin (n + 1) // w ≠ v} := by omega
    have hnot_free : ¬ (SimpleGraph.cycleGraph 4).Free (H.linkGraph v) := by
      intro hfree
      have hreiman := SimpleGraph.card_edgeFinset_le_reiman_of_free_cycleGraph_four hn_pos hfree
      rw [hcard_link] at hreiman
      have hsqrt_le : Real.sqrt (4 * (n : ℝ) - 3) ≤ 2 * Real.sqrt (n : ℝ) := by
        calc Real.sqrt (4 * (n : ℝ) - 3) ≤ Real.sqrt (4 * (n : ℝ)) :=
              Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt (n : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      have hn32 : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by linarith), Real.rpow_one]
      have h32_le : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ m ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
      have hreiman_bound : (n : ℝ) / 4 * (1 + Real.sqrt (4 * (n : ℝ) - 3)) ≤
          (1 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (n : ℝ) / 4 := by
        have hmul : (n : ℝ) / 4 * (1 + Real.sqrt (4 * (n : ℝ) - 3)) ≤
            (n : ℝ) / 4 * (1 + 2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    rw [SimpleGraph.Free, not_not] at hnot_free
    obtain ⟨c⟩ := hnot_free
    have hc_adj : ∀ i : Fin 4, (H.linkGraph v).Adj (c i) (c (i + 1)) := fun i ↦
      c.toHom.map_adj (by fin_cases i <;> decide : (SimpleGraph.cycleGraph 4).Adj i (i + 1))
    let f : Fin 5 → Fin (n + 1) := Fin.cons v (fun i : Fin 4 ↦ (c i).1)
    have hinj : Function.Injective f := fun i j hij ↦ by
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j => exact absurd hij.symm (c j).2
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (c i).2
        | succ j => exact congrArg Fin.succ (c.injective (Subtype.ext hij))
    exact hHfree linkFourCycle17Complex linkFourCycle17Complex_mem_hajnalFamily
      (embeds_linkFourCycle17Complex_of_linkFourCycle hinj
        (SimplicialComplex.linkGraph_adj.mp (hc_adj 0)).2
        (SimplicialComplex.linkGraph_adj.mp (hc_adj 1)).2
        (SimplicialComplex.linkGraph_adj.mp (hc_adj 2)).2
        (SimplicialComplex.linkGraph_adj.mp (hc_adj 3)).2)

/-- Reduction bound `\mathrm{ex}(n, \mathcal{F}(5, 2)) \le \mathrm{ex}^{(3)}(n, LC_4^{(3)}) +
\binom{n}{2} + n + 1` for all `n ≥ 5`. -/
theorem familyExtremalNumber_hajnalFamily_five_two_le (n : ℕ) (hn : 5 ≤ n) :
    SimplicialComplex.familyExtremalNumber n (hajnalFamily 5 2) ≤
      TauCeti.UniformHypergraph.extremalNumber 3 n linkFourCycle3Graph +
        n.choose 2 + n + 1 := by
  obtain ⟨H, hHfree, hHcard⟩ :=
    SimplicialComplex.exists_not_embeds_edgeCount_eq_familyExtremalNumber (n := n)
      fun _ hF ↦ nonempty_faces_of_mem_hajnalFamily hF
  rw [← hHcard]
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ H.faces
  have hsub_S : ∀ e ∈ H.faces, e ⊆ S := fun e he x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      H.subset_mem (Finset.singleton_subset_iff.mpr hx) he⟩
  by_cases hS4 : #S ≤ 4
  · have hH_le : H.edgeCount ≤ 16 := by
      calc H.edgeCount = #H.faces := rfl
        _ ≤ #S.powerset := Finset.card_le_card fun e he ↦ Finset.mem_powerset.mpr (hsub_S e he)
        _ = 2 ^ #S := Finset.card_powerset S
        _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hS4
        _ = 16 := by norm_num
    have hn5 : 16 ≤ n.choose 2 + n + 1 := by
      have hc : 10 ≤ n.choose 2 := (by decide : 10 = Nat.choose 5 2) ▸ Nat.choose_le_choose 2 hn
      omega
    omega
  · have hS5 : 5 ≤ #S := by omega
    have hle3 : ∀ e ∈ H.faces, #e ≤ 3 := fun e he ↦ by
      by_contra! hge4
      obtain ⟨e', he'Sub, he'Card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #e)
      have hsdiff_ne : (S \ e').Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter S e'
        have := Finset.card_le_card (Finset.inter_subset_right : S ∩ e' ⊆ e')
        omega
      rcases hsdiff_ne with ⟨v, hv⟩
      exact hHfree fourSimplexPlusVertex fourSimplexPlusVertex_mem_hajnalFamily
        (embeds_fourSimplexPlusVertex_of_card_four (H.subset_mem he'Sub he)
          (by omega) (Finset.mem_sdiff.mp hv).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2)
    have hLC_free : ¬ linkFourCycle3Graph.Embeds (H.layer 3) := fun hemb ↦ by
      obtain ⟨f, hinj, h12, h23, h34, h41⟩ := (embeds_linkFourCycle3Graph_iff (H.layer 3)).mp hemb
      exact hHfree linkFourCycle17Complex linkFourCycle17Complex_mem_hajnalFamily
        (embeds_linkFourCycle17Complex_of_linkFourCycle hinj
          (SimplicialComplex.mem_layer_edges_iff.mp h12).1
          (SimplicialComplex.mem_layer_edges_iff.mp h23).1
          (SimplicialComplex.mem_layer_edges_iff.mp h34).1
          (SimplicialComplex.mem_layer_edges_iff.mp h41).1)
    have hL3_le : H.layerCount 3 ≤
        TauCeti.UniformHypergraph.extremalNumber 3 n linkFourCycle3Graph := by
      simpa [SimplicialComplex.card_layer_edges_eq_layerCount] using
        TauCeti.UniformHypergraph.card_edges_le_extremalNumber hLC_free
    have hsum : H.edgeCount =
        H.layerCount 0 + H.layerCount 1 + H.layerCount 2 + H.layerCount 3 := by
      rw [edgeCount_eq_sum_layerCount_of_le H 3 hle3]
      simp [Finset.sum_range_succ, add_assoc]
    have h0 := H.layerCount_zero_le_one
    have h1 : H.layerCount 1 ≤ n := by simpa using H.layerCount_le_choose 1
    have h2 : H.layerCount 2 ≤ n.choose 2 := by simpa using H.layerCount_le_choose 2
    omega

/-! ### 4. Section 6: Graph Cliques $K(t + 1, 2)$ via Zykov Symmetrization -/

private lemma embeds_cliqueComplex_two_iff_not_cliqueFree {V : Type*} [DecidableEq V]
    (H : SimplicialComplex V) (t : ℕ) :
    (cliqueComplex (t + 1) 2).Embeds H ↔ ¬ H.skeletonGraph.CliqueFree (t + 1) := by
  constructor
  · rintro ⟨f, hinj, hfaces⟩ hcf
    refine hcf (Finset.univ.image f) ⟨fun u hu v hv huv ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ huv (congrArg f h)
      have hpair : ({i, j} : Finset (Fin (t + 1))) ∈ (cliqueComplex (t + 1) 2).faces :=
        SimplicialComplex.mem_ofGenerators_of_mem
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩)
      exact SimplicialComplex.skeletonGraph_adj.mpr
        ⟨huv, by simpa [Finset.image_insert] using hfaces {i, j} hpair⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro hncf
    rw [SimpleGraph.CliqueFree, not_forall] at hncf
    rcases hncf with ⟨K, hK⟩
    rw [not_not] at hK
    let eqv : Fin (t + 1) ≃ K := (Fintype.equivFinOfCardEq (by simp [hK.card_eq])).symm
    let f : Fin (t + 1) → V := Subtype.val ∘ eqv
    have hinj : Function.Injective f := Subtype.val_injective.comp eqv.injective
    refine ⟨f, ofGenerators_isEmbed_of_forall hinj fun g hg ↦ ?_⟩
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hg).2 with ⟨i, j, hij, rfl⟩
    have hadj : H.skeletonGraph.Adj (f i) (f j) :=
      hK.isClique (eqv i).2 (eqv j).2 (hinj.ne hij)
    simpa [Finset.image_insert] using (SimplicialComplex.skeletonGraph_adj.mp hadj).2

private noncomputable def cliqueSumBelow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) : ℕ := by
  classical exact ∑ r ∈ Finset.range d, #(G.cliqueFinset r)

private lemma cliqueLinearObjective_ones_eq_cast_cliqueSumBelow {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [hG : DecidableRel G.Adj] (d : ℕ) :
    G.cliqueLinearObjective d (fun _ ↦ 1) 0 = (cliqueSumBelow G d : ℝ) := by
  classical
  rw [SimpleGraph.cliqueLinearObjective_def, zero_add, cliqueSumBelow]
  push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_mul]; congr 2; ext s; simp [SimpleGraph.mem_cliqueFinset_iff]

private lemma edgeCount_le_cliqueSumBelow_of_not_embeds {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimplicialComplex V} {t : ℕ} (hfree : ¬ (cliqueComplex (t + 1) 2).Embeds H) :
    H.edgeCount ≤ cliqueSumBelow H.skeletonGraph (t + 1) := by
  classical
  have hcf : H.skeletonGraph.CliqueFree (t + 1) := fun s hs ↦
    hfree ((embeds_cliqueComplex_two_iff_not_cliqueFree H t).mpr fun h ↦ h s hs)
  have hcl : ∀ e ∈ H.faces, H.skeletonGraph.IsClique (e : Set V) := fun e he x hx y hy hxy ↦
    SimplicialComplex.skeletonGraph_adj.mpr ⟨hxy, H.subset_mem
      (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩) he⟩
  have hle_t : ∀ e ∈ H.faces, #e ≤ t := fun e he ↦ by
    by_contra! hge
    obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq (by omega : t + 1 ≤ #e)
    exact hcf s ⟨(hcl e he).subset hsSub, hsCard⟩
  have hsub : H.faces ⊆ (Finset.range (t + 1)).biUnion H.skeletonGraph.cliqueFinset := fun e he ↦
    Finset.mem_biUnion.mpr ⟨#e, Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_t e he)),
      SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hcl e he, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (t + 1) : Set ℕ)
      H.skeletonGraph.cliqueFinset := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ hij (by
      rw [← (SimpleGraph.mem_cliqueFinset_iff.mp hs₁).card_eq,
        ← (SimpleGraph.mem_cliqueFinset_iff.mp hs₂).card_eq])
  calc H.edgeCount = #H.faces := rfl
    _ ≤ #((Finset.range (t + 1)).biUnion H.skeletonGraph.cliqueFinset) := Finset.card_le_card hsub
    _ = ∑ r ∈ Finset.range (t + 1), #(H.skeletonGraph.cliqueFinset r) := Finset.card_biUnion hdisj
    _ = cliqueSumBelow H.skeletonGraph (t + 1) := by
      rw [cliqueSumBelow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; ext s; simp [SimpleGraph.mem_cliqueFinset_iff]

private lemma zykov_flip_strict {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {a b : Fin n} (hnab : ¬ G.Adj a b)
    (hlt : G.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) a <
      G.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) b) :
    cliqueSumBelow G (t + 1) < cliqueSumBelow (G.zykovSymmetrize {a} b) (t + 1) := by
  have hshift := SimpleGraph.cliqueLinearObjective_zykovSymmetrize_sub_eq
    (SimpleGraph.isIndepTwinSet_singleton G a) (fun h ↦ hnab h.symm) (t + 1) (fun _ ↦ 1) 0
  rw [Finset.card_singleton, Nat.cast_one, one_mul] at hshift
  rw [← Nat.cast_lt (α := ℝ), ← cliqueLinearObjective_ones_eq_cast_cliqueSumBelow G (t + 1),
    ← cliqueLinearObjective_ones_eq_cast_cliqueSumBelow (G.zykovSymmetrize {a} b) (t + 1)]
  linarith

private lemma zykov_completeMultipartite_maximizer (n t : ℕ) (ht : 3 ≤ t) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree (t + 1) ∧ G.IsCompleteMultipartite ∧
      ∀ H : SimpleGraph (Fin n), H.CliqueFree (t + 1) →
        cliqueSumBelow H (t + 1) ≤ cliqueSumBelow G (t + 1) := by
  classical
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun G ↦ G.CliqueFree (t + 1)
  have hS_ne : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, SimpleGraph.cliqueFree_bot (by omega)⟩⟩
  obtain ⟨G, hGS, hmax⟩ := Finset.exists_max_image S (fun G ↦ cliqueSumBelow G (t + 1)) hS_ne
  have hGcf : G.CliqueFree (t + 1) := (Finset.mem_filter.mp hGS).2
  refine ⟨G, hGcf, ?_, fun H hHcf ↦ hmax H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHcf⟩)⟩
  by_contra hnot_mp
  obtain ⟨y, x, z, hp3⟩ :=
    SimpleGraph.exists_isPathGraph3Compl_of_not_isCompleteMultipartite hnot_mp
  have hxz : G.Adj x z := hp3.adj
  have hnyx : ¬ G.Adj y x := hp3.not_adj_fst
  have hnyz : ¬ G.Adj y z := hp3.not_adj_snd
  have hnxy : ¬ G.Adj x y := fun h ↦ hnyx h.symm
  have hxy : x ≠ y := hp3.ne_fst.symm
  have hxz_ne : x ≠ z := hp3.fst_ne_snd
  by_cases hwx : G.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) y <
      G.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) x
  · exact absurd (zykov_flip_strict G hnyx hwx) (not_lt.mpr (hmax _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGcf.zykovSymmetrize {y} x⟩)))
  · by_cases hwz : G.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) y <
        G.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) z
    · exact absurd (zykov_flip_strict G hnyz hwz) (not_lt.mpr (hmax _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGcf.zykovSymmetrize {y} z⟩)))
    · have hle_x := le_of_not_gt hwx
      have hle_z := le_of_not_gt hwz
      let G₁ := G.zykovSymmetrize {x} y
      let G₂ := G₁.zykovSymmetrize {z} y
      have h1cf : G₁.CliqueFree (t + 1) := hGcf.zykovSymmetrize {x} y
      have h2cf : G₂.CliqueFree (t + 1) := h1cf.zykovSymmetrize {z} y
      have h1nadj_yz : ¬ G₁.Adj y z := by
        rw [SimpleGraph.zykovSymmetrize_adj,
          SimpleGraph.zykovCollapse_of_notMem (by simp [hxy.symm]),
          SimpleGraph.zykovCollapse_of_notMem (by simp [hxz_ne.symm])]
        exact fun h ↦ hnyz h.2
      have hshift1 := SimpleGraph.cliqueLinearObjective_zykovSymmetrize_sub_eq
        (SimpleGraph.isIndepTwinSet_singleton G x) hnyx (t + 1) (fun _ ↦ 1) 0
      have hshift2 := SimpleGraph.cliqueLinearObjective_zykovSymmetrize_sub_eq
        (SimpleGraph.isIndepTwinSet_singleton G₁ z) h1nadj_yz (t + 1) (fun _ ↦ 1) 0
      rw [Finset.card_singleton, Nat.cast_one, one_mul] at hshift1 hshift2
      have hvcc_y : ∀ r, G₁.vertexCliqueCount r y = G.vertexCliqueCount r y := fun r ↦ by
        rw [SimpleGraph.vertexCliqueCount_def, SimpleGraph.vertexCliqueCount_def]
        congr 1; ext s
        simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
        refine ⟨fun ⟨⟨hcl, hc⟩, hy⟩ ↦ ⟨⟨fun a ha b hb hab ↦ ?_, hc⟩, hy⟩,
          fun ⟨⟨hcl, hc⟩, hy⟩ ↦ ⟨⟨fun a ha b hb hab ↦ ?_, hc⟩, hy⟩⟩
        · have hax : a ≠ x := fun h ↦ by
            subst h
            exact SimpleGraph.not_adj_of_mem_zykovSymmetrize G (by simp) (by simp) (hcl ha hy hxy)
          have hbx : b ≠ x := fun h ↦ by
            subst h
            exact SimpleGraph.not_adj_of_mem_zykovSymmetrize G (by simp) (by simp) (hcl hb hy hxy)
          exact (SimpleGraph.zykovSymmetrize_adj_of_notMem G
            (by simp [hax]) (by simp [hbx])).mp (hcl ha hb hab)
        · have hax : a ≠ x := fun h ↦ by subst h; exact hnxy (hcl ha hy hxy)
          have hbx : b ≠ x := fun h ↦ by subst h; exact hnxy (hcl hb hy hxy)
          exact (SimpleGraph.zykovSymmetrize_adj_of_notMem G
            (by simp [hax]) (by simp [hbx])).mpr (hcl ha hb hab)
      have hz_sub : ∀ r,
          (G₁.cliqueFinset r).filter (z ∈ ·) ⊆ (G.cliqueFinset r).filter (z ∈ ·) := fun r s hs ↦ by
        simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
          at hs ⊢
        rcases hs with ⟨⟨hcl, hc⟩, hz⟩
        have hnx : x ∉ s := fun hx ↦ by
          have hadj1 := hcl hx hz hxz_ne
          rw [SimpleGraph.zykovSymmetrize_adj, SimpleGraph.zykovCollapse_of_mem (by simp),
            SimpleGraph.zykovCollapse_of_notMem (by simp [hxz_ne.symm])] at hadj1
          exact hnyz hadj1.2
        refine ⟨⟨fun a ha b hb hab ↦ ?_, hc⟩, hz⟩
        have ha_not : a ∉ ({x} : Finset (Fin n)) := Finset.notMem_singleton.mpr fun h ↦ hnx (h ▸ ha)
        have hb_not : b ∉ ({x} : Finset (Fin n)) := Finset.notMem_singleton.mpr fun h ↦ hnx (h ▸ hb)
        exact (SimpleGraph.zykovSymmetrize_adj_of_notMem G ha_not hb_not).mp (hcl ha hb hab)
      have hvcc_z_two : G₁.vertexCliqueCount 2 z + 1 ≤ G.vertexCliqueCount 2 z := by
        rw [SimpleGraph.vertexCliqueCount_def, SimpleGraph.vertexCliqueCount_def]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hz_sub 2)).mpr ?_)
        refine ⟨{x, z}, Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
          ⟨by simp [hxz], Finset.card_pair hxz_ne⟩, by simp⟩, ?_⟩
        intro hmem
        have hcl := ((SimpleGraph.mem_cliqueFinset_iff.mp
          (Finset.mem_filter.mp hmem).1).isClique (by simp) (by simp) hxz_ne)
        rw [SimpleGraph.zykovSymmetrize_adj, SimpleGraph.zykovCollapse_of_mem (by simp),
          SimpleGraph.zykovCollapse_of_notMem (by simp [hxz_ne.symm])] at hcl
        exact hnyz hcl.2
      have hwy_eq : G₁.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) y =
          G.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) y := by
        simp only [SimpleGraph.vertexCliqueLinearWeight_def, hvcc_y]
      have hwz_le : G₁.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) z + 1 ≤
          G.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) z := by
        have hsplit : ∀ (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
            K.vertexCliqueLinearWeight (t + 1) (fun _ ↦ 1) z = (K.vertexCliqueCount 2 z : ℝ) +
              ∑ r ∈ (Finset.range (t + 1)).erase 2, (K.vertexCliqueCount r z : ℝ) := fun K _ ↦ by
          rw [SimpleGraph.vertexCliqueLinearWeight_def, ← Finset.add_sum_erase
            (Finset.range (t + 1)) (fun r ↦ (1 : ℝ) * (K.vertexCliqueCount r z : ℝ))
            (Finset.mem_range.mpr (show 2 < t + 1 by omega)), one_mul]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ one_mul _
        rw [hsplit G₁, hsplit G]
        have hsum_le : ∑ r ∈ (Finset.range (t + 1)).erase 2, (G₁.vertexCliqueCount r z : ℝ) ≤
            ∑ r ∈ (Finset.range (t + 1)).erase 2, (G.vertexCliqueCount r z : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ Nat.cast_le.mpr (Finset.card_le_card (hz_sub r))
        have h2 : (G₁.vertexCliqueCount 2 z : ℝ) + 1 ≤ (G.vertexCliqueCount 2 z : ℝ) := by
          exact_mod_cast hvcc_z_two
        linarith
      have hlt_N : cliqueSumBelow G (t + 1) < cliqueSumBelow G₂ (t + 1) := by
        rw [← Nat.cast_lt (α := ℝ), ← cliqueLinearObjective_ones_eq_cast_cliqueSumBelow G (t + 1),
          ← cliqueLinearObjective_ones_eq_cast_cliqueSumBelow G₂ (t + 1)]
        linarith
      exact absurd hlt_N (not_lt.mpr (hmax G₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2cf⟩)))

private lemma cliqueSumBelow_le_of_isCompleteMultipartite {n t : ℕ} (ht : 3 ≤ t) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} (hcf : G.CliqueFree (t + 1)) (hmp : G.IsCompleteMultipartite) :
    (cliqueSumBelow G (t + 1) : ℝ) ≤
      ((n : ℝ) / (t : ℝ)) ^ t + (2 : ℝ) ^ t * (n : ℝ) ^ (t - 1) := by
  classical
  let ι := Quotient hmp.setoid
  let p : Fin n → ι := Quotient.mk hmp.setoid
  have hG_eq : G = SimpleGraph.comap p (⊤ : SimpleGraph ι) := by
    ext u v
    have hiff : p u = p v ↔ ¬ G.Adj u v := Quotient.eq (r := hmp.setoid)
    simp [SimpleGraph.comap_adj, hiff]
  have hr_le : Fintype.card ι ≤ t := by
    have hcf' : (SimpleGraph.comap p (⊤ : SimpleGraph ι)).CliqueFree (t + 1) := hG_eq ▸ hcf
    rw [SimpleGraph.cliqueFree_comap_top_iff] at hcf'
    have hall : Finset.univ.filter (fun i : ι ↦ (SimpleGraph.fiberFinset p i).Nonempty) =
        Finset.univ := Finset.filter_true_of_mem fun i _ ↦
      ⟨Quotient.out i, SimpleGraph.mem_fiberFinset_iff.mpr (Quotient.out_eq i)⟩
    rw [hall, Finset.card_univ] at hcf'; omega
  have hsum_card : ∑ i : ι, (SimpleGraph.fiberCard p i : ℝ) = (n : ℝ) := by
    exact_mod_cast (by simpa using SimpleGraph.sum_fiberCard_eq p :
      ∑ i : ι, SimpleGraph.fiberCard p i = n)
  have hclique_eq : ∀ k : ℕ, #(G.cliqueFinset k) =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ S, SimpleGraph.fiberCard p i :=
    fun k ↦ by
      have hcl : G.cliqueFinset k = (SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset k := by
        ext s; simp [SimpleGraph.mem_cliqueFinset_iff, ← hG_eq]
      rw [hcl, SimpleGraph.card_cliqueFinset_comap_top p k]
  have hlt_sum : ∑ k ∈ Finset.range t, (#(G.cliqueFinset k) : ℝ) ≤
      (2 : ℝ) ^ t * (n : ℝ) ^ (t - 1) := by
    have hterm : ∀ k ∈ Finset.range t,
        #(G.cliqueFinset k) ≤ t.choose k * n ^ (t - 1) := fun k hk ↦ by
      rw [hclique_eq k]
      have hk_lt : k < t := Finset.mem_range.mp hk
      have hprod_le : ∀ S ∈ (Finset.univ : Finset ι).powersetCard k,
          ∏ i ∈ S, SimpleGraph.fiberCard p i ≤ n ^ (t - 1) := fun S hS ↦ by
        have hfc : ∀ i ∈ S, SimpleGraph.fiberCard p i ≤ n := fun i _ ↦ by
          rw [SimpleGraph.fiberCard_def]
          exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin n)
        calc ∏ i ∈ S, SimpleGraph.fiberCard p i ≤ ∏ _i ∈ S, n := Finset.prod_le_prod hfc
          _ = n ^ #S := by rw [Finset.prod_const]
          _ = n ^ k := by rw [(Finset.mem_powersetCard.mp hS).2]
          _ ≤ n ^ (t - 1) := Nat.pow_le_pow_right hn (by omega)
      calc ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
              ∏ i ∈ S, SimpleGraph.fiberCard p i
          ≤ ∑ _S ∈ (Finset.univ : Finset ι).powersetCard k, n ^ (t - 1) :=
            Finset.sum_le_sum hprod_le
        _ = (Fintype.card ι).choose k * n ^ (t - 1) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
        _ ≤ t.choose k * n ^ (t - 1) :=
            Nat.mul_le_mul_right _ (Nat.choose_le_choose k hr_le)
    have hsum_nat : ∑ k ∈ Finset.range t, #(G.cliqueFinset k) ≤ 2 ^ t * n ^ (t - 1) := by
      calc ∑ k ∈ Finset.range t, #(G.cliqueFinset k)
          ≤ ∑ k ∈ Finset.range t, t.choose k * n ^ (t - 1) := Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range t, t.choose k) * n ^ (t - 1) := by rw [Finset.sum_mul]
        _ ≤ (∑ k ∈ Finset.range (t + 1), t.choose k) * n ^ (t - 1) :=
            Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset
              (Finset.range_mono (Nat.le_succ t)))
        _ = 2 ^ t * n ^ (t - 1) := by rw [Nat.sum_range_choose t]
    exact_mod_cast hsum_nat
  have ht_term : (#(G.cliqueFinset t) : ℝ) ≤ ((n : ℝ) / (t : ℝ)) ^ t := by
    rcases hr_le.lt_or_eq with hr_lt | hr_eq
    · have hemp : (Finset.univ : Finset ι).powersetCard t = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ]; exact hr_lt)
      have h0 : #(G.cliqueFinset t) = 0 := by rw [hclique_eq t, hemp, Finset.sum_empty]
      rw [h0, Nat.cast_zero]; positivity
    · have hpow : (Finset.univ : Finset ι).powersetCard t = {Finset.univ} := by
        simpa [← hr_eq] using Finset.powersetCard_self (Finset.univ : Finset ι)
      have hprod_eq : #(G.cliqueFinset t) = ∏ i : ι, SimpleGraph.fiberCard p i := by
        rw [hclique_eq t, hpow, Finset.sum_singleton]
      rw [hprod_eq, Nat.cast_prod]
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hw_sum : ∑ _i ∈ (Finset.univ : Finset ι), (1 : ℝ) / (t : ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, hr_eq, nsmul_eq_mul]; field_simp [ht_pos.ne']
      have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset ι)
        (fun _ ↦ (1 : ℝ) / (t : ℝ)) (fun i ↦ (SimpleGraph.fiberCard p i : ℝ))
        (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ Nat.cast_nonneg _)
      have harith : ∑ i : ι, ((1 : ℝ) / (t : ℝ)) * (SimpleGraph.fiberCard p i : ℝ) =
          (n : ℝ) / (t : ℝ) := by
        rw [← Finset.mul_sum, hsum_card, one_div, div_eq_inv_mul]
      rw [harith] at hamgm
      have hpow_le := pow_le_pow_left₀
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hamgm t
      have hlhs : (∏ i : ι, (SimpleGraph.fiberCard p i : ℝ) ^ ((1 : ℝ) / (t : ℝ))) ^ t =
          ∏ i : ι, (SimpleGraph.fiberCard p i : ℝ) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          one_div_mul_cancel ht_pos.ne', Real.rpow_one]
      exact hlhs ▸ hpow_le
  have hsum_all : (cliqueSumBelow G (t + 1) : ℝ) =
      ∑ k ∈ Finset.range t, (#(G.cliqueFinset k) : ℝ) + (#(G.cliqueFinset t) : ℝ) := by
    rw [cliqueSumBelow]
    push_cast
    rw [Finset.sum_range_succ]
  rw [hsum_all]; linarith

private lemma balancedMultipartite_lower_bound (n t : ℕ) (ht : 3 ≤ t) :
    ((n / t : ℕ) ^ t) ≤ SimplicialComplex.extremalNumber n (cliqueComplex (t + 1) 2) := by
  let H : SimplicialComplex (Fin n) :=
    SimplicialComplex.ofGenerators ((Finset.univ.powersetCard t).filter fun e ↦
      ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % t ≠ y.val % t)
  have hH_free : ¬ (cliqueComplex (t + 1) 2).Embeds H := by
    rintro ⟨f, hinj, hfaces⟩
    have hmod : ∀ i j : Fin (t + 1), i ≠ j → (f i).val % t ≠ (f j).val % t := fun i j hij ↦ by
      have hpair : ({i, j} : Finset (Fin (t + 1))) ∈ (cliqueComplex (t + 1) 2).faces :=
        SimplicialComplex.mem_ofGenerators_of_mem
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩)
      have hmem := hfaces {i, j} hpair
      rw [Finset.image_insert, Finset.image_singleton, SimplicialComplex.mem_ofGenerators_iff]
        at hmem
      rcases hmem with ⟨g, hg, hsub⟩
      exact (Finset.mem_filter.mp hg).2 (f i) (hsub (by simp)) (f j) (hsub (by simp))
        (hinj.ne hij)
    let c : Fin (t + 1) → Fin t := fun i ↦ ⟨(f i).val % t, Nat.mod_lt _ (by omega)⟩
    obtain ⟨i, _, j, _, hij, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp : #(Finset.univ : Finset (Fin t)) < #(Finset.univ : Finset (Fin (t + 1))))
      (fun i _ ↦ Finset.mem_univ (c i))
    exact hmod i j hij (congrArg Fin.val hc)
  have htrans_sub : ((Finset.univ : Finset (Fin n)).powersetCard t).filter
      (fun S ↦ S.powersetCard t ⊆ (balancedPartiteUniform t n t).edges) ⊆ H.faces := fun S hS ↦ by
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSsub⟩
    have hSe := mem_balancedPartiteUniform_edges_iff.mp
      (hSsub (Finset.mem_powersetCard.mpr ⟨Subset.rfl, (Finset.mem_powersetCard.mp hSp).2⟩))
    exact SimplicialComplex.mem_ofGenerators_of_mem (Finset.mem_filter.mpr ⟨hSp, hSe.2⟩)
  have hH_cnt : (n / t : ℕ) ^ t ≤ H.edgeCount :=
    (card_transversal_powerset_ge t n t (by omega)).trans (Finset.card_le_card htrans_sub)
  have hex := SimplicialComplex.edgeCount_le_extremalNumber hH_free
  rw [Fintype.card_fin] at hex
  exact hH_cnt.trans hex

/-- Asymptotic extremal number of the graph-clique simplicial complex `K(t + 1, 2)` for
`t ≥ 3`. -/
theorem observation_graphCliques (t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (1 - ε) * ((t.factorial : ℝ) / (t : ℝ) ^ t) * (n.choose t : ℝ) ≤
          (SimplicialComplex.extremalNumber n (cliqueComplex (t + 1) 2) : ℝ) ∧
        (SimplicialComplex.extremalNumber n (cliqueComplex (t + 1) 2) : ℝ) ≤
          (1 + ε) * ((t.factorial : ℝ) / (t : ℝ) ^ t) * (n.choose t : ℝ) := by
  let c : ℝ := (t.factorial : ℝ) / (t : ℝ) ^ t
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hc_pos : 0 < c := by positivity
  have hden : Tendsto (fun n : ℕ ↦ c * ((n.choose t : ℝ) / (n : ℝ) ^ t))
      atTop (𝓝 ((t : ℝ) ^ t)⁻¹) := by
    have h := (tendsto_choose_div_pow t).const_mul c
    have hlim : c * (t.factorial : ℝ)⁻¹ = ((t : ℝ) ^ t)⁻¹ := by
      dsimp [c]
      have hfac_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      field_simp [hfac_ne]
    exact hlim ▸ h
  have hinv_ne : ((t : ℝ) ^ t)⁻¹ ≠ 0 := by positivity
  have hlo_div : Tendsto (fun n : ℕ ↦ ((n / t : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (t : ℝ)⁻¹) := by
    have h_a : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (t : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (t : ℝ)⁻¹) := by
      simpa [one_div] using
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_a tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 1] with n hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnat : n ≤ t * (n / t) + (t - 1) := by
        have := Nat.div_add_mod n t; have := Nat.mod_lt n (by omega : 0 < t); omega
      have hreal : (n : ℝ) ≤ (t : ℝ) * ((n / t : ℕ) : ℝ) + (t : ℝ) := by
        have : ((n : ℕ) : ℝ) ≤ ((t * (n / t) + (t - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        have ht1 : 1 ≤ t := by omega
        push_cast [ht1] at this; linarith
      rw [le_div_iff₀ hn_pos]
      have h1 : (1 : ℝ) / (t : ℝ) * (n : ℝ) - 1 ≤ ((n / t : ℕ) : ℝ) := by
        have := div_le_div_of_nonneg_right (by linarith : (n : ℝ) - (t : ℝ) ≤
          (t : ℝ) * ((n / t : ℕ) : ℝ)) ht_pos.le
        rw [mul_div_cancel_left₀ _ ht_pos.ne'] at this
        linarith [show ((n : ℝ) - (t : ℝ)) / (t : ℝ) = 1 / (t : ℝ) * (n : ℝ) - 1 by
          field_simp [ht_pos.ne']]
      linarith [show (1 / (t : ℝ) - 1 / (n : ℝ)) * (n : ℝ) = 1 / (t : ℝ) * (n : ℝ) - 1 by
        field_simp [hn_pos.ne']]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hreal : (t : ℝ) * ((n / t : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.mul_div_le n t
      rw [div_le_iff₀ hn_pos, inv_mul_eq_div]
      exact (le_div_iff₀ ht_pos).mpr (by linarith)
  have hlo_ratio : Tendsto (fun n : ℕ ↦
      (((n / t : ℕ) : ℝ) ^ t) / (c * (n.choose t : ℝ))) atTop (𝓝 1) := by
    have hpow := (hlo_div.pow t).div hden hinv_ne
    rw [inv_pow, div_self hinv_ne] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (max t 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hpow_ne : (n : ℝ) ^ t ≠ 0 := pow_ne_zero t hn_pos.ne'
    dsimp only [Pi.div_apply]
    rw [div_pow, mul_div_assoc', div_div_div_cancel_right₀ hpow_ne]
  have hhi_ratio : Tendsto (fun n : ℕ ↦
      (((n : ℝ) / (t : ℝ)) ^ t + (2 : ℝ) ^ t * (n : ℝ) ^ (t - 1)) /
        (c * (n.choose t : ℝ))) atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ ((t : ℝ) ^ t)⁻¹ + (2 : ℝ) ^ t / (n : ℝ))
        atTop (𝓝 ((t : ℝ) ^ t)⁻¹) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat ((2 : ℝ) ^ t))
    have hdiv := hnum.div hden hinv_ne
    rw [div_self hinv_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (max t 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hpow_ne : (n : ℝ) ^ t ≠ 0 := pow_ne_zero t hn_pos.ne'
    have hstep : (((n : ℝ) / (t : ℝ)) ^ t + (2 : ℝ) ^ t * (n : ℝ) ^ (t - 1)) / (n : ℝ) ^ t =
        ((t : ℝ) ^ t)⁻¹ + (2 : ℝ) ^ t / (n : ℝ) := by
      have hnt : (n : ℝ) ^ (t - 1) * (n : ℝ) = (n : ℝ) ^ t := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ t)]
      rw [add_div, div_pow, div_div, mul_comm ((t : ℝ) ^ t) ((n : ℝ) ^ t), ← div_div,
        div_self hpow_ne, one_div]
      congr 1; rw [div_eq_div_iff hpow_ne hn_pos.ne', mul_assoc, hnt]
    dsimp only [Pi.div_apply]
    rw [← hstep, mul_div_assoc', div_div_div_cancel_right₀ hpow_ne]
  rw [Metric.tendsto_atTop] at hlo_ratio hhi_ratio
  obtain ⟨N₁, hN₁⟩ := hlo_ratio ε hε
  obtain ⟨N₂, hN₂⟩ := hhi_ratio ε hε
  refine ⟨max (max N₁ N₂) t, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hnt : t ≤ n := (le_max_right _ _).trans hn
    have hch_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnt)
    have hdist := hN₁ n hn1
    rw [Real.dist_eq, abs_lt] at hdist
    have hlow_real : (1 - ε) * c * (n.choose t : ℝ) ≤ (((n / t : ℕ) : ℝ) ^ t) := by
      have h1 : 1 - ε < (((n / t : ℕ) : ℝ) ^ t) / (c * (n.choose t : ℝ)) := by linarith
      rw [mul_assoc]
      exact (lt_div_iff₀ (mul_pos hc_pos hch_pos)).mp h1 |>.le
    have hcast : (((n / t : ℕ) : ℝ) ^ t) ≤
        (SimplicialComplex.extremalNumber n (cliqueComplex (t + 1) 2) : ℝ) := by
      exact_mod_cast balancedMultipartite_lower_bound n t ht
    exact hlow_real.trans hcast
  · have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hnt : t ≤ n := (le_max_right _ _).trans hn
    have hn_pos : 1 ≤ n := by omega
    have hch_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnt)
    have hdist := hN₂ n hn2
    rw [Real.dist_eq, abs_lt] at hdist
    have hhi_real : ((n : ℝ) / (t : ℝ)) ^ t + (2 : ℝ) ^ t * (n : ℝ) ^ (t - 1) ≤
        (1 + ε) * c * (n.choose t : ℝ) := by
      have h1 : (((n : ℝ) / (t : ℝ)) ^ t + (2 : ℝ) ^ t * (n : ℝ) ^ (t - 1)) /
          (c * (n.choose t : ℝ)) < 1 + ε := by linarith
      rw [mul_assoc]
      exact (div_lt_iff₀ (mul_pos hc_pos hch_pos)).mp h1 |>.le
    have hne_faces : (cliqueComplex (t + 1) 2).faces.Nonempty := by
      obtain ⟨g, hg⟩ := Finset.card_pos.mp (by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_pos (by omega) :
        0 < #((Finset.univ : Finset (Fin (t + 1))).powersetCard 2))
      exact ⟨g, SimplicialComplex.mem_ofGenerators_of_mem hg⟩
    obtain ⟨H, hHfree, hHcard⟩ :=
      SimplicialComplex.exists_not_embeds_edgeCount_eq_extremalNumber (n := n) hne_faces
    obtain ⟨G, hGcf, hGmp, hGmax⟩ := zykov_completeMultipartite_maximizer n t ht
    have hcfH : H.skeletonGraph.CliqueFree (t + 1) := fun s hs ↦
      hHfree ((embeds_cliqueComplex_two_iff_not_cliqueFree H t).mpr fun h ↦ h s hs)
    have hH_le : H.edgeCount ≤ cliqueSumBelow G (t + 1) :=
      (edgeCount_le_cliqueSumBelow_of_not_embeds hHfree).trans (hGmax H.skeletonGraph hcfH)
    have hG_real : (cliqueSumBelow G (t + 1) : ℝ) ≤
        ((n : ℝ) / (t : ℝ)) ^ t + (2 : ℝ) ^ t * (n : ℝ) ^ (t - 1) :=
      cliqueSumBelow_le_of_isCompleteMultipartite ht hn_pos hGcf hGmp
    rw [← hHcard]
    exact ((Nat.cast_le.mpr hH_le).trans hG_real).trans hhi_real

/-! ### 5. Section 6: Hypergraph Cliques $K(t, k)$ and $k = 1$ Boundary Calculation -/

private lemma uniformGenExtremalNumber_le_extremalNumber_cliqueComplex (n t k : ℕ) (hk : k ≤ t) :
    uniformGenExtremalNumber k n
        (TauCeti.UniformHypergraph.complete k (Fin (t - 1)))
        (TauCeti.UniformHypergraph.complete k (Fin t)) ≤
      SimplicialComplex.extremalNumber n (cliqueComplex t k) := by
  let F := TauCeti.UniformHypergraph.complete k (Fin (t - 1))
  let G := TauCeti.UniformHypergraph.complete k (Fin t)
  have hG_ne : G.edges.Nonempty := by
    rw [← Finset.card_pos, TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    exact Nat.choose_pos hk
  obtain ⟨H'', hH''_free, hH''_cnt⟩ :=
    exists_not_embeds_uniformCopyCount_eq_uniformGenExtremalNumber (n := n) F hG_ne
  let gens : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (t - 1)).filter fun S ↦
      S.powersetCard k ⊆ H''.edges
  let H : SimplicialComplex (Fin n) := SimplicialComplex.ofGenerators gens
  have hH_free : ¬ (cliqueComplex t k).Embeds H := fun hemb ↦ by
    have hlayer := hemb.layer k
    rw [layer_cliqueComplex_eq_complete hk] at hlayer
    obtain ⟨f, hf⟩ := TauCeti.UniformHypergraph.embeds_iff.mp hlayer
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    refine hH''_free (TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨hinj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    rcases SimplicialComplex.mem_layer_edges_iff.mp (hhom.image_mem he) with ⟨he_faces, he_card⟩
    rcases SimplicialComplex.mem_ofGenerators_iff.mp he_faces with ⟨S, hSgens, heS⟩
    exact (Finset.mem_filter.mp hSgens).2 (Finset.mem_powersetCard.mpr ⟨heS, he_card⟩)
  have hgens_card : #gens = uniformCopyCount F H'' := by
    simpa [gens] using (uniformCopyCount_complete_eq (m := t - 1) H'').symm
  calc uniformGenExtremalNumber k n F G
      = uniformCopyCount F H'' := hH''_cnt.symm
    _ = #gens := hgens_card.symm
    _ ≤ H.edgeCount := Finset.card_le_card fun _ hS ↦ SimplicialComplex.mem_ofGenerators_of_mem hS
    _ ≤ SimplicialComplex.extremalNumber n (cliqueComplex t k) := by
        simpa using SimplicialComplex.edgeCount_le_extremalNumber hH_free

private lemma uniformGenExtremalNumber_complete_ge_div_pow (n t k : ℕ)
    (hk : 2 ≤ k) (ht : k + 2 ≤ t) :
    (n / (t - 1) : ℕ) ^ (t - 1) ≤
      uniformGenExtremalNumber k n
        (TauCeti.UniformHypergraph.complete k (Fin (t - 1)))
        (TauCeti.UniformHypergraph.complete k (Fin t)) := by
  let m := t - 1
  let H'' := balancedPartiteUniform k n m
  have hm_pos : 0 < m := by omega
  have hfree : ¬ (TauCeti.UniformHypergraph.complete k (Fin t)).Embeds H'' := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    let c : Fin t → Fin m := fun i ↦ ⟨(f i).val % m, Nat.mod_lt _ hm_pos⟩
    obtain ⟨i, _, j, _, hij, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp [m]; omega : #(Finset.univ : Finset (Fin m)) < #(Finset.univ : Finset (Fin t)))
      (fun i _ ↦ Finset.mem_univ (c i))
    have hrem : k - 2 ≤ #(Finset.univ \ ({i, j} : Finset (Fin t))) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hij]
      omega
    obtain ⟨r, hrSub, hrCard⟩ := Finset.exists_subset_card_eq hrem
    let e : Finset (Fin t) := insert i (insert j r)
    have hjr : j ∉ r := fun hj ↦ (Finset.mem_sdiff.mp (hrSub hj)).2 (by simp)
    have hir : i ∉ insert j r := fun hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hij rfl
      · exact (Finset.mem_sdiff.mp (hrSub hi')).2 (by simp)
    have he_card : #e = k := by
      dsimp only [e]
      rw [Finset.card_insert_of_notMem hir, Finset.card_insert_of_notMem hjr, hrCard]
      omega
    have himg := hhom.image_mem (TauCeti.UniformHypergraph.mem_edges_complete.mpr he_card)
    have hmod := (mem_balancedPartiteUniform_edges_iff.mp himg).2
      (f i) (Finset.mem_image_of_mem f (by simp [e]))
      (f j) (Finset.mem_image_of_mem f (by simp [e])) (hinj.ne hij)
    exact hmod (congrArg Fin.val hc)
  have hcopy : (n / m : ℕ) ^ m ≤
      uniformCopyCount (TauCeti.UniformHypergraph.complete k (Fin m)) H'' := by
    rw [uniformCopyCount_complete_eq]
    exact card_transversal_powerset_ge k n m hm_pos
  exact hcopy.trans (by simpa using uniformCopyCount_le_uniformGenExtremalNumber hfree)

/-- Asymptotic equivalence `\mathrm{ex}(n, K(t, k)) = (1 \pm \varepsilon) \mathrm{ex}(n,
K_{t-1}^{(k)}, K_t^{(k)})` for `2 ≤ k` and `k + 2 ≤ t`. -/
theorem observation_cliques (t k : ℕ) (hk : 2 ≤ k) (ht : k + 2 ≤ t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (1 - ε) * (uniformGenExtremalNumber k n
          (TauCeti.UniformHypergraph.complete k (Fin (t - 1)))
          (TauCeti.UniformHypergraph.complete k (Fin t)) : ℝ) ≤
        (SimplicialComplex.extremalNumber n (cliqueComplex t k) : ℝ) ∧
      (SimplicialComplex.extremalNumber n (cliqueComplex t k) : ℝ) ≤
        (1 + ε) * (uniformGenExtremalNumber k n
          (TauCeti.UniformHypergraph.complete k (Fin (t - 1)))
          (TauCeti.UniformHypergraph.complete k (Fin t)) : ℝ) := by
  let m := t - 1
  have hm3 : 3 ≤ m := by omega
  let exGen := fun n : ℕ ↦ uniformGenExtremalNumber k n
    (TauCeti.UniformHypergraph.complete k (Fin m))
    (TauCeti.UniformHypergraph.complete k (Fin t))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (((m : ℝ) * (2 * (m : ℝ)) ^ m) / ε)
  refine ⟨max N₁ (max m 1), fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hle_real : (exGen n : ℝ) ≤
        (SimplicialComplex.extremalNumber n (cliqueComplex t k) : ℝ) := by
      exact_mod_cast uniformGenExtremalNumber_le_extremalNumber_cliqueComplex n t k (by omega)
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)).trans hle_real
  · have hnN1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hnm : m ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hdiv_real : (n : ℝ) / (2 * (m : ℝ)) ≤ ((n / m : ℕ) : ℝ) := by
      have hq1 : 1 ≤ n / m := Nat.div_pos hnm (by omega)
      have hmod := Nat.div_add_mod n m
      have hlt_m := Nat.mod_lt n (by omega : 0 < m)
      have hmul2 : m ≤ m * (n / m) := by nlinarith
      have hnat : n ≤ 2 * m * (n / m) := by nlinarith
      exact (div_le_iff₀ (by positivity)).mpr (by
        have hreal : (n : ℝ) ≤ (2 * (m : ℝ)) * ((n / m : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith)
    have hex_ge : ((n : ℝ) / (2 * (m : ℝ))) ^ m ≤ (exGen n : ℝ) := by
      have hpow : ((n : ℝ) / (2 * (m : ℝ))) ^ m ≤ (((n / m : ℕ) ^ m : ℕ) : ℝ) := by
        push_cast; exact pow_le_pow_left₀ (by positivity) hdiv_real m
      exact hpow.trans (Nat.cast_le.mpr (uniformGenExtremalNumber_complete_ge_div_pow n t k hk ht))
    have hlow_sum : ∑ i ∈ Finset.range m, n.choose i ≤ m * n ^ (m - 1) := by
      calc ∑ i ∈ Finset.range m, n.choose i
          ≤ ∑ _i ∈ Finset.range m, n ^ (m - 1) := Finset.sum_le_sum fun i hi ↦
            (nat_choose_le_pow n i).trans (Nat.pow_le_pow_right hn1
              (by have := Finset.mem_range.mp hi; omega))
        _ = m * n ^ (m - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hlow_eps : ((m * n ^ (m - 1) : ℕ) : ℝ) ≤ ε * (exGen n : ℝ) := by
      have hn_ge_real : ((m : ℝ) * (2 * (m : ℝ)) ^ m) / ε ≤ (n : ℝ) :=
        hN₁.trans (Nat.cast_le.mpr hnN1)
      have hm_le : (m : ℝ) ≤ ε * (n : ℝ) / (2 * (m : ℝ)) ^ m :=
        (le_div_iff₀ (by positivity)).mpr (by have h1 := (div_le_iff₀ hε).mp hn_ge_real; linarith)
      have hpow_split : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
      have hstep : (m : ℝ) * (n : ℝ) ^ (m - 1) ≤ ε * ((n : ℝ) / (2 * (m : ℝ))) ^ m := by
        rw [div_pow, hpow_split]
        calc (m : ℝ) * (n : ℝ) ^ (m - 1)
            ≤ (ε * (n : ℝ) / (2 * (m : ℝ)) ^ m) * (n : ℝ) ^ (m - 1) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = ε * ((n : ℝ) * (n : ℝ) ^ (m - 1) / (2 * (m : ℝ)) ^ m) := by ring
      have hcast : ((m * n ^ (m - 1) : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) ^ (m - 1) := by push_cast; rfl
      exact hcast ▸ hstep.trans (mul_le_mul_of_nonneg_left hex_ge hε.le)
    have hne_faces : (cliqueComplex t k).faces.Nonempty := by
      obtain ⟨g, hg⟩ := Finset.card_pos.mp (by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_pos (by omega) : 0 < #((Finset.univ : Finset (Fin t)).powersetCard k))
      exact ⟨g, SimplicialComplex.mem_ofGenerators_of_mem hg⟩
    obtain ⟨H, hHfree, hHcard⟩ :=
      SimplicialComplex.exists_not_embeds_edgeCount_eq_extremalNumber (n := n) hne_faces
    have hle_m : ∀ e ∈ H.faces, #e ≤ m := fun e he ↦ by
      by_contra! hge_t
      obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq (by omega : t ≤ #e)
      let eqv : Fin t ≃ s := (Fintype.equivFinOfCardEq (by simp [hsCard])).symm
      refine hHfree ⟨Subtype.val ∘ eqv, ofGenerators_isEmbed_of_forall
        (Subtype.val_injective.comp eqv.injective) fun g _ ↦ H.subset_mem
          (fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ (eqv i).2)
          (H.subset_mem hsSub he)⟩
    have hm_le_exGen : H.layerCount m ≤ exGen n := by
      have hfree_k : ¬ (TauCeti.UniformHypergraph.complete k (Fin t)).Embeds (H.layer k) := by
        intro hemb
        rw [← layer_cliqueComplex_eq_complete (by omega : k ≤ t)] at hemb
        obtain ⟨f, hf⟩ := TauCeti.UniformHypergraph.embeds_iff.mp hemb
        rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
        refine hHfree ⟨f, ofGenerators_isEmbed_of_forall hinj fun g hg ↦ ?_⟩
        have hg_edge : g ∈ ((cliqueComplex t k).layer k).edges :=
          SimplicialComplex.mem_layer_edges_iff.mpr
            ⟨SimplicialComplex.mem_ofGenerators_of_mem hg, (Finset.mem_powersetCard.mp hg).2⟩
        exact (SimplicialComplex.mem_layer_edges_iff.mp (hhom.image_mem hg_edge)).1
      have hsub_layer : (H.layer m).edges ⊆
          ((Finset.univ : Finset (Fin n)).powersetCard m).filter
            fun S ↦ S.powersetCard k ⊆ (H.layer k).edges := fun S hS ↦ by
        rcases SimplicialComplex.mem_layer_edges_iff.mp hS with ⟨hSH, hSm⟩
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSm⟩, fun e he ↦ ?_⟩
        rcases Finset.mem_powersetCard.mp he with ⟨heS, hek⟩
        exact SimplicialComplex.mem_layer_edges_iff.mpr ⟨H.subset_mem heS hSH, hek⟩
      have hcard_le : H.layerCount m ≤
          uniformCopyCount (TauCeti.UniformHypergraph.complete k (Fin m)) (H.layer k) := by
        rw [← SimplicialComplex.card_layer_edges_eq_layerCount, uniformCopyCount_complete_eq]
        exact Finset.card_le_card hsub_layer
      exact hcard_le.trans (by simpa using uniformCopyCount_le_uniformGenExtremalNumber hfree_k)
    have hsplit : H.edgeCount = H.layerCount m + ∑ i ∈ Finset.range m, H.layerCount i := by
      rw [edgeCount_eq_sum_layerCount_of_le H m hle_m, Finset.sum_range_succ, add_comm]
    have hsum_layer_le : ∑ i ∈ Finset.range m, H.layerCount i ≤ ∑ i ∈ Finset.range m, n.choose i :=
      Finset.sum_le_sum fun i _ ↦ by simpa using H.layerCount_le_choose i
    have hH_real : (H.edgeCount : ℝ) ≤ (exGen n : ℝ) + ε * (exGen n : ℝ) := by
      have h2 : (H.edgeCount : ℝ) ≤ (exGen n : ℝ) + ((m * n ^ (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : H.edgeCount ≤ exGen n + m * n ^ (m - 1))
      linarith
    rw [← hHcard]; linarith

/-- Exact boundary evaluation `\mathrm{ex}(n, K(3, 1)) = 4` for `n ≥ 3`. -/
theorem extremalNumber_cliqueComplex_three_one (n : ℕ) (hn : 3 ≤ n) :
    SimplicialComplex.extremalNumber n (cliqueComplex 3 1) = 4 := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  have hv01 : v₀ ≠ v₁ := Fin.ne_of_val_ne (by simp [v₀, v₁])
  let H₀ : SimplicialComplex (Fin n) := SimplicialComplex.ofGenerators {{v₀, v₁}}
  have hH₀_free : ¬ (cliqueComplex 3 1).Embeds H₀ := fun ⟨f, hinj, hfaces⟩ ↦ by
    have hmem : ∀ i : Fin 3, f i ∈ ({v₀, v₁} : Finset (Fin n)) := fun i ↦ by
      have him := hfaces {i} (SimplicialComplex.mem_ofGenerators_of_mem
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩))
      rw [Finset.image_singleton, SimplicialComplex.mem_ofGenerators_iff] at him
      rcases him with ⟨g, hg, hsub⟩
      exact (Finset.mem_singleton.mp hg ▸ hsub) (Finset.mem_singleton_self _)
    have hcard : #(Finset.univ.image f) ≤ #({v₀, v₁} : Finset (Fin n)) :=
      Finset.card_le_card fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hmem i
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hv01] at hcard; omega
  have hH₀_card : H₀.edgeCount = 4 := by
    have heq : H₀.faces = ({v₀, v₁} : Finset (Fin n)).powerset := by
      ext s; simp [H₀, SimplicialComplex.mem_ofGenerators_iff]
    rw [SimplicialComplex.edgeCount_def, heq, Finset.card_powerset, Finset.card_pair hv01]; decide
  have hlo : 4 ≤ SimplicialComplex.extremalNumber n (cliqueComplex 3 1) := by
    have hex := SimplicialComplex.edgeCount_le_extremalNumber hH₀_free
    rwa [Fintype.card_fin, hH₀_card] at hex
  have hhi : SimplicialComplex.extremalNumber n (cliqueComplex 3 1) ≤ 4 := by
    rw [SimplicialComplex.extremalNumber_def]
    refine csSup_le ⟨H₀.edgeCount, H₀, hH₀_free, rfl⟩ ?_; rintro _ ⟨H, hfree, rfl⟩
    let S : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ H.faces
    have hS_le : #S ≤ 2 := by
      by_contra! hge3
      obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #S)
      let eqv : Fin 3 ≃ t := (Fintype.equivFinOfCardEq (by simp [htCard])).symm
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      refine hfree ⟨Subtype.val ∘ eqv, Subtype.val_injective.comp eqv.injective, fun e he ↦ ?_⟩
      have he1 : #e ≤ 1 := (mem_cliqueComplex_faces_iff (by decide : 1 ≤ 3)).mp he
      rcases (by omega : #e = 0 ∨ #e = 1) with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.image_empty]
        exact H.empty_mem_iff_nonempty.mpr ⟨{x}, (Finset.mem_filter.mp hx).2⟩
      · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
        rw [Finset.image_singleton]; exact (Finset.mem_filter.mp (htSub (eqv i).2)).2
    have hsub : H.faces ⊆ S.powerset := fun e he ↦ Finset.mem_powerset.mpr fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        H.subset_mem (Finset.singleton_subset_iff.mpr hv) he⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_powerset S).trans_le (Nat.pow_le_pow_right (by decide) hS_le))
  exact le_antisymm hhi hlo

/-- Exact boundary evaluation `\mathrm{ex}(n, K_2^{(1)}, K_3^{(1)}) = 1` for `n ≥ 3`. -/
theorem uniformGenExtremalNumber_one_two_three (n : ℕ) (hn : 3 ≤ n) :
    uniformGenExtremalNumber 1 n
        (TauCeti.UniformHypergraph.complete 1 (Fin 2))
        (TauCeti.UniformHypergraph.complete 1 (Fin 3)) = 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  have hv01 : v₀ ≠ v₁ := Fin.ne_of_val_ne (by simp [v₀, v₁])
  let H₀ : TauCeti.UniformHypergraph 1 (Fin n) :=
    { edges := {{v₀}, {v₁}}
      edge_card := fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact Finset.card_singleton v₀
        · rw [Finset.mem_singleton.mp he']; exact Finset.card_singleton v₁ }
  have hH₀_free : ¬ (TauCeti.UniformHypergraph.complete 1 (Fin 3)).Embeds H₀ := by
    rw [TauCeti.UniformHypergraph.embeds_iff]; rintro ⟨f, hf⟩
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have him : (Finset.univ.image (fun i : Fin 3 ↦ ({f i} : Finset (Fin n)))) ⊆ H₀.edges := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      simpa using hhom.image_mem (TauCeti.UniformHypergraph.mem_edges_complete.mpr
        (Finset.card_singleton i))
    have hinj_s : Function.Injective (fun i : Fin 3 ↦ ({f i} : Finset (Fin n))) :=
      fun i j hEq ↦ hinj (Finset.singleton_injective hEq)
    have hle := Finset.card_le_card him
    rw [Finset.card_image_of_injective _ hinj_s, Finset.card_univ, Fintype.card_fin] at hle
    have hH₀_le : #H₀.edges ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hH₀_cnt : uniformCopyCount (TauCeti.UniformHypergraph.complete 1 (Fin 2)) H₀ = 1 := by
    rw [uniformCopyCount_complete_eq]
    have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        (fun S ↦ S.powersetCard 1 ⊆ H₀.edges) = {{v₀, v₁}} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨hS2, hsub⟩ ↦ Finset.eq_of_subset_of_card_le (fun x hx ↦ by
        have hxH := hsub (Finset.mem_powersetCard.mpr
          ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩)
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hxH
        rcases hxH with rfl | rfl <;> simp) (by rw [hS2, Finset.card_pair hv01]), ?_⟩
      rintro rfl; refine ⟨Finset.card_pair hv01, fun e he ↦ ?_⟩
      rcases Finset.mem_powersetCard.mp he with ⟨heSub, he1⟩
      rcases Finset.card_eq_one.mp he1 with ⟨x, rfl⟩
      rcases Finset.mem_insert.mp (heSub (Finset.mem_singleton_self x)) with rfl | hx1
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hx1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [hfilt, Finset.card_singleton]
  have hlo : 1 ≤ uniformGenExtremalNumber 1 n
      (TauCeti.UniformHypergraph.complete 1 (Fin 2))
      (TauCeti.UniformHypergraph.complete 1 (Fin 3)) := by
    simpa [hH₀_cnt] using uniformCopyCount_le_uniformGenExtremalNumber
      (F := TauCeti.UniformHypergraph.complete 1 (Fin 2)) hH₀_free
  have hhi : uniformGenExtremalNumber 1 n
      (TauCeti.UniformHypergraph.complete 1 (Fin 2))
      (TauCeti.UniformHypergraph.complete 1 (Fin 3)) ≤ 1 := by
    rw [uniformGenExtremalNumber_def]
    refine csSup_le ⟨uniformCopyCount
      (TauCeti.UniformHypergraph.complete 1 (Fin 2)) H₀, H₀, hH₀_free, rfl⟩ ?_
    rintro m ⟨H, hfree, rfl⟩
    have hcard_H : #H.edges ≤ 2 := by
      by_contra! hge3
      obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #H.edges)
      let eqv : Fin 3 ≃ t := (Fintype.equivFinOfCardEq (by simp [htCard])).symm
      choose f hf using fun i : Fin 3 ↦ Finset.card_eq_one.mp (H.edge_card _ (htSub (eqv i).2))
      have hinj : Function.Injective f := fun i j hEq ↦ eqv.injective (Subtype.ext (by
        rw [hf i, hf j, hEq]))
      refine hfree (TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f,
        TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hinj,
          TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
      rcases Finset.card_eq_one.mp (TauCeti.UniformHypergraph.mem_edges_complete.mp he) with
        ⟨i, rfl⟩
      rw [Finset.image_singleton, ← hf i]; exact htSub (eqv i).2
    rw [uniformCopyCount_complete_eq]
    let T : Finset (Fin n) := Finset.univ.filter fun x ↦ ({x} : Finset (Fin n)) ∈ H.edges
    have hT_le : #T ≤ 2 := by
      have him : T.image (fun x : Fin n ↦ ({x} : Finset (Fin n))) ⊆ H.edges := fun s hs ↦ by
        rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
      exact (Finset.card_image_of_injOn fun _ _ _ _ h ↦ Finset.singleton_injective h).symm.trans_le
        ((Finset.card_le_card him).trans hcard_H)
    rw [Finset.card_le_one]
    intro S₁ hS₁ S₂ hS₂
    rcases Finset.mem_filter.mp hS₁ with ⟨hS1p, hS1e⟩
    rcases Finset.mem_filter.mp hS₂ with ⟨hS2p, hS2e⟩
    have hsub1 : S₁ ⊆ T := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS1e
      (Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩)⟩
    have hsub2 : S₂ ⊆ T := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS2e
      (Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩)⟩
    have hS1c : #S₁ = 2 := (Finset.mem_powersetCard.mp hS1p).2
    have hS2c : #S₂ = 2 := (Finset.mem_powersetCard.mp hS2p).2
    exact (Finset.eq_of_subset_of_card_le hsub1 (by omega)).trans
      (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
  exact le_antisymm hhi hlo

/-- Counterexample at `k = 1, t = 3` (`t ≥ k + 2`) showing that `2 ≤ k` is required in
`observation_cliques`: for `ε = 1 / 2`, `\mathrm{ex}(n, K(3, 1)) = 4` exceeds
`(1 + 1 / 2) \cdot \mathrm{ex}(n, K_2^{(1)}, K_3^{(1)}) = 3 / 2` for every `n ≥ 3`. -/
theorem not_observation_cliques_one_three :
    1 + 2 ≤ 3 ∧ (0 : ℝ) < (1 / 2 : ℝ) ∧
      ¬ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (SimplicialComplex.extremalNumber n (cliqueComplex 3 1) : ℝ) ≤
          (1 + (1 / 2 : ℝ)) * (uniformGenExtremalNumber 1 n
            (TauCeti.UniformHypergraph.complete 1 (Fin (3 - 1)))
            (TauCeti.UniformHypergraph.complete 1 (Fin 3)) : ℝ) := by
  refine ⟨by decide, by norm_num, fun ⟨n₀, hn₀⟩ ↦ ?_⟩
  have h := hn₀ (max n₀ 3) (le_max_left _ _)
  rw [extremalNumber_cliqueComplex_three_one _ (le_max_right _ _),
    uniformGenExtremalNumber_one_two_three _ (le_max_right _ _)] at h
  norm_num at h

end Papers.arxiv_2310_01822
