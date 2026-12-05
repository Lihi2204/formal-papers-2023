module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2303_11617.Equidistribution
public import Papers.arxiv_2303_11617.GlobalTangentBounds
public import Papers.arxiv_2303_11617.ReluSqrtTangentBounds
public import Papers.arxiv_2303_11617.TanhTangentBounds

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# CPWL Convergence Rates (`arXiv:2303.11617`, §4.3, §4.4, §5.8.1)

Proposition 1, best `L^p` rate transfer, unconditional `reluSmoothSqrt` and
`Real.tanh` specializations (§4.4, §5.8.1), and singleton witnesses (`ReLU`, `hardTanh`).

- **Main declarations**: `exists_equidistributed_tangentNodes`, `prop_cpwl_exists_finite`,
  `prop_cpwl_exists_top`, `prop_cpwl_bestLp`, `prop_cpwl_bestLp_finite`, `prop_cpwl_bestLp_top`,
  `exists_cpwlApprox_reluSmoothSqrt`, `exists_cpwlApprox_tanh`,
  `cpwlApproxSpace_reluSmoothSqrt_two`, `isBestLpApprox_relu_reluSmoothSqrt`,
  `cpwlApproxSpace_tanh_three`, `isBestLpApprox_hardTanh_tanh`.
- **Source & errata**: `4.cpwlisation.tex` L74–99, `9.proofs.tex` L64–112, `5.decomposition.tex`
  L111–120. Proposition 1 assumes uniform unbounded-interval tangent constants (refuted in
  `UnboundedCounterexample.lean`), omits subtracting `z(ρ)` in `n'`, and states `L^q`/derivative
  bounds on `\pi_{n, p}[\rho]` for `q > p` whereas the proof builds a `q`-equidistributed candidate.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section RepairedPropOne

private abbrev nodeIoo {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n) (k : Fin (n - 1)) : Set ℝ :=
  erealIoo (S.nodes ⟨k.1, by have := S.two_le; omega⟩)
    (S.nodes ⟨k.1 + 1, by have := S.two_le; omega⟩)

private lemma coe_notMem_image_nodes {ρ : ℝ → ℝ} (P : CompatiblePartition ρ)
    {i : Fin (P.numInterior + 1)} {x : ℝ} (hx : x ∈ P.interval i) :
    (x : EReal) ∉ Finset.univ.image P.nodes := by
  intro hz; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz
  have hlt1 : (i.castSucc : Fin (P.numInterior + 2)).1 < j.1 :=
    P.strictMono_nodes.lt_iff_lt.mp (hj ▸ hx.1)
  have hlt2 : j.1 < (i.succ : Fin (P.numInterior + 2)).1 :=
    P.strictMono_nodes.lt_iff_lt.mp (hj ▸ hx.2)
  simp only [Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2; omega

private lemma exists_tangentNodes_nested {ρ : ℝ → ℝ} (P : CompatiblePartition ρ)
    {n : ℕ} (hn : P.z ≤ n) :
    ∃ S : TangentNodes ρ n, ∀ k : Fin (n - 1), ∃ i : Fin (P.numInterior + 1),
      P.nodes i.castSucc ≤ S.nodes ⟨k.1, by have := S.two_le; omega⟩ ∧
      S.nodes ⟨k.1 + 1, by have := S.two_le; omega⟩ ≤ P.nodes i.succ := by
  classical
  have hn2 : 2 ≤ n := P.z_ge_two.trans hn
  obtain ⟨η, hη_mono, hη_mem⟩ := exists_strictMono_mem_erealIoo
    (P.strictMono_nodes (0 : Fin (P.numInterior + 1)).castSucc_lt_succ) (n - P.z)
  let nodeSet : Finset EReal :=
    Finset.univ.image P.nodes ∪ Finset.univ.image (fun j : Fin (n - P.z) ↦ (η j : EReal))
  have hdisj : Disjoint (Finset.univ.image P.nodes)
      (Finset.univ.image (fun j : Fin (n - P.z) ↦ (η j : EReal))) :=
    Finset.disjoint_right.mpr fun _ hz2 hz1 ↦ by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz2; exact coe_notMem_image_nodes P (hη_mem m) hz1
  have hcard : nodeSet.card = n := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ P.strictMono_nodes.injective,
      Finset.card_image_of_injective _ (fun _ _ hab ↦ hη_mono.injective (EReal.coe_injective hab)),
      Finset.card_fin, Finset.card_fin]
    change P.z + (n - P.z) = n; omega
  obtain ⟨S, hS_range⟩ := assemble_tangentNodes P hn2 nodeSet Finset.subset_union_left hcard
  refine ⟨S, fun k ↦ nest_in_strictMono_grid hn2 (Nat.le_add_left 2 _) S.strictMono_nodes
    P.strictMono_nodes (P.nodes_zero ▸ bot_le) (P.nodes_last ▸ le_top) fun j ↦ ?_⟩
  rw [hS_range]
  exact Finset.mem_coe.mpr
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))

/-- Construction of an `n`-node `TangentNodes ρ n` configuration subdividing each nonlinear
compatible interval of `P` into `(n - P.z) / P.nonLinearCount + 1` subintervals of equal
`s ↦ |deriv (deriv ρ) s| ^ r` mass (plus remainder nodes inside one subinterval). -/
lemma exists_equidistributed_tangentNodes {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {r : ℝ} (hr : 1 / (2 + α) < r)
    {n : ℕ} (hn : P.z ≤ n) :
    let n' : ℕ := (n - P.z) / P.nonLinearCount
    let g : ℝ → ℝ := fun s ↦ |deriv (deriv ρ) s| ^ r
    ∃ S : TangentNodes ρ n,
      (∀ k : Fin (n - 1), ∃ i : Fin (P.numInterior + 1),
        P.nodes i.castSucc ≤ S.nodes ⟨k.1, by have := S.two_le; omega⟩ ∧
        S.nodes ⟨k.1 + 1, by have := S.two_le; omega⟩ ≤ P.nodes i.succ) ∧
      (1 ≤ P.nonLinearCount →
        ∃ ξ : Fin (P.numInterior + 1) → Fin n' → ℝ,
          (∀ i, StrictMono (ξ i)) ∧ (∀ i j, ξ i j ∈ P.interval i) ∧
          (∀ i, (¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0) →
            ∀ m : Fin (n' + 1),
              ∫ s in erealIoo (subIntervalLeft (P.nodes i.castSucc) (ξ i) m)
                (subIntervalRight (P.nodes i.succ) (ξ i) m), g s =
                (∫ s in P.interval i, g s) / ((n' : ℝ) + 1)) ∧
          (∀ k : Fin (n - 1), ∃ i : Fin (P.numInterior + 1),
            P.nodes i.castSucc ≤ S.nodes ⟨k.1, by have := S.two_le; omega⟩ ∧
            S.nodes ⟨k.1 + 1, by have := S.two_le; omega⟩ ≤ P.nodes i.succ ∧
            ((¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0) → ∃ m : Fin (n' + 1),
              subIntervalLeft (P.nodes i.castSucc) (ξ i) m ≤
                S.nodes ⟨k.1, by have := S.two_le; omega⟩ ∧
              S.nodes ⟨k.1 + 1, by have := S.two_le; omega⟩ ≤
                subIntervalRight (P.nodes i.succ) (ξ i) m))) := by
  classical
  intro n' g; by_cases hκ0 : P.nonLinearCount = 0
  · obtain ⟨S, hS⟩ := exists_tangentNodes_nested P hn
    exact ⟨S, hS, fun hκ1 ↦ absurd hκ1 (by omega)⟩
  have hn2 : 2 ≤ n := P.z_ge_two.trans hn
  have hκ_pos : 1 ≤ P.nonLinearCount := Nat.pos_of_ne_zero hκ0
  have hg_int_all : Integrable g volume := integrable_secondDeriv_rpow hα hρ hr
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  let NL : Finset (Fin (P.numInterior + 1)) :=
    Finset.univ.filter fun i ↦ ¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0
  have hNL_card : NL.card = P.nonLinearCount := card_filter_nonLinear_eq P
  have h_eq_nl : ∀ i : Fin (P.numInterior + 1),
      ∃ ξi : Fin n' → ℝ, StrictMono ξi ∧ (∀ j, ξi j ∈ P.interval i) ∧
        ((¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0) → ∀ m : Fin (n' + 1),
          ∫ s in erealIoo (subIntervalLeft (P.nodes i.castSucc) ξi m)
            (subIntervalRight (P.nodes i.succ) ξi m), g s =
            (∫ s in P.interval i, g s) / ((n' : ℝ) + 1)) := fun i ↦ by
    by_cases hnl : ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0
    · obtain ⟨ξi, hξ_mono, hξ_mem⟩ :=
        exists_strictMono_mem_erealIoo (P.strictMono_nodes i.castSucc_lt_succ) n'
      exact ⟨ξi, hξ_mono, hξ_mem, fun h ↦ absurd hnl h⟩
    · have hg_pos : ∀ t ∈ P.interval i, 0 < g t := fun t ht ↦ by
        rcases compatibleInterval_trichotomy hρ (P.isCompatibleInterval i) with hz | hp | hn'
        · exact absurd hz hnl
        · exact Real.rpow_pos_of_pos (abs_pos.mpr (hp t ht).ne') r
        · exact Real.rpow_pos_of_pos (abs_pos.mpr (hn' t ht).ne) r
      obtain ⟨ξi, hξ_mono, hξ_mem, hξ_eq⟩ := exists_equidistributed_erealIoo
        (P.strictMono_nodes i.castSucc_lt_succ) hg_int_all.aestronglyMeasurable hg_nn hg_pos
        hg_int_all.integrableOn n'
      exact ⟨ξi, hξ_mono, hξ_mem, fun _ ↦ hξ_eq⟩
  choose ξ hξ_mono hξ_mem hξ_eq using h_eq_nl
  let i₀ := (Finset.card_pos.mp (hNL_card.symm ▸ hκ_pos)).choose
  let rem : ℕ := (n - P.z) % P.nonLinearCount
  obtain ⟨η, hη_mono, hη_mem⟩ := exists_strictMono_mem_erealIoo
    (subInterval_lt (P.strictMono_nodes i₀.castSucc_lt_succ) (hξ_mono i₀) (hξ_mem i₀)
      ⟨n', Nat.lt_succ_self n'⟩) rem
  let eqPts : Fin (P.numInterior + 1) → Finset EReal := fun i ↦
    Finset.univ.image (fun j : Fin n' ↦ (ξ i j : EReal))
  let remPts : Finset EReal := Finset.univ.image (fun j : Fin rem ↦ (η j : EReal))
  let nlUnion : Finset EReal := NL.biUnion eqPts
  let nodeSet : Finset EReal := (Finset.univ.image P.nodes ∪ nlUnion) ∪ remPts
  have h_eqPts_disj : Pairwise fun i j ↦ Disjoint (eqPts i) (eqPts j) := fun i j hij ↦ by
    refine Finset.disjoint_left.mpr fun z hzi hzj ↦ ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzi; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hzj
    have ha := hξ_mem i a; have hb' := EReal.coe_injective hb.symm ▸ hξ_mem j b
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (ha.2.trans_le (P.strictMono_nodes.le_iff_le.mpr (Fin.mk_le_mk.mpr hlt))).not_gt hb'.1
    · exact (hb'.2.trans_le (P.strictMono_nodes.le_iff_le.mpr (Fin.mk_le_mk.mpr hgt))).not_gt ha.1
  have h_nl_disj : Disjoint (Finset.univ.image P.nodes) nlUnion :=
    Finset.disjoint_right.mpr fun _ hz2 hz1 ↦ by
      obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzi
      exact coe_notMem_image_nodes P (hξ_mem i j) hz1
  have h_rem_disj : Disjoint (Finset.univ.image P.nodes ∪ nlUnion) remPts := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz2
    have hm_last := hη_mem m
    have hm_int := subInterval_subset (hξ_mem i₀) ⟨n', Nat.lt_succ_self n'⟩ hm_last
    rcases Finset.mem_union.mp hz1 with hzP | hznl
    · exact coe_notMem_image_nodes P hm_int hzP
    · obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hznl
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzi
      have hξη : ξ i j = η m := EReal.coe_injective hj
      have hj_int := hξ_mem i j
      by_cases hii₀ : i = i₀
      · have hn0 : 0 < n' := Nat.zero_lt_of_lt j.isLt
        have hll : subIntervalLeft (P.nodes i.castSucc) (ξ i) ⟨n', Nat.lt_succ_self n'⟩ =
            (ξ i ⟨n' - 1, Nat.sub_lt hn0 zero_lt_one⟩ : EReal) := by
          rw [subIntervalLeft_def]; split_ifs with h0 <;> [exact absurd h0 hn0.ne'; rfl]
        rw [← hii₀] at hm_last; rw [hll, ← hξη] at hm_last
        exact ((hξ_mono i).monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))).not_gt
          (EReal.coe_lt_coe_iff.mp hm_last.1)
      · rw [← hξη] at hm_int; rcases lt_or_gt_of_ne hii₀ with hlt | hgt
        · exact (hj_int.2.trans_le
            (P.strictMono_nodes.le_iff_le.mpr (Fin.mk_le_mk.mpr hlt))).not_gt hm_int.1
        · exact (hm_int.2.trans_le
            (P.strictMono_nodes.le_iff_le.mpr (Fin.mk_le_mk.mpr hgt))).not_gt hj_int.1
  have hcard : nodeSet.card = n := by
    rw [Finset.card_union_of_disjoint h_rem_disj, Finset.card_union_of_disjoint h_nl_disj,
      Finset.card_image_of_injective _ P.strictMono_nodes.injective,
      Finset.card_biUnion (fun i _ j _ hij ↦ h_eqPts_disj hij),
      Finset.sum_congr rfl (fun i _ ↦ by
        rw [Finset.card_image_of_injective _
          (fun _ _ hab ↦ (hξ_mono i).injective (EReal.coe_injective hab)), Finset.card_fin]),
      Finset.sum_const, smul_eq_mul, hNL_card,
      Finset.card_image_of_injective _
        (fun _ _ hab ↦ hη_mono.injective (EReal.coe_injective hab)),
      Finset.card_fin, Finset.card_fin]
    change P.z + P.nonLinearCount * n' + rem = n
    have := Nat.div_add_mod (n - P.z) P.nonLinearCount
    change P.nonLinearCount * n' + rem = n - P.z at this; omega
  obtain ⟨S, hS_range⟩ := assemble_tangentNodes P hn2 nodeSet
    (Finset.subset_union_left.trans' Finset.subset_union_left) hcard
  have h_nest_P : ∀ k : Fin (n - 1), ∃ i : Fin (P.numInterior + 1),
      P.nodes i.castSucc ≤ S.nodes ⟨k.1, by have := S.two_le; omega⟩ ∧
      S.nodes ⟨k.1 + 1, by have := S.two_le; omega⟩ ≤ P.nodes i.succ := fun k ↦
    nest_in_strictMono_grid hn2 (Nat.le_add_left 2 _) S.strictMono_nodes P.strictMono_nodes
      (P.nodes_zero ▸ bot_le) (P.nodes_last ▸ le_top) fun j ↦ by
        rw [hS_range]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
  refine ⟨S, h_nest_P, fun _ ↦ ⟨ξ, hξ_mono, hξ_mem, hξ_eq, fun k ↦ ?_⟩⟩
  obtain ⟨i, hi1, hi2⟩ := h_nest_P k; refine ⟨i, hi1, hi2, fun hnl ↦ ?_⟩
  have hiNL : i ∈ NL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnl⟩
  let g_i : Fin (n' + 2) → EReal := fun j ↦
    if h0 : j.1 = 0 then P.nodes i.castSucc
    else if h1 : j.1 = n' + 1 then P.nodes i.succ
    else (ξ i ⟨j.1 - 1, by have := j.isLt; omega⟩ : EReal)
  have hg_i_mono : StrictMono g_i := fun a b hab ↦ by
    have := a.isLt; have := b.isLt; dsimp [g_i]
    split_ifs with ha0 halast hb0 hblast <;> try omega
    · exact P.strictMono_nodes i.castSucc_lt_succ
    · exact (hξ_mem i _).1
    · exact (hξ_mem i _).2
    · exact EReal.coe_lt_coe_iff.mpr ((hξ_mono i) (Fin.mk_lt_mk.mpr (by omega)))
  have hg_i_mem : ∀ j : Fin (n' + 2), g_i j ∈ Set.range S.nodes := fun j ↦ by
    have := j.isLt; rw [hS_range]; refine Finset.mem_coe.mpr ?_; dsimp [g_i]; split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiNL,
        Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩))
  obtain ⟨m, hm1, hm2⟩ := nest_in_strictMono_grid hn2 (Nat.le_add_left 2 n')
    S.strictMono_nodes hg_i_mono (by simpa [g_i] using hi1) (by simpa [g_i] using hi2) hg_i_mem
  refine ⟨m, ?_, ?_⟩
  · have h_eq : g_i ⟨m.1, by have := m.isLt; omega⟩ =
        subIntervalLeft (P.nodes i.castSucc) (ξ i) m := by
      rw [subIntervalLeft_def]; by_cases hm0 : m.1 = 0
      · simp [g_i, hm0]
      · simp [g_i, hm0, show m.1 ≠ n' + 1 by have := m.isLt; omega]
    exact h_eq ▸ hm1
  · have h_eq : g_i ⟨m.1 + 1, by have := m.isLt; omega⟩ =
        subIntervalRight (P.nodes i.succ) (ξ i) m := by
      rw [subIntervalRight_def]; by_cases hmn : m.1 = n' <;> simp [g_i, hmn]
    exact h_eq ▸ hm2

private lemma eLpNorm_le_of_equidistributed_subintervals {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {r : ℝ} (hr : 1 / (2 + α) < r)
    {n : ℕ} (S : TangentNodes ρ n)
    (ξ : Fin (P.numInterior + 1) → Fin ((n - P.z) / P.nonLinearCount) → ℝ)
    (hξ_eq : ∀ i, (¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0) →
      ∀ m : Fin ((n - P.z) / P.nonLinearCount + 1),
        ∫ s in erealIoo (subIntervalLeft (P.nodes i.castSucc) (ξ i) m)
          (subIntervalRight (P.nodes i.succ) (ξ i) m), |deriv (deriv ρ) s| ^ r =
          (∫ s in P.interval i, |deriv (deriv ρ) s| ^ r) /
            (((n - P.z) / P.nonLinearCount : ℕ) + 1 : ℝ))
    (tag_i : Fin (n - 1) → Fin (P.numInterior + 1))
    (tag_m : Fin (n - 1) → Fin ((n - P.z) / P.nonLinearCount + 1))
    (htag_sub : ∀ k, (¬ ∀ x ∈ P.interval (tag_i k), deriv (deriv ρ) x = 0) →
      nodeIoo S k ⊆ erealIoo (subIntervalLeft (P.nodes (tag_i k).castSucc) (ξ (tag_i k)) (tag_m k))
        (subIntervalRight (P.nodes (tag_i k).succ) (ξ (tag_i k)) (tag_m k)))
    {q C e : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (he : 1 ≤ e) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hf0 : ∀ k, (∀ x ∈ P.interval (tag_i k), deriv (deriv ρ) x = 0) →
      eLpNorm f (ENNReal.ofReal q) (volume.restrict (nodeIoo S k)) = 0)
    (hf1 : ∀ k, (¬ ∀ x ∈ P.interval (tag_i k), deriv (deriv ρ) x = 0) →
      (eLpNorm f (ENNReal.ofReal q) (volume.restrict (nodeIoo S k))) ^ q ≤
        ENNReal.ofReal (C * (∫ s in nodeIoo S k, |deriv (deriv ρ) s| ^ r) ^ e)) :
    let n' : ℕ := (n - P.z) / P.nonLinearCount
    eLpNorm f (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((C * ((n' : ℝ) + 1) ^ (1 - e) *
        (∫ s : ℝ, |deriv (deriv ρ) s| ^ r) ^ e) ^ (1 / q)) := by
  classical
  intro n'
  let g : ℝ → ℝ := fun s ↦ |deriv (deriv ρ) s| ^ r
  have hg_int := integrable_secondDeriv_rpow hα hρ hr
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hint_nn : ∀ J : Set ℝ, 0 ≤ ∫ s in J, g s := fun _ ↦ integral_nonneg hg_nn
  let NL : Finset (Fin (P.numInterior + 1)) :=
    Finset.univ.filter fun i ↦ ¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0
  let nlK : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun k ↦ ¬ ∀ x ∈ P.interval (tag_i k), deriv (deriv ρ) x = 0
  let cell := fun (i : Fin (P.numInterior + 1)) (m : Fin (n' + 1)) ↦
    Finset.univ.filter fun k : Fin (n - 1) ↦ tag_i k = i ∧ tag_m k = m
  have hmap : ∀ k ∈ nlK,
      (tag_i k, tag_m k) ∈ NL ×ˢ (Finset.univ : Finset (Fin (n' + 1))) := fun k hk ↦
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _⟩
  have h_regroup : ∑ k ∈ nlK, (∫ s in nodeIoo S k, g s) ^ e =
      ∑ i ∈ NL, ∑ m : Fin (n' + 1), ∑ k ∈ cell i m, (∫ s in nodeIoo S k, g s) ^ e := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [cell, nlK, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨rfl, rfl⟩ ↦ ⟨(Finset.mem_filter.mp hi).2, rfl, rfl⟩⟩
  have h_cell_le : ∀ i ∈ NL, ∀ m : Fin (n' + 1),
      ∑ k ∈ cell i m, (∫ s in nodeIoo S k, g s) ^ e ≤
        ((∫ s in P.interval i, g s) / ((n' : ℝ) + 1)) ^ e := fun i hi m ↦ by
    have h_rpow := sum_rpow_le_rpow_sum_real (cell i m) (fun k ↦ ∫ s in nodeIoo S k, g s)
      (fun k _ ↦ hint_nn (nodeIoo S k)) he
    have h_union_eq : ∑ k ∈ cell i m, ∫ s in nodeIoo S k, g s =
        ∫ s in ⋃ k ∈ cell i m, nodeIoo S k, g s :=
      (MeasureTheory.integral_biUnion_finset (cell i m)
        (fun _ _ ↦ (isOpen_erealIoo _ _).measurableSet)
        (fun _ _ _ _ hab ↦ pairwise_disjoint_tangentNodes_erealIoo S hab)
        (fun _ _ ↦ hg_int.integrableOn)).symm
    have h_sub_J : (⋃ k ∈ cell i m, nodeIoo S k) ⊆
        erealIoo (subIntervalLeft (P.nodes i.castSucc) (ξ i) m)
          (subIntervalRight (P.nodes i.succ) (ξ i) m) := fun s hs ↦ by
      obtain ⟨k, hk, hsk⟩ := Set.mem_iUnion₂.mp hs; obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.mp hk).2
      exact htag_sub k (Finset.mem_filter.mp hi).2 hsk
    refine h_rpow.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ hint_nn _) ?_ (by linarith))
    rw [h_union_eq, ← hξ_eq i (Finset.mem_filter.mp hi).2 m]
    exact setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall hg_nn)
      (Eventually.of_forall h_sub_J)
  have h_sum_m : ∀ i ∈ NL,
      ∑ m : Fin (n' + 1), ∑ k ∈ cell i m, (∫ s in nodeIoo S k, g s) ^ e ≤
        ((n' : ℝ) + 1) ^ (1 - e) * (∫ s in P.interval i, g s) ^ e := fun i hi ↦ by
    refine (Finset.sum_le_sum fun m _ ↦ h_cell_le i hi m).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Real.div_rpow (hint_nn _) (by positivity)]
    have hn1_pos : (0 : ℝ) < (n' : ℝ) + 1 := by positivity
    calc (((n' + 1 : ℕ) : ℝ)) * ((∫ s in P.interval i, g s) ^ e / ((n' : ℝ) + 1) ^ e)
        = (((n' : ℝ) + 1) ^ (1 : ℝ) * ((n' : ℝ) + 1) ^ (-e)) * (∫ s in P.interval i, g s) ^ e := by
          push_cast; rw [div_eq_mul_inv, Real.rpow_neg hn1_pos.le, Real.rpow_one]; ring
      _ = ((n' : ℝ) + 1) ^ (1 - e) * (∫ s in P.interval i, g s) ^ e := by
          rw [← Real.rpow_add hn1_pos, ← sub_eq_add_neg]
  have h_sum_i : ∑ i ∈ NL, (∫ s in P.interval i, g s) ^ e ≤ (∫ s : ℝ, g s) ^ e := by
    have h1 := sum_rpow_le_rpow_sum_real NL (fun i ↦ ∫ s in P.interval i, g s)
      (fun _ _ ↦ hint_nn _) he
    have h_eq : ∑ i ∈ NL, ∫ s in P.interval i, g s = ∫ s in ⋃ i ∈ NL, P.interval i, g s := by
      refine (MeasureTheory.integral_biUnion_finset NL
        (fun _ _ ↦ (isOpen_erealIoo _ _).measurableSet) (fun a _ b _ hab ↦ ?_)
        (fun _ _ ↦ hg_int.integrableOn)).symm
      refine Set.disjoint_left.mpr fun t hta htb ↦ ?_
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact (hta.2.trans_le
          (P.strictMono_nodes.le_iff_le.mpr (Fin.mk_le_mk.mpr hlt))).not_gt htb.1
      · exact (htb.2.trans_le
          (P.strictMono_nodes.le_iff_le.mpr (Fin.mk_le_mk.mpr hgt))).not_gt hta.1
    refine h1.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ hint_nn _) ?_ (by linarith))
    rw [h_eq]; exact (setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall hg_nn)
      (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)).trans_eq setIntegral_univ
  have h_total : C * ∑ k ∈ nlK, (∫ s in nodeIoo S k, g s) ^ e ≤
      C * ((n' : ℝ) + 1) ^ (1 - e) * (∫ s : ℝ, g s) ^ e := by
    have h1 : ∑ k ∈ nlK, (∫ s in nodeIoo S k, g s) ^ e ≤
        ((n' : ℝ) + 1) ^ (1 - e) * (∫ s : ℝ, g s) ^ e := by
      rw [h_regroup]
      exact (Finset.sum_le_sum h_sum_m).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left h_sum_i (Real.rpow_nonneg (by positivity) _)))
    exact (mul_le_mul_of_nonneg_left h1 hC).trans_eq (by ring)
  have h_sum_split : ∑ k : Fin (n - 1),
      (eLpNorm f (ENNReal.ofReal q) (volume.restrict (nodeIoo S k))) ^ q =
      ∑ k ∈ nlK, (eLpNorm f (ENNReal.ofReal q) (volume.restrict (nodeIoo S k))) ^ q := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (n - 1) ↦ ¬ ∀ x ∈ P.interval (tag_i k), deriv (deriv ρ) x = 0)]
    have h0 : ∑ k ∈ Finset.univ.filter
        (fun k : Fin (n - 1) ↦ ¬ ¬ ∀ x ∈ P.interval (tag_i k), deriv (deriv ρ) x = 0),
        (eLpNorm f (ENNReal.ofReal q) (volume.restrict (nodeIoo S k))) ^ q = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hf0 k (not_not.mp (Finset.mem_filter.mp hk).2), ENNReal.zero_rpow_of_pos hq]
    exact (congrArg _ h0).trans (add_zero _)
  have h_pow : (eLpNorm f (ENNReal.ofReal q) volume) ^ q ≤
      ENNReal.ofReal (C * ((n' : ℝ) + 1) ^ (1 - e) * (∫ s : ℝ, g s) ^ e) := by
    rw [eLpNorm_rpow_eq_sum_tangentNodes S hf hq, h_sum_split]
    refine (Finset.sum_le_sum fun k hk ↦ hf1 k (Finset.mem_filter.mp hk).2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg hC (Real.rpow_nonneg (hint_nn _) _),
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal h_total
  have h_root := ENNReal.rpow_le_rpow h_pow (one_div_nonneg.mpr hq.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (integral_nonneg hg_nn) _)) (one_div_nonneg.mpr hq.le)] at h_root

private lemma ennreal_half_eq_ofReal : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma subinterval_eLpNorm_le_of_nonlinear {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {p : ℝ≥0∞} {A B : ℝ}
    (htb : HasTangentBounds ρ P p A B) {n : ℕ} (S : TangentNodes ρ n) (k : Fin (n - 1))
    (i : Fin (P.numInterior + 1))
    (hi1 : P.nodes i.castSucc ≤ S.nodes ⟨k.1, by have := S.two_le; omega⟩)
    (hi2 : S.nodes ⟨k.1 + 1, by have := S.two_le; omega⟩ ≤ P.nodes i.succ)
    (hnl : ¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0) :
    eLpNorm (fun t ↦ ρ t - cpwlFromNodes S t) p (volume.restrict (nodeIoo S k)) ≤
      ENNReal.ofReal A *
        eLpNorm (deriv (deriv ρ)) (tangentValExp p) (volume.restrict (nodeIoo S k)) ∧
    eLpNorm (fun t ↦ deriv ρ t - deriv (cpwlFromNodes S) t) p (volume.restrict (nodeIoo S k)) ≤
      ENNReal.ofReal B *
        eLpNorm (deriv (deriv ρ)) (tangentDerivExp p) (volume.restrict (nodeIoo S k)) := by
  have h2 := S.two_le
  have hlt_k : S.nodes ⟨k.1, by omega⟩ < S.nodes ⟨k.1 + 1, by omega⟩ :=
    S.strictMono_nodes (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
  obtain ⟨hv, hd⟩ := cpwlFromNodes_eq_twoTangentApprox_on_nonlinear hα hρ S k hi1 hi2 hnl
    (P.isCompatibleInterval i).2.2.2
  refine ⟨(eLpNorm_congr_ae ((ae_restrict_mem (isOpen_erealIoo _ _).measurableSet).mono
      fun t ht ↦ by simp [hv t ht])).trans_le (htb.val_bound i hi1 hlt_k hi2),
    (eLpNorm_congr_ae ((ae_restrict_mem (isOpen_erealIoo _ _).measurableSet).mono
      fun t ht ↦ by simp [hd t ht])).trans_le (htb.deriv_bound i hi1 hlt_k hi2)⟩

/-! ### Convergence Rate Theorems -/

/-- Existence of an `n`-piece tangent-interpolating CPWL function `π ∈ cpwlApproxSpace ρ n`
for finite exponent `1 / α < q < ∞` achieving `O(n⁻²)` `L^q(ℝ)` value error and `O(n⁻¹)` `L^q(ℝ)`
derivative error (with global derivative/Lipschitz preservation) under `HasTangentBounds` and
`P.z ≤ n`. -/
theorem prop_cpwl_exists_finite {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {A B q : ℝ} (hq : 1 / α < q)
    (htb : HasTangentBounds ρ P (ENNReal.ofReal q) A B) {n : ℕ} (hn : P.z ≤ n) :
    ∃ π ∈ cpwlApproxSpace ρ n,
      TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
      (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
      (∀ {M : ℝ}, (∀ s : ℝ, |deriv ρ s| ≤ M) →
        (∀ t : ℝ, |deriv π t| ≤ M) ∧ ∃ hM : 0 ≤ M, LipschitzWith ⟨M, hM⟩ π) ∧
      eLpNorm (fun t ↦ ρ t - π t) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2) *
          eLpNorm (deriv (deriv ρ)) (tangentValExp (ENNReal.ofReal q)) volume ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv π t) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) * B / (n : ℝ)) *
          (eLpNorm (deriv (deriv ρ)) (tangentValExp (ENNReal.ofReal q)) volume) ^
            ((q + 1) / (2 * q + 1)) *
          (eLpNorm (deriv (deriv ρ)) ⊤ volume) ^ (q / (2 * q + 1)) := by
  classical
  have hq_pos : 0 < q := lt_trans (one_div_pos.mpr hα) hq
  let r₂ : ℝ := q / (2 * q + 1); let r₁ : ℝ := q / (q + 1)
  have hr₂_lt_r₁ : r₂ < r₁ := by
    dsimp [r₂, r₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hr₂ : 1 / (2 + α) < r₂ := by
    have h1 : 1 < q * α := (div_lt_iff₀ hα).mp hq
    dsimp [r₂]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hr₁ : 1 / (2 + α) < r₁ := lt_trans hr₂ hr₂_lt_r₁
  have hval_exp : tangentValExp (ENNReal.ofReal q) = ENNReal.ofReal r₂ := by
    rw [tangentValExp_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
  have hder_exp : tangentDerivExp (ENNReal.ofReal q) = ENNReal.ofReal r₁ := by
    rw [tangentDerivExp_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
  obtain ⟨S, h_nest_P, h_nl⟩ := exists_equidistributed_tangentNodes hα hρ P hr₂ hn
  have h2 := S.two_le; let π := cpwlFromNodes S
  have hm_val : AEStronglyMeasurable (fun t ↦ ρ t - π t) volume :=
    (hρ.continuous.measurable.sub
      (continuous_cpwlFromNodes hα hρ S).measurable).aestronglyMeasurable
  have hm_der : AEStronglyMeasurable (fun t ↦ deriv ρ t - deriv π t) volume :=
    hρ.continuous_deriv.aestronglyMeasurable.sub (aestronglyMeasurable_deriv π volume)
  refine ⟨π, ⟨S, rfl⟩, isPiecewiseAffineOn_cpwlFromNodes hα hρ S,
    continuous_cpwlFromNodes hα hρ S, ae_differentiableAt_cpwlFromNodes hα hρ S,
    fun {M} hM ↦ cpwlFromNodes_lipschitz_and_deriv_le hα hρ S hM, ?_⟩
  by_cases hκ0 : P.nonLinearCount = 0
  · have hz_lp : ∀ {f : ℝ → ℝ}, AEStronglyMeasurable f volume →
        (∀ (k : Fin (n - 1)) (i : Fin (P.numInterior + 1)),
          P.nodes i.castSucc ≤ S.nodes ⟨k.1, by omega⟩ →
          S.nodes ⟨k.1 + 1, by omega⟩ ≤ P.nodes i.succ →
          eLpNorm f (ENNReal.ofReal q) (volume.restrict (nodeIoo S k)) = 0) →
        eLpNorm f (ENNReal.ofReal q) volume = 0 := fun hf hsub ↦
      (ENNReal.rpow_eq_zero_iff_of_pos hq_pos).mp <| by
        rw [eLpNorm_rpow_eq_sum_tangentNodes S hf hq_pos]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        obtain ⟨i, hi1, hi2⟩ := h_nest_P k; rw [hsub k i hi1 hi2, ENNReal.zero_rpow_of_pos hq_pos]
    exact ⟨(hz_lp hm_val fun k i h1 h2 ↦ (subinterval_eLpNorm_eq_zero_of_affine hα hρ S k h1 h2
        (zero_on_interval_of_nonLinearCount_eq_zero P hκ0 i) _).1).trans_le zero_le,
      (hz_lp hm_der fun k i h1 h2 ↦ (subinterval_eLpNorm_eq_zero_of_affine hα hρ S k h1 h2
        (zero_on_interval_of_nonLinearCount_eq_zero P hκ0 i) _).2).trans_le zero_le⟩
  · have hκ : 1 ≤ P.nonLinearCount := Nat.pos_of_ne_zero hκ0
    obtain ⟨ξ, _, _, hξ_eq, h_sub_nest⟩ := h_nl hκ
    choose tag_i htag_i1 htag_i2 htag_m_ex using h_sub_nest
    let n' : ℕ := (n - P.z) / P.nonLinearCount
    let tag_m : Fin (n - 1) → Fin (n' + 1) := fun k ↦
      if h : ¬ ∀ x ∈ P.interval (tag_i k), deriv (deriv ρ) x = 0 then (htag_m_ex k h).choose
      else ⟨0, Nat.succ_pos _⟩
    have htag_sub : ∀ k : Fin (n - 1), (¬ ∀ x ∈ P.interval (tag_i k), deriv (deriv ρ) x = 0) →
        nodeIoo S k ⊆
          erealIoo (subIntervalLeft (P.nodes (tag_i k).castSucc) (ξ (tag_i k)) (tag_m k))
            (subIntervalRight (P.nodes (tag_i k).succ) (ξ (tag_i k)) (tag_m k)) := fun k hnl ↦ by
      dsimp only [tag_m]; split_ifs
      exact erealIoo_mono (htag_m_ex k hnl).choose_spec.1 (htag_m_ex k hnl).choose_spec.2
    let I_all : ℝ := ∫ s : ℝ, |deriv (deriv ρ) s| ^ r₂
    have hI_all_nn : 0 ≤ I_all := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hI_k_nn : ∀ J : Set ℝ, 0 ≤ ∫ s in J, |deriv (deriv ρ) s| ^ r₂ :=
      fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hinv_le := inv_succ_le_z_kappa_div_n P hn hκ
    have hn1_pos : (0 : ℝ) < (n' : ℝ) + 1 := by positivity
    have hval_univ : eLpNorm (deriv (deriv ρ)) (tangentValExp (ENNReal.ofReal q)) volume =
        ENNReal.ofReal (I_all ^ (1 / r₂)) := by
      rw [hval_exp, eLpNorm_secondDeriv_univ_eq_ofReal_integral hα hρ hr₂]
    refine ⟨?_, ?_⟩
    · have hAq_nn : 0 ≤ A ^ q := Real.rpow_nonneg htb.nonneg_A q
      refine (eLpNorm_le_of_equidistributed_subintervals hα hρ P hr₂ S ξ hξ_eq tag_i tag_m htag_sub
        hq_pos hAq_nn (by linarith : 1 ≤ 2 * q + 1) hm_val
        (fun k hz ↦ (subinterval_eLpNorm_eq_zero_of_affine hα hρ S k (htag_i1 k) (htag_i2 k) hz
          _).1) fun k hz ↦ ?_).trans ?_
      · have hbnd := (subinterval_eLpNorm_le_of_nonlinear hα hρ P htb S k (tag_i k)
          (htag_i1 k) (htag_i2 k) hz).1
        rw [hval_exp, eLpNorm_secondDeriv_eq_ofReal_integral hα hρ hr₂ (nodeIoo S k),
          ← ENNReal.ofReal_mul htb.nonneg_A] at hbnd
        refine (ENNReal.rpow_le_rpow hbnd hq_pos.le).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg htb.nonneg_A (Real.rpow_nonneg (hI_k_nn _) _))
          hq_pos.le, Real.mul_rpow htb.nonneg_A (Real.rpow_nonneg (hI_k_nn _) _),
          ← Real.rpow_mul (hI_k_nn _),
          show 1 / r₂ * q = 2 * q + 1 by dsimp [r₂]; field_simp [hq_pos.ne']]
      · have h_simp : (A ^ q * ((n' : ℝ) + 1) ^ (1 - (2 * q + 1)) * I_all ^ (2 * q + 1)) ^
            (1 / q) = ((((n' : ℝ) + 1)⁻¹) ^ 2 * A) * I_all ^ (1 / r₂) := by
          rw [Real.mul_rpow (mul_nonneg hAq_nn (Real.rpow_nonneg hn1_pos.le _))
              (Real.rpow_nonneg hI_all_nn _), Real.mul_rpow hAq_nn (Real.rpow_nonneg hn1_pos.le _),
            ← Real.rpow_mul htb.nonneg_A, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
            ← Real.rpow_mul hn1_pos.le,
            show (1 - (2 * q + 1)) * (1 / q) = (-2 : ℝ) by field_simp [hq_pos.ne']; ring,
            Real.rpow_neg hn1_pos.le, Real.rpow_two, inv_pow, ← Real.rpow_mul hI_all_nn,
            show (2 * q + 1) * (1 / q) = 1 / r₂ by dsimp [r₂]; field_simp [hq_pos.ne'], mul_comm A]
        have h_coef_le : (((n' : ℝ) + 1)⁻¹) ^ 2 * A ≤
            (P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv_le 2)
            htb.nonneg_A).trans_eq (by ring)
        rw [h_simp, ENNReal.ofReal_mul (mul_nonneg (by positivity) htb.nonneg_A), hval_univ]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h_coef_le) bot_le
    · let M_top : ℝ := (eLpNorm (deriv (deriv ρ)) ⊤ volume).toReal
      have hM_nn : 0 ≤ M_top := ENNReal.toReal_nonneg
      have htop_eq : eLpNorm (deriv (deriv ρ)) ⊤ volume = ENNReal.ofReal M_top :=
        (ENNReal.ofReal_toReal (memLp_secondDeriv_top hρ).eLpNorm_lt_top.ne).symm
      let C_der : ℝ := B ^ q * M_top ^ ((r₁ - r₂) * (q + 1))
      have hC_der_nn : 0 ≤ C_der :=
        mul_nonneg (Real.rpow_nonneg htb.nonneg_B _) (Real.rpow_nonneg hM_nn _)
      refine (eLpNorm_le_of_equidistributed_subintervals hα hρ P hr₂ S ξ hξ_eq tag_i tag_m htag_sub
        hq_pos hC_der_nn (by linarith : 1 ≤ q + 1) hm_der
        (fun k hz ↦ (subinterval_eLpNorm_eq_zero_of_affine hα hρ S k (htag_i1 k) (htag_i2 k) hz
          _).2) fun k hz ↦ ?_).trans ?_
      · have hbnd := (subinterval_eLpNorm_le_of_nonlinear hα hρ P htb S k (tag_i k)
          (htag_i1 k) (htag_i2 k) hz).2
        have hJ1_nn : 0 ≤ ∫ s in nodeIoo S k, |deriv (deriv ρ) s| ^ r₁ :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        rw [hder_exp, eLpNorm_secondDeriv_eq_ofReal_integral hα hρ hr₁ (nodeIoo S k),
          ← ENNReal.ofReal_mul htb.nonneg_B] at hbnd
        have hbnd_q := ENNReal.rpow_le_rpow hbnd hq_pos.le
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg htb.nonneg_B (Real.rpow_nonneg hJ1_nn _))
          hq_pos.le, Real.mul_rpow htb.nonneg_B (Real.rpow_nonneg hJ1_nn _), ← Real.rpow_mul hJ1_nn,
          show 1 / r₁ * q = q + 1 by dsimp [r₁]; field_simp [hq_pos.ne']] at hbnd_q
        refine hbnd_q.trans (ENNReal.ofReal_le_ofReal ?_)
        have h_pow := Real.rpow_le_rpow hJ1_nn
          (integral_secondDeriv_rpow_le_mul_top hα hρ hr₂ hr₂_lt_r₁ (nodeIoo S k))
          (by positivity : 0 ≤ q + 1)
        rw [Real.mul_rpow (Real.rpow_nonneg hM_nn _) (hI_k_nn _), ← Real.rpow_mul hM_nn] at h_pow
        exact (mul_le_mul_of_nonneg_left h_pow (Real.rpow_nonneg htb.nonneg_B _)).trans_eq
          (by dsimp [C_der]; ring)
      · have hexp_M : (r₁ - r₂) * (q + 1) * (1 / q) = q / (2 * q + 1) := by
          dsimp [r₁, r₂]
          field_simp [hq_pos.ne', (by positivity : q + 1 ≠ 0), (by positivity : 2 * q + 1 ≠ 0)]
          ring
        have hexp_I : (q + 1) * (1 / q) = (1 / r₂) * ((q + 1) / (2 * q + 1)) := by
          dsimp [r₂]; field_simp [hq_pos.ne', (by positivity : 2 * q + 1 ≠ 0)]
        have h_simp : (C_der * ((n' : ℝ) + 1) ^ (1 - (q + 1)) * I_all ^ (q + 1)) ^ (1 / q) =
            (((n' : ℝ) + 1)⁻¹ * B) * (I_all ^ (1 / r₂)) ^ ((q + 1) / (2 * q + 1)) *
              M_top ^ (q / (2 * q + 1)) := by
          dsimp only [C_der]
          rw [Real.mul_rpow (mul_nonneg hC_der_nn (Real.rpow_nonneg hn1_pos.le _))
              (Real.rpow_nonneg hI_all_nn _),
            Real.mul_rpow hC_der_nn (Real.rpow_nonneg hn1_pos.le _),
            Real.mul_rpow (Real.rpow_nonneg htb.nonneg_B _) (Real.rpow_nonneg hM_nn _),
            ← Real.rpow_mul htb.nonneg_B, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
            ← Real.rpow_mul hM_nn, hexp_M, ← Real.rpow_mul hn1_pos.le,
            show (1 - (q + 1)) * (1 / q) = (-1 : ℝ) by field_simp [hq_pos.ne']; ring,
            Real.rpow_neg_one, ← Real.rpow_mul hI_all_nn, hexp_I, Real.rpow_mul hI_all_nn]; ring
        have h_coef_le : ((n' : ℝ) + 1)⁻¹ * B ≤ (P.z * max P.nonLinearCount 1 : ℝ) * B / (n : ℝ) :=
          (mul_le_mul_of_nonneg_right hinv_le htb.nonneg_B).trans_eq (by ring)
        have hI_pow_nn : 0 ≤ (I_all ^ (1 / r₂)) ^ ((q + 1) / (2 * q + 1)) :=
          Real.rpow_nonneg (Real.rpow_nonneg hI_all_nn _) _
        rw [h_simp, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) htb.nonneg_B)
          hI_pow_nn), ENNReal.ofReal_mul (mul_nonneg (by positivity) htb.nonneg_B),
          ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI_all_nn _) (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hM_nn (by positivity), ← hval_univ, ← htop_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h_coef_le) bot_le) bot_le

/-- Existence of an `n`-piece tangent-interpolating CPWL function `π ∈ cpwlApproxSpace ρ n`
for exponent `p = ⊤` (`L^∞(ℝ)`) achieving `O(n⁻²)` uniform value error and `O(n⁻¹)` uniform
derivative error (with global derivative/Lipschitz preservation) under `HasTangentBounds` and
`P.z ≤ n`. -/
theorem prop_cpwl_exists_top {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {A B : ℝ}
    (htb : HasTangentBounds ρ P ⊤ A B) {n : ℕ} (hn : P.z ≤ n) :
    ∃ π ∈ cpwlApproxSpace ρ n,
      TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
      (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
      (∀ {M : ℝ}, (∀ s : ℝ, |deriv ρ s| ≤ M) →
        (∀ t : ℝ, |deriv π t| ≤ M) ∧ ∃ hM : 0 ≤ M, LipschitzWith ⟨M, hM⟩ π) ∧
      eLpNorm (fun t ↦ ρ t - π t) ⊤ volume ≤
        ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2) *
          eLpNorm (deriv (deriv ρ)) (1 / 2) volume ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv π t) ⊤ volume ≤
        ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) * B / (n : ℝ)) *
          (eLpNorm (deriv (deriv ρ)) (1 / 2) volume) ^ (1 / 2 : ℝ) *
          (eLpNorm (deriv (deriv ρ)) ⊤ volume) ^ (1 / 2 : ℝ) := by
  have hr_half : 1 / (2 + α) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr_one : 1 / (2 + α) < (1 : ℝ) := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨S, h_nest_P, h_nl⟩ := exists_equidistributed_tangentNodes hα hρ P hr_half hn
  have h2 := S.two_le; let π := cpwlFromNodes S
  have hm_val : AEStronglyMeasurable (fun t ↦ ρ t - π t) volume :=
    (hρ.continuous.measurable.sub
      (continuous_cpwlFromNodes hα hρ S).measurable).aestronglyMeasurable
  have hm_der : AEStronglyMeasurable (fun t ↦ deriv ρ t - deriv π t) volume :=
    hρ.continuous_deriv.aestronglyMeasurable.sub (aestronglyMeasurable_deriv π volume)
  refine ⟨π, ⟨S, rfl⟩, isPiecewiseAffineOn_cpwlFromNodes hα hρ S,
    continuous_cpwlFromNodes hα hρ S, ae_differentiableAt_cpwlFromNodes hα hρ S,
    fun {M} hM ↦ cpwlFromNodes_lipschitz_and_deriv_le hα hρ S hM, ?_⟩
  by_cases hκ0 : P.nonLinearCount = 0
  · refine ⟨eLpNorm_top_le_of_tangentNodes S hm_val fun k ↦ ?_,
      eLpNorm_top_le_of_tangentNodes S hm_der fun k ↦ ?_⟩
    · obtain ⟨i, hi1, hi2⟩ := h_nest_P k
      rw [(subinterval_eLpNorm_eq_zero_of_affine hα hρ S k hi1 hi2
        (zero_on_interval_of_nonLinearCount_eq_zero P hκ0 i) ⊤).1]; exact zero_le
    · obtain ⟨i, hi1, hi2⟩ := h_nest_P k
      rw [(subinterval_eLpNorm_eq_zero_of_affine hα hρ S k hi1 hi2
        (zero_on_interval_of_nonLinearCount_eq_zero P hκ0 i) ⊤).2]; exact zero_le
  · have hκ : 1 ≤ P.nonLinearCount := Nat.pos_of_ne_zero hκ0
    obtain ⟨ξ, _, _, hξ_eq, h_sub_nest⟩ := h_nl hκ
    let n' : ℕ := (n - P.z) / P.nonLinearCount
    have hn1_pos : (0 : ℝ) < (n' : ℝ) + 1 := by positivity
    have hinv_le := inv_succ_le_z_kappa_div_n P hn hκ
    let I_half : ℝ := ∫ s : ℝ, |deriv (deriv ρ) s| ^ (1 / 2 : ℝ)
    have hI_half_nn : 0 ≤ I_half := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hhalf_univ : eLpNorm (deriv (deriv ρ)) (1 / 2) volume =
        ENNReal.ofReal (I_half ^ (2 : ℝ)) := by
      rw [ennreal_half_eq_ofReal, eLpNorm_secondDeriv_univ_eq_ofReal_integral hα hρ hr_half,
        show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
    have h_int_sub : ∀ k : Fin (n - 1), ∀ i : Fin (P.numInterior + 1),
        (¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0) →
        (∃ m : Fin (n' + 1),
          subIntervalLeft (P.nodes i.castSucc) (ξ i) m ≤ S.nodes ⟨k.1, by omega⟩ ∧
          S.nodes ⟨k.1 + 1, by omega⟩ ≤ subIntervalRight (P.nodes i.succ) (ξ i) m) →
        ∫ s in nodeIoo S k, |deriv (deriv ρ) s| ^ (1 / 2 : ℝ) ≤ I_half / ((n' : ℝ) + 1) :=
        fun k i hnl ⟨m, hm1, hm2⟩ ↦ by
      have hg_int := integrable_secondDeriv_rpow hα hρ hr_half
      have h1 := setIntegral_mono_set hg_int.integrableOn
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall (erealIoo_mono hm1 hm2))
      have h2' : ∫ s in P.interval i, |deriv (deriv ρ) s| ^ (1 / 2 : ℝ) ≤ I_half :=
        (setIntegral_mono_set hg_int.integrableOn
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)).trans_eq setIntegral_univ
      exact (h1.trans_eq (hξ_eq i hnl m)).trans (div_le_div_of_nonneg_right h2' hn1_pos.le)
    refine ⟨eLpNorm_top_le_of_tangentNodes S hm_val fun k ↦ ?_,
      eLpNorm_top_le_of_tangentNodes S hm_der fun k ↦ ?_⟩
    · obtain ⟨i, hi1, hi2, hm_ex⟩ := h_sub_nest k
      by_cases hzero : ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0
      · rw [(subinterval_eLpNorm_eq_zero_of_affine hα hρ S k hi1 hi2 hzero ⊤).1]; exact zero_le
      · have hbnd := (subinterval_eLpNorm_le_of_nonlinear hα hρ P htb S k i hi1 hi2 hzero).1
        have hIk_nn : 0 ≤ ∫ s in nodeIoo S k, |deriv (deriv ρ) s| ^ (1 / 2 : ℝ) :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        rw [tangentValExp_top, eLpNorm_secondDeriv_eq_ofReal_integral hα hρ hr_half (nodeIoo S k),
          show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, ← ENNReal.ofReal_mul htb.nonneg_A] at hbnd
        refine hbnd.trans ?_
        have h_real : A * (∫ s in nodeIoo S k, |deriv (deriv ρ) s| ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
            ((P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2) * I_half ^ (2 : ℝ) := by
          calc A * (∫ s in nodeIoo S k, |deriv (deriv ρ) s| ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
              ≤ A * (I_half / ((n' : ℝ) + 1)) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hIk_nn (h_int_sub k i hzero (hm_ex hzero)) (by norm_num))
                  htb.nonneg_A
            _ = ((((n' : ℝ) + 1)⁻¹) ^ 2 * A) * I_half ^ (2 : ℝ) := by
                rw [Real.div_rpow hI_half_nn hn1_pos.le, Real.rpow_two ((n' : ℝ) + 1),
                  div_eq_mul_inv, inv_pow]; ring
            _ ≤ ((P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2) * I_half ^ (2 : ℝ) :=
                mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hinv_le 2) htb.nonneg_A).trans_eq (by ring))
                  (Real.rpow_nonneg hI_half_nn _)
        rw [hhalf_univ, ← ENNReal.ofReal_mul
          (div_nonneg (mul_nonneg (by positivity) htb.nonneg_A) (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal h_real
    · obtain ⟨i, hi1, hi2, hm_ex⟩ := h_sub_nest k
      by_cases hzero : ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0
      · rw [(subinterval_eLpNorm_eq_zero_of_affine hα hρ S k hi1 hi2 hzero ⊤).2]; exact zero_le
      · have hbnd := (subinterval_eLpNorm_le_of_nonlinear hα hρ P htb S k i hi1 hi2 hzero).2
        let M_top : ℝ := (eLpNorm (deriv (deriv ρ)) ⊤ volume).toReal
        have hM_nn : 0 ≤ M_top := ENNReal.toReal_nonneg
        have htop_eq : eLpNorm (deriv (deriv ρ)) ⊤ volume = ENNReal.ofReal M_top :=
          (ENNReal.ofReal_toReal (memLp_secondDeriv_top hρ).eLpNorm_lt_top.ne).symm
        rw [tangentDerivExp_top, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
          eLpNorm_secondDeriv_eq_ofReal_integral hα hρ hr_one (nodeIoo S k), div_one, Real.rpow_one,
          ← ENNReal.ofReal_mul htb.nonneg_B] at hbnd
        refine hbnd.trans ?_
        have h_interp := integral_secondDeriv_rpow_le_mul_top hα hρ hr_half
          (by norm_num : (1 / 2 : ℝ) < 1) (nodeIoo S k)
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h_interp
        have hI_sq_root : (I_half ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = I_half := by
          rw [← Real.rpow_mul hI_half_nn, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
        have h_real : B * ∫ s in nodeIoo S k, |deriv (deriv ρ) s| ^ (1 : ℝ) ≤
            ((P.z * max P.nonLinearCount 1 : ℝ) * B / (n : ℝ)) *
              (I_half ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * M_top ^ (1 / 2 : ℝ) := by
          have h1 := (mul_le_mul_of_nonneg_left h_interp htb.nonneg_B).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (h_int_sub k i hzero (hm_ex hzero)) (Real.rpow_nonneg hM_nn _)) htb.nonneg_B)
          rw [hI_sq_root]
          exact h1.trans ((by ring_nf : B * (M_top ^ (1 / 2 : ℝ) * (I_half / ((n' : ℝ) + 1))) =
            (((n' : ℝ) + 1)⁻¹ * B) * I_half * M_top ^ (1 / 2 : ℝ)).trans_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right hinv_le htb.nonneg_B).trans_eq (by ring))
              hI_half_nn) (Real.rpow_nonneg hM_nn _)))
        have hI_pow_nn : 0 ≤ (I_half ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg (Real.rpow_nonneg hI_half_nn _) _
        have hcoef_nn : 0 ≤ (P.z * max P.nonLinearCount 1 : ℝ) * B / (n : ℝ) :=
          div_nonneg (mul_nonneg (by positivity) htb.nonneg_B) (by positivity)
        refine (ENNReal.ofReal_le_ofReal h_real).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg hcoef_nn hI_pow_nn), ENNReal.ofReal_mul hcoef_nn,
          ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI_half_nn _) (by norm_num),
          ← ENNReal.ofReal_rpow_of_nonneg hM_nn (by norm_num), ← hhalf_univ, ← htop_eq]

private lemma prop_cpwl_exists_unified {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {q : ℝ≥0∞}
    (hq : ENNReal.ofReal (1 / α) < q) {A B : ℝ}
    (htb : HasTangentBounds ρ P q A B) {n : ℕ} (hn : P.z ≤ n) :
    let e₁ : ℝ := if q = ⊤ then 1 / 2 else (q.toReal + 1) / (2 * q.toReal + 1)
    let e₂ : ℝ := if q = ⊤ then 1 / 2 else q.toReal / (2 * q.toReal + 1)
    ∃ π ∈ cpwlApproxSpace ρ n,
      TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
      (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
      (∀ {M : ℝ}, (∀ s : ℝ, |deriv ρ s| ≤ M) →
        (∀ t : ℝ, |deriv π t| ≤ M) ∧ ∃ hM : 0 ≤ M, LipschitzWith ⟨M, hM⟩ π) ∧
      eLpNorm (fun t ↦ ρ t - π t) q volume ≤
        ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2) *
          eLpNorm (deriv (deriv ρ)) (tangentValExp q) volume ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv π t) q volume ≤
        ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) * B / (n : ℝ)) *
          (eLpNorm (deriv (deriv ρ)) (tangentValExp q) volume) ^ e₁ *
          (eLpNorm (deriv (deriv ρ)) ⊤ volume) ^ e₂ := by
  intro e₁ e₂; by_cases hqtop : q = ⊤
  · subst hqtop; simp only [e₁, e₂, ↓reduceIte, tangentValExp_top, ← ennreal_half_eq_ofReal]
    exact prop_cpwl_exists_top hα hρ P htb hn
  · simp only [e₁, e₂, hqtop, ↓reduceIte]; set qr : ℝ := q.toReal
    have hr : 1 / α < qr :=
      (ENNReal.toReal_ofReal (one_div_nonneg.mpr hα.le)) ▸ ENNReal.toReal_strict_mono hqtop hq
    have hq_eq : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hqtop).symm
    rw [hq_eq] at htb ⊢; exact prop_cpwl_exists_finite hα hρ P hr htb hn

/-- Unified best `L^p` convergence bound for `p ∈ (1 / α, ∞]`: every `IsBestLpApprox ρ n p π`
is piecewise-affine, continuous, a.e. differentiable, preserves global derivative/Lipschitz bounds,
and satisfies the `O(n⁻²)` `L^p(ℝ)` value approximation bound. -/
theorem prop_cpwl_bestLp {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {p : ℝ≥0∞}
    (hp : ENNReal.ofReal (1 / α) < p) {A B : ℝ}
    (htb : HasTangentBounds ρ P p A B) {n : ℕ} (hn : P.z ≤ n)
    {π : ℝ → ℝ} (hbest : IsBestLpApprox ρ n p π) :
    TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
    (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
    (∀ {M : ℝ}, (∀ s : ℝ, |deriv ρ s| ≤ M) →
      (∀ t : ℝ, |deriv π t| ≤ M) ∧ ∃ hM : 0 ≤ M, LipschitzWith ⟨M, hM⟩ π) ∧
    eLpNorm (fun t ↦ ρ t - π t) p volume ≤
      ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2) *
        eLpNorm (deriv (deriv ρ)) (tangentValExp p) volume := by
  obtain ⟨hmem, hmin⟩ := hbest; obtain ⟨S, rfl⟩ := mem_cpwlApproxSpace_iff.mp hmem
  obtain ⟨f, hf_mem, _, _, _, _, hf_val, _⟩ := prop_cpwl_exists_unified hα hρ P hp htb hn
  exact ⟨isPiecewiseAffineOn_cpwlFromNodes hα hρ S, continuous_cpwlFromNodes hα hρ S,
    ae_differentiableAt_cpwlFromNodes hα hρ S,
    fun {M} hM ↦ cpwlFromNodes_lipschitz_and_deriv_le hα hρ S hM, (hmin f hf_mem).trans hf_val⟩

/-- Best `L^q` convergence bound (`1 / α < q < ∞`) specialized from `prop_cpwl_bestLp`. -/
theorem prop_cpwl_bestLp_finite {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {A B q : ℝ} (hq : 1 / α < q)
    (htb : HasTangentBounds ρ P (ENNReal.ofReal q) A B) {n : ℕ} (hn : P.z ≤ n)
    {π : ℝ → ℝ} (hbest : IsBestLpApprox ρ n (ENNReal.ofReal q) π) :
    TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
    (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
    (∀ {M : ℝ}, (∀ s : ℝ, |deriv ρ s| ≤ M) →
      (∀ t : ℝ, |deriv π t| ≤ M) ∧ ∃ hM : 0 ≤ M, LipschitzWith ⟨M, hM⟩ π) ∧
    eLpNorm (fun t ↦ ρ t - π t) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2) *
        eLpNorm (deriv (deriv ρ)) (tangentValExp (ENNReal.ofReal q)) volume :=
  prop_cpwl_bestLp hα hρ P
    ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (one_div_pos.mpr hα) hq)).mpr hq) htb hn hbest

/-- Best `L^∞` convergence bound (`p = ⊤`) specialized from `prop_cpwl_bestLp`. -/
theorem prop_cpwl_bestLp_top {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {A B : ℝ}
    (htb : HasTangentBounds ρ P ⊤ A B) {n : ℕ} (hn : P.z ≤ n)
    {π : ℝ → ℝ} (hbest : IsBestLpApprox ρ n ⊤ π) :
    TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
    (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
    (∀ {M : ℝ}, (∀ s : ℝ, |deriv ρ s| ≤ M) →
      (∀ t : ℝ, |deriv π t| ≤ M) ∧ ∃ hM : 0 ≤ M, LipschitzWith ⟨M, hM⟩ π) ∧
    eLpNorm (fun t ↦ ρ t - π t) ⊤ volume ≤
      ENNReal.ofReal ((P.z * max P.nonLinearCount 1 : ℝ) ^ 2 * A / (n : ℝ) ^ 2) *
        eLpNorm (deriv (deriv ρ)) (1 / 2) volume := by
  rw [ennreal_half_eq_ofReal, ← tangentValExp_top]
  exact prop_cpwl_bestLp hα hρ P ENNReal.ofReal_lt_top htb hn hbest

end RepairedPropOne

section ConcreteActivations

private lemma exists_cpwlApprox_of_hasTangentBounds {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (P : CompatiblePartition ρ) {q : ℝ≥0∞}
    (hq : ENNReal.ofReal (1 / α) < q) {A B : ℝ} (htb : HasTangentBounds ρ P q A B)
    (hderiv1 : ∀ s : ℝ, |deriv ρ s| ≤ 1) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {n : ℕ}, P.z ≤ n →
        ∃ π ∈ cpwlApproxSpace ρ n,
          TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
          (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
          LipschitzWith 1 π ∧ (∀ t : ℝ, |deriv π t| ≤ 1) ∧
          eLpNorm (fun t ↦ ρ t - π t) q volume ≤ ENNReal.ofReal (C₁ / (n : ℝ) ^ 2) ∧
          eLpNorm (fun t ↦ deriv ρ t - deriv π t) q volume ≤ ENNReal.ofReal (C₂ / (n : ℝ)) := by
  let Z : ℝ := P.z * max P.nonLinearCount 1; have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
  let Ntop : ℝ := (eLpNorm (deriv (deriv ρ)) ⊤ volume).toReal
  have hNtop_nn : 0 ≤ Ntop := ENNReal.toReal_nonneg
  have hNtop_eq : eLpNorm (deriv (deriv ρ)) ⊤ volume = ENNReal.ofReal Ntop :=
    (ENNReal.ofReal_toReal (memLp_secondDeriv_top hρ).eLpNorm_lt_top.ne).symm
  let e₁ : ℝ := if q = ⊤ then 1 / 2 else (q.toReal + 1) / (2 * q.toReal + 1)
  let e₂ : ℝ := if q = ⊤ then 1 / 2 else q.toReal / (2 * q.toReal + 1)
  have he₁_nn : 0 ≤ e₁ := by dsimp [e₁]; split_ifs <;> positivity
  have he₂_nn : 0 ≤ e₂ := by dsimp [e₂]; split_ifs <;> positivity
  have hNval_ne : eLpNorm (deriv (deriv ρ)) (tangentValExp q) volume ≠ ⊤ := by
    by_cases hqtop : q = ⊤
    · subst hqtop; rw [tangentValExp_top]
      exact (memLp_secondDeriv hα hρ (by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)).eLpNorm_lt_top.ne
    · have hr : 1 / α < q.toReal :=
        (ENNReal.toReal_ofReal (one_div_nonneg.mpr hα.le)) ▸ ENNReal.toReal_strict_mono hqtop hq
      have hr_pos : 0 < q.toReal := lt_trans (one_div_pos.mpr hα) hr
      rw [tangentValExp_of_ne_top hqtop]
      exact (memLp_secondDeriv hα hρ (by
        have := (div_lt_iff₀ hα).mp hr
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)).eLpNorm_lt_top.ne
  let Nval : ℝ := (eLpNorm (deriv (deriv ρ)) (tangentValExp q) volume).toReal
  have hNval_nn : 0 ≤ Nval := ENNReal.toReal_nonneg
  have hNval_eq : eLpNorm (deriv (deriv ρ)) (tangentValExp q) volume = ENNReal.ofReal Nval :=
    (ENNReal.ofReal_toReal hNval_ne).symm
  refine ⟨Z ^ 2 * A * Nval, Z * B * Nval ^ e₁ * Ntop ^ e₂,
    mul_nonneg (mul_nonneg (sq_nonneg Z) htb.nonneg_A) hNval_nn,
    mul_nonneg (mul_nonneg (mul_nonneg hZ_nn htb.nonneg_B) (Real.rpow_nonneg hNval_nn _))
      (Real.rpow_nonneg hNtop_nn _), fun {n} hn ↦ ?_⟩
  obtain ⟨π, hmem, hpa, hcont, hae, hlip_gen, hval, hder⟩ :=
    prop_cpwl_exists_unified hα hρ P hq htb hn
  obtain ⟨hder1, ⟨hM0, hlip⟩⟩ := hlip_gen hderiv1
  refine ⟨π, hmem, hpa, hcont, hae, by rwa [show (⟨1, hM0⟩ : ℝ≥0) = 1 from Subtype.ext rfl]
    at hlip, hder1, hval.trans_eq ?_, hder.trans_eq ?_⟩
  · rw [hNval_eq, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (sq_nonneg Z) htb.nonneg_A)
      (sq_nonneg _))]; congr 1; dsimp [Z]; ring
  · rw [hNval_eq, hNtop_eq, ENNReal.ofReal_rpow_of_nonneg hNval_nn he₁_nn,
      ENNReal.ofReal_rpow_of_nonneg hNtop_nn he₂_nn,
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hZ_nn htb.nonneg_B) (Nat.cast_nonneg n)),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (mul_nonneg hZ_nn htb.nonneg_B)
        (Nat.cast_nonneg n)) (Real.rpow_nonneg hNval_nn _))]; congr 1; dsimp [Z]; ring

private lemma abs_deriv_reluSmoothSqrt_le_one {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |deriv (reluSmoothSqrt ε) s| ≤ 1 := by
  rw [deriv_reluSmoothSqrt hε]
  have hs_pos : 0 < √(s ^ 2 + 4 * ε ^ 2) := by positivity
  have habs : |s| ≤ √(s ^ 2 + 4 * ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  have hlo : -1 ≤ s / √(s ^ 2 + 4 * ε ^ 2) := (le_div_iff₀ hs_pos).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith [(div_le_one hs_pos).mpr h2]⟩

private lemma abs_deriv_tanh_le_one (s : ℝ) : |deriv Real.tanh s| ≤ 1 := by
  rw [deriv_tanh]
  exact abs_le.mpr ⟨by linarith [(Real.tanh_sq_lt_one s).le], by linarith [sq_nonneg (Real.tanh s)]⟩

/-- Unconditional `O(n⁻²)` value and `O(n⁻¹)` derivative CPWL approximation rates in `L^q(ℝ)` for
`reluSmoothSqrt ε` (`ε > 0`) across all `q ∈ (1, ∞]` and all `2 ≤ n`. -/
theorem exists_cpwlApprox_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∃ π ∈ cpwlApproxSpace (reluSmoothSqrt ε) n,
          TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
          (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
          LipschitzWith 1 π ∧ (∀ t : ℝ, |deriv π t| ≤ 1) ∧
          eLpNorm (fun t ↦ reluSmoothSqrt ε t - π t) q volume ≤
            ENNReal.ofReal (C₁ / (n : ℝ) ^ 2) ∧
          eLpNorm (fun t ↦ deriv (reluSmoothSqrt ε) t - deriv π t) q volume ≤
            ENNReal.ofReal (C₂ / (n : ℝ)) := by
  obtain ⟨A, B, htb⟩ := exists_hasTangentBounds_reluSmoothSqrt hε hq
  obtain ⟨C₁, C₂, hC₁, hC₂, h_approx⟩ := exists_cpwlApprox_of_hasTangentBounds zero_lt_one
    (inAsymptoticClass_reluSmoothSqrt hε) (compatiblePartition_reluSmoothSqrt hε)
    (by simpa using hq) htb (abs_deriv_reluSmoothSqrt_le_one hε)
  exact ⟨C₁, C₂, hC₁, hC₂, fun {n} hn ↦ h_approx hn⟩

/-- Unconditional `O(n⁻²)` value and `O(n⁻¹)` derivative CPWL approximation rates in `L^q(ℝ)` for
`Real.tanh` across all `q ∈ (0, ∞]` and all `3 ≤ n`. -/
theorem exists_cpwlApprox_tanh {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {n : ℕ}, 3 ≤ n →
        ∃ π ∈ cpwlApproxSpace Real.tanh n,
          TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
          (∀ᵐ t ∂volume, DifferentiableAt ℝ π t) ∧
          LipschitzWith 1 π ∧ (∀ t : ℝ, |deriv π t| ≤ 1) ∧
          eLpNorm (fun t ↦ Real.tanh t - π t) q volume ≤
            ENNReal.ofReal (C₁ / (n : ℝ) ^ 2) ∧
          eLpNorm (fun t ↦ deriv Real.tanh t - deriv π t) q volume ≤
            ENNReal.ofReal (C₂ / (n : ℝ)) := by
  obtain ⟨A, B, htb⟩ := exists_hasTangentBounds_tanh_of_pos hq
  let α : ℝ := if q = ⊤ then 1 else 2 / q.toReal
  have hα : 0 < α := by
    dsimp [α]; split_ifs with hqtop
    · exact zero_lt_one
    · exact div_pos zero_lt_two (ENNReal.toReal_pos hq.ne' hqtop)
  have hq' : ENNReal.ofReal (1 / α) < q := by
    dsimp [α]; split_ifs with hqtop
    · subst hqtop; simp
    · have hq_pos := ENNReal.toReal_pos hq.ne' hqtop
      rw [show (1 : ℝ) / (2 / q.toReal) = q.toReal / 2 by field_simp [hq_pos.ne']]
      exact ((ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr (by linarith)).trans_eq
        (ENNReal.ofReal_toReal hqtop)
  obtain ⟨C₁, C₂, hC₁, hC₂, h_approx⟩ := exists_cpwlApprox_of_hasTangentBounds hα
    (inAsymptoticClass_tanh hα) compatiblePartition_tanh hq' htb abs_deriv_tanh_le_one
  exact ⟨C₁, C₂, hC₁, hC₂, fun {n} hn ↦ h_approx hn⟩

/-- At `n = 2`, `cpwlApproxSpace (reluSmoothSqrt ε) 2` (`ε > 0`) is `{NeuralNetwork.relu}`. -/
theorem cpwlApproxSpace_reluSmoothSqrt_two {ε : ℝ} (hε : 0 < ε) :
    cpwlApproxSpace (reluSmoothSqrt ε) 2 = {NeuralNetwork.relu} := by
  obtain ⟨S₀, hS₀⟩ := mem_cpwlApproxSpace_iff.mp (relu_mem_cpwlApproxSpace_reluSmoothSqrt hε)
  refine Set.Subset.antisymm (fun f hf ↦ ?_)
    (Set.singleton_subset_iff.mpr (relu_mem_cpwlApproxSpace_reluSmoothSqrt hε))
  obtain ⟨S, rfl⟩ := mem_cpwlApproxSpace_iff.mp hf; rw [Set.mem_singleton_iff, hS₀]
  have hslope_ne : extSlope (reluSmoothSqrt ε) ⊥ ≠ extSlope (reluSmoothSqrt ε) ⊤ := by
    have hn0 := slantAsymptoteNeg_reluSmoothSqrt hε 0
    have hn1 := slantAsymptoteNeg_reluSmoothSqrt hε 1
    have hp0 := slantAsymptotePos_reluSmoothSqrt hε 0
    have hp1 := slantAsymptotePos_reluSmoothSqrt hε 1
    rw [slantAsymptoteNeg_apply] at hn0 hn1; rw [slantAsymptotePos_apply] at hp0 hp1
    rw [extSlope_bot, extSlope_top]; linarith
  have heq_tta : ∀ (T : TangentNodes (reluSmoothSqrt ε) 2) (t : ℝ),
      cpwlFromNodes T t = twoTangentApprox (reluSmoothSqrt ε) ⊥ ⊤ t := fun T t ↦ by
    have h0 : T.nodes 0 = ⊥ := T.nodes_zero; have h1 : T.nodes 1 = ⊤ := T.nodes_last
    have htta := cpwlFromNodes_eq_twoTangentApprox zero_lt_one
      (inAsymptoticClass_reluSmoothSqrt hε) T ⟨0, by omega⟩
      (by change t ∈ erealIcc (T.nodes 0) (T.nodes 1); rw [h0, h1, erealIcc_bot_top]; trivial)
      (by change extSlope _ (T.nodes 0) ≠ extSlope _ (T.nodes 1); rwa [h0, h1])
    change cpwlFromNodes T t = twoTangentApprox (reluSmoothSqrt ε) (T.nodes 0) (T.nodes 1) t at htta
    rwa [h0, h1] at htta
  exact funext fun t ↦ (heq_tta S t).trans (heq_tta S₀ t).symm

/-- `NeuralNetwork.relu` is a best `L^p` approximant of `reluSmoothSqrt ε` at `n = 2`. -/
theorem isBestLpApprox_relu_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (p : ℝ≥0∞) :
    IsBestLpApprox (reluSmoothSqrt ε) 2 p NeuralNetwork.relu := by
  refine ⟨relu_mem_cpwlApproxSpace_reluSmoothSqrt hε, fun f hf ↦ ?_⟩
  rw [cpwlApproxSpace_reluSmoothSqrt_two hε, Set.mem_singleton_iff] at hf; rw [hf]

/-- At `n = 3`, `cpwlApproxSpace Real.tanh 3` is `{hardTanh}`. -/
theorem cpwlApproxSpace_tanh_three :
    cpwlApproxSpace Real.tanh 3 = {hardTanh} := by
  obtain ⟨S₀, hS₀⟩ := mem_cpwlApproxSpace_iff.mp hardTanh_mem_cpwlApproxSpace_tanh
  refine Set.Subset.antisymm (fun f hf ↦ ?_)
    (Set.singleton_subset_iff.mpr hardTanh_mem_cpwlApproxSpace_tanh)
  obtain ⟨S, rfl⟩ := mem_cpwlApproxSpace_iff.mp hf; rw [Set.mem_singleton_iff, hS₀]
  let P := compatiblePartition_tanh
  have hmid : ∀ T : TangentNodes Real.tanh 3, T.nodes 1 = P.nodes 1 := fun T ↦ by
    have hmem : P.nodes 1 ∈ Set.range T.nodes := T.extZeroSet_subset (P.range_nodes ▸ ⟨1, rfl⟩)
    obtain ⟨j, hj⟩ := hmem; fin_cases j
    · exact absurd (P.nodes_zero.trans (T.nodes_zero.symm.trans hj))
        (P.strictMono_nodes (by decide : (0 : Fin 3) < 1)).ne
    · exact hj
    · exact absurd (hj.symm.trans (T.nodes_last.trans P.nodes_last.symm))
        (P.strictMono_nodes (by decide : (1 : Fin 3) < 2)).ne
  obtain ⟨r, hr⟩ : ∃ r : ℝ, P.nodes 1 = (r : EReal) := by
    suffices ∀ z, P.nodes 1 = z → ∃ r : ℝ, P.nodes 1 = (r : EReal) from this _ rfl
    intro z; induction z using EReal.rec with
    | bot =>
      exact fun h ↦ absurd (P.nodes_zero.trans h.symm)
        (P.strictMono_nodes (by decide : (0 : Fin 3) < 1)).ne
    | coe r => exact fun h ↦ ⟨r, h⟩
    | top =>
      exact fun h ↦ absurd (h.trans P.nodes_last.symm)
        (P.strictMono_nodes (by decide : (1 : Fin 3) < 2)).ne
  have hsl_bot : extSlope Real.tanh ⊥ = 0 := by
    have h0 := slantAsymptoteNeg_tanh 0; have h1 := slantAsymptoteNeg_tanh 1
    rw [slantAsymptoteNeg_apply] at h0 h1; rw [extSlope_bot]; linarith
  have hsl_top : extSlope Real.tanh ⊤ = 0 := by
    have h0 := slantAsymptotePos_tanh 0; have h1 := slantAsymptotePos_tanh 1
    rw [slantAsymptotePos_apply] at h0 h1; rw [extSlope_top]; linarith
  have hsl_r_pos : 0 < extSlope Real.tanh (r : EReal) := by
    rw [extSlope_coe, deriv_tanh]; exact sub_pos.mpr (Real.tanh_sq_lt_one r)
  have heq_left : ∀ (T : TangentNodes Real.tanh 3) {t : ℝ}, t ≤ r →
      cpwlFromNodes T t = twoTangentApprox Real.tanh ⊥ (r : EReal) t := fun T {t} htr ↦ by
    have h0 : T.nodes 0 = ⊥ := T.nodes_zero; have h1 : T.nodes 1 = (r : EReal) := (hmid T).trans hr
    have htta := cpwlFromNodes_eq_twoTangentApprox zero_lt_one
      (inAsymptoticClass_tanh zero_lt_one) T ⟨0, by omega⟩
      (by dsimp; rw [h0, h1]; exact ⟨bot_le, EReal.coe_le_coe_iff.mpr htr⟩)
      (by dsimp; rw [h0, h1, hsl_bot]; exact hsl_r_pos.ne)
    dsimp at htta; rwa [h0, h1] at htta
  have heq_right : ∀ (T : TangentNodes Real.tanh 3) {t : ℝ}, r ≤ t →
      cpwlFromNodes T t = twoTangentApprox Real.tanh (r : EReal) ⊤ t := fun T {t} hrt ↦ by
    have h1 : T.nodes 1 = (r : EReal) := (hmid T).trans hr; have h2 : T.nodes 2 = ⊤ := T.nodes_last
    have htta := cpwlFromNodes_eq_twoTangentApprox zero_lt_one
      (inAsymptoticClass_tanh zero_lt_one) T ⟨1, by omega⟩
      (by dsimp; rw [h1, h2]; exact ⟨EReal.coe_le_coe_iff.mpr hrt, le_top⟩)
      (by dsimp; rw [h1, h2, hsl_top]; exact hsl_r_pos.ne')
    dsimp at htta; rwa [h1, h2] at htta
  refine funext fun t ↦ ?_; rcases le_total t r with htr | hrt
  · exact (heq_left S htr).trans (heq_left S₀ htr).symm
  · exact (heq_right S hrt).trans (heq_right S₀ hrt).symm

/-- `hardTanh` is a best `L^p` approximant of `Real.tanh` in `cpwlApproxSpace Real.tanh 3`. -/
theorem isBestLpApprox_hardTanh_tanh (p : ℝ≥0∞) :
    IsBestLpApprox Real.tanh 3 p hardTanh := by
  refine ⟨hardTanh_mem_cpwlApproxSpace_tanh, fun f hf ↦ ?_⟩
  rw [cpwlApproxSpace_tanh_three, Set.mem_singleton_iff] at hf; rw [hf]

end ConcreteActivations

end Papers.arxiv_2303_11617
