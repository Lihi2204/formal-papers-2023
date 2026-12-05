module

/- Copyright 2026 Google LLC (Apache-2.0).
   Licensed under the Apache License, Version 2.0 (see LICENSE).

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Liu, Jun Wang, Kun Wang, Wen Yang,
   "Existence and nonexistence of minimizer for Thomas-Fermi-Dirac-von Weizsäcker model on
   lattice graph", arXiv:2304.12850, https://arxiv.org/abs/2304.12850, DOI:
   https://doi.org/10.1016/j.jde.2025.113360. The source paper is dedicated to the public
   domain under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). This Lean 4
   formalization is licensed under Apache-2.0; no endorsement by the original authors is
   implied. See Papers/arxiv-2304.12850/README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex Boundaries, $\mathbb{Z}^3$ Ball Counting, and the Discrete Liquid Drop Functional

Interior vertex boundary, exact $\ell_1$-sphere and $\ell_1$-ball counting formulas on
`SimpleGraph.intLatticeGraph 3` ($\mathbb{Z}^3$, represented as `Fin 3 → ℤ`), and the discrete
Gamow liquid drop energy functional and mass-constrained infimum.

## Main declarations

- `Papers.«arxiv-2304.12850».latticeVertexBoundary`,
  `Papers.«arxiv-2304.12850».latticeVertexBoundary_intL1Ball`,
  `Papers.«arxiv-2304.12850».card_intL1Sphere_three`,
  `Papers.«arxiv-2304.12850».card_latticeVertexBoundary_intL1Ball`,
  `Papers.«arxiv-2304.12850».three_mul_card_intL1Ball_three`,
  `Papers.«arxiv-2304.12850».card_intL1Ball_three_real`:
  interior vertex boundary of finite subsets of $\mathbb{Z}^3$ and exact surface area
  $4R^2 + 2$ ($R \ge 1$) and volume $(4R^3 + 6R^2 + 8R + 3)/3$ of $\ell_1$ balls in
  $\mathbb{Z}^3$.
- `Papers.«arxiv-2304.12850».liquidDropCoulomb`,
  `Papers.«arxiv-2304.12850».liquidDropEnergy`,
  `Papers.«arxiv-2304.12850».liquidDropInf`,
  `Papers.«arxiv-2304.12850».IsLiquidDropMinimizer`:
  discrete Gamow liquid drop functional $E(\Omega)$, volume-constrained infimum $E(V)$, and
  minimizer predicate.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`):
  - Section 1 (line 368) and `\label{lemma2-2}`:
    `Papers.«arxiv-2304.12850».latticeVertexBoundary`,
    `Papers.«arxiv-2304.12850».latticeVertexBoundary_intL1Ball`,
    `Papers.«arxiv-2304.12850».card_intL1Sphere_three`,
    `Papers.«arxiv-2304.12850».card_latticeVertexBoundary_intL1Ball`,
    `Papers.«arxiv-2304.12850».three_mul_card_intL1Ball_three`,
    `Papers.«arxiv-2304.12850».card_intL1Ball_three_real`
  - `\label{a-2}`, `\label{a-7}`, `\label{c-1}`:
    `Papers.«arxiv-2304.12850».liquidDropCoulomb`,
    `Papers.«arxiv-2304.12850».liquidDropEnergy`,
    `Papers.«arxiv-2304.12850».liquidDropInf`,
    `Papers.«arxiv-2304.12850».IsLiquidDropMinimizer`
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid SimpleGraph

section VertexBoundaryAndBallCounting

/-- The interior vertex boundary $\partial \Omega = \{ y \in \Omega \mid \exists x \notin \Omega,\,
x \sim y \}$ of a finite subset $\Omega \subset \mathbb{Z}^3$. -/
def latticeVertexBoundary (Ω : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℤ) :=
  Ω.filter fun y ↦ ∃ x ∈ intLatticeNeighbors y, x ∉ Ω

lemma latticeVertexBoundary_def (Ω : Finset (Fin 3 → ℤ)) :
    latticeVertexBoundary Ω = Ω.filter fun y ↦ ∃ x ∈ intLatticeNeighbors y, x ∉ Ω := rfl

@[simp, grind =]
lemma mem_latticeVertexBoundary {Ω : Finset (Fin 3 → ℤ)} {y : Fin 3 → ℤ} :
    y ∈ latticeVertexBoundary Ω ↔ y ∈ Ω ∧ ∃ x ∉ Ω, (intLatticeGraph 3).Adj x y := by
  rw [latticeVertexBoundary_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨x, hxN, hxΩ⟩ ↦ ⟨x, hxΩ, (mem_intLatticeNeighbors.mp hxN).symm⟩,
     fun ⟨x, hxΩ, hadj⟩ ↦ ⟨x, mem_intLatticeNeighbors.mpr hadj.symm, hxΩ⟩⟩

@[simp, grind =]
lemma latticeVertexBoundary_empty : latticeVertexBoundary ∅ = ∅ := by
  simp [latticeVertexBoundary_def]

lemma latticeVertexBoundary_subset (Ω : Finset (Fin 3 → ℤ)) : latticeVertexBoundary Ω ⊆ Ω :=
  Finset.filter_subset _ Ω

@[simp, grind =]
lemma latticeVertexBoundary_singleton (x : Fin 3 → ℤ) : latticeVertexBoundary {x} = {x} := by
  ext y
  rw [mem_latticeVertexBoundary, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro rfl
  refine ⟨rfl, y + intAxisPoint 3 0 1, ?_, ?_⟩
  · simp only [Finset.mem_singleton]
    intro hEq; have h0 := congr_fun hEq 0; simp at h0
  · rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def]; simp

/-- Translation equivariance of `latticeVertexBoundary`. -/
lemma latticeVertexBoundary_map_translate (Ω : Finset (Fin 3 → ℤ)) (t : Fin 3 → ℤ) :
    latticeVertexBoundary (Ω.map (intLatticeTranslateIso t).toEquiv.toEmbedding) =
      (latticeVertexBoundary Ω).map (intLatticeTranslateIso t).toEquiv.toEmbedding := by
  ext y
  simp only [mem_latticeVertexBoundary, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv, intLatticeTranslateIso_apply]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, x, hx, hadj⟩
    refine ⟨a, ⟨ha, x - t, fun hmem ↦ hx ⟨x - t, hmem, sub_add_cancel x t⟩, ?_⟩, rfl⟩
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj ⊢
    have h := intL1Dist_add_right (x - t) a t
    rw [sub_add_cancel] at h
    rwa [← h]
  · rintro ⟨a, ⟨ha, x, hx, hadj⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, x + t, fun ⟨b, hb, hEq⟩ ↦ hx ((add_right_cancel hEq) ▸ hb), ?_⟩
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj ⊢
    rwa [intL1Dist_add_right]

/-- The interior vertex boundary of `Combinatorics.Grid.intL1Ball` $c\;R$ in $\mathbb{Z}^3$
equals `Combinatorics.Grid.intL1Sphere` $c\;R$. -/
theorem latticeVertexBoundary_intL1Ball (c : Fin 3 → ℤ) (R : ℕ) :
    latticeVertexBoundary (intL1Ball c R) = intL1Sphere c R := by
  ext y
  rw [mem_latticeVertexBoundary, mem_intL1Ball, mem_intL1Sphere]
  constructor
  · rintro ⟨hy, x, hx, hadj⟩
    rw [mem_intL1Ball] at hx
    have h1 := abs_intL1Dist_sub_eq_one_of_adj c hadj
    simp only [← Int.natCast_natAbs] at h1
    omega
  · intro hy
    let step : ℤ := if c 0 ≤ y 0 then 1 else -1
    let x : Fin 3 → ℤ := y + intAxisPoint 3 0 step
    have hadj : (intLatticeGraph 3).Adj x y := by
      rw [intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨0, fun j hj ↦ by simp [x, hj], ?_⟩
      simp only [x, Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step, ← Int.natCast_natAbs]
      split_ifs <;> omega
    have hdist : intL1Dist c x = R + 1 := by
      have hcast : (intL1Dist c x : ℤ) = (intL1Dist c y : ℤ) + 1 := by
        have hrest : ∑ j ∈ Finset.univ.erase 0, |c j - x j| =
            ∑ j ∈ Finset.univ.erase 0, |c j - y j| :=
          Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj]
        rw [natCast_intL1Dist, natCast_intL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |c j - x j|) (Finset.mem_univ 0),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |c j - y j|) (Finset.mem_univ 0),
          hrest, show x 0 = y 0 + step by simp [x]]
        simp only [step, ← Int.natCast_natAbs]; split_ifs <;> omega
      omega
    exact ⟨hy.le, x, by rw [mem_intL1Ball]; omega, hadj⟩

lemma intL1Sphere_eq_map_zero (c : Fin 3 → ℤ) (R : ℕ) :
    intL1Sphere c R = (intL1Sphere 0 R).map (intLatticeTranslateIso c).toEquiv.toEmbedding := by
  ext x
  simp only [mem_intL1Sphere, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    intLatticeTranslateIso_apply, intL1Dist_zero_left]
  refine ⟨fun hx ↦ ⟨x - c, by rw [← intL1Dist_def, intL1Dist_comm, hx], sub_add_cancel x c⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rw [intL1Dist_def, show c - (y + c) = -y by abel, intL1Norm_neg, hy]

lemma intL1Ball_eq_map_zero (c : Fin 3 → ℤ) (R : ℕ) :
    intL1Ball c R = (intL1Ball 0 R).map (intLatticeTranslateIso c).toEquiv.toEmbedding := by
  ext x
  simp only [mem_intL1Ball, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    intLatticeTranslateIso_apply, intL1Dist_zero_left]
  refine ⟨fun hx ↦ ⟨x - c, by rw [← intL1Dist_def, intL1Dist_comm]; exact hx, sub_add_cancel x c⟩,
    ?_⟩
  rintro ⟨y, hy, rfl⟩
  rw [intL1Dist_def, show c - (y + c) = -y by abel, intL1Norm_neg]; exact hy

lemma card_intL1Sphere_translate (c t : Fin 3 → ℤ) (R : ℕ) :
    (intL1Sphere (c + t) R).card = (intL1Sphere c R).card := by
  rw [intL1Sphere_eq_map_zero (c + t) R, intL1Sphere_eq_map_zero c R,
    Finset.card_map, Finset.card_map]

lemma card_intL1Ball_translate (c t : Fin 3 → ℤ) (R : ℕ) :
    (intL1Ball (c + t) R).card = (intL1Ball c R).card := by
  rw [intL1Ball_eq_map_zero (c + t) R, intL1Ball_eq_map_zero c R,
    Finset.card_map, Finset.card_map]

lemma intL1Ball_eq_biUnion_intL1Sphere (c : Fin 3 → ℤ) (R : ℕ) :
    intL1Ball c R = (Finset.range (R + 1)).biUnion (intL1Sphere c) := by
  ext x
  simp only [mem_intL1Ball, Finset.mem_biUnion, Finset.mem_range, mem_intL1Sphere,
    Nat.lt_succ_iff]
  exact ⟨fun hx ↦ ⟨intL1Dist c x, hx, rfl⟩, fun ⟨_, hk, hx⟩ ↦ hx ▸ hk⟩

lemma sum_intL1Ball_eq_sum_range_intL1Sphere {α : Type*} [AddCommMonoid α]
    (c : Fin 3 → ℤ) (R : ℕ) (f : (Fin 3 → ℤ) → α) :
    ∑ x ∈ intL1Ball c R, f x = ∑ k ∈ Finset.range (R + 1), ∑ x ∈ intL1Sphere c k, f x := by
  rw [intL1Ball_eq_biUnion_intL1Sphere, Finset.sum_biUnion]
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_intL1Sphere] at hxi hxj
  exact hij (hxi.symm.trans hxj)

private lemma card_intL1Ball_eq_sum_range_card_intL1Sphere (c : Fin 3 → ℤ) (R : ℕ) :
    (intL1Ball c R).card = ∑ k ∈ Finset.range (R + 1), (intL1Sphere c k).card := by
  simpa using sum_intL1Ball_eq_sum_range_intL1Sphere c R (fun _ ↦ (1 : ℕ))

private def pairL1Sphere (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
    fun p ↦ p.1.natAbs + p.2.natAbs = k

private lemma mem_pairL1Sphere {k : ℕ} {p : ℤ × ℤ} :
    p ∈ pairL1Sphere k ↔ p.1.natAbs + p.2.natAbs = k := by
  simp only [pairL1Sphere, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

private lemma card_pairL1Sphere_zero : (pairL1Sphere 0).card = 1 := by
  have h : pairL1Sphere 0 = {(0, 0)} := by
    ext p; rw [mem_pairL1Sphere, Finset.mem_singleton, Prod.ext_iff]; omega
  rw [h, Finset.card_singleton]

private lemma card_pairL1Sphere_pos {k : ℕ} (hk : 1 ≤ k) : (pairL1Sphere k).card = 4 * k := by
  let f : Fin 4 × Fin k → ℤ × ℤ := fun ⟨q, j⟩ ↦
    match q with
    | ⟨0, _⟩ => ((j : ℤ), (k : ℤ) - (j : ℤ))
    | ⟨1, _⟩ => ((k : ℤ) - (j : ℤ), -(j : ℤ))
    | ⟨2, _⟩ => (-(j : ℤ), -((k : ℤ) - (j : ℤ)))
    | ⟨3, _⟩ => (-((k : ℤ) - (j : ℤ)), (j : ℤ))
  have hf_mem : ∀ qj : Fin 4 × Fin k, f qj ∈ pairL1Sphere k := by
    rintro ⟨⟨q, hq⟩, ⟨j, hj⟩⟩
    rw [mem_pairL1Sphere]
    match q, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [f]; omega
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨q₁, hq₁⟩, j₁⟩ ⟨⟨q₂, hq₂⟩, j₂⟩ hEq
    have h1 := congr_arg Prod.fst hEq
    have h2 := congr_arg Prod.snd hEq
    match q₁, hq₁, q₂, hq₂ with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ =>
      simp only [f] at h1 h2; congr 1; exact Fin.ext (by omega)
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
      simp only [f] at h1 h2; omega
  have himg : Finset.univ.image f = pairL1Sphere k := by
    ext ⟨a, b⟩
    rw [Finset.mem_image, mem_pairL1Sphere]
    refine ⟨fun ⟨qj, _, hEq⟩ ↦ hEq ▸ mem_pairL1Sphere.mp (hf_mem qj), fun hab ↦ ?_⟩
    by_cases h0 : 0 ≤ a ∧ 0 < b
    · have ha : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg h0.1
      refine ⟨(⟨0, by omega⟩, ⟨a.natAbs, by omega⟩), Finset.mem_univ _, ?_⟩
      exact Prod.ext (by simpa [f] using ha) (by simp only [f]; omega)
    · by_cases h1 : 0 < a ∧ b ≤ 0
      · have hb : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos h1.2
        refine ⟨(⟨1, by omega⟩, ⟨b.natAbs, by omega⟩), Finset.mem_univ _, ?_⟩
        exact Prod.ext (by simp only [f]; omega) (by simp only [f]; omega)
      · by_cases h2 : a ≤ 0 ∧ b < 0
        · have ha : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos h2.1
          refine ⟨(⟨2, by omega⟩, ⟨a.natAbs, by omega⟩), Finset.mem_univ _, ?_⟩
          exact Prod.ext (by simp only [f]; omega) (by simp only [f]; omega)
        · have h3 : a < 0 ∧ 0 ≤ b := by omega
          have hb : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg h3.2
          refine ⟨(⟨3, by omega⟩, ⟨b.natAbs, by omega⟩), Finset.mem_univ _, ?_⟩
          exact Prod.ext (by simp only [f]; omega) (by simpa [f] using hb)
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma sum_Icc_neg_self_natAbs (R : ℕ) (g : ℕ → ℕ) :
    ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), g a.natAbs =
      g 0 + 2 * ∑ k ∈ Finset.range R, g (k + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hset : Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
        insert (-((R + 1 : ℕ) : ℤ))
          (insert ((R + 1 : ℕ) : ℤ) (Finset.Icc (-(R : ℤ)) (R : ℤ))) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ,
      show (-((R + 1 : ℕ) : ℤ)).natAbs = R + 1 by omega,
      show ((R + 1 : ℕ) : ℤ).natAbs = R + 1 by omega]
    ring

private lemma sum_range_card_pairL1Sphere (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (pairL1Sphere j).card = 2 * n ^ 2 + 2 * n + 1 := by
  induction n with
  | zero => simp [card_pairL1Sphere_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, card_pairL1Sphere_pos (by omega : 1 ≤ n + 1)]
    ring

private lemma card_intL1Sphere_three_zero {R : ℕ} (hR : 1 ≤ R) :
    (intL1Sphere (0 : Fin 3 → ℤ) R).card = 4 * R ^ 2 + 2 := by
  have hfiber : (intL1Sphere (0 : Fin 3 → ℤ) R).card =
      ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ((intL1Sphere (0 : Fin 3 → ℤ) R).filter fun x ↦ x 0 = a).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 3 → ℤ ↦ x 0) fun x hx ↦ ?_
    simp only [Finset.mem_coe, mem_intL1Sphere, intL1Dist_zero_left, intL1Norm_def,
      Fin.sum_univ_three] at hx
    simp only [Finset.mem_coe, Finset.mem_Icc]; omega
  have hcard_slice : ∀ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ((intL1Sphere (0 : Fin 3 → ℤ) R).filter fun x ↦ x 0 = a).card =
        (pairL1Sphere (R - a.natAbs)).card := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    refine Finset.card_bij (fun x _ ↦ (x 1, x 2)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, mem_intL1Sphere, intL1Dist_zero_left, intL1Norm_def,
        Fin.sum_univ_three] at hx
      rw [mem_pairL1Sphere]; omega
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_filter] at hx₁ hx₂
      ext i; fin_cases i
      · exact hx₁.2.trans hx₂.2.symm
      · exact congr_arg Prod.fst hEq
      · exact congr_arg Prod.snd hEq
    · intro ⟨b, c⟩ hbc
      rw [mem_pairL1Sphere] at hbc
      refine ⟨![a, b, c], ?_, rfl⟩
      simp only [Finset.mem_filter, mem_intL1Sphere, intL1Dist_zero_left, intL1Norm_def,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by omega, trivial⟩
  rw [hfiber, Finset.sum_congr rfl hcard_slice,
    sum_Icc_neg_self_natAbs R (fun k ↦ (pairL1Sphere (R - k)).card)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  have hrev : ∑ k ∈ Finset.range (n + 1), (pairL1Sphere (n + 1 - (k + 1))).card =
      ∑ j ∈ Finset.range (n + 1), (pairL1Sphere j).card :=
    Finset.sum_nbij' (fun k ↦ n - k) (fun j ↦ n - j)
      (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; congr 2; omega)
  simp only [Nat.succ_eq_add_one]
  rw [Nat.sub_zero, hrev, card_pairL1Sphere_pos (by omega : 1 ≤ n + 1),
    sum_range_card_pairL1Sphere n]
  ring

/-- Exact cardinality of an $\ell_1$ sphere of radius $R \ge 1$ in $\mathbb{Z}^3$:
$|S^1_R(c)| = 4R^2 + 2$. -/
theorem card_intL1Sphere_three (c : Fin 3 → ℤ) {R : ℕ} (hR : 1 ≤ R) :
    (intL1Sphere c R).card = 4 * R ^ 2 + 2 := by
  rw [intL1Sphere_eq_map_zero c R, Finset.card_map, card_intL1Sphere_three_zero hR]

/-- Exact vertex boundary cardinality of a closed $\ell_1$ ball of radius $R \ge 1$ in
$\mathbb{Z}^3$: $|\partial B^1_R(c)| = 4R^2 + 2$. -/
theorem card_latticeVertexBoundary_intL1Ball (c : Fin 3 → ℤ) {R : ℕ} (hR : 1 ≤ R) :
    (latticeVertexBoundary (intL1Ball c R)).card = 4 * R ^ 2 + 2 := by
  rw [latticeVertexBoundary_intL1Ball, card_intL1Sphere_three c hR]

/-- Exact cleared-denominator volume formula for a closed $\ell_1$ ball in $\mathbb{Z}^3$:
$3 |B^1_R(c)| = 4R^3 + 6R^2 + 8R + 3$. -/
theorem three_mul_card_intL1Ball_three (c : Fin 3 → ℤ) (R : ℕ) :
    3 * (intL1Ball c R).card = 4 * R ^ 3 + 6 * R ^ 2 + 8 * R + 3 := by
  induction R with
  | zero => simp [intL1Ball_zero]
  | succ R ih =>
    have hstep : (intL1Ball c (R + 1)).card =
        (intL1Ball c R).card + (intL1Sphere c (R + 1)).card := by
      rw [card_intL1Ball_eq_sum_range_card_intL1Sphere,
        card_intL1Ball_eq_sum_range_card_intL1Sphere, Finset.sum_range_succ]
    rw [hstep, mul_add, ih, card_intL1Sphere_three c (Nat.succ_pos R)]
    simp only [Nat.succ_eq_add_one]; ring

/-- Real-valued exact volume formula for a closed $\ell_1$ ball in $\mathbb{Z}^3$:
$|B^1_R(c)| = (4R^3 + 6R^2 + 8R + 3) / 3$. -/
theorem card_intL1Ball_three_real (c : Fin 3 → ℤ) (R : ℕ) :
    ((intL1Ball c R).card : ℝ) =
      (4 * (R : ℝ) ^ 3 + 6 * (R : ℝ) ^ 2 + 8 * (R : ℝ) + 3) / 3 := by
  have h : (3 : ℝ) * ((intL1Ball c R).card : ℝ) =
      4 * (R : ℝ) ^ 3 + 6 * (R : ℝ) ^ 2 + 8 * (R : ℝ) + 3 := by
    exact_mod_cast three_mul_card_intL1Ball_three c R
  linarith

end VertexBoundaryAndBallCounting

section LiquidDropFunctional

/-- The discrete nonlocal Coulomb interaction
$\sum_{x, y \in \Omega,\, x \ne y} \frac{1}{\|x - y\|_1}$ of a finite subset
$\Omega \subset \mathbb{Z}^3$. -/
noncomputable def liquidDropCoulomb (Ω : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑ x ∈ Ω, ∑ y ∈ Ω, if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ)

lemma liquidDropCoulomb_def (Ω : Finset (Fin 3 → ℤ)) :
    liquidDropCoulomb Ω =
      ∑ x ∈ Ω, ∑ y ∈ Ω, if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ) := rfl

/-- The discrete Gamow liquid drop energy
$E(\Omega) = |\partial \Omega| + \sum_{x, y \in \Omega,\, x \ne y} \frac{1}{\|x - y\|_1}$. -/
noncomputable def liquidDropEnergy (Ω : Finset (Fin 3 → ℤ)) : ℝ :=
  ((latticeVertexBoundary Ω).card : ℝ) + liquidDropCoulomb Ω

lemma liquidDropEnergy_def (Ω : Finset (Fin 3 → ℤ)) :
    liquidDropEnergy Ω = ((latticeVertexBoundary Ω).card : ℝ) + liquidDropCoulomb Ω := rfl

/-- The volume-constrained discrete liquid drop infimum energy
$E(V) = \inf \{ E(\Omega) \mid \Omega \subset \mathbb{Z}^3,\; |\Omega| = V \}$. -/
noncomputable def liquidDropInf (V : ℕ) : ℝ :=
  sInf (liquidDropEnergy '' {Ω : Finset (Fin 3 → ℤ) | Ω.card = V})

lemma liquidDropInf_def (V : ℕ) :
    liquidDropInf V = sInf (liquidDropEnergy '' {Ω : Finset (Fin 3 → ℤ) | Ω.card = V}) := rfl

/-- Predicate stating that $\Omega \subset \mathbb{Z}^3$ attains the volume-$V$ liquid drop
infimum `liquidDropInf`. -/
def IsLiquidDropMinimizer (V : ℕ) (Ω : Finset (Fin 3 → ℤ)) : Prop :=
  Ω.card = V ∧ liquidDropEnergy Ω = liquidDropInf V

lemma isLiquidDropMinimizer_iff {V : ℕ} {Ω : Finset (Fin 3 → ℤ)} :
    IsLiquidDropMinimizer V Ω ↔ Ω.card = V ∧ liquidDropEnergy Ω = liquidDropInf V := Iff.rfl

@[simp, grind =]
lemma liquidDropCoulomb_empty : liquidDropCoulomb ∅ = 0 := by simp [liquidDropCoulomb_def]

@[simp, grind =]
lemma liquidDropCoulomb_singleton (x : Fin 3 → ℤ) : liquidDropCoulomb {x} = 0 := by
  simp [liquidDropCoulomb_def]

lemma liquidDropCoulomb_nonneg (Ω : Finset (Fin 3 → ℤ)) : 0 ≤ liquidDropCoulomb Ω :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

lemma liquidDropCoulomb_map_translate (Ω : Finset (Fin 3 → ℤ)) (t : Fin 3 → ℤ) :
    liquidDropCoulomb (Ω.map (intLatticeTranslateIso t).toEquiv.toEmbedding) =
      liquidDropCoulomb Ω := by
  simp only [liquidDropCoulomb_def, Finset.sum_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv, intLatticeTranslateIso_apply, add_left_inj, intL1Dist_add_right]

lemma liquidDropCoulomb_le_card_sq (Ω : Finset (Fin 3 → ℤ)) :
    liquidDropCoulomb Ω ≤ (Ω.card : ℝ) ^ 2 := by
  rw [liquidDropCoulomb_def]
  calc
    ∑ x ∈ Ω, ∑ y ∈ Ω, (if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ))
      ≤ ∑ _x ∈ Ω, ∑ _y ∈ Ω, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          split_ifs with h
          · norm_num
          · have h1 : (1 : ℝ) ≤ (intL1Dist x y : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt intL1Dist_eq_zero_iff.mp h)
            exact div_le_one_of_le₀ h1 (by positivity)
    _ = (Ω.card : ℝ) ^ 2 := by simp [sq]

@[simp, grind =]
lemma liquidDropEnergy_empty : liquidDropEnergy ∅ = 0 := by simp [liquidDropEnergy_def]

@[simp, grind =]
lemma liquidDropEnergy_singleton (x : Fin 3 → ℤ) : liquidDropEnergy {x} = 1 := by
  simp [liquidDropEnergy_def]

lemma liquidDropEnergy_nonneg (Ω : Finset (Fin 3 → ℤ)) : 0 ≤ liquidDropEnergy Ω :=
  add_nonneg (Nat.cast_nonneg _) (liquidDropCoulomb_nonneg Ω)

lemma liquidDropEnergy_map_translate (Ω : Finset (Fin 3 → ℤ)) (t : Fin 3 → ℤ) :
    liquidDropEnergy (Ω.map (intLatticeTranslateIso t).toEquiv.toEmbedding) =
      liquidDropEnergy Ω := by
  rw [liquidDropEnergy_def, latticeVertexBoundary_map_translate, Finset.card_map,
    liquidDropCoulomb_map_translate, ← liquidDropEnergy_def]

lemma liquidDropEnergy_image_nonempty (V : ℕ) :
    (liquidDropEnergy '' {Ω : Finset (Fin 3 → ℤ) | Ω.card = V}).Nonempty := by
  have hinj : Function.Injective (fun n : ℕ ↦ intAxisPoint 3 0 (n : ℤ)) := fun m n h ↦ by
    have h0 := congr_fun h 0
    simpa only [intAxisPoint_apply, ↓reduceIte, Nat.cast_inj] using h0
  refine ⟨_, (Finset.range V).image fun n : ℕ ↦ intAxisPoint 3 0 (n : ℤ), ?_, rfl⟩
  change ((Finset.range V).image fun n : ℕ ↦ intAxisPoint 3 0 (n : ℤ)).card = V
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

lemma liquidDropEnergy_image_bddBelow (V : ℕ) :
    BddBelow (liquidDropEnergy '' {Ω : Finset (Fin 3 → ℤ) | Ω.card = V}) :=
  ⟨0, by rintro _ ⟨Ω, _, rfl⟩; exact liquidDropEnergy_nonneg Ω⟩

lemma liquidDropInf_le_of_card {V : ℕ} {Ω : Finset (Fin 3 → ℤ)} (hΩ : Ω.card = V) :
    liquidDropInf V ≤ liquidDropEnergy Ω :=
  csInf_le (liquidDropEnergy_image_bddBelow V) ⟨Ω, hΩ, rfl⟩

lemma liquidDropInf_nonneg (V : ℕ) : 0 ≤ liquidDropInf V :=
  le_csInf (liquidDropEnergy_image_nonempty V) <| by
    rintro _ ⟨Ω, _, rfl⟩; exact liquidDropEnergy_nonneg Ω

@[simp, grind =]
lemma liquidDropInf_zero : liquidDropInf 0 = 0 :=
  le_antisymm (by simpa using liquidDropInf_le_of_card (Ω := (∅ : Finset (Fin 3 → ℤ))) rfl)
    (liquidDropInf_nonneg 0)

lemma exists_liquidDropEnergy_lt_add (V : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : Finset (Fin 3 → ℤ), Ω.card = V ∧ liquidDropEnergy Ω < liquidDropInf V + ε := by
  obtain ⟨_, ⟨Ω, hΩ, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (liquidDropEnergy_image_nonempty V)
      (lt_add_of_pos_right (liquidDropInf V) hε)
  exact ⟨Ω, hΩ, hlt⟩

end LiquidDropFunctional

end Papers.arxiv_2304_12850
