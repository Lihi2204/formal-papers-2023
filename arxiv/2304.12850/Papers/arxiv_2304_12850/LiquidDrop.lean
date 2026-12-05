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

public import Papers.arxiv_2304_12850.BallCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nonexistence of Minimizers for the Discrete Gamow Liquid Drop Functional

Connectedness, $\ell_1$-diameter, subadditivity of the volume-constrained infimum energy $E(V)$,
linear energy upper bound, connectedness of minimizers, logarithmic lower bound on the discrete
Coulomb repulsion, and nonexistence of minimizers for sufficiently large volume $V$ in the
discrete Gamow liquid drop problem on $\mathbb{Z}^3$.

## Main declarations

- `Papers.«arxiv-2304.12850».IsLatticeConnected`, `Papers.«arxiv-2304.12850».latticeDiam`,
  `Papers.«arxiv-2304.12850».card_le_seven_mul_latticeDiam_cube`: induced-subgraph connectedness
  and $\ell_1$ diameter of finite subsets of $\mathbb{Z}^3$, with the volume-diameter bound
  $|\Omega| \le 7 \mathrm{diam}(\Omega)^3$ for $|\Omega| \ge 2$.
- `Papers.«arxiv-2304.12850».liquidDropInf_add_le`: subadditivity
  $E(V_0 + V_1) \le E(V_0) + E(V_1)$ of the volume-constrained liquid drop infimum for all
  $V_0, V_1 \in \mathbb{N}$.
- `Papers.«arxiv-2304.12850».liquidDropInf_one`,
  `Papers.«arxiv-2304.12850».isLiquidDropMinimizer_singleton`,
  `Papers.«arxiv-2304.12850».liquidDropInf_le_self`,
  `Papers.«arxiv-2304.12850».isLatticeConnected_of_isLiquidDropMinimizer`:
  exact unit-volume evaluation $E(1) = 1$, linear energy upper bound $E(V) \le V$, and
  connectedness of every liquid drop minimizer.
- `Papers.«arxiv-2304.12850».card_inter_intL1Ball_ge_of_isLatticeConnected`,
  `Papers.«arxiv-2304.12850».card_mul_log_le_liquidDropCoulomb_of_isLatticeConnected`,
  `Papers.«arxiv-2304.12850».liquidDropCoulomb_ge_of_isLatticeConnected`,
  `Papers.«arxiv-2304.12850».liquidDropCoulomb_ge_of_isLiquidDropMinimizer`: ball-growth lower
  bound $|\Omega \cap B^1_R(x)| \ge R + 1$ for connected sets and the explicit logarithmic
  Coulomb lower bound $\frac{1}{6} V \log V \le \sum_{x \ne y \in \Omega} \|x - y\|_1^{-1}$
  for $V \ge 3136$.
- `Papers.«arxiv-2304.12850».not_isLiquidDropMinimizer_of_ge`,
  `Papers.«arxiv-2304.12850».exists_no_liquidDropMinimizer_of_large_volume`: nonexistence of a
  liquid drop minimizer for every $V \ge 3136$, and hence for all $V > V_0$ with $V_0 = 3136$.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`):
  - Section 2 (lines 469–480): `Papers.«arxiv-2304.12850».IsLatticeConnected`,
    `Papers.«arxiv-2304.12850».latticeDiam`
  - `\label{lemma3-1}`: `Papers.«arxiv-2304.12850».liquidDropInf_add_le`
  - `\label{lemma3-2}`: `Papers.«arxiv-2304.12850».liquidDropInf_le_self`,
    `Papers.«arxiv-2304.12850».isLatticeConnected_of_isLiquidDropMinimizer`
  - `\label{le5.3}` and `\label{c-4}`:
    `Papers.«arxiv-2304.12850».card_inter_intL1Ball_ge_of_isLatticeConnected`,
    `Papers.«arxiv-2304.12850».liquidDropCoulomb_ge_of_isLatticeConnected`,
    `Papers.«arxiv-2304.12850».liquidDropCoulomb_ge_of_isLiquidDropMinimizer`
  - `\label{theorem1-1}`: `Papers.«arxiv-2304.12850».not_isLiquidDropMinimizer_of_ge`,
    `Papers.«arxiv-2304.12850».exists_no_liquidDropMinimizer_of_large_volume`

## Formalization notes

- In Section 2 (line 479), the displayed formula for $\mathrm{diam}(\Omega)$ writes the supremum
  over $x, y \in \mathbb{Z}^3$ instead of $x, y \in \Omega$;
  `Papers.«arxiv-2304.12850».latticeDiam` formalizes the intended supremum over $x, y \in \Omega$.
- In `\label{lemma3-1}`, the source assumes $V_0 > 1$ and $V_1 > 1$, whereas
  `Papers.«arxiv-2304.12850».liquidDropInf_add_le` holds for all $V_0, V_1 \in \mathbb{N}$.
- In `\label{lemma3-2}`(ii), the shift vector $d$ separating two disconnected components
  $\Omega_1, \Omega_2$ is written as $|d| > 1$, whereas preserving disjointness, non-adjacency,
  and strict pairwise distance increase requires $|d|$ sufficiently large relative to
  $\mathrm{diam}(\Omega)$; our proof shifts by $D = 4 R + 3$ where $\Omega \subseteq B^1_R(0)$.
- In `\label{le5.3}`, the source uses asymptotic notation $\gtrsim$ for $V \gg 1$ and writes
  $|x - y| < t$ while matching it to $|\Omega \cap B_t(x)|$; we establish exact shell counts with
  explicit constant $1/6$ for all $V \ge 3136$.
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid SimpleGraph

section ConnectednessAndDiameter

/-- A finite subset $\Omega \subset \mathbb{Z}^3$ is lattice-connected if every pair of vertices
in $\Omega$ is joined by a walk inside the subgraph of `SimpleGraph.intLatticeGraph 3` induced
by $\Omega$. -/
def IsLatticeConnected (Ω : Finset (Fin 3 → ℤ)) : Prop :=
  ((intLatticeGraph 3).induce (Ω : Set (Fin 3 → ℤ))).Preconnected

/-- Definitional unfolding of `IsLatticeConnected`. -/
lemma isLatticeConnected_def (Ω : Finset (Fin 3 → ℤ)) :
    IsLatticeConnected Ω ↔ ((intLatticeGraph 3).induce (Ω : Set (Fin 3 → ℤ))).Preconnected :=
  Iff.rfl

/-- Characterization of `IsLatticeConnected` in terms of induced-subgraph reachability. -/
lemma isLatticeConnected_iff {Ω : Finset (Fin 3 → ℤ)} :
    IsLatticeConnected Ω ↔
      ∀ x y : (Ω : Set (Fin 3 → ℤ)),
        ((intLatticeGraph 3).induce (Ω : Set (Fin 3 → ℤ))).Reachable x y :=
  Iff.rfl

@[simp]
lemma isLatticeConnected_empty : IsLatticeConnected ∅ := by
  rw [isLatticeConnected_iff]
  rintro ⟨x, hx⟩
  simp at hx

@[simp]
lemma isLatticeConnected_singleton (x : Fin 3 → ℤ) : IsLatticeConnected {x} := by
  rw [isLatticeConnected_iff]
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
  subst ha; subst hb
  exact Reachable.refl _

/-- The $\ell_1$-diameter $\max_{x, y \in \Omega} \|x - y\|_1$ of a finite subset
$\Omega \subset \mathbb{Z}^3$ (equal to $0$ when $\Omega$ is empty or a singleton). -/
def latticeDiam (Ω : Finset (Fin 3 → ℤ)) : ℕ :=
  (Ω ×ˢ Ω).sup fun p ↦ intL1Dist p.1 p.2

/-- Definitional unfolding of `latticeDiam`. -/
lemma latticeDiam_def (Ω : Finset (Fin 3 → ℤ)) :
    latticeDiam Ω = (Ω ×ˢ Ω).sup fun p ↦ intL1Dist p.1 p.2 := rfl

@[simp, grind =]
lemma latticeDiam_empty : latticeDiam ∅ = 0 := by
  simp [latticeDiam_def]

@[simp, grind =]
lemma latticeDiam_singleton (x : Fin 3 → ℤ) : latticeDiam {x} = 0 := by
  simp [latticeDiam_def]

/-- Every pair of vertices in $\Omega$ has $\ell_1$ distance at most `latticeDiam` $\Omega$. -/
lemma intL1Dist_le_latticeDiam {Ω : Finset (Fin 3 → ℤ)} {x y : Fin 3 → ℤ}
    (hx : x ∈ Ω) (hy : y ∈ Ω) :
    intL1Dist x y ≤ latticeDiam Ω :=
  Finset.le_sup (f := fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦ intL1Dist p.1 p.2) (b := (x, y))
    (Finset.mem_product.mpr ⟨hx, hy⟩)

/-- Every nonempty finite subset $\Omega \subset \mathbb{Z}^3$ contains a pair of vertices
attaining `latticeDiam` $\Omega$. -/
lemma exists_intL1Dist_eq_latticeDiam {Ω : Finset (Fin 3 → ℤ)} (hΩ : Ω.Nonempty) :
    ∃ x ∈ Ω, ∃ y ∈ Ω, intL1Dist x y = latticeDiam Ω := by
  have hprod : (Ω ×ˢ Ω).Nonempty := hΩ.product hΩ
  obtain ⟨⟨x, y⟩, hmem, hEq⟩ :=
    Finset.exists_mem_eq_sup' hprod (fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦ intL1Dist p.1 p.2)
  rw [Finset.mem_product] at hmem
  exact ⟨x, hmem.1, y, hmem.2, by rw [latticeDiam_def, ← Finset.sup'_eq_sup hprod, hEq]⟩

/-- Every finite subset $\Omega \subset \mathbb{Z}^3$ containing $x$ is contained in the closed
$\ell_1$ ball around $x$ of radius `latticeDiam` $\Omega$. -/
lemma subset_intL1Ball_latticeDiam {Ω : Finset (Fin 3 → ℤ)} {x : Fin 3 → ℤ} (hx : x ∈ Ω) :
    Ω ⊆ intL1Ball x (latticeDiam Ω) :=
  fun _ hy ↦ mem_intL1Ball.mpr (intL1Dist_le_latticeDiam hx hy)

lemma one_le_latticeDiam_of_two_le_card {Ω : Finset (Fin 3 → ℤ)} (hΩ : 2 ≤ Ω.card) :
    1 ≤ latticeDiam Ω := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Ω.card)
  have h1 : 1 ≤ intL1Dist x y := Nat.one_le_iff_ne_zero.mpr (mt intL1Dist_eq_zero_iff.mp hxy)
  exact h1.trans (intL1Dist_le_latticeDiam hx hy)

/-- Volume-diameter bound in $\mathbb{Z}^3$: any finite subset $\Omega \subset \mathbb{Z}^3$
with $|\Omega| \ge 2$ satisfies $|\Omega| \le 7 \, \mathrm{diam}(\Omega)^3$. -/
theorem card_le_seven_mul_latticeDiam_cube {Ω : Finset (Fin 3 → ℤ)} (hΩ : 2 ≤ Ω.card) :
    Ω.card ≤ 7 * (latticeDiam Ω) ^ 3 := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Ω.card)
  set D : ℕ := latticeDiam Ω
  have hD : 1 ≤ D := one_le_latticeDiam_of_two_le_card hΩ
  have hsub : Ω.card ≤ (intL1Ball x D).card :=
    Finset.card_le_card (subset_intL1Ball_latticeDiam hx)
  have hball := three_mul_card_intL1Ball_three x D
  have hD2 : D ^ 2 ≤ D ^ 3 := by nlinarith
  have hD1 : D ≤ D ^ 3 := by nlinarith
  have h1 : 1 ≤ D ^ 3 := by nlinarith
  omega

end ConnectednessAndDiameter

section SubadditivityAndMinimizerConnectedness

private lemma latticeVertexBoundary_union_of_no_adj {Ω₁ Ω₂ : Finset (Fin 3 → ℤ)}
    (hnadj : ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, ¬ (intLatticeGraph 3).Adj x y) :
    latticeVertexBoundary (Ω₁ ∪ Ω₂) =
      latticeVertexBoundary Ω₁ ∪ latticeVertexBoundary Ω₂ := by
  ext y
  simp only [mem_latticeVertexBoundary, Finset.mem_union]
  constructor
  · rintro ⟨hy₁ | hy₂, x, hx, hadj⟩
    · exact Or.inl ⟨hy₁, x, fun hx₁ ↦ hx (Or.inl hx₁), hadj⟩
    · exact Or.inr ⟨hy₂, x, fun hx₂ ↦ hx (Or.inr hx₂), hadj⟩
  · rintro (⟨hy₁, x, hx₁, hadj⟩ | ⟨hy₂, x, hx₂, hadj⟩)
    · refine ⟨Or.inl hy₁, x, ?_, hadj⟩
      rintro (hx₁' | hx₂')
      · exact hx₁ hx₁'
      · exact hnadj y hy₁ x hx₂' hadj.symm
    · refine ⟨Or.inr hy₂, x, ?_, hadj⟩
      rintro (hx₁' | hx₂')
      · exact hnadj x hx₁' y hy₂ hadj
      · exact hx₂ hx₂'

private lemma card_latticeVertexBoundary_union_of_no_adj {Ω₁ Ω₂ : Finset (Fin 3 → ℤ)}
    (hdisj : Disjoint Ω₁ Ω₂) (hnadj : ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, ¬ (intLatticeGraph 3).Adj x y) :
    (latticeVertexBoundary (Ω₁ ∪ Ω₂)).card =
      (latticeVertexBoundary Ω₁).card + (latticeVertexBoundary Ω₂).card := by
  rw [latticeVertexBoundary_union_of_no_adj hnadj, Finset.card_union_of_disjoint]
  exact hdisj.mono (latticeVertexBoundary_subset Ω₁) (latticeVertexBoundary_subset Ω₂)

private lemma liquidDropCoulomb_union_of_disjoint {Ω₁ Ω₂ : Finset (Fin 3 → ℤ)}
    (hdisj : Disjoint Ω₁ Ω₂) :
    liquidDropCoulomb (Ω₁ ∪ Ω₂) =
      liquidDropCoulomb Ω₁ + liquidDropCoulomb Ω₂ +
        2 * ∑ x ∈ Ω₁, ∑ y ∈ Ω₂, (1 : ℝ) / (intL1Dist x y : ℝ) := by
  have hne : ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, x ≠ y := fun x hx y hy hEq ↦
    Finset.disjoint_left.mp hdisj hx (hEq ▸ hy)
  have hcross₁ :
      (∑ x ∈ Ω₁, ∑ y ∈ Ω₂, if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ)) =
        ∑ x ∈ Ω₁, ∑ y ∈ Ω₂, (1 : ℝ) / (intL1Dist x y : ℝ) :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by simp [hne x hx y hy]
  have hcross₂ :
      (∑ x ∈ Ω₂, ∑ y ∈ Ω₁, if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ)) =
        ∑ x ∈ Ω₁, ∑ y ∈ Ω₂, (1 : ℝ) / (intL1Dist x y : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    simp [Ne.symm (hne x hx y hy), intL1Dist_comm]
  rw [liquidDropCoulomb_def, liquidDropCoulomb_def, liquidDropCoulomb_def,
    Finset.sum_union hdisj]
  simp_rw [Finset.sum_union hdisj]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcross₁, hcross₂]
  ring

private lemma sub_le_intL1Dist_add_intAxisPoint {x y : Fin 3 → ℤ} {R D : ℕ}
    (hx : intL1Norm x ≤ R) (hy : intL1Norm y ≤ R) :
    D ≤ intL1Dist x (y + intAxisPoint 3 0 (D : ℤ)) + 2 * R := by
  set t : Fin 3 → ℤ := intAxisPoint 3 0 (D : ℤ)
  have ht : intL1Dist 0 t = D := by simp [t]
  have hyt : intL1Dist (y + t) t = intL1Norm y := by
    have h := intL1Dist_add_right y 0 t
    simpa only [zero_add, intL1Dist_zero_right] using h
  have htri₁ := intL1Dist_triangle 0 x t
  have htri₂ := intL1Dist_triangle x (y + t) t
  rw [ht, intL1Dist_zero_left] at htri₁
  rw [hyt] at htri₂
  omega

/-- Subadditivity of the volume-constrained discrete liquid drop infimum energy:
$E(V_0 + V_1) \le E(V_0) + E(V_1)$ for all $V_0, V_1 \in \mathbb{N}$. -/
theorem liquidDropInf_add_le (V₀ V₁ : ℕ) :
    liquidDropInf (V₀ + V₁) ≤ liquidDropInf V₀ + liquidDropInf V₁ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨Ω₀, hV₀, hE₀⟩ := exists_liquidDropEnergy_lt_add V₀ hε3
  obtain ⟨Ω₁, hV₁, hE₁⟩ := exists_liquidDropEnergy_lt_add V₁ hε3
  set R : ℕ := max (Ω₀.sup intL1Norm) (Ω₁.sup intL1Norm)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (V₀ : ℝ) * (V₁ : ℝ) / (ε / 3))
  set k : ℕ := max M 2
  set D : ℕ := 2 * R + k
  set t : Fin 3 → ℤ := intAxisPoint 3 0 (D : ℤ)
  set Ω₁' : Finset (Fin 3 → ℤ) := Ω₁.map (intLatticeTranslateIso t).toEquiv.toEmbedding
  have hdist : ∀ x ∈ Ω₀, ∀ y ∈ Ω₁', k ≤ intL1Dist x y := by
    intro x hx y hy
    simp only [Ω₁', Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      intLatticeTranslateIso_apply] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    have hxR : intL1Norm x ≤ R := le_trans (Finset.le_sup hx) (le_max_left _ _)
    have hbR : intL1Norm b ≤ R := le_trans (Finset.le_sup hb) (le_max_right _ _)
    have h : D ≤ intL1Dist x (b + t) + 2 * R := sub_le_intL1Dist_add_intAxisPoint (D := D) hxR hbR
    omega
  have hk2 : 2 ≤ k := le_max_right M 2
  have hdisj : Disjoint Ω₀ Ω₁' := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    have h := hdist x hx₀ x hx₁
    simp only [intL1Dist_self] at h
    omega
  have hnadj : ∀ x ∈ Ω₀, ∀ y ∈ Ω₁', ¬ (intLatticeGraph 3).Adj x y := by
    intro x hx y hy hadj
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj
    have h := hdist x hx y hy
    omega
  have hcard : (Ω₀ ∪ Ω₁').card = V₀ + V₁ := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hV₀, hV₁]
  have hbdry : (latticeVertexBoundary (Ω₀ ∪ Ω₁')).card =
      (latticeVertexBoundary Ω₀).card + (latticeVertexBoundary Ω₁).card := by
    rw [card_latticeVertexBoundary_union_of_no_adj hdisj hnadj,
      latticeVertexBoundary_map_translate, Finset.card_map]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcross : ∑ x ∈ Ω₀, ∑ y ∈ Ω₁', (1 : ℝ) / (intL1Dist x y : ℝ) ≤
      (V₀ : ℝ) * (V₁ : ℝ) / (k : ℝ) := by
    calc
      ∑ x ∈ Ω₀, ∑ y ∈ Ω₁', (1 : ℝ) / (intL1Dist x y : ℝ)
        ≤ ∑ _x ∈ Ω₀, ∑ _y ∈ Ω₁', (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
            one_div_le_one_div_of_le hkpos (by exact_mod_cast hdist x hx y hy)
      _ = (V₀ : ℝ) * (V₁ : ℝ) / (k : ℝ) := by
          simp only [Finset.sum_const, Ω₁', Finset.card_map, hV₀, hV₁, nsmul_eq_mul]
          ring
  have hcross_lt : 2 * ((V₀ : ℝ) * (V₁ : ℝ) / (k : ℝ)) < ε / 3 := by
    have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left M 2
    have hlt : 2 * (V₀ : ℝ) * (V₁ : ℝ) < (k : ℝ) * (ε / 3) := by
      have h1 := (div_lt_iff₀ hε3).mp (hM.trans_le hMk)
      linarith
    rw [show 2 * ((V₀ : ℝ) * (V₁ : ℝ) / (k : ℝ)) = 2 * (V₀ : ℝ) * (V₁ : ℝ) / (k : ℝ) by ring,
      div_lt_iff₀ hkpos]
    linarith
  have hE : liquidDropEnergy (Ω₀ ∪ Ω₁') ≤
      liquidDropEnergy Ω₀ + liquidDropEnergy Ω₁ + 2 * ((V₀ : ℝ) * (V₁ : ℝ) / (k : ℝ)) := by
    rw [liquidDropEnergy_def, liquidDropEnergy_def, liquidDropEnergy_def, hbdry, Nat.cast_add,
      liquidDropCoulomb_union_of_disjoint hdisj, liquidDropCoulomb_map_translate]
    linarith
  have hinf := liquidDropInf_le_of_card hcard
  linarith

/-- Exact unit-volume liquid drop infimum: $E(1) = 1$. -/
@[simp, grind =]
theorem liquidDropInf_one : liquidDropInf 1 = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using liquidDropInf_le_of_card (Ω := ({0} : Finset (Fin 3 → ℤ))) rfl
  · refine le_csInf (liquidDropEnergy_image_nonempty 1) ?_
    rintro _ ⟨Ω, hΩ, rfl⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hΩ
    simp

/-- Every singleton $\{x\} \subset \mathbb{Z}^3$ is a volume-$1$ liquid drop minimizer. -/
theorem isLiquidDropMinimizer_singleton (x : Fin 3 → ℤ) : IsLiquidDropMinimizer 1 {x} :=
  ⟨Finset.card_singleton x, by simp⟩

/-- Linear upper bound on the volume-constrained discrete liquid drop infimum:
$E(V) \le V$ for every $V \in \mathbb{N}$. -/
theorem liquidDropInf_le_self (V : ℕ) : liquidDropInf V ≤ (V : ℝ) := by
  induction V with
  | zero => simp
  | succ n ih =>
    have hadd := liquidDropInf_add_le n 1
    rw [liquidDropInf_one] at hadd
    push_cast
    linarith

/-- Every minimizer $\Omega \subset \mathbb{Z}^3$ of the discrete liquid drop functional is
lattice-connected. -/
theorem isLatticeConnected_of_isLiquidDropMinimizer {V : ℕ} {Ω : Finset (Fin 3 → ℤ)}
    (hΩ : IsLiquidDropMinimizer V Ω) :
    IsLatticeConnected Ω := by
  classical
  by_contra hnc
  rw [isLatticeConnected_iff] at hnc
  push Not at hnc
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hnr⟩ := hnc
  let G := (intLatticeGraph 3).induce (Ω : Set (Fin 3 → ℤ))
  let Ω₁ : Finset (Fin 3 → ℤ) :=
    Ω.filter fun z ↦ ∃ hz : z ∈ Ω, G.Reachable ⟨x₀, hx₀⟩ ⟨z, hz⟩
  let Ω₂ : Finset (Fin 3 → ℤ) := Ω \ Ω₁
  have hx₀₁ : x₀ ∈ Ω₁ :=
    Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩
  have hy₀₂ : y₀ ∈ Ω₂ := by
    refine Finset.mem_sdiff.mpr ⟨hy₀, fun hmem ↦ ?_⟩
    obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hmem
    exact hnr hreach
  have hΩ₁_ne : Ω₁.Nonempty := ⟨x₀, hx₀₁⟩
  have hΩ₂_ne : Ω₂.Nonempty := ⟨y₀, hy₀₂⟩
  have hunion : Ω₁ ∪ Ω₂ = Ω := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hdisj : Disjoint Ω₁ Ω₂ := Finset.disjoint_sdiff
  have hnadj : ∀ a ∈ Ω₁, ∀ b ∈ Ω₂, ¬ (intLatticeGraph 3).Adj a b := by
    intro a ha b hb hadj
    obtain ⟨_, haΩ, hreach⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbΩ, hb₁⟩ := Finset.mem_sdiff.mp hb
    have hstep : G.Adj ⟨a, haΩ⟩ ⟨b, hbΩ⟩ := hadj
    exact hb₁ (Finset.mem_filter.mpr ⟨hbΩ, hbΩ, hreach.trans hstep.reachable⟩)
  set R : ℕ := Ω.sup intL1Norm
  set D : ℕ := 4 * R + 3
  set t : Fin 3 → ℤ := intAxisPoint 3 0 (D : ℤ)
  set Ω₂' : Finset (Fin 3 → ℤ) := Ω₂.map (intLatticeTranslateIso t).toEquiv.toEmbedding
  have hΩ₁_sub : Ω₁ ⊆ Ω := Finset.filter_subset _ _
  have hΩ₂_sub : Ω₂ ⊆ Ω := Finset.sdiff_subset
  have hdist_lt : ∀ a ∈ Ω₁, ∀ b ∈ Ω₂,
      0 < intL1Dist a b ∧ intL1Dist a b < intL1Dist a (b + t) ∧
        2 ≤ intL1Dist a (b + t) := by
    intro a ha b hb
    have haR : intL1Norm a ≤ R := Finset.le_sup (hΩ₁_sub ha)
    have hbR : intL1Norm b ≤ R := Finset.le_sup (hΩ₂_sub hb)
    have hab_ne : a ≠ b := fun hEq ↦ Finset.disjoint_left.mp hdisj ha (hEq ▸ hb)
    have hpos : 0 < intL1Dist a b :=
      Nat.pos_of_ne_zero (mt intL1Dist_eq_zero_iff.mp hab_ne)
    have hub : intL1Dist a b ≤ 2 * R := by
      have htri := intL1Dist_triangle a 0 b
      rw [intL1Dist_zero_right, intL1Dist_zero_left] at htri
      omega
    have hlb : D ≤ intL1Dist a (b + t) + 2 * R :=
      sub_le_intL1Dist_add_intAxisPoint (D := D) haR hbR
    exact ⟨hpos, by omega, by omega⟩
  have hdisj' : Disjoint Ω₁ Ω₂' := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [Ω₂', Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      intLatticeTranslateIso_apply] at ha'
    obtain ⟨b, hb, hEq⟩ := ha'
    have h := (hdist_lt a ha b hb).2.2
    rw [hEq, intL1Dist_self] at h
    omega
  have hnadj' : ∀ a ∈ Ω₁, ∀ y ∈ Ω₂', ¬ (intLatticeGraph 3).Adj a y := by
    intro a ha y hy hadj
    simp only [Ω₂', Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      intLatticeTranslateIso_apply] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj
    have h := (hdist_lt a ha b hb).2.2
    omega
  have hcard' : (Ω₁ ∪ Ω₂').card = V := by
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_map,
      ← Finset.card_union_of_disjoint hdisj, hunion, hΩ.1]
  have hbdry_eq : (latticeVertexBoundary (Ω₁ ∪ Ω₂')).card = (latticeVertexBoundary Ω).card := by
    rw [card_latticeVertexBoundary_union_of_no_adj hdisj' hnadj',
      latticeVertexBoundary_map_translate, Finset.card_map,
      ← card_latticeVertexBoundary_union_of_no_adj hdisj hnadj, hunion]
  have hcross_lt :
      (∑ a ∈ Ω₁, ∑ y ∈ Ω₂', (1 : ℝ) / (intL1Dist a y : ℝ)) <
        ∑ a ∈ Ω₁, ∑ b ∈ Ω₂, (1 : ℝ) / (intL1Dist a b : ℝ) := by
    simp only [Ω₂', Finset.sum_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      intLatticeTranslateIso_apply]
    refine Finset.sum_lt_sum_of_nonempty hΩ₁_ne fun a ha ↦
      Finset.sum_lt_sum_of_nonempty hΩ₂_ne fun b hb ↦ ?_
    obtain ⟨hpos, hlt, _⟩ := hdist_lt a ha b hb
    exact one_div_lt_one_div_of_lt (by exact_mod_cast hpos) (by exact_mod_cast hlt)
  have hE_lt : liquidDropEnergy (Ω₁ ∪ Ω₂') < liquidDropEnergy Ω := by
    rw [liquidDropEnergy_def, liquidDropEnergy_def, hbdry_eq,
      liquidDropCoulomb_union_of_disjoint hdisj', liquidDropCoulomb_map_translate,
      ← hunion, liquidDropCoulomb_union_of_disjoint hdisj]
    linarith
  have hinf := liquidDropInf_le_of_card hcard'
  linarith [hΩ.2]

end SubadditivityAndMinimizerConnectedness

section CoulombLowerBoundAndNonexistence

/-- Connected ball-growth lower bound: if $\Omega \subset \mathbb{Z}^3$ is lattice-connected,
$x \in \Omega$, and $2 R < \mathrm{diam}(\Omega)$, then $|\Omega \cap B^1_R(x)| \ge R + 1$. -/
theorem card_inter_intL1Ball_ge_of_isLatticeConnected {Ω : Finset (Fin 3 → ℤ)}
    (hconn : IsLatticeConnected Ω) {x : Fin 3 → ℤ} (hx : x ∈ Ω) {R : ℕ}
    (hR : 2 * R < latticeDiam Ω) :
    R + 1 ≤ (Ω ∩ intL1Ball x R).card := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_intL1Dist_eq_latticeDiam ⟨x, hx⟩
  have htri : intL1Dist u v ≤ intL1Dist x u + intL1Dist x v := by
    rw [intL1Dist_comm x u]
    exact intL1Dist_triangle u x v
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Ω, R < intL1Dist x y := by
    by_cases hxu : R < intL1Dist x u
    · exact ⟨u, hu, hxu⟩
    · exact ⟨v, hv, by omega⟩
  obtain ⟨w⟩ := (isLatticeConnected_iff.mp hconn) ⟨x, hx⟩ ⟨y, hy⟩
  have hstep : ∀ ⦃a b : (Ω : Set (Fin 3 → ℤ))⦄,
      ((intLatticeGraph 3).induce (Ω : Set (Fin 3 → ℤ))).Adj a b →
        intL1Dist x b.1 ≤ intL1Dist x a.1 + 1 := by
    intro a b hadj
    have h1 := abs_intL1Dist_sub_eq_one_of_adj x (show (intLatticeGraph 3).Adj a.1 b.1 from hadj)
    simp only [← Int.natCast_natAbs] at h1
    omega
  have hsub : Finset.range (R + 1) ⊆ (Ω ∩ intL1Ball x R).image (fun z ↦ intL1Dist x z) := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨a, _, _, _, _, _, hfa, _⟩ :=
      Walk.exists_dart_of_step_le_one (f := fun z : (Ω : Set (Fin 3 → ℤ)) ↦ intL1Dist x z.1)
        hstep w (r := k) (by simp) (by dsimp only; omega)
    refine Finset.mem_image.mpr ⟨a.1, Finset.mem_inter.mpr ⟨a.2, ?_⟩, hfa⟩
    rw [mem_intL1Ball]
    omega
  calc
    R + 1 = (Finset.range (R + 1)).card := (Finset.card_range (R + 1)).symm
    _ ≤ ((Ω ∩ intL1Ball x R).image (fun z ↦ intL1Dist x z)).card := Finset.card_le_card hsub
    _ ≤ (Ω ∩ intL1Ball x R).card := Finset.card_image_le

private lemma log_natCast_add_one_le_sum_inv (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / (t : ℝ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos' : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      rw [← Real.log_div hpos'.ne' hpos.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos' hpos)
      have hEq : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

private lemma abel_sum_Icc_div {a : ℕ → ℝ} (ha0 : a 0 = 0) (K : ℕ) :
    ∑ t ∈ Finset.Icc 1 K, (a t - a (t - 1)) / (t : ℝ) =
      (if K = 0 then 0 else a K / (K : ℝ)) +
        ∑ t ∈ Finset.Icc 1 (K - 1), a t * (1 / (t : ℝ) - 1 / ((t : ℝ) + 1)) := by
  induction K with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [ha0]
    | succ m =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih]
      have hsum :
          ∑ t ∈ Finset.Icc 1 (m + 1), a t * (1 / (t : ℝ) - 1 / ((t : ℝ) + 1)) =
            (∑ t ∈ Finset.Icc 1 m, a t * (1 / (t : ℝ) - 1 / ((t : ℝ) + 1))) +
              a (m + 1) * (1 / ((m + 1 : ℕ) : ℝ) - 1 / (((m + 1 : ℕ) : ℝ) + 1)) :=
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) _
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hsum]
      push_cast
      ring

private lemma sum_inv_le_sum_Icc_sub_div {a : ℕ → ℝ} (ha0 : a 0 = 0) {K : ℕ}
    (ha : ∀ t ∈ Finset.Icc 1 K, (t : ℝ) ≤ a t) :
    ∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / (t : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 K, (a t - a (t - 1)) / (t : ℝ) := by
  have hharm :
      ∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / (t : ℝ) =
        ∑ t ∈ Finset.Icc 1 K, (((t : ℝ) - ((t - 1 : ℕ) : ℝ)) / (t : ℝ)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht.1, Nat.cast_one]
    rw [hsub, sub_sub_cancel]
  rw [hharm, abel_sum_Icc_div (a := fun t : ℕ ↦ (t : ℝ)) (by simp) K, abel_sum_Icc_div ha0 K]
  refine add_le_add ?_ (Finset.sum_le_sum fun t ht ↦ ?_)
  · split_ifs with hK
    · exact le_rfl
    · refine div_le_div_of_nonneg_right (ha K (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hK, le_rfl⟩))
        (Nat.cast_nonneg K)
  · rw [Finset.mem_Icc] at ht
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hdiff : 0 ≤ 1 / (t : ℝ) - 1 / ((t : ℝ) + 1) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le htpos (by linarith))
    exact mul_le_mul_of_nonneg_right (ha t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩)) hdiff

/-- Diameter-logarithmic lower bound on `liquidDropCoulomb` for every
lattice-connected finite subset $\Omega \subset \mathbb{Z}^3$. -/
theorem card_mul_log_le_liquidDropCoulomb_of_isLatticeConnected {Ω : Finset (Fin 3 → ℤ)}
    (hconn : IsLatticeConnected Ω) :
    (Ω.card : ℝ) * Real.log ((((latticeDiam Ω - 1) / 2 : ℕ) : ℝ) + 1) ≤
      liquidDropCoulomb Ω := by
  set K : ℕ := (latticeDiam Ω - 1) / 2
  rw [liquidDropCoulomb_def]
  have hpoint : ∀ x ∈ Ω,
      Real.log ((K : ℝ) + 1) ≤
        ∑ y ∈ Ω, if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ) := by
    intro x hx
    let a : ℕ → ℝ := fun t ↦ ((Ω ∩ intL1Ball x t).card : ℝ) - 1
    have ha0 : a 0 = 0 := by
      have h0 : Ω ∩ intL1Ball x 0 = {x} := by
        rw [intL1Ball_zero]
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx, h⟩⟩
      simp [a, h0]
    have ha : ∀ t ∈ Finset.Icc 1 K, (t : ℝ) ≤ a t := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have h2t : 2 * t < latticeDiam Ω := by omega
      have hcard := card_inter_intL1Ball_ge_of_isLatticeConnected hconn hx h2t
      have hreal : (t : ℝ) + 1 ≤ ((Ω ∩ intL1Ball x t).card : ℝ) := by exact_mod_cast hcard
      dsimp only [a]
      linarith
    have hshell : ∀ t ∈ Finset.Icc 1 K,
        a t - a (t - 1) = ((Ω ∩ intL1Sphere x t).card : ℝ) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have hpart : Ω ∩ intL1Ball x t = (Ω ∩ intL1Ball x (t - 1)) ∪ (Ω ∩ intL1Sphere x t) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_union, mem_intL1Ball, mem_intL1Sphere]
        constructor
        · rintro ⟨hyΩ, hle⟩
          by_cases hlt : intL1Dist x y ≤ t - 1
          · exact Or.inl ⟨hyΩ, hlt⟩
          · exact Or.inr ⟨hyΩ, by omega⟩
        · rintro (⟨hyΩ, hle⟩ | ⟨hyΩ, hEq⟩)
          · exact ⟨hyΩ, by omega⟩
          · exact ⟨hyΩ, by omega⟩
      have hdisj : Disjoint (Ω ∩ intL1Ball x (t - 1)) (Ω ∩ intL1Sphere x t) := by
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [Finset.mem_inter, mem_intL1Ball, mem_intL1Sphere] at hy₁ hy₂
        omega
      have hcard : (Ω ∩ intL1Ball x t).card =
          (Ω ∩ intL1Ball x (t - 1)).card + (Ω ∩ intL1Sphere x t).card := by
        rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hreal : ((Ω ∩ intL1Ball x t).card : ℝ) =
          ((Ω ∩ intL1Ball x (t - 1)).card : ℝ) + ((Ω ∩ intL1Sphere x t).card : ℝ) := by
        exact_mod_cast hcard
      dsimp only [a]
      linarith
    have hdisj_shells :
        Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) (fun t ↦ Ω ∩ intL1Sphere x t) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hyi hyj
      simp only [Finset.mem_inter, mem_intL1Sphere] at hyi hyj
      exact hij (hyi.2.symm.trans hyj.2)
    have hsub_union : (Finset.Icc 1 K).biUnion (fun t ↦ Ω ∩ intL1Sphere x t) ⊆ Ω := by
      intro y hy
      obtain ⟨_, _, hy'⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_inter.mp hy').1
    calc
      Real.log ((K : ℝ) + 1)
        ≤ ∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / (t : ℝ) := log_natCast_add_one_le_sum_inv K
      _ ≤ ∑ t ∈ Finset.Icc 1 K, (a t - a (t - 1)) / (t : ℝ) :=
          sum_inv_le_sum_Icc_sub_div ha0 ha
      _ = ∑ t ∈ Finset.Icc 1 K, ∑ y ∈ Ω ∩ intL1Sphere x t,
            if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [hshell t ht]
          have hinner :
              (∑ y ∈ Ω ∩ intL1Sphere x t,
                if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ)) =
                ∑ _y ∈ Ω ∩ intL1Sphere x t, (1 : ℝ) / (t : ℝ) := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hdist : intL1Dist x y = t := mem_intL1Sphere.mp (Finset.mem_inter.mp hy).2
            have hne : x ≠ y := by
              intro hEq
              subst hEq
              simp only [intL1Dist_self] at hdist
              rw [Finset.mem_Icc] at ht
              omega
            simp [hne, hdist]
          rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ = ∑ y ∈ (Finset.Icc 1 K).biUnion (fun t ↦ Ω ∩ intL1Sphere x t),
            if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ) :=
          (Finset.sum_biUnion hdisj_shells).symm
      _ ≤ ∑ y ∈ Ω, if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ by
            split_ifs <;> positivity
  calc
    (Ω.card : ℝ) * Real.log ((K : ℝ) + 1)
      = ∑ _x ∈ Ω, Real.log ((K : ℝ) + 1) := by simp
    _ ≤ ∑ x ∈ Ω, ∑ y ∈ Ω, if x = y then 0 else (1 : ℝ) / (intL1Dist x y : ℝ) :=
        Finset.sum_le_sum hpoint

/-- Logarithmic Coulomb lower bound for large lattice-connected subsets of $\mathbb{Z}^3$:
if $\Omega$ is lattice-connected and $|\Omega| \ge 3136$, then
$\frac{1}{6} |\Omega| \log |\Omega| \le \sum_{x \ne y \in \Omega} \|x - y\|_1^{-1}$. -/
theorem liquidDropCoulomb_ge_of_isLatticeConnected {Ω : Finset (Fin 3 → ℤ)}
    (hconn : IsLatticeConnected Ω) (hV : 3136 ≤ Ω.card) :
    (1 / 6 : ℝ) * (Ω.card : ℝ) * Real.log (Ω.card : ℝ) ≤ liquidDropCoulomb Ω := by
  set D : ℕ := latticeDiam Ω
  set K : ℕ := (D - 1) / 2
  have hvol : Ω.card ≤ 7 * D ^ 3 := card_le_seven_mul_latticeDiam_cube (by omega)
  have hDK : D ≤ 2 * (K + 1) := by omega
  have h56 : Ω.card ≤ 56 * (K + 1) ^ 3 := by
    have hcube : D ^ 3 ≤ (2 * (K + 1)) ^ 3 := Nat.pow_le_pow_left hDK 3
    calc
      Ω.card ≤ 7 * D ^ 3 := hvol
      _ ≤ 7 * (2 * (K + 1)) ^ 3 := Nat.mul_le_mul_left 7 hcube
      _ = 56 * (K + 1) ^ 3 := by ring
  have hpow6 : Ω.card ≤ (K + 1) ^ 6 := by
    have hsq : Ω.card * Ω.card ≤ (56 * (K + 1) ^ 3) * (56 * (K + 1) ^ 3) :=
      Nat.mul_le_mul h56 h56
    have hmul : Ω.card * Ω.card ≤ Ω.card * (K + 1) ^ 6 := by
      calc
        Ω.card * Ω.card ≤ (56 * (K + 1) ^ 3) * (56 * (K + 1) ^ 3) := hsq
        _ = 3136 * (K + 1) ^ 6 := by ring
        _ ≤ Ω.card * (K + 1) ^ 6 := Nat.mul_le_mul_right ((K + 1) ^ 6) hV
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < Ω.card)
  have hlog : (1 / 6 : ℝ) * Real.log (Ω.card : ℝ) ≤ Real.log ((K : ℝ) + 1) := by
    have hcast : (Ω.card : ℝ) ≤ ((K : ℝ) + 1) ^ 6 := by exact_mod_cast hpow6
    have hVpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast (by omega : 0 < Ω.card)
    have hle := Real.log_le_log hVpos hcast
    rw [Real.log_pow] at hle
    norm_num at hle
    linarith
  have hcoul := card_mul_log_le_liquidDropCoulomb_of_isLatticeConnected hconn
  calc
    (1 / 6 : ℝ) * (Ω.card : ℝ) * Real.log (Ω.card : ℝ)
      = (Ω.card : ℝ) * ((1 / 6 : ℝ) * Real.log (Ω.card : ℝ)) := by ring
    _ ≤ (Ω.card : ℝ) * Real.log ((K : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ liquidDropCoulomb Ω := hcoul

/-- Logarithmic Coulomb lower bound for discrete liquid drop minimizers of volume $V \ge 3136$:
$\frac{1}{6} V \log V \le \sum_{x \ne y \in \Omega} \|x - y\|_1^{-1}$. -/
theorem liquidDropCoulomb_ge_of_isLiquidDropMinimizer {V : ℕ} {Ω : Finset (Fin 3 → ℤ)}
    (hV : 3136 ≤ V) (hΩ : IsLiquidDropMinimizer V Ω) :
    (1 / 6 : ℝ) * (V : ℝ) * Real.log (V : ℝ) ≤ liquidDropCoulomb Ω := by
  have hconn := isLatticeConnected_of_isLiquidDropMinimizer hΩ
  have h := liquidDropCoulomb_ge_of_isLatticeConnected hconn (hΩ.1.symm ▸ hV)
  rwa [hΩ.1] at h

/-- Explicit nonexistence of discrete liquid drop minimizers for all volumes $V \ge 3136$. -/
theorem not_isLiquidDropMinimizer_of_ge {V : ℕ} (hV : 3136 ≤ V) (Ω : Finset (Fin 3 → ℤ)) :
    ¬ IsLiquidDropMinimizer V Ω := by
  intro hΩ
  have hcoul := liquidDropCoulomb_ge_of_isLiquidDropMinimizer hV hΩ
  have hle_energy : liquidDropCoulomb Ω ≤ liquidDropEnergy Ω := by
    rw [liquidDropEnergy_def]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlin := liquidDropInf_le_self V
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hcomb : (1 / 6 : ℝ) * (V : ℝ) * Real.log (V : ℝ) ≤ (V : ℝ) := by
    linarith [hΩ.2]
  have hlog : Real.log (V : ℝ) ≤ 6 := by
    have hmul : (V : ℝ) * Real.log (V : ℝ) ≤ (V : ℝ) * 6 := by linarith
    exact le_of_mul_le_mul_left hmul hVpos
  have hexp : (V : ℝ) ≤ Real.exp 6 := by
    calc
      (V : ℝ) = Real.exp (Real.log (V : ℝ)) := (Real.exp_log hVpos).symm
      _ ≤ Real.exp 6 := Real.exp_le_exp.mpr hlog
  have hexp6 : Real.exp 6 < 729 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hpow]
    calc
      (Real.exp 1) ^ 6 < (3 : ℝ) ^ 6 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      _ = 729 := by norm_num
  have hV3136 : (3136 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  linarith

/-- Nonexistence of minimizers for the discrete Gamow liquid drop problem at large volume:
there exists $V_0 > 0$ such that for all $V > V_0$, no finite subset $\Omega \subset \mathbb{Z}^3$
is a volume-$V$ minimizer of `liquidDropEnergy`. -/
theorem exists_no_liquidDropMinimizer_of_large_volume :
    ∃ V₀ : ℕ, 0 < V₀ ∧ ∀ V : ℕ, V₀ < V →
      ¬ ∃ Ω : Finset (Fin 3 → ℤ), IsLiquidDropMinimizer V Ω :=
  ⟨3136, by norm_num, fun _ hV ⟨Ω, hΩ⟩ ↦ not_isLiquidDropMinimizer_of_ge (by omega) Ω hΩ⟩

end CoulombLowerBoundAndNonexistence

end Papers.arxiv_2304_12850
