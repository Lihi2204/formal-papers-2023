/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v2), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.BinaryPolyhedra
public import Papers.arxiv_2303_18158.ProblemSets

/-!
# Closed Convex Hulls of Unconstrained Rank-One Sets with Connected Co-Occurrence Graphs

This module formalizes Section 3.2.1 of Shafiee and Kılınç-Karzan (`arxiv-2303.18158`), giving a
compact extended formulation for the closed convex hull of the unconstrained rank-one mixed-binary
epigraph set `rankOneSet Set.univ Z a h` when the co-occurrence graph `cooccurrenceGraph Z` is
connected:

1. **Connected co-occurrence graph**: every reachable pair in `cooccurrenceGraph Z` produces an
   orthogonal recession direction in the `x`-coordinates of
   `closure (convexHull ℝ (rankOneSet Set.univ Z a h))`, so when `cooccurrenceGraph Z` is connected
   every vector `xbar` with `∑ i, a i * xbar i = 0` is a recession direction. Dropping individual
   complementarity constraints yields the single-complementarity extended set
   `rankOneConnectedExt Z a h`, whose closed convex hull is characterized via
   `closure_convexHull_auxSetW` and projected cleanly onto `(τ, x, z)` via
   `Convex.closure_linear_image_eq_image_closure`.
2. **Sharpness and positive witnesses**: on `Fin 2` with `Z = {0, e_0, e_1}` (disconnected
   co-occurrence graph), `a = 1`, and `h(s) = ‖s‖`, the single-variable extended formulation
   strictly contains `closure (convexHull ℝ (rankOneSet Set.univ Z a h))`; on `Fin 2` with
   `Z = binaryCube (Fin 2)`, `a = ![1, 2]`, and `h(s) = s ^ 2`, all hypotheses hold jointly and
   the characterization yields an explicit fractional point.

## Main declarations

* `Papers.arxiv_2303_18158.reachable_dir_mem_recessionCone_rankOneSet`: recession directions along
  paths in `cooccurrenceGraph Z`.
* `Papers.arxiv_2303_18158.add_mem_closure_convexHull_rankOneSet_of_connected`: recession
  invariance under `∑ i, a i * xbar i = 0` for connected `cooccurrenceGraph Z`.
* `Papers.arxiv_2303_18158.rankOneConnectedExt`,
  `Papers.arxiv_2303_18158.rankOneConnectedExt_def`,
  `Papers.arxiv_2303_18158.mem_rankOneConnectedExt_iff`: single-complementarity extended set for
  the connected case.
* `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_eq_proj_connectedExt`,
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneConnectedExt`,
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_of_connected`: closed convex hull
  characterization when `cooccurrenceGraph Z` is connected.
* `Papers.arxiv_2303_18158.exists_closure_convexHull_rankOneSet_ne_of_not_connected`: sharpness
  witness showing necessity of connectedness in the single-variable extended formulation.
* `Papers.arxiv_2303_18158.exists_rankOne_connected_witness`: unconditional non-degenerate
  positive joint-hypothesis witness instantiating `closure_convexHull_rankOneSet_of_connected`.

## Source correspondence

Read against `sections/application.tex`:
* `\label{asmp:connected}` and `\label{lem:rec:T:connected}` (`application.tex` 106–109, 146–176):
  `Papers.arxiv_2303_18158.add_mem_closure_convexHull_rankOneSet_of_connected`.
* `\eqref{eq:T:bar}` (`application.tex` 180–187):
  `Papers.arxiv_2303_18158.rankOneConnectedExt`.
* `\label{prop:connected}` (`application.tex` 195–235):
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_eq_proj_connectedExt`.
* `\label{thm:connected}` (`application.tex` 111–123, 241–278):
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_of_connected`.

## Formalization Notes

1. `sections/application.tex` (l. 270) evaluates the recession condition of `\label{lem:cl}` on the
   zero-slice `{η ∈ cl(U) | A η = 0, B η = b}` and asserts it equals `{0}`, which requires `0 ∈ Z`
   (otherwise the zero-slice is empty). Checking the recession kernel condition
   `rec(cl(U)) ∩ ker(A) = {0}` directly via `Convex.closure_linear_image_eq_image_closure` proves
   the theorem as stated without requiring `0 ∈ Z`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_18158

open Filter Set Topology
open scoped BigOperators

/-! ### Recession-Cone and Binary-Box Helpers -/

section Helpers

private lemma mem_recessionCone_of_forall_nonneg_ray {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {q v : E} (hray : ∀ r : ℝ, 0 ≤ r → q + r • v ∈ C) :
    v ∈ Set.recessionCone ℝ C := by
  rw [Set.mem_recessionCone]
  intro x hx t ht
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let y : ℕ → E := fun n ↦ (1 - s n) • x + s n • q + t • v
  have hy_lim : Tendsto y atTop (𝓝 (x + t • v)) := by
    have h1 : Tendsto (fun n ↦ (1 - s n) • x) atTop (𝓝 x) := by
      simpa only [sub_zero, one_smul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hs0).smul_const x
    have h2 : Tendsto (fun n ↦ s n • q) atTop (𝓝 0) := by
      simpa only [zero_smul] using hs0.smul_const q
    simpa only [add_zero] using (h1.add h2).add_const (t • v)
  refine hC_closed.mem_of_tendsto hy_lim (Eventually.of_forall fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs_nonneg : 0 ≤ s n := inv_nonneg.mpr hn_pos.le
  have hs_le_one : s n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmem := hC_conv hx (hray (t * ((n : ℝ) + 1)) (mul_nonneg ht hn_pos.le))
    (sub_nonneg.mpr hs_le_one) hs_nonneg (sub_add_cancel 1 (s n))
  have heq : (1 - s n) • x + s n • (q + (t * ((n : ℝ) + 1)) • v) = y n := by
    dsimp only [y, s]
    rw [smul_add, smul_smul, ← mul_assoc, mul_comm ((n : ℝ) + 1)⁻¹ t, mul_assoc,
      inv_mul_cancel₀ hn_pos.ne', mul_one, add_assoc]
  rwa [← heq]

private lemma edge_dir_mem_recessionCone_rankOneSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal}
    (ha : ∀ i, a i ≠ 0) (hh0 : h 0 = 0) {u v : ι}
    (hadj : (cooccurrenceGraph Z).Adj u v) (c : ℝ) :
    ((0 : ℝ), c • ((a u)⁻¹ • (Pi.single u (1 : ℝ) : ι → ℝ) -
      (a v)⁻¹ • (Pi.single v (1 : ℝ) : ι → ℝ)), (0 : ι → ℝ)) ∈
      Set.recessionCone ℝ (closure (convexHull ℝ (rankOneSet Set.univ Z a h))) := by
  obtain ⟨_, z, hzZ, hzu, hzv⟩ := cooccurrenceGraph_adj.mp hadj
  let d : ι → ℝ := c • ((a u)⁻¹ • (Pi.single u (1 : ℝ) : ι → ℝ) -
    (a v)⁻¹ • (Pi.single v (1 : ℝ) : ι → ℝ))
  refine mem_recessionCone_of_forall_nonneg_ray isClosed_closure
    (convex_convexHull ℝ _).closure (q := ((0 : ℝ), (0 : ι → ℝ), z)) fun r _ ↦ ?_
  apply subset_closure; apply subset_convexHull ℝ; rw [mem_rankOneSet_iff]
  refine ⟨mem_univ _, by simpa using hzZ, ?_, ?_⟩
  · have hterm : ∀ k : ι,
        ∑ i : ι, a i * (r * (c * ((a k)⁻¹ * (Pi.single k (1 : ℝ) : ι → ℝ) i))) = r * c := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, mul_one]
        have : a k * (r * (c * (a k)⁻¹)) = (a k * (a k)⁻¹) * (r * c) := by ring
        rw [this, mul_inv_cancel₀ (ha k), one_mul]
      · intro i _ hik; simp [Pi.single_eq_of_ne hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hsum : ∑ i : ι, a i * (r • d) i = 0 := by
      have heq : ∑ i : ι, a i * (r • d) i =
          (∑ i : ι, a i * (r * (c * ((a u)⁻¹ * (Pi.single u (1 : ℝ) : ι → ℝ) i)))) -
          (∑ i : ι, a i * (r * (c * ((a v)⁻¹ * (Pi.single v (1 : ℝ) : ι → ℝ) i)))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [d, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [heq, hterm u, hterm v, sub_self]
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsum, hh0, EReal.coe_zero]
  · intro i
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
    by_cases hiu : i = u
    · subst hiu; simp [hzu]
    · by_cases hiv : i = v
      · subst hiv; simp [hzv]
      · simp [Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiv]

/-- **Path recession directions in the co-occurrence graph.** Whenever two coordinates `u` and `v`
are reachable from each other in `cooccurrenceGraph Z`, `∀ i, a i ≠ 0`, and `h 0 = 0`, every
scalar multiple of `(a u)⁻¹ e_u - (a v)⁻¹ e_v` in the `x`-coordinates belongs to the recession cone
of `closure (convexHull ℝ (rankOneSet Set.univ Z a h))`. -/
theorem reachable_dir_mem_recessionCone_rankOneSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal}
    (ha : ∀ i, a i ≠ 0) (hh0 : h 0 = 0) {u v : ι}
    (hreach : (cooccurrenceGraph Z).Reachable u v) (c : ℝ) :
    ((0 : ℝ), c • ((a u)⁻¹ • (Pi.single u (1 : ℝ) : ι → ℝ) -
      (a v)⁻¹ • (Pi.single v (1 : ℝ) : ι → ℝ)), (0 : ι → ℝ)) ∈
      Set.recessionCone ℝ (closure (convexHull ℝ (rankOneSet Set.univ Z a h))) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil =>
    simp only [sub_self, smul_zero]
    exact (Set.recessionCone ℝ _).zero_mem
  | @cons u k v hadj _ ih =>
    have heq : ((0 : ℝ), c • ((a u)⁻¹ • (Pi.single u (1 : ℝ) : ι → ℝ) -
          (a v)⁻¹ • (Pi.single v (1 : ℝ) : ι → ℝ)), (0 : ι → ℝ)) =
        ((0 : ℝ), c • ((a u)⁻¹ • (Pi.single u (1 : ℝ) : ι → ℝ) -
          (a k)⁻¹ • (Pi.single k (1 : ℝ) : ι → ℝ)), (0 : ι → ℝ)) +
        ((0 : ℝ), c • ((a k)⁻¹ • (Pi.single k (1 : ℝ) : ι → ℝ) -
          (a v)⁻¹ • (Pi.single v (1 : ℝ) : ι → ℝ)), (0 : ι → ℝ)) := by
      ext i
      · simp
      · simp only [Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      · simp
    rw [heq]
    exact (Set.recessionCone ℝ _).add_mem
      (edge_dir_mem_recessionCone_rankOneSet ha hh0 hadj c) ih

private lemma eq_zero_of_forall_nonneg_mem_Icc {x d : ℝ}
    (hIcc : ∀ r : ℝ, 0 ≤ r → 0 ≤ x + r * d ∧ x + r * d ≤ 1) : d = 0 := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · have hpos' : 0 < -d := neg_pos.mpr hneg
    have h0 := (hIcc ((|x| + 1) / (-d)) (by positivity)).1
    have hmul : (|x| + 1) / (-d) * d = -(|x| + 1) := by
      have hd : d ≠ 0 := hneg.ne
      field_simp [hd]
    rw [hmul] at h0
    linarith [le_abs_self x]
  · rfl
  · have h1 := (hIcc ((|x| + 2) / d) (by positivity)).2
    have hmul : (|x| + 2) / d * d = |x| + 2 := by field_simp [hpos.ne']
    rw [hmul] at h1
    linarith [neg_le_abs x]

private lemma mem_Icc_fst_of_mem_convexHull_deltaOne {ι : Type*} [Fintype ι]
    {Z : Set (ι → ℝ)} {p : ℝ × (ι → ℝ)} (hp : p ∈ convexHull ℝ (deltaOne Z)) :
    0 ≤ p.1 ∧ p.1 ≤ 1 := by
  have hsub : convexHull ℝ (deltaOne Z) ⊆ {q : ℝ × (ι → ℝ) | 0 ≤ q.1 ∧ q.1 ≤ 1} := by
    refine convexHull_min (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_)
    · rcases (mem_deltaOne_iff.mp hq).1 with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hq₁ hq₂ ⊢
      exact ⟨add_nonneg (mul_nonneg ha hq₁.1) (mul_nonneg hb hq₂.1), by nlinarith⟩
  exact hsub hp

private lemma exists_coord_eq_one_of_ne_zero {ι : Type*} {Z : Set (ι → ℝ)}
    (hZ_sub : Z ⊆ binaryCube ι) {z : ι → ℝ} (hz : z ∈ Z) (hz_ne : z ≠ 0) :
    ∃ i : ι, z i = 1 := by
  by_contra hall
  push Not at hall
  exact hz_ne (funext fun i ↦ (mem_binaryCube_iff.mp (hZ_sub hz) i).resolve_right (hall i))

private lemma nonneg_of_mem_binaryCube {ι : Type*} {z : ι → ℝ}
    (hz : z ∈ binaryCube ι) (i : ι) : 0 ≤ z i := by
  rcases mem_binaryCube_iff.mp hz i with h0 | h1 <;> linarith

end Helpers

/-! ### Connected Co-Occurrence Graph -/

section ConnectedGraph

/-- **Recession invariance for connected co-occurrence graphs.** When `cooccurrenceGraph Z` is
connected, `∀ i, a i ≠ 0`, and `h 0 = 0`, any perturbation `xbar` with `∑ i, a i * xbar i = 0`
preserves membership in `closure (convexHull ℝ (rankOneSet Set.univ Z a h))`. -/
theorem add_mem_closure_convexHull_rankOneSet_of_connected
    {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal}
    (hconn : (cooccurrenceGraph Z).Connected) (ha : ∀ i, a i ≠ 0) (hh0 : h 0 = 0)
    {p : ℝ × (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ closure (convexHull ℝ (rankOneSet Set.univ Z a h)))
    {xbar : ι → ℝ} (hxbar : ∑ i, a i * xbar i = 0) :
    (p.1, p.2.1 + xbar, p.2.2) ∈ closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
  classical
  obtain ⟨i₀⟩ := hconn.nonempty
  let C := closure (convexHull ℝ (rankOneSet Set.univ Z a h))
  let term : ι → ℝ × (ι → ℝ) × (ι → ℝ) := fun i ↦
    ((0 : ℝ), (a i * xbar i) • ((a i)⁻¹ • (Pi.single i (1 : ℝ) : ι → ℝ) -
      (a i₀)⁻¹ • (Pi.single i₀ (1 : ℝ) : ι → ℝ)), (0 : ι → ℝ))
  have hsum_mem : ∑ i : ι, term i ∈ Set.recessionCone ℝ C :=
    (Set.recessionCone ℝ C).sum_mem fun i _ ↦
      reachable_dir_mem_recessionCone_rankOneSet ha hh0 (hconn i i₀) (a i * xbar i)
  have hsum_eq : ∑ i : ι, term i = ((0 : ℝ), xbar, (0 : ι → ℝ)) := by
    ext k
    · simp [term, Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, term, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have hfirst : ∑ i : ι, a i * xbar i * ((a i)⁻¹ * (Pi.single i (1 : ℝ) : ι → ℝ) k) =
          xbar k := by
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, mul_one]
          have : a k * xbar k * (a k)⁻¹ = (a k * (a k)⁻¹) * xbar k := by ring
          rw [this, mul_inv_cancel₀ (ha k), one_mul]
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hsecond : ∑ i : ι, a i * xbar i * ((a i₀)⁻¹ * (Pi.single i₀ (1 : ℝ) : ι → ℝ) k) = 0 := by
        rw [← Finset.sum_mul, hxbar, zero_mul]
      rw [hfirst, hsecond, sub_zero]
    · simp [term, Prod.snd_sum]
  rw [hsum_eq] at hsum_mem
  have hstep := Set.mem_recessionCone.mp hsum_mem p hp 1 zero_le_one
  have hp_eq : p + (1 : ℝ) • ((0 : ℝ), xbar, (0 : ι → ℝ)) = (p.1, p.2.1 + xbar, p.2.2) := by
    rcases p with ⟨τ, x, z⟩; simp
  rwa [hp_eq] at hstep

/-- **Single-complementarity extended set for connected co-occurrence graphs.** Tuples
`(τ, x, z, s, w)` with `h s ≤ (τ : EReal)`, `∑ i, a i * x i = s`, `s * (1 - w) = 0`, and
`(w, z) ∈ deltaOne Z`. -/
def rankOneConnectedExt {ι : Type*} [Fintype ι] (Z : Set (ι → ℝ)) (a : ι → ℝ) (h : ℝ → EReal) :
    Set (ℝ × (ι → ℝ) × (ι → ℝ) × ℝ × ℝ) :=
  {q | h q.2.2.2.1 ≤ (q.1 : EReal) ∧ ∑ i, a i * q.2.1 i = q.2.2.2.1 ∧
    q.2.2.2.1 * (1 - q.2.2.2.2) = 0 ∧ (q.2.2.2.2, q.2.2.1) ∈ deltaOne Z}

/-- Defining set presentation of `rankOneConnectedExt`. -/
theorem rankOneConnectedExt_def {ι : Type*} [Fintype ι] (Z : Set (ι → ℝ)) (a : ι → ℝ)
    (h : ℝ → EReal) :
    rankOneConnectedExt Z a h =
      {q | h q.2.2.2.1 ≤ (q.1 : EReal) ∧ ∑ i, a i * q.2.1 i = q.2.2.2.1 ∧
        q.2.2.2.1 * (1 - q.2.2.2.2) = 0 ∧ (q.2.2.2.2, q.2.2.1) ∈ deltaOne Z} := by
  rfl

/-- Membership characterization for `rankOneConnectedExt`. -/
@[simp, grind =]
theorem mem_rankOneConnectedExt_iff {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)} {a : ι → ℝ}
    {h : ℝ → EReal} {q : ℝ × (ι → ℝ) × (ι → ℝ) × ℝ × ℝ} :
    q ∈ rankOneConnectedExt Z a h ↔
      h q.2.2.2.1 ≤ (q.1 : EReal) ∧ ∑ i, a i * q.2.1 i = q.2.2.2.1 ∧
        q.2.2.2.1 * (1 - q.2.2.2.2) = 0 ∧ (q.2.2.2.2, q.2.2.1) ∈ deltaOne Z :=
  Iff.rfl

/-- **Relaxation of individual complementarity for connected graphs.** Under `Z ⊆ binaryCube ι`,
connected `cooccurrenceGraph Z`, `∀ i, a i ≠ 0`, and `h 0 = 0`, `rankOneSet Set.univ Z a h` has
the same closed convex hull as the `(τ, x, z)`-projection of `rankOneConnectedExt Z a h`. -/
theorem closure_convexHull_rankOneSet_eq_proj_connectedExt
    {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal}
    (hZ_sub : Z ⊆ binaryCube ι) (hconn : (cooccurrenceGraph Z).Connected)
    (ha : ∀ i, a i ≠ 0) (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneSet Set.univ Z a h)) =
      closure (convexHull ℝ {p : ℝ × (ι → ℝ) × (ι → ℝ) |
        ∃ s w, (p.1, p.2.1, p.2.2, s, w) ∈ rankOneConnectedExt Z a h}) := by
  classical
  refine Subset.antisymm (closure_mono (convexHull_mono ?_))
    (closure_minimal (convexHull_min ?_ (convex_convexHull ℝ _).closure) isClosed_closure)
  · rintro ⟨τ, x, z⟩ hp
    rw [mem_rankOneSet_iff] at hp
    dsimp only at hp
    obtain ⟨-, hzZ, hle, hcomp⟩ := hp
    by_cases hz0 : z = 0
    · refine ⟨0, 0, ?_⟩
      rw [mem_rankOneConnectedExt_iff]; dsimp only
      have hx0 : x = 0 := funext fun i ↦ by simpa [hz0] using hcomp i
      refine ⟨by simpa [hx0] using hle, by simp [hx0], by simp, ?_⟩
      rw [mem_deltaOne_iff]
      exact ⟨Or.inl rfl, hzZ, by simp [hz0]⟩
    · obtain ⟨i₀, hi₀⟩ := exists_coord_eq_one_of_ne_zero hZ_sub hzZ hz0
      refine ⟨∑ i, a i * x i, 1, ?_⟩
      rw [mem_rankOneConnectedExt_iff]; dsimp only
      refine ⟨hle, rfl, by simp, ?_⟩
      rw [mem_deltaOne_iff]
      refine ⟨Or.inr rfl, hzZ, ?_⟩
      rw [← hi₀]
      exact Finset.single_le_sum (fun i _ ↦ nonneg_of_mem_binaryCube (hZ_sub hzZ) i)
        (Finset.mem_univ i₀)
  · rintro ⟨τ, x, z⟩ ⟨s, w, hq⟩
    rw [mem_rankOneConnectedExt_iff] at hq
    dsimp only at hq
    obtain ⟨hle, hsum, hsw, hwz⟩ := hq
    rw [mem_deltaOne_iff] at hwz
    dsimp only at hwz
    obtain ⟨hw01, hzZ, hw_le⟩ := hwz
    by_cases hz0 : z = 0
    · have hw0 : w = 0 := by
        simp only [hz0, Pi.zero_apply, Finset.sum_const_zero] at hw_le
        rcases hw01 with rfl | rfl
        · rfl
        · linarith
      have hs0 : s = 0 := by simpa [hw0] using hsw
      have hbase : (τ, (0 : ι → ℝ), z) ∈
          closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
        apply subset_closure; apply subset_convexHull ℝ; rw [mem_rankOneSet_iff]
        exact ⟨mem_univ _, hzZ, by simpa [hs0] using hle, fun i ↦ by simp⟩
      simpa using add_mem_closure_convexHull_rankOneSet_of_connected hconn ha hh0 hbase
        (xbar := x) (by simpa [hs0] using hsum)
    · obtain ⟨i₀, hi₀⟩ := exists_coord_eq_one_of_ne_zero hZ_sub hzZ hz0
      let x₀ : ι → ℝ := (s / a i₀) • (Pi.single i₀ (1 : ℝ) : ι → ℝ)
      have hx₀_sum : ∑ i : ι, a i * x₀ i = s := by
        rw [Finset.sum_eq_single i₀]
        · simp only [x₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          exact mul_div_cancel₀ s (ha i₀)
        · intro i _ hi; simp [x₀, Pi.single_eq_of_ne hi]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      have hbase : (τ, x₀, z) ∈ closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
        apply subset_closure; apply subset_convexHull ℝ; rw [mem_rankOneSet_iff]; dsimp only
        refine ⟨mem_univ _, hzZ, by rwa [hx₀_sum], fun i ↦ ?_⟩
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · simp [x₀, Pi.single_eq_of_ne hi]
      have hxbar : ∑ i : ι, a i * (x - x₀) i = 0 := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum, hx₀_sum, sub_self]
      simpa [add_sub_cancel] using
        add_mem_closure_convexHull_rankOneSet_of_connected hconn ha hh0 hbase hxbar

/-- **Closed convex hull of the single-complementarity extended set `rankOneConnectedExt`.** When
`Z ⊆ binaryCube ι` is nonempty with `Z ≠ {0}` and `h` is proper, lower semicontinuous, and convex
with `h 0 = 0`, `closure (convexHull ℝ (rankOneConnectedExt Z a h))` replaces `h` and
`s * (1 - w) = 0` by `closedPerspective h (s, w)` and `deltaOne Z` by
`convexHull ℝ (deltaOne Z)`. -/
theorem closure_convexHull_rankOneConnectedExt
    {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal}
    (hZ_sub : Z ⊆ binaryCube ι) (hZ_ne_empty : Z.Nonempty) (hZ_ne : Z ≠ {0})
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneConnectedExt Z a h)) =
      {q : ℝ × (ι → ℝ) × (ι → ℝ) × ℝ × ℝ |
        closedPerspective h (q.2.2.2.1, q.2.2.2.2) ≤ (q.1 : EReal) ∧
        ∑ i, a i * q.2.1 i = q.2.2.2.1 ∧
        (q.2.2.2.2, q.2.2.1) ∈ convexHull ℝ (deltaOne Z)} := by
  classical
  have hex_one : ∃ z₀ ∈ Z, (1, z₀) ∈ deltaOne Z := by
    have hex_ne : ∃ z₀ ∈ Z, z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hZ_ne
      ext z
      exact ⟨fun hz ↦ hall z hz, fun hz ↦ by
        obtain ⟨z₁, hz₁⟩ := hZ_ne_empty
        simpa [mem_singleton_iff.mp hz, ← hall z₁ hz₁] using hz₁⟩
    obtain ⟨z₀, hz₀Z, hz₀_ne⟩ := hex_ne
    obtain ⟨i₀, hi₀⟩ := exists_coord_eq_one_of_ne_zero hZ_sub hz₀Z hz₀_ne
    refine ⟨z₀, hz₀Z, mem_deltaOne_iff.mpr ⟨Or.inr rfl, hz₀Z, ?_⟩⟩
    rw [← hi₀]
    exact Finset.single_le_sum (fun i _ ↦ nonneg_of_mem_binaryCube (hZ_sub hz₀Z) i)
      (Finset.mem_univ i₀)
  let eΔLin : (ℝ × (ι → ℝ)) ≃ₗ[ℝ] (Unit ⊕ ι → ℝ) :=
    { toFun := fun p ↦ Sum.elim (fun _ ↦ p.1) p.2
      invFun := fun δ ↦ (δ (Sum.inl ()), fun i ↦ δ (Sum.inr i))
      left_inv := fun _ ↦ rfl
      right_inv := fun δ ↦ by ext ((_ | _) | i) <;> rfl
      map_add' := fun _ _ ↦ by ext ((_ | _) | i) <;> rfl
      map_smul' := fun _ _ ↦ by ext ((_ | _) | i) <;> rfl }
  let φLin : (ℝ × (ι → ℝ) × (ι → ℝ) × ℝ × ℝ) ≃ₗ[ℝ]
      ((Unit → ℝ × (ι → ℝ)) × (Unit → ℝ) × (Unit ⊕ ι → ℝ)) :=
    { toFun := fun q ↦ (fun _ ↦ (q.2.2.2.1, q.2.1), fun _ ↦ q.1, eΔLin (q.2.2.2.2, q.2.2.1))
      invFun := fun r ↦
        (r.2.1 (), (r.1 ()).2, fun i ↦ r.2.2 (Sum.inr i), (r.1 ()).1, r.2.2 (Sum.inl ()))
      left_inv := fun _ ↦ rfl
      right_inv := fun r ↦ by
        refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) ?_)
        ext ((_ | _) | i) <;> rfl
      map_add' := fun _ _ ↦ by
        refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) ?_)
        ext ((_ | _) | i) <;> rfl
      map_smul' := fun _ _ ↦ by
        refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) ?_)
        ext ((_ | _) | i) <;> rfl }
  let φ : (ℝ × (ι → ℝ) × (ι → ℝ) × ℝ × ℝ) ≃L[ℝ]
      ((Unit → ℝ × (ι → ℝ)) × (Unit → ℝ) × (Unit ⊕ ι → ℝ)) :=
    { φLin with
      continuous_toFun := φLin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := φLin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hφ_apply : ∀ q,
      φ q = (fun _ ↦ (q.2.2.2.1, q.2.1), fun _ ↦ q.1, eΔLin (q.2.2.2.2, q.2.2.1)) := fun _ ↦ rfl
  have hφ_symm_apply : ∀ r,
      φ.symm r =
        (r.2.1 (), (r.1 ()).2, fun i ↦ r.2.2 (Sum.inr i), (r.1 ()).1, r.2.2 (Sum.inl ())) :=
    fun _ ↦ rfl
  let π₁ : ∀ _ : Unit, (ℝ × (ι → ℝ)) →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.fst ℝ ℝ (ι → ℝ)
  let C_map : ∀ _ : Unit, (ℝ × (ι → ℝ)) →ₗ[ℝ] ℝ := fun _ ↦
    { toFun := fun sx ↦ (∑ i : ι, a i * sx.2 i) - sx.1
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c u ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring }
  let C_cone : ∀ _ : Unit, PointedCone ℝ ℝ := fun _ ↦ ⊥
  let Δ : Set (Unit ⊕ ι → ℝ) := eΔLin '' deltaOne Z
  have hΔ_sub : Δ ⊆ binaryCube (Unit ⊕ ι) := by
    rintro _ ⟨⟨w, z⟩, hwz, rfl⟩
    rw [mem_binaryCube_iff]
    rw [mem_deltaOne_iff] at hwz
    rintro (⟨⟨⟩⟩ | i)
    · exact hwz.1
    · exact mem_binaryCube_iff.mp (hZ_sub hwz.2.1) i
  have hΔ_act : ∀ _ : Unit, ∃ δ ∈ Δ, δ (Sum.inl ()) = 1 := by
    rintro ⟨⟩
    obtain ⟨z₀, -, hz₀⟩ := hex_one
    exact ⟨eΔLin (1, z₀), ⟨(1, z₀), hz₀, rfl⟩, rfl⟩
  have hC_closed : ∀ _ : Unit, IsClosed ((C_cone () : Set ℝ)) := fun _ ↦ by
    have hbot : ((⊥ : PointedCone ℝ ℝ) : Set ℝ) = {0} := by ext r; simp
    rw [hbot]; exact isClosed_singleton
  have himg_ext : φ '' rankOneConnectedExt Z a h =
      auxSetW (fun _ : Unit ↦ Sum.inl ()) π₁ C_map C_cone (fun _ ↦ h) Δ := by
    ext r
    have hmem : r ∈ φ '' rankOneConnectedExt Z a h ↔ φ.symm r ∈ rankOneConnectedExt Z a h :=
      ⟨fun ⟨q, hq, hqr⟩ ↦ hqr ▸ (φ.symm_apply_apply q).symm ▸ hq,
        fun hr ↦ ⟨φ.symm r, hr, φ.apply_symm_apply r⟩⟩
    rw [hmem, mem_rankOneConnectedExt_iff, mem_auxSetW_iff, hφ_symm_apply]
    have hΔ_iff : r.2.2 ∈ Δ ↔ (r.2.2 (Sum.inl ()), fun i ↦ r.2.2 (Sum.inr i)) ∈ deltaOne Z := by
      change r.2.2 ∈ eΔLin '' deltaOne Z ↔ eΔLin.symm r.2.2 ∈ deltaOne Z
      exact ⟨fun ⟨p, hp, hpr⟩ ↦ hpr ▸ (eΔLin.symm_apply_apply p).symm ▸ hp,
        fun hr ↦ ⟨eΔLin.symm r.2.2, hr, eΔLin.apply_symm_apply r.2.2⟩⟩
    simp only [Unique.forall_iff, hΔ_iff, π₁, C_map, C_cone, LinearMap.fst_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Submodule.mem_bot, sub_eq_zero]
    tauto
  have hcl_img : φ '' closure (convexHull ℝ (rankOneConnectedExt Z a h)) =
      {r | r.2.2 ∈ convexHull ℝ Δ ∧
        (∀ i : Unit, closedPerspective h (π₁ i (r.1 i), r.2.2 (Sum.inl ())) ≤ (r.2.1 i : EReal)) ∧
        (∀ i : Unit, C_map i (r.1 i) ∈ C_cone i)} := by
    rw [show (φ : _ → _) = φ.toHomeomorph from rfl, φ.toHomeomorph.image_closure,
      show (φ.toHomeomorph : _ → _) = φLin.toLinearMap from rfl,
      LinearMap.image_convexHull,
      show (φLin.toLinearMap : _ → _) = φ from rfl, himg_ext]
    exact closure_convexHull_auxSetW (fun _ : Unit ↦ Sum.inl ()) π₁ C_map C_cone hC_closed
      (fun _ ↦ hh) (fun _ ↦ hlsc) (fun _ ↦ hconv) (fun _ ↦ hh0) hΔ_sub hΔ_act
  have hΔ_hull : ∀ p : ℝ × (ι → ℝ), eΔLin p ∈ convexHull ℝ Δ ↔ p ∈ convexHull ℝ (deltaOne Z) := by
    intro p
    change eΔLin p ∈ convexHull ℝ (eΔLin.toLinearMap '' deltaOne Z) ↔ p ∈ convexHull ℝ (deltaOne Z)
    rw [← eΔLin.toLinearMap.image_convexHull]
    exact eΔLin.injective.mem_set_image
  ext q
  rw [← φ.injective.mem_set_image, hcl_img, hφ_apply]
  have heΔ_inl : (eΔLin (q.2.2.2.2, q.2.2.1)) (Sum.inl ()) = q.2.2.2.2 := rfl
  simp only [mem_ofPred_eq, Unique.forall_iff, hΔ_hull, heΔ_inl, π₁, C_map, C_cone,
    LinearMap.fst_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_bot, sub_eq_zero]
  tauto

/-- **Extended formulation for unconstrained rank-one sets with connected co-occurrence graph.**
When `Z ⊆ binaryCube ι`, `Z ≠ {0}`, `cooccurrenceGraph Z` is connected, `∀ i, a i ≠ 0`, and
`h : ℝ → EReal` is proper, lower semicontinuous, and convex with `h 0 = 0`, the closed convex hull
of `rankOneSet Set.univ Z a h` is obtained by introducing a single scalar `w` with
`closedPerspective h (∑ i, a i * x i, w) ≤ (τ : EReal)` and `(w, z) ∈ convexHull ℝ (deltaOne Z)`. -/
theorem closure_convexHull_rankOneSet_of_connected
    {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal}
    (hZ_sub : Z ⊆ binaryCube ι) (hZ_ne : Z ≠ {0}) (hconn : (cooccurrenceGraph Z).Connected)
    (ha : ∀ i, a i ≠ 0) (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneSet Set.univ Z a h)) =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | ∃ w : ℝ,
        closedPerspective h (∑ i, a i * p.2.1 i, w) ≤ (p.1 : EReal) ∧
        (w, p.2.2) ∈ convexHull ℝ (deltaOne Z)} := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_nonempty
  · have hT : rankOneSet Set.univ (∅ : Set (ι → ℝ)) a h = ∅ := by ext p; simp
    have hD : deltaOne (∅ : Set (ι → ℝ)) = ∅ := by ext q; simp
    rw [hT, hD, convexHull_empty, closure_empty]
    ext p; simp
  · rw [closure_convexHull_rankOneSet_eq_proj_connectedExt hZ_sub hconn ha hh0]
    let A : (ℝ × (ι → ℝ) × (ι → ℝ) × ℝ × ℝ) →ₗ[ℝ] (ℝ × (ι → ℝ) × (ι → ℝ)) :=
      { toFun := fun q ↦ (q.1, q.2.1, q.2.2.1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hproj_eq : {p : ℝ × (ι → ℝ) × (ι → ℝ) |
        ∃ s w, (p.1, p.2.1, p.2.2, s, w) ∈ rankOneConnectedExt Z a h} =
        A '' rankOneConnectedExt Z a h := by
      ext ⟨τ, x, z⟩
      simp only [mem_ofPred_eq, mem_image, Prod.exists, A, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun ⟨s, w, hq⟩ ↦ ⟨τ, x, z, s, w, hq, rfl⟩,
        fun ⟨τ', x', z', s, w, hq, heq⟩ ↦ by cases heq; exact ⟨s, w, hq⟩⟩
    rw [hproj_eq, ← A.image_convexHull]
    have hcl_ext :=
      closure_convexHull_rankOneConnectedExt (a := a) hZ_sub hZ_nonempty hZ_ne hh hlsc hconv hh0
    have hrec : (convexHull ℝ (rankOneConnectedExt Z a h)).Nonempty →
        ∀ η ∈ Set.recessionCone ℝ (closure (convexHull ℝ (rankOneConnectedExt Z a h))),
          A η = 0 → η = 0 := by
      rintro ⟨q₀, hq₀⟩ ⟨dτ, dx, dz, ds, dw⟩ hη hAη
      have hA_eq : dτ = 0 ∧ dx = 0 ∧ dz = 0 := by
        simpa [A, Prod.ext_iff] using hAη
      obtain ⟨rfl, rfl, rfl⟩ := hA_eq
      have hq₀_cl : q₀ ∈ closure (convexHull ℝ (rankOneConnectedExt Z a h)) := subset_closure hq₀
      have hstep : ∀ r : ℝ, 0 ≤ r →
          q₀ + r • ((0 : ℝ), (0 : ι → ℝ), (0 : ι → ℝ), ds, dw) ∈
            closure (convexHull ℝ (rankOneConnectedExt Z a h)) :=
        fun r hr ↦ Set.mem_recessionCone.mp hη q₀ hq₀_cl r hr
      have hq₀_sum : ∑ i : ι, a i * q₀.2.1 i = q₀.2.2.2.1 := by
        rw [hcl_ext] at hq₀_cl; exact hq₀_cl.2.1
      have hds : ds = 0 := by
        have h1 := hstep 1 zero_le_one
        rw [hcl_ext] at h1
        have h1_sum := h1.2.1
        simp only [one_smul, Prod.fst_add, Prod.snd_add, add_zero] at h1_sum
        linarith
      have hdw : dw = 0 := by
        refine eq_zero_of_forall_nonneg_mem_Icc (x := q₀.2.2.2.2) fun r hr ↦ ?_
        have hr_mem := hstep r hr
        rw [hcl_ext] at hr_mem
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
          mem_Icc_fst_of_mem_convexHull_deltaOne hr_mem.2.2
      simp [hds, hdw]
    rw [(convex_convexHull ℝ _).closure_linear_image_eq_image_closure A hrec, hcl_ext]
    ext ⟨τ, x, z⟩
    simp only [mem_image, Prod.exists, mem_ofPred_eq, A, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨τ', x', z', s, w, ⟨hpersp, hsum, hwz⟩, heq⟩
      cases heq
      exact ⟨w, by rwa [hsum], hwz⟩
    · rintro ⟨w, hpersp, hwz⟩
      exact ⟨τ, x, z, ∑ i, a i * x i, w, ⟨hpersp, rfl, hwz⟩, rfl⟩

end ConnectedGraph

/-! ### Sharpness and Joint-Hypothesis Witnesses -/

section Witnesses

private lemma convex_realEpigraph_norm_real :
    Convex ℝ (realEpigraph fun x : ℝ ↦ (‖x‖ : EReal)) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb _
  simp only [mem_realEpigraph_iff, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  exact (norm_add_le _ _).trans (by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; nlinarith)

private lemma convex_realEpigraph_sq_real :
    Convex ℝ (realEpigraph fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_realEpigraph_iff, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  have hdiff : 0 ≤ a * b * (q₁.2 - q₂.2) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a * q₁.2 + b * q₂.2) ^ 2 + a * b * (q₁.2 - q₂.2) ^ 2 =
      (a + b) * (a * q₁.2 ^ 2 + b * q₂.2 ^ 2) := by ring
  rw [hab, one_mul] at hid
  linarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]

/-- **Sharpness witness for connectedness of `cooccurrenceGraph Z`.** On `Fin 2` with
`Z = {0, e_0, e_1}` (so `cooccurrenceGraph Z` has no edges and is disconnected), `a = 1`, and
`h(s) = ‖s‖`, all other hypotheses of the connected-graph extended formulation hold yet the
single-variable relaxation strictly contains `closure (convexHull ℝ (rankOneSet Set.univ Z a h))`.
-/
theorem exists_closure_convexHull_rankOneSet_ne_of_not_connected :
    ∃ (Z : Set (Fin 2 → ℝ)) (a : Fin 2 → ℝ) (h : ℝ → EReal),
      Z ⊆ binaryCube (Fin 2) ∧ Z ≠ {0} ∧ ¬ (cooccurrenceGraph Z).Connected ∧
      (∀ i, a i ≠ 0) ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
      Convex ℝ (realEpigraph h) ∧ h 0 = 0 ∧
      closure (convexHull ℝ (rankOneSet Set.univ Z a h)) ≠
        {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | ∃ w : ℝ,
          closedPerspective h (∑ i, a i * p.2.1 i, w) ≤ (p.1 : EReal) ∧
          (w, p.2.2) ∈ convexHull ℝ (deltaOne Z)} := by
  let e0 : Fin 2 → ℝ := Pi.single 0 1
  let e1 : Fin 2 → ℝ := Pi.single 1 1
  let Z : Set (Fin 2 → ℝ) := {0, e0, e1}
  let a : Fin 2 → ℝ := fun _ ↦ 1
  let h : ℝ → EReal := fun s ↦ (‖s‖ : EReal)
  have hZ_sub : Z ⊆ binaryCube (Fin 2) := by
    rintro z (rfl | rfl | rfl)
    · rw [mem_binaryCube_iff]; intro _; exact Or.inl rfl
    · rw [mem_binaryCube_iff]; intro i; fin_cases i <;> simp [e0]
    · rw [mem_binaryCube_iff]; intro i; fin_cases i <;> simp [e1]
  have hZ_ne : Z ≠ {0} := by
    intro hEq
    have he0 : e0 ∈ ({0} : Set (Fin 2 → ℝ)) := hEq ▸ Or.inr (Or.inl rfl)
    have h10 : (1 : ℝ) = 0 := by simpa [e0] using congrFun (mem_singleton_iff.mp he0) 0
    exact one_ne_zero h10
  have hnot_conn : ¬ (cooccurrenceGraph Z).Connected := by
    intro hconn
    have hno_edge : ∀ u v : Fin 2, ¬ (cooccurrenceGraph Z).Adj u v := by
      intro u v hadj
      obtain ⟨hne, z, hz, hzu, hzv⟩ := cooccurrenceGraph_adj.mp hadj
      rcases hz with rfl | rfl | rfl
      · simp at hzu
      · fin_cases u <;> fin_cases v <;> simp [e0] at hne hzu hzv
      · fin_cases u <;> fin_cases v <;> simp [e1] at hne hzu hzv
    obtain ⟨w⟩ := hconn (0 : Fin 2) 1
    cases w with
    | cons hadj _ => exact hno_edge _ _ hadj
  refine ⟨Z, a, h, hZ_sub, hZ_ne, hnot_conn, fun _ ↦ one_ne_zero, TauCeti.isProper_coe _,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    convex_realEpigraph_norm_real, by simp [h], fun heq ↦ ?_⟩
  let x₀ : Fin 2 → ℝ := ![1, -1]
  let z₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let p₀ : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, x₀, z₀)
  have hp₀_rhs : p₀ ∈ {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | ∃ w : ℝ,
      closedPerspective h (∑ i, a i * p.2.1 i, w) ≤ (p.1 : EReal) ∧
      (w, p.2.2) ∈ convexHull ℝ (deltaOne Z)} := by
    refine ⟨1, ?_, ?_⟩
    · have hsum0 : ∑ i : Fin 2, a i * x₀ i = 0 := by simp [Fin.sum_univ_two, a, x₀]
      simp [p₀, hsum0, h]
    · have h0_mem : ((1 : ℝ), e0) ∈ deltaOne Z :=
        mem_deltaOne_iff.mpr ⟨Or.inr rfl, Or.inr (Or.inl rfl), by simp [e0]⟩
      have h1_mem : ((1 : ℝ), e1) ∈ deltaOne Z :=
        mem_deltaOne_iff.mpr ⟨Or.inr rfl, Or.inr (Or.inr rfl), by simp [e1]⟩
      have hcomb : ((1 : ℝ), z₀) = (1 / 2 : ℝ) • ((1 : ℝ), e0) + (1 / 2 : ℝ) • ((1 : ℝ), e1) := by
        ext i
        · norm_num
        · fin_cases i <;> simp [z₀, e0, e1]
      rw [show (1, p₀.2.2) = ((1 : ℝ), z₀) from rfl, hcomb]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ h0_mem) (subset_convexHull ℝ _ h1_mem)
        (by norm_num) (by norm_num) (by norm_num)
  have hsub_l1 : closure (convexHull ℝ (rankOneSet Set.univ Z a h)) ⊆
      {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | ‖p.2.1 0‖ + ‖p.2.1 1‖ ≤ p.1} := by
    refine closure_minimal (convexHull_min ?_ ?_) ?_
    · rintro ⟨τ, x, z⟩ hp
      rw [mem_rankOneSet_iff] at hp; dsimp only at hp
      obtain ⟨-, hzZ, hle, hcomp⟩ := hp
      simp only [mem_ofPred_eq, Fin.sum_univ_two, a, one_mul, h, EReal.coe_le_coe_iff] at hle ⊢
      rcases hzZ with rfl | rfl | rfl
      · have hx0 : x 0 = 0 := by simpa using hcomp 0
        have hx1 : x 1 = 0 := by simpa using hcomp 1
        simpa [hx0, hx1] using hle
      · have hx1 : x 1 = 0 := by simpa [e0] using hcomp 1
        simpa [hx1] using hle
      · have hx0 : x 0 = 0 := by simpa [e1] using hcomp 0
        simpa [hx0] using hle
    · rintro ⟨τ₁, x₁, z₁⟩ h₁ ⟨τ₂, x₂, z₂⟩ h₂ c₁ c₂ hc₁ hc₂ _
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at h₁ h₂ ⊢
      have h0 : ‖c₁ * x₁ 0 + c₂ * x₂ 0‖ ≤ c₁ * ‖x₁ 0‖ + c₂ * ‖x₂ 0‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂])
      have h1 : ‖c₁ * x₁ 1 + c₂ * x₂ 1‖ ≤ c₁ * ‖x₁ 1‖ + c₂ * ‖x₂ 1‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂])
      nlinarith
    · exact isClosed_le
        (((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).norm.add
          ((continuous_apply 1).comp (continuous_fst.comp continuous_snd)).norm)
        continuous_fst
  have hbad : ‖x₀ 0‖ + ‖x₀ 1‖ ≤ (0 : ℝ) := hsub_l1 (heq.symm ▸ hp₀_rhs)
  simp [x₀] at hbad
  norm_num at hbad

/-- **Positive joint-hypothesis witness for the connected co-occurrence graph formulation.**
On `Fin 2` with `Z = binaryCube (Fin 2)`, `a = ![1, 2]`, and `h(s) = s ^ 2`, all hypotheses of
`closure_convexHull_rankOneSet_of_connected` hold simultaneously, its closed convex hull identity
is instantiated, and the fractional point `(2, ![1, 0], fun _ ↦ 1 / 2)` belongs to
`closure (convexHull ℝ (rankOneSet Set.univ Z a h))`. -/
theorem exists_rankOne_connected_witness :
    ∃ (Z : Set (Fin 2 → ℝ)) (a : Fin 2 → ℝ) (h : ℝ → EReal),
      Z ⊆ binaryCube (Fin 2) ∧ Z ≠ {0} ∧ (cooccurrenceGraph Z).Connected ∧
      (∀ i, a i ≠ 0) ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
      Convex ℝ (realEpigraph h) ∧ h 0 = 0 ∧
      closure (convexHull ℝ (rankOneSet Set.univ Z a h)) =
        {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | ∃ w : ℝ,
          closedPerspective h (∑ i, a i * p.2.1 i, w) ≤ (p.1 : EReal) ∧
          (w, p.2.2) ∈ convexHull ℝ (deltaOne Z)} ∧
      ((2 : ℝ), (![1, 0] : Fin 2 → ℝ), (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) ∈
        closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
  let Z : Set (Fin 2 → ℝ) := binaryCube (Fin 2)
  let a : Fin 2 → ℝ := ![1, 2]
  let h : ℝ → EReal := fun s ↦ ((s ^ 2 : ℝ) : EReal)
  have hZ_sub : Z ⊆ binaryCube (Fin 2) := Subset.rfl
  have h1_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Z := mem_binaryCube_iff.mpr fun _ ↦ Or.inr rfl
  have h0_mem : (0 : Fin 2 → ℝ) ∈ Z := mem_binaryCube_iff.mpr fun _ ↦ Or.inl rfl
  have hZ_ne : Z ≠ {0} := by
    intro hEq
    have h10 : (1 : ℝ) = 0 := by
      have : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ ({0} : Set (Fin 2 → ℝ)) := hEq ▸ h1_mem
      simpa using congrFun (mem_singleton_iff.mp this) 0
    exact one_ne_zero h10
  have hconn : (cooccurrenceGraph Z).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (cooccurrenceGraph_adj.mpr ⟨huv, fun _ ↦ 1, h1_mem, rfl, rfl⟩)
  have ha : ∀ i : Fin 2, a i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [a]
  have hh : TauCeti.IsProper h := TauCeti.isProper_coe _
  have hlsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  have hconv : Convex ℝ (realEpigraph h) := convex_realEpigraph_sq_real
  have hh0 : h 0 = 0 := by simp [h]
  have heq := closure_convexHull_rankOneSet_of_connected hZ_sub hZ_ne hconn ha hh hlsc hconv hh0
  refine ⟨Z, a, h, hZ_sub, hZ_ne, hconn, ha, hh, hlsc, hconv, hh0, heq, ?_⟩
  rw [heq]
  refine ⟨1 / 2, ?_, ?_⟩
  · have hsum : ∑ i : Fin 2, a i * (![1, 0] : Fin 2 → ℝ) i = 1 := by
      simp [Fin.sum_univ_two, a]
    rw [hsum, closedPerspective_of_pos h (by norm_num : (0 : ℝ) < 1 / 2)]
    simp only [h, smul_eq_mul, mul_one, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    norm_num
  · have h0d : ((0 : ℝ), (0 : Fin 2 → ℝ)) ∈ deltaOne Z :=
      mem_deltaOne_iff.mpr ⟨Or.inl rfl, h0_mem, by simp⟩
    have h1d : ((1 : ℝ), (fun _ : Fin 2 ↦ (1 : ℝ))) ∈ deltaOne Z :=
      mem_deltaOne_iff.mpr ⟨Or.inr rfl, h1_mem, by simp⟩
    have hcomb : ((1 / 2 : ℝ), (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) =
        (1 / 2 : ℝ) • ((0 : ℝ), (0 : Fin 2 → ℝ)) +
        (1 / 2 : ℝ) • ((1 : ℝ), (fun _ : Fin 2 ↦ (1 : ℝ))) := by
      ext i
      · norm_num
      · simp
    rw [hcomb]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ h0d) (subset_convexHull ℝ _ h1d)
      (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2303_18158

end
end
