module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactness.Compact
public import «Papers».arxiv_2305_01354.GroupAction

import Mathlib.Analysis.Convex.Topology
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Operator Invariance, Uniform Harnack Inequality, and Compact Conic Sections

This module formalizes the positive cones `ℋ⁺` and `𝒮⁺`, the lemmas and corollaries of Section 1.1,
and the compact convex sets `𝒦` and `𝒦^R` introduced in Section 1.2 of Matti Richter, *Positive
Harmonic Functions on Graphs with Nilpotent Group Actions*, `arXiv:2305.01354v1`, under standard
Lean axioms.

## Main declarations

* `WeightedDigraph.posHarmonicSet`, `WeightedDigraph.posSuperharmonicSet`: convex cones `ℋ⁺` and
  `𝒮⁺` of nontrivial nonnegative harmonic and superharmonic functions.
* `WeightedDigraph.isOpInvariant_of_isGraphInvariant`,
  `WeightedDigraph.deg_smul_eq_of_isGraphInvariant`,
  `WeightedDigraph.isGraphInvariant_offDiag_of_isOpInvariant`,
  `WeightedDigraph.isGraphInvariant_of_isOpInvariant`,
  `WeightedDigraph.isGraphInvariant_iff_isOpInvariant`: equivalence between subgroup invariance of
  `H_{b, c}` and subgroup invariance of `(b, c)` (`Lemma HGinv`).
* `WeightedDigraph.harnack`: uniform Harnack inequality across subgroup shifts (`Lemma harnack`).
* `WeightedDigraph.pos_of_mem_posSuperharmonicSet`,
  `WeightedDigraph.pos_of_mem_posHarmonicSet`: strict positivity of `𝒮⁺` and `ℋ⁺` (`harCor1`).
* `WeightedDigraph.posSuperharmonicSetOne`,
  `WeightedDigraph.isCompact_posSuperharmonicSetOne`: compactness of `𝒮₁⁺` (`Corollary Scomp`).
* `WeightedDigraph.posHarmonicSetOne`, `WeightedDigraph.normPosHarmonicClosure`,
  `WeightedDigraph.normPosHarmonicClosureInv`: the compact convex sets `𝒦` and `𝒦^R`.

## Source correspondence

* Section 1.1 (`main.tex` lines 145–146): `WeightedDigraph.posHarmonicSet` (`ℋ⁺`) and
  `WeightedDigraph.posSuperharmonicSet` (`𝒮⁺`).
* `\label{HGinv}` (`main.tex` lines 165–190): `WeightedDigraph.isOpInvariant_of_isGraphInvariant`,
  `WeightedDigraph.isGraphInvariant_offDiag_of_isOpInvariant`,
  `WeightedDigraph.isGraphInvariant_of_isOpInvariant`,
  `WeightedDigraph.isGraphInvariant_iff_isOpInvariant`,
  `WeightedDigraph.deg_smul_eq_of_isGraphInvariant`.
* `\label{harnack}` (`main.tex` lines 194–204): `WeightedDigraph.harnack`.
* `\label{harCor1}` (`main.tex` lines 206–212): `WeightedDigraph.pos_of_mem_posSuperharmonicSet`.
* `\label{Scomp}` (`main.tex` lines 215–229): `WeightedDigraph.isCompact_posSuperharmonicSetOne`.
* Section 1.2 (`main.tex` lines 234–244): `WeightedDigraph.normPosHarmonicClosure` (`𝒦`) and
  `WeightedDigraph.normPosHarmonicClosureInv` (`𝒦^R`), together with their convexity and
  compactness.
-/

public section

namespace Papers.arxiv_2305_01354

open Function Set
open scoped Topology

namespace WeightedDigraph

section PositiveCones

variable {X : Type*}

/-- Convex cone `ℋ⁺` of nontrivial nonnegative harmonic functions. -/
def posHarmonicSet (W : WeightedDigraph X) : Set (X → ℝ) :=
  {f ∈ W.harmonicSet | (∀ x, 0 ≤ f x) ∧ ∃ x, 0 < f x}

/-- Convex cone `𝒮⁺` of nontrivial nonnegative superharmonic functions. -/
def posSuperharmonicSet (W : WeightedDigraph X) : Set (X → ℝ) :=
  {f ∈ W.superharmonicSet | (∀ x, 0 ≤ f x) ∧ ∃ x, 0 < f x}

@[simp]
theorem mem_posHarmonicSet_iff (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.posHarmonicSet ↔ f ∈ W.harmonicSet ∧ (∀ x, 0 ≤ f x) ∧ ∃ x, 0 < f x := Iff.rfl

@[simp]
theorem mem_posSuperharmonicSet_iff (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.posSuperharmonicSet ↔
      f ∈ W.superharmonicSet ∧ (∀ x, 0 ≤ f x) ∧ ∃ x, 0 < f x := Iff.rfl

theorem posHarmonicSet_subset_posSuperharmonicSet (W : WeightedDigraph X) :
    W.posHarmonicSet ⊆ W.posSuperharmonicSet :=
  fun _ hf ↦ ⟨W.harmonicSet_subset_superharmonicSet hf.1, hf.2⟩

theorem smul_mem_posHarmonicSet (W : WeightedDigraph X) {a : ℝ} (ha : 0 < a) {f : X → ℝ}
    (hf : f ∈ W.posHarmonicSet) :
    a • f ∈ W.posHarmonicSet := by
  rcases hf.2.2 with ⟨x, hx⟩
  exact ⟨W.smul_mem_harmonicSet a hf.1, fun y ↦ mul_nonneg ha.le (hf.2.1 y), ⟨x, mul_pos ha hx⟩⟩

theorem smul_mem_posSuperharmonicSet (W : WeightedDigraph X) {a : ℝ} (ha : 0 < a) {f : X → ℝ}
    (hf : f ∈ W.posSuperharmonicSet) :
    a • f ∈ W.posSuperharmonicSet := by
  rcases hf.2.2 with ⟨x, hx⟩
  exact ⟨W.smul_mem_superharmonicSet ha.le hf.1, fun y ↦ mul_nonneg ha.le (hf.2.1 y),
    ⟨x, mul_pos ha hx⟩⟩

theorem add_mem_posHarmonicSet (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.posHarmonicSet) (hg : g ∈ W.posHarmonicSet) :
    f + g ∈ W.posHarmonicSet := by
  rcases hf.2.2 with ⟨x, hx⟩
  exact ⟨W.add_mem_harmonicSet hf.1 hg.1, fun y ↦ add_nonneg (hf.2.1 y) (hg.2.1 y),
    ⟨x, add_pos_of_pos_of_nonneg hx (hg.2.1 x)⟩⟩

theorem add_mem_posSuperharmonicSet (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.posSuperharmonicSet) (hg : g ∈ W.posSuperharmonicSet) :
    f + g ∈ W.posSuperharmonicSet := by
  rcases hf.2.2 with ⟨x, hx⟩
  exact ⟨W.add_mem_superharmonicSet hf.1 hg.1, fun y ↦ add_nonneg (hf.2.1 y) (hg.2.1 y),
    ⟨x, add_pos_of_pos_of_nonneg hx (hg.2.1 x)⟩⟩

theorem convex_posHarmonicSet (W : WeightedDigraph X) : Convex ℝ W.posHarmonicSet := by
  intro f hf g hg a b ha hb hab
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · rcases lt_or_eq_of_le hb with hb_pos | rfl
    · exact W.add_mem_posHarmonicSet
        (W.smul_mem_posHarmonicSet ha_pos hf) (W.smul_mem_posHarmonicSet hb_pos hg)
    · simp only [add_zero] at hab
      subst hab
      simpa using hf
  · simp only [zero_add] at hab
    subst hab
    simpa using hg

theorem convex_posSuperharmonicSet (W : WeightedDigraph X) : Convex ℝ W.posSuperharmonicSet := by
  intro f hf g hg a b ha hb hab
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · rcases lt_or_eq_of_le hb with hb_pos | rfl
    · exact W.add_mem_posSuperharmonicSet
        (W.smul_mem_posSuperharmonicSet ha_pos hf) (W.smul_mem_posSuperharmonicSet hb_pos hg)
    · simp only [add_zero] at hab
      subst hab
      simpa using hf
  · simp only [zero_add] at hab
    subst hab
    simpa using hg

@[simp]
theorem posHarmonicSet_offDiag (W : WeightedDigraph X) :
    W.offDiag.posHarmonicSet = W.posHarmonicSet := by
  ext f
  simp only [mem_posHarmonicSet_iff, mem_harmonicSet_iff, schrodingerDom_offDiag,
    schrodingerOp_offDiag]

@[simp]
theorem posSuperharmonicSet_offDiag (W : WeightedDigraph X) :
    W.offDiag.posSuperharmonicSet = W.posSuperharmonicSet := by
  ext f
  simp only [mem_posSuperharmonicSet_iff, mem_superharmonicSet_iff, schrodingerDom_offDiag,
    schrodingerOp_offDiag]

end PositiveCones

section OperatorInvariance

variable {G X : Type*} [Group G] [MulAction G X]

/-- Forward direction of `HGinv`: if `(b, c)` is `R`-invariant then `H_{b, c}` is `R`-invariant. -/
theorem isOpInvariant_of_isGraphInvariant (W : WeightedDigraph X) {R : Subgroup G}
    (hW : W.IsGraphInvariant R) :
    W.IsOpInvariant R := by
  rw [W.isGraphInvariant_def] at hW
  rw [W.isOpInvariant_def]
  intro g hg
  have hginv : g⁻¹ ∈ R := R.inv_mem hg
  constructor
  · intro f hf
    rw [W.mem_schrodingerDom_iff] at hf ⊢
    intro x
    have hfun : (fun y ↦ W.b x y * |shiftOp (G := G) g f y|) =
        fun y ↦ W.b (g⁻¹ • x) (g⁻¹ • y) * |f (g⁻¹ • y)| := by
      ext y
      rw [(hW g⁻¹ hginv x y).1, shiftOp_apply]
    rw [hfun]
    exact (MulAction.toPerm g⁻¹).summable_iff.mpr (hf (g⁻¹ • x))
  · intro f _
    ext x
    have hfun : (fun y ↦ W.b x y * (shiftOp (G := G) g f x - shiftOp (G := G) g f y)) =
        fun y ↦ W.b (g⁻¹ • x) (g⁻¹ • y) * (f (g⁻¹ • x) - f (g⁻¹ • y)) := by
      ext y
      rw [(hW g⁻¹ hginv x y).1, shiftOp_apply, shiftOp_apply]
    have hc : W.c x = W.c (g⁻¹ • x) := ((hW g⁻¹ hginv x x).2).symm
    have htsum : (∑' y, W.b (g⁻¹ • x) (g⁻¹ • y) * (f (g⁻¹ • x) - f (g⁻¹ • y))) =
        ∑' z, W.b (g⁻¹ • x) z * (f (g⁻¹ • x) - f z) :=
      (MulAction.toPerm g⁻¹).tsum_eq (fun z ↦ W.b (g⁻¹ • x) z * (f (g⁻¹ • x) - f z))
    rw [schrodingerOp_apply, hfun, htsum, hc, shiftOp_apply, shiftOp_apply, schrodingerOp_apply]

/-- `R`-invariance of `(b, c)` implies `R`-invariance of vertex degrees (`Lemma HGinv`, moreover
clause). -/
theorem deg_smul_eq_of_isGraphInvariant (W : WeightedDigraph X) {R : Subgroup G}
    (hW : W.IsGraphInvariant R) {g : G} (hg : g ∈ R) (x : X) :
    W.deg (g • x) = W.deg x := by
  rw [W.isGraphInvariant_def] at hW
  have hsum : (∑' y, W.b (g • x) y) = ∑' y, W.b x y := by
    have hfun : (fun y ↦ W.b (g • x) (g • y)) = fun y ↦ W.b x y :=
      funext fun y ↦ (hW g hg x y).1
    calc
      ∑' y, W.b (g • x) y = ∑' y, W.b (g • x) (g • y) :=
        ((MulAction.toPerm g).tsum_eq (W.b (g • x))).symm
      _ = ∑' y, W.b x y := by rw [hfun]
  rw [deg_def, deg_def, hsum, (hW g hg x x).2]

/-- Off-diagonal converse of `HGinv` (valid without assuming zero diagonal weights):
`R`-invariance of `H_{b, c}` implies `R`-invariance of `c` and of `b x y` for all `x ≠ y`. -/
theorem isGraphInvariant_offDiag_of_isOpInvariant (W : WeightedDigraph X) {R : Subgroup G}
    (hH : W.IsOpInvariant R) {g : G} (hg : g ∈ R) (x y : X) :
    (x ≠ y → W.b (g • x) (g • y) = W.b x y) ∧ W.c (g • x) = W.c x := by
  rw [W.isOpInvariant_def] at hH
  have hc : W.c (g • x) = W.c x := by
    have h1 := congrFun ((hH g⁻¹ (R.inv_mem hg)).2 (fun _ ↦ 1) (W.const_mem_schrodingerDom 1)) x
    simpa [shiftOp_const, schrodingerOp_const] using h1.symm
  refine ⟨fun hne ↦ ?_, hc⟩
  classical
  let δ : X → ℝ := Set.indicator {g • y} (fun _ ↦ 1)
  have hδ : δ ∈ W.schrodingerDom := W.indicator_singleton_mem_schrodingerDom (g • y) 1
  have hshift : shiftOp (G := G) g⁻¹ δ = Set.indicator {y} (fun _ ↦ 1) := by
    ext z
    by_cases hz : z = y
    · subst hz
      simp [δ]
    · have hgz : g • z ≠ g • y := fun heq ↦ hz ((MulAction.toPerm g).injective heq)
      simp [δ, hz, hgz]
  have hop := congrFun ((hH g⁻¹ (R.inv_mem hg)).2 δ hδ) x
  have hlhs : W.schrodingerOp (shiftOp (G := G) g⁻¹ δ) x = -W.b x y := by
    rw [hshift, schrodingerOp_apply]
    have hzx : (Set.indicator {y} (fun _ : X ↦ (1 : ℝ))) x = 0 := by simp [hne]
    have hfun : (fun z ↦ W.b x z * (Set.indicator {y} (fun _ : X ↦ (1 : ℝ)) x -
        Set.indicator {y} (fun _ : X ↦ (1 : ℝ)) z)) =
        fun z ↦ if z = y then -W.b x y else 0 := by
      ext z
      rw [hzx]
      by_cases hz : z = y
      · subst hz
        simp
      · simp [hz]
    rw [hfun, hzx, mul_zero, add_zero, tsum_ite_eq]
  have hrhs : shiftOp (G := G) g⁻¹ (W.schrodingerOp δ) x = -W.b (g • x) (g • y) := by
    rw [shiftOp_inv_apply, schrodingerOp_apply]
    have hne' : g • x ≠ g • y := fun heq ↦ hne ((MulAction.toPerm g).injective heq)
    have hzx : δ (g • x) = 0 := by simp [δ, hne']
    have hfun : (fun z ↦ W.b (g • x) z * (δ (g • x) - δ z)) =
        fun z ↦ if z = g • y then -W.b (g • x) (g • y) else 0 := by
      ext z
      rw [hzx]
      by_cases hz : z = g • y
      · subst hz
        simp [δ]
      · simp [δ, hz]
    rw [hfun, hzx, mul_zero, add_zero, tsum_ite_eq]
  linarith [hop, hlhs, hrhs]

/-- Converse direction of `HGinv` under zero diagonal weights `∀ x, W.b x x = 0`. -/
theorem isGraphInvariant_of_isOpInvariant (W : WeightedDigraph X)
    (hdiag : ∀ x, W.b x x = 0) {R : Subgroup G} (hH : W.IsOpInvariant R) :
    W.IsGraphInvariant R := by
  rw [W.isGraphInvariant_def]
  intro g hg x y
  have hoff := W.isGraphInvariant_offDiag_of_isOpInvariant hH hg x y
  refine ⟨?_, hoff.2⟩
  by_cases hxy : x = y
  · subst hxy
    rw [hdiag (g • x), hdiag x]
  · exact hoff.1 hxy

/-- Full equivalence `Lemma HGinv` when `W` has zero diagonal weights. -/
theorem isGraphInvariant_iff_isOpInvariant (W : WeightedDigraph X)
    (hdiag : ∀ x, W.b x x = 0) (R : Subgroup G) :
    W.IsGraphInvariant R ↔ W.IsOpInvariant R :=
  ⟨W.isOpInvariant_of_isGraphInvariant, W.isGraphInvariant_of_isOpInvariant hdiag⟩

/-- Operator `R`-invariance of `W` is unconditionally equivalent to graph `R`-invariance of the
zero-diagonal modification `W.offDiag`. -/
theorem isOpInvariant_offDiag_iff (W : WeightedDigraph X) (R : Subgroup G) :
    W.IsOpInvariant R ↔ W.offDiag.IsGraphInvariant R := by
  have hop : W.IsOpInvariant R ↔ W.offDiag.IsOpInvariant R := by
    simp only [isOpInvariant_def, schrodingerDom_offDiag, schrodingerOp_offDiag]
  exact hop.trans (W.offDiag.isGraphInvariant_iff_isOpInvariant W.offDiag_b_self R).symm

theorem isOpInvariant_subPotential (W : WeightedDigraph X) {R : Subgroup G}
    (hH : W.IsOpInvariant R) (l : ℝ) :
    (W.subPotential l).IsOpInvariant R := by
  rw [W.isOpInvariant_def] at hH
  rw [(W.subPotential l).isOpInvariant_def]
  intro g hg
  rw [schrodingerDom_subPotential]
  refine ⟨fun f hf ↦ (hH g hg).1 f hf, fun f hf ↦ ?_⟩
  rw [schrodingerOp_subPotential, schrodingerOp_subPotential, (hH g hg).2 f hf,
    shiftOp_sub, shiftOp_smul]

theorem shiftOp_mem_harmonicSet (W : WeightedDigraph X) {R : Subgroup G}
    (hH : W.IsOpInvariant R) {g : G} (hg : g ∈ R) {f : X → ℝ} (hf : f ∈ W.harmonicSet) :
    shiftOp (G := G) g f ∈ W.harmonicSet := by
  rw [W.isOpInvariant_def] at hH
  rw [W.mem_harmonicSet_iff] at hf ⊢
  refine ⟨(hH g hg).1 f hf.1, fun x ↦ ?_⟩
  have hcomm := congrFun ((hH g hg).2 f hf.1) x
  rw [hcomm, shiftOp_apply, hf.2 (g⁻¹ • x)]

theorem shiftOp_mem_superharmonicSet (W : WeightedDigraph X) {R : Subgroup G}
    (hH : W.IsOpInvariant R) {g : G} (hg : g ∈ R) {f : X → ℝ} (hf : f ∈ W.superharmonicSet) :
    shiftOp (G := G) g f ∈ W.superharmonicSet := by
  rw [W.isOpInvariant_def] at hH
  rw [W.mem_superharmonicSet_iff] at hf ⊢
  refine ⟨(hH g hg).1 f hf.1, fun x ↦ ?_⟩
  have hcomm := congrFun ((hH g hg).2 f hf.1) x
  rw [hcomm, shiftOp_apply]
  exact hf.2 (g⁻¹ • x)

theorem shiftOp_isSubharmonic (W : WeightedDigraph X) {R : Subgroup G}
    (hH : W.IsOpInvariant R) {g : G} (hg : g ∈ R) {f : X → ℝ} (hf : W.IsSubharmonic f) :
    W.IsSubharmonic (shiftOp (G := G) g f) := by
  rw [W.isSubharmonic_def] at hf ⊢
  rw [← shiftOp_neg]
  exact W.shiftOp_mem_superharmonicSet hH hg hf

theorem shiftOp_mem_posHarmonicSet (W : WeightedDigraph X) {R : Subgroup G}
    (hH : W.IsOpInvariant R) {g : G} (hg : g ∈ R) {f : X → ℝ} (hf : f ∈ W.posHarmonicSet) :
    shiftOp (G := G) g f ∈ W.posHarmonicSet := by
  rw [W.mem_posHarmonicSet_iff] at hf ⊢
  refine ⟨W.shiftOp_mem_harmonicSet hH hg hf.1, fun x ↦ by rw [shiftOp_apply]; exact hf.2.1 _, ?_⟩
  rcases hf.2.2 with ⟨x, hx⟩
  exact ⟨g • x, by simpa [shiftOp_apply] using hx⟩

theorem shiftOp_mem_posSuperharmonicSet (W : WeightedDigraph X) {R : Subgroup G}
    (hH : W.IsOpInvariant R) {g : G} (hg : g ∈ R) {f : X → ℝ} (hf : f ∈ W.posSuperharmonicSet) :
    shiftOp (G := G) g f ∈ W.posSuperharmonicSet := by
  rw [W.mem_posSuperharmonicSet_iff] at hf ⊢
  refine ⟨W.shiftOp_mem_superharmonicSet hH hg hf.1,
    fun x ↦ by rw [shiftOp_apply]; exact hf.2.1 _, ?_⟩
  rcases hf.2.2 with ⟨x, hx⟩
  exact ⟨g • x, by simpa [shiftOp_apply] using hx⟩

end OperatorInvariance

section HarnackAndCompactness

variable {X : Type*}

/-- On a connected graph with at least two vertices admitting a nontrivial nonnegative
superharmonic function, every vertex has strictly positive degree. -/
theorem deg_pos_of_isConnected_of_nontrivial (W : WeightedDigraph X)
    (hconn : W.IsConnected) [Nontrivial X] {f : X → ℝ} (hf : f ∈ W.posSuperharmonicSet)
    (x₀ : X) :
    0 < W.deg x₀ := by
  by_contra hle
  push Not at hle
  rw [W.mem_posSuperharmonicSet_iff] at hf
  have hsuper := (W.mem_superharmonicSet_iff_tsum_le).mp hf.1
  have hf_nonneg : ∀ z, 0 ≤ f z := hf.2.1
  have hstep : ∀ {u v : X}, 0 < W.b u v → W.deg u * f u ≤ 0 → f v = 0 ∧ W.deg v * f v ≤ 0 := by
    intro u v huv hu
    have hsum_nonneg : ∀ z, 0 ≤ W.b u z * f z := fun z ↦ mul_nonneg (W.b_nonneg u z) (hf_nonneg z)
    have hsum : Summable (fun z ↦ W.b u z * f z) :=
      W.summable_b_mul_of_mem_schrodingerDom hsuper.1 u
    have hle_term : W.b u v * f v ≤ 0 :=
      (hsum.le_tsum v fun z _ ↦ hsum_nonneg z).trans ((hsuper.2 u).trans hu)
    have hterm : W.b u v * f v = 0 := le_antisymm hle_term (hsum_nonneg v)
    have hv : f v = 0 := (mul_eq_zero.mp hterm).resolve_left huv.ne'
    exact ⟨hv, by simp [hv]⟩
  have hprop : ∀ z, Relation.TransGen (fun u v ↦ 0 < W.b u v) x₀ z →
      f z = 0 ∧ W.deg z * f z ≤ 0 := by
    intro z hz
    induction hz with
    | single hxz =>
      exact hstep hxz (mul_nonpos_of_nonpos_of_nonneg hle (hf_nonneg x₀))
    | tail _ hyz ih =>
      exact hstep hyz ih.2
  rcases hf.2.2 with ⟨z₀, hz₀⟩
  have h0 : f z₀ = 0 := (hprop z₀ (hconn.transGen_of_nontrivial x₀ z₀)).1
  linarith

/-- Uniform Harnack inequality (`Lemma harnack`): if `(b, c)` is connected and `H_{b, c}` is
`R`-invariant, then for every `x, y : X` there exists `C > 0` such that
`C * (T_g f y) ≤ T_g f x` holds for all `f ∈ 𝒮⁺` and all `g ∈ R`. -/
theorem harnack {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (R : Subgroup G)
    (hR : W.IsOpInvariant R) (x y : X) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ W.posSuperharmonicSet, ∀ g ∈ R,
      C * (shiftOp (G := G) g f) y ≤ (shiftOp (G := G) g f) x := by
  by_cases hsub : Subsingleton X
  · refine ⟨1, zero_lt_one, fun f _ g _ ↦ ?_⟩
    rw [one_mul, Subsingleton.elim y x]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    by_cases hne : W.posSuperharmonicSet.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hne
      let W' := W.offDiag
      have hconn' : W'.IsConnected := W.isConnected_offDiag.mpr hconn
      have hf₀' : f₀ ∈ W'.posSuperharmonicSet := by simpa [W'] using hf₀
      have hdeg_pos : ∀ z : X, 0 < W'.deg z :=
        W'.deg_pos_of_isConnected_of_nontrivial hconn' hf₀'
      have hG' : W'.IsGraphInvariant R := (W.isOpInvariant_offDiag_iff R).mp hR
      have hG'_eval := W'.isGraphInvariant_def R |>.mp hG'
      have hstep : ∀ {u v : X}, 0 < W'.b u v → ∃ C : ℝ, 0 < C ∧
          ∀ f ∈ W.posSuperharmonicSet, ∀ g ∈ R,
            C * (shiftOp (G := G) g f) v ≤ (shiftOp (G := G) g f) u := by
        intro u v huv
        refine ⟨W'.b u v / W'.deg u, div_pos huv (hdeg_pos u), fun f hf g hg ↦ ?_⟩
        have hf' : f ∈ W'.posSuperharmonicSet := by simpa [W'] using hf
        rw [W'.mem_posSuperharmonicSet_iff] at hf'
        have hsuper := (W'.mem_superharmonicSet_iff_tsum_le).mp hf'.1
        have hginv : g⁻¹ ∈ R := R.inv_mem hg
        have hsum : Summable (fun z ↦ W'.b (g⁻¹ • u) z * f z) :=
          W'.summable_b_mul_of_mem_schrodingerDom hsuper.1 (g⁻¹ • u)
        have hterm : W'.b (g⁻¹ • u) (g⁻¹ • v) * f (g⁻¹ • v) ≤
            ∑' z, W'.b (g⁻¹ • u) z * f z :=
          hsum.le_tsum (g⁻¹ • v) fun z _ ↦ mul_nonneg (W'.b_nonneg _ z) (hf'.2.1 z)
        have hineq := hterm.trans (hsuper.2 (g⁻¹ • u))
        rw [(hG'_eval g⁻¹ hginv u v).1, W'.deg_smul_eq_of_isGraphInvariant hG' hginv u] at hineq
        rw [shiftOp_apply, shiftOp_apply]
        calc
          (W'.b u v / W'.deg u) * f (g⁻¹ • v) = (W'.b u v * f (g⁻¹ • v)) / W'.deg u :=
            div_mul_eq_mul_div _ _ _
          _ ≤ (W'.deg u * f (g⁻¹ • u)) / W'.deg u :=
            div_le_div_of_nonneg_right hineq (hdeg_pos u).le
          _ = f (g⁻¹ • u) := mul_div_cancel_left₀ _ (hdeg_pos u).ne'
      have hxy : Relation.ReflTransGen (fun u v ↦ 0 < W'.b u v) x y :=
        (W'.isConnected_def.mp hconn') x y
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by rw [one_mul]⟩
      | @head u v huv _ ih =>
        rcases hstep huv with ⟨C₁, hC₁_pos, hC₁⟩
        rcases ih with ⟨C₂, hC₂_pos, hC₂⟩
        refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun f hf g hg ↦ ?_⟩
        calc
          (C₁ * C₂) * shiftOp (G := G) g f y = C₁ * (C₂ * shiftOp (G := G) g f y) := by ring
          _ ≤ C₁ * shiftOp (G := G) g f v := mul_le_mul_of_nonneg_left (hC₂ f hf g hg) hC₁_pos.le
          _ ≤ shiftOp (G := G) g f u := hC₁ f hf g hg
    · exact ⟨1, zero_lt_one, fun f hf _ _ ↦ (hne ⟨f, hf⟩).elim⟩

/-- `Corollary harCor1`: on a connected graph, every `f ∈ 𝒮⁺` is strictly positive everywhere. -/
theorem pos_of_mem_posSuperharmonicSet (W : WeightedDigraph X) (hconn : W.IsConnected)
    {f : X → ℝ} (hf : f ∈ W.posSuperharmonicSet) (x : X) :
    0 < f x := by
  have hf_mem := (W.mem_posSuperharmonicSet_iff).mp hf
  rcases hf_mem.2.2 with ⟨y, hy⟩
  have hbot : W.IsOpInvariant (⊥ : Subgroup (Equiv.Perm X)) := by
    rw [W.isOpInvariant_def]
    intro g hg
    rw [Subgroup.mem_bot] at hg
    subst hg
    exact ⟨fun _ h ↦ by simpa using h, fun _ _ ↦ by simp⟩
  obtain ⟨C, hC_pos, hC⟩ := W.harnack hconn (⊥ : Subgroup (Equiv.Perm X)) hbot x y
  have hle := hC f hf 1 (Subgroup.one_mem _)
  rw [shiftOp_one, ContinuousLinearMap.id_apply] at hle
  exact (mul_pos hC_pos hy).trans_le hle

/-- On a connected graph, every `f ∈ ℋ⁺` is strictly positive everywhere. -/
theorem pos_of_mem_posHarmonicSet (W : WeightedDigraph X) (hconn : W.IsConnected)
    {f : X → ℝ} (hf : f ∈ W.posHarmonicSet) (x : X) :
    0 < f x :=
  W.pos_of_mem_posSuperharmonicSet hconn (W.posHarmonicSet_subset_posSuperharmonicSet hf) x

/-- Normalized superharmonic conic section `𝒮₁⁺ = {f ∈ 𝒮⁺ | f x₀ = 1}`. -/
def posSuperharmonicSetOne (W : WeightedDigraph X) (x₀ : X) : Set (X → ℝ) :=
  {f ∈ W.posSuperharmonicSet | f x₀ = 1}

@[simp]
theorem mem_posSuperharmonicSetOne_iff (W : WeightedDigraph X) (x₀ : X) {f : X → ℝ} :
    f ∈ W.posSuperharmonicSetOne x₀ ↔ f ∈ W.posSuperharmonicSet ∧ f x₀ = 1 :=
  Iff.rfl

theorem convex_posSuperharmonicSetOne (W : WeightedDigraph X) (x₀ : X) :
    Convex ℝ (W.posSuperharmonicSetOne x₀) := by
  intro f hf g hg a b ha hb hab
  rw [mem_posSuperharmonicSetOne_iff] at hf hg ⊢
  refine ⟨W.convex_posSuperharmonicSet hf.1 hg.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2, hg.2, mul_one, hab]

/-- `𝒮₁⁺` is closed in the product topology on `X → ℝ`. -/
theorem isClosed_posSuperharmonicSetOne (W : WeightedDigraph X) (x₀ : X) :
    IsClosed (W.posSuperharmonicSetOne x₀) := by
  have heq : W.posSuperharmonicSetOne x₀ =
      (⋂ y : X, {f : X → ℝ | 0 ≤ f y}) ∩ {f : X → ℝ | f x₀ = 1} ∩
        ⋂ (x : X) (s : Finset X), {f : X → ℝ | ∑ y ∈ s, W.b x y * f y ≤ W.deg x * f x} := by
    ext f
    simp only [mem_posSuperharmonicSetOne_iff, mem_posSuperharmonicSet_iff,
      mem_superharmonicSet_iff_tsum_le, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred]
    constructor
    · rintro ⟨⟨⟨hdom, hsuper⟩, hnonneg, _⟩, hx₀⟩
      refine ⟨⟨hnonneg, hx₀⟩, fun x s ↦ ?_⟩
      have hsum : Summable (fun y ↦ W.b x y * f y) :=
        W.summable_b_mul_of_mem_schrodingerDom hdom x
      have hle : ∑ y ∈ s, W.b x y * f y ≤ ∑' y, W.b x y * f y :=
        hsum.sum_le_tsum s fun y _ ↦ mul_nonneg (W.b_nonneg x y) (hnonneg y)
      exact hle.trans (hsuper x)
    · rintro ⟨⟨hnonneg, hx₀⟩, hfin⟩
      have hdom : f ∈ W.schrodingerDom := by
        rw [W.mem_schrodingerDom_iff]
        intro x
        have hpos : ∀ y, 0 ≤ W.b x y * |f y| :=
          fun y ↦ mul_nonneg (W.b_nonneg x y) (abs_nonneg _)
        refine summable_of_sum_le (c := W.deg x * f x) hpos fun s ↦ ?_
        have habs : ∑ y ∈ s, W.b x y * |f y| = ∑ y ∈ s, W.b x y * f y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [abs_of_nonneg (hnonneg y)]
        rw [habs]
        exact hfin x s
      have hsuper : ∀ x, ∑' y, W.b x y * f y ≤ W.deg x * f x :=
        fun x ↦ Real.tsum_le_of_sum_le
          (fun y ↦ mul_nonneg (W.b_nonneg x y) (hnonneg y)) (hfin x)
      exact ⟨⟨⟨hdom, hsuper⟩, hnonneg, ⟨x₀, by linarith⟩⟩, hx₀⟩
  rw [heq]
  refine ((isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_apply y)).inter
    (isClosed_eq (continuous_apply x₀) continuous_const)).inter ?_
  refine isClosed_iInter fun x ↦ isClosed_iInter fun s ↦ ?_
  refine isClosed_le ?_ (continuous_const.mul (continuous_apply x))
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert y t hyt ih =>
    have hsum : (fun f : X → ℝ ↦ ∑ z ∈ insert y t, W.b x z * f z) =
        fun f ↦ W.b x y * f y + ∑ z ∈ t, W.b x z * f z :=
      funext fun _ ↦ Finset.sum_insert hyt
    rw [hsum]
    exact (continuous_const.mul (continuous_apply y)).add ih

/-- `Corollary Scomp`: on a connected graph, the normalized superharmonic conic section
`𝒮₁⁺ = {f ∈ 𝒮⁺ | f x₀ = 1}` is compact in the product topology on `X → ℝ`. -/
theorem isCompact_posSuperharmonicSetOne (W : WeightedDigraph X) (hconn : W.IsConnected)
    (x₀ : X) :
    IsCompact (W.posSuperharmonicSetOne x₀) := by
  have hbot : W.IsOpInvariant (⊥ : Subgroup (Equiv.Perm X)) := by
    rw [W.isOpInvariant_def]
    intro g hg
    rw [Subgroup.mem_bot] at hg
    subst hg
    exact ⟨fun _ h ↦ by simpa using h, fun _ _ ↦ by simp⟩
  choose C_low _ hC_low using
    fun x : X ↦ W.harnack hconn (⊥ : Subgroup (Equiv.Perm X)) hbot x x₀
  choose C_high hC_high_pos hC_high using
    fun x : X ↦ W.harnack hconn (⊥ : Subgroup (Equiv.Perm X)) hbot x₀ x
  let K : Set (X → ℝ) := Set.pi Set.univ fun x ↦ Set.Icc (C_low x) (C_high x)⁻¹
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hK.of_isClosed_subset (W.isClosed_posSuperharmonicSetOne x₀) ?_
  intro f hf x _
  rw [W.mem_posSuperharmonicSetOne_iff] at hf
  have h1 := hC_low x f hf.1 1 (Subgroup.one_mem _)
  have h2 := hC_high x f hf.1 1 (Subgroup.one_mem _)
  rw [shiftOp_one, ContinuousLinearMap.id_apply, hf.2, mul_one] at h1
  rw [shiftOp_one, ContinuousLinearMap.id_apply, hf.2] at h2
  refine ⟨h1, ?_⟩
  have hpos := hC_high_pos x
  calc
    f x = (C_high x)⁻¹ * (C_high x * f x) := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (C_high x)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
    _ = (C_high x)⁻¹ := mul_one _

/-- Normalized positive harmonic conic section `ℋ₁⁺ = {f ∈ ℋ⁺ | f x₀ = 1}`. -/
def posHarmonicSetOne (W : WeightedDigraph X) (x₀ : X) : Set (X → ℝ) :=
  {f ∈ W.posHarmonicSet | f x₀ = 1}

@[simp]
theorem mem_posHarmonicSetOne_iff (W : WeightedDigraph X) (x₀ : X) {f : X → ℝ} :
    f ∈ W.posHarmonicSetOne x₀ ↔ f ∈ W.posHarmonicSet ∧ f x₀ = 1 := Iff.rfl

theorem convex_posHarmonicSetOne (W : WeightedDigraph X) (x₀ : X) :
    Convex ℝ (W.posHarmonicSetOne x₀) := by
  intro f hf g hg a b ha hb hab
  rw [mem_posHarmonicSetOne_iff] at hf hg ⊢
  refine ⟨W.convex_posHarmonicSet hf.1 hg.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2, hg.2, mul_one, hab]

theorem posHarmonicSetOne_subset_posSuperharmonicSetOne (W : WeightedDigraph X) (x₀ : X) :
    W.posHarmonicSetOne x₀ ⊆ W.posSuperharmonicSetOne x₀ := by
  intro f hf
  rw [mem_posHarmonicSetOne_iff] at hf
  rw [mem_posSuperharmonicSetOne_iff]
  exact ⟨W.posHarmonicSet_subset_posSuperharmonicSet hf.1, hf.2⟩

/-- Closure `𝒦 = closure {f ∈ ℋ⁺ | f x₀ = 1}` in the product topology on `X → ℝ`. -/
def normPosHarmonicClosure (W : WeightedDigraph X) (x₀ : X) : Set (X → ℝ) :=
  closure (W.posHarmonicSetOne x₀)

theorem normPosHarmonicClosure_def (W : WeightedDigraph X) (x₀ : X) :
    W.normPosHarmonicClosure x₀ = closure (W.posHarmonicSetOne x₀) := by rfl

theorem subset_normPosHarmonicClosure (W : WeightedDigraph X) (x₀ : X) :
    W.posHarmonicSetOne x₀ ⊆ W.normPosHarmonicClosure x₀ :=
  subset_closure

theorem isClosed_normPosHarmonicClosure (W : WeightedDigraph X) (x₀ : X) :
    IsClosed (W.normPosHarmonicClosure x₀) :=
  isClosed_closure

theorem convex_normPosHarmonicClosure (W : WeightedDigraph X) (x₀ : X) :
    Convex ℝ (W.normPosHarmonicClosure x₀) :=
  (W.convex_posHarmonicSetOne x₀).closure

theorem normPosHarmonicClosure_subset_posSuperharmonicSetOne (W : WeightedDigraph X) (x₀ : X) :
    W.normPosHarmonicClosure x₀ ⊆ W.posSuperharmonicSetOne x₀ :=
  closure_minimal (W.posHarmonicSetOne_subset_posSuperharmonicSetOne x₀)
    (W.isClosed_posSuperharmonicSetOne x₀)

/-- On a connected graph, `𝒦` is compact in the product topology on `X → ℝ`. -/
theorem isCompact_normPosHarmonicClosure (W : WeightedDigraph X) (hconn : W.IsConnected)
    (x₀ : X) :
    IsCompact (W.normPosHarmonicClosure x₀) :=
  (W.isCompact_posSuperharmonicSetOne hconn x₀).of_isClosed_subset
    (W.isClosed_normPosHarmonicClosure x₀)
    (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀)

/-- Subgroup-invariant compact convex subset `𝒦^R = {f ∈ 𝒦 | IsSubgroupInvariant R f}`. -/
def normPosHarmonicClosureInv {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (R : Subgroup G) : Set (X → ℝ) :=
  {f ∈ W.normPosHarmonicClosure x₀ | IsSubgroupInvariant R f}

@[simp]
theorem mem_normPosHarmonicClosureInv_iff {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (R : Subgroup G) {f : X → ℝ} :
    f ∈ W.normPosHarmonicClosureInv x₀ R ↔
      f ∈ W.normPosHarmonicClosure x₀ ∧ IsSubgroupInvariant R f := Iff.rfl

theorem normPosHarmonicClosureInv_subset {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (R : Subgroup G) :
    W.normPosHarmonicClosureInv x₀ R ⊆ W.normPosHarmonicClosure x₀ :=
  fun _ hf ↦ ((W.mem_normPosHarmonicClosureInv_iff x₀ R).mp hf).1

@[simp]
theorem normPosHarmonicClosureInv_bot {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) :
    W.normPosHarmonicClosureInv x₀ (⊥ : Subgroup G) = W.normPosHarmonicClosure x₀ := by
  ext f
  simp only [mem_normPosHarmonicClosureInv_iff, isSubgroupInvariant_def, and_iff_left_iff_imp]
  intro _ g hg
  rw [Subgroup.mem_bot] at hg
  subst hg
  simp

theorem isClosed_normPosHarmonicClosureInv {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (R : Subgroup G) :
    IsClosed (W.normPosHarmonicClosureInv x₀ R) :=
  (W.isClosed_normPosHarmonicClosure x₀).inter (isClosed_setOf_isSubgroupInvariant R)

theorem convex_normPosHarmonicClosureInv {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (R : Subgroup G) :
    Convex ℝ (W.normPosHarmonicClosureInv x₀ R) := by
  intro f hf h hh a b ha hb hab
  rw [mem_normPosHarmonicClosureInv_iff] at hf hh ⊢
  refine ⟨W.convex_normPosHarmonicClosure x₀ hf.1 hh.1 ha hb hab, ?_⟩
  rw [isSubgroupInvariant_def] at hf hh ⊢
  intro g hg
  rw [shiftOp_add, shiftOp_smul, shiftOp_smul, hf.2 g hg, hh.2 g hg]

/-- On a connected graph, `𝒦^R` is compact in the product topology on `X → ℝ`. -/
theorem isCompact_normPosHarmonicClosureInv {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (x₀ : X) (R : Subgroup G) :
    IsCompact (W.normPosHarmonicClosureInv x₀ R) :=
  (W.isCompact_normPosHarmonicClosure hconn x₀).of_isClosed_subset
    (W.isClosed_normPosHarmonicClosureInv x₀ R)
    (W.normPosHarmonicClosureInv_subset x₀ R)

end HarnackAndCompactness

end WeightedDigraph

end Papers.arxiv_2305_01354
