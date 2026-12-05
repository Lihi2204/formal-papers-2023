module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Sequences

import Mathlib.Tactic

/-!
# Rectangular $b$-Metric Spaces: Basic Definitions, Hierarchy, and Asymptotic Lemmas

This module provides the foundational definitions and lemmas for $b$-metric spaces
(`BMetric.IsBMetric`), Branciari rectangular metric spaces
(`RectangularMetric.IsRectangularMetric`), and George–Radenović–Reshma–Shukla rectangular
$b$-metric spaces (`BRectangularMetric.IsRectangularBMetric`) needed by `Papers.arxiv_2305_11925`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BMetric

/-- A Bakhtin–Czerwik $b$-metric on `X` with coefficient `s ≥ 1`. -/
structure IsBMetric {X : Type*} (s : ℝ) (d : X → X → ℝ) : Prop where
  one_le : 1 ≤ s
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x y ≤ s * (d x z + d z y)

/-- Squared Euclidean distance on `ℝ`. -/
def sqDist (x y : ℝ) : ℝ := (x - y) ^ 2

/-- Definitional evaluation of `BMetric.sqDist`. -/
lemma sqDist_apply (x y : ℝ) : sqDist x y = (x - y) ^ 2 := rfl

end BMetric

namespace RectangularMetric

/-- A Branciari rectangular metric on `X`. -/
structure IsRectangularMetric {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  rect : ∀ {x y w z}, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
    d x y ≤ d x w + d w z + d z y

/-- Canonical non-Hausdorff Branciari rectangular metric on `Bool ⊕ ℕ`. -/
noncomputable def nonHausdorffDist : (Bool ⊕ ℕ) → (Bool ⊕ ℕ) → ℝ
  | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 0 else 1
  | Sum.inr m, Sum.inr n => if m = n then 0 else 1
  | Sum.inl _, Sum.inr n => 1 / ((n : ℝ) + 1)
  | Sum.inr n, Sum.inl _ => 1 / ((n : ℝ) + 1)

lemma nonHausdorffDist_nonneg (x y : Bool ⊕ ℕ) : 0 ≤ nonHausdorffDist x y := by
  cases x <;> cases y <;> simp only [nonHausdorffDist] <;> (try split_ifs) <;> positivity

lemma nonHausdorffDist_self (x : Bool ⊕ ℕ) : nonHausdorffDist x x = 0 := by
  cases x <;> simp [nonHausdorffDist]

lemma nonHausdorffDist_eq_zero_iff (x y : Bool ⊕ ℕ) : nonHausdorffDist x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp only [nonHausdorffDist, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, iff_false]
  · split_ifs with h <;> simp [h]
  · positivity
  · positivity
  · split_ifs with h <;> simp [h]

lemma nonHausdorffDist_symm (x y : Bool ⊕ ℕ) : nonHausdorffDist x y = nonHausdorffDist y x := by
  cases x with
  | inl b₁ =>
    cases y with
    | inl b₂ => by_cases h : b₁ = b₂ <;> simp [nonHausdorffDist, h, eq_comm]
    | inr n => rfl
  | inr m =>
    cases y with
    | inl b => rfl
    | inr n => by_cases h : m = n <;> simp [nonHausdorffDist, h, eq_comm]

lemma nonHausdorffDist_le_one (x y : Bool ⊕ ℕ) : nonHausdorffDist x y ≤ 1 := by
  cases x <;> cases y <;> simp only [nonHausdorffDist]
  · split_ifs <;> norm_num
  · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) ‹ℕ›]) (by positivity)
  · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) ‹ℕ›]) (by positivity)
  · split_ifs <;> norm_num

end RectangularMetric

namespace BRectangularMetric

/-- A George–Radenović–Reshma–Shukla rectangular $b$-metric on `X` with coefficient `s ≥ 1`. -/
structure IsRectangularBMetric {X : Type*} (s : ℝ) (d : X → X → ℝ) : Prop where
  one_le : 1 ≤ s
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero_iff : ∀ {x y}, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  rect : ∀ {x y u v}, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
    d x y ≤ s * (d x u + d u v + d v y)

namespace IsRectangularBMetric

variable {X : Type*} {s : ℝ} {d : X → X → ℝ}

lemma pos (hd : IsRectangularBMetric s d) : 0 < s :=
  lt_of_lt_of_le zero_lt_one hd.one_le

lemma s_nonneg (hd : IsRectangularBMetric s d) : 0 ≤ s :=
  hd.pos.le

lemma self (hd : IsRectangularBMetric s d) (x : X) : d x x = 0 :=
  hd.eq_zero_iff.mpr rfl

lemma pos_of_ne (hd : IsRectangularBMetric s d) {x y : X} (h : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) fun h0 ↦ h (hd.eq_zero_iff.mp h0.symm)

end IsRectangularBMetric

/-- Characterization of `IsRectangularBMetric` requiring `x ≠ y` in the quadrilateral axiom. -/
theorem isRectangularBMetric_iff_pairwise_ne {X : Type*} {s : ℝ} {d : X → X → ℝ} :
    IsRectangularBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y u v, x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          d x y ≤ s * (d x u + d u v + d v y) := by
  constructor
  · intro hd
    exact ⟨hd.one_le, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm,
      fun _ _ _ _ _ hux huy hvx hvy huv ↦ hd.rect hux huy hvx hvy huv⟩
  · rintro ⟨hs, hnn, hzero, hsymm, hrect⟩
    refine ⟨hs, hnn, fun {x y} ↦ hzero x y, hsymm, fun {x y u v} hux huy hvx hvy huv ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      rw [(hzero x x).mpr rfl]
      exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (hnn _ _) (hnn _ _)) (hnn _ _))
    · exact hrect x y u v hxy hux huy hvx hvy huv

/-- Squared Euclidean distance on `ℝ` is a rectangular $b$-metric with `s = 3`. -/
theorem isRectangularBMetric_three_sqDist : IsRectangularBMetric 3 BMetric.sqDist := by
  refine ⟨by norm_num, fun x y ↦ sq_nonneg _, fun {x y} ↦ ?_, fun x y ↦ ?_,
    fun {x y u v} _ _ _ _ _ ↦ ?_⟩
  · simp [BMetric.sqDist_apply, sub_eq_zero]
  · simp only [BMetric.sqDist_apply]; ring
  · simp only [BMetric.sqDist_apply]
    nlinarith [sq_nonneg ((x - u) - (u - v)), sq_nonneg ((u - v) - (v - y)),
      sq_nonneg ((v - y) - (x - u))]

/-- Every metric space distance is a rectangular $b$-metric with `s = 1`. -/
theorem isRectangularBMetric_dist {X : Type*} [MetricSpace X] :
    IsRectangularBMetric 1 (dist : X → X → ℝ) := by
  refine ⟨le_rfl, fun _ _ ↦ dist_nonneg, dist_eq_zero, fun _ _ ↦ dist_comm _ _,
    fun {x y u v} _ _ _ _ _ ↦ ?_⟩
  linarith [dist_triangle x u y, dist_triangle u v y]

/-- Dropping endpoint exclusions `u, v ∉ {x, y}` collapses the quadrilateral inequality to a
$b$-metric. -/
theorem isBMetric_of_forall_ne_rect {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hs : 1 ≤ s) (hnn : ∀ x y, 0 ≤ d x y) (hzero : ∀ x y, d x y = 0 ↔ x = y)
    (hsymm : ∀ x y, d x y = d y x)
    (hrect : ∀ x y u v, u ≠ v → d x y ≤ s * (d x u + d u v + d v y)) :
    BMetric.IsBMetric s d := by
  refine ⟨hs, hnn, hzero, hsymm, fun x y z ↦ ?_⟩
  by_cases hxz : x = z
  · subst hxz
    rw [(hzero x x).mpr rfl, zero_add]
    exact le_mul_of_one_le_left (hnn x y) hs
  · have h := hrect x y x z hxz
    rwa [(hzero x x).mpr rfl, zero_add] at h

/-- Sequential convergence in `(X, d)`. -/
def ConvergesTo {X : Type*} (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0)

lemma convergesTo_iff {X : Type*} {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    ConvergesTo d u x ↔ Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0) :=
  Iff.rfl

lemma ConvergesTo.shift {X : Type*} {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : ConvergesTo d u x) (k : ℕ) : ConvergesTo d (fun n ↦ u (n + k)) x :=
  (tendsto_add_atTop_iff_nat k).mpr hu

lemma ConvergesTo.subseq_strictMono {X : Type*} {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : ConvergesTo d u x) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ConvergesTo d (fun k ↦ u (σ k)) x :=
  hu.comp hσ.tendsto_atTop

lemma IsRectangularBMetric.convergesTo_of_eventually_eq {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {u : ℕ → X} {x : X} (h : ∀ᶠ n in atTop, u n = x) :
    ConvergesTo d u x :=
  tendsto_const_nhds.congr' (h.mono fun _ hn ↦ by dsimp only; rw [hn, hd.self])

/-- Cauchy sequence predicate in `(X, d)`. -/
def IsCauchySeq {X : Type*} (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε

lemma IsCauchySeq.shift {X : Type*} {d : X → X → ℝ} {u : ℕ → X}
    (hu : IsCauchySeq d u) (k : ℕ) : IsCauchySeq d (fun n ↦ u (n + k)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun m hm n hn ↦ hN (m + k) (by omega) (n + k) (by omega)⟩

lemma isCauchySeq_dist_iff {X : Type*} [MetricSpace X] {u : ℕ → X} :
    IsCauchySeq (dist : X → X → ℝ) u ↔ CauchySeq u :=
  Metric.cauchySeq_iff.symm

/-- Sequential completeness of `(X, d)`. -/
def IsComplete {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x

/-- Nonnegative sequential lower semicontinuity with respect to `d`. -/
def IsSeqLowerSemicontinuous {X : Type*} (d : X → X → ℝ) (φ : X → ℝ) : Prop :=
  (∀ x, 0 ≤ φ x) ∧
    ∀ x (u : ℕ → X), ConvergesTo d u x →
      (φ x : EReal) ≤ liminf (fun n ↦ (φ (u n) : EReal)) atTop

lemma IsSeqLowerSemicontinuous.nonneg {X : Type*} {d : X → X → ℝ} {φ : X → ℝ}
    (h : IsSeqLowerSemicontinuous d φ) (x : X) : 0 ≤ φ x :=
  h.1 x

lemma IsSeqLowerSemicontinuous.le_of_tendsto {X : Type*} {d : X → X → ℝ} {φ : X → ℝ}
    (h : IsSeqLowerSemicontinuous d φ) {u : ℕ → X} {x : X} {L : ℝ}
    (hu : ConvergesTo d u x) (hφ : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 L)) :
    φ x ≤ L := by
  have hle := h.2 x u hu
  rw [(EReal.tendsto_coe.mpr hφ).liminf_eq] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- Nonnegative sequential upper semicontinuity with respect to `d`. -/
def IsSeqUpperSemicontinuous {X : Type*} (d : X → X → ℝ) (ϕ : X → ℝ) : Prop :=
  (∀ x, 0 ≤ ϕ x) ∧
    ∀ x (u : ℕ → X), ConvergesTo d u x →
      limsup (fun n ↦ (ϕ (u n) : EReal)) atTop ≤ (ϕ x : EReal)

/-- Equivalence between `IsSeqUpperSemicontinuous dist ϕ` and global `UpperSemicontinuous ϕ`
with nonnegativity on a metric space. -/
theorem isSeqUpperSemicontinuous_dist_iff {X : Type*} [MetricSpace X] {ϕ : X → ℝ} :
    IsSeqUpperSemicontinuous (dist : X → X → ℝ) ϕ ↔
      (∀ x, 0 ≤ ϕ x) ∧ UpperSemicontinuous ϕ := by
  refine and_congr_right fun _ ↦ ⟨fun hseq x c hc ↦ ?_, fun husc x u hu ↦ ?_⟩
  · rw [Metric.nhds_basis_ball.eventually_iff]
    by_contra! hnot
    have hstep : ∀ n : ℕ, ∃ y, dist y x < 1 / ((n : ℝ) + 1) ∧ c ≤ ϕ y := fun n ↦ by
      rcases hnot (1 / ((n : ℝ) + 1)) (by positivity) with ⟨y, hy_ball, hcy⟩
      exact ⟨y, Metric.mem_ball.mp hy_ball, hcy⟩
    choose u hu_dist hu_le using hstep
    have hu_tend : ConvergesTo (dist : X → X → ℝ) u x := by
      rw [convergesTo_iff, Metric.tendsto_atTop]
      intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact (hu_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)
    have hge : (c : EReal) ≤ limsup (fun n ↦ (ϕ (u n) : EReal)) atTop :=
      le_limsup_of_frequently_le
        (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hu_le n)).frequently
    have hle : c ≤ ϕ x := EReal.coe_le_coe_iff.mp (hge.trans (hseq x u hu_tend))
    linarith
  · by_contra! hgt
    obtain ⟨c, hϕx_lt, hlt_c⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
    have hc_gt : ϕ x < c := EReal.coe_lt_coe_iff.mp hϕx_lt
    have hu_tend : Tendsto u atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hu
    have hev : ∀ᶠ n in atTop, (ϕ (u n) : EReal) ≤ (c : EReal) :=
      (hu_tend.eventually (husc x c hc_gt)).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le
    exact not_le_of_gt hlt_c (limsup_le_of_le (by isBoundedDefault) hev)

/-! ### Non-Hausdorff Counterexample and Stuttering Sequence -/

/-- `RectangularMetric.nonHausdorffDist` is a rectangular $b$-metric for every `s ≥ 1`. -/
theorem isRectangularBMetric_nonHausdorffDist {s : ℝ} (hs : 1 ≤ s) :
    IsRectangularBMetric s RectangularMetric.nonHausdorffDist := by
  rw [isRectangularBMetric_iff_pairwise_ne]
  refine ⟨hs, RectangularMetric.nonHausdorffDist_nonneg,
    RectangularMetric.nonHausdorffDist_eq_zero_iff,
    RectangularMetric.nonHausdorffDist_symm, fun x y u v hxy hux huy hvx hvy huv ↦ ?_⟩
  have h1 : RectangularMetric.nonHausdorffDist x y ≤
      RectangularMetric.nonHausdorffDist x u +
      RectangularMetric.nonHausdorffDist u v +
      RectangularMetric.nonHausdorffDist v y := by
    have hle1 := RectangularMetric.nonHausdorffDist_le_one x y
    have hnn1 := RectangularMetric.nonHausdorffDist_nonneg x u
    have hnn2 := RectangularMetric.nonHausdorffDist_nonneg u v
    have hnn3 := RectangularMetric.nonHausdorffDist_nonneg v y
    rcases x with bx | nx <;> rcases y with by_ | ny
    · have hbxby : bx ≠ by_ := fun h ↦ hxy (congrArg Sum.inl h)
      rcases u with bu | nu
      · exfalso
        cases bx <;> cases by_ <;> cases bu <;> simp_all
      · rcases v with bv | nv
        · exfalso
          cases bx <;> cases by_ <;> cases bv <;> simp_all
        · have hnunv : nu ≠ nv := fun h ↦ huv (congrArg Sum.inr h)
          have huv1 : RectangularMetric.nonHausdorffDist (Sum.inr nu) (Sum.inr nv) = 1 := by
            simp [RectangularMetric.nonHausdorffDist, hnunv]
          linarith
    · rcases u with bu | nu
      · have hne : bu ≠ bx := fun h ↦ hux (congrArg Sum.inl h)
        have hxu1 : RectangularMetric.nonHausdorffDist (Sum.inl bx) (Sum.inl bu) = 1 := by
          simp [RectangularMetric.nonHausdorffDist, hne.symm]
        linarith
      · rcases v with bv | nv
        · have hvy_eq : RectangularMetric.nonHausdorffDist (Sum.inl bv) (Sum.inr ny) =
              RectangularMetric.nonHausdorffDist (Sum.inl bx) (Sum.inr ny) := rfl
          linarith
        · have hnunv : nu ≠ nv := fun h ↦ huv (congrArg Sum.inr h)
          have huv1 : RectangularMetric.nonHausdorffDist (Sum.inr nu) (Sum.inr nv) = 1 := by
            simp [RectangularMetric.nonHausdorffDist, hnunv]
          linarith
    · rcases v with bv | nv
      · have hne : bv ≠ by_ := fun h ↦ hvy (congrArg Sum.inl h)
        have hvy1 : RectangularMetric.nonHausdorffDist (Sum.inl bv) (Sum.inl by_) = 1 := by
          simp [RectangularMetric.nonHausdorffDist, hne]
        linarith
      · rcases u with bu | nu
        · have hxu_eq : RectangularMetric.nonHausdorffDist (Sum.inr nx) (Sum.inl bu) =
              RectangularMetric.nonHausdorffDist (Sum.inr nx) (Sum.inl by_) := rfl
          linarith
        · have hnunv : nu ≠ nv := fun h ↦ huv (congrArg Sum.inr h)
          have huv1 : RectangularMetric.nonHausdorffDist (Sum.inr nu) (Sum.inr nv) = 1 := by
            simp [RectangularMetric.nonHausdorffDist, hnunv]
          linarith
    · rcases u with bu | nu
      · rcases v with bv | nv
        · have hbubv : bu ≠ bv := fun h ↦ huv (congrArg Sum.inl h)
          have huv1 : RectangularMetric.nonHausdorffDist (Sum.inl bu) (Sum.inl bv) = 1 := by
            simp [RectangularMetric.nonHausdorffDist, hbubv]
          linarith
        · have hnvny : nv ≠ ny := fun h ↦ hvy (congrArg Sum.inr h)
          have hvy1 : RectangularMetric.nonHausdorffDist (Sum.inr nv) (Sum.inr ny) = 1 := by
            simp [RectangularMetric.nonHausdorffDist, hnvny]
          linarith
      · have hnxnu : nx ≠ nu := fun h ↦ hux (congrArg Sum.inr h.symm)
        have hxu1 : RectangularMetric.nonHausdorffDist (Sum.inr nx) (Sum.inr nu) = 1 := by
          simp [RectangularMetric.nonHausdorffDist, hnxnu]
        linarith
  exact h1.trans (le_mul_of_one_le_left
    (add_nonneg (add_nonneg (RectangularMetric.nonHausdorffDist_nonneg x u)
      (RectangularMetric.nonHausdorffDist_nonneg u v))
      (RectangularMetric.nonHausdorffDist_nonneg v y)) hs)

private lemma tendsto_one_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Counterexample showing Lemma 2.3(a) fails without eventual separation `x_n ≠ y_n`. -/
theorem exists_not_dist_div_le_liminf_without_eventually_ne :
    IsRectangularBMetric 1 RectangularMetric.nonHausdorffDist ∧
      ConvergesTo RectangularMetric.nonHausdorffDist Sum.inr (Sum.inl false) ∧
      ConvergesTo RectangularMetric.nonHausdorffDist Sum.inr (Sum.inl true) ∧
      (Sum.inl false : Bool ⊕ ℕ) ≠ Sum.inl true ∧
      (∀ n : ℕ, (Sum.inr n : Bool ⊕ ℕ) ≠ Sum.inl false) ∧
      (∀ n : ℕ, (Sum.inr n : Bool ⊕ ℕ) ≠ Sum.inl true) ∧
      liminf (fun n : ℕ ↦ RectangularMetric.nonHausdorffDist (Sum.inr n) (Sum.inr n)) atTop = 0 ∧
      liminf (fun n : ℕ ↦ RectangularMetric.nonHausdorffDist (Sum.inr n) (Sum.inr n)) atTop <
        RectangularMetric.nonHausdorffDist (Sum.inl false) (Sum.inl true) / 1 := by
  have hlim : liminf
      (fun n : ℕ ↦ RectangularMetric.nonHausdorffDist (Sum.inr n) (Sum.inr n)) atTop = 0 := by
    have h0 : (fun n : ℕ ↦ RectangularMetric.nonHausdorffDist (Sum.inr n) (Sum.inr n)) =
        fun _ ↦ (0 : ℝ) := by
      ext n; exact RectangularMetric.nonHausdorffDist_self _
    rw [h0]
    exact liminf_const 0
  refine ⟨isRectangularBMetric_nonHausdorffDist le_rfl,
    tendsto_one_div_nat_add_one, tendsto_one_div_nat_add_one,
    by simp, fun _ ↦ by simp, fun _ ↦ by simp, hlim, ?_⟩
  rw [hlim]
  norm_num [RectangularMetric.nonHausdorffDist]

/-- Stuttering non-Cauchy sequence on `Bool ⊕ ℕ`: `x_{3q+2} = inr q` and `inl false` otherwise. -/
def stutterNonCauchySeq (n : ℕ) : Bool ⊕ ℕ :=
  if n % 3 = 2 then Sum.inr (n / 3) else Sum.inl false

theorem tendsto_nonHausdorffDist_stutterNonCauchySeq_succ :
    Tendsto (fun n ↦ RectangularMetric.nonHausdorffDist
      (stutterNonCauchySeq n) (stutterNonCauchySeq (n + 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ RectangularMetric.nonHausdorffDist_nonneg _ _)
    (fun n ↦ show RectangularMetric.nonHausdorffDist
      (stutterNonCauchySeq n) (stutterNonCauchySeq (n + 1)) ≤ 1 / ((n / 3 : ℕ) + 1 : ℝ) by
      unfold stutterNonCauchySeq
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h
      · have h1 : (n + 1) % 3 = 1 := by omega
        simp only [h, h1, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte,
          RectangularMetric.nonHausdorffDist]
        positivity
      · have h1 : (n + 1) % 3 = 2 := by omega
        have hd : (n + 1) / 3 = n / 3 := by omega
        simp only [h, h1, hd, OfNat.one_ne_ofNat, ↓reduceIte, RectangularMetric.nonHausdorffDist]
        exact le_rfl
      · have h1 : (n + 1) % 3 = 0 := by omega
        simp only [h, h1, OfNat.zero_ne_ofNat, ↓reduceIte, RectangularMetric.nonHausdorffDist]
        exact le_rfl) ?_
  have hdiv : Tendsto (fun n : ℕ ↦ n / 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨3 * b, fun n hn ↦ by omega⟩
  exact tendsto_one_div_nat_add_one.comp hdiv

theorem tendsto_nonHausdorffDist_stutterNonCauchySeq_add_two :
    Tendsto (fun n ↦ RectangularMetric.nonHausdorffDist
      (stutterNonCauchySeq n) (stutterNonCauchySeq (n + 2))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ RectangularMetric.nonHausdorffDist_nonneg _ _)
    (fun n ↦ show RectangularMetric.nonHausdorffDist
      (stutterNonCauchySeq n) (stutterNonCauchySeq (n + 2)) ≤ 1 / ((n / 3 : ℕ) + 1 : ℝ) by
      unfold stutterNonCauchySeq
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h
      · have h2 : (n + 2) % 3 = 2 := by omega
        have hd : (n + 2) / 3 = n / 3 := by omega
        simp only [h, h2, hd, OfNat.zero_ne_ofNat, ↓reduceIte, RectangularMetric.nonHausdorffDist]
        exact le_rfl
      · have h2 : (n + 2) % 3 = 0 := by omega
        simp only [h, h2, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, ↓reduceIte,
          RectangularMetric.nonHausdorffDist]
        positivity
      · have h2 : (n + 2) % 3 = 1 := by omega
        simp only [h, h2, OfNat.one_ne_ofNat, ↓reduceIte, RectangularMetric.nonHausdorffDist]
        exact le_rfl) ?_
  have hdiv : Tendsto (fun n : ℕ ↦ n / 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨3 * b, fun n hn ↦ by omega⟩
  exact tendsto_one_div_nat_add_one.comp hdiv

theorem not_isCauchySeq_stutterNonCauchySeq :
    ¬ IsCauchySeq RectangularMetric.nonHausdorffDist stutterNonCauchySeq := by
  intro hc
  obtain ⟨N, hN⟩ := hc (1 / 2) (by norm_num)
  have hlt := hN (3 * N + 2) (by omega) (3 * (N + 1) + 2) (by omega)
  have h1 : stutterNonCauchySeq (3 * N + 2) = Sum.inr N := by
    unfold stutterNonCauchySeq
    have hm : (3 * N + 2) % 3 = 2 := by omega
    have hd : (3 * N + 2) / 3 = N := by omega
    simp [hm, hd]
  have h2 : stutterNonCauchySeq (3 * (N + 1) + 2) = Sum.inr (N + 1) := by
    unfold stutterNonCauchySeq
    have hm : (3 * (N + 1) + 2) % 3 = 2 := by omega
    have hd : (3 * (N + 1) + 2) / 3 = N + 1 := by omega
    simp [hm, hd]
  rw [h1, h2] at hlt
  simp [RectangularMetric.nonHausdorffDist] at hlt
  norm_num at hlt

theorem not_all_liminf_ge_stutterNonCauchySeq {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε)
    (m n : ℕ → ℕ) :
    ¬ (ε ≤ liminf (fun k ↦ RectangularMetric.nonHausdorffDist
          (stutterNonCauchySeq (m k)) (stutterNonCauchySeq (n k))) atTop ∧
      ε ≤ liminf (fun k ↦ RectangularMetric.nonHausdorffDist
          (stutterNonCauchySeq (n k)) (stutterNonCauchySeq (m k + 1))) atTop ∧
      ε ≤ liminf (fun k ↦ RectangularMetric.nonHausdorffDist
          (stutterNonCauchySeq (m k)) (stutterNonCauchySeq (n k + 1))) atTop ∧
      ε / s ≤ liminf (fun k ↦ RectangularMetric.nonHausdorffDist
          (stutterNonCauchySeq (m k + 1)) (stutterNonCauchySeq (n k + 1))) atTop) := by
  rintro ⟨h1, h2, h3, h4⟩
  have hev_pos : ∀ (f : ℕ → ℝ) (c : ℝ), 0 < c → (∀ k, 0 ≤ f k) →
      c ≤ liminf f atTop → ∀ᶠ k in atTop, 0 < f k := by
    intro f c hc hnn hli
    have hbd : IsBoundedUnder (· ≥ ·) atTop f :=
      ⟨0, eventually_map.mpr (Eventually.of_forall hnn)⟩
    have hlt : 0 < liminf f atTop := lt_of_lt_of_le hc hli
    exact eventually_lt_of_lt_liminf hlt hbd
  have e1 := hev_pos _ ε hε
    (fun _ ↦ RectangularMetric.nonHausdorffDist_nonneg _ _) h1
  have e2 := hev_pos _ ε hε
    (fun _ ↦ RectangularMetric.nonHausdorffDist_nonneg _ _) h2
  have e3 := hev_pos _ ε hε
    (fun _ ↦ RectangularMetric.nonHausdorffDist_nonneg _ _) h3
  have e4 := hev_pos _ (ε / s) (div_pos hε (by linarith))
    (fun _ ↦ RectangularMetric.nonHausdorffDist_nonneg _ _) h4
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (e1.and (e2.and (e3.and e4))).exists
  have h0_of : ∀ a b, a % 3 ≠ 2 → b % 3 ≠ 2 →
      RectangularMetric.nonHausdorffDist (stutterNonCauchySeq a) (stutterNonCauchySeq b) = 0 := by
    intro a b ha hb
    simp [stutterNonCauchySeq, ha, hb, RectangularMetric.nonHausdorffDist]
  by_cases hm : m k % 3 = 2 <;> by_cases hn : n k % 3 = 2
  · have hm1 : (m k + 1) % 3 ≠ 2 := by omega
    have hn1 : (n k + 1) % 3 ≠ 2 := by omega
    linarith [h0_of (m k + 1) (n k + 1) hm1 hn1]
  · have hm1 : (m k + 1) % 3 ≠ 2 := by omega
    linarith [h0_of (n k) (m k + 1) hn hm1]
  · have hn1 : (n k + 1) % 3 ≠ 2 := by omega
    linarith [h0_of (m k) (n k + 1) hm hn1]
  · linarith [h0_of (m k) (n k) hm hn]

/-! ### Asymptotic Distortion Bounds (Lemma 2.3) -/

private lemma eventually_ne_of_convergesTo_ne {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {u : ℕ → X} {x y : X}
    (hu : ConvergesTo d u x) (hxy : x ≠ y) : ∀ᶠ n in atTop, u n ≠ y := by
  have hpos : 0 < d y x := hd.pos_of_ne hxy.symm
  exact (hu.eventually (Iio_mem_nhds hpos)).mono fun n hn heq ↦ by
    rw [heq] at hn
    exact lt_irrefl _ hn

private lemma liminf_limsup_sandwich {f : ℕ → ℝ} {a b : ℝ}
    (hnn : ∀ n, 0 ≤ f n)
    (hlo : ∀ ε > 0, ∀ᶠ n in atTop, a - ε ≤ f n)
    (hhi : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ b + ε) :
    IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f ∧
      IsCoboundedUnder (· ≤ ·) atTop f ∧ IsCoboundedUnder (· ≥ ·) atTop f ∧
      a ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ b := by
  have hb_le : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨b + 1, eventually_map.mpr (hhi 1 zero_lt_one)⟩
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hnn)⟩
  have hcb_le : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_le atTop hnn
  have hcb_ge : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_eventually_le atTop (hhi 1 zero_lt_one)
  have hli : a ≤ liminf f atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : a - ε ≤ liminf f atTop := le_liminf_of_le hcb_ge (hlo ε hε)
    linarith
  have hls : limsup f atTop ≤ b := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact limsup_le_of_le hcb_le (hhi ε hε)
  exact ⟨hb_le, hb_ge, hcb_le, hcb_ge, hli, liminf_le_limsup hb_le hb_ge, hls⟩

/-- Two-sequence asymptotic distortion bound (repaired Lemma 2.3(a)). -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_convergesTo
    {X : Type*} {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x_seq y_seq : ℕ → X} {x y : X}
    (hx : ConvergesTo d x_seq x) (hy : ConvergesTo d y_seq y) (hxy : x ≠ y)
    (hxne : ∀ n, x_seq n ≠ x) (hyne : ∀ n, y_seq n ≠ y)
    (hsep : ∀ᶠ n in atTop, x_seq n ≠ y_seq n) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x_seq n) (y_seq n)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (x_seq n) (y_seq n)) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (x_seq n) (y_seq n)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (x_seq n) (y_seq n)) ∧
      d x y / s ≤ liminf (fun n ↦ d (x_seq n) (y_seq n)) atTop ∧
      liminf (fun n ↦ d (x_seq n) (y_seq n)) atTop ≤
        limsup (fun n ↦ d (x_seq n) (y_seq n)) atTop ∧
      limsup (fun n ↦ d (x_seq n) (y_seq n)) atTop ≤ s * d x y := by
  have hxny : ∀ᶠ n in atTop, x_seq n ≠ y := eventually_ne_of_convergesTo_ne hd hx hxy
  have hynx : ∀ᶠ n in atTop, y_seq n ≠ x := eventually_ne_of_convergesTo_ne hd hy hxy.symm
  refine liminf_limsup_sandwich (fun _ ↦ hd.nonneg _ _) (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · have hev1 := hx.eventually (Iio_mem_nhds (half_pos hε))
    have hev2 := hy.eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [hev1, hev2, hxny, hynx, hsep] with n hn1 hn2 h1 h2 h3
    have hrect := hd.rect (x := x) (y := y) (u := x_seq n) (v := y_seq n)
      (hxne n) h1 h2 (hyne n) h3
    rw [hd.symm x (x_seq n)] at hrect
    have hdiv : d x y / s ≤ d (x_seq n) x + d (x_seq n) (y_seq n) + d (y_seq n) y :=
      (div_le_iff₀' hd.pos).mpr hrect
    linarith
  · have hδ : 0 < ε / (2 * s) := div_pos hε (by linarith [hd.pos])
    have hev1 := hx.eventually (Iio_mem_nhds hδ)
    have hev2 := hy.eventually (Iio_mem_nhds hδ)
    filter_upwards [hev1, hev2, hxny, hynx, hsep] with n hn1 hn2 h1 h2 h3
    have hrect := hd.rect (x := x_seq n) (y := y_seq n) (u := x) (v := y)
      (hxne n).symm h2.symm h1.symm (hyne n).symm hxy
    rw [hd.symm y (y_seq n)] at hrect
    have hmul : s * (d (x_seq n) x + d (y_seq n) y) < ε := by
      have : d (x_seq n) x + d (y_seq n) y < ε / s := by
        have h2s : ε / (2 * s) + ε / (2 * s) = ε / s := by field_simp [hd.pos.ne']; ring
        linarith
      exact (lt_div_iff₀' hd.pos).mp this
    linarith

private lemma eventually_ne_of_injective {X : Type*} {u : ℕ → X}
    (hinj : Function.Injective u) (a : X) : ∀ᶠ n in atTop, u n ≠ a := by
  by_cases h : ∃ n₀, u n₀ = a
  · rcases h with ⟨n₀, hn₀⟩
    exact eventually_atTop.mpr ⟨n₀ + 1, fun n hn heq ↦ by
      have := hinj (heq.trans hn₀.symm); omega⟩
  · push Not at h
    exact Eventually.of_forall h

private lemma tendsto_dist_succ_of_isCauchySeq {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {u : ℕ → X} (hc : IsCauchySeq d u) :
    Tendsto (fun n ↦ d (u n) (u (n + 1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  exact hN n hn (n + 1) (by omega)

private lemma eventually_dist_bounds_of_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x_seq : ℕ → X} {x y : X}
    (hc : IsCauchySeq d x_seq) (hinj : Function.Injective x_seq)
    (hx : ConvergesTo d x_seq x) (hxy : x ≠ y) :
    (∀ ε > 0, ∀ᶠ n in atTop, d x y / s - ε ≤ d (x_seq n) y) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, d (x_seq n) y ≤ s * d x y + ε) := by
  have hx1 : ConvergesTo d (fun n ↦ x_seq (n + 1)) x := hx.shift 1
  have hstep : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 1))) atTop (𝓝 0) :=
    tendsto_dist_succ_of_isCauchySeq hd hc
  have hne_x := eventually_ne_of_injective hinj x
  have hne_y := eventually_ne_of_injective hinj y
  have hne_x1 : ∀ᶠ n in atTop, x_seq (n + 1) ≠ x :=
    (tendsto_add_atTop_nat 1).eventually hne_x
  have hne_y1 : ∀ᶠ n in atTop, x_seq (n + 1) ≠ y :=
    (tendsto_add_atTop_nat 1).eventually hne_y
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hev1 := hx1.eventually (Iio_mem_nhds (half_pos hε))
    have hev2 := hstep.eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [hev1, hev2, hne_x, hne_y, hne_x1, hne_y1] with n hn1 hn2 hx0 hy0 hx' hy'
    have hdistinct : x_seq (n + 1) ≠ x_seq n := fun h ↦ by have := hinj h; omega
    have hrect := hd.rect (x := x) (y := y) (u := x_seq (n + 1)) (v := x_seq n)
      hx' hy' hx0 hy0 hdistinct
    rw [hd.symm x (x_seq (n + 1)), hd.symm (x_seq (n + 1)) (x_seq n)] at hrect
    have hdiv : d x y / s ≤
        d (x_seq (n + 1)) x + d (x_seq n) (x_seq (n + 1)) + d (x_seq n) y :=
      (div_le_iff₀' hd.pos).mpr hrect
    linarith
  · have hδ : 0 < ε / (2 * s) := div_pos hε (by linarith [hd.pos])
    have hev1 := hx1.eventually (Iio_mem_nhds hδ)
    have hev2 := hstep.eventually (Iio_mem_nhds hδ)
    filter_upwards [hev1, hev2, hne_x, hne_y, hne_x1, hne_y1] with n hn1 hn2 hx0 hy0 hx' hy'
    have hdistinct : x_seq (n + 1) ≠ x := hx'
    have hrect := hd.rect (x := x_seq n) (y := y) (u := x_seq (n + 1)) (v := x)
      (fun h ↦ by have := hinj h; omega) hy' hx0.symm hxy hdistinct
    have hmul : s * (d (x_seq n) (x_seq (n + 1)) + d (x_seq (n + 1)) x) < ε := by
      have : d (x_seq n) (x_seq (n + 1)) + d (x_seq (n + 1)) x < ε / s := by
        have h2s : ε / (2 * s) + ε / (2 * s) = ε / s := by field_simp [hd.pos.ne']; ring
        linarith
      exact (lt_div_iff₀' hd.pos).mp this
    linarith

/-- One-sequence asymptotic distortion bound for injective Cauchy sequences (Lemma 2.3(b)). -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x_seq : ℕ → X} {x y : X}
    (hc : IsCauchySeq d x_seq) (hinj : Function.Injective x_seq)
    (hx : ConvergesTo d x_seq x) (hxy : x ≠ y) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x_seq n) y) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (x_seq n) y) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (x_seq n) y) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (x_seq n) y) ∧
      d x y / s ≤ liminf (fun n ↦ d (x_seq n) y) atTop ∧
      liminf (fun n ↦ d (x_seq n) y) atTop ≤ limsup (fun n ↦ d (x_seq n) y) atTop ∧
      limsup (fun n ↦ d (x_seq n) y) atTop ≤ s * d x y := by
  obtain ⟨hlo, hhi⟩ := eventually_dist_bounds_of_isCauchySeq_of_injective hd hc hinj hx hxy
  exact liminf_limsup_sandwich (fun _ ↦ hd.nonneg _ _) hlo hhi

/-- Subsequence convergence version of Lemma 2.3(b) for injective Cauchy sequences. -/
theorem IsRectangularBMetric.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x_seq : ℕ → X} {x y : X}
    (hc : IsCauchySeq d x_seq) (hinj : Function.Injective x_seq)
    (hx : ConvergesTo d x_seq x) (hxy : x ≠ y) :
    ∃ (L : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ d (x_seq (σ k)) y) atTop (𝓝 L) ∧
      d x y / s ≤ L ∧ L ≤ s * d x y := by
  obtain ⟨hlo, hhi⟩ := eventually_dist_bounds_of_isCauchySeq_of_injective hd hc hinj hx hxy
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hhi 1 zero_lt_one)
  let M : ℝ := s * d x y + 1
  let f : ℕ → ℝ := fun k ↦ d (x_seq (k + N)) y
  have hf_mem : ∀ k, f k ∈ Set.Icc 0 M := fun k ↦ ⟨hd.nonneg _ _, hN (k + N) (by omega)⟩
  obtain ⟨L, _, τ, hτ, htL⟩ := isCompact_Icc.tendsto_subseq hf_mem
  have hσ_mono : StrictMono (fun k ↦ τ k + N) := fun a b hab ↦ by
    dsimp only; have := hτ hab; omega
  have hσ_top : Tendsto (fun k ↦ τ k + N) atTop atTop := hσ_mono.tendsto_atTop
  refine ⟨L, fun k ↦ τ k + N, hσ_mono, htL, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := ge_of_tendsto htL (hσ_top.eventually (hlo ε hε))
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact le_of_tendsto htL (hσ_top.eventually (hhi ε hε))

/-! ### Non-Cauchy Subsequence Extraction (Lemma 2.4) -/

private lemma exists_minimal_pair_of_not_isCauchySeq {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x_seq : ℕ → X}
    (hstep1 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 1))) atTop (𝓝 0))
    (hstep2 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 2))) atTop (𝓝 0))
    (hnc : ¬ IsCauchySeq d x_seq) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ K : ℕ, ∃ p q : ℕ, K ≤ p ∧ p + 3 ≤ q ∧
        ε₀ ≤ d (x_seq p) (x_seq q) ∧ ∀ r, p ≤ r → r < q → d (x_seq p) (x_seq r) < ε₀ := by
  unfold IsCauchySeq at hnc
  push Not at hnc
  obtain ⟨ε₀, hε₀, hfail⟩ := hnc
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hstep1.eventually (Iio_mem_nhds hε₀))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hstep2.eventually (Iio_mem_nhds hε₀))
  refine ⟨ε₀, hε₀, fun K ↦ ?_⟩
  let B := max K (max N1 N2)
  obtain ⟨p, hp, q, hq, hpq⟩ := hfail B
  have hne : p ≠ q := fun h ↦ by subst h; linarith [hd.self (x_seq p)]
  have hex : ∃ a b, B ≤ a ∧ a < b ∧ ε₀ ≤ d (x_seq a) (x_seq b) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨p, q, hp, hlt, hpq⟩
    · exact ⟨q, p, hq, hgt, by rwa [hd.symm]⟩
  rcases hex with ⟨a, b, haB, hab, hab_ge⟩
  classical
  let P : ℕ → Prop := fun q ↦ a < q ∧ ε₀ ≤ d (x_seq a) (x_seq q)
  have hP : ∃ q, P q := ⟨b, hab, hab_ge⟩
  let q₀ := Nat.find hP
  have hq₀ : a < q₀ ∧ ε₀ ≤ d (x_seq a) (x_seq q₀) := Nat.find_spec hP
  have hmin : ∀ r, a ≤ r → r < q₀ → d (x_seq a) (x_seq r) < ε₀ := by
    intro r har hrq
    rcases eq_or_lt_of_le har with rfl | hlt
    · simpa [hd.self] using hε₀
    · by_contra! hge
      exact Nat.find_min hP hrq ⟨hlt, hge⟩
  have hgap : a + 3 ≤ q₀ := by
    by_contra! hlt
    have hcases : q₀ = a + 1 ∨ q₀ = a + 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1] at hq₀
      exact not_lt_of_ge hq₀.2
        (hN1 a (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) haB))
    · rw [h2] at hq₀
      exact not_lt_of_ge hq₀.2
        (hN2 a (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) haB))
  exact ⟨a, q₀, le_trans (le_max_left _ _) haB, hgap, hq₀.2, hmin⟩

/-- Subsequence convergence version of Kari–Rossafi Lemma 2.4. -/
theorem IsRectangularBMetric.exists_subseq_tendsto_of_not_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x_seq : ℕ → X} (hinj : Function.Injective x_seq)
    (hstep1 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 1))) atTop (𝓝 0))
    (hstep2 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 2))) atTop (𝓝 0))
    (hnc : ¬ IsCauchySeq d x_seq) :
    ∃ (ε : ℝ) (m n : ℕ → ℕ) (L₁ L₂ L₃ L₄ : ℝ),
      0 < ε ∧ StrictMono m ∧ StrictMono n ∧ (∀ k, 0 < m k ∧ m k + 3 ≤ n k) ∧
      Tendsto (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop (𝓝 L₁) ∧
      Tendsto (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop (𝓝 L₂) ∧
      Tendsto (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop (𝓝 L₃) ∧
      Tendsto (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop (𝓝 L₄) ∧
      (ε ≤ L₁ ∧ L₁ ≤ s * ε) ∧ (ε ≤ L₂ ∧ L₂ ≤ s * ε) ∧
      (ε ≤ L₃ ∧ L₃ ≤ s * ε) ∧ (ε / s ≤ L₄ ∧ L₄ ≤ s ^ 2 * ε) := by
  obtain ⟨ε₀, hε₀, hpair⟩ := exists_minimal_pair_of_not_isCauchySeq hd hstep1 hstep2 hnc
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hstep1.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hstep2.eventually (Iio_mem_nhds zero_lt_one))
  let N₀ := max 1 (max N1 N2)
  have hstep_rec : ∀ K : ℕ, ∃ pq : ℕ × ℕ,
      max N₀ K ≤ pq.1 ∧ pq.1 + 3 ≤ pq.2 ∧
      ε₀ ≤ d (x_seq pq.1) (x_seq pq.2) ∧
      ∀ r, pq.1 ≤ r → r < pq.2 → d (x_seq pq.1) (x_seq r) < ε₀ := fun K ↦ by
    obtain ⟨p, q, hp, hgap, hge, hmin⟩ := hpair (max N₀ K)
    exact ⟨(p, q), hp, hgap, hge, hmin⟩
  choose nextPair hnext using hstep_rec
  let seq : ℕ → ℕ × ℕ := Nat.rec (nextPair 0) (fun _ prev ↦ nextPair (prev.2 + 1))
  let m₀ : ℕ → ℕ := fun k ↦ (seq k).1
  let n₀ : ℕ → ℕ := fun k ↦ (seq k).2
  have hseq_spec : ∀ k, N₀ ≤ m₀ k ∧ m₀ k + 3 ≤ n₀ k ∧
      ε₀ ≤ d (x_seq (m₀ k)) (x_seq (n₀ k)) ∧
      (∀ r, m₀ k ≤ r → r < n₀ k → d (x_seq (m₀ k)) (x_seq r) < ε₀) := by
    intro k
    cases k with
    | zero =>
      have h := hnext 0
      exact ⟨le_trans (le_max_left _ _) h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    | succ k =>
      have h := hnext ((seq k).2 + 1)
      exact ⟨le_trans (le_max_left _ _) h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hsucc_lt : ∀ k, n₀ k < m₀ (k + 1) := fun k ↦ by
    have h := (hnext ((seq k).2 + 1)).1
    exact lt_of_lt_of_le (Nat.lt_succ_self (seq k).2) (le_trans (le_max_right _ _) h)
  have hm₀ : StrictMono m₀ := strictMono_nat_of_lt_succ fun k ↦
    lt_trans (by have := (hseq_spec k).2.1; omega) (hsucc_lt k)
  have hn₀ : StrictMono n₀ := strictMono_nat_of_lt_succ fun k ↦
    lt_trans (hsucc_lt k) (by have := (hseq_spec (k + 1)).2.1; omega)
  have hge_N1 : ∀ k i, m₀ k ≤ i → d (x_seq i) (x_seq (i + 1)) < 1 := fun k i hi ↦
    hN1 i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (hseq_spec k).1 hi))
  have hge_N2 : ∀ k i, m₀ k ≤ i → d (x_seq i) (x_seq (i + 2)) < 1 := fun k i hi ↦
    hN2 i (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (hseq_spec k).1 hi))
  have hbd1 : ∀ k, d (x_seq (m₀ k)) (x_seq (n₀ k)) ≤ s * (ε₀ + 2) := fun k ↦ by
    have hgap := (hseq_spec k).2.1
    have hrect := hd.rect (x := x_seq (m₀ k)) (y := x_seq (n₀ k))
      (u := x_seq (n₀ k - 2)) (v := x_seq (n₀ k - 1))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    have h1 : d (x_seq (m₀ k)) (x_seq (n₀ k - 2)) < ε₀ :=
      (hseq_spec k).2.2.2 (n₀ k - 2) (by omega) (by omega)
    have h2 : d (x_seq (n₀ k - 2)) (x_seq (n₀ k - 1)) < 1 := by
      simpa [show n₀ k - 2 + 1 = n₀ k - 1 by omega] using hge_N1 k (n₀ k - 2) (by omega)
    have h3 : d (x_seq (n₀ k - 1)) (x_seq (n₀ k)) < 1 := by
      simpa [show n₀ k - 1 + 1 = n₀ k by omega] using hge_N1 k (n₀ k - 1) (by omega)
    have hsum : d (x_seq (m₀ k)) (x_seq (n₀ k - 2)) +
        d (x_seq (n₀ k - 2)) (x_seq (n₀ k - 1)) +
        d (x_seq (n₀ k - 1)) (x_seq (n₀ k)) ≤ ε₀ + 2 := by linarith
    exact hrect.trans (mul_le_mul_of_nonneg_left hsum hd.s_nonneg)
  let M := s ^ 2 * (ε₀ + 4)
  have hM1 : ∀ k, d (x_seq (m₀ k)) (x_seq (n₀ k)) ≤ M := fun k ↦ by
    have h := hbd1 k
    have hs1 := hd.one_le
    have hs2 : s ≤ s ^ 2 := by nlinarith
    dsimp only [M]
    nlinarith [hε₀]
  have hM2 : ∀ k, d (x_seq (n₀ k)) (x_seq (m₀ k + 1)) ≤ M := fun k ↦ by
    have hgap := (hseq_spec k).2.1
    rw [hd.symm (x_seq (n₀ k)) (x_seq (m₀ k + 1))]
    have hrect := hd.rect (x := x_seq (m₀ k + 1)) (y := x_seq (n₀ k))
      (u := x_seq (m₀ k + 2)) (v := x_seq (m₀ k))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    have ha : d (x_seq (m₀ k + 1)) (x_seq (m₀ k + 2)) < 1 := hge_N1 k (m₀ k + 1) (by omega)
    have hb : d (x_seq (m₀ k + 2)) (x_seq (m₀ k)) < 1 := by
      rw [hd.symm]; exact hge_N2 k (m₀ k) le_rfl
    have hc := hbd1 k
    have hs1 := hd.one_le
    dsimp only [M]
    nlinarith [hd.s_nonneg, hε₀]
  have hM3 : ∀ k, d (x_seq (m₀ k)) (x_seq (n₀ k + 1)) ≤ M := fun k ↦ by
    have hgap := (hseq_spec k).2.1
    have hrect := hd.rect (x := x_seq (m₀ k)) (y := x_seq (n₀ k + 1))
      (u := x_seq (n₀ k)) (v := x_seq (n₀ k + 2))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    have ha := hbd1 k
    have hb : d (x_seq (n₀ k)) (x_seq (n₀ k + 2)) < 1 := hge_N2 k (n₀ k) (by omega)
    have hc : d (x_seq (n₀ k + 2)) (x_seq (n₀ k + 1)) < 1 := by
      rw [hd.symm]; exact hge_N1 k (n₀ k + 1) (by omega)
    have hs1 := hd.one_le
    dsimp only [M]
    nlinarith [hd.s_nonneg, hε₀]
  have hM4 : ∀ k, d (x_seq (m₀ k + 1)) (x_seq (n₀ k + 1)) ≤ M := fun k ↦ by
    have hgap := (hseq_spec k).2.1
    have hrect := hd.rect (x := x_seq (m₀ k + 1)) (y := x_seq (n₀ k + 1))
      (u := x_seq (m₀ k)) (v := x_seq (n₀ k))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    have ha : d (x_seq (m₀ k + 1)) (x_seq (m₀ k)) < 1 := by
      rw [hd.symm]; exact hge_N1 k (m₀ k) le_rfl
    have hb := hbd1 k
    have hc : d (x_seq (n₀ k)) (x_seq (n₀ k + 1)) < 1 := hge_N1 k (n₀ k) (by omega)
    have hs1 := hd.one_le
    dsimp only [M]
    nlinarith [hd.s_nonneg, hε₀]
  let Kset : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Set.Icc 0 M ×ˢ Set.Icc 0 M) ×ˢ (Set.Icc 0 M ×ˢ Set.Icc 0 M)
  have hKcomp : IsCompact Kset :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  let tuple : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun k ↦
    ((d (x_seq (m₀ k)) (x_seq (n₀ k)), d (x_seq (n₀ k)) (x_seq (m₀ k + 1))),
     (d (x_seq (m₀ k)) (x_seq (n₀ k + 1)), d (x_seq (m₀ k + 1)) (x_seq (n₀ k + 1))))
  have htuple_mem : ∀ k, tuple k ∈ Kset := fun k ↦
    ⟨⟨⟨hd.nonneg _ _, hM1 k⟩, ⟨hd.nonneg _ _, hM2 k⟩⟩,
     ⟨⟨hd.nonneg _ _, hM3 k⟩, ⟨hd.nonneg _ _, hM4 k⟩⟩⟩
  obtain ⟨⟨⟨L₁, L₂⟩, ⟨L₃, L₄⟩⟩, _, σ, hσ, htup⟩ := hKcomp.tendsto_subseq htuple_mem
  let m : ℕ → ℕ := fun k ↦ m₀ (σ k)
  let n : ℕ → ℕ := fun k ↦ n₀ (σ k)
  have hm : StrictMono m := hm₀.comp hσ
  have hn : StrictMono n := hn₀.comp hσ
  have hgap : ∀ k, 0 < m k ∧ m k + 3 ≤ n k := fun k ↦
    ⟨lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (hseq_spec (σ k)).1),
     (hseq_spec (σ k)).2.1⟩
  have ht1 : Tendsto (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop (𝓝 L₁) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp htup
  have ht2 : Tendsto (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop (𝓝 L₂) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp htup
  have ht3 : Tendsto (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop (𝓝 L₃) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htup
  have ht4 : Tendsto (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop (𝓝 L₄) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htup
  have hm_top : Tendsto m atTop atTop := hm.tendsto_atTop
  have hn_top : Tendsto n atTop atTop := hn.tendsto_atTop
  have hs1m : Tendsto (fun k ↦ d (x_seq (m k)) (x_seq (m k + 1))) atTop (𝓝 0) :=
    hstep1.comp hm_top
  have hs1m1 : Tendsto (fun k ↦ d (x_seq (m k + 1)) (x_seq (m k + 2))) atTop (𝓝 0) :=
    hstep1.comp ((tendsto_add_atTop_nat 1).comp hm_top)
  have hs2m : Tendsto (fun k ↦ d (x_seq (m k)) (x_seq (m k + 2))) atTop (𝓝 0) :=
    hstep2.comp hm_top
  have hs1n : Tendsto (fun k ↦ d (x_seq (n k)) (x_seq (n k + 1))) atTop (𝓝 0) :=
    hstep1.comp hn_top
  have hs1n1 : Tendsto (fun k ↦ d (x_seq (n k + 1)) (x_seq (n k + 2))) atTop (𝓝 0) :=
    hstep1.comp ((tendsto_add_atTop_nat 1).comp hn_top)
  have hs2n : Tendsto (fun k ↦ d (x_seq (n k)) (x_seq (n k + 2))) atTop (𝓝 0) :=
    hstep2.comp hn_top
  have hL1_ge : ε₀ ≤ L₁ :=
    ge_of_tendsto' ht1 fun k ↦ (hseq_spec (σ k)).2.2.1
  have h12 : L₁ ≤ s * L₂ := by
    refine le_of_tendsto_of_tendsto ht1
      (by simpa using ((hs2m.add hs1m1).add ht2).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    have hg := (hgap k).2
    have hrect := hd.rect (x := x_seq (m k)) (y := x_seq (n k))
      (u := x_seq (m k + 2)) (v := x_seq (m k + 1))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    rwa [hd.symm (x_seq (m k + 2)) (x_seq (m k + 1)),
      hd.symm (x_seq (m k + 1)) (x_seq (n k))] at hrect
  have h21 : L₂ ≤ s * L₁ := by
    refine le_of_tendsto_of_tendsto ht2
      (by simpa using ((hs1m1.add hs2m).add ht1).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    have hg := (hgap k).2
    dsimp only
    rw [hd.symm (x_seq (n k)) (x_seq (m k + 1))]
    have hrect := hd.rect (x := x_seq (m k + 1)) (y := x_seq (n k))
      (u := x_seq (m k + 2)) (v := x_seq (m k))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    rwa [hd.symm (x_seq (m k + 2)) (x_seq (m k))] at hrect
  have h13 : L₁ ≤ s * L₃ := by
    refine le_of_tendsto_of_tendsto ht1
      (by simpa using ((ht3.add hs1n1).add hs2n).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    have hg := (hgap k).2
    have hrect := hd.rect (x := x_seq (m k)) (y := x_seq (n k))
      (u := x_seq (n k + 1)) (v := x_seq (n k + 2))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    rwa [hd.symm (x_seq (n k + 2)) (x_seq (n k))] at hrect
  have h31 : L₃ ≤ s * L₁ := by
    refine le_of_tendsto_of_tendsto ht3
      (by simpa using ((ht1.add hs2n).add hs1n1).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    have hg := (hgap k).2
    have hrect := hd.rect (x := x_seq (m k)) (y := x_seq (n k + 1))
      (u := x_seq (n k)) (v := x_seq (n k + 2))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    rwa [hd.symm (x_seq (n k + 2)) (x_seq (n k + 1))] at hrect
  have h23 : L₂ ≤ s * L₃ := by
    refine le_of_tendsto_of_tendsto ht2
      (by simpa using ((hs1m.add ht3).add hs1n).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    have hg := (hgap k).2
    dsimp only
    rw [hd.symm (x_seq (n k)) (x_seq (m k + 1))]
    have hrect := hd.rect (x := x_seq (m k + 1)) (y := x_seq (n k))
      (u := x_seq (m k)) (v := x_seq (n k + 1))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    rwa [hd.symm (x_seq (m k + 1)) (x_seq (m k)),
      hd.symm (x_seq (n k + 1)) (x_seq (n k))] at hrect
  have h32 : L₃ ≤ s * L₂ := by
    refine le_of_tendsto_of_tendsto ht3
      (by simpa using ((hs1m.add ht2).add hs1n).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    have hg := (hgap k).2
    have hrect := hd.rect (x := x_seq (m k)) (y := x_seq (n k + 1))
      (u := x_seq (m k + 1)) (v := x_seq (n k))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    rwa [hd.symm (x_seq (m k + 1)) (x_seq (n k))] at hrect
  have h14 : L₁ ≤ s * L₄ := by
    refine le_of_tendsto_of_tendsto ht1
      (by simpa using ((hs1m.add ht4).add hs1n).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    have hg := (hgap k).2
    have hrect := hd.rect (x := x_seq (m k)) (y := x_seq (n k))
      (u := x_seq (m k + 1)) (v := x_seq (n k + 1))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    rwa [hd.symm (x_seq (n k + 1)) (x_seq (n k))] at hrect
  have h41 : L₄ ≤ s * L₁ := by
    refine le_of_tendsto_of_tendsto ht4
      (by simpa using ((hs1m.add ht1).add hs1n).const_mul s)
      (Eventually.of_forall fun k ↦ ?_)
    have hg := (hgap k).2
    have hrect := hd.rect (x := x_seq (m k + 1)) (y := x_seq (n k + 1))
      (u := x_seq (m k)) (v := x_seq (n k))
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega) (fun h ↦ by have := hinj h; omega)
      (fun h ↦ by have := hinj h; omega)
    rwa [hd.symm (x_seq (m k + 1)) (x_seq (m k))] at hrect
  let ε : ℝ := min L₁ (min L₂ L₃)
  have hL1_pos : 0 < L₁ := lt_of_lt_of_le hε₀ hL1_ge
  have hL2_pos : 0 < L₂ := by nlinarith [hd.pos]
  have hL3_pos : 0 < L₃ := by nlinarith [hd.pos]
  have hε_pos : 0 < ε := lt_min hL1_pos (lt_min hL2_pos hL3_pos)
  have hL1_le : L₁ ≤ s * ε := by
    rw [mul_min_of_nonneg _ _ hd.s_nonneg, mul_min_of_nonneg _ _ hd.s_nonneg]
    exact le_min (le_mul_of_one_le_left hL1_pos.le hd.one_le) (le_min h12 h13)
  have hL2_le : L₂ ≤ s * ε := by
    rw [mul_min_of_nonneg _ _ hd.s_nonneg, mul_min_of_nonneg _ _ hd.s_nonneg]
    exact le_min h21 (le_min (le_mul_of_one_le_left hL2_pos.le hd.one_le) h23)
  have hL3_le : L₃ ≤ s * ε := by
    rw [mul_min_of_nonneg _ _ hd.s_nonneg, mul_min_of_nonneg _ _ hd.s_nonneg]
    exact le_min h31 (le_min h32 (le_mul_of_one_le_left hL3_pos.le hd.one_le))
  have hL4_lo : ε / s ≤ L₄ :=
    (div_le_iff₀' hd.pos).mpr ((min_le_left L₁ (min L₂ L₃)).trans h14)
  have hL4_hi : L₄ ≤ s ^ 2 * ε := by
    calc L₄ ≤ s * L₁ := h41
      _ ≤ s * (s * ε) := mul_le_mul_of_nonneg_left hL1_le hd.s_nonneg
      _ = s ^ 2 * ε := by ring
  exact ⟨ε, m, n, L₁, L₂, L₃, L₄, hε_pos, hm, hn, hgap, ht1, ht2, ht3, ht4,
    ⟨min_le_left _ _, hL1_le⟩,
    ⟨(min_le_right _ _).trans (min_le_left _ _), hL2_le⟩,
    ⟨(min_le_right _ _).trans (min_le_right _ _), hL3_le⟩,
    ⟨hL4_lo, hL4_hi⟩⟩

/-- Liminf/limsup version of Kari–Rossafi Lemma 2.4. -/
theorem IsRectangularBMetric.exists_liminf_limsup_of_not_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x_seq : ℕ → X} (hinj : Function.Injective x_seq)
    (hstep1 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 1))) atTop (𝓝 0))
    (hstep2 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 2))) atTop (𝓝 0))
    (hnc : ¬ IsCauchySeq d x_seq) :
    ∃ (ε : ℝ) (m n : ℕ → ℕ),
      0 < ε ∧ StrictMono m ∧ StrictMono n ∧ (∀ k, 0 < m k ∧ m k + 3 ≤ n k) ∧
      (ε ≤ liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ∧
        liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ≤
          limsup (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ∧
        limsup (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ∧
        liminf (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ≤
          limsup (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ∧
        limsup (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ∧
        liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ≤
          limsup (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ∧
        limsup (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop ∧
        liminf (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop ≤
          limsup (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop ∧
        limsup (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop ≤ s ^ 2 * ε) := by
  rcases hd.exists_subseq_tendsto_of_not_isCauchySeq_of_injective hinj hstep1 hstep2 hnc with
    ⟨ε, m, n, L₁, L₂, L₃, L₄, hε, hm, hn, hgap, ht1, ht2, ht3, ht4, hL1, hL2, hL3, hL4⟩
  refine ⟨ε, m, n, hε, hm, hn, hgap, ?_, ?_, ?_, ?_⟩
  · rw [ht1.liminf_eq, ht1.limsup_eq]; exact ⟨hL1.1, le_rfl, hL1.2⟩
  · rw [ht2.liminf_eq, ht2.limsup_eq]; exact ⟨hL2.1, le_rfl, hL2.2⟩
  · rw [ht3.liminf_eq, ht3.limsup_eq]; exact ⟨hL3.1, le_rfl, hL3.2⟩
  · rw [ht4.liminf_eq, ht4.limsup_eq]; exact ⟨hL4.1, le_rfl, hL4.2⟩

end BRectangularMetric
