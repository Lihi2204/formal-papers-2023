module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, Arsalan
   Hojjat Ansari, "C-class functions and fixed points for weakly contractive mappings in
   rectangular b-metric spaces", arXiv:2305.11925, https://arxiv.org/abs/2305.11925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.Basic

import Mathlib.Tactic

/-!
# Rectangular $b$-Metric Spaces: Compatibility Theorems Delegating to `PaperLib`

This module preserves the public rectangular $b$-metric theorems of `Papers.arxiv_2305_11925`
without duplicating the upstream carriers or proofs in
`PaperLib.Topology.MetricSpace.RectangularBMetricSpace.Basic`:
- `isRectangularBMetric_iff_pairwise_ne`, `isRectangularBMetric_three_sqDist`,
  `isRectangularBMetric_dist`, `isBMetric_of_forall_ne_rect`, `isSeqUpperSemicontinuous_dist_iff`,
- `isRectangularBMetric_nonHausdorffDist`, `exists_not_dist_div_le_liminf_without_eventually_ne`,
  `tendsto_nonHausdorffDist_stutterNonCauchySeq_succ`,
  `tendsto_nonHausdorffDist_stutterNonCauchySeq_add_two`, `not_isCauchySeq_stutterNonCauchySeq`,
  `not_all_liminf_ge_stutterNonCauchySeq`,
- `IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_convergesTo`,
  `IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq_of_injective`,
  `IsRectangularBMetric.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective`,
  `IsRectangularBMetric.exists_subseq_tendsto_of_not_isCauchySeq_of_injective`, and
  `IsRectangularBMetric.exists_liminf_limsup_of_not_isCauchySeq_of_injective`.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2305_11925

namespace BRectangularMetric

/-- Characterization of `PaperLib.BRectangularMetric.IsRectangularBMetric` requiring `x ≠ y` in the
quadrilateral axiom. -/
theorem isRectangularBMetric_iff_pairwise_ne {X : Type*} {s : ℝ} {d : X → X → ℝ} :
    PaperLib.BRectangularMetric.IsRectangularBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y u v, x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          d x y ≤ s * (d x u + d u v + d v y) :=
  PaperLib.BRectangularMetric.isRectangularBMetric_iff_pairwise_ne

/-- Squared Euclidean distance on `ℝ` is a rectangular $b$-metric with `s = 3`. -/
theorem isRectangularBMetric_three_sqDist :
    PaperLib.BRectangularMetric.IsRectangularBMetric 3 BMetric.sqDist :=
  PaperLib.BRectangularMetric.isRectangularBMetric_three_sqDist

/-- Every metric space distance is a rectangular $b$-metric with `s = 1`. -/
theorem isRectangularBMetric_dist {X : Type*} [MetricSpace X] :
    PaperLib.BRectangularMetric.IsRectangularBMetric 1 (dist : X → X → ℝ) :=
  PaperLib.BRectangularMetric.isRectangularBMetric_dist

/-- Dropping endpoint exclusions `u, v ∉ {x, y}` collapses the quadrilateral inequality to a
$b$-metric. -/
theorem isBMetric_of_forall_ne_rect {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hs : 1 ≤ s) (hnn : ∀ x y, 0 ≤ d x y) (hzero : ∀ x y, d x y = 0 ↔ x = y)
    (hsymm : ∀ x y, d x y = d y x)
    (hrect : ∀ x y u v, u ≠ v → d x y ≤ s * (d x u + d u v + d v y)) :
    BMetric.IsBMetric s d :=
  PaperLib.BRectangularMetric.isBMetric_of_forall_ne_rect hs hnn hzero hsymm hrect

/-- Equivalence between `PaperLib.BRectangularMetric.IsSeqUpperSemicontinuous dist ϕ` and global
`UpperSemicontinuous ϕ` with nonnegativity on a metric space. -/
theorem isSeqUpperSemicontinuous_dist_iff {X : Type*} [MetricSpace X] {ϕ : X → ℝ} :
    PaperLib.BRectangularMetric.IsSeqUpperSemicontinuous (dist : X → X → ℝ) ϕ ↔
      (∀ x, 0 ≤ ϕ x) ∧ UpperSemicontinuous ϕ :=
  PaperLib.BRectangularMetric.isSeqUpperSemicontinuous_dist_iff

/-- `PaperLib.RectangularMetric.nonHausdorffDist` is a rectangular $b$-metric for every
`s ≥ 1`. -/
theorem isRectangularBMetric_nonHausdorffDist {s : ℝ} (hs : 1 ≤ s) :
    PaperLib.BRectangularMetric.IsRectangularBMetric s
      PaperLib.RectangularMetric.nonHausdorffDist :=
  PaperLib.BRectangularMetric.isRectangularBMetric_nonHausdorffDist hs

/-- Counterexample showing Lemma 2.3(a) fails without eventual separation `x_n ≠ y_n`. -/
theorem exists_not_dist_div_le_liminf_without_eventually_ne :
    PaperLib.BRectangularMetric.IsRectangularBMetric 1
        PaperLib.RectangularMetric.nonHausdorffDist ∧
      PaperLib.BRectangularMetric.ConvergesTo
        PaperLib.RectangularMetric.nonHausdorffDist Sum.inr (Sum.inl false) ∧
      PaperLib.BRectangularMetric.ConvergesTo
        PaperLib.RectangularMetric.nonHausdorffDist Sum.inr (Sum.inl true) ∧
      (Sum.inl false : Bool ⊕ ℕ) ≠ Sum.inl true ∧
      (∀ n : ℕ, (Sum.inr n : Bool ⊕ ℕ) ≠ Sum.inl false) ∧
      (∀ n : ℕ, (Sum.inr n : Bool ⊕ ℕ) ≠ Sum.inl true) ∧
      liminf
        (fun n : ℕ ↦ PaperLib.RectangularMetric.nonHausdorffDist (Sum.inr n) (Sum.inr n))
        atTop = 0 ∧
      liminf
        (fun n : ℕ ↦ PaperLib.RectangularMetric.nonHausdorffDist (Sum.inr n) (Sum.inr n))
        atTop < PaperLib.RectangularMetric.nonHausdorffDist (Sum.inl false) (Sum.inl true) / 1 :=
  PaperLib.BRectangularMetric.exists_not_dist_div_le_liminf_without_eventually_ne

/-- One-step displacements along `PaperLib.BRectangularMetric.stutterNonCauchySeq` converge to
`0`. -/
theorem tendsto_nonHausdorffDist_stutterNonCauchySeq_succ :
    Tendsto (fun n ↦ PaperLib.RectangularMetric.nonHausdorffDist
      (PaperLib.BRectangularMetric.stutterNonCauchySeq n)
      (PaperLib.BRectangularMetric.stutterNonCauchySeq (n + 1))) atTop (𝓝 0) :=
  PaperLib.BRectangularMetric.tendsto_nonHausdorffDist_stutterNonCauchySeq_succ

/-- Two-step displacements along `PaperLib.BRectangularMetric.stutterNonCauchySeq` converge to
`0`. -/
theorem tendsto_nonHausdorffDist_stutterNonCauchySeq_add_two :
    Tendsto (fun n ↦ PaperLib.RectangularMetric.nonHausdorffDist
      (PaperLib.BRectangularMetric.stutterNonCauchySeq n)
      (PaperLib.BRectangularMetric.stutterNonCauchySeq (n + 2))) atTop (𝓝 0) :=
  PaperLib.BRectangularMetric.tendsto_nonHausdorffDist_stutterNonCauchySeq_add_two

/-- `PaperLib.BRectangularMetric.stutterNonCauchySeq` is not Cauchy in
`(Bool ⊕ ℕ, PaperLib.RectangularMetric.nonHausdorffDist)`. -/
theorem not_isCauchySeq_stutterNonCauchySeq :
    ¬ PaperLib.BRectangularMetric.IsCauchySeq
      PaperLib.RectangularMetric.nonHausdorffDist
      PaperLib.BRectangularMetric.stutterNonCauchySeq :=
  PaperLib.BRectangularMetric.not_isCauchySeq_stutterNonCauchySeq

/-- Refutation of the four Kari–Rossafi `liminf` lower bounds along
`PaperLib.BRectangularMetric.stutterNonCauchySeq`. -/
theorem not_all_liminf_ge_stutterNonCauchySeq {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε)
    (m n : ℕ → ℕ) :
    ¬ (ε ≤ liminf (fun k ↦ PaperLib.RectangularMetric.nonHausdorffDist
          (PaperLib.BRectangularMetric.stutterNonCauchySeq (m k))
          (PaperLib.BRectangularMetric.stutterNonCauchySeq (n k))) atTop ∧
      ε ≤ liminf (fun k ↦ PaperLib.RectangularMetric.nonHausdorffDist
          (PaperLib.BRectangularMetric.stutterNonCauchySeq (n k))
          (PaperLib.BRectangularMetric.stutterNonCauchySeq (m k + 1))) atTop ∧
      ε ≤ liminf (fun k ↦ PaperLib.RectangularMetric.nonHausdorffDist
          (PaperLib.BRectangularMetric.stutterNonCauchySeq (m k))
          (PaperLib.BRectangularMetric.stutterNonCauchySeq (n k + 1))) atTop ∧
      ε / s ≤ liminf (fun k ↦ PaperLib.RectangularMetric.nonHausdorffDist
          (PaperLib.BRectangularMetric.stutterNonCauchySeq (m k + 1))
          (PaperLib.BRectangularMetric.stutterNonCauchySeq (n k + 1))) atTop) :=
  PaperLib.BRectangularMetric.not_all_liminf_ge_stutterNonCauchySeq hs hε m n

/-- Two-sequence asymptotic distortion bound (repaired Lemma 2.3(a)). -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_convergesTo
    {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : PaperLib.BRectangularMetric.IsRectangularBMetric s d)
    {x_seq y_seq : ℕ → X} {x y : X}
    (hx : PaperLib.BRectangularMetric.ConvergesTo d x_seq x)
    (hy : PaperLib.BRectangularMetric.ConvergesTo d y_seq y) (hxy : x ≠ y)
    (hxne : ∀ n, x_seq n ≠ x) (hyne : ∀ n, y_seq n ≠ y)
    (hsep : ∀ᶠ n in atTop, x_seq n ≠ y_seq n) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x_seq n) (y_seq n)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (x_seq n) (y_seq n)) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (x_seq n) (y_seq n)) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (x_seq n) (y_seq n)) ∧
      d x y / s ≤ liminf (fun n ↦ d (x_seq n) (y_seq n)) atTop ∧
      liminf (fun n ↦ d (x_seq n) (y_seq n)) atTop ≤
        limsup (fun n ↦ d (x_seq n) (y_seq n)) atTop ∧
      limsup (fun n ↦ d (x_seq n) (y_seq n)) atTop ≤ s * d x y :=
  let h := hd.dist_div_le_liminf_le_limsup_le_mul_of_convergesTo hx hy hxy hxne hyne hsep
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- One-sequence asymptotic distortion bound for injective Cauchy sequences (Lemma 2.3(b)). -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : PaperLib.BRectangularMetric.IsRectangularBMetric s d)
    {x_seq : ℕ → X} {x y : X}
    (hc : PaperLib.BRectangularMetric.IsCauchySeq d x_seq) (hinj : Function.Injective x_seq)
    (hx : PaperLib.BRectangularMetric.ConvergesTo d x_seq x) (hxy : x ≠ y) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x_seq n) y) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (x_seq n) y) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (x_seq n) y) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (x_seq n) y) ∧
      d x y / s ≤ liminf (fun n ↦ d (x_seq n) y) atTop ∧
      liminf (fun n ↦ d (x_seq n) y) atTop ≤ limsup (fun n ↦ d (x_seq n) y) atTop ∧
      limsup (fun n ↦ d (x_seq n) y) atTop ≤ s * d x y :=
  let h := hd.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq_of_injective hc hinj hx hxy
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Subsequence convergence version of Lemma 2.3(b) for injective Cauchy sequences. -/
theorem IsRectangularBMetric.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : PaperLib.BRectangularMetric.IsRectangularBMetric s d)
    {x_seq : ℕ → X} {x y : X}
    (hc : PaperLib.BRectangularMetric.IsCauchySeq d x_seq) (hinj : Function.Injective x_seq)
    (hx : PaperLib.BRectangularMetric.ConvergesTo d x_seq x) (hxy : x ≠ y) :
    ∃ (L : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ d (x_seq (σ k)) y) atTop (𝓝 L) ∧
      d x y / s ≤ L ∧ L ≤ s * d x y :=
  hd.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective hc hinj hx hxy

/-- Subsequence convergence version of Kari–Rossafi Lemma 2.4. -/
theorem IsRectangularBMetric.exists_subseq_tendsto_of_not_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : PaperLib.BRectangularMetric.IsRectangularBMetric s d)
    {x_seq : ℕ → X} (hinj : Function.Injective x_seq)
    (hstep1 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 1))) atTop (𝓝 0))
    (hstep2 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 2))) atTop (𝓝 0))
    (hnc : ¬ PaperLib.BRectangularMetric.IsCauchySeq d x_seq) :
    ∃ (ε : ℝ) (m n : ℕ → ℕ) (L₁ L₂ L₃ L₄ : ℝ),
      0 < ε ∧ StrictMono m ∧ StrictMono n ∧ (∀ k, 0 < m k ∧ m k + 3 ≤ n k) ∧
      Tendsto (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop (𝓝 L₁) ∧
      Tendsto (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop (𝓝 L₂) ∧
      Tendsto (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop (𝓝 L₃) ∧
      Tendsto (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop (𝓝 L₄) ∧
      (ε ≤ L₁ ∧ L₁ ≤ s * ε) ∧ (ε ≤ L₂ ∧ L₂ ≤ s * ε) ∧
      (ε ≤ L₃ ∧ L₃ ≤ s * ε) ∧ (ε / s ≤ L₄ ∧ L₄ ≤ s ^ 2 * ε) := by
  rcases hd.exists_subseq_tendsto_of_not_isCauchySeq_of_injective hinj hstep1 hstep2 hnc with
    ⟨ε, m, n, L₁, L₂, L₃, L₄, hε, hm, hn, hgap, ht1, ht2, ht3, ht4, hL1, hL2, hL3, hL4⟩
  exact ⟨ε, m, n, L₁, L₂, L₃, L₄, hε, hm, hn, fun k ↦ by have hk := hgap k; omega,
    ht1, ht2, ht3, ht4, hL1, hL2, hL3, hL4⟩

/-- Liminf/limsup version of Kari–Rossafi Lemma 2.4. -/
theorem IsRectangularBMetric.exists_liminf_limsup_of_not_isCauchySeq_of_injective
    {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : PaperLib.BRectangularMetric.IsRectangularBMetric s d)
    {x_seq : ℕ → X} (hinj : Function.Injective x_seq)
    (hstep1 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 1))) atTop (𝓝 0))
    (hstep2 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 2))) atTop (𝓝 0))
    (hnc : ¬ PaperLib.BRectangularMetric.IsCauchySeq d x_seq) :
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
  rcases hd.exists_liminf_limsup_of_not_isCauchySeq_of_injective hinj hstep1 hstep2 hnc with
    ⟨ε, m, n, hε, hm, hn, hgap, h1, h2, h3, h4⟩
  exact ⟨ε, m, n, hε, hm, hn, fun k ↦ by have hk := hgap k; omega, h1, h2, h3, h4⟩

end BRectangularMetric

end Papers.arxiv_2305_11925
