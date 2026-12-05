module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2301_10113.LatticeGeometry

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.PiLex
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Regular Lattice Sequences, Box-Approximation Geometry, Future Sets, and Cluster Geometry

Formalizes Assumptions 1 and 3 (`ass:geometry`, `ass:geometry2`), the Følner condition from
Appendix A (`lem:ergodictheorem`), translation-invariant total orders and future boxes `A_v^n`,
`A_v^{(m)}`, scaled Jordan-measurable lattice sets `D_n = c_n C ∩ ℤ^d`, and cluster boxes
`\tilde J_z^{n,k}` from Sections 3–4 of Mads Stehr and Anders Rønn-Nielsen, *Extremes of regularly
varying stochastic volatility fields* (`arXiv:2301.10113v1`).

## Main declarations
* **Regular lattice sequences & Assumption 1**: `IsRegularLatticeSeq`, `IsBoxApproxGeometry`,
  `IsBoxApproxGeometry.tendsto_card_symmDiff_single_div`.
* **Total orders & future sets**: `IsTranslationInvariantLinearOrder`, `lexLt`, `lexLinearOrder`,
  `isTranslationInvariantLinearOrder_lexLinearOrder`, `futureBox`, `futureLocalBox`.
* **Scaled lattice sets**: `scaledLatticeSet`, `scaledLatticeFinset`,
  `tendsto_card_scaledLatticeFinset_div`, `tendsto_boxApproxDiff_scaledLatticeFinset`,
  `isBoxApproxGeometry_scaledLatticeFinset`, `exists_shift_isBoxApproxGeometry_scaledLatticeFinset`.
* **Cluster boxes & Assumption 3**: `clusterSideLength`, `clusterBox`, `clusterOuterBoxes`,
  `clusterInnerBoxes`, `IsClusterBoxGeometry`, `IsClusterBoxGeometryLiteral`.

## Source correspondence & errata
Corresponds to `StehrRonnNielsenStochasticVol.tex` Sections 3–4 and Appendix A.
Three source discrepancies are addressed: (1) Section 4 (`D_n = c_n C \cap \mathbb{Z}^d`) requires
coordinatewise monotonicity of `c_n` and a shift `N` for `IsRegularLatticeSeq`; (2) Appendix A's
proof of `D_n ∆ (D_n + e_l) ⊆ E_n` fails when `D_n = D_n^- = D_n^+`, so the Følner limit is
proved directly via box faces; (3) Section 4 swaps `limsup`/`liminf`,
so both `IsClusterBoxGeometry` (repaired) and `IsClusterBoxGeometryLiteral` are formalized.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Topology symmDiff

namespace Papers.arxiv_2301_10113

/-! ### 1. Regular Lattice Sequences, Assumption 1 (`ass:geometry`), and Følner Property -/

section RegularGeometry

variable {d : ℕ}

private lemma card_pi_Icc_eq' {a b : Fin d → ℤ} {c : Fin d → ℕ}
    (h : ∀ i, b i + 1 - a i = (c i : ℤ)) : (Finset.Icc a b).card = ∏ i : Fin d, c i := by
  rw [Pi.card_Icc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [Int.card_Icc, h i, Int.toNat_natCast]
/-- A sequence `(D_n)` in `ℤ^d` is regular and exhausts `ℤ^d` (`D_n → ℤ^d`) if there exist
an increasing sequence of boxes `D_n' = ∏_l [a_{n,l}, b_{n,l}] ∩ ℤ^d` and `0 < c` such that
`D_n ⊆ D_n'`, `|D_n'| ≤ c |D_n|` uniformly in `n`, and `⋃_n D_n' = ℤ^d`. -/
def IsRegularLatticeSeq (D : ℕ → Finset (Fin d → ℤ)) : Prop :=
  ∃ (a b : ℕ → Fin d → ℤ) (c : ℝ), 0 < c ∧ (∀ n, a n ≤ b n) ∧
    Monotone (fun n ↦ Finset.Icc (a n) (b n)) ∧ (∀ n, D n ⊆ Finset.Icc (a n) (b n)) ∧
    (∀ n, ((Finset.Icc (a n) (b n)).card : ℝ) ≤ c * (D n).card) ∧
    (⋃ n, (Finset.Icc (a n) (b n) : Set (Fin d → ℤ))) = Set.univ
/-- Definitional unfolding of `IsRegularLatticeSeq`. -/
lemma isRegularLatticeSeq_def (D : ℕ → Finset (Fin d → ℤ)) : IsRegularLatticeSeq D =
    ∃ (a b : ℕ → Fin d → ℤ) (c : ℝ), 0 < c ∧ (∀ n, a n ≤ b n) ∧
      Monotone (fun n ↦ Finset.Icc (a n) (b n)) ∧ (∀ n, D n ⊆ Finset.Icc (a n) (b n)) ∧
      (∀ n, ((Finset.Icc (a n) (b n)).card : ℝ) ≤ c * (D n).card) ∧
      (⋃ n, (Finset.Icc (a n) (b n) : Set (Fin d → ℤ))) = Set.univ := by rfl
@[simp, grind =]
lemma isRegularLatticeSeq_iff {D : ℕ → Finset (Fin d → ℤ)} : IsRegularLatticeSeq D ↔
    ∃ (a b : ℕ → Fin d → ℤ) (c : ℝ), 0 < c ∧ (∀ n, a n ≤ b n) ∧
      Monotone (fun n ↦ Finset.Icc (a n) (b n)) ∧ (∀ n, D n ⊆ Finset.Icc (a n) (b n)) ∧
      (∀ n, ((Finset.Icc (a n) (b n)).card : ℝ) ≤ c * (D n).card) ∧
      (⋃ n, (Finset.Icc (a n) (b n) : Set (Fin d → ℤ))) = Set.univ := by rfl
/-- For `0 < d`, a regular lattice sequence exhausting `ℤ^d` has `|D_n| → ∞`. -/
theorem IsRegularLatticeSeq.tendsto_card_atTop [NeZero d] {D : ℕ → Finset (Fin d → ℤ)}
    (hD : IsRegularLatticeSeq D) : Tendsto (fun n ↦ ((D n).card : ℝ)) atTop atTop := by
  rcases hD with ⟨a, b, c, hc_pos, -, hmono, -, hbound, huniv⟩
  rw [tendsto_atTop_atTop]; intro M; obtain ⟨m, hm⟩ := exists_nat_ge (M * c)
  let S : Finset (Fin d → ℤ) := Finset.Icc 0 fun _ ↦ (m : ℤ)
  have hScard : S.card = (m + 1) ^ d := by
    rw [card_pi_Icc_eq' (c := fun _ ↦ m + 1) fun _ ↦ by simp, Finset.prod_const, Finset.card_fin]
  have hcov (z : Fin d → ℤ) : ∃ n, z ∈ Finset.Icc (a n) (b n) := by
    have hmem : z ∈ ⋃ n, (Finset.Icc (a n) (b n) : Set (Fin d → ℤ)) := huniv ▸ Set.mem_univ z
    simpa using hmem
  choose idx hidx using hcov; refine ⟨S.sup idx, fun n hn ↦ ?_⟩
  have hcard_ge : (m + 1 : ℝ) ≤ (Finset.Icc (a n) (b n)).card := by
    exact_mod_cast ((Nat.le_self_pow (NeZero.ne d) (m + 1)).trans_eq hScard.symm).trans
      (Finset.card_le_card fun z hz ↦ hmono ((Finset.le_sup hz).trans hn) (hidx z))
  exact le_of_mul_le_mul_left (by linarith [hbound n, hcard_ge, hm]) hc_pos
/-- Assumption 1: `(D_n)` is a regular lattice sequence exhausting `ℤ^d`
equipped with scaling vectors `t_n → ∞` (`t_{n,l} > 0`) and shift vectors `0 < x_{n,l} ≤ t_{n,l}`
such that `t_n* = o(|D_n|)` and `(|D_n^+| - |D_n^-|) / |D_n| → 0`. -/
def IsBoxApproxGeometry (D : ℕ → Finset (Fin d → ℤ)) (t : ℕ → Fin d → ℕ)
    (x : ℕ → Fin d → ℝ) : Prop :=
  IsRegularLatticeSeq D ∧ (∀ n l, 0 < t n l) ∧ (∀ n l, 0 < x n l ∧ x n l ≤ (t n l : ℝ)) ∧
  TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)) ∧
  Tendsto (fun n ↦ (coordProdNat (t n) : ℝ) / ((D n).card : ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ (((outerApprox (t n) (x n) (D n)).card : ℝ) -
    ((innerApprox (t n) (x n) (D n)).card : ℝ)) / ((D n).card : ℝ)) atTop (𝓝 0)
/-- Definitional unfolding of `IsBoxApproxGeometry`. -/
lemma isBoxApproxGeometry_def (D : ℕ → Finset (Fin d → ℤ)) (t : ℕ → Fin d → ℕ)
    (x : ℕ → Fin d → ℝ) : IsBoxApproxGeometry D t x =
      (IsRegularLatticeSeq D ∧ (∀ n l, 0 < t n l) ∧
       (∀ n l, 0 < x n l ∧ x n l ≤ (t n l : ℝ)) ∧ TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)) ∧
       Tendsto (fun n ↦ (coordProdNat (t n) : ℝ) / ((D n).card : ℝ)) atTop (𝓝 0) ∧
       Tendsto (fun n ↦ (((outerApprox (t n) (x n) (D n)).card : ℝ) -
         ((innerApprox (t n) (x n) (D n)).card : ℝ)) / ((D n).card : ℝ)) atTop (𝓝 0)) := by rfl
@[simp, grind =]
lemma isBoxApproxGeometry_iff {D : ℕ → Finset (Fin d → ℤ)} {t : ℕ → Fin d → ℕ}
    {x : ℕ → Fin d → ℝ} : IsBoxApproxGeometry D t x ↔
      IsRegularLatticeSeq D ∧ (∀ n l, 0 < t n l) ∧ (∀ n l, 0 < x n l ∧ x n l ≤ (t n l : ℝ)) ∧
      TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)) ∧
      Tendsto (fun n ↦ (coordProdNat (t n) : ℝ) / ((D n).card : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (((outerApprox (t n) (x n) (D n)).card : ℝ) -
        ((innerApprox (t n) (x n) (D n)).card : ℝ)) / ((D n).card : ℝ)) atTop (𝓝 0) := by rfl
/-- Under `IsBoxApproxGeometry`, `|D_n| → ∞` when `0 < d`. -/
lemma IsBoxApproxGeometry.tendsto_card_atTop [NeZero d] {D : ℕ → Finset (Fin d → ℤ)}
    {t : ℕ → Fin d → ℕ} {x : ℕ → Fin d → ℝ} (h : IsBoxApproxGeometry D t x) :
    Tendsto (fun n ↦ ((D n).card : ℝ)) atTop atTop := h.1.tendsto_card_atTop
/-- Under `IsBoxApproxGeometry`, `|D_n^-| / |D_n| → 1`. -/
theorem IsBoxApproxGeometry.tendsto_card_innerApprox_div [NeZero d]
    {D : ℕ → Finset (Fin d → ℤ)} {t : ℕ → Fin d → ℕ} {x : ℕ → Fin d → ℝ}
    (h : IsBoxApproxGeometry D t x) :
    Tendsto (fun n ↦ ((innerApprox (t n) (x n) (D n)).card : ℝ) / ((D n).card : ℝ))
      atTop (𝓝 1) := by
  have hev := h.tendsto_card_atTop.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h.2.2.2.2.2) tendsto_const_nhds
    (hev.mono fun n hn ↦ ?_) (hev.mono fun n hn ↦ (div_le_one hn).mpr
      (Nat.cast_le.mpr (Finset.card_le_card (innerApprox_subset (t n) (x n) (D n)))))
  have hD_le : ((D n).card : ℝ) ≤ ((outerApprox (t n) (x n) (D n)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (subset_outerApprox (h.2.1 n) (x n) (D n)))
  rw [one_sub_div hn.ne']; exact div_le_div_of_nonneg_right (by linarith) hn.le
/-- Under `IsBoxApproxGeometry`, `|D_n^+| / |D_n| → 1`. -/
theorem IsBoxApproxGeometry.tendsto_card_outerApprox_div [NeZero d]
    {D : ℕ → Finset (Fin d → ℤ)} {t : ℕ → Fin d → ℕ} {x : ℕ → Fin d → ℝ}
    (h : IsBoxApproxGeometry D t x) :
    Tendsto (fun n ↦ ((outerApprox (t n) (x n) (D n)).card : ℝ) / ((D n).card : ℝ))
      atTop (𝓝 1) := by
  simpa using (h.tendsto_card_innerApprox_div.add h.2.2.2.2.2).congr fun n ↦ by ring
/-- Under `IsBoxApproxGeometry`, `|P_n| / (|D_n| / t_n*) → 1`. -/
theorem IsBoxApproxGeometry.tendsto_card_innerBoxIndices_div [NeZero d]
    {D : ℕ → Finset (Fin d → ℤ)} {t : ℕ → Fin d → ℕ} {x : ℕ → Fin d → ℝ}
    (h : IsBoxApproxGeometry D t x) :
    Tendsto (fun n ↦ ((innerBoxIndices (t n) (x n) (D n)).card : ℝ) /
      (((D n).card : ℝ) / (coordProdNat (t n) : ℝ))) atTop (𝓝 1) :=
  h.tendsto_card_innerApprox_div.congr fun n ↦ by
    rw [card_innerApprox, Nat.cast_mul, div_div_eq_mul_div]
/-- Under `IsBoxApproxGeometry`, `|Q_n| / (|D_n| / t_n*) → 1`. -/
theorem IsBoxApproxGeometry.tendsto_card_outerBoxIndices_div [NeZero d]
    {D : ℕ → Finset (Fin d → ℤ)} {t : ℕ → Fin d → ℕ} {x : ℕ → Fin d → ℝ}
    (h : IsBoxApproxGeometry D t x) :
    Tendsto (fun n ↦ ((outerBoxIndices (t n) (x n) (D n)).card : ℝ) /
      (((D n).card : ℝ) / (coordProdNat (t n) : ℝ))) atTop (𝓝 1) :=
  h.tendsto_card_outerApprox_div.congr fun n ↦ by
    rw [card_outerApprox, Nat.cast_mul, div_div_eq_mul_div]
/-- Under `IsBoxApproxGeometry`, `|Q_n| / |P_n| → 1`. -/
theorem IsBoxApproxGeometry.tendsto_card_outerBoxIndices_div_inner [NeZero d]
    {D : ℕ → Finset (Fin d → ℤ)} {t : ℕ → Fin d → ℕ} {x : ℕ → Fin d → ℝ}
    (h : IsBoxApproxGeometry D t x) :
    Tendsto (fun n ↦ ((outerBoxIndices (t n) (x n) (D n)).card : ℝ) /
      ((innerBoxIndices (t n) (x n) (D n)).card : ℝ)) atTop (𝓝 1) := by
  have hdiv := h.tendsto_card_outerBoxIndices_div.div h.tendsto_card_innerBoxIndices_div one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [h.tendsto_card_atTop.eventually_gt_atTop 0] with n hn
  dsimp [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (div_pos hn (Nat.cast_pos.mpr (coordProdNat_pos (h.2.1 n)))).ne']
/-- Under `IsBoxApproxGeometry`, `|P_n| → ∞` when `0 < d`. -/
theorem IsBoxApproxGeometry.tendsto_card_innerBoxIndices_atTop [NeZero d]
    {D : ℕ → Finset (Fin d → ℤ)} {t : ℕ → Fin d → ℕ} {x : ℕ → Fin d → ℝ}
    (h : IsBoxApproxGeometry D t x) :
    Tendsto (fun n ↦ ((innerBoxIndices (t n) (x n) (D n)).card : ℝ)) atTop atTop := by
  have hev := h.tendsto_card_atTop.eventually_gt_atTop 0
  have hinv_top : Tendsto (fun n ↦ ((D n).card : ℝ) / (coordProdNat (t n) : ℝ)) atTop atTop :=
    (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h.2.2.2.2.1
        (hev.mono fun n hn ↦ div_pos (Nat.cast_pos.mpr (coordProdNat_pos (h.2.1 n))) hn))).congr
      fun n ↦ inv_div _ _
  exact (Tendsto.pos_mul_atTop zero_lt_one h.tendsto_card_innerBoxIndices_div hinv_top).congr'
    (hev.mono fun n hn ↦
      div_mul_cancel₀ _ (div_pos hn (Nat.cast_pos.mpr (coordProdNat_pos (h.2.1 n)))).ne')

private lemma card_gridBox_symmDiff_single_le {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    (x : Fin d → ℝ) (z : Fin d → ℤ) (l₀ : Fin d) :
    ((gridBox t x z ∆ (gridBox t x z).image (· + Pi.single l₀ 1)).card : ℝ) ≤
      2 * ((coordProdNat t : ℝ) / (t l₀ : ℝ)) := by
  let a : Fin d → ℤ := fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l
  let b : Fin d → ℤ := fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1
  let e₀ : Fin d → ℤ := Pi.single l₀ 1
  have hIcc (u : Fin d → ℤ) : u ∈ gridBox t x z ↔ ∀ l, a l ≤ u l ∧ u l ≤ b l := mem_gridBox_iff_int
  have hface (val : ℤ) :
      ((gridBox t x z).filter (· l₀ = val)).card ≤ ∏ l ∈ Finset.univ.erase l₀, t l := by
    have hsub : (gridBox t x z).filter (· l₀ = val) ⊆
        Finset.Icc (Function.update a l₀ val) (Function.update b l₀ val) := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huJ, hul⟩
      have hu' := (hIcc u).mp huJ; rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
      refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩ <;> by_cases hl : l = l₀
      · subst hl; rw [Function.update_self, hul]
      · rw [Function.update_of_ne hl]; exact (hu' l).1
      · subst hl; rw [Function.update_self, hul]
      · rw [Function.update_of_ne hl]; exact (hu' l).2
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Pi.card_Icc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀),
      show (Finset.Icc (Function.update a l₀ val l₀) (Function.update b l₀ val l₀)).card = 1 by
        rw [Function.update_self, Function.update_self, Int.card_Icc]; ring_nf; decide, one_mul]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hne := (Finset.mem_erase.mp hl).1
    rw [Function.update_of_ne hne, Function.update_of_ne hne, Int.card_Icc,
      show b l + 1 - a l = (t l : ℤ) by dsimp [a, b]; ring, Int.toNat_natCast]
  have hleft : gridBox t x z \ (gridBox t x z).image (· + e₀) ⊆
      (gridBox t x z).filter (· l₀ = a l₀) := fun u hu ↦ by
    rcases Finset.mem_sdiff.mp hu with ⟨huJ, huI⟩
    refine Finset.mem_filter.mpr ⟨huJ, ?_⟩; by_contra hne; apply huI
    refine Finset.mem_image.mpr ⟨u - e₀, (hIcc _).mpr fun l ↦ ?_, sub_add_cancel u e₀⟩
    have hu' := (hIcc u).mp huJ l; by_cases hl : l = l₀
    · subst hl; simp only [Pi.sub_apply, e₀, Pi.single_eq_same]; omega
    · simp only [Pi.sub_apply, e₀, Pi.single_eq_of_ne hl, sub_zero]; exact hu'
  have hright : (gridBox t x z).image (· + e₀) \ gridBox t x z ⊆
      ((gridBox t x z).filter (· l₀ = b l₀)).image (· + e₀) := fun v hv ↦ by
    rcases Finset.mem_sdiff.mp hv with ⟨hvI, hvJ⟩
    rcases Finset.mem_image.mp hvI with ⟨u, huJ, rfl⟩
    refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huJ, ?_⟩, rfl⟩
    by_contra hne; apply hvJ; refine (hIcc _).mpr fun l ↦ ?_
    have hu' := (hIcc u).mp huJ l; by_cases hl : l = l₀
    · subst hl; simp only [Pi.add_apply, e₀, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, e₀, Pi.single_eq_of_ne hl, add_zero]; exact hu'
  have hcard_le : (gridBox t x z ∆ (gridBox t x z).image (· + e₀)).card ≤
      2 * ∏ l ∈ Finset.univ.erase l₀, t l := by
    rw [Finset.symmDiff_def]
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (Finset.card_le_card hleft)
      (Finset.card_le_card hright)).trans ?_)
    linarith [Finset.card_image_le (s := (gridBox t x z).filter (· l₀ = b l₀)) (f := (· + e₀)),
      hface (a l₀), hface (b l₀)]
  have hprod_eq : ((∏ l ∈ Finset.univ.erase l₀, t l : ℕ) : ℝ) =
      (coordProdNat t : ℝ) / (t l₀ : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (ht l₀).ne'), coordProdNat_def,
      ← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ l₀)]; push_cast; ring
  calc ((gridBox t x z ∆ (gridBox t x z).image (· + e₀)).card : ℝ)
      ≤ ((2 * ∏ l ∈ Finset.univ.erase l₀, t l : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = 2 * ((∏ l ∈ Finset.univ.erase l₀, t l : ℕ) : ℝ) := by push_cast; rfl
    _ = 2 * ((coordProdNat t : ℝ) / (t l₀ : ℝ)) := by rw [hprod_eq]
/-- Under `IsBoxApproxGeometry`, `(D_n)` satisfies the discrete Følner condition
`|D_n ∆ (D_n + e_l)| / |D_n| → 0` for every coordinate unit vector `e_l` (Appendix A, eq.
`\label{eq:krengelgeometricassumption}`). -/
theorem IsBoxApproxGeometry.tendsto_card_symmDiff_single_div [NeZero d]
    {D : ℕ → Finset (Fin d → ℤ)} {t : ℕ → Fin d → ℕ} {x : ℕ → Fin d → ℝ}
    (h : IsBoxApproxGeometry D t x) (l₀ : Fin d) :
    Tendsto (fun n ↦ ((D n ∆ (D n).image (· + Pi.single l₀ 1)).card : ℝ) /
      ((D n).card : ℝ)) atTop (𝓝 0) := by
  have hbound (n : ℕ) : ((D n ∆ (D n).image (· + Pi.single l₀ 1)).card : ℝ) ≤
      2 * (((outerApprox (t n) (x n) (D n)).card : ℝ) -
        ((innerApprox (t n) (x n) (D n)).card : ℝ)) +
      2 * ((innerBoxIndices (t n) (x n) (D n)).card : ℝ) *
        ((coordProdNat (t n) : ℝ) / (t n l₀ : ℝ)) := by
    let e₀ : Fin d → ℤ := Pi.single l₀ 1; let D' := (D n).image (· + e₀)
    let Dm := innerApprox (t n) (x n) (D n); let Dm' := Dm.image (· + e₀)
    have htri : ((D n ∆ D').card : ℝ) ≤
        ((D n ∆ Dm).card : ℝ) + ((Dm ∆ Dm').card : ℝ) + ((Dm' ∆ D').card : ℝ) := by
      have hsub : D n ∆ D' ⊆ (D n ∆ Dm) ∪ ((Dm ∆ Dm') ∪ (Dm' ∆ D')) := fun u hu ↦ by
        simp only [Finset.mem_union, Finset.mem_symmDiff] at hu ⊢; tauto
      have hcard : (D n ∆ D').card ≤ (D n ∆ Dm).card + (Dm ∆ Dm').card + (Dm' ∆ D').card := by
        linarith [Finset.card_le_card hsub, Finset.card_union_le (Dm ∆ Dm') (Dm' ∆ D'),
          Finset.card_union_le (D n ∆ Dm) ((Dm ∆ Dm') ∪ (Dm' ∆ D'))]
      exact_mod_cast hcard
    have h1 : (D n ∆ Dm).card ≤ (outerApprox (t n) (x n) (D n)).card - Dm.card := by
      rw [← Finset.card_sdiff_of_subset (innerApprox_subset_outerApprox (t n) (x n) (D n))]
      exact Finset.card_le_card fun u hu ↦ by
        rcases Finset.mem_symmDiff.mp hu with ⟨huD, huDm⟩ | ⟨huDm, huD⟩
        · exact Finset.mem_sdiff.mpr ⟨subset_outerApprox (h.2.1 n) (x n) (D n) huD, huDm⟩
        · exact absurd (innerApprox_subset (t n) (x n) (D n) huDm) huD
    have h3 : ((Dm' ∆ D').card : ℝ) = ((D n ∆ Dm).card : ℝ) := by
      exact_mod_cast (by
        rw [symmDiff_comm Dm' D', ← Finset.image_symmDiff (D n) Dm (add_left_injective e₀),
          Finset.card_image_of_injective _ (add_left_injective e₀)] :
        (Dm' ∆ D').card = (D n ∆ Dm).card)
    have h2 : ((Dm ∆ Dm').card : ℝ) ≤ 2 * ((innerBoxIndices (t n) (x n) (D n)).card : ℝ) *
        ((coordProdNat (t n) : ℝ) / (t n l₀ : ℝ)) := by
      have hbi : Dm ∆ Dm' ⊆ (innerBoxIndices (t n) (x n) (D n)).biUnion
          (fun z ↦ gridBox (t n) (x n) z ∆ (gridBox (t n) (x n) z).image (· + e₀)) := by
        intro u hu; rw [Finset.mem_biUnion]
        rcases Finset.mem_symmDiff.mp hu with ⟨huDm, huDm'⟩ | ⟨huDm', huDm⟩
        · rcases mem_innerApprox_iff.mp huDm with ⟨z, hz, huJ⟩
          refine ⟨z, hz, Finset.mem_symmDiff.mpr (Or.inl ⟨huJ, fun hm ↦ ?_⟩)⟩
          rcases Finset.mem_image.mp hm with ⟨v, hvJ, rfl⟩
          exact huDm' (Finset.mem_image.mpr ⟨v, mem_innerApprox_iff.mpr ⟨z, hz, hvJ⟩, rfl⟩)
        · rcases Finset.mem_image.mp huDm' with ⟨v, hvDm, rfl⟩
          rcases mem_innerApprox_iff.mp hvDm with ⟨z, hz, hvJ⟩
          refine ⟨z, hz, Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_image.mpr ⟨v, hvJ, rfl⟩,
            fun hvu ↦ huDm (mem_innerApprox_iff.mpr ⟨z, hz, hvu⟩)⟩)⟩
      calc ((Dm ∆ Dm').card : ℝ)
          ≤ ∑ z ∈ innerBoxIndices (t n) (x n) (D n), ((gridBox (t n) (x n) z ∆
              (gridBox (t n) (x n) z).image (· + e₀)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hbi).trans Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ innerBoxIndices (t n) (x n) (D n),
              2 * ((coordProdNat (t n) : ℝ) / (t n l₀ : ℝ)) :=
            Finset.sum_le_sum fun z _ ↦ card_gridBox_symmDiff_single_le (h.2.1 n) (x n) z l₀
        _ = 2 * ((innerBoxIndices (t n) (x n) (D n)).card : ℝ) *
              ((coordProdNat (t n) : ℝ) / (t n l₀ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h1r : ((D n ∆ Dm).card : ℝ) ≤
        ((outerApprox (t n) (x n) (D n)).card : ℝ) - (Dm.card : ℝ) := by
      have hle := Nat.cast_le (α := ℝ).mpr h1
      rwa [Nat.cast_sub (Finset.card_le_card (innerApprox_subset_outerApprox (t n) (x n) (D n)))]
        at hle
    linarith
  have ht2 : Tendsto (fun n ↦ 2 * (((innerBoxIndices (t n) (x n) (D n)).card : ℝ) *
      ((coordProdNat (t n) : ℝ) / (t n l₀ : ℝ))) / ((D n).card : ℝ)) atTop (𝓝 0) := by
    rw [show (fun n ↦ 2 * (((innerBoxIndices (t n) (x n) (D n)).card : ℝ) *
        ((coordProdNat (t n) : ℝ) / (t n l₀ : ℝ))) / ((D n).card : ℝ)) =
        fun n ↦ 2 * (((innerApprox (t n) (x n) (D n)).card : ℝ) / ((D n).card : ℝ)) *
          ((t n l₀ : ℝ))⁻¹ from funext fun n ↦ by rw [card_innerApprox, Nat.cast_mul]; ring]
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul h.tendsto_card_innerApprox_div).mul
      (tendsto_inv_atTop_zero.comp ((tendstoCoordAtTop_iff.mp h.2.2.2.1) l₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul h.2.2.2.2.2).add ht2)
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [h.tendsto_card_atTop.eventually_gt_atTop 0] with n hn
  refine (div_le_div_of_nonneg_right (hbound n) hn.le).trans_eq ?_; ring

end RegularGeometry


/-! ### 2. Translation-Invariant Total Orders and Future Boxes `A_v^n`, `A_v^{(m)}` -/

section FutureBoxes

variable {d : ℕ}
/-- A total order `lo` on `ℤ^d` is translation-invariant if `u ≤ v` implies `u + w ≤ v + w`. -/
def IsTranslationInvariantLinearOrder (lo : LinearOrder (Fin d → ℤ)) : Prop :=
  ∀ u v w : Fin d → ℤ, lo.le u v → lo.le (u + w) (v + w)
/-- Definitional unfolding of `IsTranslationInvariantLinearOrder`. -/
lemma isTranslationInvariantLinearOrder_def (lo : LinearOrder (Fin d → ℤ)) :
    IsTranslationInvariantLinearOrder lo =
      ∀ u v w : Fin d → ℤ, lo.le u v → lo.le (u + w) (v + w) := by rfl
@[simp, grind =]
lemma isTranslationInvariantLinearOrder_iff {lo : LinearOrder (Fin d → ℤ)} :
    IsTranslationInvariantLinearOrder lo ↔
      ∀ u v w : Fin d → ℤ, lo.le u v → lo.le (u + w) (v + w) := by rfl
/-- Strict translation invariance for a translation-invariant linear order on `ℤ^d`. -/
lemma IsTranslationInvariantLinearOrder.lt_add_right {lo : LinearOrder (Fin d → ℤ)}
    (hlo : IsTranslationInvariantLinearOrder lo) {u v : Fin d → ℤ} (w : Fin d → ℤ)
    (huv : lo.lt u v) : lo.lt (u + w) (v + w) := by
  rw [lo.lt_iff_le_not_ge] at huv ⊢
  exact ⟨hlo u v w huv.1, fun hge ↦ huv.2 (by simpa using hlo (v + w) (u + w) (-w) hge)⟩
/-- Translation characterization `u ≺ v ↔ 0 ≺ v - u`. -/
lemma IsTranslationInvariantLinearOrder.lt_iff_zero_lt_sub {lo : LinearOrder (Fin d → ℤ)}
    (hlo : IsTranslationInvariantLinearOrder lo) {u v : Fin d → ℤ} :
    lo.lt u v ↔ lo.lt 0 (v - u) :=
  ⟨fun h ↦ by simpa [sub_eq_add_neg] using hlo.lt_add_right (-u) h,
   fun h ↦ by simpa [sub_add_cancel] using hlo.lt_add_right u h⟩
/-- Strict lexicographic order on `Fin d → ℤ`. -/
def lexLt (u v : Fin d → ℤ) : Prop := ∃ i : Fin d, (∀ j < i, u j = v j) ∧ u i < v i
/-- Definitional unfolding of `lexLt`. -/
lemma lexLt_def (u v : Fin d → ℤ) :
    lexLt u v = ∃ i : Fin d, (∀ j < i, u j = v j) ∧ u i < v i := by rfl
@[simp, grind =]
lemma lexLt_iff {u v : Fin d → ℤ} :
    lexLt u v ↔ ∃ i : Fin d, (∀ j < i, u j = v j) ∧ u i < v i := by rfl
/-- Canonical lexicographic linear order on `Fin d → ℤ`. -/
@[instance_reducible]
def lexLinearOrder : LinearOrder (Fin d → ℤ) := LinearOrder.lift' toLex toLex.injective
/-- Strict comparison under `lexLinearOrder` coincides with `lexLt`. -/
lemma lexLinearOrder_lt_iff {u v : Fin d → ℤ} :
    (lexLinearOrder (d := d)).lt u v ↔ lexLt u v := by rfl
/-- `lexLinearOrder` is a translation-invariant total order on `ℤ^d` (non-vacuity witness). -/
theorem isTranslationInvariantLinearOrder_lexLinearOrder :
    IsTranslationInvariantLinearOrder (lexLinearOrder (d := d)) := by
  let lo := lexLinearOrder (d := d)
  intro u v w huv; by_cases heq : u = v
  · subst heq; exact lo.le_refl _
  · have hlt : lo.lt u v :=
      (lo.lt_iff_le_not_ge u v).mpr ⟨huv, fun hge ↦ heq (lo.le_antisymm u v huv hge)⟩
    rcases lexLinearOrder_lt_iff.mp hlt with ⟨i, hi_eq, hi_lt⟩
    exact ((lo.lt_iff_le_not_ge (u + w) (v + w)).mp (lexLinearOrder_lt_iff.mpr
      ⟨i, fun j hj ↦ congrArg (· + w j) (hi_eq j hj), Int.add_lt_add_right hi_lt (w i)⟩)).1
/-- Future box `A_v^n = {z ∈ v + (t [-1, 1]^d ∩ ℤ^d) : v ≺ z}`. -/
def futureBox (lo : LinearOrder (Fin d → ℤ)) (t : Fin d → ℕ)
    (v : Fin d → ℤ) : Finset (Fin d → ℤ) := by
  classical exact (Finset.Icc (fun l ↦ v l - (t l : ℤ)) (fun l ↦ v l + (t l : ℤ))).filter (lo.lt v)
/-- Definitional unfolding of `futureBox`. -/
lemma futureBox_def (lo : LinearOrder (Fin d → ℤ)) (t : Fin d → ℕ) (v : Fin d → ℤ) :
    futureBox lo t v = (by
      classical
      exact (Finset.Icc (fun l ↦ v l - (t l : ℤ)) (fun l ↦ v l + (t l : ℤ))).filter
        fun z ↦ lo.lt v z) := by rfl
@[simp, grind =]
lemma mem_futureBox_iff {lo : LinearOrder (Fin d → ℤ)} {t : Fin d → ℕ} {v z : Fin d → ℤ} :
    z ∈ futureBox lo t v ↔ (∀ l, |z l - v l| ≤ (t l : ℤ)) ∧ lo.lt v z := by
  classical simp only [futureBox_def, Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
  exact and_congr ⟨fun ⟨h1, h2⟩ l ↦ abs_le.mpr ⟨by linarith [h1 l], by linarith [h2 l]⟩,
    fun h ↦ ⟨fun l ↦ by linarith [(abs_le.mp (h l)).1],
      fun l ↦ by linarith [(abs_le.mp (h l)).2]⟩⟩ Iff.rfl
/-- Translation equivariance of `futureBox` under a translation-invariant total order. -/
lemma futureBox_eq_image_zero {lo : LinearOrder (Fin d → ℤ)}
    (hlo : IsTranslationInvariantLinearOrder lo) (t : Fin d → ℕ) (v : Fin d → ℤ) :
    futureBox lo t v = (futureBox lo t 0).image (· + v) := by
  ext z; simp only [Finset.mem_image, mem_futureBox_iff]
  exact ⟨fun ⟨habs, hlt⟩ ↦ ⟨z - v, ⟨fun l ↦ by simpa using habs l, hlo.lt_iff_zero_lt_sub.mp hlt⟩,
      sub_add_cancel z v⟩,
    fun ⟨w, ⟨habs, hlt⟩, hw⟩ ↦ by
      subst hw; exact ⟨fun l ↦ by simpa using habs l, by simpa using hlo.lt_add_right v hlt⟩⟩
/-- Local future box `A_v^{(m)} = {z ∈ B_v^{(m)} : v ≺ z}`. -/
def futureLocalBox (lo : LinearOrder (Fin d → ℤ)) (m : ℕ)
    (v : Fin d → ℤ) : Finset (Fin d → ℤ) := by
  classical exact (latticeCube v m).filter fun z ↦ lo.lt v z
/-- Definitional unfolding of `futureLocalBox`. -/
lemma futureLocalBox_def (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (v : Fin d → ℤ) :
    futureLocalBox lo m v =
      (by classical exact (latticeCube v m).filter fun z ↦ lo.lt v z) := by rfl
@[simp, grind =]
lemma mem_futureLocalBox_iff {lo : LinearOrder (Fin d → ℤ)} {m : ℕ} {v z : Fin d → ℤ} :
    z ∈ futureLocalBox lo m v ↔ z ∈ latticeCube v m ∧ lo.lt v z := by
  classical simp [futureLocalBox_def]
/-- `futureLocalBox lo m v` equals `futureBox lo (fun _ ↦ m) v`. -/
lemma futureLocalBox_eq_futureBox_const (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (v : Fin d → ℤ) :
    futureLocalBox lo m v = futureBox lo (fun _ ↦ m) v := by
  ext z; simp [mem_futureLocalBox_iff, mem_futureBox_iff, mem_latticeCube_iff]
/-- Whenever `∀ l, m ≤ t l`, `A_v^{(m)} ⊆ A_v^n`. -/
lemma futureLocalBox_subset_futureBox {lo : LinearOrder (Fin d → ℤ)} {m : ℕ} {t : Fin d → ℕ}
    (hmt : ∀ l, m ≤ t l) (v : Fin d → ℤ) :
    futureLocalBox lo m v ⊆ futureBox lo t v := fun _ hz ↦
  let ⟨hc, hlt⟩ := mem_futureLocalBox_iff.mp hz
  mem_futureBox_iff.mpr
    ⟨fun l ↦ (mem_latticeCube_iff.mp hc l).trans (Int.ofNat_le.mpr (hmt l)), hlt⟩
/-- Translation equivariance of `futureLocalBox` under a translation-invariant total order. -/
lemma futureLocalBox_eq_image_zero {lo : LinearOrder (Fin d → ℤ)}
    (hlo : IsTranslationInvariantLinearOrder lo) (m : ℕ) (v : Fin d → ℤ) :
    futureLocalBox lo m v = (futureLocalBox lo m 0).image (· + v) := by
  simp_rw [futureLocalBox_eq_futureBox_const]; exact futureBox_eq_image_zero hlo _ v
/-- Monotonicity of `futureLocalBox` in the radius `m`. -/
lemma futureLocalBox_mono {lo : LinearOrder (Fin d → ℤ)} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (v : Fin d → ℤ) : futureLocalBox lo m₁ v ⊆ futureLocalBox lo m₂ v := fun _ hz ↦
  let ⟨hc, hlt⟩ := mem_futureLocalBox_iff.mp hz
  mem_futureLocalBox_iff.mpr ⟨latticeCube_mono hm hc, hlt⟩

end FutureBoxes

/-! ### 3. Scaled Jordan-Measurable Lattice Sets `D_n = c_n C ∩ ℤ^d` -/

section ScaledLattice

variable {d : ℕ}
/-- Scaled lattice point set `c C ∩ ℤ^d` as a subset of `ℤ^d`. -/
def scaledLatticeSet (c : Fin d → ℝ) (C : Set (Fin d → ℝ)) : Set (Fin d → ℤ) :=
  {z : Fin d → ℤ | (fun l ↦ (z l : ℝ)) ∈ coordScale c C}
/-- Definitional unfolding of `scaledLatticeSet`. -/
lemma scaledLatticeSet_def (c : Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    scaledLatticeSet c C = {z : Fin d → ℤ | (fun l ↦ (z l : ℝ)) ∈ coordScale c C} := by rfl
@[simp, grind =]
lemma mem_scaledLatticeSet_iff {c : Fin d → ℝ} {C : Set (Fin d → ℝ)} {z : Fin d → ℤ} :
    z ∈ scaledLatticeSet c C ↔ (fun l ↦ (z l : ℝ)) ∈ coordScale c C := by rfl

private lemma mem_Icc_neg_ceil_ceil_of_abs_le {c : Fin d → ℝ} {z : Fin d → ℤ}
    (hz : ∀ l, |(z l : ℝ)| ≤ c l) :
    z ∈ Finset.Icc (fun l ↦ -⌈c l⌉) (fun l ↦ ⌈c l⌉) := by
  rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun l ↦ by exact_mod_cast (by linarith [(abs_le.mp (hz l)).1, Int.le_ceil (c l)] :
      -(⌈c l⌉ : ℝ) ≤ (z l : ℝ)),
    fun l ↦ by exact_mod_cast (by linarith [(abs_le.mp (hz l)).2, Int.le_ceil (c l)] :
      (z l : ℝ) ≤ (⌈c l⌉ : ℝ))⟩
/-- For any bounded set `C ⊆ ℝ^d`, the scaled lattice set `c C ∩ ℤ^d` is finite. -/
theorem finite_scaledLatticeSet (c : Fin d → ℝ) {C : Set (Fin d → ℝ)}
    (hC : Bornology.IsBounded C) : (scaledLatticeSet c C).Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)).mp hC
  let M : ℝ := max R 1; have hM : 0 < M := by positivity
  refine (Finset.Icc (fun l ↦ -⌈|c l| * M⌉) (fun l ↦ ⌈|c l| * M⌉)).finite_toSet.subset
    fun z hz ↦ ?_
  rcases mem_coordScale_iff.mp hz with ⟨y, hyC, hyz⟩
  have hyball := (Metric.mem_ball.trans (dist_pi_lt_iff hM)).mp
    (Metric.ball_subset_ball (le_max_left R 1) (hR hyC))
  refine mem_Icc_neg_ceil_ceil_of_abs_le fun l ↦ ?_
  have hyl : |y l| < M := by simpa [Real.dist_eq] using hyball l
  rw [← congrFun hyz l, abs_mul]; exact mul_le_mul_of_nonneg_left hyl.le (abs_nonneg _)
/-- Finite set of lattice points `D = c C ∩ ℤ^d` (defaulting to `∅` if `c C ∩ ℤ^d` is infinite). -/
def scaledLatticeFinset (c : Fin d → ℝ) (C : Set (Fin d → ℝ)) : Finset (Fin d → ℤ) := by
  classical exact if h : (scaledLatticeSet c C).Finite then h.toFinset else ∅
/-- Definitional unfolding of `scaledLatticeFinset`. -/
lemma scaledLatticeFinset_def (c : Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    scaledLatticeFinset c C =
      (by classical exact if h : (scaledLatticeSet c C).Finite then h.toFinset else ∅) := by rfl
/-- Membership characterization of `scaledLatticeFinset` for bounded `C`. -/
lemma mem_scaledLatticeFinset_iff {c : Fin d → ℝ} {C : Set (Fin d → ℝ)}
    (hC : Bornology.IsBounded C) {z : Fin d → ℤ} :
    z ∈ scaledLatticeFinset c C ↔ (fun l ↦ (z l : ℝ)) ∈ coordScale c C := by
  classical have hfin := finite_scaledLatticeSet c hC
  rw [scaledLatticeFinset_def]; split_ifs; exact Set.Finite.mem_toFinset hfin
/-- Coordinatewise division characterization of `scaledLatticeFinset` when `∀ l, c l ≠ 0`. -/
lemma mem_scaledLatticeFinset_iff_of_ne_zero {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0)
    {C : Set (Fin d → ℝ)} (hC : Bornology.IsBounded C) {z : Fin d → ℤ} :
    z ∈ scaledLatticeFinset c C ↔ (fun l ↦ (z l : ℝ) / c l) ∈ C := by
  rw [mem_scaledLatticeFinset_iff hC, mem_coordScale_iff_of_ne_zero hc]

private def unitCell (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun l ↦ Set.Ico (z l : ℝ) ((z l : ℝ) + 1)
private def scaledCell (c : Fin d → ℝ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  coordScale (fun l ↦ (c l)⁻¹) (unitCell z)
private lemma measurableSet_scaledCell {c : Fin d → ℝ} (hc : ∀ l, 0 < c l) (z : Fin d → ℤ) :
    MeasurableSet (scaledCell c z) :=
  measurableSet_coordScale (fun l ↦ inv_ne_zero (hc l).ne')
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
private lemma pairwise_disjoint_scaledCell {c : Fin d → ℝ} (hc : ∀ l, 0 < c l) :
    Pairwise (Disjoint on scaledCell c) := by
  intro z₁ z₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂; apply hne; ext l
  have h1 := (mem_coordScale_iff_of_ne_zero (fun i ↦ inv_ne_zero (hc i).ne')).mp hy₁ l (mem_univ l)
  have h2 := (mem_coordScale_iff_of_ne_zero (fun i ↦ inv_ne_zero (hc i).ne')).mp hy₂ l (mem_univ l)
  simp only [Set.mem_Ico, div_inv_eq_mul] at h1 h2
  have hz1 : z₁ l < z₂ l + 1 := by exact_mod_cast (by linarith : (z₁ l : ℝ) < (z₂ l : ℝ) + 1)
  have hz2 : z₂ l < z₁ l + 1 := by exact_mod_cast (by linarith : (z₂ l : ℝ) < (z₁ l : ℝ) + 1)
  omega
private lemma volume_real_biUnion_scaledCell {c : Fin d → ℝ} (hc : ∀ l, 0 < c l)
    (S : Finset (Fin d → ℤ)) :
    volume.real (⋃ z ∈ S, scaledCell c z) = (S.card : ℝ) / coordProd c := by
  have hcell (z : Fin d → ℤ) : volume (scaledCell c z) = ENNReal.ofReal (coordProd c)⁻¹ := by
    rw [scaledCell, volume_coordScale, coordProd_inv, abs_of_pos (inv_pos.mpr (coordProd_pos hc)),
      unitCell, Real.volume_pi_Ico]; simp [add_sub_cancel_left]
  rw [measureReal_biUnion_finset (fun z₁ _ z₂ _ hne ↦ pairwise_disjoint_scaledCell hc hne)
      (fun z _ ↦ measurableSet_scaledCell hc z)
      (fun z _ ↦ by rw [hcell]; exact ENNReal.ofReal_ne_top)]
  simp_rw [Measure.real, hcell, ENNReal.toReal_ofReal (inv_nonneg.mpr (coordProd_pos hc).le),
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
private lemma mem_scaledCell_floor {c : Fin d → ℝ} (hc : ∀ l, 0 < c l) (x : Fin d → ℝ) :
    x ∈ scaledCell c (fun l ↦ ⌊c l * x l⌋) := by
  rw [scaledCell, mem_coordScale_iff_of_ne_zero (fun l ↦ inv_ne_zero (hc l).ne')]
  intro l _; simp only [Set.mem_Ico, div_inv_eq_mul, mul_comm (x l)]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
private lemma dist_coord_lt_inv_of_mem_scaledCell {c : Fin d → ℝ} (hc : ∀ l, 0 < c l)
    {z : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ scaledCell c z) (l : Fin d) :
    |x l - (z l : ℝ) / c l| < (c l)⁻¹ := by
  have hl := (mem_coordScale_iff_of_ne_zero (fun i ↦ inv_ne_zero (hc i).ne')).mp hx l (mem_univ l)
  simp only [Set.mem_Ico, div_inv_eq_mul] at hl
  have h1 : (z l : ℝ) / c l ≤ x l := (div_le_iff₀ (hc l)).mpr (by linarith)
  have h2 : x l < ((z l : ℝ) + 1) / c l := (lt_div_iff₀ (hc l)).mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  calc x l - (z l : ℝ) / c l < ((z l : ℝ) + 1) / c l - (z l : ℝ) / c l := by linarith
    _ = (c l)⁻¹ := by rw [add_div, add_sub_cancel_left, one_div]
private lemma dist_lt_of_mem_scaledCell {c : Fin d → ℝ} (hc : ∀ l, 0 < c l)
    {z : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ scaledCell c z) {δ : ℝ} (hδ : 0 < δ)
    (hcδ : ∀ l, (c l)⁻¹ < δ) : dist x (fun l ↦ (z l : ℝ) / c l) < δ :=
  (dist_pi_lt_iff hδ).mpr fun l ↦
    (Real.dist_eq _ _).symm ▸ (dist_coord_lt_inv_of_mem_scaledCell hc hx l).trans (hcδ l)
private lemma volume_eq_interior_and_closure {C : Set (Fin d → ℝ)}
    (hCfr : volume (frontier C) = 0) :
    volume (interior C) = volume C ∧ volume (closure C) = volume C := by
  have hcl : volume (closure C) ≤ volume (interior C) := calc
    volume (closure C) ≤ volume (interior C ∪ frontier C) :=
      measure_mono fun x hx ↦ by
        by_cases hi : x ∈ interior C <;> [exact Or.inl hi; exact Or.inr ⟨hx, hi⟩]
    _ ≤ volume (interior C) + volume (frontier C) := measure_union_le _ _
    _ = volume (interior C) := by rw [hCfr, add_zero]
  exact ⟨le_antisymm (measure_mono interior_subset) ((measure_mono subset_closure).trans hcl),
    le_antisymm (hcl.trans (measure_mono interior_subset)) (measure_mono subset_closure)⟩
private lemma volume_real_pos_of_jordan {C : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) :
    0 < volume.real C := ENNReal.toReal_pos
  ((volume_eq_interior_and_closure hCfr).1 ▸ isOpen_interior.measure_pos volume hCint).ne'
  ((measure_mono subset_closure).trans_lt hCb.closure.measure_lt_top).ne
private lemma tendsto_volume_iInter_eq {s : ℕ → Set (Fin d → ℝ)} {T : Set (Fin d → ℝ)}
    (hm : ∀ k, MeasurableSet (s k)) (hanti : Antitone s) (hfin : volume (s 0) < ∞)
    (hinter : (⋂ k, s k) = T) :
    Tendsto (fun k ↦ volume.real (s k)) atTop (𝓝 (volume.real T)) := by
  have hlim := tendsto_measure_iInter_atTop (fun k ↦ (hm k).nullMeasurableSet) hanti ⟨0, hfin.ne⟩
  rw [hinter] at hlim
  exact ((ENNReal.tendsto_toReal ((measure_mono (hinter ▸ Set.iInter_subset s 0)).trans_lt hfin).ne
    ).comp hlim).congr fun _ ↦ rfl
private lemma iInter_thickening_inv_eq_of_isClosed {F : Set (Fin d → ℝ)} (hFc : IsClosed F) :
    (⋂ k : ℕ, Metric.thickening (1 / ((k : ℝ) + 1)) F) = F := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun _ hx ↦
    Set.mem_iInter.mpr fun _ ↦ Metric.self_subset_thickening (by positivity) F hx
  rw [← hFc.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨y, hyF, hyx⟩ := Metric.mem_thickening_iff.mp ((Set.mem_iInter.mp hx) k)
  exact ⟨y, hyF, hyx.trans hk⟩
private lemma thickening_mono_inv {F : Set (Fin d → ℝ)} {m n : ℕ} (hmn : m ≤ n) :
    Metric.thickening (1 / ((n : ℝ) + 1)) F ⊆ Metric.thickening (1 / ((m : ℝ) + 1)) F :=
  Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) F
/-- Lattice-point counting asymptotics for a bounded Jordan-measurable set `C ⊆ ℝ^d`:
`|c_n C ∩ ℤ^d| / c_n* → vol(C)`. -/
theorem tendsto_card_scaledLatticeFinset_div {C : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCfr : volume (frontier C) = 0)
    {c : ℕ → Fin d → ℝ} (hc : TendstoCoordAtTop c) :
    Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) / coordProd (c n))
      atTop (𝓝 (volume.real C)) := by
  have hc' := tendstoCoordAtTop_iff.mp hc; have hvol := volume_eq_interior_and_closure hCfr
  have hcl_fin : volume (Metric.thickening 1 (closure C)) < ∞ :=
    (hCb.closure.thickening (δ := 1)).measure_lt_top
  have hCfin : volume (closure C) < ∞ := hCb.closure.measure_lt_top
  have hlim_cl : Tendsto (fun k : ℕ ↦
      volume.real (Metric.thickening (1 / ((k : ℝ) + 1)) (closure C)))
      atTop (𝓝 (volume.real C)) := by
    rw [Measure.real, ← hvol.2, ← Measure.real]
    exact tendsto_volume_iInter_eq (fun _ ↦ Metric.isOpen_thickening.measurableSet)
      (fun _ _ hmn ↦ thickening_mono_inv hmn) (by simpa using hcl_fin)
      (iInter_thickening_inv_eq_of_isClosed isClosed_closure)
  have hlim_int : Tendsto (fun k : ℕ ↦
      volume.real (interior C ∩ Metric.thickening (1 / ((k : ℝ) + 1)) (interior C)ᶜ))
      atTop (𝓝 0) := by
    rw [← measureReal_empty (μ := (volume : Measure (Fin d → ℝ)))]
    refine tendsto_volume_iInter_eq
      (fun _ ↦ isOpen_interior.measurableSet.inter Metric.isOpen_thickening.measurableSet)
      (fun _ _ hmn ↦ Set.inter_subset_inter_right _ (thickening_mono_inv hmn))
      ((measure_mono (Set.inter_subset_left.trans interior_subset_closure)).trans_lt hCfin) ?_
    ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    intro hx; obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x (hx 0).1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
    obtain ⟨y, hyc, hyx⟩ := Metric.mem_thickening_iff.mp (hx k).2
    exact hyc (hr_sub (Metric.mem_ball.mpr (by rw [dist_comm]; exact hyx.trans hk)))
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨k, hk_cl, hk_int⟩ :=
    ((hlim_cl.eventually (gt_mem_nhds (by linarith : volume.real C < volume.real C + ε / 2))).and
      (hlim_int.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))).exists
  let δ : ℝ := 1 / ((k : ℝ) + 1); have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
  filter_upwards [(eventually_all.mpr fun l ↦ (hc' l).eventually_gt_atTop 0).and
    (eventually_all.mpr fun l ↦ (tendsto_inv_atTop_zero.comp (hc' l)).eventually
      (gt_mem_nhds hδ))] with n ⟨hcpos, hcδ⟩
  let U : Set (Fin d → ℝ) := ⋃ z ∈ scaledLatticeFinset (c n) C, scaledCell (c n) z
  have hU_sub : U ⊆ Metric.thickening δ (closure C) := by
    intro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨z, hz, hyz⟩
    exact Metric.mem_thickening_iff.mpr ⟨fun l ↦ (z l : ℝ) / c n l,
      subset_closure ((mem_scaledLatticeFinset_iff_of_ne_zero (fun l ↦ (hcpos l).ne') hCb).mp hz),
      dist_lt_of_mem_scaledCell hcpos hyz hδ hcδ⟩
  have hint_sub : interior C \ Metric.thickening δ (interior C)ᶜ ⊆ U := by
    intro x ⟨hxi, hxnot⟩; let z : Fin d → ℤ := fun l ↦ ⌊c n l * x l⌋
    have hxz := mem_scaledCell_floor hcpos x
    refine Set.mem_iUnion₂.mpr ⟨z, (mem_scaledLatticeFinset_iff_of_ne_zero (fun l ↦ (hcpos l).ne')
      hCb).mpr (interior_subset ?_), hxz⟩
    by_contra hnot; exact hxnot
      (Metric.mem_thickening_iff.mpr ⟨_, hnot, dist_lt_of_mem_scaledCell hcpos hxz hδ hcδ⟩)
  have hth_lt : volume (Metric.thickening δ (closure C)) < ∞ :=
    (measure_mono (Metric.thickening_mono hδ1 (closure C))).trans_lt hcl_fin
  have hupper := measureReal_mono hU_sub hth_lt.ne
  have hI_fin : volume (interior C) < ∞ := (measure_mono interior_subset_closure).trans_lt hCfin
  have h1 := measureReal_union (s₁ := interior C \ Metric.thickening δ (interior C)ᶜ)
    (s₂ := interior C ∩ Metric.thickening δ (interior C)ᶜ) disjoint_sdiff_inter
    (isOpen_interior.inter Metric.isOpen_thickening).measurableSet
    ((measure_mono Set.sdiff_subset).trans_lt hI_fin).ne
    ((measure_mono Set.inter_subset_left).trans_lt hI_fin).ne
  rw [Set.sdiff_union_inter, Measure.real, hvol.1, ← Measure.real] at h1
  have hle_diff := measureReal_mono hint_sub ((measure_mono hU_sub).trans_lt hth_lt).ne
  rw [Real.dist_eq, ← volume_real_biUnion_scaledCell hcpos _, abs_lt]; constructor <;> linarith
/-- Under `t_n = o(c_n)` and Jordan measurability of `C` with nonempty interior, the relative
box-approximation boundary error `(|D_n^+| - |D_n^-|) / |D_n|` tends to `0`. -/
theorem tendsto_boxApproxDiff_scaledLatticeFinset {C : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    {c : ℕ → Fin d → ℝ} (hc : TendstoCoordAtTop c) {t : ℕ → Fin d → ℕ} (ht_pos : ∀ n l, 0 < t n l)
    (ht_o : IsLittleOCoord (fun n l ↦ (t n l : ℝ)) c) (x : ℕ → Fin d → ℝ) :
    Tendsto (fun n ↦ (((outerApprox (t n) (x n) (scaledLatticeFinset (c n) C)).card : ℝ) -
      ((innerApprox (t n) (x n) (scaledLatticeFinset (c n) C)).card : ℝ)) /
        ((scaledLatticeFinset (c n) C).card : ℝ)) atTop (𝓝 0) := by
  have hc' := tendstoCoordAtTop_iff.mp hc; have ht_o' := isLittleOCoord_iff.mp ht_o
  let D (n : ℕ) := scaledLatticeFinset (c n) C
  have hCpos : 0 < volume.real C := volume_real_pos_of_jordan hCb hCint hCfr
  have hdiff_lim : Tendsto (fun n ↦
      (((outerApprox (t n) (x n) (D n) \ innerApprox (t n) (x n) (D n)).card : ℝ)) /
        coordProd (c n)) atTop (𝓝 0) := by
    have hfr_lim : Tendsto (fun k : ℕ ↦
        volume.real (Metric.thickening (1 / ((k : ℝ) + 1)) (closure C) ∩
          Metric.thickening (1 / ((k : ℝ) + 1)) (interior C)ᶜ)) atTop (𝓝 0) := by
      have hfr0 : volume.real (frontier C) = 0 := by rw [Measure.real, hCfr, ENNReal.toReal_zero]
      rw [← hfr0]; refine tendsto_volume_iInter_eq
        (fun _ ↦ Metric.isOpen_thickening.measurableSet.inter
          Metric.isOpen_thickening.measurableSet)
        (fun _ _ hmn ↦ Set.inter_subset_inter (thickening_mono_inv hmn) (thickening_mono_inv hmn))
        ((measure_mono Set.inter_subset_left).trans_lt
          (by simpa using (hCb.closure.thickening (δ := 1)).measure_lt_top)) ?_
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, forall_and]
      rw [← Set.mem_iInter, ← Set.mem_iInter, iInter_thickening_inv_eq_of_isClosed isClosed_closure,
        iInter_thickening_inv_eq_of_isClosed isOpen_interior.isClosed_compl]; rfl
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨k, hk⟩ := (hfr_lim.eventually (gt_mem_nhds hε)).exists
    let δ : ℝ := 1 / ((k : ℝ) + 1); have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
    have hev : ∀ᶠ n in atTop, (∀ l, 0 < c n l) ∧ (∀ l, ((t n l : ℝ) + 1) / c n l < δ) :=
      (eventually_all.mpr fun l ↦ (hc' l).eventually_gt_atTop 0).and (eventually_all.mpr fun l ↦
        ((by simpa [add_div] using (ht_o' l).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (hc' l)) : Tendsto (fun n ↦ ((t n l : ℝ) + 1) / c n l) atTop (𝓝 0)).eventually
          (gt_mem_nhds hδ)))
    filter_upwards [hev] with n ⟨hcpos, hgap⟩
    let S := outerApprox (t n) (x n) (D n) \ innerApprox (t n) (x n) (D n)
    have hU_sub : (⋃ u ∈ S, scaledCell (c n) u) ⊆
        Metric.thickening δ (closure C) ∩ Metric.thickening δ (interior C)ᶜ := by
      intro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨u, huS, hyu⟩
      dsimp [S] at huS; rw [outerApprox_sdiff_innerApprox, Finset.mem_biUnion] at huS
      rcases huS with ⟨z, hz, huJ⟩; rcases Finset.mem_sdiff.mp hz with ⟨hzQ, hznotP⟩
      obtain ⟨v₁, hv₁⟩ := mem_outerBoxIndices_iff.mp hzQ
      rcases Finset.mem_inter.mp hv₁ with ⟨hv₁J, hv₁D⟩
      have hnot_sub : ¬ gridBox (t n) (x n) z ⊆ D n := fun hsub ↦
        hznotP ((mem_innerBoxIndices_iff (ht_pos n)).mpr hsub)
      rw [Finset.not_subset] at hnot_sub; obtain ⟨v₂, hv₂J, hv₂notD⟩ := hnot_sub
      have hdist_box (v : Fin d → ℤ) (hvJ : v ∈ gridBox (t n) (x n) z) :
          dist y (fun l ↦ (v l : ℝ) / c n l) < δ := by
        rw [dist_pi_lt_iff hδ]; intro l; have hcp := hcpos l
        have h2 : |(u l : ℝ) / c n l - (v l : ℝ) / c n l| < (t n l : ℝ) / c n l := by
          rw [← sub_div, abs_div, abs_of_pos hcp]
          exact div_lt_div_of_pos_right (abs_sub_lt_of_mem_gridBox huJ hvJ l) hcp
        rw [Real.dist_eq]
        calc |y l - (v l : ℝ) / c n l|
            ≤ |y l - (u l : ℝ) / c n l| + |(u l : ℝ) / c n l - (v l : ℝ) / c n l| :=
              abs_sub_le _ _ _
          _ < (c n l)⁻¹ + (t n l : ℝ) / c n l :=
              add_lt_add (dist_coord_lt_inv_of_mem_scaledCell hcpos hyu l) h2
          _ = ((t n l : ℝ) + 1) / c n l := by rw [add_div, one_div, add_comm]
          _ < δ := hgap l
      have hne0 : ∀ l, c n l ≠ 0 := fun l ↦ (hcpos l).ne'
      exact ⟨Metric.mem_thickening_iff.mpr ⟨_, subset_closure
          ((mem_scaledLatticeFinset_iff_of_ne_zero hne0 hCb).mp hv₁D), hdist_box v₁ hv₁J⟩,
        Metric.mem_thickening_iff.mpr ⟨_, fun hv₂i ↦ hv₂notD
          ((mem_scaledLatticeFinset_iff_of_ne_zero hne0 hCb).mpr (interior_subset hv₂i)),
          hdist_box v₂ hv₂J⟩⟩
    have hfin : volume (Metric.thickening δ (closure C) ∩ Metric.thickening δ (interior C)ᶜ) ≠ ∞ :=
      ((measure_mono (Set.inter_subset_left.trans
        (Metric.thickening_mono hδ1 (closure C)))).trans_lt
        (hCb.closure.thickening (δ := 1)).measure_lt_top).ne
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
      (coordProd_pos hcpos).le), ← volume_real_biUnion_scaledCell hcpos S]
    exact (measureReal_mono hU_sub hfin).trans_lt hk
  have hdiv := hdiff_lim.div (tendsto_card_scaledLatticeFinset_div hCb hCfr hc) hCpos.ne'
  rw [zero_div] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_all.mpr fun l ↦ (hc' l).eventually_gt_atTop 0] with n hcpos
  have hsub := innerApprox_subset_outerApprox (t n) (x n) (D n); dsimp [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (coordProd_pos hcpos).ne', Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]
/-- Scaled Jordan-measurable sets `D_n = c_n C ∩ ℤ^d` with coordinatewise monotone `c_n → ∞`,
`k_n → ∞`, `k_n = o(c_n)`, and `t_{n,l} = ⌊c_{n,l} / k_{n,l}⌋₊` satisfy Assumption 1
(`IsBoxApproxGeometry`) whenever `D_n` is nonempty and `t_{n,l} > 0` for every `n`. -/
theorem isBoxApproxGeometry_scaledLatticeFinset [NeZero d] {C : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    {c k : ℕ → Fin d → ℝ} (hc_pos : ∀ n l, 0 < c n l) (hc_mono : ∀ l, Monotone (fun n ↦ c n l))
    (hc_top : TendstoCoordAtTop c) (hk_pos : ∀ n l, 0 < k n l) (hk_top : TendstoCoordAtTop k)
    (hk_o : IsLittleOCoord k c) (hD_ne : ∀ n, (scaledLatticeFinset (c n) C).Nonempty)
    (ht_pos : ∀ n l, 0 < Nat.floor (c n l / k n l)) {x : ℕ → Fin d → ℝ}
    (hx : ∀ n l, 0 < x n l ∧ x n l ≤ (Nat.floor (c n l / k n l) : ℝ)) :
    IsBoxApproxGeometry (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) x := by
  have hc_top' := tendstoCoordAtTop_iff.mp hc_top; have hk_top' := tendstoCoordAtTop_iff.mp hk_top
  have hk_o' := isLittleOCoord_iff.mp hk_o; let D (n : ℕ) := scaledLatticeFinset (c n) C
  let t (n : ℕ) (l : Fin d) := Nat.floor (c n l / k n l)
  have hCpos : 0 < volume.real C := volume_real_pos_of_jordan hCb hCint hCfr
  have hD_lim := tendsto_card_scaledLatticeFinset_div hCb hCfr hc_top
  have hreg : IsRegularLatticeSeq D := by
    obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)).mp hCb
    let R : ℝ := max R₀ 1; have hR : 0 < R := by positivity
    let a (n : ℕ) (l : Fin d) : ℤ := -⌈R * c n l⌉; let b (n : ℕ) (l : Fin d) : ℤ := ⌈R * c n l⌉
    have hab (n : ℕ) : a n ≤ b n := fun l ↦ by
      have := Int.ceil_nonneg (mul_nonneg hR.le (hc_pos n l).le); dsimp [a, b]; omega
    have hmono : Monotone (fun n ↦ Finset.Icc (a n) (b n)) := fun m n hmn z hz ↦ by
      rw [Finset.mem_Icc, Pi.le_def, Pi.le_def] at hz ⊢
      have hc (l : Fin d) : ⌈R * c m l⌉ ≤ ⌈R * c n l⌉ :=
        Int.ceil_mono (mul_le_mul_of_nonneg_left (hc_mono l hmn) hR.le)
      exact ⟨fun l ↦ by dsimp [a]; linarith [hz.1 l, hc l],
        fun l ↦ by dsimp [b]; linarith [hz.2 l, hc l]⟩
    have hsub (n : ℕ) : D n ⊆ Finset.Icc (a n) (b n) := fun z hz ↦ by
      rcases mem_coordScale_iff.mp ((mem_scaledLatticeFinset_iff hCb).mp hz) with ⟨y, hyC, hyz⟩
      have hyball := (Metric.mem_ball.trans (dist_pi_lt_iff hR)).mp
        (Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ hyC))
      refine mem_Icc_neg_ceil_ceil_of_abs_le fun l ↦ ?_
      have hyl : |y l| < R := by simpa [Real.dist_eq] using hyball l
      rw [← congrFun hyz l, abs_mul, abs_of_pos (hc_pos n l), mul_comm R]
      exact mul_le_mul_of_nonneg_left hyl.le (hc_pos n l).le
    have huniv : (⋃ n, (Finset.Icc (a n) (b n) : Set (Fin d → ℤ))) = Set.univ := by
      ext z; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := (eventually_all.mpr fun l ↦
        ((hc_top' l).const_mul_atTop hR).eventually_ge_atTop |(z l : ℝ)|).exists
      exact ⟨n, mem_Icc_neg_ceil_ceil_of_abs_le hn⟩
    have hratio_lim : Tendsto (fun n ↦ ((Finset.Icc (a n) (b n)).card : ℝ) / ((D n).card : ℝ))
        atTop (𝓝 ((2 * R) ^ d / volume.real C)) := by
      have hcard (n : ℕ) : (Finset.Icc (a n) (b n)).card =
          ∏ l : Fin d, (2 * ⌈R * c n l⌉.toNat + 1) := card_pi_Icc_eq' fun l ↦ by
        have h1 : (⌈R * c n l⌉.toNat : ℤ) = ⌈R * c n l⌉ :=
          Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg hR.le (hc_pos n l).le))
        dsimp [a, b]; rw [h1]; ring
      have hcoord (l : Fin d) :
          Tendsto (fun n ↦ (2 * (⌈R * c n l⌉.toNat : ℝ) + 1) / c n l) atTop (𝓝 (2 * R)) := by
        have h3c : Tendsto (fun n ↦ (3 : ℝ) / c n l) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (3 : ℝ))).div_atTop (hc_top' l)
        have h1 (n : ℕ) : (⌈R * c n l⌉.toNat : ℝ) = (⌈R * c n l⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg hR.le (hc_pos n l).le))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using (tendsto_const_nhds (x := 2 * R)).add h3c :
            Tendsto (fun n ↦ 2 * R + 3 / c n l) atTop (𝓝 (2 * R)))
          (Eventually.of_forall fun n ↦ by
            rw [h1, le_div_iff₀ (hc_pos n l)]; linarith [Int.le_ceil (R * c n l)])
          (Eventually.of_forall fun n ↦ by
            have hcp := hc_pos n l; rw [h1, div_le_iff₀ hcp, add_mul, div_mul_cancel₀ _ hcp.ne']
            linarith [Int.ceil_lt_add_one (R * c n l)])
      have hbox_lim : Tendsto (fun n ↦ ((Finset.Icc (a n) (b n)).card : ℝ) / coordProd (c n))
          atTop (𝓝 ((2 * R) ^ d)) := by
        simpa [Finset.prod_const, Finset.card_fin] using
          (tendsto_finsetProd Finset.univ (fun l _ ↦ hcoord l)).congr fun n ↦ by
            rw [hcard n, coordProd_def]; push_cast; rw [Finset.prod_div_distrib]
      exact (hbox_lim.div hD_lim hCpos.ne').congr fun n ↦ by
        dsimp [Pi.div_apply]; rw [div_div_div_cancel_right₀ (coordProd_pos (hc_pos n)).ne']
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hratio_lim.eventually
      (gt_mem_nhds (lt_add_one ((2 * R) ^ d / volume.real C))))
    let K : ℝ := max ((2 * R) ^ d / volume.real C + 1)
      ((Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
        fun m ↦ ((Finset.Icc (a m) (b m)).card : ℝ) / ((D m).card : ℝ))
    refine ⟨a, b, K, lt_of_lt_of_le (by positivity) (le_max_left _ _), hab, hmono, hsub,
      fun n ↦ ?_, huniv⟩
    rw [← div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr (hD_ne n)))]
    by_cases hn : N ≤ n
    · exact (hN n hn).le.trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun m ↦ ((Finset.Icc (a m) (b m)).card : ℝ) / ((D m).card : ℝ))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have ht_top : TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)) := tendstoCoordAtTop_iff.mpr fun l ↦ by
    have hdiv_top := (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hk_o' l)
        (Eventually.of_forall fun n ↦ div_pos (hk_pos n l) (hc_pos n l)))).congr
      fun n ↦ inv_div (k n l) (c n l)
    rw [tendsto_atTop_atTop]; intro M; obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hdiv_top (M + 1)
    exact ⟨N, fun n hn ↦ by
      have := Nat.lt_floor_add_one (c n l / k n l); have := hN n hn; dsimp [t]; linarith⟩
  have ht_o : IsLittleOCoord (fun n l ↦ (t n l : ℝ)) c := isLittleOCoord_iff.mpr fun l ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (hk_top' l))
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (hc_pos n l).le)
      (Eventually.of_forall fun n ↦ ((div_le_div_of_nonneg_right (Nat.floor_le
        (div_nonneg (hc_pos n l).le (hk_pos n l).le)) (hc_pos n l).le).trans_eq
        (div_div_cancel_left₀ (hc_pos n l).ne')))
  have ht_div_D : Tendsto (fun n ↦ (coordProdNat (t n) : ℝ) / ((D n).card : ℝ)) atTop (𝓝 0) := by
    have hdiv := ((by simpa only [coordProdNat_cast_real] using ht_o.tendsto_coordProd_div :
      Tendsto (fun n ↦ (coordProdNat (t n) : ℝ) / coordProd (c n)) atTop (𝓝 0)).div
      hD_lim hCpos.ne'); rw [zero_div] at hdiv
    exact hdiv.congr fun n ↦ by
      dsimp [Pi.div_apply]; rw [div_div_div_cancel_right₀ (coordProd_pos (hc_pos n)).ne']
  exact ⟨hreg, ht_pos, hx, ht_top, ht_div_D,
    tendsto_boxApproxDiff_scaledLatticeFinset hCb hCint hCfr hc_top ht_pos ht_o x⟩
/-- After shifting past finitely many initial indices `N`, coordinatewise monotone `c_n → ∞` with
`k_n → ∞` and `k_n = o(c_n)` yield scaled Jordan-measurable sets satisfying Assumption 1
(`IsBoxApproxGeometry`) for any admissible shifts `x_n`. -/
theorem exists_shift_isBoxApproxGeometry_scaledLatticeFinset [NeZero d] {C : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    {c k : ℕ → Fin d → ℝ} (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c) :
    ∃ N : ℕ, ∀ (x : ℕ → Fin d → ℝ),
      (∀ n l, 0 < x n l ∧ x n l ≤ (Nat.floor (c (n + N) l / k (n + N) l) : ℝ)) →
      IsBoxApproxGeometry (fun n ↦ scaledLatticeFinset (c (n + N)) C)
        (fun n l ↦ Nat.floor (c (n + N) l / k (n + N) l)) x := by
  have hc_top' := tendstoCoordAtTop_iff.mp hc_top; have hk_top' := tendstoCoordAtTop_iff.mp hk_top
  have hk_o' := isLittleOCoord_iff.mp hk_o
  have hev_c : ∀ᶠ n in atTop, ∀ l, 0 < c n l :=
    eventually_all.mpr fun l ↦ (hc_top' l).eventually_gt_atTop 0
  have hev_k : ∀ᶠ n in atTop, ∀ l, 0 < k n l :=
    eventually_all.mpr fun l ↦ (hk_top' l).eventually_gt_atTop 0
  have hev_D : ∀ᶠ n in atTop, (scaledLatticeFinset (c n) C).Nonempty := by
    filter_upwards [(tendsto_card_scaledLatticeFinset_div hCb hCfr hc_top).eventually
      (lt_mem_nhds (volume_real_pos_of_jordan hCb hCint hCfr)), hev_c] with n hpos hcpos
    have hcard_pos : (0 : ℝ) < ((scaledLatticeFinset (c n) C).card : ℝ) := by
      have := mul_pos hpos (coordProd_pos hcpos)
      rwa [div_mul_cancel₀ _ (coordProd_pos hcpos).ne'] at this
    exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  have hev_t : ∀ᶠ n in atTop, ∀ l, 0 < Nat.floor (c n l / k n l) := eventually_all.mpr fun l ↦ by
    filter_upwards [(hk_o' l).eventually (gt_mem_nhds zero_lt_one),
      (hc_top' l).eventually_gt_atTop 0, (hk_top' l).eventually_gt_atTop 0] with n hlt hcp hkp
    exact Nat.floor_pos.mpr ((one_le_div hkp).mpr ((div_lt_one hcp).mp hlt).le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_c.and (hev_k.and (hev_D.and hev_t)))
  have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  refine ⟨N, fun x hx ↦ isBoxApproxGeometry_scaledLatticeFinset hCb hCint hCfr (fun n ↦ (hN' n).1)
    (fun l m₁ m₂ hm ↦ hc_mono l (Nat.add_le_add_right hm N))
    (tendstoCoordAtTop_iff.mpr fun l ↦ (hc_top' l).comp (tendsto_add_atTop_nat N))
    (fun n ↦ (hN' n).2.1)
    (tendstoCoordAtTop_iff.mpr fun l ↦ (hk_top' l).comp (tendsto_add_atTop_nat N))
    (isLittleOCoord_iff.mpr fun l ↦ (hk_o' l).comp (tendsto_add_atTop_nat N))
    (fun n ↦ (hN' n).2.2.1) (fun n ↦ (hN' n).2.2.2) hx⟩

end ScaledLattice

/-! ### 4. Cluster Boxes `\tilde J_z^{n,k}` and Assumption 3 (`ass:geometry2`) -/

section ClusterBoxes

variable {d : ℕ}
/-- Side-length vector `\tilde t_{n,k}^\ell = c_{n,\ell} / k^{1/d}` for cluster boxes. -/
def clusterSideLength (c : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  fun l ↦ c l / (k : ℝ) ^ ((d : ℝ)⁻¹)
/-- Definitional unfolding of `clusterSideLength`. -/
lemma clusterSideLength_def (c : Fin d → ℝ) (k : ℕ) :
    clusterSideLength c k = fun l ↦ c l / (k : ℝ) ^ ((d : ℝ)⁻¹) := by rfl
/-- Positivity of `clusterSideLength c k` when `∀ l, 0 < c l` and `0 < k`. -/
lemma clusterSideLength_pos {c : Fin d → ℝ} (hc : ∀ l, 0 < c l) {k : ℕ} (hk : 0 < k) (l : Fin d) :
    0 < clusterSideLength c k l :=
  div_pos (hc l) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _)
/-- Product identity `\tilde t_{n,k}^* = c_n^* / k` when `0 < d` and `0 < k`. -/
theorem coordProd_clusterSideLength [NeZero d] (c : Fin d → ℝ) {k : ℕ} (_hk : 0 < k) :
    coordProd (clusterSideLength c k) = coordProd c / (k : ℝ) := by
  rw [coordProd_def, coordProd_def, clusterSideLength_def, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), Real.rpow_one]
/-- Cluster lattice box `\tilde J_z^{n,k} = \tilde t_{n,k} (z + [0, 1)^d) ∩ ℤ^d`. -/
def clusterBox (c : Fin d → ℝ) (k : ℕ) (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun l ↦ ⌈clusterSideLength c k l * (z l : ℝ)⌉)
    (fun l ↦ ⌈clusterSideLength c k l * ((z l : ℝ) + 1)⌉ - 1)
/-- Definitional unfolding of `clusterBox`. -/
lemma clusterBox_def (c : Fin d → ℝ) (k : ℕ) (z : Fin d → ℤ) :
    clusterBox c k z = Finset.Icc (fun l ↦ ⌈clusterSideLength c k l * (z l : ℝ)⌉)
      (fun l ↦ ⌈clusterSideLength c k l * ((z l : ℝ) + 1)⌉ - 1) := by rfl
@[simp, grind =]
lemma mem_clusterBox_iff {c : Fin d → ℝ} {k : ℕ} {z u : Fin d → ℤ} :
    u ∈ clusterBox c k z ↔
      ∀ l, clusterSideLength c k l * (z l : ℝ) ≤ (u l : ℝ) ∧
        (u l : ℝ) < clusterSideLength c k l * ((z l : ℝ) + 1) := by
  simp only [clusterBox_def, Finset.mem_Icc, Pi.le_def, ← forall_and]
  refine forall_congr' fun l ↦ and_congr (Int.ceil_le (α := ℝ)) ?_
  rw [show (u l ≤ ⌈clusterSideLength c k l * ((z l : ℝ) + 1)⌉ - 1) ↔
      u l < ⌈clusterSideLength c k l * ((z l : ℝ) + 1)⌉ by omega, Int.lt_ceil]
/-- Distinct indices `z₁ ≠ z₂` give disjoint cluster boxes `clusterBox c k z₁` and
`clusterBox c k z₂`. -/
theorem pairwise_disjoint_clusterBox (c : Fin d → ℝ) (k : ℕ) :
    Pairwise fun z₁ z₂ ↦ Disjoint (clusterBox c k z₁) (clusterBox c k z₂) := by
  intro z₁ z₂ hne; rw [Finset.disjoint_left]; intro u hu₁ hu₂; apply hne; ext l
  have h1 := mem_clusterBox_iff.mp hu₁ l; have h2 := mem_clusterBox_iff.mp hu₂ l
  have htpos : 0 < clusterSideLength c k l := by linarith [h1.1, h1.2]
  have hz₁ : z₁ l < z₂ l + 1 := by exact_mod_cast (by nlinarith : (z₁ l : ℝ) < (z₂ l : ℝ) + 1)
  have hz₂ : z₂ l < z₁ l + 1 := by exact_mod_cast (by nlinarith : (z₂ l : ℝ) < (z₁ l : ℝ) + 1)
  omega
/-- Each cluster box is nonempty once every coordinate side length is at least `1`. -/
lemma clusterBox_nonempty {c : Fin d → ℝ} {k : ℕ} (h1 : ∀ l, 1 ≤ clusterSideLength c k l)
    (z : Fin d → ℤ) : (clusterBox c k z).Nonempty :=
  ⟨fun l ↦ ⌈clusterSideLength c k l * (z l : ℝ)⌉, mem_clusterBox_iff.mpr fun l ↦
    ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).trans_le (by linarith [h1 l])⟩⟩
/-- Outer cluster box index set `{z ∈ ℤ^d : (\tilde J_z^{n,k} ∩ B).Nonempty}`. -/
def clusterOuterBoxes (c : Fin d → ℝ) (k : ℕ) (B : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := by
  classical exact if ∀ l, 0 < clusterSideLength c k l then
    Finset.image (fun u l ↦ ⌊(u l : ℝ) / clusterSideLength c k l⌋) B else ∅
/-- Definitional unfolding of `clusterOuterBoxes`. -/
lemma clusterOuterBoxes_def (c : Fin d → ℝ) (k : ℕ) (B : Finset (Fin d → ℤ)) :
    clusterOuterBoxes c k B = (by
      classical exact if ∀ l, 0 < clusterSideLength c k l then
        Finset.image (fun u l ↦ ⌊(u l : ℝ) / clusterSideLength c k l⌋) B else ∅) := by rfl
@[simp, grind =]
lemma mem_clusterOuterBoxes_iff {c : Fin d → ℝ} {k : ℕ} (ht : ∀ l, 0 < clusterSideLength c k l)
    {B : Finset (Fin d → ℤ)} {z : Fin d → ℤ} :
    z ∈ clusterOuterBoxes c k B ↔ (clusterBox c k z ∩ B).Nonempty := by
  classical rw [clusterOuterBoxes_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim, Finset.mem_image]
  have hmem (u : Fin d → ℤ) : u ∈ clusterBox c k z ↔
      (fun l ↦ ⌊(u l : ℝ) / clusterSideLength c k l⌋) = z := by
    rw [mem_clusterBox_iff, funext_iff]; refine forall_congr' fun l ↦ ?_
    rw [Int.floor_eq_iff, le_div_iff₀ (ht l), div_lt_iff₀ (ht l)]
    exact and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨fun ⟨u, huB, huz⟩ ↦ ⟨u, Finset.mem_inter.mpr ⟨(hmem u).mpr huz, huB⟩⟩,
    fun ⟨u, hu⟩ ↦ let ⟨huJ, huB⟩ := Finset.mem_inter.mp hu; ⟨u, huB, (hmem u).mp huJ⟩⟩
/-- Inner cluster box index set `{z ∈ ℤ^d : \tilde J_z^{n,k} ⊆ B}` (intersected with
`clusterOuterBoxes c k B` so the index set is always finite). -/
def clusterInnerBoxes (c : Fin d → ℝ) (k : ℕ) (B : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := by
  classical exact (clusterOuterBoxes c k B).filter fun z ↦ clusterBox c k z ⊆ B
/-- Definitional unfolding of `clusterInnerBoxes`. -/
lemma clusterInnerBoxes_def (c : Fin d → ℝ) (k : ℕ) (B : Finset (Fin d → ℤ)) :
    clusterInnerBoxes c k B =
      (by classical exact (clusterOuterBoxes c k B).filter fun z ↦ clusterBox c k z ⊆ B) := by rfl
@[simp, grind =]
lemma mem_clusterInnerBoxes_iff {c : Fin d → ℝ} {k : ℕ} (h1 : ∀ l, 1 ≤ clusterSideLength c k l)
    {B : Finset (Fin d → ℤ)} {z : Fin d → ℤ} :
    z ∈ clusterInnerBoxes c k B ↔ clusterBox c k z ⊆ B := by
  classical simp only [clusterInnerBoxes_def, Finset.mem_filter,
    mem_clusterOuterBoxes_iff fun l ↦ zero_lt_one.trans_le (h1 l)]
  refine ⟨fun h ↦ h.2, fun hsub ↦ ⟨?_, hsub⟩⟩
  obtain ⟨u, hu⟩ := clusterBox_nonempty h1 z; exact ⟨u, Finset.mem_inter.mpr ⟨hu, hsub hu⟩⟩
/-- `clusterInnerBoxes c k B ⊆ clusterOuterBoxes c k B`. -/
lemma clusterInnerBoxes_subset_clusterOuterBoxes (c : Fin d → ℝ) (k : ℕ)
    (B : Finset (Fin d → ℤ)) : clusterInnerBoxes c k B ⊆ clusterOuterBoxes c k B :=
  Finset.filter_subset _ _
/-- Repaired Assumption 3: `B_n ⊆ D_n`, `|B_n| / |D_n| → b ≥ 0`, and if
`b > 0`, then `liminf_n |clusterInnerBoxes| ~ b k` and `limsup_n |clusterOuterBoxes| ~ b k` as
`k → ∞` (stated in `ℝ≥0∞` to rule out unbounded `limsup` without extra side-conditions). -/
def IsClusterBoxGeometry (c : ℕ → Fin d → ℝ) (D B : ℕ → Finset (Fin d → ℤ)) (b : ℝ) : Prop :=
  (∀ n, B n ⊆ D n) ∧ 0 ≤ b ∧
  Tendsto (fun n ↦ ((B n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 b) ∧
  (0 < b →
    Tendsto (fun k : ℕ ↦ Filter.liminf (fun n ↦ ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞))
      atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ ↦ Filter.limsup (fun n ↦ ((clusterOuterBoxes (c n) k (B n)).card : ℝ≥0∞))
      atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1))
/-- Definitional unfolding of `IsClusterBoxGeometry`. -/
lemma isClusterBoxGeometry_def (c : ℕ → Fin d → ℝ) (D B : ℕ → Finset (Fin d → ℤ)) (b : ℝ) :
    IsClusterBoxGeometry c D B b = ((∀ n, B n ⊆ D n) ∧ 0 ≤ b ∧
      Tendsto (fun n ↦ ((B n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 b) ∧ (0 < b →
        Tendsto (fun k : ℕ ↦ Filter.liminf (fun n ↦ ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞))
          atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1) ∧
        Tendsto (fun k : ℕ ↦ Filter.limsup (fun n ↦ ((clusterOuterBoxes (c n) k (B n)).card : ℝ≥0∞))
          atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1))) := by rfl
@[simp, grind =]
lemma isClusterBoxGeometry_iff {c : ℕ → Fin d → ℝ} {D B : ℕ → Finset (Fin d → ℤ)} {b : ℝ} :
    IsClusterBoxGeometry c D B b ↔ (∀ n, B n ⊆ D n) ∧ 0 ≤ b ∧
      Tendsto (fun n ↦ ((B n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 b) ∧ (0 < b →
        Tendsto (fun k : ℕ ↦ Filter.liminf (fun n ↦ ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞))
          atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1) ∧
        Tendsto (fun k : ℕ ↦ Filter.limsup (fun n ↦ ((clusterOuterBoxes (c n) k (B n)).card : ℝ≥0∞))
          atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1)) := by rfl
/-- Literal Assumption 3 from Section 4, which swaps `limsup` and
`liminf` between inner and outer cluster box counts. -/
def IsClusterBoxGeometryLiteral (c : ℕ → Fin d → ℝ) (D B : ℕ → Finset (Fin d → ℤ))
    (b : ℝ) : Prop :=
  (∀ n, B n ⊆ D n) ∧ 0 ≤ b ∧
  Tendsto (fun n ↦ ((B n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 b) ∧
  (0 < b →
    Tendsto (fun k : ℕ ↦ Filter.limsup (fun n ↦ ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞))
      atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ ↦ Filter.liminf (fun n ↦ ((clusterOuterBoxes (c n) k (B n)).card : ℝ≥0∞))
      atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1))
/-- Definitional unfolding of `IsClusterBoxGeometryLiteral`. -/
lemma isClusterBoxGeometryLiteral_def (c : ℕ → Fin d → ℝ) (D B : ℕ → Finset (Fin d → ℤ))
    (b : ℝ) : IsClusterBoxGeometryLiteral c D B b = ((∀ n, B n ⊆ D n) ∧ 0 ≤ b ∧
      Tendsto (fun n ↦ ((B n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 b) ∧ (0 < b →
        Tendsto (fun k : ℕ ↦ Filter.limsup (fun n ↦ ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞))
          atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1) ∧
        Tendsto (fun k : ℕ ↦ Filter.liminf (fun n ↦ ((clusterOuterBoxes (c n) k (B n)).card : ℝ≥0∞))
          atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1))) := by rfl
@[simp, grind =]
lemma isClusterBoxGeometryLiteral_iff {c : ℕ → Fin d → ℝ} {D B : ℕ → Finset (Fin d → ℤ)}
    {b : ℝ} : IsClusterBoxGeometryLiteral c D B b ↔ (∀ n, B n ⊆ D n) ∧ 0 ≤ b ∧
      Tendsto (fun n ↦ ((B n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 b) ∧ (0 < b →
        Tendsto (fun k : ℕ ↦ Filter.limsup (fun n ↦ ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞))
          atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1) ∧
        Tendsto (fun k : ℕ ↦ Filter.liminf (fun n ↦ ((clusterOuterBoxes (c n) k (B n)).card : ℝ≥0∞))
          atTop / ENNReal.ofReal (b * (k : ℝ))) atTop (𝓝 1)) := by rfl
/-- Repaired Assumption 3 (`IsClusterBoxGeometry`) implies the literal version
(`IsClusterBoxGeometryLiteral`). -/
theorem IsClusterBoxGeometry.toLiteral {c : ℕ → Fin d → ℝ} {D B : ℕ → Finset (Fin d → ℤ)}
    {b : ℝ} (h : IsClusterBoxGeometry c D B b) : IsClusterBoxGeometryLiteral c D B b := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun hb ↦ ?_⟩; rcases h.2.2.2 hb with ⟨hin, hout⟩
  have hsub (k n) : ((clusterInnerBoxes (c n) k (B n)).card : ℝ≥0∞) ≤
      ((clusterOuterBoxes (c n) k (B n)).card : ℝ≥0∞) :=
    Nat.cast_le.mpr (Finset.card_le_card (clusterInnerBoxes_subset_clusterOuterBoxes _ _ _))
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hin hout
      (fun k ↦ ENNReal.div_le_div_right Filter.liminf_le_limsup _) (fun k ↦
        ENNReal.div_le_div_right (Filter.limsup_le_limsup (Eventually.of_forall (hsub k))) _),
    tendsto_of_tendsto_of_tendsto_of_le_of_le hin hout (fun k ↦
        ENNReal.div_le_div_right (Filter.liminf_le_liminf (Eventually.of_forall (hsub k))) _)
      (fun k ↦ ENNReal.div_le_div_right Filter.liminf_le_limsup _)⟩

end ClusterBoxes

end Papers.arxiv_2301_10113
