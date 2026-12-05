module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Slobodianiuk, "The set of limits of
   Riemann integral sums of a multifunction and Banach space geometry", arXiv:2308.03178,
   https://arxiv.org/abs/2308.03178. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03178.Defs
public import PaperLib.Analysis.Infratype.Basic
public import PaperLib.Analysis.Infratype.BConvex
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic

import PaperLib.Analysis.Infratype.ApproximationEmbedding
import PaperLib.Analysis.Infratype.RiemannSumConvexity
import PaperLib.Analysis.Infratype.RiemannSumLimit
import TauCeti.Analysis.Normed.Module.BanachMazur

/-!
# Convex Hull Invariance and Convexity of Limit Sets

This module formalizes Section 2 of Slobodianiuk (`arXiv:2308.03178`) on the relation between
`multiLimitSet F` and `multiLimitSet (convMultifunction F)` and the convexity of limit sets:

- Bounded functions into spaces with nontrivial infratype (`theorem 1`), finite-dimensional
  spaces, and Pisier's equivalence between B-convexity and nontrivial infratype.
- Shevchenko's quantitative Hausdorff bound `shevchenko_hausdorffDist_multiSum_le`, equivalence of
  Riemann sum limits along vanishing-mesh partitions (`tendsto_multiSum_iff_tendsto_conv_...`),
  and equality `I(F) = I(conv F)` under nontrivial infratype (`infratype equivalence`).
- Necessity of nontrivial infratype for `∀ F, I(F) = I(conv F)` via inductive `ℓ¹`-block
  extraction and Mazur `ε`-orthogonality
  (`forall_multiLimitSet_conv_eq_iff_hasNontrivialInfratype`).
- Equality `I(F) = I(conv F)` for compact-valued bounded multifunctions in Banach spaces with the
  approximation property (`Compact with approx`), Banach–Alaoglu isometric embedding into a space
  with the approximation property (`Isometric approx embedding`), and general Banach spaces
  (`compact`).
- Convexity of limits for convex-valued multifunctions (`convex function`) and the equivalence
  `I(F) ⊆ I(conv F)` iff all elements of `I(F)` are convex (`theorem 4`).

## Main declarations

- `Papers.arxiv_2308_03178.convex_limitSet_of_hasNontrivialInfratype`
- `Papers.arxiv_2308_03178.finiteDimensional_hasNontrivialInfratype`
- `Papers.arxiv_2308_03178.isBConvex_iff_hasNontrivialInfratype`
- `Papers.arxiv_2308_03178.shevchenko_hausdorffDist_multiSum_le`
- `Papers.arxiv_2308_03178.tendsto_multiSum_iff_tendsto_conv_of_hasNontrivialInfratype`
- `Papers.arxiv_2308_03178.multiLimitSet_convMultifunction_eq_of_hasNontrivialInfratype`
- `Papers.arxiv_2308_03178.forall_multiLimitSet_conv_eq_iff_hasNontrivialInfratype`
- `Papers.arxiv_2308_03178.multiLimitSet_conv_eq_of_hasApproximationProperty`
- `Papers.arxiv_2308_03178.exists_linearIsometry_hasApproximationProperty`
- `Papers.arxiv_2308_03178.multiLimitSet_convMultifunction_eq_of_isCompactValued`
- `Papers.arxiv_2308_03178.convex_of_mem_multiLimitSet_of_isConvexValued`
- `Papers.arxiv_2308_03178.multiLimitSet_subset_conv_iff_forall_convex`

## Source correspondence

Corresponds to `main.tex` (`\label{theorem 1}`, remarks on
finite-dimensional infratype and B-convexity, remarks on partition-wise coincidence and non-B-convex
counterexample, and `\label{theorem 4}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset PaperLib
open scoped BigOperators Pointwise Topology ENNReal

namespace Papers.arxiv_2308_03178

section InfratypeAndBConvex

/-- If a real normed space has nontrivial Pisier infratype and `f : ℝ → E` is bounded on `[0, 1]`,
then `RiemannSum.limitSet f` is convex. -/
theorem convex_limitSet_of_hasNontrivialInfratype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinfra : PaperLib.Infratype.HasNontrivialInfratype E)
    {f : ℝ → E} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    Convex ℝ (RiemannSum.limitSet f) :=
  RiemannSum.convex_limitSet_of_hasNontrivialInfratype hinfra hM

/-- Every finite-dimensional real normed space has nontrivial Pisier infratype. -/
theorem finiteDimensional_hasNontrivialInfratype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    PaperLib.Infratype.HasNontrivialInfratype E :=
  PaperLib.Infratype.hasNontrivialInfratype_of_finiteDimensional ℝ E

/-- A real normed space is B-convex if and only if it has nontrivial Pisier infratype. -/
theorem isBConvex_iff_hasNontrivialInfratype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PaperLib.Infratype.IsBConvex ℝ E ↔ PaperLib.Infratype.HasNontrivialInfratype E :=
  PaperLib.Infratype.isBConvex_iff_hasNontrivialInfratype

/-- **Shevchenko's Hausdorff estimate**: if `E` has infratype `p > 1` with constant `C` and `F` is
a nonempty-valued bounded multifunction on `[0, 1]`, then for every tagged partition `P`,
`d_H(multiSum F P, multiSum (convMultifunction F) P)` is at most
`(2 * C / (2 ^ (1 - 1 / p) - 1)) * multiNormBound F * P.mesh ^ ((p - 1) / p)`. -/
theorem shevchenko_hausdorffDist_multiSum_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p C : ℝ} (hp : 1 < p) (hinfra : PaperLib.Infratype.HasInfratypeWith E p C)
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (P : RiemannSum.TaggedPartition) :
    Metric.hausdorffDist (multiSum F P) (multiSum (convMultifunction F) P) ≤
      (2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) * multiNormBound F *
        P.mesh ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hM0 : 0 ≤ multiNormBound F := multiNormBound_nonneg hne hbdd
  have hdenom : 0 < (2 : ℝ) ^ (1 - 1 / p) - 1 :=
    sub_pos.2 (Real.one_lt_rpow one_lt_two (sub_pos.2 ((div_lt_one hp0).2 hp)))
  have hr_nonneg : 0 ≤ (2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) * multiNormBound F *
      P.mesh ^ ((p - 1) / p) :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith [hinfra.pos]) hdenom.le) hM0)
      (Real.rpow_nonneg P.mesh_pos.le _)
  refine Metric.hausdorffDist_le_of_mem_dist hr_nonneg ?_ ?_
  · intro x hx
    refine ⟨x, ?_, by simpa using hr_nonneg⟩
    rw [← convexHull_multiSum F P]
    exact subset_convexHull ℝ (multiSum F P) hx
  · intro b hb
    obtain ⟨y, hy_mem, rfl⟩ := mem_multiSum_iff.1 hb
    let w : Fin P.size → ℝ := fun i ↦ P.pts i.succ - P.pts i.castSucc
    let A : Fin P.size → Set E := fun i ↦ w i • F (P.tag i)
    let bvec : Fin P.size → E := fun i ↦ w i • y i
    have hA_bdd : ∀ i : Fin P.size, Bornology.IsBounded (A i) := fun i ↦
      isBounded_iff_forall_norm_le.2 ⟨w i * multiNormBound F, by
        rintro _ ⟨x, hx, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (P.sub_pos i).le]
        exact mul_le_mul_of_nonneg_left
          (norm_le_multiNormBound hbdd (P.tag_mem_Icc i) hx) (P.sub_pos i).le⟩
    have hb_mem : ∀ i : Fin P.size, bvec i ∈ convexHull ℝ (A i) := fun i ↦ by
      change w i • y i ∈ convexHull ℝ (w i • F (P.tag i))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (by simpa [convMultifunction_apply] using hy_mem i)
    obtain ⟨avec, ha_mem, ha_bound⟩ :=
      RiemannSum.exists_mem_sum_sub_le_sharp hp hinfra A hA_bdd bvec hb_mem
    have hex : ∀ i : Fin P.size, ∃ z ∈ F (P.tag i), w i • z = avec i := fun i ↦ by
      simpa [A, Set.mem_smul_set] using ha_mem i
    choose z hz_mem hz_eq using hex
    refine ⟨∑ i : Fin P.size, w i • z i, mem_multiSum_iff.2 ⟨z, hz_mem, rfl⟩, ?_⟩
    have hdist_eq : dist (∑ i : Fin P.size, w i • y i) (∑ i : Fin P.size, w i • z i) =
        ‖∑ i : Fin P.size, (avec i - bvec i)‖ := by
      rw [dist_eq_norm, ← norm_neg, neg_sub, ← Finset.sum_sub_distrib]
      exact congrArg norm (Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i])
    have hdiam_le (i : Fin P.size) : Metric.diam (A i) ≤ 2 * w i * multiNormBound F := by
      refine Metric.diam_le_of_forall_dist_le
        (mul_nonneg (mul_nonneg two_pos.le (P.sub_pos i).le) hM0) ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have h1 := norm_le_multiNormBound hbdd (P.tag_mem_Icc i) hx₁
      have h2 := norm_le_multiNormBound hbdd (P.tag_mem_Icc i) hx₂
      have hw_nn : 0 ≤ w i := (P.sub_pos i).le
      calc dist (w i • x₁) (w i • x₂) = ‖w i • x₁ - w i • x₂‖ := dist_eq_norm _ _
        _ ≤ ‖w i • x₁‖ + ‖w i • x₂‖ := norm_sub_le _ _
        _ = w i * ‖x₁‖ + w i * ‖x₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hw_nn]
        _ ≤ 2 * w i * multiNormBound F := by
            have := add_le_add (mul_le_mul_of_nonneg_left h1 hw_nn)
              (mul_le_mul_of_nonneg_left h2 hw_nn)
            linarith
    have hw_sum : ∑ i : Fin P.size, w i ^ p ≤ P.mesh ^ (p - 1) := by
      calc ∑ i : Fin P.size, w i ^ p
          = ∑ i : Fin P.size, w i * w i ^ (p - 1) := Finset.sum_congr rfl fun i _ ↦ by
            have hwi : 0 < w i := P.sub_pos i
            calc w i ^ p = w i ^ (1 + (p - 1)) := by congr 1; ring
              _ = w i * w i ^ (p - 1) := by rw [Real.rpow_add hwi 1 (p - 1), Real.rpow_one]
        _ ≤ ∑ i : Fin P.size, w i * P.mesh ^ (p - 1) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (P.sub_pos i).le (P.sub_le_mesh i) (by linarith))
              (P.sub_pos i).le
        _ = P.mesh ^ (p - 1) := by rw [← Finset.sum_mul, P.sum_sub_eq_one, one_mul]
    have hsum_le : ∑ i : Fin P.size, Metric.diam (A i) ^ p ≤
        (2 * multiNormBound F) ^ p * P.mesh ^ (p - 1) := by
      have hterm (i : Fin P.size) :
          Metric.diam (A i) ^ p ≤ (2 * multiNormBound F) ^ p * w i ^ p :=
        calc Metric.diam (A i) ^ p ≤ (2 * w i * multiNormBound F) ^ p :=
              Real.rpow_le_rpow Metric.diam_nonneg (hdiam_le i) hp0.le
          _ = ((2 * multiNormBound F) * w i) ^ p := by ring_nf
          _ = (2 * multiNormBound F) ^ p * w i ^ p :=
              Real.mul_rpow (by positivity) (P.sub_pos i).le
      calc ∑ i : Fin P.size, Metric.diam (A i) ^ p
          ≤ ∑ i : Fin P.size, (2 * multiNormBound F) ^ p * w i ^ p :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (2 * multiNormBound F) ^ p * ∑ i : Fin P.size, w i ^ p := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * multiNormBound F) ^ p * P.mesh ^ (p - 1) :=
            mul_le_mul_of_nonneg_left hw_sum (Real.rpow_nonneg (by positivity) _)
    have hdiam_sum : (∑ i : Fin P.size, Metric.diam (A i) ^ p) ^ (1 / p) ≤
        (2 * multiNormBound F) * P.mesh ^ ((p - 1) / p) := by
      calc (∑ i : Fin P.size, Metric.diam (A i) ^ p) ^ (1 / p)
          ≤ ((2 * multiNormBound F) ^ p * P.mesh ^ (p - 1)) ^ (1 / p) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
              hsum_le (one_div_nonneg.2 hp0.le)
        _ = ((2 * multiNormBound F) ^ p) ^ (1 / p) * (P.mesh ^ (p - 1)) ^ (1 / p) :=
            Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg P.mesh_pos.le _)
        _ = (2 * multiNormBound F) * P.mesh ^ ((p - 1) / p) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
              ← Real.rpow_mul P.mesh_pos.le, mul_one_div]
    rw [hdist_eq]
    calc ‖∑ i : Fin P.size, (avec i - bvec i)‖
        ≤ (C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) *
            (∑ i : Fin P.size, Metric.diam (A i) ^ p) ^ (1 / p) := ha_bound
      _ ≤ (C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) *
            ((2 * multiNormBound F) * P.mesh ^ ((p - 1) / p)) :=
          mul_le_mul_of_nonneg_left hdiam_sum (div_nonneg hinfra.pos.le hdenom.le)
      _ = (2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) * multiNormBound F *
            P.mesh ^ ((p - 1) / p) := by ring

/-- In a normed space with nontrivial infratype, along any sequence of tagged partitions with
vanishing mesh, the Riemann sums of a bounded nonempty-valued multifunction `F` converge in
Hausdorff distance to `A` if and only if those of `convMultifunction F` do. -/
theorem tendsto_multiSum_iff_tendsto_conv_of_hasNontrivialInfratype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinfra : PaperLib.Infratype.HasNontrivialInfratype E)
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    {P : ℕ → RiemannSum.TaggedPartition}
    (hmesh : Tendsto (fun k ↦ (P k).mesh) atTop (𝓝 0))
    {A : Set E} :
    Tendsto (fun k ↦ Metric.hausdorffDist (multiSum F (P k)) A) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ Metric.hausdorffDist (multiSum (convMultifunction F) (P k)) A)
        atTop (𝓝 0) := by
  obtain ⟨p, hp, hp_infra⟩ := (PaperLib.Infratype.hasNontrivialInfratype_iff).1 hinfra
  obtain ⟨C, hC⟩ := (PaperLib.Infratype.hasInfratype_iff).1 hp_infra
  let K : ℝ := (2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) * multiNormBound F
  have hq : 0 < (p - 1) / p := div_pos (sub_pos.2 hp) (zero_lt_one.trans hp)
  have hpow_zero : Tendsto (fun k ↦ (P k).mesh ^ ((p - 1) / p)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((p - 1) / p)) 0 :=
      (Real.continuous_rpow_const hq.le).continuousAt
    simpa [Function.comp_def, Real.zero_rpow hq.ne'] using hcont.tendsto.comp hmesh
  have hshev_zero : Tendsto (fun k ↦ Metric.hausdorffDist (multiSum F (P k))
      (multiSum (convMultifunction F) (P k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hpow_zero :
        Tendsto (fun k ↦ K * (P k).mesh ^ ((p - 1) / p)) atTop (𝓝 0))
      (fun _ ↦ Metric.hausdorffDist_nonneg)
      (fun k ↦ shevchenko_hausdorffDist_multiSum_le hp hC hne hbdd (P k))
  have hfin : ∀ k : ℕ,
      Metric.hausdorffEDist (multiSum F (P k)) (multiSum (convMultifunction F) (P k)) ≠ ⊤ :=
    fun k ↦ Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (multiSum_nonempty hne (P k)) (multiSum_nonempty hne.conv (P k))
      (multiSum_isBounded hbdd (P k)) (multiSum_isBounded hbdd.conv (P k))
  constructor
  · intro hF
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hshev_zero.add hF) (fun _ ↦ Metric.hausdorffDist_nonneg) (fun k ↦ ?_)
    have hfin' : Metric.hausdorffEDist (multiSum (convMultifunction F) (P k))
        (multiSum F (P k)) ≠ ⊤ := by rw [Metric.hausdorffEDist_comm]; exact hfin k
    calc Metric.hausdorffDist (multiSum (convMultifunction F) (P k)) A
        ≤ Metric.hausdorffDist (multiSum (convMultifunction F) (P k)) (multiSum F (P k)) +
            Metric.hausdorffDist (multiSum F (P k)) A := Metric.hausdorffDist_triangle hfin'
      _ = Metric.hausdorffDist (multiSum F (P k)) (multiSum (convMultifunction F) (P k)) +
            Metric.hausdorffDist (multiSum F (P k)) A := by rw [Metric.hausdorffDist_comm]
  · intro hconv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hshev_zero.add hconv) (fun _ ↦ Metric.hausdorffDist_nonneg)
      (fun k ↦ Metric.hausdorffDist_triangle (hfin k))

/-- If `E` has nontrivial Pisier infratype and `F : ℝ → Set E` is a nonempty-valued bounded
multifunction on `[0, 1]`, then `multiLimitSet F = multiLimitSet (convMultifunction F)`. -/
theorem multiLimitSet_convMultifunction_eq_of_hasNontrivialInfratype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinfra : PaperLib.Infratype.HasNontrivialInfratype E)
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F) :
    multiLimitSet F = multiLimitSet (convMultifunction F) := by
  ext A
  rw [mem_multiLimitSet_iff_hausdorffDist hne hbdd,
    mem_multiLimitSet_iff_hausdorffDist hne.conv hbdd.conv]
  exact ⟨fun ⟨h1, h2, h3, P, hm, hF⟩ ↦ ⟨h1, h2, h3, P, hm,
      (tendsto_multiSum_iff_tendsto_conv_of_hasNontrivialInfratype hinfra hne hbdd hm).1 hF⟩,
    fun ⟨h1, h2, h3, P, hm, hC⟩ ↦ ⟨h1, h2, h3, P, hm,
      (tendsto_multiSum_iff_tendsto_conv_of_hasNontrivialInfratype hinfra hne hbdd hm).2 hC⟩⟩

private def uniformPartition (k : ℕ) : RiemannSum.TaggedPartition where
  size := k + 1
  size_pos := Nat.succ_pos k
  pts := fun j ↦ (j : ℝ) / ((k : ℝ) + 1)
  pts_zero := by simp
  pts_last := by
    simp only [Fin.val_last]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; exact div_self hpos
  strictMono := fun a b hab ↦ div_lt_div_of_pos_right (Nat.cast_lt.2 hab) (by positivity)
  tag := fun i ↦ (i : ℝ) / ((k : ℝ) + 1)
  tag_mem := fun i ↦ ⟨le_rfl, div_le_div_of_nonneg_right
    (by simp only [Fin.val_succ]; exact_mod_cast Nat.le_succ (i : ℕ)) (by positivity)⟩

private lemma tendsto_uniformPartition_mesh :
    Tendsto (fun k ↦ (uniformPartition k).mesh) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (uniformPartition k).mesh_pos.le)
    (fun k ↦ ?_)
  rw [RiemannSum.TaggedPartition.mesh_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  change (((i.succ : ℕ) : ℝ) / ((k : ℝ) + 1) - ((i.castSucc : ℕ) : ℝ) / ((k : ℝ) + 1)) ≤
    1 / ((k : ℝ) + 1)
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring_nf; rfl

private lemma multiSum_const_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) (P : RiemannSum.TaggedPartition) :
    multiSum (convMultifunction (fun _ : ℝ ↦ A)) P = convexHull ℝ A := by
  ext x
  rw [mem_multiSum_iff]
  refine ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ (convex_convexHull ℝ A).sum_mem (fun i _ ↦ (P.sub_pos i).le)
    P.sum_sub_eq_one fun i _ ↦ by simpa [convMultifunction_apply] using hy i,
    fun hx ↦ ⟨fun _ ↦ x, fun i ↦ by simpa [convMultifunction_apply] using hx,
      by rw [← Finset.sum_smul, P.sum_sub_eq_one, one_smul]⟩⟩

private lemma antitone_submodules_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G_seq : ℕ → Submodule ℝ E} (hstep : ∀ k : ℕ, G_seq (k + 1) ≤ G_seq k)
    {m n : ℕ} (hmn : m ≤ n) : G_seq n ≤ G_seq m := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.1 hmn; exact le_rfl
  | succ n ih =>
    rcases Nat.le_succ_iff.1 hmn with h | rfl
    · exact (hstep n).trans (ih h)
    · exact le_rfl

private lemma exists_dist_lt_of_hausdorffDist_lt
    {E : Type*} [NormedAddCommGroup E] {S T : Set E}
    (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hSbdd : Bornology.IsBounded S) (hTbdd : Bornology.IsBounded T)
    {r : ℝ} (hr : 0 < r) (hdist : Metric.hausdorffDist S T < r)
    {x : E} (hx : x ∈ S) :
    ∃ y ∈ T, dist x y < r := by
  have hfin : Metric.hausdorffEDist S T ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hSne hTne hSbdd hTbdd
  have hED : Metric.hausdorffEDist S T < ENNReal.ofReal r := by
    have hsub : Metric.hausdorffEDist S T = ENNReal.ofReal (Metric.hausdorffDist S T) := by
      rw [Metric.hausdorffDist]
      exact (ENNReal.ofReal_toReal hfin).symm
    rw [hsub]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hdist
  obtain ⟨y, hy, hxy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx hED
  exact ⟨y, hy, by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hxy⟩

private lemma block_cast_eq {E : Type*} (x : ∀ m : ℕ, Fin (2 ^ m) → E)
    {m k : ℕ} (h : m = k) (j : Fin (2 ^ m)) :
    x m j = x k (j.cast (by rw [h])) := by
  cases h
  rfl

private lemma exists_counterexample_of_not_hasNontrivialInfratype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ PaperLib.Infratype.HasNontrivialInfratype E) :
    ∃ F : ℝ → Set E, IsNonemptyValued F ∧ IsBoundedMultifunction F ∧
      multiLimitSet F ≠ multiLimitSet (convMultifunction F) := by
  obtain ⟨E_seq, G_seq, -, hblock⟩ :=
    PaperLib.Infratype.exists_lp_one_block_subspaces_of_not_hasNontrivialInfratype ℝ hE
      (fun k ↦ 2 ^ k) (by norm_num : (0 : ℝ) < 1 / 4)
  have hS_exists : ∀ k : ℕ, ∃ S : PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ) ≃L[ℝ] E_seq k,
      ‖(S : PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ) →L[ℝ] E_seq k)‖ *
        ‖(S.symm : E_seq k →L[ℝ] PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ))‖ < 2 := by
    intro k
    obtain ⟨_, ⟨e⟩, _, _, _, hbm, _⟩ := hblock k
    have : Nonempty (E_seq k ≃L[ℝ] PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ)) := ⟨e⟩
    obtain ⟨T, hT⟩ := (TauCeti.banachMazurDist_lt_iff).1 hbm
    exact ⟨T.symm, by simpa [mul_comm] using hT⟩
  choose S hS_norm using hS_exists
  let α : ℕ → ℝ := fun k ↦ ‖(S k).symm.toContinuousLinearMap‖
  let x : ∀ k : ℕ, Fin (2 ^ k) → E :=
    fun k j ↦ α k • ((S k (PiLp.single 1 j (1 : ℝ)) : E_seq k) : E)
  have hα_pos : ∀ k : ℕ, 0 < α k := by
    intro k
    let e0 : PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ) := PiLp.single 1 ⟨0, Nat.two_pow_pos k⟩ 1
    have hle : (1 : ℝ) ≤ α k * ‖S k e0‖ := by
      calc (1 : ℝ) = ‖e0‖ := by simp [e0]
        _ = ‖(S k).symm (S k e0)‖ := by simp
        _ ≤ α k * ‖S k e0‖ := (S k).symm.toContinuousLinearMap.le_opNorm _
    by_contra hle0
    have h0' : α k = 0 := le_antisymm (not_lt.1 hle0) (norm_nonneg _)
    rw [h0', zero_mul] at hle
    linarith
  have hl1_bounds : ∀ (k : ℕ) (c : Fin (2 ^ k) → ℝ),
      (∑ j : Fin (2 ^ k), |c j|) ≤ ‖∑ j : Fin (2 ^ k), c j • x k j‖ ∧
        ‖∑ j : Fin (2 ^ k), c j • x k j‖ ≤ 2 * ∑ j : Fin (2 ^ k), |c j| := by
    intro k c
    let w : PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ) := ∑ j : Fin (2 ^ k), c j • PiLp.single 1 j (1 : ℝ)
    have hw_coord : ∀ l : Fin (2 ^ k), w.ofLp l = c l := fun l ↦ by
      simp [w, Pi.single_apply]
    have hw_norm : ‖w‖ = ∑ j : Fin (2 ^ k), |c j| := by
      rw [PiLp.norm_eq_of_L1]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hw_coord j, Real.norm_eq_abs]
    have hsum_eq : ∑ j : Fin (2 ^ k), c j • x k j = α k • ((S k w : E_seq k) : E) := by
      have h1 : ∑ j : Fin (2 ^ k), c j • x k j =
          ∑ j : Fin (2 ^ k), α k • (c j • ((S k (PiLp.single 1 j (1 : ℝ)) : E_seq k) : E)) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [x]; rw [smul_comm]
      rw [h1, ← Finset.smul_sum]
      congr 1
      have h2 : (S k w : E_seq k) = ∑ j : Fin (2 ^ k), c j • S k (PiLp.single 1 j (1 : ℝ)) := by
        simp only [w]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
      rw [h2, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg (hα_pos k).le]
    change α k * ‖S k w‖ ≥ _ ∧ α k * ‖S k w‖ ≤ _
    refine ⟨?_, ?_⟩
    · rw [← hw_norm]
      calc ‖w‖ = ‖(S k).symm (S k w)‖ := by simp
        _ ≤ α k * ‖S k w‖ := (S k).symm.toContinuousLinearMap.le_opNorm _
    · rw [← hw_norm]
      have hSk := (S k).toContinuousLinearMap.le_opNorm w
      have hmul : α k * ‖(S k).toContinuousLinearMap‖ ≤ 2 := by
        rw [mul_comm]; exact (hS_norm k).le
      calc α k * ‖S k w‖ ≤ α k * (‖(S k).toContinuousLinearMap‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left hSk (hα_pos k).le
        _ = (α k * ‖(S k).toContinuousLinearMap‖) * ‖w‖ := by ring
        _ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg w)
  have hx_mem : ∀ (k : ℕ) (j : Fin (2 ^ k)), x k j ∈ E_seq k := fun k j ↦
    (E_seq k).smul_mem (α k) (S k (PiLp.single 1 j (1 : ℝ))).2
  have hx_norm : ∀ (k : ℕ) (j : Fin (2 ^ k)), ‖x k j‖ ≤ 2 := by
    intro k j
    let c : Fin (2 ^ k) → ℝ := fun i ↦ if i = j then 1 else 0
    have hsum_c : ∑ i : Fin (2 ^ k), c i • x k i = x k j := by simp [c]
    have hnorm_c : ∑ i : Fin (2 ^ k), |c i| = 1 := by
      rw [Finset.sum_eq_single j] <;> simp [c]
    have hup := (hl1_bounds k c).2
    rwa [hsum_c, hnorm_c, mul_one] at hup
  let A : Set E := ⋃ k : ℕ, Set.range (x k)
  let F : ℝ → Set E := fun _ ↦ A
  have hAne : A.Nonempty := ⟨x 0 ⟨0, Nat.two_pow_pos 0⟩,
    Set.mem_iUnion.2 ⟨0, ⟨0, Nat.two_pow_pos 0⟩, rfl⟩⟩
  have hF_ne : IsNonemptyValued F := isNonemptyValued_iff.2 fun _ _ ↦ hAne
  have hA_sub_ball : A ⊆ Metric.closedBall (0 : E) 2 := by
    rintro _ hmem
    obtain ⟨k, j, rfl⟩ := Set.mem_iUnion.1 hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx_norm k j
  have hF_bdd : IsBoundedMultifunction F := (isBoundedMultifunction_iff).2 ⟨2, fun _ _ _ ha ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hA_sub_ball ha⟩
  let K : Set E := closure (convexHull ℝ A)
  have hK_cl : IsClosed K := isClosed_closure
  have hK_ne : K.Nonempty := hAne.convexHull.closure
  have hK_bdd : Bornology.IsBounded K := isBounded_iff_forall_norm_le.2 ⟨2, fun z hz ↦ by
    have hsub : convexHull ℝ A ⊆ Metric.closedBall (0 : E) 2 :=
      convexHull_min hA_sub_ball (convex_closedBall 0 2)
    simpa [Metric.mem_closedBall, dist_zero_right] using
      Metric.isClosed_closedBall.closure_subset (closure_mono hsub hz)⟩
  have hK_conv : K ∈ multiLimitSet (convMultifunction F) := by
    refine mem_multiLimitSet_iff.2 ⟨hK_cl, hK_ne, hK_bdd, uniformPartition,
      tendsto_uniformPartition_mesh, ?_⟩
    have hzero (k : ℕ) :
        Metric.hausdorffEDist (multiSum (convMultifunction F) (uniformPartition k)) K = 0 := by
      rw [multiSum_const_convexHull A]
      exact Metric.hausdorffEDist_self_closure
    simp [hzero]
  have hK_not : K ∉ multiLimitSet F := by
    intro hK_mem
    obtain ⟨P, _, hP_dist⟩ :=
      (mem_multiLimitSet_iff_forall_pos hF_ne hF_bdd hK_cl hK_ne hK_bdd).1 hK_mem
        (1 / 8) (by norm_num)
    let k : ℕ := max 1 (P.size + 1)
    have hk_one : 1 ≤ k := le_max_left 1 _
    have hk_pow : 2 * P.size ≤ 2 ^ k := by
      have h2 : 2 * P.size ≤ 2 ^ (P.size + 1) := by
        calc 2 * P.size ≤ 2 * 2 ^ P.size := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
          _ = 2 ^ (P.size + 1) := by ring
      exact h2.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
    let z : E := ((2 : ℝ) ^ k)⁻¹ • ∑ j : Fin (2 ^ k), x k j
    have hz_mem : z ∈ K := by
      refine subset_closure ?_
      rw [show z = ∑ j : Fin (2 ^ k), ((2 : ℝ) ^ k)⁻¹ • x k j by simp [z, Finset.smul_sum]]
      refine (convex_convexHull ℝ A).sum_mem (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, Finset.card_univ])
        (fun j _ ↦ subset_convexHull ℝ A (Set.mem_iUnion.2 ⟨k, j, rfl⟩))
    obtain ⟨y, hy_mem, hy_dist⟩ := exists_dist_lt_of_hausdorffDist_lt hK_ne
      (multiSum_nonempty hF_ne P) hK_bdd (multiSum_isBounded hF_bdd P)
      (by norm_num : (0 : ℝ) < 1 / 8) (by rw [Metric.hausdorffDist_comm]; exact hP_dist) hz_mem
    have hy_norm_lt : ‖z - y‖ < 1 / 8 := by rwa [dist_eq_norm] at hy_dist
    obtain ⟨a, ha_mem, rfl⟩ := mem_multiSum_iff.1 hy_mem
    have ha_rep : ∀ i : Fin P.size, ∃ (m : ℕ) (j : Fin (2 ^ m)), x m j = a i := fun i ↦ by
      obtain ⟨m, j, hm⟩ := Set.mem_iUnion.1 (ha_mem i)
      exact ⟨m, j, hm⟩
    choose m idx hm_eq using ha_rep
    let w : Fin P.size → ℝ := fun i ↦ P.pts i.succ - P.pts i.castSucc
    let S_lt : Finset (Fin P.size) := Finset.univ.filter fun i ↦ m i < k
    let S_eq : Finset (Fin P.size) := Finset.univ.filter fun i ↦ m i = k
    let S_gt : Finset (Fin P.size) := Finset.univ.filter fun i ↦ k < m i
    let u : E := ∑ i ∈ S_lt, w i • a i
    let v_eq : E := ∑ i ∈ S_eq, w i • a i
    let v_gt : E := ∑ i ∈ S_gt, w i • a i
    have hy_decomp : (∑ i : Fin P.size, w i • a i) = u + v_eq + v_gt := by
      have hdisj12 : Disjoint S_lt S_eq :=
        Finset.disjoint_filter.2 fun i _ hi1 hi2 ↦ hi1.ne hi2
      have hdisj123 : Disjoint (S_lt ∪ S_eq) S_gt := Finset.disjoint_left.2 fun i hi hgt ↦ by
        rcases Finset.mem_union.1 hi with hlt | heq
        · exact (Finset.mem_filter.1 hlt).2.not_gt (Finset.mem_filter.1 hgt).2
        · exact (Finset.mem_filter.1 heq).2.symm.not_lt (Finset.mem_filter.1 hgt).2
      have huniv : S_lt ∪ S_eq ∪ S_gt = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true, S_lt, S_eq, S_gt]; omega
      rw [← huniv, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    have hz_in_Ek : z ∈ E_seq k :=
      (E_seq k).smul_mem _ ((E_seq k).sum_mem fun j _ ↦ hx_mem k j)
    have hveq_in_Ek : v_eq ∈ E_seq k := (E_seq k).sum_mem fun i hi ↦ (E_seq k).smul_mem _ <| by
      have him : m i = k := (Finset.mem_filter.1 hi).2
      rw [← hm_eq i]; exact him ▸ hx_mem (m i) (idx i)
    have hzk_veq_Gk : z - v_eq ∈ G_seq k :=
      (hblock k).2.2.2.2.1 ((E_seq k).sub_mem hz_in_Ek hveq_in_Ek)
    have hu_mem : -u ∈ ⨆ r ≤ k - 1, E_seq r :=
      Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| by
        have him : m i ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_filter.1 hi).2
        have hle : E_seq (m i) ≤ ⨆ r ≤ k - 1, E_seq r := le_iSup₂_of_le (m i) him le_rfl
        rw [← hm_eq i]; exact hle (hx_mem (m i) (idx i)))
    have horth_k : (G_seq k).IsEpsOrthogonal (⨆ r ≤ k - 1, E_seq r) (1 / 4) := by
      have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_one
      rw [← hk_eq]; exact (hblock (k - 1)).2.2.2.2.2.2
    have hbound1 : (3 : ℝ) / 7 * ‖z - v_eq‖ ≤ ‖z - v_eq - u‖ := by
      have hdiv := horth_k.div_mul_norm_le_norm_add (by norm_num) hu_mem hzk_veq_Gk
      have hcoef : (1 - (1 : ℝ) / 4) / (2 - 1 / 4) = 3 / 7 := by norm_num
      have hsum : -u + (z - v_eq) = z - v_eq - u := by abel
      rwa [hcoef, hsum] at hdiv
    have hzk_veq_u_mem : z - v_eq - u ∈ ⨆ r ≤ k, E_seq r := by
      refine Submodule.sub_mem _ ?_ ?_
      · have hle : E_seq k ≤ ⨆ r ≤ k, E_seq r := le_iSup₂_of_le k le_rfl le_rfl
        exact hle ((E_seq k).sub_mem hz_in_Ek hveq_in_Ek)
      · have hle : (⨆ r ≤ k - 1, E_seq r) ≤ ⨆ r ≤ k, E_seq r :=
          iSup_le fun r ↦ iSup_le fun hr ↦ le_iSup₂_of_le r (hr.trans (Nat.sub_le k 1)) le_rfl
        exact hle (neg_mem_iff.1 hu_mem)
    have hvgt_mem : -v_gt ∈ G_seq (k + 1) :=
      Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| by
        have him : k + 1 ≤ m i := (Finset.mem_filter.1 hi).2
        have hEG : E_seq (m i) ≤ G_seq (k + 1) := (hblock (m i)).2.2.2.2.1.trans
          (antitone_submodules_le (fun r ↦ (hblock r).2.2.2.1) him)
        rw [← hm_eq i]; exact hEG (hx_mem (m i) (idx i)))
    have hbound2 : (3 : ℝ) / 4 * ‖z - v_eq - u‖ ≤ ‖z - ∑ i : Fin P.size, w i • a i‖ := by
      have hle := (Submodule.isEpsOrthogonal_iff.1 (hblock k).2.2.2.2.2.2)
        hzk_veq_u_mem hvgt_mem
      have hcoef : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
      have hsum : z - v_eq - u + -v_gt = z - ∑ i : Fin P.size, w i • a i := by
        rw [hy_decomp]; abel
      rwa [hcoef, hsum] at hle
    let jmap : Fin P.size → Fin (2 ^ k) := fun i ↦
      if hi : m i = k then (idx i).cast (by rw [hi]) else ⟨0, Nat.two_pow_pos k⟩
    have hjmap_eq : ∀ i ∈ S_eq, a i = x k (jmap i) := fun i hi ↦ by
      have him : m i = k := (Finset.mem_filter.1 hi).2
      rw [← hm_eq i, block_cast_eq x him (idx i)]
      simp [jmap, him]
    let hit : Finset (Fin (2 ^ k)) := S_eq.image jmap
    have hhit_card : hit.card ≤ P.size :=
      (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin P.size))
    let b : Fin (2 ^ k) → ℝ := fun l ↦ ∑ i ∈ S_eq with jmap i = l, w i
    have hveq_eq : v_eq = ∑ l : Fin (2 ^ k), b l • x k l := by
      have h1 : v_eq = ∑ i ∈ S_eq, w i • x k (jmap i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hjmap_eq i hi]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := jmap)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2], ← Finset.sum_smul]
    have hzv_eq : z - v_eq = ∑ l : Fin (2 ^ k), (((2 : ℝ) ^ k)⁻¹ - b l) • x k l := by
      rw [hveq_eq, show z = ∑ l : Fin (2 ^ k), ((2 : ℝ) ^ k)⁻¹ • x k l by
        simp [z, Finset.smul_sum], ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ (sub_smul _ _ _).symm
    have hzv_ge : (1 : ℝ) / 2 ≤ ‖z - v_eq‖ := by
      have hl1 := (hl1_bounds k (fun l ↦ ((2 : ℝ) ^ k)⁻¹ - b l)).1
      rw [← hzv_eq] at hl1
      have hsub_sum :
          ∑ l ∈ Finset.univ \ hit, (((2 : ℝ) ^ k)⁻¹ : ℝ) ≤
            ∑ l : Fin (2 ^ k), |((2 : ℝ) ^ k)⁻¹ - b l| := by
        calc ∑ l ∈ Finset.univ \ hit, (((2 : ℝ) ^ k)⁻¹ : ℝ)
            = ∑ l ∈ Finset.univ \ hit, |((2 : ℝ) ^ k)⁻¹ - b l| :=
              Finset.sum_congr rfl fun l hl ↦ by
                have hl_not : l ∉ hit := (Finset.mem_sdiff.1 hl).2
                have hb0 : b l = 0 := Finset.sum_eq_zero fun i hi ↦ False.elim <| hl_not <|
                  Finset.mem_image.2 ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
                rw [hb0, sub_zero, abs_of_pos (by positivity)]
          _ ≤ ∑ l : Fin (2 ^ k), |((2 : ℝ) ^ k)⁻¹ - b l| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ abs_nonneg _)
      have hcard_ge : 2 ^ k ≤ 2 * (Finset.univ \ hit).card := by
        have hsdiff : (Finset.univ \ hit).card = 2 ^ k - hit.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hcard_real : (2 : ℝ) ^ k / 2 ≤ ((Finset.univ \ hit).card : ℝ) := by
        have : (2 : ℝ) ^ k ≤ 2 * ((Finset.univ \ hit).card : ℝ) := by exact_mod_cast hcard_ge
        linarith
      calc (1 : ℝ) / 2 = ((2 : ℝ) ^ k / 2) * ((2 : ℝ) ^ k)⁻¹ := by
            have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
        _ ≤ ((Finset.univ \ hit).card : ℝ) * ((2 : ℝ) ^ k)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
        _ = ∑ _ ∈ Finset.univ \ hit, (((2 : ℝ) ^ k)⁻¹ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ‖z - v_eq‖ := hsub_sum.trans hl1
    have htotal : (9 : ℝ) / 56 ≤ ‖z - ∑ i : Fin P.size, w i • a i‖ := by
      calc (9 : ℝ) / 56 = (3 / 4) * ((3 / 7) * (1 / 2)) := by norm_num
        _ ≤ (3 / 4) * ((3 / 7) * ‖z - v_eq‖) := by gcongr
        _ ≤ (3 / 4) * ‖z - v_eq - u‖ := by gcongr
        _ ≤ ‖z - ∑ i : Fin P.size, w i • a i‖ := hbound2
    linarith [htotal, hy_norm_lt]
  exact ⟨F, hF_ne, hF_bdd, fun heq ↦ hK_not (heq ▸ hK_conv)⟩

/-- **Characterization of nontrivial infratype**:
`multiLimitSet F = multiLimitSet (convMultifunction F)` holds for every nonempty-valued bounded
multifunction `F : ℝ → Set E` if and only if `E` has nontrivial Pisier infratype. -/
theorem forall_multiLimitSet_conv_eq_iff_hasNontrivialInfratype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (∀ F : ℝ → Set E, IsNonemptyValued F → IsBoundedMultifunction F →
      multiLimitSet F = multiLimitSet (convMultifunction F)) ↔
      PaperLib.Infratype.HasNontrivialInfratype E := by
  constructor
  · intro hforall
    by_contra hE
    obtain ⟨F, hne, hbdd, hneq⟩ := exists_counterexample_of_not_hasNontrivialInfratype hE
    exact hneq (hforall F hne hbdd)
  · intro hE F hne hbdd
    exact multiLimitSet_convMultifunction_eq_of_hasNontrivialInfratype hE hne hbdd

end InfratypeAndBConvex

section CompactAndConvex

private lemma hausdorffDist_image_clm_le
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : E →L[ℝ] Z)
    {S₁ S₂ : Set E} (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hS₁_bdd : Bornology.IsBounded S₁) (hS₂_bdd : Bornology.IsBounded S₂) :
    Metric.hausdorffDist (L '' S₁) (L '' S₂) ≤ ‖L‖ * Metric.hausdorffDist S₁ S₂ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := Metric.hausdorffDist S₁ S₂ + ε / (‖L‖ + 1)
  have hr_pos : 0 < r :=
    add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg (div_pos hε (by positivity))
  have hr_lt : Metric.hausdorffDist S₁ S₂ < r :=
    lt_add_of_pos_right _ (div_pos hε (by positivity))
  have hdist : Metric.hausdorffDist (L '' S₁) (L '' S₂) ≤ ‖L‖ * r := by
    refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (norm_nonneg L) hr_pos.le) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ :=
        exists_dist_lt_of_hausdorffDist_lt hS₁_ne hS₂_ne hS₁_bdd hS₂_bdd hr_pos hr_lt hx
      refine ⟨L y, ⟨y, hy, rfl⟩, ?_⟩
      calc dist (L x) (L y) = ‖L (x - y)‖ := by rw [dist_eq_norm, map_sub]
        _ ≤ ‖L‖ * dist x y := by rw [dist_eq_norm]; exact L.le_opNorm _
        _ ≤ ‖L‖ * r := mul_le_mul_of_nonneg_left hxy.le (norm_nonneg L)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hyx⟩ := exists_dist_lt_of_hausdorffDist_lt hS₂_ne hS₁_ne hS₂_bdd hS₁_bdd
        hr_pos (by rw [Metric.hausdorffDist_comm]; exact hr_lt) hy
      refine ⟨L x, ⟨x, hx, rfl⟩, ?_⟩
      calc dist (L y) (L x) = ‖L (y - x)‖ := by rw [dist_eq_norm, map_sub]
        _ ≤ ‖L‖ * dist y x := by rw [dist_eq_norm]; exact L.le_opNorm _
        _ ≤ ‖L‖ * r := mul_le_mul_of_nonneg_left hyx.le (norm_nonneg L)
  have hL_lt : ‖L‖ * (ε / (‖L‖ + 1)) < ε := by
    calc ‖L‖ * (ε / (‖L‖ + 1)) = (‖L‖ / (‖L‖ + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) hε
      _ = ε := one_mul ε
  calc Metric.hausdorffDist (L '' S₁) (L '' S₂) ≤ ‖L‖ * r := hdist
    _ = ‖L‖ * Metric.hausdorffDist S₁ S₂ + ‖L‖ * (ε / (‖L‖ + 1)) := by simp only [r, mul_add]
    _ < ‖L‖ * Metric.hausdorffDist S₁ S₂ + ε := by linarith [hL_lt]

private lemma multiLimitSet_subset_of_hasApproximationProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hap : TauCeti.HasApproximationProperty ℝ E)
    {G H : ℝ → Set E}
    (hG_ne : IsNonemptyValued G) (hG_bdd : IsBoundedMultifunction G)
    (hG_tb : ∀ P : RiemannSum.TaggedPartition, TotallyBounded (multiSum G P))
    (hH_ne : IsNonemptyValued H) (hH_bdd : IsBoundedMultifunction H)
    (hcase : (∀ t : ℝ, H t = convMultifunction G t) ∨
      (∀ t : ℝ, G t = convMultifunction H t)) :
    multiLimitSet G ⊆ multiLimitSet H := by
  intro A hA
  obtain ⟨hAcl, hAne, hAbdd, P, hmesh, hED⟩ := mem_multiLimitSet_iff.1 hA
  have hAtb : TotallyBounded A :=
    totallyBounded_of_tendsto_hausdorffEDist (fun k ↦ hG_tb (P k)) hED
  have hAcpt : IsCompact A := isCompact_iff_totallyBounded_isComplete.2 ⟨hAtb, hAcl.isComplete⟩
  have hGD : Tendsto (fun k ↦ Metric.hausdorffDist (multiSum G (P k)) A) atTop (𝓝 0) := by
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hED
    simpa [Metric.hausdorffDist, Function.comp_def, ENNReal.toReal_zero] using h0
  rw [mem_multiLimitSet_iff_hausdorffDist hH_ne hH_bdd]
  refine ⟨hAcl, hAne, hAbdd, P, hmesh, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hT_fin, hT_approx⟩ := (TauCeti.hasApproximationProperty_iff).1 hap A hAcpt δ hδ
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  have hQ_small : ∀ a ∈ A, ‖Q a‖ < δ := fun a ha ↦ by
    simpa [Q, norm_sub_rev] using hT_approx a ha
  let R : Submodule ℝ E := LinearMap.range T.toLinearMap
  have hR_fin : FiniteDimensional ℝ R := Module.Finite.iff_fg.2 hT_fin.fg_range
  have hR_infra : PaperLib.Infratype.HasNontrivialInfratype R :=
    PaperLib.Infratype.hasNontrivialInfratype_of_finiteDimensional ℝ R
  let T_rr : E →L[ℝ] R :=
    T.codRestrict R (fun x ↦ LinearMap.mem_range_self T.toLinearMap x)
  let G_R : ℝ → Set R := fun t ↦ T_rr '' G t
  let H_R : ℝ → Set R := fun t ↦ T_rr '' H t
  let A_R : Set R := T_rr '' A
  have hG_R_tend :
      Tendsto (fun k ↦ Metric.hausdorffDist (multiSum G_R (P k)) A_R) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hGD :
        Tendsto (fun k ↦ ‖T_rr‖ * Metric.hausdorffDist (multiSum G (P k)) A) atTop (𝓝 0))
      (fun _ ↦ Metric.hausdorffDist_nonneg) (fun k ↦ ?_)
    change Metric.hausdorffDist (multiSum (fun t ↦ T_rr.toLinearMap '' G t) (P k)) A_R ≤
      ‖T_rr‖ * Metric.hausdorffDist (multiSum G (P k)) A
    rw [← image_multiSum_linearMap T_rr.toLinearMap G (P k)]
    exact hausdorffDist_image_clm_le T_rr (multiSum_nonempty hG_ne (P k)) hAne
      (multiSum_isBounded hG_bdd (P k)) hAbdd
  have hH_R_tend :
      Tendsto (fun k ↦ Metric.hausdorffDist (multiSum H_R (P k)) A_R) atTop (𝓝 0) := by
    rcases hcase with hHG | hGH
    · have hHR_eq : H_R = convMultifunction G_R := by
        funext t
        change T_rr.toLinearMap '' H t = convMultifunction (fun s ↦ T_rr.toLinearMap '' G s) t
        rw [hHG t]
        exact convMultifunction_image_linearMap T_rr.toLinearMap G t
      rw [hHR_eq]
      exact (tendsto_multiSum_iff_tendsto_conv_of_hasNontrivialInfratype hR_infra
        (hG_ne.image T_rr) (hG_bdd.clm T_rr) hmesh).1 hG_R_tend
    · have hGR_eq : G_R = convMultifunction H_R := by
        funext t
        change T_rr.toLinearMap '' G t = convMultifunction (fun s ↦ T_rr.toLinearMap '' H s) t
        rw [hGH t]
        exact convMultifunction_image_linearMap T_rr.toLinearMap H t
      rw [hGR_eq] at hG_R_tend
      exact (tendsto_multiSum_iff_tendsto_conv_of_hasNontrivialInfratype hR_infra
        (hH_ne.image T_rr) (hH_bdd.clm T_rr) hmesh).2 hG_R_tend
  have hT_H_tend :
      Tendsto (fun k ↦ Metric.hausdorffDist (T '' multiSum H (P k)) (T '' A)) atTop (𝓝 0) := by
    have hcongr : ∀ k : ℕ,
        Metric.hausdorffDist (T '' multiSum H (P k)) (T '' A) =
          Metric.hausdorffDist (multiSum H_R (P k)) A_R := fun k ↦ by
      have himg1 : T '' multiSum H (P k) = Subtype.val '' multiSum H_R (P k) := by
        change T '' multiSum H (P k) =
          Subtype.val '' multiSum (fun t ↦ T_rr.toLinearMap '' H t) (P k)
        rw [← image_multiSum_linearMap T_rr.toLinearMap H (P k)]
        ext y; simp [T_rr]
      have himg2 : T '' A = Subtype.val '' A_R := by ext y; simp [A_R, T_rr]
      rw [himg1, himg2, Metric.hausdorffDist_image isometry_subtype_coe]
    simpa [hcongr] using hH_R_tend
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hGD (δ / (‖Q‖ + 1)) (div_pos hδ (by positivity))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hT_H_tend δ hδ
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hGD_lt : Metric.hausdorffDist (multiSum G (P k)) A < δ / (‖Q‖ + 1) := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using
      hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hTD_lt : Metric.hausdorffDist (T '' multiSum H (P k)) (T '' A) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using
      hN₂ k ((le_max_right N₁ N₂).trans hk)
  have hQ_G_bound : ∀ x ∈ multiSum G (P k), ‖Q x‖ ≤ 2 * δ := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := exists_dist_lt_of_hausdorffDist_lt (multiSum_nonempty hG_ne (P k))
      hAne (multiSum_isBounded hG_bdd (P k)) hAbdd (div_pos hδ (by positivity)) hGD_lt hx
    have hQmul : ‖Q‖ * (δ / (‖Q‖ + 1)) ≤ δ := by
      calc ‖Q‖ * (δ / (‖Q‖ + 1)) = (‖Q‖ / (‖Q‖ + 1)) * δ := by ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).2 (by linarith)) hδ.le
        _ = δ := one_mul δ
    calc ‖Q x‖ = ‖Q (x - a) + Q a‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖Q (x - a)‖ + ‖Q a‖ := norm_add_le _ _
      _ ≤ ‖Q‖ * dist x a + δ := add_le_add
          (by rw [dist_eq_norm]; exact Q.le_opNorm _) (hQ_small a ha).le
      _ ≤ ‖Q‖ * (δ / (‖Q‖ + 1)) + δ := by gcongr
      _ ≤ δ + δ := add_le_add_left hQmul δ
      _ = 2 * δ := by ring
  have hconv_eq : convexHull ℝ (multiSum H (P k)) = convexHull ℝ (multiSum G (P k)) := by
    rcases hcase with hHG | hGH
    · rw [show H = convMultifunction G from funext hHG, ← convexHull_multiSum G (P k),
        (convex_convexHull ℝ (multiSum G (P k))).convexHull_eq]
    · rw [show G = convMultifunction H from funext hGH, ← convexHull_multiSum H (P k),
        (convex_convexHull ℝ (multiSum H (P k))).convexHull_eq]
  have hQ_H_bound : ∀ z ∈ multiSum H (P k), ‖Q z‖ ≤ 2 * δ := by
    intro z hz
    have hz_conv : z ∈ convexHull ℝ (multiSum G (P k)) :=
      hconv_eq ▸ subset_convexHull ℝ (multiSum H (P k)) hz
    have hQz_conv : Q z ∈ convexHull ℝ (Q '' multiSum G (P k)) := by
      change Q.toLinearMap z ∈ convexHull ℝ (Q.toLinearMap '' multiSum G (P k))
      rw [← Q.toLinearMap.image_convexHull]
      exact Set.mem_image_of_mem Q.toLinearMap hz_conv
    have hsub : Q '' multiSum G (P k) ⊆ Metric.closedBall (0 : E) (2 * δ) := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hQ_G_bound x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using
      convexHull_min hsub (convex_closedBall 0 (2 * δ)) hQz_conv
  have hTH_ne := (multiSum_nonempty hH_ne (P k)).image T
  have hTA_ne := hAne.image T
  have hTH_bdd := T.lipschitzWith.isBounded_image (multiSum_isBounded hH_bdd (P k))
  have hTA_bdd := T.lipschitzWith.isBounded_image hAbdd
  have hpair (u v : E) (hTuv : dist (T u) (T v) < δ)
      (hQsum : ‖Q u‖ + ‖Q v‖ ≤ 3 * δ) : dist u v ≤ 4 * δ := by
    have hQ_eq (w : E) : Q w = w - T w := rfl
    have hid : u - v = (T u - T v) + (Q u - Q v) := by rw [hQ_eq u, hQ_eq v]; abel
    calc dist u v = ‖u - v‖ := dist_eq_norm _ _
      _ ≤ ‖T u - T v‖ + ‖Q u - Q v‖ := hid ▸ norm_add_le _ _
      _ ≤ ‖T u - T v‖ + (‖Q u‖ + ‖Q v‖) := add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ δ + 3 * δ := add_le_add (by simpa [dist_eq_norm] using hTuv.le) hQsum
      _ = 4 * δ := by ring
  have hdist_le : Metric.hausdorffDist (multiSum H (P k)) A ≤ 4 * δ := by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro z hz
      obtain ⟨_, ⟨a, ha, rfl⟩, hza⟩ := exists_dist_lt_of_hausdorffDist_lt hTH_ne hTA_ne hTH_bdd
        hTA_bdd hδ hTD_lt (Set.mem_image_of_mem T hz)
      exact ⟨a, ha, hpair z a hza (by linarith [hQ_H_bound z hz, hQ_small a ha])⟩
    · intro a ha
      obtain ⟨_, ⟨z, hz, rfl⟩, haz⟩ := exists_dist_lt_of_hausdorffDist_lt hTA_ne hTH_ne hTA_bdd
        hTH_bdd hδ (by rw [Metric.hausdorffDist_comm]; exact hTD_lt)
        (Set.mem_image_of_mem T ha)
      exact ⟨z, hz, hpair a z haz (by linarith [hQ_small a ha, hQ_H_bound z hz])⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  have h4 : 4 * δ < ε := by dsimp [δ]; linarith
  exact hdist_le.trans_lt h4

/-- If `E` is a real Banach space with the approximation property and `F : ℝ → Set E` is a
compact-valued bounded nonempty-valued multifunction on `[0, 1]`, then
`multiLimitSet F = multiLimitSet (convMultifunction F)`. -/
theorem multiLimitSet_conv_eq_of_hasApproximationProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hap : TauCeti.HasApproximationProperty ℝ E)
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (hcpt : IsCompactValued F) :
    multiLimitSet F = multiLimitSet (convMultifunction F) := by
  have hF_tb : ∀ P : RiemannSum.TaggedPartition, TotallyBounded (multiSum F P) :=
    fun P ↦ (multiSum_isCompact hcpt P).totallyBounded
  have hconv_tb :
      ∀ P : RiemannSum.TaggedPartition, TotallyBounded (multiSum (convMultifunction F) P) :=
    fun P ↦ by
      rw [← convexHull_multiSum F P]
      exact (hF_tb P).convexHull
  exact subset_antisymm
    (multiLimitSet_subset_of_hasApproximationProperty hap hne hbdd hF_tb hne.conv hbdd.conv
      (Or.inl fun _ ↦ rfl))
    (multiLimitSet_subset_of_hasApproximationProperty hap hne.conv hbdd.conv hconv_tb hne hbdd
      (Or.inr fun _ ↦ rfl))

/-- Every real normed space embeds linearly and isometrically into a real Banach space satisfying
the approximation property. -/
theorem exists_linearIsometry_hasApproximationProperty.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : CompleteSpace Z),
      TauCeti.HasApproximationProperty ℝ Z ∧ Nonempty (E →ₗᵢ[ℝ] Z) := by
  obtain ⟨Z, h1, h2, h3, _, hap, hli⟩ :=
    TauCeti.exists_linearIsometry_hasMetricApproximationProperty ℝ E
  exact ⟨Z, h1, h2, h3, hap, hli⟩

/-- In any real Banach space `E`, if `F : ℝ → Set E` is a compact-valued bounded nonempty-valued
multifunction on `[0, 1]`, then `multiLimitSet F = multiLimitSet (convMultifunction F)`. -/
theorem multiLimitSet_convMultifunction_eq_of_isCompactValued
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (hcpt : IsCompactValued F) :
    multiLimitSet F = multiLimitSet (convMultifunction F) := by
  obtain ⟨Z, _, _, _, hap, ⟨T⟩⟩ := exists_linearIsometry_hasApproximationProperty E
  let G : ℝ → Set Z := fun t ↦ T '' F t
  have hG_eq : multiLimitSet G = multiLimitSet (convMultifunction G) :=
    multiLimitSet_conv_eq_of_hasApproximationProperty hap (hne.image T)
      (hbdd.clm T.toContinuousLinearMap) (hcpt.clm T.toContinuousLinearMap)
  have hconv_eq : convMultifunction G = fun t ↦ T '' convMultifunction F t := by
    ext t z
    exact (convMultifunction_image_linearMap T.toLinearMap F t).symm ▸ Iff.rfl
  ext A
  rw [← image_mem_multiLimitSet_iff_of_linearIsometry T F, hG_eq, hconv_eq,
    image_mem_multiLimitSet_iff_of_linearIsometry T (convMultifunction F)]

/-- Every limit set in `multiLimitSet F` of a convex-valued multifunction `F` is convex. -/
theorem convex_of_mem_multiLimitSet_of_isConvexValued
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Set E} (hconv : IsConvexValued F) {A : Set E} (hA : A ∈ multiLimitSet F) :
    Convex ℝ A := by
  obtain ⟨hAcl, _, _, P, -, hED⟩ := mem_multiLimitSet_iff.1 hA
  exact convex_of_tendsto_hausdorffEDist (fun k ↦ multiSum_convex hconv (P k)) hAcl hED

/-- For a nonempty-valued bounded multifunction `F : ℝ → Set E`, `multiLimitSet F` is contained in
`multiLimitSet (convMultifunction F)` if and only if every element of `multiLimitSet F` is
convex. -/
theorem multiLimitSet_subset_conv_iff_forall_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F) :
    multiLimitSet F ⊆ multiLimitSet (convMultifunction F) ↔
      ∀ A ∈ multiLimitSet F, Convex ℝ A := by
  constructor
  · intro hsub A hA
    exact convex_of_mem_multiLimitSet_of_isConvexValued
      (isConvexValued_convMultifunction F) (hsub hA)
  · intro hconv A hA
    obtain ⟨hAcl, hAne, hAbdd, P, hmesh, htend⟩ :=
      (mem_multiLimitSet_iff_hausdorffDist hne hbdd).1 hA
    refine (mem_multiLimitSet_iff_hausdorffDist hne.conv hbdd.conv).2
      ⟨hAcl, hAne, hAbdd, P, hmesh, ?_⟩
    have htend_conv := tendsto_convexHull_of_convex
      (fun k ↦ multiSum_nonempty hne (P k)) (fun k ↦ multiSum_isBounded hbdd (P k))
      hAne hAbdd (hconv A hA) htend
    simpa [convexHull_multiSum] using htend_conv

end CompactAndConvex

end Papers.arxiv_2308_03178

end
