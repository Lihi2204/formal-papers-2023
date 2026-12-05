module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miquel Ortega, Juanjo Rué, Oriol Serra,
   "Product-free sets in the free group", arXiv:2302.03748, https://arxiv.org/abs/2302.03748,
   DOI: https://doi.org/10.1112/mtk.12255. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.CentralTree
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Layer Measures, Upper Asymptotic Density, and Endpoint Subsemigroups

Decidability-free reduced-word and layer-measure infrastructure on `FreeGroup α` and
`FreeSemigroup α` for `kproductfree.tex`:
- Decidability-free reduced words `FG.reducedWord`, length `FG.wordLen`, spheres `FG.sphereSet`,
  balls `FG.ballSet`, layer measure `FG.layerMeasure`, and sphere-product constant
  `FG.layerRatioConst`.
- Relative upper density `FG.relUpperLayerDensity`, upper asymptotic density
  `FG.upperLayerDensity`, and dense subsets `FG.IsDenseSubset`.
- Signed alphabet `FG.signedAlphabet`, endpoint subsemigroups `FG.endpointSubsemigroup`, and
  dense right cones `FG.coneSet`.
- Parallel layer measure `FS.layerMeasure`, upper densities, cancellation, and dense right cones
  `FS.rightCone` on `FreeSemigroup α`.

## Main declarations

- `FG.reducedWord`, `FG.wordLen`, `FG.sphereSet`, `FG.ballSet`.
- `FG.layerMeasure`, `FG.layerMeasure_real_singleton_eq`, `FG.layerRatioConst`,
  `FG.natCard_sphereSet_mul_eq`, `FG.natCard_sphereSet_mul_ne_div_layerRatioConst`,
  `FG.erratum_sphereSet_mul_div_layerRatioConst_fin2`.
- `FG.relUpperLayerDensity`, `FG.upperLayerDensity`, `FG.IsDenseSubset`,
  `FG.upperLayerDensity_eq_limsup_Icc`, `FG.relUpperLayerDensity_eq_limsup_Icc`.
- `FG.signedAlphabet`, `FG.endpointSubsemigroup`, `FG.coneSet`,
  `FG.reducedWord_mul_of_mem_endpointSubsemigroup`, `FG.isDenseSubset_coneSet`.
- `FS.sphereSet`, `FS.ballSet`, `FS.layerMeasure`, `FS.relUpperLayerDensity`,
  `FS.upperLayerDensity`, `FS.IsDenseSubset`, `FS.rightCone`, `FS.isDenseSubset_rightCone`.

## Source correspondence

Corresponds to `kproductfree.tex`:
-  (Section 1): `FG.layerMeasure`,
  `FG.layerMeasure_real_singleton_eq`, `FG.upperLayerDensity`.
-  (Section 2): `FG.signedAlphabet`, `FG.endpointSubsemigroup`,
  `FG.relUpperLayerDensity`, `FG.relUpperLayerDensity_endpointSubsemigroup_diff_singleton_one`.
-  (Section 3, lines 385–388): `FG.layerRatioConst`,
  `FG.natCard_sphereSet_mul_eq`, `FG.natCard_sphereSet_mul_ne_div_layerRatioConst`,
  `FG.erratum_sphereSet_mul_div_layerRatioConst_fin2`, `FG.IsDenseSubset`, `FG.coneSet`,
  `FG.isDenseSubset_coneSet`.
-  (Section 4): `FS.layerMeasure`, `FS.upperLayerDensity`,
  `FS.relUpperLayerDensity`, `FS.rightCone`, `FS.isDenseSubset_rightCone`.

## Formalization notes

- **Case-1 sphere-product factor inversion (`kproductfree.tex`,
  lines 385–388)**: the printed text defines $M = \frac{2|\mathcal{A}|}{2|\mathcal{A}| - 1} > 1$
  and writes $|\mathcal{F}(i)||\mathcal{F}(j)| = |\mathcal{F}(i+j)| / M$ instead of
  $|\mathcal{F}(i)||\mathcal{F}(j)| = M |\mathcal{F}(i+j)|$ (`FG.natCard_sphereSet_mul_eq`).
  The literal printed $1 / M$ identity is refuted for all $i, j \ge 1$ over any finite nonempty
  alphabet by `FG.natCard_sphereSet_mul_ne_div_layerRatioConst` and explicitly on
  `FreeGroup (Fin 2)` (`|\mathcal{A}| = 2 \ge 2`) by
  `FG.erratum_sphereSet_mul_div_layerRatioConst_fin2`. See `Papers/arxiv_2302_03748/README.md`
  (`## Formalization Notes`) and `Papers/arxiv_2302_03748/SemigroupBound.lean` for the downstream
   repair.
-/

@[expose] public section

open scoped ENNReal Pointwise

namespace Papers.arxiv_2302_03748

private lemma sum_smul_dirac_singleton {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (c : X → ℝ≥0∞) (w : X) :
    (MeasureTheory.Measure.sum fun u ↦ c u • MeasureTheory.Measure.dirac u) {w} = c w := by
  classical
  rw [MeasureTheory.Measure.sum_apply _ (DiscreteMeasurableSpace.forall_measurableSet _)]
  have hterm : ∀ u : X, (c u • MeasureTheory.Measure.dirac u) {w} = if u = w then c w else 0 := by
    intro u; rw [FunLike.coe_smul, Pi.smul_apply,
      MeasureTheory.Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _),
      smul_eq_mul, Set.indicator_apply]
    by_cases h : u = w
    · subst h; simp
    · simp [h]
  simp_rw [hterm, tsum_ite_eq]

private lemma measure_lt_top_of_finite_of_singleton {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (hsing : ∀ x : X, μ {x} < ⊤) {W : Set X} (hW : W.Finite) :
    μ W < ⊤ := by
  have heq : W = ⋃ w ∈ hW.toFinset, ({w} : Set X) := by ext x; simp
  exact heq ▸ (MeasureTheory.measure_biUnion_finset_le hW.toFinset _).trans_lt
    (ENNReal.sum_lt_top.mpr fun w _ ↦ hsing w)

private lemma measureReal_coe_finset_eq_sum {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : MeasureTheory.Measure X) (T : Finset X)
    (hsing : ∀ x : X, μ {x} < ⊤) : μ.real (T : Set X) = ∑ x ∈ T, μ.real {x} := by
  have heq : (T : Set X) = ⋃ x ∈ T, ({x} : Set X) := by ext z; simp
  have hd : (T : Set X).PairwiseDisjoint (fun x : X ↦ ({x} : Set X)) :=
    fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
  conv_lhs => rw [heq]
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_biUnion_finset hd
    (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _),
    ENNReal.toReal_sum (fun x _ ↦ (hsing x).ne)]; rfl

private lemma measureReal_coe_finset_of_const {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : MeasureTheory.Measure X) (T : Finset X)
    (hsing : ∀ x : X, μ {x} < ⊤) {c : ℝ} (hc : ∀ x ∈ T, μ.real {x} = c) :
    μ.real (T : Set X) = T.card * c := by
  rw [measureReal_coe_finset_eq_sum μ T hsing, Finset.sum_congr rfl hc, Finset.sum_const,
    nsmul_eq_mul]

private lemma measureReal_ge_card_mul_of_inj {X ι : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : MeasureTheory.Measure X) (hsing : ∀ x : X, μ {x} < ⊤)
    (P : Finset ι) {f : {u // u ∈ P} → X} (hf_inj : Function.Injective f) {S : Set X}
    (hS : S.Finite) (hf_mem : ∀ u, f u ∈ S) {c : ℝ} (hc : ∀ z ∈ S, μ.real {z} = c) :
    (P.card : ℝ) * c ≤ μ.real S := by
  classical
  let T := P.attach.image f
  have hT_sub : (T : Set X) ⊆ S := by
    intro z hz; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hz; exact hf_mem u
  have hle := MeasureTheory.measureReal_mono hT_sub
    (measure_lt_top_of_finite_of_singleton μ hsing hS).ne
  rwa [measureReal_coe_finset_of_const μ T hsing (fun z hz ↦ hc z (hT_sub hz)),
    Finset.card_image_of_injective _ hf_inj, Finset.card_attach] at hle

private lemma sum_Icc_gt_of_shifted_lb {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {L : ℕ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hlb : ∀ r : ℕ, c₀ ≤ f (L + (r + 1))) {n : ℕ} (hn : 2 * L + 2 ≤ n) :
    (c₀ / 2) * ((n : ℝ) + 1) < ∑ i ∈ Finset.Icc 1 n, f i := by
  set K := n - L
  have hsub : ∑ r ∈ Finset.range K, f (L + (r + 1)) ≤ ∑ i ∈ Finset.Icc 1 n, f i := by
    rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hf i)
    intro i hi; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hi ⊢
    obtain ⟨r, hr, rfl⟩ := hi; omega
  have hKlb : (K : ℝ) * c₀ ≤ ∑ r ∈ Finset.range K, f (L + (r + 1)) := by
    simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.range K) ↦ hlb r
  have hK : (n : ℝ) + 2 ≤ 2 * (K : ℝ) := by exact_mod_cast (show n + 2 ≤ 2 * K by omega)
  nlinarith

private lemma measureReal_biUnion_of_discrete {X ι : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : MeasureTheory.Measure X) (hsing : ∀ x : X, μ {x} < ⊤)
    (s : Finset ι) {f : ι → Set X} (hd : (s : Set ι).PairwiseDisjoint f)
    (hf : ∀ i ∈ s, (f i).Finite) : μ.real (⋃ i ∈ s, f i) = ∑ i ∈ s, μ.real (f i) := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_biUnion_finset hd
    (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _),
    ENNReal.toReal_sum (fun i hi ↦ (measure_lt_top_of_finite_of_singleton μ hsing (hf i hi)).ne)]
  rfl

private lemma ball_ratio_cobounded {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (B : ℕ → Set X) (H A : Set X) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ μ.real (A ∩ B n) / μ.real (H ∩ B n)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦
    div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg

private lemma ball_ratio_le_one {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (hsing : ∀ x : X, μ {x} < ⊤) {B : ℕ → Set X} (hB : ∀ n, (B n).Finite) {H A : Set X}
    (hAH : A ⊆ H) (n : ℕ) : μ.real (A ∩ B n) / μ.real (H ∩ B n) ≤ 1 := by
  by_cases hd : μ.real (H ∩ B n) = 0
  · simp [hd]
  · rw [div_le_one (lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm hd))]
    exact MeasureTheory.measureReal_mono (Set.inter_subset_inter_left _ hAH)
      (measure_lt_top_of_finite_of_singleton μ hsing ((hB n).subset Set.inter_subset_right)).ne

private lemma ball_ratio_bounded {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (hsing : ∀ x : X, μ {x} < ⊤) {B : ℕ → Set X} (hB : ∀ n, (B n).Finite) {H A : Set X}
    (hAH : A ⊆ H) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ μ.real (A ∩ B n) / μ.real (H ∩ B n)) :=
  Filter.isBoundedUnder_of ⟨1, ball_ratio_le_one μ hsing hB hAH⟩

private lemma ball_ratio_limsup_nonneg {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (hsing : ∀ x : X, μ {x} < ⊤) {B : ℕ → Set X}
    (hB : ∀ n, (B n).Finite) {H A : Set X} (hAH : A ⊆ H) :
    0 ≤ Filter.limsup (fun n ↦ μ.real (A ∩ B n) / μ.real (H ∩ B n)) Filter.atTop :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun _ ↦
    div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)
    (ball_ratio_bounded μ hsing hB hAH)

private lemma ball_ratio_limsup_le_one {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (hsing : ∀ x : X, μ {x} < ⊤) {B : ℕ → Set X}
    (hB : ∀ n, (B n).Finite) {H A : Set X} (hAH : A ⊆ H) :
    Filter.limsup (fun n ↦ μ.real (A ∩ B n) / μ.real (H ∩ B n)) Filter.atTop ≤ 1 :=
  Filter.limsup_le_of_le (ball_ratio_cobounded μ B H A)
    (Filter.Eventually.of_forall (ball_ratio_le_one μ hsing hB hAH))

private lemma ball_ratio_limsup_mono {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (hsing : ∀ x : X, μ {x} < ⊤) {B : ℕ → Set X} (hB : ∀ n, (B n).Finite) {H A₁ A₂ : Set X}
    (h12 : A₁ ⊆ A₂) (h2H : A₂ ⊆ H) :
    Filter.limsup (fun n ↦ μ.real (A₁ ∩ B n) / μ.real (H ∩ B n)) Filter.atTop ≤
      Filter.limsup (fun n ↦ μ.real (A₂ ∩ B n) / μ.real (H ∩ B n)) Filter.atTop :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
    (MeasureTheory.measureReal_mono (Set.inter_subset_inter_left _ h12)
      (measure_lt_top_of_finite_of_singleton μ hsing ((hB n).subset Set.inter_subset_right)).ne)
    MeasureTheory.measureReal_nonneg)
    (ball_ratio_cobounded μ B H A₁) (ball_ratio_bounded μ hsing hB h2H)

private lemma limsup_le_of_tendsto_sub_zero {u v : ℕ → ℝ} (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n)
    (hub : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (herr : Filter.Tendsto (fun n ↦ v n - u n) Filter.atTop (nhds 0)) :
    Filter.limsup v Filter.atTop ≤ Filter.limsup u Filter.atTop := by
  have heq : v = u + fun n ↦ v n - u n := funext fun n ↦ (add_sub_cancel (u n) (v n)).symm
  exact heq ▸ (limsup_add_le ⟨0, hu⟩ hub herr.isCoboundedUnder_le herr.isBoundedUnder_le).trans_eq
    (by rw [herr.limsup_eq, add_zero])

private lemma limsup_div_eq_of_bdd_diff {a a' b b' : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha' : ∀ n, 0 ≤ a' n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hub : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ a n / b n))
    {C : ℝ} (hdiff : ∀ᶠ n in Filter.atTop, |a' n - a n| ≤ C ∧ |b' n - b n| ≤ C) :
    Filter.limsup (fun n ↦ a' n / b' n) Filter.atTop =
      Filter.limsup (fun n ↦ a n / b n) Filter.atTop := by
  rcases hub with ⟨M, hM⟩; rw [Filter.eventually_map] at hM
  have hub' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ a n / b n) := ⟨M, hM⟩
  set M' : ℝ := max M 0; set C' : ℝ := max C 0
  have hb' : Filter.Tendsto b' Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop] at hb ⊢; intro K
    filter_upwards [hb (K + C'), hdiff] with n hbn ⟨_, hbb'⟩
    linarith [(abs_le.mp hbb').1, le_max_left C 0]
  have herr : Filter.Tendsto (fun n ↦ a' n / b' n - a n / b n) Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun n ↦ C' * (1 + M') / b' n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hb'
    have hbd : ∀ᶠ n in Filter.atTop, |a' n / b' n - a n / b n| ≤ C' * (1 + M') / b' n := by
      filter_upwards [hb.eventually_gt_atTop 0, hb'.eventually_gt_atTop 0, hM, hdiff] with
        n hbn hb'n hubn ⟨ha_abs, hb_abs⟩
      have hid : a' n / b' n - a n / b n = ((a' n - a n) + (a n / b n) * (b n - b' n)) / b' n := by
        field_simp [hbn.ne', hb'n.ne']; ring
      have ha_abs' : |a' n - a n| ≤ C' := ha_abs.trans (le_max_left C 0)
      have hb_abs' : |b n - b' n| ≤ C' := by rw [abs_sub_comm]; exact hb_abs.trans (le_max_left C 0)
      have hub_nn : 0 ≤ a n / b n := div_nonneg (ha n) hbn.le
      have hubM' : a n / b n ≤ M' := hubn.trans (le_max_left M 0)
      rw [hid, abs_div, abs_of_pos hb'n]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg hub_nn]
        nlinarith [abs_nonneg (b n - b' n), le_max_right M 0])) hb'n.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using htop.neg) htop
      (hbd.mono fun _ h ↦ (abs_le.mp h).1) (hbd.mono fun _ h ↦ (abs_le.mp h).2)
  have hu_nn := (hb.eventually_gt_atTop 0).mono fun n hbn ↦ div_nonneg (ha n) hbn.le
  have hv_nn := (hb'.eventually_gt_atTop 0).mono fun n hbn ↦ div_nonneg (ha' n) hbn.le
  have hv_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ a' n / b' n) := by
    have heq : (fun n ↦ a' n / b' n) = (fun n ↦ a n / b n) + fun n ↦ a' n / b' n - a n / b n :=
      funext fun n ↦ (add_sub_cancel _ _).symm
    exact heq ▸ Filter.isBoundedUnder_le_add hub' herr.isBoundedUnder_le
  exact le_antisymm (limsup_le_of_tendsto_sub_zero hu_nn hub' herr)
    (limsup_le_of_tendsto_sub_zero hv_nn hv_bdd (by simpa [neg_sub] using herr.neg))

namespace FG

open _root_.FreeGroup

/-! ### Discrete Measurable Space and Decidability-Free Reduced Words -/

/-- The discrete measurable space structure (`⊤`) on `FreeGroup α`. -/
scoped instance instMeasurableSpace (α : Type*) : MeasurableSpace (FreeGroup α) := ⊤
/-- Every subset of `FreeGroup α` is measurable under `FG.instMeasurableSpace`. -/
scoped instance instDiscreteMeasurableSpace (α : Type*) :
    DiscreteMeasurableSpace (FreeGroup α) :=
  ⟨fun _ ↦ trivial⟩

section ReducedWord
variable {α : Type*}
private lemma toWord_eq_toWord (d₁ d₂ : DecidableEq α) (w : FreeGroup α) :
    @FreeGroup.toWord α d₁ w = @FreeGroup.toWord α d₂ w :=
  (congrArg (@FreeGroup.toWord α d₁) (@FreeGroup.mk_toWord α d₂ w).symm).trans
    (@FreeGroup.IsReduced.reduce_eq α _ d₁ (@FreeGroup.isReduced_toWord α d₂ w))
/-- The unique reduced word representing `w : FreeGroup α`, defined without `[DecidableEq α]`. -/
noncomputable def reducedWord (w : FreeGroup α) : List (α × Bool) := by classical exact w.toWord
/-- The reduced word length of `w : FreeGroup α`, defined without `[DecidableEq α]`. -/
noncomputable def wordLen (w : FreeGroup α) : ℕ := (reducedWord w).length
lemma wordLen_def (w : FreeGroup α) : (wordLen w) = (reducedWord w).length := rfl
@[simp, grind =] theorem reducedWord_eq_toWord [DecidableEq α] (w : FreeGroup α) :
    (reducedWord w) = w.toWord := toWord_eq_toWord _ _ w
@[simp, grind =] theorem wordLen_eq_length_toWord [DecidableEq α] (w : FreeGroup α) :
    (wordLen w) = w.toWord.length := by rw [wordLen_def, reducedWord_eq_toWord]
@[simp] theorem reducedWord_one : (reducedWord (1 : FreeGroup α)) = [] := by classical simp
@[simp] theorem reducedWord_inv (w : FreeGroup α) : (reducedWord w⁻¹) = invRev (reducedWord w) := by
  classical simp
@[simp] theorem reducedWord_of (a : α) : (reducedWord (of a)) = [(a, true)] := by classical simp
/-- Evaluating `FG.reducedWord` on a reduced list recovers that list. -/
theorem reducedWord_mk_of_isReduced {L : List (α × Bool)} (hL : IsReduced L) :
    (reducedWord (mk L)) = L := by classical simp [hL.reduce_eq]
@[simp] theorem mk_reducedWord (w : FreeGroup α) : mk (reducedWord w) = w := by
  classical simp [mk_toWord]
/-- The reduced word `FG.reducedWord w` satisfies `FreeGroup.IsReduced`. -/
theorem isReduced_reducedWord (w : FreeGroup α) : IsReduced (reducedWord w) := by
  classical simpa using isReduced_toWord (x := w)
/-- `FG.reducedWord` is injective. -/
theorem reducedWord_injective : Function.Injective (reducedWord (α := α)) := fun u v h ↦ by
  rw [← mk_reducedWord u, ← mk_reducedWord v, h]
@[simp] theorem wordLen_one : (wordLen (1 : FreeGroup α)) = 0 := by simp [wordLen_def]
@[simp] theorem wordLen_inv (w : FreeGroup α) : (wordLen w⁻¹) = (wordLen w) := by simp [wordLen_def]
@[simp] theorem wordLen_of (a : α) : (wordLen (of a)) = 1 := by simp [wordLen_def]
@[simp] theorem wordLen_eq_zero_iff {w : FreeGroup α} : (wordLen w) = 0 ↔ w = 1 := by
  rw [wordLen_def, List.length_eq_zero_iff, ← reducedWord_one, reducedWord_injective.eq_iff]
private lemma wordLen_pos_iff {w : FreeGroup α} : 0 < (wordLen w) ↔ w ≠ 1 :=
  Nat.pos_iff_ne_zero.trans wordLen_eq_zero_iff.not
/-- Subadditivity of `FG.wordLen` under group multiplication. -/
theorem wordLen_mul_le (u v : FreeGroup α) : (wordLen (u * v)) ≤ (wordLen u) + (wordLen v) := by
  classical simpa only [wordLen_eq_length_toWord, FreeGroup.norm] using norm_mul_le u v
end ReducedWord

/-! ### Spheres, Balls, Layer Measure, and Sphere-Product Identity -/

section SpheresAndBalls
/-- The sphere of elements in `FreeGroup α` of reduced word length `n`. -/
def sphereSet (α : Type*) (n : ℕ) : Set (FreeGroup α) := {w | (wordLen w) = n}
/-- The closed ball of elements in `FreeGroup α` of reduced word length at most `n`. -/
def ballSet (α : Type*) (n : ℕ) : Set (FreeGroup α) := {w | (wordLen w) ≤ n}
lemma sphereSet_def (α : Type*) (n : ℕ) : sphereSet α n = {w | (wordLen w) = n} := rfl
lemma ballSet_def (α : Type*) (n : ℕ) : ballSet α n = {w | (wordLen w) ≤ n} := rfl
@[simp, grind =] lemma mem_sphereSet_iff {α : Type*} {n : ℕ} {w : FreeGroup α} :
    w ∈ sphereSet α n ↔ (wordLen w) = n := Iff.rfl
@[simp, grind =] lemma mem_ballSet_iff {α : Type*} {n : ℕ} {w : FreeGroup α} :
    w ∈ ballSet α n ↔ (wordLen w) ≤ n := Iff.rfl
/-- Bridge identifying `sphereSet` with `FreeGroup.wordSphere` under `[DecidableEq α]`. -/
theorem sphereSet_eq_wordSphere (α : Type*) [DecidableEq α] (n : ℕ) :
    sphereSet α n = wordSphere α n := by ext w; simp
/-- Bridge identifying `ballSet` with `FreeGroup.wordBall` under `[DecidableEq α]`. -/
theorem ballSet_eq_wordBall (α : Type*) [DecidableEq α] (n : ℕ) : ballSet α n = wordBall α n := by
  ext w; simp
@[simp] theorem sphereSet_zero (α : Type*) : sphereSet α 0 = {1} := by ext w; simp
@[simp] theorem ballSet_zero (α : Type*) : ballSet α 0 = {1} := by ext w; simp
/-- Spheres of distinct radii in `FreeGroup α` are disjoint. -/
theorem disjoint_sphereSet {α : Type*} {i j : ℕ} (h : i ≠ j) :
    Disjoint (sphereSet α i) (sphereSet α j) :=
  Set.disjoint_left.mpr fun _ hi hj ↦ h (hi.symm.trans hj)
/-- `ballSet α n` is the union of `sphereSet α i` over `i ∈ Finset.range (n + 1)`. -/
theorem ballSet_eq_biUnion_range (α : Type*) (n : ℕ) :
    ballSet α n = ⋃ i ∈ Finset.range (n + 1), sphereSet α i := by ext w; simp
/-- Every sphere `sphereSet α n` over a finite alphabet is finite. -/
theorem finite_sphereSet (α : Type*) [Finite α] (n : ℕ) : (sphereSet α n).Finite := by
  classical
  let _ := Fintype.ofFinite α
  rw [sphereSet_eq_wordSphere, ← coe_wordSphereFinset]; exact (wordSphereFinset α n).finite_toSet
/-- Every closed ball `ballSet α n` over a finite alphabet is finite. -/
theorem finite_ballSet (α : Type*) [Finite α] (n : ℕ) : (ballSet α n).Finite := by
  classical
  let _ := Fintype.ofFinite α
  rw [ballSet_eq_wordBall, ← coe_wordBallFinset]; exact (wordBallFinset α n).finite_toSet
theorem natCard_sphereSet_zero (α : Type*) : Nat.card (sphereSet α 0) = 1 := by
  rw [sphereSet_zero]; exact Nat.card_unique
/-- Exact cardinality of `sphereSet α (n + 1)` over a finite alphabet `α`. -/
theorem natCard_sphereSet_succ (α : Type*) [Fintype α] (n : ℕ) :
    Nat.card (sphereSet α (n + 1)) = 2 * Fintype.card α * (2 * Fintype.card α - 1) ^ n := by
  classical
  rw [sphereSet_eq_wordSphere, ← coe_wordSphereFinset, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, card_wordSphereFinset_succ]
/-- Every sphere in `FreeGroup α` over a nonempty finite alphabet has positive cardinality. -/
theorem natCard_sphereSet_pos (α : Type*) [Finite α] [Nonempty α] (n : ℕ) :
    0 < Nat.card (sphereSet α n) := by
  let _ := Fintype.ofFinite α
  cases n with
  | zero => simp
  | succ n =>
    rw [natCard_sphereSet_succ]; have : 1 ≤ Fintype.card α := Fintype.card_pos
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
end SpheresAndBalls

section LayerMeasure
/-- Layer measure $\mu$ on `FreeGroup α` assigning mass $|\mathcal{F}(|w|)|^{-1}$ to each $w$. -/
noncomputable def layerMeasure (α : Type*) : MeasureTheory.Measure (FreeGroup α) :=
  MeasureTheory.Measure.sum fun w : FreeGroup α ↦
    ((Nat.card (sphereSet α (wordLen w)) : ℝ≥0∞))⁻¹ • MeasureTheory.Measure.dirac w
lemma layerMeasure_def (α : Type*) :
    layerMeasure α = MeasureTheory.Measure.sum fun w : FreeGroup α ↦
      ((Nat.card (sphereSet α (wordLen w)) : ℝ≥0∞))⁻¹ • MeasureTheory.Measure.dirac w := rfl

section FiniteOnly
variable {α : Type*}
@[simp] theorem layerMeasure_singleton (w : FreeGroup α) :
    layerMeasure α {w} = ((Nat.card (sphereSet α (wordLen w)) : ℝ≥0∞))⁻¹ :=
  sum_smul_dirac_singleton _ w
@[simp] theorem layerMeasure_real_singleton (w : FreeGroup α) :
    (layerMeasure α).real {w} = ((Nat.card (sphereSet α (wordLen w)) : ℝ))⁻¹ := by
  simp [MeasureTheory.measureReal_def]
/-- For $w \ne 1$ over nonempty finite $\alpha$,
$\mu(\{w\}) = \bigl(2|\alpha|(2|\alpha|-1)^{|w|-1}\bigr)^{-1}$. -/
theorem layerMeasure_real_singleton_eq [Fintype α] [Nonempty α] {w : FreeGroup α} (hw : w ≠ 1) :
    (layerMeasure α).real {w} =
      1 / (2 * (Fintype.card α : ℝ) * (2 * (Fintype.card α : ℝ) - 1) ^ ((wordLen w) - 1)) := by
  have hpos : 0 < (wordLen w) := wordLen_pos_iff.mpr hw
  have hge : 1 ≤ 2 * Fintype.card α := by have := Fintype.card_pos (α := α); omega
  rw [layerMeasure_real_singleton, one_div, (Nat.sub_add_cancel hpos).symm, natCard_sphereSet_succ]
  push_cast [Nat.cast_sub hge]; rfl

section WithFinite
variable [Finite α]
private lemma layerMeasure_singleton_lt_top (w : FreeGroup α) : layerMeasure α {w} < ⊤ :=
  (layerMeasure_singleton w).symm ▸ ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr
    (@Nat.card_pos (sphereSet α (wordLen w)) ⟨⟨w, rfl⟩⟩
      (finite_sphereSet α (wordLen w)).to_subtype))
/-- Every finite subset of `FreeGroup α` has strictly finite `layerMeasure`. -/
theorem layerMeasure_lt_top_of_finite {W : Set (FreeGroup α)} (hW : W.Finite) :
    layerMeasure α W < ⊤ :=
  measure_lt_top_of_finite_of_singleton (layerMeasure α) layerMeasure_singleton_lt_top hW
/-- Every finite subset of `FreeGroup α` has non-infinite `layerMeasure`. -/
theorem layerMeasure_ne_top_of_finite {W : Set (FreeGroup α)} (hW : W.Finite) :
    layerMeasure α W ≠ ⊤ := (layerMeasure_lt_top_of_finite hW).ne
/-- On a finite subset $W$, `(layerMeasure α).real W` sums singleton weights over `hW.toFinset`. -/
theorem layerMeasure_real_eq_sum_toFinset {W : Set (FreeGroup α)} (hW : W.Finite) :
    (layerMeasure α).real W = ∑ w ∈ hW.toFinset, (layerMeasure α).real {w} := by
  simpa using
    measureReal_coe_finset_eq_sum (layerMeasure α) hW.toFinset layerMeasure_singleton_lt_top
/-- Finite disjoint union additivity for `(layerMeasure α).real`. -/
theorem layerMeasure_real_union {A B : Set (FreeGroup α)} (hAB : Disjoint A B)
    (hA : A.Finite) (hB : B.Finite) :
    (layerMeasure α).real (A ∪ B) = (layerMeasure α).real A + (layerMeasure α).real B :=
  MeasureTheory.measureReal_union hAB (DiscreteMeasurableSpace.forall_measurableSet _)
    (layerMeasure_ne_top_of_finite hA) (layerMeasure_ne_top_of_finite hB)
/-- Finite pairwise-disjoint indexed union additivity for `(layerMeasure α).real`. -/
theorem layerMeasure_real_biUnion {ι : Type*} (s : Finset ι) {f : ι → Set (FreeGroup α)}
    (hd : (s : Set ι).PairwiseDisjoint f) (hf : ∀ i ∈ s, (f i).Finite) :
    (layerMeasure α).real (⋃ i ∈ s, f i) = ∑ i ∈ s, (layerMeasure α).real (f i) :=
  measureReal_biUnion_of_discrete (layerMeasure α) layerMeasure_singleton_lt_top s hd hf
/-- Monotonicity of `(layerMeasure α).real` under inclusion into a finite set. -/
theorem layerMeasure_real_mono {A B : Set (FreeGroup α)} (hAB : A ⊆ B) (hB : B.Finite) :
    (layerMeasure α).real A ≤ (layerMeasure α).real B :=
  MeasureTheory.measureReal_mono hAB (layerMeasure_ne_top_of_finite hB)
/-- Layer decomposition of `(layerMeasure α).real (A ∩ ballSet α n)` across spheres `0, ..., n`. -/
theorem layerMeasure_real_inter_ballSet (A : Set (FreeGroup α)) (n : ℕ) :
    (layerMeasure α).real (A ∩ ballSet α n) =
      ∑ i ∈ Finset.range (n + 1), (layerMeasure α).real (A ∩ sphereSet α i) := by
  rw [ballSet_eq_biUnion_range, Set.inter_iUnion₂]
  exact layerMeasure_real_biUnion (Finset.range (n + 1))
    (fun _ _ _ _ hij ↦ (disjoint_sphereSet hij).mono Set.inter_subset_right Set.inter_subset_right)
    (fun i _ ↦ (finite_sphereSet α i).subset Set.inter_subset_right)
@[simp] theorem layerMeasure_real_sphereSet [Nonempty α] (n : ℕ) :
    (layerMeasure α).real (sphereSet α n) = 1 := by
  have hfin := finite_sphereSet α n
  have h := measureReal_coe_finset_of_const (layerMeasure α) hfin.toFinset
    layerMeasure_singleton_lt_top (fun w hw ↦ by
      rw [layerMeasure_real_singleton, show (wordLen w) = n from hfin.mem_toFinset.mp hw])
  rw [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq] at h
  exact h.trans (mul_inv_cancel₀ (Nat.cast_pos.mpr (natCard_sphereSet_pos α n)).ne')
@[simp] theorem layerMeasure_real_ballSet [Nonempty α] (n : ℕ) :
    (layerMeasure α).real (ballSet α n) = (n : ℝ) + 1 := by
  rw [← Set.univ_inter (ballSet α n), layerMeasure_real_inter_ballSet]; simp
end WithFinite
end FiniteOnly

/-- The sphere-product constant $M = \frac{2|\alpha|}{2|\alpha| - 1}$ in `FreeGroup α`. -/
noncomputable def layerRatioConst (α : Type*) : ℝ :=
  (2 * (Nat.card α : ℝ)) / (2 * (Nat.card α : ℝ) - 1)
lemma layerRatioConst_def (α : Type*) :
    layerRatioConst α = (2 * (Nat.card α : ℝ)) / (2 * (Nat.card α : ℝ) - 1) := rfl
/-- Bridge identifying `layerRatioConst α` with `Fintype.card α` when `[Fintype α]` is present. -/
theorem layerRatioConst_eq_fintypeCard (α : Type*) [Fintype α] :
    layerRatioConst α = (2 * (Fintype.card α : ℝ)) / (2 * (Fintype.card α : ℝ) - 1) := by
  simp [layerRatioConst_def]
/-- For any nonempty finite alphabet $\alpha$, $1 < \mathrm{layerRatioConst}(\alpha)$. -/
theorem one_lt_layerRatioConst (α : Type*) [Finite α] [Nonempty α] : 1 < layerRatioConst α := by
  let _ := Fintype.ofFinite α
  rw [layerRatioConst_eq_fintypeCard]
  have : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.mpr Fintype.card_pos
  rw [one_lt_div (by linarith)]; linarith
/-- Exact sphere-product identity: $|\mathcal{F}(i)| \cdot |\mathcal{F}(j)| = M |\mathcal{F}(i+j)|$
for $i, j \ge 1$. -/
theorem natCard_sphereSet_mul_eq (α : Type*) [Finite α] [Nonempty α] {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (Nat.card (sphereSet α i) : ℝ) * (Nat.card (sphereSet α j) : ℝ) =
      layerRatioConst α * (Nat.card (sphereSet α (i + j)) : ℝ) := by
  let _ := Fintype.ofFinite α
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi; obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  have hij : i' + 1 + (j' + 1) = (i' + j' + 1) + 1 := by omega
  have hge : 1 ≤ 2 * Fintype.card α := by have := Fintype.card_pos (α := α); omega
  have hden : (2 * (Fintype.card α : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  rw [add_comm 1 i', add_comm 1 j', hij, natCard_sphereSet_succ, natCard_sphereSet_succ,
    natCard_sphereSet_succ, layerRatioConst_eq_fintypeCard]
  push_cast [Nat.cast_sub hge]; rw [pow_succ, pow_add]; field_simp [hden]
/-- Refutation of the printed sphere-product identity
`|\mathcal{F}(i)| \cdot |\mathcal{F}(j)| = |\mathcal{F}(i+j)| / M` at `kproductfree.tex:388`:
since `1 < layerRatioConst α` and `0 < Nat.card (sphereSet α (i + j))`, the exact identity
`natCard_sphereSet_mul_eq` yields `M * C > C / M`. -/
theorem natCard_sphereSet_mul_ne_div_layerRatioConst (α : Type*) [Finite α] [Nonempty α]
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (Nat.card (sphereSet α i) : ℝ) * (Nat.card (sphereSet α j) : ℝ) ≠
      (Nat.card (sphereSet α (i + j)) : ℝ) / layerRatioConst α := by
  rw [natCard_sphereSet_mul_eq α hi hj]
  have hM : 1 < layerRatioConst α := one_lt_layerRatioConst α
  have hC : (0 : ℝ) < Nat.card (sphereSet α (i + j)) :=
    Nat.cast_pos.mpr (natCard_sphereSet_pos α (i + j))
  intro heq
  have hlt1 : (Nat.card (sphereSet α (i + j)) : ℝ) / layerRatioConst α <
      Nat.card (sphereSet α (i + j)) := div_lt_self hC hM
  have hlt2 : (Nat.card (sphereSet α (i + j)) : ℝ) <
      layerRatioConst α * (Nat.card (sphereSet α (i + j)) : ℝ) := lt_mul_of_one_lt_left hC hM
  linarith
/-- Explicit non-abelian Case-1 counterexample on `FreeGroup (Fin 2)` (`|\mathcal{A}| = 2 \ge 2`)
refuting `|\mathcal{F}(i)| \cdot |\mathcal{F}(j)| = |\mathcal{F}(i+j)| / M` at
`kproductfree.tex:385–388`. -/
theorem erratum_sphereSet_mul_div_layerRatioConst_fin2 :
    2 ≤ Nat.card (Fin 2) ∧
      (Nat.card (sphereSet (Fin 2) 1) : ℝ) * (Nat.card (sphereSet (Fin 2) 1) : ℝ) ≠
        (Nat.card (sphereSet (Fin 2) (1 + 1)) : ℝ) / layerRatioConst (Fin 2) :=
  ⟨by simp, natCard_sphereSet_mul_ne_div_layerRatioConst (Fin 2) le_rfl le_rfl⟩
end LayerMeasure

/-! ### Relative Upper Density, Upper Asymptotic Density, and Dense Subsets -/

section UpperDensity
variable {α : Type*}
/-- Relative upper asymptotic density $\bar{d}_{\mathcal{H}}(A)$ under `layerMeasure`. -/
noncomputable def relUpperLayerDensity (H A : Set (FreeGroup α)) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n)) Filter.atTop
/-- Upper asymptotic density $\bar{d}(A)$ under `layerMeasure`. -/
noncomputable def upperLayerDensity (A : Set (FreeGroup α)) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n))
    Filter.atTop
/-- Dense subset predicate on `FreeGroup α`: $\mu(\mathcal{H}_{\le n}) > \delta \mu(B_n)$
eventually for some $\delta > 0$. -/
def IsDenseSubset (H : Set (FreeGroup α)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
    δ * (layerMeasure α).real (ballSet α n) < (layerMeasure α).real (H ∩ ballSet α n)
lemma relUpperLayerDensity_def (H A : Set (FreeGroup α)) :
    relUpperLayerDensity H A = Filter.limsup (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n))
      Filter.atTop := rfl
lemma upperLayerDensity_def (A : Set (FreeGroup α)) :
    upperLayerDensity A = Filter.limsup (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n))
      Filter.atTop := rfl
lemma isDenseSubset_def (H : Set (FreeGroup α)) :
    IsDenseSubset H ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      δ * (layerMeasure α).real (ballSet α n) < (layerMeasure α).real (H ∩ ballSet α n) := Iff.rfl
@[simp] theorem relUpperLayerDensity_univ (A : Set (FreeGroup α)) :
    relUpperLayerDensity Set.univ A = upperLayerDensity A := by
  simp [relUpperLayerDensity_def, upperLayerDensity_def]
/-- Coboundedness guard for `Filter.limsup` in `relUpperLayerDensity`. -/
theorem isCoboundedUnder_relUpperLayerDensity (H A : Set (FreeGroup α)) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n)) :=
  ball_ratio_cobounded (layerMeasure α) (ballSet α) H A
/-- Eventual upper-bound criterion for `relUpperLayerDensity`. -/
theorem relUpperLayerDensity_le_of_eventually_le {H A : Set (FreeGroup α)} {c : ℝ}
    (hle : ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n) ≤ c) :
    relUpperLayerDensity H A ≤ c :=
  Filter.limsup_le_of_le (isCoboundedUnder_relUpperLayerDensity H A) hle
/-- Eventual upper-bound criterion for `upperLayerDensity`. -/
theorem upperLayerDensity_le_of_eventually_le {A : Set (FreeGroup α)} {c : ℝ}
    (hle : ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n) ≤ c) :
    upperLayerDensity A ≤ c := by
  rw [← relUpperLayerDensity_univ]
  exact relUpperLayerDensity_le_of_eventually_le (by simpa only [Set.univ_inter] using hle)

section UpperDensityFinite
variable [Finite α]
/-- Upper-boundedness guard for `Filter.limsup` in `relUpperLayerDensity` when `A ⊆ H`. -/
theorem isBoundedUnder_relUpperLayerDensity {H A : Set (FreeGroup α)} (hAH : A ⊆ H) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n)) :=
  ball_ratio_bounded (layerMeasure α) layerMeasure_singleton_lt_top (finite_ballSet α) hAH
/-- For a dense subset $H$ over a nonempty alphabet, $\mu(H_{\le n}) > 0$ eventually. -/
theorem eventually_layerMeasure_real_inter_ballSet_pos [Nonempty α]
    {H : Set (FreeGroup α)} (hH : IsDenseSubset H) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < (layerMeasure α).real (H ∩ ballSet α n) := by
  obtain ⟨δ, hδ, hev⟩ := hH; refine hev.mono fun n hn ↦ lt_of_lt_of_le ?_ hn.le
  rw [layerMeasure_real_ballSet]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; positivity
/-- For a dense subset $H$ over a nonempty alphabet, $\mu(H_{\le n}) \to +\infty$. -/
theorem tendsto_layerMeasure_real_inter_ballSet_atTop [Nonempty α]
    {H : Set (FreeGroup α)} (hH : IsDenseSubset H) :
    Filter.Tendsto (fun n : ℕ ↦ (layerMeasure α).real (H ∩ ballSet α n))
      Filter.atTop Filter.atTop := by
  obtain ⟨δ, hδ, hev⟩ := hH; rw [Filter.tendsto_atTop]; intro B
  filter_upwards [hev, tendsto_natCast_atTop_atTop.eventually_ge_atTop (B / δ)] with n hn hge
  rw [layerMeasure_real_ballSet] at hn
  have : B ≤ δ * (n : ℝ) := by rwa [div_le_iff₀' hδ] at hge
  linarith
/-- Upper-boundedness guard for `relUpperLayerDensity H A` when `IsDenseSubset H`. -/
theorem isBoundedUnder_relUpperLayerDensity_of_isDenseSubset [Nonempty α]
    {H : Set (FreeGroup α)} (hH : IsDenseSubset H) (A : Set (FreeGroup α)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n)) := by
  obtain ⟨δ, hδ, hev⟩ := hH; refine ⟨1 / δ, Filter.eventually_map.mpr (hev.mono fun n hn ↦ ?_)⟩
  have hb : 0 < (layerMeasure α).real (ballSet α n) := by
    rw [layerMeasure_real_ballSet]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  exact (div_le_div₀ hb.le (layerMeasure_real_mono Set.inter_subset_right (finite_ballSet α n))
    (mul_pos hδ hb) hn.le).trans_eq (by field_simp [hb.ne', hδ.ne'])
/-- Relative upper density is nonnegative when `A ⊆ H`. -/
theorem relUpperLayerDensity_nonneg {H A : Set (FreeGroup α)} (hAH : A ⊆ H) :
    0 ≤ relUpperLayerDensity H A :=
  ball_ratio_limsup_nonneg (layerMeasure α) layerMeasure_singleton_lt_top (finite_ballSet α) hAH
/-- Relative upper density is at most `1` when `A ⊆ H`. -/
theorem relUpperLayerDensity_le_one {H A : Set (FreeGroup α)} (hAH : A ⊆ H) :
    relUpperLayerDensity H A ≤ 1 :=
  ball_ratio_limsup_le_one (layerMeasure α) layerMeasure_singleton_lt_top (finite_ballSet α) hAH
/-- Upper asymptotic density is nonnegative for every subset of `FreeGroup α`. -/
theorem upperLayerDensity_nonneg (A : Set (FreeGroup α)) : 0 ≤ upperLayerDensity A := by
  rw [← relUpperLayerDensity_univ]; exact relUpperLayerDensity_nonneg (Set.subset_univ A)
/-- Upper asymptotic density is at most `1` for every subset of `FreeGroup α`. -/
theorem upperLayerDensity_le_one (A : Set (FreeGroup α)) : upperLayerDensity A ≤ 1 := by
  rw [← relUpperLayerDensity_univ]; exact relUpperLayerDensity_le_one (Set.subset_univ A)
/-- Monotonicity of `relUpperLayerDensity` under inclusion `A ⊆ B ⊆ H`. -/
theorem relUpperLayerDensity_mono {H A B : Set (FreeGroup α)} (hAB : A ⊆ B) (hBH : B ⊆ H) :
    relUpperLayerDensity H A ≤ relUpperLayerDensity H B :=
  ball_ratio_limsup_mono (layerMeasure α) layerMeasure_singleton_lt_top (finite_ballSet α) hAB hBH
/-- Monotonicity of `upperLayerDensity` under set inclusion. -/
theorem upperLayerDensity_mono {A B : Set (FreeGroup α)} (hAB : A ⊆ B) :
    upperLayerDensity A ≤ upperLayerDensity B := by
  rw [← relUpperLayerDensity_univ, ← relUpperLayerDensity_univ]
  exact relUpperLayerDensity_mono hAB (Set.subset_univ B)

private lemma abs_diff_singleton_one_inter_ballSet_le [Nonempty α]
    (X : Set (FreeGroup α)) (n : ℕ) :
    |(layerMeasure α).real ((X \ {1}) ∩ ballSet α n) -
      (layerMeasure α).real (X ∩ ballSet α n)| ≤ 1 := by
  classical
  have hfin : (X ∩ ballSet α n).Finite := (finite_ballSet α n).subset Set.inter_subset_right
  have hle1 := layerMeasure_real_mono
    (Set.inter_subset_inter_left (ballSet α n) (Set.sdiff_subset (s := X) (t := {1}))) hfin
  have hsub : X ∩ ballSet α n ⊆ ((X \ {1}) ∩ ballSet α n) ∪ {1} := fun w ⟨hwX, hwB⟩ ↦
    if hw1 : w = 1 then Or.inr hw1 else Or.inl ⟨⟨hwX, hw1⟩, hwB⟩
  have h1 : (layerMeasure α).real ({1} : Set (FreeGroup α)) = 1 := by
    rw [← sphereSet_zero, layerMeasure_real_sphereSet]
  have hle2 := (layerMeasure_real_mono hsub
    ((hfin.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)).union
      (Set.finite_singleton 1))).trans ((MeasureTheory.measureReal_union_le _ _).trans_eq
        (by rw [h1]))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Removing `{1}` from `A` leaves `relUpperLayerDensity H A` unchanged when `IsDenseSubset H`. -/
theorem relUpperLayerDensity_diff_singleton_one [Nonempty α] {H : Set (FreeGroup α)}
    (hH : IsDenseSubset H) (A : Set (FreeGroup α)) :
    relUpperLayerDensity H (A \ {1}) = relUpperLayerDensity H A :=
  limsup_div_eq_of_bdd_diff
    (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun _ ↦ MeasureTheory.measureReal_nonneg)
    (tendsto_layerMeasure_real_inter_ballSet_atTop hH)
    (isBoundedUnder_relUpperLayerDensity_of_isDenseSubset hH A)
    (Filter.Eventually.of_forall fun n ↦ ⟨abs_diff_singleton_one_inter_ballSet_le A n, by simp⟩)
/-- Removing `{1}` from `H` leaves `relUpperLayerDensity H A` unchanged when `IsDenseSubset H`. -/
theorem relUpperLayerDensity_diff_singleton_one_left [Nonempty α] {H : Set (FreeGroup α)}
    (hH : IsDenseSubset H) (A : Set (FreeGroup α)) :
    relUpperLayerDensity (H \ {1}) A = relUpperLayerDensity H A :=
  limsup_div_eq_of_bdd_diff
    (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun _ ↦ MeasureTheory.measureReal_nonneg)
    (tendsto_layerMeasure_real_inter_ballSet_atTop hH)
    (isBoundedUnder_relUpperLayerDensity_of_isDenseSubset hH A)
    (Filter.Eventually.of_forall fun n ↦ ⟨by simp, abs_diff_singleton_one_inter_ballSet_le H n⟩)

private lemma sum_Icc_sphereSet_eq (X : Set (FreeGroup α)) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (layerMeasure α).real (X ∩ sphereSet α i)) =
      (layerMeasure α).real (X ∩ ballSet α n) - (layerMeasure α).real (X ∩ sphereSet α 0) := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [layerMeasure_real_inter_ballSet, hrange, Finset.sum_insert (by simp)]; ring

private lemma abs_sum_Icc_sub_inter_ballSet_le_one [Nonempty α]
    (X : Set (FreeGroup α)) (n : ℕ) :
    |(∑ i ∈ Finset.Icc 1 n, (layerMeasure α).real (X ∩ sphereSet α i)) -
      (layerMeasure α).real (X ∩ ballSet α n)| ≤ 1 := by
  rw [sum_Icc_sphereSet_eq, sub_sub_cancel_left, abs_neg,
    abs_of_nonneg MeasureTheory.measureReal_nonneg]
  exact (layerMeasure_real_mono Set.inter_subset_right (finite_sphereSet α 0)).trans_eq
    (layerMeasure_real_sphereSet 0)

/-- Over a nonempty finite alphabet, `upperLayerDensity A` equals the `limsup` of the mean sphere
density $\frac{1}{n} \sum_{i=1}^n \mu(A \cap \mathcal{F}(i))$. -/
theorem upperLayerDensity_eq_limsup_Icc [Nonempty α] (A : Set (FreeGroup α)) :
    upperLayerDensity A = Filter.limsup
      (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, (layerMeasure α).real (A ∩ sphereSet α i)) / (n : ℝ))
      Filter.atTop := by
  have hbt : Filter.Tendsto (fun n : ℕ ↦ (layerMeasure α).real (ballSet α n))
      Filter.atTop Filter.atTop := by
    simp_rw [layerMeasure_real_ballSet]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hub : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n ↦ (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n)) := by
    simpa only [Set.univ_inter] using isBoundedUnder_relUpperLayerDensity (Set.subset_univ A)
  exact (limsup_div_eq_of_bdd_diff (fun _ ↦ MeasureTheory.measureReal_nonneg)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg) hbt hub
    (Filter.Eventually.of_forall fun n ↦
      ⟨abs_sum_Icc_sub_inter_ballSet_le_one A n, by rw [layerMeasure_real_ballSet]; norm_num⟩)).symm
/-- For `IsDenseSubset H`, `relUpperLayerDensity H A` equals the `limsup` of positive-layer sums. -/
theorem relUpperLayerDensity_eq_limsup_Icc [Nonempty α] {H : Set (FreeGroup α)}
    (hH : IsDenseSubset H) (A : Set (FreeGroup α)) :
    relUpperLayerDensity H A = Filter.limsup (fun n : ℕ ↦
      (∑ i ∈ Finset.Icc 1 n, (layerMeasure α).real (A ∩ sphereSet α i)) /
        (∑ i ∈ Finset.Icc 1 n, (layerMeasure α).real (H ∩ sphereSet α i))) Filter.atTop :=
  (limsup_div_eq_of_bdd_diff (fun _ ↦ MeasureTheory.measureReal_nonneg)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg)
    (tendsto_layerMeasure_real_inter_ballSet_atTop hH)
    (isBoundedUnder_relUpperLayerDensity_of_isDenseSubset hH A)
    (Filter.Eventually.of_forall fun n ↦
      ⟨abs_sum_Icc_sub_inter_ballSet_le_one A n, abs_sum_Icc_sub_inter_ballSet_le_one H n⟩)).symm
end UpperDensityFinite
end UpperDensity

/-! ### Signed Alphabet, Endpoint Subsemigroups, and Right Cones -/

section EndpointSubsemigroup
/-- The signed alphabet $\mathcal{A} \cup \mathcal{A}^{-1}$ in `FreeGroup α`. -/
def signedAlphabet (α : Type*) : Set (FreeGroup α) :=
  Set.range FreeGroup.of ∪ (Set.range FreeGroup.of)⁻¹
lemma signedAlphabet_def (α : Type*) :
    signedAlphabet α = Set.range FreeGroup.of ∪ (Set.range FreeGroup.of)⁻¹ := rfl

private lemma mem_signedAlphabet_iff_exists_mk {α : Type*} {x : FreeGroup α} :
    x ∈ signedAlphabet α ↔ ∃ p : α × Bool, x = mk [p] := by
  rw [signedAlphabet_def, Set.mem_union, Set.mem_inv, Set.mem_range, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (⟨a, rfl⟩ | ⟨a, ha⟩)
    · exact ⟨(a, true), rfl⟩
    · have hinv := congrArg Inv.inv ha; rw [inv_inv] at hinv
      exact ⟨(a, false), hinv.symm.trans (inv_mk_singleton (a, true))⟩
  · rintro ⟨⟨a, _ | _⟩, rfl⟩
    · exact Or.inr ⟨a, (inv_mk_singleton (a, false)).symm⟩
    · exact Or.inl ⟨a, rfl⟩

/-- The signed alphabet `signedAlphabet α` coincides with the unit sphere `sphereSet α 1`. -/
theorem signedAlphabet_eq_sphereSet_one (α : Type*) : signedAlphabet α = sphereSet α 1 := by
  ext x
  rw [mem_signedAlphabet_iff_exists_mk, mem_sphereSet_iff, wordLen_def, List.length_eq_one_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp ▸ reducedWord_mk_of_isReduced IsReduced.singleton⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, by rw [← mk_reducedWord x, hp]⟩⟩
@[simp] theorem inv_mem_signedAlphabet_iff {α : Type*} {x : FreeGroup α} :
    x⁻¹ ∈ signedAlphabet α ↔ x ∈ signedAlphabet α := by simp [signedAlphabet_eq_sphereSet_one]
/-- Every element of `signedAlphabet α` is distinct from `1`. -/
theorem ne_one_of_mem_signedAlphabet {α : Type*} {x : FreeGroup α} (hx : x ∈ signedAlphabet α) :
    x ≠ 1 := by
  rintro rfl; rw [signedAlphabet_eq_sphereSet_one, mem_sphereSet_iff, wordLen_one] at hx
  exact zero_ne_one hx
/-- Every element `x ∈ signedAlphabet α` has a unique single-letter reduced word `[p]`. -/
theorem existsUnique_reducedWord_singleton_of_mem_signedAlphabet {α : Type*} {x : FreeGroup α}
    (hx : x ∈ signedAlphabet α) : ∃! p : α × Bool, (reducedWord x) = [p] := by
  rw [signedAlphabet_eq_sphereSet_one, mem_sphereSet_iff, wordLen_def, List.length_eq_one_iff] at hx
  obtain ⟨p, hp⟩ := hx; exact ⟨p, hp, fun _ hq ↦ List.singleton_injective (hq.symm.trans hp)⟩

/-- The endpoint subsemigroup $\mathcal{G} = \mathcal{F}^{xy}$ of words in `FreeGroup α` equal to
`1` or having reduced word beginning with `reducedWord x` and ending with `reducedWord y`. -/
def endpointSubsemigroup {α : Type*} (x y : FreeGroup α) : Set (FreeGroup α) :=
  {w : FreeGroup α | w = 1 ∨ (reducedWord x <+: reducedWord w ∧ reducedWord y <:+ reducedWord w)}
lemma endpointSubsemigroup_def {α : Type*} (x y : FreeGroup α) :
    endpointSubsemigroup x y = {w : FreeGroup α |
      w = 1 ∨ (reducedWord x <+: reducedWord w ∧ reducedWord y <:+ reducedWord w)} := rfl
@[simp, grind =] lemma mem_endpointSubsemigroup_iff {α : Type*} {x y w : FreeGroup α} :
    w ∈ endpointSubsemigroup x y ↔
      w = 1 ∨ (reducedWord x <+: reducedWord w ∧ reducedWord y <:+ reducedWord w) := Iff.rfl
/-- The identity element `1` belongs to `endpointSubsemigroup x y`. -/
theorem one_mem_endpointSubsemigroup {α : Type*} (x y : FreeGroup α) :
    (1 : FreeGroup α) ∈ endpointSubsemigroup x y := Or.inl rfl
/-- For $x, y \in \mathcal{A} \cup \mathcal{A}^{-1}$, $x \in \mathcal{F}^{xy} \iff x = y$. -/
theorem self_mem_endpointSubsemigroup_iff {α : Type*} {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) :
    x ∈ endpointSubsemigroup x y ↔ x = y := by
  obtain ⟨px, hpx, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
  obtain ⟨py, hpy, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hy
  refine ⟨?_, fun h ↦ h ▸ Or.inr ⟨List.prefix_rfl, List.suffix_rfl⟩⟩
  rintro (rfl | ⟨-, hsuf⟩)
  · exact absurd rfl (ne_one_of_mem_signedAlphabet hx)
  · rw [hpx, hpy] at hsuf; obtain ⟨t, ht⟩ := hsuf
    have ht_nil : t = [] := by have := congrArg List.length ht; simpa using this
    subst ht_nil; exact reducedWord_injective (by simpa [hpx, hpy] using ht.symm)

private lemma letter_ne_inv_of_ne_inv {α : Type*} {x y : FreeGroup α} {px py : α × Bool}
    (hpx : (reducedWord x) = [px]) (hpy : (reducedWord y) = [py]) (hxy : x ≠ y⁻¹) :
    px ≠ (py.1, !py.2) := fun heq ↦
  hxy (reducedWord_injective (by rw [hpx, reducedWord_inv, hpy, heq]; rfl))
private lemma isReduced_pair_of_ne_inv {α : Type*} {a b : α × Bool} (hab : b ≠ (a.1, !a.2)) :
    a.1 = b.1 → a.2 = b.2 := fun h1 ↦ by
  rcases a with ⟨a₁, _ | _⟩ <;> rcases b with ⟨b₁, _ | _⟩ <;> simp_all

/-- Multiplication in `endpointSubsemigroup x y` when $x, y \in \mathcal{A} \cup \mathcal{A}^{-1}$
and $x \ne y^{-1}$ has no cancellation: `reducedWord (u * v) = reducedWord u ++ reducedWord v`. -/
theorem reducedWord_mul_of_mem_endpointSubsemigroup {α : Type*} {x y u v : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hu : u ∈ endpointSubsemigroup x y) (hv : v ∈ endpointSubsemigroup x y) :
    (reducedWord (u * v)) = (reducedWord u) ++ (reducedWord v) := by
  rcases hu with rfl | ⟨_, hu_suf⟩
  · simp
  rcases hv with rfl | ⟨hv_pref, _⟩
  · simp
  obtain ⟨px, hpx, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
  obtain ⟨py, hpy, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hy
  have hpxy := letter_ne_inv_of_ne_inv hpx hpy hxy
  rw [hpy] at hu_suf; rw [hpx] at hv_pref; obtain ⟨l₁, hl₁⟩ := hu_suf; obtain ⟨l₂, hl₂⟩ := hv_pref
  have hred : IsReduced ((reducedWord u) ++ (reducedWord v)) := by
    refine List.isChain_append.mpr ⟨isReduced_reducedWord u, isReduced_reducedWord v, ?_⟩
    intro a ha b hb
    rw [← hl₁, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      Option.mem_def, Option.some.injEq] at ha
    rw [← hl₂, List.singleton_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha hb; exact isReduced_pair_of_ne_inv hpxy
  rw [show u * v = mk ((reducedWord u) ++ (reducedWord v)) by
    rw [← mul_mk, mk_reducedWord, mk_reducedWord], reducedWord_mk_of_isReduced hred]
/-- Length additivity `wordLen (u * v) = wordLen u + wordLen v` on `endpointSubsemigroup x y`. -/
theorem wordLen_mul_of_mem_endpointSubsemigroup {α : Type*} {x y u v : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hu : u ∈ endpointSubsemigroup x y) (hv : v ∈ endpointSubsemigroup x y) :
    (wordLen (u * v)) = (wordLen u) + (wordLen v) := by
  simp only [wordLen_def, reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy hu hv,
    List.length_append]
/-- Closure of `endpointSubsemigroup x y` under multiplication when $x \ne y^{-1}$. -/
theorem mul_mem_endpointSubsemigroup {α : Type*} {x y u v : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hu : u ∈ endpointSubsemigroup x y) (hv : v ∈ endpointSubsemigroup x y) :
    u * v ∈ endpointSubsemigroup x y := by
  rcases eq_or_ne u 1 with rfl | hu1
  · simpa using hv
  rcases eq_or_ne v 1 with rfl | hv1
  · simpa using hu
  refine Or.inr ?_; rw [reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy hu hv]
  exact ⟨(hu.resolve_left hu1).1.trans (List.prefix_append _ _),
    (hv.resolve_left hv1).2.trans (List.suffix_append _ _)⟩
/-- Pointwise multiplication closure $\mathcal{G} \cdot \mathcal{G} \subseteq \mathcal{G}$. -/
theorem endpointSubsemigroup_mul_subset {α : Type*} {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹) :
    endpointSubsemigroup x y * endpointSubsemigroup x y ⊆ endpointSubsemigroup x y := by
  rintro _ ⟨u, hu, v, hv, rfl⟩; exact mul_mem_endpointSubsemigroup hx hy hxy hu hv

/-- The right cone $w\mathcal{G} = \{w\} \cdot \mathrm{endpointSubsemigroup}(x, y)$. -/
def coneSet {α : Type*} (x y w : FreeGroup α) : Set (FreeGroup α) :=
  {w} * endpointSubsemigroup x y
lemma coneSet_def {α : Type*} (x y w : FreeGroup α) :
    coneSet x y w = {w} * endpointSubsemigroup x y := rfl
@[simp, grind =] lemma mem_coneSet_iff {α : Type*} {x y w z : FreeGroup α} :
    z ∈ coneSet x y w ↔ ∃ g ∈ endpointSubsemigroup x y, w * g = z := by
  rw [coneSet_def, Set.singleton_mul, Set.mem_image]
/-- Every element $w$ belongs to its own right cone `coneSet x y w`. -/
theorem self_mem_coneSet {α : Type*} (x y w : FreeGroup α) : w ∈ coneSet x y w :=
  mem_coneSet_iff.mpr ⟨1, one_mem_endpointSubsemigroup x y, mul_one w⟩
@[simp] theorem coneSet_one {α : Type*} (x y : FreeGroup α) :
    coneSet x y 1 = endpointSubsemigroup x y := by ext z; simp
/-- When $w \in \mathcal{G}$ and $x \ne y^{-1}$, $w\mathcal{G} \subseteq \mathcal{G}$. -/
theorem coneSet_subset_endpointSubsemigroup {α : Type*} {x y w : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw : w ∈ endpointSubsemigroup x y) : coneSet x y w ⊆ endpointSubsemigroup x y := by
  rintro _ ⟨_, rfl, g, hg, rfl⟩; exact mul_mem_endpointSubsemigroup hx hy hxy hw hg
/-- Multiplication closure $(w\mathcal{G}) \cdot (w\mathcal{G}) \subseteq w\mathcal{G}$ for
$w \in \mathcal{G}$ when $x \ne y^{-1}$. -/
theorem coneSet_mul_subset {α : Type*} {x y w : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw : w ∈ endpointSubsemigroup x y) : coneSet x y w * coneSet x y w ⊆ coneSet x y w := by
  rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  obtain ⟨g₁, hg₁, rfl⟩ := mem_coneSet_iff.mp hz₁; obtain ⟨g₂, hg₂, rfl⟩ := mem_coneSet_iff.mp hz₂
  refine mem_coneSet_iff.mpr ⟨g₁ * (w * g₂), mul_mem_endpointSubsemigroup hx hy hxy hg₁
    (mul_mem_endpointSubsemigroup hx hy hxy hw hg₂), ?_⟩
  dsimp only; simp only [mul_assoc]
/-- Nested cone inclusion $(w w')\mathcal{G} \subseteq w\mathcal{G}$ for $w' \in \mathcal{G}$. -/
theorem coneSet_mul_subset_coneSet {α : Type*} {x y w w' : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw' : w' ∈ endpointSubsemigroup x y) : coneSet x y (w * w') ⊆ coneSet x y w := by
  rintro _ ⟨_, rfl, g, hg, rfl⟩
  exact mem_coneSet_iff.mpr
    ⟨w' * g, mul_mem_endpointSubsemigroup hx hy hxy hw' hg, (mul_assoc w w' g).symm⟩

private lemma mem_eq_head_of_subsingleton {α : Type*} [Subsingleton α] {p : α × Bool}
    {t : List (α × Bool)} (hred : IsReduced (p :: t)) : ∀ s ∈ p :: t, s = p := by
  induction t generalizing p with
  | nil => simp
  | cons d t ih =>
    have hd : d = p := Prod.ext (Subsingleton.elim d.1 p.1)
      ((isReduced_cons_cons.mp hred).1 (Subsingleton.elim p.1 d.1)).symm
    subst hd; rintro s hs; rcases List.mem_cons.mp hs with rfl | hs'
    · rfl
    · exact ih (isReduced_cons_cons.mp hred).2 s hs'

private lemma exists_bridge_letter {α : Type*} [Finite α] {px py : α × Bool}
    (hpxy : px ≠ (py.1, !py.2)) {L : List (α × Bool)} (hL : IsReduced L) (hpref : [px] <+: L) :
    ∃ b : α × Bool, IsReduced (L ++ [b, py]) := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨t, rfl⟩ := hpref; have hne : px :: t ≠ [] := List.cons_ne_nil _ _
  set c := (px :: t).getLast hne
  suffices ∃ b : α × Bool, b ≠ (c.1, !c.2) ∧ b ≠ (py.1, !py.2) by
    obtain ⟨b, hbc, hbpy⟩ := this
    refine ⟨b, List.isChain_append.mpr ⟨hL,
      List.isChain_cons_cons.mpr ⟨isReduced_pair_of_ne_inv fun h ↦ hbpy ?_,
        List.isChain_singleton _⟩, ?_⟩⟩
    · rcases b with ⟨_, _ | _⟩ <;> rcases py with ⟨_, _ | _⟩ <;> simp_all
    · intro a ha d hd
      rw [List.singleton_append, List.getLast?_eq_some_getLast hne, Option.mem_def,
        Option.some.injEq] at ha
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
      subst ha hd; exact isReduced_pair_of_ne_inv hbc
  by_cases hcard : 2 ≤ Fintype.card α
  · let S : Finset (α × Bool) := {(c.1, !c.2), (py.1, !py.2)}
    have hlt : S.card < (Finset.univ : Finset (α × Bool)).card := by
      have : S.card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; omega
    obtain ⟨b, -, hbS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hbS
    exact ⟨b, hbS.1, hbS.2⟩
  · have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hc_eq : c = px := mem_eq_head_of_subsingleton hL c (List.getLast_mem hne)
    refine ⟨py, ?_, by rcases py with ⟨_, _ | _⟩ <;> simp⟩
    rw [hc_eq]; intro h; apply hpxy
    rcases px with ⟨a₁, _ | _⟩ <;> rcases py with ⟨a₂, _ | _⟩ <;> simp_all

/-- Every right cone $w\mathcal{G} = \mathrm{coneSet}(x, y, w)$ with
$x, y \in \mathcal{A} \cup \mathcal{A}^{-1}$, $x \ne y^{-1}$, and $w \in \mathcal{G}$ is dense. -/
theorem isDenseSubset_coneSet {α : Type*} [Finite α] [Nonempty α] {x y w : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw : w ∈ endpointSubsemigroup x y) : IsDenseSubset (coneSet x y w) := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨px, hpx, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
  obtain ⟨py, hpy, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hy
  have hpxy := letter_ne_inv_of_ne_inv hpx hpy hxy
  have hx_tw : x.toWord = [px] := by rw [← reducedWord_eq_toWord, hpx]
  have hq1 : 1 ≤ Fintype.card α := Fintype.card_pos
  have h2q1 : 0 < 2 * Fintype.card α - 1 := by omega
  set c₀ : ℝ :=
    (2 * (Fintype.card α : ℝ) * ((2 * Fintype.card α - 1 : ℕ) : ℝ) ^ ((wordLen w) + 2))⁻¹
  have hc₀ : 0 < c₀ := by positivity
  have hsphere_lb : ∀ r : ℕ, c₀ ≤
      (layerMeasure α).real (coneSet x y w ∩ sphereSet α ((wordLen w) + 2 + (r + 1))) := fun r ↦ by
    set P := (wordSphereFinset α (x.toWord.length + r)).filter fun u ↦ x.toWord <+: u.toWord
    have hP_card : P.card = (2 * Fintype.card α - 1) ^ r :=
      card_wordSphereFinset_filter_prefix α (ne_one_of_mem_signedAlphabet hx) r
    choose b hb using fun u (hu : u ∈ P) ↦
      exists_bridge_letter hpxy isReduced_toWord (hx_tw ▸ (Finset.mem_filter.mp hu).2)
    let f : {u // u ∈ P} → FreeGroup α := fun u ↦ w * mk (u.1.toWord ++ [b u.1 u.2, py])
    have hf_mem : ∀ u : {u // u ∈ P},
        f u ∈ coneSet x y w ∩ sphereSet α ((wordLen w) + 2 + (r + 1)) := fun ⟨u, hu⟩ ↦ by
      have hu_len : u.toWord.length = 1 + r := by
        have := (Finset.mem_filter.mp hu).1; rwa [mem_wordSphereFinset_iff, hx_tw] at this
      have hg_rw : reducedWord (mk (u.toWord ++ [b u hu, py])) = u.toWord ++ [b u hu, py] :=
        reducedWord_mk_of_isReduced (hb u hu)
      have hg_mem : mk (u.toWord ++ [b u hu, py]) ∈ endpointSubsemigroup x y := Or.inr <| by
        rw [hpx, hpy, hg_rw]
        exact ⟨(hx_tw ▸ (Finset.mem_filter.mp hu).2).trans (List.prefix_append _ _),
          ⟨u.toWord ++ [b u hu], by simp [List.append_assoc]⟩⟩
      refine ⟨mem_coneSet_iff.mpr ⟨_, hg_mem, rfl⟩, ?_⟩
      dsimp only [f]; rw [mem_sphereSet_iff,
        wordLen_mul_of_mem_endpointSubsemigroup hx hy hxy hw hg_mem, wordLen_def, wordLen_def,
        hg_rw, List.length_append, hu_len, List.length_cons, List.length_singleton]; omega
    have hf_inj : Function.Injective f := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq ↦ Subtype.ext <| by
      have hrw := congrArg reducedWord (mul_left_cancel heq)
      rw [reducedWord_mk_of_isReduced (hb u₁ hu₁), reducedWord_mk_of_isReduced (hb u₂ hu₂)] at hrw
      have hlen₁ : u₁.toWord.length = 1 + r := by
        have := (Finset.mem_filter.mp hu₁).1; rwa [mem_wordSphereFinset_iff, hx_tw] at this
      have hlen₂ : u₂.toWord.length = 1 + r := by
        have := (Finset.mem_filter.mp hu₂).1; rwa [mem_wordSphereFinset_iff, hx_tw] at this
      have htake := congrArg (List.take (1 + r)) hrw
      rw [List.take_left' hlen₁, List.take_left' hlen₂] at htake; exact toWord_injective htake
    have hle := measureReal_ge_card_mul_of_inj (layerMeasure α) layerMeasure_singleton_lt_top P
      hf_inj ((finite_sphereSet α _).subset Set.inter_subset_right) hf_mem (fun z hz ↦ by
        rw [layerMeasure_real_singleton, show (wordLen z) = (wordLen w) + 2 + (r + 1) from hz.2])
    have hcs : Nat.card (sphereSet α ((wordLen w) + 2 + (r + 1))) =
        2 * Fintype.card α * (2 * Fintype.card α - 1) ^ ((wordLen w) + 2 + r) := by
      rw [show wordLen w + 2 + (r + 1) = (wordLen w + 2 + r) + 1 by omega,
        natCard_sphereSet_succ]
    rw [hP_card, hcs] at hle; refine le_trans (le_of_eq ?_) hle; simp only [c₀]; push_cast
    have hden1 : (Fintype.card α : ℝ) ≠ 0 := by positivity
    have hden2 : ((2 * Fintype.card α - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hden1, hden2]; simp only [pow_add]
  refine ⟨c₀ / 2, half_pos hc₀,
    Filter.eventually_atTop.mpr ⟨2 * ((wordLen w) + 2) + 2, fun n hn ↦ ?_⟩⟩
  rw [layerMeasure_real_ballSet]
  refine (sum_Icc_gt_of_shifted_lb
    (f := fun i ↦ (layerMeasure α).real (coneSet x y w ∩ sphereSet α i))
    (fun _ ↦ MeasureTheory.measureReal_nonneg) hc₀ hsphere_lb hn).trans_le ?_
  rw [sum_Icc_sphereSet_eq]; linarith [MeasureTheory.measureReal_nonneg (μ := layerMeasure α)
    (s := coneSet x y w ∩ sphereSet α 0)]
/-- Every endpoint subsemigroup $\mathcal{F}^{xy}$ with $x, y \in \mathcal{A} \cup \mathcal{A}^{-1}$
and $x \ne y^{-1}$ is a dense subset of `FreeGroup α`. -/
theorem isDenseSubset_endpointSubsemigroup {α : Type*} [Finite α] [Nonempty α]
    {x y : FreeGroup α} (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹) :
    IsDenseSubset (endpointSubsemigroup x y) := by
  rw [← coneSet_one x y]; exact isDenseSubset_coneSet hx hy hxy (one_mem_endpointSubsemigroup x y)
/-- Relative upper density in $\mathcal{F}^{xy} \setminus \{1\}$ coincides with relative upper
density in $\mathcal{F}^{xy}$ whenever $x, y \in \mathcal{A} \cup \mathcal{A}^{-1}$ and
$x \ne y^{-1}$. -/
theorem relUpperLayerDensity_endpointSubsemigroup_diff_singleton_one
    {α : Type*} [Finite α] [Nonempty α] {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (S : Set (FreeGroup α)) :
    relUpperLayerDensity (endpointSubsemigroup x y \ {1}) S =
      relUpperLayerDensity (endpointSubsemigroup x y) S :=
  relUpperLayerDensity_diff_singleton_one_left (isDenseSubset_endpointSubsemigroup hx hy hxy) S
end EndpointSubsemigroup

end FG

/-! ### Free Semigroup Layer Measure, Upper Density, and Right Cones -/

namespace FS

open _root_.FreeSemigroup

/-- The discrete measurable space structure (`⊤`) on `FreeSemigroup α`. -/
scoped instance instMeasurableSpace (α : Type*) : MeasurableSpace (FreeSemigroup α) := ⊤
/-- Every subset of `FreeSemigroup α` is measurable under `FS.instMeasurableSpace`. -/
scoped instance instDiscreteMeasurableSpace (α : Type*) :
    DiscreteMeasurableSpace (FreeSemigroup α) :=
  ⟨fun _ ↦ trivial⟩

private def toList {α : Type*} (w : FreeSemigroup α) : List α := w.head :: w.tail
private lemma toList_mul {α : Type*} (u v : FreeSemigroup α) :
    toList (u * v) = toList u ++ toList v := rfl
private lemma length_pos {α : Type*} (w : FreeSemigroup α) : 0 < w.length := Nat.succ_pos _
private lemma toList_injective {α : Type*} : Function.Injective (toList (α := α)) := by
  rintro ⟨a₁, l₁⟩ ⟨a₂, l₂⟩ h; injection h with ha hl; subst ha hl; rfl

/-- `FreeSemigroup α` satisfies both left and right multiplicative cancellation. -/
scoped instance instIsCancelMul (α : Type*) : IsCancelMul (FreeSemigroup α) where
  mul_left_cancel _ _ _ h :=
    toList_injective (List.append_cancel_left (by simpa only [toList_mul] using congrArg toList h))
  mul_right_cancel _ _ _ h :=
    toList_injective (List.append_cancel_right (by simpa only [toList_mul] using congrArg toList h))

/-- The sphere of words in `FreeSemigroup α` of length `n`. -/
def sphereSet (α : Type*) (n : ℕ) : Set (FreeSemigroup α) := {w | w.length = n}
/-- The closed ball of words in `FreeSemigroup α` of length at most `n`. -/
def ballSet (α : Type*) (n : ℕ) : Set (FreeSemigroup α) := {w | w.length ≤ n}
lemma sphereSet_def (α : Type*) (n : ℕ) : sphereSet α n = {w | w.length = n} := rfl
lemma ballSet_def (α : Type*) (n : ℕ) : ballSet α n = {w | w.length ≤ n} := rfl
@[simp, grind =] lemma mem_sphereSet_iff {α : Type*} {n : ℕ} {w : FreeSemigroup α} :
    w ∈ sphereSet α n ↔ w.length = n := Iff.rfl
@[simp, grind =] lemma mem_ballSet_iff {α : Type*} {n : ℕ} {w : FreeSemigroup α} :
    w ∈ ballSet α n ↔ w.length ≤ n := Iff.rfl
@[simp] theorem sphereSet_zero (α : Type*) : sphereSet α 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun w hw ↦ (length_pos w).ne' hw
@[simp] theorem ballSet_zero (α : Type*) : ballSet α 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun w hw ↦ (length_pos w).not_ge hw
/-- Spheres of distinct radii in `FreeSemigroup α` are disjoint. -/
theorem disjoint_sphereSet {α : Type*} {i j : ℕ} (h : i ≠ j) :
    Disjoint (sphereSet α i) (sphereSet α j) :=
  Set.disjoint_left.mpr fun _ hi hj ↦ h (hi.symm.trans hj)
/-- `ballSet α n` is the union of `sphereSet α i` over `i ∈ Finset.Icc 1 n`. -/
theorem ballSet_eq_biUnion_Icc (α : Type*) (n : ℕ) :
    ballSet α n = ⋃ i ∈ Finset.Icc 1 n, sphereSet α i := by
  ext w; simp only [mem_ballSet_iff, Set.mem_iUnion, Finset.mem_Icc, mem_sphereSet_iff]
  exact ⟨fun h ↦ ⟨w.length, ⟨length_pos w, h⟩, rfl⟩, fun ⟨_, ⟨_, hi⟩, hw⟩ ↦ hw ▸ hi⟩
/-- Equivalence between `sphereSet α (n + 1)` and `(Fin (n + 1) → α)`. -/
def sphereSetSuccEquiv (α : Type*) (n : ℕ) : sphereSet α (n + 1) ≃ (Fin (n + 1) → α) where
  toFun w i := (w.1.head :: w.1.tail)[i.1]'(by
    have := w.2; simp only [mem_sphereSet_iff, length, List.length_cons] at this ⊢; omega)
  invFun f := ⟨⟨f 0, List.ofFn fun j : Fin n ↦ f j.succ⟩, by simp [length]⟩
  left_inv := by
    rintro ⟨⟨a, l⟩, hl⟩; apply Subtype.ext; apply _root_.FreeSemigroup.ext
    · rfl
    · have hllen : l.length = n := by simpa [length] using hl
      exact List.ext_getElem (by simp [hllen]) fun _ _ _ ↦ by simp
  right_inv f := by ext i; refine Fin.cases rfl (fun _ ↦ by simp) i
/-- Every sphere `sphereSet α n` in `FreeSemigroup α` over a finite alphabet is finite. -/
theorem finite_sphereSet (α : Type*) [Finite α] (n : ℕ) : (sphereSet α n).Finite := by
  cases n with
  | zero => simp
  | succ n => exact Set.finite_coe_iff.mp (Finite.of_equiv _ (sphereSetSuccEquiv α n).symm)
/-- Every ball `ballSet α n` in `FreeSemigroup α` over a finite alphabet is finite. -/
theorem finite_ballSet (α : Type*) [Finite α] (n : ℕ) : (ballSet α n).Finite := by
  rw [ballSet_eq_biUnion_Icc]
  exact (Finset.Icc 1 n).finite_toSet.biUnion fun i _ ↦ finite_sphereSet α i
/-- Exact cardinality `|\alpha|^{n+1}` of `sphereSet α (n + 1)`. -/
theorem natCard_sphereSet_succ (α : Type*) [Finite α] (n : ℕ) :
    Nat.card (sphereSet α (n + 1)) = (Nat.card α) ^ (n + 1) := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_congr (sphereSetSuccEquiv α n), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- The layer measure on `FreeSemigroup α` assigning weight $|\alpha|^{-|w|}$ to each word $w$. -/
noncomputable def layerMeasure (α : Type*) : MeasureTheory.Measure (FreeSemigroup α) :=
  MeasureTheory.Measure.sum fun w : FreeSemigroup α ↦
    ((Nat.card α : ℝ≥0∞) ^ w.length)⁻¹ • MeasureTheory.Measure.dirac w
lemma layerMeasure_def (α : Type*) :
    layerMeasure α = MeasureTheory.Measure.sum fun w : FreeSemigroup α ↦
      ((Nat.card α : ℝ≥0∞) ^ w.length)⁻¹ • MeasureTheory.Measure.dirac w := rfl

section MeasureAndDensity
variable {α : Type*}
@[simp] theorem layerMeasure_singleton (w : FreeSemigroup α) :
    layerMeasure α {w} = ((Nat.card α : ℝ≥0∞) ^ w.length)⁻¹ :=
  sum_smul_dirac_singleton _ w
@[simp] theorem layerMeasure_real_singleton (w : FreeSemigroup α) :
    (layerMeasure α).real {w} = ((Nat.card α : ℝ) ^ w.length)⁻¹ := by
  simp [MeasureTheory.measureReal_def]
/-- Relative upper asymptotic density $\bar{d}_{\mathcal{H}}(A)$ on `FreeSemigroup α`. -/
noncomputable def relUpperLayerDensity (H A : Set (FreeSemigroup α)) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n)) Filter.atTop
/-- Upper asymptotic density $\bar{d}(A)$ on `FreeSemigroup α`. -/
noncomputable def upperLayerDensity (A : Set (FreeSemigroup α)) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n))
    Filter.atTop
/-- Dense subset predicate on `FreeSemigroup α`. -/
def IsDenseSubset (H : Set (FreeSemigroup α)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
    δ * (layerMeasure α).real (ballSet α n) < (layerMeasure α).real (H ∩ ballSet α n)
lemma relUpperLayerDensity_def (H A : Set (FreeSemigroup α)) :
    relUpperLayerDensity H A = Filter.limsup (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n))
      Filter.atTop := rfl
lemma upperLayerDensity_def (A : Set (FreeSemigroup α)) :
    upperLayerDensity A = Filter.limsup (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n))
      Filter.atTop := rfl
lemma isDenseSubset_def (H : Set (FreeSemigroup α)) :
    IsDenseSubset H ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      δ * (layerMeasure α).real (ballSet α n) < (layerMeasure α).real (H ∩ ballSet α n) := Iff.rfl
@[simp] theorem relUpperLayerDensity_univ (A : Set (FreeSemigroup α)) :
    relUpperLayerDensity Set.univ A = upperLayerDensity A := by
  simp [relUpperLayerDensity_def, upperLayerDensity_def]
/-- Coboundedness guard for `relUpperLayerDensity`. -/
theorem isCoboundedUnder_relUpperLayerDensity (H A : Set (FreeSemigroup α)) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n)) :=
  ball_ratio_cobounded (layerMeasure α) (ballSet α) H A
/-- Eventual upper-bound criterion for `relUpperLayerDensity`. -/
theorem relUpperLayerDensity_le_of_eventually_le {H A : Set (FreeSemigroup α)} {c : ℝ}
    (hle : ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n) ≤ c) :
    relUpperLayerDensity H A ≤ c :=
  Filter.limsup_le_of_le (isCoboundedUnder_relUpperLayerDensity H A) hle
/-- Eventual upper-bound criterion for `upperLayerDensity`. -/
theorem upperLayerDensity_le_of_eventually_le {A : Set (FreeSemigroup α)} {c : ℝ}
    (hle : ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n) ≤ c) :
    upperLayerDensity A ≤ c := by
  rw [← relUpperLayerDensity_univ]
  exact relUpperLayerDensity_le_of_eventually_le (by simpa only [Set.univ_inter] using hle)

section MeasureAndDensityFinite
variable [Finite α]
private lemma layerMeasure_singleton_lt_top (w : FreeSemigroup α) : layerMeasure α {w} < ⊤ := by
  have : Nonempty α := ⟨w.head⟩
  rw [layerMeasure_singleton, ENNReal.inv_lt_top]
  exact ENNReal.pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
/-- Every finite subset of `FreeSemigroup α` has strictly finite `layerMeasure`. -/
theorem layerMeasure_lt_top_of_finite {W : Set (FreeSemigroup α)} (hW : W.Finite) :
    layerMeasure α W < ⊤ :=
  measure_lt_top_of_finite_of_singleton (layerMeasure α) layerMeasure_singleton_lt_top hW
/-- Every finite subset of `FreeSemigroup α` has non-infinite `layerMeasure`. -/
theorem layerMeasure_ne_top_of_finite {W : Set (FreeSemigroup α)} (hW : W.Finite) :
    layerMeasure α W ≠ ⊤ := (layerMeasure_lt_top_of_finite hW).ne
/-- On a finite subset $W$, `(layerMeasure α).real W` sums singleton weights over `hW.toFinset`. -/
theorem layerMeasure_real_eq_sum_toFinset {W : Set (FreeSemigroup α)} (hW : W.Finite) :
    (layerMeasure α).real W = ∑ w ∈ hW.toFinset, (layerMeasure α).real {w} := by
  simpa using
    measureReal_coe_finset_eq_sum (layerMeasure α) hW.toFinset layerMeasure_singleton_lt_top
/-- Finite disjoint union additivity for `(layerMeasure α).real`. -/
theorem layerMeasure_real_union {A B : Set (FreeSemigroup α)} (hAB : Disjoint A B)
    (hA : A.Finite) (hB : B.Finite) :
    (layerMeasure α).real (A ∪ B) = (layerMeasure α).real A + (layerMeasure α).real B :=
  MeasureTheory.measureReal_union hAB (DiscreteMeasurableSpace.forall_measurableSet _)
    (layerMeasure_ne_top_of_finite hA) (layerMeasure_ne_top_of_finite hB)
/-- Finite pairwise-disjoint indexed union additivity for `(layerMeasure α).real`. -/
theorem layerMeasure_real_biUnion {ι : Type*} (s : Finset ι) {f : ι → Set (FreeSemigroup α)}
    (hd : (s : Set ι).PairwiseDisjoint f) (hf : ∀ i ∈ s, (f i).Finite) :
    (layerMeasure α).real (⋃ i ∈ s, f i) = ∑ i ∈ s, (layerMeasure α).real (f i) :=
  measureReal_biUnion_of_discrete (layerMeasure α) layerMeasure_singleton_lt_top s hd hf
/-- Monotonicity of `(layerMeasure α).real` under inclusion into a finite set. -/
theorem layerMeasure_real_mono {A B : Set (FreeSemigroup α)} (hAB : A ⊆ B) (hB : B.Finite) :
    (layerMeasure α).real A ≤ (layerMeasure α).real B :=
  MeasureTheory.measureReal_mono hAB (layerMeasure_ne_top_of_finite hB)
/-- Layer decomposition of `(layerMeasure α).real (A ∩ ballSet α n)` across `i ∈ Icc 1 n`. -/
theorem layerMeasure_real_inter_ballSet (A : Set (FreeSemigroup α)) (n : ℕ) :
    (layerMeasure α).real (A ∩ ballSet α n) =
      ∑ i ∈ Finset.Icc 1 n, (layerMeasure α).real (A ∩ sphereSet α i) := by
  rw [ballSet_eq_biUnion_Icc, Set.inter_iUnion₂]
  exact layerMeasure_real_biUnion (Finset.Icc 1 n)
    (fun _ _ _ _ hij ↦ (disjoint_sphereSet hij).mono Set.inter_subset_right Set.inter_subset_right)
    (fun i _ ↦ (finite_sphereSet α i).subset Set.inter_subset_right)
@[simp] theorem layerMeasure_real_sphereSet_succ [Nonempty α] (n : ℕ) :
    (layerMeasure α).real (sphereSet α (n + 1)) = 1 := by
  have hfin := finite_sphereSet α (n + 1)
  have h := measureReal_coe_finset_of_const (layerMeasure α) hfin.toFinset
    layerMeasure_singleton_lt_top (fun w hw ↦ by
      rw [layerMeasure_real_singleton, show w.length = n + 1 from hfin.mem_toFinset.mp hw])
  rw [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq,
    natCard_sphereSet_succ] at h
  have : 0 < Nat.card α := Nat.card_pos
  exact h.trans (by push_cast; exact mul_inv_cancel₀ (by positivity))
@[simp] theorem layerMeasure_real_ballSet [Nonempty α] (n : ℕ) :
    (layerMeasure α).real (ballSet α n) = (n : ℝ) := by
  have hconst : ∀ i ∈ Finset.Icc 1 n, (layerMeasure α).real (Set.univ ∩ sphereSet α i) = (1 : ℝ) :=
    fun i hi ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hi).1
      rw [Set.univ_inter, add_comm 1 k, layerMeasure_real_sphereSet_succ]
  rw [← Set.univ_inter (ballSet α n), layerMeasure_real_inter_ballSet,
    Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, nsmul_one]
  have : n + 1 - 1 = n := by omega
  simp [this]
/-- Upper-boundedness guard for `relUpperLayerDensity` when `A ⊆ H`. -/
theorem isBoundedUnder_relUpperLayerDensity {H A : Set (FreeSemigroup α)} (hAH : A ⊆ H) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n)) :=
  ball_ratio_bounded (layerMeasure α) layerMeasure_singleton_lt_top (finite_ballSet α) hAH
/-- Upper-boundedness guard for `relUpperLayerDensity H A` when `IsDenseSubset H`. -/
theorem isBoundedUnder_relUpperLayerDensity_of_isDenseSubset [Nonempty α]
    {H : Set (FreeSemigroup α)} (hH : IsDenseSubset H) (A : Set (FreeSemigroup α)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n)) := by
  obtain ⟨δ, hδ, hev⟩ := hH; refine ⟨1 / δ, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  have hb : 0 < (layerMeasure α).real (ballSet α n) := by
    rw [layerMeasure_real_ballSet]; exact Nat.cast_pos.mpr hn1
  exact (div_le_div₀ hb.le (layerMeasure_real_mono Set.inter_subset_right (finite_ballSet α n))
    (mul_pos hδ hb) hn.le).trans_eq (by field_simp [hb.ne', hδ.ne'])
/-- Relative upper density on `FreeSemigroup α` is nonnegative when `A ⊆ H`. -/
theorem relUpperLayerDensity_nonneg {H A : Set (FreeSemigroup α)} (hAH : A ⊆ H) :
    0 ≤ relUpperLayerDensity H A :=
  ball_ratio_limsup_nonneg (layerMeasure α) layerMeasure_singleton_lt_top (finite_ballSet α) hAH
/-- Relative upper density on `FreeSemigroup α` is at most `1` when `A ⊆ H`. -/
theorem relUpperLayerDensity_le_one {H A : Set (FreeSemigroup α)} (hAH : A ⊆ H) :
    relUpperLayerDensity H A ≤ 1 :=
  ball_ratio_limsup_le_one (layerMeasure α) layerMeasure_singleton_lt_top (finite_ballSet α) hAH
/-- Upper asymptotic density on `FreeSemigroup α` is nonnegative. -/
theorem upperLayerDensity_nonneg (A : Set (FreeSemigroup α)) : 0 ≤ upperLayerDensity A := by
  rw [← relUpperLayerDensity_univ]; exact relUpperLayerDensity_nonneg (Set.subset_univ A)
/-- Upper asymptotic density on `FreeSemigroup α` is at most `1`. -/
theorem upperLayerDensity_le_one (A : Set (FreeSemigroup α)) : upperLayerDensity A ≤ 1 := by
  rw [← relUpperLayerDensity_univ]; exact relUpperLayerDensity_le_one (Set.subset_univ A)
/-- Monotonicity of `relUpperLayerDensity` under `A ⊆ B ⊆ H`. -/
theorem relUpperLayerDensity_mono {H A B : Set (FreeSemigroup α)} (hAB : A ⊆ B) (hBH : B ⊆ H) :
    relUpperLayerDensity H A ≤ relUpperLayerDensity H B :=
  ball_ratio_limsup_mono (layerMeasure α) layerMeasure_singleton_lt_top (finite_ballSet α) hAB hBH
/-- Monotonicity of `upperLayerDensity` under set inclusion. -/
theorem upperLayerDensity_mono {A B : Set (FreeSemigroup α)} (hAB : A ⊆ B) :
    upperLayerDensity A ≤ upperLayerDensity B := by
  rw [← relUpperLayerDensity_univ, ← relUpperLayerDensity_univ]
  exact relUpperLayerDensity_mono hAB (Set.subset_univ B)
end MeasureAndDensityFinite
end MeasureAndDensity

/-- Right cone in `FreeSemigroup α` associated with `w : Option (FreeSemigroup α)`: `Set.univ` for
`none`, and `{w} ∪ ({w} * Set.univ)` for `some w`. -/
def rightCone {α : Type*} : Option (FreeSemigroup α) → Set (FreeSemigroup α)
  | none => Set.univ
  | some w => {w} ∪ ({w} * Set.univ)
@[simp, grind =] lemma rightCone_none (α : Type*) :
    rightCone (none : Option (FreeSemigroup α)) = Set.univ := rfl
@[simp, grind =] lemma rightCone_some {α : Type*} (w : FreeSemigroup α) :
    rightCone (some w) = {w} ∪ ({w} * Set.univ) := rfl
/-- Every word `w` belongs to `rightCone (some w)`. -/
theorem self_mem_rightCone_some {α : Type*} (w : FreeSemigroup α) : w ∈ rightCone (some w) :=
  Or.inl rfl
/-- Nested right-cone inclusion: if `v ∈ rightCone w`, then `rightCone (some v) ⊆ rightCone w`. -/
theorem rightCone_some_subset_of_mem {α : Type*} {w : Option (FreeSemigroup α)}
    {v : FreeSemigroup α} (hv : v ∈ rightCone w) : rightCone (some v) ⊆ rightCone w := by
  cases w with
  | none => exact Set.subset_univ _
  | some u =>
    rcases hv with heq | ⟨u', hu', t, -, rfl⟩
    · rw [Set.mem_singleton_iff.mp heq]
    · rw [Set.mem_singleton_iff.mp hu']
      rintro z (hz | ⟨w', hw', s, -, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hz]; exact Or.inr ⟨u, rfl, t, trivial, rfl⟩
      · rw [Set.mem_singleton_iff.mp hw']
        exact Or.inr ⟨u, rfl, t * s, trivial, (mul_assoc u t s).symm⟩
/-- Semigroup multiplication closure `rightCone w * rightCone w ⊆ rightCone w`. -/
theorem rightCone_mul_subset {α : Type*} (w : Option (FreeSemigroup α)) :
    rightCone w * rightCone w ⊆ rightCone w := by
  cases w with
  | none => exact Set.subset_univ _
  | some u =>
    rintro _ ⟨a, ha, b, _, rfl⟩; rcases ha with ha_eq | ⟨u', hu', t, -, rfl⟩
    · rw [Set.mem_singleton_iff.mp ha_eq]; exact Or.inr ⟨u, rfl, b, trivial, rfl⟩
    · rw [Set.mem_singleton_iff.mp hu']
      exact Or.inr ⟨u, rfl, t * b, trivial, (mul_assoc u t b).symm⟩
/-- Every right cone `rightCone w` over a nonempty finite alphabet `α` is dense. -/
theorem isDenseSubset_rightCone {α : Type*} [Finite α] [Nonempty α]
    (w : Option (FreeSemigroup α)) : IsDenseSubset (rightCone w) := by
  cases w with
  | none =>
    refine ⟨1 / 2, by norm_num, (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
    rw [rightCone_none, Set.univ_inter, layerMeasure_real_ballSet]
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  | some u =>
    classical
    have hq_pos : 0 < Nat.card α := Nat.card_pos
    set c₀ : ℝ := ((Nat.card α : ℝ) ^ u.length)⁻¹
    have hc₀ : 0 < c₀ := by positivity
    have hsphere_lb : ∀ r : ℕ,
        c₀ ≤ (layerMeasure α).real (rightCone (some u) ∩ sphereSet α (u.length + (r + 1))) := by
      intro r; have hfin_r := finite_sphereSet α (r + 1)
      let f : {t // t ∈ hfin_r.toFinset} → FreeSemigroup α := fun t ↦ u * t.1
      have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ Subtype.ext (mul_left_cancel h)
      have hle := measureReal_ge_card_mul_of_inj (layerMeasure α) layerMeasure_singleton_lt_top
        hfin_r.toFinset hf_inj (S := rightCone (some u) ∩ sphereSet α (u.length + (r + 1)))
        ((finite_sphereSet α _).subset Set.inter_subset_right)
        (fun ⟨t, ht⟩ ↦ ⟨Or.inr ⟨u, rfl, t, trivial, rfl⟩,
          by rw [mem_sphereSet_iff, length_mul, hfin_r.mem_toFinset.mp ht]⟩)
        (fun z hz ↦ by rw [layerMeasure_real_singleton, hz.2])
      rw [← Set.ncard_eq_toFinset_card _ hfin_r, ← Nat.card_coe_set_eq,
        natCard_sphereSet_succ] at hle
      refine le_trans (le_of_eq ?_) hle; simp only [c₀, Nat.cast_pow]
      have hden : (Nat.card α : ℝ) ^ (r + 1) ≠ 0 := by positivity
      have hdenu : (Nat.card α : ℝ) ^ u.length ≠ 0 := by positivity
      field_simp [hden, hdenu]; simp only [pow_add]
    refine ⟨c₀ / 2, half_pos hc₀,
      Filter.eventually_atTop.mpr ⟨2 * u.length + 2, fun n hn ↦ ?_⟩⟩
    rw [layerMeasure_real_ballSet, layerMeasure_real_inter_ballSet]
    have := sum_Icc_gt_of_shifted_lb
      (f := fun i ↦ (layerMeasure α).real (rightCone (some u) ∩ sphereSet α i))
      (fun _ ↦ MeasureTheory.measureReal_nonneg) hc₀ hsphere_lb hn
    linarith

end FS

end Papers.arxiv_2302_03748
