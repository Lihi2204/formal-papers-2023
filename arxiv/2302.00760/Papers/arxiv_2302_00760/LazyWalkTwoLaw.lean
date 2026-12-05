module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.WalkMeasures
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.Independence.InfinitePi

/-!
# Lazy Random Walk on $\mathbb{Z} \cong \mathbb{T}_2$ and Translation Equivariance

Constructs translations of `RegularTreeVertex 2` via `regularTreeTwoIsoIntLine`, shows that the
lazy random walk step kernel on $\mathbb{T}_2$ commutes with translations, identifies the law of the
i.i.d. uniform $\{-1, 0, 1\}$ partial sums with `lazyWalkMeasure (regularTreeGraph 2)`, and
computes the moments of the single-step increment.

## Main declarations

* `Papers.arxiv_2302_00760.treeTwoTranslate`,
  `Papers.arxiv_2302_00760.IsTreeTwoTranslation`,
  `Papers.arxiv_2302_00760.permutePMF_lazyStep_treeTwoTranslate`.
* `Papers.arxiv_2302_00760.unifStepZ`, `Papers.arxiv_2302_00760.iidMeasureZ`,
  `Papers.arxiv_2302_00760.partialSumZ`, `Papers.arxiv_2302_00760.partialSumTree`,
  `Papers.arxiv_2302_00760.infinitePi_map_partialSums_eq_lazyWalkMeasure`.
* `Papers.arxiv_2302_00760.stepReal`, `Papers.arxiv_2302_00760.stepReal_mean`,
  `Papers.arxiv_2302_00760.stepReal_var`.

## Source correspondence

* `permuted-RW-20.tex` Section 1.3 and Section 5.1.

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators Topology
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section LazyWalkTwoLaw

/-- Discrete measurable space on `RegularTreeVertex d`. -/
scoped instance instMeasurableSpaceRegularTreeVertex (d : ℕ) :
    MeasurableSpace (RegularTreeVertex d) := ⊤

/-- Discrete measurable-singleton witness on `RegularTreeVertex d`. -/
scoped instance instDiscreteMeasurableSpaceRegularTreeVertex (d : ℕ) :
    DiscreteMeasurableSpace (RegularTreeVertex d) := ⟨fun _ ↦ trivial⟩

theorem regularTreeTwoIsoIntLine_apply_symm (z : ℤ) :
    regularTreeTwoIsoIntLine (regularTreeTwoIsoIntLine.symm z) = z :=
  regularTreeTwoIsoIntLine.apply_symm_apply z

theorem dist_regularTreeTwo_eq (u v : RegularTreeVertex 2) :
    (regularTreeGraph 2).dist u v =
      (regularTreeTwoIsoIntLine u - regularTreeTwoIsoIntLine v).natAbs := by
  rw [← regularTreeTwoIsoIntLine.dist_eq, ← intLatticeOneIso.symm.dist_eq,
    intLatticeGraph_dist_eq_intL1Dist, Combinatorics.Grid.intL1Dist_def,
    Combinatorics.Grid.intL1Norm_def]; simp [intLatticeOneIso_symm_apply]

theorem dist_regularTreeTwo_root (v : RegularTreeVertex 2) :
    (regularTreeGraph 2).dist (regularTreeRoot 2) v = (regularTreeTwoIsoIntLine v).natAbs := by
  rw [dist_regularTreeTwo_eq, regularTreeTwoIsoIntLine_root, zero_sub, Int.natAbs_neg]

/-- Translation of `RegularTreeVertex 2` by $z \in \mathbb{Z}$ via `regularTreeTwoIsoIntLine`. -/
def treeTwoTranslate (z : ℤ) : Equiv.Perm (RegularTreeVertex 2) :=
  regularTreeTwoIsoIntLine.toEquiv.trans
    ((Equiv.addRight z).trans regularTreeTwoIsoIntLine.symm.toEquiv)

@[simp] theorem regularTreeTwoIsoIntLine_treeTwoTranslate (z : ℤ) (v : RegularTreeVertex 2) :
    regularTreeTwoIsoIntLine (treeTwoTranslate z v) = regularTreeTwoIsoIntLine v + z :=
  regularTreeTwoIsoIntLine.apply_symm_apply _

@[simp] theorem treeTwoTranslate_zero : treeTwoTranslate 0 = Equiv.refl (RegularTreeVertex 2) := by
  ext v; rw [← EquivLike.apply_eq_iff_eq regularTreeTwoIsoIntLine,
    regularTreeTwoIsoIntLine_treeTwoTranslate, Equiv.refl_apply, add_zero]

theorem treeTwoTranslate_add (a b : ℤ) (v : RegularTreeVertex 2) :
    treeTwoTranslate a (treeTwoTranslate b v) = treeTwoTranslate (b + a) v := by
  rw [← EquivLike.apply_eq_iff_eq regularTreeTwoIsoIntLine,
    regularTreeTwoIsoIntLine_treeTwoTranslate, regularTreeTwoIsoIntLine_treeTwoTranslate,
    regularTreeTwoIsoIntLine_treeTwoTranslate, add_assoc]

@[simp] theorem treeTwoTranslate_symm (z : ℤ) :
    (treeTwoTranslate z).symm = treeTwoTranslate (-z) := by
  ext v; apply (treeTwoTranslate z).injective
  rw [Equiv.apply_symm_apply, ← EquivLike.apply_eq_iff_eq regularTreeTwoIsoIntLine,
    regularTreeTwoIsoIntLine_treeTwoTranslate, regularTreeTwoIsoIntLine_treeTwoTranslate]; ring

/-- A permutation of `RegularTreeVertex 2` is a translation if it acts as $+z$ in the
$\mathbb{Z}$-coordinate `regularTreeTwoIsoIntLine`. -/
def IsTreeTwoTranslation (σ : Equiv.Perm (RegularTreeVertex 2)) : Prop :=
  ∃ z : ℤ, σ = treeTwoTranslate z

theorem isTreeTwoTranslation_treeTwoTranslate (z : ℤ) :
    IsTreeTwoTranslation (treeTwoTranslate z) := ⟨z, rfl⟩

private lemma treeTwoTranslate_adj_iff (z : ℤ) (u v : RegularTreeVertex 2) :
    (regularTreeGraph 2).Adj (treeTwoTranslate z u) (treeTwoTranslate z v) ↔
      (regularTreeGraph 2).Adj u v := by
  rw [← regularTreeTwoIsoIntLine.map_rel_iff, ← regularTreeTwoIsoIntLine.map_rel_iff (a := u)]
  simp only [regularTreeTwoIsoIntLine_treeTwoTranslate, intLineGraph_adj_iff_eq_add_or_sub]; omega

/-- Pushing the lazy step kernel on $\mathbb{T}_2$ forward by a translation yields the lazy step
kernel at the translated vertex. -/
theorem permutePMF_lazyStep_treeTwoTranslate (z : ℤ) (v : RegularTreeVertex 2) :
    permutePMF (treeTwoTranslate z) (lazyStep (regularTreeGraph 2) v) =
      lazyStep (regularTreeGraph 2) (treeTwoTranslate z v) := by
  ext w; rw [permutePMF_apply, lazyStep_apply, lazyStep_apply,
    card_closedNhd_of_regular _ (isRegularOfDegree_regularTreeGraph 2) v,
    card_closedNhd_of_regular _ (isRegularOfDegree_regularTreeGraph 2) (treeTwoTranslate z v)]
  suffices (treeTwoTranslate z).symm w ∈ closedNhd (regularTreeGraph 2) v ↔
      w ∈ closedNhd (regularTreeGraph 2) (treeTwoTranslate z v) by simp only [this]
  rw [mem_closedNhd_iff, mem_closedNhd_iff, treeTwoTranslate_symm]
  refine ⟨fun h ↦ h.elim (fun hw ↦ Or.inl ?_) (fun ha ↦ Or.inr ?_),
      fun h ↦ h.elim (fun hw ↦ Or.inl ?_) (fun ha ↦ Or.inr ?_)⟩
  · simpa [treeTwoTranslate_add] using congrArg (treeTwoTranslate z) hw
  · simpa [treeTwoTranslate_add] using (treeTwoTranslate_adj_iff z v _).mpr ha
  · subst hw; simp [treeTwoTranslate_add]
  · simpa [treeTwoTranslate_add] using (treeTwoTranslate_adj_iff (-z) _ w).mpr ha

/-- Uniform distribution on $\{-1, 0, 1\} \subset \mathbb{Z}$ for a single step of the lazy
random walk on $\mathbb{Z}$. -/
noncomputable def unifStepZ : PMF ℤ :=
  PMF.ofFinset (fun z : ℤ ↦ if z ∈ ({-1, 0, 1} : Finset ℤ) then (3 : ℝ≥0∞)⁻¹ else 0)
    ({-1, 0, 1} : Finset ℤ) (by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
      rw [show (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) = 3 * (3 : ℝ≥0∞)⁻¹ by ring,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) (fun _ hz ↦ by simp [hz])

@[simp] theorem unifStepZ_apply (z : ℤ) :
    unifStepZ z = if z ∈ ({-1, 0, 1} : Finset ℤ) then (3 : ℝ≥0∞)⁻¹ else 0 :=
  PMF.ofFinset_apply _ _ z

/-- Product probability measure of i.i.d. uniform $\{-1, 0, 1\}$ steps on $\mathbb{N} \to
\mathbb{Z}$. -/
noncomputable def iidMeasureZ : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unifStepZ.toMeasure)

theorem iidMeasureZ_def :
    iidMeasureZ = Measure.infinitePi (fun _ : ℕ ↦ unifStepZ.toMeasure) := by
  rw [iidMeasureZ]

scoped instance instIsProbabilityMeasureIidMeasureZ : IsProbabilityMeasure iidMeasureZ := by
  rw [iidMeasureZ_def]; infer_instance

private lemma iidMeasureZ_map_eval (i : ℕ) :
    iidMeasureZ.map (fun ω : ℕ → ℤ ↦ ω i) = unifStepZ.toMeasure := by
  rw [iidMeasureZ_def]; exact Measure.infinitePi_map_eval _ i

/-- Partial sums $S_t(\omega) = \sum_{i < t} \omega_i$ of the i.i.d. step sequence. -/
def partialSumZ (ω : ℕ → ℤ) (t : ℕ) : ℤ := ∑ i ∈ Finset.range t, ω i

theorem partialSumZ_def (ω : ℕ → ℤ) (t : ℕ) : partialSumZ ω t = ∑ i ∈ Finset.range t, ω i := by
  rw [partialSumZ]

@[simp] theorem partialSumZ_zero (ω : ℕ → ℤ) : partialSumZ ω 0 = 0 := by simp [partialSumZ]

theorem partialSumZ_succ (ω : ℕ → ℤ) (t : ℕ) :
    partialSumZ ω (t + 1) = partialSumZ ω t + ω t := by simp [partialSumZ, Finset.sum_range_succ]

/-- Embedded walk trajectory on `RegularTreeVertex 2` associated with `partialSumZ`. -/
noncomputable def partialSumTree (ω : ℕ → ℤ) (t : ℕ) : RegularTreeVertex 2 :=
  regularTreeTwoIsoIntLine.symm (partialSumZ ω t)

theorem partialSumTree_def (ω : ℕ → ℤ) (t : ℕ) :
    partialSumTree ω t = regularTreeTwoIsoIntLine.symm (partialSumZ ω t) := by
  rw [partialSumTree]

private lemma partialSumTree_succ (ω : ℕ → ℤ) (n : ℕ) :
    partialSumTree ω (n + 1) = treeTwoTranslate (ω n) (partialSumTree ω n) := by
  rw [← EquivLike.apply_eq_iff_eq regularTreeTwoIsoIntLine, partialSumTree, partialSumTree,
    regularTreeTwoIsoIntLine_treeTwoTranslate, regularTreeTwoIsoIntLine_apply_symm,
    regularTreeTwoIsoIntLine_apply_symm, partialSumZ_succ]

theorem measurable_partialSumTree : Measurable partialSumTree := Measurable.of_eval fun _ ↦
  Measurable.of_discrete.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)

private lemma map_unifStepZ_treeTwoTranslate (v : RegularTreeVertex 2) :
    unifStepZ.map (fun z ↦ treeTwoTranslate z v) = lazyStep (regularTreeGraph 2) v := by
  ext w; rw [PMF.map_apply, lazyStep_apply,
    card_closedNhd_of_regular _ (isRegularOfDegree_regularTreeGraph 2) v]
  let z₀ : ℤ := regularTreeTwoIsoIntLine w - regularTreeTwoIsoIntLine v
  have huniq : ∀ z : ℤ, w = treeTwoTranslate z v ↔ z = z₀ := fun z ↦ ⟨fun h ↦ by
    have := congrArg regularTreeTwoIsoIntLine h
    simp only [regularTreeTwoIsoIntLine_treeTwoTranslate] at this; dsimp [z₀]; omega, fun h ↦ by
    subst h; apply regularTreeTwoIsoIntLine.injective
    rw [regularTreeTwoIsoIntLine_treeTwoTranslate]; dsimp [z₀]; omega⟩
  have hz_mem : z₀ ∈ ({-1, 0, 1} : Finset ℤ) ↔ w ∈ closedNhd (regularTreeGraph 2) v := by
    rw [mem_closedNhd_iff, ← regularTreeTwoIsoIntLine.map_rel_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, intLineGraph_adj_iff_eq_add_or_sub, z₀]
    exact ⟨fun h ↦ by rcases h with h | h | h <;> [right; left; right] <;>
      [right; exact regularTreeTwoIsoIntLine.injective (by omega); left] <;> omega,
      fun h ↦ by rcases h with rfl | h | h <;> [right; right; left] <;> [left; right; skip] <;>
        omega⟩
  rw [tsum_eq_single z₀ fun z hz ↦ by simp [show w ≠ treeTwoTranslate z v from
    fun h ↦ hz ((huniq z).mp h)]]
  simp only [(huniq z₀).mpr rfl, ↓reduceIte, unifStepZ_apply, hz_mem]; norm_num

private def frestrictLeSuccEquiv (V : Type*) [MeasurableSpace V] (n : ℕ) :
    (Finset.Iic (n + 1) → V) ≃ᵐ ((Finset.Iic n → V) × V) where
  toFun y := (fun i ↦ y ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩,
    y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
  invFun p i := if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
  left_inv y := by
    ext i; dsimp; split_ifs; · rfl
    · have := Finset.mem_Iic.mp i.2
      rw [show i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ from Subtype.ext (by dsimp; omega)]
  right_inv p := by ext i <;> [simp [Finset.mem_Iic.mp i.2]; (dsimp; rw [dite_eq_right]; omega)]
  measurable_toFun := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    dsimp; split_ifs <;> [exact (measurable_pi_apply _).comp measurable_fst; exact measurable_snd]

/-- Pushing `iidMeasureZ` forward by `partialSumTree` yields the lazy random walk measure
`lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2)`. -/
theorem infinitePi_map_partialSums_eq_lazyWalkMeasure :
    iidMeasureZ.map partialSumTree = lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2) := by
  rw [lazyWalkMeasure_def]; refine eq_inhomogWalkMeasure_of_map_frestrictLe fun n ↦ ?_
  induction n with
  | zero =>
    let e0 := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ RegularTreeVertex 2)
    have hdef : ((default : Finset.Iic 0) : ℕ) = 0 := congrArg Subtype.val
      (Subsingleton.elim (default : Finset.Iic 0) ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    have hL : ((iidMeasureZ.map partialSumTree).map (Preorder.frestrictLe 0)).map e0 =
        Measure.dirac (regularTreeRoot 2) := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
        Measure.map_map (by fun_prop) measurable_partialSumTree, show (⇑e0 ∘ Preorder.frestrictLe 0)
        ∘ partialSumTree = fun _ ↦ regularTreeRoot 2 from funext fun ω ↦ by
          change regularTreeTwoIsoIntLine.symm (partialSumZ ω _) = _
          rw [hdef, partialSumZ_zero]; exact regularTreeTwoIsoIntLine_symm_zero,
        Measure.map_const, measure_univ, one_smul]
    have hR : ((inhomogWalkMeasure (fun _ ↦ lazyStep (regularTreeGraph 2))
        (regularTreeRoot 2)).map (Preorder.frestrictLe 0)).map e0 =
        Measure.dirac (regularTreeRoot 2) := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
        show ⇑e0 ∘ Preorder.frestrictLe 0 = fun x : ℕ → RegularTreeVertex 2 ↦ x 0 from
          funext fun x ↦ by simp [e0, Preorder.frestrictLe, hdef],
        map_eval_inhomogWalkMeasure, inhomogDist_zero, PMF.toMeasure_pure]
    simpa [Measure.map_map, e0.measurable, e0.symm.measurable] using
      congrArg (Measure.map e0.symm) (hL.trans hR.symm)
  | succ n ih =>
    let V := RegularTreeVertex 2; let e := frestrictLeSuccEquiv V n
    let Fp : (Finset.range n → ℤ) → (Finset.Iic n → V) := fun u i ↦
      regularTreeTwoIsoIntLine.symm
        (∑ j ∈ Finset.range i.1, if hj : j ∈ Finset.range n then u ⟨j, hj⟩ else 0)
    have hpref : (fun ω : ℕ → ℤ ↦ Preorder.frestrictLe n (partialSumTree ω)) =
        Fp ∘ (fun ω (j : Finset.range n) ↦ ω j.1) := by
      ext ω i; dsimp [Fp, Preorder.frestrictLe, partialSumTree, partialSumZ]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hj) (Finset.mem_Iic.mp i.2))]
    have hind : (fun ω : ℕ → ℤ ↦ Preorder.frestrictLe n (partialSumTree ω)) ⟂ᵢ[iidMeasureZ]
        (fun ω : ℕ → ℤ ↦ ω n) := by
      have h := (((iIndepFun_infinitePi (P := fun _ : ℕ ↦ unifStepZ.toMeasure)
        (X := fun _ (z : ℤ) ↦ z) (fun _ ↦ measurable_id)).indepFun_finset (Finset.range n) {n}
        (by simp) (fun i ↦ measurable_pi_apply i)).comp (measurable_of_countable Fp)
        (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩))
      rwa [← hpref] at h
    have hm1 : Measurable (fun ω : ℕ → ℤ ↦ Preorder.frestrictLe n (partialSumTree ω)) :=
      (Preorder.measurable_frestrictLe n).comp measurable_partialSumTree
    have hprod : iidMeasureZ.map (fun ω ↦ (Preorder.frestrictLe n (partialSumTree ω), ω n)) =
        ((iidMeasureZ.map partialSumTree).map (Preorder.frestrictLe n)).prod
          unifStepZ.toMeasure := by
      rw [hind.map_prod_eq_prod_map_map hm1.aemeasurable (measurable_pi_apply n).aemeasurable,
        iidMeasureZ_map_eval n, show (fun ω ↦ Preorder.frestrictLe n (partialSumTree ω)) =
          Preorder.frestrictLe n ∘ partialSumTree from rfl,
        ← Measure.map_map (Preorder.measurable_frestrictLe n) measurable_partialSumTree]
    let stepFn : (Finset.Iic n → V) × ℤ → (Finset.Iic n → V) × V := fun p ↦
      (p.1, treeTwoTranslate p.2 (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
    have hsplit : (⇑e ∘ Preorder.frestrictLe (n + 1)) ∘ partialSumTree =
        stepFn ∘ (fun ω ↦ (Preorder.frestrictLe n (partialSumTree ω), ω n)) := by
      ext ω <;> [rfl; exact partialSumTree_succ ω n]
    have heq_e : (((iidMeasureZ.map partialSumTree).map (Preorder.frestrictLe (n + 1))).map e) =
        (((inhomogWalkMeasure (fun _ ↦ lazyStep (regularTreeGraph 2))
          (regularTreeRoot 2)).map (Preorder.frestrictLe (n + 1))).map e) := by
      rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe (n + 1)),
        Measure.map_map e.measurable (Preorder.measurable_frestrictLe (n + 1)),
        Measure.map_map (by fun_prop) measurable_partialSumTree, hsplit,
        show ⇑e ∘ Preorder.frestrictLe (n + 1) =
          fun x : ℕ → V ↦ (Preorder.frestrictLe n x, x (n + 1)) from funext fun _ ↦ rfl,
        ← Measure.map_map (measurable_of_countable stepFn) (hm1.prodMk (measurable_pi_apply n)),
        hprod, map_frestrictLe_inhomogWalkMeasure_succ, ← ih]
      ext s hs; rw [Measure.map_apply (measurable_of_countable stepFn) hs,
        Measure.prod_apply (hs.preimage (measurable_of_countable stepFn)),
        Measure.compProd_apply hs]
      refine lintegral_congr fun y ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.ofPMF_apply,
        ← map_unifStepZ_treeTwoTranslate (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩),
        ← PMF.toMeasure_map _ _ (measurable_of_countable _),
        Measure.map_apply (measurable_of_countable _) (measurable_prodMk_left hs)]; rfl
    simpa [Measure.map_map, e.measurable, e.symm.measurable] using
      congrArg (Measure.map e.symm) heq_e

private lemma unifStepZ_toMeasure_eq : unifStepZ.toMeasure =
    (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1 : ℤ) + Measure.dirac 0 + Measure.dirac 1) := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), unifStepZ_apply]
  simp only [smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul, Finset.mem_insert,
    Finset.mem_singleton]
  rcases eq_or_ne z (-1) with rfl | _ <;> [simp; rcases eq_or_ne z 0 with rfl | _ <;> [simp;
    rcases eq_or_ne z 1 with rfl | _ <;> simp [*]]]

theorem unifStepZ_mem_ae (i : ℕ) : ∀ᵐ ω ∂iidMeasureZ, ω i ∈ ({-1, 0, 1} : Finset ℤ) := by
  rw [ae_iff, show {ω : ℕ → ℤ | ω i ∉ ({-1, 0, 1} : Finset ℤ)} = (fun ω ↦ ω i) ⁻¹' {z : ℤ |
    z ∉ ({-1, 0, 1} : Finset ℤ)} from rfl, ← Measure.map_apply (measurable_pi_apply i)
    MeasurableSet.of_discrete, iidMeasureZ_map_eval, unifStepZ_toMeasure_eq]; simp

private lemma integral_unifStepZ_toReal (f : ℤ → ℝ) :
    ∫ z : ℤ, f z ∂unifStepZ.toMeasure = (1 / 3 : ℝ) * (f (-1) + f 0 + f 1) := by
  have hd : ∀ a : ℤ, Integrable f (Measure.dirac a) := fun _ ↦ integrable_dirac (by simp)
  rw [unifStepZ_toMeasure_eq, integral_smul_measure, integral_add_measure ((hd (-1)).add_measure
    (hd 0)) (hd 1), integral_add_measure (hd (-1)) (hd 0), integral_dirac, integral_dirac,
    integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-- Real-valued single-step random variable $\omega_i \in \mathbb{R}$ under `iidMeasureZ`. -/
noncomputable def stepReal (i : ℕ) (ω : ℕ → ℤ) : ℝ := (ω i : ℝ)

theorem stepReal_def (i : ℕ) (ω : ℕ → ℤ) : stepReal i ω = (ω i : ℝ) := by
  rw [stepReal]

theorem stepReal_iIndepFun : iIndepFun stepReal iidMeasureZ := by
  change iIndepFun (fun i (ω : ℕ → ℤ) ↦ (ω i : ℝ)) iidMeasureZ
  rw [iidMeasureZ_def]
  exact iIndepFun_infinitePi (X := fun _ (z : ℤ) ↦ (z : ℝ)) (fun _ ↦ Measurable.of_discrete)

theorem stepReal_aemeasurable (i : ℕ) : AEMeasurable (stepReal i) iidMeasureZ := by
  change AEMeasurable (fun ω : ℕ → ℤ ↦ (ω i : ℝ)) iidMeasureZ
  exact ((Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp
    (measurable_pi_apply i)).aemeasurable

theorem stepReal_identDistrib (i : ℕ) :
    IdentDistrib (stepReal i) (stepReal 0) iidMeasureZ iidMeasureZ := by
  have hmap : ∀ k, iidMeasureZ.map (stepReal k) = unifStepZ.toMeasure.map (fun z : ℤ ↦ (z : ℝ)) :=
    fun k ↦ by
      rw [← iidMeasureZ_map_eval k]
      exact (Measure.map_map (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ)))
        (measurable_pi_apply k)).symm
  exact ⟨stepReal_aemeasurable i, stepReal_aemeasurable 0, by rw [hmap i, hmap 0]⟩

private lemma integral_stepReal_comp (g : ℝ → ℝ) (i : ℕ) :
    ∫ ω, g (stepReal i ω) ∂iidMeasureZ = (1 / 3 : ℝ) * (g (-1) + g 0 + g 1) := by
  rw [show (∫ ω, g (stepReal i ω) ∂iidMeasureZ) = ∫ z : ℤ, g (z : ℝ) ∂unifStepZ.toMeasure by
    rw [← iidMeasureZ_map_eval i, integral_map (measurable_pi_apply i).aemeasurable
      (Measurable.of_discrete (f := fun z : ℤ ↦ g (z : ℝ))).aestronglyMeasurable]; rfl,
    integral_unifStepZ_toReal]; simp

theorem stepReal_mean (i : ℕ) : ∫ ω, stepReal i ω ∂iidMeasureZ = 0 := by
  simpa using integral_stepReal_comp id i

theorem stepReal_sq_integral (i : ℕ) : ∫ ω, stepReal i ω ^ 2 ∂iidMeasureZ = 2 / 3 := by
  have h := integral_stepReal_comp (fun x : ℝ ↦ x ^ 2) i; norm_num at h; exact h

theorem stepReal_abs_cube_integrable :
    Integrable (fun ω ↦ |stepReal 0 ω| ^ 3) iidMeasureZ := by
  refine (integrable_const (1 : ℝ)).mono' ((Measurable.of_discrete (f := fun z : ℤ ↦
    |(z : ℝ)| ^ 3)).comp (measurable_pi_apply 0)).aestronglyMeasurable ?_
  filter_upwards [unifStepZ_mem_ae 0] with ω hω
  rcases Finset.mem_insert.mp hω with h | h <;> [simp [stepReal, h];
    rcases Finset.mem_insert.mp h with h | h <;> simp_all [stepReal]]

theorem stepReal_abs_cube_integral : ∫ ω, |stepReal 0 ω| ^ 3 ∂iidMeasureZ = 2 / 3 := by
  have h := integral_stepReal_comp (fun x : ℝ ↦ |x| ^ 3) 0; norm_num at h; exact h

theorem stepReal_var : Var[stepReal 0; iidMeasureZ] = 2 / 3 := by
  rw [variance_eq_integral (stepReal_aemeasurable 0), stepReal_mean]
  simpa using stepReal_sq_integral 0

end LazyWalkTwoLaw

end Papers.arxiv_2302_00760
