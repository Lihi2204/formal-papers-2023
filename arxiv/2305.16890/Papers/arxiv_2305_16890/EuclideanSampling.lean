module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.WeightedPMF
public import Papers.arxiv_2305_16890.CenterList
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map

/-!
# Superset Sampling, Inaba's Lemma, and Euclidean 1-Median Reweighting

This module provides the probability and Hilbert-space sampling primitives used by
`Papers.arxiv_2305_16890.EuclideanCenterList`:
1. `coinPMF` (a clean non-deprecated Bernoulli `PMF Bool`) and the finite-support
   **Superset Sampling Lemma** (`superset_reps_miss_prob_le`).
2. `tupleCentroid`, the **bias–variance identity** (`bias_variance_identity`), and
   **Inaba's lemma** (`inaba_centroid_expect`, `inaba_centroid_prob_good`) for Euclidean `k`-means
   (`z = 2`) in any real inner product space `E`.
3. Existence of a global Euclidean 1-median (`exists_euclid_1median`) and the self-contained
   **Weiszfeld-Reweighting + Inaba lemma** (`euclid_1median_reweight_sample`) for Euclidean
   `k`-median (`z = 1`).
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal RealInnerProductSpace

/-! ## Section 1: Bernoulli Coin `PMF` and Superset Sampling Lemma -/

/-- Bernoulli `PMF Bool` returning `true` with probability `p ≤ 1` and `false` with `1 - p`. -/
noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞), by
    have hsum : (∑ b : Bool, if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = 1 := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
    exact hsum ▸ hasSum_fintype _⟩

theorem coinPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    coinPMF p hp b = if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞) := by rfl

/-- Finite-support Bernoulli mixture decomposition: if `q` and `π` are supported on `s` and
`α₀ · π(x) ≤ q(x)` everywhere (`0 < α₀ ≤ 1`), then `q = (coinPMF α₀).bind (if · then π else ρ)`. -/
private theorem pmf_coin_decomp {α : Type*} (s : Finset α) (q π : PMF α)
    (hq : ∀ x ∈ q.support, x ∈ s) (hπ : ∀ x ∈ π.support, x ∈ s)
    {α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1)
    (hdom : ∀ x, α₀ * (π x).toReal ≤ (q x).toReal) :
    ∃ ρ : PMF α,
      q = (coinPMF (Real.toNNReal α₀)
        (by exact_mod_cast (Real.coe_toNNReal α₀ hα0.le).trans_le hα1)).bind
        fun b ↦ if b then π else ρ := by
  classical
  have hα_coe : ((Real.toNNReal α₀ : ℝ≥0) : ℝ) = α₀ := Real.coe_toNNReal α₀ hα0.le
  have hα_le1 : Real.toNNReal α₀ ≤ 1 := by exact_mod_cast hα_coe.trans_le hα1
  by_cases h1 : α₀ = 1
  · refine ⟨π, ?_⟩
    have hqeq : q = π := by
      ext x
      have hsum_q : ∑ y ∈ s, (q y).toReal = 1 := finset_sum_pmf_toReal_eq_one hq
      have hsum_π : ∑ y ∈ s, (π y).toReal = 1 := finset_sum_pmf_toReal_eq_one hπ
      have hdiff0 : ∑ y ∈ s, ((q y).toReal - (π y).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_q, hsum_π, sub_self]
      have hxs : ∀ y ∈ s, (q y).toReal = (π y).toReal := fun y hy ↦ by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
          have := hdom z; rw [h1, one_mul] at this; linarith).mp hdiff0 y hy
        linarith
      by_cases hmem : x ∈ s
      · exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top q x) (PMF.apply_ne_top π x)).mp
          (hxs x hmem)
      · have hq0 : q x = 0 := by
          by_contra hne; exact hmem (hq x ((PMF.mem_support_iff q x).mpr hne))
        have hπ0 : π x = 0 := by
          by_contra hne; exact hmem (hπ x ((PMF.mem_support_iff π x).mpr hne))
        rw [hq0, hπ0]
    rw [hqeq]
    ext x
    simp only [PMF.bind_apply, tsum_bool, coinPMF_apply, ↓reduceIte, Bool.false_eq_true]
    have hnn1 : Real.toNNReal α₀ = 1 := by ext; simp [h1]
    simp [hnn1]
  · have hα_lt1 : α₀ < 1 := lt_of_le_of_ne hα1 h1
    let r : α → ℝ≥0 := fun x ↦ Real.toNNReal ((q x).toReal - α₀ * (π x).toReal)
    have hr_coe : ∀ x, (r x : ℝ) = (q x).toReal - α₀ * (π x).toReal := fun x ↦
      Real.coe_toNNReal _ (by linarith [hdom x])
    have hr_sum_real : ∑ x ∈ s, (r x : ℝ) = 1 - α₀ := by
      simp_rw [hr_coe]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, finset_sum_pmf_toReal_eq_one hq,
        finset_sum_pmf_toReal_eq_one hπ, mul_one]
    have hr_pos : 0 < ∑ x ∈ s, r x := by
      rw [← NNReal.coe_pos, NNReal.coe_sum, hr_sum_real]
      linarith
    refine ⟨weightedPMF s r hr_pos, ?_⟩
    ext x
    have hbind_x : ((coinPMF (Real.toNNReal α₀) hα_le1).bind
        fun b ↦ if b then π else weightedPMF s r hr_pos) x =
        (Real.toNNReal α₀ : ℝ≥0∞) * π x +
        ((1 - Real.toNNReal α₀ : ℝ≥0) : ℝ≥0∞) * (weightedPMF s r hr_pos) x := by
      simp only [PMF.bind_apply, tsum_bool, coinPMF_apply, ↓reduceIte, Bool.false_eq_true]
      exact add_comm _ _
    rw [hbind_x]
    have hne1 : (Real.toNNReal α₀ : ℝ≥0∞) * π x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top π x)
    have hne2 : ((1 - Real.toNNReal α₀ : ℝ≥0) : ℝ≥0∞) * (weightedPMF s r hr_pos) x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ x)
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top q x)
      (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩)]
    rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.coe_toReal, hα_coe, NNReal.coe_sub hα_le1, NNReal.coe_one, hα_coe]
    rw [weightedPMF_apply_toReal, hr_sum_real]
    by_cases hmem : x ∈ s
    · simp only [hmem, ↓reduceIte, hr_coe]
      have h1α : 1 - α₀ ≠ 0 := by linarith
      field_simp [h1α]
      ring
    · simp only [hmem, ↓reduceIte, mul_zero, add_zero]
      have hq0 : q x = 0 := by
        by_contra hne; exact hmem (hq x ((PMF.mem_support_iff q x).mpr hne))
      have hπ0 : π x = 0 := by
        by_contra hne; exact hmem (hπ x ((PMF.mem_support_iff π x).mpr hne))
      simp [hq0, hπ0]

/-- `iid` distributes over `PMF.bind` into `piFin`, without requiring `[Finite α]`. -/
private theorem iid_bind_eq_piFin {α β : Type*} (p : PMF α) (K : α → PMF β) :
    ∀ m : ℕ, Cslib.Probability.PMF.iid (p.bind K) m =
      (Cslib.Probability.PMF.iid p m).bind fun v ↦
        Cslib.Probability.PMF.piFin fun j ↦ K (v j)
  | 0 => by
    ext f
    simp [Cslib.Probability.PMF.iid, Cslib.Probability.PMF.piFin, Subsingleton.elim f Fin.elim0]
  | m + 1 => by
    have ih := iid_bind_eq_piFin p K m
    change (p.bind K).bind (fun y ↦ (Cslib.Probability.PMF.iid (p.bind K) m).map fun v ↦
        Fin.cons (α := fun _ ↦ β) y v) = _
    rw [ih, PMF.bind_bind]
    change p.bind (fun a ↦ (K a).bind fun y ↦ ((Cslib.Probability.PMF.iid p m).bind fun w ↦
        Cslib.Probability.PMF.piFin fun j ↦ K (w j)).map fun v ↦
          Fin.cons (α := fun _ ↦ β) y v) =
      (p.bind fun a ↦ (Cslib.Probability.PMF.iid p m).map fun w ↦
        Fin.cons (α := fun _ ↦ α) a w).bind fun v ↦
        Cslib.Probability.PMF.piFin fun j ↦ K (v j)
    rw [PMF.bind_bind]
    congr 1
    funext a
    rw [PMF.bind_map]
    simp_rw [PMF.map_bind]
    rw [PMF.bind_comm (K a) (Cslib.Probability.PMF.iid p m)]
    congr 1

/-- Reshaping `iid p (a * b)` into `iid (iid p b) a` via `finProdFinEquiv`. -/
private theorem iid_mul_map_equiv {α : Type*} (p : PMF α) (a b : ℕ) :
    (Cslib.Probability.PMF.iid p (a * b)).map (fun v i j ↦ v (finProdFinEquiv (i, j))) =
      Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid p b) a := by
  let e : (Fin (a * b) → α) ≃ (Fin a → Fin b → α) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl α)).trans (Equiv.curry (Fin a) (Fin b) α)
  have he : ∀ v i j, e v i j = v (finProdFinEquiv (i, j)) := fun v i j ↦ by
    simp [e, Equiv.arrowCongr, Equiv.curry]
  ext f
  have hmap : ((Cslib.Probability.PMF.iid p (a * b)).map (fun v i j ↦ v (finProdFinEquiv (i, j))))
      f = Cslib.Probability.PMF.iid p (a * b) (e.symm f) := by
    have hfun : (fun v i j ↦ v (finProdFinEquiv (i, j))) = ⇑e := by
      funext v i j; exact (he v i j).symm
    rw [hfun, PMF.map_apply]
    rw [tsum_eq_single (e.symm f)]
    · simp
    · intro v hv
      have hne : f ≠ e v := fun h ↦ hv (e.injective (by simp [h]))
      simp [hne]
  rw [hmap, Cslib.Probability.PMF.iid_apply, Cslib.Probability.PMF.iid_apply]
  simp_rw [Cslib.Probability.PMF.iid_apply]
  rw [← Fintype.prod_prod_type']
  refine (Fintype.prod_equiv finProdFinEquiv _ _ fun ij ↦ ?_).symm
  have : e.symm f (finProdFinEquiv ij) = f ij.1 ij.2 := by
    have h1 := he (e.symm f) ij.1 ij.2
    simpa using h1.symm
  rw [this]

/-- Single-block superset sampling lemma: if `q` dominates `α₀ · π` on `s`, `G` has probability
`≥ 1/2` under `iid π N`, and `N · exp(-α₀ · L) ≤ 1/4`, then `N · L` IID draws from `q` contain an
`N`-tuple in `G` with probability at least `1 / 4`. -/
private theorem superset_block_hit_prob_ge {α : Type*} (s : Finset α) (q π : PMF α)
    (hq : ∀ x ∈ q.support, x ∈ s) (hπ : ∀ x ∈ π.support, x ∈ s)
    {α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1)
    (hdom : ∀ x, α₀ * (π x).toReal ≤ (q x).toReal)
    {N L : ℕ} (hNL : (N : ℝ) * Real.exp (-α₀ * (L : ℝ)) ≤ 1 / 4)
    (G : Set (Fin N → α))
    (hG : (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.iid π N).toOuterMeasure G).toReal) :
    (1 / 4 : ℝ) ≤ ((Cslib.Probability.PMF.iid q (N * L)).toOuterMeasure
      { v : Fin (N * L) → α | ∃ idx : Fin N → Fin (N * L), (fun i ↦ v (idx i)) ∈ G }).toReal := by
  classical
  obtain ⟨ρ, hq_eq⟩ := pmf_coin_decomp s q π hq hπ hα0 hα1 hdom
  set bPMF : PMF Bool := coinPMF (Real.toNNReal α₀)
    (by exact_mod_cast (Real.coe_toNNReal α₀ hα0.le).trans_le hα1)
  let K : Bool → PMF α := fun b ↦ if b then π else ρ
  have hq_K : q = bPMF.bind K := hq_eq
  let HitGrid : Set (Fin N → Fin L → α) :=
    { w | ∃ idx : Fin N → Fin L, (fun i ↦ w i (idx i)) ∈ G }
  have hsub_pre : (fun v i j ↦ v (finProdFinEquiv (i, j))) ⁻¹' HitGrid ⊆
      { v : Fin (N * L) → α | ∃ idx : Fin N → Fin (N * L), (fun i ↦ v (idx i)) ∈ G } := by
    rintro v ⟨idx, hidx⟩
    exact ⟨fun i ↦ finProdFinEquiv (i, idx i), hidx⟩
  suffices hgrid : (1 / 4 : ℝ) ≤
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid q L) N).toOuterMeasure
        HitGrid).toReal by
    rw [← iid_mul_map_equiv q N L, PMF.toOuterMeasure_map_apply] at hgrid
    exact hgrid.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid q (N * L)).toOuterMeasure.mono hsub_pre))
  have hdecomp : Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid q L) N =
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).bind fun bs ↦
        Cslib.Probability.PMF.piFin fun i ↦ Cslib.Probability.PMF.piFin fun j ↦ K (bs i j) := by
    rw [hq_K, iid_bind_eq_piFin bPMF K L, iid_bind_eq_piFin]
  let GoodBS : Set (Fin N → Fin L → Bool) := { bs | ∀ i : Fin N, ∃ j : Fin L, bs i j = true }
  have hGoodBS_prob : (3 / 4 : ℝ) ≤
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
        GoodBS).toReal := by
    have hfail : ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
        GoodBSᶜ).toReal ≤ 1 / 4 := by
      have hcompl_sub : GoodBSᶜ ⊆ ⋃ i : Fin N, { bs : Fin N → Fin L → Bool |
          ∀ j : Fin L, bs i j ≠ true } := by
        intro bs hbs
        simp only [GoodBS, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hbs
        obtain ⟨i, hi⟩ := hbs
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      have hunion : (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
          GoodBSᶜ ≤ ∑ i : Fin N,
            (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
              { bs | ∀ j : Fin L, bs i j ≠ true } := by
        calc
          _ ≤ (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
                (⋃ i : Fin N, { bs | ∀ j : Fin L, bs i j ≠ true }) :=
            MeasureTheory.OuterMeasure.mono _ hcompl_sub
          _ ≤ ∑' i : Fin N,
                (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
                  { bs | ∀ j : Fin L, bs i j ≠ true } := MeasureTheory.measure_iUnion_le _
          _ = _ := tsum_fintype _
      have hterm : ∀ i : Fin N,
          ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
            { bs | ∀ j : Fin L, bs i j ≠ true }).toReal ≤ Real.exp (-α₀ * (L : ℝ)) := by
        intro i
        have heval : (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).map
            (fun bs ↦ bs i) = Cslib.Probability.PMF.iid bPMF L := by
          rw [← Cslib.Probability.PMF.piFin_const, Cslib.Probability.PMF.piFin_map_eval]
        have hpre := congrArg (fun μ : PMF (Fin L → Bool) ↦
          (μ.toOuterMeasure
            { row : Fin L → Bool | ∀ j : Fin L, row j ∉ ({true} : Set Bool) }).toReal) heval
        rw [PMF.toOuterMeasure_map_apply] at hpre
        have hpre_eq : ((fun bs : Fin N → Fin L → Bool ↦ bs i) ⁻¹'
            { row : Fin L → Bool | ∀ j : Fin L, row j ∉ ({true} : Set Bool) }) =
            { bs : Fin N → Fin L → Bool | ∀ j : Fin L, bs i j ≠ true } := by
          ext bs; simp
        rw [hpre_eq] at hpre
        rw [hpre]
        refine iid_miss_prob_le bPMF {true} ?_ L
        have htrue : (bPMF.toOuterMeasure ({true} : Set Bool)).toReal = α₀ := by
          rw [PMF.toOuterMeasure_apply, tsum_eq_single true]
          · simp [bPMF, coinPMF_apply, Real.coe_toNNReal _ hα0.le]
          · intro b hb; simp [Set.indicator, hb]
        linarith
      have htoReal :
          ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
            GoodBSᶜ).toReal ≤ ∑ i : Fin N,
            ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
              { bs | ∀ j : Fin L, bs i j ≠ true }).toReal := by
        calc
          _ ≤ (∑ i : Fin N,
                (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
                  { bs | ∀ j : Fin L, bs i j ≠ true }).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦
              Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hunion
          _ = _ := ENNReal.toReal_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      calc
        _ ≤ ∑ _i : Fin N, Real.exp (-α₀ * (L : ℝ)) :=
          htoReal.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
        _ = (N : ℝ) * Real.exp (-α₀ * (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 1 / 4 := hNL
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N) GoodBS
    linarith
  have hcond : ∀ bs ∈ GoodBS,
      (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.piFin fun i : Fin N ↦
        Cslib.Probability.PMF.piFin fun j : Fin L ↦ K (bs i j)).toOuterMeasure HitGrid).toReal := by
    intro bs hbs
    choose idx hidx using hbs
    let proj : (Fin N → Fin L → α) → (Fin N → α) := fun w i ↦ w i (idx i)
    have hproj_dist : (Cslib.Probability.PMF.piFin fun i : Fin N ↦
        Cslib.Probability.PMF.piFin fun j : Fin L ↦ K (bs i j)).map proj =
        Cslib.Probability.PMF.iid π N := by
      have h1 := (Cslib.Probability.PMF.piFin_map
        (fun i : Fin N ↦ Cslib.Probability.PMF.piFin fun j : Fin L ↦ K (bs i j))
        (fun i row ↦ row (idx i))).symm
      rw [← Cslib.Probability.PMF.piFin_const]
      refine h1.trans ?_
      congr 1
      funext i
      rw [Cslib.Probability.PMF.piFin_map_eval]
      simp [K, hidx i]
    have hsub : proj ⁻¹' G ⊆ HitGrid := fun w hw ↦ ⟨idx, hw⟩
    calc
      (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.iid π N).toOuterMeasure G).toReal := hG
      _ = ((Cslib.Probability.PMF.piFin fun i : Fin N ↦
            Cslib.Probability.PMF.piFin fun j : Fin L ↦ K (bs i j)).toOuterMeasure
              (proj ⁻¹' G)).toReal := by
        rw [← hproj_dist, PMF.toOuterMeasure_map_apply]
      _ ≤ ((Cslib.Probability.PMF.piFin fun i : Fin N ↦
            Cslib.Probability.PMF.piFin fun j : Fin L ↦ K (bs i j)).toOuterMeasure
              HitGrid).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub)
  rw [hdecomp]
  have hlower : ENNReal.ofReal (1 / 2 : ℝ) *
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure GoodBS ≤
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).bind fun bs ↦
        Cslib.Probability.PMF.piFin fun i ↦
          Cslib.Probability.PMF.piFin fun j ↦ K (bs i j)).toOuterMeasure HitGrid := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left,
      tsum_fintype, tsum_fintype]
    refine Finset.sum_le_sum fun bs _ ↦ ?_
    by_cases hbs : bs ∈ GoodBS
    · simp only [Set.indicator_of_mem hbs]
      rw [mul_comm (ENNReal.ofReal (1 / 2 : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      exact (ENNReal.ofReal_le_iff_le_toReal
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr (hcond bs hbs)
    · simp [Set.indicator_of_notMem hbs]
  have htoR : (1 / 2 : ℝ) *
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).toOuterMeasure
        GoodBS).toReal ≤
      (((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid bPMF L) N).bind fun bs ↦
        Cslib.Probability.PMF.piFin fun i ↦
          Cslib.Probability.PMF.piFin fun j ↦ K (bs i j)).toOuterMeasure HitGrid).toReal := by
    have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hlower
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1
  linarith

/-- **Boosted `R`-Pool Superset Sampling Lemma**: drawing `R` independent pools of `N * L` IID
samples from `q ≥ α₀ · π` fails to hit an event `G` (of `π^N`-probability `≥ 1/2`) in ALL `R`
pools with probability at most `exp(-R / 4)`, provided `N · exp(-α₀ · L) ≤ 1/4`. -/
theorem superset_reps_miss_prob_le {α : Type*} (s : Finset α) (q π : PMF α)
    (hq : ∀ x ∈ q.support, x ∈ s) (hπ : ∀ x ∈ π.support, x ∈ s)
    {α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1)
    (hdom : ∀ x, α₀ * (π x).toReal ≤ (q x).toReal)
    {N L R : ℕ} (hNL : (N : ℝ) * Real.exp (-α₀ * (L : ℝ)) ≤ 1 / 4)
    (G : Set (Fin N → α))
    (hG : (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.iid π N).toOuterMeasure G).toReal) :
    ((Cslib.Probability.PMF.iid q (R * (N * L))).toOuterMeasure
      { v : Fin (R * (N * L)) → α | ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
        (fun i ↦ v (finProdFinEquiv (rep, idx i))) ∉ G }).toReal ≤
      Real.exp (-(1 / 4 : ℝ) * (R : ℝ)) := by
  let HitBlock : Set (Fin (N * L) → α) :=
    { blk | ∃ idx : Fin N → Fin (N * L), (fun i ↦ blk (idx i)) ∈ G }
  have hblk : (1 / 4 : ℝ) ≤
      ((Cslib.Probability.PMF.iid q (N * L)).toOuterMeasure HitBlock).toReal :=
    superset_block_hit_prob_ge s q π hq hπ hα0 hα1 hdom hNL G hG
  have hmiss := iid_miss_prob_le (Cslib.Probability.PMF.iid q (N * L)) HitBlock hblk R
  rw [← iid_mul_map_equiv q R (N * L), PMF.toOuterMeasure_map_apply] at hmiss
  have hpre_eq : (fun v rep j ↦ v (finProdFinEquiv (rep, j))) ⁻¹'
      { blks : Fin R → Fin (N * L) → α | ∀ rep : Fin R, blks rep ∉ HitBlock } =
      { v : Fin (R * (N * L)) → α | ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
        (fun i ↦ v (finProdFinEquiv (rep, idx i))) ∉ G } := by
    ext v
    simp [HitBlock]
  rw [hpre_eq] at hmiss
  exact hmiss

/-! ## Section 2: Inaba's Lemma (`z = 2`) and Weiszfeld-Reweighting (`z = 1`) -/

/-- Helper: product of finite sums equals sum of products over `Fintype.piFinset`. -/
private theorem sum_piFinset_prod {E : Type*} {N : ℕ} (s : Finset E) (f : Fin N → E → ℝ) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin N ↦ s), ∏ k : Fin N, f k (u k) =
      ∏ k : Fin N, ∑ x ∈ s, f k x := by
  classical
  have h1 := Fintype.prod_sum (fun (k : Fin N) (x : { a : E // a ∈ s }) ↦ f k x.1)
  have hrhs : (∏ k : Fin N, ∑ x : { a : E // a ∈ s }, f k x.1) =
      ∏ k : Fin N, ∑ x ∈ s, f k x :=
    Finset.prod_congr rfl fun k _ ↦ Finset.sum_coe_sort s (f k)
  rw [hrhs] at h1
  rw [h1]
  refine Finset.sum_bij (fun (u : Fin N → E) hu ↦ fun k ↦ ⟨u k, Fintype.mem_piFinset.mp hu k⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro u₁ _ u₂ _ heq
    funext k
    exact congrArg Subtype.val (congrFun heq k)
  · intro g _
    refine ⟨fun k ↦ (g k).1, Fintype.mem_piFinset.mpr fun k ↦ (g k).2, ?_⟩
    funext k; rfl

/-- Uniform centroid `(1 / N) • ∑ i : Fin N, u i` of an `N`-tuple in a real vector space. -/
noncomputable def tupleCentroid {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (u : Fin N → E) : E :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, u i

/-- **Bias–variance identity** in any real inner product space `E`: for any probability distribution
`π` supported on `s` with mean `μ = ∑ x ∈ s, π(x) • x`,
`∑ x ∈ s, π(x) · ‖x - c‖² = ∑ x ∈ s, π(x) · ‖x - μ‖² + ‖μ - c‖²`. -/
theorem bias_variance_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset E) (π : PMF E) (hπ : ∀ x ∈ π.support, x ∈ s) (c : E) :
    let μ : E := ∑ x ∈ s, (π x).toReal • x
    ∑ x ∈ s, (π x).toReal * ‖x - c‖ ^ 2 =
      (∑ x ∈ s, (π x).toReal * ‖x - μ‖ ^ 2) + ‖μ - c‖ ^ 2 := by
  intro μ
  have hsum1 : ∑ x ∈ s, (π x).toReal = 1 := finset_sum_pmf_toReal_eq_one hπ
  have hzero_vec : ∑ x ∈ s, (π x).toReal • (x - μ) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    exact sub_self μ
  have hcross : ∑ x ∈ s, (π x).toReal * ⟪x - μ, μ - c⟫ = 0 := by
    calc
      ∑ x ∈ s, (π x).toReal * ⟪x - μ, μ - c⟫
          = ∑ x ∈ s, ⟪(π x).toReal • (x - μ), μ - c⟫ := by
        refine Finset.sum_congr rfl fun x _ ↦ (real_inner_smul_left (x - μ) (μ - c) _).symm
      _ = ⟪∑ x ∈ s, (π x).toReal • (x - μ), μ - c⟫ := (sum_inner ..).symm
      _ = 0 := by rw [hzero_vec, inner_zero_left]
  have hpt : ∀ x : E, (π x).toReal * ‖x - c‖ ^ 2 =
      ((π x).toReal * ‖x - μ‖ ^ 2 + (π x).toReal * (2 * ⟪x - μ, μ - c⟫)) +
        (π x).toReal * ‖μ - c‖ ^ 2 := by
    intro x
    have hsplit : x - c = (x - μ) + (μ - c) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  calc
    ∑ x ∈ s, (π x).toReal * ‖x - c‖ ^ 2
        = ∑ x ∈ s, (((π x).toReal * ‖x - μ‖ ^ 2 + (π x).toReal * (2 * ⟪x - μ, μ - c⟫)) +
            (π x).toReal * ‖μ - c‖ ^ 2) := Finset.sum_congr rfl fun x _ ↦ hpt x
    _ = (∑ x ∈ s, (π x).toReal * ‖x - μ‖ ^ 2) +
          2 * (∑ x ∈ s, (π x).toReal * ⟪x - μ, μ - c⟫) +
          (∑ x ∈ s, (π x).toReal) * ‖μ - c‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (∑ x ∈ s, (π x).toReal * ‖x - μ‖ ^ 2) + ‖μ - c‖ ^ 2 := by
        rw [hcross, mul_zero, add_zero, hsum1, one_mul]

/-- **Inaba's Expectation Lemma**: for `N > 0` IID draws `u : Fin N → E` from a finite-support
distribution `π` with mean `μ`, `𝔼[‖tupleCentroid u - μ‖²] = (1 / N) · 𝔼[‖X - μ‖²]`. -/
theorem inaba_centroid_expect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset E) (π : PMF E) (hπ : ∀ x ∈ π.support, x ∈ s) {N : ℕ} (hN : 0 < N) :
    let μ : E := ∑ x ∈ s, (π x).toReal • x
    let S_all : Finset (Fin N → E) := Fintype.piFinset fun _ : Fin N ↦ s
    ∑ u ∈ S_all, ((Cslib.Probability.PMF.iid π N) u).toReal * ‖tupleCentroid u - μ‖ ^ 2 =
      (∑ x ∈ s, (π x).toReal * ‖x - μ‖ ^ 2) / (N : ℝ) := by
  intro μ S_all
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum1 : ∑ x ∈ s, (π x).toReal = 1 := finset_sum_pmf_toReal_eq_one hπ
  have hzero_vec : ∑ x ∈ s, (π x).toReal • (x - μ) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    exact sub_self μ
  have hcent_sub : ∀ u : Fin N → E,
      ‖tupleCentroid u - μ‖ ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ⟪u i - μ, u j - μ⟫ := by
    intro u
    have hvec : tupleCentroid u - μ = ((N : ℝ)⁻¹) • ∑ i : Fin N, (u i - μ) := by
      unfold tupleCentroid
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ N μ, smul_sub, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hNpos.le), mul_pow,
      inv_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum ..
  have hpush : ∑ u ∈ S_all, ((Cslib.Probability.PMF.iid π N) u).toReal * ‖tupleCentroid u - μ‖ ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ u ∈ S_all, ∑ j : Fin N,
        ((Cslib.Probability.PMF.iid π N) u).toReal * ⟪u i - μ, u j - μ⟫ := by
    calc
      _ = ∑ u ∈ S_all, ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            ((Cslib.Probability.PMF.iid π N) u).toReal * ⟪u i - μ, u j - μ⟫ := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hcent_sub u, ← mul_assoc, mul_comm _ (((N : ℝ) ^ 2)⁻¹), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
      _ = ((N : ℝ) ^ 2)⁻¹ * ∑ u ∈ S_all, ∑ i : Fin N, ∑ j : Fin N,
            ((Cslib.Probability.PMF.iid π N) u).toReal * ⟪u i - μ, u j - μ⟫ :=
        (Finset.mul_sum ..).symm
      _ = _ := by rw [Finset.sum_comm]
  rw [hpush]
  have hinner_pair : ∀ i : Fin N,
      ∑ u ∈ S_all, ∑ j : Fin N, ((Cslib.Probability.PMF.iid π N) u).toReal *
        ⟪u i - μ, u j - μ⟫ = ∑ x ∈ s, (π x).toReal * ‖x - μ‖ ^ 2 := by
    intro i
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin N,
        ∑ u ∈ S_all, ((Cslib.Probability.PMF.iid π N) u).toReal * ⟪u i - μ, u j - μ⟫ =
          if j = i then ∑ x ∈ s, (π x).toReal * ‖x - μ‖ ^ 2 else 0 := by
      intro j
      have hprod_toReal : ∀ u : Fin N → E,
          ((Cslib.Probability.PMF.iid π N) u).toReal = ∏ k : Fin N, (π (u k)).toReal := fun u ↦ by
        rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
      simp_rw [hprod_toReal]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, real_inner_self_eq_norm_sq]
        have hf : ∑ u ∈ S_all, (∏ k : Fin N, (π (u k)).toReal) * ‖u j - μ‖ ^ 2 =
            ∑ u ∈ S_all, ∏ k : Fin N,
              (if k = j then (π (u k)).toReal * ‖u k - μ‖ ^ 2 else (π (u k)).toReal) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hL := (Finset.mul_prod_erase Finset.univ (fun k ↦ (π (u k)).toReal)
            (Finset.mem_univ j)).symm
          have hR := (Finset.mul_prod_erase Finset.univ
            (fun k ↦ if k = j then (π (u k)).toReal * ‖u k - μ‖ ^ 2 else (π (u k)).toReal)
            (Finset.mem_univ j)).symm
          simp only [↓reduceIte] at hR
          have heq : ∏ k ∈ Finset.univ.erase j,
              (if k = j then (π (u k)).toReal * ‖u k - μ‖ ^ 2 else (π (u k)).toReal) =
              ∏ k ∈ Finset.univ.erase j, (π (u k)).toReal :=
            Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
          rw [hL, hR, heq]
          ring
        rw [hf]
        dsimp only [S_all]
        rw [sum_piFinset_prod s (fun k x ↦
          if k = j then (π x).toReal * ‖x - μ‖ ^ 2 else (π x).toReal)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have hrest : ∏ k ∈ Finset.univ.erase j,
            ∑ x ∈ s, (if k = j then (π x).toReal * ‖x - μ‖ ^ 2 else (π x).toReal) = 1 := by
          refine Finset.prod_eq_one fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp only [hkj, ↓reduceIte]
          exact hsum1
        rw [hrest, mul_one]
      · simp only [hji, ↓reduceIte]
        have hupd : ∀ u ∈ S_all, ∑ y ∈ s,
            (∏ k : Fin N, (π (Function.update u j y k)).toReal) *
              ⟪Function.update u j y i - μ, Function.update u j y j - μ⟫ = 0 := by
          intro u _
          have hterm_y : ∀ y ∈ s,
              (∏ k : Fin N, (π (Function.update u j y k)).toReal) *
                ⟪Function.update u j y i - μ, Function.update u j y j - μ⟫ =
              (∏ k ∈ Finset.univ.erase j, (π (u k)).toReal) *
                ⟪u i - μ, (π y).toReal • (y - μ)⟫ := by
            intro y _
            rw [Function.update_of_ne (Ne.symm hji), Function.update_self,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
              real_inner_smul_right]
            have her : ∏ k ∈ Finset.univ.erase j, (π (Function.update u j y k)).toReal =
                ∏ k ∈ Finset.univ.erase j, (π (u k)).toReal :=
              Finset.prod_congr rfl fun k hk ↦ by
                rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
            rw [her]
            ring
          rw [Finset.sum_congr rfl hterm_y, ← Finset.mul_sum, ← inner_sum, hzero_vec,
            inner_zero_right, mul_zero]
        have hdouble : ∑ u ∈ S_all, ∑ y ∈ s,
            (∏ k : Fin N, (π (Function.update u j y k)).toReal) *
              ⟪Function.update u j y i - μ, Function.update u j y j - μ⟫ = 0 :=
          Finset.sum_eq_zero hupd
        have hswap : ∑ u ∈ S_all, ∑ y ∈ s,
            (∏ k : Fin N, (π (Function.update u j y k)).toReal) *
              ⟪Function.update u j y i - μ, Function.update u j y j - μ⟫ =
            ∑ _z ∈ s, ∑ v ∈ S_all,
              (∏ k : Fin N, (π (v k)).toReal) * ⟪v i - μ, v j - μ⟫ := by
          rw [← Finset.sum_product', ← Finset.sum_product']
          refine Finset.sum_bij' (fun p _ ↦ (p.1 j, Function.update p.1 j p.2))
            (fun q _ ↦ (Function.update q.2 j q.1, q.2 j)) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨u, y⟩ hp
            simp only [Finset.mem_product, Fintype.mem_piFinset, S_all] at hp ⊢
            refine ⟨hp.1 j, fun k ↦ ?_⟩
            by_cases hkj : k = j
            · subst hkj; simpa using hp.2
            · simpa [hkj] using hp.1 k
          · rintro ⟨z, v⟩ hq
            simp only [Finset.mem_product, Fintype.mem_piFinset, S_all] at hq ⊢
            refine ⟨fun k ↦ ?_, hq.2 j⟩
            by_cases hkj : k = j
            · subst hkj; simpa using hq.1
            · simpa [hkj] using hq.2 k
          · rintro ⟨u, y⟩ _
            ext <;> simp
          · rintro ⟨z, v⟩ _
            ext <;> simp
          · rintro ⟨u, y⟩ _
            rfl
        rw [hswap, Finset.sum_const, nsmul_eq_mul] at hdouble
        have hs_pos : (0 : ℝ) < (s.card : ℝ) := by
          by_contra h0
          push Not at h0
          have hsc0 : s.card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
          have hsemp : s = ∅ := Finset.card_eq_zero.mp hsc0
          rw [hsemp, Finset.sum_empty] at hsum1
          norm_num at hsum1
        exact (mul_eq_zero.mp hdouble).resolve_left hs_pos.ne'
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner_pair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpos.ne']

/-- **Inaba's High-Probability Lemma (`z = 2`)**: for `0 < η` and `N ≥ ⌈2 / η⌉`, a uniform centroid
of `N` IID draws from `π` has `z = 2` cost at most `(1 + η) · Var(π)` with probability `≥ 1/2`. -/
theorem inaba_centroid_prob_good {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset E) (π : PMF E) (hπ : ∀ x ∈ π.support, x ∈ s)
    {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : 2 / η ≤ (N : ℝ)) :
    let μ : E := ∑ x ∈ s, (π x).toReal • x
    (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.iid π N).toOuterMeasure
      { u : Fin N → E | ∑ x ∈ s, (π x).toReal * ‖x - tupleCentroid u‖ ^ 2 ≤
        (1 + η) * ∑ x ∈ s, (π x).toReal * ‖x - μ‖ ^ 2 }).toReal := by
  intro μ
  have hNpos_real : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hNpos_real
  set V : ℝ := ∑ x ∈ s, (π x).toReal * ‖x - μ‖ ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  let S_all : Finset (Fin N → E) := Fintype.piFinset fun _ : Fin N ↦ s
  have hsupp : ∀ u ∈ (Cslib.Probability.PMF.iid π N).support, u ∈ S_all := by
    intro u hu
    rw [Cslib.Probability.PMF.mem_support_iid_iff] at hu
    exact Fintype.mem_piFinset.mpr fun i ↦ hπ (u i) (hu i)
  have hexp := inaba_centroid_expect s π hπ hNpos
  dsimp only at hexp
  have hset_eq : { u : Fin N → E | ∑ x ∈ s, (π x).toReal * ‖x - tupleCentroid u‖ ^ 2 ≤
      (1 + η) * V } = { u : Fin N → E | ‖tupleCentroid u - μ‖ ^ 2 ≤ η * V } := by
    ext u
    simp only [Set.mem_ofPred_eq]
    have hbv := bias_variance_identity s π hπ (tupleCentroid u)
    dsimp only at hbv
    rw [hbv, norm_sub_rev]
    dsimp only [V]
    constructor <;> intro h <;> linarith
  rw [hset_eq]
  suffices hbad : ((Cslib.Probability.PMF.iid π N).toOuterMeasure
      { u : Fin N → E | η * V < ‖tupleCentroid u - μ‖ ^ 2 }).toReal ≤ 1 / 2 by
    have hcompl : { u : Fin N → E | ‖tupleCentroid u - μ‖ ^ 2 ≤ η * V }ᶜ =
        { u : Fin N → E | η * V < ‖tupleCentroid u - μ‖ ^ 2 } := by ext u; simp
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.iid π N) { u : Fin N → E | ‖tupleCentroid u - μ‖ ^ 2 ≤ η * V }
    rw [hcompl] at hsum
    linarith
  by_cases hV0 : V = 0
  · rw [hV0, mul_zero]
    have hexp0 : ∑ u ∈ S_all, ((Cslib.Probability.PMF.iid π N) u).toReal *
        ‖tupleCentroid u - μ‖ ^ 2 = 0 := by
      rw [hexp]
      change V / (N : ℝ) = 0
      rw [hV0, zero_div]
    rw [toOuterMeasure_toReal_eq_sum_filter hsupp]
    have hzero : ∑ u ∈ S_all.filter (· ∈ { u : Fin N → E | 0 < ‖tupleCentroid u - μ‖ ^ 2 }),
        ((Cslib.Probability.PMF.iid π N) u).toReal = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huS := (Finset.mem_filter.mp hu).1
      have hgt : 0 < ‖tupleCentroid u - μ‖ ^ 2 := (Finset.mem_filter.mp hu).2
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mp hexp0 u huS
      rcases mul_eq_zero.mp h0 with hp | hn
      · exact hp
      · linarith
    rw [hzero]
    norm_num
  · have hVpos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have htpos : 0 < η * V := mul_pos hη hVpos
    have hsub : { u : Fin N → E | η * V < ‖tupleCentroid u - μ‖ ^ 2 } ⊆
        { u : Fin N → E | η * V ≤ ‖tupleCentroid u - μ‖ ^ 2 } := by
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu ⊢
      exact le_of_lt hu
    calc
      ((Cslib.Probability.PMF.iid π N).toOuterMeasure
          { u : Fin N → E | η * V < ‖tupleCentroid u - μ‖ ^ 2 }).toReal
          ≤ ((Cslib.Probability.PMF.iid π N).toOuterMeasure
              { u : Fin N → E | η * V ≤ ‖tupleCentroid u - μ‖ ^ 2 }).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub)
      _ ≤ (∑ u ∈ S_all, ((Cslib.Probability.PMF.iid π N) u).toReal * ‖tupleCentroid u - μ‖ ^ 2) /
            (η * V) := markov_finset_pmf hsupp (fun _ _ ↦ sq_nonneg _) htpos
      _ = (V / (N : ℝ)) / (η * V) := by rw [hexp]
      _ = 1 / (η * (N : ℝ)) := by field_simp [hVpos.ne', hNpos_real.ne', hη.ne']
      _ ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        have := (div_le_iff₀ hη).mp hN
        linarith

/-- Existence of a global Euclidean 1-median `cstar` minimizing `∑ x ∈ s, π(x) * ‖x - y‖` over
all `y ∈ E`, lying in the finite-dimensional span of `s`. -/
theorem exists_euclid_1median {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset E) (π : PMF E) (hπ : ∀ x ∈ π.support, x ∈ s) :
    ∃ cstar : E, ∀ y : E,
      ∑ x ∈ s, (π x).toReal * ‖x - cstar‖ ≤ ∑ x ∈ s, (π x).toReal * ‖x - y‖ := by
  let V : Submodule ℝ E := Submodule.span ℝ (s : Set E)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet s)
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let F : V → ℝ := fun y ↦ ∑ x ∈ s, (π x).toReal * ‖x - (y : E)‖
  have hF_cont : Continuous F := by
    unfold F
    fun_prop
  have hsum1 : ∑ x ∈ s, (π x).toReal = 1 := finset_sum_pmf_toReal_eq_one hπ
  set M₀ : ℝ := ∑ x ∈ s, (π x).toReal * ‖x‖
  have hM₀_nn : 0 ≤ M₀ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  set R : ℝ := 2 * M₀ + 1
  have hK_comp : IsCompact (Metric.closedBall (0 : V) R) := isCompact_closedBall (0 : V) R
  have hK_ne : (Metric.closedBall (0 : V) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨cV, _, hcV_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont.continuousOn
  refine ⟨(cV : E), fun y ↦ ?_⟩
  let yV : V := V.orthogonalProjectionOnto y
  have hproj_le : ∑ x ∈ s, (π x).toReal * ‖x - (yV : E)‖ ≤ ∑ x ∈ s, (π x).toReal * ‖x - y‖ := by
    refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hxV : x ∈ V := Submodule.subset_span hx
    have hpx : (V.orthogonalProjectionOnto x : E) = x :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxV⟩)
    have hdiff : x - (yV : E) = (V.orthogonalProjectionOnto (x - y) : E) := by
      rw [map_sub, Submodule.coe_sub, hpx]
    rw [hdiff]
    have hnorm := Submodule.orthogonalProjectionOnto_norm_le (K := V)
    exact (V.orthogonalProjectionOnto.le_opNorm (x - y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hnorm)
  have hcV_le_yV : F cV ≤ F yV := by
    by_cases hmem : yV ∈ Metric.closedBall (0 : V) R
    · exact hcV_min hmem
    · have hgt : R < ‖yV‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      have hcV_le0 : F cV ≤ F 0 := hcV_min (Metric.mem_closedBall_self (by positivity))
      have hF0 : F 0 = M₀ := by simp [F, M₀]
      have hFy : ‖yV‖ - M₀ ≤ F yV := by
        have htri : ∀ x ∈ s, ‖(yV : E)‖ - ‖x‖ ≤ ‖x - (yV : E)‖ := fun x _ ↦ by
          have := norm_sub_norm_le (yV : E) x
          rw [norm_sub_rev] at this
          exact this
        calc
          ‖yV‖ - M₀ = ∑ x ∈ s, (π x).toReal * (‖(yV : E)‖ - ‖x‖) := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
            rfl
          _ ≤ F yV := Finset.sum_le_sum fun x hx ↦
            mul_le_mul_of_nonneg_left (htri x hx) ENNReal.toReal_nonneg
      linarith
  exact hcV_le_yV.trans hproj_le

/-- Elementary subgradient bound at a 1-median `cstar` (no limits needed): for any unit vector `v`
and any tolerance `δ₀ > 0`,
`∑_{x ∈ s, x ≠ cstar} π(x) · ⟪x - cstar, v⟫ / ‖x - cstar‖ ≤ π(cstar) + δ₀`. -/
private theorem euclid_1median_subgrad_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (s : Finset E) (π : PMF E) (hπ : ∀ x ∈ π.support, x ∈ s)
    {cstar : E} (hmin : ∀ y : E,
      ∑ x ∈ s, (π x).toReal * ‖x - cstar‖ ≤ ∑ x ∈ s, (π x).toReal * ‖x - y‖)
    {v : E} (hv : ‖v‖ = 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∑ x ∈ s.erase cstar, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖) ≤
      (π cstar).toReal + δ₀ := by
  by_cases hemp : (s.erase cstar).Nonempty
  · obtain ⟨x₀, hx₀, hx₀min⟩ := Finset.exists_min_image (s.erase cstar)
      (fun x ↦ ‖x - cstar‖) hemp
    have hdmin_pos : 0 < ‖x₀ - cstar‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hx₀).1)
    set dmin : ℝ := ‖x₀ - cstar‖
    set t : ℝ := min (dmin / 2) (δ₀ * dmin / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_δ : t / dmin ≤ δ₀ / 2 := by
      rw [div_le_iff₀ hdmin_pos]
      calc t ≤ δ₀ * dmin / 2 := min_le_right _ _
        _ = δ₀ / 2 * dmin := by ring
    have hopt := hmin (cstar + t • v)
    have hdiff_nn : 0 ≤ ∑ x ∈ s, (π x).toReal * ((‖x - (cstar + t • v)‖ - ‖x - cstar‖) / t) := by
      have hrew : ∑ x ∈ s, (π x).toReal * ((‖x - (cstar + t • v)‖ - ‖x - cstar‖) / t) =
          (∑ x ∈ s, (π x).toReal * ‖x - (cstar + t • v)‖ -
            ∑ x ∈ s, (π x).toReal * ‖x - cstar‖) / t := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hrew]
      exact div_nonneg (by linarith) ht_pos.le
    have hpt : ∀ x ∈ s.erase cstar,
        (‖x - (cstar + t • v)‖ - ‖x - cstar‖) / t ≤
          -(⟪x - cstar, v⟫ / ‖x - cstar‖) + δ₀ := by
      intro x hx
      have hdx_ge : dmin ≤ ‖x - cstar‖ := hx₀min x hx
      have hdx_pos : 0 < ‖x - cstar‖ := lt_of_lt_of_le hdmin_pos hdx_ge
      have hsub_eq : x - (cstar + t • v) = (x - cstar) - t • v := by abel
      rw [hsub_eq]
      set a : E := x - cstar
      have htv : ‖t • v‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv, mul_one]
      have hnorm_ge : ‖a‖ - t ≤ ‖a - t • v‖ := by
        have := norm_sub_norm_le a (t • v); linarith
      have hnorm_le : ‖a - t • v‖ ≤ ‖a‖ + t := by
        have := norm_sub_le a (t • v); linarith
      have hden_pos : 0 < ‖a - t • v‖ + ‖a‖ := by positivity
      have hrat : (‖a - t • v‖ - ‖a‖) / t = (-2 * ⟪a, v⟫ + t) / (‖a - t • v‖ + ‖a‖) := by
        have hsq : ‖a - t • v‖ ^ 2 - ‖a‖ ^ 2 = t * (-2 * ⟪a, v⟫ + t) := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv, mul_one,
            real_inner_smul_right]
          ring
        have hfac : (‖a - t • v‖ - ‖a‖) * (‖a - t • v‖ + ‖a‖) = t * (-2 * ⟪a, v⟫ + t) := by
          linarith
        rw [div_eq_div_iff ht_pos.ne' hden_pos.ne']
        linarith
      rw [hrat]
      have hcs : |⟪a, v⟫| ≤ ‖a‖ := by
        have := abs_real_inner_le_norm a v
        rwa [hv, mul_one] at this
      have hdiff_id : (-2 * ⟪a, v⟫ + t) / (‖a - t • v‖ + ‖a‖) + ⟪a, v⟫ / ‖a‖ =
          (⟪a, v⟫ * (‖a - t • v‖ - ‖a‖) + t * ‖a‖) / ((‖a - t • v‖ + ‖a‖) * ‖a‖) := by
        field_simp [hden_pos.ne', hdx_pos.ne']
        ring
      have hnum_le : ⟪a, v⟫ * (‖a - t • v‖ - ‖a‖) + t * ‖a‖ ≤ 2 * t * ‖a‖ := by
        have habs_diff : |‖a - t • v‖ - ‖a‖| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmul := mul_le_mul hcs habs_diff (abs_nonneg _) (norm_nonneg a)
        have h1 : ⟪a, v⟫ * (‖a - t • v‖ - ‖a‖) ≤ |⟪a, v⟫| * |‖a - t • v‖ - ‖a‖| := by
          rw [← abs_mul]; exact le_abs_self _
        linarith
      have hden_ge : ‖a‖ * ‖a‖ ≤ (‖a - t • v‖ + ‖a‖) * ‖a‖ := by
        have : ‖a‖ ≤ ‖a - t • v‖ + ‖a‖ := by linarith [norm_nonneg (a - t • v)]
        exact mul_le_mul_of_nonneg_right this hdx_pos.le
      have hquot : (⟪a, v⟫ * (‖a - t • v‖ - ‖a‖) + t * ‖a‖) / ((‖a - t • v‖ + ‖a‖) * ‖a‖) ≤
          2 * (t / ‖a‖) := by
        calc
          _ ≤ (2 * t * ‖a‖) / ((‖a - t • v‖ + ‖a‖) * ‖a‖) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ (2 * t * ‖a‖) / (‖a‖ * ‖a‖) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = 2 * (t / ‖a‖) := by field_simp [hdx_pos.ne']
      have ht_a : t / ‖a‖ ≤ δ₀ / 2 :=
        (div_le_div_of_nonneg_left ht_pos.le hdmin_pos hdx_ge).trans ht_δ
      linarith
    have hsum_er : ∑ x ∈ s.erase cstar,
        (π x).toReal * ((‖x - (cstar + t • v)‖ - ‖x - cstar‖) / t) ≤
        -(∑ x ∈ s.erase cstar, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖)) +
          (∑ x ∈ s.erase cstar, (π x).toReal) * δ₀ := by
      calc
        _ ≤ ∑ x ∈ s.erase cstar, (π x).toReal * (-(⟪x - cstar, v⟫ / ‖x - cstar‖) + δ₀) :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hpt x hx) ENNReal.toReal_nonneg
        _ = _ := by
          simp_rw [mul_add, mul_neg]
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    have hsum_le1 : ∑ x ∈ s.erase cstar, (π x).toReal ≤ 1 := by
      calc
        ∑ x ∈ s.erase cstar, (π x).toReal ≤ ∑ x ∈ s, (π x).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) fun _ _ _ ↦
            ENNReal.toReal_nonneg
        _ = 1 := finset_sum_pmf_toReal_eq_one hπ
    have hsplit : ∑ x ∈ s, (π x).toReal * ((‖x - (cstar + t • v)‖ - ‖x - cstar‖) / t) ≤
        (π cstar).toReal +
          ∑ x ∈ s.erase cstar, (π x).toReal * ((‖x - (cstar + t • v)‖ - ‖x - cstar‖) / t) := by
      by_cases hc : cstar ∈ s
      · rw [← Finset.add_sum_erase s _ hc]
        have hcval : (‖cstar - (cstar + t • v)‖ - ‖cstar - cstar‖) / t = 1 := by
          have : cstar - (cstar + t • v) = -(t • v) := by abel
          rw [this, sub_self, norm_zero, sub_zero, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht_pos, hv, mul_one, div_self ht_pos.ne']
        rw [hcval, mul_one]
      · rw [Finset.erase_eq_of_notMem hc]
        linarith [ENNReal.toReal_nonneg (a := π cstar)]
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty]
    linarith [ENNReal.toReal_nonneg (a := π cstar)]

/-- **Unified Weiszfeld-Reweighting + Inaba Lemma (`z = 1`)**: for any finite-support distribution
`π` on `s ⊆ E`, `0 < η ≤ 1`, and `N ≥ ⌈36 / η²⌉`, there exists a reweighted distribution `ν` on `s`
dominated by `(16 / η) · π` such that `N` IID draws from `ν` have centroid achieving a `(1 + η)`
approximation to the optimal 1-median with probability at least `1 / 2`. -/
theorem euclid_1median_reweight_sample {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset E) (π : PMF E) (hπ : ∀ x ∈ π.support, x ∈ s)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {N : ℕ} (hN : 36 / η ^ 2 ≤ (N : ℝ)) :
    ∃ (cstar : E) (ν : PMF E),
      (∀ y : E, ∑ x ∈ s, (π x).toReal * ‖x - cstar‖ ≤ ∑ x ∈ s, (π x).toReal * ‖x - y‖) ∧
      (∀ x ∈ ν.support, x ∈ s) ∧
      (∀ x, (η / 16) * (ν x).toReal ≤ (π x).toReal) ∧
      (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.iid ν N).toOuterMeasure
        { u : Fin N → E | ∑ x ∈ s, (π x).toReal * ‖x - tupleCentroid u‖ ≤
          (1 + η) * ∑ x ∈ s, (π x).toReal * ‖x - cstar‖ }).toReal := by
  classical
  obtain ⟨cstar, hcmin⟩ := exists_euclid_1median s π hπ
  set OPT : ℝ := ∑ x ∈ s, (π x).toReal * ‖x - cstar‖
  have hOPT_nn : 0 ≤ OPT := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have hsum1 : ∑ x ∈ s, (π x).toReal = 1 := finset_sum_pmf_toReal_eq_one hπ
  have hNpos_real : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hF_lip : ∀ y : E, ∑ x ∈ s, (π x).toReal * ‖x - y‖ ≤ OPT + ‖y - cstar‖ := fun y ↦ by
    calc
      ∑ x ∈ s, (π x).toReal * ‖x - y‖
          ≤ ∑ x ∈ s, (π x).toReal * (‖x - cstar‖ + ‖y - cstar‖) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h1 : x - y = (x - cstar) - (y - cstar) := by abel
        rw [h1]; exact norm_sub_le _ _
      _ = OPT + ‖y - cstar‖ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  let Bin : Finset E := s.filter fun x ↦ ‖x - cstar‖ ≤ (η / 8) * OPT
  by_cases hBin : η / 8 ≤ ∑ x ∈ Bin, (π x).toReal
  · let wIn : E → ℝ≥0 := fun x ↦ Real.toNNReal (π x).toReal
    have hwIn_coe : ∀ x, (wIn x : ℝ) = (π x).toReal := fun x ↦
      Real.coe_toNNReal _ ENNReal.toReal_nonneg
    have hwIn_pos : 0 < ∑ x ∈ Bin, wIn x := by
      rw [← NNReal.coe_pos, NNReal.coe_sum]
      simp_rw [hwIn_coe]
      linarith
    let ν : PMF E := weightedPMF Bin wIn hwIn_pos
    refine ⟨cstar, ν, hcmin,
      fun x hx ↦ Finset.mem_of_mem_filter x (mem_of_mem_support_weightedPMF hx), fun x ↦ ?_, ?_⟩
    · rw [weightedPMF_apply_toReal]
      split_ifs with hx
      · simp_rw [hwIn_coe]
        have hdiv : (η / 16) * ((π x).toReal / ∑ y ∈ Bin, (π y).toReal) ≤
            (η / 16) * ((π x).toReal / (η / 8)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity) hBin) (by positivity)
        have hhalf : (η / 16) * ((π x).toReal / (η / 8)) = (1 / 2 : ℝ) * (π x).toReal := by
          field_simp [hη0.ne']
          ring
        linarith [ENNReal.toReal_nonneg (a := π x)]
      · rw [mul_zero]; exact ENNReal.toReal_nonneg
    · have hall_good : (Cslib.Probability.PMF.iid ν N).support ⊆
          { u : Fin N → E | ∑ x ∈ s, (π x).toReal * ‖x - tupleCentroid u‖ ≤ (1 + η) * OPT } := by
        intro u hu
        rw [Cslib.Probability.PMF.mem_support_iid_iff] at hu
        have hdist : ‖tupleCentroid u - cstar‖ ≤ (η / 8) * OPT := by
          have hvec : tupleCentroid u - cstar = ((N : ℝ)⁻¹) • ∑ i : Fin N, (u i - cstar) := by
            unfold tupleCentroid
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ N cstar, smul_sub, smul_smul,
              inv_mul_cancel₀ hNpos_real.ne', one_smul]
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hNpos_real.le)]
          calc
            (N : ℝ)⁻¹ * ‖∑ i : Fin N, (u i - cstar)‖
                ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i - cstar‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr hNpos_real.le)
            _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (η / 8) * OPT := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (inv_nonneg.mpr hNpos_real.le)
              exact (Finset.mem_filter.mp (mem_of_mem_support_weightedPMF (hu i))).2
            _ = (η / 8) * OPT := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNpos_real.ne']
        change ∑ x ∈ s, (π x).toReal * ‖x - tupleCentroid u‖ ≤ (1 + η) * OPT
        have := hF_lip (tupleCentroid u)
        nlinarith
      have hprob1 : ((Cslib.Probability.PMF.iid ν N).toOuterMeasure
          { u : Fin N → E | ∑ x ∈ s, (π x).toReal * ‖x - tupleCentroid u‖ ≤ (1 + η) * OPT }).toReal
          = 1 := by
        have h1 : (Cslib.Probability.PMF.iid ν N).toOuterMeasure
            { u : Fin N → E | ∑ x ∈ s, (π x).toReal * ‖x - tupleCentroid u‖ ≤ (1 + η) * OPT } =
            1 := by
          rw [PMF.toOuterMeasure_apply]
          have heq : ∑' u, ({ u : Fin N → E | ∑ x ∈ s, (π x).toReal * ‖x - tupleCentroid u‖ ≤
              (1 + η) * OPT }).indicator (Cslib.Probability.PMF.iid ν N) u =
              ∑' u, (Cslib.Probability.PMF.iid ν N) u := by
            refine tsum_congr fun u ↦ ?_
            by_cases hu : u ∈ (Cslib.Probability.PMF.iid ν N).support
            · simp [Set.indicator_of_mem (hall_good hu)]
            · rw [PMF.mem_support_iff, not_not] at hu
              simp [Set.indicator, hu]
          rw [heq, PMF.tsum_coe]
        rw [h1, ENNReal.toReal_one]
      linarith
  · push Not at hBin
    have hOPT_pos : 0 < OPT := by
      by_contra h0
      push Not at h0
      have hOPT0 : OPT = 0 := le_antisymm h0 hOPT_nn
      have hBin_all : ∑ x ∈ Bin, (π x).toReal = 1 := by
        rw [← hsum1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hxs hxnot ↦ ?_
        have hterm0 : (π x).toReal * ‖x - cstar‖ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)).mp hOPT0 x hxs
        rcases mul_eq_zero.mp hterm0 with hp0 | hn0
        · exact hp0
        · exfalso; apply hxnot; exact Finset.mem_filter.mpr ⟨hxs, by rw [hn0, hOPT0, mul_zero]⟩
      linarith
    let Bout : Finset E := s.filter fun x ↦ (8 / η) * OPT < ‖x - cstar‖
    let A : Finset E := s.filter fun x ↦ (η / 8) * OPT < ‖x - cstar‖ ∧ ‖x - cstar‖ ≤ (8 / η) * OPT
    have hBout_le : ∑ x ∈ Bout, (π x).toReal ≤ η / 8 := by
      have hmark : (8 / η) * OPT * ∑ x ∈ Bout, (π x).toReal ≤ OPT := by
        rw [Finset.mul_sum]
        calc
          ∑ x ∈ Bout, (8 / η) * OPT * (π x).toReal
              ≤ ∑ x ∈ Bout, (π x).toReal * ‖x - cstar‖ := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hgt : (8 / η) * OPT < ‖x - cstar‖ := (Finset.mem_filter.mp hx).2
            have := mul_le_mul_of_nonneg_left hgt.le (ENNReal.toReal_nonneg (a := π x))
            linarith
          _ ≤ OPT := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
      have hpos : 0 < (8 / η) * OPT := by positivity
      have hle := (le_div_iff₀' hpos).mpr hmark
      have heq : OPT / ((8 / η) * OPT) = η / 8 := by field_simp [hOPT_pos.ne', hη0.ne']
      linarith
    have hpart_s :
        ∑ x ∈ Bin, (π x).toReal + ∑ x ∈ A, (π x).toReal + ∑ x ∈ Bout, (π x).toReal = 1 := by
      have hdisj1 : Disjoint Bin A := by
        rw [Finset.disjoint_left]; intro x h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
      have hdisj2 : Disjoint (Bin ∪ A) Bout := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have hgt := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · have hle := (Finset.mem_filter.mp h1').2
          have : (η / 8) * OPT ≤ (8 / η) * OPT := by
            have hratio : η / 8 ≤ 8 / η := by
              rw [div_le_div_iff₀ (by norm_num) hη0]
              nlinarith
            exact mul_le_mul_of_nonneg_right hratio hOPT_nn
          linarith
        · linarith [(Finset.mem_filter.mp h1').2.2]
      have hunion : (Bin ∪ A) ∪ Bout = s := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Bin, A, Bout]
        constructor
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
        · intro hx
          by_cases h1 : ‖x - cstar‖ ≤ (η / 8) * OPT
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · by_cases h2 : ‖x - cstar‖ ≤ (8 / η) * OPT
            · exact Or.inl (Or.inr ⟨hx, lt_of_not_ge h1, h2⟩)
            · exact Or.inr ⟨hx, lt_of_not_ge h2⟩
      rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion, hsum1]
    have hA_mass : (3 / 4 : ℝ) ≤ ∑ x ∈ A, (π x).toReal := by linarith
    set S : ℝ := ∑ x ∈ A, (π x).toReal / ‖x - cstar‖
    have hA_pos_norm : ∀ x ∈ A, 0 < ‖x - cstar‖ := fun x hx ↦
      lt_of_le_of_lt (by positivity) (Finset.mem_filter.mp hx).2.1
    have hCS_S : (∑ x ∈ A, (π x).toReal) ^ 2 ≤ S * OPT := by
      have hA_OPT : ∑ x ∈ A, (π x).toReal * ‖x - cstar‖ ≤ OPT :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
      have hsq := weighted_sq_sum_le A (fun x ↦ (π x).toReal / ‖x - cstar‖)
        (fun x hx ↦ div_nonneg ENNReal.toReal_nonneg (hA_pos_norm x hx).le) (fun x ↦ ‖x - cstar‖)
      have hlhs : ∑ x ∈ A, ((π x).toReal / ‖x - cstar‖) * ‖x - cstar‖ = ∑ x ∈ A, (π x).toReal :=
        Finset.sum_congr rfl fun x hx ↦ div_mul_cancel₀ _ (hA_pos_norm x hx).ne'
      have hrhs : ∑ x ∈ A, ((π x).toReal / ‖x - cstar‖) * ‖x - cstar‖ ^ 2 =
          ∑ x ∈ A, (π x).toReal * ‖x - cstar‖ :=
        Finset.sum_congr rfl fun x hx ↦ by field_simp [(hA_pos_norm x hx).ne']
      rw [hlhs, hrhs] at hsq
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x hx ↦
        div_nonneg ENNReal.toReal_nonneg (hA_pos_norm x hx).le
      exact hsq.trans (mul_le_mul_of_nonneg_left hA_OPT hS_nn)
    have hS_ge : (9 / 16 : ℝ) / OPT ≤ S := by
      rw [div_le_iff₀ hOPT_pos]
      nlinarith
    have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
    let wA : E → ℝ≥0 := fun x ↦ Real.toNNReal ((π x).toReal / ‖x - cstar‖)
    have hwA_coe : ∀ x ∈ A, (wA x : ℝ) = (π x).toReal / ‖x - cstar‖ := fun x hx ↦
      Real.coe_toNNReal _ (div_nonneg ENNReal.toReal_nonneg (hA_pos_norm x hx).le)
    have hwA_sum : ∑ x ∈ A, (wA x : ℝ) = S := Finset.sum_congr rfl hwA_coe
    have hwA_pos : 0 < ∑ x ∈ A, wA x := by
      rw [← NNReal.coe_pos, NNReal.coe_sum, hwA_sum]
      exact hS_pos
    let ν : PMF E := weightedPMF A wA hwA_pos
    have hν_supp_A : ∀ x ∈ ν.support, x ∈ A := fun _ hx ↦ mem_of_mem_support_weightedPMF hx
    have hν_supp_s : ∀ x ∈ ν.support, x ∈ s :=
      fun x hx ↦ Finset.mem_of_mem_filter x (hν_supp_A x hx)
    have hν_apply : ∀ x ∈ A, (ν x).toReal = ((π x).toReal / ‖x - cstar‖) / S := fun x hx ↦ by
      rw [weightedPMF_apply_toReal]
      simp only [hx, ↓reduceIte, hwA_coe x hx, hwA_sum]
    have hdom_ν : ∀ x, (η / 16) * (ν x).toReal ≤ (π x).toReal := by
      intro x
      by_cases hx : x ∈ A
      · rw [hν_apply x hx]
        have hgt : (η / 8) * OPT < ‖x - cstar‖ := (Finset.mem_filter.mp hx).2.1
        have hinv : 1 / ‖x - cstar‖ ≤ 1 / ((η / 8) * OPT) :=
          one_div_le_one_div_of_le (by positivity) hgt.le
        have hratio : (1 / ‖x - cstar‖) / S ≤ 16 / η := by
          calc
            (1 / ‖x - cstar‖) / S ≤ (1 / ((η / 8) * OPT)) / ((9 / 16 : ℝ) / OPT) :=
              div_le_div₀ (by positivity) hinv (by positivity) hS_ge
            _ = 128 / (9 * η) := by field_simp [hOPT_pos.ne', hη0.ne']; norm_num
            _ ≤ 16 / η := by
              rw [div_le_div_iff₀ (by positivity) hη0]; linarith
        have heq : (η / 16) * (((π x).toReal / ‖x - cstar‖) / S) =
            (π x).toReal * ((η / 16) * ((1 / ‖x - cstar‖) / S)) := by ring
        rw [heq]
        have hle1 : (η / 16) * ((1 / ‖x - cstar‖) / S) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ η / 16 by positivity)
          have h1 : (η / 16) * (16 / η) = 1 := by field_simp [hη0.ne']
          linarith
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
      · rw [weightedPMF_apply_toReal]
        simp only [hx, ↓reduceIte, mul_zero]
        exact ENNReal.toReal_nonneg
    set μν : E := ∑ x ∈ A, (ν x).toReal • x
    have hμν_dist : ‖μν - cstar‖ ≤ (2 / 3 : ℝ) * η * OPT := by
      by_cases hμeq : μν = cstar
      · rw [hμeq, sub_self, norm_zero]; positivity
      · have hnorm_pos : 0 < ‖μν - cstar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμeq)
        set v : E := (‖μν - cstar‖⁻¹) • (μν - cstar)
        have hv_norm : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hν_sum1 : ∑ x ∈ A, (ν x).toReal = 1 := finset_sum_pmf_toReal_eq_one hν_supp_A
        have hnorm_eq : ‖μν - cstar‖ = (1 / S) *
            ∑ x ∈ A, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖) := by
          have h1 : ‖μν - cstar‖ = ⟪μν - cstar, v⟫ := by
            dsimp only [v]
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hnorm_pos.ne']
          rw [h1]
          have hsub_sum : μν - cstar = ∑ x ∈ A, (ν x).toReal • (x - cstar) := by
            simp_rw [smul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hν_sum1, one_smul]
          rw [hsub_sum, sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [real_inner_smul_left, hν_apply x hx]
          ring
        have hsubg := euclid_1median_subgrad_le s π hπ hcmin hv_norm
          (show (0 : ℝ) < η / 16 by positivity)
        have hA_sub_er : A ⊆ s.erase cstar := fun x hx ↦ by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_filter x hx⟩
          intro heq
          have h0 := hA_pos_norm x hx
          rw [heq, sub_self, norm_zero] at h0
          exact lt_irrefl 0 h0
        have hsplit_er : ∑ x ∈ s.erase cstar, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖) =
            (∑ x ∈ A, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖)) +
              (∑ x ∈ (s.erase cstar) \ A, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖)) :=
          (Finset.sum_sdiff hA_sub_er).symm.trans (add_comm _ _)
        have hrem_ge : -(∑ x ∈ (s.erase cstar) \ A, (π x).toReal) ≤
            ∑ x ∈ (s.erase cstar) \ A, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hxne : x ≠ cstar := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
          have hdx_pos : 0 < ‖x - cstar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
          have hcs : |⟪x - cstar, v⟫| ≤ ‖x - cstar‖ := by
            have := abs_real_inner_le_norm (x - cstar) v
            rwa [hv_norm, mul_one] at this
          have hge_neg1 : -1 ≤ ⟪x - cstar, v⟫ / ‖x - cstar‖ := by
            rw [le_div_iff₀ hdx_pos]
            linarith [(abs_le.mp hcs).1]
          have := mul_le_mul_of_nonneg_left hge_neg1 (ENNReal.toReal_nonneg (a := π x))
          linarith
        have hcompl_mass : (π cstar).toReal + ∑ x ∈ (s.erase cstar) \ A, (π x).toReal ≤
            η / 4 := by
          have h1 : ∑ x ∈ (s.erase cstar) \ A, (π x).toReal =
              ∑ x ∈ s.erase cstar, (π x).toReal - ∑ x ∈ A, (π x).toReal := by
            have := Finset.sum_sdiff hA_sub_er (f := fun x ↦ (π x).toReal)
            linarith
          have h2 : (π cstar).toReal + ∑ x ∈ s.erase cstar, (π x).toReal = 1 := by
            by_cases hc : cstar ∈ s
            · rw [Finset.add_sum_erase s (fun x ↦ (π x).toReal) hc, hsum1]
            · have hc0 : π cstar = 0 := by
                by_contra hne; exact hc (hπ cstar ((PMF.mem_support_iff π cstar).mpr hne))
              rw [hc0, ENNReal.toReal_zero, zero_add, Finset.erase_eq_of_notMem hc, hsum1]
          linarith
        have hA_ip : ∑ x ∈ A, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖) ≤ 5 * η / 16 := by
          linarith
        rw [hnorm_eq]
        calc
          (1 / S) * ∑ x ∈ A, (π x).toReal * (⟪x - cstar, v⟫ / ‖x - cstar‖)
              ≤ (1 / S) * (5 * η / 16) := mul_le_mul_of_nonneg_left hA_ip (by positivity)
          _ ≤ (1 / ((9 / 16 : ℝ) / OPT)) * (5 * η / 16) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hS_ge)
              (by positivity)
          _ = (5 / 9 : ℝ) * η * OPT := by field_simp [hOPT_pos.ne']
          _ ≤ (2 / 3 : ℝ) * η * OPT := by nlinarith
    have hVar_le : ∑ x ∈ A, (ν x).toReal * ‖x - μν‖ ^ 2 ≤ (16 / 9 : ℝ) * OPT ^ 2 := by
      have hbv := bias_variance_identity A ν hν_supp_A cstar
      dsimp only at hbv
      have hsec : ∑ x ∈ A, (ν x).toReal * ‖x - cstar‖ ^ 2 ≤ (16 / 9 : ℝ) * OPT ^ 2 := by
        have hsum_eq : ∑ x ∈ A, (ν x).toReal * ‖x - cstar‖ ^ 2 =
            (∑ x ∈ A, (π x).toReal * ‖x - cstar‖) / S := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hν_apply x hx]
          field_simp [(hA_pos_norm x hx).ne', hS_pos.ne']
        have hA_OPT : ∑ x ∈ A, (π x).toReal * ‖x - cstar‖ ≤ OPT :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
        rw [hsum_eq]
        calc
          (∑ x ∈ A, (π x).toReal * ‖x - cstar‖) / S ≤ OPT / ((9 / 16 : ℝ) / OPT) :=
            div_le_div₀ hOPT_nn hA_OPT (by positivity) hS_ge
          _ = (16 / 9 : ℝ) * OPT ^ 2 := by field_simp [hOPT_pos.ne']
      linarith [sq_nonneg ‖μν - cstar‖]
    have hInaba := inaba_centroid_prob_good A ν hν_supp_A (η := η ^ 2 / 18) (N := N) (by positivity)
      (by have : 2 / (η ^ 2 / 18) = 36 / η ^ 2 := by ring
          linarith)
    dsimp only at hInaba
    refine ⟨cstar, ν, hcmin, hν_supp_s, hdom_ν, ?_⟩
    refine hInaba.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ fun u hu ↦ ?_))
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hbv_u := bias_variance_identity A ν hν_supp_A (tupleCentroid u)
    dsimp only at hbv_u
    have hsq_u : ‖tupleCentroid u - μν‖ ^ 2 ≤ (η / 3 * OPT) ^ 2 := by
      have h1 : ‖μν - tupleCentroid u‖ ^ 2 ≤ (η ^ 2 / 18) * ((16 / 9 : ℝ) * OPT ^ 2) := by
        have hle : ‖μν - tupleCentroid u‖ ^ 2 ≤
            (η ^ 2 / 18) * ∑ x ∈ A, (ν x).toReal * ‖x - μν‖ ^ 2 := by linarith
        exact hle.trans (mul_le_mul_of_nonneg_left hVar_le (by positivity))
      rw [norm_sub_rev] at h1
      have h2 : (η ^ 2 / 18) * ((16 / 9 : ℝ) * OPT ^ 2) ≤ (η / 3 * OPT) ^ 2 := by
        nlinarith [sq_nonneg η, sq_nonneg OPT]
      linarith
    have hdist_u : ‖tupleCentroid u - μν‖ ≤ (η / 3) * OPT := by
      nlinarith [norm_nonneg (tupleCentroid u - μν), show (0 : ℝ) ≤ (η / 3) * OPT by positivity]
    have htri_u : ‖tupleCentroid u - cstar‖ ≤ η * OPT := by
      have hsplit : tupleCentroid u - cstar = (tupleCentroid u - μν) + (μν - cstar) := by abel
      have hle := norm_add_le (tupleCentroid u - μν) (μν - cstar)
      rw [← hsplit] at hle
      linarith
    linarith [hF_lip (tupleCentroid u)]

end Papers.arxiv_2305_16890
