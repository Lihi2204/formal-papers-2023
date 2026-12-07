module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu,
   Ming Zheng, Tengfei Liu, Tianyi Zhang, Weiqiang Wang, "Neural Frailty Machine: Beyond
   proportional hazard assumption in neural survival regressions", arXiv:2303.10358 (v2),
   https://arxiv.org/abs/2303.10358. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10358.MetricEntropy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic

/-!
# Sieve Bracketing Capacity and Logarithmic Entropy Bounds

Formalizes Appendix B.2 Lemmas `lem: pf_capacity` and `lem: fn_capacity` (with the `+ 1` shift
at large `ε` from `Counterexamples`), together with the Step 3 logarithmic uniform bracketing
entropy bounds on the PF and FN neural log-likelihood sieve classes under `CondG`, `CondSievePF`,
and `CondSieveFN`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_10358

open Filter MeasureTheory NeuralNetwork ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Product Sieve Spaces and Box Covering Bridges -/

section BoxCovering

/-- Product sieve parameter space `ℋ_n × ℳ_n × Θ` for the PF scheme. -/
def pfSieveSpace (p d β N : ℕ) (τ M_h M_m : ℝ) (Θ : Set ℝ) :
    Set ((ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) :=
  {φ | φ.1 ∈ pfTimeSieve p d β N τ M_h ∧ φ.2.1 ∈ pfCovSieve p d β N M_m ∧ φ.2.2 ∈ Θ}

/-- Product sieve parameter space `𝒱_n × Θ` for the FN scheme. -/
def fnSieveSpace (p d β N : ℕ) (τ M_ν : ℝ) (Θ : Set ℝ) :
    Set ((ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) :=
  {ψ | ψ.1 ∈ fnSieve p d β N τ M_ν ∧ ψ.2 ∈ Θ}

theorem pfSieveSpace_def (p d β N : ℕ) (τ M_h M_m : ℝ) (Θ : Set ℝ) :
    pfSieveSpace p d β N τ M_h M_m Θ =
      {φ | φ.1 ∈ pfTimeSieve p d β N τ M_h ∧ φ.2.1 ∈ pfCovSieve p d β N M_m ∧ φ.2.2 ∈ Θ} := by
  rfl

theorem fnSieveSpace_def (p d β N : ℕ) (τ M_ν : ℝ) (Θ : Set ℝ) :
    fnSieveSpace p d β N τ M_ν Θ =
      {ψ | ψ.1 ∈ fnSieve p d β N τ M_ν ∧ ψ.2 ∈ Θ} := by
  rfl

private lemma exists_metric_isCover_finset_card_eq_local {P : Type*} [PseudoMetricSpace P]
    {A : Set P} {δ : ℝ≥0} (hlt : Metric.coveringNumber δ A < ⊤) :
    ∃ J : Finset P, (∀ a ∈ J, a ∈ A) ∧ (∀ a ∈ A, ∃ a' ∈ J, dist a a' ≤ δ) ∧
      (J.card : ℕ∞) = Metric.coveringNumber δ A := by
  classical
  have hex : ∃ C, C ⊆ A ∧ Metric.IsCover δ A C := by
    by_contra hnone; push Not at hnone
    exact hlt.ne (by
      rw [Metric.coveringNumber]
      exact iInf_eq_top.mpr fun C ↦ iInf_eq_top.mpr fun h1 ↦
        iInf_eq_top.mpr fun h2 ↦ False.elim (hnone C h1 h2))
  obtain ⟨C₀, hC₀_sub, hC₀_cov⟩ := hex
  have : Nonempty {C : Set P // C ⊆ A ∧ Metric.IsCover δ A C} := ⟨⟨C₀, hC₀_sub, hC₀_cov⟩⟩
  obtain ⟨⟨C, hC_sub, hC_cov⟩, hmin⟩ := ENat.exists_eq_iInf
    (fun p : {C : Set P // C ⊆ A ∧ Metric.IsCover δ A C} ↦ p.1.encard)
  have hcard : C.encard = Metric.coveringNumber δ A := le_antisymm
    (by
      have h1 : C.encard = ⨅ p : {C : Set P // C ⊆ A ∧ Metric.IsCover δ A C}, p.1.encard := hmin
      rw [h1, Metric.coveringNumber]
      exact le_iInf₂ fun C' hC'A ↦ le_iInf fun hC'cov ↦
        iInf_le (fun p : {C : Set P // C ⊆ A ∧ Metric.IsCover δ A C} ↦ p.1.encard)
          ⟨C', hC'A, hC'cov⟩)
    (by rw [Metric.coveringNumber]; exact iInf₂_le_of_le C hC_sub (iInf_le _ hC_cov))
  have hfin := Set.encard_lt_top_iff.mp (hcard.symm ▸ hlt)
  refine ⟨hfin.toFinset, fun a ha ↦ hC_sub (hfin.mem_toFinset.mp ha), fun a ha ↦ ?_,
    hfin.encard_eq_coe_toFinset_card.symm.trans hcard⟩
  have hm := hC_cov.subset_iUnion_closedBall ha
  simp only [mem_iUnion, Metric.mem_closedBall] at hm
  obtain ⟨a', ha', hd⟩ := hm; exact ⟨a', hfin.mem_toFinset.mpr ha', hd⟩

private lemma metric_coveringNumber_Icc_le_linear {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    Metric.coveringNumber (Real.toNNReal δ) (Set.Icc a b) ≤
      ENNReal.ofReal (3 * (b - a) / (2 * δ) + 1) := by
  classical
  rcases le_or_gt ((b - a) / (2 * δ)) 1 with hr_le | hr_gt
  · have hcov : Metric.IsCover (Real.toNNReal δ) (Set.Icc a b) ({(a + b) / 2} : Set ℝ) :=
      Metric.isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦ by
        refine Set.mem_iUnion₂.mpr ⟨(a + b) / 2, Set.mem_singleton _, ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq, Real.coe_toNNReal δ hδ.le]
        have hba : b - a ≤ 2 * δ := (div_le_one (by positivity)).mp hr_le
        exact abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hle : Metric.coveringNumber (Real.toNNReal δ) (Set.Icc a b) ≤
        ({(a + b) / 2} : Set ℝ).encard :=
      iInf₂_le_of_le ({(a + b) / 2} : Set ℝ)
        (Set.singleton_subset_iff.mpr ⟨by linarith, by linarith⟩) (iInf_le _ hcov)
    rw [Set.encard_singleton] at hle
    have h1 : ((1 : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
    exact (ENat.toENNReal_le.mpr hle).trans (h1 ▸
      ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ 3 * (b - a) / (2 * δ) by positivity]))
  · have hcov := metric_coveringNumber_Icc_le hab hδ
    have hceil : (⌈(b - a) / (2 * δ)⌉₊ : ℝ) < (b - a) / (2 * δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlin : ((⌈(b - a) / (2 * δ)⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * (b - a) / (2 * δ) + 1 := by
      push_cast
      have h3 : 3 * (b - a) / (2 * δ) = 3 * ((b - a) / (2 * δ)) := by ring
      linarith
    calc (Metric.coveringNumber (Real.toNNReal δ) (Set.Icc a b) : ℝ≥0∞)
        ≤ ((⌈(b - a) / (2 * δ)⌉₊ + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast hcov
      _ = ENNReal.ofReal (((⌈(b - a) / (2 * δ)⌉₊ + 1 : ℕ) : ℝ)) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (3 * (b - a) / (2 * δ) + 1) := ENNReal.ofReal_le_ofReal hlin

private lemma internalSupCoveringNumber_le_coveringNumber_toLpSet {z β : ℕ} (hβ : 1 ≤ β)
    {M : ℝ} {a b : Fin z → ℝ} {C_interp : ℝ} (hC_pos : 0 < C_interp)
    (hinterp : ∀ {g : EuclideanSpace ℝ (Fin z) → ℝ},
      ContinuousOn g (MeasureTheory.euclidBox a b) →
      MeasureTheory.MemSobolevBall β (M + M) (MeasureTheory.euclidBox a b) g →
      ∀ x ∈ MeasureTheory.euclidBox a b,
        |g x| ≤ C_interp * (ProbabilityTheory.l2Norm
          (volume.restrict (MeasureTheory.euclidBox a b)) g) ^
          ((2 * (β : ℝ)) / (2 * (β : ℝ) + (z : ℝ))))
    {ℱ : Set (EuclideanSpace ℝ (Fin z) → ℝ)}
    (hℱ : ∀ f ∈ ℱ, ContinuousOn f (MeasureTheory.euclidBox a b) ∧
      MeasureTheory.MemSobolevBall β M (MeasureTheory.euclidBox a b) f)
    {δ : ℝ} (hδ : 0 < δ) :
    ProbabilityTheory.internalSupCoveringNumber (MeasureTheory.euclidBox a b)
      (C_interp * (2 * δ) ^ ((2 * (β : ℝ)) / (2 * (β : ℝ) + (z : ℝ)))) ℱ ≤
      Metric.coveringNumber (Real.toNNReal δ)
        (NeuralNetwork.toLpSet (volume.restrict (MeasureTheory.euclidBox a b)) ℱ) := by
  classical
  set μ : Measure (EuclideanSpace ℝ (Fin z)) := volume.restrict (MeasureTheory.euclidBox a b)
  set s : ℝ := (2 * (β : ℝ)) / (2 * (β : ℝ) + (z : ℝ))
  have hs_pos : 0 < s := by
    have : 0 < (β : ℝ) := Nat.cast_pos.mpr hβ
    positivity
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (MeasureTheory.isCompact_euclidBox a b).measure_lt_top⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | _
  · simp [ProbabilityTheory.internalSupCoveringNumber_empty]
  rcases eq_top_or_lt_top (Metric.coveringNumber (Real.toNNReal δ) (NeuralNetwork.toLpSet μ ℱ))
    with htop | hlt
  · rw [htop]; exact le_top
  obtain ⟨J, hJ_sub, hJ_cov, hJ_card⟩ := exists_metric_isCover_finset_card_eq_local hlt
  have hmemLp : ∀ f ∈ ℱ, MeasureTheory.MemLp f 2 μ := fun f hf ↦
    MeasureTheory.MemLp.of_bound (MeasureTheory.memSobolevBall_iff.mp (hℱ f hf).2).2.1 M
      (by
        filter_upwards [(MeasureTheory.memSobolevBall_iff.mp (hℱ f hf).2).2.2.1] with x hx
        simpa [Real.norm_eq_abs] using hx)
  let J' := J.filter fun u ↦ ∃ f ∈ ℱ, ∃ hf : MeasureTheory.MemLp f 2 μ, dist (hf.toLp f) u ≤ δ
  choose φ hφ_mem hφ_lp hφ_dist using fun u : J' ↦ (Finset.mem_filter.mp u.2).2
  let G : Finset (EuclideanSpace ℝ (Fin z) → ℝ) := J'.attach.image φ
  have hG : ProbabilityTheory.IsInternalSupNet (MeasureTheory.euclidBox a b)
      (C_interp * (2 * δ) ^ s) ℱ G := by
    rw [ProbabilityTheory.isInternalSupNet_iff]
    refine ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hg
      exact hφ_mem u
    · obtain ⟨u, huJ, hdist_u⟩ := hJ_cov ((hmemLp f hf).toLp f) ⟨f, hmemLp f hf, hf, rfl⟩
      rw [Real.coe_toNNReal δ hδ.le] at hdist_u
      have hu' : u ∈ J' := Finset.mem_filter.mpr ⟨huJ, f, hf, hmemLp f hf, hdist_u⟩
      let g := φ ⟨u, hu'⟩
      refine ⟨g, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), fun x hx ↦ ?_⟩
      have hl2 : ProbabilityTheory.l2Norm μ (f - g) ≤ 2 * δ := by
        rw [← NeuralNetwork.dist_toLp_eq_l2Norm μ (hmemLp f hf) (hφ_lp ⟨u, hu'⟩)]
        calc dist ((hmemLp f hf).toLp f) ((hφ_lp ⟨u, hu'⟩).toLp g)
            ≤ dist ((hmemLp f hf).toLp f) u + dist u ((hφ_lp ⟨u, hu'⟩).toLp g) :=
              dist_triangle _ _ _
          _ ≤ δ + δ := add_le_add hdist_u (by rw [dist_comm]; exact hφ_dist ⟨u, hu'⟩)
          _ = 2 * δ := by ring
      have hsub_cont : ContinuousOn (f - g) (MeasureTheory.euclidBox a b) :=
        (hℱ f hf).1.sub (hℱ g (hφ_mem ⟨u, hu'⟩)).1
      have hsub_sob : MeasureTheory.MemSobolevBall β (M + M) (MeasureTheory.euclidBox a b)
          (f - g) :=
        (hℱ f hf).2.sub (hℱ g (hφ_mem ⟨u, hu'⟩)).2
      exact (hinterp hsub_cont hsub_sob x hx).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (ProbabilityTheory.l2Norm_nonneg _ _) hl2 hs_pos.le) hC_pos.le)
  refine hG.internalSupCoveringNumber_le_card.trans ?_
  rw [← hJ_card]
  exact Nat.cast_le.mpr (Finset.card_image_le.trans
    (by simpa [J'] using Finset.card_filter_le J _))

private lemma coveringNumber_continuousMap_le {α : Type*} [TopologicalSpace α]
    {K : Set α} [CompactSpace K] {ℱ : Set (α → ℝ)} (hcont : ∀ f ∈ ℱ, ContinuousOn f K)
    {η : ℝ} (hη : 0 ≤ η) :
    Metric.coveringNumber (Real.toNNReal η)
      ({u : C(K, ℝ) | ∃ f ∈ ℱ, ∀ x (hx : x ∈ K), f x = u ⟨x, hx⟩}) ≤
      ProbabilityTheory.internalSupCoveringNumber K η ℱ := by
  classical
  rw [ProbabilityTheory.internalSupCoveringNumber_def]
  refine le_sInf ?_
  rintro _ ⟨G, hG, rfl⟩
  rw [Set.mem_ofPred_eq, ProbabilityTheory.isInternalSupNet_iff] at hG
  let toC : G → C(K, ℝ) := fun g ↦ ⟨fun x ↦ g.1 x.1, (hcont g.1 (hG.1 g.1 g.2)).domRestrict⟩
  let J : Finset C(K, ℝ) := G.attach.image toC
  have hJ_sub : (J : Set C(K, ℝ)) ⊆ {u | ∃ f ∈ ℱ, ∀ x (hx : x ∈ K), f x = u ⟨x, hx⟩} := by
    rintro _ hmem
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
    exact ⟨g.1, hG.1 g.1 g.2, fun _ _ ↦ rfl⟩
  have hJ_cov : Metric.IsCover (Real.toNNReal η)
      {u : C(K, ℝ) | ∃ f ∈ ℱ, ∀ x (hx : x ∈ K), f x = u ⟨x, hx⟩} (J : Set C(K, ℝ)) :=
    Metric.isCover_iff_subset_iUnion_closedBall.mpr fun u ⟨f, hf, hfu⟩ ↦ by
      obtain ⟨g, hgG, hfg⟩ := hG.2 f hf
      refine Set.mem_iUnion₂.mpr ⟨toC ⟨g, hgG⟩, Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)), ?_⟩
      rw [Metric.mem_closedBall, Real.coe_toNNReal η hη, ContinuousMap.dist_le hη]
      rintro ⟨x, hx⟩
      rw [Real.dist_eq, ← hfu x hx]
      exact hfg x hx
  have hle : Metric.coveringNumber (Real.toNNReal η)
      {u : C(K, ℝ) | ∃ f ∈ ℱ, ∀ x (hx : x ∈ K), f x = u ⟨x, hx⟩} ≤ (J : Set C(K, ℝ)).encard :=
    iInf₂_le_of_le (J : Set _) hJ_sub (iInf_le _ hJ_cov)
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  exact hle.trans (Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_attach))

private lemma hasPseudoDimLe_clamp_maskedReluPowEuclidClass {p z S : ℕ} (hp : 2 ≤ p)
    (hS : 2 ≤ S) (Φ₀ : NeuralNetwork.ANN) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (hL : Φ₀.length ≤ S) (hdim : ∀ l, 1 ≤ l → l < Φ₀.length → Φ₀.dimAt l ≤ S ^ 2)
    (slot : Fin Φ₀.chain.paramCount → Option (Fin S)) {B : ℝ} (hB : 0 < B) :
    ProbabilityTheory.HasPseudoDimLe
      ((fun g x ↦ max (-B) (min B (g x))) ''
        NeuralNetwork.maskedReluPowEuclidClass p z S Φ₀ hin₀ hout₀ slot)
      (max 1 ⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
        3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊) := by
  let D₀ := ⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
    3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊
  have hpdim := (NeuralNetwork.ANN.hasPseudoDimLe_maskedReluPowEuclidClass
    (by omega : 1 ≤ p) hS Φ₀ hin₀ hout₀ hL hdim slot).mono_dim (le_max_right 1 D₀)
  rw [ProbabilityTheory.hasPseudoDimLe_iff] at hpdim ⊢
  intro x y hshat
  apply hpdim x y
  rw [ProbabilityTheory.pseudoShatters_iff] at hshat ⊢
  have hy_lt : ∀ i, y i < B := fun i ↦ by
    obtain ⟨_, ⟨g, _, rfl⟩, hg⟩ := hshat (fun _ ↦ true)
    have h1 : y i < max (-B) (min B (g (x i))) := (hg i).mpr rfl
    exact h1.trans_le (max_le (by linarith) (min_le_left _ _))
  have hy_ge : ∀ i, -B ≤ y i := fun i ↦ by
    obtain ⟨_, ⟨g, _, rfl⟩, hg⟩ := hshat (fun _ ↦ false)
    have h1 : ¬ (y i < max (-B) (min B (g (x i)))) := fun h ↦ by
      have := (hg i).mp h; cases this
    exact (le_max_left _ _).trans (not_lt.mp h1)
  intro γ
  obtain ⟨_, ⟨g, hg_mem, rfl⟩, hg⟩ := hshat γ
  refine ⟨g, hg_mem, fun i ↦ ?_⟩
  rw [← hg i]
  have hmax : y i < max (-B) (min B (g (x i))) ↔ y i < min B (g (x i)) := by
    rw [lt_max_iff]; exact or_iff_right (not_lt.mpr (hy_ge i))
  rw [hmax, lt_min_iff]
  exact (and_iff_right (hy_lt i)).symm

private lemma coveringNumber_toLpSet_box_le_of_maskedReluPow {z p β N : ℕ}
    (hz : 1 ≤ z) (hp : 2 ≤ p) (hβ : 1 ≤ β) (hN : 1 ≤ N)
    {M : ℝ} (_hM : 0 ≤ M) {a b : Fin z → ℝ} (hab : ∀ i, a i < b i)
    {ℱ : Set (EuclideanSpace ℝ (Fin z) → ℝ)}
    (hℱ : ∀ f ∈ ℱ,
      (∃ g ∈ NeuralNetwork.maskedReluPowEuclidClass p z
          (NeuralNetwork.bsplineTaylorActiveCount p z β N)
          (NeuralNetwork.bsplineTaylorTemplate p z β N)
          (NeuralNetwork.bsplineTaylorTemplate_inDim p z β N)
          (NeuralNetwork.bsplineTaylorTemplate_outDim p z β N)
          (NeuralNetwork.bsplineTaylorSlot p z β N),
        ∀ x ∈ MeasureTheory.euclidBox a b, f x = g x) ∧
      MeasureTheory.MemSobolevBall β M (MeasureTheory.euclidBox a b) f ∧
      ContinuousOn f (MeasureTheory.euclidBox a b))
    {δ : ℝ} (hδ : 0 < δ) :
    let S := NeuralNetwork.bsplineTaylorActiveCount p z β N
    let Φ₀ := NeuralNetwork.bsplineTaylorTemplate p z β N
    let D := max 1 ⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
      3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊
    let B_val := max M 1
    let μ := volume.restrict (MeasureTheory.euclidBox a b)
    (Metric.coveringNumber (Real.toNNReal δ) (NeuralNetwork.toLpSet μ ℱ) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (38 * (D : ℝ) *
        Real.log ((2 * B_val * Real.sqrt (μ.real Set.univ)) / δ + 2))) := by
  classical
  intro S Φ₀ D B_val μ
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (MeasureTheory.isCompact_euclidBox a b).measure_lt_top⟩
  have hS2 : 2 ≤ S := NeuralNetwork.two_le_bsplineTaylorActiveCount hp hz hβ hN
  have hL : Φ₀.length ≤ S :=
    NeuralNetwork.bsplineTaylorTemplate_length_le_activeCount hp hz hβ hN
  have hdim : ∀ l, 1 ≤ l → l < Φ₀.length → Φ₀.dimAt l ≤ S ^ 2 := fun l _ _ ↦
    (NeuralNetwork.bsplineTaylorTemplate_dimAt_le_activeCount hp hz hβ hN l).trans
      (Nat.le_self_pow two_ne_zero S)
  have hB_pos : 0 < B_val := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let 𝒢_nn := NeuralNetwork.maskedReluPowEuclidClass p z S Φ₀
    (NeuralNetwork.bsplineTaylorTemplate_inDim p z β N)
    (NeuralNetwork.bsplineTaylorTemplate_outDim p z β N)
    (NeuralNetwork.bsplineTaylorSlot p z β N)
  let clamp : (EuclideanSpace ℝ (Fin z) → ℝ) → (EuclideanSpace ℝ (Fin z) → ℝ) :=
    fun g x ↦ max (-B_val) (min B_val (g x))
  let 𝒢_clamp : Set (EuclideanSpace ℝ (Fin z) → ℝ) := clamp '' 𝒢_nn
  have hpdim : ProbabilityTheory.HasPseudoDimLe 𝒢_clamp D :=
    hasPseudoDimLe_clamp_maskedReluPowEuclidClass hp hS2 Φ₀ _ _ hL hdim _ hB_pos
  have hmeas_clamp : ∀ g' ∈ 𝒢_clamp, Measurable g' := by
    rintro _ ⟨g, hg_mem, rfl⟩
    dsimp only [𝒢_nn] at hg_mem
    have hc : Continuous g := by
      rw [NeuralNetwork.maskedReluPowEuclidClass_def] at hg_mem
      obtain ⟨θ, rfl⟩ := hg_mem
      exact (NeuralNetwork.ANN.contDiff_realizeEuclidScalar_reluPow _
        (by omega : 1 + 1 ≤ p) _ _).continuous
    exact (continuous_const.max (continuous_const.min hc)).measurable
  have hbdd_clamp : ∀ g' ∈ 𝒢_clamp, ∀ x, |g' x| ≤ B_val := by
    rintro _ ⟨g, _, rfl⟩ x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨G, hG_sub, hG_cov, hG_log⟩ :=
    NeuralNetwork.exists_finset_l2Norm_cover_of_hasPseudoDimLe μ hpdim (le_max_left 1 _)
      hmeas_clamp hB_pos hbdd_clamp (half_pos hδ)
  have hmemLp_ℱ : ∀ f ∈ ℱ, MeasureTheory.MemLp f 2 μ := fun f hf ↦
    MeasureTheory.MemLp.of_bound (MeasureTheory.memSobolevBall_iff.mp (hℱ f hf).2.1).2.1 M
      (by
        filter_upwards [(MeasureTheory.memSobolevBall_iff.mp (hℱ f hf).2.1).2.2.1] with x hx
        simpa [Real.norm_eq_abs] using hx)
  have hmemLp_clamp : ∀ g' ∈ 𝒢_clamp, MeasureTheory.MemLp g' 2 μ := fun g' hg' ↦
    MeasureTheory.MemLp.of_bound (hmeas_clamp g' hg').aestronglyMeasurable B_val
      (ae_of_all μ fun x ↦ by simpa [Real.norm_eq_abs] using hbdd_clamp g' hg' x)
  let G' := G.filter fun u ↦ ∃ f ∈ ℱ, ProbabilityTheory.l2Norm μ (f - u) ≤ δ / 2
  choose φ hφ_mem hφ_dist using fun u : G' ↦ (Finset.mem_filter.mp u.2).2
  let G_lp : Finset (MeasureTheory.Lp ℝ 2 μ) :=
    G'.attach.image fun u ↦ (hmemLp_ℱ (φ u) (hφ_mem u)).toLp (φ u)
  have hG_lp_sub : (G_lp : Set (MeasureTheory.Lp ℝ 2 μ)) ⊆ NeuralNetwork.toLpSet μ ℱ := by
    rintro _ hmem
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
    exact ⟨φ u, hmemLp_ℱ (φ u) (hφ_mem u), hφ_mem u, rfl⟩
  have hG_lp_cov : Metric.IsCover (Real.toNNReal δ) (NeuralNetwork.toLpSet μ ℱ)
      (G_lp : Set (MeasureTheory.Lp ℝ 2 μ)) := by
    rintro _ ⟨f, hf_lp, hfℱ, rfl⟩
    obtain ⟨⟨g, hg_nn, hfg_eq⟩, hf_sob, hf_cont⟩ := hℱ f hfℱ
    have hg'_mem : clamp g ∈ 𝒢_clamp := ⟨g, hg_nn, rfl⟩
    have hfg'_ae : f =ᵐ[μ] clamp g := by
      filter_upwards [ae_restrict_mem (MeasureTheory.measurableSet_euclidBox a b)] with x hx
      have hfx : |f x| ≤ B_val :=
        (abs_le_of_memSobolevBall_of_continuousOn hab hf_sob hf_cont hx).trans (le_max_left M 1)
      have hbounds := abs_le.mp hfx
      dsimp [clamp]
      rw [← hfg_eq x hx, min_eq_right hbounds.2, max_eq_right hbounds.1]
    have hl2_fg' : ProbabilityTheory.l2Norm μ (f - clamp g) = 0 := by
      rw [ProbabilityTheory.l2Norm_def]
      have hint0 : ∫ x, ((f - clamp g) x) ^ 2 ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hfg'_ae] with x hx
        simp [hx]
      rw [hint0, Real.sqrt_zero]
    obtain ⟨u, huG, hu_dist⟩ := hG_cov (clamp g) hg'_mem
    have hfu_dist : ProbabilityTheory.l2Norm μ (f - u) ≤ δ / 2 := by
      have hsub_eq' : (f - clamp g) + (clamp g - u) = f - u := by ext x; simp
      have htri := ProbabilityTheory.l2Norm_add_le (hf_lp.sub (hmemLp_clamp (clamp g) hg'_mem))
        ((hmemLp_clamp (clamp g) hg'_mem).sub (hmemLp_clamp u (hG_sub huG)))
      rw [hsub_eq', hl2_fg', zero_add] at htri
      exact htri.trans hu_dist
    have hu' : u ∈ G' := Finset.mem_filter.mpr ⟨huG, f, hfℱ, hfu_dist⟩
    refine ⟨(hmemLp_ℱ (φ ⟨u, hu'⟩) (hφ_mem ⟨u, hu'⟩)).toLp (φ ⟨u, hu'⟩),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)), ?_⟩
    change edist (hf_lp.toLp f) ((hmemLp_ℱ (φ ⟨u, hu'⟩) (hφ_mem ⟨u, hu'⟩)).toLp (φ ⟨u, hu'⟩)) ≤
      ↑(Real.toNNReal δ)
    rw [edist_dist, NeuralNetwork.dist_toLp_eq_l2Norm μ hf_lp _,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal δ hδ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri := ProbabilityTheory.l2Norm_sub_le (hf_lp.sub (hmemLp_clamp u (hG_sub huG)))
      ((hmemLp_ℱ (φ ⟨u, hu'⟩) (hφ_mem ⟨u, hu'⟩)).sub (hmemLp_clamp u (hG_sub huG)))
    have hsub_eq : (f - u) - (φ ⟨u, hu'⟩ - u) = f - φ ⟨u, hu'⟩ := by ext x; simp
    rw [hsub_eq] at htri
    linarith [hφ_dist ⟨u, hu'⟩]
  have hcov_le := (hG_lp_cov.coveringNumber_le_encard hG_lp_sub).trans_eq
    (Set.encard_coe_eq_coe_finsetCard G_lp)
  have hcard_le_G : G_lp.card ≤ G.card :=
    Finset.card_image_le.trans ((Finset.card_attach (s := G')).le.trans
      (Finset.card_filter_le G _))
  have hratio : (B_val * Real.sqrt (μ.real Set.univ)) / (δ / 2) =
      (2 * B_val * Real.sqrt (μ.real Set.univ)) / δ := by ring
  have hcard_real : (G_lp.card : ℝ) ≤
      Real.exp (38 * (D : ℝ) * Real.log ((2 * B_val * Real.sqrt (μ.real Set.univ)) / δ + 2)) := by
    have h1 : (G_lp.card : ℝ) ≤ G.card := by exact_mod_cast hcard_le_G
    rcases Nat.eq_zero_or_pos G.card with h0 | hpos
    · exact (by simpa [h0] using h1 : (G_lp.card : ℝ) ≤ 0).trans (Real.exp_pos _).le
    · rw [← hratio]
      exact h1.trans ((Real.exp_log (Nat.cast_pos.mpr hpos)).symm ▸ Real.exp_le_exp.mpr hG_log)
  calc (Metric.coveringNumber (Real.toNNReal δ) (NeuralNetwork.toLpSet μ ℱ) : ℝ≥0∞)
      ≤ ((G_lp.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hcov_le
    _ = ENNReal.ofReal (G_lp.card : ℝ) := by rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hcard_real

end BoxCovering

/-! ### 2. Model Capacity Lemmas (`lem: pf_capacity`, `lem: fn_capacity`) -/

section ModelCapacity

private noncomputable def extTime (τ : ℝ) (f : C(timeInterval τ, ℝ)) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc 0 τ then
    f ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), mem_timeInterval_iff.mpr ht⟩
  else 0

private lemma extTime_of_mem {τ : ℝ} (f : C(timeInterval τ, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    extTime τ f t = f ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), mem_timeInterval_iff.mpr ht⟩ := by
  dsimp [extTime]; split_ifs; rfl

private noncomputable def extCov (d : ℕ) (g : C(unitCovariateBox d, ℝ))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hz : z ∈ unitCovariateBox d then g ⟨z, hz⟩ else 0

private lemma extCov_of_mem {d : ℕ} (g : C(unitCovariateBox d, ℝ))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ unitCovariateBox d) :
    extCov d g z = g ⟨z, hz⟩ := by
  dsimp [extCov]; split_ifs; rfl

private noncomputable def extJoint (d : ℕ) (τ : ℝ) (f : C(jointBoxEuclid d τ, ℝ))
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hq : q ∈ jointBox d τ then
    f ⟨jointEquiv d q, jointEquiv_mem_jointBoxEuclid_iff.mpr hq⟩
  else 0

private lemma extJoint_of_mem {d : ℕ} {τ : ℝ} (f : C(jointBoxEuclid d τ, ℝ))
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : q ∈ jointBox d τ) :
    extJoint d τ f q = f ⟨jointEquiv d q, jointEquiv_mem_jointBoxEuclid_iff.mpr hq⟩ := by
  dsimp [extJoint]; split_ifs; rfl

private lemma uniformBracketingNumber_congr_set {α : Type*} (Ω : Set α) (ε : ℝ)
    {ℱ 𝒢 : Set (α → ℝ)} (h1 : ∀ f ∈ ℱ, ∃ g ∈ 𝒢, ∀ x ∈ Ω, f x = g x)
    (h2 : ∀ g ∈ 𝒢, ∃ f ∈ ℱ, ∀ x ∈ Ω, g x = f x) :
    ProbabilityTheory.uniformBracketingNumber Ω ε ℱ =
      ProbabilityTheory.uniformBracketingNumber Ω ε 𝒢 := by
  have hcov (𝒜 ℬ : Set (α → ℝ)) (hab : ∀ a ∈ 𝒜, ∃ b ∈ ℬ, ∀ x ∈ Ω, a x = b x) :
      ProbabilityTheory.uniformBracketingNumber Ω ε 𝒜 ≤
        ProbabilityTheory.uniformBracketingNumber Ω ε ℬ := by
    rw [ProbabilityTheory.uniformBracketingNumber_def,
      ProbabilityTheory.uniformBracketingNumber_def]
    refine le_sInf ?_
    rintro _ ⟨B, hB, rfl⟩
    rw [Set.mem_ofPred_eq, ProbabilityTheory.isUniformBracketingCover_iff] at hB
    refine sInf_le ⟨B, ProbabilityTheory.isUniformBracketingCover_iff.mpr ⟨hB.1, fun a ha ↦ ?_⟩,
      rfl⟩
    obtain ⟨b, hb, heq⟩ := hab a ha
    obtain ⟨p, hpB, hp⟩ := hB.2 b hb
    exact ⟨p, hpB, fun x hx ↦ by rw [heq x hx]; exact hp x hx⟩
  exact le_antisymm (hcov ℱ 𝒢 h1) (hcov 𝒢 ℱ h2)

private lemma pfTimeSieve_props {p d β N : ℕ} {τ M_h : ℝ} (hτ : 0 < τ) (hp : 2 ≤ p)
    {h : ℝ → ℝ} (hh : h ∈ pfTimeSieve p d β N τ M_h) :
    ContinuousOn h (Set.Icc 0 τ) ∧
      MeasureTheory.MemSobolevBall β M_h (timeInterval τ) (timeLift h) ∧
      ∀ t ∈ Set.Icc 0 τ, |h t| ≤ M_h := by
  rw [pfTimeSieve_def] at hh
  obtain ⟨g, hg_mem, heq, hsob⟩ := hh
  have hgc : Continuous g := by
    rw [NeuralNetwork.maskedReluPowEuclidClass_def] at hg_mem
    obtain ⟨θ, rfl⟩ := hg_mem
    exact (NeuralNetwork.ANN.contDiff_realizeEuclidScalar_reluPow _
      (by omega : 1 + 1 ≤ p) _ _).continuous
  have hc0 : Continuous fun t : ℝ ↦ g (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) :=
    hgc.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))
  have hc : ContinuousOn h (Set.Icc 0 τ) := hc0.continuousOn.congr fun t ht ↦ heq t ht
  refine ⟨hc, hsob, fun t ht ↦ ?_⟩
  have hcont_lift : ContinuousOn (timeLift h) (timeInterval τ) :=
    continuousOn_timeLift_iff.mpr hc
  have hx : (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1)) ∈ timeInterval τ :=
    mem_timeInterval_iff.mpr ht
  rw [timeInterval_def τ] at hsob hcont_lift hx
  simpa using abs_le_of_memSobolevBall_of_continuousOn (fun _ ↦ hτ) hsob hcont_lift hx

private lemma pfCovSieve_props {p d β N : ℕ} {M_m : ℝ} (hp : 2 ≤ p)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : m ∈ pfCovSieve p d β N M_m) :
    Continuous m ∧ MeasureTheory.MemSobolevBall β M_m (unitCovariateBox d) m ∧
      ∀ z ∈ unitCovariateBox d, |m z| ≤ M_m := by
  rw [pfCovSieve_def] at hm
  obtain ⟨hg_mem, hsob⟩ := hm
  have hc : Continuous m := by
    rw [NeuralNetwork.maskedReluPowEuclidClass_def] at hg_mem
    obtain ⟨θ, rfl⟩ := hg_mem
    exact (NeuralNetwork.ANN.contDiff_realizeEuclidScalar_reluPow _
      (by omega : 1 + 1 ≤ p) _ _).continuous
  refine ⟨hc, hsob, fun z hz ↦ ?_⟩
  have hcont : ContinuousOn m (unitCovariateBox d) := hc.continuousOn
  rw [unitCovariateBox_def d] at hsob hcont hz
  exact abs_le_of_memSobolevBall_of_continuousOn (fun _ ↦ by norm_num) hsob hcont hz

private lemma fnSieve_props {p d β N : ℕ} {τ M_ν : ℝ} (hτ : 0 < τ) (hp : 2 ≤ p)
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hν : ν ∈ fnSieve p d β N τ M_ν) :
    ContinuousOn ν (jointBox d τ) ∧
      MeasureTheory.MemSobolevBall β M_ν (jointBoxEuclid d τ) (jointLift ν) ∧
      ∀ q ∈ jointBox d τ, |ν q| ≤ M_ν := by
  rw [fnSieve_def] at hν
  obtain ⟨g, hg_mem, heq, hsob⟩ := hν
  have hgc : Continuous g := by
    rw [NeuralNetwork.maskedReluPowEuclidClass_def] at hg_mem
    obtain ⟨θ, rfl⟩ := hg_mem
    exact (NeuralNetwork.ANN.contDiff_realizeEuclidScalar_reluPow _
      (by omega : 1 + 1 ≤ p) _ _).continuous
  have hc0 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ g (jointEquiv d q) :=
    hgc.comp (continuous_jointEquiv d)
  have hc : ContinuousOn ν (jointBox d τ) := hc0.continuousOn.congr fun q hq ↦ heq q hq
  refine ⟨hc, hsob, fun q hq ↦ ?_⟩
  have hcont_lift : ContinuousOn (jointLift ν) (jointBoxEuclid d τ) :=
    continuousOn_jointLift_iff.mpr hc
  have hab : ∀ i : Fin (d + 1), Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1) i <
      Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1) i := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> [simpa using hτ; simp]
  have hx := jointEquiv_mem_jointBoxEuclid_iff.mpr hq
  rw [jointBoxEuclid_def d τ] at hsob hcont_lift hx
  simpa [jointLift_apply] using abs_le_of_memSobolevBall_of_continuousOn hab hsob hcont_lift hx

/-- **Appendix B.2 Lemma B.9 (`lem: pf_capacity`, shifted at large `ε`)**: uniform bracketing
capacity of the PF log-likelihood sieve class `ℱ_n` in terms of `L^2` covering numbers of
`ℋ_n` and `ℳ_n`. -/
theorem pf_uniformBracketingNumber_le_capacity {d β p : ℕ} {τ B M_h M_m : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B) (hτ : 0 < τ) (hβ : 1 ≤ β) (hp : 2 ≤ p)
    (hMh : 0 ≤ M_h) (hMm : 0 ≤ M_m) (hB : τ * Real.exp (M_h + M_m) ≤ B) :
    let s_h : ℝ := (2 * (β : ℝ)) / (2 * (β : ℝ) + 1)
    let s_m : ℝ := (2 * (β : ℝ)) / (2 * (β : ℝ) + (d : ℝ))
    ∃ C_θ c_h c_m : ℝ, 0 < C_θ ∧ 0 < c_h ∧ 0 < c_m ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε →
        (ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) ε
          {f | ∃ h ∈ pfTimeSieve p d β N τ M_h, ∃ m ∈ pfCovSieve p d β N M_m, ∃ θ ∈ Θ,
            f = pfLogLik F h m θ} : ℝ≥0∞) ≤
        ENNReal.ofReal (C_θ / ε + 1) *
          (Metric.coveringNumber (Real.toNNReal (c_h * ε ^ (1 / s_h)))
            (NeuralNetwork.toLpSet (volume.restrict (timeInterval τ))
              (timeLift '' pfTimeSieve p d β N τ M_h)) : ℝ≥0∞) *
          (Metric.coveringNumber (Real.toNNReal (c_m * ε ^ (1 / s_m)))
            (NeuralNetwork.toLpSet (volume.restrict (unitCovariateBox d))
              (pfCovSieve p d β N M_m)) : ℝ≥0∞) := by
  intro s_h s_m
  have : CompactSpace (timeInterval τ) :=
    isCompact_iff_compactSpace.mp (timeInterval_def τ ▸ MeasureTheory.isCompact_euclidBox _ _)
  have : CompactSpace (unitCovariateBox d) :=
    isCompact_iff_compactSpace.mp (isCompact_unitCovariateBox d)
  have hβ_pos : 0 < (β : ℝ) := Nat.cast_pos.mpr hβ
  have hs_h : 0 < s_h := by dsimp [s_h]; positivity
  have hs_m : 0 < s_m := by dsimp [s_m]; positivity
  obtain ⟨θ_min, θ_max, hθ_le, hΘ_eq⟩ := hG.theta_interval
  obtain ⟨C_ih, hC_ih, hinterp_h⟩ := MeasureTheory.exists_sup_le_l2_rpow_of_memSobolevBall
    (d := 1) hβ (add_nonneg hMh hMh) (fun _ : Fin 1 ↦ hτ)
  obtain ⟨C_im, hC_im, hinterp_m⟩ := MeasureTheory.exists_sup_le_l2_rpow_of_memSobolevBall
    (d := d) hβ (add_nonneg hMm hMm) (fun _ : Fin d ↦ (by norm_num : (-1 : ℝ) < 1))
  let L_pf : ℝ := pfLipConst τ M_h M_m (condGBound hG)
  have hL_pos : 0 < L_pf := pfLipConst_pos hτ.le (condGBound_nonneg hG)
  let C_θ : ℝ := 9 * L_pf * (θ_max - θ_min + 1)
  let c_h : ℝ := (1 / (6 * L_pf * C_ih)) ^ (1 / s_h) / 2
  let c_m : ℝ := (1 / (6 * L_pf * C_im)) ^ (1 / s_m) / 2
  have hC_θ : 0 < C_θ := by dsimp [C_θ]; nlinarith
  have hc_h : 0 < c_h := by dsimp [c_h]; positivity
  have hc_m : 0 < c_m := by dsimp [c_m]; positivity
  refine ⟨C_θ, c_h, c_m, hC_θ, hc_h, hc_m, fun N ε hε ↦ ?_⟩
  let ℱ_n : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ) :=
    {f | ∃ h ∈ pfTimeSieve p d β N τ M_h, ∃ m ∈ pfCovSieve p d β N M_m, ∃ θ ∈ Θ,
      f = pfLogLik F h m θ}
  let ℋ_lift : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := timeLift '' pfTimeSieve p d β N τ M_h
  let ℳ_n : Set (EuclideanSpace ℝ (Fin d) → ℝ) := pfCovSieve p d β N M_m
  let A_h : Set C(timeInterval τ, ℝ) :=
    {u | ∃ f ∈ ℋ_lift, ∀ x (hx : x ∈ timeInterval τ), f x = u ⟨x, hx⟩}
  let A_m : Set C(unitCovariateBox d, ℝ) :=
    {u | ∃ m ∈ ℳ_n, ∀ z (hz : z ∈ unitCovariateBox d), m z = u ⟨z, hz⟩}
  let Φ : ℝ → C(timeInterval τ, ℝ) → C(unitCovariateBox d, ℝ) →
      (ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun θ f g ↦ pfLogLik F (extTime τ f) (extCov d g) θ
  let ℱ_ext : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ) :=
    {l | ∃ θ ∈ Θ, ∃ f ∈ A_h, ∃ g ∈ A_m, l = Φ θ f g}
  have hℱ_eq : ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) ε ℱ_n =
      ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) ε ℱ_ext := by
    refine uniformBracketingNumber_congr_set (obsSupport d τ) ε ?_ ?_
    · rintro _ ⟨h, hh, m, hm, θ, hθ, rfl⟩
      have hhc := (pfTimeSieve_props hτ hp hh).1
      have hmc := (pfCovSieve_props hp hm).1
      let u_h : C(timeInterval τ, ℝ) :=
        ⟨fun x ↦ timeLift h x.1, (continuousOn_timeLift_iff.mpr hhc).domRestrict⟩
      let u_m : C(unitCovariateBox d, ℝ) := ⟨fun z ↦ m z.1, hmc.continuousOn.domRestrict⟩
      refine ⟨Φ θ u_h u_m, ⟨θ, hθ, u_h, ⟨timeLift h, ⟨h, hh, rfl⟩, fun _ _ ↦ rfl⟩,
        u_m, ⟨m, hm, fun _ _ ↦ rfl⟩, rfl⟩, fun obs hobs ↦ ?_⟩
      obtain ⟨ht, hz⟩ := mem_obsSupport_iff.mp hobs
      have hext_h : ∀ s ∈ Set.Icc 0 τ, extTime τ u_h s = h s := fun s hs ↦ by
        rw [extTime_of_mem u_h hs]; exact timeLift_apply h _
      have hext_m : extCov d u_m obs.2 = m obs.2 := by
        rw [extCov_of_mem u_m hz]; rfl
      have hcum : pfCumBaseHazard (extTime τ u_h) obs.1.1 = pfCumBaseHazard h obs.1.1 := by
        simp only [pfCumBaseHazard_def]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [hext_h s (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hτ.le) ht hs)]
      simp only [Φ, pfLogLik_def, hcum, hext_h obs.1.1 ht, hext_m]
    · rintro _ ⟨θ, hθ, u_h, ⟨_, ⟨h, hh, rfl⟩, hu_h⟩, u_m, ⟨m, hm, hu_m⟩, rfl⟩
      refine ⟨pfLogLik F h m θ, ⟨h, hh, m, hm, θ, hθ, rfl⟩, fun obs hobs ↦ ?_⟩
      obtain ⟨ht, hz⟩ := mem_obsSupport_iff.mp hobs
      have hext_h : ∀ s ∈ Set.Icc 0 τ, extTime τ u_h s = h s := fun s hs ↦ by
        rw [extTime_of_mem u_h hs, ← hu_h (WithLp.toLp 2 fun _ ↦ s) (mem_timeInterval_iff.mpr hs)]
        exact timeLift_apply h _
      have hext_m : extCov d u_m obs.2 = m obs.2 := by
        rw [extCov_of_mem u_m hz]; exact (hu_m obs.2 hz).symm
      have hcum : pfCumBaseHazard (extTime τ u_h) obs.1.1 = pfCumBaseHazard h obs.1.1 := by
        simp only [pfCumBaseHazard_def]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [hext_h s (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hτ.le) ht hs)]
      simp only [Φ, pfLogLik_def, hcum, hext_h obs.1.1 ht, hext_m]
  have hA_h_props : ∀ u ∈ A_h, ContinuousOn (extTime τ u) (Set.Icc 0 τ) ∧
      ∀ t ∈ Set.Icc 0 τ, |extTime τ u t| ≤ M_h := by
    rintro u ⟨_, ⟨h, hh, rfl⟩, hu⟩
    obtain ⟨hhc, _, hhb⟩ := pfTimeSieve_props hτ hp hh
    have heq : ∀ t ∈ Set.Icc 0 τ, extTime τ u t = h t := fun t ht ↦ by
      rw [extTime_of_mem u ht, ← hu (WithLp.toLp 2 fun _ ↦ t) (mem_timeInterval_iff.mpr ht)]
      exact timeLift_apply h _
    exact ⟨hhc.congr heq, fun t ht ↦ by rw [heq t ht]; exact hhb t ht⟩
  have hA_m_props : ∀ u ∈ A_m, ContinuousOn (extCov d u) (unitCovariateBox d) ∧
      ∀ z ∈ unitCovariateBox d, |extCov d u z| ≤ M_m := by
    rintro u ⟨m, hm, hu⟩
    obtain ⟨hmc, _, hmb⟩ := pfCovSieve_props hp hm
    have heq : ∀ z ∈ unitCovariateBox d, extCov d u z = m z := fun z hz ↦ by
      rw [extCov_of_mem u hz]; exact (hu z hz).symm
    exact ⟨hmc.continuousOn.congr heq, fun z hz ↦ by rw [heq z hz]; exact hmb z hz⟩
  have hlip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ f₁ ∈ A_h, ∀ f₂ ∈ A_h, ∀ g₁ ∈ A_m, ∀ g₂ ∈ A_m,
      ∀ obs ∈ obsSupport d τ,
        |Φ θ₁ f₁ g₁ obs - Φ θ₂ f₂ g₂ obs| ≤
          L_pf * dist θ₁ θ₂ + L_pf * dist f₁ f₂ + L_pf * dist g₁ g₂ := by
    intro θ₁ hθ₁ θ₂ hθ₂ f₁ hf₁ f₂ hf₂ g₁ hg₁ g₂ hg₂ obs hobs
    have hsub := abs_pfLogLik_sub_le hG hθ₁ hθ₂ hτ.le (hA_h_props f₁ hf₁).1
      (hA_h_props f₂ hf₂).1 (hA_h_props f₁ hf₁).2 (hA_h_props f₂ hf₂).2
      (hA_m_props g₁ hg₁).2 (hA_m_props g₂ hg₂).2 hB
      (δ_h := dist f₁ f₂) (δ_m := dist g₁ g₂)
      (fun t ht ↦ by
        let xt : timeInterval τ :=
          ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), mem_timeInterval_iff.mpr ht⟩
        rw [extTime_of_mem f₁ ht, extTime_of_mem f₂ ht, ← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist xt)
      (fun z hz ↦ by
        rw [extCov_of_mem g₁ hz, extCov_of_mem g₂ hz, ← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist (⟨z, hz⟩ : unitCovariateBox d))
      hobs
    rw [← Real.dist_eq θ₁ θ₂] at hsub
    dsimp [Φ, L_pf]; linarith
  let δ_h : ℝ := c_h * ε ^ (1 / s_h)
  let δ_m : ℝ := c_m * ε ^ (1 / s_m)
  have hδ_h : 0 < δ_h := mul_pos hc_h (Real.rpow_pos_of_pos hε _)
  have hδ_m : 0 < δ_m := mul_pos hc_m (Real.rpow_pos_of_pos hε _)
  have hη_h : C_ih * (2 * δ_h) ^ s_h = ε / (6 * L_pf) := by
    have h2c : 2 * c_h = (1 / (6 * L_pf * C_ih)) ^ (1 / s_h) := by dsimp [c_h]; ring
    have hpow1 : ((1 / (6 * L_pf * C_ih)) ^ (1 / s_h)) ^ s_h = 1 / (6 * L_pf * C_ih) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_h.ne', Real.rpow_one]
    have hpow2 : (ε ^ (1 / s_h)) ^ s_h = ε := by
      rw [← Real.rpow_mul hε.le, one_div_mul_cancel hs_h.ne', Real.rpow_one]
    calc C_ih * (2 * δ_h) ^ s_h
        = C_ih * ((2 * c_h) * ε ^ (1 / s_h)) ^ s_h := by dsimp [δ_h]; ring_nf
      _ = C_ih * ((2 * c_h) ^ s_h * (ε ^ (1 / s_h)) ^ s_h) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = C_ih * ((1 / (6 * L_pf * C_ih)) * ε) := by rw [h2c, hpow1, hpow2]
      _ = ε / (6 * L_pf) := by field_simp [hC_ih.ne', hL_pos.ne']
  have hη_m : C_im * (2 * δ_m) ^ s_m = ε / (6 * L_pf) := by
    have h2c : 2 * c_m = (1 / (6 * L_pf * C_im)) ^ (1 / s_m) := by dsimp [c_m]; ring
    have hpow1 : ((1 / (6 * L_pf * C_im)) ^ (1 / s_m)) ^ s_m = 1 / (6 * L_pf * C_im) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_m.ne', Real.rpow_one]
    have hpow2 : (ε ^ (1 / s_m)) ^ s_m = ε := by
      rw [← Real.rpow_mul hε.le, one_div_mul_cancel hs_m.ne', Real.rpow_one]
    calc C_im * (2 * δ_m) ^ s_m
        = C_im * ((2 * c_m) * ε ^ (1 / s_m)) ^ s_m := by dsimp [δ_m]; ring_nf
      _ = C_im * ((2 * c_m) ^ s_m * (ε ^ (1 / s_m)) ^ s_m) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = C_im * ((1 / (6 * L_pf * C_im)) * ε) := by rw [h2c, hpow1, hpow2]
      _ = ε / (6 * L_pf) := by field_simp [hC_im.ne', hL_pos.ne']
  let δ₁ : ℝ≥0 := Real.toNNReal (ε / (6 * L_pf))
  let δ₂ : ℝ≥0 := Real.toNNReal (C_ih * (2 * δ_h) ^ s_h)
  let δ₃ : ℝ≥0 := Real.toNNReal (C_im * (2 * δ_m) ^ s_m)
  have hε_eq : 2 * (L_pf * (δ₁ : ℝ) + L_pf * (δ₂ : ℝ) + L_pf * (δ₃ : ℝ)) = ε := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), hη_h, hη_m]
    field_simp [hL_pos.ne']; ring
  have hcov_θ : (Metric.coveringNumber δ₁ Θ : ℝ≥0∞) ≤ ENNReal.ofReal (C_θ / ε + 1) := by
    rw [hΘ_eq]
    refine (metric_coveringNumber_Icc_le_linear hθ_le (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hdiv_eq : 3 * (θ_max - θ_min) / (2 * (ε / (6 * L_pf))) =
        (9 * L_pf * (θ_max - θ_min)) / ε := by field_simp [hε.ne', hL_pos.ne']; ring
    rw [hdiv_eq]
    have hle : 9 * L_pf * (θ_max - θ_min) ≤ C_θ := by
      dsimp [C_θ]; nlinarith [hL_pos]
    linarith [div_le_div_of_nonneg_right hle hε.le]
  have hcov_h : Metric.coveringNumber δ₂ A_h ≤
      Metric.coveringNumber (Real.toNNReal δ_h)
        (NeuralNetwork.toLpSet (volume.restrict (timeInterval τ)) ℋ_lift) := by
    have hℋ_props : ∀ f ∈ ℋ_lift, ContinuousOn f (timeInterval τ) ∧
        MeasureTheory.MemSobolevBall β M_h (timeInterval τ) f := by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨hhc, hhsob, _⟩ := pfTimeSieve_props hτ hp hh
      exact ⟨continuousOn_timeLift_iff.mpr hhc, hhsob⟩
    have hℋ_box : ∀ f ∈ ℋ_lift,
        ContinuousOn f (MeasureTheory.euclidBox (fun _ : Fin 1 ↦ 0) (fun _ ↦ τ)) ∧
        MeasureTheory.MemSobolevBall β M_h
          (MeasureTheory.euclidBox (fun _ : Fin 1 ↦ 0) (fun _ ↦ τ)) f := by
      intro f hf; rw [← timeInterval_def τ]; exact hℋ_props f hf
    refine (coveringNumber_continuousMap_le (K := timeInterval τ)
      (fun f hf ↦ (hℋ_props f hf).1) (η := C_ih * (2 * δ_h) ^ s_h) (by positivity)).trans ?_
    rw [timeInterval_def τ]
    simpa [s_h] using
      internalSupCoveringNumber_le_coveringNumber_toLpSet hβ hC_ih hinterp_h hℋ_box hδ_h
  have hcov_m : Metric.coveringNumber δ₃ A_m ≤
      Metric.coveringNumber (Real.toNNReal δ_m)
        (NeuralNetwork.toLpSet (volume.restrict (unitCovariateBox d)) ℳ_n) := by
    have hℳ_props : ∀ m ∈ ℳ_n, ContinuousOn m (unitCovariateBox d) ∧
        MeasureTheory.MemSobolevBall β M_m (unitCovariateBox d) m := fun m hm ↦ by
      obtain ⟨hmc, hmso, _⟩ := pfCovSieve_props hp hm
      exact ⟨hmc.continuousOn, hmso⟩
    have hℳ_box : ∀ m ∈ ℳ_n,
        ContinuousOn m (MeasureTheory.euclidBox (fun _ : Fin d ↦ -1) (fun _ ↦ 1)) ∧
        MeasureTheory.MemSobolevBall β M_m
          (MeasureTheory.euclidBox (fun _ : Fin d ↦ -1) (fun _ ↦ 1)) m := by
      intro m hm; rw [← unitCovariateBox_def d]; exact hℳ_props m hm
    refine (coveringNumber_continuousMap_le (K := unitCovariateBox d)
      (fun m hm ↦ (hℳ_props m hm).1) (η := C_im * (2 * δ_m) ^ s_m) (by positivity)).trans ?_
    rw [unitCovariateBox_def d]
    exact internalSupCoveringNumber_le_coveringNumber_toLpSet hβ hC_im hinterp_m hℳ_box hδ_m
  have hcap3 := ProbabilityTheory.uniformBracketingNumber_image3_le_of_lipschitz
    (obsSupport d τ) hL_pos.le hL_pos.le hL_pos.le hlip δ₁ δ₂ δ₃
  have hℱ_sub_eq : {f | ∃ a ∈ Θ, ∃ b ∈ A_h, ∃ c ∈ A_m, f = Φ a b c} = ℱ_ext := rfl
  rw [hℱ_sub_eq, hε_eq] at hcap3
  rw [hℱ_eq]
  refine (ENat.toENNReal_le.mpr hcap3).trans ?_
  rw [ENat.toENNReal_mul, ENat.toENNReal_mul]
  exact mul_le_mul' (mul_le_mul' hcov_θ (ENat.toENNReal_le.mpr hcov_h))
    (ENat.toENNReal_le.mpr hcov_m)

/-- **Appendix B.2 Lemma B.10 (`lem: fn_capacity`, shifted at large `ε`)**: uniform bracketing
capacity of the FN log-likelihood sieve class `𝒢_n` in terms of the `L^2` covering number of
`𝒱_n`. -/
theorem fn_uniformBracketingNumber_le_capacity {d β p : ℕ} {τ B M_ν : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B) (hτ : 0 < τ) (hβ : 1 ≤ β) (hp : 2 ≤ p)
    (hMν : 0 ≤ M_ν) (hB : τ * Real.exp M_ν ≤ B) :
    let s_ν : ℝ := (2 * (β : ℝ)) / (2 * (β : ℝ) + ((d + 1 : ℕ) : ℝ))
    ∃ C_θ c_ν : ℝ, 0 < C_θ ∧ 0 < c_ν ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε →
        (ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) ε
          {f | ∃ ν ∈ fnSieve p d β N τ M_ν, ∃ θ ∈ Θ,
            f = fnLogLik F ν θ} : ℝ≥0∞) ≤
        ENNReal.ofReal (C_θ / ε + 1) *
          (Metric.coveringNumber (Real.toNNReal (c_ν * ε ^ (1 / s_ν)))
            (NeuralNetwork.toLpSet (volume.restrict (jointBoxEuclid d τ))
              (jointLift '' fnSieve p d β N τ M_ν)) : ℝ≥0∞) := by
  intro s_ν
  have : CompactSpace (jointBoxEuclid d τ) :=
    isCompact_iff_compactSpace.mp (jointBoxEuclid_def d τ ▸ MeasureTheory.isCompact_euclidBox _ _)
  have hβ_pos : 0 < (β : ℝ) := Nat.cast_pos.mpr hβ
  have hs_ν : 0 < s_ν := by dsimp [s_ν]; positivity
  obtain ⟨θ_min, θ_max, hθ_le, hΘ_eq⟩ := hG.theta_interval
  have hab : ∀ i : Fin (d + 1), Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1) i <
      Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1) i := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> [simpa using hτ; simp]
  obtain ⟨C_iν, hC_iν, hinterp_ν⟩ := MeasureTheory.exists_sup_le_l2_rpow_of_memSobolevBall
    (d := d + 1) hβ (add_nonneg hMν hMν) hab
  let L_fn : ℝ := fnLipConst τ M_ν (condGBound hG)
  have hL_pos : 0 < L_fn := fnLipConst_pos hτ.le (condGBound_nonneg hG)
  let C_θ : ℝ := 6 * L_fn * (θ_max - θ_min + 1)
  let c_ν : ℝ := (1 / (4 * L_fn * C_iν)) ^ (1 / s_ν) / 2
  have hC_θ : 0 < C_θ := by dsimp [C_θ]; nlinarith
  have hc_ν : 0 < c_ν := by dsimp [c_ν]; positivity
  refine ⟨C_θ, c_ν, hC_θ, hc_ν, fun N ε hε ↦ ?_⟩
  let 𝒢_n : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ) :=
    {f | ∃ ν ∈ fnSieve p d β N τ M_ν, ∃ θ ∈ Θ, f = fnLogLik F ν θ}
  let 𝒱_lift : Set (EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
    jointLift '' fnSieve p d β N τ M_ν
  let A_ν : Set C(jointBoxEuclid d τ, ℝ) :=
    {u | ∃ f ∈ 𝒱_lift, ∀ y (hy : y ∈ jointBoxEuclid d τ), f y = u ⟨y, hy⟩}
  let Φ : ℝ → C(jointBoxEuclid d τ, ℝ) → (ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun θ f ↦ fnLogLik F (extJoint d τ f) θ
  let 𝒢_ext : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ) :=
    {l | ∃ θ ∈ Θ, ∃ f ∈ A_ν, l = Φ θ f}
  have h𝒢_eq : ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) ε 𝒢_n =
      ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) ε 𝒢_ext := by
    refine uniformBracketingNumber_congr_set (obsSupport d τ) ε ?_ ?_
    · rintro _ ⟨ν, hν, θ, hθ, rfl⟩
      have hνc := (fnSieve_props hτ hp hν).1
      let u_ν : C(jointBoxEuclid d τ, ℝ) :=
        ⟨fun y ↦ jointLift ν y.1, (continuousOn_jointLift_iff.mpr hνc).domRestrict⟩
      refine ⟨Φ θ u_ν, ⟨θ, hθ, u_ν, ⟨jointLift ν, ⟨ν, hν, rfl⟩, fun _ _ ↦ rfl⟩, rfl⟩,
        fun obs hobs ↦ ?_⟩
      obtain ⟨ht, hz⟩ := mem_obsSupport_iff.mp hobs
      have hext_ν : ∀ q ∈ jointBox d τ, extJoint d τ u_ν q = ν q := fun q hq ↦ by
        rw [extJoint_of_mem u_ν hq]
        exact (jointLift_apply ν _).trans (by rw [Equiv.symm_apply_apply])
      have hcum : fnCumHazard (extJoint d τ u_ν) obs.1.1 obs.2 =
          fnCumHazard ν obs.1.1 obs.2 := by
        simp only [fnCumHazard_def]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' : (s, obs.2) ∈ jointBox d τ := mem_jointBox_iff.mpr
          ⟨Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hτ.le) ht hs, hz⟩
        rw [hext_ν (s, obs.2) hs']
      simp only [Φ, fnLogLik_def, hcum, hext_ν (obs.1.1, obs.2) (mem_jointBox_iff.mpr ⟨ht, hz⟩)]
    · rintro _ ⟨θ, hθ, u_ν, ⟨_, ⟨ν, hν, rfl⟩, hu_ν⟩, rfl⟩
      refine ⟨fnLogLik F ν θ, ⟨ν, hν, θ, hθ, rfl⟩, fun obs hobs ↦ ?_⟩
      obtain ⟨ht, hz⟩ := mem_obsSupport_iff.mp hobs
      have hext_ν : ∀ q ∈ jointBox d τ, extJoint d τ u_ν q = ν q := fun q hq ↦ by
        rw [extJoint_of_mem u_ν hq, ← hu_ν _ (jointEquiv_mem_jointBoxEuclid_iff.mpr hq)]
        exact (jointLift_apply ν _).trans (by rw [Equiv.symm_apply_apply])
      have hcum : fnCumHazard (extJoint d τ u_ν) obs.1.1 obs.2 =
          fnCumHazard ν obs.1.1 obs.2 := by
        simp only [fnCumHazard_def]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' : (s, obs.2) ∈ jointBox d τ := mem_jointBox_iff.mpr
          ⟨Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hτ.le) ht hs, hz⟩
        rw [hext_ν (s, obs.2) hs']
      simp only [Φ, fnLogLik_def, hcum, hext_ν (obs.1.1, obs.2) (mem_jointBox_iff.mpr ⟨ht, hz⟩)]
  have hA_ν_props : ∀ u ∈ A_ν, ContinuousOn (extJoint d τ u) (jointBox d τ) ∧
      ∀ q ∈ jointBox d τ, |extJoint d τ u q| ≤ M_ν := by
    rintro u ⟨_, ⟨ν, hν, rfl⟩, hu⟩
    obtain ⟨hνc, _, hνb⟩ := fnSieve_props hτ hp hν
    have heq : ∀ q ∈ jointBox d τ, extJoint d τ u q = ν q := fun q hq ↦ by
      rw [extJoint_of_mem u hq, ← hu _ (jointEquiv_mem_jointBoxEuclid_iff.mpr hq)]
      exact (jointLift_apply ν _).trans (by rw [Equiv.symm_apply_apply])
    exact ⟨hνc.congr heq, fun q hq ↦ by rw [heq q hq]; exact hνb q hq⟩
  have hlip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ f₁ ∈ A_ν, ∀ f₂ ∈ A_ν, ∀ obs ∈ obsSupport d τ,
      |Φ θ₁ f₁ obs - Φ θ₂ f₂ obs| ≤ L_fn * dist θ₁ θ₂ + L_fn * dist f₁ f₂ := by
    intro θ₁ hθ₁ θ₂ hθ₂ f₁ hf₁ f₂ hf₂ obs hobs
    have hsub := abs_fnLogLik_sub_le hG hθ₁ hθ₂ hτ.le
      (fun z hzm ↦ (hA_ν_props f₁ hf₁).1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ mem_jointBox_iff.mpr ⟨hs, hzm⟩)
      (fun z hzm ↦ (hA_ν_props f₂ hf₂).1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ mem_jointBox_iff.mpr ⟨hs, hzm⟩)
      (hA_ν_props f₁ hf₁).2 (hA_ν_props f₂ hf₂).2 hB
      (δ_ν := dist f₁ f₂)
      (fun q hq ↦ by
        let y : jointBoxEuclid d τ := ⟨jointEquiv d q, jointEquiv_mem_jointBoxEuclid_iff.mpr hq⟩
        rw [extJoint_of_mem f₁ hq, extJoint_of_mem f₂ hq, ← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist y)
      hobs
    rw [← Real.dist_eq θ₁ θ₂] at hsub
    dsimp [Φ, L_fn]; linarith
  let δ_ν : ℝ := c_ν * ε ^ (1 / s_ν)
  have hδ_ν : 0 < δ_ν := mul_pos hc_ν (Real.rpow_pos_of_pos hε _)
  have hη_ν : C_iν * (2 * δ_ν) ^ s_ν = ε / (4 * L_fn) := by
    have h2c : 2 * c_ν = (1 / (4 * L_fn * C_iν)) ^ (1 / s_ν) := by dsimp [c_ν]; ring
    have hpow1 : ((1 / (4 * L_fn * C_iν)) ^ (1 / s_ν)) ^ s_ν = 1 / (4 * L_fn * C_iν) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_ν.ne', Real.rpow_one]
    have hpow2 : (ε ^ (1 / s_ν)) ^ s_ν = ε := by
      rw [← Real.rpow_mul hε.le, one_div_mul_cancel hs_ν.ne', Real.rpow_one]
    calc C_iν * (2 * δ_ν) ^ s_ν
        = C_iν * ((2 * c_ν) * ε ^ (1 / s_ν)) ^ s_ν := by dsimp [δ_ν]; ring_nf
      _ = C_iν * ((2 * c_ν) ^ s_ν * (ε ^ (1 / s_ν)) ^ s_ν) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = C_iν * ((1 / (4 * L_fn * C_iν)) * ε) := by rw [h2c, hpow1, hpow2]
      _ = ε / (4 * L_fn) := by field_simp [hC_iν.ne', hL_pos.ne']
  let δ₁ : ℝ≥0 := Real.toNNReal (ε / (4 * L_fn))
  let δ₂ : ℝ≥0 := Real.toNNReal (C_iν * (2 * δ_ν) ^ s_ν)
  have hε_eq : 2 * (L_fn * (δ₁ : ℝ) + L_fn * (δ₂ : ℝ)) = ε := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), hη_ν]
    field_simp [hL_pos.ne']; ring
  have hcov_θ : (Metric.coveringNumber δ₁ Θ : ℝ≥0∞) ≤ ENNReal.ofReal (C_θ / ε + 1) := by
    rw [hΘ_eq]
    refine (metric_coveringNumber_Icc_le_linear hθ_le (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hdiv_eq : 3 * (θ_max - θ_min) / (2 * (ε / (4 * L_fn))) =
        (6 * L_fn * (θ_max - θ_min)) / ε := by field_simp [hε.ne', hL_pos.ne']; ring
    rw [hdiv_eq]
    have hle : 6 * L_fn * (θ_max - θ_min) ≤ C_θ := by
      dsimp [C_θ]; nlinarith [hL_pos]
    linarith [div_le_div_of_nonneg_right hle hε.le]
  have hcov_ν : Metric.coveringNumber δ₂ A_ν ≤
      Metric.coveringNumber (Real.toNNReal δ_ν)
        (NeuralNetwork.toLpSet (volume.restrict (jointBoxEuclid d τ)) 𝒱_lift) := by
    have h𝒱_props : ∀ f ∈ 𝒱_lift, ContinuousOn f (jointBoxEuclid d τ) ∧
        MeasureTheory.MemSobolevBall β M_ν (jointBoxEuclid d τ) f := by
      rintro _ ⟨ν, hν, rfl⟩
      obtain ⟨hνc, hνsob, _⟩ := fnSieve_props hτ hp hν
      exact ⟨continuousOn_jointLift_iff.mpr hνc, hνsob⟩
    have h𝒱_box : ∀ f ∈ 𝒱_lift,
        ContinuousOn f (MeasureTheory.euclidBox (Fin.cons 0 fun _ ↦ -1)
          (Fin.cons τ fun _ ↦ 1)) ∧
        MeasureTheory.MemSobolevBall β M_ν (MeasureTheory.euclidBox
          (Fin.cons 0 fun _ ↦ -1) (Fin.cons τ fun _ ↦ 1)) f := by
      intro f hf; rw [← jointBoxEuclid_def d τ]; exact h𝒱_props f hf
    refine (coveringNumber_continuousMap_le (K := jointBoxEuclid d τ)
      (fun f hf ↦ (h𝒱_props f hf).1) (η := C_iν * (2 * δ_ν) ^ s_ν) (by positivity)).trans ?_
    rw [jointBoxEuclid_def d τ]
    exact internalSupCoveringNumber_le_coveringNumber_toLpSet hβ hC_iν hinterp_ν h𝒱_box hδ_ν
  have hcap2 := ProbabilityTheory.uniformBracketingNumber_image2_le_of_lipschitz
    (obsSupport d τ) hL_pos.le hL_pos.le hlip δ₁ δ₂
  have h𝒢_sub_eq : {f | ∃ a ∈ Θ, ∃ b ∈ A_ν, f = Φ a b} = 𝒢_ext := rfl
  rw [h𝒢_sub_eq, hε_eq] at hcap2
  rw [h𝒢_eq]
  refine (ENat.toENNReal_le.mpr hcap2).trans ?_
  rw [ENat.toENNReal_mul]
  exact mul_le_mul' hcov_θ (ENat.toENNReal_le.mpr hcov_ν)

end ModelCapacity

/-! ### 3. Step 3 Logarithmic Uniform Bracketing Entropy Bounds -/

section StepThreeEntropy

/-- Logarithmic uniform bracketing entropy rate `V_PF(n) = C_V * n^(d/(β+d)) * log^3(n+2)`
from Step 3 of Theorem 4.6 (`appendix_final.tex:246`). -/
def pfBracketingEntropyDim (C_V : ℝ) (d β n : ℕ) : ℝ :=
  C_V * (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ 3

/-- Logarithmic uniform bracketing entropy rate `V_FN(n) = C_V * n^((d+1)/(β+d+1)) * log^3(n+2)`
from Step 3 of Theorem 4.7 (`appendix_final.tex:323`). -/
def fnBracketingEntropyDim (C_V : ℝ) (d β n : ℕ) : ℝ :=
  C_V * (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + d + 1 : ℕ) : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ 3

theorem pfBracketingEntropyDim_def (C_V : ℝ) (d β n : ℕ) :
    pfBracketingEntropyDim C_V d β n =
      C_V * (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ 3 := by
  rfl

theorem fnBracketingEntropyDim_def (C_V : ℝ) (d β n : ℕ) :
    fnBracketingEntropyDim C_V d β n =
      C_V * (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + d + 1 : ℕ) : ℝ)) *
        (Real.log ((n : ℝ) + 2)) ^ 3 := by
  rfl

private lemma one_le_log_add_two {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  have h1 : Real.exp 1 ≤ (n : ℝ) + 2 := by
    have := Real.exp_one_lt_d9
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  simpa using Real.log_le_log (Real.exp_pos 1) h1

theorem one_le_pfBracketingEntropyDim {C_V : ℝ} (hC : 1 ≤ C_V) (d β : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ pfBracketingEntropyDim C_V d β n := by
  rw [pfBracketingEntropyDim_def]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hr : 1 ≤ (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hl : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 3 := one_le_pow₀ (one_le_log_add_two hn)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hr) hl

theorem one_le_fnBracketingEntropyDim {C_V : ℝ} (hC : 1 ≤ C_V) (d β : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ fnBracketingEntropyDim C_V d β n := by
  rw [fnBracketingEntropyDim_def]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hr : 1 ≤ (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + d + 1 : ℕ) : ℝ)) :=
    Real.one_le_rpow hn1 (by positivity)
  have hl : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 3 := one_le_pow₀ (one_le_log_add_two hn)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hr) hl

private lemma log_rpow_denom_add_two_le {A q δ : ℝ} (hA : 0 < A) (hq : 1 ≤ q) (hδ : 0 < δ) :
    Real.log (A / δ ^ q + 2) ≤ q * Real.log ((max A 1) / δ + 2) := by
  let C := max A 1
  have hC1 : 1 ≤ C := le_max_right A 1
  have hCA : A ≤ C := le_max_left A 1
  let x := C / δ
  have hx : 0 ≤ x := by positivity
  have hx2 : 0 < x + 2 := by linarith
  have h1 : (x / (x + 2)) ^ q ≤ x / (x + 2) :=
    Real.rpow_le_self_of_le_one (by positivity) ((div_le_one hx2).mpr (by linarith)) hq
  have h2 : (2 / (x + 2)) ^ q ≤ 2 / (x + 2) :=
    Real.rpow_le_self_of_le_one (by positivity) ((div_le_one hx2).mpr (by linarith)) hq
  have hsum : x ^ q + 2 ^ q ≤ (x + 2) ^ q := by
    rw [Real.div_rpow hx hx2.le] at h1
    rw [Real.div_rpow zero_le_two hx2.le] at h2
    have hsum' := add_le_add h1 h2
    rw [← add_div, ← add_div, div_self hx2.ne'] at hsum'
    exact (div_le_one (Real.rpow_pos_of_pos hx2 q)).mp hsum'
  have hCq : A ≤ C ^ q := hCA.trans ((Real.rpow_one C).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hC1 hq))
  have h2q : (2 : ℝ) ≤ 2 ^ q := (Real.rpow_one 2).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq)
  have harg : A / δ ^ q + 2 ≤ (C / δ + 2) ^ q := by
    calc A / δ ^ q + 2 ≤ C ^ q / δ ^ q + 2 ^ q :=
          add_le_add (div_le_div_of_nonneg_right hCq (Real.rpow_nonneg hδ.le q)) h2q
      _ = x ^ q + 2 ^ q := by rw [← Real.div_rpow (zero_le_one.trans hC1) hδ.le]
      _ ≤ (x + 2) ^ q := hsum
  exact (Real.log_le_log (by positivity) harg).trans_eq (Real.log_rpow hx2 q)

private lemma sieveGridSize_pow_le {n k z : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (sieveGridSize n k : ℝ) ^ z ≤ 2 ^ z * (n : ℝ) ^ ((z : ℝ) / (k : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ)⁻¹) := Real.one_le_rpow hn1 (by positivity)
  have hceil : (⌈(n : ℝ) ^ ((k : ℝ)⁻¹)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ ((k : ℝ)⁻¹) := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ)⁻¹))]
  have hgrid : (sieveGridSize n k : ℝ) ≤ 2 * (n : ℝ) ^ ((k : ℝ)⁻¹) := by
    rw [sieveGridSize_def]
    push_cast
    exact max_le (by linarith) hceil
  calc (sieveGridSize n k : ℝ) ^ z
      ≤ (2 * (n : ℝ) ^ ((k : ℝ)⁻¹)) ^ z := pow_le_pow_left₀ (Nat.cast_nonneg _) hgrid z
    _ = 2 ^ z * ((n : ℝ) ^ ((k : ℝ)⁻¹)) ^ z := mul_pow _ _ _
    _ = 2 ^ z * (n : ℝ) ^ ((z : ℝ) / (k : ℝ)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((k : ℝ)⁻¹)) z, ← Real.rpow_mul hn_pos.le,
          inv_mul_eq_div]

private lemma pseudoDim_bsplineTaylor_le (p z β k : ℕ) (hp : 2 ≤ p) (hz : 1 ≤ z)
    (hβ : 1 ≤ β) (hk : 1 ≤ k) :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ n : ℕ, 1 ≤ n →
      let N := sieveGridSize n k
      let S := NeuralNetwork.bsplineTaylorActiveCount p z β N
      let Φ₀ := NeuralNetwork.bsplineTaylorTemplate p z β N
      let D := max 1 ⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
        3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊
      (D : ℝ) ≤ C_D * (n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * Real.log ((n : ℝ) + 2) := by
  let C_param : ℝ := (NeuralNetwork.bsplineTaylorParamConst z β p : ℝ)
  have hC_param : 1 ≤ C_param := by
    dsimp [C_param]; exact_mod_cast NeuralNetwork.one_le_bsplineTaylorParamConst z β p
  let L_max : ℝ := ((z + β + 4 : ℕ) : ℝ)
  have hL_max : 1 ≤ L_max := by dsimp [L_max]; exact_mod_cast (by omega : 1 ≤ z + β + 4)
  let C_logS : ℝ := Real.log C_param + (z : ℝ)
  have hC_logS : 0 ≤ C_logS :=
    add_nonneg (Real.log_nonneg hC_param) (Nat.cast_nonneg z)
  let C_D : ℝ := 1 + 33 * (C_param * 2 ^ z) * L_max * C_logS +
    3 * (C_param * 2 ^ z) * L_max ^ 2 * Real.log ((p : ℝ) + 1)
  have hlogp_nn : 0 ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p])
  refine ⟨C_D, by dsimp [C_D]; positivity, fun n hn ↦ ?_⟩
  intro N S Φ₀ D
  have hN1 : 1 ≤ N := one_le_sieveGridSize n k
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two hn
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((z : ℝ) / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hS_le_N : (S : ℝ) ≤ C_param * (N : ℝ) ^ z := by
    dsimp [C_param]; exact_mod_cast NeuralNetwork.bsplineTaylorActiveCount_le hp hz hβ hN1
  have hS_le_rpow : (S : ℝ) ≤ (C_param * 2 ^ z) * (n : ℝ) ^ ((z : ℝ) / (k : ℝ)) :=
    hS_le_N.trans ((mul_le_mul_of_nonneg_left (sieveGridSize_pow_le hn hk)
      (by positivity)).trans_eq (by ring))
  have hN_le_n2 : (N : ℝ) ≤ (n : ℝ) + 2 := by
    have := sieveGridSize_le_add_one n hk
    have : N ≤ n + 2 := by omega
    exact_mod_cast this
  have hS_ge1 : (1 : ℝ) ≤ S := by
    have : 2 ≤ S := NeuralNetwork.two_le_bsplineTaylorActiveCount hp hz hβ hN1
    exact_mod_cast (by omega : 1 ≤ S)
  have hS_pos : (0 : ℝ) < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hlogS : Real.log (S : ℝ) ≤ C_logS * Real.log ((n : ℝ) + 2) := by
    have hS_poly : (S : ℝ) ≤ C_param * ((n : ℝ) + 2) ^ z :=
      hS_le_N.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_n2 z) (by positivity))
    calc Real.log (S : ℝ)
        ≤ Real.log (C_param * ((n : ℝ) + 2) ^ z) := Real.log_le_log hS_pos hS_poly
      _ = Real.log C_param + (z : ℝ) * Real.log ((n : ℝ) + 2) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ Real.log C_param * Real.log ((n : ℝ) + 2) + (z : ℝ) * Real.log ((n : ℝ) + 2) :=
          add_le_add (le_mul_of_one_le_right (Real.log_nonneg hC_param) hlog_ge1) le_rfl
      _ = C_logS * Real.log ((n : ℝ) + 2) := by dsimp [C_logS]; ring
  have hlen : (Φ₀.length : ℝ) ≤ L_max := by
    dsimp [L_max]
    exact_mod_cast NeuralNetwork.bsplineTaylorTemplate_length_le p z β N
  have hlogp : Real.log ((p : ℝ) + 1) ≤ Real.log ((p : ℝ) + 1) * Real.log ((n : ℝ) + 2) :=
    le_mul_of_one_le_right hlogp_nn hlog_ge1
  have hfloor : (⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
      3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊ : ℝ) ≤
      33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
        3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1) :=
    Nat.floor_le (by have := Real.log_nonneg hS_ge1; positivity)
  have hD_cast : (D : ℝ) = max (1 : ℝ) (⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
      3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊ : ℝ) := by
    simp [D]
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * Real.log ((n : ℝ) + 2) :=
    one_le_mul_of_one_le_of_one_le hnrpow1 hlog_ge1
  have ht1 : 33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) ≤
      33 * (C_param * 2 ^ z) * L_max * C_logS *
        ((n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * Real.log ((n : ℝ) + 2)) := by
    have hlogS_nn : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg hS_ge1
    calc 33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ)
        ≤ 33 * ((C_param * 2 ^ z) * (n : ℝ) ^ ((z : ℝ) / (k : ℝ))) * L_max *
            (C_logS * Real.log ((n : ℝ) + 2)) := by gcongr
      _ = 33 * (C_param * 2 ^ z) * L_max * C_logS *
            ((n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * Real.log ((n : ℝ) + 2)) := by ring
  have ht2 : 3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1) ≤
      3 * (C_param * 2 ^ z) * L_max ^ 2 * Real.log ((p : ℝ) + 1) *
        ((n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * Real.log ((n : ℝ) + 2)) := by
    calc 3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)
        ≤ 3 * ((C_param * 2 ^ z) * (n : ℝ) ^ ((z : ℝ) / (k : ℝ))) * L_max ^ 2 *
            (Real.log ((p : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by gcongr
      _ = 3 * (C_param * 2 ^ z) * L_max ^ 2 * Real.log ((p : ℝ) + 1) *
            ((n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * Real.log ((n : ℝ) + 2)) := by ring
  rw [hD_cast]
  refine (max_le_add_of_nonneg zero_le_one (Nat.cast_nonneg _)).trans ?_
  dsimp [C_D]; linarith

private lemma log_toNat_le_of_ennreal_ofReal_exp {K : ℕ∞} {Y : ℝ} (hY : 0 ≤ Y)
    (hle : (K : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp Y)) :
    K < ⊤ ∧ Real.log (K.toNat : ℝ) ≤ Y := by
  have hlt : K < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop; subst htop
    simp at hle
  refine ⟨hlt, ?_⟩
  have hcast : (K : ℝ≥0∞) = ENNReal.ofReal (K.toNat : ℝ) := by
    conv_lhs => rw [← ENat.natCast_toNat hlt.ne]
    rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
  rw [hcast, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos Y).le] at hle
  rcases Nat.eq_zero_or_pos K.toNat with h0 | hpos
  · simp [h0, hY]
  · exact (Real.log_le_log (Nat.cast_pos.mpr hpos) hle).trans_eq (Real.log_exp Y)

private lemma coveringNumber_sieveBox_le {z p β k n : ℕ} (hz : 1 ≤ z) (hp : 2 ≤ p)
    (hβ : 1 ≤ β) (_hk : 1 ≤ k) {M C_D q c δ : ℝ} (hM : 0 ≤ M) (hC_D : 0 < C_D)
    (hq : 1 ≤ q) (hc : 0 < c) (hδ : 0 < δ) {a b : Fin z → ℝ} (hab : ∀ i, a i < b i)
    (hD_le : ∀ m : ℕ, 1 ≤ m →
      let N := sieveGridSize m k
      let S := NeuralNetwork.bsplineTaylorActiveCount p z β N
      let Φ₀ := NeuralNetwork.bsplineTaylorTemplate p z β N
      let D := max 1 ⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
        3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊
      (D : ℝ) ≤ C_D * (m : ℝ) ^ ((z : ℝ) / (k : ℝ)) * Real.log ((m : ℝ) + 2))
    (hzn : 1 ≤ n)
    {ℱ : Set (EuclideanSpace ℝ (Fin z) → ℝ)}
    (hℱ : ∀ f ∈ ℱ,
      (∃ g ∈ NeuralNetwork.maskedReluPowEuclidClass p z
          (NeuralNetwork.bsplineTaylorActiveCount p z β (sieveGridSize n k))
          (NeuralNetwork.bsplineTaylorTemplate p z β (sieveGridSize n k))
          (NeuralNetwork.bsplineTaylorTemplate_inDim p z β (sieveGridSize n k))
          (NeuralNetwork.bsplineTaylorTemplate_outDim p z β (sieveGridSize n k))
          (NeuralNetwork.bsplineTaylorSlot p z β (sieveGridSize n k)),
        ∀ x ∈ MeasureTheory.euclidBox a b, f x = g x) ∧
      MeasureTheory.MemSobolevBall β M (MeasureTheory.euclidBox a b) f ∧
      ContinuousOn f (MeasureTheory.euclidBox a b)) :
    let μ := volume.restrict (MeasureTheory.euclidBox a b)
    let A := (2 * max M 1 * Real.sqrt (μ.real Set.univ)) / c + 1
    0 < A ∧
      (Metric.coveringNumber (Real.toNNReal (c * δ ^ q)) (NeuralNetwork.toLpSet μ ℱ) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (38 * C_D * q *
          ((n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ 3) *
          Real.log ((max A 1) / δ + 2))) := by
  intro μ A
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨hA, ?_⟩
  have hN1 : 1 ≤ sieveGridSize n k := one_le_sieveGridSize n k
  have hcov := coveringNumber_toLpSet_box_le_of_maskedReluPow hz hp hβ hN1 hM hab hℱ
    (mul_pos hc (Real.rpow_pos_of_pos hδ q))
  refine hcov.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  set N := sieveGridSize n k
  set S := NeuralNetwork.bsplineTaylorActiveCount p z β N
  set Φ₀ := NeuralNetwork.bsplineTaylorTemplate p z β N
  set D := max 1 ⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
    3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊
  have hlog_n1 : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two hzn
  have hlog_pow3 : Real.log ((n : ℝ) + 2) ≤ (Real.log ((n : ℝ) + 2)) ^ 3 := by
    calc Real.log ((n : ℝ) + 2) = Real.log ((n : ℝ) + 2) * 1 := (mul_one _).symm
      _ ≤ Real.log ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hlog_n1) (by linarith)
      _ = (Real.log ((n : ℝ) + 2)) ^ 3 := by ring
  have hD_bound : (D : ℝ) ≤ C_D * (n : ℝ) ^ ((z : ℝ) / (k : ℝ)) *
      (Real.log ((n : ℝ) + 2)) ^ 3 :=
    (hD_le n hzn).trans (mul_le_mul_of_nonneg_left hlog_pow3 (by positivity))
  have hlog_arg : Real.log ((2 * max M 1 * Real.sqrt (μ.real Set.univ)) / (c * δ ^ q) + 2) ≤
      q * Real.log ((max A 1) / δ + 2) := by
    refine (Real.log_le_log (by positivity) ?_).trans
      (log_rpow_denom_add_two_le hA hq hδ)
    have hdiv : (2 * max M 1 * Real.sqrt (μ.real Set.univ)) / (c * δ ^ q) ≤ A / δ ^ q := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (by dsimp [A]; linarith) (Real.rpow_nonneg hδ.le q)
    linarith
  have hlog_arg_nn :
      0 ≤ Real.log ((2 * max M 1 * Real.sqrt (μ.real Set.univ)) / (c * δ ^ q) + 2) :=
    Real.log_nonneg (by
      linarith [show 0 ≤ (2 * max M 1 * Real.sqrt (μ.real Set.univ)) / (c * δ ^ q) by positivity])
  have hq_nn : 0 ≤ q := zero_le_one.trans hq
  calc 38 * (D : ℝ) * Real.log ((2 * max M 1 * Real.sqrt (μ.real Set.univ)) / (c * δ ^ q) + 2)
      ≤ 38 * (C_D * (n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ 3) *
          (q * Real.log ((max A 1) / δ + 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD_bound (by norm_num)) hlog_arg
          hlog_arg_nn (by positivity)
    _ = 38 * C_D * q * ((n : ℝ) ^ ((z : ℝ) / (k : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ 3) *
          Real.log ((max A 1) / δ + 2) := by ring

/-- **Step 3 (PF scheme)**: logarithmic uniform `δ`-bracketing entropy bound on the PF
neural sieve log-likelihood class (`N = sieveGridSize n (β + d)`). -/
theorem pf_log_uniformBracketingNumber_le {d β p : ℕ} (hd : 1 ≤ d) (hβ : 1 ≤ β) (hp : 2 ≤ p)
    {τ B M_h M_m : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ} (hG : CondG F B)
    (hτ : 0 < τ) (hMh : 0 ≤ M_h) (hMm : 0 ≤ M_m) (hB : τ * Real.exp (M_h + M_m) ≤ B) :
    ∃ C_V C_ent : ℝ, 1 ≤ C_V ∧ 0 < C_ent ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n) (δ : ℝ), 0 < δ →
        let N := sieveGridSize n (β + d)
        let ℱ_n := (fun φ : (ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ ↦
            pfLogLik F φ.1 φ.2.1 φ.2.2) '' pfSieveSpace p d β N τ M_h M_m Θ
        ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ ℱ_n < ⊤ ∧
        Real.log ((ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ ℱ_n).toNat : ℝ) ≤
          pfBracketingEntropyDim C_V d β n * Real.log (C_ent / δ + 2) := by
  have hβ_pos : 0 < (β : ℝ) := Nat.cast_pos.mpr hβ
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let s_h : ℝ := (2 * (β : ℝ)) / (2 * (β : ℝ) + 1)
  let s_m : ℝ := (2 * (β : ℝ)) / (2 * (β : ℝ) + (d : ℝ))
  let q_h : ℝ := 1 / s_h
  let q_m : ℝ := 1 / s_m
  have hq_h : 1 ≤ q_h := by
    dsimp [q_h, s_h]; rw [one_div, inv_div, one_le_div (by positivity)]; linarith
  have hq_m : 1 ≤ q_m := by
    dsimp [q_m, s_m]; rw [one_div, inv_div, one_le_div (by positivity)]; linarith
  obtain ⟨C_θ, c_h, c_m, hC_θ, hc_h, hc_m, hcap⟩ :=
    pf_uniformBracketingNumber_le_capacity hG hτ hβ hp hMh hMm hB
  obtain ⟨C_Dh, hC_Dh, hDh_le⟩ :=
    pseudoDim_bsplineTaylor_le p 1 β (β + d) hp le_rfl hβ (by omega)
  obtain ⟨C_Dm, hC_Dm, hDm_le⟩ :=
    pseudoDim_bsplineTaylor_le p d β (β + d) hp hd hβ (by omega)
  let μ_h : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (MeasureTheory.euclidBox (fun _ : Fin 1 ↦ 0) (fun _ ↦ τ))
  let μ_m : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (MeasureTheory.euclidBox (fun _ : Fin d ↦ -1) (fun _ ↦ 1))
  let A_h : ℝ := (2 * max M_h 1 * Real.sqrt (μ_h.real Set.univ)) / c_h + 1
  let A_m : ℝ := (2 * max M_m 1 * Real.sqrt (μ_m.real Set.univ)) / c_m + 1
  let C_ent : ℝ := max C_θ (max (max A_h 1) (max A_m 1))
  have hC_ent : 0 < C_ent := lt_of_lt_of_le hC_θ (le_max_left _ _)
  let C_V : ℝ := 1 + 38 * C_Dh * q_h + 38 * C_Dm * q_m
  have hC_V : 1 ≤ C_V := by
    dsimp [C_V]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤
      38) hC_Dh.le) (zero_le_one.trans hq_h),
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 38) hC_Dm.le) (zero_le_one.trans hq_m)]
  refine ⟨C_V, C_ent, hC_V, hC_ent, fun n hn δ hδ ↦ ?_⟩
  intro N ℱ_n
  have hℱ_img : ℱ_n = {f | ∃ h ∈ pfTimeSieve p d β N τ M_h,
      ∃ m ∈ pfCovSieve p d β N M_m, ∃ θ ∈ Θ, f = pfLogLik F h m θ} := by
    ext f
    constructor
    · rintro ⟨φ, hφ, rfl⟩; rw [pfSieveSpace_def] at hφ
      exact ⟨φ.1, hφ.1, φ.2.1, hφ.2.1, φ.2.2, hφ.2.2, rfl⟩
    · rintro ⟨h, hh, m, hm, θ, hθ, rfl⟩
      exact ⟨(h, m, θ), by rw [pfSieveSpace_def]; exact ⟨hh, hm, hθ⟩, rfl⟩
  have hbox_h := coveringNumber_sieveBox_le le_rfl hp hβ (by omega) hMh hC_Dh hq_h hc_h hδ
    (fun _ : Fin 1 ↦ hτ) hDh_le hn (ℱ := timeLift '' pfTimeSieve p d β N τ M_h) ?_
  · have hbox_m := coveringNumber_sieveBox_le hd hp hβ (by omega) hMm hC_Dm hq_m hc_m hδ
      (fun _ : Fin d ↦ (by norm_num : (-1 : ℝ) < 1)) hDm_le hn (ℱ := pfCovSieve p d β N M_m) ?_
    · have hlog_ent_nn : 0 ≤ Real.log (C_ent / δ + 2) :=
        Real.log_nonneg (by linarith [show 0 ≤ C_ent / δ by positivity])
      have hC_θ_le : C_θ ≤ C_ent := le_max_left _ _
      have hAh_le : max A_h 1 ≤ C_ent := (le_max_left _ _).trans (le_max_right _ _)
      have hAm_le : max A_m 1 ≤ C_ent := (le_max_right _ _).trans (le_max_right _ _)
      have hlog_θ : Real.log (C_θ / δ + 1) ≤ Real.log (C_ent / δ + 2) :=
        Real.log_le_log (by positivity) (by linarith [div_le_div_of_nonneg_right hC_θ_le hδ.le])
      have hlog_Ah : Real.log ((max A_h 1) / δ + 2) ≤ Real.log (C_ent / δ + 2) :=
        Real.log_le_log (by positivity) (by linarith [div_le_div_of_nonneg_right hAh_le hδ.le])
      have hlog_Am : Real.log ((max A_m 1) / δ + 2) ≤ Real.log (C_ent / δ + 2) :=
        Real.log_le_log (by positivity) (by linarith [div_le_div_of_nonneg_right hAm_le hδ.le])
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hnrpow_mono : (n : ℝ) ^ ((1 : ℝ) / ((β + d : ℕ) : ℝ)) ≤
          (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1
          (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity))
      have hlog_n1 : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two hn
      have hnr_log3 : 1 ≤ (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) *
          (Real.log ((n : ℝ) + 2)) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1 (by positivity)) (one_le_pow₀ hlog_n1)
      have hpow3_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ 3 := pow_nonneg (by linarith) 3
      have ht1 : 38 * C_Dh * q_h * ((n : ℝ) ^ ((1 : ℝ) / ((β + d : ℕ) : ℝ)) *
            (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log ((max A_h 1) / δ + 2) ≤
          38 * C_Dh * q_h * ((n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) *
            (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log (C_ent / δ + 2) := by
        have hqh_nn : 0 ≤ q_h := zero_le_one.trans hq_h
        have h1 : (n : ℝ) ^ ((1 : ℝ) / ((β + d : ℕ) : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ 3 ≤
            (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ 3 :=
          mul_le_mul_of_nonneg_right hnrpow_mono hpow3_nn
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hlog_Ah
          (Real.log_nonneg (by linarith [show 0 ≤ (max A_h 1) / δ by positivity])) (by positivity)
      have ht2 : 38 * C_Dm * q_m * ((n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) *
            (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log ((max A_m 1) / δ + 2) ≤
          38 * C_Dm * q_m * ((n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) *
            (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log (C_ent / δ + 2) := by
        have hqm_nn : 0 ≤ q_m := zero_le_one.trans hq_m
        exact mul_le_mul_of_nonneg_left hlog_Am (by positivity)
      have ht0 : Real.log (C_θ / δ + 1) ≤
          1 * ((n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) *
            (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log (C_ent / δ + 2) := by
        rw [one_mul]; exact hlog_θ.trans (le_mul_of_one_le_left hlog_ent_nn hnr_log3)
      have hY_le : Real.log (C_θ / δ + 1) +
          38 * C_Dh * q_h * ((n : ℝ) ^ (((1 : ℕ) : ℝ) / ((β + d : ℕ) : ℝ)) *
            (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log ((max A_h 1) / δ + 2) +
          38 * C_Dm * q_m * ((n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) *
            (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log ((max A_m 1) / δ + 2) ≤
          pfBracketingEntropyDim C_V d β n * Real.log (C_ent / δ + 2) := by
        rw [pfBracketingEntropyDim_def, Nat.cast_one]; dsimp [C_V]; linarith
      have hθ_exp : ENNReal.ofReal (C_θ / δ + 1) ≤
          ENNReal.ofReal (Real.exp (Real.log (C_θ / δ + 1))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_log (by positivity)).symm.le
      have hcap_inst := hcap N δ hδ
      have hsh_eq : 1 / ((2 * (β : ℝ)) / (2 * (β : ℝ) + 1)) = q_h := rfl
      have hsm_eq : 1 / ((2 * (β : ℝ)) / (2 * (β : ℝ) + (d : ℝ))) = q_m := rfl
      rw [hsh_eq, hsm_eq] at hcap_inst
      have htot : (ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ ℱ_n : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (pfBracketingEntropyDim C_V d β n *
            Real.log (C_ent / δ + 2))) := by
        rw [hℱ_img]
        rw [timeInterval_def τ, unitCovariateBox_def d] at hcap_inst
        refine hcap_inst.trans ((mul_le_mul' (mul_le_mul' hθ_exp hbox_h.2) hbox_m.2).trans ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hY_le)
      exact log_toNat_le_of_ennreal_ofReal_exp
        (mul_nonneg ((zero_le_one).trans (one_le_pfBracketingEntropyDim hC_V d β hn))
          hlog_ent_nn) htot
    · intro m hm
      obtain ⟨hmc, hmso, _⟩ := pfCovSieve_props hp hm
      rw [pfCovSieve_def] at hm
      exact ⟨⟨m, hm.1, fun _ _ ↦ rfl⟩, unitCovariateBox_def d ▸ hmso,
        unitCovariateBox_def d ▸ hmc.continuousOn⟩
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨hhc, hhsob, _⟩ := pfTimeSieve_props hτ hp hh
    rw [pfTimeSieve_def] at hh
    obtain ⟨g, hg_mem, heq, _⟩ := hh
    refine ⟨⟨g, hg_mem, fun x hx ↦ ?_⟩, timeInterval_def τ ▸ hhsob,
      timeInterval_def τ ▸ continuousOn_timeLift_iff.mpr hhc⟩
    have hx0 : x.ofLp 0 ∈ Set.Icc 0 τ := MeasureTheory.mem_euclidBox_finOne.mp hx
    have hx_eq : WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp 0) = x := by
      apply PiLp.ext; intro i; fin_cases i; rfl
    rw [timeLift_apply, heq _ hx0, hx_eq]

/-- **Step 3 (FN scheme)**: logarithmic uniform `δ`-bracketing entropy bound on the FN
neural sieve log-likelihood class (`N = sieveGridSize n (β + d + 1)`). -/
theorem fn_log_uniformBracketingNumber_le (d : ℕ) {β p : ℕ} (hβ : 1 ≤ β) (hp : 2 ≤ p)
    {τ B M_ν : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ} (hG : CondG F B)
    (hτ : 0 < τ) (hMν : 0 ≤ M_ν) (hB : τ * Real.exp M_ν ≤ B) :
    ∃ C_V C_ent : ℝ, 1 ≤ C_V ∧ 0 < C_ent ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n) (δ : ℝ), 0 < δ →
        let N := sieveGridSize n (β + d + 1)
        let 𝒢_n := (fun ψ : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ ↦
            fnLogLik F ψ.1 ψ.2) '' fnSieveSpace p d β N τ M_ν Θ
        ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ 𝒢_n < ⊤ ∧
        Real.log ((ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ 𝒢_n).toNat : ℝ) ≤
          fnBracketingEntropyDim C_V d β n * Real.log (C_ent / δ + 2) := by
  have hβ_pos : 0 < (β : ℝ) := Nat.cast_pos.mpr hβ
  let s_ν : ℝ := (2 * (β : ℝ)) / (2 * (β : ℝ) + ((d + 1 : ℕ) : ℝ))
  let q_ν : ℝ := 1 / s_ν
  have hq_ν : 1 ≤ q_ν := by
    dsimp [q_ν, s_ν]; rw [one_div, inv_div, one_le_div (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (d + 1)]
  obtain ⟨C_θ, c_ν, hC_θ, hc_ν, hcap⟩ :=
    fn_uniformBracketingNumber_le_capacity hG hτ hβ hp hMν hB
  obtain ⟨C_Dν, hC_Dν, hDν_le⟩ :=
    pseudoDim_bsplineTaylor_le p (d + 1) β (β + d + 1) hp (Nat.succ_pos d) hβ (by omega)
  let hab : Fin (d + 1) → ℝ := Fin.cons 0 (fun _ : Fin d ↦ -1)
  let hba : Fin (d + 1) → ℝ := Fin.cons τ (fun _ : Fin d ↦ 1)
  have hab_lt : ∀ i : Fin (d + 1), hab i < hba i := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa [hab, hba] using hτ
    · simp [hab, hba]
  let μ_ν : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
    volume.restrict (MeasureTheory.euclidBox hab hba)
  let A_ν : ℝ := (2 * max M_ν 1 * Real.sqrt (μ_ν.real Set.univ)) / c_ν + 1
  let C_ent : ℝ := max C_θ (max A_ν 1)
  have hC_ent : 0 < C_ent := lt_of_lt_of_le hC_θ (le_max_left _ _)
  let C_V : ℝ := 1 + 38 * C_Dν * q_ν
  have hC_V : 1 ≤ C_V := by
    dsimp [C_V]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤
      38) hC_Dν.le) (zero_le_one.trans hq_ν)]
  refine ⟨C_V, C_ent, hC_V, hC_ent, fun n hn δ hδ ↦ ?_⟩
  intro N 𝒢_n
  have h𝒢_img : 𝒢_n = {f | ∃ ν ∈ fnSieve p d β N τ M_ν, ∃ θ ∈ Θ, f = fnLogLik F ν θ} := by
    ext f
    constructor
    · rintro ⟨ψ, hψ, rfl⟩; rw [fnSieveSpace_def] at hψ
      exact ⟨ψ.1, hψ.1, ψ.2, hψ.2, rfl⟩
    · rintro ⟨ν, hν, θ, hθ, rfl⟩
      exact ⟨(ν, θ), by rw [fnSieveSpace_def]; exact ⟨hν, hθ⟩, rfl⟩
  have hbox_ν := coveringNumber_sieveBox_le (Nat.succ_pos d) hp hβ (by omega) hMν hC_Dν
    hq_ν hc_ν hδ hab_lt hDν_le hn (ℱ := jointLift '' fnSieve p d β N τ M_ν) ?_
  · have hlog_ent_nn : 0 ≤ Real.log (C_ent / δ + 2) :=
      Real.log_nonneg (by linarith [show 0 ≤ C_ent / δ by positivity])
    have hlog_θ : Real.log (C_θ / δ + 1) ≤ Real.log (C_ent / δ + 2) :=
      Real.log_le_log (by positivity)
        (by linarith [div_le_div_of_nonneg_right (le_max_left C_θ (max A_ν 1)) hδ.le])
    have hlog_Aν : Real.log ((max A_ν 1) / δ + 2) ≤ Real.log (C_ent / δ + 2) :=
      Real.log_le_log (by positivity)
        (by linarith [div_le_div_of_nonneg_right (le_max_right C_θ (max A_ν 1)) hδ.le])
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hnr_log3 : 1 ≤ (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + d + 1 : ℕ) : ℝ)) *
        (Real.log ((n : ℝ) + 2)) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1 (by positivity))
        (one_le_pow₀ (one_le_log_add_two hn))
    have ht1 : 38 * C_Dν * q_ν * ((n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + d + 1 : ℕ) : ℝ)) *
          (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log ((max A_ν 1) / δ + 2) ≤
        38 * C_Dν * q_ν * ((n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + d + 1 : ℕ) : ℝ)) *
          (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log (C_ent / δ + 2) := by
      have hqν_nn : 0 ≤ q_ν := zero_le_one.trans hq_ν
      exact mul_le_mul_of_nonneg_left hlog_Aν (by positivity)
    have ht0 : Real.log (C_θ / δ + 1) ≤
        1 * ((n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + d + 1 : ℕ) : ℝ)) *
          (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log (C_ent / δ + 2) := by
      rw [one_mul]; exact hlog_θ.trans (le_mul_of_one_le_left hlog_ent_nn hnr_log3)
    have hY_le : Real.log (C_θ / δ + 1) +
        38 * C_Dν * q_ν * ((n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + d + 1 : ℕ) : ℝ)) *
          (Real.log ((n : ℝ) + 2)) ^ 3) * Real.log ((max A_ν 1) / δ + 2) ≤
        fnBracketingEntropyDim C_V d β n * Real.log (C_ent / δ + 2) := by
      rw [fnBracketingEntropyDim_def]; dsimp [C_V]; linarith
    have hθ_exp : ENNReal.ofReal (C_θ / δ + 1) ≤
        ENNReal.ofReal (Real.exp (Real.log (C_θ / δ + 1))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_log (by positivity)).symm.le
    have hcap_inst := hcap N δ hδ
    have hsν_eq : 1 / ((2 * (β : ℝ)) / (2 * (β : ℝ) + ((d + 1 : ℕ) : ℝ))) = q_ν := rfl
    rw [hsν_eq] at hcap_inst
    have htot : (ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ 𝒢_n : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (fnBracketingEntropyDim C_V d β n *
          Real.log (C_ent / δ + 2))) := by
      rw [h𝒢_img]
      rw [jointBoxEuclid_def d τ] at hcap_inst
      refine hcap_inst.trans ((mul_le_mul' hθ_exp hbox_ν.2).trans ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hY_le)
    exact log_toNat_le_of_ennreal_ofReal_exp
      (mul_nonneg ((zero_le_one).trans (one_le_fnBracketingEntropyDim hC_V d β hn))
        hlog_ent_nn) htot
  · rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨hνc, hνsob, _⟩ := fnSieve_props hτ hp hν
    rw [fnSieve_def] at hν
    obtain ⟨g, hg_mem, heq, _⟩ := hν
    refine ⟨⟨g, hg_mem, fun y hy ↦ ?_⟩, jointBoxEuclid_def d τ ▸ hνsob,
      jointBoxEuclid_def d τ ▸ continuousOn_jointLift_iff.mpr hνc⟩
    have hq : (jointEquiv d).symm y ∈ jointBox d τ :=
      jointEquiv_symm_mem_jointBox_iff.mpr (jointBoxEuclid_def d τ ▸ hy)
    rw [jointLift_apply, heq _ hq, Equiv.apply_symm_apply]

/-- Shifted Step 3 entropy bound for `ℱ̃_n = {l(·; h, m, θ) - l(·; π_n h₀, π_n m₀, π_n θ₀)}`
(`appendix_final.tex:233-246`). -/
theorem pf_log_uniformBracketingNumber_sub_le {d β p : ℕ} (hd : 1 ≤ d) (hβ : 1 ≤ β) (hp : 2 ≤ p)
    {τ B M_h M_m : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ} (hG : CondG F B)
    (hτ : 0 < τ) (hMh : 0 ≤ M_h) (hMm : 0 ≤ M_m) (hB : τ * Real.exp (M_h + M_m) ≤ B) :
    ∃ C_V C_ent : ℝ, 1 ≤ C_V ∧ 0 < C_ent ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n) (h_π : ℝ → ℝ) (m_π : EuclideanSpace ℝ (Fin d) → ℝ)
        (θ_π : ℝ) (δ : ℝ), 0 < δ →
        let N := sieveGridSize n (β + d)
        let ℱ_sub := (fun φ : (ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ ↦
            fun obs ↦ pfLogLik F φ.1 φ.2.1 φ.2.2 obs - pfLogLik F h_π m_π θ_π obs) ''
          pfSieveSpace p d β N τ M_h M_m Θ
        ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ ℱ_sub < ⊤ ∧
        Real.log ((ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ ℱ_sub).toNat : ℝ) ≤
          pfBracketingEntropyDim C_V d β n * Real.log (C_ent / δ + 2) := by
  obtain ⟨C_V, C_ent, hC_V, hC_ent, hmain⟩ :=
    pf_log_uniformBracketingNumber_le hd hβ hp hG hτ hMh hMm hB
  refine ⟨C_V, C_ent, hC_V, hC_ent, fun n hn h_π m_π θ_π δ hδ ↦ ?_⟩
  intro N ℱ_sub
  have heq : ℱ_sub = (fun f obs ↦ f obs - pfLogLik F h_π m_π θ_π obs) ''
      ((fun φ : (ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ ↦
        pfLogLik F φ.1 φ.2.1 φ.2.2) '' pfSieveSpace p d β N τ M_h M_m Θ) := by
    ext g; simp [ℱ_sub]
  rw [heq, ProbabilityTheory.uniformBracketingNumber_image_sub]
  exact hmain n hn δ hδ

/-- Shifted Step 3 entropy bound for `𝒢̃_n = {l(·; ν, θ) - l(·; π_n ν₀, π_n θ₀)}`
(`appendix_final.tex:314-323`). -/
theorem fn_log_uniformBracketingNumber_sub_le (d : ℕ) {β p : ℕ} (hβ : 1 ≤ β) (hp : 2 ≤ p)
    {τ B M_ν : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ} (hG : CondG F B)
    (hτ : 0 < τ) (hMν : 0 ≤ M_ν) (hB : τ * Real.exp M_ν ≤ B) :
    ∃ C_V C_ent : ℝ, 1 ≤ C_V ∧ 0 < C_ent ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n) (ν_π : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
        (θ_π : ℝ) (δ : ℝ), 0 < δ →
        let N := sieveGridSize n (β + d + 1)
        let 𝒢_sub := (fun ψ : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ ↦
            fun obs ↦ fnLogLik F ψ.1 ψ.2 obs - fnLogLik F ν_π θ_π obs) ''
          fnSieveSpace p d β N τ M_ν Θ
        ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ 𝒢_sub < ⊤ ∧
        Real.log ((ProbabilityTheory.uniformBracketingNumber (obsSupport d τ) δ 𝒢_sub).toNat : ℝ) ≤
          fnBracketingEntropyDim C_V d β n * Real.log (C_ent / δ + 2) := by
  obtain ⟨C_V, C_ent, hC_V, hC_ent, hmain⟩ :=
    fn_log_uniformBracketingNumber_le d hβ hp hG hτ hMν hB
  refine ⟨C_V, C_ent, hC_V, hC_ent, fun n hn ν_π θ_π δ hδ ↦ ?_⟩
  intro N 𝒢_sub
  have heq : 𝒢_sub = (fun f obs ↦ f obs - fnLogLik F ν_π θ_π obs) ''
      ((fun ψ : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ ↦
        fnLogLik F ψ.1 ψ.2) '' fnSieveSpace p d β N τ M_ν Θ) := by
    ext g; simp [𝒢_sub]
  rw [heq, ProbabilityTheory.uniformBracketingNumber_image_sub]
  exact hmain n hn δ hδ

end StepThreeEntropy

end Papers.arxiv_2303_10358

end
