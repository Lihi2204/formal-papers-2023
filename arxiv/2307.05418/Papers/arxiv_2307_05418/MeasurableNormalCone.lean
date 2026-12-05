module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Basic
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

/-!
# Measurability of Normal Cones and Inductive Orthonormal Frames

This module formalizes Appendix A.1 (part 2) of Domínguez Corella and Wachsmuth (2024),
establishing the Effros measurability of the normal-cone correspondence
$x \mapsto N_{F(x)}(f(x))$ and the inductive construction of a measurable orthonormal frame in the
normal cones to sliced fibers $F(x) \cap H_i(x)$ at $0 \in \mathrm{ext}\,F(x)$.

## Main declarations

* `measurableSet_mem_of_isEffrosMeasurable`: measurability of $\{x \mid f(x) \in F(x)\}$ via
  Castaing representations.
* `isEffrosMeasurable_convexNormalCone`, `isEffrosMeasurable_convexNormalCone_of_isCompact`:
  Effros measurability of $x \mapsto N_{F(x)}(f(x))$ (Lemma `measissues`).
* `span_eq_top_of_orthonormal`, `orthonormalBasis_of_orthonormal`,
  `norm_le_sum_abs_inner_of_orthonormal`: orthonormal basis extraction and coordinate $\ell^1$
  norm bound in $\mathbb{R}^m$.
* `exists_measurable_orthonormalFrame_convexNormalCone`,
  `exists_measurable_orthonormalFrame_convexNormalCone_ae`: everywhere and $\mu$-a.e. inductive
  measurable orthonormal frames in normal cones at $0 \in \mathrm{ext}\,F(x)$ (Lemma `norconlem`).

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`):
  - Lemma `\label{measissues}` (L1168–1188): `measurableSet_mem_of_isEffrosMeasurable`,
    `isEffrosMeasurable_convexNormalCone`, `isEffrosMeasurable_convexNormalCone_of_isCompact`.
  - Lemma `\label{norconlem}` (L1194–1218): `exists_measurable_orthonormalFrame_convexNormalCone`,
    `exists_measurable_orthonormalFrame_convexNormalCone_ae`, `orthonormalBasis_of_orthonormal`,
    `norm_le_sum_abs_inner_of_orthonormal`.

## Formalization notes

None; see `README.md#formalization-notes`. In Lemma `measissues`, the measurable-space
hypothesis `f(x) \in F(x)` a.e. has no ambient measure `μ`, and Effros measurability of
`x ↦ VariationalAnalysis.convexNormalCone (F x) (f x)` holds unconditionally because
`{x | f x ∈ F x}` is measurable and the normal cone is `∅` outside it.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2307_05418

section EffrosHelpers

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private lemma isEffrosMeasurable_of_measurableSet_preimage_closedBall
    {Φ : X → Set (EuclideanSpace ℝ (Fin m))}
    (hΦ : ∀ (c : EuclideanSpace ℝ (Fin m)) (r : ℝ), 0 < r →
      MeasurableSet (SetValuedMap.preimage Φ (Metric.closedBall c r))) :
    IsEffrosMeasurable Φ := by
  intro U hU
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin m))
  let B : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin m)) :=
    fun p ↦ Metric.closedBall (c p.1) (1 / ((p.2 : ℝ) + 1))
  let I : Set (ℕ × ℕ) := {p : ℕ × ℕ | B p ⊆ U}
  have hU_eq : U = ⋃ p ∈ I, B p := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun _ hp ↦ hp)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 3)
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hc y) (1 / ((k : ℝ) + 1)) (by positivity)
    refine mem_biUnion (x := (n, k)) (fun z hz ↦ hball ?_) ?_
    · rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz
      calc dist z y ≤ dist z (c n) + dist (c n) y := dist_triangle _ _ _
        _ = dist z (c n) + dist y (c n) := by rw [dist_comm (c n) y]
        _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add hz hn.le
        _ < ε / 3 + ε / 3 := add_lt_add hk hk
        _ < ε := by linarith
    · dsimp only [B]; rw [Metric.mem_closedBall]; exact hn.le
  have hpre : SetValuedMap.preimage Φ U = ⋃ p ∈ I, SetValuedMap.preimage Φ (B p) := by
    ext x; simp only [SetValuedMap.mem_preimage_iff, mem_iUnion]; constructor
    · rintro ⟨y, hyΦ, hyU⟩
      have hyU' : y ∈ ⋃ p ∈ I, B p := hU_eq ▸ hyU
      simp only [mem_iUnion] at hyU'; obtain ⟨p, hp, hyB⟩ := hyU'; exact ⟨p, hp, y, hyΦ, hyB⟩
    · rintro ⟨p, hp, y, hyΦ, hyB⟩; exact ⟨y, hyΦ, hU_eq ▸ mem_biUnion hp hyB⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable I) fun p _ ↦
    hΦ (c p.1) (1 / ((p.2 : ℝ) + 1)) (by positivity)

private lemma measurableSet_nonempty_inter_iInter_le_of_isCompact
    (C : Set (EuclideanSpace ℝ (Fin m))) (hC : IsCompact C)
    (φ : ℕ → X → EuclideanSpace ℝ (Fin m) → ℝ)
    (hφ_meas : ∀ k q, Measurable (fun x ↦ φ k x q))
    (hφ_cont : ∀ k x, Continuous (φ k x)) :
    MeasurableSet {x : X | (C ∩ {ξ | ∀ k : ℕ, φ k x ξ ≤ 0}).Nonempty} := by
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense C
  let D : Set (EuclideanSpace ℝ (Fin m)) := Subtype.val '' D₀
  have hD_sub : D ⊆ C := Subtype.coe_image_subset C D₀
  have hD_count : D.Countable := hD₀_count.image Subtype.val
  have hD_dense : C ⊆ closure D := fun ξ hξ ↦
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨ξ, hξ⟩, hD₀_dense ⟨ξ, hξ⟩, rfl⟩
  have h_eq : {x : X | (C ∩ {ξ | ∀ k : ℕ, φ k x ξ ≤ 0}).Nonempty} =
      ⋂ n : ℕ, ⋂ j : ℕ, ⋃ q ∈ D, ⋂ k ≤ n, {x : X | φ k x q < 1 / ((j : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Set.Nonempty, mem_inter_iff]
    constructor
    · rintro ⟨ξ, hξC, hξφ⟩ n j
      let S : Set (EuclideanSpace ℝ (Fin m)) := ⋂ k ≤ n, {q | φ k x q < 1 / ((j : ℝ) + 1)}
      have hS_open : IsOpen S := by
        have hS_fin : S = ⋂ k ∈ Finset.range (n + 1), {q | φ k x q < 1 / ((j : ℝ) + 1)} := by
          ext q; simp [S]
        rw [hS_fin]
        exact isOpen_biInter_finset fun k _ ↦ isOpen_lt (hφ_cont k x) continuous_const
      have hξS : ξ ∈ S := by
        simp only [S, mem_iInter, mem_ofPred_eq]; intro k _
        exact lt_of_le_of_lt (hξφ k) (by positivity)
      obtain ⟨q, hqD, hqS⟩ := (closure_inter_open_nonempty_iff hS_open).mp ⟨ξ, hD_dense hξC, hξS⟩
      simp only [S, mem_iInter, mem_ofPred_eq] at hqS; exact ⟨q, hqD, hqS⟩
    · intro h
      let A : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun n ↦ C ∩ ⋂ k ≤ n, {ξ | φ k x ξ ≤ 0}
      have hA_anti : ∀ n : ℕ, A (n + 1) ⊆ A n := fun n ξ ⟨hξC, hξφ⟩ ↦ by
        refine ⟨hξC, ?_⟩; simp only [mem_iInter, mem_ofPred_eq] at hξφ ⊢
        exact fun k hk ↦ hξφ k (Nat.le_succ_of_le hk)
      have hA_ne : ∀ n : ℕ, (A n).Nonempty := fun n ↦ by
        choose q hqD hq_lt using fun j : ℕ ↦ h n j
        obtain ⟨ξ, hξC, ψ, hψ_mono, hψ_lim⟩ := hC.tendsto_subseq fun j ↦ hD_sub (hqD j)
        refine ⟨ξ, hξC, ?_⟩; simp only [mem_iInter, mem_ofPred_eq]; intro k hk
        exact le_of_tendsto_of_tendsto'
          ((hφ_cont k x).continuousAt.tendsto.comp hψ_lim)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
          fun r ↦ (hq_lt (ψ r) k hk).le
      have hA_closed : ∀ n : ℕ, IsClosed (A n) := fun n ↦
        hC.isClosed.inter (isClosed_iInter fun k ↦
          isClosed_iInter fun _ ↦ isClosed_le (hφ_cont k x) continuous_const)
      obtain ⟨ξ, hξ_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        A hA_anti hA_ne (hC.of_isClosed_subset (hA_closed 0) inter_subset_left) hA_closed
      rw [mem_iInter] at hξ_inter
      refine ⟨ξ, (hξ_inter 0).1, fun k ↦ ?_⟩
      have hk := (hξ_inter k).2; simp only [mem_iInter, mem_ofPred_eq] at hk; exact hk k le_rfl
  rw [h_eq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.biUnion hD_count fun q _ ↦
      MeasurableSet.biInter (Set.to_countable {k : ℕ | k ≤ n}) fun k _ ↦ ?_
  exact (hφ_meas k q) measurableSet_Iio

private lemma measurable_infDist_castaing
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_ne : ∀ x, (F x).Nonempty) (hF_closed : ∀ x, IsClosed (F x))
    (hF_meas : IsEffrosMeasurable F) (q : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun x ↦ Metric.infDist q (F x)) := by
  let σ := castaingSeq hF_ne hF_closed hF_meas
  have h_eq : (fun x ↦ Metric.infDist q (F x)) =
      fun x ↦ ENNReal.toReal (⨅ k : ℕ, edist q (σ k x)) := by
    ext x
    change ENNReal.toReal (Metric.infEDist q (F x)) = _
    rw [← closure_range_castaingSeq_eq hF_ne hF_closed hF_meas x, Metric.infEDist_closure]
    congr 1
    refine le_antisymm
      (le_iInf fun k ↦ Metric.infEDist_le_edist_of_mem (Set.mem_range_self k))
      (le_iInf₂ fun y ⟨k, hk⟩ ↦ hk ▸ iInf_le (fun i ↦ edist q (σ i x)) k)
  rw [h_eq]
  exact (Measurable.iInf fun k ↦
    measurable_const.edist (measurable_castaingSeq hF_ne hF_closed hF_meas k)).ennreal_toReal

end EffrosHelpers

section MeasurableNormalCone

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Given an Effros-measurable nonempty closed-valued correspondence $F$ into $\mathbb{R}^m$ and
a measurable map $f : X \to \mathbb{R}^m$, the set $\{x \in X \mid f(x) \in F(x)\}$ is
measurable. -/
theorem measurableSet_mem_of_isEffrosMeasurable
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_ne : ∀ x, (F x).Nonempty) (hF_closed : ∀ x, IsClosed (F x))
    (hF_meas : IsEffrosMeasurable F)
    {f : X → EuclideanSpace ℝ (Fin m)} (hf : Measurable f) :
    MeasurableSet {x : X | f x ∈ F x} := by
  let σ := castaingSeq hF_ne hF_closed hF_meas
  have h_eq : {x : X | f x ∈ F x} =
      ⋂ n : ℕ, ⋃ k : ℕ, {x : X | dist (f x) (σ k x) < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [← closure_range_castaingSeq_eq hF_ne hF_closed hF_meas x, Metric.mem_closure_range_iff]
    refine ⟨fun h n ↦ h (1 / ((n : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h n
    exact ⟨k, hk.trans hn⟩
  rw [h_eq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
  exact (hf.dist (measurable_castaingSeq hF_ne hF_closed hF_meas k)) measurableSet_Iio

/-- The normal-cone correspondence $x \mapsto N_{F(x)}(f(x))$ is Effros measurable whenever $F$ is
Effros measurable with nonempty closed values and $f$ is measurable. No $f(x) \in F(x)$ hypothesis
is needed because $N_{F(x)}(f(x)) = \emptyset$ outside the measurable set
$\{x \mid f(x) \in F(x)\}$. -/
theorem isEffrosMeasurable_convexNormalCone
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_ne : ∀ x, (F x).Nonempty) (hF_closed : ∀ x, IsClosed (F x))
    (hF_meas : IsEffrosMeasurable F)
    {f : X → EuclideanSpace ℝ (Fin m)} (hf : Measurable f) :
    IsEffrosMeasurable (fun x ↦ VariationalAnalysis.convexNormalCone (F x) (f x)) := by
  let σ := castaingSeq hF_ne hF_closed hF_meas
  let K : X → Set (EuclideanSpace ℝ (Fin m)) :=
    fun x ↦ {ξ | ∀ k : ℕ, ⟪ξ, σ k x - f x⟫_ℝ ≤ 0}
  have hK_eq : ∀ x, f x ∈ F x → VariationalAnalysis.convexNormalCone (F x) (f x) = K x := by
    intro x hx
    rw [VariationalAnalysis.convexNormalCone_of_mem hx]
    ext ξ; simp only [K, mem_ofPred_eq]; constructor
    · exact fun h k ↦ h (σ k x) (castaingSeq_mem hF_ne hF_closed hF_meas k x)
    · intro h v hv
      rw [← closure_range_castaingSeq_eq hF_ne hF_closed hF_meas x] at hv
      have h_closed : IsClosed {w : EuclideanSpace ℝ (Fin m) | ⟪ξ, w - f x⟫_ℝ ≤ 0} :=
        isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
      exact h_closed.closure_subset_iff.mpr (by rintro _ ⟨k, rfl⟩; exact h k) hv
  have hK_meas : IsEffrosMeasurable K := by
    refine isEffrosMeasurable_of_measurableSet_preimage_closedBall fun c r _ ↦ ?_
    have hpre : SetValuedMap.preimage K (Metric.closedBall c r) =
        {x : X | (Metric.closedBall c r ∩ {ξ | ∀ k : ℕ, ⟪ξ, σ k x - f x⟫_ℝ ≤ 0}).Nonempty} := by
      ext x; simp only [SetValuedMap.mem_preimage_iff, mem_ofPred_eq, K]; rw [inter_comm]
    rw [hpre]
    refine measurableSet_nonempty_inter_iInter_le_of_isCompact (Metric.closedBall c r)
      (isCompact_closedBall c r) (fun k x ξ ↦ ⟪ξ, σ k x - f x⟫_ℝ) (fun k _ ↦ ?_) (fun _ _ ↦ ?_)
    · exact continuous_inner.measurable.comp
        (measurable_const.prodMk ((measurable_castaingSeq hF_ne hF_closed hF_meas k).sub hf))
    · exact continuous_id.inner continuous_const
  intro U hU
  have hpre : SetValuedMap.preimage (fun x ↦ VariationalAnalysis.convexNormalCone (F x) (f x)) U =
      {x : X | f x ∈ F x} ∩ SetValuedMap.preimage K U := by
    ext x; simp only [SetValuedMap.mem_preimage_iff, mem_inter_iff, mem_ofPred_eq]
    by_cases hx : f x ∈ F x
    · simp only [hx, true_and, hK_eq x hx]
    · simp [hx, VariationalAnalysis.convexNormalCone_of_notMem hx]
  rw [hpre]
  exact (measurableSet_mem_of_isEffrosMeasurable hF_ne hF_closed hF_meas hf).inter (hK_meas U hU)

/-- Compact-valued specialization of `isEffrosMeasurable_convexNormalCone`. -/
theorem isEffrosMeasurable_convexNormalCone_of_isCompact
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_ne : ∀ x, (F x).Nonempty) (hF_compact : ∀ x, IsCompact (F x))
    (hF_meas : IsEffrosMeasurable F)
    {f : X → EuclideanSpace ℝ (Fin m)} (hf : Measurable f) :
    IsEffrosMeasurable (fun x ↦ VariationalAnalysis.convexNormalCone (F x) (f x)) :=
  isEffrosMeasurable_convexNormalCone hF_ne (fun x ↦ (hF_compact x).isClosed) hF_meas hf

end MeasurableNormalCone

section OrthonormalFrames

/-- Any family of $m$ orthonormal vectors in $\mathbb{R}^m$ spans $\mathbb{R}^m$. -/
theorem span_eq_top_of_orthonormal {m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin m)}
    (hv : Orthonormal ℝ v) : Submodule.span ℝ (Set.range v) = ⊤ := by
  rcases m with _ | m
  · rw [eq_top_iff]; intro x _
    have hx : x = 0 := by ext i; exact Fin.elim0 i
    rw [hx]; exact Submodule.zero_mem _
  · exact hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)

/-- Promote a family of $m$ orthonormal vectors in $\mathbb{R}^m$ to an `OrthonormalBasis`. -/
noncomputable def orthonormalBasis_of_orthonormal {m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin m)}
    (hv : Orthonormal ℝ v) : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  OrthonormalBasis.mk hv (span_eq_top_of_orthonormal hv).ge

/-- Definitional unfolding of `orthonormalBasis_of_orthonormal`. -/
theorem orthonormalBasis_of_orthonormal_def {m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin m)}
    (hv : Orthonormal ℝ v) :
    orthonormalBasis_of_orthonormal hv =
      OrthonormalBasis.mk hv (span_eq_top_of_orthonormal hv).ge := by
  unfold orthonormalBasis_of_orthonormal
  rfl

/-- Evaluation of `orthonormalBasis_of_orthonormal` recovers the original orthonormal vectors. -/
@[simp]
theorem orthonormalBasis_of_orthonormal_apply {m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin m)}
    (hv : Orthonormal ℝ v) (i : Fin m) :
    orthonormalBasis_of_orthonormal hv i = v i := by
  simp [orthonormalBasis_of_orthonormal]

/-- Coordinate $\ell^1$ bound for any orthonormal family of $m$ vectors in $\mathbb{R}^m$. -/
theorem norm_le_sum_abs_inner_of_orthonormal {m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin m)}
    (hv : Orthonormal ℝ v) (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ ∑ i : Fin m, |⟪v i, x⟫_ℝ| := by
  let b := orthonormalBasis_of_orthonormal hv
  have hx : x = ∑ i : Fin m, ⟪v i, x⟫_ℝ • v i := by
    simpa [b] using (b.sum_repr' x).symm
  calc ‖x‖ = ‖∑ i : Fin m, ⟪v i, x⟫_ℝ • v i‖ := by nth_rw 1 [hx]
    _ ≤ ∑ i : Fin m, ‖⟪v i, x⟫_ℝ • v i‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |⟪v i, x⟫_ℝ| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, hv.norm_eq_one i, mul_one]

section InductiveConstruction

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private def orthSlice {k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {v | ∀ j : Fin k, ⟪e j, v⟫_ℝ = 0}

private lemma orthSlice_eq_orthogonal_span {k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin m)) :
    orthSlice e = ((Submodule.span ℝ (Set.range e))ᗮ : Set (EuclideanSpace ℝ (Fin m))) := by
  ext v; simp only [orthSlice, mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_orthogonal]
  constructor
  · intro hv u hu
    induction hu using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact hv j
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul a _ _ h1 => rw [real_inner_smul_left, h1, mul_zero]
  · exact fun hv j ↦ hv (e j) (Submodule.subset_span ⟨j, rfl⟩)

private lemma isClosed_orthSlice {k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin m)) :
    IsClosed (orthSlice e) := by
  rw [orthSlice_eq_orthogonal_span]; exact Submodule.isClosed_of_finiteDimensional _

private lemma convex_orthSlice {k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (orthSlice e) := by
  rw [orthSlice_eq_orthogonal_span]; exact Submodule.convex _

private lemma zero_mem_orthSlice {k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin m)) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ orthSlice e := fun _ ↦ inner_zero_right _

private lemma exists_ne_zero_mem_orthSlice {k : ℕ} (hk : k < m)
    {e : Fin k → EuclideanSpace ℝ (Fin m)} (he : Orthonormal ℝ e) :
    ∃ w ∈ orthSlice e, w ≠ 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range e)
  have h_fin : Module.finrank ℝ S = k := by
    simpa [S] using finrank_span_eq_card he.linearIndependent
  have h_add : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = m := by
    simpa [finrank_euclideanSpace_fin] using S.finrank_add_finrank_orthogonal
  have h_pos : 0 < Module.finrank ℝ Sᗮ := by omega
  obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Sᗮ)).mp h_pos
  refine ⟨w.1, ?_, fun h0 ↦ hw (Subtype.ext h0)⟩
  rw [orthSlice_eq_orthogonal_span]; exact w.2

private lemma isEffrosMeasurable_inter_orthSlice {k : ℕ}
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_ne : ∀ x, (F x).Nonempty) (hF_closed : ∀ x, IsClosed (F x))
    (hF_meas : IsEffrosMeasurable F)
    {e : Fin k → X → EuclideanSpace ℝ (Fin m)} (he_meas : ∀ j, Measurable (e j)) :
    IsEffrosMeasurable (fun x ↦ F x ∩ orthSlice (fun j ↦ e j x)) := by
  refine isEffrosMeasurable_of_measurableSet_preimage_closedBall fun c r _ ↦ ?_
  let ψ : X → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun x v ↦ Metric.infDist v (F x) + ∑ j : Fin k, |⟪e j x, v⟫_ℝ|
  have hψ_iff : ∀ x v, ψ x v ≤ 0 ↔ v ∈ F x ∩ orthSlice (fun j ↦ e j x) := by
    intro x v
    have h_sum_nn : 0 ≤ ∑ j : Fin k, |⟪e j x, v⟫_ℝ| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have h_dist_nn : 0 ≤ Metric.infDist v (F x) := Metric.infDist_nonneg
    constructor
    · intro hle
      have h_dist0 : Metric.infDist v (F x) = 0 := by linarith
      have h_sum0 : ∑ j : Fin k, |⟪e j x, v⟫_ℝ| = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _] at h_sum0
      exact ⟨((hF_closed x).mem_iff_infDist_zero (hF_ne x)).mpr h_dist0,
        fun j ↦ abs_eq_zero.mp (h_sum0 j (Finset.mem_univ j))⟩
    · rintro ⟨hvF, hvH⟩
      have h_dist0 : Metric.infDist v (F x) = 0 :=
        ((hF_closed x).mem_iff_infDist_zero (hF_ne x)).mp hvF
      have h_sum0 : ∑ j : Fin k, |⟪e j x, v⟫_ℝ| = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hvH j]
      linarith
  have hpre : SetValuedMap.preimage (fun x ↦ F x ∩ orthSlice (fun j ↦ e j x))
        (Metric.closedBall c r) =
      {x : X | (Metric.closedBall c r ∩ {v | ∀ _ : ℕ, ψ x v ≤ 0}).Nonempty} := by
    ext x; simp only [SetValuedMap.mem_preimage_iff, mem_ofPred_eq, forall_const]
    rw [inter_comm]
    exact ⟨fun ⟨v, hvB, hvG⟩ ↦ ⟨v, hvB, (hψ_iff x v).mpr hvG⟩,
      fun ⟨v, hvB, hvψ⟩ ↦ ⟨v, hvB, (hψ_iff x v).mp hvψ⟩⟩
  rw [hpre]
  refine measurableSet_nonempty_inter_iInter_le_of_isCompact (Metric.closedBall c r)
    (isCompact_closedBall c r) (fun _ x v ↦ ψ x v) (fun _ q ↦ ?_) (fun _ x ↦ ?_)
  · refine (measurable_infDist_castaing hF_ne hF_closed hF_meas q).add ?_
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact (continuous_abs.comp continuous_inner).measurable.comp
      ((he_meas j).prodMk measurable_const)
  · refine (Metric.continuous_infDist_pt (F x)).add ?_
    fun_prop

private lemma exists_normal_unit_orthSlice {k : ℕ} (hk : k < m)
    {F : Set (EuclideanSpace ℝ (Fin m))}
    (hF_compact : IsCompact F) (hF_convex : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ Set.extremePoints ℝ F)
    {e : Fin k → EuclideanSpace ℝ (Fin m)} (he : Orthonormal ℝ e) :
    (VariationalAnalysis.convexNormalCone (F ∩ orthSlice e) 0 ∩
      orthSlice e ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1).Nonempty := by
  let H := orthSlice e
  let G := F ∩ H
  have h0G : (0 : EuclideanSpace ℝ (Fin m)) ∈ G := ⟨extremePoints_subset h0, zero_mem_orthSlice e⟩
  have hG_ne : G.Nonempty := ⟨0, h0G⟩
  have hG_closed : IsClosed G := (hF_compact.inter_right (isClosed_orthSlice e)).isClosed
  have hG_convex : Convex ℝ G := hF_convex.inter (convex_orthSlice e)
  obtain ⟨w, hwH, hw0⟩ := exists_ne_zero_mem_orthSlice hk he
  have h_not_relint : ∀ r : ℝ, 0 < r → ¬ (Metric.ball 0 r ∩ H ⊆ G) := by
    intro r hr hsub
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let t : ℝ := r / (2 * ‖w‖)
    have ht : 0 < t := by positivity
    have htw_ball : t • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      calc t * ‖w‖ = r / 2 := by dsimp [t]; field_simp
        _ < r := half_lt_self hr
    have hntw_ball : -(t • w) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r := by
      rwa [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right, ← Metric.mem_ball]
    have htwH : t • w ∈ H := fun j ↦ by rw [real_inner_smul_right, hwH j, mul_zero]
    have hntwH : -(t • w) ∈ H := fun j ↦ by rw [inner_neg_right, htwH j, neg_zero]
    have h_seg : (0 : EuclideanSpace ℝ (Fin m)) ∈ openSegment ℝ (t • w) (-(t • w)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
    have h_eq : t • w = 0 := h0.2 (hsub ⟨htw_ball, htwH⟩).1 (hsub ⟨hntw_ball, hntwH⟩).1 h_seg
    exact hw0 ((smul_eq_zero.mp h_eq).resolve_left ht.ne')
  have h_z : ∀ n : ℕ, ∃ z ∈ H, ‖z‖ < 1 / ((n : ℝ) + 1) ∧ z ∉ G := fun n ↦ by
    have h_not := h_not_relint (1 / ((n : ℝ) + 1)) (by positivity)
    rw [not_subset] at h_not
    obtain ⟨z, ⟨hz_ball, hzH⟩, hzG⟩ := h_not
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    exact ⟨z, hzH, hz_ball, hzG⟩
  choose z hzH hz_norm hzG using h_z
  let p : ℕ → EuclideanSpace ℝ (Fin m) := fun n ↦ Metric.nearestPointProj G (z n)
  have hunp : ∀ w : EuclideanSpace ℝ (Fin m), w ∈ Metric.unpSet G := fun w ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hG_ne hG_closed hG_convex]; trivial
  have hpG : ∀ n, p n ∈ G := fun n ↦ Metric.nearestPointProj_mem_of_mem_unpSet (hunp (z n))
  have hp_tendsto : Tendsto p atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h_dist_le : dist (z n) (p n) ≤ ‖z n‖ := by
      rw [Metric.dist_nearestPointProj_of_mem_unpSet (hunp (z n)), ← dist_zero_right (z n)]
      exact Metric.infDist_le_dist_of_mem h0G
    have h_pn_le : dist (p n) 0 ≤ 2 * ‖z n‖ := by
      calc dist (p n) 0 ≤ dist (p n) (z n) + dist (z n) 0 := dist_triangle _ _ _
        _ = dist (z n) (p n) + ‖z n‖ := by rw [dist_comm, dist_zero_right]
        _ ≤ ‖z n‖ + ‖z n‖ := add_le_add h_dist_le le_rfl
        _ = 2 * ‖z n‖ := by ring
    have h_nat : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    linarith [hz_norm n]
  let ν : ℕ → EuclideanSpace ℝ (Fin m) := fun n ↦ (‖z n - p n‖)⁻¹ • (z n - p n)
  have h_sub_ne : ∀ n, z n - p n ≠ 0 := fun n h0_eq ↦
    hzG n (sub_eq_zero.mp h0_eq ▸ hpG n)
  have hν_sphere : ∀ n, ν n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right]; exact norm_smul_inv_norm (h_sub_ne n)
  have hν_H : ∀ n, ν n ∈ H := fun n j ↦ by
    dsimp [ν]
    rw [real_inner_smul_right, inner_sub_right, hzH n j, (hpG n).2 j, sub_zero, mul_zero]
  have hν_nc : ∀ n, ν n ∈ VariationalAnalysis.convexNormalCone G (p n) := fun n ↦
    VariationalAnalysis.smul_mem_convexNormalCone (by positivity)
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
        hG_ne hG_closed hG_convex (z n))
  obtain ⟨ν₀, hν₀_sphere, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).tendsto_subseq hν_sphere
  refine ⟨ν₀, ⟨?_, ?_⟩, hν₀_sphere⟩
  · exact VariationalAnalysis.convexNormalCone_closed_graph hG_closed
      (hp_tendsto.comp hψ_mono.tendsto_atTop) hψ_lim (Eventually.of_forall fun k ↦ hν_nc (ψ k))
  · exact (isClosed_orthSlice e).mem_of_tendsto hψ_lim (Eventually.of_forall fun k ↦ hν_H (ψ k))

private lemma measurableSelection_normal_orthSlice {k : ℕ} (hk : k < m)
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_meas : IsEffrosMeasurable F)
    (hF_ne : ∀ x, (F x).Nonempty)
    (hF_compact : ∀ x, IsCompact (F x))
    (hF_convex : ∀ x, Convex ℝ (F x))
    (h0 : ∀ x, (0 : EuclideanSpace ℝ (Fin m)) ∈ Set.extremePoints ℝ (F x))
    {e₀ : Fin k → X → EuclideanSpace ℝ (Fin m)}
    (he₀_meas : ∀ j, Measurable (e₀ j))
    (he₀_orth : ∀ x, Orthonormal ℝ (fun j ↦ e₀ j x)) :
    ∃ eNew : X → EuclideanSpace ℝ (Fin m),
      Measurable eNew ∧
      (∀ x, ‖eNew x‖ = 1) ∧
      (∀ x (j : Fin k), ⟪e₀ j x, eNew x⟫_ℝ = 0) ∧
      (∀ x, -(eNew x) ∈ VariationalAnalysis.convexNormalCone
        (F x ∩ orthSlice (fun j ↦ e₀ j x)) 0) := by
  let G : X → Set (EuclideanSpace ℝ (Fin m)) := fun x ↦ F x ∩ orthSlice (fun j ↦ e₀ j x)
  have hG_ne : ∀ x, (G x).Nonempty := fun x ↦
    ⟨0, extremePoints_subset (h0 x), zero_mem_orthSlice _⟩
  have hG_closed : ∀ x, IsClosed (G x) := fun x ↦
    (hF_compact x).isClosed.inter (isClosed_orthSlice _)
  have hG_meas : IsEffrosMeasurable G :=
    isEffrosMeasurable_inter_orthSlice hF_ne (fun x ↦ (hF_compact x).isClosed) hF_meas he₀_meas
  let g := castaingSeq hG_ne hG_closed hG_meas
  let K : X → Set (EuclideanSpace ℝ (Fin m)) :=
    fun x ↦ VariationalAnalysis.convexNormalCone (G x) 0 ∩
      orthSlice (fun j ↦ e₀ j x) ∩ Metric.sphere 0 1
  have hK_ne : ∀ x, (K x).Nonempty := fun x ↦
    exists_normal_unit_orthSlice hk (hF_compact x) (hF_convex x) (h0 x) (he₀_orth x)
  have hK_closed : ∀ x, IsClosed (K x) := fun x ↦
    ((VariationalAnalysis.isClosed_convexNormalCone (G x) 0).inter
      (isClosed_orthSlice _)).inter Metric.isClosed_sphere
  have hK_meas : IsEffrosMeasurable K := by
    refine isEffrosMeasurable_of_measurableSet_preimage_closedBall fun c r _ ↦ ?_
    let φ : ℕ → X → EuclideanSpace ℝ (Fin m) → ℝ := fun n ↦
      match n with
      | 0 => fun x ν ↦ |‖ν‖ - 1| + ∑ j : Fin k, |⟪e₀ j x, ν⟫_ℝ|
      | r + 1 => fun x ν ↦ ⟪ν, g r x⟫_ℝ
    have hφ_iff : ∀ x ν, (∀ n : ℕ, φ n x ν ≤ 0) ↔ ν ∈ K x := by
      intro x ν
      have h0_iff : φ 0 x ν ≤ 0 ↔ ν ∈ orthSlice (fun j ↦ e₀ j x) ∩ Metric.sphere 0 1 := by
        dsimp [φ]
        have h_nn1 : 0 ≤ |‖ν‖ - 1| := abs_nonneg _
        have h_nn2 : 0 ≤ ∑ j : Fin k, |⟪e₀ j x, ν⟫_ℝ| :=
          Finset.sum_nonneg fun j _ ↦ abs_nonneg _
        constructor
        · intro hle
          have h1 : |‖ν‖ - 1| = 0 := by linarith
          have h2 : ∑ j : Fin k, |⟪e₀ j x, ν⟫_ℝ| = 0 := by linarith
          rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _] at h2
          refine ⟨fun j ↦ abs_eq_zero.mp (h2 j (Finset.mem_univ j)), ?_⟩
          rw [Metric.mem_sphere, dist_zero_right]
          exact sub_eq_zero.mp (abs_eq_zero.mp h1)
        · rintro ⟨hνH, hνS⟩
          rw [Metric.mem_sphere, dist_zero_right] at hνS
          have h2 : ∑ j : Fin k, |⟪e₀ j x, ν⟫_ℝ| = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [hνH j]
          rw [hνS, h2]; norm_num
      have hnc_iff :
          (∀ r : ℕ, φ (r + 1) x ν ≤ 0) ↔ ν ∈ VariationalAnalysis.convexNormalCone (G x) 0 := by
        have h0G : (0 : EuclideanSpace ℝ (Fin m)) ∈ G x :=
          ⟨extremePoints_subset (h0 x), zero_mem_orthSlice _⟩
        rw [VariationalAnalysis.convexNormalCone_of_mem h0G]
        constructor
        · intro h y hy
          rw [sub_zero]
          rw [← closure_range_castaingSeq_eq hG_ne hG_closed hG_meas x] at hy
          have h_cl : IsClosed {w : EuclideanSpace ℝ (Fin m) | ⟪ν, w⟫_ℝ ≤ 0} :=
            isClosed_le (continuous_const.inner continuous_id) continuous_const
          exact h_cl.closure_subset_iff.mpr (by rintro _ ⟨r, rfl⟩; exact h r) hy
        · exact fun h r ↦ by simpa [φ] using h (g r x) (castaingSeq_mem hG_ne hG_closed hG_meas r x)
      constructor
      · intro h
        have h0' := h0_iff.mp (h 0)
        exact ⟨⟨hnc_iff.mp (fun r ↦ h (r + 1)), h0'.1⟩, h0'.2⟩
      · rintro ⟨⟨hnc, hH⟩, hS⟩ n
        cases n with
        | zero => exact h0_iff.mpr ⟨hH, hS⟩
        | succ r => exact hnc_iff.mpr hnc r
    have hpre : SetValuedMap.preimage K (Metric.closedBall c r) =
        {x : X | (Metric.closedBall c r ∩ {ν | ∀ n : ℕ, φ n x ν ≤ 0}).Nonempty} := by
      ext x; simp only [SetValuedMap.mem_preimage_iff, mem_ofPred_eq]; rw [inter_comm]
      exact ⟨fun ⟨ν, hνB, hνK⟩ ↦ ⟨ν, hνB, (hφ_iff x ν).mpr hνK⟩,
        fun ⟨ν, hνB, hνφ⟩ ↦ ⟨ν, hνB, (hφ_iff x ν).mp hνφ⟩⟩
    rw [hpre]
    refine measurableSet_nonempty_inter_iInter_le_of_isCompact (Metric.closedBall c r)
      (isCompact_closedBall c r) φ (fun n q ↦ ?_) (fun n x ↦ ?_)
    · cases n with
      | zero =>
        dsimp [φ]
        refine measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
        exact (continuous_abs.comp continuous_inner).measurable.comp
          ((he₀_meas j).prodMk measurable_const)
      | succ r =>
        dsimp [φ]
        exact continuous_inner.measurable.comp
          (measurable_const.prodMk (measurable_castaingSeq hG_ne hG_closed hG_meas r))
    · cases n with
      | zero =>
        dsimp [φ]
        fun_prop
      | succ r =>
        dsimp [φ]
        exact continuous_id.inner continuous_const
  let νSel := measurableSelection hK_ne hK_closed hK_meas
  refine ⟨fun x ↦ -(νSel x), (measurable_measurableSelection hK_ne hK_closed hK_meas).neg,
    fun x ↦ ?_, fun x j ↦ ?_, fun x ↦ ?_⟩
  · have hmem := (measurableSelection_mem hK_ne hK_closed hK_meas x).2
    rw [Metric.mem_sphere, dist_zero_right] at hmem
    rw [norm_neg, hmem]
  · have hmem := (measurableSelection_mem hK_ne hK_closed hK_meas x).1.2
    rw [inner_neg_right, hmem j, neg_zero]
  · rw [neg_neg]
    exact (measurableSelection_mem hK_ne hK_closed hK_meas x).1.1

private lemma exists_measurable_partialFrame_convexNormalCone
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_meas : IsEffrosMeasurable F)
    (hF_ne : ∀ x, (F x).Nonempty)
    (hF_compact : ∀ x, IsCompact (F x))
    (hF_convex : ∀ x, Convex ℝ (F x))
    (h0 : ∀ x, (0 : EuclideanSpace ℝ (Fin m)) ∈ Set.extremePoints ℝ (F x)) :
    ∀ k : ℕ, k ≤ m →
      ∃ e : Fin k → X → EuclideanSpace ℝ (Fin m),
        (∀ i, Measurable (e i)) ∧
        (∀ x, Orthonormal ℝ (fun i ↦ e i x)) ∧
        (∀ x (i : Fin k), -(e i x) ∈ VariationalAnalysis.convexNormalCone
          (F x ∩ {v : EuclideanSpace ℝ (Fin m) | ∀ j : Fin k, j < i → ⟪e j x, v⟫_ℝ = 0}) 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      fun _ i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk1
    obtain ⟨e₀, he₀_meas, he₀_orth, he₀_nc⟩ := ih (Nat.le_of_succ_le hk1)
    obtain ⟨eNew, heNew_meas, heNew_norm, heNew_orth, heNew_nc⟩ :=
      measurableSelection_normal_orthSlice (Nat.succ_le_iff.mp hk1)
        hF_meas hF_ne hF_compact hF_convex h0 he₀_meas he₀_orth
    let e : Fin (k + 1) → X → EuclideanSpace ℝ (Fin m) := Fin.snoc e₀ eNew
    refine ⟨e, fun i ↦ ?_, fun x ↦ ?_, fun x i ↦ ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simpa [e] using heNew_meas
      · intro i₀; simpa [e] using he₀_meas i₀
    · refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa [e] using heNew_norm x
        · intro i₀; simpa [e] using (he₀_orth x).norm_eq_one i₀
      · revert hij
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · exact fun hne ↦ absurd rfl hne
        · exact fun _ ↦ by simpa [e, real_inner_comm] using heNew_orth x j₀
        · exact fun _ ↦ by simpa [e] using heNew_orth x i₀
        · intro hne
          exact by simpa [e] using (he₀_orth x).inner_eq_zero fun h ↦ hne (congrArg Fin.castSucc h)
    · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · have h_eq : {v : EuclideanSpace ℝ (Fin m) |
              ∀ j : Fin (k + 1), j < Fin.last k → ⟪e j x, v⟫_ℝ = 0} =
            orthSlice (fun j₀ ↦ e₀ j₀ x) := by
          ext v; simp only [mem_ofPred_eq, orthSlice]; constructor
          · exact fun hv j₀ ↦ by simpa [e] using hv j₀.castSucc (Fin.castSucc_lt_last j₀)
          · intro hv j hj
            rw [Fin.lt_last_iff_ne_last, ← Fin.exists_castSucc_eq] at hj
            obtain ⟨j₀, rfl⟩ := hj; simpa [e] using hv j₀
        rw [h_eq]; simpa [e] using heNew_nc x
      · have h_eq : {v : EuclideanSpace ℝ (Fin m) |
              ∀ j : Fin (k + 1), j < i₀.castSucc → ⟪e j x, v⟫_ℝ = 0} =
            {v : EuclideanSpace ℝ (Fin m) |
              ∀ j₀ : Fin k, j₀ < i₀ → ⟪e₀ j₀ x, v⟫_ℝ = 0} := by
          ext v; simp only [mem_ofPred_eq]; constructor
          · exact fun hv j₀ hj₀ ↦ by
              simpa [e] using hv j₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj₀)
          · intro hv j hj
            have hne : j ≠ Fin.last k := fun hlast ↦ by
              subst hlast; exact absurd hj (not_lt_of_ge (Fin.le_last _))
            obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            simpa [e] using hv j₀ (Fin.castSucc_lt_castSucc_iff.mp hj)
        rw [h_eq]; simpa [e] using he₀_nc x i₀

end InductiveConstruction

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- **Measurable orthonormal frame in normal cones** (everywhere form): if
$F : X \twoheadrightarrow \mathbb{R}^m$ is Effros measurable with nonempty compact convex values
satisfying $0 \in \mathrm{ext}\,F(x)$ for every $x \in X$, then there exist measurable maps
$e_0, \dots, e_{m-1} : X \to \mathbb{R}^m$ forming an orthonormal basis at every $x \in X$ with
$-e_i(x) \in N_{F(x) \cap H_i(x)}(0)$, where
$H_i(x) = \{v \in \mathbb{R}^m \mid \langle e_j(x), v \rangle = 0\ \forall j < i\}$. -/
theorem exists_measurable_orthonormalFrame_convexNormalCone
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_meas : IsEffrosMeasurable F)
    (hF_ne : ∀ x, (F x).Nonempty)
    (hF_compact : ∀ x, IsCompact (F x))
    (hF_convex : ∀ x, Convex ℝ (F x))
    (h0 : ∀ x, (0 : EuclideanSpace ℝ (Fin m)) ∈ Set.extremePoints ℝ (F x)) :
    ∃ e : Fin m → X → EuclideanSpace ℝ (Fin m),
      (∀ i, Measurable (e i)) ∧
      (∀ x, Orthonormal ℝ (fun i ↦ e i x)) ∧
      (∀ x i, -(e i x) ∈ VariationalAnalysis.convexNormalCone
        (F x ∩ {v : EuclideanSpace ℝ (Fin m) | ∀ j : Fin m, j < i → ⟪e j x, v⟫_ℝ = 0}) 0) :=
  exists_measurable_partialFrame_convexNormalCone hF_meas hF_ne hF_compact hF_convex h0 m le_rfl

/-- **Measurable orthonormal frame in normal cones** ($\mu$-almost everywhere form): if
$F : X \twoheadrightarrow \mathbb{R}^m$ is Effros measurable with nonempty compact convex values
satisfying $0 \in \mathrm{ext}\,F(x)$ for $\mu$-a.e. $x \in X$, then there exist measurable maps
$e_0, \dots, e_{m-1} : X \to \mathbb{R}^m$ forming an orthonormal basis with
$-e_i(x) \in N_{F(x) \cap H_i(x)}(0)$ for $\mu$-a.e. $x \in X$. -/
theorem exists_measurable_orthonormalFrame_convexNormalCone_ae
    (μ : Measure X)
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_meas : IsEffrosMeasurable F)
    (hF_ne : ∀ x, (F x).Nonempty)
    (hF_compact : ∀ x, IsCompact (F x))
    (hF_convex : ∀ x, Convex ℝ (F x))
    (h0 : ∀ᵐ x ∂μ, (0 : EuclideanSpace ℝ (Fin m)) ∈ Set.extremePoints ℝ (F x)) :
    ∃ e : Fin m → X → EuclideanSpace ℝ (Fin m),
      (∀ i, Measurable (e i)) ∧
      (∀ᵐ x ∂μ, Orthonormal ℝ (fun i ↦ e i x) ∧
        ∀ i, -(e i x) ∈ VariationalAnalysis.convexNormalCone
          (F x ∩ {v : EuclideanSpace ℝ (Fin m) | ∀ j : Fin m, j < i → ⟪e j x, v⟫_ℝ = 0}) 0) := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (MeasureTheory.ae_iff.mp h0)
  let F' : X → Set (EuclideanSpace ℝ (Fin m)) := fun x ↦ if x ∈ N then {0} else F x
  have hF'_meas : IsEffrosMeasurable F' := by
    intro U hU
    by_cases h0U : (0 : EuclideanSpace ℝ (Fin m)) ∈ U
    · have hpre : SetValuedMap.preimage F' U = N ∪ (Nᶜ ∩ SetValuedMap.preimage F U) := by
        ext x; simp only [SetValuedMap.mem_preimage_iff, mem_union, mem_inter_iff, mem_compl_iff]
        by_cases hxN : x ∈ N <;> simp [F', hxN, h0U]
      rw [hpre]; exact hN_meas.union (hN_meas.compl.inter (hF_meas U hU))
    · have hpre : SetValuedMap.preimage F' U = Nᶜ ∩ SetValuedMap.preimage F U := by
        ext x; simp only [SetValuedMap.mem_preimage_iff, mem_inter_iff, mem_compl_iff]
        by_cases hxN : x ∈ N <;> simp [F', hxN, h0U]
      rw [hpre]; exact hN_meas.compl.inter (hF_meas U hU)
  have hF'_ne : ∀ x, (F' x).Nonempty := fun x ↦ by
    by_cases hxN : x ∈ N <;> simp [F', hxN, hF_ne x]
  have hF'_compact : ∀ x, IsCompact (F' x) := fun x ↦ by
    by_cases hxN : x ∈ N <;> simp [F', hxN, hF_compact x]
  have hF'_convex : ∀ x, Convex ℝ (F' x) := fun x ↦ by
    by_cases hxN : x ∈ N <;> simp [F', hxN, convex_singleton, hF_convex x]
  have hF'_0 : ∀ x, (0 : EuclideanSpace ℝ (Fin m)) ∈ Set.extremePoints ℝ (F' x) := fun x ↦ by
    by_cases hxN : x ∈ N
    · simp [F', hxN]
    · simp only [F', hxN, ↓reduceIte]
      by_contra h_not
      exact hxN (hN_sub h_not)
  obtain ⟨e, he_meas, he_orth, he_nc⟩ :=
    exists_measurable_orthonormalFrame_convexNormalCone
      hF'_meas hF'_ne hF'_compact hF'_convex hF'_0
  refine ⟨e, he_meas, ?_⟩
  have h_ae_nmem : ∀ᵐ x ∂μ, x ∉ N := compl_mem_ae_iff.mpr hN_zero
  filter_upwards [h_ae_nmem] with x hxN
  refine ⟨he_orth x, fun i ↦ ?_⟩
  have hFx : F' x = F x := by simp [F', hxN]
  simpa [hFx] using he_nc x i

end OrthonormalFrames

end Papers.arxiv_2307_05418
