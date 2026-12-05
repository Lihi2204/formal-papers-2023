module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import Papers.arxiv_2310_01918.PrpsModel

import all Papers.arxiv_2310_01918.Model
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! # Counterexamples for RUV-III and PRPS Regularity Conditions (`arXiv:2310.01918v2`)
1. **High-dimensional noise (`m / (λ_m n) → 0`)**: `‖ε‖ ≥ √m` a.e. refutes `‖ε‖ = O_P(√n)` and
   `ApproxUnwantedVariation` under all stated Theorem 1 assumptions when `m / (λ_m n) → ∞`.
2. **Rank deficiency (`n_c < m`, `n_c < k`)**: singular `ξ_c ξ_cᵀ` and `ruvWHat = 0`.
3. **Non-automatic PRPS centering**: `1_{m_0}ᵀ W_0 = 0`, `A_a 1 = 1` do not imply `1_mᵀ W = 0`.

Shared Rademacher and PRPS stochastic counterexample helpers live here and in
`PrpsCounterexampleHelpers.lean`, while the PRPS counterexamples for full-`W` `hW_cond1` and
`hm0_rate` live in `PrpsWCond1Counterexample.lean` and `PrpsHm0Counterexample.lean`. -/

public section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

private theorem onesCol_eq (m : ℕ) : onesCol m = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
private theorem repProj_eq {m s} (M : Matrix (Fin m) (Fin s) ℝ) :
    repProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := rfl
private theorem repPerp_eq {m s} (M : Matrix (Fin m) (Fin s) ℝ) : repPerp M = 1 - repProj M := rfl
private theorem negCtrl_eq {m n nc} (hnc : nc ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private theorem ruvAlphaHat_eq' {m n k} (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m)
    (Y : Matrix (Fin m) (Fin n) ℝ) : ruvAlphaHat U hk Y = (firstCols U hk)ᵀ * Y := rfl
private theorem ruvWHat_eq {m n nc k : ℕ} (hnc : nc ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (hk : k ≤ m) (Y : Matrix (Fin m) (Fin n) ℝ) : ruvWHat hnc U hk Y =
      let Yc := negControlSubmatrix hnc Y; let Uk := firstCols U hk
      centeringPerp m * Yc * Ycᵀ * Uk * (Ukᵀ * Yc * Ycᵀ * Uk)⁻¹ := rfl
private theorem lambdaMinWithin_eq {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) : lambdaMinWithin hk hM W =
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue := rfl

section SharedRademacherHelpers

/-- Pointwise a.e. predicate under `rademacherArrayMeasure` holds with probability tending
to `1`. -/
theorem withProb_of_ae {P : ℕ → RademacherArraySpace → Prop}
    (h : ∀ q, ∀ᵐ ω ∂rademacherArrayMeasure, P q ω) :
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop P := by
  rw [withProbTendstoOne_def]; refine tendsto_const_nhds.congr' (Eventually.of_forall fun q ↦ ?_)
  simp only [Measure.real, ae_iff.mp (h q), ENNReal.toReal_zero]

/-- If `|Y| ≤ |X|` with probability tending to `1` and `X = O_P(r)`, then `Y = O_P(r)`. -/
theorem isBigO_of_le_wp {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)] {l : Filter ι}
    {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hXY : WithProbTendstoOne μ l fun q ω ↦ |Y q ω| ≤ |X q ω|)
    (hX : IsBigOInProb μ l X r) : IsBigOInProb μ l Y r := by
  rw [isBigOInProb_def] at hX ⊢; rw [withProbTendstoOne_def] at hXY; intro ε hε
  obtain ⟨M, hM, htail⟩ := hX (ε / 2) (half_pos hε)
  refine ⟨M, hM, ?_⟩
  filter_upwards [htail, hXY.eventually (gt_mem_nhds (half_pos hε))] with q hq hbad
  have hsub : {ω | M * |r q| < |Y q ω|} ⊆
      {ω | M * |r q| < |X q ω|} ∪ {ω | ¬ (|Y q ω| ≤ |X q ω|)} := fun ω hω ↦
    (em (|Y q ω| ≤ |X q ω|)).elim (fun hle ↦ Or.inl (lt_of_lt_of_le hω hle)) Or.inr
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Every coordinate `ω idx` on `RademacherArraySpace` has `rademacherMeasure` law. -/
theorem identDistrib_rademacher_eval (idx : ℕ × ℕ × ℕ) :
    IdentDistrib (fun ω : RademacherArraySpace ↦ ω idx) id
      rademacherArrayMeasure TauCeti.Probability.rademacherMeasure :=
  ⟨(measurable_pi_apply idx).aemeasurable, measurable_id.aemeasurable, by
    simpa [rademacherArrayMeasure_def] using Measure.infinitePi_map_eval
      (fun _ : ℕ × ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure) idx⟩

/-- Every entry of `rademacherMatrixSlice k p n` has `rademacherMeasure` law. -/
theorem identDistrib_rademacherMatrixSlice_entry (k p n : ℕ) (i : Fin p) (j : Fin n) :
    IdentDistrib (fun ω ↦ rademacherMatrixSlice k p n ω i j) id
      rademacherArrayMeasure TauCeti.Probability.rademacherMeasure := by
  simpa only [rademacherMatrixSlice_apply] using identDistrib_rademacher_eval (k, i.1, j.1)

/-- Any random matrix whose entries read distinct coordinates of `RademacherArraySpace` satisfies
Condition (III) (`IsIIDZeroMeanFourthMomentEntries`). -/
theorem rademacher_of_inj_isIIDZeroMeanFourthMomentEntries {m n : ℕ}
    (f : Fin m × Fin n → ℕ × ℕ × ℕ) (hf : Function.Injective f) :
    IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure
      (fun ω ↦ Matrix.of fun i j ↦ ω (f (i, j))) := by
  rw [isIIDZeroMeanFourthMomentEntries_def]
  have hindAll : iIndepFun (fun idx (ω : RademacherArraySpace) ↦ ω idx) rademacherArrayMeasure :=
    rademacherArrayMeasure_def ▸
      iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hmap : ∀ i j, rademacherArrayMeasure.map (fun ω : RademacherArraySpace ↦ ω (f (i, j))) =
      TauCeti.Probability.rademacherMeasure := fun i j ↦ by
    simpa using (identDistrib_rademacher_eval (f (i, j))).map_eq
  refine ⟨hindAll.precomp hf, fun i j ↦ (measurable_pi_apply _).aestronglyMeasurable,
    fun _ _ _ _ ↦ (identDistrib_rademacher_eval _).trans (identDistrib_rademacher_eval _).symm,
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have h := integral_map (μ := rademacherArrayMeasure)
      (measurable_pi_apply (f (i, j))).aemeasurable
      (continuous_id.aestronglyMeasurable (μ := rademacherArrayMeasure.map _))
    rw [hmap i j] at h; simp only [id_eq] at h
    rw [TauCeti.Probability.integral_id_rademacherMeasure] at h; exact h.symm
  · exact (integrable_map_measure (continuous_pow 4).aestronglyMeasurable
      (measurable_pi_apply (f (i, j))).aemeasurable).mp
      (hmap i j ▸ TauCeti.Probability.integrable_pow_rademacherMeasure 4)

/-- Every `rademacherMatrixSlice k p n` satisfies Condition (III). -/
theorem rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries (k p n : ℕ) :
    IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (rademacherMatrixSlice k p n) := by
  have heq : rademacherMatrixSlice k p n = fun ω ↦ Matrix.of fun i j ↦ ω (k, i.1, j.1) := by
    ext ω i j; simp [rademacherMatrixSlice_apply]
  rw [heq]
  exact rademacher_of_inj_isIIDZeroMeanFourthMomentEntries (fun ij ↦ (k, ij.1.1, ij.2.1))
    fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2)

/-- For any injective `f : Fin n × Fin d → ℕ × ℕ × ℕ`, the columns `j ↦ (i ↦ ω (f (j, i)))` are
mutually independent under `rademacherArrayMeasure`. -/
theorem iIndepFun_cols_rademacher_inj {d n : ℕ} (f : Fin n × Fin d → ℕ × ℕ × ℕ)
    (hf : Function.Injective f) :
    iIndepFun (fun j : Fin n ↦ fun (ω : RademacherArraySpace) (i : Fin d) ↦ ω (f (j, i)))
      rademacherArrayMeasure := by
  have hmeas_col : ∀ j : Fin n,
      Measurable (fun (ω : RademacherArraySpace) (i : Fin d) ↦ ω (f (j, i))) := fun j ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f (j, i))
  refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hmeas_col j).aemeasurable).mpr ?_
  let e : (Fin n × Fin d → ℝ) ≃ᵐ (Fin n → Fin d → ℝ) := MeasurableEquiv.curry (Fin n) (Fin d) ℝ
  have hcomp : (fun (ω : RademacherArraySpace) (j : Fin n) (i : Fin d) ↦ ω (f (j, i))) =
      e ∘ (fun (ω : RademacherArraySpace) (p : Fin n × Fin d) ↦ ω (f p)) := rfl
  have hmap_all : rademacherArrayMeasure.map
      (fun (ω : RademacherArraySpace) (p : Fin n × Fin d) ↦ ω (f p)) =
      Measure.infinitePi (fun p : Fin n × Fin d ↦
        (fun (_ : Fin n) (_ : Fin d) ↦ TauCeti.Probability.rademacherMeasure) p.1 p.2) := by
    rw [rademacherArrayMeasure_def]; exact Measure.map_infinitePi_infinitePi_of_inj hf
  have hLHS : rademacherArrayMeasure.map
      (fun (ω : RademacherArraySpace) (j : Fin n) (i : Fin d) ↦ ω (f (j, i))) =
      Measure.pi fun _ : Fin n ↦
        Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure := by
    rw [hcomp, ← Measure.map_map e.measurable (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _),
      hmap_all]
    dsimp only [e]
    rw [Measure.infinitePi_map_curry (μ := fun (_ : Fin n) (_ : Fin d) ↦
      TauCeti.Probability.rademacherMeasure), Measure.infinitePi_eq_pi]
    simp_rw [Measure.infinitePi_eq_pi]
  have hRHS : ∀ j : Fin n,
      rademacherArrayMeasure.map (fun (ω : RademacherArraySpace) (i : Fin d) ↦ ω (f (j, i))) =
        Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure := fun j ↦ by
    have hfj : Function.Injective (fun i : Fin d ↦ f (j, i)) := fun _ _ h ↦ (Prod.mk.inj (hf h)).2
    rw [rademacherArrayMeasure_def, Measure.map_infinitePi_infinitePi_of_inj hfj,
      Measure.infinitePi_eq_pi]
  simp_rw [hLHS, hRHS]

/-- Every `d × n` Rademacher matrix slice satisfies `IsZeroMeanCovFourthMomentCols` with
`Σ = I_d` and `M₄ = 1`. -/
theorem isZeroMeanCovFourthMomentCols_rademacher (idx d n : ℕ) :
    IsZeroMeanCovFourthMomentCols (rademacherMatrixSlice idx d n) rademacherArrayMeasure
      (1 : Matrix (Fin d) (Fin d) ℝ) 1 := by
  rw [isZeroMeanCovFourthMomentCols_iff]
  have hZ := isStandardizedFourthMomentMatrix_rademacherMatrixSlice idx d n
  have hIID' := rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries idx d n
  have hIID := (isIIDZeroMeanFourthMomentEntries_def _ _).mp hIID'
  have hind : iIndepFun (fun j : Fin n ↦ fun ω (i : Fin d) ↦ rademacherMatrixSlice idx d n ω i j)
      rademacherArrayMeasure := by
    simpa only [rademacherMatrixSlice_apply] using
      iIndepFun_cols_rademacher_inj (fun ji : Fin n × Fin d ↦ (idx, ji.2.1, ji.1.1))
        fun _ _ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2.2) (Fin.ext h.2.1)
  refine ⟨hind, hIID'.integrable_entry, hIID.2.2.2.1, fun i₁ i₂ j ↦ ?_, hIID.2.2.2.2,
    fun i j ↦ hZ.integral_pow_four_entry_le i j⟩
  by_cases h : i₁ = i₂
  · subst h; simpa [sq] using hZ.integral_sq_entry i₁ j
  · have hne : (i₁, j) ≠ (i₂, j) := fun heq ↦ h (Prod.mk.inj heq).1
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (hZ.iIndepFun.indepFun hne)
      (hIID'.integrable_entry i₁ j).aestronglyMeasurable
      (hIID'.integrable_entry i₂ j).aestronglyMeasurable, hZ.integral_entry, zero_mul,
      Matrix.one_apply_ne h]

/-- Disjoint `idx₁ ≠ idx₂` Rademacher matrix slices are independent under
`rademacherArrayMeasure`. -/
theorem indepFun_rademacherSlices {idx₁ idx₂ p₁ n₁ p₂ n₂ : ℕ} (hne : idx₁ ≠ idx₂) :
    IndepFun (rademacherMatrixSlice idx₁ p₁ n₁) (rademacherMatrixSlice idx₂ p₂ n₂)
      rademacherArrayMeasure := by
  have hindAll : iIndepFun (fun idx (ω : RademacherArraySpace) ↦ ω idx) rademacherArrayMeasure :=
    rademacherArrayMeasure_def ▸
      iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  let S : Finset (ℕ × ℕ × ℕ) :=
    Finset.univ.image fun ij : Fin p₁ × Fin n₁ ↦ (idx₁, ij.1.1, ij.2.1)
  let T : Finset (ℕ × ℕ × ℕ) :=
    Finset.univ.image fun ij : Fin p₂ × Fin n₂ ↦ (idx₂, ij.1.1, ij.2.1)
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun _ hxS hxT ↦ by
    rcases Finset.mem_image.mp hxS with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm
  have hind := hindAll.indepFun_finset S T hST (fun idx ↦ measurable_pi_apply idx)
  let φ₁ : (S → ℝ) → Matrix (Fin p₁) (Fin n₁) ℝ := fun v ↦
    Matrix.of fun i j ↦ v ⟨(idx₁, i.1, j.1), Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
  let φ₂ : (T → ℝ) → Matrix (Fin p₂) (Fin n₂) ℝ := fun v ↦
    Matrix.of fun i j ↦ v ⟨(idx₂, i.1, j.1), Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
  have h1 : (fun ω ↦ φ₁ fun x : S ↦ ω x.1) = rademacherMatrixSlice idx₁ p₁ n₁ := by
    ext ω i j; simp [φ₁, rademacherMatrixSlice_apply]
  have h2 : (fun ω ↦ φ₂ fun x : T ↦ ω x.1) = rademacherMatrixSlice idx₂ p₂ n₂ := by
    ext ω i j; simp [φ₂, rademacherMatrixSlice_apply]
  exact h1 ▸ h2 ▸ hind.comp (φ := φ₁) (ψ := φ₂)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Negating any decidable subset `P` of coordinates preserves `rademacherArrayMeasure`. -/
theorem measurePreserving_negMask_rademacher (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P] :
    MeasurePreserving (fun (ω : RademacherArraySpace) idx ↦ if P idx then -ω idx else ω idx)
      rademacherArrayMeasure rademacherArrayMeasure := by
  let f : (idx : ℕ × ℕ × ℕ) → ℝ → ℝ := fun idx x ↦ if P idx then -x else x
  have hf_meas : ∀ idx, Measurable (f idx) := fun idx ↦ by
    by_cases h : P idx <;> simp only [f, h, ite_true, ite_false]
    · exact measurable_neg
    · exact measurable_id
  refine ⟨measurable_pi_iff.mpr fun idx ↦ (hf_meas idx).comp (measurable_pi_apply idx), ?_⟩
  rw [rademacherArrayMeasure_def, Measure.infinitePi_map_pi _ hf_meas]
  congrm Measure.infinitePi fun idx ↦ ?_
  by_cases h : P idx
  · simp only [f, h, ite_true]; exact TauCeti.Probability.rademacherMeasure_map_neg
  · simp only [f, h, ite_false]; exact Measure.map_id

/-- Functions of pairwise disjoint finite coordinate blocks on `RademacherArraySpace` are mutually
independent under `rademacherArrayMeasure`. -/
theorem iIndepFun_finset_blocks {ι : Type*} {S : ι → Finset (ℕ × ℕ × ℕ)}
    (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b))
    {β : ι → Type*} [∀ a, MeasurableSpace (β a)]
    {φ : ∀ a, (S a → ℝ) → β a} (hφ : ∀ a, Measurable (φ a)) :
    iIndepFun (fun a (ω : RademacherArraySpace) ↦ φ a fun x : S a ↦ ω x.1)
      rademacherArrayMeasure := by
  have hindAll : iIndepFun (fun idx (ω : RademacherArraySpace) ↦ ω idx) rademacherArrayMeasure :=
    rademacherArrayMeasure_def ▸
      iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  let F : ∀ a, RademacherArraySpace → (S a → ℝ) := fun a ω x ↦ ω x.1
  have hF_indep : iIndepFun F rademacherArrayMeasure := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hsets
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T haT ih =>
      have hsplit : (⋂ i ∈ insert a T, F i ⁻¹' sets i) =
          F a ⁻¹' sets a ∩ ⋂ i ∈ T, F i ⁻¹' sets i := by ext ω; simp
      rw [hsplit, Finset.prod_insert haT, ← ih fun b hb ↦ hsets b (Finset.mem_insert_of_mem hb)]
      let U : Finset (ℕ × ℕ × ℕ) := T.biUnion S
      have hSU : Disjoint (S a) U := Finset.disjoint_left.mpr fun x hx hxU ↦ by
        rcases Finset.mem_biUnion.mp hxU with ⟨b, hb, hxb⟩
        exact Finset.disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hb haT).symm) hx hxb
      have hind := hindAll.indepFun_finset (S a) U hSU (fun idx ↦ measurable_pi_apply idx)
      let Wset : Set (U → ℝ) := {v | ∀ b (hb : b ∈ T),
        (fun x : S b ↦ v ⟨x.1, Finset.mem_biUnion.mpr ⟨b, hb, x.2⟩⟩) ∈ sets b}
      have hW_meas : MeasurableSet Wset := by
        rw [show Wset = ⋂ b : T,
          (fun (v : U → ℝ) (x : S b.1) ↦ v ⟨x.1, Finset.mem_biUnion.mpr ⟨b.1, b.2, x.2⟩⟩) ⁻¹'
            sets b.1 by ext v; simp [Wset]]
        exact MeasurableSet.iInter fun b ↦
          (hsets b.1 (Finset.mem_insert_of_mem b.2)).preimage
            (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      have hpre : (⋂ b ∈ T, F b ⁻¹' sets b) =
          (fun (ω : RademacherArraySpace) (x : U) ↦ ω x.1) ⁻¹' Wset := by
        ext ω; simp [Wset, F]
      rw [hpre]
      exact hind.measure_inter_preimage_eq_mul (sets a) Wset
        (hsets a (Finset.mem_insert_self a T)) hW_meas
  exact hF_indep.comp φ hφ

end SharedRademacherHelpers

private lemma sum_fin_two_mul {s : ℕ} (f : Fin (2 * s) → ℝ) :
    ∑ i : Fin (2 * s), f i = ∑ r : Fin s, (f ⟨2 * r.1, by omega⟩ + f ⟨2 * r.1 + 1, by omega⟩) := by
  induction s with
  | zero => simp
  | succ s ih =>
    change ∑ i : Fin ((2 * s + 1) + 1), f i = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      show (∑ i : Fin (2 * s), f i.castSucc.castSucc) =
        ∑ r : Fin s, (f ⟨2 * r.1, by omega⟩ + f ⟨2 * r.1 + 1, by omega⟩) from
        ih (fun i ↦ f i.castSucc.castSucc),
      show (Fin.last (2 * s)).castSucc = ⟨2 * s, by omega⟩ from Fin.ext (by simp),
      show Fin.last (2 * s + 1) = (⟨2 * s + 1, by omega⟩ : Fin (2 * (s + 1))) from Fin.ext rfl]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

private lemma opNorm_one_fin_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) v
  rw [Matrix.spectralNorm_eq_l2OpNorm, show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v by
    ext i; change ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ ↦ (1 : ℝ)) i = 1; simp,
    show ‖v‖ = 1 by rw [EuclideanSpace.norm_eq]; simp [v], mul_one] at hle; exact hle

/-- Column Euclidean norm squared is bounded by the squared spectral norm. -/
theorem col_sq_le_opNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j₀ : Fin n) :
    ∑ i : Fin m, (A i j₀) ^ 2 ≤ ‖A‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j₀ (1 : ℝ))
  have he : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [e, Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [e]
  have hAe : ‖A.toEuclideanLin e‖ ^ 2 = ∑ i : Fin m, (A i j₀) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(A *ᵥ Pi.single j₀ (1 : ℝ)) i‖ ^ 2 = (A i j₀) ^ 2
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Real.norm_eq_abs, sq_abs]
  have hle : ‖A.toEuclideanLin e‖ ≤ ‖A‖ * ‖e‖ := by
    simpa [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.norm_toEuclideanLin_le_spectralNorm A e
  exact hAe ▸ (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by rw [mul_pow, he, mul_one])

/-- Paired-replicate mapping matrix `diag(1_2, …, 1_2) : Matrix (Fin (2 * s)) (Fin s) ℝ`. -/
def pairMap (s : ℕ) : Matrix (Fin (2 * s)) (Fin s) ℝ :=
  Matrix.of fun i h ↦ if (⟨i.1 / 2, by omega⟩ : Fin s) = h then 1 else 0

/-- Entrywise evaluation of `pairMap`. -/
@[simp] theorem pairMap_apply (s : ℕ) (i : Fin (2 * s)) (h : Fin s) :
    pairMap s i h = if (⟨i.1 / 2, by omega⟩ : Fin s) = h then 1 else 0 := by
  unfold pairMap; rfl

/-- `pairMap s` is a valid mapping matrix. -/
theorem isMap_pairMap (s : ℕ) : IsMappingMatrix (pairMap s) :=
  (isMappingMatrix_def _).mpr ⟨fun i ↦ ⟨i.1 / 2, by omega⟩,
    fun h ↦ ⟨⟨2 * h.1, by omega⟩, Fin.ext (by dsimp; omega)⟩, fun _ _ ↦ rfl⟩

/-- Alternating `(2 * s) × 1` vector with entries `c` on even rows and `-c` on odd rows. -/
def pairAlt (s : ℕ) (c : ℝ) : Matrix (Fin (2 * s)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.1 % 2 = 0 then c else -c

/-- Entrywise evaluation of `pairAlt`. -/
@[simp] theorem pairAlt_apply (s : ℕ) (c : ℝ) (i : Fin (2 * s)) (j : Fin 1) :
    pairAlt s c i j = if i.1 % 2 = 0 then c else -c := by
  unfold pairAlt; rfl

/-- Orthogonality, Gram, and eigenvalue identities for `pairAlt s c` under `pairMap s`. -/
theorem pairAlt_props (s : ℕ) (c : ℝ) :
    (onesCol (2 * s))ᵀ * pairAlt s c = 0 ∧ (pairMap s)ᵀ * pairAlt s c = 0 ∧
    (pairAlt s c)ᵀ * pairAlt s c = ((2 * s : ℝ) * c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    lambdaMinWithin Nat.one_pos (isMap_pairMap s) (pairAlt s c) = (2 * s : ℝ) * c ^ 2 ∧
    lambdaMaxTotal Nat.one_pos (pairAlt s c) = (2 * s : ℝ) * c ^ 2 := by
  have hpair : ∀ r : Fin s, pairAlt s c ⟨2 * r.1, by omega⟩ 0 +
      pairAlt s c ⟨2 * r.1 + 1, by omega⟩ 0 = 0 := fun r ↦ by
    simp [pairAlt, show (2 * r.1) % 2 = 0 by omega, show (2 * r.1 + 1) % 2 = 1 by omega]
  have h1W : (onesCol (2 * s))ᵀ * pairAlt s c = 0 := by
    ext a b; fin_cases a; fin_cases b; change ∑ i : Fin (2 * s), (1 : ℝ) * _ = 0
    simp_rw [one_mul]; rw [sum_fin_two_mul]; exact Finset.sum_eq_zero fun r _ ↦ hpair r
  have hMW : (pairMap s)ᵀ * pairAlt s c = 0 := by
    ext h b; fin_cases b; change ∑ i : Fin (2 * s), pairMap s i h * _ = 0
    rw [sum_fin_two_mul]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [pairMap, Matrix.of_apply, show (⟨(2 * r.1) / 2, by omega⟩ : Fin s) = r from
      Fin.ext (by dsimp; omega), show (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin s) = r from
      Fin.ext (by dsimp; omega)]
    by_cases hrh : r = h; · subst hrh; simp
    · simp [hrh]
  have hWW : (pairAlt s c)ᵀ * pairAlt s c =
      ((2 * s : ℝ) * c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b
    have hsq : ∀ i : Fin (2 * s), (pairAlt s c i 0) ^ 2 = c ^ 2 := fun i ↦ by
      simp only [pairAlt, Matrix.of_apply]; split_ifs <;> ring
    change ∑ i : Fin (2 * s), pairAlt s c i 0 * pairAlt s c i 0 = (2 * s : ℝ) * c ^ 2 * 1
    simp_rw [← sq, hsq]; simp [mul_assoc]
  have hWtPW : (pairAlt s c)ᵀ * repPerp (pairMap s) * pairAlt s c =
      ((2 * s : ℝ) * c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [repPerp_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, repProj_eq,
      Matrix.mul_assoc, Matrix.mul_assoc, hMW, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero,
      sub_zero, hWW]
  have hmin : lambdaMinWithin Nat.one_pos (isMap_pairMap s) (pairAlt s c) =
      (2 * s : ℝ) * c ^ 2 := by
    rw [lambdaMinWithin_eq]; let _ : Nonempty (Fin 1) := ⟨0⟩
    let hH := (posSemidef_transpose_mul_mul (repPerp_posSemidef (isMap_pairMap s))
      (pairAlt s c)).isHermitian
    refine le_antisymm ?_ (le_minEigenvalue_of_forall_dotProduct hH fun x ↦ ?_)
    · have hq := hH.minEigenvalue_mul_dotProduct_le (fun _ ↦ 1)
      have hdot : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
          ((pairAlt s c)ᵀ * repPerp (pairMap s) * pairAlt s c) *ᵥ (fun _ ↦ 1) =
            (2 * s : ℝ) * c ^ 2 := by rw [hWtPW]; simp [dotProduct, Matrix.mulVec]
      rw [show (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 1) = 1 by simp [dotProduct], mul_one, hdot]
        at hq; exact hq
    · rw [hWtPW]; simp [dotProduct, Matrix.mulVec]; ring_nf; exact le_rfl
  refine ⟨h1W, hMW, hWW, hmin, ?_⟩
  rw [lambdaMaxTotal_eq_sq_l2_opNorm, ← l2_opNorm_transpose_mul_self, hWW, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), opNorm_one_fin_one, mul_one]

/-! ### 1. Counterexample 1: High-Dimensional Noise Norm and Necessity of `m / (λ_m n) → 0` -/

/-- Every `m × n` Rademacher matrix slice (`0 < n`) has spectral norm `≥ √m` almost surely. -/
theorem ae_sqrt_rows_le_opNorm_rademacherMatrixSlice (idx m n : ℕ) (hn : 0 < n) :
    ∀ᵐ ω ∂rademacherArrayMeasure, Real.sqrt (m : ℝ) ≤ ‖rademacherMatrixSlice idx m n ω‖ := by
  let j₀ : Fin n := ⟨0, hn⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_sq_rademacherMatrixSlice_eq_one idx m n i j₀] with ω hω
  have hle := col_sq_le_opNorm_sq (rademacherMatrixSlice idx m n ω) j₀
  rw [show ∑ i : Fin m, (rademacherMatrixSlice idx m n ω i j₀) ^ 2 = (m : ℝ) by
    simp_rw [hω]; simp] at hle
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hle⟩

/-- Whenever `m q / n q → ∞` and `0 < n q` eventually, `‖ε_q‖` is not `O_P(√(n q))`. -/
theorem not_opNorm_rademacherMatrixSlice_isBigOInProb_sqrt_cols (idx m n : ℕ → ℕ)
    (hn : ∀ᶠ q in atTop, 0 < n q) (hmn : Tendsto (fun q ↦ (m q : ℝ) / (n q : ℝ)) atTop atTop) :
    ¬ IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖rademacherMatrixSlice (idx q) (m q) (n q) ω‖) (fun q ↦ Real.sqrt (n q : ℝ)) := by
  intro hbig; rw [isBigOInProb_def] at hbig; obtain ⟨M, hM, htail⟩ := hbig (1 / 2) (by norm_num)
  obtain ⟨q, hnq, hdiv, hprob⟩ :=
    (hn.and ((hmn.eventually (Filter.eventually_gt_atTop ((M + 1) ^ 2))).and htail)).exists
  have hnq_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
  have hlt_m : (M * |Real.sqrt (n q : ℝ)|) ^ 2 < (m q : ℝ) := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hnq_pos.le]; nlinarith [(lt_div_iff₀ hnq_pos).mp hdiv]
  let S : Set RademacherArraySpace :=
    {ω | M * |Real.sqrt (n q : ℝ)| < |‖rademacherMatrixSlice (idx q) (m q) (n q) ω‖|}
  have hae : ∀ᵐ ω ∂rademacherArrayMeasure, ω ∈ S := by
    filter_upwards [ae_sqrt_rows_le_opNorm_rademacherMatrixSlice (idx q) (m q) (n q) hnq] with ω hω
    change M * |Real.sqrt (n q : ℝ)| < |‖rademacherMatrixSlice (idx q) (m q) (n q) ω‖|
    rw [abs_of_nonneg (norm_nonneg _)]; exact (lt_of_eq_of_lt (Real.sqrt_sq (by positivity)).symm
      (Real.sqrt_lt_sqrt (sq_nonneg _) hlt_m)).trans_le hω
  have h0 : rademacherArrayMeasure Sᶜ = 0 := ae_iff.mp hae
  have hcompl : rademacherArrayMeasure.real Sᶜ = 0 := by simp [Measure.real, h0]
  have huniv := (show (1 : ℝ) = rademacherArrayMeasure.real (S ∪ Sᶜ) by
    rw [Set.union_compl_self]; simp).trans_le (measureReal_union_le S Sᶜ)
  linarith

/-- Sample count `s(q) = 2 (q + 2)^6` in the high-dimensional RUV-III counterexample. -/
abbrev thm1CeSamples (q : ℕ) : ℕ := 2 * (q + 2) ^ 6
/-- Assay count `m(q) = 4 (q + 2)^6` (two replicates per sample). -/
abbrev thm1CeAssays (q : ℕ) : ℕ := 2 * thm1CeSamples q
/-- Gene count `n(q) = n_c(q) = (q + 2)^2` (all genes are negative controls). -/
abbrev thm1CeGenes (q : ℕ) : ℕ := (q + 2) ^ 2
/-- Positive assay bound `1 ≤ m(q)`. -/
theorem thm1Ce_one_le_assays (q : ℕ) : 1 ≤ thm1CeAssays q := by
  have h1 := Nat.one_le_pow 6 (q + 2) (by omega); dsimp only [thm1CeAssays, thm1CeSamples]; omega
/-- Paired-replicate mapping matrix `M(q)`. -/
def thm1CeM (q : ℕ) : Matrix (Fin (thm1CeAssays q)) (Fin (thm1CeSamples q)) ℝ :=
  pairMap (thm1CeSamples q)
/-- Every `thm1CeM q` is a valid mapping matrix. -/
theorem isMappingMatrix_thm1CeM (q : ℕ) : IsMappingMatrix (thm1CeM q) := isMap_pairMap _
/-- Centered factor matrix `W(q)` with `±(2(q + 2)^2)⁻¹` per pair so `λ_m = λ_M = (q + 2)^2`. -/
noncomputable def thm1CeW (q : ℕ) : Matrix (Fin (thm1CeAssays q)) (Fin 1) ℝ :=
  pairAlt (thm1CeSamples q) ((2 * (q + 2 : ℝ) ^ 2)⁻¹)
/-- Standardized Rademacher factor loadings `α(q)` from slice `0`. -/
def thm1CeAlpha (q : ℕ) (ω : RademacherArraySpace) : Matrix (Fin 1) (Fin (thm1CeGenes q)) ℝ :=
  rademacherMatrixSlice 0 1 (thm1CeGenes q) ω
/-- Standardized i.i.d. Rademacher noise `ε(q)` from slice `1`. -/
def thm1CeEps (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (thm1CeAssays q)) (Fin (thm1CeGenes q)) ℝ :=
  rademacherMatrixSlice 1 (thm1CeAssays q) (thm1CeGenes q) ω
theorem thm1CeEps_def (q : ℕ) (ω : RademacherArraySpace) :
    thm1CeEps q ω = rademacherMatrixSlice 1 (thm1CeAssays q) (thm1CeGenes q) ω := by rfl
/-- Observed data matrix `Y(q) = W(q) α(q) + ε(q)` (`μ = 0`, `β = 0`, `n_c = n`). -/
noncomputable def thm1CeY (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (thm1CeAssays q)) (Fin (thm1CeGenes q)) ℝ :=
  thm1CeW q * thm1CeAlpha q ω + thm1CeEps q ω
private lemma thm1CeW_scale (q : ℕ) :
    (2 * thm1CeSamples q : ℝ) * ((2 * (q + 2 : ℝ) ^ 2)⁻¹) ^ 2 = (q + 2 : ℝ) ^ 2 := by
  dsimp only [thm1CeSamples]; push_cast; field_simp [(by positivity : (q + 2 : ℝ) ≠ 0)]

/-- Verification of all stated RUV-III Theorem 1 assumptions alongside `m / (λ_m n) → ∞`. -/
theorem thm1Counterexample_satisfies_stated_hypotheses :
    Tendsto thm1CeGenes atTop atTop ∧
    Tendsto (fun q ↦ thm1CeAssays q - thm1CeSamples q) atTop atTop ∧
    (∀ q, (onesCol (thm1CeAssays q))ᵀ * thm1CeW q = 0) ∧
    (∀ q, lambdaMinWithin Nat.one_pos (isMappingMatrix_thm1CeM q) (thm1CeW q) = (q + 2 : ℝ) ^ 2) ∧
    (∀ q, lambdaMaxTotal Nat.one_pos (thm1CeW q) = (q + 2 : ℝ) ^ 2) ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (∀ q, IsZeroMeanCovFourthMomentCols (thm1CeAlpha q) rademacherArrayMeasure
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) ∧
    (∀ q, IsStandardizedFourthMomentMatrix (thm1CeEps q) rademacherArrayMeasure 1) ∧
    (∀ q, IndepFun (thm1CeAlpha q) (thm1CeEps q) rademacherArrayMeasure) ∧
    Tendsto (fun q ↦ (thm1CeAssays q : ℝ) /
      (lambdaMinWithin Nat.one_pos (isMappingMatrix_thm1CeM q) (thm1CeW q) *
        (thm1CeGenes q : ℝ))) atTop atTop := by
  have hmin : ∀ q, lambdaMinWithin Nat.one_pos (isMappingMatrix_thm1CeM q) (thm1CeW q) =
      (q + 2 : ℝ) ^ 2 := fun q ↦ (pairAlt_props _ _).2.2.2.1.trans (thm1CeW_scale q)
  have hmax : ∀ q, lambdaMaxTotal Nat.one_pos (thm1CeW q) = (q + 2 : ℝ) ^ 2 := fun q ↦
    (pairAlt_props _ _).2.2.2.2.trans (thm1CeW_scale q)
  refine ⟨tendsto_atTop_mono (f := fun q ↦ q + 2) (fun q ↦ by dsimp [thm1CeGenes]; nlinarith)
      (tendsto_add_atTop_nat 2), ?_, fun q ↦ (pairAlt_props _ _).1, hmin, hmax, Matrix.PosDef.one,
    fun q ↦ isZeroMeanCovFourthMomentCols_rademacher 0 1 (thm1CeGenes q),
    fun q ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice 1 _ _,
    fun q ↦ indepFun_rademacherSlices (by omega), ?_⟩
  · refine tendsto_atTop_mono (f := fun q ↦ q + 2) (fun q ↦ ?_) (tendsto_add_atTop_nat 2)
    have hpow : q + 2 ≤ (q + 2) ^ 6 := le_self_pow₀ (by omega) (by omega)
    dsimp only [thm1CeAssays, thm1CeSamples]; omega
  · rw [show (fun q : ℕ ↦ (thm1CeAssays q : ℝ) /
        (lambdaMinWithin Nat.one_pos (isMappingMatrix_thm1CeM q) (thm1CeW q) *
          (thm1CeGenes q : ℝ))) = fun q : ℕ ↦ 4 * (q + 2 : ℝ) ^ 2 by
      ext q; rw [hmin q]; dsimp only [thm1CeAssays, thm1CeSamples, thm1CeGenes]; push_cast
      field_simp [(by positivity : (q + 2 : ℝ) ≠ 0)]; ring]
    exact tendsto_atTop_mono (f := fun q : ℕ ↦ (q : ℝ))
      (fun q ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) q]) tendsto_natCast_atTop_atTop

private lemma opNorm_repPerp_mul_le_opNorm_ruvEst {m s n : ℕ} (hm : 1 ≤ m)
    {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) (Y : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) (hpos : 0 < ‖repPerp M * Y‖) :
    ‖repPerp M * Y‖ ≤ ‖ruvWHat le_rfl U hm Y * ruvAlphaHat U hm Y‖ := by
  set B := repPerp M * Y; set S := repPerp M * Y * Yᵀ * repPerp M
  set d₀ := d ⟨0, hm⟩; set u := firstCols U hm
  have hBBt : B * Bᵀ = S := by
    simp only [B, S, Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc]
  have hsub : ∀ c, (∀ i, d i ≤ c) → (c • (1 : Matrix (Fin m) (Fin m) ℝ) - S).PosSemidef :=
    fun c hc ↦ by
      have hEq : c • (1 : Matrix (Fin m) (Fin m) ℝ) - S =
          U * Matrix.diagonal (fun i ↦ c - d i) * Uᵀ := by
        rw [hU.2.2.2, ← hU.2.1]; ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact hEq ▸ posSemidef_mul_mul_transpose
        (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (hc i)) U
  have hS_psd : S.PosSemidef := hBBt ▸ posSemidef_mul_transpose B
  have hd₀_ge : ∀ i, d i ≤ d₀ := fun i ↦ hU.2.2.1 (Fin.le_def.mpr (Nat.zero_le i.1))
  have hd₀_pos : 0 < d₀ := by
    by_contra hle; push Not at hle
    have h0 := (l2_opNorm_mul_transpose_self B).symm.trans_le <|
      hBBt ▸ l2_opNorm_le_of_posSemidef_sub hS_psd (hsub 0 fun i ↦ (hd₀_ge i).trans hle)
    rw [zero_smul, norm_zero] at h0; nlinarith [sq_pos_of_pos hpos]
  have hB_sq : ‖B‖ ^ 2 ≤ d₀ := (l2_opNorm_mul_transpose_self B).symm.trans_le <|
    (hBBt ▸ l2_opNorm_le_of_posSemidef_sub hS_psd (hsub d₀ hd₀_ge)).trans <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd₀_pos]
      exact mul_le_of_le_one_right hd₀_pos.le Matrix.l2_opNorm_one_le
  have horth := hU.repPerp_orthogonality hM Y (hk := hm) fun j ↦ by fin_cases j; exact hd₀_pos
  have hu_cent : uᵀ * centeringPerp m = uᵀ := by
    have h1 : (onesCol m)ᵀ * u = 0 := by
      rw [← Matrix.transpose_transpose u, ← Matrix.transpose_mul, horth.2.2, Matrix.transpose_zero]
    simpa [Matrix.transpose_mul, centeringPerp_transpose] using
      congrArg Matrix.transpose (centeringPerp_mul_of_onesCol_transpose_mul_eq_zero h1)
  have hYc : negControlSubmatrix (le_rfl : n ≤ n) Y = Y := by ext i j; rw [negCtrl_eq]; rfl
  have hGY : uᵀ * Y * Yᵀ * u = d₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have huP : uᵀ * repPerp M = uᵀ := by
      simpa [Matrix.transpose_mul, repPerp_transpose] using congrArg Matrix.transpose horth.1
    have hEq : uᵀ * Y * Yᵀ * u = uᵀ * S * u := by
      calc uᵀ * Y * Yᵀ * u = (uᵀ * repPerp M) * Y * Yᵀ * (repPerp M * u) := by rw [huP, horth.1]
      _ = uᵀ * S * u := by simp only [S, Matrix.mul_assoc]
    rw [hEq, hU.firstCols_transpose_mul_S_mul_firstCols hm]; ext a b; fin_cases a; fin_cases b
    simp [d₀]
  set Est := ruvWHat le_rfl U hm Y * ruvAlphaHat U hm Y
  have huEst : uᵀ * Est = uᵀ * Y := by
    rw [show Est = ruvWHat le_rfl U hm Y * ruvAlphaHat U hm Y from rfl, ruvWHat_eq,
      ruvAlphaHat_eq', hYc]
    change uᵀ * (centeringPerp m * Y * Yᵀ * u * (uᵀ * Y * Yᵀ * u)⁻¹ * (uᵀ * Y)) = uᵀ * Y
    have hunit : IsUnit (uᵀ * Y * Yᵀ * u).det := by rw [hGY, Matrix.det_fin_one]; simp [hd₀_pos.ne']
    calc uᵀ * (centeringPerp m * Y * Yᵀ * u * (uᵀ * Y * Yᵀ * u)⁻¹ * (uᵀ * Y))
        = ((uᵀ * centeringPerp m) * Y * Yᵀ * u * (uᵀ * Y * Yᵀ * u)⁻¹) * (uᵀ * Y) := by
          simp only [Matrix.mul_assoc]
      _ = uᵀ * Y := by rw [hu_cent, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have huY_sq : ‖uᵀ * Y‖ ^ 2 = d₀ := by
    rw [← l2_opNorm_mul_transpose_self, show (uᵀ * Y) * (uᵀ * Y)ᵀ = uᵀ * Y * Yᵀ * u by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc], hGY,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd₀_pos, opNorm_one_fin_one, mul_one]
  have hu_norm : ‖uᵀ‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← l2_opNorm_transpose_mul_self, Matrix.isOrthonormalCols_iff.mp
        (hU.isOrthonormalCols_firstCols hm), opNorm_one_fin_one]
    rw [l2_opNorm_transpose]; nlinarith [norm_nonneg u]
  have hEst_le := (l2_opNorm_mul_le uᵀ Est).trans_eq (by rw [hu_norm, one_mul])
  rw [huEst] at hEst_le
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hEst_le 2, norm_nonneg B, norm_nonneg Est]

private lemma pairMap_repPerp_rademacher_ge (idx : ℕ) (s n : ℕ → ℕ)
    (hs : Tendsto (fun q ↦ (s q : ℝ)) atTop atTop) (hs_pos : ∀ q, 0 < s q) (hn : ∀ q, 0 < n q) :
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      (s q : ℝ) ≤ 2 * ‖repPerp (pairMap (s q)) * rademacherMatrixSlice idx (2 * s q) (n q) ω‖ ^ 2 :=
  by
  let j₀ : ∀ q, Fin (n q) := fun q ↦ ⟨0, hn q⟩
  let i₀ : ∀ q, Fin (s q) → Fin (2 * s q) := fun _ r ↦ ⟨2 * r.1, by omega⟩
  let i₁ : ∀ q, Fin (s q) → Fin (2 * s q) := fun _ r ↦ ⟨2 * r.1 + 1, by omega⟩
  let X : ∀ q, Fin (s q) → RademacherArraySpace → ℝ := fun q r ω ↦
    rademacherMatrixSlice idx (2 * s q) (n q) ω (i₀ q r) (j₀ q) *
      rademacherMatrixSlice idx (2 * s q) (n q) ω (i₁ q r) (j₀ q)
  have hX_meas : ∀ q r, Measurable (X q r) := fun _ _ ↦ by
    dsimp only [X]; simp_rw [rademacherMatrixSlice_apply]
    exact (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hX_sq : ∀ q r, ∀ᵐ ω ∂rademacherArrayMeasure, (X q r ω) ^ 2 = 1 := fun q r ↦ by
    filter_upwards [ae_sq_rademacherMatrixSlice_eq_one idx (2 * s q) (n q) (i₀ q r) (j₀ q),
      ae_sq_rademacherMatrixSlice_eq_one idx (2 * s q) (n q) (i₁ q r) (j₀ q)] with ω h0 h1
    dsimp only [X]; rw [mul_pow, h0, h1, mul_one]
  have hXX_int : ∀ q r₁ r₂, Integrable (fun ω ↦ X q r₁ ω * X q r₂ ω) rademacherArrayMeasure :=
    fun q r₁ r₂ ↦ Integrable.of_bound ((hX_meas q r₁).mul (hX_meas q r₂)).aestronglyMeasurable 1 <|
      by filter_upwards [hX_sq q r₁, hX_sq q r₂] with ω h1 h2
         rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, mul_pow, h1, h2]; norm_num
  have hX_mean : ∀ q r, ∫ ω, X q r ω ∂rademacherArrayMeasure = 0 := fun q r ↦ by
    have hZ := isStandardizedFourthMomentMatrix_rademacherMatrixSlice idx (2 * s q) (n q)
    have hne : (i₀ q r, j₀ q) ≠ (i₁ q r, j₀ q) := fun h ↦ by
      have hv := congrArg Fin.val (Prod.mk.inj h).1; dsimp [i₀, i₁] at hv; omega
    dsimp only [X]
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (hZ.iIndepFun.indepFun hne)
      (hZ.integrable_entry _ _).aestronglyMeasurable
      (hZ.integrable_entry _ _).aestronglyMeasurable, hZ.integral_entry, zero_mul]
  have hX_cross : ∀ q r₁ r₂, r₁ ≠ r₂ → ∫ ω, X q r₁ ω * X q r₂ ω ∂rademacherArrayMeasure = 0 :=
    fun q r₁ r₂ hne ↦ by
      have hZ := isStandardizedFourthMomentMatrix_rademacherMatrixSlice idx (2 * s q) (n q)
      let S₁ : Finset (Fin (2 * s q) × Fin (n q)) := {(i₀ q r₁, j₀ q), (i₁ q r₁, j₀ q)}
      let S₂ : Finset (Fin (2 * s q) × Fin (n q)) := {(i₀ q r₂, j₀ q), (i₁ q r₂, j₀ q)}
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        have hr_ne : r₁.1 ≠ r₂.1 := fun hv ↦ hne (Fin.ext hv)
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with heq | heq <;>
          (have hv := congrArg Fin.val (Prod.mk.inj heq).1; dsimp [i₀, i₁] at hv; omega)
      have hind := hZ.iIndepFun.indepFun_finset₀ S₁ S₂ hdisj (fun p ↦ hZ.aemeasurable_entry p.1 p.2)
      let ψ₁ : (S₁ → ℝ) → ℝ :=
        fun v ↦ v ⟨(i₀ q r₁, j₀ q), by simp [S₁]⟩ * v ⟨(i₁ q r₁, j₀ q), by simp [S₁]⟩
      let ψ₂ : (S₂ → ℝ) → ℝ :=
        fun v ↦ v ⟨(i₀ q r₂, j₀ q), by simp [S₂]⟩ * v ⟨(i₁ q r₂, j₀ q), by simp [S₂]⟩
      have hindX : IndepFun (X q r₁) (X q r₂) rademacherArrayMeasure :=
        hind.comp (φ := ψ₁) (ψ := ψ₂) ((measurable_pi_apply _).mul (measurable_pi_apply _))
          ((measurable_pi_apply _).mul (measurable_pi_apply _))
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hindX
        (hX_meas q r₁).aestronglyMeasurable (hX_meas q r₂).aestronglyMeasurable,
        hX_mean q r₁, zero_mul]
  have hsum_bigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ∑ r : Fin (s q), X q r ω) (fun q ↦ Real.sqrt (s q : ℝ)) := by
    refine isBigOInProb_of_second_moment_le (C := 1) (Eventually.of_forall fun q ↦ ?_)
      (Eventually.of_forall fun q ↦ ?_)
    · simp_rw [sq, Finset.sum_mul_sum]
      exact integrable_finsetSum _ fun r₁ _ ↦ integrable_finsetSum _ fun r₂ _ ↦ hXX_int q r₁ r₂
    · simp_rw [sq, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun r₁ _ ↦ integrable_finsetSum _ fun r₂ _ ↦ hXX_int q r₁ r₂]
      simp_rw [integral_finsetSum _ fun r₂ _ ↦ hXX_int q _ r₂]
      have h1 : ∀ r₁ : Fin (s q), ∑ r₂ : Fin (s q),
          ∫ ω, X q r₁ ω * X q r₂ ω ∂rademacherArrayMeasure = 1 := fun r₁ ↦ by
        rw [Finset.sum_eq_single r₁ (fun r₂ _ hr ↦ hX_cross q r₁ r₂ hr.symm)
          (fun h ↦ absurd (Finset.mem_univ r₁) h)]
        simp_rw [← sq]; rw [integral_congr_ae (hX_sq q r₁)]; simp
      simp_rw [h1]; simp [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hsum_littleO : IsLittleOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ∑ r : Fin (s q), X q r ω) (fun q ↦ (s q : ℝ)) := by
    refine IsBigOInProb.mul_tendsto_zero (a := fun q ↦ (Real.sqrt (s q : ℝ))⁻¹) ?_
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs))
    refine hsum_bigO.mono (Eventually.of_forall fun q ↦ ?_) (C := 1)
    have hp : 0 < Real.sqrt (s q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hs_pos q))
    rw [one_mul, (inv_mul_eq_iff_eq_mul₀ hp.ne').mpr (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm]
  have hsmall := hsum_littleO.withProbTendstoOne_le (δ := 1 / 2) (by norm_num)
  have hae_prob := withProb_of_ae fun q ↦
    ae_all_iff.mpr fun i ↦ ae_sq_rademacherMatrixSlice_eq_one idx (2 * s q) (n q) i (j₀ q)
  refine (hsmall.and hae_prob).mono (Eventually.of_forall fun q ω ⟨hsum_le, hsq1⟩ ↦ ?_)
  let E := rademacherMatrixSlice idx (2 * s q) (n q) ω
  set u := repPerp (pairMap (s q)) * E
  have hdiff_eq : ∀ r : Fin (s q), u (i₀ q r) (j₀ q) - u (i₁ q r) (j₀ q) =
      E (i₀ q r) (j₀ q) - E (i₁ q r) (j₀ q) := fun r ↦ by
    have hPM : (repProj (pairMap (s q)) * E) (i₀ q r) (j₀ q) =
        (repProj (pairMap (s q)) * E) (i₁ q r) (j₀ q) := by
      rw [repProj_eq, Matrix.mul_assoc, Matrix.mul_assoc]
      simp only [Matrix.mul_apply, pairMap, Matrix.of_apply]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [show (⟨(i₀ q r).1 / 2, by omega⟩ : Fin (s q)) = r from
          Fin.ext (by change (2 * r.1) / 2 = r.1; omega),
        show (⟨(i₁ q r).1 / 2, by omega⟩ : Fin (s q)) = r from
          Fin.ext (by change (2 * r.1 + 1) / 2 = r.1; omega)]
    simp only [u, repPerp_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hPM]; ring
  have hpair_sq : ∑ r : Fin (s q), (E (i₀ q r) (j₀ q) - E (i₁ q r) (j₀ q)) ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
    have hcol := col_sq_le_opNorm_sq u (j₀ q)
    have hsum_u := sum_fin_two_mul (s := s q) (fun i ↦ (u i (j₀ q)) ^ 2)
    have hle_u : ∑ r : Fin (s q), (u (i₀ q r) (j₀ q) - u (i₁ q r) (j₀ q)) ^ 2 ≤
        2 * ∑ r : Fin (s q), ((u (i₀ q r) (j₀ q)) ^ 2 + (u (i₁ q r) (j₀ q)) ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦
        by nlinarith [sq_nonneg (u (i₀ q r) (j₀ q) + u (i₁ q r) (j₀ q))]
    simp_rw [← hdiff_eq]; linarith
  have hterm : ∀ r : Fin (s q), (E (i₀ q r) (j₀ q) - E (i₁ q r) (j₀ q)) ^ 2 = 2 - 2 * X q r ω :=
    fun r ↦ by dsimp only [E, X]; nlinarith [hsq1 (i₀ q r), hsq1 (i₁ q r)]
  simp_rw [hterm] at hpair_sq
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hpair_sq
  rw [abs_of_nonneg (a := (s q : ℝ)) (Nat.cast_nonneg _)] at hsum_le
  linarith [le_abs_self (∑ r, X q r ω)]

/-- Under all stated Theorem 1 assumptions, `ApproxUnwantedVariation` fails if `m / (λ_m n) → ∞`. -/
theorem not_approxUnwantedVariation_thm1Counterexample
    (U : ∀ q, RademacherArraySpace → Matrix (Fin (thm1CeAssays q)) (Fin (thm1CeAssays q)) ℝ)
    (d : ∀ q, RademacherArraySpace → Fin (thm1CeAssays q) → ℝ)
    (hU : ∀ q ω, IsRuvEigendecomp
      (repPerp (thm1CeM q) * thm1CeY q ω * (thm1CeY q ω)ᵀ * repPerp (thm1CeM q)) (U q ω) (d q ω)) :
    ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ruvWHat le_rfl (U q ω) (thm1Ce_one_le_assays q) (thm1CeY q ω) *
          ruvAlphaHat (U q ω) (thm1Ce_one_le_assays q) (thm1CeY q ω))
        (fun q ω ↦ thm1CeW q * thm1CeAlpha q ω) := by
  intro happrox; rw [approxUnwantedVariation_def] at happrox
  have halpha_norm : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun (q : ℕ) ω ↦
      ‖thm1CeW q * thm1CeAlpha q ω‖ = (q + 2 : ℝ) ^ 2 :=
    withProb_of_ae fun q ↦ by
      filter_upwards [ae_all_iff.mpr fun j ↦
        ae_sq_rademacherMatrixSlice_eq_one 0 1 (thm1CeGenes q) 0 j] with ω hω
      have haat : thm1CeAlpha q ω * (thm1CeAlpha q ω)ᵀ =
          (thm1CeGenes q : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b; fin_cases a; fin_cases b
        change ∑ j : Fin (thm1CeGenes q), rademacherMatrixSlice 0 1 (thm1CeGenes q) ω 0 j *
          rademacherMatrixSlice 0 1 (thm1CeGenes q) ω 0 j = (thm1CeGenes q : ℝ) * 1
        simp_rw [← sq, hω]; simp
      have hW_sq : ‖thm1CeW q‖ ^ 2 = (q + 2 : ℝ) ^ 2 :=
        (lambdaMaxTotal_eq_sq_l2_opNorm Nat.one_pos _).symm.trans
          ((pairAlt_props _ _).2.2.2.2.trans (thm1CeW_scale q))
      have hsq : ‖thm1CeW q * thm1CeAlpha q ω‖ ^ 2 = ((q + 2 : ℝ) ^ 2) ^ 2 := by
        rw [← l2_opNorm_mul_transpose_self, show (thm1CeW q * thm1CeAlpha q ω) *
            (thm1CeW q * thm1CeAlpha q ω)ᵀ =
            thm1CeW q * (thm1CeAlpha q ω * (thm1CeAlpha q ω)ᵀ) * (thm1CeW q)ᵀ by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc], haat, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _), l2_opNorm_mul_transpose_self, hW_sq]
        dsimp only [thm1CeGenes]; push_cast; ring
      nlinarith [norm_nonneg (thm1CeW q * thm1CeAlpha q ω),
        show (0 : ℝ) ≤ (q + 2 : ℝ) ^ 2 by positivity]
  have hs_lim : Tendsto (fun q ↦ (thm1CeSamples q : ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun q : ℕ ↦ (q : ℝ)) (fun q ↦ by
      have h1 : q ≤ (q + 2) ^ 6 := (by omega : q ≤ q + 2).trans (le_self_pow₀ (by omega) (by omega))
      dsimp only [thm1CeSamples]; exact_mod_cast (by omega : q ≤ 2 * (q + 2) ^ 6))
      tendsto_natCast_atTop_atTop
  have heps_prob : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun (q : ℕ) ω ↦
      (thm1CeSamples q : ℝ) ≤ 2 * ‖repPerp (thm1CeM q) * thm1CeEps q ω‖ ^ 2 :=
    pairMap_repPerp_rademacher_ge 1 thm1CeSamples thm1CeGenes hs_lim
      (fun _ ↦ by dsimp [thm1CeSamples]; positivity) (fun _ ↦ by dsimp [thm1CeGenes]; positivity)
  have hfalse : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop
      (fun (_ : ℕ) (_ : RademacherArraySpace) ↦ False) := by
    refine ((happrox (1 / 2) (by norm_num)).and (heps_prob.and halpha_norm)).mono ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq ω ⟨herr, heps_sq, hwa⟩
    have heps : (q + 2 : ℝ) ^ 3 ≤ ‖repPerp (thm1CeM q) * thm1CeEps q ω‖ := by
      rw [show (thm1CeSamples q : ℝ) = 2 * ((q + 2 : ℝ) ^ 3) ^ 2 by
        dsimp only [thm1CeSamples]; push_cast; ring] at heps_sq
      nlinarith [norm_nonneg (repPerp (thm1CeM q) * thm1CeEps q ω),
        show (0 : ℝ) ≤ (q + 2 : ℝ) ^ 3 by positivity]
    have hPW : repPerp (thm1CeM q) * thm1CeW q = thm1CeW q := by
      have hMW : (thm1CeM q)ᵀ * thm1CeW q = 0 := (pairAlt_props _ _).2.1
      rw [repPerp_eq, Matrix.sub_mul, Matrix.one_mul, repProj_eq, Matrix.mul_assoc,
        Matrix.mul_assoc, hMW, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
    have hPY : repPerp (thm1CeM q) * thm1CeEps q ω + thm1CeW q * thm1CeAlpha q ω =
        repPerp (thm1CeM q) * thm1CeY q ω := by
      rw [add_comm]; simp only [thm1CeY, Matrix.mul_add, ← Matrix.mul_assoc, hPW]
    have htri := norm_le_norm_add_norm_sub' (repPerp (thm1CeM q) * thm1CeEps q ω)
      (-(thm1CeW q * thm1CeAlpha q ω))
    rw [sub_neg_eq_add, norm_neg, hPY, hwa] at htri
    have hq_ge : (3 : ℝ) ≤ (q + 2 : ℝ) := by exact_mod_cast (by omega : 3 ≤ q + 2)
    have hpos : 0 < ‖repPerp (thm1CeM q) * thm1CeY q ω‖ := by
      nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < q + 2)]
    have hEst_lb := opNorm_repPerp_mul_le_opNorm_ruvEst (thm1Ce_one_le_assays q)
      (isMappingMatrix_thm1CeM q) (thm1CeY q ω) (hU q ω) hpos
    have hsub_lb := norm_sub_norm_le
      (ruvWHat le_rfl (U q ω) (thm1Ce_one_le_assays q) (thm1CeY q ω) *
        ruvAlphaHat (U q ω) (thm1Ce_one_le_assays q) (thm1CeY q ω)) (thm1CeW q * thm1CeAlpha q ω)
    rw [hwa] at herr hsub_lb; nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < q + 2)]
  rw [withProbTendstoOne_def] at hfalse
  rw [show (fun _ : ℕ ↦ rademacherArrayMeasure.real {ω : RademacherArraySpace | ¬ False}) =
      fun _ ↦ (1 : ℝ) by ext _; simp] at hfalse
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hfalse)

/-- Existence of an ordered eigendecomposition `(U, d)` failing `ApproxUnwantedVariation`. -/
theorem exists_eigendecomp_not_approxUnwantedVariation_thm1Counterexample :
    ∃ (U : ∀ q, RademacherArraySpace → Matrix (Fin (thm1CeAssays q)) (Fin (thm1CeAssays q)) ℝ)
      (d : ∀ q, RademacherArraySpace → Fin (thm1CeAssays q) → ℝ),
      (∀ q ω, IsRuvEigendecomp
        (repPerp (thm1CeM q) * thm1CeY q ω * (thm1CeY q ω)ᵀ * repPerp (thm1CeM q))
        (U q ω) (d q ω)) ∧
      ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvWHat le_rfl (U q ω) (thm1Ce_one_le_assays q) (thm1CeY q ω) *
            ruvAlphaHat (U q ω) (thm1Ce_one_le_assays q) (thm1CeY q ω))
          (fun q ω ↦ thm1CeW q * thm1CeAlpha q ω) := by
  have hex : ∀ q ω, ∃ p : Matrix (Fin (thm1CeAssays q)) (Fin (thm1CeAssays q)) ℝ ×
      (Fin (thm1CeAssays q) → ℝ), IsRuvEigendecomp
      (repPerp (thm1CeM q) * thm1CeY q ω * (thm1CeY q ω)ᵀ * repPerp (thm1CeM q)) p.1 p.2 :=
    fun q ω ↦ by
      have hpsd : (repPerp (thm1CeM q) * thm1CeY q ω * (thm1CeY q ω)ᵀ *
          repPerp (thm1CeM q)).PosSemidef := by
        simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
          posSemidef_mul_transpose (repPerp (thm1CeM q) * thm1CeY q ω)
      obtain ⟨U₀, hU₀⟩ := exists_isRuvEigendecomp hpsd.isHermitian; exact ⟨(U₀, _), hU₀⟩
  choose p hp using hex
  exact ⟨fun q ω ↦ (p q ω).1, fun q ω ↦ (p q ω).2, hp,
    not_approxUnwantedVariation_thm1Counterexample _ _ hp⟩

/-! ### 2. Counterexample 2: Rank Deficiency When `n_c < m` or `n_c < k` -/

/-- When `n_c < m`, `ξ_c ξ_cᵀ` has rank `≤ n_c`, `det = 0`, is not `PosDef`, and has no inverse
square root `S` with `S (ξ_c ξ_cᵀ) S = I_m`. -/
theorem not_posDef_mul_transpose_of_cols_lt {m n_c : ℕ} (h : n_c < m)
    (ξ_c : Matrix (Fin m) (Fin n_c) ℝ) :
    (ξ_c * ξ_cᵀ).rank ≤ n_c ∧ (ξ_c * ξ_cᵀ).det = 0 ∧ ¬ (ξ_c * ξ_cᵀ).PosDef ∧
    ¬ ∃ S : Matrix (Fin m) (Fin m) ℝ, S * (ξ_c * ξ_cᵀ) * S = 1 := by
  have hdet : (ξ_c * ξ_cᵀ).det = 0 := by
    by_contra hne
    have hrm := Matrix.rank_of_isUnit (ξ_c * ξ_cᵀ)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    have hle := (Matrix.rank_mul_le_left ξ_c ξ_cᵀ).trans (Matrix.rank_le_width ξ_c)
    rw [Fintype.card_fin] at hrm; omega
  refine ⟨(Matrix.rank_mul_le_left ξ_c ξ_cᵀ).trans (Matrix.rank_le_width ξ_c), hdet,
    fun hpd ↦ by linarith [hpd.det_pos], fun ⟨S, hS⟩ ↦ zero_ne_one (α := ℝ) ?_⟩
  simpa [Matrix.det_mul, hdet] using congrArg Matrix.det hS

/-- When `n_c < k`, `U_kᵀ Y_c Y_cᵀ U_k` has rank `≤ n_c`, `det = 0`, and is not `PosDef`. -/
theorem not_posDef_gram_of_cols_lt {m n_c k : ℕ} (h : n_c < k)
    (U_k : Matrix (Fin m) (Fin k) ℝ) (Y_c : Matrix (Fin m) (Fin n_c) ℝ) :
    (U_kᵀ * Y_c * Y_cᵀ * U_k).rank ≤ n_c ∧ (U_kᵀ * Y_c * Y_cᵀ * U_k).det = 0 ∧
    ¬ (U_kᵀ * Y_c * Y_cᵀ * U_k).PosDef := by
  rw [show U_kᵀ * Y_c * Y_cᵀ * U_k = (U_kᵀ * Y_c) * (U_kᵀ * Y_c)ᵀ by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
  obtain ⟨hr, hd, hnp, _⟩ := not_posDef_mul_transpose_of_cols_lt h (U_kᵀ * Y_c); exact ⟨hr, hd, hnp⟩

/-- When `n_c < k` (`k = m - s > n_c`), the `k × k` Gram matrix is singular and `ruvWHat = 0`. -/
theorem singular_gram_and_ruvWHat_eq_zero_of_negControls_lt_k {m n n_c k : ℕ} (hlt : n_c < k)
    (hnc : n_c ≤ n) (hk : k ≤ m) (U : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    let Yc := negControlSubmatrix hnc Y; let Uk := firstCols U hk
    (Ukᵀ * Yc * Ycᵀ * Uk).rank ≤ n_c ∧ (Ukᵀ * Yc * Ycᵀ * Uk).det = 0 ∧
    ¬ (Ukᵀ * Yc * Ycᵀ * Uk).PosDef ∧ ruvWHat hnc U hk Y = 0 := by
  intro Yc Uk; obtain ⟨hr, hd, hnp⟩ := not_posDef_gram_of_cols_lt hlt Uk Yc
  refine ⟨hr, hd, hnp, ?_⟩
  rw [ruvWHat_eq]; change centeringPerp m * Yc * Ycᵀ * Uk * (Ukᵀ * Yc * Ycᵀ * Uk)⁻¹ = 0
  rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hd]; exact not_isUnit_zero), Matrix.mul_zero]

/-! ### 3. Counterexample 3: Failure of Automatic Centering `1_mᵀ W = 0` Under PRPS Stacking -/

/-- Averaging matrix `A_a : Matrix (Fin 2) (Fin 4) ℝ` averaging `{0, 1}` and `{0, 2}`. -/
noncomputable def prpsUncenteredAa : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun g i ↦
  if (g.1 = 0 ∧ (i.1 = 0 ∨ i.1 = 1)) ∨ (g.1 = 1 ∧ (i.1 = 0 ∨ i.1 = 2)) then (1 / 2 : ℝ) else 0
/-- Centered original-assay factor vector `W_0 = [1, 1, -1, -1]ᵀ` (`1_4ᵀ W_0 = 0`). -/
def prpsUncenteredW0 : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 < 2 then 1 else -1
/-- Stacked `6 × 4` PRPS expansion operator `[A_a; I_4]`. -/
noncomputable def prpsUncenteredStack : Matrix (Fin 6) (Fin 4) ℝ := Matrix.of fun i j ↦
  if h : i.1 < 2 then prpsUncenteredAa ⟨i.1, h⟩ j else if i.1 - 2 = j.1 then 1 else 0
/-- Combined `6 × 1` PRPS factor vector `W = [A_a; I_4] W_0`. -/
noncomputable def prpsUncenteredW : Matrix (Fin 6) (Fin 1) ℝ :=
  prpsUncenteredStack * prpsUncenteredW0

/-- Even if `1_4ᵀ W_0 = 0` and `A_a 1_4 = 1_2`, `W = [A_a; I_4] W_0` fails `1_6ᵀ W = 0`. -/
theorem prpsUncentered_not_centered :
    (onesCol 4)ᵀ * prpsUncenteredW0 = 0 ∧ prpsUncenteredAa * onesCol 4 = onesCol 2 ∧
    (onesCol 6)ᵀ * prpsUncenteredW ≠ 0 ∧ centeringPerp 6 * prpsUncenteredW ≠ prpsUncenteredW := by
  have h1W_ne : (onesCol 6)ᵀ * prpsUncenteredW ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, onesCol_eq, prpsUncenteredW,
      prpsUncenteredStack, prpsUncenteredAa, prpsUncenteredW0, Matrix.of_apply,
      Fin.sum_univ_six, Fin.sum_univ_four, Matrix.zero_apply] at hval; norm_num at hval
  refine ⟨by ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, onesCol_eq,
      prpsUncenteredW0, Fin.sum_univ_four],
    by ext g b; fin_cases g <;> fin_cases b <;>
      simp [Matrix.mul_apply, onesCol_eq, prpsUncenteredAa, Fin.sum_univ_four] <;> norm_num,
    h1W_ne, fun hP ↦ h1W_ne ?_⟩
  calc (onesCol 6)ᵀ * prpsUncenteredW
      = ((centeringPerp 6)ᵀ * onesCol 6)ᵀ * prpsUncenteredW := by
        nth_rw 1 [← hP]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = 0 := by rw [centeringPerp_transpose, centeringPerp_mul_onesCol (by omega : 0 < 6),
      Matrix.transpose_zero, Matrix.zero_mul]

end Papers.arxiv_2310_01918
