module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00032.OnlineMDP

/-!
# Controlled Markov Dynamics of Online Bayesian Dynamic Inference

This module formalizes prefix-invariance properties and Lemma 7 (`lm:controlled_MC_onLDI`) of
`arXiv:2301.00032v1` (*Bayesian Learning for Dynamic Inference*, Aolin Xu and Peng Guan), showing
that the augmented belief-observation state $(\pi_i, X_i)_{i=1}^n$ evolves as a controlled Markov
chain driven by the estimates $\widehat{Y}_i$.

## Source correspondence

* `BL_DI_v1.tex`, Section 4.1.2 (`lm:controlled_MC_onLDI`, lines 643–650) and Appendix I
  (`appd:lm:controlled_MC_onLDI`, lines 1079–1107).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-! ### Measure-theoretic and prefix-projection helpers -/

section MeasureHelpers

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

private def takeOnlineSample {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ω : OnlineSample W X Y YHat n) : OnlineSample W X Y YHat k :=
  (ω.1, fun j : Fin k ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)

@[fun_prop]
private lemma measurable_takeOnlineSample {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Measurable (takeOnlineSample (W := W) (X := X) (Y := Y) (YHat := YHat) k hk) :=
  measurable_fst.prodMk <| Measurable.of_eval fun j : Fin k ↦
    (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin n)).comp measurable_snd

private lemma map_takeOnlineSample_onlineMeasure {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (takeOnlineSample k hk) =
      onlineMeasure P_W P_X1 P_YXW (ψ.take k hk)
        (fun j : Fin (k - 1) ↦
          K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right hk 1)⟩) :=
  map_take_onlineMeasure k hk P_W P_X1 P_YXW ψ K_X

private def snocTriple {m : ℕ} (p : OnlineSample W X Y YHat m × (X × Y × YHat)) :
    OnlineSample W X Y YHat (m + 1) :=
  (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2)

@[fun_prop]
private lemma measurable_snocTriple {m : ℕ} :
    Measurable (snocTriple (W := W) (X := X) (Y := Y) (YHat := YHat) (m := m)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval ?_)
  refine Fin.lastCases (by simp [measurable_snd]) fun j ↦ ?_
  simp only [Fin.snoc_castSucc]
  exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

private lemma map_prodMap_compProd {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A C) [IsMarkovKernel κ] (η : Kernel B D) [IsMarkovKernel η]
    {f : A → B} {g : C → D} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ a, (κ a).map g = η (f a)) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ η := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  ext s hs
  rw [Measure.map_apply (hf.prodMap hg) hs, Measure.compProd_apply (hs.preimage (hf.prodMap hg)),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  refine lintegral_congr fun a ↦ ?_
  rw [← hfg a, Measure.map_apply hg (hs.preimage measurable_prodMk_left)]; rfl

private lemma condExp_indicator_eq_of_compProd_comap {Ω MSpace USpace BSpace VSpace : Type*}
    [mΩ : MeasurableSpace Ω] [mM : MeasurableSpace MSpace] [mU : MeasurableSpace USpace]
    [mB : MeasurableSpace BSpace] [MeasurableSpace VSpace] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → MSpace} {U : Ω → USpace} {V : Ω → VSpace}
    {φ : USpace → BSpace} (hU : Measurable U) (hV : Measurable V) (hφ : Measurable φ)
    (κ : Kernel BSpace VSpace) [IsMarkovKernel κ]
    (hκ : (P.map U) ⊗ₘ κ.comap φ hφ = P.map (fun ω ↦ (U ω, V ω)))
    (hm_low : mB.comap (φ ∘ U) ≤ mM.comap M) (hm_high : mM.comap M ≤ mU.comap U)
    {S : Set VSpace} (hS : MeasurableSet S) :
    P⟦V ⁻¹' S | mM.comap M⟧ =ᵐ[P] fun ω ↦ (κ (φ (U ω))).real S := by
  have hmU : mU.comap U ≤ mΩ := hU.comap_le
  have hmM : mM.comap M ≤ mΩ := hm_high.trans hmU
  let g : Ω → ℝ := fun ω ↦ (κ (φ (U ω))).real S
  have hg_mM : StronglyMeasurable[mM.comap M] g :=
    ((((Kernel.measurable_coe κ hS).comp
      (Measurable.of_comap_le le_rfl)).ennreal_toReal).stronglyMeasurable).mono hm_low
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_mM.mono hmM).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  have hce_U : g =ᵐ[P] P⟦V ⁻¹' S | mU.comap U⟧ := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmU
      ((integrable_const (1 : ℝ)).indicator (hV hS)) (fun _ _ _ ↦ hg_int.integrableOn) ?_
      (hg_mM.mono hm_high).aestronglyMeasurable
    rintro s ⟨C, hC, rfl⟩ _
    have hlin : ∫⁻ ω in U ⁻¹' C, (κ.comap φ hφ) (U ω) S ∂P =
        (P.map (fun ω ↦ (U ω, V ω))) (C ×ˢ S) := by
      rw [← hκ, Measure.compProd_apply_prod hC hS, Measure.restrict_map hU hC,
        lintegral_map (Kernel.measurable_coe (κ.comap φ hφ) hS) hU]
    have h1 : ∫ ω in U ⁻¹' C, g ω ∂P = (P.map (fun ω ↦ (U ω, V ω))).real (C ×ˢ S) := by
      rw [measureReal_def, ← hlin]
      exact integral_toReal
        (Measurable.aemeasurable ((Kernel.measurable_coe κ hS).comp (hφ.comp hU)))
        (Eventually.of_forall fun ω ↦ measure_lt_top (κ (φ (U ω))) S)
    rw [h1, integral_indicator_const _ (hV hS), smul_eq_mul, mul_one,
      measureReal_restrict_apply (hV hS), measureReal_def,
      Measure.map_apply (hU.prodMk hV) (hC.prod hS), mk_preimage_prod, inter_comm]; rfl
  exact (condExp_condExp_of_le hm_high hmU).symm.trans
    ((condExp_congr_ae hce_U.symm).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmM hg_mM hg_int)))

private lemma integrable_of_meas_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma abs_integral_markov_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact hC x)).trans (by simp)

end MeasureHelpers

/-! ### Round evaluation and strategy-prefix invariance -/

section PrefixInvariance

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Under `onlineMeasure`, `onlineYHat i ω` agrees almost everywhere with
`ψ.estimator i (Z^{i-1}(ω), YHat^{i-1}(ω), X_i(ω))`. -/
theorem onlineYHat_ae_eq_estimator [StandardBorelSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n) :
    (fun ω ↦ onlineYHat i ω) =ᵐ[onlineMeasure P_W P_X1 P_YXW ψ K_X]
      fun ω ↦ ψ.estimator i
        (onlineZPrefix i ω, fun j : Fin i.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω,
          onlineX i ω) := by
  filter_upwards [onlineYHat_ae_eq_onlineEstFromZ P_W P_X1 P_YXW ψ K_X] with ω hω
  have htake := congr_fun (onlineEstFromZ_take (i.1 + 1) i.2 ψ (onlineZAll ω)) (Fin.last i.1)
  have hi_eq : (⟨(Fin.last i.1).1, Nat.lt_of_lt_of_le (Fin.last i.1).2 i.2⟩ : Fin n) = i :=
    Fin.ext rfl
  rw [hi_eq] at htake
  rw [congr_fun hω i, ← htake, onlineEstFromZ_succ, Fin.snoc_last]
  have hinit : (ψ.take (i.1 + 1) i.2).init = ψ.take i.1 (Nat.le_of_lt i.2) := by ext r p; simp
  have hz : Fin.init (fun j : Fin (i.1 + 1) ↦
      onlineZAll ω ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩) = onlineZPrefix i ω := by
    funext j; simp [Fin.init_def]
  have hprev := onlineEstFromZ_take i.1 (Nat.le_of_lt i.2) ψ (onlineZAll ω)
  have hz' : (fun j : Fin i.1 ↦
      onlineZAll ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt i.2)⟩) = onlineZPrefix i ω := by
    funext j; simp
  have hy : (fun j : Fin i.1 ↦
      onlineEstFromZ ψ (onlineZAll ω) ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt i.2)⟩) =
      fun j : Fin i.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω := by
    funext j; exact (congr_fun hω ⟨j.1, Nat.lt_trans j.2 i.2⟩).symm
  rw [hz'] at hprev
  rw [hinit, OnlineStrategy.take_estimator, hz, hprev, hy]
  congr 1; exact Prod.ext rfl (Prod.ext rfl (by simp))

private def onlineCondPrefix {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    (Fin i.1 → X × Y) × (Fin i.1 → YHat) × X :=
  (onlineZPrefix i ω, fun j : Fin i.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω, onlineX i ω)

@[fun_prop]
private lemma measurable_onlineCondPrefix {n : ℕ} (i : Fin n) :
    Measurable (onlineCondPrefix (W := W) (X := X) (Y := Y) (YHat := YHat) i) :=
  (measurable_onlineZPrefix i).prodMk
    ((Measurable.of_eval fun j : Fin i.1 ↦
      measurable_onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩).prodMk (measurable_onlineX i))

private lemma map_onlineCondPrefix_eq_aux {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n) :
    let K_i : Fin i.1 → Kernel (X × YHat) X :=
      fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right i.2 1)⟩
    let μ_prev := onlineMeasure P_W P_X1 P_YXW (ψ.take i.1 (Nat.le_of_lt i.2))
      (fun j : Fin (i.1 - 1) ↦ K_i ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le i.1 1)⟩)
    (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (onlineCondPrefix i) =
      (μ_prev ⊗ₘ onlineNextObsKernel P_X1 K_i).map
        (fun q : OnlineSample W X Y YHat i.1 × X ↦
          (onlineZAll q.1, fun j : Fin i.1 ↦ onlineYHat j q.1, q.2)) := by
  intro K_i μ_prev
  let proj_take : OnlineSample W X Y YHat (i.1 + 1) →
      (Fin i.1 → X × Y) × (Fin i.1 → YHat) × X := fun u ↦
    (onlineZPrefix (Fin.last i.1) u, fun j : Fin i.1 ↦ onlineYHat j.castSucc u,
      onlineX (Fin.last i.1) u)
  have hproj_take : Measurable proj_take := (measurable_onlineZPrefix _).prodMk
    ((Measurable.of_eval fun j : Fin i.1 ↦ measurable_onlineYHat j.castSucc).prodMk
      (measurable_onlineX _))
  have hcomp_take : onlineCondPrefix (W := W) (X := X) (Y := Y) (YHat := YHat) i =
      proj_take ∘ takeOnlineSample (i.1 + 1) i.2 := by
    funext ω; refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) ?_) <;>
      simp [proj_take, takeOnlineSample, onlineCondPrefix]
  have hψ_init : (ψ.take (i.1 + 1) i.2).init = ψ.take i.1 (Nat.le_of_lt i.2) := by ext r p; simp
  have h_out : Measurable (fun q : OnlineSample W X Y YHat i.1 × X ↦
      (onlineZAll q.1, fun j : Fin i.1 ↦ onlineYHat j q.1, q.2)) :=
    (measurable_onlineZAll.comp measurable_fst).prodMk
      ((Measurable.of_eval fun j : Fin i.1 ↦
        (measurable_onlineYHat j).comp measurable_fst).prodMk measurable_snd)
  have hfac : proj_take ∘ snocTriple =
      (fun q : OnlineSample W X Y YHat i.1 × X ↦
        (onlineZAll q.1, fun j : Fin i.1 ↦ onlineYHat j q.1, q.2)) ∘ Prod.map id Prod.fst := by
    funext ⟨u, t⟩
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) ?_)
    · have hcs : (⟨j.1, Nat.lt_trans j.2 (Fin.last i.1).2⟩ : Fin (i.1 + 1)) = j.castSucc := rfl
      simp [proj_take, snocTriple, hcs]
    · simp [proj_take, snocTriple]
    · simp [proj_take, snocTriple]
  have _ : IsProbabilityMeasure μ_prev := by dsimp [μ_prev]; infer_instance
  have hfst := map_prodMap_compProd μ_prev
    (onlineStepKernel P_X1 K_i P_YXW ((ψ.take (i.1 + 1) i.2).estimator (Fin.last i.1))
      ((ψ.take (i.1 + 1) i.2).measurable_estimator (Fin.last i.1)))
    (onlineNextObsKernel P_X1 K_i) measurable_id measurable_fst fun u ↦ by
      rw [onlineStepKernel_apply, ← Measure.fst, Measure.fst_compProd]; rfl
  rw [Measure.map_id] at hfst
  rw [hcomp_take, ← Measure.map_map hproj_take (measurable_takeOnlineSample (i.1 + 1) i.2),
    map_takeOnlineSample_onlineMeasure (i.1 + 1) i.2 P_W P_X1 P_YXW ψ K_X,
    onlineMeasure_succ, hψ_init]
  change ((μ_prev ⊗ₘ onlineStepKernel P_X1 K_i P_YXW
    ((ψ.take (i.1 + 1) i.2).estimator (Fin.last i.1))
    ((ψ.take (i.1 + 1) i.2).measurable_estimator (Fin.last i.1))).map snocTriple).map
    proj_take = _
  rw [Measure.map_map hproj_take measurable_snocTriple, hfac,
    ← Measure.map_map h_out (measurable_id.prodMap measurable_fst), hfst]

/-- Two online strategies that agree on all rounds `< i` induce the exact same marginal
distribution of `(Z^{i-1}, YHat^{i-1}, X_i)`. -/
theorem map_onlineCondPrefix_eq_of_eq_lt {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ₁ ψ₂ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n)
    (h : ∀ j : Fin n, j.1 < i.1 → ψ₁.estimator j = ψ₂.estimator j) :
    (onlineMeasure P_W P_X1 P_YXW ψ₁ K_X).map
        (fun ω ↦ (onlineZPrefix i ω,
          fun j : Fin i.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω, onlineX i ω)) =
      (onlineMeasure P_W P_X1 P_YXW ψ₂ K_X).map
        (fun ω ↦ (onlineZPrefix i ω,
          fun j : Fin i.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω, onlineX i ω)) := by
  have htake : ψ₁.take i.1 (Nat.le_of_lt i.2) = ψ₂.take i.1 (Nat.le_of_lt i.2) := by
    ext j p; simp only [OnlineStrategy.take_estimator]
    exact congr_fun (h ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt i.2)⟩ j.2) p
  change (onlineMeasure P_W P_X1 P_YXW ψ₁ K_X).map (onlineCondPrefix i) =
    (onlineMeasure P_W P_X1 P_YXW ψ₂ K_X).map (onlineCondPrefix i)
  rw [map_onlineCondPrefix_eq_aux P_W P_X1 P_YXW ψ₁ K_X i,
    map_onlineCondPrefix_eq_aux P_W P_X1 P_YXW ψ₂ K_X i, htake]

/-- Two online strategies agreeing strictly before round `r` induce the exact same joint
marginal of `(Z^{j-1}, X_j, YHat_j)` for every round `j < r`. -/
theorem map_online_roundTuple_eq_of_eq_lt {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ₁ ψ₂ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] {j r : Fin n}
    (hj : j.1 < r.1) (h : ∀ k : Fin n, k.1 < r.1 → ψ₁.estimator k = ψ₂.estimator k) :
    (onlineMeasure P_W P_X1 P_YXW ψ₁ K_X).map
        (fun ω ↦ (onlineZPrefix j ω, onlineX j ω, onlineYHat j ω)) =
      (onlineMeasure P_W P_X1 P_YXW ψ₂ K_X).map
        (fun ω ↦ (onlineZPrefix j ω, onlineX j ω, onlineYHat j ω)) := by
  let proj_u : OnlineSample W X Y YHat (j.1 + 1) → (Fin j.1 → X × Y) × X × YHat := fun u ↦
    (onlineZPrefix (Fin.last j.1) u, onlineX (Fin.last j.1) u, onlineYHat (Fin.last j.1) u)
  have hproj_u : Measurable proj_u :=
    (measurable_onlineZPrefix _).prodMk ((measurable_onlineX _).prodMk (measurable_onlineYHat _))
  have hcomp : (fun ω : OnlineSample W X Y YHat n ↦
      (onlineZPrefix j ω, onlineX j ω, onlineYHat j ω)) =
      proj_u ∘ takeOnlineSample (j.1 + 1) j.2 := by
    funext ω
    refine Prod.ext (funext fun a ↦ ?_) (Prod.ext ?_ ?_) <;> simp [proj_u, takeOnlineSample]
  have htake : ψ₁.take (j.1 + 1) j.2 = ψ₂.take (j.1 + 1) j.2 := by
    ext k p; simp only [OnlineStrategy.take_estimator]
    exact congr_fun (h ⟨k.1, Nat.lt_of_lt_of_le k.2 j.2⟩ (Nat.lt_of_lt_of_le k.2 hj)) p
  rw [hcomp, ← Measure.map_map hproj_u (measurable_takeOnlineSample (j.1 + 1) j.2),
    ← Measure.map_map hproj_u (measurable_takeOnlineSample (j.1 + 1) j.2),
    map_takeOnlineSample_onlineMeasure (j.1 + 1) j.2 P_W P_X1 P_YXW ψ₁ K_X,
    map_takeOnlineSample_onlineMeasure (j.1 + 1) j.2 P_W P_X1 P_YXW ψ₂ K_X, htake]

end PrefixInvariance

/-! ### Lemma 7 (`lm:controlled_MC_onLDI`): $(\pi_i, X_i)_{i=1}^n$ as a controlled Markov chain -/

section Lemma7ControlledMarkov

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

private def onlineHist [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W] (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW] (k : ℕ) (hk : k ≤ n) (ω : OnlineSample W X Y YHat n) :
    (Fin k → ProbabilityMeasure W) × (Fin k → X) × (Fin k → YHat) :=
  (fun j : Fin k ↦ onlinePi P_W P_YXW ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ ω,
    fun j : Fin k ↦ onlineX ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ ω,
    fun j : Fin k ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ ω)

@[fun_prop]
private lemma measurable_onlineHist [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W] (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW] (k : ℕ) (hk : k ≤ n) :
    Measurable (onlineHist (YHat := YHat) P_W P_YXW k hk) :=
  (Measurable.of_eval fun _ ↦ measurable_onlinePi P_W P_YXW _).prodMk
    ((Measurable.of_eval fun _ ↦ measurable_onlineX _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_onlineYHat _))

private def onlineLastSA {i : ℕ}
    (h : (Fin (i + 1) → ProbabilityMeasure W) × (Fin (i + 1) → X) × (Fin (i + 1) → YHat)) :
    (ProbabilityMeasure W × X) × YHat :=
  ((h.1 (Fin.last i), h.2.1 (Fin.last i)), h.2.2 (Fin.last i))

@[fun_prop]
private lemma measurable_onlineLastSA {i : ℕ} :
    Measurable (onlineLastSA (W := W) (X := X) (YHat := YHat) (i := i)) :=
  (((measurable_pi_apply (Fin.last i)).comp measurable_fst).prodMk
    ((measurable_pi_apply (Fin.last i)).comp (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_pi_apply (Fin.last i)).comp (measurable_snd.comp measurable_snd))

private def onlinePrefixObsEst {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    (Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat) :=
  (onlineZPrefix i ω, onlineX i ω,
    fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω)

@[fun_prop]
private lemma measurable_onlinePrefixObsEst {n : ℕ} (i : Fin n) :
    Measurable (onlinePrefixObsEst (W := W) (X := X) (Y := Y) (YHat := YHat) i) :=
  (measurable_onlineZPrefix i).prodMk ((measurable_onlineX i).prodMk
    (Measurable.of_eval fun j ↦ measurable_onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩))

omit [MeasurableSpace YHat] in
private lemma onlinePi_succ_eq_bayesUpdate [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n i : ℕ} (hi : i + 1 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW] (ω : OnlineSample W X Y YHat n) :
    onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω =
      bayesUpdate P_YXW (onlinePi P_W P_YXW ⟨i, Nat.lt_of_succ_lt hi⟩ ω,
        onlineX ⟨i, Nat.lt_of_succ_lt hi⟩ ω, onlineY ⟨i, Nat.lt_of_succ_lt hi⟩ ω) := by
  simp only [onlinePi_apply, onlineBelief_succ]
  congr 2
  · congr 1; funext j; simp [Fin.init_def]
  · simp

private lemma compProd_online_prefix_nextObs {n i : ℕ} (hi : i + 1 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    let U := takeOnlineSample (W := W) (X := X) (Y := Y) (YHat := YHat) (i + 1) (Nat.le_of_lt hi)
    let φ : OnlineSample W X Y YHat (i + 1) → X × YHat :=
      fun u ↦ (onlineX (Fin.last i) u, onlineYHat (Fin.last i) u)
    ((onlineMeasure P_W P_X1 P_YXW ψ K_X).map U) ⊗ₘ
        (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap φ (by fun_prop) =
      (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (fun ω ↦ (U ω, onlineX ⟨i + 1, hi⟩ ω)) := by
  intro U φ
  let K_X2 : Fin (i + 1) → Kernel (X × YHat) X :=
    fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right hi 1)⟩
  have hU_eq : (onlineMeasure P_W P_X1 P_YXW ψ K_X).map U =
      onlineMeasure P_W P_X1 P_YXW (ψ.take (i + 2) hi).init
        (fun j : Fin i ↦ K_X2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le (i + 1) 1)⟩) := by
    rw [map_takeOnlineSample_onlineMeasure (i + 1) (Nat.le_of_lt hi) P_W P_X1 P_YXW ψ K_X]
    congr 1; ext j p; simp
  have hproj : Measurable (fun ω : OnlineSample W X Y YHat (i + 2) ↦
      ((ω.1, Fin.init ω.2), onlineX (Fin.last (i + 1)) ω)) :=
    (measurable_fst.prodMk (Measurable.of_eval fun j : Fin (i + 1) ↦
      (measurable_pi_apply j.castSucc).comp measurable_snd)).prodMk (measurable_onlineX _)
  have hUV_eq : (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (fun ω ↦ (U ω, onlineX ⟨i + 1, hi⟩ ω)) =
      (onlineMeasure P_W P_X1 P_YXW (ψ.take (i + 2) hi) K_X2).map
        (fun ω ↦ ((ω.1, Fin.init ω.2), onlineX (Fin.last (i + 1)) ω)) := by
    have hc : (fun ω ↦ (U ω, onlineX ⟨i + 1, hi⟩ ω)) =
        (fun ω : OnlineSample W X Y YHat (i + 2) ↦
          ((ω.1, Fin.init ω.2), onlineX (Fin.last (i + 1)) ω)) ∘ takeOnlineSample (i + 2) hi := by
      funext ω; simp [U, takeOnlineSample, Fin.init_def]
    rw [hc, ← Measure.map_map hproj (measurable_takeOnlineSample (i + 2) hi),
      map_takeOnlineSample_onlineMeasure (i + 2) hi P_W P_X1 P_YXW ψ K_X]; rfl
  rw [hU_eq, hUV_eq]; symm
  rw [onlineMeasure_succ]
  change (Measure.map snocTriple (_ ⊗ₘ _)).map _ = _
  rw [Measure.map_map hproj measurable_snocTriple,
    show ((fun ω : OnlineSample W X Y YHat (i + 2) ↦
        ((ω.1, Fin.init ω.2), onlineX (Fin.last (i + 1)) ω)) ∘ snocTriple) =
      Prod.map id Prod.fst by funext ⟨u, t⟩; simp [snocTriple, Fin.init_def]]
  simpa [Measure.map_id] using map_prodMap_compProd _
    (onlineStepKernel P_X1 K_X2 P_YXW ((ψ.take (i + 2) hi).estimator (Fin.last (i + 1)))
      ((ψ.take (i + 2) hi).measurable_estimator (Fin.last (i + 1))))
    ((K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap φ (by fun_prop)) measurable_id measurable_fst fun u ↦
      by rw [onlineStepKernel_apply, ← Measure.fst, Measure.fst_compProd,
        onlineNextObsKernel_succ_apply]; simp [φ, K_X2]

private lemma lintegral_online_prefix_obs_est_W
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n)
    {Φ : ((Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat)) × W → ℝ≥0∞} (hΦ : Measurable Φ) :
    let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
    ∫⁻ ω, Φ (onlinePrefixObsEst i ω, onlineW ω) ∂μ =
      ∫⁻ ω, ∫⁻ w, Φ (onlinePrefixObsEst i ω, w) ∂ (onlinePi P_W P_YXW i ω : Measure W) ∂μ := by
  intro μ
  let κ : Kernel (Fin i.1 → X × Y) W :=
    (TauCeti.Probability.samplingKernel W).comap (onlineBelief P_W P_YXW i.1)
      (measurable_onlineBelief P_W P_YXW i.1)
  have hκ_pm : ∀ z, κ.probabilityMeasure z = onlineBelief P_W P_YXW i.1 z := fun z ↦
    ProbabilityMeasure.toMeasure_injective <| by
      rw [Kernel.probabilityMeasure_toMeasure]; simp [κ, TauCeti.Probability.samplingKernel_apply]
  have hcp := compProd_map_markovChain_kernel (measurable_onlinePrefixObsEst i)
    (measurable_onlineZPrefix i) measurable_onlineW
    (online_condIndepFun_W_prefix_obs_est P_W P_X1 P_YXW ψ K_X i).symm κ
    (compProd_map_onlineZPrefix_onlineBelief P_W P_X1 P_YXW ψ K_X i)
  simp_rw [hκ_pm, ← onlinePi_apply] at hcp
  have hmap_meas : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      (onlinePi P_W P_YXW i ω, onlinePrefixObsEst i ω)) :=
    (measurable_onlinePi P_W P_YXW i).prodMk (measurable_onlinePrefixObsEst i)
  have _ : IsProbabilityMeasure
      (μ.map fun ω : OnlineSample W X Y YHat n ↦
        (onlinePi P_W P_YXW i ω, onlinePrefixObsEst i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmap_meas.aemeasurable).mpr inferInstance
  have hΦ_cp : Measurable (fun p : (ProbabilityMeasure W ×
      ((Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat))) × W ↦ Φ (p.1.2, p.2)) :=
    hΦ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h1 : (∫⁻ ω, Φ (onlinePrefixObsEst i ω, onlineW ω) ∂μ) =
      ∫⁻ q, Φ (q.1.2, q.2) ∂ μ.map (fun ω ↦ ((onlinePi P_W P_YXW i ω, onlinePrefixObsEst i ω),
        onlineW ω)) :=
    (lintegral_map hΦ_cp (hmap_meas.prodMk measurable_onlineW)).symm
  rw [h1, ← hcp, Measure.lintegral_compProd hΦ_cp, lintegral_map
    (Measurable.lintegral_kernel_prod_right'
      (κ := (TauCeti.Probability.samplingKernel W).comap Prod.fst measurable_fst) hΦ_cp)
    hmap_meas]
  exact lintegral_congr fun ω ↦ by simp [TauCeti.Probability.samplingKernel_apply]

private lemma lintegral_online_prefix_obs_est_Y {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (i : Fin n)
    {Ψ : ((Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat)) × Y → ℝ≥0∞} (hΨ : Measurable Ψ) :
    let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
    ∫⁻ ω, Ψ (onlinePrefixObsEst i ω, onlineY i ω) ∂μ =
      ∫⁻ ω, ∫⁻ y, Ψ (onlinePrefixObsEst i ω, y) ∂ P_YXW (onlineX i ω, onlineW ω) ∂μ := by
  intro μ
  let U := takeOnlineSample (W := W) (X := X) (Y := Y) (YHat := YHat) (i.1 + 1) i.2
  let gU := onlinePrefixObsEst (W := W) (X := X) (Y := Y) (YHat := YHat) (Fin.last i.1)
  have hgU_meas : Measurable gU := measurable_onlinePrefixObsEst (Fin.last i.1)
  have hgU_comp : gU ∘ U = onlinePrefixObsEst i := by
    funext ω; refine Prod.ext (funext fun a ↦ ?_) (Prod.ext ?_ (funext fun j ↦ ?_)) <;>
      simp [gU, U, onlinePrefixObsEst, takeOnlineSample]
  let K_t : Fin i.1 → Kernel (X × YHat) X :=
    fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right i.2 1)⟩
  let ψ_t := ψ.take (i.1 + 1) i.2
  have h_lhs : Measurable (fun u ↦ Ψ (gU u, onlineY (Fin.last i.1) u)) :=
    hΨ.comp (hgU_meas.prodMk (measurable_onlineY _))
  have h_rhs : Measurable (fun u ↦
      ∫⁻ y, Ψ (gU u, y) ∂ P_YXW (onlineX (Fin.last i.1) u, onlineW u)) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := P_YXW.comap (fun u ↦ (onlineX (Fin.last i.1) u, onlineW u))
        ((measurable_onlineX _).prodMk measurable_onlineW))
      (hΨ.comp ((hgU_meas.comp measurable_fst).prodMk measurable_snd))
  have hmap_U : μ.map U = onlineMeasure P_W P_X1 P_YXW ψ_t K_t :=
    map_takeOnlineSample_onlineMeasure (i.1 + 1) i.2 P_W P_X1 P_YXW ψ K_X
  have hL : (∫⁻ ω, Ψ (onlinePrefixObsEst i ω, onlineY i ω) ∂μ) =
      ∫⁻ u, Ψ (gU u, onlineY (Fin.last i.1) u) ∂ onlineMeasure P_W P_X1 P_YXW ψ_t K_t := by
    rw [← hmap_U, lintegral_map h_lhs (measurable_takeOnlineSample (i.1 + 1) i.2)]
    exact lintegral_congr fun ω ↦ by rw [← congr_fun hgU_comp ω]; simp [U, takeOnlineSample]
  have hR : (∫⁻ ω, ∫⁻ y, Ψ (onlinePrefixObsEst i ω, y) ∂ P_YXW (onlineX i ω, onlineW ω) ∂μ) =
      ∫⁻ u, ∫⁻ y, Ψ (gU u, y) ∂ P_YXW (onlineX (Fin.last i.1) u, onlineW u)
        ∂ onlineMeasure P_W P_X1 P_YXW ψ_t K_t := by
    rw [← hmap_U, lintegral_map h_rhs (measurable_takeOnlineSample (i.1 + 1) i.2)]
    exact lintegral_congr fun ω ↦ by rw [← congr_fun hgU_comp ω]; simp [U, takeOnlineSample]
  have hlhsF : Measurable (fun a ↦ Ψ (gU (snocTriple a), onlineY (Fin.last i.1) (snocTriple a))) :=
    h_lhs.comp measurable_snocTriple
  have hrhsF : Measurable (fun a ↦ ∫⁻ y, Ψ (gU (snocTriple a), y)
      ∂ P_YXW (onlineX (Fin.last i.1) (snocTriple a), onlineW (snocTriple a))) :=
    h_rhs.comp measurable_snocTriple
  rw [hL, hR, onlineMeasure_succ]
  change (∫⁻ u, _ ∂ Measure.map snocTriple (_ ⊗ₘ _)) = ∫⁻ u, _ ∂ Measure.map snocTriple (_ ⊗ₘ _)
  rw [lintegral_map h_lhs measurable_snocTriple, lintegral_map h_rhs measurable_snocTriple,
    Measure.lintegral_compProd hlhsF, Measure.lintegral_compProd hrhsF]
  refine lintegral_congr fun ω_prev ↦ ?_
  have hlhs_p : Measurable (fun p ↦
      Ψ (gU (snocTriple (ω_prev, p)), onlineY (Fin.last i.1) (snocTriple (ω_prev, p)))) :=
    hlhsF.comp measurable_prodMk_left
  have hrhs_p : Measurable (fun p ↦ ∫⁻ y, Ψ (gU (snocTriple (ω_prev, p)), y)
      ∂ P_YXW (onlineX (Fin.last i.1) (snocTriple (ω_prev, p)),
        onlineW (snocTriple (ω_prev, p)))) :=
    hrhsF.comp measurable_prodMk_left
  rw [onlineStepKernel_apply, Measure.lintegral_compProd hlhs_p, Measure.lintegral_compProd hrhs_p]
  refine lintegral_congr fun x ↦ ?_
  rw [onlineYZKernel_apply]
  have hg_snoc : ∀ y yhat, gU (snocTriple (ω_prev, (x, y, yhat))) =
      (onlineZAll ω_prev, x, Fin.snoc (α := fun _ ↦ YHat) (fun j ↦ onlineYHat j ω_prev) yhat) :=
    fun y yhat ↦ Prod.ext (funext fun j ↦ by
      have hcs : (⟨j.1, Nat.lt_trans j.2 (Fin.last i.1).2⟩ : Fin (i.1 + 1)) = j.castSucc := rfl
      simp [gU, onlinePrefixObsEst, snocTriple, hcs]) (Prod.ext (by simp [gU, onlinePrefixObsEst,
        snocTriple]) (funext (Fin.lastCases (by simp [gU, onlinePrefixObsEst, snocTriple])
        fun j ↦ by simp [gU, onlinePrefixObsEst, snocTriple])))
  let evalSnoc : YHat → (Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat) := fun yhat ↦
    (onlineZAll ω_prev, x, Fin.snoc (α := fun _ ↦ YHat) (fun j ↦ onlineYHat j ω_prev) yhat)
  have heval_meas : Measurable evalSnoc := measurable_const.prodMk (measurable_const.prodMk
    (Measurable.of_eval (Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
      fun j ↦ by simp [measurable_const])))
  have hpt_L : ∀ yz : Y × YHat,
      Ψ (gU (snocTriple (ω_prev, (x, yz))),
          onlineY (Fin.last i.1) (snocTriple (ω_prev, (x, yz)))) =
        Ψ (evalSnoc yz.2, yz.1) := fun ⟨y, yhat⟩ ↦ by
    rw [hg_snoc y yhat]; simp [evalSnoc, snocTriple]
  have hpt_R : ∀ yz : Y × YHat,
      (∫⁻ y, Ψ (gU (snocTriple (ω_prev, (x, yz))), y)
          ∂ P_YXW (onlineX (Fin.last i.1) (snocTriple (ω_prev, (x, yz))),
            onlineW (snocTriple (ω_prev, (x, yz))))) =
        ∫⁻ y, Ψ (evalSnoc yz.2, y) ∂ P_YXW (x, ω_prev.1) := fun ⟨y, yhat⟩ ↦ by
    rw [hg_snoc y yhat]; simp [evalSnoc, snocTriple]
  have hL_yz : Measurable (fun yz : Y × YHat ↦ Ψ (evalSnoc yz.2, yz.1)) :=
    hΨ.comp ((heval_meas.comp measurable_snd).prodMk measurable_fst)
  have hR_yh :
      Measurable (fun yh : YHat ↦ ∫⁻ y, Ψ (evalSnoc yh, y) ∂ P_YXW (x, ω_prev.1)) :=
    Measurable.lintegral_kernel_prod_right' (κ := Kernel.const _ (P_YXW (x, ω_prev.1)))
      (hΨ.comp ((heval_meas.comp measurable_fst).prodMk measurable_snd))
  have hR_yz : Measurable (fun yz : Y × YHat ↦
      ∫⁻ y, Ψ (evalSnoc yz.2, y) ∂ P_YXW (x, ω_prev.1)) :=
    hR_yh.comp measurable_snd
  simp_rw [hpt_L, hpt_R]
  rw [lintegral_prod _ hL_yz.aemeasurable, lintegral_prod _ hR_yz.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_dirac' _ hR_yh]
  exact lintegral_congr fun y ↦ lintegral_dirac' _ (hL_yz.comp measurable_prodMk_left)

omit [MeasurableSpace YHat] in
private lemma lintegral_onlineBeliefNextKernel (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW] [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (π : ProbabilityMeasure W) (x : X) {f : ProbabilityMeasure W → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ π', f π' ∂ onlineBeliefNextKernel P_YXW (π, x) =
      ∫⁻ w, ∫⁻ y, f (bayesUpdate P_YXW (π, x, y)) ∂ P_YXW (x, w) ∂ (π : Measure W) := by
  have hb1 : Measurable (fun yw : Y × W ↦ bayesUpdate P_YXW (π, x, yw.1)) := by fun_prop
  have hb2 : Measurable (fun wy : W × Y ↦ bayesUpdate P_YXW (π, x, wy.2)) := by fun_prop
  have h1 : Measurable (fun yw : Y × W ↦ f (bayesUpdate P_YXW (π, x, yw.1))) := hf.comp hb1
  have h2 : Measurable (fun wy : W × Y ↦ f (bayesUpdate P_YXW (π, x, wy.2))) := hf.comp hb2
  rw [onlineBeliefNextKernel_apply, lintegral_map hf hb1, jointYWKernel_apply,
    lintegral_map h1 measurable_swap]
  simp only [Prod.fst_swap]
  rw [Measure.lintegral_compProd h2]
  rfl

private lemma compProd_online_history_nextState {n i : ℕ} (hi : i + 1 < n)
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat]
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
    let hist_i := onlineHist (W := W) (YHat := YHat) P_W P_YXW (i + 1) hi.le
    ((μ.map hist_i) ⊗ₘ
        (onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)).comap
          (onlineLastSA (W := W) (X := X) (YHat := YHat) (i := i)) measurable_onlineLastSA) =
      μ.map (fun ω ↦ (hist_i ω,
        (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω))) := by
  intro μ hist_i
  have hhist_meas : Measurable hist_i := measurable_onlineHist P_W P_YXW (i + 1) hi.le
  have hnext_meas : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)) := by fun_prop
  have _ : IsProbabilityMeasure (μ.map hist_i) :=
    (Measure.isProbabilityMeasure_map_iff hhist_meas.aemeasurable).mpr inferInstance
  let i0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let histOfG : ((Fin i → X × Y) × X × (Fin (i + 1) → YHat)) →
      (Fin (i + 1) → ProbabilityMeasure W) × (Fin (i + 1) → X) × (Fin (i + 1) → YHat) :=
    fun g ↦ (fun j : Fin (i + 1) ↦ onlineBelief P_W P_YXW j.1
        (fun a : Fin j.1 ↦ g.1 ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_of_lt_succ j.2)⟩),
      Fin.snoc (α := fun _ ↦ X) (fun j : Fin i ↦ (g.1 j).1) g.2.1, g.2.2)
  have hhistOfG_meas : Measurable histOfG :=
    (Measurable.of_eval fun j : Fin (i + 1) ↦ (measurable_onlineBelief P_W P_YXW j.1).comp
      (Measurable.of_eval fun a : Fin j.1 ↦ (measurable_pi_apply _).comp measurable_fst)).prodMk
      ((Measurable.of_eval <| Fin.lastCases
        (by simp only [Fin.snoc_last]; exact measurable_fst.comp measurable_snd) fun j ↦ by
        simp only [Fin.snoc_castSucc]
        exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have hhist_eq : histOfG ∘ onlinePrefixObsEst i0 = hist_i := by
    funext ω; refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl)
    · simp only [histOfG, onlinePrefixObsEst, hist_i, Function.comp_apply, onlineHist,
        onlinePi_apply]
      congr 1; funext a; simp
    · refine Fin.lastCases ?_ ?_ j <;> simp [histOfG, onlinePrefixObsEst, hist_i, i0, onlineHist]
  let U := takeOnlineSample (W := W) (X := X) (Y := Y) (YHat := YHat) (i + 1) (Nat.le_of_lt hi)
  let uHist := onlineHist (W := W) (YHat := YHat) P_W P_YXW (i + 1) le_rfl
  let uNextPi : OnlineSample W X Y YHat (i + 1) → ProbabilityMeasure W :=
    fun u ↦ onlineBelief P_W P_YXW (i + 1) (onlineZAll u)
  have huHist_comp : uHist ∘ U = hist_i := by
    funext ω; refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
    · simp only [uHist, U, hist_i, onlineHist, Function.comp_apply, onlinePi_apply]
      congr 1; funext a; simp [takeOnlineSample]
    · simp [uHist, U, hist_i, onlineHist, takeOnlineSample]
    · simp [uHist, U, hist_i, onlineHist, takeOnlineSample]
  have huNextPi_comp : uNextPi ∘ U = onlinePi P_W P_YXW ⟨i + 1, hi⟩ := by
    funext ω; simp only [uNextPi, U, Function.comp_apply, onlinePi_apply]
    congr 1; funext a; simp [takeOnlineSample]
  refine Measure.ext fun s hs ↦ ?_
  have hF_meas : Measurable (fun p : OnlineSample W X Y YHat (i + 1) × X ↦
      (uHist p.1, (uNextPi p.1, p.2))) := by fun_prop
  have hF_comp : (fun p : OnlineSample W X Y YHat (i + 1) × X ↦
      (uHist p.1, (uNextPi p.1, p.2))) ∘ (fun ω ↦ (U ω, onlineX ⟨i + 1, hi⟩ ω)) =
      fun ω ↦ (hist_i ω, (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)) := by
    funext ω; exact Prod.ext (congr_fun huHist_comp ω) (Prod.ext (congr_fun huNextPi_comp ω) rfl)
  have _ : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_takeOnlineSample _ _).aemeasurable).mpr
      inferInstance
  have hRHS : (μ.map (fun ω ↦ (hist_i ω,
      (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)))) s =
      ∫⁻ ω, ∫⁻ x', s.indicator 1 (hist_i ω, (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, x'))
        ∂ K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ (onlineX i0 ω, onlineYHat i0 ω) ∂μ := by
    rw [← hF_comp, ← Measure.map_map hF_meas ((measurable_takeOnlineSample _ _).prodMk
        (measurable_onlineX _)), ← compProd_online_prefix_nextObs hi P_W P_X1 P_YXW ψ K_X,
      Measure.map_apply hF_meas hs, Measure.compProd_apply (hs.preimage hF_meas),
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hs.preimage hF_meas))
        (measurable_takeOnlineSample _ _)]
    refine lintegral_congr fun ω ↦ ?_
    have hφ_eq :
        (onlineX (Fin.last i) (U ω), onlineYHat (Fin.last i) (U ω)) =
          (onlineX i0 ω, onlineYHat i0 ω) := by
      simp [U, takeOnlineSample, i0]
    rw [Kernel.comap_apply, hφ_eq, ← lintegral_indicator_one ((hs.preimage hF_meas).preimage
      measurable_prodMk_left)]
    refine lintegral_congr fun x' ↦ ?_
    change s.indicator 1 (uHist (U ω), (uNextPi (U ω), x')) = _
    have hu1 : uHist (U ω) = hist_i ω := congr_fun huHist_comp ω
    have hu2 : uNextPi (U ω) = onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω := congr_fun huNextPi_comp ω
    rw [hu1, hu2]
  let Φ_Y : ((Fin i → X × Y) × X × (Fin (i + 1) → YHat)) × Y → ℝ≥0∞ :=
    fun q ↦ ∫⁻ x', s.indicator 1 (histOfG q.1,
      (bayesUpdate P_YXW (onlineBelief P_W P_YXW i q.1.1, q.1.2.1, q.2), x'))
      ∂ K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ (q.1.2.1, q.1.2.2 (Fin.last i))
  let κ_Y : Kernel (((Fin i → X × Y) × X × (Fin (i + 1) → YHat)) × Y) X :=
    (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap
      (fun q : ((Fin i → X × Y) × X × (Fin (i + 1) → YHat)) × Y ↦
        (q.1.2.1, q.1.2.2 (Fin.last i)))
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_pi_apply (Fin.last i)).comp
          (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hΦ_Y_meas : Measurable Φ_Y := Measurable.lintegral_kernel_prod_right' (κ := κ_Y)
    ((measurable_const.indicator hs).comp ((hhistOfG_meas.comp
      (measurable_fst.comp measurable_fst)).prodMk (((measurable_bayesUpdate P_YXW).comp
        (((measurable_onlineBelief P_W P_YXW i).comp (measurable_fst.comp
          (measurable_fst.comp measurable_fst))).prodMk ((measurable_fst.comp
            (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
            (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)))
  have h1 : ∀ ω : OnlineSample W X Y YHat n, histOfG (onlinePrefixObsEst i0 ω) = hist_i ω :=
    fun ω ↦ congr_fun hhist_eq ω
  have hpi : ∀ ω : OnlineSample W X Y YHat n,
      onlineBelief P_W P_YXW i (onlinePrefixObsEst i0 ω).1 = onlinePi P_W P_YXW i0 ω :=
    fun ω ↦ by simp [onlinePrefixObsEst, onlinePi_apply, i0]
  have hY_step : (∫⁻ ω, ∫⁻ x', s.indicator 1
        (hist_i ω, (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, x'))
        ∂ K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ (onlineX i0 ω, onlineYHat i0 ω) ∂μ) =
      ∫⁻ ω, Φ_Y (onlinePrefixObsEst i0 ω, onlineY i0 ω) ∂μ := lintegral_congr fun ω ↦ by
    dsimp only [Φ_Y]
    rw [onlinePi_succ_eq_bayesUpdate hi P_W P_YXW ω, h1 ω, hpi ω]; rfl
  let Φ_W : ((Fin i → X × Y) × X × (Fin (i + 1) → YHat)) × W → ℝ≥0∞ :=
    fun qw ↦ ∫⁻ y, Φ_Y (qw.1, y) ∂ P_YXW (qw.1.2.1, qw.2)
  have hΦ_W_meas : Measurable Φ_W := Measurable.lintegral_kernel_prod_right'
    (κ := P_YXW.comap
      (fun qw : ((Fin i → X × Y) × X × (Fin (i + 1) → YHat)) × W ↦ (qw.1.2.1, qw.2))
      (by fun_prop))
    (hΦ_Y_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hW_step :
      (∫⁻ ω, ∫⁻ y, Φ_Y (onlinePrefixObsEst i0 ω, y)
        ∂ P_YXW (onlineX i0 ω, onlineW ω) ∂μ) =
      ∫⁻ ω, Φ_W (onlinePrefixObsEst i0 ω, onlineW ω) ∂μ :=
    lintegral_congr fun ω ↦ by simp [Φ_W, onlinePrefixObsEst]
  rw [hRHS, hY_step, lintegral_online_prefix_obs_est_Y P_W P_X1 P_YXW ψ K_X i0 hΦ_Y_meas,
    hW_step, lintegral_online_prefix_obs_est_W P_W P_X1 P_YXW ψ K_X i0 hΦ_W_meas,
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hhist_meas]
  refine lintegral_congr fun ω ↦ ?_
  have hf_meas : Measurable (fun π' : ProbabilityMeasure W ↦
      ∫⁻ x', s.indicator 1 (hist_i ω, (π', x'))
        ∂ K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ (onlineX i0 ω, onlineYHat i0 ω)) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := Kernel.const _ (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ (onlineX i0 ω, onlineYHat i0 ω)))
      ((measurable_const.indicator hs).comp (by fun_prop))
  dsimp only [Φ_W, Φ_Y]
  have hx : (onlinePrefixObsEst i0 ω).2.1 = onlineX i0 ω := rfl
  have hyh : (onlinePrefixObsEst i0 ω).2.2 (Fin.last i) = onlineYHat i0 ω := rfl
  simp_rw [h1 ω, hpi ω, hx, hyh]
  rw [← lintegral_onlineBeliefNextKernel P_YXW (onlinePi P_W P_YXW i0 ω) (onlineX i0 ω) hf_meas]
  have h_sa : onlineLastSA (hist_i ω) =
      ((onlinePi P_W P_YXW i0 ω, onlineX i0 ω), onlineYHat i0 ω) := rfl
  rw [Kernel.comap_apply, h_sa, onlineBeliefObsKernel_apply,
    Measure.prod_apply (hs.preimage measurable_prodMk_left)]
  refine (lintegral_congr fun π' ↦ ?_).symm
  rw [← lintegral_indicator_one
    ((hs.preimage measurable_prodMk_left).preimage measurable_prodMk_left)]
  rfl

/-- **Lemma 7 (`lm:controlled_MC_onLDI`, state-action semidirect product form)**: Under
`onlineMeasure`, given $((\pi_i, X_i), \widehat{Y}_i)$, the next state $(\pi_{i+1}, X_{i+1})$ is
distributed according to `onlineBeliefObsKernel P_YXW (K_X i)`. -/
theorem compProd_online_stateAction_nextState {n i : ℕ} (hi : i + 1 < n)
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat]
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
    let sa_i : OnlineSample W X Y YHat n → (ProbabilityMeasure W × X) × YHat :=
      fun ω ↦ ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω),
        onlineYHat ⟨i, by omega⟩ ω)
    (μ.map sa_i) ⊗ₘ onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩) =
      μ.map (fun ω ↦ (sa_i ω,
        (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω))) := by
  intro μ sa_i
  have hhist_meas : Measurable (onlineHist (W := W) (YHat := YHat) P_W P_YXW (i + 1) hi.le) :=
    measurable_onlineHist P_W P_YXW (i + 1) hi.le
  have hnext_meas : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)) := by fun_prop
  have _ : IsProbabilityMeasure (μ.map (onlineHist (YHat := YHat) P_W P_YXW (i + 1) hi.le)) :=
    (Measure.isProbabilityMeasure_map_iff hhist_meas.aemeasurable).mpr inferInstance
  have hstep := map_prodMap_compProd (μ.map (onlineHist (YHat := YHat) P_W P_YXW (i + 1) hi.le))
    ((onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)).comap
      onlineLastSA measurable_onlineLastSA)
    (onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩))
    measurable_onlineLastSA measurable_id fun h ↦ by simp
  rw [compProd_online_history_nextState hi P_W P_X1 P_YXW ψ K_X,
    Measure.map_map measurable_onlineLastSA hhist_meas,
    Measure.map_map (measurable_onlineLastSA.prodMap measurable_id)
      (hhist_meas.prodMk hnext_meas)] at hstep
  exact hstep.symm

omit [MeasurableSpace YHat] in
private lemma onlineBeliefNextKernel_real_eq (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] (π : ProbabilityMeasure W) (x : X)
    {A : Set (ProbabilityMeasure W)} (hA : MeasurableSet A) :
    (onlineBeliefNextKernel P_YXW (π, x)).real A =
      ∫ w, ∫ y, A.indicator (fun _ ↦ (1 : ℝ)) (bayesUpdate P_YXW (π, x, y))
        ∂ P_YXW (x, w) ∂ (π : Measure W) := by
  let μ_wy := (π : Measure W) ⊗ₘ P_YXW.comap (fun w : W ↦ (x, w)) (by fun_prop)
  let φ : W × Y → ℝ≥0∞ :=
    fun wy ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (bayesUpdate P_YXW (π, x, wy.2))
  have hφ : Measurable φ := (measurable_const.indicator hA).comp (by fun_prop)
  have hlin : (onlineBeliefNextKernel P_YXW (π, x)) A = ∫⁻ wy, φ wy ∂ μ_wy := by
    rw [← lintegral_indicator_one hA]
    change (∫⁻ π', A.indicator (fun _ ↦ (1 : ℝ≥0∞)) π'
      ∂ onlineBeliefNextKernel P_YXW (π, x)) = _
    rw [lintegral_onlineBeliefNextKernel P_YXW π x (measurable_const.indicator hA)]
    symm; rw [Measure.lintegral_compProd hφ]; simp_rw [Kernel.comap_apply]; rfl
  have hφ_real : ∀ wy : W × Y,
      (φ wy).toReal = A.indicator (fun _ ↦ (1 : ℝ)) (bayesUpdate P_YXW (π, x, wy.2)) := fun wy ↦ by
    by_cases h : bayesUpdate P_YXW (π, x, wy.2) ∈ A <;> simp [φ, h]
  have htoReal : (∫⁻ wy, φ wy ∂ μ_wy).toReal = ∫ wy, (φ wy).toReal ∂ μ_wy :=
    (integral_toReal hφ.aemeasurable (Eventually.of_forall fun wy ↦ by
      by_cases h : bayesUpdate P_YXW (π, x, wy.2) ∈ A <;> simp [φ, h])).symm
  have hInt : Integrable (fun wy : W × Y ↦ (φ wy).toReal) μ_wy :=
    integrable_of_meas_abs_le hφ.ennreal_toReal (C := 1) fun wy ↦ by
      rw [hφ_real wy]; by_cases h : bayesUpdate P_YXW (π, x, wy.2) ∈ A <;> simp [h]
  rw [measureReal_def, hlin, htoReal, Measure.integral_compProd hInt]
  simp_rw [hφ_real]; rfl

/-- **Lemma 7 (`lm:controlled_MC_onLDI`, kernel form)**: Conditioning $(\pi_{i+1}, X_{i+1}) \in
A \times B$ on $(\pi^i, X^i, \widehat{Y}^i)$ yields $\mathbb{P}[\pi_{i+1} \in A \mid \pi_i, X_i]\,
K_{X_{i+1}|X_i,\widehat{Y}_i}(B \mid X_i, \widehat{Y}_i)$ almost everywhere. -/
theorem online_controlled_markov_kernel_ae_eq {n i : ℕ} (hi : i + 1 < n)
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat]
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {A : Set (ProbabilityMeasure W)} {B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
    let hist_i := fun ω : OnlineSample W X Y YHat n ↦
      (fun j : Fin (i + 1) ↦ onlinePi P_W P_YXW ⟨j.1, by omega⟩ ω,
        fun j : Fin (i + 1) ↦ onlineX ⟨j.1, by omega⟩ ω,
        fun j : Fin (i + 1) ↦ onlineYHat ⟨j.1, by omega⟩ ω)
    μ⟦(fun ω ↦ (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)) ⁻¹' (A ×ˢ B) |
        MeasurableSpace.comap hist_i inferInstance⟧ =ᵐ[μ]
      fun ω ↦ (onlineBeliefNextKernel P_YXW
          (onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω)).real A *
        (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩
          (onlineX ⟨i, by omega⟩ ω, onlineYHat ⟨i, by omega⟩ ω)).real B := by
  intro μ hist_i
  have hhist_meas : Measurable hist_i := measurable_onlineHist P_W P_YXW (i + 1) hi.le
  have hnext_meas : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)) := by fun_prop
  have hce := condExp_indicator_eq_of_compProd_comap hhist_meas hnext_meas measurable_onlineLastSA
    (onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩))
    (compProd_online_history_nextState hi P_W P_X1 P_YXW ψ K_X)
    ((measurable_onlineLastSA.comp (Measurable.of_comap_le le_rfl)).comap_le) le_rfl (hA.prod hB)
  filter_upwards [hce] with ω hω
  rw [hω]
  change (onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)
      ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω),
        onlineYHat ⟨i, by omega⟩ ω)).real (A ×ˢ B) = _
  rw [onlineBeliefObsKernel_apply, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]

/-- **Lemma 7 (`lm:controlled_MC_onLDI`, `BL_DI_v1.tex:643-650`, Eq. `eq:pf_controlled_MC_onLDI`)**:
$\mathbb{P}[(\pi_{i+1}, X_{i+1}) \in A \times B \mid \pi^i, X^i, \widehat{Y}^i] =
\big(\int_{\mathsf{W}} \int_{\mathsf{Y}} \mathbb{I}\{f(\pi_i, X_i, y) \in A\}\,
P_{Y|X,W}(\mathrm{d}y \mid X_i, w)\, \pi_i(\mathrm{d}w)\big)\,
\mathbb{P}[X_{i+1} \in B \mid X_i, \widehat{Y}_i]$ almost everywhere. -/
theorem online_controlled_markov_condExp_ae_eq {n i : ℕ} (hi : i + 1 < n)
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat]
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {A : Set (ProbabilityMeasure W)} {B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
    let hist_i := fun ω : OnlineSample W X Y YHat n ↦
      (fun j : Fin (i + 1) ↦ onlinePi P_W P_YXW ⟨j.1, by omega⟩ ω,
        fun j : Fin (i + 1) ↦ onlineX ⟨j.1, by omega⟩ ω,
        fun j : Fin (i + 1) ↦ onlineYHat ⟨j.1, by omega⟩ ω)
    μ⟦(fun ω ↦ (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)) ⁻¹' (A ×ˢ B) |
        MeasurableSpace.comap hist_i inferInstance⟧ =ᵐ[μ]
      fun ω ↦ (∫ w, ∫ y, A.indicator (fun _ ↦ (1 : ℝ))
          (bayesUpdate P_YXW (onlinePi P_W P_YXW ⟨i, by omega⟩ ω,
            onlineX ⟨i, by omega⟩ ω, y))
          ∂ P_YXW (onlineX ⟨i, by omega⟩ ω, w)
          ∂ (onlinePi P_W P_YXW ⟨i, by omega⟩ ω : Measure W)) *
        (μ⟦onlineX ⟨i + 1, hi⟩ ⁻¹' B |
          MeasurableSpace.comap
            (fun ω ↦ (onlineX ⟨i, by omega⟩ ω, onlineYHat ⟨i, by omega⟩ ω))
            inferInstance⟧) ω := by
  intro μ hist_i
  let U := takeOnlineSample (W := W) (X := X) (Y := Y) (YHat := YHat) (i + 1) (Nat.le_of_lt hi)
  let φ : OnlineSample W X Y YHat (i + 1) → X × YHat :=
    fun u ↦ (onlineX (Fin.last i) u, onlineYHat (Fin.last i) u)
  let pair_i : OnlineSample W X Y YHat n → X × YHat :=
    fun ω ↦ (onlineX ⟨i, by omega⟩ ω, onlineYHat ⟨i, by omega⟩ ω)
  have hpair_eq : φ ∘ U = pair_i := by funext ω; simp [φ, U, pair_i, takeOnlineSample]
  have hm_high :
      MeasurableSpace.comap pair_i inferInstance ≤ MeasurableSpace.comap U inferInstance := by
    rw [← hpair_eq]
    exact (((measurable_onlineX _).prodMk (measurable_onlineYHat _)).comp
      (Measurable.of_comap_le le_rfl)).comap_le
  have hX_pair := condExp_indicator_eq_of_compProd_comap (measurable_takeOnlineSample _ _)
    (measurable_onlineX ⟨i + 1, hi⟩) (by fun_prop) (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)
    (compProd_online_prefix_nextObs hi P_W P_X1 P_YXW ψ K_X) (by rw [hpair_eq]) hm_high hB
  filter_upwards [online_controlled_markov_kernel_ae_eq hi P_W P_X1 P_YXW ψ K_X hA hB,
    hX_pair] with ω h1 h2
  rw [h1, ← onlineBeliefNextKernel_real_eq P_YXW _ _ hA]
  change _ = _ * (μ⟦onlineX ⟨i + 1, hi⟩ ⁻¹' B | MeasurableSpace.comap pair_i inferInstance⟧) ω
  rw [h2]
  exact congr_arg (fun p ↦ (onlineBeliefNextKernel P_YXW
    (onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω)).real A *
    (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ p).real B) (congr_fun hpair_eq ω).symm

end Lemma7ControlledMarkov


end Papers.arxiv_2301_00032
