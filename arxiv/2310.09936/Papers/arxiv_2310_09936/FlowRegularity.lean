module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import PaperLib.Analysis.ODE.NonautonomousFlow
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Smoothness and Forward/Joint Regularity of Nonautonomous ODE Flows

This module establishes global-in-time `C^r` forward flow regularity, joint continuity of spatial
derivatives, `C^1` joint time-space regularity, and linear-operator path regularity helpers for
Section 5 of Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence
involving contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`), using only standard
Lean axioms. (Backward/inverse-flow and Nemytskii path-composition regularity live in
`FlowInverseRegularity.lean`.)

## Main declarations

* `Papers.arxiv_2310_09936.nonautFlowGlobal_comp` and
  `Papers.arxiv_2310_09936.nonautFlowGlobal_inv`: global cocycle and inverse laws for
  `ODE.nonautFlowGlobal`.
* `Papers.arxiv_2310_09936.contDiff_nonautFlowGlobal`: fixed-time `C^r` regularity of
  `x ↦ ODE.nonautFlowGlobal F s x t`.
* `Papers.arxiv_2310_09936.contDiff_nonautFlowGlobal_fwd_path`: `C^r` forward path regularity
  `x ↦ (t ↦ ODE.nonautFlowGlobal F s x t)` into `C(Icc a b, Vec n)`.
* `Papers.arxiv_2310_09936.continuous_iteratedFDeriv_nonautFlowGlobal_fwd`: joint continuity of
  `(t, x) ↦ iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlowGlobal F s y t) x` for `k ≤ r`.
* `Papers.arxiv_2310_09936.contDiff_nonautFlowGlobal_time_space_one`: joint `C^1` regularity of
  `(x, t) ↦ ODE.nonautFlowGlobal F s x t`.
* `Papers.arxiv_2310_09936.continuous_iteratedFDeriv_linOp` and
  `Papers.arxiv_2310_09936.contDiff_linOp_path`: time-dependent linear-operator regularity
  helpers.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Global Flow Evolution Laws and Time Continuity -/

/-- Global cocycle law for `ODE.nonautFlowGlobal`: restarting at `(s, nonautFlowGlobal F t₀ x₀ s)`
recovers `nonautFlowGlobal F t₀ x₀ t`. -/
theorem nonautFlowGlobal_comp {n : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (t₀ s t : ℝ) (x₀ : Vec n) :
    ODE.nonautFlowGlobal F s (ODE.nonautFlowGlobal F t₀ x₀ s) t =
      ODE.nonautFlowGlobal F t₀ x₀ t := by
  let a := min (min t₀ s) t
  let b := max (max t₀ s) t
  have ht₀ : t₀ ∈ Icc a b :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  have hs : s ∈ Icc a b :=
    ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  rw [ODE.nonautFlowGlobal_eq_nonautFlow hs ht hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) _,
    ODE.nonautFlowGlobal_eq_nonautFlow ht₀ hs hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x₀,
    ODE.nonautFlowGlobal_eq_nonautFlow ht₀ ht hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x₀]
  exact ODE.nonautFlow_comp ht₀ hs ht hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x₀

/-- Global inverse law for `ODE.nonautFlowGlobal`: flowing from `t₀` to `s` and back to `t₀`
recovers `x₀`. -/
theorem nonautFlowGlobal_inv {n : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (t₀ s : ℝ) (x₀ : Vec n) :
    ODE.nonautFlowGlobal F s (ODE.nonautFlowGlobal F t₀ x₀ s) t₀ = x₀ := by
  rw [nonautFlowGlobal_comp hF_cont hF_lip t₀ s t₀ x₀, ODE.nonautFlowGlobal_init]

/-- Continuity in the evaluation time `t ↦ ODE.nonautFlowGlobal F s x t`. -/
theorem continuous_nonautFlowGlobal_time {n : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (s : ℝ) (x : Vec n) :
    Continuous (ODE.nonautFlowGlobal F s x) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip s x t).continuousAt

/-! ### 2. Fixed-Time and Forward Path `C^r` Regularity -/

/-- Fixed-time `C^r` smoothness of the global flow `x ↦ ODE.nonautFlowGlobal F s x t`. -/
theorem contDiff_nonautFlowGlobal {n r : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hr : 1 ≤ r) (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_smooth : ∀ t : ℝ, ContDiff ℝ r (F t))
    (hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2))
    (t s : ℝ) :
    ContDiff ℝ r (fun x : Vec n ↦ ODE.nonautFlowGlobal F s x t) := by
  let a := min s t
  let b := max s t
  have hs : s ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hfun : (fun x : Vec n ↦ ODE.nonautFlowGlobal F s x t) =
      fun x : Vec n ↦ ODE.nonautFlow F a b s x t := by
    funext x
    exact ODE.nonautFlowGlobal_eq_nonautFlow hs ht hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x
  rw [hfun]
  have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hm_enat : ((r - 1 : ℕ) : ℕ∞) + 1 = (r : ℕ∞) := by exact_mod_cast hr_sub
  have hm_top : (((r - 1 : ℕ) : ℕ∞) + 1 : ℕ∞ω) = (r : ℕ∞ω) := by exact_mod_cast hr_sub
  rw [← hm_top]
  refine ODE.contDiff_nonautFlow (n := ((r - 1 : ℕ) : ℕ∞)) hs ht
    (fun τ _ ↦ by simpa only [hm_top] using hF_smooth τ)
    (fun k hk ↦ ?_) (fun τ _ ↦ hF_lip τ)
  have hk' : k ≤ r := by
    have : (k : ℕ∞) ≤ (r : ℕ∞) := by simpa only [hm_enat] using hk
    exact_mod_cast this
  exact (hF_iter k hk').continuousOn

/-- Forward `C^r` path regularity `x ↦ (t ↦ ODE.nonautFlowGlobal F s x t)` into `C(Icc a b, Vec n)`
when `s ∈ Icc a b`. -/
theorem contDiff_nonautFlowGlobal_fwd_path {n r : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hr : 1 ≤ r) (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_smooth : ∀ t : ℝ, ContDiff ℝ r (F t))
    (hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2))
    {a b s : ℝ} (hs : s ∈ Icc a b) :
    ContDiff ℝ r (fun x : Vec n ↦
      (⟨fun t : Icc a b ↦ ODE.nonautFlowGlobal F s x t,
        (continuous_nonautFlowGlobal_time hF_cont hF_lip s x).comp
          continuous_subtype_val⟩ : C(Icc a b, Vec n))) := by
  have hfun : (fun x : Vec n ↦
      (⟨fun t : Icc a b ↦ ODE.nonautFlowGlobal F s x t,
        (continuous_nonautFlowGlobal_time hF_cont hF_lip s x).comp
          continuous_subtype_val⟩ : C(Icc a b, Vec n))) =
      fun x : Vec n ↦
        (⟨fun t : Icc a b ↦ ODE.nonautFlow F a b s x t,
          (ODE.continuousOn_nonautFlow hs hF_cont.continuousOn
            (fun τ _ ↦ hF_lip τ) x).comp_continuous continuous_subtype_val
            fun t ↦ t.2⟩ : C(Icc a b, Vec n)) := by
    funext x
    apply ContinuousMap.ext
    intro t
    exact ODE.nonautFlowGlobal_eq_nonautFlow hs t.2 hF_cont.continuousOn
      (fun τ _ ↦ hF_lip τ) x
  rw [hfun]
  have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hm_enat : ((r - 1 : ℕ) : ℕ∞) + 1 = (r : ℕ∞) := by exact_mod_cast hr_sub
  have hm_top : (((r - 1 : ℕ) : ℕ∞) + 1 : ℕ∞ω) = (r : ℕ∞ω) := by exact_mod_cast hr_sub
  rw [← hm_top]
  refine ODE.contDiff_nonautFlow_path (n := ((r - 1 : ℕ) : ℕ∞)) hs hF_cont.continuousOn
    (fun τ _ ↦ by simpa only [hm_top] using hF_smooth τ)
    (fun k hk ↦ ?_) (fun τ _ ↦ hF_lip τ)
  have hk' : k ≤ r := by
    have : (k : ℕ∞) ≤ (r : ℕ∞) := by simpa only [hm_enat] using hk
    exact_mod_cast this
  exact (hF_iter k hk').continuousOn

/-- Continuity in the initial time `t ↦ ODE.nonautFlowGlobal F t η s`. -/
theorem continuous_nonautFlowGlobal_initTime {n r : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hr : 1 ≤ r) (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_smooth : ∀ t : ℝ, ContDiff ℝ r (F t))
    (hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2))
    (s : ℝ) (η : Vec n) :
    Continuous (fun t : ℝ ↦ ODE.nonautFlowGlobal F t η s) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let a := min s t₀ - 1
  let b := max s t₀ + 1
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_left s t₀], by linarith [le_max_left s t₀]⟩
  have ht₀_oo : t₀ ∈ Ioo a b :=
    ⟨by linarith [min_le_right s t₀], by linarith [le_max_right s t₀]⟩
  have ht₀ : t₀ ∈ Icc a b := Ioo_subset_Icc_self ht₀_oo
  have hdiff : DifferentiableAt ℝ (fun y : Vec n ↦ ODE.nonautFlow F a b t₀ y s) η := by
    have heq : (fun y : Vec n ↦ ODE.nonautFlow F a b t₀ y s) =
        fun y : Vec n ↦ ODE.nonautFlowGlobal F t₀ y s := by
      funext y
      exact (ODE.nonautFlowGlobal_eq_nonautFlow ht₀ hs hF_cont.continuousOn
        (fun τ _ ↦ hF_lip τ) y).symm
    rw [heq]
    have hcd := contDiff_nonautFlowGlobal hr hF_cont hF_lip hF_smooth hF_iter s t₀
    exact hcd.differentiable (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hr)) η
  have hdw := ODE.hasDerivWithinAt_nonautFlow_initTime ht₀ hs hF_cont.continuousOn
    (fun τ _ ↦ hF_lip τ) hdiff
  have hcont_at : ContinuousAt (fun u : ℝ ↦ ODE.nonautFlow F a b u η s) t₀ :=
    hdw.continuousWithinAt.continuousAt (Icc_mem_nhds ht₀_oo.1 ht₀_oo.2)
  refine hcont_at.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht₀_oo.1 ht₀_oo.2] with u hu
  exact ODE.nonautFlowGlobal_eq_nonautFlow hu hs hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) η

/-! ### 3. Basis Norm Bound and Path-Evaluation Continuity of `iteratedFDeriv` -/

/-- Joint evaluation map `(γ, t) ↦ γ t` is continuous on `C(K, F) × K` for compact `K`. -/
private lemma continuous_eval_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {F : Type*} [NormedAddCommGroup F] :
    Continuous (fun p : C(K, F) × K ↦ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨γ₀, t₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : ∀ᶠ γ : C(K, F) in 𝓝 γ₀, dist γ γ₀ < ε / 2 :=
    Metric.ball_mem_nhds γ₀ (half_pos hε)
  have h2 : ∀ᶠ t : K in 𝓝 t₀, dist (γ₀ t) (γ₀ t₀) < ε / 2 :=
    Metric.tendsto_nhds.mp γ₀.continuous.continuousAt (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [(h1.prod_inl _).and (h2.prod_inr _)] with ⟨γ, t⟩ hpair
  exact (dist_triangle (γ t) (γ₀ t) (γ₀ t₀)).trans_lt
    ((add_lt_add ((ContinuousMap.dist_apply_le_dist t).trans_lt hpair.1) hpair.2).trans_eq
      (add_halves ε))

/-- Operator norm bound on `ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Vec n) F` via the
standard orthonormal basis of `Vec n`. -/
private lemma norm_continuousMultilinearMap_le_sum_basis {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Vec n) F) :
    ‖T‖ ≤ ∑ α : Fin k → Fin n,
      ‖T (fun j ↦ EuclideanSpace.basisFun (Fin n) ℝ (α j))‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = fun j ↦ ∑ i : Fin n, (v j i) • b i := by
    ext1 j
    have h1 := (b.sum_repr' (v j)).symm
    simpa [b, EuclideanSpace.inner_single_left] using h1
  have hTv : T v = ∑ α : Fin k → Fin n, (∏ j : Fin k, v j (α j)) • T (fun j ↦ b (α j)) := by
    calc T v = T (fun j ↦ ∑ i : Fin n, (v j i) • b i) := by conv_lhs => rw [hv]
      _ = ∑ α : Fin k → Fin n, T (fun j ↦ (v j (α j)) • b (α j)) :=
          T.map_sum (fun j i ↦ (v j i) • b i)
      _ = ∑ α : Fin k → Fin n, (∏ j : Fin k, v j (α j)) • T (fun j ↦ b (α j)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          exact T.map_smul_univ (fun j ↦ v j (α j)) (fun j ↦ b (α j))
  calc ‖T v‖
      = ‖∑ α : Fin k → Fin n, (∏ j : Fin k, v j (α j)) • T (fun j ↦ b (α j))‖ := by
          rw [hTv]
    _ ≤ ∑ α : Fin k → Fin n, ‖(∏ j : Fin k, v j (α j)) • T (fun j ↦ b (α j))‖ :=
          norm_sum_le _ _
    _ = ∑ α : Fin k → Fin n, (∏ j : Fin k, ‖v j (α j)‖) * ‖T (fun j ↦ b (α j))‖ := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [norm_smul, norm_prod]
    _ ≤ ∑ α : Fin k → Fin n, (∏ j : Fin k, ‖v j‖) * ‖T (fun j ↦ b (α j))‖ := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          gcongr with j
          exact PiLp.norm_apply_le (v j) (α j)
    _ = (∑ α : Fin k → Fin n, ‖T (fun j ↦ b (α j))‖) * ∏ j : Fin k, ‖v j‖ := by
          rw [← Finset.mul_sum, mul_comm]

/-- If `Φ : Vec n → C(K, F)` is `C^r` on a compact space `K`, then for every `k ≤ r`,
`(t, x) ↦ iteratedFDeriv ℝ k (fun y ↦ Φ y t) x` is jointly continuous on `K × Vec n`. -/
theorem continuous_iteratedFDeriv_of_contDiff_path {n r k : ℕ} {K F : Type*}
    [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : Vec n → C(K, F)} (hΦ : ContDiff ℝ r Φ) (hk : k ≤ r) :
    Continuous (fun p : K × Vec n ↦ iteratedFDeriv ℝ k (fun y ↦ Φ y p.1) p.2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let M : Vec n → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Vec n) C(K, F) :=
    fun x ↦ iteratedFDeriv ℝ k Φ x
  have hM : Continuous M := hΦ.continuous_iteratedFDeriv (by exact_mod_cast hk)
  have heq : (fun p : K × Vec n ↦ iteratedFDeriv ℝ k (fun y ↦ Φ y p.1) p.2) =
      fun p : K × Vec n ↦
        (ContinuousMap.evalCLM (R := ℝ) p.1).compContinuousMultilinearMap (M p.2) := by
    ext p v
    exact congrArg (fun T ↦ T v)
      ((ContinuousMap.evalCLM (R := ℝ) p.1).iteratedFDeriv_comp_left
        (f := Φ) (x := p.2) hΦ.contDiffAt (by exact_mod_cast hk))
  rw [heq, continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let T : K × Vec n → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Vec n) F :=
    fun p ↦ (ContinuousMap.evalCLM (R := ℝ) p.1).compContinuousMultilinearMap (M p.2)
  have hbound : ∀ p : K × Vec n,
      ‖T p - T p₀‖ ≤ ∑ α : Fin k → Fin n,
        ‖M p.2 (fun j ↦ b (α j)) p.1 - M p₀.2 (fun j ↦ b (α j)) p₀.1‖ := fun p ↦ by
    refine (norm_continuousMultilinearMap_le_sum_basis (T p - T p₀)).trans_eq ?_
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rfl
  have hg_cont : Continuous (fun p : K × Vec n ↦ ∑ α : Fin k → Fin n,
      ‖M p.2 (fun j ↦ b (α j)) p.1 - M p₀.2 (fun j ↦ b (α j)) p₀.1‖) := by
    have hterm : ∀ α : Fin k → Fin n,
        Continuous (fun p : K × Vec n ↦
          ‖M p.2 (fun j ↦ b (α j)) p.1 - M p₀.2 (fun j ↦ b (α j)) p₀.1‖) := fun α ↦ by
      have hα : Continuous (fun p : K × Vec n ↦ M p.2 (fun j ↦ b (α j)) p.1) := by
        have h1 : Continuous (fun p : K × Vec n ↦ M p.2 (fun j ↦ b (α j))) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Vec n) C(K, F)
            (fun j ↦ b (α j))).continuous.comp (hM.comp continuous_snd)
        exact continuous_eval_compact.comp (h1.prodMk continuous_fst)
      exact (hα.sub continuous_const).norm
    clear hM heq T hbound
    induction (Finset.univ : Finset (Fin k → Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, Pi.add_def] using (hterm a).add ih
  have hsum : Tendsto (fun p : K × Vec n ↦ ∑ α : Fin k → Fin n,
      ‖M p.2 (fun j ↦ b (α j)) p.1 - M p₀.2 (fun j ↦ b (α j)) p₀.1‖) (𝓝 p₀) (𝓝 0) := by
    simpa using (hg_cont.continuousAt (x := p₀)).tendsto
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsum

/-- Joint continuity of `(t, x) ↦ iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlowGlobal F s y t) x`
for all `k ≤ r`. -/
theorem continuous_iteratedFDeriv_nonautFlowGlobal_fwd {n r : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hr : 1 ≤ r) (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_smooth : ∀ t : ℝ, ContDiff ℝ r (F t))
    (hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2))
    (s : ℝ) {k : ℕ} (hk : k ≤ r) :
    Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (fun x ↦ ODE.nonautFlowGlobal F s x p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, x₀⟩
  let a := min s t₀ - 1
  let b := max s t₀ + 1
  have hab : a ≤ b := by linarith [min_le_left s t₀, le_max_left s t₀]
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_left s t₀], by linarith [le_max_left s t₀]⟩
  have ht₀ : t₀ ∈ Ioo a b :=
    ⟨by linarith [min_le_right s t₀], by linarith [le_max_right s t₀]⟩
  have hpath := contDiff_nonautFlowGlobal_fwd_path hr hF_cont hF_lip hF_smooth hF_iter hs
  have hcont_Icc := continuous_iteratedFDeriv_of_contDiff_path hpath hk
  have hproj_cont : Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (fun x ↦ ODE.nonautFlowGlobal F s x (projIcc a b hab p.1 : ℝ)) p.2) :=
    hcont_Icc.comp ((continuous_projIcc (h := hab)).prodMap continuous_id)
  refine hproj_cont.continuousAt.congr_of_eventuallyEq ?_
  have hnhds : Icc a b ×ˢ (univ : Set (Vec n)) ∈ 𝓝 (t₀, x₀) :=
    prod_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2) Filter.univ_mem
  filter_upwards [hnhds] with ⟨t, x⟩ ⟨ht, _⟩
  simp only [projIcc_of_mem hab ht]

/-! ### 4. Joint `C^1` Time-Space Regularity -/

theorem continuous_uncurry_of_iter0 {K E F : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : K → E → F} (h0 : Continuous (fun p : K × E ↦ iteratedFDeriv ℝ 0 (G p.1) p.2)) :
    Continuous (Function.uncurry G) := by
  have hfun : Function.uncurry G = (continuousMultilinearCurryFin0 ℝ E F) ∘
      (fun p : K × E ↦ iteratedFDeriv ℝ 0 (G p.1) p.2) := by
    ext p
    simp [Function.uncurry, continuousMultilinearCurryFin0_apply]
  rw [hfun]
  exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp h0

theorem continuous_fderiv_of_iter1 {K E F : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : K → E → F} (h1 : Continuous (fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2)) :
    Continuous (fun p : K × E ↦ fderiv ℝ (G p.1) p.2) := by
  have hfun : (fun p : K × E ↦ fderiv ℝ (G p.1) p.2) =
      (continuousMultilinearCurryFin1 ℝ E F) ∘
        (fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) := by
    ext p v
    simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]
  exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp h1

/-- Joint `C^1` regularity of `(x, t) ↦ ODE.nonautFlowGlobal F s x t` for fixed `s : ℝ`. -/
theorem contDiff_nonautFlowGlobal_time_space_one {n r : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hr : 1 ≤ r) (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_smooth : ∀ t : ℝ, ContDiff ℝ r (F t))
    (hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2))
    (s : ℝ) :
    ContDiff ℝ 1 (fun p : Vec n × ℝ ↦ ODE.nonautFlowGlobal F s p.1 p.2) := by
  let φ : Vec n × ℝ → Vec n := fun p ↦ ODE.nonautFlowGlobal F s p.1 p.2
  let A : Vec n × ℝ → LinOp n := fun p ↦ fderiv ℝ (fun y ↦ ODE.nonautFlowGlobal F s y p.2) p.1
  have hA_cont : Continuous A :=
    (continuous_fderiv_of_iter1 (G := fun t y ↦ ODE.nonautFlowGlobal F s y t)
      (continuous_iteratedFDeriv_nonautFlowGlobal_fwd hr hF_cont hF_lip hF_smooth hF_iter s
        hr)).comp continuous_swap
  have hφ_cont : Continuous φ :=
    (continuous_uncurry_of_iter0 (G := fun t y ↦ ODE.nonautFlowGlobal F s y t)
      (continuous_iteratedFDeriv_nonautFlowGlobal_fwd hr hF_cont hF_lip hF_smooth hF_iter s
        (Nat.zero_le r))).comp continuous_swap
  let D : Vec n × ℝ → (Vec n × ℝ →L[ℝ] Vec n) := fun p ↦
    (A p).comp (ContinuousLinearMap.fst ℝ (Vec n) ℝ) +
      ContinuousLinearMap.smulRightL ℝ (Vec n × ℝ) (Vec n)
        (ContinuousLinearMap.snd ℝ (Vec n) ℝ) (F p.2 (φ p))
  have hD_cont : Continuous D := by
    have h1 : Continuous (fun p : Vec n × ℝ ↦
        (A p).comp (ContinuousLinearMap.fst ℝ (Vec n) ℝ)) :=
      hA_cont.clm_comp_const (ContinuousLinearMap.fst ℝ (Vec n) ℝ)
    have hv : Continuous (fun p : Vec n × ℝ ↦ F p.2 (φ p)) :=
      hF_cont.comp (continuous_snd.prodMk hφ_cont)
    have h2 : Continuous (fun p : Vec n × ℝ ↦
        ContinuousLinearMap.smulRightL ℝ (Vec n × ℝ) (Vec n)
          (ContinuousLinearMap.snd ℝ (Vec n) ℝ) (F p.2 (φ p))) :=
      (ContinuousLinearMap.smulRightL ℝ (Vec n × ℝ) (Vec n)
        (ContinuousLinearMap.snd ℝ (Vec n) ℝ)).continuous.comp hv
    exact h1.add h2
  have hHasFDeriv : ∀ p₀ : Vec n × ℝ, HasFDerivAt φ (D p₀) p₀ := fun ⟨x₀, t₀⟩ ↦ by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hc2 : 0 < c / 2 := half_pos hc
    obtain ⟨δ₁, hδ₁, hA_near⟩ := Metric.continuousAt_iff.mp (hA_cont.continuousAt (x := (x₀, t₀)))
      (c / 2) hc2
    have hderiv := ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip s x₀ t₀
    obtain ⟨δ₂, hδ₂, ht_near⟩ := Metric.mem_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hderiv) hc2)
    refine Metric.mem_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨x, t⟩ hp ↦ ?_⟩
    have hp1 : dist (x, t) (x₀, t₀) < δ₁ := (Metric.mem_ball.mp hp).trans_le (min_le_left _ _)
    have hp2 : dist t t₀ < δ₂ :=
      (le_max_right (dist x x₀) (dist t t₀)).trans_lt
        ((Metric.mem_ball.mp hp).trans_le (min_le_right _ _))
    have hsp_diff : ∀ z : Vec n, DifferentiableAt ℝ (fun y ↦ φ (y, t)) z :=
      fun z ↦ (contDiff_nonautFlowGlobal hr hF_cont hF_lip hF_smooth hF_iter t s).differentiable
        (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hr)) z
    have hsp_bound : ∀ z ∈ segment ℝ x₀ x,
        ‖fderiv ℝ (fun y ↦ φ (y, t)) z - A (x₀, t₀)‖ ≤ c / 2 := fun z hz ↦ by
      have hz_dist : dist z x₀ < δ₁ := by
        rw [dist_eq_norm]
        exact (norm_sub_le_of_mem_segment hz).trans_lt
          (by simpa only [Prod.dist_eq, dist_eq_norm] using
            (le_max_left (dist x x₀) (dist t t₀)).trans_lt hp1)
      have ht_dist : dist t t₀ < δ₁ := (le_max_right (dist x x₀) (dist t t₀)).trans_lt hp1
      have hzt_dist : dist (z, t) (x₀, t₀) < δ₁ := by
        rw [Prod.dist_eq]
        exact max_lt hz_dist ht_dist
      rw [← dist_eq_norm]
      exact (hA_near hzt_dist).le
    have hspatial : ‖φ (x, t) - φ (x₀, t) - A (x₀, t₀) (x - x₀)‖ ≤
        (c / 2) * ‖(x, t) - (x₀, t₀)‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
        (fun z _ ↦ hsp_diff z) hsp_bound (convex_segment (𝕜 := ℝ) x₀ x)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      exact hmvt.trans (mul_le_mul_of_nonneg_left (norm_fst_le ((x, t) - (x₀, t₀))) hc2.le)
    have htemporal : ‖φ (x₀, t) - φ (x₀, t₀) - (t - t₀) • F t₀ (φ (x₀, t₀))‖ ≤
        (c / 2) * ‖(x, t) - (x₀, t₀)‖ := by
      have ht_b := ht_near (Metric.mem_ball.mpr hp2)
      exact ht_b.trans (mul_le_mul_of_nonneg_left (norm_snd_le ((x, t) - (x₀, t₀))) hc2.le)
    have hsplit : φ (x, t) - φ (x₀, t₀) - D (x₀, t₀) ((x, t) - (x₀, t₀)) =
        (φ (x, t) - φ (x₀, t) - A (x₀, t₀) (x - x₀)) +
          (φ (x₀, t) - φ (x₀, t₀) - (t - t₀) • F t₀ (φ (x₀, t₀))) := by
      simp [D]
      abel
    change ‖φ (x, t) - φ (x₀, t₀) - D (x₀, t₀) ((x, t) - (x₀, t₀))‖ ≤ c * ‖(x, t) - (x₀, t₀)‖
    rw [hsplit]
    calc ‖(φ (x, t) - φ (x₀, t) - A (x₀, t₀) (x - x₀)) +
            (φ (x₀, t) - φ (x₀, t₀) - (t - t₀) • F t₀ (φ (x₀, t₀)))‖
        ≤ ‖φ (x, t) - φ (x₀, t) - A (x₀, t₀) (x - x₀)‖ +
            ‖φ (x₀, t) - φ (x₀, t₀) - (t - t₀) • F t₀ (φ (x₀, t₀))‖ := norm_add_le _ _
      _ ≤ (c / 2) * ‖(x, t) - (x₀, t₀)‖ + (c / 2) * ‖(x, t) - (x₀, t₀)‖ :=
          add_le_add hspatial htemporal
      _ = c * ‖(x, t) - (x₀, t₀)‖ := by ring
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hHasFDeriv p).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ φ = D := funext fun p ↦ (hHasFDeriv p).fderiv
  rw [hfderiv]
  exact hD_cont

/-! ### 5. Time-Dependent Linear-Operator Regularity Helpers -/

/-- Continuity of `t ↦ L t : K → LinOp n` from joint continuity of `(t, x) ↦ L t x`. -/
theorem continuous_linOp_of_continuous_apply {n : ℕ} {K : Type*} [TopologicalSpace K]
    {L : K → LinOp n} (hL : Continuous (fun p : K × Vec n ↦ L p.1 p.2)) :
    Continuous L := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ t : K, ‖L t - L t₀‖ ≤ ∑ i : Fin n, ‖L t (b i) - L t₀ (b i)‖ := fun t ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
    have hv : v = ∑ i : Fin n, (v i) • b i := by
      have h1 := (b.sum_repr' v).symm
      simpa [b, EuclideanSpace.inner_single_left] using h1
    calc ‖(L t - L t₀) v‖
        = ‖∑ i : Fin n, (v i) • (L t (b i) - L t₀ (b i))‖ := by
            conv_lhs => rw [hv]
            simp [map_sum, map_smul]
      _ ≤ ∑ i : Fin n, ‖(v i) • (L t (b i) - L t₀ (b i))‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖v i‖ * ‖L t (b i) - L t₀ (b i)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul]
      _ ≤ ∑ i : Fin n, ‖v‖ * ‖L t (b i) - L t₀ (b i)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
      _ = (∑ i : Fin n, ‖L t (b i) - L t₀ (b i)‖) * ‖v‖ := by
            rw [← Finset.mul_sum, mul_comm]
  have hg_cont : Continuous (fun t : K ↦ ∑ i : Fin n, ‖L t (b i) - L t₀ (b i)‖) := by
    have hterm : ∀ i : Fin n, Continuous (fun t : K ↦ ‖L t (b i) - L t₀ (b i)‖) := fun i ↦
      ((hL.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
    clear hbound
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, Pi.add_def] using (hterm a).add ih
  have hsum : Tendsto (fun t : K ↦ ∑ i : Fin n, ‖L t (b i) - L t₀ (b i)‖) (𝓝 t₀) (𝓝 0) := by
    simpa using (hg_cont.continuousAt (x := t₀)).tendsto
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsum

/-- Joint continuity of `(t, x) ↦ iteratedFDeriv ℝ k (L t) x` for every `k : ℕ` whenever
`L : K → (E →L[ℝ] F)` is continuous. -/
theorem continuous_iteratedFDeriv_linOp {K E F : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : K → E →L[ℝ] F} (hL : Continuous L) (k : ℕ) :
    Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ L p.1 x) p.2) := by
  cases k with
  | zero =>
    have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ 0 (fun x ↦ L p.1 x) p.2) =
        (continuousMultilinearCurryFin0 ℝ E F).symm ∘ (fun p : K × E ↦ L p.1 p.2) := by
      ext p
      simp
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp
      ((hL.comp continuous_fst).clm_apply continuous_snd)
  | succ k =>
    cases k with
    | zero =>
      have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ 1 (fun x ↦ L p.1 x) p.2) =
          (continuousMultilinearCurryFin1 ℝ E F).symm ∘ (fun p : K × E ↦ L p.1) := by
        ext p v
        simp
      rw [hfun]
      exact (continuousMultilinearCurryFin1 ℝ E F).symm.continuous.comp (hL.comp continuous_fst)
    | succ m =>
      have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ (m + 2) (fun x ↦ L p.1 x) p.2) =
          fun _ ↦ 0 := by
        ext p v
        have hf : fderiv ℝ (fun x : E ↦ L p.1 x) = fun _ ↦ L p.1 := by
          ext x w
          simp
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hf,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (L p.1), Pi.zero_apply, map_zero,
          zero_apply]
      rw [hfun]
      exact continuous_const

/-- `C^r` path smoothness of `x ↦ (t ↦ L t x)` into `C(K, F)` for any continuous
`L : K → E →L[ℝ] F` on a compact space `K` and any `r : ℕ∞ω`. -/
theorem contDiff_linOp_path {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : K → E →L[ℝ] F} (hL : Continuous L) (r : ℕ∞ω) :
    ContDiff ℝ r (fun x : E ↦
      (⟨fun t : K ↦ L t x, hL.clm_apply continuous_const⟩ : C(K, F))) := by
  let T : E →L[ℝ] C(K, F) :=
    (ContinuousMap.applyContinuousLinearMap ⟨L, hL⟩).comp (ContinuousLinearMap.const ℝ K)
  have hT : (fun x : E ↦
      (⟨fun t : K ↦ L t x, hL.clm_apply continuous_const⟩ : C(K, F))) = T := by
    ext x t
    simp [T, ContinuousMap.applyContinuousLinearMap_apply]
  rw [hT]
  exact T.contDiff

/-- Joint continuity of `(t, x) ↦ iteratedFDeriv ℝ k (L t) x` from joint continuity of
`(t, x) ↦ L t x` on `K × Vec n`. -/
theorem continuous_iteratedFDeriv_linOp_of_continuous_apply {n : ℕ} {K : Type*}
    [TopologicalSpace K] {L : K → LinOp n}
    (hL : Continuous (fun p : K × Vec n ↦ L p.1 p.2)) (k : ℕ) :
    Continuous (fun p : K × Vec n ↦ iteratedFDeriv ℝ k (fun x ↦ L p.1 x) p.2) :=
  continuous_iteratedFDeriv_linOp (continuous_linOp_of_continuous_apply hL) k

end Papers.arxiv_2310_09936

end
