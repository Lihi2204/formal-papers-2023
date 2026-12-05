module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08093.Defs
public import PaperLib.Analysis.Variational.WeakStarCompactness
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convergence Tools, Stability Lemmas, and Measurable Selection

This module establishes the support-function calculus, weak upper semicontinuity lemmas,
Lemma 2 (equi-uniformly subsmooth stability of Clarke distance subdifferentials),
Lemma 3 (weak-limit membership from convex-hull tails and support-function upper
semicontinuity), Proposition 3 (measurable approximate-projection selection via Castaing
representations), Hilbert-space Mazur/Arzelà–Ascoli convergence tools, and the convex
sublevel separation oracle from Juan Guillermo Garrido and Emilio Vilches,
*"Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes"*
(`arXiv:2308.08093`), using only standard Lean axioms.
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace NNReal Pointwise
open Filter Metric Set Topology MeasureTheory

public section

section SupportFunctionCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotonicity of the extended-real support function with respect to set inclusion. -/
theorem supportFun_mono {ξ : H} {A B : Set H} (hAB : A ⊆ B) :
    supportFun ξ A ≤ supportFun ξ B :=
  supportFun_le_iff.mpr fun _ hz ↦ le_supportFun_of_mem (hAB hz)

/-- Scaling a set by any real scalar `α` moves the scalar onto the direction vector. -/
theorem supportFun_smul (ξ : H) (α : ℝ) (S : Set H) :
    supportFun ξ (α • S) = supportFun (α • ξ) S := by
  apply le_antisymm
  · refine supportFun_le_iff.mpr fun z hz ↦ ?_
    rcases Set.mem_smul_set.mp hz with ⟨u, hu, rfl⟩
    have hinner : ⟪ξ, α • u⟫_ℝ = ⟪α • ξ, u⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_smul_left]
    rw [hinner]
    exact le_supportFun_of_mem hu
  · refine supportFun_le_iff.mpr fun u hu ↦ ?_
    have hinner : ⟪α • ξ, u⟫_ℝ = ⟪ξ, α • u⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [hinner]
    exact le_supportFun_of_mem (Set.smul_mem_smul_set hu)

/-- Negating a set negates the direction of the support function. -/
theorem supportFun_neg (ξ : H) (S : Set H) :
    supportFun ξ (-S) = supportFun (-ξ) S := by
  have h1 : (-S : Set H) = (-1 : ℝ) • S := by
    ext z
    simp [Set.mem_neg]
  rw [h1, supportFun_smul, neg_one_smul]

/-- For `α ≥ 0` and nonempty `S`, `supportFun ξ (α • S) = α * supportFun ξ S`. -/
theorem supportFun_smul_of_nonneg {ξ : H} {α : ℝ} (hα : 0 ≤ α) {S : Set H} (hS : S.Nonempty) :
    supportFun ξ (α • S) = (α : EReal) * supportFun ξ S := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp only [EReal.coe_zero, zero_mul]
    apply le_antisymm
    · refine supportFun_le_iff.mpr fun z hz ↦ ?_
      rcases Set.mem_smul_set.mp hz with ⟨u, _, rfl⟩
      simp
    · rcases hS with ⟨u, hu⟩
      have h0 : (0 : H) ∈ (0 : ℝ) • S := ⟨u, hu, zero_smul ℝ u⟩
      simpa using le_supportFun_of_mem (ξ := ξ) h0
  · apply le_antisymm
    · refine supportFun_le_iff.mpr fun z hz ↦ ?_
      rcases Set.mem_smul_set.mp hz with ⟨u, hu, rfl⟩
      rw [real_inner_smul_right, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (le_supportFun_of_mem hu)
        (EReal.coe_nonneg.mpr hα_pos.le)
    · rcases hS with ⟨u₀, hu₀⟩
      have hne_bot : supportFun ξ S ≠ ⊥ := fun hbot ↦
        EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ le_supportFun_of_mem (ξ := ξ) hu₀))
      cases hval : supportFun ξ S with
      | bot => exact absurd hval hne_bot
      | top =>
        rw [EReal.coe_mul_top_of_pos hα_pos]
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        induction c using EReal.rec with
        | bot => exact bot_le
        | top => exact absurd hc (lt_irrefl _)
        | coe r =>
          have hnot : ¬ supportFun ξ S ≤ ((r / α : ℝ) : EReal) := by
            rw [hval]; exact not_le_of_gt (EReal.coe_lt_top _)
          rw [supportFun_le_iff] at hnot
          push Not at hnot
          rcases hnot with ⟨u, hu, hru⟩
          have hmul : r < ⟪ξ, α • u⟫_ℝ := by
            rw [real_inner_smul_right]
            exact (div_lt_iff₀' hα_pos).mp (EReal.coe_lt_coe_iff.mp hru)
          exact (EReal.coe_le_coe_iff.mpr hmul.le).trans
            (le_supportFun_of_mem (Set.smul_mem_smul_set hu))
      | coe s =>
        rw [← EReal.coe_mul]
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        induction c using EReal.rec with
        | bot => exact bot_le
        | top => exact absurd hc (not_lt_of_ge le_top)
        | coe r =>
          have hlt : r / α < s := (div_lt_iff₀' hα_pos).mpr (EReal.coe_lt_coe_iff.mp hc)
          have hnot : ¬ supportFun ξ S ≤ ((r / α : ℝ) : EReal) := by
            rw [hval]; exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr hlt)
          rw [supportFun_le_iff] at hnot
          push Not at hnot
          rcases hnot with ⟨u, hu, hru⟩
          have hmul : r < ⟪ξ, α • u⟫_ℝ := by
            rw [real_inner_smul_right]
            exact (div_lt_iff₀' hα_pos).mp (EReal.coe_lt_coe_iff.mp hru)
          exact (EReal.coe_le_coe_iff.mpr hmul.le).trans
            (le_supportFun_of_mem (Set.smul_mem_smul_set hu))

/-- Subadditivity of the support function on Minkowski sums. -/
theorem supportFun_add_le (ξ : H) (A B : Set H) :
    supportFun ξ (A + B) ≤ supportFun ξ A + supportFun ξ B := by
  refine supportFun_le_iff.mpr fun z hz ↦ ?_
  rcases Set.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
  rw [inner_add_right, EReal.coe_add]
  exact add_le_add (le_supportFun_of_mem ha) (le_supportFun_of_mem hb)

/-- Additivity of the support function for nonempty sets. -/
theorem supportFun_add {ξ : H} {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) :
    supportFun ξ (A + B) = supportFun ξ A + supportFun ξ B := by
  apply le_antisymm (supportFun_add_le ξ A B)
  rcases hA with ⟨a₀, ha₀⟩
  rcases hB with ⟨b₀, hb₀⟩
  have hA_bot : supportFun ξ A ≠ ⊥ := fun h ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (h ▸ le_supportFun_of_mem (ξ := ξ) ha₀))
  have hB_bot : supportFun ξ B ≠ ⊥ := fun h ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (h ▸ le_supportFun_of_mem (ξ := ξ) hb₀))
  cases hA_val : supportFun ξ A with
  | bot => exact absurd hA_val hA_bot
  | top =>
    rw [EReal.top_add_of_ne_bot hB_bot]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hc (lt_irrefl _)
    | coe r =>
      have hnot : ¬ supportFun ξ A ≤ ((r - ⟪ξ, b₀⟫_ℝ : ℝ) : EReal) := by
        rw [hA_val]; exact not_le_of_gt (EReal.coe_lt_top _)
      rw [supportFun_le_iff] at hnot
      push Not at hnot
      rcases hnot with ⟨a, ha, hra⟩
      have hra' : r - ⟪ξ, b₀⟫_ℝ < ⟪ξ, a⟫_ℝ := EReal.coe_lt_coe_iff.mp hra
      have hle : r ≤ ⟪ξ, a + b₀⟫_ℝ := by rw [inner_add_right]; linarith
      exact (EReal.coe_le_coe_iff.mpr hle).trans
        (le_supportFun_of_mem (Set.add_mem_add ha hb₀))
  | coe sA =>
    cases hB_val : supportFun ξ B with
    | bot => exact absurd hB_val hB_bot
    | top =>
      rw [EReal.coe_add_top]
      refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      induction c using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hc (lt_irrefl _)
      | coe r =>
        have hnot : ¬ supportFun ξ B ≤ ((r - ⟪ξ, a₀⟫_ℝ : ℝ) : EReal) := by
          rw [hB_val]; exact not_le_of_gt (EReal.coe_lt_top _)
        rw [supportFun_le_iff] at hnot
        push Not at hnot
        rcases hnot with ⟨b, hb, hrb⟩
        have hrb' : r - ⟪ξ, a₀⟫_ℝ < ⟪ξ, b⟫_ℝ := EReal.coe_lt_coe_iff.mp hrb
        have hle : r ≤ ⟪ξ, a₀ + b⟫_ℝ := by rw [inner_add_right]; linarith
        exact (EReal.coe_le_coe_iff.mpr hle).trans
          (le_supportFun_of_mem (Set.add_mem_add ha₀ hb))
    | coe sB =>
      rw [← EReal.coe_add]
      refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      induction c using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hc (not_lt_of_ge le_top)
      | coe r =>
        have hr : r < sA + sB := EReal.coe_lt_coe_iff.mp hc
        let ε : ℝ := (sA + sB - r) / 2
        have hε : 0 < ε := by positivity
        have hnotA : ¬ supportFun ξ A ≤ ((sA - ε : ℝ) : EReal) := by
          rw [hA_val]; exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith))
        have hnotB : ¬ supportFun ξ B ≤ ((sB - ε : ℝ) : EReal) := by
          rw [hB_val]; exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith))
        rw [supportFun_le_iff] at hnotA hnotB
        push Not at hnotA hnotB
        rcases hnotA with ⟨a, ha, ha_gt⟩
        rcases hnotB with ⟨b, hb, hb_gt⟩
        have ha' : sA - ε < ⟪ξ, a⟫_ℝ := EReal.coe_lt_coe_iff.mp ha_gt
        have hb' : sB - ε < ⟪ξ, b⟫_ℝ := EReal.coe_lt_coe_iff.mp hb_gt
        have hle : r ≤ ⟪ξ, a + b⟫_ℝ := by
          rw [inner_add_right]; dsimp only [ε] at ha' hb'; linarith
        exact (EReal.coe_le_coe_iff.mpr hle).trans
          (le_supportFun_of_mem (Set.add_mem_add ha hb))

/-- The support function of the Clarke gradient subdifferential of a locally Lipschitz function
equals its Clarke directional derivative. -/
theorem supportFun_clarkeGradSubdiff_eq_clarkeDirDeriv [CompleteSpace H] {K : ℝ} {g : H → ℝ}
    {y : H} (hg : VariationalAnalysis.IsLocallyLipschitzWithAt K g y) (ξ : H) :
    supportFun ξ (VariationalAnalysis.clarkeGradSubdiff g y) =
      VariationalAnalysis.clarkeDirDeriv g y ξ := by
  apply le_antisymm
  · refine supportFun_le_iff.mpr fun v hv ↦ ?_
    rw [real_inner_comm]
    exact VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hv ξ
  · obtain ⟨v, hv, heq⟩ := hg.exists_mem_clarkeGradSubdiff_inner_eq ξ
    rw [← heq, real_inner_comm]
    exact le_supportFun_of_mem hv

/-- A continuous linear functional on `H` is continuous as a function on `WeakSpace ℝ H`. -/
private lemma continuous_clm_comp_toWeakSpace_symm (f : StrongDual ℝ H) :
    Continuous (fun w : WeakSpace ℝ H ↦ f ((toWeakSpace ℝ H).symm w)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ H).flip f

/-- Weak convergence `u n ⇀ u` implies convergence `f (u n) → f u` for every continuous linear
functional `f`. -/
private lemma tendsto_clm_of_tendsto_toWeakSpace {u : ℕ → H} {u₀ : H}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)))
    (f : StrongDual ℝ H) :
    Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f u₀)) := by
  have h := (continuous_clm_comp_toWeakSpace_symm f).continuousAt.tendsto.comp hu
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using h

/-- Weak convergence `u n ⇀ u` implies inner-product convergence `⟪ξ, u n⟫ → ⟪ξ, u⟫`. -/
private lemma tendsto_inner_of_tendsto_toWeakSpace {u : ℕ → H} {u₀ : H}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀))) (ξ : H) :
    Tendsto (fun n ↦ ⟪ξ, u n⟫_ℝ) atTop (𝓝 ⟪ξ, u₀⟫_ℝ) := by
  simpa [innerSL_apply_apply] using tendsto_clm_of_tendsto_toWeakSpace hu (innerSL ℝ ξ)

/-- Helper: if `a ≤ r` for every real `r` strictly above `b`, then `a ≤ b`. -/
private lemma ereal_le_of_forall_real_gt {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  induction b using EReal.rec with
  | top => exact le_top
  | bot =>
    induction a using EReal.rec with
    | bot => exact le_rfl
    | top =>
      exact absurd (h 0 (EReal.bot_lt_coe 0)) (not_le_of_gt (EReal.coe_lt_top 0))
    | coe s =>
      have : s ≤ s - 1 := EReal.coe_le_coe_iff.mp (h (s - 1) (EReal.bot_lt_coe (s - 1)))
      linarith
  | coe r₀ =>
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact absurd hc (not_lt_of_ge bot_le)
    | top => exact le_top
    | coe r => exact h r hc

/-- Upper semicontinuity of the support function for a set-valued map that is upper
semicontinuous from strong `H` into weak `H_w`. -/
theorem IsUpperSemicontWeak.limsup_supportFun_le {G : H → Set H} (hG : IsUpperSemicontWeak G)
    {xseq : ℕ → H} {x : H} (hx : Tendsto xseq atTop (𝓝 x)) (ξ : H) :
    Filter.limsup (fun n ↦ supportFun ξ (G (xseq n))) atTop ≤ supportFun ξ (G x) := by
  refine ereal_le_of_forall_real_gt fun c hc ↦ ?_
  let C : Set H := {z : H | c ≤ ⟪ξ, z⟫_ℝ}
  have hC_weak : IsClosed ((toWeakSpace ℝ H).symm ⁻¹' C) := by
    have hcont : Continuous (fun w : WeakSpace ℝ H ↦ ⟪ξ, (toWeakSpace ℝ H).symm w⟫_ℝ) := by
      simpa [innerSL_apply_apply] using continuous_clm_comp_toWeakSpace_symm (innerSL ℝ ξ)
    exact isClosed_Ici.preimage hcont
  have hS_closed : IsClosed {y : H | (G y ∩ C).Nonempty} :=
    (isUpperSemicontWeak_iff.mp hG) C hC_weak
  have hx_not : x ∉ {y : H | (G y ∩ C).Nonempty} := by
    rintro ⟨z, hzG, hzC⟩
    have hle : (c : EReal) ≤ supportFun ξ (G x) :=
      (EReal.coe_le_coe_iff.mpr hzC).trans (le_supportFun_of_mem hzG)
    exact not_le_of_gt hc hle
  have hopen : {y : H | (G y ∩ C).Nonempty}ᶜ ∈ 𝓝 x :=
    hS_closed.isOpen_compl.mem_nhds hx_not
  have hev : ∀ᶠ n in atTop, supportFun ξ (G (xseq n)) ≤ (c : EReal) := by
    filter_upwards [hx hopen] with n hn
    refine supportFun_le_iff.mpr fun z hz ↦ ?_
    have hz_not : ¬ c ≤ ⟪ξ, z⟫_ℝ := fun hcz ↦ hn ⟨z, hz, hcz⟩
    exact EReal.coe_le_coe_iff.mpr (le_of_lt (not_le.mp hz_not))
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev

/-- Helper: extract a strictly monotone subsequence whose values approach `β` from below
when `∀ k, ∃ᶠ n, β - 1 / (k + 1) < f n`. -/
private lemma exists_strictMono_of_frequently_gt {f : ℕ → EReal} {β : ℝ}
    (h : ∀ k : ℕ, ∃ᶠ n in atTop, ((β - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) < f n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, ((β - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) < f (φ k) := by
  have hstep : ∀ (k m : ℕ), ∃ n > m, ((β - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) < f n := by
    intro k m
    rcases (Filter.frequently_atTop.mp (h k)) (m + 1) with ⟨n, hn, hfn⟩
    exact ⟨n, Nat.lt_of_succ_le hn, hfn⟩
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun k prev ↦ (hstep (k + 1) prev).choose
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (hstep (k + 1) (φ k)).choose_spec.1
  refine ⟨φ, hmono, fun k ↦ ?_⟩
  cases k with
  | zero => exact (hstep 0 0).choose_spec.2
  | succ k => exact (hstep (k + 1) (φ k)).choose_spec.2

/-- Upper semicontinuity of the support function of `G (x_n) ∩ closedBall 0 (M_n)` when `G` is
weakly upper semicontinuous, `G x` is closed and convex, `x_n → x`, and `M_n → M`. -/
theorem limsup_supportFun_inter_closedBall_le [CompleteSpace H] {G : H → Set H}
    (hG : IsUpperSemicontWeak G) {xseq : ℕ → H} {x : H} (hx : Tendsto xseq atTop (𝓝 x))
    (hG_cl : IsClosed (G x)) (hG_conv : Convex ℝ (G x))
    {Mseq : ℕ → ℝ} {M : ℝ} (hM : Tendsto Mseq atTop (𝓝 M)) (ξ : H) :
    Filter.limsup (fun n ↦ supportFun ξ (G (xseq n) ∩ Metric.closedBall 0 (Mseq n))) atTop ≤
      supportFun ξ (G x ∩ Metric.closedBall 0 M) := by
  set L : EReal :=
    Filter.limsup (fun n ↦ supportFun ξ (G (xseq n) ∩ Metric.closedBall 0 (Mseq n))) atTop
  obtain ⟨R, hR_nn, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ n, Mseq n ≤ R := by
    have hbd := Metric.isBounded_range_of_tendsto Mseq hM
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℝ)
    refine ⟨max R 0, le_max_right R 0, fun n ↦ ?_⟩
    have hn : |Mseq n| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ⟨n, rfl⟩
    exact (le_abs_self (Mseq n)).trans (hn.trans (le_max_left R 0))
  have hL_le : L ≤ ((‖ξ‖ * R : ℝ) : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    refine supportFun_le_iff.mpr fun z ⟨_, hzB⟩ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hzB
    have hle : ⟪ξ, z⟫_ℝ ≤ ‖ξ‖ * R :=
      (real_inner_le_norm ξ z).trans (mul_le_mul_of_nonneg_left (hzB.trans (hR n)) (norm_nonneg ξ))
    exact EReal.coe_le_coe_iff.mpr hle
  cases hL_val : L with
  | bot => exact bot_le
  | top =>
    rw [hL_val] at hL_le
    exact absurd hL_le (not_le_of_gt (EReal.coe_lt_top _))
  | coe β =>
    have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
        ((β - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) <
          supportFun ξ (G (xseq n) ∩ Metric.closedBall 0 (Mseq n)) := by
      intro k
      have hlt : ((β - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) < L := by
        rw [hL_val, EReal.coe_lt_coe_iff]
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
      exact Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
    obtain ⟨φ, hφ_mono, hφ⟩ := exists_strictMono_of_frequently_gt hfreq
    have hw_ex : ∀ k : ℕ, ∃ w ∈ G (xseq (φ k)) ∩ Metric.closedBall 0 (Mseq (φ k)),
        β - 1 / ((k + 1 : ℕ) : ℝ) < ⟪ξ, w⟫_ℝ := by
      intro k
      have hnot : ¬ supportFun ξ (G (xseq (φ k)) ∩ Metric.closedBall 0 (Mseq (φ k))) ≤
          ((β - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) := not_le_of_gt (hφ k)
      rw [supportFun_le_iff] at hnot
      push Not at hnot
      rcases hnot with ⟨w, hw, hlt⟩
      exact ⟨w, hw, EReal.coe_lt_coe_iff.mp hlt⟩
    let w : ℕ → H := fun k ↦ (hw_ex k).choose
    have hw_mem : ∀ k, w k ∈ G (xseq (φ k)) ∩ Metric.closedBall 0 (Mseq (φ k)) :=
      fun k ↦ (hw_ex k).choose_spec.1
    have hw_gt : ∀ k, β - 1 / ((k + 1 : ℕ) : ℝ) < ⟪ξ, w k⟫_ℝ :=
      fun k ↦ (hw_ex k).choose_spec.2
    have hw_bd : ∀ k, ‖w k‖ ≤ R := fun k ↦
      (by simpa [Metric.mem_closedBall, dist_zero_right] using (hw_mem k).2 :
        ‖w k‖ ≤ Mseq (φ k)).trans (hR (φ k))
    obtain ⟨w₀, _, ψ, hψ_mono, hw₀_weak⟩ :=
      TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hw_bd
    have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have hβ_le : β ≤ ⟪ξ, w₀⟫_ℝ := by
      have h1 : Tendsto (fun j ↦ β - 1 / (((ψ j + 1 : ℕ) : ℝ))) atTop (𝓝 β) := by
        have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((ψ j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa [Nat.cast_add, Nat.cast_one, Function.comp_def] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub hinv
      have h2 : Tendsto (fun j ↦ ⟪ξ, w (ψ j)⟫_ℝ) atTop (𝓝 ⟪ξ, w₀⟫_ℝ) :=
        tendsto_inner_of_tendsto_toWeakSpace hw₀_weak ξ
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun j ↦ (hw_gt (ψ j)).le)
    have hw₀_ball : w₀ ∈ Metric.closedBall (0 : H) M := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hinner_le : ∀ j, ⟪w₀, w (ψ j)⟫_ℝ ≤ ‖w₀‖ * Mseq (φ (ψ j)) := fun j ↦ by
        have hnorm : ‖w (ψ j)‖ ≤ Mseq (φ (ψ j)) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (hw_mem (ψ j)).2
        exact (real_inner_le_norm w₀ (w (ψ j))).trans
          (mul_le_mul_of_nonneg_left hnorm (norm_nonneg w₀))
      have hsq : ‖w₀‖ * ‖w₀‖ ≤ ‖w₀‖ * M := by
        have hl := tendsto_inner_of_tendsto_toWeakSpace hw₀_weak w₀
        rw [real_inner_self_eq_norm_mul_norm] at hl
        have hr : Tendsto (fun j ↦ ‖w₀‖ * Mseq (φ (ψ j))) atTop (𝓝 (‖w₀‖ * M)) :=
          tendsto_const_nhds.mul (hM.comp hcomp_mono.tendsto_atTop)
        exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall hinner_le)
      rcases (norm_nonneg w₀).eq_or_lt with h0 | hpos
      · have hM_nn : 0 ≤ M := by
          have hnn : ∀ j, 0 ≤ Mseq (φ (ψ j)) := fun j ↦
            (norm_nonneg (w (ψ j))).trans (by
              simpa [Metric.mem_closedBall, dist_zero_right] using (hw_mem (ψ j)).2)
          exact ge_of_tendsto (hM.comp hcomp_mono.tendsto_atTop) (Eventually.of_forall hnn)
        linarith
      · exact le_of_mul_le_mul_left hsq hpos
    have hw₀_Gx : w₀ ∈ G x := by
      by_contra hnot
      obtain ⟨f, u, hfu_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hG_conv hG_cl hnot
      let C : Set H := {z : H | u ≤ f z}
      have hC_weak : IsClosed ((toWeakSpace ℝ H).symm ⁻¹' C) :=
        isClosed_Ici.preimage (continuous_clm_comp_toWeakSpace_symm f)
      have hS_closed : IsClosed {y : H | (G y ∩ C).Nonempty} :=
        (isUpperSemicontWeak_iff.mp hG) C hC_weak
      have hx_not : x ∉ {y : H | (G y ∩ C).Nonempty} := by
        rintro ⟨z, hzG, hzC⟩
        exact not_le_of_gt (hfu_lt z hzG) hzC
      have hev1 : ∀ᶠ j in atTop, ¬ (G (xseq (φ (ψ j))) ∩ C).Nonempty :=
        (hx.comp hcomp_mono.tendsto_atTop) (hS_closed.isOpen_compl.mem_nhds hx_not)
      have hev2 : ∀ᶠ j in atTop, u < f (w (ψ j)) :=
        (tendsto_clm_of_tendsto_toWeakSpace hw₀_weak f) (Ioi_mem_nhds hu_lt)
      obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
      exact hj1 ⟨w (ψ j), (hw_mem (ψ j)).1, hj2.le⟩
    exact (EReal.coe_le_coe_iff.mpr hβ_le).trans
      (le_supportFun_of_mem ⟨hw₀_Gx, hw₀_ball⟩)

/-- Joint upper semicontinuity of the Clarke directional derivative `(v, h) ↦ g°(v; h)` for any
globally `K`-Lipschitz function `g : H → ℝ`. -/
private lemma limsup_clarkeDirDeriv_le_of_lipschitz {K : ℝ} (hK : 0 ≤ K) {g : H → ℝ}
    (hg : ∀ y z : H, |g y - g z| ≤ K * ‖y - z‖)
    {vseq : ℕ → H} {x : H} (hv : Tendsto vseq atTop (𝓝 x))
    {hseq : ℕ → H} {h : H} (hh : Tendsto hseq atTop (𝓝 h)) :
    Filter.limsup (fun n ↦ VariationalAnalysis.clarkeDirDeriv g (vseq n) (hseq n)) atTop ≤
      VariationalAnalysis.clarkeDirDeriv g x h := by
  refine ereal_le_of_forall_real_gt fun r hr ↦ ?_
  have hlip_x : VariationalAnalysis.IsLocallyLipschitzWithAt K g x := by
    rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
    exact ⟨hK, Set.univ, Filter.univ_mem, fun y _ z _ ↦ hg y z⟩
  set d₀ : ℝ := (VariationalAnalysis.clarkeDirDeriv g x h).toReal
  have hd₀_eq : VariationalAnalysis.clarkeDirDeriv g x h = (d₀ : EReal) :=
    (hlip_x.coe_toReal_clarkeDirDeriv h).symm
  have hd₀_lt : d₀ < r := by
    rw [hd₀_eq, EReal.coe_lt_coe_iff] at hr
    exact hr
  set s : ℝ := (d₀ + r) / 2
  have hs_gt : VariationalAnalysis.clarkeDirDeriv g x h < (s : EReal) := by
    rw [hd₀_eq, EReal.coe_lt_coe_iff]; dsimp only [s]; linarith
  have hrs_pos : 0 < r - s := by dsimp only [s]; linarith
  rw [VariationalAnalysis.clarkeDirDeriv_def] at hs_gt
  have hev_prod : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      (((g (p.1 + p.2 • h) - g p.1) / p.2 : ℝ) : EReal) < (s : EReal) :=
    Filter.eventually_lt_of_limsup_lt hs_gt (by isBoundedDefault)
  rw [Filter.eventually_prod_iff] at hev_prod
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev_prod
  rw [Metric.eventually_nhds_iff] at hP
  obtain ⟨δ₁, hδ₁_pos, hPδ⟩ := hP
  have hev_n : ∀ᶠ n in atTop,
      VariationalAnalysis.clarkeDirDeriv g (vseq n) (hseq n) ≤ (r : EReal) := by
    have hv_small : ∀ᶠ n in atTop, dist (vseq n) x < δ₁ / 2 :=
      hv (Metric.ball_mem_nhds x (half_pos hδ₁_pos))
    have hh_small : ∀ᶠ n in atTop, K * ‖hseq n - h‖ ≤ r - s := by
      have hcont : Tendsto (fun n ↦ K * ‖hseq n - h‖) atTop (𝓝 (K * ‖h - h‖)) :=
        tendsto_const_nhds.mul (hh.sub tendsto_const_nhds).norm
      rw [sub_self, norm_zero, mul_zero] at hcont
      exact hcont (Iic_mem_nhds hrs_pos)
    filter_upwards [hv_small, hh_small] with n hvn hhn
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_prod_iff]
    refine ⟨fun y ↦ dist y (vseq n) < δ₁ / 2, Metric.ball_mem_nhds (vseq n) (half_pos hδ₁_pos),
      fun t ↦ Q t ∧ 0 < t, hQ.and self_mem_nhdsWithin, fun {y} hy {t} ⟨hQt, ht_pos⟩ ↦ ?_⟩
    have hyx : dist y x < δ₁ := (dist_triangle y (vseq n) x).trans_lt (by linarith)
    have hbase : (g (y + t • h) - g y) / t < s := EReal.coe_lt_coe_iff.mp (hPQ (hPδ hyx) hQt)
    have hdiff : g (y + t • hseq n) - g (y + t • h) ≤ K * (t * ‖hseq n - h‖) := by
      have h1 := (le_abs_self _).trans (hg (y + t • hseq n) (y + t • h))
      have h2 : ‖(y + t • hseq n) - (y + t • h)‖ = t * ‖hseq n - h‖ := by
        have heq : (y + t • hseq n) - (y + t • h) = t • (hseq n - h) := by module
        rw [heq, norm_smul, Real.norm_of_nonneg ht_pos.le]
      rwa [h2] at h1
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht_pos]
    have hbase' : g (y + t • h) - g y ≤ s * t := ((div_lt_iff₀ ht_pos).mp hbase).le
    nlinarith
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev_n

/-- Upper semicontinuity of `n ↦ supportFun ξ (α_n • ∂ d_C(v_n))` for a fixed subset `C ⊆ H`,
without requiring subsmoothness. -/
theorem limsup_supportFun_smul_clarkeGradSubdiff_infDist_fixed [CompleteSpace H] (C : Set H)
    {αseq : ℕ → ℝ} {α : ℝ} (hα : Tendsto αseq atTop (𝓝 α))
    {vseq : ℕ → H} {x : H} (hv : Tendsto vseq atTop (𝓝 x)) (ξ : H) :
    Filter.limsup (fun n ↦ supportFun ξ
      (αseq n • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y C) (vseq n)))
        atTop ≤
      supportFun ξ (α • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y C) x) := by
  have heq_n : ∀ n, supportFun ξ
      (αseq n • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y C) (vseq n)) =
      VariationalAnalysis.clarkeDirDeriv (fun y ↦ Metric.infDist y C) (vseq n) (αseq n • ξ) := by
    intro n
    rw [supportFun_smul,
      supportFun_clarkeGradSubdiff_eq_clarkeDirDeriv (isLocallyLipschitzWithAt_infDist C (vseq n))]
  have heq_x : supportFun ξ
      (α • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y C) x) =
      VariationalAnalysis.clarkeDirDeriv (fun y ↦ Metric.infDist y C) x (α • ξ) := by
    rw [supportFun_smul,
      supportFun_clarkeGradSubdiff_eq_clarkeDirDeriv (isLocallyLipschitzWithAt_infDist C x)]
  simp_rw [heq_n]
  rw [heq_x]
  refine limsup_clarkeDirDeriv_le_of_lipschitz zero_le_one (fun y z ↦ ?_) hv
    (hα.smul tendsto_const_nhds)
  rw [one_mul, ← dist_eq_norm, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [Metric.infDist_le_infDist_add_dist (s := C) (x := y) (y := z)]
  · linarith [Metric.infDist_le_infDist_add_dist (s := C) (x := z) (y := y), dist_comm z y]

end SupportFunctionCalculus

section PaperLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma 2 (`upper-semicontinuity`): stability of the support function of scaled Clarke
subdifferentials of distance functions for an equi-uniformly subsmooth family
`{C_n}_{n ∈ ℕ} ∪ {C}`. -/
theorem lemma2_upper_semicontinuity [CompleteSpace H] {Cseq : ℕ → Set H} {C : Set H}
    (hCseq_ne : ∀ n, (Cseq n).Nonempty) (_hC_ne : C.Nonempty)
    (hsub : IsEquiUniformlySubsmooth (Option.elim' C Cseq))
    (hdist : ∀ x ∈ C, Tendsto (fun n ↦ Metric.infDist x (Cseq n)) atTop (𝓝 0))
    {αseq : ℕ → ℝ} {α : ℝ} (hα : Tendsto αseq atTop (𝓝 α))
    {yseq : ℕ → H} {y : H} (hy : Tendsto yseq atTop (𝓝 y))
    (hyseq_mem : ∀ n, yseq n ∈ Cseq n) (hy_mem : y ∈ C) (ξ : H) :
    Filter.limsup (fun n ↦ supportFun ξ
      (αseq n • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z (Cseq n))
        (yseq n))) atTop ≤
      supportFun ξ (α • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z C) y) := by
  have hv_ex : ∀ n, ∃ v ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun z ↦ Metric.infDist z (Cseq n)) (yseq n),
      (⟪v, αseq n • ξ⟫_ℝ : EReal) =
        supportFun ξ (αseq n • VariationalAnalysis.clarkeGradSubdiff
          (fun z ↦ Metric.infDist z (Cseq n)) (yseq n)) := by
    intro n
    have hlip := isLocallyLipschitzWithAt_infDist (Cseq n) (yseq n)
    obtain ⟨v, hv, heq⟩ := hlip.exists_mem_clarkeGradSubdiff_inner_eq (αseq n • ξ)
    refine ⟨v, hv, ?_⟩
    rw [heq, supportFun_smul, supportFun_clarkeGradSubdiff_eq_clarkeDirDeriv hlip]
  let vseq : ℕ → H := fun n ↦ (hv_ex n).choose
  have hv_mem : ∀ n, vseq n ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun z ↦ Metric.infDist z (Cseq n)) (yseq n) := fun n ↦ (hv_ex n).choose_spec.1
  have hv_eq : ∀ n, supportFun ξ
      (αseq n • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z (Cseq n))
        (yseq n)) = (⟪ξ, αseq n • vseq n⟫_ℝ : EReal) := by
    intro n
    rw [← (hv_ex n).choose_spec.2, real_inner_comm, real_inner_smul_left, real_inner_smul_right]
  have hv_norm : ∀ n, ‖vseq n‖ ≤ 1 := fun n ↦
    (isLocallyLipschitzWithAt_infDist (Cseq n) (yseq n)).norm_le_of_mem_clarkeGradSubdiff (hv_mem n)
  obtain ⟨Mα, hMα_nn, hMα⟩ : ∃ Mα : ℝ, 0 ≤ Mα ∧ ∀ n, |αseq n| ≤ Mα := by
    have hbd := Metric.isBounded_range_of_tendsto αseq hα
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℝ)
    refine ⟨max R 0, le_max_right R 0, fun n ↦ ?_⟩
    have hn : |αseq n| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ⟨n, rfl⟩
    exact hn.trans (le_max_left R 0)
  have hbound : ∀ n, |⟪ξ, αseq n • vseq n⟫_ℝ| ≤ Mα * ‖ξ‖ := fun n ↦ by
    rw [real_inner_smul_right, abs_mul]
    have h1 : |⟪ξ, vseq n⟫_ℝ| ≤ ‖ξ‖ := by
      calc |⟪ξ, vseq n⟫_ℝ| ≤ ‖ξ‖ * ‖vseq n‖ := abs_real_inner_le_norm ξ (vseq n)
        _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left (hv_norm n) (norm_nonneg ξ)
        _ = ‖ξ‖ := mul_one _
    exact mul_le_mul (hMα n) h1 (abs_nonneg _) hMα_nn
  set L : EReal := Filter.limsup (fun n ↦ supportFun ξ
    (αseq n • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z (Cseq n))
      (yseq n))) atTop
  have hL_le : L ≤ ((Mα * ‖ξ‖ : ℝ) : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    rw [hv_eq n, EReal.coe_le_coe_iff]
    exact (le_abs_self _).trans (hbound n)
  cases hL_val : L with
  | bot => exact bot_le
  | top =>
    rw [hL_val] at hL_le
    exact absurd hL_le (not_le_of_gt (EReal.coe_lt_top _))
  | coe β =>
    have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
        ((β - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) <
          (⟪ξ, αseq n • vseq n⟫_ℝ : EReal) := by
      intro k
      have hlt : ((β - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) < L := by
        rw [hL_val, EReal.coe_lt_coe_iff]
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
      have hfreq' := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
      exact hfreq'.mono fun n hn ↦ by rwa [← hv_eq n]
    obtain ⟨φ, hφ_mono, hφ⟩ := exists_strictMono_of_frequently_gt hfreq
    obtain ⟨v, hv_le1, ψ, hψ_mono, hv_weak⟩ :=
      TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (fun k ↦ hv_norm (φ k))
    let m : ℕ → ℕ := φ ∘ ψ
    have hm_mono : StrictMono m := hφ_mono.comp hψ_mono
    have hβ_le : β ≤ ⟪ξ, α • v⟫_ℝ := by
      have h1 : Tendsto (fun j ↦ β - 1 / (((ψ j + 1 : ℕ) : ℝ))) atTop (𝓝 β) := by
        have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((ψ j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa [Nat.cast_add, Nat.cast_one, Function.comp_def] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub hinv
      have h2 : Tendsto (fun j ↦ ⟪ξ, αseq (m j) • vseq (m j)⟫_ℝ) atTop (𝓝 ⟪ξ, α • v⟫_ℝ) := by
        simp_rw [real_inner_smul_right]
        exact (hα.comp hm_mono.tendsto_atTop).mul (tendsto_inner_of_tendsto_toWeakSpace hv_weak ξ)
      exact le_of_tendsto_of_tendsto h1 h2
        (Eventually.of_forall fun j ↦ (EReal.coe_lt_coe_iff.mp (hφ (ψ j))).le)
    have hv_frechet : v ∈ VariationalAnalysis.innerFrechetNormalCone C y := by
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hy_mem, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := (isEquiUniformlySubsmooth_iff.mp hsub).2 ε hε
      refine ⟨δ / 2, half_pos hδ_pos, fun y' hy' hy'y ↦ ?_⟩
      have hy'_ex : ∀ n, ∃ z ∈ Cseq n,
          dist y' z < Metric.infDist y' (Cseq n) + 1 / ((n + 1 : ℕ) : ℝ) :=
        fun n ↦ (Metric.infDist_lt_iff (hCseq_ne n)).mp (by
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          linarith)
      let y'seq : ℕ → H := fun n ↦ (hy'_ex n).choose
      have hy'seq_mem : ∀ n, y'seq n ∈ Cseq n := fun n ↦ (hy'_ex n).choose_spec.1
      have hy'seq_lim : Tendsto y'seq atTop (𝓝 y') := by
        rw [Metric.tendsto_nhds]
        intro r hr
        have hlim0 : Tendsto (fun n ↦ Metric.infDist y' (Cseq n) + 1 / ((n + 1 : ℕ) : ℝ))
            atTop (𝓝 0) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            (hdist y' hy').add tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [hlim0 (Iio_mem_nhds hr)] with n hn
        rw [dist_comm]
        exact ((hy'_ex n).choose_spec.2).trans hn
      have hym : Tendsto (fun j ↦ yseq (m j)) atTop (𝓝 y) := hy.comp hm_mono.tendsto_atTop
      have hy'm : Tendsto (fun j ↦ y'seq (m j)) atTop (𝓝 y') :=
        hy'seq_lim.comp hm_mono.tendsto_atTop
      have hdiff_lim : Tendsto (fun j ↦ y'seq (m j) - yseq (m j)) atTop (𝓝 (y' - y)) :=
        hy'm.sub hym
      have hev_ineq : ∀ᶠ j in atTop,
          ⟪vseq (m j), y'seq (m j) - yseq (m j)⟫_ℝ ≤ ε * ‖y'seq (m j) - yseq (m j)‖ := by
        have hclose : ∀ᶠ j in atTop, ‖y'seq (m j) - yseq (m j)‖ < δ :=
          hdiff_lim.norm (Iio_mem_nhds (by linarith))
        filter_upwards [hclose] with j hj
        have hv_nc : vseq (m j) ∈ VariationalAnalysis.clarkeNormalCone (Cseq (m j)) (yseq (m j)) ∩
            Metric.closedBall 0 1 :=
          clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_ball
            (hyseq_mem (m j)) (hv_mem (m j))
        have h0_nc : (0 : H) ∈ VariationalAnalysis.clarkeNormalCone (Cseq (m j)) (y'seq (m j)) ∩
            Metric.closedBall 0 1 := by
          refine ⟨?_, by simp [Metric.mem_closedBall]⟩
          rw [VariationalAnalysis.mem_clarkeNormalCone_iff]
          exact ⟨hy'seq_mem (m j), Metric.mem_polarCone_iff.mpr fun _ _ ↦ by simp⟩
        have hsub_j := hδ (some (m j)) (y'seq (m j)) (hy'seq_mem (m j)) (yseq (m j))
          (hyseq_mem (m j)) hj.le 0 h0_nc (vseq (m j)) hv_nc
        have hnorm_symm : ‖yseq (m j) - y'seq (m j)‖ = ‖y'seq (m j) - yseq (m j)‖ :=
          norm_sub_rev _ _
        have hinner_neg : ⟪vseq (m j) - 0, yseq (m j) - y'seq (m j)⟫_ℝ =
            -⟪vseq (m j), y'seq (m j) - yseq (m j)⟫_ℝ := by
          rw [sub_zero, ← inner_neg_right, neg_sub]
        rw [hnorm_symm, hinner_neg] at hsub_j
        linarith
      have hlhs_lim : Tendsto (fun j ↦ ⟪vseq (m j), y'seq (m j) - yseq (m j)⟫_ℝ)
          atTop (𝓝 ⟪v, y' - y⟫_ℝ) := by
        have hrew : ∀ j, ⟪vseq (m j), y'seq (m j) - yseq (m j)⟫_ℝ =
            ⟪vseq (m j), (y'seq (m j) - yseq (m j)) - (y' - y)⟫_ℝ + ⟪vseq (m j), y' - y⟫_ℝ := by
          intro j
          rw [← inner_add_right]
          congr 1; abel
        simp_rw [hrew]
        have h1 : Tendsto (fun j ↦ ⟪vseq (m j), (y'seq (m j) - yseq (m j)) - (y' - y)⟫_ℝ)
            atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun j ↦ ?_) (by
            simpa [sub_self, norm_zero] using
              (hdiff_lim.sub (tendsto_const_nhds (x := y' - y))).norm)
          calc ‖⟪vseq (m j), (y'seq (m j) - yseq (m j)) - (y' - y)⟫_ℝ‖
              = |⟪vseq (m j), (y'seq (m j) - yseq (m j)) - (y' - y)⟫_ℝ| := Real.norm_eq_abs _
            _ ≤ ‖vseq (m j)‖ * ‖(y'seq (m j) - yseq (m j)) - (y' - y)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ 1 * ‖(y'seq (m j) - yseq (m j)) - (y' - y)‖ :=
                mul_le_mul_of_nonneg_right (hv_norm (m j)) (norm_nonneg _)
            _ = ‖(y'seq (m j) - yseq (m j)) - (y' - y)‖ := one_mul _
        have h2 : Tendsto (fun j ↦ ⟪vseq (m j), y' - y⟫_ℝ) atTop (𝓝 ⟪v, y' - y⟫_ℝ) := by
          simpa [real_inner_comm] using tendsto_inner_of_tendsto_toWeakSpace hv_weak (y' - y)
        simpa using h1.add h2
      have hrhs_lim : Tendsto (fun j ↦ ε * ‖y'seq (m j) - yseq (m j)‖)
          atTop (𝓝 (ε * ‖y' - y‖)) := tendsto_const_nhds.mul hdiff_lim.norm
      exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev_ineq
    have hv_clarke : v ∈ VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z C) y :=
      innerFrechetNormalCone_inter_ball_subset_clarkeGradSubdiff_infDist hy_mem
        ⟨hv_frechet, by simpa [Metric.mem_closedBall, dist_zero_right] using hv_le1⟩
    exact (EReal.coe_le_coe_iff.mpr hβ_le).trans
      (le_supportFun_of_mem (Set.smul_mem_smul_set hv_clarke))

/-- Lemma 3 (`lemma_tech_1`): weak limit membership from convex-hull tail inclusions and
support-function upper semicontinuity. -/
theorem lemma3_convergence {E : Type*} [TopologicalSpace E] [CompleteSpace H]
    {G : E → Set H} (hG : ∀ e, (G e).Nonempty ∧ IsClosed (G e) ∧ Convex ℝ (G e))
    {xseq : ℕ → E} {yseq : ℕ → H} {εseq : ℕ → ℝ} {x : E} {y : H}
    (_hε_nn : ∀ n, 0 ≤ εseq n)
    (_hx : Tendsto xseq atTop (𝓝 x))
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ H (yseq n)) atTop (𝓝 (toWeakSpace ℝ H y)))
    (hε : Tendsto εseq atTop (𝓝 0))
    (hconv : ∀ n, yseq n ∈ convexHull ℝ (⋃ k ≥ n, (G (xseq k) + Metric.closedBall 0 (εseq k))))
    (hsup : ∀ ξ : H, Filter.limsup (fun n ↦ supportFun ξ (G (xseq n))) atTop ≤
      supportFun ξ (G x)) :
    y ∈ G x := by
  by_contra hy_not
  obtain ⟨f, u, hfu_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (hG x).2.2 (hG x).2.1 hy_not
  let ξ : H := (InnerProductSpace.toDual ℝ H).symm f
  have hξ_eq : ∀ z : H, ⟪ξ, z⟫_ℝ = f z := fun z ↦ by simp [ξ]
  set δ : ℝ := f y - u
  have hδ_pos : 0 < δ := sub_pos.mpr hu_lt
  have hGx_le : supportFun ξ (G x) ≤ (u : EReal) :=
    supportFun_le_iff.mpr fun z hz ↦
      EReal.coe_le_coe_iff.mpr (by rw [hξ_eq]; exact (hfu_lt z hz).le)
  have hlim_lt : Filter.limsup (fun n ↦ supportFun ξ (G (xseq n))) atTop <
      ((u + δ / 4 : ℝ) : EReal) :=
    (hsup ξ).trans_lt (hGx_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))
  have hev1 : ∀ᶠ k in atTop, supportFun ξ (G (xseq k)) < ((u + δ / 4 : ℝ) : EReal) :=
    Filter.eventually_lt_of_limsup_lt hlim_lt (by isBoundedDefault)
  have hev2 : ∀ᶠ k in atTop, ‖ξ‖ * εseq k ≤ δ / 4 := by
    have hmul : Tendsto (fun k ↦ ‖ξ‖ * εseq k) atTop (𝓝 (‖ξ‖ * 0)) :=
      tendsto_const_nhds.mul hε
    rw [mul_zero] at hmul
    exact hmul (Iic_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨N₁, hN₁⟩ := hev1
  obtain ⟨N₂, hN₂⟩ := hev2
  let N : ℕ := max N₁ N₂
  have hy_le : ∀ n ≥ N, ⟪ξ, yseq n⟫_ℝ ≤ u + δ / 2 := by
    intro n hn
    let Hset : Set H := {w : H | ⟪ξ, w⟫_ℝ ≤ u + δ / 2}
    have hH_conv : Convex ℝ Hset := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      have hw₁' : ⟪ξ, w₁⟫_ℝ ≤ u + δ / 2 := hw₁
      have hw₂' : ⟪ξ, w₂⟫_ℝ ≤ u + δ / 2 := hw₂
      change ⟪ξ, a • w₁ + b • w₂⟫_ℝ ≤ u + δ / 2
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a * ⟪ξ, w₁⟫_ℝ + b * ⟪ξ, w₂⟫_ℝ
          ≤ a * (u + δ / 2) + b * (u + δ / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁' ha) (mul_le_mul_of_nonneg_left hw₂' hb)
        _ = (a + b) * (u + δ / 2) := by ring
        _ = u + δ / 2 := by rw [hab, one_mul]
    have hsub : (⋃ k ≥ n, (G (xseq k) + Metric.closedBall 0 (εseq k))) ⊆ Hset := by
      intro w hw
      rw [Set.mem_iUnion₂] at hw
      rcases hw with ⟨k, hk, hw_add⟩
      rcases Set.mem_add.mp hw_add with ⟨z, hz, v, hv, rfl⟩
      have hk1 : N₁ ≤ k := (le_max_left N₁ N₂).trans (hn.trans hk)
      have hk2 : N₂ ≤ k := (le_max_right N₁ N₂).trans (hn.trans hk)
      have hz_le : ⟪ξ, z⟫_ℝ ≤ u + δ / 4 :=
        (EReal.coe_lt_coe_iff.mp ((le_supportFun_of_mem (ξ := ξ) hz).trans_lt (hN₁ k hk1))).le
      have hv_norm : ‖v‖ ≤ εseq k := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      have hv_le : ⟪ξ, v⟫_ℝ ≤ δ / 4 :=
        (real_inner_le_norm ξ v).trans
          ((mul_le_mul_of_nonneg_left hv_norm (norm_nonneg ξ)).trans (hN₂ k hk2))
      change ⟪ξ, z + v⟫_ℝ ≤ u + δ / 2
      rw [inner_add_right]
      linarith
    exact convexHull_min hsub hH_conv (hconv n)
  have hy_lim : ⟪ξ, y⟫_ℝ ≤ u + δ / 2 :=
    le_of_tendsto (tendsto_inner_of_tendsto_toWeakSpace hy ξ)
      (Filter.eventually_atTop.mpr ⟨N, hy_le⟩)
  rw [hξ_eq] at hy_lim
  dsimp only [δ] at hy_lim
  linarith

/-- Measurable approximate-projection selection at a fixed point `x ∈ H`. -/
private lemma exists_measurable_approxProj_selection_at [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {T : ℝ} {F : ℝ → H → Set H}
    (hF : IsValidPerturbation T F) (x : H)
    (hF_meas : MeasureTheory.IsEffrosMeasurable (fun t : Set.Icc (0 : ℝ) T ↦ F t.1 x))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ fx : ℝ → H,
      (∀ t ∈ Set.Icc (0 : ℝ) T, fx t ∈ approxProjSet (F t x) γ 0) ∧
      AEStronglyMeasurable fx (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  classical
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let I : Set ℝ := Set.Icc (0 : ℝ) T
  let Φ : I → Set H := fun t ↦ F t.1 x
  have h_ne : ∀ t : I, (Φ t).Nonempty := fun t ↦ (isValidPerturbation_iff.mp hF t.1 t.2 x).1
  have h_cl : ∀ t : I, IsClosed (Φ t) := fun t ↦ (isValidPerturbation_iff.mp hF t.1 t.2 x).2.1
  let σ : ℕ → I → H := MeasureTheory.castaingSeq h_ne h_cl hF_meas
  have hσ_meas : ∀ k, Measurable (σ k) := fun k ↦
    MeasureTheory.measurable_castaingSeq h_ne h_cl hF_meas k
  have hσ_mem : ∀ k t, σ k t ∈ Φ t := fun k t ↦
    MeasureTheory.castaingSeq_mem h_ne h_cl hF_meas k t
  have hσ_dense : ∀ t, closure (Set.range (fun k ↦ σ k t)) = Φ t := fun t ↦
    MeasureTheory.closure_range_castaingSeq_eq h_ne h_cl hF_meas t
  have hinfEDist_eq : ∀ t : I, Metric.infEDist (0 : H) (Φ t) = ⨅ k : ℕ, edist (0 : H) (σ k t) := by
    intro t
    rw [← hσ_dense t, Metric.infEDist_closure]
    refine le_antisymm (le_iInf fun k ↦ Metric.infEDist_le_edist_of_mem ⟨k, rfl⟩) ?_
    exact Metric.le_infEDist.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ iInf_le (fun j ↦ edist (0 : H) (σ j t)) k
  have hdist_meas : Measurable (fun t : I ↦ Metric.infDist (0 : H) (Φ t)) := by
    have heq : (fun t : I ↦ Metric.infDist (0 : H) (Φ t)) =
        fun t : I ↦ (⨅ k : ℕ, edist (0 : H) (σ k t)).toReal := by
      ext t; simp [Metric.infDist, hinfEDist_eq t]
    rw [heq]
    refine ENNReal.measurable_toReal.comp (Measurable.iInf fun k ↦ ?_)
    exact (continuous_const.edist continuous_id).measurable.comp (hσ_meas k)
  have hex : ∀ t : I, ∃ k : ℕ, ‖(0 : H) - σ k t‖ ^ 2 < Metric.infDist 0 (Φ t) ^ 2 + γ := by
    intro t
    obtain ⟨z, hz⟩ := approxProjSet_nonempty (h_ne t) hγ 0
    rw [mem_approxProjSet_iff] at hz
    rcases hz with ⟨hzΦ, hz_lt⟩
    have hU_open : IsOpen {w : H | ‖(0 : H) - w‖ ^ 2 < Metric.infDist 0 (Φ t) ^ 2 + γ} :=
      isOpen_lt ((continuous_const.sub continuous_id).norm.pow 2) continuous_const
    rw [← hσ_dense t, Metric.mem_closure_iff] at hzΦ
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU_open z hz_lt
    obtain ⟨w, ⟨k, rfl⟩, hzw⟩ := hzΦ ε hε_pos
    exact ⟨k, hball (by simpa [Metric.mem_ball, dist_comm] using hzw)⟩
  let idx : I → ℕ := fun t ↦ Nat.find (hex t)
  let g : I → H := fun t ↦ σ (idx t) t
  let A : ℕ → Set I := fun k ↦ {t : I | ‖(0 : H) - σ k t‖ ^ 2 < Metric.infDist 0 (Φ t) ^ 2 + γ}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    measurableSet_lt (((continuous_const.sub continuous_id).norm.pow 2).measurable.comp (hσ_meas k))
      ((hdist_meas.pow_const 2).add measurable_const)
  let B : ℕ → Set I := fun k ↦ A k \ ⋃ j < k, A j
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    (hA_meas k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hA_meas j)
  have hidx_eq : ∀ (t : I) (k : ℕ), idx t = k ↔ t ∈ B k := by
    intro t k
    constructor
    · intro h
      refine ⟨h ▸ Nat.find_spec (hex t), ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hj htA
      have hle : idx t ≤ j := Nat.find_min' (hex t) htA
      omega
    · rintro ⟨htAk, htnot⟩
      apply le_antisymm (Nat.find_min' (hex t) htAk)
      by_contra hlt
      push Not at hlt
      exact htnot (Set.mem_iUnion₂.mpr ⟨idx t, hlt, Nat.find_spec (hex t)⟩)
  have hg_meas : Measurable g := by
    intro S hS
    have hpre : g ⁻¹' S = ⋃ k : ℕ, (B k ∩ (σ k) ⁻¹' S) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro ht
        exact ⟨idx t, (hidx_eq t (idx t)).mp rfl, ht⟩
      · rintro ⟨k, hkB, hkS⟩
        have hEq : idx t = k := (hidx_eq t k).mpr hkB
        simpa [g, hEq] using hkS
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (hB_meas k).inter (hσ_meas k hS)
  let fx : ℝ → H := fun t ↦ if ht : t ∈ I then g ⟨t, ht⟩ else 0
  have hfx_meas : Measurable fx := by
    intro S hS
    have hpre : fx ⁻¹' S =
        (Subtype.val '' (g ⁻¹' S)) ∪ (if (0 : H) ∈ S then Iᶜ else ∅) := by
      ext t
      by_cases ht : t ∈ I
      · simp [fx, ht]
      · by_cases h0 : (0 : H) ∈ S <;> simp [fx, ht, h0]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
        (hg_meas hS)
    · split_ifs
      · exact measurableSet_Icc.compl
      · exact MeasurableSet.empty
  refine ⟨fx, fun t ht ↦ ?_, hfx_meas.aestronglyMeasurable⟩
  have hval : fx t = σ (idx ⟨t, ht⟩) ⟨t, ht⟩ := by
    simp only [fx, g, I, ht, ↓reduceDIte]
  rw [hval, mem_approxProjSet_iff]
  exact ⟨hσ_mem (idx ⟨t, ht⟩) ⟨t, ht⟩, Nat.find_spec (hex ⟨t, ht⟩)⟩

/-- Proposition 3 (`prop_meas`): in a separable Hilbert space, if `F(·, x)` is Effros-measurable
on `[0, T]` for every `x ∈ H`, then `(ℋ_3^F)` holds for every `γ > 0`. -/
theorem prop3_measurable_selection [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {T : ℝ}
    {F : ℝ → H → Set H} (hF : IsValidPerturbation T F)
    (hF_meas : ∀ x : H, MeasureTheory.IsEffrosMeasurable (fun t : Set.Icc (0 : ℝ) T ↦ F t.1 x))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ f : ℝ → H → H, HypH3 T F γ f := by
  have hex : ∀ x : H, ∃ fx : ℝ → H,
      (∀ t ∈ Set.Icc (0 : ℝ) T, fx t ∈ approxProjSet (F t x) γ 0) ∧
      AEStronglyMeasurable fx (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    fun x ↦ exists_measurable_approxProj_selection_at hF x (hF_meas x) hγ
  refine ⟨fun t x ↦ (hex x).choose t, hypH3_iff.mpr ⟨hγ, ?_, ?_⟩⟩
  · intro t ht x
    exact (hex x).choose_spec.1 t ht
  · intro x
    exact (hex x).choose_spec.2

end PaperLemmas

section ConvergenceTools

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Helper: finite linear combination in `Lp H 2 μ` agrees a.e. with the pointwise linear
combination of the underlying functions. -/
private lemma ae_finset_sum_toLp {μ : Measure ℝ} {J : Finset ℕ} {w : ℕ → ℝ}
    {f : ℕ → ℝ → H} (hf : ∀ k, MemLp (f k) 2 μ) :
    ∀ᵐ t ∂μ, (∑ k ∈ J, w k • (hf k).toLp (f k)) t = ∑ k ∈ J, w k • f k t := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero H 2 μ] with t ht
    simpa using ht
  | insert a s ha ih =>
    have hadd := Lp.coeFn_add (w a • (hf a).toLp (f a)) (∑ k ∈ s, w k • (hf k).toLp (f k))
    have hsmul := Lp.coeFn_smul (w a) ((hf a).toLp (f a))
    have hto := (hf a).coeFn_toLp
    filter_upwards [ih, hadd, hsmul, hto] with t ht1 ht2 ht3 ht4
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ht2, Pi.add_apply, ht3, Pi.smul_apply, ht4, ht1]

/-- Helper: extract a finite convex combination indexed by `Finset ℕ` from membership in the
convex hull of a tail `{u k | m ≤ k}`. -/
private lemma exists_finset_convex_comb_of_mem_convexHull_tail {E : Type*} [AddCommGroup E]
    [Module ℝ E] {u : ℕ → E} {m : ℕ} {y : E}
    (hy : y ∈ convexHull ℝ (Set.range (fun k : {k : ℕ // m ≤ k} ↦ u k.1))) :
    ∃ (J : Finset ℕ) (w : ℕ → ℝ),
      J.Nonempty ∧ (∀ k ∈ J, m ≤ k ∧ 0 ≤ w k) ∧ ∑ k ∈ J, w k = 1 ∧
        ∑ k ∈ J, w k • u k = y := by
  classical
  rw [convexHull_eq] at hy
  rcases hy with ⟨ι, t, w₀, z, hw₀_nn, hw₀_sum, hz_mem, hy_eq⟩
  have hidx : ∀ i : ι, i ∈ t → ∃ k : ℕ, m ≤ k ∧ u k = z i := by
    intro i hi
    rcases hz_mem i hi with ⟨⟨k, hk⟩, heq⟩
    exact ⟨k, hk, heq⟩
  let idx : ι → ℕ := fun i ↦ if hi : i ∈ t then (hidx i hi).choose else m
  have hidx_ge : ∀ i ∈ t, m ≤ idx i := fun i hi ↦ by
    simp only [idx, hi, ↓reduceDIte]; exact (hidx i hi).choose_spec.1
  have hidx_eq : ∀ i ∈ t, u (idx i) = z i := fun i hi ↦ by
    simp only [idx, hi, ↓reduceDIte]; exact (hidx i hi).choose_spec.2
  let J : Finset ℕ := t.image idx
  let w : ℕ → ℝ := fun k ↦ ∑ i ∈ t with idx i = k, w₀ i
  have hJ_ne : J.Nonempty := by
    have ht_ne : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hw₀_sum
    exact ht_ne.image idx
  refine ⟨J, w, hJ_ne, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    exact ⟨hidx_ge i hi, Finset.sum_nonneg fun j hj ↦ hw₀_nn j (Finset.mem_filter.mp hj).1⟩
  · have hsum : ∑ k ∈ J, w k = ∑ i ∈ t, w₀ i :=
      Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem idx hi) w₀
    rw [hsum, hw₀_sum]
  · have hsum : ∑ k ∈ J, w k • u k = ∑ i ∈ t, w₀ i • z i := by
      calc ∑ k ∈ J, w k • u k
          = ∑ k ∈ J, ∑ i ∈ t with idx i = k, w₀ i • u k :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_smul ..
        _ = ∑ k ∈ J, ∑ i ∈ t with idx i = k, w₀ i • z i := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
              rcases Finset.mem_filter.mp hi with ⟨hit, hki⟩
              rw [← hki, hidx_eq i hit]
        _ = ∑ i ∈ t, w₀ i • z i :=
              Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem idx hi)
                (fun i ↦ w₀ i • z i)
    rw [hsum, ← Finset.centerMass_eq_of_sum_1 t z hw₀_sum, hy_eq]

/-- Hilbert-space weak-`L²` limit, Mazur's lemma, and a.e. pointwise convergence of convex
combinations of derivatives without separability. -/
theorem exists_mazur_ae_tendsto_of_ae_norm_le [CompleteSpace H] {T K : ℝ} (hT : 0 < T)
    (hK : 0 ≤ K) {xseq : ℕ → ℝ → H} {x : ℝ → H}
    (hac : ∀ n, ODE.IsAbsolutelyContinuousOn (xseq n) 0 T)
    (hbdd : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ‖deriv (xseq n) t‖ ≤ K)
    (hlim : ∀ t ∈ Set.Icc (0 : ℝ) T, Tendsto (fun n ↦ xseq n t) atTop (𝓝 (x t))) :
    ODE.IsAbsolutelyContinuousOn x 0 T ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (J : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
          (∀ m, (J m).Nonempty ∧ (∀ k ∈ J m, m ≤ k ∧ 0 ≤ w m k) ∧ ∑ k ∈ J m, w m k = 1) ∧
          ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
            Tendsto (fun m ↦ ∑ k ∈ J m, w m k • deriv (xseq (φ k)) t) atTop (𝓝 (deriv x t)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hv_ex : ∀ n, ∃ v : ℝ → H, IntervalIntegrable v volume 0 T ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, xseq n t = xseq n 0 + ∫ s in (0 : ℝ)..t, v s :=
    fun n ↦ ODE.isAbsolutelyContinuousOn_iff.mp (hac n)
  let v : ℕ → ℝ → H := fun n ↦ (hv_ex n).choose
  have hv_int : ∀ n, IntervalIntegrable (v n) volume 0 T := fun n ↦ (hv_ex n).choose_spec.1
  have hv_rep : ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) T, xseq n t = xseq n 0 + ∫ s in (0 : ℝ)..t, v n s :=
    fun n ↦ (hv_ex n).choose_spec.2
  have hv_ae : ∀ n, ∀ᵐ t ∂μ, deriv (xseq n) t = v n t := fun n ↦ by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le (hv_int n) (hv_rep n)]
      with t ht
    exact ht.deriv
  have hmemLp : ∀ n, MemLp (deriv (xseq n)) 2 μ := fun n ↦ by
    have hmeas_v : AEStronglyMeasurable (v n) μ := by
      have hIoc : volume.restrict (Set.Ioc (0 : ℝ) T) = μ :=
        Measure.restrict_congr_set Ioc_ae_eq_Icc
      rw [← hIoc]
      exact (hv_int n).1.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (deriv (xseq n)) μ :=
      hmeas_v.congr ((hv_ae n).mono fun _ h ↦ h.symm)
    exact MemLp.of_bound hmeas K (hbdd n)
  let u : ℕ → Lp H 2 μ := fun n ↦ (hmemLp n).toLp (deriv (xseq n))
  have hu_bd : ∀ n, ‖u n‖ ≤ K * (μ Set.univ).toReal ^ (1 / 2 : ℝ) := by
    intro n
    have h1 : eLpNorm (deriv (xseq n)) 2 μ ≤
        μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal K :=
      eLpNorm_le_of_ae_bound (hmemLp n).aestronglyMeasurable (hbdd n)
    have hnorm : ‖u n‖ = (eLpNorm (deriv (xseq n)) 2 μ).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hmemLp n).coeFn_toLp]
    rw [hnorm]
    have hfin : μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal K ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
        ENNReal.ofReal_ne_top
    calc (eLpNorm (deriv (xseq n)) 2 μ).toReal
        ≤ (μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal K).toReal :=
          ENNReal.toReal_mono hfin h1
      _ = (μ Set.univ).toReal ^ (1 / 2 : ℝ) * K := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hK]
          norm_num
      _ = K * (μ Set.univ).toReal ^ (1 / 2 : ℝ) := mul_comm _ _
  obtain ⟨u₀, _, φ, hφ_mono, hu₀_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hu_bd
  have hu₀_int : IntervalIntegrable u₀ volume 0 T := by
    have hint : Integrable u₀ μ := (Lp.memLp u₀).integrable one_le_two
    have hIoc : volume.restrict (Set.Ioc (0 : ℝ) T) = μ :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    rwa [IntegrableOn, hIoc]
  have hx_rep : ∀ t ∈ Set.Icc (0 : ℝ) T, x t = x 0 + ∫ s in (0 : ℝ)..t, u₀ s := by
    intro t ht
    apply eq_add_of_sub_eq'
    rw [← sub_eq_zero]
    refine ext_inner_left ℝ fun ξ ↦ ?_
    rw [inner_zero_right, inner_sub_right]
    suffices h : ⟪ξ, x t - x 0⟫_ℝ = ⟪ξ, ∫ s in (0 : ℝ)..t, u₀ s⟫_ℝ by linarith
    let ψ : ℝ → H := Set.indicator (Set.Icc (0 : ℝ) t) (fun _ ↦ ξ)
    have hψ_mem : MemLp ψ 2 μ := by
      refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Icc) ‖ξ‖
        (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Set.Icc (0 : ℝ) t
      · simp [ψ, hs]
      · simp [ψ, hs, norm_nonneg]
    let ψLp : Lp H 2 μ := hψ_mem.toLp ψ
    have hinner_eq : ∀ f : Lp H 2 μ,
        ⟪ψLp, f⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪ξ, f s⟫_ℝ := by
      intro f
      rw [L2.inner_def]
      have hcongr : (fun s ↦ ⟪ψLp s, f s⟫_ℝ) =ᵐ[μ]
          Set.indicator (Set.Icc (0 : ℝ) t) (fun s ↦ ⟪ξ, f s⟫_ℝ) := by
        filter_upwards [hψ_mem.coeFn_toLp] with s hs
        rw [hs]
        by_cases hst : s ∈ Set.Icc (0 : ℝ) t <;> simp [ψ, hst]
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right ht.2),
        ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le ht.1]
    have hl1 : Tendsto (fun k ↦ ⟪ψLp, u (φ k)⟫_ℝ) atTop (𝓝 ⟪ψLp, u₀⟫_ℝ) :=
      tendsto_inner_of_tendsto_toWeakSpace hu₀_weak ψLp
    have hu_inner : ∀ k, ⟪ψLp, u (φ k)⟫_ℝ = ⟪ξ, xseq (φ k) t - xseq (φ k) 0⟫_ℝ := by
      intro k
      rw [hinner_eq (u (φ k))]
      have hae_sub : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) t),
          ⟪ξ, u (φ k) s⟫_ℝ = ⟪ξ, v (φ k) s⟫_ℝ := by
        have hsub_meas : volume.restrict (Set.Ioc (0 : ℝ) t) ≤ μ :=
          Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
            le_rfl
        filter_upwards [ae_mono hsub_meas (hmemLp (φ k)).coeFn_toLp,
          ae_mono hsub_meas (hv_ae (φ k))] with s hs1 hs2
        rw [hs1, hs2]
      rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae hae_sub,
        ← intervalIntegral.integral_of_le ht.1]
      have hint_sub : IntervalIntegrable (v (φ k)) volume 0 t :=
        (hv_int (φ k)).mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht))
      have hclm := (innerSL ℝ ξ).intervalIntegral_comp_comm hint_sub
      simp only [innerSL_apply_apply] at hclm
      rw [hclm, hv_rep (φ k) t ht, add_sub_cancel_left]
    have hl2 : Tendsto (fun k ↦ ⟪ξ, xseq (φ k) t - xseq (φ k) 0⟫_ℝ)
        atTop (𝓝 ⟪ξ, x t - x 0⟫_ℝ) := by
      have hx_diff : Tendsto (fun k ↦ xseq (φ k) t - xseq (φ k) 0) atTop (𝓝 (x t - x 0)) :=
        ((hlim t ht).comp hφ_mono.tendsto_atTop).sub
          ((hlim 0 ⟨le_rfl, hT.le⟩).comp hφ_mono.tendsto_atTop)
      exact (innerSL ℝ ξ).continuous.continuousAt.tendsto.comp hx_diff
    simp_rw [hu_inner] at hl1
    have heq_lim : ⟪ξ, x t - x 0⟫_ℝ = ⟪ψLp, u₀⟫_ℝ := tendsto_nhds_unique hl2 hl1
    rw [heq_lim, hinner_eq u₀]
    have hu₀_sub : IntervalIntegrable u₀ volume 0 t :=
      hu₀_int.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht))
    have hclm := (innerSL ℝ ξ).intervalIntegral_comp_comm hu₀_sub
    simpa [innerSL_apply_apply] using hclm
  have hx_ac : ODE.IsAbsolutelyContinuousOn x 0 T :=
    ODE.isAbsolutelyContinuousOn_iff.mpr ⟨u₀, hu₀_int, hx_rep⟩
  have hderiv_ae : ∀ᵐ t ∂μ, deriv x t = u₀ t := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hu₀_int hx_rep] with t ht
    exact ht.deriv
  have hmazur : ∀ m : ℕ, ∃ (J : Finset ℕ) (w : ℕ → ℝ),
      J.Nonempty ∧ (∀ k ∈ J, m ≤ k ∧ 0 ≤ w k) ∧ ∑ k ∈ J, w k = 1 ∧
        ‖(∑ k ∈ J, w k • u (φ k)) - u₀‖ < (1 / 2 : ℝ) ^ m := by
    intro m
    let S : Set (Lp H 2 μ) := Set.range (fun k : {k : ℕ // m ≤ k} ↦ u (φ k.1))
    have hu₀_cl : u₀ ∈ closure (convexHull ℝ S) := by
      by_contra hnot
      obtain ⟨f, c, hfc_lt, hc_lt⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ S).closure isClosed_closure hnot
      have hf_lim : Tendsto (fun k ↦ f (u (φ k))) atTop (𝓝 (f u₀)) :=
        tendsto_clm_of_tendsto_toWeakSpace hu₀_weak f
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf_lim (Ioi_mem_nhds hc_lt))
      let k₀ : ℕ := max m N
      have hmem : u (φ k₀) ∈ closure (convexHull ℝ S) :=
        subset_closure (subset_convexHull ℝ S ⟨⟨k₀, le_max_left m N⟩, rfl⟩)
      exact not_lt_of_gt (hfc_lt _ hmem) (hN k₀ (le_max_right m N))
    rw [Metric.mem_closure_iff] at hu₀_cl
    obtain ⟨y, hy_hull, hy_dist⟩ := hu₀_cl ((1 / 2 : ℝ) ^ m) (by positivity)
    obtain ⟨J, w, hJ_ne, hw_mem, hw_sum, hw_eq⟩ :=
      exists_finset_convex_comb_of_mem_convexHull_tail (u := fun k ↦ u (φ k)) hy_hull
    refine ⟨J, w, hJ_ne, hw_mem, hw_sum, ?_⟩
    rw [hw_eq, ← dist_eq_norm, dist_comm]
    exact hy_dist
  let J : ℕ → Finset ℕ := fun m ↦ (hmazur m).choose
  let w : ℕ → ℕ → ℝ := fun m ↦ (hmazur m).choose_spec.choose
  have hJw : ∀ m, (J m).Nonempty ∧ (∀ k ∈ J m, m ≤ k ∧ 0 ≤ w m k) ∧ ∑ k ∈ J m, w m k = 1 :=
    fun m ↦ ⟨(hmazur m).choose_spec.choose_spec.1,
      (hmazur m).choose_spec.choose_spec.2.1,
      (hmazur m).choose_spec.choose_spec.2.2.1⟩
  let yLp : ℕ → Lp H 2 μ := fun m ↦ ∑ k ∈ J m, w m k • u (φ k)
  have hyLp_norm : ∀ m, ‖yLp m - u₀‖ < (1 / 2 : ℝ) ^ m :=
    fun m ↦ (hmazur m).choose_spec.choose_spec.2.2.2
  have hyLp_ae : ∀ᵐ t ∂μ, ∀ m : ℕ,
      (yLp m - u₀) t = (∑ k ∈ J m, w m k • deriv (xseq (φ k)) t) - u₀ t := by
    rw [ae_all_iff]
    intro m
    have hsub := Lp.coeFn_sub (yLp m) u₀
    have hsum := ae_finset_sum_toLp (J := J m) (w := w m) (fun k ↦ hmemLp (φ k))
    filter_upwards [hsub, hsum] with t ht1 ht2
    rw [ht1, Pi.sub_apply, ht2]
  have htsum_lt : ∫⁻ t, (∑' m : ℕ, ‖(yLp m - u₀) t‖ₑ ^ (2 : ℝ)) ∂μ < ⊤ := by
    rw [lintegral_tsum (fun m ↦ (Lp.aestronglyMeasurable (yLp m - u₀)).eNorm.pow_const (2 : ℝ))]
    have hterm : ∀ m : ℕ,
        ∫⁻ t, ‖(yLp m - u₀) t‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := by
      intro m
      have hsq : ∫⁻ t, ‖(yLp m - u₀) t‖ₑ ^ (2 : ℝ) ∂μ =
          (eLpNorm (yLp m - u₀) 2 μ) ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable _)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_mul]
        norm_num
      have h1 : ENNReal.ofReal ‖yLp m - u₀‖ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
        ENNReal.ofReal_le_ofReal (hyLp_norm m).le
      have h2 : eLpNorm (yLp m - u₀) 2 μ = ENNReal.ofReal ‖yLp m - u₀‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [hsq, h2]
      calc (ENNReal.ofReal ‖yLp m - u₀‖) ^ (2 : ℝ)
          ≤ (ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow h1 (by norm_num)
        _ = ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ (2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := by
            congr 1
            rw [Real.rpow_two, ← pow_mul, mul_comm m 2, pow_mul]
            norm_num
    calc ∑' m : ℕ, ∫⁻ t, ‖(yLp m - u₀) t‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := tsum_le_tsum hterm
      _ < ⊤ := by
          have hsum : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
          exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ t ∂μ, (∑' m : ℕ, ‖(yLp m - u₀) t‖ₑ ^ (2 : ℝ)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun m ↦
      (Lp.aestronglyMeasurable (yLp m - u₀)).eNorm.pow_const (2 : ℝ)) htsum_lt.ne
  refine ⟨hx_ac, φ, hφ_mono, J, w, hJw, ?_⟩
  filter_upwards [hae_fin, hyLp_ae, hderiv_ae] with t ht_fin ht_eq ht_deriv
  rw [ht_deriv]
  have hsumm_nn : Summable (fun m : ℕ ↦ ‖(yLp m - u₀) t‖₊ ^ 2) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have heq : (fun m : ℕ ↦ ((‖(yLp m - u₀) t‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) =
        fun m : ℕ ↦ ‖(yLp m - u₀) t‖ₑ ^ (2 : ℝ) := by
      ext m
      rw [eNorm_eq_nnNorm, ENNReal.coe_pow, ← ENNReal.rpow_natCast]
      norm_num
    rw [heq]
    exact ht_fin.ne
  have hsumm : Summable (fun m : ℕ ↦ ‖(yLp m - u₀) t‖ ^ 2) := by
    simpa [NNReal.coe_pow] using NNReal.summable_coe.mpr hsumm_nn
  have hnorm_sq : Tendsto (fun m ↦ ‖(yLp m - u₀) t‖ ^ 2) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hnorm_zero : Tendsto (fun m ↦ ‖(yLp m - u₀) t‖) atTop (𝓝 0) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hcomp
  have hsub_zero : Tendsto (fun m ↦ (∑ k ∈ J m, w m k • deriv (xseq (φ k)) t) - u₀ t)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hnorm_zero.congr fun m ↦ by rw [ht_eq m]
  simpa using hsub_zero.add_const (u₀ t)

omit [InnerProductSpace ℝ H] in
/-- Arzelà–Ascoli sequential compactness on `[0, T]` for uniformly Lipschitz curves with
pointwise sequentially relatively compact values. -/
theorem exists_subseq_uniform_tendsto_of_lipschitz_relCompact [CompleteSpace H] {T K : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) {xseq : ℕ → ℝ → H}
    (hlip : ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖xseq n t - xseq n s‖ ≤ K * |t - s|)
    (hrel : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y : H, Tendsto (fun k ↦ xseq (φ (ψ k)) t) atTop (𝓝 y)) :
    ∃ x : ℝ → H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖x t - x s‖ ≤ K * |t - s|) ∧
      TendstoUniformlyOn (fun k ↦ xseq (φ k)) x atTop (Set.Icc (0 : ℝ) T) := by
  let d : ℕ → ℝ := fun k ↦
    min T (((Nat.unpair k).1 : ℝ) / (((Nat.unpair k).2 + 1 : ℕ) : ℝ) * T)
  have hd_mem : ∀ k : ℕ, d k ∈ Set.Icc (0 : ℝ) T := fun k ↦
    ⟨le_min hT.le (by positivity), min_le_left _ _⟩
  let nextSub : ∀ (m : ℕ) (φ : {f : ℕ → ℕ // StrictMono f}),
      {ψ : ℕ → ℕ // StrictMono ψ ∧ ∃ y : H, Tendsto (fun k ↦ xseq (φ.1 (ψ k)) (d m)) atTop (𝓝 y)} :=
    fun m φ ↦
      let h := hrel (d m) (hd_mem m) φ.1 φ.2
      ⟨h.choose, h.choose_spec⟩
  let sub : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec
      (let s := nextSub 0 ⟨id, strictMono_id⟩; ⟨s.1, s.2.1⟩)
      (fun m prev ↦ let s := nextSub (m + 1) prev; ⟨prev.1 ∘ s.1, prev.2.comp s.2.1⟩)
  have hsub_conv : ∀ m : ℕ, ∃ y : H, Tendsto (fun k ↦ xseq ((sub m).1 k) (d m)) atTop (𝓝 y) := by
    intro m
    cases m with
    | zero => exact (nextSub 0 ⟨id, strictMono_id⟩).2.2
    | succ m => exact (nextSub (m + 1) (sub m)).2.2
  have hsub_factor : ∀ m n : ℕ, m ≤ n →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (sub n).1 = (sub m).1 ∘ ψ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n' _ ih =>
      rcases ih with ⟨ψ, hψ_mono, hψ_eq⟩
      let s := nextSub (n' + 1) (sub n')
      refine ⟨ψ ∘ s.1, hψ_mono.comp s.2.1, ?_⟩
      funext k
      exact congrFun hψ_eq (s.1 k)
  let φ : ℕ → ℕ := fun k ↦ (sub k).1 k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    let s := nextSub (k + 1) (sub k)
    have hlt : k < s.1 (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (s.2.1.id_le (k + 1))
    exact (sub k).2 hlt
  have hφ_conv : ∀ m : ℕ, ∃ y : H, Tendsto (fun k ↦ xseq (φ k) (d m)) atTop (𝓝 y) := by
    intro m
    obtain ⟨y, hy⟩ := hsub_conv m
    refine ⟨y, ?_⟩
    rw [Metric.tendsto_nhds] at hy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hy ε hε)
    refine Filter.eventually_atTop.mpr ⟨max m N, fun k hk ↦ ?_⟩
    obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hsub_factor m k ((le_max_left m N).trans hk)
    have hφk : φ k = (sub m).1 (ψ k) := by
      change (sub k).1 k = (sub m).1 (ψ k)
      rw [hψ_eq]; rfl
    rw [hφk]
    exact hN (ψ k) (((le_max_right m N).trans hk).trans (hψ_mono.id_le k))
  have hcauchy_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k₁ ≥ N, ∀ k₂ ≥ N,
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖xseq (φ k₁) t - xseq (φ k₂) t‖ < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((K + 1) * T / (ε / 3))
    have hstep : K * (T / ((M + 1 : ℕ) : ℝ)) < ε / 3 := by
      have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have h1 : (K + 1) * T / ((M + 1 : ℕ) : ℝ) < ε / 3 := by
        rw [div_lt_iff₀ hM_pos]
        have h2 : (K + 1) * T < (M : ℝ) * (ε / 3) :=
          (div_lt_iff₀ (show (0 : ℝ) < ε / 3 by linarith)).mp hM
        push_cast
        nlinarith
      calc K * (T / ((M + 1 : ℕ) : ℝ))
          = (K * T) / ((M + 1 : ℕ) : ℝ) := (mul_div_assoc K T _).symm
        _ ≤ ((K + 1) * T) / ((M + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith) hM_pos.le
        _ < ε / 3 := h1
    have hgrid_cauchy : ∀ j ∈ Finset.range (M + 2), ∃ Nj : ℕ, ∀ k₁ ≥ Nj, ∀ k₂ ≥ Nj,
        ‖xseq (φ k₁) (d (Nat.pair j M)) - xseq (φ k₂) (d (Nat.pair j M))‖ < ε / 3 := by
      intro j _
      obtain ⟨y, hy⟩ := hφ_conv (Nat.pair j M)
      have hc := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
      rcases hc with ⟨Nj, hNj⟩
      exact ⟨Nj, fun k₁ hk₁ k₂ hk₂ ↦ by simpa [dist_eq_norm] using hNj k₁ hk₁ k₂ hk₂⟩
    choose Nj hNj using hgrid_cauchy
    let N : ℕ :=
      (Finset.range (M + 2)).sup fun j ↦ if hj : j ∈ Finset.range (M + 2) then Nj j hj else 0
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ t ht ↦ ?_⟩
    let j : ℕ := min (M + 1) (Nat.floor (t / T * ((M + 1 : ℕ) : ℝ)))
    have hj_mem : j ∈ Finset.range (M + 2) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    have hNj_le : Nj j hj_mem ≤ N := by
      have hle := Finset.le_sup
        (f := fun j ↦ if hj : j ∈ Finset.range (M + 2) then Nj j hj else 0) hj_mem
      simpa only [hj_mem, ↓reduceDIte] using hle
    have hdt : |t - d (Nat.pair j M)| ≤ T / ((M + 1 : ℕ) : ℝ) := by
      have hd_eq : d (Nat.pair j M) = (j : ℝ) / ((M + 1 : ℕ) : ℝ) * T := by
        dsimp only [d]
        rw [Nat.unpair_pair]
        refine min_eq_right ?_
        have hj_le : (j : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast min_le_left (M + 1) _
        have hdiv : (j : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hj_le
        nlinarith
      rw [hd_eq]
      have ht0 : 0 ≤ t := ht.1
      set q : ℝ := t / T * ((M + 1 : ℕ) : ℝ)
      have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have hnn : 0 ≤ q := by positivity
      have hle_M : q ≤ ((M + 1 : ℕ) : ℝ) := by
        have htT : t / T ≤ 1 := (div_le_one hT).mpr ht.2
        dsimp only [q]; nlinarith
      have hfl : Nat.floor q ≤ M + 1 := by
        by_contra hgt
        have hlt : ((M + 1 : ℕ) : ℝ) < (Nat.floor q : ℝ) := by exact_mod_cast not_le.mp hgt
        linarith [Nat.floor_le hnn]
      have hj_eq : j = Nat.floor q := min_eq_right hfl
      rw [hj_eq]
      have h1 : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hnn
      have h2 : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
      have hq_eq : q * (T / ((M + 1 : ℕ) : ℝ)) = t := by
        dsimp only [q]; field_simp [hT.ne', hM_pos.ne']
      have hgrid_le : (Nat.floor q : ℝ) / ((M + 1 : ℕ) : ℝ) * T ≤ t := by
        calc (Nat.floor q : ℝ) / ((M + 1 : ℕ) : ℝ) * T
            = (Nat.floor q : ℝ) * (T / ((M + 1 : ℕ) : ℝ)) := by ring
          _ ≤ q * (T / ((M + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (div_nonneg hT.le hM_pos.le)
          _ = t := hq_eq
      have ht_le : t ≤ (Nat.floor q : ℝ) / ((M + 1 : ℕ) : ℝ) * T + T / ((M + 1 : ℕ) : ℝ) := by
        calc t = q * (T / ((M + 1 : ℕ) : ℝ)) := hq_eq.symm
          _ ≤ ((Nat.floor q : ℝ) + 1) * (T / ((M + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h2.le (div_nonneg hT.le hM_pos.le)
          _ = (Nat.floor q : ℝ) / ((M + 1 : ℕ) : ℝ) * T + T / ((M + 1 : ℕ) : ℝ) := by ring
      rw [abs_le]
      exact ⟨by linarith [div_nonneg hT.le hM_pos.le], by linarith⟩
    have h1 : ‖xseq (φ k₁) t - xseq (φ k₁) (d (Nat.pair j M))‖ < ε / 3 :=
      (hlip (φ k₁) t ht _ (hd_mem _)).trans_lt ((mul_le_mul_of_nonneg_left hdt hK).trans_lt hstep)
    have h2 : ‖xseq (φ k₁) (d (Nat.pair j M)) - xseq (φ k₂) (d (Nat.pair j M))‖ < ε / 3 :=
      hNj j hj_mem k₁ (hNj_le.trans hk₁) k₂ (hNj_le.trans hk₂)
    have h3 : ‖xseq (φ k₂) (d (Nat.pair j M)) - xseq (φ k₂) t‖ < ε / 3 := by
      rw [norm_sub_rev]
      exact (hlip (φ k₂) t ht _ (hd_mem _)).trans_lt
        ((mul_le_mul_of_nonneg_left hdt hK).trans_lt hstep)
    have htri1 := norm_add_le
      ((xseq (φ k₁) t - xseq (φ k₁) (d (Nat.pair j M))) +
        (xseq (φ k₁) (d (Nat.pair j M)) - xseq (φ k₂) (d (Nat.pair j M))))
      (xseq (φ k₂) (d (Nat.pair j M)) - xseq (φ k₂) t)
    have htri2 := norm_add_le
      (xseq (φ k₁) t - xseq (φ k₁) (d (Nat.pair j M)))
      (xseq (φ k₁) (d (Nat.pair j M)) - xseq (φ k₂) (d (Nat.pair j M)))
    have heq : xseq (φ k₁) t - xseq (φ k₂) t =
        (xseq (φ k₁) t - xseq (φ k₁) (d (Nat.pair j M))) +
          (xseq (φ k₁) (d (Nat.pair j M)) - xseq (φ k₂) (d (Nat.pair j M))) +
          (xseq (φ k₂) (d (Nat.pair j M)) - xseq (φ k₂) t) := by abel
    rw [heq]
    linarith
  have hpt_conv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ y : H, Tendsto (fun k ↦ xseq (φ k) t) atTop (𝓝 y) := by
    intro t ht
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hcauchy_unif ε hε
    exact ⟨N, fun k₁ hk₁ k₂ hk₂ ↦ by simpa [dist_eq_norm] using hN k₁ hk₁ k₂ hk₂ t ht⟩
  classical
  let x : ℝ → H := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) T then (hpt_conv t ht).choose else 0
  have hx_lim : ∀ t ∈ Set.Icc (0 : ℝ) T, Tendsto (fun k ↦ xseq (φ k) t) atTop (𝓝 (x t)) := by
    intro t ht
    simp only [x, ht, ↓reduceDIte]
    exact (hpt_conv t ht).choose_spec
  refine ⟨x, φ, hφ_mono, ?_, ?_⟩
  · intro t ht s hs
    have hnorm : Tendsto (fun k ↦ ‖xseq (φ k) t - xseq (φ k) s‖) atTop (𝓝 ‖x t - x s‖) :=
      ((hx_lim t ht).sub (hx_lim s hs)).norm
    exact le_of_tendsto hnorm (Eventually.of_forall fun k ↦ hlip (φ k) t ht s hs)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_unif (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    have hlim_k : Tendsto (fun k₂ ↦ ‖xseq (φ k) t - xseq (φ k₂) t‖)
        atTop (𝓝 ‖xseq (φ k) t - x t‖) := (tendsto_const_nhds.sub (hx_lim t ht)).norm
    have hle : ‖xseq (φ k) t - x t‖ ≤ ε / 2 :=
      le_of_tendsto hlim_k (Filter.eventually_atTop.mpr ⟨N, fun k₂ hk₂ ↦ (hN k hk k₂ hk₂ t ht).le⟩)
    rw [dist_eq_norm, norm_sub_rev]
    linarith

end ConvergenceTools

section SeparationOracle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sublevel separation inequality (Section 7): if `xstar` is a convex subgradient of `g` at `x`
and `λ < g x`, then `⟪xstar, x⟫ ≥ g x - g y + ⟪xstar, y⟫ > ⟪xstar, y⟫` for every `y` with
`g y ≤ λ`. -/
theorem sublevel_separation_of_subgradient {g : H → ℝ} {l : ℝ} {x xstar : H}
    (hx : x ∉ {y : H | g y ≤ l}) (hsub : ∀ y : H, g x + ⟪xstar, y - x⟫_ℝ ≤ g y) :
    ∀ y ∈ {y : H | g y ≤ l},
      g x - g y + ⟪xstar, y⟫_ℝ ≤ ⟪xstar, x⟫_ℝ ∧ ⟪xstar, y⟫_ℝ < ⟪xstar, x⟫_ℝ := by
  intro y hy
  have hgx : l < g x := not_le.mp hx
  have hgy : g y ≤ l := hy
  have h1 := hsub y
  rw [inner_sub_right] at h1
  exact ⟨by linarith, by linarith⟩

/-- Section 7 separation oracle for a convex sublevel set `[g ≤ l]` using a Clarke subgradient
`xstar ∈ ∂ g(x)`. -/
theorem convex_sublevel_separation_oracle {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {l : ℝ} {x xstar : H} (hcont : ContinuousAt g x)
    (hx : x ∉ {y : H | g y ≤ l}) (hxstar : xstar ∈ VariationalAnalysis.clarkeGradSubdiff g x) :
    ∀ y ∈ {y : H | g y ≤ l},
      g x - g y + ⟪xstar, y⟫_ℝ ≤ ⟪xstar, x⟫_ℝ ∧ ⟪xstar, y⟫_ℝ < ⟪xstar, x⟫_ℝ := by
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hg hcont] at hxstar
  exact sublevel_separation_of_subgradient hx hxstar

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Finite intersection of sublevel sets equals the sublevel set of the pointwise maximum
(Section 7). -/
theorem max_sublevel_eq_iInter {m : ℕ} (hm : 0 < m) (g : Fin m → H → ℝ) (l : ℝ) :
    (⋂ i : Fin m, {x : H | g i x ≤ l}) =
      {x : H | Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i ↦ g i x) ≤ l} := by
  ext x
  simp

/-- Pointwise maximum of finitely many convex functions on `Set.univ` is convex. -/
theorem convexOn_finset_sup' {m : ℕ} (hm : 0 < m) {g : Fin m → H → ℝ}
    (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ
      (fun x ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i ↦ g i x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [Finset.sup'_le_iff]
  intro i _
  have hi := (hg i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hx : g i x ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun j ↦ g j x) :=
    Finset.le_sup' (fun j ↦ g j x) (Finset.mem_univ i)
  have hy : g i y ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun j ↦ g j y) :=
    Finset.le_sup' (fun j ↦ g j y) (Finset.mem_univ i)
  simp only [smul_eq_mul] at hi ⊢
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))

end SeparationOracle

end

end Papers.arxiv_2308_08093
