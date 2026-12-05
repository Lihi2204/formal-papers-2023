module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v1),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Papers.arxiv_2312_12903.Defs
public import Papers.arxiv_2312_12903.CandidateFlows
public import Papers.arxiv_2312_12903.OdeSplitting
public import Papers.arxiv_2312_12903.DiffeoFlowApprox
public import Papers.arxiv_2312_12903.LieBracketFlows

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Inductive Approximation of Cutoff Flows in Lie Bracket Closures

Auxiliary inductive flow-approximation lemmas for Corollary 1
from Yifei Duan and Yongqiang Cai, *A Minimal Control Family of Dynamical Systems for Universal
Approximation* (`arXiv:2312.12903v1`, `root.tex`, lines 878–891):
using the 4-flow commutator approximation (`commutator_flow_approx`), structural induction over
iterated Lie brackets (`LieBracketClosure`) shows that short-time cutoff flows of every iterated
Lie bracket in $\mathrm{Lie}(\mathcal{F})$ are uniformly approximable on compact balls by
$\mathcal{H}(\mathcal{F})$.

## Main declarations

* `ApproxCutoffFlowable`: inductive short-time cutoff-flow approximability predicate on
  `LieBracketClosure`.
* `approx_flowMap_cutoff_of_lieBracketClosure`: every $h \in \mathrm{Lie}(\mathcal{F})$ satisfies
  `ApproxCutoffFlowable` whenever $\mathcal{F}$ is smooth, globally Lipschitz, and symmetric.

## Source correspondence

* `root.tex` (`arXiv:2312.12903v1`):
  - Commutator flow iteration (`root.tex:878-885`): `ApproxCutoffFlowable`,
    `approx_flowMap_cutoff_of_lieBracketClosure`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903

/-! ### List Composition and Trajectory Localization Plumbing -/

/-- Any finite list of elements of `flowHypothesisSpace F` composes into `flowHypothesisSpace F`. -/
theorem composeList_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    (steps : List (Vec d → Vec d)) (hmem : ∀ φ ∈ steps, φ ∈ flowHypothesisSpace F) :
    composeList steps ∈ flowHypothesisSpace F := by
  induction steps with
  | nil =>
    have : composeList ([] : List (Vec d → Vec d)) = id := funext composeList_nil
    rw [this]; exact id_mem_flowHypothesisSpace F
  | cons g tl ih =>
    have : composeList (g :: tl) = g ∘ composeList tl := funext (composeList_cons g tl)
    rw [this]
    exact comp_mem_flowHypothesisSpace (hmem g List.mem_cons_self)
      (ih fun h hh ↦ hmem h (List.mem_cons_of_mem g hh))

/-- Decompose an element of `flowHypothesisSpace F` into a list of non-negative-time flows. -/
theorem mem_flowHypothesisSpace_exists_composeList {d : ℕ} {F : ControlFamily d}
    {h : Vec d → Vec d} (hh : h ∈ flowHypothesisSpace F) :
    ∃ steps : List (Vec d → Vec d),
      (∀ φ ∈ steps, ∃ (f : Vec d → Vec d) (_ : f ∈ F)
        (hfLip : IsGloballyLipschitz f) (τ : ℝ), 0 ≤ τ ∧ φ = flowMap f hfLip τ) ∧
      h = composeList steps := by
  rw [mem_flowHypothesisSpace_iff] at hh
  induction hh with
  | id => exact ⟨[], by simp, funext fun x ↦ by simp⟩
  | @step f_s g_s hfF hfLip τ_s hτ _ ih =>
    obtain ⟨steps, hsteps, hcomp⟩ := ih
    refine ⟨flowMap f_s hfLip τ_s :: steps, ?_, funext fun x ↦ ?_⟩
    · intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ
      · exact ⟨f_s, hfF, hfLip, τ_s, hτ, rfl⟩
      · exact hsteps φ hφ
    · simp [hcomp]

/-- Uniform approximation of a list composition on a compact set when each factor is globally
approximable by `flowHypothesisSpace F`. -/
theorem approx_composeList_in_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    (steps : List (Vec d → Vec d))
    (happrox : ∀ φ ∈ steps, Continuous φ ∧
      ∀ (K' : Set (Vec d)), IsCompact K' → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ)
    {K : Set (Vec d)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K, ‖composeList steps x - ψ x‖ ≤ ε := by
  let tagged := steps.map fun φ ↦ (φ, (Set.univ : Set (Vec d)))
  obtain ⟨approx, _, hmem_app, herr⟩ := composition_approximation (flowHypothesisSpace F)
    tagged (fun p hp ↦ by
      rw [List.mem_map] at hp; obtain ⟨φ, hφ, rfl⟩ := hp
      obtain ⟨hcont, happ⟩ := happrox φ hφ
      exact ⟨isOpen_univ, hcont.continuousOn, fun K' hK' _ δ hδ ↦ happ K' hK' δ hδ⟩)
    K hK (fun pre suf p hsplit x _ ↦ by
      have hp : p ∈ tagged := by rw [hsplit]; simp
      rw [List.mem_map] at hp; obtain ⟨φ, _, rfl⟩ := hp; exact Set.mem_univ _) ε hε
  refine ⟨composeList approx, composeList_mem_flowHypothesisSpace approx hmem_app, fun x hx ↦ ?_⟩
  have hmap : tagged.map Prod.fst = steps := by simp [tagged, Function.comp_def]
  simpa [hmap] using herr x hx

/-- Uniform approximation of a list composition on `K` when intermediate suffixes map `K` into
`Metric.ball 0 R_comp` and each factor is approximable on compact subsets of that ball. -/
theorem approx_composeList_on_ball {d : ℕ} {F : ControlFamily d}
    (steps : List (Vec d → Vec d)) (R_comp : ℝ)
    (happrox : ∀ φ ∈ steps, Continuous φ ∧
      ∀ (K' : Set (Vec d)), IsCompact K' → K' ⊆ Metric.ball (0 : Vec d) R_comp → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ)
    {K : Set (Vec d)} (hK : IsCompact K)
    (hmaps : ∀ (pre suf : List (Vec d → Vec d)) (φ : Vec d → Vec d),
      steps = pre ++ φ :: suf → MapsTo (composeList suf) K (Metric.ball (0 : Vec d) R_comp))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K, ‖composeList steps x - ψ x‖ ≤ ε := by
  let tagged := steps.map fun φ ↦ (φ, Metric.ball (0 : Vec d) R_comp)
  obtain ⟨approx, _, hmem_app, herr⟩ := composition_approximation (flowHypothesisSpace F)
    tagged (fun p hp ↦ by
      rw [List.mem_map] at hp; obtain ⟨φ, hφ, rfl⟩ := hp
      obtain ⟨hcont, happ⟩ := happrox φ hφ
      exact ⟨Metric.isOpen_ball, hcont.continuousOn, happ⟩)
    K hK (fun pre suf p hsplit x hx ↦ by
      have hmap_eq := congr_arg (List.map Prod.fst) hsplit
      simp only [tagged, List.map_map, Function.comp_def, List.map_id', List.map_append,
        List.map_cons] at hmap_eq
      have hp : p ∈ tagged := by rw [hsplit]; simp
      rw [List.mem_map] at hp; obtain ⟨φ, _, rfl⟩ := hp
      exact hmaps (pre.map Prod.fst) (suf.map Prod.fst) φ hmap_eq hx) ε hε
  refine ⟨composeList approx, composeList_mem_flowHypothesisSpace approx hmem_app, fun x hx ↦ ?_⟩
  have hmap : tagged.map Prod.fst = steps := by simp [tagged, Function.comp_def]
  simpa [hmap] using herr x hx

/-- A trajectory starting in `closedBall 0 R₀` stays in `closedBall 0 R` when `‖f‖ ≤ M` on
`closedBall 0 R` and `R₀ + M * |t| + 1 ≤ R`. -/
theorem norm_flowMap_le_of_norm_bound_on_ball {d : ℕ} {f : Vec d → Vec d}
    (hf : IsGloballyLipschitz f) {R₀ R M t : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ Metric.closedBall (0 : Vec d) R, ‖f y‖ ≤ M)
    {x : Vec d} (hx : ‖x‖ ≤ R₀) (hR : R₀ + M * |t| + 1 ≤ R) :
    ∀ s ∈ Set.uIcc 0 t, flowMap f hf s x ∈ Metric.closedBall (0 : Vec d) R := by
  have haux : ∀ (g : Vec d → Vec d) (hg : IsGloballyLipschitz g),
      (∀ y ∈ Metric.closedBall (0 : Vec d) R, ‖g y‖ ≤ M) →
      ∀ r : ℝ, 0 ≤ r → R₀ + M * r + 1 ≤ R →
      ∀ s ∈ Set.Icc (0 : ℝ) r, flowMap g hg s x ∈ Metric.closedBall (0 : Vec d) R := by
    intro g hg hg_bound r hr hrR s hs
    have hcont : Continuous (fun u : ℝ ↦ ‖flowMap g hg u x‖) :=
      (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_flowMap g hg x u).continuousAt).norm
    let T_b := R₀ + M * r + 1 / 2
    let E_set : Set ℝ := { u ∈ Set.Icc (0 : ℝ) r | T_b ≤ ‖flowMap g hg u x‖ }
    have hstay_tb : ∀ u ∈ Set.Icc (0 : ℝ) r, ‖flowMap g hg u x‖ ≤ T_b := by
      intro u hu; by_contra hgt; push Not at hgt
      have hE_closed : IsClosed E_set := isClosed_Icc.inter (isClosed_le continuous_const hcont)
      let u₀ := sInf E_set
      have hu₀_in : u₀ ∈ E_set := hE_closed.csInf_mem ⟨u, ⟨hu, hgt.le⟩⟩ ⟨0, fun _ hq ↦ hq.1.1⟩
      have hu₀_pos : 0 < u₀ := by
        refine lt_of_le_of_ne hu₀_in.1.1 fun h0 ↦ ?_
        have h0' := hu₀_in.2; rw [← h0, flowMap_zero] at h0'; dsimp [T_b] at h0'
        linarith [mul_nonneg hM hr]
      have hioo : Set.Ioo (0 : ℝ) u₀ ⊆ { w : ℝ | ‖flowMap g hg w x‖ ≤ T_b } := by
        intro w hw
        by_contra hw_gt
        have hw_gt' : T_b < ‖flowMap g hg w x‖ := lt_of_not_ge hw_gt
        exact not_lt.mpr (csInf_le (s := E_set) ⟨0, fun _ hq ↦ hq.1.1⟩
          ⟨⟨hw.1.le, hw.2.le.trans hu₀_in.1.2⟩, hw_gt'.le⟩) hw.2
      have hicc : Set.Icc (0 : ℝ) u₀ ⊆ { w : ℝ | ‖flowMap g hg w x‖ ≤ T_b } := by
        rw [← closure_Ioo hu₀_pos.ne]
        exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr hioo
      have hdisp : ‖flowMap g hg u₀ x - x‖ ≤ M * u₀ := by
        rw [flowMap_eq_add_integral g hg x u₀, add_sub_cancel_left]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun w hw ↦ ?_).trans_eq
          (by rw [sub_zero, abs_of_pos hu₀_pos])
        rw [Set.uIoc_of_le hu₀_pos.le] at hw
        have hw_le : ‖flowMap g hg w x‖ ≤ T_b := hicc ⟨hw.1.le, hw.2⟩
        exact hg_bound _
          (by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [T_b] at hw_le; linarith)
      have htri : ‖flowMap g hg u₀ x‖ ≤ ‖x‖ + ‖flowMap g hg u₀ x - x‖ := by
        simpa using norm_add_le x (flowMap g hg u₀ x - x)
      have hmu : M * u₀ ≤ M * r := mul_le_mul_of_nonneg_left hu₀_in.1.2 hM
      have h0' := hu₀_in.2; dsimp [T_b] at h0'; linarith
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [T_b] at hstay_tb; linarith [hstay_tb s hs]
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht]; rw [abs_of_nonneg ht] at hR; exact haux f hf hbound t ht hR
  · rw [Set.uIcc_of_ge ht]; rw [abs_of_nonpos ht] at hR; intro s hs
    rw [show s = -(-s) by ring, ← flowMap_neg_field]
    exact haux (-f) (isGloballyLipschitz_neg hf) (fun y hy ↦ by simpa using hbound y hy)
      (-t) (neg_nonneg.mpr ht) hR (-s) ⟨neg_nonneg.mpr hs.2, neg_le_neg hs.1⟩

/-- Upper bound `gronwallBound 0 L V t ≤ V * t * Real.exp (L * t)` for `0 ≤ L` and `0 ≤ V`. -/
theorem gronwallBound_zero_le_mul_exp {L V t : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V) :
    gronwallBound 0 L V t ≤ V * t * Real.exp (L * t) := by
  by_cases hL0 : L = 0
  · subst hL0; simp [gronwallBound_K0]
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    rw [gronwallBound_of_K_ne_0 hL0]; simp only [zero_mul, zero_add]
    have hexp2 : (-(L * t) + 1) * Real.exp (L * t) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(L * t))) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    have hdiv : (Real.exp (L * t) - 1) / L ≤ t * Real.exp (L * t) := by
      rw [div_le_iff₀ hLpos]; linarith
    rw [show V / L * (Real.exp (L * t) - 1) = V * ((Real.exp (L * t) - 1) / L) by ring]
    exact (mul_le_mul_of_nonneg_left hdiv hV).trans_eq (by ring)

/-- Concatenation law for `composeList`. -/
theorem composeList_append {α : Type*} (l₁ l₂ : List (α → α)) (x : α) :
    composeList (l₁ ++ l₂) x = composeList l₁ (composeList l₂ x) := by
  induction l₁ with
  | nil => simp [composeList_nil]
  | cons f tl ih => simp [composeList_cons, ih]

/-- Express a left fold as `composeList` over the reversed mapped list. -/
theorem composeList_reverse_map {α β : Type*} (l : List α) (h : α → β → β) (x : β) :
    composeList (l.reverse.map h) x = l.foldl (fun y i ↦ h i y) x := by
  induction l generalizing x with
  | nil => simp [composeList_nil]
  | cons a tl ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      composeList_append, composeList_cons, composeList_nil, List.foldl_cons]
    exact ih (h a x)

/-- Flattening `n` copies of `l` composes `composeList l` `n` times. -/
theorem composeList_flatten_replicate {α : Type*} (n : ℕ) (l : List (α → α)) (x : α) :
    composeList (List.replicate n l).flatten x = (composeList l)^[n] x := by
  induction n with
  | zero => simp [composeList_nil]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, composeList_append, ih,
      Function.iterate_succ_apply']

/-- Splitting `(List.replicate n l).flatten` at an element `φ` decomposes `suf` into a suffix
of `l` followed by `n - k - 1` full copies of `l`. -/
theorem split_flatten_replicate {α : Type*} :
    ∀ (n : ℕ) (l pre suf : List α) (φ : α),
      (List.replicate n l).flatten = pre ++ φ :: suf →
      ∃ (k : ℕ) (pre_r suf_r : List α),
        k < n ∧ l = pre_r ++ φ :: suf_r ∧ suf = suf_r ++ (List.replicate (n - k - 1) l).flatten
  | 0, _, _, _, _, h => by simp at h
  | n + 1, l, pre, suf, φ, h => by
    rw [List.replicate_succ, List.flatten_cons, List.append_eq_append_iff] at h
    rcases h with ⟨s, h1, h2⟩ | ⟨a, h1, h2⟩
    · obtain ⟨k, pre_r, suf_r, hk, hl, hsuf⟩ := split_flatten_replicate n l s suf φ h2
      exact ⟨k + 1, pre_r, suf_r, Nat.succ_lt_succ hk, hl, by rw [hsuf]; congr 3; omega⟩
    · cases a with
      | nil =>
        rw [List.nil_append] at h2
        obtain ⟨k, pre_r, suf_r, hk, hl, hsuf⟩ := split_flatten_replicate n l [] suf φ h2.symm
        exact ⟨k + 1, pre_r, suf_r, Nat.succ_lt_succ hk, hl, by rw [hsuf]; congr 3; omega⟩
      | cons b a' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨0, pre, a', Nat.zero_lt_succ n, h1, by simp⟩

/-! ### Inductive Cutoff-Flow Approximation on `LieBracketClosure` -/

private noncomputable def commStepList {d : ℕ} (f g : Vec d → Vec d)
    (hf : IsGloballyLipschitz f) (hg : IsGloballyLipschitz g) (s : ℝ) : ℕ → List (Vec d → Vec d)
  | 0 => []
  | k + 1 =>
      flowMap (-g) (isGloballyLipschitz_neg hg) s ::
      flowMap (-f) (isGloballyLipschitz_neg hf) s ::
      flowMap g hg s ::
      flowMap f hf s ::
      commStepList f g hf hg s k

private lemma composeList_commStepList {d : ℕ} (f g : Vec d → Vec d)
    (hf : IsGloballyLipschitz f) (hg : IsGloballyLipschitz g) (s : ℝ) (k : ℕ) (x : Vec d) :
    composeList (commStepList f g hf hg s k) x = (commStep f g hf hg s)^[k] x := by
  induction k with
  | zero => simp [commStepList, composeList_nil]
  | succ k ih =>
    simp only [commStepList, composeList_cons, ih, Function.iterate_succ_apply', commStep_def]

/-- Inductive property that for every input radius `R_in ≥ 0`, there exist a cutoff radius
`R_cut ≥ R_in` and a positive time horizon `τ_max > 0` such that the flow of `cutoffVec R_cut h`
for `|t| ≤ τ_max` is uniformly approximable on `closedBall 0 R_in` by `flowHypothesisSpace F`. -/
def ApproxCutoffFlowable {d : ℕ} (F : ControlFamily d) (hFSmooth : F.IsSmooth)
    (h : Vec d → Vec d) (hh : LieBracketClosure F h) : Prop :=
  ∀ (R_in : ℝ), 0 ≤ R_in →
    ∃ (R_cut τ_max : ℝ), 0 ≤ R_cut ∧ R_in ≤ R_cut ∧ 0 < τ_max ∧
      ∀ {t ε : ℝ}, |t| ≤ τ_max → 0 < ε →
        ∃ Φ ∈ flowHypothesisSpace F, ∀ x ∈ Metric.closedBall (0 : Vec d) R_in,
          ‖flowMap (cutoffVec R_cut h)
            (isGloballyLipschitz_cutoffVec R_cut (hh.contDiff hFSmooth)) t x - Φ x‖ ≤ ε

theorem approxCutoffFlowable_def {d : ℕ} (F : ControlFamily d) (hFSmooth : F.IsSmooth)
    (h : Vec d → Vec d) (hh : LieBracketClosure F h) :
    ApproxCutoffFlowable F hFSmooth h hh =
      ∀ (R_in : ℝ), 0 ≤ R_in →
        ∃ (R_cut τ_max : ℝ), 0 ≤ R_cut ∧ R_in ≤ R_cut ∧ 0 < τ_max ∧
          ∀ {t ε : ℝ}, |t| ≤ τ_max → 0 < ε →
            ∃ Φ ∈ flowHypothesisSpace F, ∀ x ∈ Metric.closedBall (0 : Vec d) R_in,
              ‖flowMap (cutoffVec R_cut h)
                (isGloballyLipschitz_cutoffVec R_cut (hh.contDiff hFSmooth)) t x - Φ x‖ ≤ ε := by
  rfl

@[simp]
theorem approxCutoffFlowable_iff {d : ℕ} {F : ControlFamily d} {hFSmooth : F.IsSmooth}
    {h : Vec d → Vec d} {hh : LieBracketClosure F h} :
    ApproxCutoffFlowable F hFSmooth h hh ↔
      ∀ (R_in : ℝ), 0 ≤ R_in →
        ∃ (R_cut τ_max : ℝ), 0 ≤ R_cut ∧ R_in ≤ R_cut ∧ 0 < τ_max ∧
          ∀ {t ε : ℝ}, |t| ≤ τ_max → 0 < ε →
            ∃ Φ ∈ flowHypothesisSpace F, ∀ x ∈ Metric.closedBall (0 : Vec d) R_in,
              ‖flowMap (cutoffVec R_cut h)
                (isGloballyLipschitz_cutoffVec R_cut (hh.contDiff hFSmooth)) t x - Φ x‖ ≤ ε := by
  rfl

private lemma ApproxCutoffFlowable.neg {d : ℕ} {F : ControlFamily d} {hFSmooth : F.IsSmooth}
    {f : Vec d → Vec d} {hf : LieBracketClosure F f} (hnf : LieBracketClosure F (-f))
    (ihf : ApproxCutoffFlowable F hFSmooth f hf) :
    ApproxCutoffFlowable F hFSmooth (-f) hnf := by
  intro R_in hRin
  obtain ⟨R_cut, τ_max, hRcut0, hRin_le, hτmax, hRf⟩ := ihf R_in hRin
  refine ⟨R_cut, τ_max, hRcut0, hRin_le, hτmax, fun {t ε} ht hε ↦ ?_⟩
  obtain ⟨Φ, hΦF, hΦ⟩ := hRf (t := -t) (by simpa using ht) hε
  refine ⟨Φ, hΦF, fun x hx ↦ ?_⟩
  have hfl : flowMap (cutoffVec R_cut (-f))
      (isGloballyLipschitz_cutoffVec R_cut (hnf.contDiff hFSmooth)) t x =
      flowMap (cutoffVec R_cut f)
        (isGloballyLipschitz_cutoffVec R_cut (hf.contDiff hFSmooth)) (-t) x := by
    have h1 : flowMap (cutoffVec R_cut (-f))
        (isGloballyLipschitz_cutoffVec R_cut (hnf.contDiff hFSmooth)) t x =
        flowMap (-cutoffVec R_cut f)
          (isGloballyLipschitz_neg
            (isGloballyLipschitz_cutoffVec R_cut (hf.contDiff hFSmooth))) t x := by
      congr 1; exact cutoffVec_neg R_cut f
    rw [h1, flowMap_neg_field]
  rw [hfl]; exact hΦ x hx

private lemma approx_cutoff_bracket_nonneg {d : ℕ} {F : ControlFamily d}
    (hFSmooth : F.IsSmooth) {R_in R_traj R_cut τ_max M_h : ℝ}
    (hRin : 0 ≤ R_in) (_hτmax : 0 < τ_max) (hMh : 0 ≤ M_h)
    (hRtraj_eq : R_traj = R_in + 3) (hRcut_eq : R_cut = R_traj + 2)
    (hMhτ : M_h * τ_max ≤ 1)
    {τ₁ ε : ℝ} (hτ0 : 0 ≤ τ₁) (hτ_le : τ₁ ≤ τ_max) (hε : 0 < ε)
    {f' g' : Vec d → Vec d} (hf' : LieBracketClosure F f') (hg' : LieBracketClosure F g')
    (ihf' : ApproxCutoffFlowable F hFSmooth f' hf')
    (ihg' : ApproxCutoffFlowable F hFSmooth g' hg')
    (hh'_b : ∀ y ∈ Metric.closedBall (0 : Vec d) R_cut, ‖vecLieBracket f' g' y‖ ≤ M_h) :
    ∃ Φ ∈ flowHypothesisSpace F, ∀ x ∈ Metric.closedBall (0 : Vec d) R_in,
      ‖flowMap (cutoffVec R_cut (vecLieBracket f' g'))
        (isGloballyLipschitz_cutoffVec R_cut
          (contDiff_vecLieBracket (hf'.contDiff hFSmooth) (hg'.contDiff hFSmooth))) τ₁ x -
        Φ x‖ ≤ ε := by
  let h' := vecLieBracket f' g'
  have hbrLip : IsGloballyLipschitz (cutoffVec R_cut h') :=
    isGloballyLipschitz_cutoffVec R_cut
      (contDiff_vecLieBracket (hf'.contDiff hFSmooth) (hg'.contDiff hFSmooth))
  let R_mid := R_cut + 6
  have hRmid_nn : 0 ≤ R_mid := by dsimp [R_mid]; linarith
  obtain ⟨R_f, τ_f, _, hRf_ge, hτf_pos, hRf⟩ := ihf' R_mid hRmid_nn
  obtain ⟨R_g, τ_g, _, hRg_ge, hτg_pos, hRg⟩ := ihg' R_mid hRmid_nn
  let f_c := cutoffVec R_f f'
  let g_c := cutoffVec R_g g'
  have hfcS : ContDiff ℝ ∞ f_c := contDiff_cutoffVec R_f (hf'.contDiff hFSmooth)
  have hgcS : ContDiff ℝ ∞ g_c := contDiff_cutoffVec R_g (hg'.contDiff hFSmooth)
  have hfcLip : IsGloballyLipschitz f_c := isGloballyLipschitz_cutoffVec R_f (hf'.contDiff hFSmooth)
  have hgcLip : IsGloballyLipschitz g_c := isGloballyLipschitz_cutoffVec R_g (hg'.contDiff hFSmooth)
  have heq_br : EqOn (cutoffVec R_cut h') (vecLieBracket f_c g_c)
      (Metric.closedBall (0 : Vec d) R_cut) := by
    intro y hy
    have hy_n : ‖y‖ ≤ R_cut := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    rw [cutoffVec_eq_on_closedBall R_cut h' hy]
    have hopen : Metric.ball (0 : Vec d) R_mid ∈ 𝓝 y :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by
        rw [dist_zero_right]; dsimp [R_mid]; linarith))
    have hfev : f_c =ᶠ[𝓝 y] f' := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball (0 : Vec d) R_mid, hopen, fun z hz ↦
        cutoffVec_eq_on_closedBall R_f f'
          (Metric.closedBall_subset_closedBall hRf_ge (Metric.ball_subset_closedBall hz))⟩
    have hgev : g_c =ᶠ[𝓝 y] g' := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball (0 : Vec d) R_mid, hopen, fun z hz ↦
        cutoffVec_eq_on_closedBall R_g g'
          (Metric.closedBall_subset_closedBall hRg_ge (Metric.ball_subset_closedBall hz))⟩
    simp only [h', vecLieBracket_apply, hfev.eq_of_nhds, hgev.eq_of_nhds,
      hfev.fderiv_eq, hgev.fderiv_eq]
  obtain ⟨Mf_c, _, _, hMfc, _, _, hfc_b, _, _⟩ :=
    exists_c2_bounds_on_ball (hfcS.of_le (by simp)) hRmid_nn
  obtain ⟨Mg_c, _, _, hMgc, _, _, hgc_b, _, _⟩ :=
    exists_c2_bounds_on_ball (hgcS.of_le (by simp)) hRmid_nn
  let M_fg := Mf_c + Mg_c
  have hcut_b : ∀ y ∈ Metric.closedBall (0 : Vec d) R_cut, ‖cutoffVec R_cut h' y‖ ≤ M_h := by
    intro y hy
    rw [cutoffVec_eq_on_closedBall R_cut h' hy]
    exact hh'_b y hy
  let c_s := min (min τ_f τ_g) (min 1 (1 / (M_fg + 1)))
  have hcs_pos : 0 < c_s := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (τ₁ / c_s ^ 2)
  let N_sub := max N₀ 1
  have hNsub_pos : 0 < N_sub := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hNsub_rpos : (0 : ℝ) < (N_sub : ℝ) := Nat.cast_pos.mpr hNsub_pos
  have hNsub_ge : τ₁ / c_s ^ 2 ≤ (N_sub : ℝ) :=
    hN₀.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  let τ_sub := τ₁ / (N_sub : ℝ)
  have hτsub_nn : 0 ≤ τ_sub := div_nonneg hτ0 hNsub_rpos.le
  have hτsub_le_τ₁ : τ_sub ≤ τ₁ := div_le_self hτ0 (Nat.one_le_cast.mpr hNsub_pos)
  have hNsub_τsub : (N_sub : ℝ) * τ_sub = τ₁ := mul_div_cancel₀ τ₁ hNsub_rpos.ne'
  have hτsub_le_cs2 : τ_sub ≤ c_s ^ 2 := by
    rw [div_le_iff₀ hNsub_rpos, mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hcs_pos)).mp hNsub_ge
  have hsub_approx : ∀ δ > 0, ∃ Φ_sub ∈ flowHypothesisSpace F,
      ∀ y ∈ Metric.closedBall (0 : Vec d) R_traj,
        ‖flowMap (cutoffVec R_cut h') hbrLip τ_sub y - Φ_sub y‖ ≤ δ := by
    intro δ hδ
    have hMh_sub : M_h * τ_sub ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hτsub_le_τ₁.trans hτ_le) hMh).trans hMhτ
    obtain ⟨n, hn_pos, _, hcomm_app⟩ := commutator_flow_approx hfcS hgcS hfcLip hgcLip
      hbrLip (by linarith : 0 ≤ R_traj) hτsub_nn hMh heq_br hcut_b
      (by linarith) (half_pos hδ)
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let s := Real.sqrt (τ_sub / (n : ℝ))
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_le_cs : s ≤ c_s := by
      rw [← Real.sqrt_sq hcs_pos.le]
      exact Real.sqrt_le_sqrt ((div_le_self hτsub_nn (Nat.one_le_cast.mpr hn_pos)).trans
        hτsub_le_cs2)
    have hs_le_τf : s ≤ τ_f := hs_le_cs.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hs_le_τg : s ≤ τ_g := hs_le_cs.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hs_le_1 : s ≤ 1 := hs_le_cs.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hMfgs_le1 : M_fg * s ≤ 1 := by
      have h1 : s ≤ 1 / (M_fg + 1) := hs_le_cs.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M_fg)
      have h3 : M_fg * (1 / (M_fg + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      exact h2.trans h3
    let steps := commStepList f_c g_c hfcLip hgcLip s n
    let tagged := steps.map fun φ ↦ (φ, Metric.ball (0 : Vec d) R_mid)
    have hstep_app : ∀ φ ∈ steps, Continuous φ ∧
        ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ Metric.ball (0 : Vec d) R_mid →
          ∀ δ₁ > 0, ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ₁ := by
      have h_base : ∀ {w : Vec d → Vec d} (hwL : IsGloballyLipschitz w) (t_s : ℝ)
          (happrox : ∀ δ₁ > 0, ∃ ψ ∈ flowHypothesisSpace F,
            ∀ x ∈ Metric.closedBall (0 : Vec d) R_mid, ‖flowMap w hwL t_s x - ψ x‖ ≤ δ₁),
          Continuous (flowMap w hwL t_s) ∧
          ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ Metric.ball (0 : Vec d) R_mid →
            ∀ δ₁ > 0, ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖flowMap w hwL t_s x - ψ x‖ ≤ δ₁ := by
        intro w hwL t_s happrox
        obtain ⟨Kw, hKw⟩ := isGloballyLipschitz_iff.mp hwL
        refine ⟨(lipschitzWith_flowMap hwL hKw t_s).continuous, fun K' _ hK'sub δ₁ hδ₁ ↦ ?_⟩
        obtain ⟨ψ, hψF, hψ⟩ := happrox δ₁ hδ₁
        exact ⟨ψ, hψF, fun x hx ↦ hψ x (Metric.ball_subset_closedBall (hK'sub hx))⟩
      have hs_abs_f : |s| ≤ τ_f := by rwa [abs_of_nonneg hs_nn]
      have hs_abs_g : |s| ≤ τ_g := by rwa [abs_of_nonneg hs_nn]
      have hns_abs_f : |-s| ≤ τ_f := by rwa [abs_neg]
      have hns_abs_g : |-s| ≤ τ_g := by rwa [abs_neg]
      have hmem_step : ∀ m : ℕ, ∀ φ ∈ commStepList f_c g_c hfcLip hgcLip s m,
          Continuous φ ∧ ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ Metric.ball (0 : Vec d) R_mid →
            ∀ δ₁ > 0, ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ₁ := by
        intro m; induction m with
        | zero => simp [commStepList]
        | succ m ihm =>
          intro φ hφ
          simp only [commStepList, List.mem_cons] at hφ
          rcases hφ with rfl | rfl | rfl | rfl | hφ
          · refine h_base (isGloballyLipschitz_neg hgcLip) s fun δ₁ hδ₁ ↦ ?_
            obtain ⟨ψ, hψF, hψ⟩ := hRg (t := -s) hns_abs_g hδ₁
            refine ⟨ψ, hψF, fun x hx ↦ ?_⟩
            have hfl : flowMap (-g_c) (isGloballyLipschitz_neg hgcLip) s x =
                flowMap (cutoffVec R_g g')
                  (isGloballyLipschitz_cutoffVec R_g (hg'.contDiff hFSmooth)) (-s) x :=
              flowMap_neg_field g_c hgcLip s x
            rw [hfl]; exact hψ x hx
          · refine h_base (isGloballyLipschitz_neg hfcLip) s fun δ₁ hδ₁ ↦ ?_
            obtain ⟨ψ, hψF, hψ⟩ := hRf (t := -s) hns_abs_f hδ₁
            refine ⟨ψ, hψF, fun x hx ↦ ?_⟩
            have hfl : flowMap (-f_c) (isGloballyLipschitz_neg hfcLip) s x =
                flowMap (cutoffVec R_f f')
                  (isGloballyLipschitz_cutoffVec R_f (hf'.contDiff hFSmooth)) (-s) x :=
              flowMap_neg_field f_c hfcLip s x
            rw [hfl]; exact hψ x hx
          · exact h_base hgcLip s fun δ₁ hδ₁ ↦ hRg hs_abs_g hδ₁
          · exact h_base hfcLip s fun δ₁ hδ₁ ↦ hRf hs_abs_f hδ₁
          · exact ihm φ hφ
      exact hmem_step n
    have hmaps : ∀ (pre suf : List ((Vec d → Vec d) × Set (Vec d)))
        (p : (Vec d → Vec d) × Set (Vec d)),
        tagged = pre ++ p :: suf →
        MapsTo (composeList (suf.map Prod.fst)) (Metric.closedBall (0 : Vec d) R_traj) p.2 := by
      have hstep_move : ∀ {w : Vec d → Vec d} (hwL : IsGloballyLipschitz w),
          (∀ z ∈ Metric.closedBall (0 : Vec d) R_mid, ‖w z‖ ≤ M_fg) →
          ∀ {R_c : ℝ}, 0 ≤ R_c → R_c + 2 ≤ R_mid →
          ∀ z ∈ Metric.closedBall (0 : Vec d) R_c,
            flowMap w hwL s z ∈ Metric.closedBall (0 : Vec d) (R_c + 1) := by
        intro w hwL hw_b R_c hRc hRc_mid z hz
        have hz_n : ‖z‖ ≤ R_c := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hstay := norm_flowMap_le_of_norm_bound_on_ball (R₀ := R_c) (R := R_mid) hwL
          (by positivity) hw_b hz_n (by rw [abs_of_nonneg hs_nn]; linarith)
        have hdisp : ‖flowMap w hwL s z - z‖ ≤ M_fg * s := by
          rw [flowMap_eq_add_integral w hwL z s, add_sub_cancel_left]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_).trans_eq
            (by rw [sub_zero, abs_of_nonneg hs_nn])
          rw [Set.uIoc_of_le hs_nn] at hu
          exact hw_b _ (hstay u (by rw [Set.uIcc_of_le hs_nn]; exact ⟨hu.1.le, hu.2⟩))
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖flowMap w hwL s z‖ ≤ ‖z‖ + ‖flowMap w hwL s z - z‖ := by
          simpa using norm_add_le z (flowMap w hwL s z - z)
        linarith
      have hfc_m : ∀ z ∈ Metric.closedBall (0 : Vec d) R_mid, ‖f_c z‖ ≤ M_fg :=
        fun z hz ↦ (hfc_b z hz).trans (by dsimp [M_fg]; linarith)
      have hgc_m : ∀ z ∈ Metric.closedBall (0 : Vec d) R_mid, ‖g_c z‖ ≤ M_fg :=
        fun z hz ↦ (hgc_b z hz).trans (by dsimp [M_fg]; linarith)
      have hnfc_m : ∀ z ∈ Metric.closedBall (0 : Vec d) R_mid, ‖(-f_c) z‖ ≤ M_fg :=
        fun z hz ↦ by simpa using hfc_m z hz
      have h_iter_ball : ∀ m ≤ n, ∀ y ∈ Metric.closedBall (0 : Vec d) R_traj,
          composeList (commStepList f_c g_c hfcLip hgcLip s m) y ∈
            Metric.closedBall (0 : Vec d) (R_cut + 1) := by
        intro m hm y hy
        rw [composeList_commStepList]
        have hm_le : (m : ℝ) * (τ_sub / (n : ℝ)) ≤ τ_sub := by
          rcases eq_or_lt_of_le hτsub_nn with h0 | hτp
          · rw [← h0]; simp
          · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
              (div_pos hτp hn_rpos).le).trans_eq (mul_div_cancel₀ τ_sub hn_rpos.ne')
        have hy_n : ‖y‖ ≤ R_traj := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have ht_nn : 0 ≤ (m : ℝ) * (τ_sub / (n : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (div_nonneg hτsub_nn hn_rpos.le)
        have hstay_ex := norm_flowMap_le_of_norm_bound_on_ball (R₀ := R_traj) (R := R_cut)
          hbrLip hMh hcut_b hy_n
          (by rw [abs_of_nonneg ht_nn]; nlinarith)
          ((m : ℝ) * (τ_sub / (n : ℝ))) Set.right_mem_uIcc
        have herr_m := (hcomm_app m hm y hy).trans (min_le_right _ _)
        rw [Metric.mem_closedBall, dist_zero_right] at hstay_ex ⊢
        have htri : ‖(commStep f_c g_c hfcLip hgcLip s)^[m] y‖ ≤
            ‖flowMap (cutoffVec R_cut h') hbrLip ((m : ℝ) * (τ_sub / (n : ℝ))) y‖ +
            ‖flowMap (cutoffVec R_cut h') hbrLip ((m : ℝ) * (τ_sub / (n : ℝ))) y -
              (commStep f_c g_c hfcLip hgcLip s)^[m] y‖ := by
          have h1 := norm_add_le
            (flowMap (cutoffVec R_cut h') hbrLip ((m : ℝ) * (τ_sub / (n : ℝ))) y)
            ((commStep f_c g_c hfcLip hgcLip s)^[m] y -
              flowMap (cutoffVec R_cut h') hbrLip ((m : ℝ) * (τ_sub / (n : ℝ))) y)
          rw [add_sub_cancel, norm_sub_rev] at h1
          exact h1
        linarith
      have hsuf_aux : ∀ m ≤ n, ∀ (pre₀ suf₀ : List (Vec d → Vec d)) (φ : Vec d → Vec d),
          commStepList f_c g_c hfcLip hgcLip s m = pre₀ ++ φ :: suf₀ →
          ∀ y ∈ Metric.closedBall (0 : Vec d) R_traj,
            composeList suf₀ y ∈ Metric.ball (0 : Vec d) R_mid := by
        intro m hm; induction m with
        | zero => intro pre₀ _ _ heq; cases pre₀ <;> simp [commStepList] at heq
        | succ m ihm =>
          intro pre₀ suf₀ φ heq y hy
          have hrc0 : 0 ≤ R_cut + 1 := by linarith [hRcut_eq, hRtraj_eq]
          have hy_m := h_iter_ball m (Nat.le_of_succ_le hm) y hy
          have hy_1 := hstep_move hfcLip hfc_m hrc0 (by dsimp [R_mid]; linarith) _ hy_m
          have hy_2 := hstep_move hgcLip hgc_m (by linarith) (by dsimp [R_mid]; linarith) _ hy_1
          have hy_3 := hstep_move (isGloballyLipschitz_neg hfcLip) hnfc_m
            (by linarith) (by dsimp [R_mid]; linarith) _ hy_2
          have h_in_ball : ∀ {z : Vec d} {R_c : ℝ},
              z ∈ Metric.closedBall (0 : Vec d) R_c → R_c < R_mid →
              z ∈ Metric.ball (0 : Vec d) R_mid := by
            intro z R_c hz hlt
            rw [Metric.mem_closedBall, dist_zero_right] at hz
            rw [Metric.mem_ball, dist_zero_right]; linarith
          rcases pre₀ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, pre₄⟩⟩⟩⟩
          · simp only [commStepList, List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨_, rfl⟩; simp only [composeList_cons]
            exact h_in_ball hy_3 (by dsimp [R_mid]; linarith)
          · simp only [commStepList, List.cons_append, List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨_, _, rfl⟩; simp only [composeList_cons]
            exact h_in_ball hy_2 (by dsimp [R_mid]; linarith)
          · simp only [commStepList, List.cons_append, List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨_, _, _, rfl⟩; simp only [composeList_cons]
            exact h_in_ball hy_1 (by dsimp [R_mid]; linarith)
          · simp only [commStepList, List.cons_append, List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨_, _, _, _, rfl⟩; exact h_in_ball hy_m (by dsimp [R_mid]; linarith)
          · simp only [commStepList, List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨_, _, _, _, htail⟩
            exact ihm (Nat.le_of_succ_le hm) pre₄ suf₀ φ htail y hy
      intro pre suf p hsplit y hy
      have hmap_eq := congr_arg (List.map Prod.fst) hsplit
      simp only [tagged, List.map_map, Function.comp_def, List.map_id', List.map_append,
        List.map_cons] at hmap_eq
      have hp_mem : p ∈ tagged := by rw [hsplit]; simp
      rw [List.mem_map] at hp_mem; obtain ⟨φ, _, rfl⟩ := hp_mem
      exact hsuf_aux n le_rfl (pre.map Prod.fst) (suf.map Prod.fst) φ hmap_eq y hy
    obtain ⟨approx, _, hmem_app, herr_comp⟩ := composition_approximation
      (flowHypothesisSpace F) tagged (fun p hp ↦ by
        rw [List.mem_map] at hp; obtain ⟨φ, hφ, rfl⟩ := hp
        obtain ⟨hc, ha⟩ := hstep_app φ hφ; exact ⟨Metric.isOpen_ball, hc.continuousOn, ha⟩)
      (Metric.closedBall (0 : Vec d) R_traj)
      (isCompact_closedBall (0 : Vec d) R_traj) hmaps (δ / 2) (half_pos hδ)
    refine ⟨composeList approx, composeList_mem_flowHypothesisSpace approx hmem_app,
      fun y hy ↦ ?_⟩
    have hmap_fst : tagged.map Prod.fst = steps := by simp [tagged, Function.comp_def]
    have herr_y := herr_comp y hy
    rw [hmap_fst] at herr_y; dsimp only [steps] at herr_y
    rw [composeList_commStepList] at herr_y
    have h1 := (hcomm_app n le_rfl y hy).trans (min_le_left _ _)
    have h_mul_n : (n : ℝ) * (τ_sub / (n : ℝ)) = τ_sub := by
      rcases eq_or_lt_of_le hτsub_nn with h0 | hτp
      · rw [← h0]; simp
      · exact mul_div_cancel₀ τ_sub hn_rpos.ne'
    rw [h_mul_n] at h1
    change ‖flowMap (cutoffVec R_cut h') hbrLip τ_sub y - composeList approx y‖ ≤ δ
    rw [← sub_add_sub_cancel (flowMap (cutoffVec R_cut h') hbrLip τ_sub y)
      ((commStep f_c g_c hfcLip hgcLip s)^[n] y) (composeList approx y)]
    exact (norm_add_le _ _).trans ((add_le_add h1 herr_y).trans_eq (add_halves δ))
  let Φ_step := flowMap (cutoffVec R_cut h') hbrLip τ_sub
  let bigSteps := List.replicate N_sub Φ_step
  have hrep_split : ∀ (m : ℕ) (pre suf : List (Vec d → Vec d)) (φ : Vec d → Vec d),
      List.replicate m Φ_step = pre ++ φ :: suf →
      ∃ k < m, suf = List.replicate k Φ_step := by
    intro m; induction m with
    | zero => intro pre _ _ h; cases pre <;> simp at h
    | succ m ihm =>
      intro pre suf φ h
      cases pre with
      | nil =>
        simp only [List.replicate_succ, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨m, Nat.lt_succ_self m, rfl⟩
      | cons p₀ pre' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
        rcases h with ⟨_, htl⟩
        obtain ⟨k, hk, rfl⟩ := ihm pre' suf φ htl
        exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
  have hcomp_rep : ∀ (k : ℕ) (x : Vec d),
      composeList (List.replicate k Φ_step) x = (Φ_step)^[k] x := by
    intro k x; induction k with
    | zero => simp [composeList_nil]
    | succ k ih => rw [List.replicate_succ, composeList_cons, ih, Function.iterate_succ_apply']
  have hiter_sub : ∀ (k : ℕ) (x : Vec d),
      (Φ_step)^[k] x = flowMap (cutoffVec R_cut h') hbrLip ((k : ℝ) * τ_sub) x := by
    intro k x; induction k with
    | zero => simp [Φ_step, flowMap_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [Φ_step]
      rw [flowMap_add]
      congr 1; simp only [Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨Φ_final, hΦ_mem, hΦ_err⟩ := approx_composeList_on_ball bigSteps R_traj
    (fun φ hφ ↦ by
      rw [List.mem_replicate] at hφ; obtain ⟨_, rfl⟩ := hφ
      obtain ⟨Kb, hKb⟩ := isGloballyLipschitz_iff.mp hbrLip
      refine ⟨(lipschitzWith_flowMap hbrLip hKb τ_sub).continuous,
        fun K' _ hK'sub δ hδ ↦ ?_⟩
      obtain ⟨ψ, hψF, hψ⟩ := hsub_approx δ hδ
      exact ⟨ψ, hψF, fun y hy ↦ hψ y (Metric.ball_subset_closedBall (hK'sub hy))⟩)
    (isCompact_closedBall (0 : Vec d) R_in)
    (fun pre suf φ hsplit x hx ↦ by
      obtain ⟨k, hk_lt, rfl⟩ := hrep_split N_sub pre suf φ hsplit
      rw [hcomp_rep, hiter_sub]
      have hx_n : ‖x‖ ≤ R_in := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hkt_nn : 0 ≤ (k : ℝ) * τ_sub := mul_nonneg (Nat.cast_nonneg k) hτsub_nn
      have hkt_le : (k : ℝ) * τ_sub ≤ τ_max :=
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) hτsub_nn).trans_eq
          hNsub_τsub).trans hτ_le
      have hstay_k := norm_flowMap_le_of_norm_bound_on_ball (R₀ := R_in) (R := R_in + 2)
        hbrLip hMh
        (fun y hy ↦ hcut_b y (Metric.closedBall_subset_closedBall (by linarith) hy))
        hx_n (by rw [abs_of_nonneg hkt_nn]; nlinarith) ((k : ℝ) * τ_sub) Set.right_mem_uIcc
      rw [Metric.mem_closedBall, dist_zero_right] at hstay_k
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    hε
  refine ⟨Φ_final, hΦ_mem, fun x hx ↦ ?_⟩
  have hcomp_eq : composeList bigSteps x = flowMap (cutoffVec R_cut h') hbrLip τ₁ x := by
    dsimp only [bigSteps]
    rw [hcomp_rep, hiter_sub, hNsub_τsub]
  have herr_x := hΦ_err x hx
  rwa [hcomp_eq] at herr_x

/-- Every vector field in the Lie bracket closure of a smooth, globally Lipschitz, symmetric
control family satisfies `ApproxCutoffFlowable`. -/
theorem approx_flowMap_cutoff_of_lieBracketClosure {d : ℕ} {F : ControlFamily d}
    (hFSmooth : F.IsSmooth) (hFLip : F.IsLipschitz) (hFSymm : F.IsSymmetric)
    {h : Vec d → Vec d} (hh : LieBracketClosure F h) :
    ApproxCutoffFlowable F hFSmooth h hh := by
  have hFSmooth' : ∀ f ∈ F, ContDiff ℝ ∞ f := ControlFamily.isSmooth_iff.mp hFSmooth
  have hFLip' : ∀ f ∈ F, IsGloballyLipschitz f := ControlFamily.isLipschitz_iff.mp hFLip
  have hFSymm' : ∀ f ∈ F, -f ∈ F := ControlFamily.isSymmetric_iff.mp hFSymm
  induction hh with
  | @mem f hfF =>
    intro R_in hRin
    obtain ⟨M_f, _, _, hMf, _, _, hf_b, _, _⟩ :=
      exists_c2_bounds_on_ball ((hFSmooth' f hfF).of_le (by simp)) hRin
    have hfLip := hFLip' f hfF
    obtain ⟨Kf, hKf⟩ := isGloballyLipschitz_iff.mp hfLip
    let R_cut := R_in + M_f * 1 * Real.exp ((Kf : ℝ) * 1) + 2
    have hexp_nn : 0 ≤ M_f * 1 * Real.exp ((Kf : ℝ) * 1) := by positivity
    have hRcut_ge : R_in ≤ R_cut := by dsimp [R_cut]; linarith
    refine ⟨R_cut, 1, by positivity, hRcut_ge, zero_lt_one, fun {t ε} ht hε ↦ ?_⟩
    have hstay : ∀ x ∈ Metric.closedBall (0 : Vec d) R_in, ∀ s ∈ Set.uIcc 0 t,
        flowMap f hfLip s x ∈ Metric.closedBall (0 : Vec d) R_cut := by
      intro x hx s hs
      have hx_n : ‖x‖ ≤ R_in := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hsub_x : ‖flowMap f hfLip s x - x‖ ≤
          M_f * 1 * Real.exp ((Kf : ℝ) * 1) := by
        have h_nonneg : ∀ (g : Vec d → Vec d) (hg : IsGloballyLipschitz g),
            LipschitzWith Kf g → ‖g x‖ ≤ M_f → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
              ‖flowMap g hg r x - x‖ ≤ M_f * 1 * Real.exp ((Kf : ℝ) * 1) := by
          intro g hg hKg hgx r hr0 hr1
          have hcont : ContinuousOn (fun u ↦ flowMap g hg u x - x) (Set.Icc 0 r) :=
            ((continuous_iff_continuousAt.mpr fun u ↦
              (hasDerivAt_flowMap g hg x u).continuousAt).sub continuous_const).continuousOn
          have hderiv : ∀ u ∈ Set.Ico 0 r,
              HasDerivWithinAt (fun v ↦ flowMap g hg v x - x) (g (flowMap g hg u x))
                (Set.Ici u) u :=
            fun u _ ↦ ((hasDerivAt_flowMap g hg x u).sub_const x).hasDerivWithinAt
          have hbound : ∀ u ∈ Set.Ico 0 r,
              ‖g (flowMap g hg u x)‖ ≤ (Kf : ℝ) * ‖flowMap g hg u x - x‖ + M_f := by
            intro u _
            have h1 := hKg.dist_le_mul (flowMap g hg u x) x
            rw [dist_eq_norm, dist_eq_norm] at h1
            rw [← sub_add_cancel (g (flowMap g hg u x)) (g x)]
            exact (norm_add_le _ _).trans (add_le_add h1 hgx)
          have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv
            (by simp : ‖flowMap g hg 0 x - x‖ ≤ 0) hbound r ⟨hr0, le_refl r⟩
          rw [sub_zero] at hgr
          exact (hgr.trans
            (gronwallBound_zero_le_mul_exp (L := (Kf : ℝ)) (V := M_f) (t := r)
              (NNReal.coe_nonneg Kf) hMf)).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hr1 hMf)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr1 (NNReal.coe_nonneg Kf)))
              (Real.exp_pos _).le (mul_nonneg hMf zero_le_one))
        rcases Set.mem_uIcc.mp hs with ⟨hs0, hst⟩ | ⟨hst, hs0⟩
        · exact h_nonneg f hfLip hKf (hf_b x hx) s hs0 (hst.trans ((le_abs_self t).trans ht))
        · rw [show s = -(-s) by ring, ← flowMap_neg_field]
          exact h_nonneg (-f) (isGloballyLipschitz_neg hfLip) hKf.neg
            (by simpa using hf_b x hx) (-s) (neg_nonneg.mpr hs0)
            ((neg_le_neg hst).trans ((neg_le_abs t).trans ht))
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖flowMap f hfLip s x‖ ≤ ‖x‖ + ‖flowMap f hfLip s x - x‖ := by
        simpa using norm_add_le x (flowMap f hfLip s x - x)
      linarith
    have heq_flow : ∀ x ∈ Metric.closedBall (0 : Vec d) R_in,
        flowMap (cutoffVec R_cut f)
          (isGloballyLipschitz_cutoffVec R_cut (hFSmooth' f hfF)) t x = flowMap f hfLip t x :=
      fun x hx ↦ flowMap_eq_of_eqOn_closedBall hfLip
        (isGloballyLipschitz_cutoffVec R_cut (hFSmooth' f hfF))
        (fun y hy ↦ (cutoffVec_eq_on_closedBall R_cut f hy).symm) (hstay x hx)
    rcases le_total 0 t with ht0 | ht0
    · refine ⟨flowMap f hfLip t, flowMap_mem_flowHypothesisSpace hfF hfLip ht0, fun x hx ↦ ?_⟩
      rw [heq_flow x hx, sub_self, norm_zero]; exact hε.le
    · let hnfLip := hFLip' (-f) (hFSymm' f hfF)
      refine ⟨flowMap (-f) hnfLip (-t),
        flowMap_mem_flowHypothesisSpace (hFSymm' f hfF) hnfLip (neg_nonneg.mpr ht0), fun x hx ↦ ?_⟩
      rw [heq_flow x hx, show t = -(-t) by ring, ← flowMap_neg_field, neg_neg, sub_self, norm_zero]
      exact hε.le
  | @bracket f g hf hg ihf ihg =>
    intro R_in hRin
    let R_traj := R_in + 3
    let R_cut := R_traj + 2
    let h := vecLieBracket f g
    have hhS : ContDiff ℝ ∞ h :=
      contDiff_vecLieBracket (hf.contDiff hFSmooth) (hg.contDiff hFSmooth)
    obtain ⟨M_h, _, _, hMh, _, _, hh_b, _, _⟩ :=
      exists_c2_bounds_on_ball (hhS.of_le (by simp)) (by positivity : 0 ≤ R_cut)
    let τ_max := 1 / (M_h + 1)
    have hτmax_pos : 0 < τ_max := by positivity
    have hMhτ : M_h * τ_max ≤ 1 := by
      dsimp only [τ_max]
      rw [mul_div_assoc', mul_one, div_le_one (by positivity)]
      linarith
    refine ⟨R_cut, τ_max, by positivity, by dsimp [R_cut, R_traj]; linarith, hτmax_pos,
      fun {t ε} ht hε ↦ ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · exact approx_cutoff_bracket_nonneg hFSmooth hRin hτmax_pos hMh rfl rfl hMhτ ht0
        (by rwa [abs_of_nonneg ht0] at ht) hε hf hg ihf ihg hh_b
    · have hneg_eq : vecLieBracket (-f) g = -vecLieBracket f g := vecLieBracket_neg_left f g
      have hneg_b : ∀ y ∈ Metric.closedBall (0 : Vec d) R_cut, ‖vecLieBracket (-f) g y‖ ≤ M_h := by
        intro y hy; rw [hneg_eq, Pi.neg_apply, norm_neg]; exact hh_b y hy
      obtain ⟨Φ, hΦF, hΦ⟩ := approx_cutoff_bracket_nonneg hFSmooth hRin hτmax_pos hMh rfl rfl hMhτ
        (neg_nonneg.mpr ht0) (by rwa [abs_of_nonpos ht0] at ht) hε (hf.neg hFSymm) hg
        (ihf.neg (hf.neg hFSymm)) ihg hneg_b
      refine ⟨Φ, hΦF, fun x hx ↦ ?_⟩
      have hfl_eq : flowMap (cutoffVec R_cut (vecLieBracket (-f) g))
          (isGloballyLipschitz_cutoffVec R_cut
            (contDiff_vecLieBracket ((hf.neg hFSymm).contDiff hFSmooth) (hg.contDiff hFSmooth)))
          (-t) x =
          flowMap (cutoffVec R_cut (vecLieBracket f g))
            (isGloballyLipschitz_cutoffVec R_cut
              (contDiff_vecLieBracket (hf.contDiff hFSmooth) (hg.contDiff hFSmooth))) t x := by
        have h1 : flowMap (cutoffVec R_cut (vecLieBracket (-f) g))
            (isGloballyLipschitz_cutoffVec R_cut
              (contDiff_vecLieBracket ((hf.neg hFSymm).contDiff hFSmooth) (hg.contDiff hFSmooth)))
            (-t) x =
            flowMap (-cutoffVec R_cut (vecLieBracket f g))
              (isGloballyLipschitz_neg (isGloballyLipschitz_cutoffVec R_cut
                (contDiff_vecLieBracket
                  (hf.contDiff hFSmooth) (hg.contDiff hFSmooth)))) (-t) x := by
          congr 1; rw [hneg_eq, cutoffVec_neg]
        rw [h1, flowMap_neg_field, neg_neg]
      rw [← hfl_eq]; exact hΦ x hx

end Papers.arxiv_2312_12903
