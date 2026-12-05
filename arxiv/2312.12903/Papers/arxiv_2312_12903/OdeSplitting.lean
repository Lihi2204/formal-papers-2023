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

public import Papers.arxiv_2312_12903.Defs

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# ODE Flow Error Estimation, Splitting Convergence, and Lie–Trotter Product Formula

Formalization of Section 3.2 (`\label{sec:proof}`, error estimation and splitting methods),
Section 3.3, and the Appendix proofs of Lemmas 4–6 in
Yifei Duan and Yongqiang Cai, *A Minimal Control Family of Dynamical Systems for Universal
Approximation* (`arXiv:2312.12903v1`):

* `domainEnlargement`, `isCompact_domainEnlargement`, `ode_error_estimation`: uniform closeness of
  autonomous ODE flow maps $\phi_{f_1}^t$ and $\phi_{f_2}^t$ on a compact set $\Omega$ over
  $t \in [0, \tau]$ from uniform vector-field closeness on the enlarged compact neighborhood
  $\Omega_\tau$ (`root.tex`, Lemma 4).
* `PiecewiseConstVectorField`, `PiecewiseConstVectorField.exactSol`, `splitStep`, `splitIterate`,
  `splitting_method_convergence`: convergence of the sequential forward-Euler operator splitting
  scheme for piecewise-constant-in-time Lipschitz vector fields (`root.tex`, Eqs. (20)–(21) and
  Lemma 5).
* `flow_sum_approx`: Lie–Trotter product approximation of the flow map
  $\phi_{\sum_{i=1}^m a_i f_i}^\tau$ ($a_i \ge 0$, $\tau \ge 0$) in the closure of
  $\mathcal{H}(\mathcal{F})$ (`root.tex`, Lemma 6).

## Main declarations

* `domainEnlargement`, `isCompact_domainEnlargement`: compact neighborhood enlargement
  $\Omega_\tau$.
* `ode_error_estimation`: Lemma 4.
* `PiecewiseConstVectorField`, `PiecewiseConstVectorField.exactSol`, `splitStep`, `splitIterate`,
  `splitting_method_convergence`: Lemma 5.
* `flow_sum_approx`: Lemma 6.

## Source correspondence

* `root.tex` (`arXiv:2312.12903v1`):
  - Lemma 4 (`root.tex:546-558` and `root.tex:976-1020`):
    `domainEnlargement`, `isCompact_domainEnlargement`, `ode_error_estimation`.
  - Eqs. (20)–(21) and Lemma 5 (`root.tex:563-583`, `root.tex:1022-1058`):
    `PiecewiseConstVectorField`, `PiecewiseConstVectorField.exactSol`,
    `splitStep`, `splitIterate`, `splitting_method_convergence`.
  - Lemma 6 (`root.tex:592-624`): `flow_sum_approx`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2312_12903

/-! ### Auxiliary Grönwall, flow, and list-composition lemmas -/

private lemma continuous_flowMap_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) (hf : IsGloballyLipschitz f) (x : E) :
    Continuous (fun t ↦ flowMap f hf t x) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_flowMap f hf x t).continuousAt

private lemma gronwallBound_zero_le_mul_exp {L V t : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V) :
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

private lemma gronwallBound_add_time {δ K ε t₁ t₂ : ℝ} :
    gronwallBound (gronwallBound δ K ε t₁) K ε t₂ = gronwallBound δ K ε (t₁ + t₂) := by
  by_cases hK : K = 0
  · subst hK; simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hK]
    rw [show (δ * Real.exp (K * t₁) + ε / K * (Real.exp (K * t₁) - 1)) * Real.exp (K * t₂) +
        ε / K * (Real.exp (K * t₂) - 1) =
        δ * (Real.exp (K * t₁) * Real.exp (K * t₂)) +
          ε / K * (Real.exp (K * t₁) * Real.exp (K * t₂) - 1) by ring,
      ← Real.exp_add, ← mul_add]

private lemma norm_flowMap_sub_self_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L : ℝ} (hL : 0 ≤ L) (hf : LipschitzWith L.toNNReal f)
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖flowMap f (isGloballyLipschitz_iff.mpr ⟨_, hf⟩) t x - x‖ ≤
      ‖f x‖ * t * Real.exp (L * t) := by
  let hfLip : IsGloballyLipschitz f := isGloballyLipschitz_iff.mpr ⟨_, hf⟩
  have hcont : ContinuousOn (fun s ↦ flowMap f hfLip s x - x) (Set.Icc 0 t) :=
    ((continuous_flowMap_time f hfLip x).sub continuous_const).continuousOn
  have hderiv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun r ↦ flowMap f hfLip r x - x) (f (flowMap f hfLip s x))
        (Set.Ici s) s :=
    fun s _ ↦ ((hasDerivAt_flowMap f hfLip x s).sub_const x).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ico 0 t,
      ‖f (flowMap f hfLip s x)‖ ≤ L * ‖flowMap f hfLip s x - x‖ + ‖f x‖ := by
    intro s _
    have h1 := hf.dist_le_mul (flowMap f hfLip s x) x
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL] at h1
    rw [← sub_add_cancel (f (flowMap f hfLip s x)) (f x)]
    exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  have h0 : ‖flowMap f hfLip 0 x - x‖ ≤ 0 := by simp
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv h0 hbound t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgr
  exact hgr.trans (gronwallBound_zero_le_mul_exp hL (norm_nonneg _))

private lemma flowMap_smul_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : IsGloballyLipschitz f) {c : ℝ}
    (hcf : IsGloballyLipschitz (fun x ↦ c • f x)) (t : ℝ) (x : E) :
    flowMap (fun y ↦ c • f y) hcf t x = flowMap f hf (c * t) x := by
  let γ : ℝ → E := fun s ↦ flowMap f hf (c * s) x
  have hγ : ∀ s : ℝ, HasDerivAt γ (c • f (γ s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c s := by simpa using (hasDerivAt_id s).const_mul c
    simpa [γ, Function.comp_def] using HasDerivAt.scomp s (hasDerivAt_flowMap f hf x (c * s)) hlin
  simpa [γ] using (eq_flowMap_of_hasDerivAt hcf hγ t).symm

private lemma flowMap_zero_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h0 : IsGloballyLipschitz (fun _ : E ↦ (0 : E))) (t : ℝ) (x : E) :
    flowMap (fun _ : E ↦ (0 : E)) h0 t x = x := by
  simpa using (eq_flowMap_of_hasDerivAt h0
    (γ := fun _ : ℝ ↦ x) (fun s ↦ hasDerivAt_const s x) t).symm

/-- A finite sum of globally Lipschitz vector fields on $\mathbb{R}^d$ is globally Lipschitz. -/
theorem isGloballyLipschitz_sum_fin {d m : ℕ} (f : Fin m → Vec d → Vec d)
    (hf : ∀ i : Fin m, IsGloballyLipschitz (f i)) :
    IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, f i x) := by
  choose K hK using fun i ↦ isGloballyLipschitz_iff.mp (hf i)
  refine isGloballyLipschitz_iff.mpr ⟨∑ i : Fin m, K i, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    simpa [dist_eq_norm] using (hK i).dist_le_mul x y)

/-- A finite linear combination of vector fields in a Lipschitz control family is globally
Lipschitz. -/
theorem isGloballyLipschitz_sum_smul {d : ℕ} {F : ControlFamily d} (hFLip : F.IsLipschitz)
    {m : ℕ} {f : Fin m → Vec d → Vec d} (hfF : ∀ i : Fin m, f i ∈ F) (a : Fin m → ℝ) :
    IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, a i • f i x) := by
  have hFLip' : ∀ g ∈ F, IsGloballyLipschitz g := ControlFamily.isLipschitz_iff.mp hFLip
  refine isGloballyLipschitz_sum_fin (fun i x ↦ a i • f i x) fun i ↦ ?_
  obtain ⟨K, hK⟩ := isGloballyLipschitz_iff.mp (hFLip' (f i) (hfF i))
  refine isGloballyLipschitz_iff.mpr ⟨|a i|.toNNReal * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, NNReal.coe_mul,
    Real.coe_toNNReal _ (abs_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hK.dist_le_mul x y) (abs_nonneg _)

private lemma composeList_append {α : Type*} (l₁ l₂ : List (α → α)) (x : α) :
    composeList (l₁ ++ l₂) x = composeList l₁ (composeList l₂ x) := by
  induction l₁ with
  | nil => simp [composeList_nil]
  | cons f tl ih => simp [composeList_cons, ih]

private lemma composeList_reverse_map {α β : Type*} (l : List α) (h : α → β → β) (x : β) :
    composeList (l.reverse.map h) x = l.foldl (fun y i ↦ h i y) x := by
  induction l generalizing x with
  | nil => simp [composeList_nil]
  | cons a tl ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      composeList_append, composeList_cons, composeList_nil, List.foldl_cons]
    exact ih (h a x)

private lemma composeList_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    (hs : List (Vec d → Vec d)) (hmem : ∀ g ∈ hs, g ∈ flowHypothesisSpace F) :
    composeList hs ∈ flowHypothesisSpace F := by
  induction hs with
  | nil =>
    rw [show composeList ([] : List (Vec d → Vec d)) = id from funext composeList_nil]
    exact id_mem_flowHypothesisSpace F
  | cons g tl ih =>
    rw [show composeList (g :: tl) = g ∘ composeList tl from funext (composeList_cons g tl)]
    exact comp_mem_flowHypothesisSpace (hmem g List.mem_cons_self)
      (ih fun h hh ↦ hmem h (List.mem_cons_of_mem g hh))

private lemma iterate_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    {Φ : Vec d → Vec d} (hΦ : Φ ∈ flowHypothesisSpace F) (n : ℕ) :
    Φ^[n] ∈ flowHypothesisSpace F := by
  induction n with
  | zero => exact id_mem_flowHypothesisSpace F
  | succ n ih => rw [Function.iterate_succ']; exact comp_mem_flowHypothesisSpace hΦ ih

private lemma discrete_gronwall_le {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {e b : ℕ → ℝ}
    (he0 : 0 ≤ e 0) (hb : ∀ k < n, 0 ≤ b k) (hstep : ∀ k < n, e (k + 1) ≤ (1 + A) * e k + b k) :
    e n ≤ Real.exp ((n : ℝ) * A) * (e 0 + ∑ k ∈ Finset.range n, b k) := by
  have h1A_nonneg : 0 ≤ 1 + A := by linarith
  have h1A_le_exp : 1 + A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have hrec : ∀ k ≤ n, e k ≤ (1 + A) ^ k * (e 0 + ∑ j ∈ Finset.range k, b j) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < n := hk
      rw [Finset.sum_range_succ]
      have h1 : (1 + A) * e k ≤ (1 + A) ^ (k + 1) * (e 0 + ∑ j ∈ Finset.range k, b j) :=
        (mul_le_mul_of_nonneg_left (ih hk_lt.le) h1A_nonneg).trans_eq (by ring)
      have h2 : b k ≤ (1 + A) ^ (k + 1) * b k :=
        le_mul_of_one_le_left (hb k hk_lt) (one_le_pow₀ (by linarith))
      exact (hstep k hk_lt).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hsum_nonneg : 0 ≤ e 0 + ∑ k ∈ Finset.range n, b k :=
    add_nonneg he0 (Finset.sum_nonneg fun k hk ↦ hb k (Finset.mem_range.mp hk))
  have hpow : (1 + A) ^ n ≤ Real.exp ((n : ℝ) * A) :=
    (pow_le_pow_left₀ h1A_nonneg h1A_le_exp n).trans_eq (Real.exp_nat_mul A n).symm
  exact (hrec n le_rfl).trans (mul_le_mul_of_nonneg_right hpow hsum_nonneg)

/-! ### Lemma 4: ODE error estimation on enlarged compact domains -/

/-- Compact neighborhood enlargement
$\Omega_\tau = \{ x + (V + 1)\tau e^{L\tau} u \mid x \in \Omega, \|u\| \le 1 \}$ with
$V = \sup_{y \in \Omega} \|f_1(y)\|$ (`root.tex`, Lemma 4). -/
noncomputable def domainEnlargement {d : ℕ} (Ω : Set (Vec d)) (f₁ : Vec d → Vec d)
    (L τ : ℝ) : Set (Vec d) :=
  { z | ∃ x ∈ Ω, ∃ u : Vec d, ‖u‖ ≤ 1 ∧
    z = x + ((sSup ((fun y ↦ ‖f₁ y‖) '' Ω) + 1) * τ * Real.exp (L * τ)) • u }

theorem domainEnlargement_def {d : ℕ} (Ω : Set (Vec d)) (f₁ : Vec d → Vec d) (L τ : ℝ) :
    domainEnlargement Ω f₁ L τ = { z | ∃ x ∈ Ω, ∃ u : Vec d, ‖u‖ ≤ 1 ∧
      z = x + ((sSup ((fun y ↦ ‖f₁ y‖) '' Ω) + 1) * τ * Real.exp (L * τ)) • u } := by rfl

@[simp]
theorem mem_domainEnlargement_iff {d : ℕ} {Ω : Set (Vec d)} {f₁ : Vec d → Vec d} {L τ : ℝ}
    {z : Vec d} : z ∈ domainEnlargement Ω f₁ L τ ↔
      ∃ x ∈ Ω, ∃ u : Vec d, ‖u‖ ≤ 1 ∧
        z = x + ((sSup ((fun y ↦ ‖f₁ y‖) '' Ω) + 1) * τ * Real.exp (L * τ)) • u := by rfl

/-- The enlarged neighborhood $\Omega_\tau$ is compact whenever $\Omega$ is compact. -/
theorem isCompact_domainEnlargement {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsCompact Ω)
    (f₁ : Vec d → Vec d) (L τ : ℝ) :
    IsCompact (domainEnlargement Ω f₁ L τ) := by
  let R := (sSup ((fun y ↦ ‖f₁ y‖) '' Ω) + 1) * τ * Real.exp (L * τ)
  have heq : domainEnlargement Ω f₁ L τ =
      (fun p : Vec d × Vec d ↦ p.1 + R • p.2) '' (Ω ×ˢ Metric.closedBall (0 : Vec d) 1) := by
    ext z; simp only [mem_domainEnlargement_iff, mem_image, mem_prod, Metric.mem_closedBall,
      dist_zero_right]
    exact ⟨fun ⟨x, hx, u, hu, h⟩ ↦ ⟨(x, u), ⟨hx, hu⟩, h.symm⟩,
      fun ⟨⟨x, u⟩, ⟨hx, hu⟩, h⟩ ↦ ⟨x, hx, u, hu, h.symm⟩⟩
  rw [heq]
  exact (hΩ.prod (isCompact_closedBall 0 1)).image
    (continuous_fst.add (continuous_snd.const_smul R))

private lemma mem_domainEnlargement_of_norm_sub_le {d : ℕ} {Ω : Set (Vec d)} {f₁ : Vec d → Vec d}
    {L τ : ℝ} (hR : 0 < (sSup ((fun y ↦ ‖f₁ y‖) '' Ω) + 1) * τ * Real.exp (L * τ))
    {x y : Vec d} (hx : x ∈ Ω)
    (hy : ‖y - x‖ ≤ (sSup ((fun z ↦ ‖f₁ z‖) '' Ω) + 1) * τ * Real.exp (L * τ)) :
    y ∈ domainEnlargement Ω f₁ L τ := by
  set R := (sSup ((fun z ↦ ‖f₁ z‖) '' Ω) + 1) * τ * Real.exp (L * τ)
  refine ⟨x, hx, R⁻¹ • (y - x), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  · rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]

/-- Uniform closeness of autonomous ODE flow maps on a compact set $\Omega$ over $t \in [0, \tau]$
when their vector fields are uniformly close on the enlarged domain $\Omega_\tau$
(`root.tex`, Lemma 4). -/
theorem ode_error_estimation {d : ℕ} {f₁ : Vec d → Vec d} {L τ ε : ℝ}
    (hL : 0 ≤ L) (hf₁ : LipschitzWith L.toNNReal f₁)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (f₂ : Vec d → Vec d) (hf₂ : IsGloballyLipschitz f₂),
        (∀ y ∈ domainEnlargement Ω f₁ L τ, ‖f₁ y - f₂ y‖ < δ) →
        ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) τ,
          ‖flowMap f₁ (isGloballyLipschitz_iff.mpr ⟨_, hf₁⟩) t x - flowMap f₂ hf₂ t x‖ ≤ ε := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, fun _ _ _ _ hx ↦ hx.elim⟩
  have himg_comp : IsCompact ((fun y ↦ ‖f₁ y‖) '' Ω) := hΩ.image hf₁.continuous.norm
  set V := sSup ((fun y ↦ ‖f₁ y‖) '' Ω)
  have hV_bound : ∀ y ∈ Ω, ‖f₁ y‖ ≤ V := fun y hy ↦
    le_csSup himg_comp.bddAbove (mem_image_of_mem _ hy)
  obtain ⟨x₀, hx₀⟩ := hΩne
  have hV_nonneg : 0 ≤ V := (norm_nonneg (f₁ x₀)).trans (hV_bound x₀ hx₀)
  set R := (V + 1) * τ * Real.exp (L * τ)
  have hR_pos : 0 < R := by positivity
  have htexp_pos : 0 < τ * Real.exp (L * τ) := by positivity
  let δ := min (1 / 2 : ℝ) (ε / (τ * Real.exp (L * τ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε htexp_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (τ * Real.exp (L * τ)) := min_le_right _ _
  refine ⟨δ, ⟨hδ_pos, hδ_le_half.trans (by norm_num)⟩, fun f₂ hf₂ hclose x hx t ht ↦ ?_⟩
  let hf₁Lip : IsGloballyLipschitz f₁ := isGloballyLipschitz_iff.mpr ⟨_, hf₁⟩
  let φ₁ : ℝ → Vec d := fun s ↦ flowMap f₁ hf₁Lip s x
  let φ₂ : ℝ → Vec d := fun s ↦ flowMap f₂ hf₂ s x
  let e : ℝ → Vec d := fun s ↦ φ₁ s - φ₂ s
  have hφ₁_bound : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖φ₁ s - x‖ ≤ V * τ * Real.exp (L * τ) := fun s hs ↦
    (norm_flowMap_sub_self_le hL hf₁ x hs.1).trans (mul_le_mul
      (mul_le_mul (hV_bound x hx) hs.2 hs.1 hV_nonneg)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL))
      (Real.exp_pos _).le (mul_nonneg hV_nonneg hτ.le))
  have he_gronwall : ∀ r ∈ Set.Icc (0 : ℝ) τ,
      (∀ s ∈ Set.Ico (0 : ℝ) r, φ₂ s ∈ domainEnlargement Ω f₁ L τ) →
      ∀ s ∈ Set.Icc (0 : ℝ) r, ‖e s‖ ≤ δ * τ * Real.exp (L * τ) := by
    intro r hr hstay s hs
    have hcont_e : ContinuousOn e (Set.Icc 0 r) :=
      ((continuous_flowMap_time f₁ hf₁Lip x).sub (continuous_flowMap_time f₂ hf₂ x)).continuousOn
    have hderiv_e : ∀ u ∈ Set.Ico (0 : ℝ) r,
        HasDerivWithinAt e (f₁ (φ₁ u) - f₂ (φ₂ u)) (Set.Ici u) u :=
      fun u _ ↦ ((hasDerivAt_flowMap f₁ hf₁Lip x u).sub
        (hasDerivAt_flowMap f₂ hf₂ x u)).hasDerivWithinAt
    have hbound_e : ∀ u ∈ Set.Ico (0 : ℝ) r, ‖f₁ (φ₁ u) - f₂ (φ₂ u)‖ ≤ L * ‖e u‖ + δ := by
      intro u hu
      have h1 := hf₁.dist_le_mul (φ₁ u) (φ₂ u)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL] at h1
      rw [← sub_add_sub_cancel (f₁ (φ₁ u)) (f₁ (φ₂ u)) (f₂ (φ₂ u))]
      exact (norm_add_le _ _).trans (add_le_add h1 (hclose (φ₂ u) (hstay u hu)).le)
    have he0 : ‖e 0‖ ≤ 0 := by simp [e, φ₁, φ₂]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont_e hderiv_e he0 hbound_e s hs
    rw [sub_zero] at hgr
    exact (hgr.trans (gronwallBound_zero_le_mul_exp hL hδ_pos.le)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hs.2.trans hr.2) hδ_pos.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hr.2) hL))
      (Real.exp_pos _).le (mul_nonneg hδ_pos.le hτ.le))
  let S : Set ℝ := { r ∈ Set.Icc (0 : ℝ) τ | ∀ s ∈ Set.Icc (0 : ℝ) r, ‖φ₂ s - x‖ ≤ R }
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hτ.le⟩, fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1; simp [φ₂, hR_pos.le]⟩
  have hS_bdd : BddAbove S := ⟨τ, fun _ hr ↦ hr.1.2⟩
  set tStar := sSup S
  have htStar_mem : tStar ∈ Set.Icc (0 : ℝ) τ :=
    ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun _ hr ↦ hr.1.2⟩
  have hstay_Ico : ∀ s ∈ Set.Ico (0 : ℝ) tStar, φ₂ s ∈ domainEnlargement Ω f₁ L τ := fun s hs ↦ by
    obtain ⟨r, hrS, hsr⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hs.2
    exact mem_domainEnlargement_of_norm_sub_le hR_pos hx (hrS.2 s ⟨hs.1, hsr.le⟩)
  have htStar_bound : ‖φ₂ tStar - x‖ ≤ R := by
    rcases eq_or_lt_of_le htStar_mem.1 with h0 | hpos
    · rw [← h0]; simp [φ₂, hR_pos.le]
    · have hcont2 : ContinuousAt (fun s ↦ ‖φ₂ s - x‖) tStar :=
        (((continuous_flowMap_time f₂ hf₂ x).sub continuous_const).norm).continuousAt
      by_contra hgt
      obtain ⟨η, _, hη⟩ := Metric.continuousAt_iff.mp hcont2 _ (sub_pos.mpr (not_le.mp hgt))
      let s₀ := max (0 : ℝ) (tStar - η / 2)
      have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) tStar := ⟨le_max_left _ _, max_lt hpos (by linarith)⟩
      obtain ⟨r, hrS, hsr⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hs₀_mem.2
      have hs₀_R : ‖φ₂ s₀ - x‖ ≤ R := hrS.2 s₀ ⟨hs₀_mem.1, hsr.le⟩
      have hdist : dist s₀ tStar < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_mem.2)]
        linarith [le_max_right (0 : ℝ) (tStar - η / 2)]
      have hdiff := hη hdist; rw [Real.dist_eq] at hdiff; linarith [(abs_lt.mp hdiff).1]
  have htStar_strict : ‖φ₂ tStar - x‖ < R := by
    have he_tStar := he_gronwall tStar htStar_mem hstay_Ico tStar ⟨htStar_mem.1, le_rfl⟩
    have h2 : ‖φ₂ tStar - x‖ ≤ (V + δ) * τ * Real.exp (L * τ) := by
      rw [show φ₂ tStar - x = (φ₁ tStar - x) - e tStar by simp [e]]
      exact ((norm_sub_le _ _).trans (add_le_add (hφ₁_bound tStar htStar_mem) he_tStar)).trans_eq
        (by ring)
    exact lt_of_le_of_lt h2
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hτ) (Real.exp_pos _))
  have htStar_eq : tStar = τ := by
    by_contra hne
    have hlt : tStar < τ := lt_of_le_of_ne htStar_mem.2 hne
    have hcont2 : ContinuousAt (fun s ↦ ‖φ₂ s - x‖) tStar :=
      (((continuous_flowMap_time f₂ hf₂ x).sub continuous_const).norm).continuousAt
    obtain ⟨η, _, hη⟩ := Metric.continuousAt_iff.mp hcont2 (R - ‖φ₂ tStar - x‖)
      (sub_pos.mpr htStar_strict)
    let t₁ := min τ (tStar + η / 2)
    have htStar_lt_t₁ : tStar < t₁ := lt_min hlt (by linarith)
    have ht₁S : t₁ ∈ S := by
      refine ⟨⟨htStar_mem.1.trans htStar_lt_t₁.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s tStar with hsle | hsgt
      · rcases eq_or_lt_of_le hsle with rfl | hslt
        · exact htStar_bound
        · obtain ⟨r, hrS, hsr⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hslt
          exact hrS.2 s ⟨hs.1, hsr.le⟩
      · have hdist : dist s tStar < η := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsgt)]
          linarith [hs.2.trans (min_le_right τ (tStar + η / 2))]
        have hdiff := hη hdist; rw [Real.dist_eq] at hdiff; linarith [(abs_lt.mp hdiff).2]
    exact not_lt_of_ge (le_csSup hS_bdd ht₁S) htStar_lt_t₁
  refine (he_gronwall τ ⟨hτ.le, le_rfl⟩ (fun s hs ↦ hstay_Ico s ⟨hs.1, htStar_eq ▸ hs.2⟩) t
    ht).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right hδ_le_eps htexp_pos.le).trans_eq
    (div_mul_cancel₀ ε htexp_pos.ne')

/-! ### Lemma 5: Convergence of the sequential splitting method -/

/-- A piecewise-constant-in-time family of vector fields $v_i(x, t)$ ($i \in \mathrm{Fin}\, m$,
$t \in [0, \tau]$) partitioned by breakpoints $0 = s_0 \le s_1 \le \dots \le s_q = \tau$
with autonomous pieces $f_{r, i}$ (`root.tex`, Section 3.2). -/
structure PiecewiseConstVectorField (d m : ℕ) (τ : ℝ) where
  /-- Number of time subintervals ($q \ge 1$). -/
  numPieces : ℕ
  /-- Breakpoints $0 = s_0 \le s_1 \le \dots \le s_q = \tau$. -/
  bp : ℕ → ℝ
  /-- Time-dependent vector fields $v_i(t, x)$. -/
  field : Fin m → ℝ → Vec d → Vec d
  /-- Autonomous piece $f_{r, i}$ on subinterval $(s_r, s_{r+1})$. -/
  piece : ℕ → Fin m → Vec d → Vec d
  /-- At least one subinterval is present. -/
  posPieces : 0 < numPieces
  /-- Initial breakpoint is $0$. -/
  bp_zero : bp 0 = 0
  /-- Terminal breakpoint is $\tau$. -/
  bp_last : bp numPieces = τ
  /-- Breakpoints are monotone nondecreasing. -/
  bp_mono : Monotone bp
  /-- On each open subinterval $(s_r, s_{r+1})$, `field i t = piece r i`. -/
  eq_piece_on : ∀ r < numPieces, ∀ t ∈ Set.Ioo (bp r) (bp (r + 1)),
    ∀ i : Fin m, field i t = piece r i
  /-- At every time $t \in [0, \tau]$, `field i t` coincides with one of the pieces. -/
  mem_pieces : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ i : Fin m, ∃ r < numPieces, field i t = piece r i

/-- Construct a `PiecewiseConstVectorField` from time-independent vector fields $f_i$. -/
def PiecewiseConstVectorField.ofAutonomous {d m : ℕ} (f : Fin m → Vec d → Vec d) {τ : ℝ}
    (hτ : 0 ≤ τ) : PiecewiseConstVectorField d m τ where
  numPieces := 1
  bp k := if k = 0 then 0 else τ
  field i _ := f i
  piece _ i := f i
  posPieces := Nat.zero_lt_one
  bp_zero := rfl
  bp_last := rfl
  bp_mono := fun a b hab ↦ by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, hτ]; omega
  eq_piece_on := fun _ _ _ _ _ ↦ rfl
  mem_pieces := fun _ _ _ ↦ ⟨0, Nat.zero_lt_one, rfl⟩

@[simp] theorem PiecewiseConstVectorField.ofAutonomous_numPieces {d m : ℕ}
    (f : Fin m → Vec d → Vec d) {τ : ℝ} (hτ : 0 ≤ τ) :
    (PiecewiseConstVectorField.ofAutonomous f hτ).numPieces = 1 := by rfl

@[simp] theorem PiecewiseConstVectorField.ofAutonomous_field {d m : ℕ} (f : Fin m → Vec d → Vec d)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (PiecewiseConstVectorField.ofAutonomous f hτ).field = fun i _ ↦ f i := by rfl

@[simp] theorem PiecewiseConstVectorField.ofAutonomous_piece {d m : ℕ} (f : Fin m → Vec d → Vec d)
    {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) : (PiecewiseConstVectorField.ofAutonomous f hτ).piece r = f := by
  rfl

/-- Partial-stage exact trajectory across the first `k` pieces of a piecewise-constant vector
field (`root.tex`, Section 3.2). -/
noncomputable def PiecewiseConstVectorField.exactSolStage {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x)) :
    ℕ → ℝ → Vec d → Vec d
  | 0, _, x₀ => x₀
  | r + 1, t, x₀ =>
    if hr : r < V.numPieces then
      if t ≤ V.bp r then V.exactSolStage hLip r t x₀
      else flowMap (fun x ↦ ∑ i : Fin m, V.piece r i x) (hLip r hr)
        (min t (V.bp (r + 1)) - V.bp r) (V.exactSolStage hLip r (V.bp r) x₀)
    else V.exactSolStage hLip r t x₀

@[simp] theorem PiecewiseConstVectorField.exactSolStage_zero {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    (t : ℝ) (x₀ : Vec d) : V.exactSolStage hLip 0 t x₀ = x₀ := by rfl

theorem PiecewiseConstVectorField.exactSolStage_succ_of_lt {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    {r : ℕ} (hr : r < V.numPieces) (t : ℝ) (x₀ : Vec d) :
    V.exactSolStage hLip (r + 1) t x₀ =
      if t ≤ V.bp r then V.exactSolStage hLip r t x₀
      else flowMap (fun x ↦ ∑ i : Fin m, V.piece r i x) (hLip r hr)
        (min t (V.bp (r + 1)) - V.bp r) (V.exactSolStage hLip r (V.bp r) x₀) := by
  simp [PiecewiseConstVectorField.exactSolStage, hr]

theorem PiecewiseConstVectorField.exactSolStage_succ_of_not_lt {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    {r : ℕ} (hr : ¬ r < V.numPieces) (t : ℝ) (x₀ : Vec d) :
    V.exactSolStage hLip (r + 1) t x₀ = V.exactSolStage hLip r t x₀ := by
  simp [PiecewiseConstVectorField.exactSolStage, hr]

/-- Exact trajectory $x(t)$ of $\dot x(t) = \sum_{i=1}^m v_i(x(t), t)$ on $[0, \tau]$
(`root.tex`, Section 3.2). -/
noncomputable def PiecewiseConstVectorField.exactSol {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    (t : ℝ) (x₀ : Vec d) : Vec d := V.exactSolStage hLip V.numPieces t x₀

theorem PiecewiseConstVectorField.exactSol_def {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    (t : ℝ) (x₀ : Vec d) : V.exactSol hLip t x₀ = V.exactSolStage hLip V.numPieces t x₀ := by rfl

private lemma exactSolStage_of_le {d m : ℕ} {τ : ℝ} (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    {r k : ℕ} (hrk : r ≤ k) {t : ℝ} (ht : t ≤ V.bp r) (x₀ : Vec d) :
    V.exactSolStage hLip k t x₀ = V.exactSolStage hLip r t x₀ := by
  induction k with
  | zero => obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrk; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hrk with rfl | hlt
    · rfl
    · have hrk' : r ≤ k := Nat.lt_succ_iff.mp hlt
      have htk : t ≤ V.bp k := ht.trans (V.bp_mono hrk')
      simp only [PiecewiseConstVectorField.exactSolStage]; split_ifs <;> exact ih hrk'

private lemma exactSol_eq_piece_flow {d m : ℕ} {τ : ℝ} (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    {r : ℕ} (hr : r < V.numPieces) {t : ℝ} (ht : t ∈ Set.Icc (V.bp r) (V.bp (r + 1)))
    (x₀ : Vec d) : V.exactSol hLip t x₀ =
      flowMap (fun x ↦ ∑ i : Fin m, V.piece r i x) (hLip r hr) (t - V.bp r)
        (V.exactSol hLip (V.bp r) x₀) := by
  rw [PiecewiseConstVectorField.exactSol_def, PiecewiseConstVectorField.exactSol_def,
    exactSolStage_of_le V hLip hr ht.2 x₀, exactSolStage_of_le V hLip hr.le le_rfl x₀]
  simp only [PiecewiseConstVectorField.exactSolStage, dite_eq_left hr]
  rcases eq_or_lt_of_le ht.1 with heq | hgt
  · rw [ite_eq_left heq.symm.le, heq, sub_self, flowMap_zero]
  · rw [ite_eq_right (not_le.mpr hgt), min_eq_left ht.2]

@[simp] theorem PiecewiseConstVectorField.exactSol_zero {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    (x₀ : Vec d) : V.exactSol hLip 0 x₀ = x₀ :=
  exactSolStage_of_le V hLip (Nat.zero_le _) (by rw [V.bp_zero]) x₀

theorem PiecewiseConstVectorField.exactSol_ofAutonomous {d m : ℕ}
    (f : Fin m → Vec d → Vec d) {τ : ℝ} (hτ : 0 ≤ τ)
    (hLip : ∀ r < (PiecewiseConstVectorField.ofAutonomous f hτ).numPieces,
      IsGloballyLipschitz (fun x ↦ ∑ i : Fin m,
        (PiecewiseConstVectorField.ofAutonomous f hτ).piece r i x))
    (hfLip : IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, f i x)) (x₀ : Vec d) :
    (PiecewiseConstVectorField.ofAutonomous f hτ).exactSol hLip τ x₀ =
      flowMap (fun x ↦ ∑ i : Fin m, f i x) hfLip τ x₀ := by
  let V := PiecewiseConstVectorField.ofAutonomous f hτ
  have hmem : τ ∈ Set.Icc (V.bp 0) (V.bp 1) := by
    simp [V, PiecewiseConstVectorField.ofAutonomous, hτ]
  have heq := exactSol_eq_piece_flow V hLip V.posPieces hmem x₀
  rw [heq, V.bp_zero, sub_zero, V.exactSol_zero]; congr 1

private lemma continuousOn_exactSolStage {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    (x₀ : Vec d) :
    ∀ k ≤ V.numPieces, ContinuousOn (fun t ↦ V.exactSolStage hLip k t x₀) (Set.Icc 0 (V.bp k))
  | 0, _ => continuousOn_const
  | r + 1, hk => by
    have hr : r < V.numPieces := hk
    have h0_le : (0 : ℝ) ≤ V.bp r := by have h := V.bp_mono (Nat.zero_le r); rwa [V.bp_zero] at h
    rw [← Set.Icc_union_Icc_eq_Icc h0_le (V.bp_mono (Nat.le_succ r))]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (continuousOn_exactSolStage V hLip x₀ r hr.le).congr fun t ht ↦ ?_
      simp only [PiecewiseConstVectorField.exactSolStage, dite_eq_left hr, ite_eq_left ht.2]
    · let y_r := V.exactSolStage hLip r (V.bp r) x₀
      have hcont_r : Continuous (fun t ↦
          flowMap (fun x ↦ ∑ i : Fin m, V.piece r i x) (hLip r hr) (t - V.bp r) y_r) :=
        (continuous_flowMap_time _ (hLip r hr) y_r).comp (continuous_id.sub continuous_const)
      refine hcont_r.continuousOn.congr fun t ht ↦ ?_
      simp only [PiecewiseConstVectorField.exactSolStage, dite_eq_left hr]
      rcases eq_or_lt_of_le ht.1 with heq | hgt
      · rw [ite_eq_left heq.symm.le, ← heq, sub_self, flowMap_zero]
      · rw [ite_eq_right (not_le.mpr hgt), min_eq_left ht.2]

private lemma continuousOn_exactSol {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    (x₀ : Vec d) :
    ContinuousOn (fun t ↦ V.exactSol hLip t x₀) (Set.Icc 0 τ) := by
  have hset : Set.Icc (0 : ℝ) τ = Set.Icc (0 : ℝ) (V.bp V.numPieces) := by rw [V.bp_last]
  rw [hset]; exact continuousOn_exactSolStage V hLip x₀ V.numPieces le_rfl

private lemma exactSol_piece_integral {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    {r : ℕ} (hr : r < V.numPieces) {t : ℝ} (ht : t ∈ Set.Icc (V.bp r) (V.bp (r + 1)))
    (x₀ : Vec d) :
    V.exactSol hLip t x₀ = V.exactSol hLip (V.bp r) x₀ +
      ∫ s in (V.bp r)..t, ∑ i : Fin m, V.field i s (V.exactSol hLip s x₀) := by
  let F_r := fun x ↦ ∑ i : Fin m, V.piece r i x
  let y_r := V.exactSol hLip (V.bp r) x₀
  rw [exactSol_eq_piece_flow V hLip hr ht x₀,
    flowMap_eq_add_integral F_r (hLip r hr) y_r (t - V.bp r)]
  congr 1
  have hshift : ∫ u in (0 : ℝ)..(t - V.bp r), F_r (flowMap F_r (hLip r hr) u y_r) =
      ∫ s in (V.bp r)..t, F_r (flowMap F_r (hLip r hr) (s - V.bp r) y_r) := by
    simpa only [sub_self] using (intervalIntegral.integral_comp_sub_right
      (fun u ↦ F_r (flowMap F_r (hLip r hr) u y_r)) (V.bp r) (a := V.bp r) (b := t)).symm
  rw [hshift]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hst hs_mem
  rw [Set.uIoc_of_le ht.1] at hs_mem
  have hs_lt : s < t := lt_of_le_of_ne hs_mem.2 hst
  rw [exactSol_eq_piece_flow V hLip hr ⟨hs_mem.1.le, hs_lt.le.trans ht.2⟩ x₀]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [V.eq_piece_on r hr s ⟨hs_mem.1, hs_lt.trans_le ht.2⟩ i]

private lemma intervalIntegrable_field_exactSol_piece {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    {r : ℕ} (hr : r < V.numPieces) {t : ℝ} (ht : t ∈ Set.Icc (V.bp r) (V.bp (r + 1)))
    (x₀ : Vec d) :
    IntervalIntegrable (fun s ↦ ∑ i : Fin m, V.field i s (V.exactSol hLip s x₀)) volume
      (V.bp r) t := by
  let F_r := fun x ↦ ∑ i : Fin m, V.piece r i x
  have h0_le_r : (0 : ℝ) ≤ V.bp r := by have h := V.bp_mono (Nat.zero_le r); rwa [V.bp_zero] at h
  have hr1_le_τ : V.bp (r + 1) ≤ τ := by have h := V.bp_mono hr; rwa [V.bp_last] at h
  have hsub : Set.uIcc (V.bp r) t ⊆ Set.Icc (0 : ℝ) τ := by
    rw [Set.uIcc_of_le ht.1]
    exact fun s hs ↦ ⟨h0_le_r.trans hs.1, hs.2.trans (ht.2.trans hr1_le_τ)⟩
  refine ((hLip r hr).continuous.comp_continuousOn
    ((continuousOn_exactSol V hLip x₀).mono hsub)).intervalIntegrable.congr_ae ?_
  have hne_t : ∀ᵐ s ∂volume.restrict (Set.uIoc (V.bp r) t), s ≠ t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
  filter_upwards [hne_t, ae_restrict_mem measurableSet_uIoc] with s hst hs_mem
  rw [Set.uIoc_of_le ht.1] at hs_mem
  have hs_lt : s < t := lt_of_le_of_ne hs_mem.2 hst
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [V.eq_piece_on r hr s ⟨hs_mem.1, hs_lt.trans_le ht.2⟩ i]

private lemma exactSol_bp_integral {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    (x₀ : Vec d) :
    ∀ k ≤ V.numPieces,
      IntervalIntegrable (fun s ↦ ∑ i : Fin m, V.field i s (V.exactSol hLip s x₀)) volume
        0 (V.bp k) ∧
      V.exactSol hLip (V.bp k) x₀ = x₀ +
        ∫ s in (0 : ℝ)..(V.bp k), ∑ i : Fin m, V.field i s (V.exactSol hLip s x₀)
  | 0, _ => by rw [V.bp_zero, V.exactSol_zero]; exact ⟨IntervalIntegrable.refl, by simp⟩
  | k + 1, hk => by
    have hk_lt : k < V.numPieces := hk
    obtain ⟨hint_k, heq_k⟩ := exactSol_bp_integral V hLip x₀ k hk_lt.le
    have hmem : V.bp (k + 1) ∈ Set.Icc (V.bp k) (V.bp (k + 1)) :=
      ⟨V.bp_mono (Nat.le_succ k), le_rfl⟩
    have hint_step := intervalIntegrable_field_exactSol_piece V hLip hk_lt hmem x₀
    refine ⟨hint_k.trans hint_step, ?_⟩
    rw [exactSol_piece_integral V hLip hk_lt hmem x₀, heq_k, add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals hint_k hint_step]

private lemma exactSol_eq_integral_of_mem_Icc {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    (hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) τ) (x₀ : Vec d) :
    IntervalIntegrable (fun s ↦ ∑ i : Fin m, V.field i s (V.exactSol hLip s x₀)) volume 0 t ∧
    V.exactSol hLip t x₀ = x₀ +
      ∫ s in (0 : ℝ)..t, ∑ i : Fin m, V.field i s (V.exactSol hLip s x₀) := by
  have hex : ∃ r < V.numPieces, t ∈ Set.Icc (V.bp r) (V.bp (r + 1)) := by
    have haux : ∀ k ≤ V.numPieces, t ≤ V.bp k →
        ∃ r < V.numPieces, t ∈ Set.Icc (V.bp r) (V.bp (r + 1)) := by
      intro k hk htk
      induction k with
      | zero =>
        have ht0 : t = 0 := le_antisymm (by rwa [V.bp_zero] at htk) ht.1
        refine ⟨0, V.posPieces, ?_⟩
        rw [ht0, V.bp_zero]
        exact ⟨le_rfl, by have h := V.bp_mono (Nat.zero_le 1); rwa [V.bp_zero] at h⟩
      | succ k ih =>
        rcases le_or_gt t (V.bp k) with hle | hgt
        · exact ih (Nat.le_of_succ_le hk) hle
        · exact ⟨k, hk, ⟨hgt.le, htk⟩⟩
    exact haux V.numPieces le_rfl (by rw [V.bp_last]; exact ht.2)
  obtain ⟨r, hr, htr⟩ := hex
  obtain ⟨hint_r, heq_r⟩ := exactSol_bp_integral V hLip x₀ r hr.le
  have hint_step := intervalIntegrable_field_exactSol_piece V hLip hr htr x₀
  refine ⟨hint_r.trans hint_step, ?_⟩
  rw [exactSol_piece_integral V hLip hr htr x₀, heq_r, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals hint_r hint_step]

/-- Single sequential forward-Euler splitting step $T_k = T_k^{(m-1)} \circ \dots \circ T_k^{(0)}$
(`root.tex`, Eqs. (20)–(21)). -/
def splitStep {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (k : ℕ) (x : Vec d) : Vec d :=
  (List.finRange m).foldl (fun y i ↦ y + Δt • v i ((k : ℝ) * Δt) y) x

theorem splitStep_def {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (k : ℕ) (x : Vec d) :
    splitStep v Δt k x =
      (List.finRange m).foldl (fun y i ↦ y + Δt • v i ((k : ℝ) * Δt) y) x := by rfl

/-- $n$-step sequential forward-Euler splitting iterate $x_n = (T_{n-1} \circ \dots \circ T_0)(x_0)$
(`root.tex`, Eq. (20)). -/
def splitIterate {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) : ℕ → Vec d → Vec d
  | 0, x => x
  | n + 1, x => splitStep v Δt n (splitIterate v Δt n x)

@[simp]
theorem splitIterate_zero {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (x : Vec d) :
    splitIterate v Δt 0 x = x := by rfl

@[simp]
theorem splitIterate_succ {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (n : ℕ) (x : Vec d) :
    splitIterate v Δt (n + 1) x = splitStep v Δt n (splitIterate v Δt n x) := by rfl

private def finFoldPrefix {α : Type*} {m : ℕ} (step : Fin m → α → α) : ℕ → α → α
  | 0, x => x
  | j + 1, x => if hj : j < m then step ⟨j, hj⟩ (finFoldPrefix step j x) else finFoldPrefix step j x

private lemma finFoldPrefix_succ_of_lt {α : Type*} {m : ℕ} (step : Fin m → α → α)
    {j : ℕ} (hj : j < m) (x : α) :
    finFoldPrefix step (j + 1) x = step ⟨j, hj⟩ (finFoldPrefix step j x) :=
  dite_eq_left hj

private lemma finFoldPrefix_full {α : Type*} {m : ℕ} (step : Fin m → α → α) (x : α) :
    finFoldPrefix step m x = (List.finRange m).foldl (fun y i ↦ step i y) x := by
  have htake : ∀ j ≤ m, finFoldPrefix step j x =
      ((List.finRange m).take j).foldl (fun y i ↦ step i y) x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj_lt : j < m := hj
      have hlen : j < (List.finRange m).length := by simpa using hj_lt
      rw [finFoldPrefix_succ_of_lt step hj_lt, ih hj_lt.le,
        List.take_succ_eq_append_getElem hlen, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getElem_finRange]
      congr 1
  rw [htake m le_rfl, List.take_of_length_le (by simp)]

private def splitPrefix {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (k j : ℕ)
    (x : Vec d) : Vec d :=
  finFoldPrefix (fun i y ↦ y + Δt • v i ((k : ℝ) * Δt) y) j x

private lemma splitPrefix_zero {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (k : ℕ)
    (x : Vec d) :
    splitPrefix v Δt k 0 x = x := rfl

private lemma splitPrefix_succ {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (k : ℕ)
    {j : ℕ} (hj : j < m) (x : Vec d) :
    splitPrefix v Δt k (j + 1) x =
      splitPrefix v Δt k j x + Δt • v ⟨j, hj⟩ ((k : ℝ) * Δt) (splitPrefix v Δt k j x) :=
  finFoldPrefix_succ_of_lt _ hj x

private lemma splitPrefix_full {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (k : ℕ)
    (x : Vec d) :
    splitPrefix v Δt k m x = splitStep v Δt k x :=
  finFoldPrefix_full _ x

private lemma splitStep_sub_self_eq_sum {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d) (Δt : ℝ) (k : ℕ)
    (x : Vec d) :
    splitStep v Δt k x - x =
      ∑ i : Fin m, Δt • v i ((k : ℝ) * Δt) (splitPrefix v Δt k i.1 x) := by
  have haux : ∀ j ≤ m,
      splitPrefix v Δt k j x - x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < j),
          Δt • v i ((k : ℝ) * Δt) (splitPrefix v Δt k i.1 x) := by
    intro j hj
    induction j with
    | zero => simp [splitPrefix_zero]
    | succ j ih =>
      have hj_lt : j < m := hj
      rw [splitPrefix_succ v Δt k hj_lt x]
      have hfilter : Finset.univ.filter (fun i : Fin m ↦ i.1 < j + 1) =
          insert ⟨j, hj_lt⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 < j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilter, Finset.sum_insert (by simp), ← ih hj_lt.le]; abel
  rw [← splitPrefix_full, haux m le_rfl]
  congr 1; ext i; simp

private lemma splitIterate_prefix_bound {d m : ℕ} (v : Fin m → ℝ → Vec d → Vec d)
    {τ L R₀ C₀ : ℝ} (hτ : 0 < τ) (hL : 0 ≤ L) (hR₀ : 0 ≤ R₀) (hC₀ : 0 ≤ C₀)
    {n : ℕ} (hn : 0 < n) {x₀ : Vec d} (hx₀ : ‖x₀‖ ≤ R₀)
    (hv_norm : ∀ k < n, ∀ i : Fin m, ∀ y : Vec d,
      ‖v i ((k : ℝ) * (τ / n)) y‖ ≤ L * ‖y‖ + C₀) :
    ∀ k < n, ∀ j ≤ m,
      ‖splitPrefix v (τ / n) k j (splitIterate v (τ / n) k x₀)‖ ≤
        Real.exp (2 * (m : ℝ) * L * τ) * (R₀ + 2 * (m : ℝ) * C₀ * τ) := by
  let Δt := τ / (n : ℝ)
  have hΔt_pos : 0 < Δt := div_pos hτ (Nat.cast_pos.mpr hn)
  have hnΔt : (n : ℝ) * Δt = τ := mul_div_cancel₀ τ (Nat.cast_ne_zero.mpr hn.ne')
  have hΔt_le_τ : Δt ≤ τ := div_le_self hτ.le (Nat.one_le_cast.mpr hn)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hprefix : ∀ k < n, ∀ j ≤ m,
      ‖splitPrefix v Δt k j (splitIterate v Δt k x₀)‖ ≤
        Real.exp ((j : ℝ) * L * Δt) * (‖splitIterate v Δt k x₀‖ + (j : ℝ) * C₀ * Δt) := by
    intro k hk j hj
    induction j with
    | zero => simp [splitPrefix_zero]
    | succ j ih =>
      have hj_lt : j < m := hj
      rw [splitPrefix_succ v Δt k hj_lt]
      let p := splitPrefix v Δt k j (splitIterate v Δt k x₀)
      have hv := hv_norm k hk ⟨j, hj_lt⟩ p
      have h1L : 1 + L * Δt ≤ Real.exp (L * Δt) := by linarith [Real.add_one_le_exp (L * Δt)]
      calc ‖p + Δt • v ⟨j, hj_lt⟩ ((k : ℝ) * Δt) p‖
          ≤ ‖p‖ + Δt * ‖v ⟨j, hj_lt⟩ ((k : ℝ) * Δt) p‖ := by
            refine (norm_add_le p _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg hΔt_pos.le]
        _ ≤ (1 + L * Δt) * ‖p‖ + C₀ * Δt := by
            linarith [mul_le_mul_of_nonneg_left hv hΔt_pos.le]
        _ ≤ Real.exp (L * Δt) * (‖p‖ + C₀ * Δt) := by
            have h1 := mul_le_mul_of_nonneg_right h1L (norm_nonneg p)
            have h2 := le_mul_of_one_le_left (show 0 ≤ C₀ * Δt by positivity)
              (Real.one_le_exp (show 0 ≤ L * Δt by positivity))
            linarith
        _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) * L * Δt) *
              (‖splitIterate v Δt k x₀‖ + ((j + 1 : ℕ) : ℝ) * C₀ * Δt) := by
            have hexpj := le_mul_of_one_le_left (show 0 ≤ C₀ * Δt by positivity)
              (Real.one_le_exp (show 0 ≤ (j : ℝ) * L * Δt by positivity))
            refine (mul_le_mul_of_nonneg_left (add_le_add (ih hj_lt.le) hexpj)
              (Real.exp_pos _).le).trans_eq ?_
            rw [Nat.cast_succ, show ((j : ℝ) + 1) * L * Δt = L * Δt + (j : ℝ) * L * Δt by ring,
              Real.exp_add]; ring
  have hiter : ∀ k ≤ n, ‖splitIterate v Δt k x₀‖ ≤
      Real.exp ((k : ℝ) * (m : ℝ) * L * Δt) * (R₀ + (k : ℝ) * (m : ℝ) * C₀ * Δt) := by
    intro k hk
    induction k with
    | zero => simpa only [splitIterate_zero, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul,
        add_zero] using hx₀
    | succ k ih =>
      have hk_lt : k < n := hk
      rw [splitIterate_succ, ← splitPrefix_full]
      have hexpk := le_mul_of_one_le_left (show 0 ≤ (m : ℝ) * C₀ * Δt by positivity)
        (Real.one_le_exp (show 0 ≤ (k : ℝ) * (m : ℝ) * L * Δt by positivity))
      refine (hprefix k hk_lt m le_rfl).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (ih hk_lt.le) hexpk) (Real.exp_pos _).le).trans_eq ?_)
      rw [Nat.cast_succ, show ((k : ℝ) + 1) * (m : ℝ) * L * Δt =
        (m : ℝ) * L * Δt + (k : ℝ) * (m : ℝ) * L * Δt by ring, Real.exp_add]; ring
  intro k hk j hj
  have hkn : (k : ℝ) * Δt ≤ τ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hΔt_pos.le).trans_eq hnΔt
  have hj_le_m : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
  have hjL : (j : ℝ) * L * Δt ≤ (m : ℝ) * L * τ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le_m hL) hΔt_pos.le).trans
      (mul_le_mul_of_nonneg_left hΔt_le_τ (mul_nonneg hm_nonneg hL))
  have hkL : (k : ℝ) * (m : ℝ) * L * Δt ≤ (m : ℝ) * L * τ := by
    rw [show (k : ℝ) * (m : ℝ) * L * Δt = (m : ℝ) * L * ((k : ℝ) * Δt) by ring]
    exact mul_le_mul_of_nonneg_left hkn (mul_nonneg hm_nonneg hL)
  have hjC : (j : ℝ) * C₀ * Δt ≤ (m : ℝ) * C₀ * τ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le_m hC₀) hΔt_pos.le).trans
      (mul_le_mul_of_nonneg_left hΔt_le_τ (mul_nonneg hm_nonneg hC₀))
  have hkC : (k : ℝ) * (m : ℝ) * C₀ * Δt ≤ (m : ℝ) * C₀ * τ := by
    rw [show (k : ℝ) * (m : ℝ) * C₀ * Δt = (m : ℝ) * C₀ * ((k : ℝ) * Δt) by ring]
    exact mul_le_mul_of_nonneg_left hkn (mul_nonneg hm_nonneg hC₀)
  calc ‖splitPrefix v Δt k j (splitIterate v Δt k x₀)‖
      ≤ Real.exp ((m : ℝ) * L * τ) *
          (Real.exp ((m : ℝ) * L * τ) * (R₀ + (m : ℝ) * C₀ * τ) +
            Real.exp ((m : ℝ) * L * τ) * ((m : ℝ) * C₀ * τ)) :=
        (hprefix k hk j hj).trans (mul_le_mul (Real.exp_le_exp.mpr hjL)
          (add_le_add ((hiter k hk.le).trans (mul_le_mul (Real.exp_le_exp.mpr hkL)
            (add_le_add le_rfl hkC) (by positivity) (Real.exp_pos _).le))
            (hjC.trans (le_mul_of_one_le_left (by positivity)
              (Real.one_le_exp (mul_nonneg (mul_nonneg hm_nonneg hL) hτ.le)))))
          (by positivity) (Real.exp_pos _).le)
    _ = Real.exp (2 * (m : ℝ) * L * τ) * (R₀ + 2 * (m : ℝ) * C₀ * τ) := by
        rw [show 2 * (m : ℝ) * L * τ = (m : ℝ) * L * τ + (m : ℝ) * L * τ by ring, Real.exp_add]
        ring

private lemma card_grid_straddle_le {q n : ℕ} {bp : ℕ → ℝ} {Δt : ℝ} (hΔt : 0 < Δt) :
    ((Finset.range n).filter (fun k : ℕ ↦ ∃ r ≤ q,
      bp r ∈ Set.Icc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt))).card ≤ 2 * (q + 1) := by
  let S_r : ℕ → Finset ℕ := fun r ↦ {⌊bp r / Δt⌋₊, ⌊bp r / Δt⌋₊ - 1}
  have hsub : (Finset.range n).filter (fun k : ℕ ↦ ∃ r ≤ q,
      bp r ∈ Set.Icc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) ⊆
      (Finset.range (q + 1)).biUnion S_r := by
    intro k hk
    obtain ⟨_, r, hrq, hmem⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_biUnion]
    refine ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hrq), ?_⟩
    have h1 : (k : ℝ) ≤ bp r / Δt := (le_div_iff₀ hΔt).mpr hmem.1
    have h2 : bp r / Δt ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hΔt]; simpa [Nat.cast_add, add_mul] using hmem.2
    have hfl_le_k1 : ⌊bp r / Δt⌋₊ ≤ k + 1 := by
      exact_mod_cast (Nat.floor_le ((Nat.cast_nonneg k).trans h1)).trans h2
    have hle_fl : k ≤ ⌊bp r / Δt⌋₊ := Nat.le_floor h1
    simp only [S_r, Finset.mem_insert, Finset.mem_singleton]; omega
  calc ((Finset.range n).filter _).card
      ≤ ∑ _ ∈ Finset.range (q + 1), 2 :=
        (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ (Finset.card_insert_le _ _).trans (by simp)))
    _ = 2 * (q + 1) := by simp [mul_comm]

private lemma eq_piece_of_not_straddle {d m : ℕ} {τ : ℝ}
    (V : PiecewiseConstVectorField d m τ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ)
    (hnostr : ∀ r ≤ V.numPieces, V.bp r ∉ Set.Icc a b) :
    ∃ r < V.numPieces, a ∈ Set.Ioo (V.bp r) (V.bp (r + 1)) ∧
      b ∈ Set.Ioo (V.bp r) (V.bp (r + 1)) := by
  have haux : ∀ k ≤ V.numPieces, b ≤ V.bp k →
      ∃ r < V.numPieces, a ∈ Set.Ioo (V.bp r) (V.bp (r + 1)) ∧
        b ∈ Set.Ioo (V.bp r) (V.bp (r + 1)) := by
    intro k hk hbk
    induction k with
    | zero =>
      exfalso
      have hb0 : b ≤ 0 := by rwa [V.bp_zero] at hbk
      have ha_eq : a = 0 := le_antisymm (hab.trans hb0) ha0
      apply hnostr 0 (Nat.zero_le _); rw [V.bp_zero, ha_eq]; exact ⟨le_rfl, ha0.trans hab⟩
    | succ k ih =>
      rcases le_or_gt b (V.bp k) with hle | hgt
      · exact ih (Nat.le_of_succ_le hk) hle
      · have hak : V.bp k < a := by
          by_contra hale; exact hnostr k (Nat.le_of_succ_le hk) ⟨not_lt.mp hale, hgt.le⟩
        have hb_lt : b < V.bp (k + 1) := by
          by_contra hbge
          apply hnostr (k + 1) hk
          rw [le_antisymm (not_lt.mp hbge) hbk]; exact ⟨hab, le_rfl⟩
        exact ⟨k, hk, ⟨hak, hab.trans_lt hb_lt⟩, ⟨hgt, hb_lt⟩⟩
  exact haux V.numPieces le_rfl (by rw [V.bp_last]; exact hbτ)

/-- Convergence of the sequential forward-Euler operator splitting scheme for
piecewise-constant-in-time Lipschitz vector fields
(`root.tex`, Lemma 5). -/
theorem splitting_method_convergence {d m : ℕ} {τ L ε : ℝ} (hτ : 0 ≤ τ) (hL : 0 < L)
    (V : PiecewiseConstVectorField d m τ)
    (hpiece_lip : ∀ r < V.numPieces, ∀ i : Fin m, LipschitzWith L.toNNReal (V.piece r i))
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ x₀ ∈ Ω,
      ‖V.exactSol (fun r hr ↦ isGloballyLipschitz_sum_fin _ fun i ↦
        isGloballyLipschitz_iff.mpr ⟨_, hpiece_lip r hr i⟩) τ x₀ -
        splitIterate V.field (τ / n) n x₀‖ ≤ ε := by
  classical
  let hLip : ∀ r < V.numPieces, IsGloballyLipschitz (fun x ↦ ∑ i : Fin m, V.piece r i x) :=
    fun r hr ↦ isGloballyLipschitz_sum_fin _ fun i ↦
      isGloballyLipschitz_iff.mpr ⟨_, hpiece_lip r hr i⟩
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · exact ⟨1, Nat.zero_lt_one, fun _ _ _ hx ↦ hx.elim⟩
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · refine ⟨1, Nat.zero_lt_one, fun n _ x₀ _ ↦ ?_⟩
    rw [V.exactSol_zero, zero_div]
    have hzero : ∀ k : ℕ, splitIterate V.field 0 k x₀ = x₀ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [splitIterate_succ, ih, splitStep_def]
        have hstep0 : ∀ l : List (Fin m),
            l.foldl (fun y i ↦ y + (0 : ℝ) • V.field i ((k : ℝ) * 0) y) x₀ = x₀ := fun l ↦ by
          induction l with
          | nil => rfl
          | cons _ _ ihl => rw [List.foldl_cons, zero_smul, add_zero]; exact ihl
        exact hstep0 _
    rw [hzero n, sub_self, norm_zero]; exact hε.le
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1, Nat.zero_lt_one, fun n _ x₀ _ ↦ ?_⟩
    obtain ⟨_, heq_τ⟩ := exactSol_eq_integral_of_mem_Icc V hLip ⟨hτ_pos.le, le_rfl⟩ x₀
    simp only [Finset.univ_eq_empty, Finset.sum_empty, intervalIntegral.integral_zero,
      add_zero] at heq_τ
    rw [heq_τ]
    have hzero : ∀ k : ℕ, splitIterate V.field (τ / (n : ℝ)) k x₀ = x₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [splitIterate_succ, ih, splitStep_def]; simp
    rw [hzero n, sub_self, norm_zero]; exact hε.le
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hR0_comp : IsCompact (norm '' Ω) := hΩ.image continuous_norm
  set R₀ := sSup (norm '' Ω)
  have hR0_bound : ∀ x₀ ∈ Ω, ‖x₀‖ ≤ R₀ := fun x₀ hx₀ ↦
    le_csSup hR0_comp.bddAbove (mem_image_of_mem _ hx₀)
  obtain ⟨x_init, hx_init⟩ := hΩne
  have hR0_nonneg : 0 ≤ R₀ := (norm_nonneg x_init).trans (hR0_bound x_init hx_init)
  set C₀ := ∑ r ∈ Finset.range V.numPieces, ∑ i : Fin m, ‖V.piece r i 0‖
  have hC0_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hpiece_norm : ∀ r < V.numPieces, ∀ i : Fin m, ∀ y : Vec d,
      ‖V.piece r i y‖ ≤ L * ‖y‖ + ∑ r' ∈ Finset.range V.numPieces, ‖V.piece r' i 0‖ := by
    intro r hr i y
    have h1 := (hpiece_lip r hr i).dist_le_mul y 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero, Real.coe_toNNReal L hL.le] at h1
    have h2 : ‖V.piece r i 0‖ ≤ ∑ r' ∈ Finset.range V.numPieces, ‖V.piece r' i 0‖ :=
      Finset.single_le_sum (f := fun r' ↦ ‖V.piece r' i 0‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hr)
    calc ‖V.piece r i y‖ = ‖(V.piece r i y - V.piece r i 0) + V.piece r i 0‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖V.piece r i y - V.piece r i 0‖ + ‖V.piece r i 0‖ := norm_add_le _ _
      _ ≤ L * ‖y‖ + ∑ r' ∈ Finset.range V.numPieces, ‖V.piece r' i 0‖ := add_le_add h1 h2
  have hpiece_sum_norm : ∀ r < V.numPieces, ∀ y : Vec d,
      ‖∑ i : Fin m, V.piece r i y‖ ≤ (m : ℝ) * L * ‖y‖ + C₀ := by
    intro r hr y
    calc ‖∑ i : Fin m, V.piece r i y‖ ≤ ∑ i : Fin m, ‖V.piece r i y‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (L * ‖y‖ + ∑ r' ∈ Finset.range V.numPieces, ‖V.piece r' i 0‖) :=
          Finset.sum_le_sum fun i _ ↦ hpiece_norm r hr i y
      _ = (m : ℝ) * L * ‖y‖ + C₀ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_comm]; ring
  have hfield_norm : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ i : Fin m, ∀ y : Vec d,
      ‖V.field i t y‖ ≤ L * ‖y‖ + C₀ := by
    intro t ht i y
    obtain ⟨r, hr, hfeq⟩ := V.mem_pieces t ht i
    rw [hfeq]
    have hle : ∑ r' ∈ Finset.range V.numPieces, ‖V.piece r' i 0‖ ≤ C₀ :=
      Finset.sum_le_sum fun r' _ ↦ Finset.single_le_sum (f := fun j ↦ ‖V.piece r' j 0‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    exact (hpiece_norm r hr i y).trans (add_le_add le_rfl hle)
  have hfield_lip : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ i : Fin m, ∀ x y : Vec d,
      ‖V.field i t x - V.field i t y‖ ≤ L * ‖x - y‖ := by
    intro t ht i x y
    obtain ⟨r, hr, hfeq⟩ := V.mem_pieces t ht i
    rw [hfeq]
    have h1 := (hpiece_lip r hr i).dist_le_mul x y
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at h1
  have hexact_gronwall : ∀ x₀ ∈ Ω, ∀ k ≤ V.numPieces, ∀ t ∈ Set.Icc (0 : ℝ) (V.bp k),
      ‖V.exactSol hLip t x₀‖ ≤ gronwallBound R₀ ((m : ℝ) * L) C₀ t := by
    intro x₀ hx₀ k hk
    induction k with
    | zero =>
      intro t ht
      have ht0 : t = 0 := le_antisymm (by have := ht.2; rwa [V.bp_zero] at this) ht.1
      subst ht0; rw [V.exactSol_zero, gronwallBound_x0]; exact hR0_bound x₀ hx₀
    | succ k ih =>
      have hk_lt : k < V.numPieces := hk
      intro t ht
      rcases le_or_gt t (V.bp k) with hle | hgt
      · exact ih hk_lt.le t ⟨ht.1, hle⟩
      · let F_k := fun x ↦ ∑ i : Fin m, V.piece k i x
        let y_k := V.exactSol hLip (V.bp k) x₀
        have h0_le_bpk : (0 : ℝ) ≤ V.bp k := by
          have h := V.bp_mono (Nat.zero_le k); rwa [V.bp_zero] at h
        have hyk_bound : ‖y_k‖ ≤ gronwallBound R₀ ((m : ℝ) * L) C₀ (V.bp k) :=
          ih hk_lt.le (V.bp k) ⟨h0_le_bpk, le_rfl⟩
        have hcont : ContinuousOn (fun s ↦ flowMap F_k (hLip k hk_lt) (s - V.bp k) y_k)
            (Set.Icc (V.bp k) t) :=
          ((continuous_flowMap_time F_k (hLip k hk_lt) y_k).comp
            (continuous_id.sub continuous_const)).continuousOn
        have hderiv : ∀ s ∈ Set.Ico (V.bp k) t,
            HasDerivWithinAt (fun r ↦ flowMap F_k (hLip k hk_lt) (r - V.bp k) y_k)
              (F_k (flowMap F_k (hLip k hk_lt) (s - V.bp k) y_k)) (Set.Ici s) s := by
          intro s _
          have hlin : HasDerivAt (fun r : ℝ ↦ r - V.bp k) 1 s := by
            simpa using (hasDerivAt_id s).sub_const (V.bp k)
          simpa [Function.comp_def] using
            (HasDerivAt.scomp s (hasDerivAt_flowMap F_k (hLip k hk_lt) y_k (s - V.bp k))
              hlin).hasDerivWithinAt
        have hy0 : ‖flowMap F_k (hLip k hk_lt) (V.bp k - V.bp k) y_k‖ ≤
            gronwallBound R₀ ((m : ℝ) * L) C₀ (V.bp k) := by
          simpa [sub_self] using hyk_bound
        have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hy0
          (fun s _ ↦ hpiece_sum_norm k hk_lt _) t ⟨hgt.le, le_rfl⟩
        rw [exactSol_eq_piece_flow V hLip hk_lt ⟨hgt.le, ht.2⟩ x₀]
        calc ‖flowMap F_k (hLip k hk_lt) (t - V.bp k) y_k‖
            ≤ gronwallBound (gronwallBound R₀ ((m : ℝ) * L) C₀ (V.bp k))
                ((m : ℝ) * L) C₀ (t - V.bp k) := hgr
          _ = gronwallBound R₀ ((m : ℝ) * L) C₀ t := by
              rw [gronwallBound_add_time]; ring_nf
  set B := max (gronwallBound R₀ ((m : ℝ) * L) C₀ τ)
    (Real.exp (2 * (m : ℝ) * L * τ) * (R₀ + 2 * (m : ℝ) * C₀ * τ))
  set M := L * B + C₀ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ B := le_trans (by positivity) (le_max_right _ _); positivity
  have hexact_ball : ∀ x₀ ∈ Ω, ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖V.exactSol hLip s x₀‖ ≤ B := by
    intro x₀ hx₀ s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) (V.bp V.numPieces) := by rw [V.bp_last]; exact hs
    exact ((hexact_gronwall x₀ hx₀ V.numPieces le_rfl s hs').trans
      (gronwallBound_mono hR0_nonneg hC0_nonneg (mul_nonneg hm_nonneg hL.le) hs.2)).trans
      (le_max_left _ _)
  have hsplit_ball : ∀ n : ℕ, 0 < n → ∀ x₀ ∈ Ω, ∀ k < n, ∀ j ≤ m,
      ‖splitPrefix V.field (τ / n) k j (splitIterate V.field (τ / n) k x₀)‖ ≤ B := by
    intro n hn x₀ hx₀ k hk j hj
    refine (splitIterate_prefix_bound V.field hτ_pos hL.le hR0_nonneg hC0_nonneg hn
      (hR0_bound x₀ hx₀) (fun k' hk' i y ↦ ?_) k hk j hj).trans (le_max_right _ _)
    have hΔt_pos' : 0 < τ / (n : ℝ) := div_pos hτ_pos (Nat.cast_pos.mpr hn)
    exact hfield_norm _ ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk'.le)
      hΔt_pos'.le).trans_eq (mul_div_cancel₀ τ (Nat.cast_ne_zero.mpr hn.ne'))⟩ i y
  let Cerr := Real.exp ((m : ℝ) * L * τ) *
    (2 * (m : ℝ) ^ 2 * L * M * τ + 4 * ((V.numPieces + 1 : ℕ) : ℝ) * (m : ℝ) * M) * τ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Cerr / ε)
  refine ⟨max N₀ 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun n hn x₀ hx₀ ↦ ?_⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let Δt := τ / (n : ℝ)
  have hΔt_pos : 0 < Δt := div_pos hτ_pos hn_real_pos
  have hnΔt : (n : ℝ) * Δt = τ := mul_div_cancel₀ τ hn_real_pos.ne'
  let γ : ℝ → Vec d := fun s ↦ V.exactSol hLip s x₀
  let xk : ℕ → Vec d := fun k ↦ splitIterate V.field Δt k x₀
  let straddle : ℕ → Prop := fun k ↦ ∃ r ≤ V.numPieces,
    V.bp r ∈ Set.Icc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)
  let b : ℕ → ℝ := fun k ↦
    2 * (m : ℝ) ^ 2 * L * M * Δt ^ 2 + if straddle k then 2 * (m : ℝ) * M * Δt else 0
  have hb_nonneg : ∀ k < n, 0 ≤ b k := fun k _ ↦ by dsimp only [b]; split_ifs <;> positivity
  have hstep_err : ∀ k < n,
      ‖γ (((k + 1 : ℕ) : ℝ) * Δt) - xk (k + 1)‖ ≤
        (1 + (m : ℝ) * L * Δt) * ‖γ ((k : ℝ) * Δt) - xk k‖ + b k := by
    intro k hk
    let tk := (k : ℝ) * Δt
    let tk1 := ((k + 1 : ℕ) : ℝ) * Δt
    have htk1_sub : tk1 - tk = Δt := by simp only [tk, tk1, Nat.cast_add, Nat.cast_one]; ring
    have htk_le_tk1 : tk ≤ tk1 := by linarith
    have htk_mem : tk ∈ Set.Icc (0 : ℝ) τ :=
      ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hΔt_pos.le).trans_eq hnΔt⟩
    have htk1_mem : tk1 ∈ Set.Icc (0 : ℝ) τ :=
      ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt_pos.le).trans_eq hnΔt⟩
    obtain ⟨hint_k, heq_k⟩ := exactSol_eq_integral_of_mem_Icc V hLip htk_mem x₀
    obtain ⟨hint_k1, heq_k1⟩ := exactSol_eq_integral_of_mem_Icc V hLip htk1_mem x₀
    have hint_step : IntervalIntegrable
        (fun s ↦ ∑ i : Fin m, V.field i s (γ s)) volume tk tk1 :=
      hint_k1.mono_set (by
        rw [Set.uIcc_of_le htk1_mem.1, Set.uIcc_of_le htk_le_tk1]
        exact Set.Icc_subset_Icc_left htk_mem.1)
    have hγ_diff : γ tk1 - γ tk = ∫ s in tk..tk1, ∑ i : Fin m, V.field i s (γ s) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_k hint_step
      change V.exactSol hLip tk1 x₀ - V.exactSol hLip tk x₀ = _
      rw [heq_k1, heq_k, add_sub_add_left_eq_sub, ← hadd, add_sub_cancel_left]
    let c_step : Vec d := ∑ i : Fin m, V.field i tk (splitPrefix V.field Δt k i.1 (xk k))
    have hxk_diff : xk (k + 1) - xk k = ∫ _ in tk..tk1, c_step := by
      dsimp only [xk]
      rw [splitIterate_succ, splitStep_sub_self_eq_sum V.field Δt k (splitIterate V.field Δt k x₀),
        ← Finset.smul_sum, intervalIntegral.integral_const, htk1_sub]
    have hdiff_eq : γ tk1 - xk (k + 1) = (γ tk - xk k) +
        ∫ s in tk..tk1, ((∑ i : Fin m, V.field i s (γ s)) - c_step) := by
      rw [intervalIntegral.integral_sub hint_step intervalIntegrable_const, ← hγ_diff, ← hxk_diff]
      abel
    have hprefix_sub : ∀ i : Fin m,
        ‖splitPrefix V.field Δt k i.1 (xk k) - xk k‖ ≤ (m : ℝ) * M * Δt := by
      have haux : ∀ j ≤ m, ‖splitPrefix V.field Δt k j (xk k) - xk k‖ ≤ (j : ℝ) * M * Δt := by
        intro j hj; induction j with
        | zero => simp [splitPrefix_zero]
        | succ j ih =>
          have hj_lt : j < m := hj
          rw [splitPrefix_succ V.field Δt k hj_lt (xk k)]
          have hy_ball := hsplit_ball n hn_pos x₀ hx₀ k hk j hj_lt.le
          have hv_le : ‖V.field ⟨j, hj_lt⟩ tk (splitPrefix V.field Δt k j (xk k))‖ ≤ M :=
            (hfield_norm tk htk_mem ⟨j, hj_lt⟩ _).trans
              (by linarith [mul_le_mul_of_nonneg_left hy_ball hL.le])
          rw [show splitPrefix V.field Δt k j (xk k) +
              Δt • V.field ⟨j, hj_lt⟩ tk (splitPrefix V.field Δt k j (xk k)) - xk k =
            (splitPrefix V.field Δt k j (xk k) - xk k) +
              Δt • V.field ⟨j, hj_lt⟩ tk (splitPrefix V.field Δt k j (xk k)) by abel]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hΔt_pos.le, Nat.cast_succ]
          linarith [ih hj_lt.le, mul_le_mul_of_nonneg_left hv_le hΔt_pos.le]
      intro i
      exact (haux i.1 i.2.le).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.le) hM_pos.le) hΔt_pos.le)
    have hintegrand_bound : ∀ s ∈ Set.Icc tk tk1,
        ‖(∑ i : Fin m, V.field i s (γ s)) - c_step‖ ≤
          (m : ℝ) * L * ‖γ tk - xk k‖ +
            (2 * (m : ℝ) ^ 2 * L * M * Δt + if straddle k then 2 * (m : ℝ) * M else 0) := by
      intro s hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) τ := ⟨htk_mem.1.trans hs.1, hs.2.trans htk1_mem.2⟩
      have hγ_s_ball : ‖γ s‖ ≤ B := hexact_ball x₀ hx₀ s hs_mem
      have hγ_diff_s : ‖γ s - γ tk‖ ≤ (m : ℝ) * M * Δt := by
        obtain ⟨hint_s, heq_s⟩ := exactSol_eq_integral_of_mem_Icc V hLip hs_mem x₀
        have hint_tks : IntervalIntegrable
            (fun u ↦ ∑ j : Fin m, V.field j u (γ u)) volume tk s :=
          hint_s.mono_set (by
            rw [Set.uIcc_of_le hs_mem.1, Set.uIcc_of_le hs.1]
            exact Set.Icc_subset_Icc_left htk_mem.1)
        have hγ_tks : γ s - γ tk = ∫ u in tk..s, ∑ j : Fin m, V.field j u (γ u) := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals hint_k hint_tks
          change V.exactSol hLip s x₀ - V.exactSol hLip tk x₀ = _
          rw [heq_s, heq_k, add_sub_add_left_eq_sub, ← hadd, add_sub_cancel_left]
        rw [hγ_tks]
        have hnorm_u : ∀ u ∈ Set.uIoc tk s, ‖∑ j : Fin m, V.field j u (γ u)‖ ≤ (m : ℝ) * M := by
          intro u hu; rw [Set.uIoc_of_le hs.1] at hu
          have hu_mem : u ∈ Set.Icc (0 : ℝ) τ := ⟨htk_mem.1.trans hu.1.le, hu.2.trans hs_mem.2⟩
          calc ‖∑ j : Fin m, V.field j u (γ u)‖
              ≤ ∑ _ : Fin m, M := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
                  (hfield_norm u hu_mem j _).trans (by
                    linarith [mul_le_mul_of_nonneg_left (hexact_ball x₀ hx₀ u hu_mem) hL.le]))
            _ = (m : ℝ) * M := by simp
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hnorm_u).trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
      have hterm : ∀ i : Fin m,
          ‖V.field i s (γ s) - V.field i tk (splitPrefix V.field Δt k i.1 (xk k))‖ ≤
            L * ‖γ tk - xk k‖ +
              (2 * (m : ℝ) * L * M * Δt + if straddle k then 2 * M else 0) := by
        intro i
        have htime_diff : ‖V.field i s (γ s) - V.field i tk (γ s)‖ ≤
            if straddle k then 2 * M else 0 := by
          by_cases hstr : straddle k
          · rw [ite_eq_left hstr]
            have h1 : ‖V.field i s (γ s)‖ ≤ M := (hfield_norm s hs_mem i _).trans
              (by linarith [mul_le_mul_of_nonneg_left hγ_s_ball hL.le])
            have h2 : ‖V.field i tk (γ s)‖ ≤ M := (hfield_norm tk htk_mem i _).trans
              (by linarith [mul_le_mul_of_nonneg_left hγ_s_ball hL.le])
            linarith [norm_sub_le (V.field i s (γ s)) (V.field i tk (γ s))]
          · rw [ite_eq_right hstr]
            obtain ⟨r, hr, htk_oo, htk1_oo⟩ := eq_piece_of_not_straddle V htk_mem.1
              htk_le_tk1 htk1_mem.2 (fun r hr hmem ↦ hstr ⟨r, hr, hmem⟩)
            rw [V.eq_piece_on r hr s ⟨htk_oo.1.trans_le hs.1, hs.2.trans_lt htk1_oo.2⟩ i,
              V.eq_piece_on r hr tk htk_oo i, sub_self, norm_zero]
        have hspace1 := (hfield_lip tk htk_mem i (γ s) (γ tk)).trans
          (mul_le_mul_of_nonneg_left hγ_diff_s hL.le)
        have hspace2 := hfield_lip tk htk_mem i (γ tk) (xk k)
        have hspace3 : ‖V.field i tk (xk k) -
            V.field i tk (splitPrefix V.field Δt k i.1 (xk k))‖ ≤ L * ((m : ℝ) * M * Δt) := by
          refine (hfield_lip tk htk_mem i _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
          rw [norm_sub_rev]; exact hprefix_sub i
        have htri : ‖V.field i s (γ s) - V.field i tk (splitPrefix V.field Δt k i.1 (xk k))‖ ≤
            ‖V.field i s (γ s) - V.field i tk (γ s)‖ +
              (‖V.field i tk (γ s) - V.field i tk (γ tk)‖ +
                (‖V.field i tk (γ tk) - V.field i tk (xk k)‖ +
                  ‖V.field i tk (xk k) -
                    V.field i tk (splitPrefix V.field Δt k i.1 (xk k))‖)) := by
          rw [show V.field i s (γ s) - V.field i tk (splitPrefix V.field Δt k i.1 (xk k)) =
            (V.field i s (γ s) - V.field i tk (γ s)) +
              ((V.field i tk (γ s) - V.field i tk (γ tk)) +
                ((V.field i tk (γ tk) - V.field i tk (xk k)) +
                  (V.field i tk (xk k) -
                    V.field i tk (splitPrefix V.field Δt k i.1 (xk k))))) by abel]
          exact (norm_add_le _ _).trans (add_le_add le_rfl
            ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))
        linarith
      calc ‖(∑ i : Fin m, V.field i s (γ s)) - c_step‖
          = ‖∑ i : Fin m,
              (V.field i s (γ s) - V.field i tk (splitPrefix V.field Δt k i.1 (xk k)))‖ := by
            simp only [c_step, Finset.sum_sub_distrib]
        _ ≤ ∑ _ : Fin m, (L * ‖γ tk - xk k‖ +
              (2 * (m : ℝ) * L * M * Δt + if straddle k then 2 * M else 0)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
        _ = (m : ℝ) * L * ‖γ tk - xk k‖ +
              (2 * (m : ℝ) ^ 2 * L * M * Δt + if straddle k then 2 * (m : ℝ) * M else 0) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            split_ifs <;> ring
    have hint_bound : ‖∫ s in tk..tk1, ((∑ i : Fin m, V.field i s (γ s)) - c_step)‖ ≤
        ((m : ℝ) * L * ‖γ tk - xk k‖ +
          (2 * (m : ℝ) ^ 2 * L * M * Δt + if straddle k then 2 * (m : ℝ) * M else 0)) * Δt := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
        (by rw [htk1_sub, abs_of_pos hΔt_pos])
      rw [Set.uIoc_of_le htk_le_tk1] at hs; exact hintegrand_bound s ⟨hs.1.le, hs.2⟩
    rw [hdiff_eq]
    refine (norm_add_le _ _).trans (le_trans (add_le_add le_rfl hint_bound) ?_)
    dsimp only [b]; split_ifs at hint_bound ⊢ <;> linarith
  have he0 : ‖γ ((0 : ℕ) * Δt) - xk 0‖ = 0 := by simp [γ, xk, V.exactSol_zero]
  have hgr_disc := discrete_gronwall_le (A := (m : ℝ) * L * Δt) (by positivity)
    (e := fun k ↦ ‖γ ((k : ℝ) * Δt) - xk k‖) (b := b) (by rw [he0]) hb_nonneg hstep_err
  rw [he0, zero_add] at hgr_disc
  have hsum_b : ∑ k ∈ Finset.range n, b k ≤
      (2 * (m : ℝ) ^ 2 * L * M * τ + 4 * ((V.numPieces + 1 : ℕ) : ℝ) * (m : ℝ) * M) * Δt := by
    have hcard_real : (((Finset.range n).filter straddle).card : ℝ) ≤
        2 * ((V.numPieces + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_grid_straddle_le (q := V.numPieces) (n := n) (bp := V.bp) hΔt_pos
    calc ∑ k ∈ Finset.range n, b k
        = (n : ℝ) * (2 * (m : ℝ) ^ 2 * L * M * Δt ^ 2) +
            (((Finset.range n).filter straddle).card : ℝ) * (2 * (m : ℝ) * M * Δt) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (m : ℝ) ^ 2 * L * M * τ * Δt +
            (2 * ((V.numPieces + 1 : ℕ) : ℝ)) * (2 * (m : ℝ) * M * Δt) := by
          rw [show (n : ℝ) * (2 * (m : ℝ) ^ 2 * L * M * Δt ^ 2) =
            2 * (m : ℝ) ^ 2 * L * M * ((n : ℝ) * Δt) * Δt by ring, hnΔt]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard_real (by positivity))
      _ = (2 * (m : ℝ) ^ 2 * L * M * τ + 4 * ((V.numPieces + 1 : ℕ) : ℝ) * (m : ℝ) * M) * Δt := by
          ring
  have hfinal : ‖γ ((n : ℝ) * Δt) - xk n‖ ≤ Cerr / (n : ℝ) := by
    have hexp_eq : Real.exp ((n : ℝ) * ((m : ℝ) * L * Δt)) = Real.exp ((m : ℝ) * L * τ) := by
      congr 1; rw [show (n : ℝ) * ((m : ℝ) * L * Δt) = (m : ℝ) * L * ((n : ℝ) * Δt) by ring, hnΔt]
    refine hgr_disc.trans ?_
    rw [hexp_eq]
    exact (mul_le_mul_of_nonneg_left hsum_b (Real.exp_pos _).le).trans_eq
      (by simp only [Cerr, Δt]; ring)
  have hCerr_le : Cerr / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hn_real_pos]
    have hgt : Cerr / ε < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
    linarith [(div_lt_iff₀ hε).mp hgt]
  simpa only [γ, xk, hnΔt] using hfinal.trans hCerr_le

/-! ### Lemma 6: Lie–Trotter product approximation for nonnegative sums -/

private noncomputable def trotterPrefix {d m : ℕ} (g : Fin m → Vec d → Vec d)
    (hg : ∀ i : Fin m, IsGloballyLipschitz (g i)) (Δt : ℝ) (j : ℕ) (x : Vec d) : Vec d :=
  finFoldPrefix (fun i y ↦ flowMap (g i) (hg i) Δt y) j x

private lemma trotterPrefix_zero {d m : ℕ} (g : Fin m → Vec d → Vec d)
    (hg : ∀ i : Fin m, IsGloballyLipschitz (g i)) (Δt : ℝ) (x : Vec d) :
    trotterPrefix g hg Δt 0 x = x := rfl

private lemma trotterPrefix_succ {d m : ℕ} (g : Fin m → Vec d → Vec d)
    (hg : ∀ i : Fin m, IsGloballyLipschitz (g i)) (Δt : ℝ) {j : ℕ} (hj : j < m) (x : Vec d) :
    trotterPrefix g hg Δt (j + 1) x =
      flowMap (g ⟨j, hj⟩) (hg ⟨j, hj⟩) Δt (trotterPrefix g hg Δt j x) :=
  finFoldPrefix_succ_of_lt _ hj x

private lemma trotterPrefix_full {d m : ℕ} (g : Fin m → Vec d → Vec d)
    (hg : ∀ i : Fin m, IsGloballyLipschitz (g i)) (Δt : ℝ) (x : Vec d) :
    trotterPrefix g hg Δt m x =
      (List.finRange m).foldl (fun y i ↦ flowMap (g i) (hg i) Δt y) x :=
  finFoldPrefix_full _ x

/-- Lie–Trotter product approximation for nonnegative linear combinations of vector fields in a
control family (`root.tex`, Lemma 6). -/
theorem flow_sum_approx {d : ℕ} {F : ControlFamily d} (hFLip : F.IsLipschitz)
    (m : ℕ) (f : Fin m → Vec d → Vec d) (hfF : ∀ i : Fin m, f i ∈ F)
    (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 ≤ a i)
    {τ : ℝ} (hτ : 0 ≤ τ) {Ω : Set (Vec d)} (hΩ : IsCompact Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ ∈ flowHypothesisSpace F,
      ∀ x ∈ Ω, ‖flowMap (fun x ↦ ∑ i : Fin m, a i • f i x)
        (isGloballyLipschitz_sum_smul hFLip hfF a) τ x - Φ x‖ ≤ ε := by
  have hFLip' : ∀ h ∈ F, IsGloballyLipschitz h := ControlFamily.isLipschitz_iff.mp hFLip
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · exact ⟨id, id_mem_flowHypothesisSpace F, fun _ hx ↦ hx.elim⟩
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · refine ⟨id, id_mem_flowHypothesisSpace F, fun x _ ↦ ?_⟩
    rw [flowMap_zero, id_eq, sub_self, norm_zero]; exact hε.le
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨id, id_mem_flowHypothesisSpace F, fun x _ ↦ ?_⟩
    have h0 : (fun x : Vec d ↦ ∑ i : Fin 0, a i • f i x) = fun _ ↦ 0 := by ext y; simp
    have hzero_lip : IsGloballyLipschitz (fun _ : Vec d ↦ (0 : Vec d)) := by
      simpa [h0] using isGloballyLipschitz_sum_smul hFLip hfF a
    have heq : flowMap (fun x : Vec d ↦ ∑ i : Fin 0, a i • f i x)
        (isGloballyLipschitz_sum_smul hFLip hfF a) τ x =
        flowMap (fun _ : Vec d ↦ (0 : Vec d)) hzero_lip τ x := by congr 1
    rw [heq, flowMap_zero_vec, id_eq, sub_self, norm_zero]; exact hε.le
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  let g : Fin m → Vec d → Vec d := fun i x ↦ a i • f i x
  have hf_ex : ∀ i : Fin m, ∃ K : ℝ≥0, LipschitzWith K (f i) :=
    fun i ↦ isGloballyLipschitz_iff.mp (hFLip' (f i) (hfF i))
  choose K hK using hf_ex
  set L : ℝ := 1 + ∑ i : Fin m, a i * (K i : ℝ)
  have hL_pos : 0 < L := by
    linarith [show 0 ≤ ∑ i : Fin m, a i * (K i : ℝ) from
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (NNReal.coe_nonneg _)]
  have hg_lip : ∀ i : Fin m, LipschitzWith L.toNNReal (g i) := by
    intro i; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL_pos.le]
    have h1 := (hK i).dist_le_mul x y; rw [dist_eq_norm, dist_eq_norm] at h1
    have hle : a i * (K i : ℝ) ≤ L := by
      linarith [Finset.single_le_sum (f := fun j ↦ a j * (K j : ℝ))
        (fun _ _ ↦ mul_nonneg (ha _) (NNReal.coe_nonneg _)) (Finset.mem_univ i)]
    calc ‖g i x - g i y‖ = a i * ‖f i x - f i y‖ := by
            simp only [g, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i)]
      _ ≤ (a i * (K i : ℝ)) * ‖x - y‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (ha i)
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  let hgLip : ∀ i : Fin m, IsGloballyLipschitz (g i) :=
    fun i ↦ isGloballyLipschitz_iff.mpr ⟨_, hg_lip i⟩
  let V := PiecewiseConstVectorField.ofAutonomous g hτ_pos.le
  obtain ⟨N₁, _, hsplit_conv⟩ := splitting_method_convergence hτ_pos.le hL_pos V
    (fun r _ i ↦ by simpa [V] using hg_lip i) hΩ (half_pos hε)
  have hR0_comp : IsCompact (norm '' Ω) := hΩ.image continuous_norm
  set R₀ := sSup (norm '' Ω)
  have hR0_bound : ∀ x₀ ∈ Ω, ‖x₀‖ ≤ R₀ := fun x₀ hx₀ ↦
    le_csSup hR0_comp.bddAbove (mem_image_of_mem _ hx₀)
  obtain ⟨x_init, hx_init⟩ := hΩne
  have hR0_nonneg : 0 ≤ R₀ := (norm_nonneg x_init).trans (hR0_bound x_init hx_init)
  set C₀ := ∑ i : Fin m, ‖g i 0‖
  have hC0_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hg_norm : ∀ i : Fin m, ∀ y : Vec d, ‖g i y‖ ≤ L * ‖y‖ + C₀ := by
    intro i y
    have h1 := (hg_lip i).dist_le_mul y 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero, Real.coe_toNNReal L hL_pos.le] at h1
    have h2 : ‖g i 0‖ ≤ C₀ :=
      Finset.single_le_sum (f := fun j ↦ ‖g j 0‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    rw [← sub_add_cancel (g i y) (g i 0)]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  set B := Real.exp (2 * (m : ℝ) * L * τ) * (R₀ + 2 * (m : ℝ) * C₀ * τ)
  set M := L * B + C₀ + 1
  have hM_pos : 0 < M := by positivity
  let Ψ : ℕ → Vec d → Vec d := fun n ↦
    composeList ((List.finRange m).reverse.map
      (fun i ↦ flowMap (f i) (hFLip' (f i) (hfF i)) (a i * (τ / (n : ℝ)))))
  have hΨ_mem : ∀ n : ℕ, 0 < n → (Ψ n)^[n] ∈ flowHypothesisSpace F := by
    intro n _
    refine iterate_mem_flowHypothesisSpace (composeList_mem_flowHypothesisSpace _ fun h hh ↦ ?_) n
    rw [List.mem_map] at hh; obtain ⟨i, _, rfl⟩ := hh
    exact flowMap_mem_flowHypothesisSpace (hfF i) (hFLip' (f i) (hfF i))
      (mul_nonneg (ha i) (div_nonneg hτ_pos.le (Nat.cast_nonneg n)))
  have hΨ_eq_foldl : ∀ n : ℕ, ∀ x : Vec d,
      Ψ n x = (List.finRange m).foldl (fun y i ↦ flowMap (g i) (hgLip i) (τ / (n : ℝ)) y) x := by
    intro n x; dsimp only [Ψ]; rw [composeList_reverse_map]; congr 1; funext y i
    exact (flowMap_smul_time (hFLip' (f i) (hfF i)) (hgLip i) (τ / (n : ℝ)) y).symm
  let Ctrot := Real.exp ((m : ℝ) * L * τ) *
    ((m : ℝ) * L * M * Real.exp (L * τ) * Real.exp ((m : ℝ) * L * τ) * τ) * τ
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Ctrot / (ε / 2))
  let n := max N₁ (max N₂ 1)
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ _).trans (le_max_right _ _))
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let Δt := τ / (n : ℝ)
  have hΔt_pos : 0 < Δt := div_pos hτ_pos hn_real_pos
  have hnΔt : (n : ℝ) * Δt = τ := mul_div_cancel₀ τ hn_real_pos.ne'
  have hΔt_le_τ : Δt ≤ τ := div_le_self hτ_pos.le (Nat.one_le_cast.mpr hn_pos)
  have hsplit_ball : ∀ x₀ ∈ Ω, ∀ k < n, ∀ j ≤ m,
      ‖splitPrefix (fun i _ ↦ g i) Δt k j (splitIterate (fun i _ ↦ g i) Δt k x₀)‖ ≤ B :=
    fun x₀ hx₀ ↦ splitIterate_prefix_bound (fun i _ ↦ g i) hτ_pos hL_pos.le hR0_nonneg hC0_nonneg
      hn_pos (hR0_bound x₀ hx₀) (fun _ _ ↦ hg_norm)
  have hlocal_substep : ∀ (i : Fin m) (z : Vec d), ‖z‖ ≤ B →
      ‖flowMap (g i) (hgLip i) Δt z - (z + Δt • g i z)‖ ≤ L * M * Real.exp (L * τ) * Δt ^ 2 := by
    intro i z hzB
    have hgz : ‖g i z‖ ≤ M :=
      (hg_norm i z).trans (by linarith [mul_le_mul_of_nonneg_left hzB hL_pos.le])
    have hint1 : IntervalIntegrable (fun s ↦ g i (flowMap (g i) (hgLip i) s z)) volume 0 Δt :=
      ((hg_lip i).continuous.comp
        (continuous_flowMap_time (g i) (hgLip i) z)).intervalIntegrable _ _
    have hsub_int : flowMap (g i) (hgLip i) Δt z - (z + Δt • g i z) =
        ∫ s in (0 : ℝ)..Δt, (g i (flowMap (g i) (hgLip i) s z) - g i z) := by
      rw [flowMap_eq_add_integral (g i) (hgLip i) z Δt, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub hint1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]
    rw [hsub_int]
    have hnorm_s : ∀ s ∈ Set.uIoc (0 : ℝ) Δt,
        ‖g i (flowMap (g i) (hgLip i) s z) - g i z‖ ≤ L * M * Real.exp (L * τ) * Δt := by
      intro s hs; rw [Set.uIoc_of_le hΔt_pos.le] at hs
      have h1 := (hg_lip i).dist_le_mul (flowMap (g i) (hgLip i) s z) z
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL_pos.le] at h1
      have h2 := norm_flowMap_sub_self_le hL_pos.le (hg_lip i) z hs.1.le
      have h3 : ‖g i z‖ * s * Real.exp (L * s) ≤ M * Δt * Real.exp (L * τ) :=
        mul_le_mul (mul_le_mul hgz hs.2 hs.1.le hM_pos.le)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hΔt_le_τ) hL_pos.le))
          (Real.exp_pos _).le (mul_nonneg hM_pos.le hΔt_pos.le)
      exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) hL_pos.le).trans_eq (by ring))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hnorm_s).trans_eq ?_
    rw [sub_zero, abs_of_pos hΔt_pos]; ring
  have hstep_trotter : ∀ z₁ z₂ : Vec d, ∀ k < n,
      (∀ j ≤ m, ‖splitPrefix (fun i _ ↦ g i) Δt k j z₂‖ ≤ B) →
      ‖Ψ n z₁ - splitStep (fun i _ ↦ g i) Δt k z₂‖ ≤
        Real.exp ((m : ℝ) * L * Δt) * ‖z₁ - z₂‖ +
          (m : ℝ) * L * M * Real.exp (L * τ) * Real.exp ((m : ℝ) * L * Δt) * Δt ^ 2 := by
    intro z₁ z₂ k _ hz₂_ball
    rw [hΨ_eq_foldl n z₁, ← trotterPrefix_full, ← splitPrefix_full]
    have haux : ∀ j ≤ m,
        ‖trotterPrefix g hgLip Δt j z₁ - splitPrefix (fun i _ ↦ g i) Δt k j z₂‖ ≤
          Real.exp ((j : ℝ) * L * Δt) * ‖z₁ - z₂‖ +
            (j : ℝ) * L * M * Real.exp (L * τ) * Real.exp ((j : ℝ) * L * Δt) * Δt ^ 2 := by
      intro j hj; induction j with
      | zero => simp [trotterPrefix_zero, splitPrefix_zero]
      | succ j ih =>
        have hj_lt : j < m := hj
        rw [trotterPrefix_succ g hgLip Δt hj_lt, splitPrefix_succ (fun i _ ↦ g i) Δt k hj_lt]
        let p₁ := trotterPrefix g hgLip Δt j z₁
        let p₂ := splitPrefix (fun i _ ↦ g i) Δt k j z₂
        have hflow_lip : ‖flowMap (g ⟨j, hj_lt⟩) (hgLip ⟨j, hj_lt⟩) Δt p₁ -
            flowMap (g ⟨j, hj_lt⟩) (hgLip ⟨j, hj_lt⟩) Δt p₂‖ ≤ Real.exp (L * Δt) * ‖p₁ - p₂‖ := by
          have hl :=
            (lipschitzWith_flowMap (hgLip ⟨j, hj_lt⟩) (hg_lip ⟨j, hj_lt⟩) Δt).dist_le_mul p₁ p₂
          rwa [dist_eq_norm, dist_eq_norm, abs_of_pos hΔt_pos, Real.coe_toNNReal L hL_pos.le,
            Real.coe_toNNReal _ (Real.exp_pos _).le] at hl
        have hloc := hlocal_substep ⟨j, hj_lt⟩ p₂ (hz₂_ball j hj_lt.le)
        have hloc_le : L * M * Real.exp (L * τ) * Δt ^ 2 ≤
            L * M * Real.exp (L * τ) * Real.exp (((j + 1 : ℕ) : ℝ) * L * Δt) * Δt ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left
            (Real.one_le_exp (show 0 ≤ (((j + 1 : ℕ) : ℝ) * L * Δt) by positivity))
            (show 0 ≤ L * M * Real.exp (L * τ) * Δt ^ 2 by positivity)
          linarith
        rw [← sub_add_sub_cancel (flowMap (g ⟨j, hj_lt⟩) (hgLip ⟨j, hj_lt⟩) Δt p₁)
          (flowMap (g ⟨j, hj_lt⟩) (hgLip ⟨j, hj_lt⟩) Δt p₂)]
        refine (norm_add_le _ _).trans ((add_le_add hflow_lip hloc).trans
          ((add_le_add (mul_le_mul_of_nonneg_left (ih hj_lt.le) (Real.exp_pos _).le)
            hloc_le).trans_eq ?_))
        rw [Nat.cast_succ, show ((j : ℝ) + 1) * L * Δt = L * Δt + (j : ℝ) * L * Δt by ring,
          Real.exp_add]; ring
    exact haux m le_rfl
  refine ⟨(Ψ n)^[n], hΨ_mem n hn_pos, fun x₀ hx₀ ↦ ?_⟩
  have h1 : ‖flowMap (fun x ↦ ∑ i : Fin m, a i • f i x)
      (isGloballyLipschitz_sum_smul hFLip hfF a) τ x₀ -
      splitIterate (fun i _ ↦ g i) Δt n x₀‖ ≤ ε / 2 := by
    have heq_V := PiecewiseConstVectorField.exactSol_ofAutonomous g hτ_pos.le
      (fun r _ ↦ isGloballyLipschitz_sum_fin _ fun i ↦
        isGloballyLipschitz_iff.mpr ⟨_, by simpa [V] using hg_lip i⟩)
      (isGloballyLipschitz_sum_smul hFLip hfF a) x₀
    have hVfield : V.field = fun i _ ↦ g i := rfl
    rw [← heq_V, ← hVfield]; exact hsplit_conv n (le_max_left _ _) x₀ hx₀
  let b_tr := (m : ℝ) * L * M * Real.exp (L * τ) * Real.exp ((m : ℝ) * L * Δt) * Δt ^ 2
  have hiter_tr : ∀ k ≤ n,
      ‖(Ψ n)^[k] x₀ - splitIterate (fun i _ ↦ g i) Δt k x₀‖ ≤
        Real.exp ((k : ℝ) * ((m : ℝ) * L * Δt)) * ((k : ℝ) * b_tr) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < n := hk
      rw [Function.iterate_succ_apply', splitIterate_succ]
      have hst := hstep_trotter ((Ψ n)^[k] x₀) (splitIterate (fun i _ ↦ g i) Δt k x₀) k hk_lt
        (hsplit_ball x₀ hx₀ k hk_lt)
      have hexp1 := le_mul_of_one_le_left (show 0 ≤ b_tr by positivity)
        (Real.one_le_exp (show 0 ≤ (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L * Δt)) by positivity))
      refine hst.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (ih hk_lt.le) (Real.exp_pos _).le) hexp1).trans_eq ?_)
      rw [Nat.cast_succ, show ((k : ℝ) + 1) * ((m : ℝ) * L * Δt) =
        (m : ℝ) * L * Δt + (k : ℝ) * ((m : ℝ) * L * Δt) by ring, Real.exp_add]; ring
  have h2 : ‖(Ψ n)^[n] x₀ - splitIterate (fun i _ ↦ g i) Δt n x₀‖ ≤ ε / 2 := by
    have hexp_n : Real.exp ((n : ℝ) * ((m : ℝ) * L * Δt)) = Real.exp ((m : ℝ) * L * τ) := by
      congr 1; rw [show (n : ℝ) * ((m : ℝ) * L * Δt) = (m : ℝ) * L * ((n : ℝ) * Δt) by ring, hnΔt]
    have hexp_dt : Real.exp ((m : ℝ) * L * Δt) ≤ Real.exp ((m : ℝ) * L * τ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΔt_le_τ (mul_nonneg hm_nonneg hL_pos.le))
    have hnb : (n : ℝ) * b_tr ≤
        ((m : ℝ) * L * M * Real.exp (L * τ) * Real.exp ((m : ℝ) * L * τ) * τ) * Δt := by
      rw [show (n : ℝ) * b_tr = ((m : ℝ) * L * M * Real.exp (L * τ) *
        Real.exp ((m : ℝ) * L * Δt) * ((n : ℝ) * Δt)) * Δt by simp only [b_tr]; ring, hnΔt]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_dt (by positivity)) hτ_pos.le) hΔt_pos.le
    have hbound_n : Real.exp ((n : ℝ) * ((m : ℝ) * L * Δt)) * ((n : ℝ) * b_tr) ≤
        Ctrot / (n : ℝ) := by
      rw [hexp_n]
      exact (mul_le_mul_of_nonneg_left hnb (Real.exp_pos _).le).trans_eq
        (by simp only [Ctrot, Δt]; ring)
    have hCtrot_le : Ctrot / (n : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hn_real_pos]
      have hgt : Ctrot / (ε / 2) < (n : ℝ) :=
        lt_of_lt_of_le hN₂ (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
      linarith [(div_lt_iff₀ (half_pos hε)).mp hgt]
    exact ((hiter_tr n le_rfl).trans hbound_n).trans hCtrot_le
  rw [← sub_add_sub_cancel (flowMap _ (isGloballyLipschitz_sum_smul hFLip hfF a) τ x₀)
    (splitIterate (fun i _ ↦ g i) Δt n x₀) ((Ψ n)^[n] x₀)]
  exact ((norm_add_le _ _).trans (add_le_add h1
    (by rw [norm_sub_rev]; exact h2))).trans_eq (add_halves ε)

end Papers.arxiv_2312_12903
