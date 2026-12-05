module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.DirichletOrdered
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Half-Plane L-Function Bounds and Multivariate Meromorphy Infrastructure

Reusable several-complex-variables meromorphy criteria and right-half-plane analytic number theory
bounds in Lean with standard axioms:

1. **Multivariate meromorphy on $\mathbb{C} \times \mathbb{C}$ and pole propagation**:
   local holomorphic quotient meromorphy `IsMeromorphicOn`, quotient introduction rules
   `isMeromorphicOn_of_quotient` and `isMeromorphicOn_of_quotient_open`, coordinate-swap invariance,
   and the polydisc pole-propagation theorem `IsMeromorphicOn.no_dense_imag_poles` ruling out
   meromorphic extensions to all of $\mathbb{C} \times \mathbb{C}$ when simple poles along
   $\{s_2 = z_k\}$ for all sufficiently large real $s_1$ (outside a countable set) accumulate at
   $0$ from $\mathbb{C} \setminus \{0\}$.
2. **Nonvanishing on $\mathrm{Re}(s) = 0$**:
   `riemannZeta_ne_zero_of_re_eq_zero` and `LFunction_ne_zero_of_re_eq_zero` via the completed
   functional equations and $\mathrm{Re}(s) \ge 1$ nonvanishing.
3. **Prime-power separation and Euler-factor lower bounds**:
   explicit lower bounds for $\lvert 1 - p^{-2(\sigma + i\pi / \log p_0)} \rvert$ and
   $\lvert 1 \pm p^{-(\sigma + i\pi / \log p_0)} \rvert$ across distinct primes $p \ne p_0$ and
   $\sigma \ge 0$, together with $2^{-i\pi / \log p} \ne \pm 1$ (`two_cpow_ne_pm_one`).
4. **Right-half-plane Dirichlet $L$-function growth bounds**:
   explicit Abel-summation and Pólya–Vinogradov bounds on $\{\mathrm{Re}(s) > 0\}$ for
   non-principal Dirichlet characters (`norm_LFunction_le_of_re_pos`), together with uniform compact
   bounds for $(s - 1)\,\zeta(s)$ and $(s - 1)\,L(s, \chi)$.

## Main declarations

- `Papers.arxiv_2309_05861.IsMeromorphicOn`,
  `Papers.arxiv_2309_05861.isMeromorphicOn_of_quotient`,
  `Papers.arxiv_2309_05861.isMeromorphicOn_of_quotient_open`,
  `Papers.arxiv_2309_05861.IsMeromorphicOn.no_dense_imag_poles`,
  `Papers.arxiv_2309_05861.IsMeromorphicOn.no_dense_imag_poles_seq`
- `Papers.arxiv_2309_05861.riemannZeta_ne_zero_of_re_eq_zero`,
  `Papers.arxiv_2309_05861.LFunction_ne_zero_of_re_eq_zero`
- `Papers.arxiv_2309_05861.two_cpow_ne_pm_one`,
  `Papers.arxiv_2309_05861.norm_one_sub_prime_cpow_neg_two_ge`,
  `Papers.arxiv_2309_05861.norm_one_sub_prime_cpow_neg_ge`,
  `Papers.arxiv_2309_05861.norm_one_add_prime_cpow_neg_ge`
- `Papers.arxiv_2309_05861.norm_LFunction_le_of_re_pos`,
  `Papers.arxiv_2309_05861.exists_bound_sub_one_mul_riemannZeta_on_isCompact`,
  `Papers.arxiv_2309_05861.exists_bound_sub_one_mul_LFunction_on_isCompact`
-/

@[expose] public section

open Complex Filter Finset Metric Set
open scoped Topology

namespace Papers.arxiv_2309_05861

/-! ### 1. Multivariate Meromorphy on `ℂ × ℂ` and Polydisc Pole Propagation -/

section Meromorphy

/-- A function `f : ℂ × ℂ → ℂ` is meromorphic on `U ⊆ ℂ × ℂ` if every point of `U` has an open
connected neighborhood `V ⊆ U` on which `f` agrees away from `{h = 0}` with a quotient `g / h` of
complex-analytic functions with `h` not identically zero on `V`. -/
def IsMeromorphicOn (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∀ z ∈ U, ∃ V, IsOpen V ∧ IsConnected V ∧ z ∈ V ∧ V ⊆ U ∧
    ∃ g h : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ AnalyticOnNhd ℂ h V ∧
      (∃ w ∈ V, h w ≠ 0) ∧ ∀ w ∈ V, h w ≠ 0 → f w = g w / h w

/-- Definitional unfolding of `IsMeromorphicOn`. -/
theorem isMeromorphicOn_def (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) :
    IsMeromorphicOn f U ↔
      ∀ z ∈ U, ∃ V, IsOpen V ∧ IsConnected V ∧ z ∈ V ∧ V ⊆ U ∧
        ∃ g h : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ AnalyticOnNhd ℂ h V ∧
          (∃ w ∈ V, h w ≠ 0) ∧ ∀ w ∈ V, h w ≠ 0 → f w = g w / h w :=
  Iff.rfl

private lemma nonempty_open_exists_ne_zero_of_analyticOnNhd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V W : Set E} {φ : E → ℂ}
    (hV_conn : IsConnected V) (hφ : AnalyticOnNhd ℂ φ V) (h_ne : ∃ w ∈ V, φ w ≠ 0)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hWV : W ⊆ V) :
    ∃ w ∈ W, φ w ≠ 0 := by
  by_contra! hzero
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hev : φ =ᶠ[𝓝 w₀] 0 := eventually_of_mem (hW_open.mem_nhds hw₀) hzero
  have hvan := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn.isPreconnected
    (hWV hw₀) hev
  obtain ⟨w, hwV, hφw⟩ := h_ne
  exact hφw (hvan hwV)

/-- Restriction of multivariate meromorphy to an open subset. -/
theorem IsMeromorphicOn.mono {f : ℂ × ℂ → ℂ} {U V : Set (ℂ × ℂ)}
    (hf : IsMeromorphicOn f U) (hV_open : IsOpen V) (hVU : V ⊆ U) :
    IsMeromorphicOn f V := by
  intro z hzV
  obtain ⟨W, hW_open, hW_conn, hzW, _, g, h, hg, hh, hne, heq⟩ := hf z (hVU hzV)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW_open.inter hV_open) z ⟨hzW, hzV⟩
  have hB_open : IsOpen (Metric.ball z r) := Metric.isOpen_ball
  have hB_ne : (Metric.ball z r).Nonempty := Metric.nonempty_ball.mpr hr
  have hB_conn : IsConnected (Metric.ball z r) := (convex_ball z r).isConnected hB_ne
  have hBW : Metric.ball z r ⊆ W := hball.trans inter_subset_left
  have hBV : Metric.ball z r ⊆ V := hball.trans inter_subset_right
  refine ⟨Metric.ball z r, hB_open, hB_conn, Metric.mem_ball_self hr, hBV, g, h,
    hg.mono hBW, hh.mono hBW,
    nonempty_open_exists_ne_zero_of_analyticOnNhd hW_conn hh hne hB_open hB_ne hBW,
    fun w hw ↦ heq w (hBW hw)⟩

/-- Pointwise agreement on `U` preserves `IsMeromorphicOn`. -/
theorem IsMeromorphicOn.congr {f₁ f₂ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf : IsMeromorphicOn f₁ U) (h : Set.EqOn f₁ f₂ U) : IsMeromorphicOn f₂ U := by
  intro z hz
  obtain ⟨V, hV_open, hV_conn, hzV, hVU, g, denom, hg, hdenom, hne, heq⟩ := hf z hz
  exact ⟨V, hV_open, hV_conn, hzV, hVU, g, denom, hg, hdenom, hne,
    fun w hw hd ↦ (h (hVU hw)).symm.trans (heq w hw hd)⟩

/-- A quotient `g / h` of analytic functions on a connected open set `U ⊆ ℂ × ℂ` with `h ≢ 0`
is meromorphic on `U`. -/
theorem isMeromorphicOn_of_quotient {g h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U) (h_ne : ∃ w ∈ U, h w ≠ 0) :
    IsMeromorphicOn (fun w ↦ g w / h w) U :=
  fun _ hz ↦ ⟨U, hU_open, hU_conn, hz, Subset.rfl, g, h, hg, hh, h_ne, fun _ _ _ ↦ rfl⟩

/-- A quotient `g / h` of analytic functions on an open set `U ⊆ ℂ × ℂ` is meromorphic on `U`
provided `h` does not vanish identically on any connected component of `U`. -/
theorem isMeromorphicOn_of_quotient_open {g h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hU_open : IsOpen U) (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
    (h_ne : ∀ z ∈ U, ∃ w ∈ connectedComponentIn U z, h w ≠ 0) :
    IsMeromorphicOn (fun w ↦ g w / h w) U := by
  intro z hz
  refine ⟨connectedComponentIn U z, hU_open.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hz, mem_connectedComponentIn hz,
    connectedComponentIn_subset U z, g, h, hg.mono (connectedComponentIn_subset U z),
    hh.mono (connectedComponentIn_subset U z), h_ne z hz, fun _ _ _ ↦ rfl⟩

/-- Any complex-analytic function on an open set `U ⊆ ℂ × ℂ` is meromorphic on `U`. -/
theorem isMeromorphicOn_of_analyticOnNhd {g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hU_open : IsOpen U) (hg : AnalyticOnNhd ℂ g U) :
    IsMeromorphicOn g U := by
  have hq := isMeromorphicOn_of_quotient_open hU_open hg (analyticOnNhd_const)
    fun z hz ↦ ⟨z, mem_connectedComponentIn hz, one_ne_zero⟩
  exact hq.congr fun w _ ↦ div_one (g w)

/-- Swapping the two coordinates preserves global meromorphy on `ℂ × ℂ`. -/
theorem IsMeromorphicOn.swap {f : ℂ × ℂ → ℂ} (hf : IsMeromorphicOn f Set.univ) :
    IsMeromorphicOn (fun w ↦ f (w.2, w.1)) Set.univ := by
  intro z _
  obtain ⟨V, hV_open, hV_conn, hzV, _, g, h, hg, hh, ⟨w₀, hw₀V, hne⟩, heq⟩ :=
    hf (Prod.swap z) (mem_univ _)
  let V' : Set (ℂ × ℂ) := Prod.swap ⁻¹' V
  have him : V' = Prod.swap '' V := by
    ext ⟨x₁, x₂⟩
    exact ⟨fun hx ↦ ⟨(x₂, x₁), hx, rfl⟩, fun ⟨⟨a, b⟩, hab, h⟩ ↦ by cases h; exact hab⟩
  have hsw_an : ∀ x : ℂ × ℂ, AnalyticAt ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) x := fun _ ↦
    analyticAt_snd.prod analyticAt_fst
  refine ⟨V', hV_open.preimage continuous_swap, ?_, hzV, subset_univ _,
    fun w ↦ g (Prod.swap w), fun w ↦ h (Prod.swap w), ?_, ?_, ⟨Prod.swap w₀, ?_, ?_⟩,
    fun w hw hwne ↦ ?_⟩
  · rw [him]
    exact hV_conn.image Prod.swap continuous_swap.continuousOn
  · exact fun x hx ↦ (hg (Prod.swap x) hx).comp (g := g) (f := Prod.swap) (hsw_an x)
  · exact fun x hx ↦ (hh (Prod.swap x) hx).comp (g := h) (f := Prod.swap) (hsw_an x)
  · simpa [V'] using hw₀V
  · simpa using hne
  · exact heq (Prod.swap w) hw hwne

private lemma analyticAt_pair_left (z₀ s₁ : ℂ) :
    AnalyticAt ℂ (fun x : ℂ ↦ (x, z₀)) s₁ :=
  analyticAt_id.prod analyticAt_const

private lemma analyticAt_pair_right (s₁ w : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ (s₁, u)) w :=
  analyticAt_const.prod analyticAt_id

private lemma analyticOnNhd_mul_exists_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} {φ ψ : E → ℂ}
    (hV_open : IsOpen V) (hV_conn : IsConnected V)
    (hφ : AnalyticOnNhd ℂ φ V) (hψ : AnalyticOnNhd ℂ ψ V)
    (hφ_ne : ∃ w ∈ V, φ w ≠ 0) (hψ_ne : ∃ w ∈ V, ψ w ≠ 0) :
    ∃ w ∈ V, φ w ≠ 0 ∧ ψ w ≠ 0 := by
  obtain ⟨w₁, hw₁V, hφ₁⟩ := hφ_ne
  have hcont : ContinuousAt φ w₁ := (hφ w₁ hw₁V).continuousAt
  have hnhds : {w ∈ V | φ w ≠ 0} ∈ 𝓝 w₁ :=
    Filter.inter_mem (hV_open.mem_nhds hw₁V) (hcont.eventually_ne hφ₁)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨w, hwB, hψw⟩ := nonempty_open_exists_ne_zero_of_analyticOnNhd hV_conn hψ hψ_ne
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
    (hball.trans (fun _ hx ↦ hx.1))
  exact ⟨w, (hball hwB).1, (hball hwB).2, hψw⟩

private lemma analyticOnNhd_quot_mul_eq_on_polydisc {f g₁ h₁ g₂ h₂ : ℂ × ℂ → ℂ}
    {U W : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (hg₁ : AnalyticOnNhd ℂ g₁ (U ×ˢ W)) (hh₁ : AnalyticOnNhd ℂ h₁ (U ×ˢ W))
    (hg₂ : AnalyticOnNhd ℂ g₂ (U ×ˢ W)) (hh₂ : AnalyticOnNhd ℂ h₂ (U ×ˢ W))
    (hh₁_ne : ∃ w ∈ U ×ˢ W, h₁ w ≠ 0) (hh₂_ne : ∃ w ∈ U ×ˢ W, h₂ w ≠ 0)
    (heq₁ : ∀ w ∈ U ×ˢ W, h₁ w ≠ 0 → f w = g₁ w / h₁ w)
    (heq₂ : ∀ w ∈ U ×ˢ W, h₂ w ≠ 0 → f w = g₂ w / h₂ w) :
    ∀ w ∈ U ×ˢ W, g₁ w * h₂ w = g₂ w * h₁ w := by
  have hUW_open : IsOpen (U ×ˢ W) := hU_open.prod hW_open
  have hUW_conn : IsConnected (U ×ˢ W) := hU_conn.prod hW_conn
  obtain ⟨w₀, hw₀, h1₀, h2₀⟩ :=
    analyticOnNhd_mul_exists_ne_zero hUW_open hUW_conn hh₁ hh₂ hh₁_ne hh₂_ne
  have hev : (fun w ↦ g₁ w * h₂ w) =ᶠ[𝓝 w₀] (fun w ↦ g₂ w * h₁ w) := by
    have h1_nhds : {w | h₁ w ≠ 0} ∈ 𝓝 w₀ := (hh₁ w₀ hw₀).continuousAt.eventually_ne h1₀
    have h2_nhds : {w | h₂ w ≠ 0} ∈ 𝓝 w₀ := (hh₂ w₀ hw₀).continuousAt.eventually_ne h2₀
    filter_upwards [hUW_open.mem_nhds hw₀, h1_nhds, h2_nhds] with w hw h1w h2w
    have hdiv : g₁ w / h₁ w = g₂ w / h₂ w := (heq₁ w hw h1w).symm.trans (heq₂ w hw h2w)
    field_simp [h1w, h2w] at hdiv ⊢
    exact hdiv
  exact fun w hw ↦ (hg₁.mul hh₂).eqOn_of_preconnected_of_eventuallyEq (hg₂.mul hh₁)
    hUW_conn.isPreconnected hw₀ hev hw

private noncomputable def sliceDeriv₂ (φ : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ φ p ((0 : ℂ), (1 : ℂ))

private lemma analyticOnNhd_sliceDeriv₂ {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ V) :
    AnalyticOnNhd ℂ (sliceDeriv₂ φ) V :=
  (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).comp_analyticOnNhd
    (hφ.fderiv_of_isOpen hV)

private lemma analyticOnNhd_sliceDeriv₂_iterate {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ V) (k : ℕ) :
    AnalyticOnNhd ℂ (sliceDeriv₂^[k] φ) V := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    simpa only [Function.iterate_succ', Function.comp_apply] using
      analyticOnNhd_sliceDeriv₂ hV ih

private lemma deriv_slice_eq {V : Set (ℂ × ℂ)}
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ V) {s₁ w : ℂ} (hmem : (s₁, w) ∈ V) :
    deriv (fun u : ℂ ↦ φ (s₁, u)) w = sliceDeriv₂ φ (s₁, w) := by
  have hfd : HasFDerivAt φ (fderiv ℂ φ (s₁, w)) (s₁, w) :=
    (hφ (s₁, w) hmem).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun u : ℂ ↦ (s₁, u)) ((0 : ℂ), (1 : ℂ)) w :=
    (hasDerivAt_const w s₁).prodMk (hasDerivAt_id w)
  exact (hfd.comp_hasDerivAt w hline).deriv

private lemma iteratedDeriv_slice_eq {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ V) (k : ℕ) {s₁ w : ℂ} (hmem : (s₁, w) ∈ V) :
    iteratedDeriv k (fun u : ℂ ↦ φ (s₁, u)) w = (sliceDeriv₂^[k] φ) (s₁, w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hcont : Continuous (fun u : ℂ ↦ (s₁, u)) := continuous_const.prodMk continuous_id
    have hnhds : {u : ℂ | (s₁, u) ∈ V} ∈ 𝓝 w := (hV.preimage hcont).mem_nhds hmem
    have hev : iteratedDeriv k (fun u : ℂ ↦ φ (s₁, u)) =ᶠ[𝓝 w]
        fun u : ℂ ↦ (sliceDeriv₂^[k] φ) (s₁, u) :=
      Filter.eventuallyEq_of_mem hnhds fun u hu ↦ ih hu
    rw [hev.deriv_eq, deriv_slice_eq (analyticOnNhd_sliceDeriv₂_iterate hV hφ k) hmem,
      Function.iterate_succ_apply']

private lemma analyticOnNhd_iteratedDeriv_slice {U W : Set ℂ}
    (hU : IsOpen U) (hW : IsOpen W) {z₀ : ℂ} (hz₀ : z₀ ∈ W)
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (U ×ˢ W)) (k : ℕ) :
    AnalyticOnNhd ℂ (fun s₁ ↦ iteratedDeriv k (fun u : ℂ ↦ φ (s₁, u)) z₀) U := by
  have hder := analyticOnNhd_sliceDeriv₂_iterate (hU.prod hW) hφ k
  intro s₁ hs₁
  have hcomp : AnalyticAt ℂ (fun x : ℂ ↦ (sliceDeriv₂^[k] φ) (x, z₀)) s₁ :=
    AnalyticAt.comp (g := sliceDeriv₂^[k] φ) (f := fun x : ℂ ↦ (x, z₀))
      (hder (s₁, z₀) ⟨hs₁, hz₀⟩) (analyticAt_pair_left z₀ s₁)
  refine hcomp.congr ?_
  filter_upwards [hU.mem_nhds hs₁] with x hx
  exact (iteratedDeriv_slice_eq (hU.prod hW) hφ k ⟨hx, hz₀⟩).symm

private def HasSliceOrder (φ : ℂ × ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) (m : ℕ) : Prop :=
  (∀ i < m, ∀ s₁ ∈ U, iteratedDeriv i (fun u : ℂ ↦ φ (s₁, u)) z₀ = 0) ∧
    ∃ s₁ ∈ U, iteratedDeriv m (fun u : ℂ ↦ φ (s₁, u)) z₀ ≠ 0

private lemma hasSliceOrder_unique {φ : ℂ × ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} {m₁ m₂ : ℕ}
    (hm₁ : HasSliceOrder φ U z₀ m₁) (hm₂ : HasSliceOrder φ U z₀ m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · obtain ⟨s₁, hs₁, hne⟩ := hm₁.2
    exact absurd (hm₂.1 m₁ hlt s₁ hs₁) hne
  · rfl
  · obtain ⟨s₁, hs₁, hne⟩ := hm₂.2
    exact absurd (hm₁.1 m₂ hgt s₁ hs₁) hne

private lemma exists_hasSliceOrder {U W : Set ℂ} (hW_conn : IsConnected W)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (U ×ˢ W))
    (hφ_ne : ∃ w ∈ U ×ˢ W, φ w ≠ 0) :
    ∃ m : ℕ, HasSliceOrder φ U z₀ m := by
  classical
  have hex : ∃ k : ℕ, ∃ s₁ ∈ U, iteratedDeriv k (fun u : ℂ ↦ φ (s₁, u)) z₀ ≠ 0 := by
    by_contra! hzero
    obtain ⟨⟨s₁, w⟩, ⟨hs₁U, hwW⟩, hφ_val⟩ := hφ_ne
    have hψ : AnalyticOnNhd ℂ (fun u : ℂ ↦ φ (s₁, u)) W := fun u hu ↦
      AnalyticAt.comp (g := φ) (f := fun x : ℂ ↦ (s₁, x))
        (hφ (s₁, u) ⟨hs₁U, hu⟩) (analyticAt_pair_right s₁ u)
    have hord_le : ∀ n : ℕ, (n : ℕ∞) ≤ analyticOrderAt (fun u : ℂ ↦ φ (s₁, u)) z₀ := by
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hψ z₀ hz₀)]
      exact fun i _ ↦ hzero i s₁ hs₁U
    have htop : analyticOrderAt (fun u : ℂ ↦ φ (s₁, u)) z₀ = ⊤ := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      have hlt := hord_le (n + 1)
      rw [← hn] at hlt
      exact (Nat.not_succ_le_self n) (by exact_mod_cast hlt)
    rw [analyticOrderAt_eq_top] at htop
    have hvan := hψ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hW_conn.isPreconnected hz₀ htop
    exact hφ_val (hvan hwW)
  let m := Nat.find hex
  refine ⟨m, fun i hi s₁ hs₁ ↦ ?_, Nat.find_spec hex⟩
  by_contra hne
  exact Nat.find_min hex hi ⟨s₁, hs₁, hne⟩

private lemma hasSliceOrder_mono_open {U U' W : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) (hW_open : IsOpen W) {z₀ : ℂ} (hz₀ : z₀ ∈ W)
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (U ×ˢ W))
    {m : ℕ} (hm : HasSliceOrder φ U z₀ m)
    (hU'U : U' ⊆ U) (hU'_open : IsOpen U') (hU'_ne : U'.Nonempty) :
    HasSliceOrder φ U' z₀ m := by
  refine ⟨fun i hi s₁ hs₁ ↦ hm.1 i hi s₁ (hU'U hs₁), ?_⟩
  have hc : AnalyticOnNhd ℂ (fun s₁ ↦ iteratedDeriv m (fun u : ℂ ↦ φ (s₁, u)) z₀) U :=
    analyticOnNhd_iteratedDeriv_slice hU_open hW_open hz₀ hφ m
  exact nonempty_open_exists_ne_zero_of_analyticOnNhd hU_conn hc hm.2 hU'_open hU'_ne hU'U

private lemma analyticOrderAt_slice_eq_of_hasSliceOrder {U : Set ℂ} {z₀ s₁ : ℂ} {m : ℕ}
    {φ : ℂ × ℂ → ℂ} (hm : HasSliceOrder φ U z₀ m) (hs₁ : s₁ ∈ U)
    (hslice : AnalyticAt ℂ (fun u : ℂ ↦ φ (s₁, u)) z₀)
    (hne : iteratedDeriv m (fun u : ℂ ↦ φ (s₁, u)) z₀ ≠ 0) :
    analyticOrderAt (fun u : ℂ ↦ φ (s₁, u)) z₀ = m := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    exact hne ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hslice).mp
      (Order.add_one_le_of_lt hlt) m (Nat.lt_succ_self m))
  · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hslice).mpr
      fun i hi ↦ hm.1 i hi s₁ hs₁

private lemma hasSliceOrder_mul {U W : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hW_open : IsOpen W) {z₀ : ℂ} (hz₀ : z₀ ∈ W)
    {φ ψ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (U ×ˢ W)) (hψ : AnalyticOnNhd ℂ ψ (U ×ˢ W))
    {m₁ m₂ : ℕ} (hm₁ : HasSliceOrder φ U z₀ m₁) (hm₂ : HasSliceOrder ψ U z₀ m₂) :
    HasSliceOrder (φ * ψ) U z₀ (m₁ + m₂) := by
  have hslice_φ : ∀ s₁ ∈ U, AnalyticAt ℂ (fun u : ℂ ↦ φ (s₁, u)) z₀ := fun s₁ hs₁ ↦
    AnalyticAt.comp (g := φ) (f := fun u : ℂ ↦ (s₁, u))
      (hφ (s₁, z₀) ⟨hs₁, hz₀⟩) (analyticAt_pair_right s₁ z₀)
  have hslice_ψ : ∀ s₁ ∈ U, AnalyticAt ℂ (fun u : ℂ ↦ ψ (s₁, u)) z₀ := fun s₁ hs₁ ↦
    AnalyticAt.comp (g := ψ) (f := fun u : ℂ ↦ (s₁, u))
      (hψ (s₁, z₀) ⟨hs₁, hz₀⟩) (analyticAt_pair_right s₁ z₀)
  refine ⟨fun i hi s₁ hs₁ ↦ ?_, ?_⟩
  · have h1 : (m₁ : ℕ∞) ≤ analyticOrderAt (fun u : ℂ ↦ φ (s₁, u)) z₀ :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hslice_φ s₁ hs₁)).mpr
        fun j hj ↦ hm₁.1 j hj s₁ hs₁
    have h2 : (m₂ : ℕ∞) ≤ analyticOrderAt (fun u : ℂ ↦ ψ (s₁, u)) z₀ :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hslice_ψ s₁ hs₁)).mpr
        fun j hj ↦ hm₂.1 j hj s₁ hs₁
    have hmul_ord : ((m₁ + m₂ : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun u : ℂ ↦ (φ * ψ) (s₁, u)) z₀ := by
      have hsmul : (fun u : ℂ ↦ (φ * ψ) (s₁, u)) =
          (fun u ↦ φ (s₁, u)) • (fun u ↦ ψ (s₁, u)) := rfl
      rw [hsmul, analyticOrderAt_smul (hslice_φ s₁ hs₁) (hslice_ψ s₁ hs₁), Nat.cast_add]
      exact add_le_add h1 h2
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      ((hslice_φ s₁ hs₁).mul (hslice_ψ s₁ hs₁))).mp hmul_ord i hi
  · have hc₁ : AnalyticOnNhd ℂ (fun s₁ ↦ iteratedDeriv m₁ (fun u ↦ φ (s₁, u)) z₀) U :=
      analyticOnNhd_iteratedDeriv_slice hU_open hW_open hz₀ hφ m₁
    have hc₂ : AnalyticOnNhd ℂ (fun s₁ ↦ iteratedDeriv m₂ (fun u ↦ ψ (s₁, u)) z₀) U :=
      analyticOnNhd_iteratedDeriv_slice hU_open hW_open hz₀ hψ m₂
    obtain ⟨s₁, hs₁, hne₁, hne₂⟩ :=
      analyticOnNhd_mul_exists_ne_zero hU_open hU_conn hc₁ hc₂ hm₁.2 hm₂.2
    have hord₁ := analyticOrderAt_slice_eq_of_hasSliceOrder hm₁ hs₁ (hslice_φ s₁ hs₁) hne₁
    have hord₂ := analyticOrderAt_slice_eq_of_hasSliceOrder hm₂ hs₁ (hslice_ψ s₁ hs₁) hne₂
    have hord_mul : analyticOrderAt (fun u : ℂ ↦ (φ * ψ) (s₁, u)) z₀ = ((m₁ + m₂ : ℕ) : ℕ∞) := by
      have hsmul : (fun u : ℂ ↦ (φ * ψ) (s₁, u)) =
          (fun u ↦ φ (s₁, u)) • (fun u ↦ ψ (s₁, u)) := rfl
      rw [hsmul, analyticOrderAt_smul (hslice_φ s₁ hs₁) (hslice_ψ s₁ hs₁), hord₁, hord₂,
        Nat.cast_add]
    have hnot_le : ¬ ((m₁ + m₂ + 1 : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun u : ℂ ↦ (φ * ψ) (s₁, u)) z₀ := by
      rw [hord_mul]
      exact_mod_cast Nat.not_succ_le_self (m₁ + m₂)
    have hslice_mul : AnalyticAt ℂ (fun u : ℂ ↦ (φ * ψ) (s₁, u)) z₀ :=
      (hslice_φ s₁ hs₁).mul (hslice_ψ s₁ hs₁)
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hslice_mul] at hnot_le
    push Not at hnot_le
    obtain ⟨i, hi, hi_ne⟩ := hnot_le
    have him : i = m₁ + m₂ := by
      by_contra hne
      have hilt : i < m₁ + m₂ := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne
      have hle_sum : ((m₁ + m₂ : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun u : ℂ ↦ (φ * ψ) (s₁, u)) z₀ := by rw [hord_mul]
      exact hi_ne ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hslice_mul).mp hle_sum
        i hilt)
    exact ⟨s₁, hs₁, him ▸ hi_ne⟩

private lemma exists_mem_Ioo_not_mem_countable {α β : ℝ} (hαβ : α < β) {E : Set ℝ}
    (hE : E.Countable) : ∃ s₁ ∈ Set.Ioo α β, s₁ ∉ E := by
  by_contra! hsub
  have hcnt : (Set.Ioo α β).Countable := hE.mono hsub
  rw [Cardinal.Real.Ioo_countable_iff] at hcnt
  linarith

private lemma finite_ofReal_zeroSet {U : Set ℂ} (hU_conn : IsConnected U) {c : ℂ → ℂ}
    (hc : AnalyticOnNhd ℂ c U) (hc_ne : ∃ s₁ ∈ U, c s₁ ≠ 0)
    {α' β' : ℝ} (hIcc : (↑· : ℝ → ℂ) '' Set.Icc α' β' ⊆ U) :
    {s₁ ∈ Set.Icc α' β' | c (↑s₁) = 0}.Finite := by
  obtain ⟨s₀, hs₀, hcs₀⟩ := hc_ne
  have hK_fin : {z ∈ (↑· : ℝ → ℂ) '' Set.Icc α' β' | c z = 0}.Finite :=
    hc.finite_setOf_mem_and_eq_zero_of_isCompact hU_conn.isPreconnected hs₀ hcs₀
      (isCompact_Icc.image Complex.continuous_ofReal) hIcc
  have himg : (Complex.ofReal '' {s₁ ∈ Set.Icc α' β' | c (↑s₁) = 0}).Finite :=
    hK_fin.subset (by rintro _ ⟨s₁, hs₁, rfl⟩; exact ⟨⟨s₁, hs₁.1, rfl⟩, hs₁.2⟩)
  exact himg.of_finite_image Complex.ofReal_injective.injOn

private lemma exists_slice_factor_of_hasSliceOrder {U W : Set ℂ} {z₀ s₁ : ℂ} {m : ℕ}
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (U ×ˢ W)) (hs₁ : s₁ ∈ U) (hz₀ : z₀ ∈ W)
    (hm : HasSliceOrder φ U z₀ m) (hne : iteratedDeriv m (fun u ↦ φ (s₁, u)) z₀ ≠ 0) :
    ∃ Φ : ℂ → ℂ, AnalyticAt ℂ Φ z₀ ∧ Φ z₀ ≠ 0 ∧
      ∀ᶠ u in 𝓝 z₀, φ (s₁, u) = (u - z₀) ^ m * Φ u := by
  have hψ : AnalyticAt ℂ (fun u ↦ φ (s₁, u)) z₀ :=
    AnalyticAt.comp (g := φ) (f := fun u : ℂ ↦ (s₁, u))
      (hφ (s₁, z₀) ⟨hs₁, hz₀⟩) (analyticAt_pair_right s₁ z₀)
  exact hψ.analyticOrderAt_eq_natCast.mp
    (analyticOrderAt_slice_eq_of_hasSliceOrder hm hs₁ hψ hne)

private lemma hasSliceOrder_sub_eq_one_of_blowup {f g h : ℂ × ℂ → ℂ} {U W : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hW_open : IsOpen W) (hW_conn : IsConnected W) {z₀ : ℂ} (hz₀ : z₀ ∈ W)
    (hg : AnalyticOnNhd ℂ g (U ×ˢ W)) (hh : AnalyticOnNhd ℂ h (U ×ˢ W))
    (hh_ne : ∃ w ∈ U ×ˢ W, h w ≠ 0) (heq : ∀ w ∈ U ×ˢ W, h w ≠ 0 → f w = g w / h w)
    {α β : ℝ} (hαβ : α < β) (hIoo : ∀ s₁ ∈ Set.Ioo α β, (s₁ : ℂ) ∈ U)
    {E : Set ℝ} (hE : E.Countable)
    (hblow : ∀ s₁ ∈ Set.Ioo α β, s₁ ∉ E →
      ∃ c M δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ σ ∈ Set.Ioo 0 δ,
        c ≤ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ ∧ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ ≤ M) :
    ∃ a b : ℕ, HasSliceOrder g U z₀ a ∧ HasSliceOrder h U z₀ b ∧ (b : ℤ) - (a : ℤ) = 1 := by
  obtain ⟨b, hb⟩ := exists_hasSliceOrder hW_conn hz₀ hh hh_ne
  have hc_h : AnalyticOnNhd ℂ (fun s₁ ↦ iteratedDeriv b (fun u ↦ h (s₁, u)) z₀) U :=
    analyticOnNhd_iteratedDeriv_slice hU_open hW_open hz₀ hh b
  let α' : ℝ := (2 * α + β) / 3
  let β' : ℝ := (α + 2 * β) / 3
  have hα_lt : α < α' := by dsimp [α']; linarith
  have hβ_gt : β' < β := by dsimp [β']; linarith
  have hα'β' : α' < β' := by dsimp [α', β']; linarith
  have hIcc_sub : (↑· : ℝ → ℂ) '' Set.Icc α' β' ⊆ U := by
    rintro _ ⟨s₁, hs₁, rfl⟩
    exact hIoo s₁ ⟨lt_of_lt_of_le hα_lt hs₁.1, lt_of_le_of_lt hs₁.2 hβ_gt⟩
  have hZh_fin := finite_ofReal_zeroSet hU_conn hc_h hb.2 hIcc_sub
  have hg_ne : ∃ w ∈ U ×ˢ W, g w ≠ 0 := by
    by_contra! hg0
    obtain ⟨s₁, hs₁_mem, hs₁_not⟩ := exists_mem_Ioo_not_mem_countable hα'β'
      (hE.union hZh_fin.countable)
    have hs₁Ioo : s₁ ∈ Set.Ioo α β := ⟨hα_lt.trans hs₁_mem.1, hs₁_mem.2.trans hβ_gt⟩
    have hch_ne : iteratedDeriv b (fun u ↦ h (↑s₁, u)) z₀ ≠ 0 := fun h0 ↦
      hs₁_not (Or.inr ⟨⟨hs₁_mem.1.le, hs₁_mem.2.le⟩, h0⟩)
    obtain ⟨H, hHa, hHne, hHeq⟩ :=
      exists_slice_factor_of_hasSliceOrder hh (hIoo s₁ hs₁Ioo) hz₀ hb hch_ne
    obtain ⟨c, M, δ, hc_pos, hδ_pos, hbd⟩ := hblow s₁ hs₁Ioo (fun hmem ↦ hs₁_not (Or.inl hmem))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
      (hHeq.and ((hHa.continuousAt.eventually_ne hHne).and (hW_open.mem_nhds hz₀)))
    let σ : ℝ := min (δ / 2) (ρ / 2)
    have hσ_pos : 0 < σ := lt_min (half_pos hδ_pos) (half_pos hρ_pos)
    have hσ_lt_ρ : σ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ_pos)
    have hball_mem : z₀ + (σ : ℂ) ∈ Metric.ball z₀ ρ := by
      simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
        using hσ_lt_ρ
    obtain ⟨h_fac, hH_ne, hmemW⟩ := hρ_sub (z₀ + ↑σ) hball_mem
    have h_ne0 : h (↑s₁, z₀ + ↑σ) ≠ 0 := by
      rw [h_fac, add_sub_cancel_left]
      exact mul_ne_zero (pow_ne_zero b (Complex.ofReal_ne_zero.mpr hσ_pos.ne')) hH_ne
    have hf0 : f (↑s₁, z₀ + ↑σ) = 0 := by
      rw [heq (↑s₁, z₀ + ↑σ) ⟨hIoo s₁ hs₁Ioo, hmemW⟩ h_ne0,
        hg0 (↑s₁, z₀ + ↑σ) ⟨hIoo s₁ hs₁Ioo, hmemW⟩, zero_div]
    have hc_le := (hbd σ ⟨hσ_pos, (min_le_left _ _).trans_lt (half_lt_self hδ_pos)⟩).1
    rw [hf0, mul_zero, norm_zero] at hc_le
    linarith
  obtain ⟨a, ha⟩ := exists_hasSliceOrder hW_conn hz₀ hg hg_ne
  have hc_g : AnalyticOnNhd ℂ (fun s₁ ↦ iteratedDeriv a (fun u ↦ g (s₁, u)) z₀) U :=
    analyticOnNhd_iteratedDeriv_slice hU_open hW_open hz₀ hg a
  have hZg_fin := finite_ofReal_zeroSet hU_conn hc_g ha.2 hIcc_sub
  obtain ⟨s₁, hs₁_mem, hs₁_not⟩ := exists_mem_Ioo_not_mem_countable hα'β'
    (hE.union (hZh_fin.countable.union hZg_fin.countable))
  have hs₁Ioo : s₁ ∈ Set.Ioo α β := ⟨hα_lt.trans hs₁_mem.1, hs₁_mem.2.trans hβ_gt⟩
  have hch_ne : iteratedDeriv b (fun u ↦ h (↑s₁, u)) z₀ ≠ 0 := fun h0 ↦
    hs₁_not (Or.inr (Or.inl ⟨⟨hs₁_mem.1.le, hs₁_mem.2.le⟩, h0⟩))
  have hcg_ne : iteratedDeriv a (fun u ↦ g (↑s₁, u)) z₀ ≠ 0 := fun h0 ↦
    hs₁_not (Or.inr (Or.inr ⟨⟨hs₁_mem.1.le, hs₁_mem.2.le⟩, h0⟩))
  obtain ⟨H, hHa, hHne, hHeq⟩ :=
    exists_slice_factor_of_hasSliceOrder hh (hIoo s₁ hs₁Ioo) hz₀ hb hch_ne
  obtain ⟨G, hGa, hGne, hGeq⟩ :=
    exists_slice_factor_of_hasSliceOrder hg (hIoo s₁ hs₁Ioo) hz₀ ha hcg_ne
  obtain ⟨c, M, δ, hc_pos, hδ_pos, hbd⟩ := hblow s₁ hs₁Ioo (fun hmem ↦ hs₁_not (Or.inl hmem))
  have hG_tend : Filter.Tendsto (fun σ : ℝ ↦ G (z₀ + ↑σ)) (𝓝[>] 0) (𝓝 (G z₀)) :=
    hGa.continuousAt.tendsto.comp (((tendsto_const_nhds.add
      (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds).trans_eq (by simp))
  have hH_tend : Filter.Tendsto (fun σ : ℝ ↦ H (z₀ + ↑σ)) (𝓝[>] 0) (𝓝 (H z₀)) :=
    hHa.continuousAt.tendsto.comp (((tendsto_const_nhds.add
      (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds).trans_eq (by simp))
  have hGH_tend : Filter.Tendsto (fun σ : ℝ ↦ ‖G (z₀ + ↑σ) / H (z₀ + ↑σ)‖)
      (𝓝[>] 0) (𝓝 ‖G z₀ / H z₀‖) :=
    (hG_tend.div hH_tend hHne).norm
  have hcomb : ∀ᶠ u in 𝓝 z₀,
      g (↑s₁, u) = (u - z₀) ^ a * G u ∧ h (↑s₁, u) = (u - z₀) ^ b * H u ∧ H u ≠ 0 ∧ u ∈ W :=
    hGeq.and (hHeq.and ((hHa.continuousAt.eventually_ne hHne).and (hW_open.mem_nhds hz₀)))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hcomb
  have h_eq_ev : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ =
        σ ^ (a + 1) / σ ^ b * ‖G (z₀ + ↑σ) / H (z₀ + ↑σ)‖ ∧
      c ≤ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ ∧ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ ≤ M := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos hρ_pos)] with σ hσ
    have hσ_pos : 0 < σ := hσ.1
    have hball_mem : z₀ + (σ : ℂ) ∈ Metric.ball z₀ ρ := by
      simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
        using hσ.2.trans_le (min_le_right _ _)
    obtain ⟨hg_fac, hh_fac, hH_ne, hmemW⟩ := hρ_sub (z₀ + ↑σ) hball_mem
    have hh_ne0 : h (↑s₁, z₀ + ↑σ) ≠ 0 := by
      rw [hh_fac, add_sub_cancel_left]
      exact mul_ne_zero (pow_ne_zero b (Complex.ofReal_ne_zero.mpr hσ_pos.ne')) hH_ne
    have hprod : (σ : ℂ) * f (↑s₁, z₀ + ↑σ) =
        ((σ : ℂ) ^ (a + 1) / (σ : ℂ) ^ b) * (G (z₀ + ↑σ) / H (z₀ + ↑σ)) := by
      rw [heq (↑s₁, z₀ + ↑σ) ⟨hIoo s₁ hs₁Ioo, hmemW⟩ hh_ne0, hg_fac, hh_fac, add_sub_cancel_left,
        pow_succ']
      ring
    have hnorm : ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ =
        σ ^ (a + 1) / σ ^ b * ‖G (z₀ + ↑σ) / H (z₀ + ↑σ)‖ := by
      rw [hprod, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hσ_pos.le]
    exact ⟨hnorm, hbd σ ⟨hσ_pos, hσ.2.trans_le (min_le_left _ _)⟩⟩
  have hba : b = a + 1 := by
    by_contra hne_ba
    rcases lt_or_gt_of_ne hne_ba with hlt | hgt
    · have hpow_tend : Filter.Tendsto (fun σ : ℝ ↦ σ ^ (a + 1 - b)) (𝓝[>] 0) (𝓝 0) := by
        have hpos : 0 < a + 1 - b := Nat.sub_pos_of_lt hlt
        simpa [zero_pow hpos.ne'] using
          ((continuous_pow (a + 1 - b)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hzero_tend : Filter.Tendsto (fun σ : ℝ ↦ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖)
          (𝓝[>] 0) (𝓝 0) := by
        have hmul_tend := hpow_tend.mul hGH_tend
        rw [zero_mul] at hmul_tend
        refine hmul_tend.congr' ?_
        filter_upwards [h_eq_ev, self_mem_nhdsWithin] with σ hσ hσ_pos
        rw [hσ.1, div_eq_mul_inv (σ ^ (a + 1)) (σ ^ b), ← pow_sub₀ σ (ne_of_gt hσ_pos) hlt.le]
      have hge_c : c ≤ 0 := ge_of_tendsto hzero_tend (h_eq_ev.mono fun σ hσ ↦ hσ.2.1)
      linarith
    · have hpow_tend : Filter.Tendsto (fun σ : ℝ ↦ σ ^ (b - (a + 1))) (𝓝[>] 0) (𝓝 0) := by
        have hpos : 0 < b - (a + 1) := Nat.sub_pos_of_lt hgt
        simpa [zero_pow hpos.ne'] using
          ((continuous_pow (b - (a + 1))).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hzero_tend : Filter.Tendsto
          (fun σ : ℝ ↦ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ * σ ^ (b - (a + 1))) (𝓝[>] 0) (𝓝 0) := by
        have hle_tend : Filter.Tendsto (fun σ : ℝ ↦ M * σ ^ (b - (a + 1))) (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hpow_tend
        refine squeeze_zero' ?_ ?_ hle_tend
        · filter_upwards [self_mem_nhdsWithin] with σ hσ
          exact mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hσ) _)
        · filter_upwards [h_eq_ev, self_mem_nhdsWithin] with σ hσ hσ_pos
          exact mul_le_mul_of_nonneg_right hσ.2.2 (pow_nonneg (le_of_lt hσ_pos) _)
      have heq_GH : (fun σ : ℝ ↦ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ * σ ^ (b - (a + 1))) =ᶠ[𝓝[>] 0]
          fun σ : ℝ ↦ ‖G (z₀ + ↑σ) / H (z₀ + ↑σ)‖ := by
        filter_upwards [h_eq_ev, self_mem_nhdsWithin] with σ hσ hσ_pos
        rw [hσ.1, mul_right_comm, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_of_le hgt.le,
          div_self (pow_ne_zero b (ne_of_gt hσ_pos)), one_mul]
      have hGH0 : ‖G z₀ / H z₀‖ = 0 := tendsto_nhds_unique hGH_tend (hzero_tend.congr' heq_GH)
      rw [norm_eq_zero, div_eq_zero_iff] at hGH0
      rcases hGH0 with hG0 | hH0
      · exact hGne hG0
      · exact hHne hH0
  exact ⟨a, b, ha, hb, by omega⟩

private lemma isMeromorphicOn_polydisc_at {f : ℂ × ℂ → ℂ} (hf : IsMeromorphicOn f Set.univ)
    (p : ℂ × ℂ) :
    ∃ r > 0, ∃ g h : ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball p.1 r ×ˢ Metric.ball p.2 r) ∧
      AnalyticOnNhd ℂ h (Metric.ball p.1 r ×ˢ Metric.ball p.2 r) ∧
      (∃ w ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r, h w ≠ 0) ∧
      ∀ w ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r, h w ≠ 0 → f w = g w / h w := by
  obtain ⟨V, hV_open, hV_conn, hpV, _, g, h, hg, hh, hne, heq⟩ := hf p (mem_univ p)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open p hpV
  rw [← _root_.ball_prod_same p.1 p.2 r] at hball
  have hP_open : IsOpen (Metric.ball p.1 r ×ˢ Metric.ball p.2 r) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hP_ne : (Metric.ball p.1 r ×ˢ Metric.ball p.2 r).Nonempty :=
    (Metric.nonempty_ball.mpr hr).prod (Metric.nonempty_ball.mpr hr)
  exact ⟨r, hr, g, h, hg.mono hball, hh.mono hball,
    nonempty_open_exists_ne_zero_of_analyticOnNhd hV_conn hh hne hP_open hP_ne hball,
    fun w hw ↦ heq w (hball hw)⟩

private lemma real_ball_shrink {x y r : ℝ} (hy : y ∈ Metric.ball x r) :
    0 < r - ‖(y : ℂ) - (x : ℂ)‖ ∧
      Metric.ball (y : ℂ) (r - ‖(y : ℂ) - (x : ℂ)‖) ⊆ Metric.ball (x : ℂ) r := by
  have hdist : ‖(y : ℂ) - (x : ℂ)‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hy
  refine ⟨by linarith, fun u hu ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
  calc ‖u - (x : ℂ)‖ = ‖(u - (y : ℂ)) + ((y : ℂ) - (x : ℂ))‖ := by ring_nf
    _ ≤ ‖u - (y : ℂ)‖ + ‖(y : ℂ) - (x : ℂ)‖ := norm_add_le _ _
    _ < (r - ‖(y : ℂ) - (x : ℂ)‖) + ‖(y : ℂ) - (x : ℂ)‖ := by linarith
    _ = r := by ring

private lemma hasSliceOrder_diff_eq_of_overlap {f g₁ h₁ g₂ h₂ : ℂ × ℂ → ℂ}
    {x : ℝ} {r₁ ρ₁ r₂ ρ₂ : ℝ} {z₀ : ℂ} (hr₁ : 0 < r₁) (hρ₁ : 0 < ρ₁)
    (hr₂ : 0 < r₂) (hρ₂ : 0 < ρ₂)
    (hg₁ : AnalyticOnNhd ℂ g₁ (Metric.ball (x : ℂ) r₁ ×ˢ Metric.ball z₀ ρ₁))
    (hh₁ : AnalyticOnNhd ℂ h₁ (Metric.ball (x : ℂ) r₁ ×ˢ Metric.ball z₀ ρ₁))
    (hh₁_ne : ∃ w ∈ Metric.ball (x : ℂ) r₁ ×ˢ Metric.ball z₀ ρ₁, h₁ w ≠ 0)
    (heq₁ : ∀ w ∈ Metric.ball (x : ℂ) r₁ ×ˢ Metric.ball z₀ ρ₁, h₁ w ≠ 0 → f w = g₁ w / h₁ w)
    (hg₂ : AnalyticOnNhd ℂ g₂ (Metric.ball (x : ℂ) r₂ ×ˢ Metric.ball z₀ ρ₂))
    (hh₂ : AnalyticOnNhd ℂ h₂ (Metric.ball (x : ℂ) r₂ ×ˢ Metric.ball z₀ ρ₂))
    (hh₂_ne : ∃ w ∈ Metric.ball (x : ℂ) r₂ ×ˢ Metric.ball z₀ ρ₂, h₂ w ≠ 0)
    (heq₂ : ∀ w ∈ Metric.ball (x : ℂ) r₂ ×ˢ Metric.ball z₀ ρ₂, h₂ w ≠ 0 → f w = g₂ w / h₂ w)
    {a₁ b₁ : ℕ} (ha₁ : HasSliceOrder g₁ (Metric.ball (x : ℂ) r₁) z₀ a₁)
    (hb₁ : HasSliceOrder h₁ (Metric.ball (x : ℂ) r₁) z₀ b₁) :
    ∃ a₂ b₂ : ℕ, HasSliceOrder g₂ (Metric.ball (x : ℂ) r₂) z₀ a₂ ∧
      HasSliceOrder h₂ (Metric.ball (x : ℂ) r₂) z₀ b₂ ∧
      (b₂ : ℤ) - (a₂ : ℤ) = (b₁ : ℤ) - (a₁ : ℤ) := by
  let r : ℝ := min r₁ r₂
  let ρ : ℝ := min ρ₁ ρ₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hsub₁ : Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ ρ ⊆
      Metric.ball (x : ℂ) r₁ ×ˢ Metric.ball z₀ ρ₁ :=
    prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Metric.ball_subset_ball (min_le_left _ _))
  have hsub₂ : Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ ρ ⊆
      Metric.ball (x : ℂ) r₂ ×ˢ Metric.ball z₀ ρ₂ :=
    prod_mono (Metric.ball_subset_ball (min_le_right _ _))
      (Metric.ball_subset_ball (min_le_right _ _))
  have hU_conn := (convex_ball (x : ℂ) r).isConnected (Metric.nonempty_ball.mpr hr)
  have hW_conn := (convex_ball z₀ ρ).isConnected (Metric.nonempty_ball.mpr hρ)
  have hU₁_conn := (convex_ball (x : ℂ) r₁).isConnected (Metric.nonempty_ball.mpr hr₁)
  have hU₂_conn := (convex_ball (x : ℂ) r₂).isConnected (Metric.nonempty_ball.mpr hr₂)
  have hh₁'_ne := nonempty_open_exists_ne_zero_of_analyticOnNhd
    (hU₁_conn.prod ((convex_ball z₀ ρ₁).isConnected (Metric.nonempty_ball.mpr hρ₁))) hh₁ hh₁_ne
    (Metric.isOpen_ball.prod Metric.isOpen_ball)
    ((Metric.nonempty_ball.mpr hr).prod (Metric.nonempty_ball.mpr hρ)) hsub₁
  have hh₂'_ne := nonempty_open_exists_ne_zero_of_analyticOnNhd
    (hU₂_conn.prod ((convex_ball z₀ ρ₂).isConnected (Metric.nonempty_ball.mpr hρ₂))) hh₂ hh₂_ne
    (Metric.isOpen_ball.prod Metric.isOpen_ball)
    ((Metric.nonempty_ball.mpr hr).prod (Metric.nonempty_ball.mpr hρ)) hsub₂
  have hprod_eq := analyticOnNhd_quot_mul_eq_on_polydisc Metric.isOpen_ball hU_conn
    Metric.isOpen_ball hW_conn (hg₁.mono hsub₁) (hh₁.mono hsub₁)
    (hg₂.mono hsub₂) (hh₂.mono hsub₂) hh₁'_ne hh₂'_ne
    (fun w hw ↦ heq₁ w (hsub₁ hw)) (fun w hw ↦ heq₂ w (hsub₂ hw))
  have ha₁' := hasSliceOrder_mono_open Metric.isOpen_ball hU₁_conn Metric.isOpen_ball
    (Metric.mem_ball_self hρ₁) hg₁ ha₁ (Metric.ball_subset_ball (min_le_left _ _))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  have hb₁' := hasSliceOrder_mono_open Metric.isOpen_ball hU₁_conn Metric.isOpen_ball
    (Metric.mem_ball_self hρ₁) hh₁ hb₁ (Metric.ball_subset_ball (min_le_left _ _))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  obtain ⟨b₂', hb₂'⟩ := exists_hasSliceOrder hW_conn (Metric.mem_ball_self hρ)
    (hh₂.mono hsub₂) hh₂'_ne
  have hev_eq : ∀ u ∈ Metric.ball (x : ℂ) r,
      (fun w ↦ (g₁ * h₂) (u, w)) =ᶠ[𝓝 z₀] (fun w ↦ (g₂ * h₁) (u, w)) := fun u hu ↦
    eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      fun w hw ↦ hprod_eq (u, w) ⟨hu, hw⟩
  have hg₂_ne : ∃ w ∈ Metric.ball (x : ℂ) r₂ ×ˢ Metric.ball z₀ ρ₂, g₂ w ≠ 0 := by
    obtain ⟨u, hu, hne⟩ := (hasSliceOrder_mul Metric.isOpen_ball hU_conn Metric.isOpen_ball
      (Metric.mem_ball_self hρ) (hg₁.mono hsub₁) (hh₂.mono hsub₂) ha₁' hb₂').2
    by_contra! hg₂0
    have hψ0 : (fun w ↦ (g₂ * h₁) (u, w)) =ᶠ[𝓝 z₀] 0 :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
        fun w hw ↦ by simp [Pi.mul_apply, hg₂0 (u, w) (hsub₂ ⟨hu, hw⟩)]
    exact hne (by rw [((hev_eq u hu).trans hψ0).iteratedDeriv_eq]; simp)
  obtain ⟨a₂, ha₂⟩ := exists_hasSliceOrder ((convex_ball z₀ ρ₂).isConnected
    (Metric.nonempty_ball.mpr hρ₂)) (Metric.mem_ball_self hρ₂) hg₂ hg₂_ne
  obtain ⟨b₂, hb₂⟩ := exists_hasSliceOrder ((convex_ball z₀ ρ₂).isConnected
    (Metric.nonempty_ball.mpr hρ₂)) (Metric.mem_ball_self hρ₂) hh₂ hh₂_ne
  have ha₂' := hasSliceOrder_mono_open Metric.isOpen_ball hU₂_conn Metric.isOpen_ball
    (Metric.mem_ball_self hρ₂) hg₂ ha₂ (Metric.ball_subset_ball (min_le_right _ _))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  have hb₂' := hasSliceOrder_mono_open Metric.isOpen_ball hU₂_conn Metric.isOpen_ball
    (Metric.mem_ball_self hρ₂) hh₂ hb₂ (Metric.ball_subset_ball (min_le_right _ _))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  have hm_lhs := hasSliceOrder_mul Metric.isOpen_ball hU_conn Metric.isOpen_ball
    (Metric.mem_ball_self hρ) (hg₁.mono hsub₁) (hh₂.mono hsub₂) ha₁' hb₂'
  have hm_rhs : HasSliceOrder (g₁ * h₂) (Metric.ball (x : ℂ) r) z₀ (a₂ + b₁) := by
    have hrhs := hasSliceOrder_mul Metric.isOpen_ball hU_conn Metric.isOpen_ball
      (Metric.mem_ball_self hρ) (hg₂.mono hsub₂) (hh₁.mono hsub₁) ha₂' hb₁'
    exact ⟨fun i hi u hu ↦ by rw [(hev_eq u hu).iteratedDeriv_eq i]; exact hrhs.1 i hi u hu,
      let ⟨u, hu, hne⟩ := hrhs.2
      ⟨u, hu, by rwa [(hev_eq u hu).iteratedDeriv_eq (a₂ + b₁)]⟩⟩
  have heq_sum := hasSliceOrder_unique hm_lhs hm_rhs
  exact ⟨a₂, b₂, ha₂, hb₂, by omega⟩

/-- Core polydisc pole-propagation theorem under uniform two-sided `|σ * f(s₁, z₀ + σ)|` bounds.
If `f : ℂ × ℂ → ℂ` is meromorphic on all of `ℂ × ℂ`, then there cannot exist points `z₀ ≠ 0`
accumulating at `0` such that along `{s₂ = z₀}` for all real `s₁ > C` outside a countable set
`E`, `‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖` stays bounded between `c > 0` and `M` on `(0, δ)`. -/
theorem IsMeromorphicOn.no_dense_imag_poles_of_bounds {f : ℂ × ℂ → ℂ}
    (hf : IsMeromorphicOn f Set.univ)
    (hpoles : ∀ ε > 0, ∃ z₀ ∈ Metric.ball (0 : ℂ) ε, z₀ ≠ 0 ∧
      ∃ C : ℝ, ∃ E : Set ℝ, E.Countable ∧
        ∀ s₁ : ℝ, C < s₁ → s₁ ∉ E →
          ∃ c M δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ σ ∈ Set.Ioo 0 δ,
            c ≤ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ ∧ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ ≤ M) :
    False := by
  obtain ⟨r₀, hr₀, g₀, h₀, hg₀, hh₀, hh₀_ne, heq₀⟩ :=
    isMeromorphicOn_polydisc_at hf ((0 : ℂ), (0 : ℂ))
  have hvan₀ : ∀ s₁ ∈ Metric.ball (0 : ℂ) r₀,
      ∀ ε > 0, ∃ z₀ ∈ Metric.ball (0 : ℂ) ε, z₀ ≠ 0 ∧ h₀ (s₁, z₀) = 0 := by
    intro s₁ hs₁ ε hε
    obtain ⟨z₀, hz₀_ball, hz₀_ne, C, E, hE, hblow⟩ := hpoles (min ε r₀) (lt_min hε hr₀)
    have hz₀_r₀ : z₀ ∈ Metric.ball (0 : ℂ) r₀ :=
      Metric.ball_subset_ball (min_le_right _ _) hz₀_ball
    have hz₀_ε : z₀ ∈ Metric.ball (0 : ℂ) ε :=
      Metric.ball_subset_ball (min_le_left _ _) hz₀_ball
    let Good : Set ℝ := {x : ℝ | ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∃ g h : ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ ρ) ∧
      AnalyticOnNhd ℂ h (Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ ρ) ∧
      (∃ w ∈ Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ ρ, h w ≠ 0) ∧
      (∀ w ∈ Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ ρ, h w ≠ 0 → f w = g w / h w) ∧
      ∃ a b : ℕ, HasSliceOrder g (Metric.ball (x : ℂ) r) z₀ a ∧
        HasSliceOrder h (Metric.ball (x : ℂ) r) z₀ b ∧ (b : ℤ) - (a : ℤ) = 1}
    have hGood_open : IsOpen Good := by
      rw [Metric.isOpen_iff]
      rintro x ⟨r, ρ, hr, hρ, g, h, hg, hh, hh_ne, heq, a, b, ha, hb, hba⟩
      refine ⟨r, hr, fun y hy ↦ ?_⟩
      obtain ⟨hr', hsub_ball⟩ := real_ball_shrink hy
      let r' : ℝ := r - ‖(y : ℂ) - (x : ℂ)‖
      have hsub_prod : Metric.ball (y : ℂ) r' ×ˢ Metric.ball z₀ ρ ⊆
          Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ ρ := prod_mono hsub_ball Subset.rfl
      have hU_conn := (convex_ball (x : ℂ) r).isConnected (Metric.nonempty_ball.mpr hr)
      have hU'_ne : (Metric.ball (y : ℂ) r').Nonempty := Metric.nonempty_ball.mpr hr'
      exact ⟨r', ρ, hr', hρ, g, h, hg.mono hsub_prod, hh.mono hsub_prod,
        nonempty_open_exists_ne_zero_of_analyticOnNhd
          (hU_conn.prod ((convex_ball z₀ ρ).isConnected (Metric.nonempty_ball.mpr hρ)))
          hh hh_ne (Metric.isOpen_ball.prod Metric.isOpen_ball)
          (hU'_ne.prod (Metric.nonempty_ball.mpr hρ)) hsub_prod,
        fun w hw ↦ heq w (hsub_prod hw), a, b,
        hasSliceOrder_mono_open Metric.isOpen_ball hU_conn Metric.isOpen_ball
          (Metric.mem_ball_self hρ) hg ha hsub_ball Metric.isOpen_ball hU'_ne,
        hasSliceOrder_mono_open Metric.isOpen_ball hU_conn Metric.isOpen_ball
          (Metric.mem_ball_self hρ) hh hb hsub_ball Metric.isOpen_ball hU'_ne,
        hba⟩
    have hGood_compl_open : IsOpen Goodᶜ := by
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨r, hr, g, h, hg, hh, hh_ne, heq⟩ := isMeromorphicOn_polydisc_at hf (↑x, z₀)
      refine ⟨r, hr, fun y hy hyG ↦ hx ?_⟩
      obtain ⟨r₁, ρ₁, hr₁, hρ₁, g₁, h₁, hg₁, hh₁, hh₁_ne, heq₁, a₁, b₁, ha₁, hb₁, hba₁⟩ := hyG
      obtain ⟨hr', hsub_ball⟩ := real_ball_shrink hy
      let r' : ℝ := r - ‖(y : ℂ) - (x : ℂ)‖
      have hsub_prod : Metric.ball (y : ℂ) r' ×ˢ Metric.ball z₀ r ⊆
          Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ r := prod_mono hsub_ball Subset.rfl
      have hU_conn := (convex_ball (x : ℂ) r).isConnected (Metric.nonempty_ball.mpr hr)
      have hW_conn := (convex_ball z₀ r).isConnected (Metric.nonempty_ball.mpr hr)
      have hU'_ne : (Metric.ball (y : ℂ) r').Nonempty := Metric.nonempty_ball.mpr hr'
      have hh'_ne := nonempty_open_exists_ne_zero_of_analyticOnNhd (hU_conn.prod hW_conn) hh hh_ne
        (Metric.isOpen_ball.prod Metric.isOpen_ball)
        (hU'_ne.prod (Metric.nonempty_ball.mpr hr)) hsub_prod
      obtain ⟨a', b', ha', hb', hdiff'⟩ := hasSliceOrder_diff_eq_of_overlap hr₁ hρ₁ hr' hr
        hg₁ hh₁ hh₁_ne heq₁ (hg.mono hsub_prod) (hh.mono hsub_prod) hh'_ne
        (fun w hw ↦ heq w (hsub_prod hw)) ha₁ hb₁
      have hg_ne : ∃ w ∈ Metric.ball (x : ℂ) r ×ˢ Metric.ball z₀ r, g w ≠ 0 := by
        obtain ⟨u, hu, hne⟩ := ha'.2
        by_contra! hg0
        have hψ0 : (fun w ↦ g (u, w)) =ᶠ[𝓝 z₀] 0 :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
            fun w hw ↦ hg0 (u, w) ⟨hsub_ball hu, hw⟩
        exact hne (by rw [hψ0.iteratedDeriv_eq a']; simp)
      obtain ⟨a, ha⟩ := exists_hasSliceOrder hW_conn (Metric.mem_ball_self hr) hg hg_ne
      obtain ⟨b, hb⟩ := exists_hasSliceOrder hW_conn (Metric.mem_ball_self hr) hh hh_ne
      have ha_eq := hasSliceOrder_unique (hasSliceOrder_mono_open Metric.isOpen_ball hU_conn
        Metric.isOpen_ball (Metric.mem_ball_self hr) hg ha hsub_ball Metric.isOpen_ball hU'_ne) ha'
      have hb_eq := hasSliceOrder_unique (hasSliceOrder_mono_open Metric.isOpen_ball hU_conn
        Metric.isOpen_ball (Metric.mem_ball_self hr) hh hb hsub_ball Metric.isOpen_ball hU'_ne) hb'
      exact ⟨r, r, hr, hr, g, h, hg, hh, hh_ne, heq, a, b, ha, hb, by omega⟩
    let M : ℝ := max 1 (C + 1)
    have hM_Good : M ∈ Good := by
      obtain ⟨r, hr, g, h, hg, hh, hh_ne, heq⟩ := isMeromorphicOn_polydisc_at hf (↑M, z₀)
      have hCM : C < M := lt_of_lt_of_le (lt_add_one C) (le_max_right _ _)
      let α : ℝ := max C (M - r / 2)
      let β : ℝ := M + r / 2
      have hαβ : α < β := max_lt (by dsimp [β]; linarith) (by dsimp [β]; linarith)
      have hIoo : ∀ s₁ ∈ Set.Ioo α β, (s₁ : ℂ) ∈ Metric.ball (M : ℂ) r := fun t ht ↦ by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_lt]
        have ht1 : M - r / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
        have ht2 : t < M + r / 2 := ht.2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨a, b, ha, hb, hba⟩ := hasSliceOrder_sub_eq_one_of_blowup Metric.isOpen_ball
        ((convex_ball (M : ℂ) r).isConnected (Metric.nonempty_ball.mpr hr)) Metric.isOpen_ball
        ((convex_ball z₀ r).isConnected (Metric.nonempty_ball.mpr hr)) (Metric.mem_ball_self hr)
        hg hh hh_ne heq hαβ hIoo hE
        fun t ht htE ↦ hblow t (lt_of_le_of_lt (le_max_left _ _) ht.1) htE
      exact ⟨r, r, hr, hr, g, h, hg, hh, hh_ne, heq, a, b, ha, hb, hba⟩
    have hGood_univ : Good = Set.univ :=
      (isClopen_iff.mp ⟨isOpen_compl_iff.mp hGood_compl_open, hGood_open⟩).resolve_left
        (Set.Nonempty.ne_empty ⟨M, hM_Good⟩)
    obtain ⟨r₁, ρ₁, hr₁, hρ₁, g₁, h₁, hg₁, hh₁, hh₁_ne, heq₁, a₁, b₁, ha₁, hb₁, hba₁⟩ :=
      hGood_univ.symm.subset (mem_univ (0 : ℝ))
    have hz₀_norm : ‖z₀‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz₀_r₀
    let ρ₀' : ℝ := r₀ - ‖z₀‖
    have hρ₀' : 0 < ρ₀' := sub_pos.mpr hz₀_norm
    have hsub₀ : Metric.ball (0 : ℂ) r₀ ×ˢ Metric.ball z₀ ρ₀' ⊆
        Metric.ball (0 : ℂ) r₀ ×ˢ Metric.ball (0 : ℂ) r₀ :=
      prod_mono Subset.rfl fun u hu ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hu
        calc ‖u‖ = ‖(u - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖u - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ < ρ₀' + ‖z₀‖ := by linarith
          _ = r₀ := by dsimp [ρ₀']; ring
    have hP₀_conn := ((convex_ball (0 : ℂ) r₀).isConnected (Metric.nonempty_ball.mpr hr₀)).prod
      ((convex_ball (0 : ℂ) r₀).isConnected (Metric.nonempty_ball.mpr hr₀))
    have hh₀'_ne := nonempty_open_exists_ne_zero_of_analyticOnNhd hP₀_conn hh₀ hh₀_ne
      (Metric.isOpen_ball.prod Metric.isOpen_ball)
      ((Metric.nonempty_ball.mpr hr₀).prod (Metric.nonempty_ball.mpr hρ₀')) hsub₀
    obtain ⟨a₀, b₀, _, hb₀, hdiff₀⟩ := hasSliceOrder_diff_eq_of_overlap hr₁ hρ₁ hr₀ hρ₀'
      hg₁ hh₁ hh₁_ne heq₁ (hg₀.mono hsub₀) (hh₀.mono hsub₀) hh₀'_ne
      (fun w hw ↦ heq₀ w (hsub₀ hw)) ha₁ hb₁
    have hb₀_pos : 0 < b₀ := by omega
    exact ⟨z₀, hz₀_ε, hz₀_ne, by simpa using hb₀.1 0 hb₀_pos s₁ hs₁⟩
  obtain ⟨⟨s₁, w₀⟩, ⟨hs₁, hw₀⟩, hh₀_val⟩ := hh₀_ne
  have hslice_w : AnalyticOnNhd ℂ (fun z ↦ h₀ (s₁, z)) (Metric.ball (0 : ℂ) r₀) := fun z hz ↦
    AnalyticAt.comp (g := h₀) (f := fun z : ℂ ↦ (s₁, z))
      (hh₀ (s₁, z) ⟨hs₁, hz⟩) (analyticAt_pair_right s₁ z)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), h₀ (s₁, z) = 0 := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    obtain ⟨z₀, hz₀, hz₀_ne, h0⟩ := hvan₀ s₁ hs₁ ε hε
    exact ⟨z₀, hz₀, h0, hz₀_ne⟩
  have hvan_w := hslice_w.eqOn_zero_of_preconnected_of_frequently_eq_zero
    ((convex_ball (0 : ℂ) r₀).isConnected (Metric.nonempty_ball.mpr hr₀)).isPreconnected
    (Metric.mem_ball_self hr₀) hfreq
  exact hh₀_val (hvan_w hw₀)

/-- **Polydisc pole-propagation theorem**: a meromorphic function on all of `ℂ × ℂ` cannot
possess simple poles along `{s₂ = z₀}` (with nonzero limit `lim_{σ → 0⁺} σ * f (s₁, z₀ + σ)`)
for all sufficiently large real `s₁` outside a countable set, at a sequence of nonzero points `z₀`
accumulating at `0`. -/
theorem IsMeromorphicOn.no_dense_imag_poles {f : ℂ × ℂ → ℂ}
    (hf : IsMeromorphicOn f Set.univ)
    (hpoles : ∀ ε > 0, ∃ z₀ ∈ Metric.ball (0 : ℂ) ε, z₀ ≠ 0 ∧
      ∃ C : ℝ, ∃ E : Set ℝ, E.Countable ∧
        ∀ s₁ : ℝ, C < s₁ → s₁ ∉ E →
          ∃ L : ℂ, L ≠ 0 ∧
            Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ) * f (↑s₁, z₀ + ↑σ)) (𝓝[>] 0) (𝓝 L)) :
    False := by
  refine hf.no_dense_imag_poles_of_bounds fun ε hε ↦ ?_
  obtain ⟨z₀, hz₀_ball, hz₀_ne, C, E, hE, hlim⟩ := hpoles ε hε
  refine ⟨z₀, hz₀_ball, hz₀_ne, C, E, hE, fun s₁ hs₁ hs₁E ↦ ?_⟩
  obtain ⟨L, hL, htend⟩ := hlim s₁ hs₁ hs₁E
  have hnorm_tend : Filter.Tendsto (fun σ : ℝ ↦ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖)
      (𝓝[>] 0) (𝓝 ‖L‖) := htend.norm
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hev_bd : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ‖L‖ / 2 ≤ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ ∧ ‖(σ : ℂ) * f (↑s₁, z₀ + ↑σ)‖ ≤ 2 * ‖L‖ :=
    (hnorm_tend.eventually (Ici_mem_nhds (by linarith : ‖L‖ / 2 < ‖L‖))).and
      (hnorm_tend.eventually (Iic_mem_nhds (by linarith : ‖L‖ < 2 * ‖L‖)))
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hev_bd
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := hev_bd
  exact ⟨‖L‖ / 2, 2 * ‖L‖, δ, half_pos hL_pos, hδ_pos, fun σ hσ ↦ hδ_mem hσ⟩

/-- Sequence form of `IsMeromorphicOn.no_dense_imag_poles`: for `z k → 0` with `z k ≠ 0`,
simple poles along `{s₂ = z k}` for large `s₁` outside a countable set are impossible. -/
theorem IsMeromorphicOn.no_dense_imag_poles_seq {f : ℂ × ℂ → ℂ}
    (hf : IsMeromorphicOn f Set.univ)
    {z : ℕ → ℂ} (hz_tend : Filter.Tendsto z Filter.atTop (𝓝 0)) (hz_ne : ∀ k, z k ≠ 0)
    (hpoles : ∀ k, ∃ C : ℝ, ∃ E : Set ℝ, E.Countable ∧
      ∀ s₁ : ℝ, C < s₁ → s₁ ∉ E →
        ∃ L : ℂ, L ≠ 0 ∧
          Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ) * f (↑s₁, z k + ↑σ)) (𝓝[>] 0) (𝓝 L)) :
    False := by
  refine hf.no_dense_imag_poles fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hz_tend (Metric.ball_mem_nhds 0 hε))
  exact ⟨z N, hN N le_rfl, hz_ne N, hpoles N⟩

/-- Injective-sequence form of `IsMeromorphicOn.no_dense_imag_poles`. -/
theorem IsMeromorphicOn.no_dense_imag_poles_seq_injective {f : ℂ × ℂ → ℂ}
    (hf : IsMeromorphicOn f Set.univ)
    {z : ℕ → ℂ} (hz_tend : Filter.Tendsto z Filter.atTop (𝓝 0))
    (hz_inj : Function.Injective z)
    (hpoles : ∀ k, ∃ C : ℝ, ∃ E : Set ℝ, E.Countable ∧
      ∀ s₁ : ℝ, C < s₁ → s₁ ∉ E →
        ∃ L : ℂ, L ≠ 0 ∧
          Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ) * f (↑s₁, z k + ↑σ)) (𝓝[>] 0) (𝓝 L)) :
    False := by
  refine hf.no_dense_imag_poles fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hz_tend (Metric.ball_mem_nhds 0 hε))
  by_cases hN0 : z N = 0
  · have hN1 : z (N + 1) ≠ 0 := fun h ↦ absurd (hz_inj (h.trans hN0.symm)) (by omega)
    exact ⟨z (N + 1), hN (N + 1) (Nat.le_succ N), hN1, hpoles (N + 1)⟩
  · exact ⟨z N, hN N le_rfl, hN0, hpoles N⟩

/-- Unexceptional version of `IsMeromorphicOn.no_dense_imag_poles` with `E = ∅`. -/
theorem IsMeromorphicOn.no_dense_imag_poles_of_forall_gt {f : ℂ × ℂ → ℂ}
    (hf : IsMeromorphicOn f Set.univ)
    (hpoles : ∀ ε > 0, ∃ z₀ ∈ Metric.ball (0 : ℂ) ε, z₀ ≠ 0 ∧
      ∃ C : ℝ, ∀ s₁ : ℝ, C < s₁ →
        ∃ L : ℂ, L ≠ 0 ∧
          Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ) * f (↑s₁, z₀ + ↑σ)) (𝓝[>] 0) (𝓝 L)) :
    False :=
  hf.no_dense_imag_poles fun ε hε ↦ by
    obtain ⟨z₀, hz₀, hne, C, hlim⟩ := hpoles ε hε
    exact ⟨z₀, hz₀, hne, C, ∅, countable_empty, fun s₁ hs₁ _ ↦ hlim s₁ hs₁⟩

end Meromorphy

/-! ### 2. Nonvanishing on `Re(s) = 0` (`Im(s) ≠ 0`) -/

section Nonvanishing

/-- The Riemann zeta function has no zeros with `s.re ≤ 0` and `s.im ≠ 0`. -/
theorem riemannZeta_ne_zero_of_re_le_zero_of_im_ne_zero {s : ℂ}
    (hre : s.re ≤ 0) (him : s.im ≠ 0) : riemannZeta s ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hre).mp h0
  have him0 := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.neg_im, Complex.im_ofNat, Complex.natCast_im, Complex.add_im,
    Complex.one_im, mul_zero, zero_mul, add_zero, neg_zero] at him0
  exact him him0

/-- On the imaginary axis `s = t * I` (`t ≠ 0`), `riemannZeta ((t : ℂ) * Complex.I) ≠ 0`. -/
theorem riemannZeta_ne_zero_of_re_eq_zero {t : ℝ} (ht : t ≠ 0) :
    riemannZeta ((t : ℂ) * Complex.I) ≠ 0 :=
  riemannZeta_ne_zero_of_re_le_zero_of_im_ne_zero (by simp) (by simpa using ht)

/-- For any primitive Dirichlet character `χ`, `χ.LFunction s ≠ 0` whenever `s.re ≤ 0` and
`s.im ≠ 0`. -/
theorem LFunction_ne_zero_of_re_le_zero_of_im_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hre : s.re ≤ 0) (him : s.im ≠ 0) :
    χ.LFunction s ≠ 0 := by
  intro h0
  have hγ := ((χ.LFunction_eq_zero_iff_of_re_nonpos hχ hre).mp h0).1
  rcases χ.even_or_odd with he | ho
  · obtain ⟨n, hn⟩ := (χ.gammaFactor_eq_zero_iff_of_even he).mp hγ
    have him0 := congrArg Complex.im hn
    simp only [Complex.neg_im, Complex.mul_im, Complex.im_ofNat, Complex.natCast_im,
      mul_zero, zero_mul, add_zero, neg_zero] at him0
    exact him him0
  · obtain ⟨n, hn⟩ := (χ.gammaFactor_eq_zero_iff_of_odd ho).mp hγ
    have him0 := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.one_im, Complex.neg_im, Complex.mul_im,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, zero_mul, add_zero, neg_zero] at him0
    exact him him0

/-- On the imaginary axis `s = t * I` (`t ≠ 0`), `χ.LFunction ((t : ℂ) * Complex.I) ≠ 0` for
every primitive Dirichlet character `χ`. -/
theorem LFunction_ne_zero_of_re_eq_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {t : ℝ} (ht : t ≠ 0) :
    χ.LFunction ((t : ℂ) * Complex.I) ≠ 0 :=
  LFunction_ne_zero_of_re_le_zero_of_im_ne_zero hχ (by simp) (by simpa using ht)

end Nonvanishing

/-! ### 3. Prime-Power Separation and Euler-Factor Lower Bounds -/

section PrimePowerBounds

/-- For distinct primes `p ≠ p₀` and any exponent `k : ℕ`, `p₀ ^ k ≠ p`. -/
theorem prime_pow_ne_prime {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime) (hne : p ≠ p₀)
    (k : ℕ) : p₀ ^ k ≠ p := by
  intro h
  have hdvd : p ∣ p₀ ^ k := h ▸ dvd_rfl
  exact hne ((Nat.dvd_prime hp₀).mp (hp.dvd_of_dvd_pow hdvd) |>.resolve_left hp.ne_one)

/-- For distinct primes `p ≠ p₀` and any exponent `k : ℕ`, `p₀ ^ k ≠ p ^ 2`. -/
theorem prime_pow_ne_prime_sq {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime) (hne : p ≠ p₀)
    (k : ℕ) : p₀ ^ k ≠ p ^ 2 := by
  intro h
  have hdvd : p ∣ p₀ ^ k := h ▸ dvd_pow_self p (by norm_num)
  exact hne ((Nat.dvd_prime hp₀).mp (hp.dvd_of_dvd_pow hdvd) |>.resolve_left hp.ne_one)

/-- For distinct primes `p ≠ p₀` and any `k : ℕ`, `1 ≤ |(p : ℝ) - (p₀ : ℝ) ^ k|`. -/
theorem abs_prime_sub_prime_pow_ge_one {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime)
    (hne : p ≠ p₀) (k : ℕ) :
    (1 : ℝ) ≤ |(p : ℝ) - (p₀ : ℝ) ^ k| := by
  have hne' : p₀ ^ k ≠ p := prime_pow_ne_prime hp hp₀ hne k
  have h1 : (1 : ℝ) ≤ |((p : ℤ) - (p₀ ^ k : ℤ) : ℝ)| := by
    have hneZ : (p : ℤ) ≠ (p₀ ^ k : ℤ) := by exact_mod_cast hne'.symm
    have habs : (1 : ℤ) ≤ |(p : ℤ) - (p₀ ^ k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hneZ)
    exact_mod_cast habs
  simpa using h1

/-- For distinct primes `p ≠ p₀` and any `k : ℕ`, `1 ≤ |(p₀ : ℝ) ^ k - (p : ℝ) ^ 2|`. -/
theorem abs_prime_sq_sub_prime_pow_ge_one {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime)
    (hne : p ≠ p₀) (k : ℕ) :
    (1 : ℝ) ≤ |(p₀ : ℝ) ^ k - (p : ℝ) ^ 2| := by
  have hne' : p₀ ^ k ≠ p ^ 2 := prime_pow_ne_prime_sq hp hp₀ hne k
  have h1 : (1 : ℝ) ≤ |((p₀ ^ k : ℤ) - (p ^ 2 : ℤ) : ℝ)| := by
    have hneZ : (p₀ ^ k : ℤ) ≠ (p ^ 2 : ℤ) := by exact_mod_cast hne'
    have habs : (1 : ℤ) ≤ |(p₀ ^ k : ℤ) - (p ^ 2 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hneZ)
    exact_mod_cast habs
  simpa using h1

private lemma abs_log_sub_log_ge_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| / max a b ≤ |Real.log a - Real.log b| := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, abs_sub_comm a b, abs_sub_comm (Real.log a) (Real.log b),
      abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab))]
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : 1 - a / b ≤ Real.log b - Real.log a := by linarith
    simpa [one_sub_div hb.ne'] using h2
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba))]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    have h2 : 1 - b / a ≤ Real.log a - Real.log b := by linarith
    simpa [one_sub_div ha.ne'] using h2

/-- Trigonometric prime-logarithm lower bound: for any distinct primes `p ≠ p₀`,
`1 / (p * Real.log p₀) ≤ |Real.sin (Real.pi * Real.log p / Real.log p₀)|`. -/
theorem abs_sin_pi_mul_log_div_log_ge {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime)
    (hne : p ≠ p₀) :
    1 / ((p : ℝ) * Real.log p₀) ≤ |Real.sin (Real.pi * Real.log p / Real.log p₀)| := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp₀_pos : (0 : ℝ) < p₀ := Nat.cast_pos.mpr hp₀.pos
  have hlog_p_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog_p₀_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  let x : ℝ := Real.log p / Real.log p₀
  let kℤ : ℤ := round x
  have hround : |x - (kℤ : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hk_nonneg : 0 ≤ kℤ := by
    have hk_gt : (-1 : ℝ) < (kℤ : ℝ) := by
      have hx_pos : 0 < x := div_pos hlog_p_pos hlog_p₀_pos
      linarith [(abs_le.mp hround).2]
    have hZ : (-1 : ℤ) < kℤ := by exact_mod_cast hk_gt
    omega
  let k : ℕ := kℤ.toNat
  have hk_cast : (k : ℝ) = (kℤ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nonneg
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (x - k))| := by
    have hadd : Real.pi * x = Real.pi * (x - k) + (kℤ : ℤ) * Real.pi := by
      rw [hk_cast]
      ring
    rw [hadd, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hle_half_pi : |Real.pi * (x - k)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, hk_cast]
    nlinarith [Real.pi_pos]
  have hjordan : 2 * |x - k| ≤ |Real.sin (Real.pi * (x - k))| := by
    have h1 := Real.mul_abs_le_abs_sin hle_half_pi
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1
    have h2 : 2 / Real.pi * (Real.pi * |x - k|) = 2 * |x - k| := by field_simp [Real.pi_ne_zero]
    linarith
  have hdiff_log : 1 / (2 * (p : ℝ)) ≤ |Real.log p - Real.log ((p₀ : ℝ) ^ k)| := by
    have hpk_pos : (0 : ℝ) < (p₀ : ℝ) ^ k := pow_pos hp₀_pos k
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hhalf_le : 1 / (2 * (p : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    rcases le_or_gt (2 * (p : ℝ)) ((p₀ : ℝ) ^ k) with hlarge | hlt1
    · have h1 : Real.log 2 ≤ Real.log ((p₀ : ℝ) ^ k) - Real.log p := by
        have hle := Real.log_le_log (by positivity) hlarge
        rw [Real.log_mul two_ne_zero hp_pos.ne'] at hle
        linarith
      exact (hhalf_le.trans hlog2).trans (h1.trans (by rw [abs_sub_comm]; exact le_abs_self _))
    · rcases le_or_gt (2 * (p₀ : ℝ) ^ k) (p : ℝ) with hsmall | hlt2
      · have h1 : Real.log 2 ≤ Real.log (p : ℝ) - Real.log ((p₀ : ℝ) ^ k) := by
          have hle := Real.log_le_log (by positivity) hsmall
          rw [Real.log_mul two_ne_zero hpk_pos.ne'] at hle
          linarith
        exact (hhalf_le.trans hlog2).trans (h1.trans (le_abs_self _))
      · have hmax : max (p : ℝ) ((p₀ : ℝ) ^ k) ≤ 2 * (p : ℝ) :=
          max_le (by linarith) hlt1.le
        have hgap := abs_prime_sub_prime_pow_ge_one hp hp₀ hne k
        have hmvt := abs_log_sub_log_ge_of_pos hp_pos hpk_pos
        calc 1 / (2 * (p : ℝ)) ≤ |(p : ℝ) - (p₀ : ℝ) ^ k| / (2 * (p : ℝ)) :=
              div_le_div_of_nonneg_right hgap (by positivity)
          _ ≤ |(p : ℝ) - (p₀ : ℝ) ^ k| / max (p : ℝ) ((p₀ : ℝ) ^ k) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (lt_max_of_lt_left hp_pos) hmax
          _ ≤ |Real.log p - Real.log ((p₀ : ℝ) ^ k)| := hmvt
  have hxk_eq : |x - k| = |Real.log p - Real.log ((p₀ : ℝ) ^ k)| / Real.log p₀ := by
    rw [Real.log_pow]
    have : x - k = (Real.log p - k * Real.log p₀) / Real.log p₀ := by
      dsimp [x]; field_simp [hlog_p₀_pos.ne']
    rw [this, abs_div, abs_of_pos hlog_p₀_pos]
  calc 1 / ((p : ℝ) * Real.log p₀)
      = 2 * (1 / (2 * (p : ℝ))) / Real.log p₀ := by field_simp [hp_pos.ne', hlog_p₀_pos.ne']
    _ ≤ 2 * |Real.log p - Real.log ((p₀ : ℝ) ^ k)| / Real.log p₀ := by gcongr
    _ = 2 * |x - k| := by rw [hxk_eq]; ring
    _ ≤ |Real.sin (Real.pi * (x - k))| := hjordan
    _ = |Real.sin (Real.pi * Real.log p / Real.log p₀)| := by
        rw [← hsin_eq]; dsimp [x]; ring_nf

/-- Sharp Euler-factor lower bound for `1 - p^{-2(σ + iπ / log p₀)}` across distinct primes
`p ≠ p₀` and any real `σ`: `1 / (2 * p * (1 + log p₀)) ≤ ‖1 - p^{-2(σ + iπ / log p₀)}‖`. -/
theorem norm_one_sub_prime_cpow_neg_two_ge {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime)
    (hne : p ≠ p₀) (σ : ℝ) :
    1 / (2 * (p : ℝ) * (1 + Real.log p₀)) ≤
      ‖1 - (p : ℂ) ^ (-2 * ((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀)))‖ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog_p₀_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  let r : ℝ := Real.exp (-2 * σ * Real.log p)
  let φ : ℝ := Real.pi * Real.log p / Real.log p₀
  have hr_pos : 0 < r := Real.exp_pos _
  have hcpow_eq : (p : ℂ) ^ (-2 * ((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀))) =
      (r : ℂ) * ((Real.cos (2 * φ) : ℂ) - (Real.sin (2 * φ) : ℂ) * Complex.I) := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [Complex.cpow_def_of_ne_zero hpC, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hp_pos.le]
    have hexp_arg : (Real.log p : ℂ) * (-2 * ((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀))) =
        ((-2 * σ * Real.log p : ℝ) : ℂ) + ((- (2 * φ) : ℝ) : ℂ) * Complex.I := by
      dsimp [φ]; push_cast; ring
    rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]
    dsimp [r]; push_cast; ring
  have hnorm_sq :
      ‖1 - (p : ℂ) ^ (-2 * ((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀)))‖ ^ 2 =
        (1 - r) ^ 2 + 4 * r * Real.sin φ ^ 2 := by
    rw [hcpow_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (1 - (r : ℂ) * ((Real.cos (2 * φ) : ℂ) -
        (Real.sin (2 * φ) : ℂ) * Complex.I)).re = 1 - r * Real.cos (2 * φ) := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im]
      ring
    have him : (1 - (r : ℂ) * ((Real.cos (2 * φ) : ℂ) -
        (Real.sin (2 * φ) : ℂ) * Complex.I)).im = r * Real.sin (2 * φ) := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re]
      ring
    rw [hre, him]
    have htrig1 : Real.cos (2 * φ) ^ 2 + Real.sin (2 * φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have htrig2 : 1 - Real.cos (2 * φ) = 2 * Real.sin φ ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    calc (1 - r * Real.cos (2 * φ)) * (1 - r * Real.cos (2 * φ)) +
          (r * Real.sin (2 * φ)) * (r * Real.sin (2 * φ))
        = 1 - 2 * r * Real.cos (2 * φ) +
            r ^ 2 * (Real.cos (2 * φ) ^ 2 + Real.sin (2 * φ) ^ 2) := by ring
      _ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos (2 * φ)) := by rw [htrig1]; ring
      _ = (1 - r) ^ 2 + 4 * r * Real.sin φ ^ 2 := by rw [htrig2]; ring
  let B : ℝ := 1 / (2 * (p : ℝ) * (1 + Real.log p₀))
  have hB_pos : 0 < B := by positivity
  have hB_sq : B ^ 2 ≤
      ‖1 - (p : ℂ) ^ (-2 * ((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀)))‖ ^ 2 := by
    rw [hnorm_sq]
    rcases le_or_gt r (1 / 2) with hr_half | hr_half
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hB_le : B ≤ 1 / 2 := by
        dsimp [B]
        refine div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 2) ?_
        nlinarith
      exact (by nlinarith [sq_nonneg (1 - r - B)] : B ^ 2 ≤ (1 - r) ^ 2).trans
        (le_add_of_nonneg_right (by positivity))
    · have hB_le : B ≤ 1 / ((p : ℝ) * Real.log p₀) := by
        dsimp [B]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos hp_pos hlog_p₀_pos) ?_
        nlinarith
      have hB_sin : B ≤ |Real.sin φ| :=
        hB_le.trans (by simpa [φ] using abs_sin_pi_mul_log_div_log_ge hp hp₀ hne)
      have hB_sq_sin : B ^ 2 ≤ Real.sin φ ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin φ)]) hB_sin
      have hsin_sq : Real.sin φ ^ 2 ≤ 4 * r * Real.sin φ ^ 2 := by
        have : 1 ≤ 4 * r := by linarith
        nlinarith [sq_nonneg (Real.sin φ)]
      exact (hB_sq_sin.trans hsin_sq).trans (le_add_of_nonneg_left (sq_nonneg _))
  exact le_of_sq_le_sq hB_sq (norm_nonneg _)

/-- Quadratic-denominator variant of `norm_one_sub_prime_cpow_neg_two_ge` for `p ≠ p₀` and `σ : ℝ`:
`1 / (4 * p^2 * (1 + log p₀)) ≤ ‖1 - p^{-2(σ + iπ / log p₀)}‖`. -/
theorem one_div_four_sq_le_norm_one_sub_prime_cpow_neg_two {p p₀ : ℕ}
    (hp : p.Prime) (hp₀ : p₀.Prime) (hne : p ≠ p₀) (σ : ℝ) :
    1 / (4 * (p : ℝ) ^ 2 * (1 + Real.log p₀)) ≤
      ‖1 - (p : ℂ) ^ (-2 * ((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀)))‖ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hp_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hlog_pos : 0 < 1 + Real.log p₀ := by
    linarith [Real.log_pos (by exact_mod_cast hp₀.one_lt : (1 : ℝ) < p₀)]
  have hle : 1 / (4 * (p : ℝ) ^ 2 * (1 + Real.log p₀)) ≤
      1 / (2 * (p : ℝ) * (1 + Real.log p₀)) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    nlinarith
  exact hle.trans (norm_one_sub_prime_cpow_neg_two_ge hp hp₀ hne σ)

private lemma norm_one_pm_prime_cpow_neg_ge_aux {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime)
    (hne : p ≠ p₀) {σ : ℝ} (hσ : 0 ≤ σ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    1 / (4 * (p : ℝ) ^ 2 * (1 + Real.log p₀)) ≤
      ‖1 + ε * (p : ℂ) ^ (-((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀)))‖ := by
  let s : ℂ := (σ : ℂ) + Complex.I * (Real.pi / Real.log p₀)
  have hpow_le : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    have hre : (-s).re = -σ := by
      simp only [s, ← Complex.ofReal_div, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
        sub_zero, add_zero]
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by linarith)
  have hother_le : ‖1 - ε * (p : ℂ) ^ (-s)‖ ≤ 2 := by
    have hnorm_e : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
    calc ‖1 - ε * (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖ε‖ * ‖(p : ℂ) ^ (-s)‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ 1 + 1 * 1 := by rw [norm_one, hnorm_e]; linarith
      _ = 2 := by norm_num
  have hfac : 1 - (p : ℂ) ^ (-2 * s) =
      (1 + ε * (p : ℂ) ^ (-s)) * (1 - ε * (p : ℂ) ^ (-s)) := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hsq : (p : ℂ) ^ (-2 * s) = ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [sq, ← Complex.cpow_add _ _ hpC]; congr 1; ring
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
    calc 1 - (p : ℂ) ^ (-2 * s) = 1 - ε ^ 2 * ((p : ℂ) ^ (-s)) ^ 2 := by rw [hsq, hε2, one_mul]
      _ = (1 + ε * (p : ℂ) ^ (-s)) * (1 - ε * (p : ℂ) ^ (-s)) := by ring
  have hlog_pos : 0 < 1 + Real.log p₀ := by
    linarith [Real.log_pos (by exact_mod_cast hp₀.one_lt : (1 : ℝ) < p₀)]
  have h2 : 1 / (2 * (p : ℝ) * (1 + Real.log p₀)) ≤ 2 * ‖1 + ε * (p : ℂ) ^ (-s)‖ := by
    calc 1 / (2 * (p : ℝ) * (1 + Real.log p₀))
        ≤ ‖1 - (p : ℂ) ^ (-2 * s)‖ := norm_one_sub_prime_cpow_neg_two_ge hp hp₀ hne σ
      _ = ‖1 + ε * (p : ℂ) ^ (-s)‖ * ‖1 - ε * (p : ℂ) ^ (-s)‖ := by rw [hfac, norm_mul]
      _ ≤ ‖1 + ε * (p : ℂ) ^ (-s)‖ * 2 := mul_le_mul_of_nonneg_left hother_le (norm_nonneg _)
      _ = 2 * ‖1 + ε * (p : ℂ) ^ (-s)‖ := by ring
  have h1 : 1 / (4 * (p : ℝ) * (1 + Real.log p₀)) ≤ ‖1 + ε * (p : ℂ) ^ (-s)‖ := by
    calc 1 / (4 * (p : ℝ) * (1 + Real.log p₀))
        = (1 / (2 * (p : ℝ) * (1 + Real.log p₀))) / 2 := by field_simp; ring
      _ ≤ (2 * ‖1 + ε * (p : ℂ) ^ (-s)‖) / 2 := by gcongr
      _ = ‖1 + ε * (p : ℂ) ^ (-s)‖ := by ring
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hp_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hle : 1 / (4 * (p : ℝ) ^ 2 * (1 + Real.log p₀)) ≤
      1 / (4 * (p : ℝ) * (1 + Real.log p₀)) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    nlinarith
  exact hle.trans h1

/-- Lower bound for `1 - p^{-(σ + iπ / log p₀)}` across distinct primes `p ≠ p₀` and `σ ≥ 0`:
`1 / (4 * p^2 * (1 + log p₀)) ≤ ‖1 - p^{-(σ + iπ / log p₀)}‖`. -/
theorem norm_one_sub_prime_cpow_neg_ge {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime)
    (hne : p ≠ p₀) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 / (4 * (p : ℝ) ^ 2 * (1 + Real.log p₀)) ≤
      ‖1 - (p : ℂ) ^ (-((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀)))‖ := by
  simpa [sub_eq_add_neg] using
    norm_one_pm_prime_cpow_neg_ge_aux hp hp₀ hne hσ (-1) (Or.inr rfl)

/-- Lower bound for `1 + p^{-(σ + iπ / log p₀)}` across distinct primes `p ≠ p₀` and `σ ≥ 0`:
`1 / (4 * p^2 * (1 + log p₀)) ≤ ‖1 + p^{-(σ + iπ / log p₀)}‖`. -/
theorem norm_one_add_prime_cpow_neg_ge {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime)
    (hne : p ≠ p₀) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 / (4 * (p : ℝ) ^ 2 * (1 + Real.log p₀)) ≤
      ‖1 + (p : ℂ) ^ (-((σ : ℂ) + Complex.I * (Real.pi / Real.log p₀)))‖ := by
  simpa using norm_one_pm_prime_cpow_neg_ge_aux hp hp₀ hne hσ 1 (Or.inl rfl)

/-- For any odd prime `p ≠ 2`, `(2 : ℂ) ^ (-(Complex.I * (Real.pi / Real.log p))) ≠ 1` and
`≠ -1`. -/
theorem two_cpow_ne_pm_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ℂ) ^ (-(Complex.I * (Real.pi / Real.log p))) ≠ 1 ∧
      (2 : ℂ) ^ (-(Complex.I * (Real.pi / Real.log p))) ≠ -1 := by
  have hlog_pos : 0 < 1 + Real.log p := by
    linarith [Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)]
  have hbd_pos : (0 : ℝ) < 1 / (4 * (2 : ℝ) ^ 2 * (1 + Real.log p)) := by positivity
  have hsub := norm_one_sub_prime_cpow_neg_ge Nat.prime_two hp hp2.symm (σ := 0) le_rfl
  have hadd := norm_one_add_prime_cpow_neg_ge Nat.prime_two hp hp2.symm (σ := 0) le_rfl
  simp only [Complex.ofReal_zero, zero_add, Nat.cast_ofNat] at hsub hadd
  refine ⟨fun h1 ↦ ?_, fun hneg1 ↦ ?_⟩
  · rw [h1, sub_self, norm_zero] at hsub
    linarith
  · rw [hneg1, add_neg_cancel, norm_zero] at hadd
    linarith

/-- For any odd prime `p ≠ 2`, `(2 : ℂ) ^ (-(Complex.I * (Real.pi / Real.log p))) ≠ 1`. -/
theorem two_cpow_ne_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ℂ) ^ (-(Complex.I * (Real.pi / Real.log p))) ≠ 1 :=
  (two_cpow_ne_pm_one hp hp2).1

/-- For any odd prime `p ≠ 2`, `(2 : ℂ) ^ (-(Complex.I * (Real.pi / Real.log p))) ≠ -1`. -/
theorem two_cpow_ne_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ℂ) ^ (-(Complex.I * (Real.pi / Real.log p))) ≠ -1 :=
  (two_cpow_ne_pm_one hp hp2).2

end PrimePowerBounds

/-! ### 4. Right-Half-Plane Polynomial Growth Bounds (`0 < s.re`) -/

section HalfPlaneBounds

/-- Explicit Abel-summation and Pólya–Vinogradov bound for a non-principal Dirichlet $L$-function
on the open right half-plane `0 < s.re`:
`‖χ.LFunction s‖ ≤ 2 * Real.sqrt N * (1 + Real.log N) * (1 + ‖s‖ / s.re)`. -/
theorem norm_LFunction_le_of_re_pos {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ 2 * Real.sqrt N * (1 + Real.log N) * (1 + ‖s‖ / s.re) := by
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ ‖∑ n ∈ Finset.range M, LSeries.term (fun k ↦ (χ k : ℂ)) s n‖)
      Filter.atTop (𝓝 ‖χ.LFunction s‖) := by
    rw [DirichletCharacter.LFunction_eq_orderedSum hχ hs]
    exact (DirichletCharacter.LSeriesConverges_of_re_pos hχ hs).tendsto_sum_term_orderedSum.norm
  have hbd : ∀ᶠ M : ℕ in Filter.atTop,
      ‖∑ n ∈ Finset.range M, LSeries.term (fun k ↦ (χ k : ℂ)) s n‖ ≤
        2 * Real.sqrt N * (1 + Real.log N) * (1 + ‖s‖ / s.re) := by
    refine Filter.eventually_atTop.mpr ⟨2, fun M hM ↦ ?_⟩
    have hsum_eq : ∑ n ∈ Finset.range M, LSeries.term (fun k ↦ (χ k : ℂ)) s n =
        ∑ n ∈ Finset.Ico 1 M, (χ n : ℂ) * (n : ℂ) ^ (-s) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M),
        LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
    rw [hsum_eq]
    have habel := LSeries.norm_sum_Ico_mul_le_of_partial_bound
      (fun n : ℕ ↦ (χ n : ℂ)) (fun n : ℕ ↦ (n : ℂ) ^ (-s)) (M := 1) (N := M)
      (B := 2 * Real.sqrt N * (1 + Real.log N)) (by omega)
      fun P _ _ ↦ DirichletCharacter.norm_sum_Ico_le_polyaVinogradov hχ 1 P
    have hlast : ‖((M - 1 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
      have hM1 : 1 ≤ M - 1 := by omega
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hM1),
        Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM1) (by linarith)
    have hvar : ∑ k ∈ Finset.Ico 1 (M - 1),
        ‖(k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ / s.re := by
      simpa using LSeries.sum_Ico_norm_cpow_neg_sub_succ_le hs le_rfl (by omega : 1 ≤ M - 1)
    have hB_nn : 0 ≤ 2 * Real.sqrt N * (1 + Real.log N) := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
      have := Real.log_nonneg hN1
      positivity
    exact habel.trans (mul_le_mul_of_nonneg_left (add_le_add hlast hvar) hB_nn)
  exact le_of_tendsto hlim hbd

/-- Polynomial-in-`s` and `N^{1/2} log N` form of `norm_LFunction_le_of_re_pos`:
`‖χ.LFunction s‖ ≤ 4 * (1 + ‖s‖) / s.re * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log N)`. -/
theorem norm_LFunction_le_div_re_of_re_pos {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤
      4 * (1 + ‖s‖) / s.re * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log N) := by
  have h1 : 1 + ‖s‖ / s.re ≤ 2 * (1 + ‖s‖) / s.re := by
    have hre_le : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have hdiv : 1 ≤ ‖s‖ / s.re := (one_le_div hs).mpr hre_le
    have hle1 : 1 + ‖s‖ / s.re ≤ 2 * (‖s‖ / s.re) := by linarith
    have hle2 : 2 * (‖s‖ / s.re) ≤ 2 * (1 + ‖s‖) / s.re := by
      rw [mul_div_assoc']
      gcongr
      linarith
    exact hle1.trans hle2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hlog_nn : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  have hB_nn : 0 ≤ 2 * Real.sqrt N * (1 + Real.log N) := by positivity
  calc ‖χ.LFunction s‖
      ≤ 2 * Real.sqrt N * (1 + Real.log N) * (1 + ‖s‖ / s.re) :=
        norm_LFunction_le_of_re_pos hχ hs
    _ ≤ 2 * Real.sqrt N * (1 + Real.log N) * (2 * (1 + ‖s‖) / s.re) :=
        mul_le_mul_of_nonneg_left h1 hB_nn
    _ = 4 * (1 + ‖s‖) / s.re * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log N) := by
        rw [Real.sqrt_eq_rpow]; ring

/-- On any compact set `K ⊆ ℂ`, `(s - 1) * riemannZeta s` is uniformly bounded. -/
theorem exists_bound_sub_one_mul_riemannZeta_on_isCompact {K : Set ℂ} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K, ‖(s - 1) * riemannZeta s‖ ≤ M := by
  let Z₁ := DirichletCharacter.LFunctionTrivChar₁ 1
  have hcont : ContinuousOn Z₁ K :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M₀ 0, le_max_right _ _, fun s hs ↦ ?_⟩
  rcases eq_or_ne s 1 with rfl | hs1
  · simp
  · have hval : Z₁ s = (s - 1) * riemannZeta s := by
      simp only [Z₁, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [← hval]
    exact (hM₀ s hs).trans (le_max_left _ _)

/-- For `N ≠ 0` and `0 ≤ s.re`, the Euler-factor product `∏ p ∈ N.primeFactors, (1 - p ^ (-s))`
has norm at most `N`. -/
theorem prod_primeFactors_norm_one_sub_cpow_le {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ (N : ℝ) := by
  calc ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖
      = ∏ p ∈ N.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ := norm_prod _ _
    _ ≤ ∏ p ∈ N.primeFactors, (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
        have hpow_le : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp_prime.one_le)
            (by linarith)
        calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith
          _ ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    _ = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)

/-- For any modulus `N ≥ 1` and `0 ≤ s.re`,
`‖(s - 1) * (1 : DirichletCharacter ℂ N).LFunction s‖ ≤ N * ‖(s - 1) * riemannZeta s‖`. -/
theorem norm_sub_one_mul_LFunctionTrivChar_le {N : ℕ} [NeZero N] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(s - 1) * (1 : DirichletCharacter ℂ N).LFunction s‖ ≤
      (N : ℝ) * ‖(s - 1) * riemannZeta s‖ := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp
  · change ‖(s - 1) * DirichletCharacter.LFunctionTrivChar N s‖ ≤
        (N : ℝ) * ‖(s - 1) * riemannZeta s‖
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1]
    rw [show (s - 1) * ((∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s) =
        (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * ((s - 1) * riemannZeta s) by ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_right
      (prod_primeFactors_norm_one_sub_cpow_le (NeZero.ne N) hs) (norm_nonneg _)

/-- Uniform compact bound for non-principal Dirichlet $L$-functions: for every compact
`K ⊆ {s : ℂ | 0 < s.re}`, there exists `C ≥ 0` (independent of `N`, `χ`, and `s`) such that
`‖χ.LFunction s‖ ≤ C * Real.sqrt N * (1 + Real.log N)` for all `χ ≠ 1` and `s ∈ K`. -/
theorem exists_bound_LFunction_ne_one_on_isCompact {K : Set ℂ} (hK : IsCompact K)
    (hK_pos : K ⊆ {s : ℂ | 0 < s.re}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {χ : DirichletCharacter ℂ N}, χ ≠ 1 →
      ∀ s ∈ K, ‖χ.LFunction s‖ ≤ C * Real.sqrt N * (1 + Real.log N) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨s_min, hs_minK, hs_min⟩ :=
      hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
    obtain ⟨s_max, hs_maxK, hs_max⟩ :=
      hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hδ : 0 < s_min.re := hK_pos hs_minK
    let C : ℝ := 2 * (1 + ‖s_max‖ / s_min.re)
    refine ⟨C, by positivity, fun N _ χ hχ s hs ↦ ?_⟩
    have hre : s_min.re ≤ s.re := hs_min hs
    have hnorm : ‖s‖ ≤ ‖s_max‖ := hs_max hs
    have hratio : 1 + ‖s‖ / s.re ≤ 1 + ‖s_max‖ / s_min.re := by gcongr
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hlog_nn : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
    have hB_nn : 0 ≤ 2 * Real.sqrt N * (1 + Real.log N) := by positivity
    calc ‖χ.LFunction s‖
        ≤ 2 * Real.sqrt N * (1 + Real.log N) * (1 + ‖s‖ / s.re) :=
          norm_LFunction_le_of_re_pos hχ (hK_pos hs)
      _ ≤ 2 * Real.sqrt N * (1 + Real.log N) * (1 + ‖s_max‖ / s_min.re) :=
          mul_le_mul_of_nonneg_left hratio hB_nn
      _ = C * Real.sqrt N * (1 + Real.log N) := by dsimp [C]; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨0, le_rfl, fun _ _ _ _ _ hs ↦ False.elim hs⟩

/-- Uniform compact polynomial-in-`N` bound for `(s - 1) * χ.LFunction s` across **all**
Dirichlet characters `χ : DirichletCharacter ℂ N` (both principal and non-principal): for every
compact `K ⊆ {s : ℂ | 0 < s.re}`, there exists `C ≥ 0` (independent of `N`, `χ`, and `s`) such
that `‖(s - 1) * χ.LFunction s‖ ≤ C * N * (1 + Real.log N)` for all `s ∈ K`. -/
theorem exists_bound_sub_one_mul_LFunction_on_isCompact {K : Set ℂ} (hK : IsCompact K)
    (hK_pos : K ⊆ {s : ℂ | 0 < s.re}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      ∀ s ∈ K, ‖(s - 1) * χ.LFunction s‖ ≤ C * (N : ℝ) * (1 + Real.log N) := by
  obtain ⟨C₀, hC₀, hne_one⟩ := exists_bound_LFunction_ne_one_on_isCompact hK hK_pos
  obtain ⟨M₀, hM₀, hzeta⟩ := exists_bound_sub_one_mul_riemannZeta_on_isCompact hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R 0 + 1
  have hR₀ : ∀ s ∈ K, ‖s - 1‖ ≤ R₀ := fun s hs ↦ by
    have hs_ball : ‖s‖ ≤ max R 0 := by
      have h1 : dist s 0 ≤ R := Metric.mem_closedBall.mp (hR hs)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ R₀ := by rw [norm_one]; dsimp [R₀]; linarith
  refine ⟨max (R₀ * C₀) M₀, by positivity, fun N _ χ s hs ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hlog1 : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  have hsqrt_le : Real.sqrt N ≤ (N : ℝ) := by
    calc Real.sqrt N ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
  rcases eq_or_ne χ 1 with rfl | hχ
  · calc ‖(s - 1) * (1 : DirichletCharacter ℂ N).LFunction s‖
        ≤ (N : ℝ) * ‖(s - 1) * riemannZeta s‖ :=
          norm_sub_one_mul_LFunctionTrivChar_le (hK_pos hs).le
      _ ≤ (N : ℝ) * M₀ := mul_le_mul_of_nonneg_left (hzeta s hs) (Nat.cast_nonneg N)
      _ ≤ M₀ * (N : ℝ) * (1 + Real.log N) := by
          rw [mul_comm (N : ℝ) M₀]
          exact le_mul_of_one_le_right (by positivity) hlog1
      _ ≤ max (R₀ * C₀) M₀ * (N : ℝ) * (1 + Real.log N) := by
          gcongr
          exact le_max_right _ _
  · calc ‖(s - 1) * χ.LFunction s‖ = ‖s - 1‖ * ‖χ.LFunction s‖ := norm_mul _ _
      _ ≤ R₀ * (C₀ * Real.sqrt N * (1 + Real.log N)) :=
          mul_le_mul (hR₀ s hs) (hne_one N hχ s hs) (norm_nonneg _) (by positivity)
      _ = (R₀ * C₀) * Real.sqrt N * (1 + Real.log N) := by ring
      _ ≤ (R₀ * C₀) * (N : ℝ) * (1 + Real.log N) := by gcongr
      _ ≤ max (R₀ * C₀) M₀ * (N : ℝ) * (1 + Real.log N) := by
          gcongr
          exact le_max_left _ _

end HalfPlaneBounds

end Papers.arxiv_2309_05861
