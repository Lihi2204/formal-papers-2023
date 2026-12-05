module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v1),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02174.PathCalculation
public import Papers.arxiv_2312_02174.RootPermutations
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Topology.Covering.Convex

/-!
# Covering Space and Local Branching Structure of $f(z) = z + e^z$

This module establishes the covering-space topology and local branching behavior of
$f(z) = z + e^z$ (`expAddMap`) over the punctured plane of regular values
$\mathbb{C} \setminus \{a_n : n \in \mathbb{Z}\}$ (`RegularValues`) under standard Lean axioms:

1. **Covering map over regular values**: `RegularValues` is open, `expAddMap` is a local
   homeomorphism on `expAddMap ⁻¹' RegularValues`, and strip compactness yields a genuine covering
   map `expAddMapCovering : RegularPreimage → RegularDomain`.
2. **Path-connectedness**: Any two points in a disk avoiding a countable set can be joined by a
   two-segment polygonal path avoiding that set (`exists_two_segment_path_avoiding_countable`),
   giving `PathConnectedSpace RegularDomain` and `PathConnectedSpace RegularPreimage`.
3. **Local quadratic normal form and exterior trivialization at critical values**: Near each
   critical point $z_n$, $f(z_n + u) = a_n - \frac{1}{2} \varphi(u)^2$ for a real-preserving local
   biholomorphism $\varphi$. Lifting `smallCritCircle n` exchanges `zPathSecond n branchNegParam`
   and `zPartnerBranch n branchNegParam` (`exists_smallCritCircle_lift_swap`) while every other
   root in the fiber lifts to a closed loop (`smallCritCircle_lift_fixed_of_ne`).
-/

public section

namespace Papers.arxiv_2312_02174

open Complex Real Set Topology
open scoped unitInterval

/-! ### 1. Regular Values, Local Homeomorphism, and Covering Map -/

/-- The set of regular values $\mathbb{C} \setminus \{a_n : n \in \mathbb{Z}\}$ of
$f(z) = z + e^z$. -/
noncomputable def RegularValues : Set ℂ :=
  (Set.range criticalValue)ᶜ

theorem RegularValues_def : RegularValues = (Set.range criticalValue)ᶜ := by rfl

theorem mem_regularValues_iff {w : ℂ} :
    w ∈ RegularValues ↔ ∀ n : ℤ, w ≠ criticalValue n := by
  simp [RegularValues, Set.mem_range, eq_comm]

theorem zero_mem_regularValues : (0 : ℂ) ∈ RegularValues :=
  RegularValues_def ▸ zero_not_mem_range_criticalValue

/-- The subtype of regular values $\mathbb{C} \setminus \{a_n : n \in \mathbb{Z}\}$. -/
abbrev RegularDomain : Type :=
  RegularValues

/-- The base point $a = 0$ in `RegularDomain`. -/
noncomputable def basePoint : RegularDomain :=
  ⟨0, zero_mem_regularValues⟩

theorem basePoint_def : basePoint = ⟨0, zero_mem_regularValues⟩ := by rfl

@[simp]
theorem basePoint_coe : (basePoint : ℂ) = 0 := by rfl

/-- The preimage of `RegularValues` under $f(z) = z + e^z$. -/
abbrev RegularPreimage : Type :=
  expAddMap ⁻¹' RegularValues

/-- The restriction of $f(z) = z + e^z$ to a map `RegularPreimage → RegularDomain`. -/
noncomputable def expAddMapCovering : RegularPreimage → RegularDomain :=
  fun z => ⟨expAddMap z.1, z.2⟩

theorem expAddMapCovering_def :
    expAddMapCovering = fun z : RegularPreimage => (⟨expAddMap z.1, z.2⟩ : RegularDomain) := by
  rfl

@[simp]
theorem expAddMapCovering_coe (z : RegularPreimage) :
    (expAddMapCovering z : ℂ) = expAddMap z.1 := by rfl

@[continuity, fun_prop]
theorem continuous_expAddMapCovering : Continuous expAddMapCovering :=
  (differentiable_expAddMap.continuous.comp continuous_subtype_val).subtype_mk _

private theorem two_pi_le_dist_criticalValue {m n : ℤ} (hmn : m ≠ n) :
    2 * Real.pi ≤ dist (criticalValue m) (criticalValue n) := by
  have him : |critIm m - critIm n| ≤ dist (criticalValue m) (criticalValue n) := by
    rw [Complex.dist_eq]
    simpa [criticalValue_im] using Complex.abs_im_le_norm (criticalValue m - criticalValue n)
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
    have hint : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
    have hcast : ((1 : ℤ) : ℝ) ≤ ((|m - n| : ℤ) : ℝ) := by exact_mod_cast hint
    simpa [Int.cast_abs] using hcast
  have hdiff : |critIm m - critIm n| = 2 * Real.pi * |(m : ℝ) - (n : ℝ)| := by
    have heq : critIm m - critIm n = 2 * Real.pi * ((m : ℝ) - (n : ℝ)) := by
      simp only [critIm_apply]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity)]
  nlinarith [Real.pi_pos]

private theorem isClosed_range_criticalValue : IsClosed (Set.range criticalValue) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u w hu hlim
  choose n hn using hu
  rcases Metric.tendsto_atTop.mp hlim Real.pi Real.pi_pos with ⟨N, hN⟩
  have hconst : ∀ k ≥ N, n k = n N := by
    intro k hk
    by_contra hne
    have hsep := two_pi_le_dist_criticalValue hne
    rw [hn k, hn N] at hsep
    have htri := dist_triangle (u k) w (u N)
    rw [dist_comm w (u N)] at htri
    linarith [hN k hk, hN N le_rfl]
  have hlim' : Filter.Tendsto u Filter.atTop (𝓝 (criticalValue (n N))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    rw [← hn k, hconst k hk]
  exact ⟨n N, tendsto_nhds_unique hlim' hlim⟩

/-- `RegularValues` is an open subset of $\mathbb{C}$. -/
theorem isOpen_regularValues : IsOpen RegularValues :=
  isClosed_range_criticalValue.isOpen_compl

/-- The preimage `expAddMap ⁻¹' RegularValues` is an open subset of $\mathbb{C}$. -/
theorem isOpen_preimage_regularValues : IsOpen (expAddMap ⁻¹' RegularValues) :=
  isOpen_regularValues.preimage differentiable_expAddMap.continuous

private theorem hasStrictDerivAt_expAddMap (z : ℂ) :
    HasStrictDerivAt expAddMap (1 + Complex.exp z) z := by
  have h : expAddMap = fun w => w + Complex.exp w := funext expAddMap_apply
  rw [h]
  exact (hasStrictDerivAt_id z).add (Complex.hasStrictDerivAt_exp z)

private theorem deriv_expAddMap_ne_zero_of_mem_preimage {z : ℂ}
    (hz : z ∈ expAddMap ⁻¹' RegularValues) : deriv expAddMap z ≠ 0 := by
  intro h
  rcases (deriv_expAddMap_eq_zero_iff z).mp h with ⟨n, rfl⟩
  exact hz ⟨n, (expAddMap_criticalPoint n).symm⟩

/-- `expAddMap` is a local homeomorphism on `expAddMap ⁻¹' RegularValues`. -/
theorem isLocalHomeomorphOn_expAddMap :
    IsLocalHomeomorphOn expAddMap (expAddMap ⁻¹' RegularValues) := by
  intro z hz
  have hne : (1 + Complex.exp z) ≠ 0 := by
    simpa [deriv_expAddMap] using deriv_expAddMap_ne_zero_of_mem_preimage hz
  have hf := (hasStrictDerivAt_expAddMap z).hasStrictFDerivAt_equiv hne
  exact ⟨hf.toOpenPartialHomeomorph expAddMap, hf.mem_toOpenPartialHomeomorph_source, rfl⟩

/-! #### Strip Compactness and Local Sections over Convex Balls -/

private def openStrip (M : ℕ) : Set ℂ :=
  {z : ℂ | |z.im| < (M : ℝ) * Real.pi}

private def closedStrip (M : ℕ) : Set ℂ :=
  {z : ℂ | |z.im| ≤ (M : ℝ) * Real.pi}

private theorem isOpen_openStrip (M : ℕ) : IsOpen (openStrip M) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private theorem isClosed_closedStrip (M : ℕ) : IsClosed (closedStrip M) :=
  isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const

private theorem abs_im_ne_mul_pi_of_mem_closedBall {w₀ : ℂ} {r : ℝ} {M : ℕ}
    (hM : ‖w₀‖ + r < (M : ℝ) * Real.pi) {z : ℂ}
    (hz : expAddMap z ∈ Metric.closedBall w₀ r) : |z.im| ≠ (M : ℝ) * Real.pi := by
  intro him
  have hsin : Real.sin z.im = 0 := by
    rcases eq_or_eq_neg_of_abs_eq him with h | h
    · rw [h]; exact Real.sin_nat_mul_pi M
    · rw [h, Real.sin_neg, Real.sin_nat_mul_pi M, neg_zero]
  have hfim : |(expAddMap z).im| = (M : ℝ) * Real.pi := by
    rw [expAddMap_im, hsin, mul_zero, add_zero, him]
  have hd : ‖expAddMap z - w₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have htri := norm_add_le (expAddMap z - w₀) w₀
  simp only [sub_add_cancel] at htri
  linarith [Complex.abs_im_le_norm (expAddMap z)]

private theorem isCompact_preimage_closedBall_inter_strip {w₀ : ℂ} {r : ℝ} {M : ℕ}
    (hM : ‖w₀‖ + r < (M : ℝ) * Real.pi) {F : Set ℂ} (hF : IsClosed F) :
    IsCompact (expAddMap ⁻¹' Metric.closedBall w₀ r ∩ F ∩ openStrip M) := by
  have heq : expAddMap ⁻¹' Metric.closedBall w₀ r ∩ F ∩ openStrip M =
      expAddMap ⁻¹' Metric.closedBall w₀ r ∩ F ∩ closedStrip M := by
    ext z
    simp only [Set.mem_inter_iff, openStrip, closedStrip, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, hs⟩ => ⟨h, le_of_lt hs⟩,
      fun ⟨h, hs⟩ => ⟨h, lt_of_le_of_ne hs (abs_im_ne_mul_pi_of_mem_closedBall hM h.1)⟩⟩
  rw [heq]
  have hclosed : IsClosed (expAddMap ⁻¹' Metric.closedBall w₀ r ∩ F ∩ closedStrip M) :=
    ((Metric.isClosed_closedBall.preimage differentiable_expAddMap.continuous).inter hF).inter
      (isClosed_closedStrip M)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  let B := max (‖w₀‖ + r) 0
  let Y := (M : ℝ) * Real.pi
  have hB0 : 0 ≤ B := le_max_right _ _
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨B + 2 * Y + 1, fun z ⟨⟨hb, _⟩, him⟩ => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hfz : ‖expAddMap z‖ ≤ B := by
    have hd : ‖expAddMap z - w₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
    have htri := norm_add_le (expAddMap z - w₀) w₀
    simp only [sub_add_cancel] at htri
    exact le_trans (by linarith) (le_max_left _ _)
  have hre : |z.re| ≤ B + Y + 1 := by
    by_cases hx : z.re ≤ 0
    · have hexp : ‖Complex.exp z‖ ≤ 1 := by
        rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hx
      have hnz : ‖z‖ ≤ B + 1 := by
        have h1 : ‖z‖ = ‖expAddMap z - Complex.exp z‖ :=
          congrArg norm (by rw [expAddMap_apply]; ring)
        linarith [h1, norm_sub_le (expAddMap z) (Complex.exp z)]
      exact le_trans (Complex.abs_re_le_norm z) (by linarith)
    · push Not at hx
      have hre_abs : |z.re| = z.re := abs_of_pos hx
      have hexp_le : Real.exp z.re ≤ B + z.re + Y := by
        have h1 : Real.exp z.re = ‖expAddMap z - z‖ := by
          rw [← Complex.norm_exp]; exact congrArg norm (by rw [expAddMap_apply]; ring)
        linarith [h1, norm_sub_le (expAddMap z) z, Complex.norm_le_abs_re_add_abs_im z, hre_abs,
          show |z.im| ≤ Y from him]
      have hquad := Real.quadratic_le_exp_of_nonneg (le_of_lt hx)
      rw [hre_abs]
      nlinarith
  exact le_trans (Complex.norm_le_abs_re_add_abs_im z) (by linarith [show |z.im| ≤ Y from him])

private theorem isCoveringMapOn_strip_piece {w₀ : ℂ} {r : ℝ} {M : ℕ}
    (hM : ‖w₀‖ + r < (M : ℝ) * Real.pi) {F : Set ℂ} (hF : IsClosed F)
    (hFopen : IsOpen (F ∩ expAddMap ⁻¹' Metric.ball w₀ r))
    (hcrit : ∀ z ∈ F ∩ expAddMap ⁻¹' Metric.ball w₀ r, deriv expAddMap z ≠ 0) :
    IsCoveringMapOn
      (fun z : ↥(expAddMap ⁻¹' Metric.closedBall w₀ r ∩ F ∩ openStrip M) => expAddMap z.1)
      (Metric.ball w₀ r) := by
  let K : Set ℂ := expAddMap ⁻¹' Metric.closedBall w₀ r ∩ F ∩ openStrip M
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isCompact_preimage_closedBall_inter_strip hM hF)
  let p : K → ℂ := fun z => expAddMap z.1
  have hp_cont : Continuous p := differentiable_expAddMap.continuous.comp continuous_subtype_val
  refine IsCoveringMapOn.of_isLocalHomeomorphOn hp_cont ?_
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro e he
  have hne : 1 + Complex.exp e.1 ≠ 0 := by
    simpa [deriv_expAddMap] using hcrit e.1 ⟨e.2.1.2, he⟩
  let φ := ((hasStrictDerivAt_expAddMap e.1).hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph
    expAddMap
  let V : Set ℂ := φ.source ∩ (F ∩ expAddMap ⁻¹' Metric.ball w₀ r ∩ openStrip M)
  have hV_open : IsOpen V := φ.open_source.inter (hFopen.inter (isOpen_openStrip M))
  have hV_sub_K : V ⊆ K := fun z hz =>
    ⟨⟨Metric.ball_subset_closedBall hz.2.1.2, hz.2.1.1⟩, hz.2.2⟩
  let U : Set K := Subtype.val ⁻¹' V
  have heU : e ∈ U :=
    ⟨((hasStrictDerivAt_expAddMap e.1).hasStrictFDerivAt_equiv
      hne).mem_toOpenPartialHomeomorph_source, ⟨⟨e.2.1.2, he⟩, e.2.2⟩⟩
  refine ⟨U, (hV_open.preimage continuous_subtype_val).mem_nhds heU, ?_⟩
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨hp_cont.comp continuous_subtype_val,
    fun a b hab => Subtype.ext (Subtype.ext (φ.injOn a.2.1 b.2.1 hab)), ?_⟩
  intro O hO
  rcases isOpen_induced_iff.mp hO with ⟨O₁, hO₁, rfl⟩
  rcases isOpen_induced_iff.mp hO₁ with ⟨O₂, hO₂, rfl⟩
  have himg : U.domRestrict p '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' O₂)) = φ '' (V ∩ O₂) := by
    ext w
    exact ⟨fun ⟨⟨⟨z, _⟩, hzV⟩, hzO, h⟩ => ⟨z, ⟨hzV, hzO⟩, h⟩,
      fun ⟨z, ⟨hzV, hzO⟩, h⟩ => ⟨⟨⟨z, hV_sub_K hzV⟩, hzV⟩, hzO, h⟩⟩
  rw [himg]
  exact φ.isOpen_image_of_subset_source (hV_open.inter hO₂)
    (Set.inter_subset_left.trans Set.inter_subset_left)

private theorem existsUnique_section_in_strip {w₀ : ℂ} {r : ℝ} {M : ℕ}
    (hM : ‖w₀‖ + r < (M : ℝ) * Real.pi) {F : Set ℂ} (hF : IsClosed F)
    (hFopen : IsOpen (F ∩ expAddMap ⁻¹' Metric.ball w₀ r))
    (hcrit : ∀ z ∈ F ∩ expAddMap ⁻¹' Metric.ball w₀ r, deriv expAddMap z ≠ 0)
    {w₁ : Metric.ball w₀ r} {z₁ : ℂ} (hz₁F : z₁ ∈ F) (hz₁S : z₁ ∈ openStrip M)
    (hz₁f : expAddMap z₁ = w₁.1) :
    ∃! s : C(Metric.ball w₀ r, ℂ),
      (∀ w, s w ∈ F ∩ openStrip M) ∧ (∀ w, expAddMap (s w) = w.1) ∧ s w₁ = z₁ := by
  let K : Set ℂ := expAddMap ⁻¹' Metric.closedBall w₀ r ∩ F ∩ openStrip M
  let p : K → ℂ := fun z => expAddMap z.1
  have hcov : IsCoveringMap ((Metric.ball w₀ r).restrictPreimage p) :=
    (isCoveringMapOn_strip_piece hM hF hFopen hcrit).isCoveringMap_restrictPreimage
  let z₁K : K := ⟨z₁, ⟨⟨Metric.ball_subset_closedBall (hz₁f.symm ▸ w₁.2), hz₁F⟩, hz₁S⟩⟩
  let e₁ : p ⁻¹' Metric.ball w₀ r :=
    ⟨z₁K, show expAddMap z₁ ∈ Metric.ball w₀ r from hz₁f.symm ▸ w₁.2⟩
  have he₁ : (Metric.ball w₀ r).restrictPreimage p e₁ = w₁ := Subtype.ext hz₁f
  rcases hcov.existsUnique_continuousMap_lifts_of_convex (convex_ball w₀ r)
      (ContinuousMap.id _) w₁ e₁ he₁ with ⟨L, ⟨hLw₁, hLp⟩, hLuniq⟩
  let s₀ : C(Metric.ball w₀ r, ℂ) := ⟨fun w => (L w).1.1,
    continuous_subtype_val.comp (continuous_subtype_val.comp L.continuous)⟩
  refine ⟨s₀, ⟨fun w => ⟨(L w).1.2.1.2, (L w).1.2.2⟩,
      fun w => congrArg (fun g : Metric.ball w₀ r → Metric.ball w₀ r => (g w).1) hLp,
      congrArg (fun x : p ⁻¹' Metric.ball w₀ r => x.1.1) hLw₁⟩, ?_⟩
  rintro s ⟨hs_mem, hs_f, hs_w₁⟩
  let L' : C(Metric.ball w₀ r, p ⁻¹' Metric.ball w₀ r) :=
    ⟨fun w => ⟨⟨s w, ⟨⟨Metric.ball_subset_closedBall ((hs_f w).symm ▸ w.2),
        (hs_mem w).1⟩, (hs_mem w).2⟩⟩,
      show expAddMap (s w) ∈ Metric.ball w₀ r from (hs_f w).symm ▸ w.2⟩,
      (s.continuous.subtype_mk _).subtype_mk _⟩
  have hL'_eq : L' = L := hLuniq L'
    ⟨Subtype.ext (Subtype.ext hs_w₁), funext fun w => Subtype.ext (hs_f w)⟩
  ext w
  exact congrArg (fun f : C(Metric.ball w₀ r, p ⁻¹' Metric.ball w₀ r) => (f w).1.1) hL'_eq

/-- `expAddMap` is a covering map over `RegularValues`. -/
theorem isCoveringMapOn_expAddMap : IsCoveringMapOn expAddMap RegularValues := by
  intro w₀ hw₀
  rcases Metric.isOpen_iff.mp isOpen_regularValues w₀ hw₀ with ⟨ε, hε, hball⟩
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hcb_sub : Metric.closedBall w₀ r ⊆ RegularValues :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hFopen : IsOpen (Set.univ ∩ expAddMap ⁻¹' Metric.ball w₀ r) := by
    rw [Set.univ_inter]
    exact Metric.isOpen_ball.preimage differentiable_expAddMap.continuous
  have hcrit : ∀ z ∈ Set.univ ∩ expAddMap ⁻¹' Metric.ball w₀ r, deriv expAddMap z ≠ 0 :=
    fun z hz =>
      deriv_expAddMap_ne_zero_of_mem_preimage (hcb_sub (Metric.ball_subset_closedBall hz.2))
  let w₀' : Metric.ball w₀ r := ⟨w₀, Metric.mem_ball_self hr⟩
  have hsec_any : ∀ (z : ℂ) (hz : z ∈ expAddMap ⁻¹' Metric.ball w₀ r),
      ∃ s : C(Metric.ball w₀ r, ℂ), (∃ M : ℕ, ‖w₀‖ + r < (M : ℝ) * Real.pi ∧
        ∀ w, s w ∈ openStrip M) ∧ (∀ w, expAddMap (s w) = w.1) ∧ s ⟨expAddMap z, hz⟩ = z := by
    intro z hz
    rcases exists_nat_gt (max (‖w₀‖ + r) |z.im| / Real.pi) with ⟨M, hM0⟩
    have hM' : max (‖w₀‖ + r) |z.im| < (M : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hM0
    rcases (existsUnique_section_in_strip (lt_of_le_of_lt (le_max_left _ _) hM') isClosed_univ
      hFopen hcrit (w₁ := ⟨expAddMap z, hz⟩) trivial (lt_of_le_of_lt (le_max_right _ _) hM')
      rfl).exists with ⟨s, hs_mem, hs_f, hs_z⟩
    exact ⟨s, ⟨M, lt_of_le_of_lt (le_max_left _ _) hM', fun w => (hs_mem w).2⟩, hs_f, hs_z⟩
  have hsec_uniq : ∀ (s₁ s₂ : C(Metric.ball w₀ r, ℂ)) {M₁ M₂ : ℕ},
      ‖w₀‖ + r < (M₁ : ℝ) * Real.pi → ‖w₀‖ + r < (M₂ : ℝ) * Real.pi →
      (∀ w, s₁ w ∈ openStrip M₁) → (∀ w, s₂ w ∈ openStrip M₂) →
      (∀ w, expAddMap (s₁ w) = w.1) → (∀ w, expAddMap (s₂ w) = w.1) →
      (∃ w, s₁ w = s₂ w) → s₁ = s₂ := by
    intro s₁ s₂ M₁ M₂ hM₁ hM₂ hS₁ hS₂ hf₁ hf₂ ⟨w, hw⟩
    let M := max M₁ M₂
    have h1 : (M₁ : ℝ) * Real.pi ≤ (M : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) Real.pi_pos.le
    have h2 : (M₂ : ℝ) * Real.pi ≤ (M : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) Real.pi_pos.le
    have hu := existsUnique_section_in_strip (lt_of_lt_of_le hM₁ h1) isClosed_univ hFopen hcrit
      (w₁ := w) trivial (lt_of_lt_of_le (hS₁ w) h1) (hf₁ w)
    exact hu.unique ⟨fun u => ⟨trivial, lt_of_lt_of_le (hS₁ u) h1⟩, hf₁, rfl⟩
      ⟨fun u => ⟨trivial, lt_of_lt_of_le (hS₂ u) h2⟩, hf₂, hw.symm⟩
  cases isEmpty_or_nonempty (expAddMap ⁻¹' {w₀}) with
  | inl hempty =>
    refine IsEvenlyCovered.of_preimage_eq_empty (expAddMap ⁻¹' {w₀})
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) ?_
    ext z
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hz
    rcases hsec_any z hz with ⟨s, _, hs_f, _⟩
    exact hempty.false ⟨s w₀', hs_f w₀'⟩
  | inr hne =>
    have : DiscreteTopology (expAddMap ⁻¹' {w₀}) :=
      (IsDiscrete.of_openPartialHomeomorph expAddMap subset_rfl fun e he => by
        obtain ⟨φ, hφ, hEq⟩ := isLocalHomeomorphOn_expAddMap e (by
          rw [Set.mem_preimage, Set.mem_preimage.mp he]; exact hw₀)
        exact ⟨φ, hφ, hEq.symm⟩).1
    choose sM hsM_spec using fun e : expAddMap ⁻¹' {w₀} =>
      hsec_any e.1 (show expAddMap e.1 ∈ Metric.ball w₀ r by
        rw [Set.mem_preimage.mp e.2]; exact Metric.mem_ball_self hr)
    have hsM_w₀ : ∀ e : expAddMap ⁻¹' {w₀}, sM e w₀' = e.1 := fun e => by
      have heq : (⟨expAddMap e.1, show expAddMap e.1 ∈ Metric.ball w₀ r by
          rw [Set.mem_preimage.mp e.2]; exact Metric.mem_ball_self hr⟩ : Metric.ball w₀ r) = w₀' :=
        Subtype.ext e.2
      rw [← heq]
      exact (hsM_spec e).2.2
    let U : (expAddMap ⁻¹' {w₀}) → Set ℂ := fun e => Set.range (sM e)
    have hopen_iff : ∀ e : expAddMap ⁻¹' {w₀}, ∀ {W : Set ℂ}, W ⊆ Metric.ball w₀ r →
        (IsOpen W ↔ IsOpen (expAddMap ⁻¹' W ∩ U e)) := by
      intro e W hWV
      constructor
      · intro hW
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzW, ⟨u, rfl⟩⟩
        have hfu : expAddMap (sM e u) = u.1 := (hsM_spec e).2.1 u
        have huW : u.1 ∈ W := hfu ▸ hzW
        have hreg : sM e u ∈ expAddMap ⁻¹' RegularValues := by
          rw [Set.mem_preimage, hfu]
          exact hcb_sub (Metric.ball_subset_closedBall u.2)
        obtain ⟨φ, hφ_src, hφ_eq⟩ := isLocalHomeomorphOn_expAddMap (sM e u) hreg
        have hu_tgt : u.1 ∈ φ.target := by
          rw [← hfu, hφ_eq]; exact φ.map_source hφ_src
        rcases Metric.isOpen_iff.mp (hW.inter φ.open_target) u.1 ⟨huW, hu_tgt⟩ with ⟨δ₁, hδ₁, hB₁⟩
        have hpre : (sM e) ⁻¹' φ.source ∈ 𝓝 u :=
          (sM e).continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ_src)
        rcases Metric.nhds_basis_ball.mem_iff.mp hpre with ⟨δ₂, hδ₂, hB₂⟩
        let δ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        let O : Set ℂ := φ.source ∩ expAddMap ⁻¹' Metric.ball u.1 δ
        have hO_open : IsOpen O :=
          φ.open_source.inter (Metric.isOpen_ball.preimage differentiable_expAddMap.continuous)
        have hO_mem : sM e u ∈ O :=
          ⟨hφ_src, by rw [Set.mem_preimage, hfu]; exact Metric.mem_ball_self hδ⟩
        refine Filter.mem_of_superset (hO_open.mem_nhds hO_mem) ?_
        intro z' ⟨hz'src, hz'W'⟩
        have hsub1 : expAddMap z' ∈ W ∩ φ.target :=
          hB₁ (Metric.ball_subset_ball (min_le_left _ _) hz'W')
        let u' : Metric.ball w₀ r := ⟨expAddMap z', hWV hsub1.1⟩
        have hse_src : sM e u' ∈ φ.source :=
          hB₂ (lt_of_lt_of_le (show dist u'.1 u.1 < δ from hz'W') (min_le_right _ _))
        have hzeq : z' = sM e u' := by
          apply φ.injOn hz'src hse_src
          have h1 : φ z' = expAddMap z' := congrFun hφ_eq.symm z'
          have h2 : φ (sM e u') = expAddMap (sM e u') := congrFun hφ_eq.symm (sM e u')
          rw [h1, h2, (hsM_spec e).2.1 u']
        exact ⟨hsub1.1, ⟨u', hzeq.symm⟩⟩
      · intro hO
        have hpre : IsOpen ((sM e) ⁻¹' (expAddMap ⁻¹' W ∩ U e)) := hO.preimage (sM e).continuous
        have heq : (sM e) ⁻¹' (expAddMap ⁻¹' W ∩ U e) = Subtype.val ⁻¹' W := by
          ext u
          simp only [Set.mem_preimage, Set.mem_inter_iff, (hsM_spec e).2.1]
          exact ⟨fun h => h.1, fun h => ⟨h, ⟨u, rfl⟩⟩⟩
        rw [heq] at hpre
        have hopen_img := Metric.isOpen_ball.isOpenMap_subtype_val _ hpre
        have himg : Subtype.val '' (Subtype.val ⁻¹' W : Set (Metric.ball w₀ r)) = W := by
          ext x
          exact ⟨fun ⟨u, hu, hx⟩ => hx ▸ hu, fun hx => ⟨⟨x, hWV hx⟩, hx, rfl⟩⟩
        rwa [himg] at hopen_img
    have hinj : ∀ e : expAddMap ⁻¹' {w₀}, (U e).InjOn expAddMap := by
      rintro e _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hEq
      have hu : u₁ = u₂ := Subtype.ext (by rw [← (hsM_spec e).2.1 u₁, ← (hsM_spec e).2.1 u₂, hEq])
      rw [hu]
    have hsurj : ∀ e : expAddMap ⁻¹' {w₀}, (U e).SurjOn expAddMap (Metric.ball w₀ r) :=
      fun e w hw => ⟨sM e ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, (hsM_spec e).2.1 ⟨w, hw⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint U) := by
      intro e₁ e₂ hne
      change Disjoint (U e₁) (U e₂)
      rw [Set.disjoint_left]
      rintro z ⟨u₁, rfl⟩ ⟨u₂, hu₂⟩
      have hu : u₁ = u₂ := Subtype.ext (by
        have h1 := (hsM_spec e₁).2.1 u₁
        rw [← hu₂] at h1
        exact h1.symm.trans ((hsM_spec e₂).2.1 u₂))
      subst hu
      rcases (hsM_spec e₁).1 with ⟨M₁, hM₁, hS₁⟩
      rcases (hsM_spec e₂).1 with ⟨M₂, hM₂, hS₂⟩
      have hs_eq := hsec_uniq (sM e₁) (sM e₂) hM₁ hM₂ hS₁ hS₂ (hsM_spec e₁).2.1 (hsM_spec e₂).2.1
        ⟨u₁, hu₂.symm⟩
      exact hne (Subtype.ext (by rw [← hsM_w₀ e₁, ← hsM_w₀ e₂, hs_eq]))
    have hexh : expAddMap ⁻¹' Metric.ball w₀ r ⊆ ⋃ e : expAddMap ⁻¹' {w₀}, U e := by
      intro z hz
      rcases hsec_any z hz with ⟨s, ⟨M, hM, hS⟩, hs_f, hs_z⟩
      let e : expAddMap ⁻¹' {w₀} := ⟨s w₀', hs_f w₀'⟩
      rcases (hsM_spec e).1 with ⟨M_e, hM_e, hS_e⟩
      have hs_eq := hsec_uniq s (sM e) hM hM_e hS hS_e hs_f (hsM_spec e).2.1 ⟨w₀', (hsM_w₀ e).symm⟩
      exact Set.mem_iUnion.mpr ⟨e, ⟨⟨expAddMap z, hz⟩, by rw [← hs_eq, hs_z]⟩⟩
    exact IsEvenlyCovered.of_trivialization
      (t := Metric.isOpen_ball.trivializationDiscrete U (Metric.ball w₀ r)
        hopen_iff hinj hsurj hdisj hexh)
      (Metric.mem_ball_self hr)

/-- `expAddMapCovering : RegularPreimage → RegularDomain` is a covering map. -/
theorem isCoveringMap_expAddMapCovering : IsCoveringMap expAddMapCovering :=
  isCoveringMapOn_expAddMap.isCoveringMap_restrictPreimage

/-! ### 2. Path-Connectedness of `RegularDomain` and `RegularPreimage` -/

/-- Any two points in a complex ball avoiding a countable set `C` can be joined by a two-segment
polygonal path inside the ball that avoids `C`. -/
theorem exists_two_segment_path_avoiding_countable {c : ℂ} {r : ℝ} (_hr : 0 < r) {C : Set ℂ}
    (hC : C.Countable) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball c r) (hz₂ : z₂ ∈ Metric.ball c r)
    (hz₁C : z₁ ∉ C) (hz₂C : z₂ ∉ C) :
    ∃ m ∈ Metric.ball c r,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * m ∈ Metric.ball c r \ C) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t : ℝ) : ℂ) * m + (t : ℂ) * z₂ ∈ Metric.ball c r \ C) := by
  by_cases h12 : z₁ = z₂
  · subst h12
    refine ⟨z₁, hz₁, fun t _ => ?_, fun t _ => ?_⟩ <;>
    · have heq : ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₁ = z₁ := by push_cast; ring
      rw [heq]; exact ⟨hz₁, hz₁C⟩
  · have hdiff : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
    let mid : ℂ := ((1 / 2 : ℝ) : ℂ) * z₁ + ((1 / 2 : ℝ) : ℂ) * z₂
    have hmid : mid ∈ Metric.ball c r := by
      simpa [mid, Complex.real_smul] using
        (convex_ball c r) hz₁ hz₂ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
          (by norm_num) (by norm_num) (by norm_num)
    rcases Metric.isOpen_iff.mp Metric.isOpen_ball mid hmid with ⟨ε, hε, hBε⟩
    let v : ℂ := (z₂ - z₁) * Complex.I
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr (mul_ne_zero hdiff Complex.I_ne_zero)
    let δ : ℝ := ε / (2 * ‖v‖)
    have hδ : 0 < δ := by positivity
    let mFn : ℝ → ℂ := fun s => mid + (s : ℂ) * v
    let bad₁ : ℂ → ℝ := fun p =>
      ((p - z₁) / (z₂ - z₁)).im / (2 * ((p - z₁) / (z₂ - z₁)).re)
    let bad₂ : ℂ → ℝ := fun p =>
      -(((p - z₂) / (z₂ - z₁)).im / (2 * ((p - z₂) / (z₂ - z₁)).re))
    have hbad_cnt : (bad₁ '' C ∪ bad₂ '' C).Countable := (hC.image bad₁).union (hC.image bad₂)
    have hne : (Set.Ioo (-δ) δ \ (bad₁ '' C ∪ bad₂ '' C)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      have hcnt : (Set.Ioo (-δ) δ).Countable := hbad_cnt.mono h
      have hle : Cardinal.mk (Set.Ioo (-δ) δ) ≤ Cardinal.aleph0 :=
        Cardinal.mk_le_aleph0_iff.mpr hcnt
      rw [Cardinal.mk_Ioo_real (by linarith)] at hle
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
    rcases hne with ⟨s, hsIoo, hsNotBad⟩
    have hm_ball : mFn s ∈ Metric.ball c r := by
      apply hBε
      simp only [Metric.mem_ball, dist_eq_norm, mFn, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hmul : |s| * ‖v‖ < δ * ‖v‖ := mul_lt_mul_of_pos_right (abs_lt.mpr hsIoo) hv
      have hδv : δ * ‖v‖ = ε / 2 := by simp only [δ]; field_simp [ne_of_gt hv]
      linarith
    refine ⟨mFn s, hm_ball, fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
    · simpa [Complex.real_smul] using
        (convex_ball c r) hz₁ hm_ball (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    · intro hmem
      set p := ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * mFn s
      have ht0 : t ≠ 0 := fun h0 => hz₁C (by simpa [p, h0] using hmem)
      have hw : (p - z₁) / (z₂ - z₁) =
          (t : ℂ) * (((1 / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I) := by
        have hm_sub : mFn s - z₁ = (z₂ - z₁) * (((1 / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I) := by
          simp only [mFn, mid, v]; push_cast; ring
        have hp_sub : p - z₁ = (t : ℂ) * (mFn s - z₁) := by simp only [p]; push_cast; ring
        rw [hp_sub, hm_sub]; field_simp [hdiff]
      have hbad : bad₁ p = s := by
        have hre : ((p - z₁) / (z₂ - z₁)).re = t / 2 := by rw [hw]; simp [div_eq_mul_inv]
        have him : ((p - z₁) / (z₂ - z₁)).im = t * s := by rw [hw]; simp
        simp only [bad₁, hre, him]; field_simp [ht0]
      exact hsNotBad (Or.inl ⟨p, hmem, hbad⟩)
    · simpa [Complex.real_smul] using
        (convex_ball c r) hm_ball hz₂ (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    · intro hmem
      set p := ((1 - t : ℝ) : ℂ) * mFn s + (t : ℂ) * z₂
      have ht1 : 1 - t ≠ 0 := fun h0 => hz₂C (by
        have ht' : t = 1 := by linarith
        simpa [p, ht'] using hmem)
      have hw : (p - z₂) / (z₂ - z₁) =
          ((1 - t : ℝ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I) := by
        have hm_sub : mFn s - z₂ = (z₂ - z₁) * (((-1 / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I) := by
          simp only [mFn, mid, v]; push_cast; ring
        have hp_sub : p - z₂ = ((1 - t : ℝ) : ℂ) * (mFn s - z₂) := by
          simp only [p]; push_cast; ring
        rw [hp_sub, hm_sub]; field_simp [hdiff]
      have hbad : bad₂ p = s := by
        have hre : ((p - z₂) / (z₂ - z₁)).re = -(1 - t) / 2 := by rw [hw]; simp; ring
        have him : ((p - z₂) / (z₂ - z₁)).im = (1 - t) * s := by rw [hw]; simp
        simp only [bad₂, hre, him]; field_simp [ht1]
      exact hsNotBad (Or.inr ⟨p, hmem, hbad⟩)

private theorem countable_expAddMap_preimage_singleton (w : ℂ) :
    (expAddMap ⁻¹' {w}).Countable := by
  let g : ℂ → ℂ := fun z => expAddMap z - w
  have hg_an : AnalyticOnNhd ℂ g Set.univ := fun z _ =>
    (differentiable_expAddMap.sub (differentiable_const w)).differentiableOn.analyticAt
      Filter.univ_mem
  have hg_ne : ¬ Set.EqOn g 0 Set.univ := by
    intro h0
    have hderiv0 : deriv g 0 = 0 := by
      have heq : g = 0 := funext fun z => h0 (Set.mem_univ z)
      rw [heq]; simp
    have hd : HasDerivAt g (1 + Complex.exp 0 - 0) 0 :=
      (hasDerivAt_expAddMap 0).sub (hasDerivAt_const 0 w)
    have hderiv1 : deriv g 0 = 2 := by rw [hd.deriv, Complex.exp_zero]; norm_num
    rw [hderiv0] at hderiv1
    norm_num at hderiv1
  have hdisc : IsDiscrete (expAddMap ⁻¹' {w}) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro z₀ hz₀
    have hiso : ∀ᶠ z in 𝓝[≠] z₀, z ∉ expAddMap ⁻¹' {w} := by
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      exact hg_ne (hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ z₀) (hnot.mono fun z hz => sub_eq_zero.mpr (not_not.mp hz)))
    rcases mem_nhdsWithin.mp hiso with ⟨U, hUopen, hz₀U, hUsub⟩
    refine ⟨U, hUopen, ?_⟩
    ext z
    exact ⟨fun ⟨hzU, hzpre⟩ => by by_contra hne; exact hUsub ⟨hzU, hne⟩ hzpre,
      fun h => h ▸ ⟨hz₀U, hz₀⟩⟩
  have hcover : expAddMap ⁻¹' {w} = ⋃ n : ℕ, (expAddMap ⁻¹' {w} ∩ Metric.closedBall (0 : ℂ) n) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hz => let ⟨n, hn⟩ := exists_nat_ge ‖z‖; ⟨n, hz, hn⟩, fun ⟨_, hz, _⟩ => hz⟩
  rw [hcover]
  refine Set.countable_iUnion fun n => ?_
  have hcomp : IsCompact (expAddMap ⁻¹' {w} ∩ Metric.closedBall (0 : ℂ) n) :=
    (isCompact_closedBall (0 : ℂ) n).inter_left
      (isClosed_singleton.preimage differentiable_expAddMap.continuous)
  exact (hcomp.finite (hdisc.mono Set.inter_subset_left)).countable

/-- The preimage of all critical values under `expAddMap` is countable. -/
theorem countable_preimage_range_criticalValue :
    (expAddMap ⁻¹' Set.range criticalValue).Countable := by
  have heq : expAddMap ⁻¹' Set.range criticalValue =
      ⋃ n : ℤ, expAddMap ⁻¹' {criticalValue n} := by
    ext z; simp [Set.mem_range, eq_comm]
  rw [heq]
  exact Set.countable_iUnion fun n => countable_expAddMap_preimage_singleton (criticalValue n)

private theorem joined_segment_in_compl {C : Set ℂ} {a b : ℂ} (ha : a ∉ C) (hb : b ∉ C)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b ∉ C) :
    Joined (⟨a, ha⟩ : (Cᶜ : Set ℂ)) ⟨b, hb⟩ :=
  ⟨{ toFun := fun t => ⟨((1 - (t : ℝ) : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b, hseg t.1 t.2⟩
     continuous_toFun := Continuous.subtype_mk
       (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
         continuous_const).add
         ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)) _
     source' := Subtype.ext (by simp)
     target' := Subtype.ext (by simp) }⟩

private theorem pathConnectedSpace_compl_countable {C : Set ℂ} (hC : C.Countable)
    (hne : Nonempty (Cᶜ : Set ℂ)) : PathConnectedSpace (Cᶜ : Set ℂ) := by
  refine PathConnectedSpace.mk hne fun x y => ?_
  let r : ℝ := max ‖x.1‖ ‖y.1‖ + 1
  have hx : x.1 ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith [le_max_left ‖x.1‖ ‖y.1‖]
  have hy : y.1 ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith [le_max_right ‖x.1‖ ‖y.1‖]
  rcases exists_two_segment_path_avoiding_countable (by positivity : 0 < r) hC hx hy x.2 y.2 with
    ⟨m, _, h1, h2⟩
  have hm : m ∉ C := by simpa using (h1 1 ⟨zero_le_one, le_rfl⟩).2
  exact (joined_segment_in_compl x.2 hm (fun t ht => (h1 t ht).2)).trans
    (joined_segment_in_compl hm y.2 (fun t ht => (h2 t ht).2))

/-- The regular domain $\mathbb{C} \setminus \{a_n : n \in \mathbb{Z}\}$ is path-connected. -/
instance instPathConnectedSpaceRegularDomain : PathConnectedSpace RegularDomain :=
  pathConnectedSpace_compl_countable (Set.countable_range criticalValue) ⟨basePoint⟩

/-- The regular preimage `expAddMap ⁻¹' RegularValues` is path-connected. -/
instance instPathConnectedSpaceRegularPreimage : PathConnectedSpace RegularPreimage := by
  have hne : Nonempty RegularPreimage :=
    ⟨⟨(realRoot : ℂ), by
      rw [Set.mem_preimage, expAddMap_realRoot]; exact zero_mem_regularValues⟩⟩
  change PathConnectedSpace ((expAddMap ⁻¹' Set.range criticalValue)ᶜ : Set ℂ)
  exact pathConnectedSpace_compl_countable countable_preimage_range_criticalValue hne

/-! ### 3. Local Quadratic Normal Form and Trivial Exterior Cover at Critical Values -/

private noncomputable def expTail (u : ℂ) : ℂ :=
  Complex.exp u - 1 - u

private theorem deriv_expTail_zero : deriv expTail 0 = 0 := by
  have hd : HasDerivAt expTail (Complex.exp 0 - 0 - 1) 0 :=
    ((Complex.hasDerivAt_exp 0).sub (hasDerivAt_const 0 (1 : ℂ))).sub (hasDerivAt_id 0)
  rw [hd.deriv, Complex.exp_zero]; ring

private noncomputable def quadCoeff (u : ℂ) : ℂ :=
  2 * dslope (dslope expTail 0) 0 u

private theorem analyticAt_quadCoeff_zero : AnalyticAt ℂ quadCoeff 0 := by
  have hexp : AnalyticAt ℂ expTail 0 :=
    ((Complex.differentiable_exp.sub (differentiable_const 1)).sub
      differentiable_id).differentiableOn.analyticAt Filter.univ_mem
  exact analyticAt_const.mul ((hexp.dslope 0).dslope 0)

private theorem quadCoeff_of_ne_zero {u : ℂ} (hu : u ≠ 0) :
    quadCoeff u = 2 * (Complex.exp u - 1 - u) / u ^ 2 := by
  simp only [quadCoeff, dslope_of_ne _ hu, slope_def_field, dslope_same, deriv_expTail_zero,
    expTail, Complex.exp_zero, sub_self, sub_zero]
  field_simp [hu]

private theorem expTail_eq_half_sq_mul_quadCoeff (u : ℂ) :
    Complex.exp u - 1 - u = (1 / 2 : ℂ) * u ^ 2 * quadCoeff u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [quadCoeff_of_ne_zero hu]; field_simp [hu]

private theorem quadCoeff_zero : quadCoeff 0 = 1 := by
  have hcont : ContinuousAt (quadCoeff ∘ Complex.ofReal) 0 :=
    ContinuousAt.comp (by simpa using analyticAt_quadCoeff_zero.continuousAt)
      Complex.continuous_ofReal.continuousAt
  have htend1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have htend2 : Filter.Tendsto (fun x : ℝ => quadCoeff (x : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos hε))] with x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx.1)
    rw [quadCoeff_of_ne_zero hxc]
    have hreal : 2 * (Complex.exp (x : ℂ) - 1 - (x : ℂ)) / (x : ℂ) ^ 2 - 1 =
        ((2 * (Real.exp x - 1 - x) / x ^ 2 - 1 : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_exp]; rfl
    rw [dist_eq_norm, hreal, Complex.norm_real, Real.norm_eq_abs]
    have hlb := Real.quadratic_le_exp_of_nonneg (le_of_lt hx.1)
    have hub := Real.exp_bound' (le_of_lt hx.1) (le_trans (le_of_lt hx.2) (min_le_left _ _))
      (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hub
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at hub
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
    have h1 : 0 ≤ 2 * (Real.exp x - 1 - x) / x ^ 2 - 1 := by
      rw [sub_nonneg, le_div_iff₀ hx2]; linarith
    have h2 : 2 * (Real.exp x - 1 - x) / x ^ 2 - 1 ≤ 2 * x := by
      rw [sub_le_iff_le_add, div_le_iff₀ hx2]; nlinarith [sq_nonneg x]
    rw [abs_of_nonneg h1]
    linarith [lt_of_lt_of_le hx.2 (min_le_right _ _)]
  exact tendsto_nhds_unique htend1 htend2

private noncomputable def quadCoeffReal (x : ℝ) : ℝ :=
  if x = 0 then 1 else 2 * (Real.exp x - 1 - x) / x ^ 2

private theorem quadCoeffReal_pos (x : ℝ) : 0 < quadCoeffReal x := by
  by_cases hx : x = 0
  · simp [quadCoeffReal, hx]
  · simp only [quadCoeffReal, hx, ↓reduceIte]
    have hnum : 0 < Real.exp x - 1 - x := by linarith [Real.add_one_lt_exp hx]
    have hden : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    positivity

private theorem quadCoeff_ofReal (x : ℝ) : quadCoeff (x : ℂ) = (quadCoeffReal x : ℂ) := by
  by_cases hx : x = 0
  · subst hx; simp [quadCoeffReal, quadCoeff_zero]
  · simp only [quadCoeffReal, hx, ↓reduceIte]
    rw [quadCoeff_of_ne_zero (Complex.ofReal_ne_zero.mpr hx)]
    push_cast [Complex.ofReal_exp]; rfl

private noncomputable def localCoord (u : ℂ) : ℂ :=
  u * Complex.exp ((1 / 2 : ℂ) * Complex.log (quadCoeff u))

private theorem hasStrictDerivAt_localCoord_zero : HasStrictDerivAt localCoord 1 0 := by
  have hq : HasStrictDerivAt quadCoeff (deriv quadCoeff 0) 0 :=
    analyticAt_quadCoeff_zero.hasStrictDerivAt
  have h1slit : quadCoeff 0 ∈ Complex.slitPlane := by rw [quadCoeff_zero]; exact Or.inl zero_lt_one
  have hcomp1 := ((Complex.hasStrictDerivAt_log h1slit).comp 0 hq).const_mul (1 / 2 : ℂ)
  have hexp := (Complex.hasStrictDerivAt_exp _).comp 0 hcomp1
  have hmul : HasStrictDerivAt (fun u => u * Complex.exp ((1 / 2 : ℂ) * Complex.log (quadCoeff u)))
      (1 * Complex.exp ((1 / 2 : ℂ) * Complex.log (quadCoeff 0)) +
        0 * (Complex.exp ((1 / 2 : ℂ) * Complex.log (quadCoeff 0)) *
          ((1 / 2 : ℂ) * ((quadCoeff 0)⁻¹ * deriv quadCoeff 0)))) 0 :=
    (hasStrictDerivAt_id (0 : ℂ)).mul hexp
  have hval : (1 : ℂ) * Complex.exp ((1 / 2 : ℂ) * Complex.log (quadCoeff 0)) +
      0 * (Complex.exp ((1 / 2 : ℂ) * Complex.log (quadCoeff 0)) *
        ((1 / 2 : ℂ) * ((quadCoeff 0)⁻¹ * deriv quadCoeff 0))) = 1 := by
    simp [quadCoeff_zero]
  rw [hval] at hmul
  exact hmul

private theorem localCoord_ofReal (x : ℝ) :
    localCoord (x : ℂ) =
      ((x * Real.exp ((1 / 2 : ℝ) * Real.log (quadCoeffReal x)) : ℝ) : ℂ) := by
  rw [localCoord, quadCoeff_ofReal, ← Complex.ofReal_log (le_of_lt (quadCoeffReal_pos x))]
  push_cast [Complex.ofReal_exp]; rfl

private theorem expAddMap_criticalPoint_add_eq_sq (n : ℤ) {u : ℂ}
    (hu : quadCoeff u ∈ Complex.slitPlane) :
    expAddMap (criticalPoint n + u) = criticalValue n - (1 / 2 : ℂ) * (localCoord u) ^ 2 := by
  have hsq : (localCoord u) ^ 2 = u ^ 2 * quadCoeff u := by
    rw [localCoord, mul_pow, ← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (quadCoeff u)) =
        Complex.log (quadCoeff u) := by push_cast; ring
    rw [h2, Complex.exp_log (Complex.slitPlane_ne_zero hu)]
  rw [expAddMap_apply, Complex.exp_add, exp_criticalPoint, criticalValue_eq_criticalPoint_sub_one,
    show criticalPoint n + u + -1 * Complex.exp u =
      criticalPoint n - 1 - (Complex.exp u - 1 - u) by ring,
    expTail_eq_half_sq_mul_quadCoeff, hsq]
  ring

private noncomputable def localCoordHomeo : OpenPartialHomeomorph ℂ ℂ :=
  (hasStrictDerivAt_localCoord_zero.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph
    localCoord

private theorem zero_mem_localCoordHomeo_source : (0 : ℂ) ∈ localCoordHomeo.source :=
  (hasStrictDerivAt_localCoord_zero.hasStrictFDerivAt_equiv
    one_ne_zero).mem_toOpenPartialHomeomorph_source

private theorem exists_localChartRadius :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ r₀ ^ 2 / 8 < -(2 * realRoot + 1) ∧
      Metric.closedBall (0 : ℂ) r₀ ⊆ localCoordHomeo.target ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) r₀, quadCoeff (localCoordHomeo.symm w) ∈ Complex.slitPlane) ∧
      ∃ δ > 0, Metric.closedBall (0 : ℂ) δ ⊆ localCoordHomeo.source ∧
        r₀ ≤ -((localCoord ((-δ : ℝ) : ℂ)).re) ∧ r₀ ≤ (localCoord (δ : ℂ)).re := by
  rcases Metric.isOpen_iff.mp localCoordHomeo.open_source 0 zero_mem_localCoordHomeo_source with
    ⟨ε₁, hε₁, hB₁⟩
  let δ := ε₁ / 2
  have hδ : 0 < δ := half_pos hε₁
  have hδ_sub : Metric.closedBall (0 : ℂ) δ ⊆ localCoordHomeo.source :=
    (Metric.closedBall_subset_ball (half_lt_self hε₁)).trans hB₁
  have hneg_pos : 0 < -((localCoord ((-δ : ℝ) : ℂ)).re) := by
    rw [localCoord_ofReal, Complex.ofReal_re]
    nlinarith [Real.exp_pos ((1 / 2 : ℝ) * Real.log (quadCoeffReal (-δ)))]
  have hpos_pos : 0 < (localCoord (δ : ℂ)).re := by
    rw [localCoord_ofReal, Complex.ofReal_re]
    nlinarith [Real.exp_pos ((1 / 2 : ℝ) * Real.log (quadCoeffReal δ))]
  have h0tgt : (0 : ℂ) ∈ localCoordHomeo.target := by
    have h := localCoordHomeo.map_source zero_mem_localCoordHomeo_source
    simpa [localCoordHomeo, localCoord] using h
  have hsymm0 : localCoordHomeo.symm 0 = 0 := by
    have h := localCoordHomeo.left_inv zero_mem_localCoordHomeo_source
    simpa [localCoordHomeo, localCoord] using h
  have hq_nhds : quadCoeff ⁻¹' Complex.slitPlane ∈ 𝓝 (0 : ℂ) :=
    analyticAt_quadCoeff_zero.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by rw [quadCoeff_zero]; exact Or.inl zero_lt_one))
  have hnhds : localCoordHomeo.target ∩ localCoordHomeo.symm ⁻¹' (quadCoeff ⁻¹' Complex.slitPlane) ∈
      𝓝 (0 : ℂ) :=
    Filter.inter_mem (localCoordHomeo.open_target.mem_nhds h0tgt)
      ((localCoordHomeo.continuousOn_symm.continuousAt
        (localCoordHomeo.open_target.mem_nhds h0tgt)).preimage_mem_nhds (by rwa [hsymm0]))
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε₂, hε₂, hB₂⟩
  have hgap : 0 < -(2 * realRoot + 1) := by linarith [two_mul_realRoot_lt_neg_one]
  let r₀ := min (min (ε₂ / 2) (1 / 2))
    (min (min (-((localCoord ((-δ : ℝ) : ℂ)).re)) ((localCoord (δ : ℂ)).re))
      (Real.sqrt (4 * -(2 * realRoot + 1))))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min (half_pos hε₂) (by norm_num))
    (lt_min (lt_min hneg_pos hpos_pos) (Real.sqrt_pos.mpr (by linarith)))
  have hcb_sub : Metric.closedBall (0 : ℂ) r₀ ⊆
      localCoordHomeo.target ∩ localCoordHomeo.symm ⁻¹' (quadCoeff ⁻¹' Complex.slitPlane) :=
    (Metric.closedBall_subset_ball
      (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))).trans hB₂
  have hr₀_sq : r₀ ^ 2 / 8 < -(2 * realRoot + 1) := by
    have hle : r₀ ≤ Real.sqrt (4 * -(2 * realRoot + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq := mul_self_le_mul_self (le_of_lt hr₀_pos) hle
    rw [← sq, Real.mul_self_sqrt (by linarith)] at hsq
    linarith
  exact ⟨r₀, hr₀_pos, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num),
    hr₀_sq, hcb_sub.trans Set.inter_subset_left, fun w hw => (hcb_sub hw).2, δ, hδ, hδ_sub,
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))⟩

private noncomputable def localChartRadius : ℝ := exists_localChartRadius.choose

/-- Positive local chart radius $r_b$ for the quadratic branching normal form. -/
noncomputable def branchRadius : ℝ := localChartRadius / 2

private theorem branchRadius_eq : branchRadius = localChartRadius / 2 := rfl

theorem branchRadius_pos : 0 < branchRadius :=
  half_pos exists_localChartRadius.choose_spec.1

theorem branchRadius_lt_one : branchRadius < 1 := by
  have h1 : localChartRadius < 1 := exists_localChartRadius.choose_spec.2.1
  rw [branchRadius_eq]; linarith

theorem branchRadius_lt_pi_div_two : branchRadius < Real.pi / 2 := by
  linarith [branchRadius_lt_one, Real.two_le_pi]

/-- Radius $\delta_b = r_b^2 / 2$ of the small circle around each critical value $a_n$. -/
noncomputable def branchDelta : ℝ := branchRadius ^ 2 / 2

theorem branchDelta_def : branchDelta = branchRadius ^ 2 / 2 := by rfl

theorem branchDelta_pos : 0 < branchDelta := by
  rw [branchDelta_def]; positivity [branchRadius_pos]

theorem branchDelta_lt_pi : branchDelta < Real.pi := by
  rw [branchDelta_def]
  have hsq : branchRadius ^ 2 < 1 := by nlinarith [branchRadius_pos, branchRadius_lt_one]
  linarith [Real.two_le_pi]

theorem branchDelta_lt_neg_two_realRoot_add_one : branchDelta < -(2 * realRoot + 1) := by
  have heq : branchDelta = localChartRadius ^ 2 / 8 := by
    rw [branchDelta_def, branchRadius_eq]; ring
  rw [heq]
  exact exists_localChartRadius.choose_spec.2.2.1

private theorem existsUnique_branchNegParam :
    ∃! s : ℝ, realRoot < s ∧ s < 0 ∧ s - Real.exp s = -1 - branchDelta := by
  have hleft : realRoot - Real.exp realRoot < -1 - branchDelta := by
    rw [exp_realRoot]; linarith [branchDelta_lt_neg_two_realRoot_add_one]
  have hright : -1 - branchDelta < (0 : ℝ) - Real.exp 0 := by
    rw [Real.exp_zero]; linarith [branchDelta_pos]
  rcases intermediate_value_Icc (le_of_lt realRoot_neg)
      (continuous_id.sub Real.continuous_exp).continuousOn
      ⟨le_of_lt hleft, le_of_lt hright⟩ with ⟨s, hsIcc, hseq⟩
  change s - Real.exp s = -1 - branchDelta at hseq
  have hs1 : realRoot < s := lt_of_le_of_ne hsIcc.1 (fun h => by subst h; linarith)
  have hs2 : s < 0 := lt_of_le_of_ne hsIcc.2 (fun h => by
    subst h; rw [Real.exp_zero] at hseq; linarith [branchDelta_pos])
  exact ⟨s, ⟨hs1, hs2, hseq⟩, fun t ⟨_, ht2, hteq⟩ =>
    strictMonoOn_sub_exp_Iic.injOn (le_of_lt ht2) (le_of_lt hs2) (hteq.trans hseq.symm)⟩

/-- Unique parameter $s_* \in (x_0, 0)$ with `aPathSecond n s_* = criticalValue n - branchDelta`. -/
noncomputable def branchNegParam : ℝ := existsUnique_branchNegParam.choose

theorem realRoot_lt_branchNegParam : realRoot < branchNegParam :=
  existsUnique_branchNegParam.choose_spec.1.1

theorem branchNegParam_neg : branchNegParam < 0 :=
  existsUnique_branchNegParam.choose_spec.1.2.1

theorem branchNegParam_sub_exp :
    branchNegParam - Real.exp branchNegParam = -1 - branchDelta :=
  existsUnique_branchNegParam.choose_spec.1.2.2

/-- At $s = \mathrm{branchNegParam}$, `aPathSecond n` reaches $a_n - \delta_b$. -/
theorem aPathSecond_branchNegParam (n : ℤ) :
    aPathSecond n branchNegParam = criticalValue n - (branchDelta : ℂ) := by
  apply Complex.ext
  · simp [aPathSecond_re, criticalValue_re, branchNegParam_sub_exp]
  · simp [aPathSecond_im, criticalValue_im]

/-- Small counterclockwise circle of radius `branchDelta` around the critical value $a_n$,
starting and ending at `aPathSecond n branchNegParam`. -/
noncomputable def smallCritCircle (n : ℤ) (θ : ℝ) : ℂ :=
  criticalValue n - (branchDelta : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

theorem smallCritCircle_def (n : ℤ) (θ : ℝ) :
    smallCritCircle n θ =
      criticalValue n - (branchDelta : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) := by
  rfl

@[simp]
theorem smallCritCircle_zero (n : ℤ) :
    smallCritCircle n 0 = aPathSecond n branchNegParam := by
  rw [smallCritCircle_def, aPathSecond_branchNegParam]; simp

@[simp]
theorem smallCritCircle_one (n : ℤ) :
    smallCritCircle n 1 = aPathSecond n branchNegParam := by
  rw [smallCritCircle_def, aPathSecond_branchNegParam]
  have h : ((2 * Real.pi * (1 : ℝ) : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I, mul_one]

@[continuity, fun_prop]
theorem continuous_smallCritCircle (n : ℤ) : Continuous (smallCritCircle n) := by
  unfold smallCritCircle
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)))

theorem dist_smallCritCircle_criticalValue (n : ℤ) (θ : ℝ) :
    dist (smallCritCircle n θ) (criticalValue n) = branchDelta := by
  rw [smallCritCircle_def, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos branchDelta_pos,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem smallCritCircle_mem_regularValues (n : ℤ) (θ : ℝ) :
    smallCritCircle n θ ∈ RegularValues := by
  rw [mem_regularValues_iff]
  intro k hk
  have hd := dist_smallCritCircle_criticalValue n θ
  rw [hk] at hd
  by_cases hkn : k = n
  · subst hkn; rw [dist_self] at hd; linarith [branchDelta_pos]
  · linarith [two_pi_le_dist_criticalValue hkn, branchDelta_lt_pi, Real.pi_pos]

theorem aPathSecond_branchNegParam_mem_regularValues (n : ℤ) :
    aPathSecond n branchNegParam ∈ RegularValues := by
  rw [← smallCritCircle_zero]; exact smallCritCircle_mem_regularValues n 0

theorem zPathSecond_branchNegParam_mem (n : ℤ) :
    zPathSecond n branchNegParam ∈ expAddMap ⁻¹' RegularValues := by
  rw [Set.mem_preimage, ← aPathSecond_apply]
  exact aPathSecond_branchNegParam_mem_regularValues n

theorem zPartnerBranch_branchNegParam_mem (n : ℤ) :
    zPartnerBranch n branchNegParam ∈ expAddMap ⁻¹' RegularValues := by
  rw [Set.mem_preimage, expAddMap_zPartnerBranch n branchNegParam_neg]
  exact aPathSecond_branchNegParam_mem_regularValues n

private theorem expAddMap_chart_eq (n : ℤ) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) localChartRadius) :
    expAddMap (criticalPoint n + localCoordHomeo.symm w) =
      criticalValue n - (1 / 2 : ℂ) * w ^ 2 := by
  have hspec := exists_localChartRadius.choose_spec
  rw [expAddMap_criticalPoint_add_eq_sq n (hspec.2.2.2.2.1 w hw)]
  have hr : localCoord (localCoordHomeo.symm w) = w :=
    localCoordHomeo.right_inv (hspec.2.2.2.1 hw)
  rw [hr]

private theorem localCoordHomeo_symm_ofReal_eq {y : ℝ} (hy : |y| = branchRadius) :
    ∃ x : ℝ, localCoordHomeo.symm (y : ℂ) = (x : ℂ) ∧
      x - Real.exp x = branchNegParam - Real.exp branchNegParam ∧
      (y < 0 → x < 0) ∧ (0 < y → 0 < x) := by
  rcases exists_localChartRadius.choose_spec.2.2.2.2.2 with ⟨δ, hδ, hδ_sub, hle_neg, hle_pos⟩
  have hr_pos : 0 < localChartRadius := exists_localChartRadius.choose_spec.1
  have hle_neg' : localChartRadius ≤ -((localCoord ((-δ : ℝ) : ℂ)).re) := hle_neg
  have hle_pos' : localChartRadius ≤ (localCoord (δ : ℂ)).re := hle_pos
  have hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ)) (Set.Icc (-δ) δ) localCoordHomeo.source := by
    intro x hx
    apply hδ_sub
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hcont : ContinuousOn (fun x : ℝ => (localCoord (x : ℂ)).re) (Set.Icc (-δ) δ) :=
    Complex.continuous_re.continuousOn.comp
      (localCoordHomeo.continuousOn_toFun.comp Complex.continuous_ofReal.continuousOn hmaps)
      (Set.mapsTo_univ _ _)
  have hyle : -localChartRadius ≤ y ∧ y ≤ localChartRadius := by
    have h1 : |y| ≤ localChartRadius := by
      rw [hy, branchRadius_eq]; linarith
    exact abs_le.mp h1
  have hy_mem : y ∈ Set.Icc ((fun x : ℝ => (localCoord (x : ℂ)).re) (-δ))
      ((fun x : ℝ => (localCoord (x : ℂ)).re) δ) :=
    ⟨by linarith [hle_neg', hyle.1], by linarith [hle_pos', hyle.2]⟩
  rcases intermediate_value_Icc (by linarith : -δ ≤ δ) hcont hy_mem with ⟨x, hxIcc, hxre⟩
  dsimp only at hxre
  have hxeq : localCoord (x : ℂ) = (y : ℂ) := by
    apply Complex.ext
    · simpa using hxre
    · rw [localCoord_ofReal, Complex.ofReal_im, Complex.ofReal_im]
  have hsymm : localCoordHomeo.symm (y : ℂ) = (x : ℂ) := by
    rw [← hxeq]; exact localCoordHomeo.left_inv (hmaps hxIcc)
  have hcb : (y : ℂ) ∈ Metric.closedBall (0 : ℂ) localChartRadius := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, hy,
      branchRadius_eq]
    linarith
  have hchart := expAddMap_chart_eq 0 hcb
  rw [hsymm] at hchart
  have hre_eq := congrArg Complex.re hchart
  have hre_lhs : (expAddMap (criticalPoint 0 + (x : ℂ))).re = x - Real.exp x := by
    have hz : criticalPoint 0 + (x : ℂ) = zPathSecond 0 x := by
      rw [zPathSecond_apply, criticalPoint_def, add_comm]
    rw [hz, ← aPathSecond_apply, aPathSecond_re]
  have hre_rhs : (criticalValue 0 - (1 / 2 : ℂ) * (y : ℂ) ^ 2).re = -1 - branchDelta := by
    have hy2 : y ^ 2 = branchRadius ^ 2 := by rw [← sq_abs y, hy]
    have hdelta : (1 / 2 : ℂ) * (y : ℂ) ^ 2 = (branchDelta : ℂ) := by
      rw [branchDelta_def]; push_cast [← hy2]; ring
    rw [hdelta]; simp [criticalValue_re]
  rw [hre_lhs, hre_rhs, ← branchNegParam_sub_exp] at hre_eq
  have hsign : y = x * Real.exp ((1 / 2 : ℝ) * Real.log (quadCoeffReal x)) := by
    rw [← hxre, localCoord_ofReal, Complex.ofReal_re]
  have hexp_pos : 0 < Real.exp ((1 / 2 : ℝ) * Real.log (quadCoeffReal x)) := Real.exp_pos _
  exact ⟨x, hsymm, hre_eq, fun hy_neg => by nlinarith, fun hy_pos => by nlinarith⟩

private theorem localCoordHomeo_symm_neg_branchRadius :
    localCoordHomeo.symm (-(branchRadius : ℂ)) = (branchNegParam : ℂ) := by
  have hy : |(-branchRadius)| = branchRadius := by rw [abs_neg, abs_of_pos branchRadius_pos]
  rcases localCoordHomeo_symm_ofReal_eq hy with ⟨x, hsymm, hre, hneg, _⟩
  have hx : x = branchNegParam :=
    strictMonoOn_sub_exp_Iic.injOn (le_of_lt (hneg (by linarith [branchRadius_pos])))
      (le_of_lt branchNegParam_neg) hre
  simpa [hx] using hsymm

private theorem localCoordHomeo_symm_pos_branchRadius :
    localCoordHomeo.symm (branchRadius : ℂ) = (mirrorParam branchNegParam : ℂ) := by
  have hy : |branchRadius| = branchRadius := abs_of_pos branchRadius_pos
  rcases localCoordHomeo_symm_ofReal_eq hy with ⟨x, hsymm, hre, _, hpos⟩
  rw [← mirrorParam_sub_exp branchNegParam_neg] at hre
  have hx : x = mirrorParam branchNegParam :=
    strictAntiOn_sub_exp_Ici.injOn (le_of_lt (hpos branchRadius_pos))
      (le_of_lt (mirrorParam_pos branchNegParam_neg)) hre
  simpa [hx] using hsymm

private noncomputable def branchNbhd (n : ℤ) : Set ℂ :=
  (fun u => criticalPoint n + u) '' (localCoordHomeo.symm '' Metric.ball (0 : ℂ) localChartRadius)

private theorem isOpen_branchNbhd (n : ℤ) : IsOpen (branchNbhd n) :=
  (Homeomorph.addLeft (criticalPoint n)).isOpenMap _
    (localCoordHomeo.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans exists_localChartRadius.choose_spec.2.2.2.1))

private theorem criticalPoint_mem_branchNbhd (n : ℤ) : criticalPoint n ∈ branchNbhd n := by
  refine ⟨0, ⟨0, Metric.mem_ball_self exists_localChartRadius.choose_spec.1, ?_⟩, add_zero _⟩
  have h := localCoordHomeo.left_inv zero_mem_localCoordHomeo_source
  simpa [localCoordHomeo, localCoord] using h

private theorem roots_in_branchNbhd (n : ℤ) {z : ℂ} (hzW : z ∈ branchNbhd n)
    (hzf : expAddMap z = aPathSecond n branchNegParam) :
    z = zPathSecond n branchNegParam ∨ z = zPartnerBranch n branchNegParam := by
  rcases hzW with ⟨u, ⟨w, hwball, rfl⟩, rfl⟩
  have h1 := expAddMap_chart_eq n (Metric.ball_subset_closedBall hwball)
  rw [hzf, aPathSecond_branchNegParam] at h1
  have hdelta : (branchDelta : ℂ) = (1 / 2 : ℂ) * (branchRadius : ℂ) ^ 2 := by
    rw [branchDelta_def]; push_cast; ring
  rw [hdelta] at h1
  have hsq : w ^ 2 = (branchRadius : ℂ) ^ 2 := by linear_combination 2 * h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · right
    rw [localCoordHomeo_symm_pos_branchRadius, zPartnerBranch_apply, zPathSecond_apply,
      criticalPoint_def, add_comm]
  · left
    rw [localCoordHomeo_symm_neg_branchRadius, zPathSecond_apply, criticalPoint_def, add_comm]

/-- **Local Branching Swap Theorem**: Lifting the small counterclockwise circle
`smallCritCircle n` around the critical value $a_n$ exchanges the incoming root branch
`zPathSecond n branchNegParam` and its merging partner `zPartnerBranch n branchNegParam`. -/
theorem exists_smallCritCircle_lift_swap (n : ℤ) :
    ∃ (Γ_fwd Γ_bwd : C(unitInterval, RegularPreimage)),
      (∀ t : unitInterval, (expAddMapCovering (Γ_fwd t) : ℂ) = smallCritCircle n t) ∧
      (Γ_fwd 0 : ℂ) = zPathSecond n branchNegParam ∧
      (Γ_fwd 1 : ℂ) = zPartnerBranch n branchNegParam ∧
      (∀ t : unitInterval, (expAddMapCovering (Γ_bwd t) : ℂ) = smallCritCircle n t) ∧
      (Γ_bwd 0 : ℂ) = zPartnerBranch n branchNegParam ∧
      (Γ_bwd 1 : ℂ) = zPathSecond n branchNegParam := by
  have hmk : ∀ (s : ℂ), s ^ 2 = (branchRadius : ℂ) ^ 2 → ‖s‖ = branchRadius →
      ∃ Γ : C(unitInterval, RegularPreimage),
        (∀ t : unitInterval, (expAddMapCovering (Γ t) : ℂ) = smallCritCircle n t) ∧
        (Γ 0 : ℂ) = criticalPoint n + localCoordHomeo.symm s ∧
        (Γ 1 : ℂ) = criticalPoint n + localCoordHomeo.symm (-s) := by
    intro s hs2 hsnorm
    let w : unitInterval → ℂ := fun t => s * Complex.exp ((Real.pi * (t : ℝ) : ℝ) * Complex.I)
    have hw_cont : Continuous w := continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul
        continuous_const))
    have hw_cb : ∀ t, w t ∈ Metric.closedBall (0 : ℂ) localChartRadius := fun t => by
      have hr_pos : 0 < localChartRadius := exists_localChartRadius.choose_spec.1
      simp only [Metric.mem_closedBall, dist_zero_right, w, norm_mul, hsnorm,
        Complex.norm_exp_ofReal_mul_I, mul_one, branchRadius_eq]
      linarith
    have hfw : ∀ t, expAddMap (criticalPoint n + localCoordHomeo.symm (w t)) =
        smallCritCircle n t := fun t => by
      rw [expAddMap_chart_eq n (hw_cb t), smallCritCircle_def]
      have hsq : (1 / 2 : ℂ) * (w t) ^ 2 =
          (branchDelta : ℂ) * Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I) := by
        simp only [w, mul_pow, hs2, ← Complex.exp_nat_mul]
        have h1 : ((2 : ℕ) : ℂ) * (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
            ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have h2 : (branchDelta : ℂ) = (1 / 2 : ℂ) * (branchRadius : ℂ) ^ 2 := by
          rw [branchDelta_def]; push_cast; ring
        rw [h1, h2]; ring
      rw [hsq]
    let Γ : C(unitInterval, RegularPreimage) :=
      ⟨fun t => ⟨criticalPoint n + localCoordHomeo.symm (w t), by
          rw [Set.mem_preimage, hfw t]; exact smallCritCircle_mem_regularValues n t⟩,
        Continuous.subtype_mk (continuous_const.add
          (localCoordHomeo.continuousOn_symm.comp_continuous hw_cont fun t =>
            exists_localChartRadius.choose_spec.2.2.2.1 (hw_cb t)))
          fun t => show expAddMap (criticalPoint n + localCoordHomeo.symm (w t)) ∈ RegularValues
            by rw [hfw t]; exact smallCritCircle_mem_regularValues n t⟩
    exact ⟨Γ, hfw, by simp [Γ, w], by simp [Γ, w, Complex.exp_pi_mul_I]⟩
  have hnorm_pos : ‖(branchRadius : ℂ)‖ = branchRadius := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos branchRadius_pos]
  rcases hmk (-(branchRadius : ℂ)) (by ring) (by rw [norm_neg, hnorm_pos]) with
    ⟨Γ_fwd, hf_fwd, h0_fwd, h1_fwd⟩
  rcases hmk (branchRadius : ℂ) rfl hnorm_pos with ⟨Γ_bwd, hf_bwd, h0_bwd, h1_bwd⟩
  refine ⟨Γ_fwd, Γ_bwd, hf_fwd, ?_, ?_, hf_bwd, ?_, ?_⟩
  · rw [h0_fwd, localCoordHomeo_symm_neg_branchRadius, zPathSecond_apply, criticalPoint_def,
      add_comm]
  · rw [h1_fwd, neg_neg, localCoordHomeo_symm_pos_branchRadius, zPartnerBranch_apply,
      zPathSecond_apply, criticalPoint_def, add_comm]
  · rw [h0_bwd, localCoordHomeo_symm_pos_branchRadius, zPartnerBranch_apply,
      zPathSecond_apply, criticalPoint_def, add_comm]
  · rw [h1_bwd, localCoordHomeo_symm_neg_branchRadius, zPathSecond_apply, criticalPoint_def,
      add_comm]

/-- **Trivial Exterior Cover at Critical Values**: Every root $z$ of $f(z) = a_2(n, s_*)$ distinct
from `zPathSecond n branchNegParam` and `zPartnerBranch n branchNegParam` lifts `smallCritCircle n`
to a closed loop starting and ending at $z$. -/
theorem smallCritCircle_lift_fixed_of_ne (n : ℤ) (z : RegularPreimage)
    (hz : expAddMap z.1 = aPathSecond n branchNegParam)
    (hne₁ : z.1 ≠ zPathSecond n branchNegParam)
    (hne₂ : z.1 ≠ zPartnerBranch n branchNegParam) :
    ∃ Γ : C(unitInterval, RegularPreimage),
      (∀ t : unitInterval, (expAddMapCovering (Γ t) : ℂ) = smallCritCircle n t) ∧
      Γ 0 = z ∧ Γ 1 = z := by
  let R : ℝ := 3 * branchDelta / 2
  have hR_lt_chart : R < localChartRadius ^ 2 / 2 := by
    have hbd : branchDelta = localChartRadius ^ 2 / 8 := by
      rw [branchDelta_def, branchRadius_eq]; ring
    have hr_pos : 0 < localChartRadius := exists_localChartRadius.choose_spec.1
    have hr2 : 0 < localChartRadius ^ 2 := sq_pos_of_pos hr_pos
    have hR_eq : R = 3 * (localChartRadius ^ 2 / 8) / 2 := by simp only [R, hbd]
    linarith
  have hR_lt_2pi : R < 2 * Real.pi := by
    change 3 * branchDelta / 2 < 2 * Real.pi
    linarith [branchDelta_lt_pi, Real.pi_pos]
  have hz_not_W : z.1 ∉ branchNbhd n := fun hW =>
    (roots_in_branchNbhd n hW hz).elim hne₁ hne₂
  let F : Set ℂ := (branchNbhd n)ᶜ
  have hcl_sub : closure (branchNbhd n) ⊆
      (fun u => criticalPoint n + u) ''
        (localCoordHomeo.symm '' Metric.closedBall (0 : ℂ) localChartRadius) := by
    refine closure_minimal (Set.image_mono (Set.image_mono Metric.ball_subset_closedBall)) ?_
    have hcomp : IsCompact (localCoordHomeo.symm '' Metric.closedBall (0 : ℂ) localChartRadius) :=
      (isCompact_closedBall (0 : ℂ) localChartRadius).image_of_continuousOn
        (localCoordHomeo.continuousOn_symm.mono exists_localChartRadius.choose_spec.2.2.2.1)
    exact (hcomp.image (continuous_const.add continuous_id)).isClosed
  have hFopen : IsOpen (F ∩ expAddMap ⁻¹' Metric.ball (criticalValue n) R) := by
    have heq : F ∩ expAddMap ⁻¹' Metric.ball (criticalValue n) R =
        (closure (branchNbhd n))ᶜ ∩ expAddMap ⁻¹' Metric.ball (criticalValue n) R := by
      ext x
      refine ⟨fun ⟨hxW, hxB⟩ => ⟨fun hxcl => ?_, hxB⟩,
        fun ⟨hxcl, hxB⟩ => ⟨fun hxW => hxcl (subset_closure hxW), hxB⟩⟩
      rcases hcl_sub hxcl with ⟨_, ⟨w, hwcb, rfl⟩, rfl⟩
      have hwnorm : localChartRadius ≤ ‖w‖ := by
        have hnb : w ∉ Metric.ball (0 : ℂ) localChartRadius :=
          fun hwb => hxW ⟨localCoordHomeo.symm w, ⟨w, hwb, rfl⟩, rfl⟩
        simpa [Metric.mem_ball, dist_zero_right] using hnb
      have hdist : dist (expAddMap (criticalPoint n + localCoordHomeo.symm w)) (criticalValue n) =
          ‖w‖ ^ 2 / 2 := by
        rw [expAddMap_chart_eq n hwcb, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
          norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        ring
      have hlt : dist (expAddMap (criticalPoint n +
        localCoordHomeo.symm w)) (criticalValue n) < R :=
        hxB
      have hr_pos : 0 < localChartRadius := exists_localChartRadius.choose_spec.1
      have hsq : localChartRadius ^ 2 ≤ ‖w‖ ^ 2 := by
        nlinarith
      linarith
    rw [heq]
    exact isClosed_closure.isOpen_compl.inter
      (Metric.isOpen_ball.preimage differentiable_expAddMap.continuous)
  have hcrit : ∀ x ∈ F ∩ expAddMap ⁻¹' Metric.ball (criticalValue n) R, deriv expAddMap x ≠ 0 := by
    intro x ⟨hxF, hxB⟩ hd
    rcases (deriv_expAddMap_eq_zero_iff x).mp hd with ⟨m, rfl⟩
    have hdist : dist (criticalValue m) (criticalValue n) < R := by
      simpa [expAddMap_criticalPoint] using hxB
    have hmn : m = n := by
      by_contra hne
      linarith [two_pi_le_dist_criticalValue hne]
    subst hmn
    exact hxF (criticalPoint_mem_branchNbhd m)
  rcases exists_nat_gt (max (‖criticalValue n‖ + R) |z.1.im| / Real.pi) with ⟨M, hM0⟩
  have hM' : max (‖criticalValue n‖ + R) |z.1.im| < (M : ℝ) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp hM0
  have hcirc_ball : ∀ t : unitInterval, smallCritCircle n t ∈ Metric.ball (criticalValue n) R :=
    fun t => by
      simp only [Metric.mem_ball, dist_smallCritCircle_criticalValue]
      change branchDelta < 3 * branchDelta / 2
      linarith [branchDelta_pos]
  let w₁ : Metric.ball (criticalValue n) R :=
    ⟨aPathSecond n branchNegParam, smallCritCircle_zero n ▸ hcirc_ball 0⟩
  rcases (existsUnique_section_in_strip (lt_of_le_of_lt (le_max_left _ _) hM')
      (isOpen_branchNbhd n).isClosed_compl hFopen hcrit (w₁ := w₁) hz_not_W
      (lt_of_le_of_lt (le_max_right _ _) hM') hz).exists with ⟨sec, _, hsec_f, hsec_w₁⟩
  let circMap : C(unitInterval, Metric.ball (criticalValue n) R) :=
    ⟨fun t => ⟨smallCritCircle n t, hcirc_ball t⟩,
      ((continuous_smallCritCircle n).comp continuous_subtype_val).subtype_mk _⟩
  let Γ : C(unitInterval, RegularPreimage) :=
    ⟨fun t => ⟨sec (circMap t), by
        rw [Set.mem_preimage, hsec_f (circMap t)]; exact smallCritCircle_mem_regularValues n t⟩,
      (sec.continuous.comp circMap.continuous).subtype_mk fun t =>
        show expAddMap (sec (circMap t)) ∈ RegularValues by
          rw [hsec_f (circMap t)]; exact smallCritCircle_mem_regularValues n t⟩
  exact ⟨Γ, fun t => hsec_f (circMap t),
    Subtype.ext (by
      change sec (circMap 0) = z.1
      rw [show circMap 0 = w₁ from Subtype.ext (smallCritCircle_zero n), hsec_w₁]),
    Subtype.ext (by
      change sec (circMap 1) = z.1
      rw [show circMap 1 = w₁ from Subtype.ext (smallCritCircle_one n), hsec_w₁])⟩

end Papers.arxiv_2312_02174

end
