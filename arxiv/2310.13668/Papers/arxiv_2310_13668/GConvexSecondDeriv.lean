module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.GConvexity
import Papers.arxiv_2310_13668.TransformationAsymptotics
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Slope

/-!
# Second-Order Derivative Lower Bounds for $\tau \circ f$

Formalization of the one-sided derivative and second-order lower bound results (`lmm:secondDeriv`)
in Section 4.4 (`sec_distfun.tex`) of Christof Schötz, *Variance Inequalities for Transformed
Fréchet Means in Hadamard Spaces* (`arXiv:2310.13668v1`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Convexity and one-sided derivatives for $f$ and $\tau \circ f$ -/

/-- Composition $\tau \circ f$ is convex on $I$ whenever $\tau \in \mathcal{S}$ and $f$ is
nonnegative and convex on $I$. -/
theorem convexOn_comp_of_isClassS {τ f : ℝ → ℝ} {I : Set ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf_conv : ConvexOn ℝ I f)
    (hf_nn : ∀ t ∈ I, 0 ≤ f t) :
    ConvexOn ℝ I (τ ∘ f) := by
  refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf_conv.2 hx hy ha hb hab
  have hmem : a • x + b • y ∈ I := hI hx hy ha hb hab
  have hmono := hτ.mono (hf_nn _ hmem)
    (add_nonneg (mul_nonneg ha (hf_nn x hx)) (mul_nonneg hb (hf_nn y hy))) h1
  have hconv := hτ.convex.2 (hf_nn x hx) (hf_nn y hy) ha hb hab
  simp only [smul_eq_mul, Function.comp_apply] at hmono hconv ⊢
  exact hmono.trans hconv

private lemma hasRightDerivAt_of_convexOn_of_lipschitz {I : Set ℝ} (hI : Convex ℝ I)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg_conv : ConvexOn ℝ I g) (hg_lip : LipschitzOnWith K g I)
    {t : ℝ} (ht : t ∈ rightTrim I) :
    HasRightDerivAt g (rightDeriv g t) t ∧ |rightDeriv g t| ≤ (K : ℝ) := by
  obtain ⟨htI, b, hbI, htb⟩ := mem_rightTrim_iff.1 ht
  have hsub : Ioo t b ⊆ {y ∈ I | t < y} :=
    fun y hy ↦ ⟨hI.ordConnected.out htI hbI ⟨hy.1.le, hy.2.le⟩, hy.1⟩
  have hbound : ∀ u ∈ Ioo t b, -(K : ℝ) ≤ slope g t u ∧ slope g t u ≤ (K : ℝ) := fun u hu ↦ by
    have hd := hg_lip.dist_le_mul u (hsub hu).1 t htI
    simp only [Real.dist_eq, abs_of_pos (sub_pos.2 hu.1)] at hd
    rw [slope_def_field]
    have hdiv : |(g u - g t) / (u - t)| ≤ (K : ℝ) := by
      rw [abs_div, abs_of_pos (sub_pos.2 hu.1)]
      exact (div_le_iff₀ (sub_pos.2 hu.1)).2 (by simpa [abs_of_pos (sub_pos.2 hu.1)] using hd)
    exact abs_le.1 hdiv
  have hbdd : BddBelow (slope g t '' Ioo t b) :=
    ⟨-(K : ℝ), by rintro _ ⟨u, hu, rfl⟩; exact (hbound u hu).1⟩
  have htend : HasDerivWithinAt g (sInf (slope g t '' Ioo t b)) (Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self self_notMem_Ioi]
    exact ((hg_conv.monotoneOn_slope_gt htI).mono hsub).tendsto_nhdsWithin_Ioo_right
      (nonempty_Ioo.2 htb) hbdd
  have hdr : HasRightDerivAt g (rightDeriv g t) t := by
    have hr := hasRightDerivAt_iff.2 htend
    rwa [hr.rightDeriv_eq]
  refine ⟨hdr, abs_le.2 ⟨?_, ?_⟩⟩
  · have hlim := hasDerivWithinAt_iff_tendsto_slope.1 (hasRightDerivAt_iff.1 hdr)
    rw [sdiff_singleton_eq_self self_notMem_Ioi] at hlim
    exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT htb) fun u hu ↦ (hbound u hu).1)
  · have hlim := hasDerivWithinAt_iff_tendsto_slope.1 (hasRightDerivAt_iff.1 hdr)
    rw [sdiff_singleton_eq_self self_notMem_Ioi] at hlim
    exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT htb) fun u hu ↦ (hbound u hu).2)

private lemma hasLeftDerivAt_of_convexOn_of_lipschitz {I : Set ℝ} (hI : Convex ℝ I)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg_conv : ConvexOn ℝ I g) (hg_lip : LipschitzOnWith K g I)
    {t : ℝ} (ht : t ∈ leftTrim I) :
    HasLeftDerivAt g (leftDeriv g t) t ∧ |leftDeriv g t| ≤ (K : ℝ) := by
  obtain ⟨htI, a, haI, hat⟩ := mem_leftTrim_iff.1 ht
  have hsub : Ioo a t ⊆ {y ∈ I | y < t} :=
    fun y hy ↦ ⟨hI.ordConnected.out haI htI ⟨hy.1.le, hy.2.le⟩, hy.2⟩
  have hbound : ∀ u ∈ Ioo a t, -(K : ℝ) ≤ slope g t u ∧ slope g t u ≤ (K : ℝ) := fun u hu ↦ by
    have hd := hg_lip.dist_le_mul t htI u (hsub hu).1
    simp only [Real.dist_eq, abs_of_pos (sub_pos.2 hu.2)] at hd
    rw [slope_comm, slope_def_field]
    have hdiv : |(g t - g u) / (t - u)| ≤ (K : ℝ) := by
      rw [abs_div, abs_of_pos (sub_pos.2 hu.2)]
      exact (div_le_iff₀ (sub_pos.2 hu.2)).2 (by simpa [abs_of_pos (sub_pos.2 hu.2)] using hd)
    exact abs_le.1 hdiv
  have hbdd : BddAbove (slope g t '' Ioo a t) :=
    ⟨(K : ℝ), by rintro _ ⟨u, hu, rfl⟩; exact (hbound u hu).2⟩
  have htend : HasDerivWithinAt g (sSup (slope g t '' Ioo a t)) (Iio t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self self_notMem_Iio]
    exact ((hg_conv.monotoneOn_slope_lt htI).mono hsub).tendsto_nhdsWithin_Ioo_left
      (nonempty_Ioo.2 hat) hbdd
  have hdl : HasLeftDerivAt g (leftDeriv g t) t := by
    have hl := hasLeftDerivAt_iff.2 htend
    rwa [hl.leftDeriv_eq]
  refine ⟨hdl, abs_le.2 ⟨?_, ?_⟩⟩
  · have hlim := hasDerivWithinAt_iff_tendsto_slope.1 (hasLeftDerivAt_iff.1 hdl)
    rw [sdiff_singleton_eq_self self_notMem_Iio] at hlim
    exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hat) fun u hu ↦ (hbound u hu).1)
  · have hlim := hasDerivWithinAt_iff_tendsto_slope.1 (hasLeftDerivAt_iff.1 hdl)
    rw [sdiff_singleton_eq_self self_notMem_Iio] at hlim
    exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hat) fun u hu ↦ (hbound u hu).2)

private lemma rightDeriv_le_slope_of_mem_rightTrim {I : Set ℝ} (hI : Convex ℝ I)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg_conv : ConvexOn ℝ I g) (hg_lip : LipschitzOnWith K g I)
    {x y : ℝ} (hx : x ∈ rightTrim I) (hy : y ∈ I) (hxy : x < y) :
    rightDeriv g x ≤ slope g x y := by
  have hxI : x ∈ I := (mem_rightTrim_iff.1 hx).1
  have hlim := hasDerivWithinAt_iff_tendsto_slope.1
    (hasRightDerivAt_iff.1 (hasRightDerivAt_of_convexOn_of_lipschitz hI hg_conv hg_lip hx).1)
  rw [sdiff_singleton_eq_self self_notMem_Ioi] at hlim
  refine le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hxy) fun u hu ↦ ?_)
  simpa [slope_def_field] using hg_conv.secant_mono_aux2 hxI hy hu.1 hu.2

private lemma slope_le_leftDeriv_of_mem_leftTrim {I : Set ℝ} (hI : Convex ℝ I)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg_conv : ConvexOn ℝ I g) (hg_lip : LipschitzOnWith K g I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ leftTrim I) (hxy : x < y) :
    slope g x y ≤ leftDeriv g y := by
  have hyI : y ∈ I := (mem_leftTrim_iff.1 hy).1
  have hlim := hasDerivWithinAt_iff_tendsto_slope.1
    (hasLeftDerivAt_iff.1 (hasLeftDerivAt_of_convexOn_of_lipschitz hI hg_conv hg_lip hy).1)
  rw [sdiff_singleton_eq_self self_notMem_Iio] at hlim
  refine ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hxy) fun u hu ↦ ?_)
  rw [slope_comm g y u]
  simpa [slope_def_field] using hg_conv.secant_mono_aux3 hx hyI hu.1 hu.2

/-- The right-hand derivative of a Lipschitz convex function on $I$ is monotone on
`rightTrim I`. -/
lemma rightDeriv_mono_on_rightTrim {I : Set ℝ} (hI : Convex ℝ I)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg_conv : ConvexOn ℝ I g) (hg_lip : LipschitzOnWith K g I) :
    MonotoneOn (rightDeriv g) (rightTrim I) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨hyI, b, hbI, htb⟩ := mem_rightTrim_iff.1 hy
  have hxI : x ∈ I := (mem_rightTrim_iff.1 hx).1
  have h1 := rightDeriv_le_slope_of_mem_rightTrim hI hg_conv hg_lip hx hyI hlt
  have hlim := hasDerivWithinAt_iff_tendsto_slope.1
    (hasRightDerivAt_iff.1 (hasRightDerivAt_of_convexOn_of_lipschitz hI hg_conv hg_lip hy).1)
  rw [sdiff_singleton_eq_self self_notMem_Ioi] at hlim
  have h2 : slope g x y ≤ rightDeriv g y :=
    ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT htb) fun w hw ↦ by
      have hwI : w ∈ I := hI.ordConnected.out hyI hbI ⟨hw.1.le, hw.2.le⟩
      simpa [slope_def_field] using hg_conv.slope_mono_adjacent hxI hwI hlt hw.1)
  exact h1.trans h2

/-- For $x < y$ in the trims of $I$, $\partial_+ g(x) \le \partial_- g(y)$ for Lipschitz
convex $g$. -/
lemma rightDeriv_le_leftDeriv_of_lt {I : Set ℝ} (hI : Convex ℝ I)
    {g : ℝ → ℝ} {K : ℝ≥0} (hg_conv : ConvexOn ℝ I g) (hg_lip : LipschitzOnWith K g I)
    {x y : ℝ} (hx : x ∈ rightTrim I) (hy : y ∈ leftTrim I) (hxy : x < y) :
    rightDeriv g x ≤ leftDeriv g y :=
  (rightDeriv_le_slope_of_mem_rightTrim hI hg_conv hg_lip hx (mem_leftTrim_iff.1 hy).1 hxy).trans
    (slope_le_leftDeriv_of_mem_leftTrim hI hg_conv hg_lip (mem_rightTrim_iff.1 hx).1 hy hxy)

/-- At interior points of $I$, $\partial_- g(x) \le \partial_+ g(x)$ for convex $g$. -/
lemma leftDeriv_le_rightDeriv_of_mem_interiorInterval {I : Set ℝ} (hI : Convex ℝ I)
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ I g) {x : ℝ} (hx : x ∈ interiorInterval I) :
    leftDeriv g x ≤ rightDeriv g x := by
  rw [leftDeriv_def, rightDeriv_def]
  exact hg_conv.leftDeriv_le_rightDeriv_of_mem_interior
    ((interiorInterval_eq_interior hI).symm ▸ hx)

/-- Right-hand derivative existence and $1$-Lipschitz slope bound for $\mathcal{G}$-convex
functions on $I^\oplus$. -/
theorem hasRightDerivAt_of_isGConvexOn {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} (hf : IsGConvexOn f I) {t : ℝ} (ht : t ∈ rightTrim I) :
    HasRightDerivAt f (rightDeriv f t) t ∧ |rightDeriv f t| ≤ 1 := by
  simpa using hasRightDerivAt_of_convexOn_of_lipschitz hI
    (convexOn_of_isGConvexOn hI hf) (lipschitzOnWith_one_of_isGConvexOn hf) ht

/-- Left-hand derivative existence and $1$-Lipschitz slope bound for $\mathcal{G}$-convex
functions on $I^\ominus$. -/
theorem hasLeftDerivAt_of_isGConvexOn {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} (hf : IsGConvexOn f I) {t : ℝ} (ht : t ∈ leftTrim I) :
    HasLeftDerivAt f (leftDeriv f t) t ∧ |leftDeriv f t| ≤ 1 := by
  simpa using hasLeftDerivAt_of_convexOn_of_lipschitz hI
    (convexOn_of_isGConvexOn hI hf) (lipschitzOnWith_one_of_isGConvexOn hf) ht

/-- Right-hand chain rule for $\tau \circ f$ on $I^\oplus$ when $\tau \in \mathcal{S}$ and $f$ is
$\mathcal{G}$-convex. -/
theorem hasRightDerivAt_comp_tau {τ f : ℝ → ℝ} {I : Set ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I) {s : ℝ} (hs : s ∈ rightTrim I) :
    HasRightDerivAt (τ ∘ f) (tauDeriv τ (f s) * rightDeriv f s) s := by
  obtain ⟨hd_f, _⟩ := hasRightDerivAt_of_isGConvexOn hI hf hs
  have hsI : s ∈ I := (mem_rightTrim_iff.1 hs).1
  rcases (nonneg_of_isGConvexOn hf s hsI).eq_or_lt with h0 | hf_pos
  · obtain ⟨_, b, hbI, hsb⟩ := mem_rightTrim_iff.1 hs
    have hf_abs : ∀ u ∈ I, f u = |u - s| := eq_abs_sub_of_isGConvexOn_eq_zero hf hsI h0.symm
    have hsub_oo : Ioo s b ⊆ I := fun u hu ↦ hI.ordConnected.out hsI hbI ⟨hu.1.le, hu.2.le⟩
    have hf_ev : f =ᶠ[𝓝[>] s] fun u ↦ u - s :=
      eventually_of_mem (Ioo_mem_nhdsGT hsb) fun u hu ↦ by
        rw [hf_abs u (hsub_oo hu), abs_of_pos (sub_pos.2 hu.1)]
    have hdr_f : HasDerivWithinAt f 1 (Ioi s) s := by
      have hid := (hasDerivWithinAt_id s (Ioi s)).sub_const s
      exact hid.congr_of_eventuallyEq hf_ev (by simp [← h0])
    have hr1 : rightDeriv f s = 1 := (hasRightDerivAt_iff.2 hdr_f).rightDeriv_eq
    have hcomp_id : HasDerivWithinAt (fun u ↦ τ (u - s)) (tauDeriv τ 0 * 1) (Ioi s) s := by
      have ht0 : HasDerivWithinAt τ (tauDeriv τ 0) (Ioi 0) (s - s) := by
        simpa only [sub_self] using
          hasRightDerivAt_iff.1 (hasRightDerivAt_zero_of_isClassS hτ)
      have hmaps : MapsTo (fun u : ℝ ↦ u - s) (Ioi s) (Ioi 0) :=
        fun u hu ↦ mem_Ioi.2 (sub_pos.2 hu)
      have hsub_id : HasDerivWithinAt (fun u : ℝ ↦ u - s) 1 (Ioi s) s := by
        simpa only [id_eq] using (hasDerivWithinAt_id s (Ioi s)).sub_const s
      exact ht0.comp (h := fun u ↦ u - s) s hsub_id hmaps
    have hτ_ev : (τ ∘ f) =ᶠ[𝓝[>] s] fun u ↦ τ (u - s) :=
      hf_ev.mono fun u hu ↦ by simp [Function.comp_apply, hu]
    rw [← h0, hr1]
    exact hasRightDerivAt_iff.2
      (hcomp_id.congr_of_eventuallyEq hτ_ev (by simp [Function.comp_apply, ← h0]))
  · exact hasRightDerivAt_iff.2
      ((hasDerivAt_of_isClassS hτ hf_pos).comp_hasDerivWithinAt s (hasRightDerivAt_iff.1 hd_f))

/-- Bound $|(\tau \circ f)^\oplus(s)| \le \tau'(f(s))$ for $\tau \in \mathcal{S}$ and
$\mathcal{G}$-convex $f$. -/
theorem abs_rightDeriv_comp_tau_le {τ f : ℝ → ℝ} {I : Set ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I) {s : ℝ} (hs : s ∈ rightTrim I) :
    |rightDeriv (τ ∘ f) s| ≤ tauDeriv τ (f s) := by
  have hd := hasRightDerivAt_comp_tau hτ hI hf hs
  have h1 : |rightDeriv f s| ≤ 1 := (hasRightDerivAt_of_isGConvexOn hI hf hs).2
  have hnn : 0 ≤ tauDeriv τ (f s) :=
    tauDeriv_nonneg hτ _ (mem_Ici.2 (nonneg_of_isGConvexOn hf s (mem_rightTrim_iff.1 hs).1))
  rw [hd.rightDeriv_eq, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_right hnn h1

/-- Composition $\tau \circ f$ is Lipschitz on $[a, b] \subseteq I$ with constant
$\tau'(\max(f(a), f(b)))$. -/
lemma convex_comp_lipschitzOn_Icc {τ f : ℝ → ℝ} {I : Set ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    LipschitzOnWith ⟨tauDeriv τ (max (f a) (f b)),
      tauDeriv_nonneg hτ _ (mem_Ici.2 (le_max_of_le_left (nonneg_of_isGConvexOn hf a ha)))⟩
      (τ ∘ f) (Icc a b) := by
  have hconv := convexOn_of_isGConvexOn hI hf
  have hsub : Icc a b ⊆ I := hI.ordConnected.out ha hb
  have hf_lip := lipschitzOnWith_one_of_isGConvexOn hf
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hfx_nn : 0 ≤ f x := nonneg_of_isGConvexOn hf x (hsub hx)
  have hfy_nn : 0 ≤ f y := nonneg_of_isGConvexOn hf y (hsub hy)
  have hle_max {u : ℝ} (hu : u ∈ Icc a b) : f u ≤ max (f a) (f b) := by
    rcases hab.eq_or_lt with rfl | hlt
    · obtain rfl : u = a := le_antisymm hu.2 hu.1
      exact le_max_left _ _
    · set θ := (u - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hu.1) (sub_pos.2 hlt).le
      have hθ1 : 0 ≤ 1 - θ :=
        sub_nonneg.2 ((div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right hu.2 _))
      have hconv_u := hconv.2 ha hb hθ1 hθ0 (by ring)
      have heq : (1 - θ) * a + θ * b = u := by
        dsimp [θ]; field_simp [(sub_pos.2 hlt).ne']; ring
      simp only [smul_eq_mul, heq] at hconv_u
      calc f u ≤ (1 - θ) * f a + θ * f b := hconv_u
        _ ≤ (1 - θ) * max (f a) (f b) + θ * max (f a) (f b) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ1)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
        _ = max (f a) (f b) := by ring
  have hcc := abs_sub_le_mul_tauDeriv_midpoint hτ hfx_nn hfy_nn
  have hmid : (f x + f y) / 2 ≤ max (f a) (f b) := by linarith [hle_max hx, hle_max hy]
  have hdm : tauDeriv τ ((f x + f y) / 2) ≤ tauDeriv τ (max (f a) (f b)) :=
    tauDeriv_monotoneOn hτ (mem_Ici.2 (by linarith))
      (mem_Ici.2 (le_max_of_le_left (nonneg_of_isGConvexOn hf a ha))) hmid
  have hd_lip := hf_lip.dist_le_mul x (hsub hx) y (hsub hy)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd_lip
  simp only [Real.dist_eq, Function.comp_apply]
  calc |τ (f x) - τ (f y)| ≤ |f x - f y| * tauDeriv τ ((f x + f y) / 2) := hcc
    _ ≤ |x - y| * tauDeriv τ (max (f a) (f b)) :=
        mul_le_mul hd_lip hdm (tauDeriv_nonneg hτ _ (mem_Ici.2 (by linarith)))
          (abs_nonneg (x - y))
    _ = tauDeriv τ (max (f a) (f b)) * |x - y| := mul_comm _ _

/-- Left-hand differentiability of $\tau \circ f$ on `leftTrim I`. -/
lemma hasLeftDerivAt_comp_tau_of_mem_leftTrim {τ f : ℝ → ℝ} {I : Set ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I) {t : ℝ} (ht : t ∈ leftTrim I) :
    HasLeftDerivAt (τ ∘ f) (leftDeriv (τ ∘ f) t) t := by
  obtain ⟨htI, a, haI, hat⟩ := mem_leftTrim_iff.1 ht
  have hsub : Icc a t ⊆ I := hI.ordConnected.out haI htI
  have hconv_Icc : ConvexOn ℝ (Icc a t) (τ ∘ f) :=
    (convexOn_comp_of_isClassS hτ hI (convexOn_of_isGConvexOn hI hf)
      (nonneg_of_isGConvexOn hf)).subset hsub (convex_Icc a t)
  have hlip := convex_comp_lipschitzOn_Icc hτ hI hf haI htI hat.le
  have ht_lt : t ∈ leftTrim (Icc a t) := mem_leftTrim_iff.2
    ⟨right_mem_Icc.2 hat.le, a, left_mem_Icc.2 hat.le, hat⟩
  exact (hasLeftDerivAt_of_convexOn_of_lipschitz (convex_Icc a t) hconv_Icc hlip ht_lt).1

/-! ### Second-order lower bound for $\tau \circ f$ (`lmm:secondDeriv`) -/

private lemma tauDeriv_lipschitz_Ici {τ : ℝ → ℝ} (hτ : IsClassS τ) {c : ℝ} (hc : 0 < c)
    {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) :
    |tauDeriv τ y - tauDeriv τ x| ≤ tauRightSecondDeriv τ c * |y - x| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm (tauDeriv τ y), abs_sub_comm y x]
    exact this hτ hc hy hx (le_of_not_ge hxy)
  have h1 := tauDeriv_le_linear_tauRightSecondDeriv hτ (hc.trans_le hx) (hc.le.trans hy)
  have h2 : tauRightSecondDeriv τ x ≤ tauRightSecondDeriv τ c :=
    tauRightSecondDeriv_antitoneOn hτ hc (hc.trans_le hx) hx
  have h3 : 0 ≤ tauDeriv τ y - tauDeriv τ x :=
    sub_nonneg.2 (tauDeriv_monotoneOn hτ (mem_Ici.2 (hc.le.trans hx))
      (mem_Ici.2 (hc.le.trans hy)) hxy)
  rw [abs_of_nonneg h3, abs_of_nonneg (sub_nonneg.2 hxy)]
  nlinarith [sub_nonneg.2 hxy]

private lemma hasDerivWithinAt_tauDeriv_comp_of_pos_deriv {τ f : ℝ → ℝ} {t f' : ℝ}
    (hτ : IsClassS τ) (hf_pos : 0 < f t) (hf_deriv : HasDerivAt f f' t) (hf'_pos : 0 < f') :
    HasLeftDerivAt (tauDeriv τ ∘ f) (tauLeftSecondDeriv τ (f t) * f') t ∧
      HasRightDerivAt (tauDeriv τ ∘ f) (tauRightSecondDeriv τ (f t) * f') t := by
  have hL_ev : ∀ᶠ s in 𝓝[<] t, f s ∈ Iio (f t) := by
    have hlim : Tendsto (slope f t) (𝓝[<] t) (𝓝 f') :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
        (hf_deriv.hasDerivWithinAt (s := Iio t))
    filter_upwards [hlim.eventually (Ioi_mem_nhds hf'_pos), self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field] at hs
    rw [mem_Iio]
    rcases div_pos_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [mem_Iio.1 hst]
  have hR_ev : ∀ᶠ s in 𝓝[>] t, f s ∈ Ioi (f t) := by
    have hlim : Tendsto (slope f t) (𝓝[>] t) (𝓝 f') :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
        (hf_deriv.hasDerivWithinAt (s := Ioi t))
    filter_upwards [hlim.eventually (Ioi_mem_nhds hf'_pos), self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field] at hs
    rw [mem_Ioi]
    rcases div_pos_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [mem_Ioi.1 hst]
  refine ⟨hasLeftDerivAt_iff.2 ?_, hasRightDerivAt_iff.2 ?_⟩
  · exact HasDerivAtFilter.comp (hasLeftDerivAt_iff.1 (hasLeftDerivAt_tauDeriv hτ hf_pos))
      (hf_deriv.hasDerivWithinAt (s := Iio t))
      ((tendsto_nhdsWithin_iff.2 ⟨hf_deriv.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, hL_ev⟩).prodMap (tendsto_pure_pure f t))
  · exact HasDerivAtFilter.comp (hasRightDerivAt_iff.1 (hasRightDerivAt_tauDeriv hτ hf_pos))
      (hf_deriv.hasDerivWithinAt (s := Ioi t))
      ((tendsto_nhdsWithin_iff.2 ⟨hf_deriv.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, hR_ev⟩).prodMap (tendsto_pure_pure f t))

private lemma hasDerivWithinAt_tauDeriv_comp_of_neg_deriv {τ f : ℝ → ℝ} {t f' : ℝ}
    (hτ : IsClassS τ) (hf_pos : 0 < f t) (hf_deriv : HasDerivAt f f' t) (hf'_neg : f' < 0) :
    HasLeftDerivAt (tauDeriv τ ∘ f) (tauRightSecondDeriv τ (f t) * f') t ∧
      HasRightDerivAt (tauDeriv τ ∘ f) (tauLeftSecondDeriv τ (f t) * f') t := by
  have hL_ev : ∀ᶠ s in 𝓝[<] t, f s ∈ Ioi (f t) := by
    have hlim : Tendsto (slope f t) (𝓝[<] t) (𝓝 f') :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
        (hf_deriv.hasDerivWithinAt (s := Iio t))
    filter_upwards [hlim.eventually (Iio_mem_nhds hf'_neg), self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field] at hs
    rw [mem_Ioi]
    rcases div_neg_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [mem_Iio.1 hst]
  have hR_ev : ∀ᶠ s in 𝓝[>] t, f s ∈ Iio (f t) := by
    have hlim : Tendsto (slope f t) (𝓝[>] t) (𝓝 f') :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
        (hf_deriv.hasDerivWithinAt (s := Ioi t))
    filter_upwards [hlim.eventually (Iio_mem_nhds hf'_neg), self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field] at hs
    rw [mem_Iio]
    rcases div_neg_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [mem_Ioi.1 hst]
  refine ⟨hasLeftDerivAt_iff.2 ?_, hasRightDerivAt_iff.2 ?_⟩
  · exact HasDerivAtFilter.comp (hasRightDerivAt_iff.1 (hasRightDerivAt_tauDeriv hτ hf_pos))
      (hf_deriv.hasDerivWithinAt (s := Iio t))
      ((tendsto_nhdsWithin_iff.2 ⟨hf_deriv.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, hL_ev⟩).prodMap (tendsto_pure_pure f t))
  · exact HasDerivAtFilter.comp (hasLeftDerivAt_iff.1 (hasLeftDerivAt_tauDeriv hτ hf_pos))
      (hf_deriv.hasDerivWithinAt (s := Ioi t))
      ((tendsto_nhdsWithin_iff.2 ⟨hf_deriv.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, hR_ev⟩).prodMap (tendsto_pure_pure f t))

private lemma hasDerivAt_tauDeriv_comp_of_zero_deriv {τ f : ℝ → ℝ} {t : ℝ}
    (hτ : IsClassS τ) (hf_pos : 0 < f t) (hf_deriv : HasDerivAt f 0 t) :
    HasDerivAt (tauDeriv τ ∘ f) 0 t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hf_half : ∀ᶠ s in 𝓝[≠] t, f t / 2 ≤ f s := by
    have htend : Tendsto f (𝓝[≠] t) (𝓝 (f t)) :=
      hf_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.eventually (le_mem_nhds (by linarith : f t / 2 < f t))
  have hbound : Tendsto (fun s ↦ tauRightSecondDeriv τ (f t / 2) * |slope f t s|)
      (𝓝[≠] t) (𝓝 (tauRightSecondDeriv τ (f t / 2) * |0|)) :=
    tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.1 hf_deriv).abs
  rw [abs_zero, mul_zero] at hbound
  refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound (Eventually.of_forall fun s ↦ norm_nonneg _) ?_)
  filter_upwards [hf_half, self_mem_nhdsWithin] with s hs _
  have hlip := tauDeriv_lipschitz_Ici hτ (half_pos hf_pos) (by linarith : f t / 2 ≤ f t) hs
  simp only [Real.norm_eq_abs, slope_def_field, Function.comp_apply, abs_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hlip (abs_nonneg (s - t))

/-- Lemma `lmm:secondDeriv`, general one-sided second-derivative form: for $\tau \in \mathcal{S}$,
$\mathcal{G}$-convex $f$ on $I$, and $t \in \mathring{I}$ where $\partial_+ f$ is differentiable
with derivative $f''$, both one-sided derivatives of $\partial_+(\tau \circ f)$ at $t$ exist and
are at least $\tau'^\oplus(f(t))$. -/
theorem tau_comp_secondDeriv_ge_of_hasDerivAt_rightDeriv {τ f : ℝ → ℝ} {I : Set ℝ} {t f'' : ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I) (ht : t ∈ interiorInterval I)
    (hf'' : HasDerivAt (rightDeriv f) f'' t) :
    (∃ dL, HasLeftDerivAt (rightDeriv (τ ∘ f)) dL t) ∧
      tauRightSecondDeriv τ (f t) ≤ leftDeriv (rightDeriv (τ ∘ f)) t ∧
      (∃ dR, HasRightDerivAt (rightDeriv (τ ∘ f)) dR t) ∧
      tauRightSecondDeriv τ (f t) ≤ rightDeriv (rightDeriv (τ ∘ f)) t := by
  have ht_int : t ∈ interior I := (interiorInterval_eq_interior hI).symm ▸ ht
  have hd_f : HasDerivAt f (rightDeriv f t) t :=
    (hasSecondTaylorAt_of_hasDerivAt_rightDeriv (convexOn_of_isGConvexOn hI hf) ht_int hf'').1
  obtain ⟨hf_pos, hf''_lb⟩ := pos_and_secondDeriv_ge_of_hasDerivAt_rightDeriv hI hf ht hf''
  have hlip1 : |rightDeriv f t| ≤ 1 :=
    (hasRightDerivAt_of_isGConvexOn hI hf (mem_interiorInterval_iff.1 ht).2).2
  have hev_eq : rightDeriv (τ ∘ f) =ᶠ[𝓝 t] fun s ↦ tauDeriv τ (f s) * rightDeriv f s := by
    filter_upwards [isOpen_interior.mem_nhds ht_int] with s hs
    have hs_int : s ∈ interiorInterval I := (interiorInterval_eq_interior hI).symm ▸ hs
    exact (hasRightDerivAt_comp_tau hτ hI hf (mem_interiorInterval_iff.1 hs_int).2).rightDeriv_eq
  set f' := rightDeriv f t
  have hprod :
      ∃ dL dR, HasLeftDerivAt (fun s ↦ tauDeriv τ (f s) * rightDeriv f s) dL t ∧
        HasRightDerivAt (fun s ↦ tauDeriv τ (f s) * rightDeriv f s) dR t ∧
        tauRightSecondDeriv τ (f t) * f' ^ 2 + tauDeriv τ (f t) * f'' ≤ dL ∧
        tauRightSecondDeriv τ (f t) * f' ^ 2 + tauDeriv τ (f t) * f'' ≤ dR := by
    have hsq : 0 ≤ f' ^ 2 := sq_nonneg f'
    have hRL : tauRightSecondDeriv τ (f t) ≤ tauLeftSecondDeriv τ (f t) :=
      tauRightSecondDeriv_le_tauLeftSecondDeriv hτ hf_pos
    rcases lt_trichotomy f' 0 with hf'_neg | hf'_zero | hf'_pos
    · obtain ⟨hL, hR⟩ := hasDerivWithinAt_tauDeriv_comp_of_neg_deriv hτ hf_pos hd_f hf'_neg
      refine ⟨tauRightSecondDeriv τ (f t) * f' * f' + tauDeriv τ (f t) * f'',
        tauLeftSecondDeriv τ (f t) * f' * f' + tauDeriv τ (f t) * f'',
        hasLeftDerivAt_iff.2 ((hasLeftDerivAt_iff.1 hL).mul hf''.hasDerivWithinAt),
        hasRightDerivAt_iff.2 ((hasRightDerivAt_iff.1 hR).mul hf''.hasDerivWithinAt), ?_, ?_⟩
      · exact le_of_eq (by ring)
      · have hle : tauRightSecondDeriv τ (f t) * f' ^ 2 ≤ tauLeftSecondDeriv τ (f t) * f' ^ 2 :=
          mul_le_mul_of_nonneg_right hRL hsq
        nlinarith [sq f']
    · have h0 := hasDerivAt_tauDeriv_comp_of_zero_deriv hτ hf_pos (hf'_zero ▸ hd_f)
      refine ⟨0 * f' + tauDeriv τ (f t) * f'', 0 * f' + tauDeriv τ (f t) * f'',
        hasLeftDerivAt_iff.2 (h0.hasDerivWithinAt.mul hf''.hasDerivWithinAt),
        hasRightDerivAt_iff.2 (h0.hasDerivWithinAt.mul hf''.hasDerivWithinAt), ?_, ?_⟩ <;>
        exact le_of_eq (by simp [f', hf'_zero])
    · obtain ⟨hL, hR⟩ := hasDerivWithinAt_tauDeriv_comp_of_pos_deriv hτ hf_pos hd_f hf'_pos
      refine ⟨tauLeftSecondDeriv τ (f t) * f' * f' + tauDeriv τ (f t) * f'',
        tauRightSecondDeriv τ (f t) * f' * f' + tauDeriv τ (f t) * f'',
        hasLeftDerivAt_iff.2 ((hasLeftDerivAt_iff.1 hL).mul hf''.hasDerivWithinAt),
        hasRightDerivAt_iff.2 ((hasRightDerivAt_iff.1 hR).mul hf''.hasDerivWithinAt), ?_, ?_⟩
      · have hle : tauRightSecondDeriv τ (f t) * f' ^ 2 ≤ tauLeftSecondDeriv τ (f t) * f' ^ 2 :=
          mul_le_mul_of_nonneg_right hRL hsq
        nlinarith [sq f']
      · exact le_of_eq (by ring)
  obtain ⟨dL, dR, hL, hR, hdL, hdR⟩ := hprod
  have hL' : HasLeftDerivAt (rightDeriv (τ ∘ f)) dL t :=
    hasLeftDerivAt_iff.2 ((hasLeftDerivAt_iff.1 hL).congr_of_eventuallyEq
      (hev_eq.filter_mono nhdsWithin_le_nhds) (hev_eq.self_of_nhds))
  have hR' : HasRightDerivAt (rightDeriv (τ ∘ f)) dR t :=
    hasRightDerivAt_iff.2 ((hasRightDerivAt_iff.1 hR).congr_of_eventuallyEq
      (hev_eq.filter_mono nhdsWithin_le_nhds) (hev_eq.self_of_nhds))
  have h_core : tauRightSecondDeriv τ (f t) ≤
      tauRightSecondDeriv τ (f t) * f' ^ 2 + tauDeriv τ (f t) * f'' := by
    have hD_nn : 0 ≤ tauDeriv τ (f t) := tauDeriv_nonneg hτ _ (mem_Ici.2 hf_pos.le)
    have hmul_tau : f t * tauRightSecondDeriv τ (f t) ≤ tauDeriv τ (f t) := by
      have h0 := tauDeriv_nonneg hτ 0 (mem_Ici.2 le_rfl)
      linarith [mul_tauRightSecondDeriv_le_tauDeriv hτ hf_pos.le]
    have h1f' : 0 ≤ 1 - f' ^ 2 := by nlinarith [(abs_le.1 hlip1).1, (abs_le.1 hlip1).2]
    have hmul1 : (1 - f' ^ 2) * (f t * tauRightSecondDeriv τ (f t)) ≤
        (1 - f' ^ 2) * tauDeriv τ (f t) := mul_le_mul_of_nonneg_left hmul_tau h1f'
    have hmul2 : tauDeriv τ (f t) * ((1 - f' ^ 2) / f t) ≤ tauDeriv τ (f t) * f'' :=
      mul_le_mul_of_nonneg_left hf''_lb hD_nn
    have hdiv : tauDeriv τ (f t) * ((1 - f' ^ 2) / f t) =
        ((1 - f' ^ 2) * tauDeriv τ (f t)) / f t := by ring
    rw [hdiv] at hmul2
    have hdiv_le : tauRightSecondDeriv τ (f t) * (1 - f' ^ 2) ≤ tauDeriv τ (f t) * f'' := by
      have := (div_le_div_of_nonneg_right hmul1 hf_pos.le).trans hmul2
      rwa [show (1 - f' ^ 2) * (f t * tauRightSecondDeriv τ (f t)) / f t =
        tauRightSecondDeriv τ (f t) * (1 - f' ^ 2) by field_simp [hf_pos.ne']] at this
    linarith
  exact ⟨⟨dL, hL'⟩, hL'.leftDeriv_eq ▸ h_core.trans hdL,
    ⟨dR, hR'⟩, hR'.rightDeriv_eq ▸ h_core.trans hdR⟩

/-- Lemma `lmm:secondDeriv` (i) for twice-differentiable $\mathcal{G}$-convex $f$:
$(\tau \circ f)'^\ominus(t) \ge \tau'^\oplus(f(t))$. -/
theorem tau_comp_leftDeriv_deriv_ge_of_twice_diff {τ f : ℝ → ℝ} {I : Set ℝ} {t f'' : ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I) (ht : t ∈ interiorInterval I)
    (hdiff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) (hf'' : HasDerivAt (deriv f) f'' t) :
    (∃ dL, HasLeftDerivAt (deriv (τ ∘ f)) dL t) ∧
      tauRightSecondDeriv τ (f t) ≤ leftDeriv (deriv (τ ∘ f)) t := by
  have ht_int : t ∈ interior I := (interiorInterval_eq_interior hI).symm ▸ ht
  have hf_pos : 0 < f t := (pos_and_secondDeriv_ge_of_twice_diff hI hf ht hdiff hf'').1
  have hev_rf : rightDeriv f =ᶠ[𝓝 t] deriv f :=
    hdiff.mono fun s hs ↦ (hasRightDerivAt_iff.2 hs.hasDerivAt.hasDerivWithinAt).rightDeriv_eq
  have hf''_rf : HasDerivAt (rightDeriv f) f'' t := hf''.congr_of_eventuallyEq hev_rf
  obtain ⟨⟨dL, hL⟩, hdL, -, -⟩ :=
    tau_comp_secondDeriv_ge_of_hasDerivAt_rightDeriv hτ hI hf ht hf''_rf
  have hf_cont : ContinuousAt f t := hdiff.self_of_nhds.continuousAt
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < f s := hf_cont.tendsto.eventually (Ioi_mem_nhds hf_pos)
  have hev_comp : rightDeriv (τ ∘ f) =ᶠ[𝓝 t] deriv (τ ∘ f) := by
    filter_upwards [hdiff, hev_pos, isOpen_interior.mem_nhds ht_int] with s hs hpos _
    have hdc : DifferentiableAt ℝ (τ ∘ f) s :=
      ((hasDerivAt_of_isClassS hτ hpos).comp s hs.hasDerivAt).differentiableAt
    exact (hasRightDerivAt_iff.2 hdc.hasDerivAt.hasDerivWithinAt).rightDeriv_eq
  have hL' : HasLeftDerivAt (deriv (τ ∘ f)) dL t :=
    hasLeftDerivAt_iff.2 ((hasLeftDerivAt_iff.1 hL).congr_of_eventuallyEq
      (hev_comp.symm.filter_mono nhdsWithin_le_nhds) hev_comp.self_of_nhds.symm)
  exact ⟨⟨dL, hL'⟩, by rwa [hL'.leftDeriv_eq, ← hL.leftDeriv_eq]⟩

/-- Lemma `lmm:secondDeriv` (ii) for twice-differentiable $\mathcal{G}$-convex $f$:
$(\tau \circ f)'^\oplus(t) \ge \tau'^\oplus(f(t))$. -/
theorem tau_comp_rightDeriv_deriv_ge_of_twice_diff {τ f : ℝ → ℝ} {I : Set ℝ} {t f'' : ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I) (ht : t ∈ interiorInterval I)
    (hdiff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) (hf'' : HasDerivAt (deriv f) f'' t) :
    (∃ dR, HasRightDerivAt (deriv (τ ∘ f)) dR t) ∧
      tauRightSecondDeriv τ (f t) ≤ rightDeriv (deriv (τ ∘ f)) t := by
  have ht_int : t ∈ interior I := (interiorInterval_eq_interior hI).symm ▸ ht
  have hf_pos : 0 < f t := (pos_and_secondDeriv_ge_of_twice_diff hI hf ht hdiff hf'').1
  have hev_rf : rightDeriv f =ᶠ[𝓝 t] deriv f :=
    hdiff.mono fun s hs ↦ (hasRightDerivAt_iff.2 hs.hasDerivAt.hasDerivWithinAt).rightDeriv_eq
  have hf''_rf : HasDerivAt (rightDeriv f) f'' t := hf''.congr_of_eventuallyEq hev_rf
  obtain ⟨-, -, ⟨dR, hR⟩, hdR⟩ :=
    tau_comp_secondDeriv_ge_of_hasDerivAt_rightDeriv hτ hI hf ht hf''_rf
  have hf_cont : ContinuousAt f t := hdiff.self_of_nhds.continuousAt
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < f s := hf_cont.tendsto.eventually (Ioi_mem_nhds hf_pos)
  have hev_comp : rightDeriv (τ ∘ f) =ᶠ[𝓝 t] deriv (τ ∘ f) := by
    filter_upwards [hdiff, hev_pos, isOpen_interior.mem_nhds ht_int] with s hs hpos _
    have hdc : DifferentiableAt ℝ (τ ∘ f) s :=
      ((hasDerivAt_of_isClassS hτ hpos).comp s hs.hasDerivAt).differentiableAt
    exact (hasRightDerivAt_iff.2 hdc.hasDerivAt.hasDerivWithinAt).rightDeriv_eq
  have hR' : HasRightDerivAt (deriv (τ ∘ f)) dR t :=
    hasRightDerivAt_iff.2 ((hasRightDerivAt_iff.1 hR).congr_of_eventuallyEq
      (hev_comp.symm.filter_mono nhdsWithin_le_nhds) hev_comp.self_of_nhds.symm)
  exact ⟨⟨dR, hR'⟩, by rwa [hR'.rightDeriv_eq, ← hR.rightDeriv_eq]⟩


end

end Papers.arxiv_2310_13668
