module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Rastegaev, "On the sufficient
   conditions for the S-shaped Buckley--Leverett function", arXiv:2303.16803,
   https://arxiv.org/abs/2303.16803. Original paper copyright (c) 2023 Nikita Rastegaev,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Analysis.ConservationLaw.BuckleyLeverett
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_16803.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Sufficient Conditions for the S-Shaped Buckley--Leverett Function

This module formalizes Section 2, the compatibility observation of Section 3, and Appendix B.1
of Nikita Rastegaev, "On the sufficient conditions for the S-shaped Buckley--Leverett function"
(`arXiv:2303.16803`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2303.16803»`:

- `Papers.«arxiv-2303.16803».IsConvexMobility.deriv_deriv_div_deriv_lt_deriv_div_of_antitone`:
  under `IsConvexMobility m` and `AntitoneOn (m'' / m') (Set.Ioo 0 1)`,
  $m''(x) / m'(x) < m'(x) / m(x)$ for every $x \in (0, 1)$.
- `Papers.«arxiv-2303.16803».IsConvexMobility.strictAntiOn_deriv_div_of_antitone`:
  under `IsConvexMobility m` and `AntitoneOn (m'' / m') (Set.Ioo 0 1)`,
  $m' / m$ is strictly antitone on $(0, 1)$.
- `Papers.«arxiv-2303.16803».IsMobilityClass.strictAntiOn_deriv_div`,
  `Papers.«arxiv-2303.16803».IsMobilityClass.hasC4Star`,
  `Papers.«arxiv-2303.16803».IsMobilityClass.strictAntiOn_deriv_deriv_div`:
  condition `(C4*)` and strict antitonicity of $m'' / m$ on $(0, 1)$ for `m ∈ ℳ`.
- `Papers.«arxiv-2303.16803».not_deriv_deriv_div_cube_pos_of_isMobilityClass`:
  for `m ∈ ℳ`, $(m'' / m^3)'(1/2) \le 0$.
- `Papers.«arxiv-2303.16803».existsUnique_inflection_signChange_of_antitone`,
  `Papers.«arxiv-2303.16803».strictConvexOn_fractionalFlow_Icc_of_signChange`,
  `Papers.«arxiv-2303.16803».strictConcaveOn_fractionalFlow_Icc_of_signChange`,
  `Papers.«arxiv-2303.16803».existsUnique_inflection_convexity_of_antitone`,
  `Papers.«arxiv-2303.16803».isSShaped_fractionalFlow_of_antitone`,
  `Papers.«arxiv-2303.16803».IsMobilityClass.existsUnique_inflection_signChange_fractionalFlow`,
  `Papers.«arxiv-2303.16803».IsMobilityClass.existsUnique_inflection_convexity_fractionalFlow`,
  `Papers.«arxiv-2303.16803».IsMobilityClass.isSShaped_fractionalFlow`:
  existence and uniqueness of the inflection point $s^* \in (0, 1)$ of `fractionalFlow mₐ m_b`
  without requiring $C^3$ smoothness, together with the `+` to `-` sign change of $f''$,
  strict convexity on $[0, s^*]$, and strict concavity on $[s^*, 1]$.
- `Papers.«arxiv-2303.16803».isSShaped_of_isSShapedFlow`,
  `Papers.«arxiv-2303.16803».existsUnique_isSShapedFlow_fractionalFlow_of_antitone`,
  `Papers.«arxiv-2303.16803».IsMobilityClass.existsUnique_isSShapedFlow_fractionalFlow`:
  bridge theorems connecting `IsSShaped` and `fractionalFlow` to the canonical carrier
  `ConservationLaw.IsSShapedFlow`.
- `Papers.«arxiv-2303.16803».isConvexMobility_const_mul_rpow`,
  `Papers.«arxiv-2303.16803».isMobilityClass_const_mul_rpow`,
  `Papers.«arxiv-2303.16803».isSShaped_fractionalFlow_rpow`:
  power-law (modified Brooks--Corey) mobilities $A s^a$ ($A > 0$, $a > 1$) lie in `ℳ` and
  produce an S-shaped fractional flow function.
- `Papers.«arxiv-2303.16803».hasC4Star_mul_of_nonneg_secondDeriv`,
  `Papers.«arxiv-2303.16803».exists_witness_hasC4Star_mul`,
  `Papers.«arxiv-2303.16803».IsMobilityClass.mul`,
  `Papers.«arxiv-2303.16803».IsMobilityClass.const_mul`:
  closure of `(C4*)` (under $C^2$ regularity and $m_i'' \ge 0$ on $(0, 1)$, with non-vacuity
  witness) and of `ℳ` under multiplication and positive scalar multiplication.

## Source correspondence

- `main.tex`:
  - Section 2, `\label{lemma_on_C4}`:
    `Papers.«arxiv-2303.16803».IsConvexMobility.strictAntiOn_deriv_div_of_antitone`,
    `Papers.«arxiv-2303.16803».IsMobilityClass.strictAntiOn_deriv_div`,
    `Papers.«arxiv-2303.16803».IsMobilityClass.hasC4Star`,
    `Papers.«arxiv-2303.16803».IsMobilityClass.strictAntiOn_deriv_deriv_div`.
  - Section 2, `\label{main_theorem}`:
    `Papers.«arxiv-2303.16803».existsUnique_inflection_signChange_of_antitone`,
    `Papers.«arxiv-2303.16803».isSShaped_fractionalFlow_of_antitone`,
    `Papers.«arxiv-2303.16803».IsMobilityClass.existsUnique_inflection_signChange_fractionalFlow`,
    `Papers.«arxiv-2303.16803».IsMobilityClass.isSShaped_fractionalFlow`,
    `Papers.«arxiv-2303.16803».isSShaped_of_isSShapedFlow`,
    `Papers.«arxiv-2303.16803».existsUnique_isSShapedFlow_fractionalFlow_of_antitone`,
    `Papers.«arxiv-2303.16803».IsMobilityClass.existsUnique_isSShapedFlow_fractionalFlow`.
  - Section 2, `\label{rem:Corey}` and Appendix B.1:
    `Papers.«arxiv-2303.16803».isConvexMobility_const_mul_rpow`,
    `Papers.«arxiv-2303.16803».isMobilityClass_const_mul_rpow`,
    `Papers.«arxiv-2303.16803».isSShaped_fractionalFlow_rpow`.
  - Section 2, `\label{thm_closed}` and Corollary 1:
    `Papers.«arxiv-2303.16803».hasC4Star_mul_of_nonneg_secondDeriv`,
    `Papers.«arxiv-2303.16803».exists_witness_hasC4Star_mul`,
    `Papers.«arxiv-2303.16803».IsMobilityClass.mul`,
    `Papers.«arxiv-2303.16803».IsMobilityClass.const_mul`.
  - Section 3 (compatibility observation before Appendix A):
    `Papers.«arxiv-2303.16803».not_deriv_deriv_div_cube_pos_of_isMobilityClass`.
-/

public section

namespace Papers.arxiv_2303_16803

noncomputable section

open Set
open scoped Topology

/-! ### Auxiliary monotonicity and calculus lemmas -/

section Helpers

private lemma one_sub_mem_Ioo' {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 - s ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩

private lemma hasDerivAt_one_sub' (s : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) s :=
  ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)

private lemma strictAntiOn_comp_one_sub {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ioo 0 1)) :
    StrictMonoOn (fun s ↦ f (1 - s)) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  exact hf (one_sub_mem_Ioo' hy) (one_sub_mem_Ioo' hx) (sub_lt_sub_left hxy 1)

private lemma strictMonoOn_comp_one_sub {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioo 0 1)) :
    StrictAntiOn (fun s ↦ f (1 - s)) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  exact hf (one_sub_mem_Ioo' hy) (one_sub_mem_Ioo' hx) (sub_lt_sub_left hxy 1)

private lemma strictAntiOn_pos_mul {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictAntiOn f s) (hg : StrictAntiOn g s)
    (hf_pos : ∀ x ∈ s, 0 < f x) (hg_pos : ∀ x ∈ s, 0 < g x) :
    StrictAntiOn (fun x ↦ f x * g x) s := by
  intro x hx y hy hxy
  exact mul_lt_mul (hf hx hy hxy) (hg hx hy hxy).le (hg_pos y hy) (hf_pos x hx).le

private lemma strictAntiOn_antitone_pos_mul {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : AntitoneOn f s) (hg : StrictAntiOn g s)
    (hf_pos : ∀ x ∈ s, 0 < f x) (hg_pos : ∀ x ∈ s, 0 < g x) :
    StrictAntiOn (fun x ↦ f x * g x) s := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hf hx hy hxy.le) (hg hx hy hxy)
    (hg_pos y hy).le (hf_pos x hx)

private lemma antitone_deriv_nonpos_of_Ioo {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hf : AntitoneOn f (Set.Ioo 0 1)) (hdiff : DifferentiableAt ℝ f x) :
    deriv f x ≤ 0 := by
  have hslope : Filter.Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      hdiff.hasDerivAt.hasDerivWithinAt
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hx.2, self_mem_nhdsWithin] with t ht (hxt : x < t)
  have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxt, ht.2⟩
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hx htIoo hxt.le))
    (sub_pos.mpr hxt).le

/-- Lagrange mean value bound on `[0, x]` for a convex mobility: `m x < x * deriv m x`. -/
private lemma lt_mul_deriv_of_mem_Ioo {m : ℝ → ℝ} (hm : IsConvexMobility m)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : m x < x * deriv m x := by
  have hcont : ContinuousOn m (Set.Icc 0 x) :=
    hm.continuousOn_Icc.mono (Icc_subset_Icc_right hx.2.le)
  have hderiv : ∀ c ∈ Set.Ioo (0 : ℝ) x, HasDerivAt m (deriv m c) c := fun c hc ↦
    hm.hasDerivAt_of_mem_Ioo ⟨hc.1, hc.2.trans hx.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope m (deriv m) hx.1 hcont hderiv
  rw [hm.zero_eq, sub_zero, sub_zero, eq_div_iff hx.1.ne'] at hslope
  have hc_lt : deriv m c < deriv m x :=
    hm.strictMonoOn_deriv_Ioo ⟨hc.1, hc.2.trans hx.2⟩ hx hc.2
  calc m x = deriv m c * x := hslope.symm
    _ < deriv m x * x := mul_lt_mul_of_pos_right hc_lt hx.1
    _ = x * deriv m x := mul_comm _ _

private lemma inv_lt_deriv_div_of_mem_Ioo {m : ℝ → ℝ} (hm : IsConvexMobility m)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 / x < deriv m x / m x := by
  have hmx : 0 < m x := hm.pos_of_mem_Ioo hx
  rw [div_lt_div_iff₀ hx.1 hmx, one_mul]
  exact (lt_mul_deriv_of_mem_Ioo hm hx).trans_eq (mul_comm _ _)

end Helpers

/-! ### Lemma 1 (`(C4*)`) and compatibility with Section 3 -/

section Lemma1

/-- Under `IsConvexMobility m` and `AntitoneOn (m'' / m') (Set.Ioo 0 1)`, the strict
inequality `m'' x / m' x < m' x / m x` holds at every `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem IsConvexMobility.deriv_deriv_div_deriv_lt_deriv_div_of_antitone {m : ℝ → ℝ}
    (hm : IsConvexMobility m)
    (hc4 : AntitoneOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv m) x / deriv m x < deriv m x / m x := by
  by_contra! hle
  set c : ℝ := deriv (deriv m) x / deriv m x
  have hc_pos : 0 < c :=
    div_pos (hm.deriv_deriv_pos_of_mem_Ioo hx) (hm.deriv_pos_of_mem_Ioo hx)
  let g : ℝ → ℝ := fun t ↦ derivWithin m (Set.Icc 0 1) t - c * m t
  have hg_cont : ContinuousOn g (Set.Icc 0 x) :=
    (hm.continuousOn_derivWithin_Icc.sub (continuousOn_const.mul hm.continuousOn_Icc)).mono
      (Icc_subset_Icc_right hx.2.le)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) x,
      HasDerivAt g (deriv (deriv m) t - c * deriv m t) t := by
    intro t ht
    have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    have hev : derivWithin m (Set.Icc 0 1) =ᶠ[𝓝 t] deriv m := by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hd1 : HasDerivAt (derivWithin m (Set.Icc 0 1)) (deriv (deriv m) t) t :=
      (hm.hasDerivAt_deriv_of_mem_Ioo htIoo).congr_of_eventuallyEq hev
    exact hd1.fun_sub ((hm.hasDerivAt_of_mem_Ioo htIoo).const_mul c)
  have hg_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) x, 0 ≤ deriv g t := by
    intro t ht
    have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    rw [(hg_deriv t ht).deriv]
    have hdt : 0 < deriv m t := hm.deriv_pos_of_mem_Ioo htIoo
    have hanti : c ≤ deriv (deriv m) t / deriv m t := hc4 htIoo hx ht.2.le
    rw [le_div_iff₀ hdt] at hanti
    linarith
  have hg_mono : MonotoneOn g (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hg_cont
      (fun t ht ↦
        (hg_deriv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      (by simpa [interior_Icc] using hg_nonneg)
  have hg0 : g 0 = 0 := by simp [g, hm.derivWithin_Icc_zero, hm.zero_eq]
  have hgx : g x ≤ 0 := by
    have hmx : 0 < m x := hm.pos_of_mem_Ioo hx
    have hle' : deriv m x ≤ c * m x := (div_le_iff₀ hmx).mp hle
    simpa [g, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] using sub_nonpos.mpr hle'
  let t : ℝ := min x (1 / (2 * c))
  have ht_pos : 0 < t := lt_min hx.1 (by positivity)
  have ht_le : t ≤ x := min_le_left _ _
  have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_le.trans_lt hx.2⟩
  have hgt_zero : g t = 0 := by
    have h1 : g 0 ≤ g t :=
      hg_mono (left_mem_Icc.2 hx.1.le) ⟨ht_pos.le, ht_le⟩ ht_pos.le
    have h2 : g t ≤ g x :=
      hg_mono ⟨ht_pos.le, ht_le⟩ (right_mem_Icc.2 hx.1.le) ht_le
    linarith
  have hmt_eq : deriv m t = c * m t := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds htIoo.1 htIoo.2)]
    exact sub_eq_zero.mp hgt_zero
  have hlt := lt_mul_deriv_of_mem_Ioo hm htIoo
  rw [hmt_eq] at hlt
  have hmt_pos : 0 < m t := hm.pos_of_mem_Ioo htIoo
  have hct : t * (c * m t) ≤ (1 / (2 * c)) * (c * m t) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_pos hc_pos hmt_pos).le
  have hhalf : (1 / (2 * c)) * (c * m t) = m t / 2 := by field_simp
  linarith

/-- Under `IsConvexMobility m` and `AntitoneOn (m'' / m') (Set.Ioo 0 1)`, the logarithmic
derivative `deriv m / m` is strictly antitone on `Set.Ioo (0 : ℝ) 1`. -/
theorem IsConvexMobility.strictAntiOn_deriv_div_of_antitone {m : ℝ → ℝ}
    (hm : IsConvexMobility m)
    (hc4 : AntitoneOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1)) :
    StrictAntiOn (fun s ↦ deriv m s / m s) (Set.Ioo 0 1) := by
  have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ deriv m s / m s)
      ((deriv (deriv m) x * m x - deriv m x * deriv m x) / m x ^ 2) x := fun x hx ↦
    ((hm.hasDerivAt_deriv_of_mem_Ioo hx).fun_div (hm.hasDerivAt_of_mem_Ioo hx)
      (hm.pos_of_mem_Ioo hx).ne').congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · exact hm.continuousOn_deriv_Ioo.div (hm.continuousOn_Icc.mono Ioo_subset_Icc_self)
      fun x hx ↦ (hm.pos_of_mem_Ioo hx).ne'
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hdiff x hx).deriv]
    have hmx : 0 < m x := hm.pos_of_mem_Ioo hx
    have hdx : 0 < deriv m x := hm.deriv_pos_of_mem_Ioo hx
    have hlt := hm.deriv_deriv_div_deriv_lt_deriv_div_of_antitone hc4 hx
    rw [div_lt_div_iff₀ hdx hmx] at hlt
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sq_pos_of_pos hmx)

/-- Under `IsConvexMobility m` and `AntitoneOn (m'' / m') (Set.Ioo 0 1)`, the ratio
`m'' / m` is strictly antitone on `Set.Ioo (0 : ℝ) 1`. -/
theorem IsConvexMobility.strictAntiOn_deriv_deriv_div_of_antitone {m : ℝ → ℝ}
    (hm : IsConvexMobility m)
    (hc4 : AntitoneOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1)) :
    StrictAntiOn (fun s ↦ deriv (deriv m) s / m s) (Set.Ioo 0 1) := by
  have hprod : StrictAntiOn (fun s ↦ (deriv (deriv m) s / deriv m s) * (deriv m s / m s))
      (Set.Ioo 0 1) :=
    strictAntiOn_antitone_pos_mul hc4 (hm.strictAntiOn_deriv_div_of_antitone hc4)
      (fun x hx ↦ div_pos (hm.deriv_deriv_pos_of_mem_Ioo hx) (hm.deriv_pos_of_mem_Ioo hx))
      (fun x hx ↦ div_pos (hm.deriv_pos_of_mem_Ioo hx) (hm.pos_of_mem_Ioo hx))
  refine hprod.congr ?_
  intro x hx
  have hdx : deriv m x ≠ 0 := (hm.deriv_pos_of_mem_Ioo hx).ne'
  field_simp

/-- For `m ∈ ℳ`, `deriv m / m` is strictly antitone on `Set.Ioo (0 : ℝ) 1`. -/
theorem IsMobilityClass.strictAntiOn_deriv_div {m : ℝ → ℝ} (hm : IsMobilityClass m) :
    StrictAntiOn (fun s ↦ deriv m s / m s) (Set.Ioo 0 1) :=
  hm.isConvexMobility.strictAntiOn_deriv_div_of_antitone
    hm.strictAntiOn_deriv_deriv_div_deriv.antitoneOn

/-- Every mobility function `m` satisfying `IsMobilityClass m` satisfies `HasC4Star m`. -/
theorem IsMobilityClass.hasC4Star {m : ℝ → ℝ} (hm : IsMobilityClass m) : HasC4Star m :=
  (hasC4Star_iff m).2 ⟨hm.strictAntiOn_deriv_div, hm.strictAntiOn_deriv_deriv_div_deriv⟩

/-- For `m ∈ ℳ`, the ratio `deriv (deriv m) / m` is strictly antitone on `Set.Ioo (0 : ℝ) 1`. -/
theorem IsMobilityClass.strictAntiOn_deriv_deriv_div {m : ℝ → ℝ} (hm : IsMobilityClass m) :
    StrictAntiOn (fun s ↦ deriv (deriv m) s / m s) (Set.Ioo 0 1) :=
  hm.isConvexMobility.strictAntiOn_deriv_deriv_div_of_antitone
    hm.strictAntiOn_deriv_deriv_div_deriv.antitoneOn

/-- If `IsMobilityClass m`, then `deriv (fun s ↦ deriv (deriv m) s / m s ^ 3) (1 / 2) ≤ 0`. -/
theorem not_deriv_deriv_div_cube_pos_of_isMobilityClass {m : ℝ → ℝ}
    (hm : IsMobilityClass m) :
    deriv (fun s ↦ deriv (deriv m) s / m s ^ 3) (1 / 2) ≤ 0 := by
  by_cases hdiff : DifferentiableAt ℝ (fun s ↦ deriv (deriv m) s / m s ^ 3) (1 / 2)
  · have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hinv_anti : StrictAntiOn (fun s ↦ 1 / m s ^ 2) (Set.Ioo 0 1) := by
      intro x hx y hy hxy
      have hmx : 0 < m x := hm.isConvexMobility.pos_of_mem_Ioo hx
      have hlt : m x < m y :=
        hm.isConvexMobility.strictMonoOn_Icc (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
      have hsq : m x ^ 2 < m y ^ 2 := by nlinarith
      exact one_div_lt_one_div_of_lt (sq_pos_of_pos hmx) hsq
    have hprod_anti : StrictAntiOn (fun s ↦ (deriv (deriv m) s / m s) * (1 / m s ^ 2))
        (Set.Ioo 0 1) :=
      strictAntiOn_pos_mul hm.strictAntiOn_deriv_deriv_div hinv_anti
        (fun x hx ↦ div_pos (hm.isConvexMobility.deriv_deriv_pos_of_mem_Ioo hx)
          (hm.isConvexMobility.pos_of_mem_Ioo hx))
        (fun x hx ↦ one_div_pos.mpr (sq_pos_of_pos (hm.isConvexMobility.pos_of_mem_Ioo hx)))
    have hcube_anti : AntitoneOn (fun s ↦ deriv (deriv m) s / m s ^ 3) (Set.Ioo 0 1) := by
      refine (hprod_anti.congr fun x _ ↦ ?_).antitoneOn
      ring
    exact antitone_deriv_nonpos_of_Ioo hs hcube_anti hdiff
  · rw [deriv_zero_of_not_differentiableAt hdiff]

end Lemma1

/-! ### Theorem 1 (`\label{main_theorem}`): Unique inflection point without `C³` smoothness -/

section MainTheorem

private lemma continuousOn_fractionalFlow_Icc {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b) :
    ContinuousOn (fractionalFlow mₐ m_b) (Set.Icc 0 1) := by
  have hsub : ContinuousOn (fun s : ℝ ↦ 1 - s) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmap : MapsTo (fun s : ℝ ↦ 1 - s) (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs ↦
    ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
  have hsum : ContinuousOn (sumMob mₐ m_b) (Set.Icc 0 1) := by
    refine (hmₐ.continuousOn_Icc.add (hm_b.continuousOn_Icc.comp hsub hmap)).congr ?_
    intro s _
    dsimp only [Pi.add_apply, Function.comp_apply]
    exact sumMob_def mₐ m_b s
  refine (hmₐ.continuousOn_Icc.div hsum ?_).congr ?_
  · intro s hs
    exact (sumMob_pos_of_mem_Icc hmₐ hm_b hs).ne'
  · intro s _
    dsimp only [Pi.div_apply]
    rw [fractionalFlow_def, sumMob_def]

private lemma existsUnique_signChange_sumMob_deriv {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b) :
    ∃ s₁ ∈ Set.Ioo (0 : ℝ) 1,
      deriv (sumMob mₐ m_b) s₁ = 0 ∧
      (∀ s ∈ Set.Ioo 0 s₁, deriv (sumMob mₐ m_b) s < 0) ∧
      (∀ s ∈ Set.Ioo s₁ 1, 0 < deriv (sumMob mₐ m_b) s) := by
  let g : ℝ → ℝ := fun s ↦ derivWithin mₐ (Set.Icc 0 1) s - derivWithin m_b (Set.Icc 0 1) (1 - s)
  have hsub : ContinuousOn (fun s : ℝ ↦ 1 - s) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmap : MapsTo (fun s : ℝ ↦ 1 - s) (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs ↦
    ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    hmₐ.continuousOn_derivWithin_Icc.sub (hm_b.continuousOn_derivWithin_Icc.comp hsub hmap)
  have hg0 : g 0 < 0 := by
    have h1 := hm_b.derivWithin_Icc_pos_of_mem_Ioc (right_mem_Ioc.2 zero_lt_one)
    simpa [g, hmₐ.derivWithin_Icc_zero] using h1
  have hg1 : 0 < g 1 := by
    have h1 := hmₐ.derivWithin_Icc_pos_of_mem_Ioc (right_mem_Ioc.2 zero_lt_one)
    simpa [g, hm_b.derivWithin_Icc_zero] using h1
  have hivt := intermediate_value_Ioo (zero_le_one' ℝ) hg_cont
  obtain ⟨s₁, hs₁, hgs₁⟩ := hivt ⟨hg0, hg1⟩
  have hg_mono : StrictMonoOn g (Set.Icc 0 1) := by
    intro x hx y hy hxy
    exact sub_lt_sub (hmₐ.strictMonoOn_derivWithin_Icc hx hy hxy)
      (hm_b.strictMonoOn_derivWithin_Icc (hmap hy) (hmap hx) (sub_lt_sub_left hxy 1))
  have hg_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv (sumMob mₐ m_b) s = g s := by
    intro s hs
    have hs' := one_sub_mem_Ioo' hs
    rw [deriv_sumMob hmₐ hm_b hs]
    dsimp [g]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hs'.1 hs'.2)]
  refine ⟨s₁, hs₁, ?_, ?_, ?_⟩
  · rw [hg_eq s₁ hs₁, hgs₁]
  · intro s hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs₁.2⟩
    rw [hg_eq s hsIoo, ← hgs₁]
    exact hg_mono (Ioo_subset_Icc_self hsIoo) (Ioo_subset_Icc_self hs₁) hs.2
  · intro s hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₁.1.trans hs.1, hs.2⟩
    rw [hg_eq s hsIoo, ← hgs₁]
    exact hg_mono (Ioo_subset_Icc_self hs₁) (Ioo_subset_Icc_self hsIoo) hs.1

private lemma exists_mem_Ioo_half_lt_deriv_deriv_div {m : ℝ → ℝ}
    (hm : IsConvexMobility m)
    (hc4 : AntitoneOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1))
    {C : ℝ} (hC : 0 < C) :
    ∃ x ∈ Set.Ioo (0 : ℝ) (1 / 2), C < deriv (deriv m) x / m x := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hca : 0 < deriv (deriv m) (1 / 2) / deriv m (1 / 2) :=
    div_pos (hm.deriv_deriv_pos_of_mem_Ioo hhalf) (hm.deriv_pos_of_mem_Ioo hhalf)
  let r : ℝ := (deriv (deriv m) (1 / 2) / deriv m (1 / 2)) / C
  let x : ℝ := min (1 / 4) (r / 2)
  have hx_pos : 0 < x := lt_min (by norm_num) (by positivity)
  have hx_half : x < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx_half.trans (by norm_num)⟩
  have hx_r : x < r := (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  rw [lt_div_iff₀ hC] at hx_r
  have hm_x := inv_lt_deriv_div_of_mem_Ioo hm hxIoo
  have hc4_x : deriv (deriv m) (1 / 2) / deriv m (1 / 2) ≤ deriv (deriv m) x / deriv m x :=
    hc4 hxIoo hhalf hx_half.le
  refine ⟨x, ⟨hx_pos, hx_half⟩, ?_⟩
  calc C < (deriv (deriv m) (1 / 2) / deriv m (1 / 2)) * (1 / x) := by
        rw [mul_one_div, lt_div_iff₀ hx_pos, mul_comm]; exact hx_r
    _ < (deriv (deriv m) x / deriv m x) * (deriv m x / m x) :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hc4_x hm_x (by positivity) (hca.trans_le hc4_x)
    _ = deriv (deriv m) x / m x := by
        have hdx : deriv m x ≠ 0 := (hm.deriv_pos_of_mem_Ioo hxIoo).ne'
        field_simp

private lemma existsUnique_signChange_fluxNumer_deriv {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    (hcₐ : AntitoneOn (fun s ↦ deriv (deriv mₐ) s / deriv mₐ s) (Set.Ioo 0 1))
    (hc_b : AntitoneOn (fun s ↦ deriv (deriv m_b) s / deriv m_b s) (Set.Ioo 0 1)) :
    ∃ s₂ ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fluxNumer mₐ m_b) s₂ = 0 ∧
      (∀ s ∈ Set.Ioo 0 s₂, 0 < deriv (fluxNumer mₐ m_b) s) ∧
      (∀ s ∈ Set.Ioo s₂ 1, deriv (fluxNumer mₐ m_b) s < 0) := by
  let q : ℝ → ℝ := fun s ↦
    deriv (deriv mₐ) s / mₐ s - deriv (deriv m_b) (1 - s) / m_b (1 - s)
  have hsub : ContinuousOn (fun s : ℝ ↦ 1 - s) (Set.Ioo 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmap : MapsTo (fun s : ℝ ↦ 1 - s) (Set.Ioo 0 1) (Set.Ioo 0 1) :=
    fun s hs ↦ one_sub_mem_Ioo' hs
  have hq_cont : ContinuousOn q (Set.Ioo 0 1) :=
    (hmₐ.continuousOn_deriv_deriv_Ioo.div (hmₐ.continuousOn_Icc.mono Ioo_subset_Icc_self)
      fun s hs ↦ (hmₐ.pos_of_mem_Ioo hs).ne').sub
      ((hm_b.continuousOn_deriv_deriv_Ioo.comp hsub hmap).div
        ((hm_b.continuousOn_Icc.mono Ioo_subset_Icc_self).comp hsub hmap)
        fun s hs ↦ (hm_b.pos_of_mem_Ioo (one_sub_mem_Ioo' hs)).ne')
  have hq_anti : StrictAntiOn q (Set.Ioo 0 1) := fun x hx y hy hxy ↦
    sub_lt_sub (hmₐ.strictAntiOn_deriv_deriv_div_of_antitone hcₐ hx hy hxy)
      (strictAntiOn_comp_one_sub (hm_b.strictAntiOn_deriv_deriv_div_of_antitone hc_b) hx hy hxy)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hda : 0 < deriv (deriv mₐ) (1 / 2) / mₐ (1 / 2) :=
    div_pos (hmₐ.deriv_deriv_pos_of_mem_Ioo hhalf) (hmₐ.pos_of_mem_Ioo hhalf)
  have hdb : 0 < deriv (deriv m_b) (1 / 2) / m_b (1 / 2) :=
    div_pos (hm_b.deriv_deriv_pos_of_mem_Ioo hhalf) (hm_b.pos_of_mem_Ioo hhalf)
  obtain ⟨x₁, hx₁, hx₁_gt⟩ := exists_mem_Ioo_half_lt_deriv_deriv_div hmₐ hcₐ hdb
  obtain ⟨x₂, hx₂, hx₂_gt⟩ := exists_mem_Ioo_half_lt_deriv_deriv_div hm_b hc_b hda
  have hx₁_Ioo : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₁.1, hx₁.2.trans (by norm_num)⟩
  have hx₂_Ioo : x₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₂.1, hx₂.2.trans (by norm_num)⟩
  have h1x₂_Ioo : 1 - x₂ ∈ Set.Ioo (0 : ℝ) 1 := one_sub_mem_Ioo' hx₂_Ioo
  have hqx₁_pos : 0 < q x₁ := by
    have hle := (hm_b.strictAntiOn_deriv_deriv_div_of_antitone hc_b).antitoneOn hhalf
      (one_sub_mem_Ioo' hx₁_Ioo) (by linarith [hx₁.2])
    dsimp [q]; linarith
  have hq1x₂_neg : q (1 - x₂) < 0 := by
    have hle := (hmₐ.strictAntiOn_deriv_deriv_div_of_antitone hcₐ).antitoneOn hhalf
      h1x₂_Ioo (by linarith [hx₂.2])
    dsimp [q]; rw [sub_sub_cancel]; linarith
  have hx₁_lt : x₁ < 1 - x₂ := by linarith [hx₁.2, hx₂.2]
  have hIcc_sub : Set.Icc x₁ (1 - x₂) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨hx₁.1.trans_le ht.1, ht.2.trans_lt h1x₂_Ioo.2⟩
  obtain ⟨s₂, hs₂_sub, hqs₂⟩ :=
    intermediate_value_Ioo' hx₁_lt.le (hq_cont.mono hIcc_sub) ⟨hq1x₂_neg, hqx₁_pos⟩
  have hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₁.1.trans hs₂_sub.1, hs₂_sub.2.trans h1x₂_Ioo.2⟩
  have hsign_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fluxNumer mₐ m_b) s = (mₐ s * m_b (1 - s)) * q s := by
    intro s hs
    have hma : mₐ s ≠ 0 := (hmₐ.pos_of_mem_Ioo hs).ne'
    have hmb : m_b (1 - s) ≠ 0 := (hm_b.pos_of_mem_Ioo (one_sub_mem_Ioo' hs)).ne'
    rw [deriv_fluxNumer hmₐ hm_b hs]; dsimp [q]; field_simp
  refine ⟨s₂, hs₂, ?_, ?_, ?_⟩
  · rw [hsign_eq s₂ hs₂, hqs₂, mul_zero]
  · intro s hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs₂.2⟩
    rw [hsign_eq s hsIoo]
    exact mul_pos
      (mul_pos (hmₐ.pos_of_mem_Ioo hsIoo) (hm_b.pos_of_mem_Ioo (one_sub_mem_Ioo' hsIoo)))
      (by rw [← hqs₂]; exact hq_anti hsIoo hs₂ hs.2)
  · intro s hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₂.1.trans hs.1, hs.2⟩
    rw [hsign_eq s hsIoo]
    exact mul_neg_of_pos_of_neg
      (mul_pos (hmₐ.pos_of_mem_Ioo hsIoo) (hm_b.pos_of_mem_Ioo (one_sub_mem_Ioo' hsIoo)))
      (by rw [← hqs₂]; exact hq_anti hs₂ hsIoo hs.1)

private def uFactor (mₐ m_b : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (fluxNumer mₐ m_b) s / (deriv mₐ s * deriv m_b (1 - s))

private def wFactor (mₐ m_b : ℝ → ℝ) (s : ℝ) : ℝ :=
  (deriv mₐ s * deriv m_b (1 - s)) / (deriv (sumMob mₐ m_b) s * sumMob mₐ m_b s)

private lemma strictMonoOn_div_deriv_of_antitone {m : ℝ → ℝ} (hm : IsConvexMobility m)
    (hc4 : AntitoneOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1)) :
    StrictMonoOn (fun t ↦ m t / deriv m t) (Set.Ioo 0 1) := by
  have hdiv := hm.strictAntiOn_deriv_div_of_antitone hc4
  intro x hx y hy hxy
  have hlt := (inv_lt_inv₀ (div_pos (hm.deriv_pos_of_mem_Ioo hx) (hm.pos_of_mem_Ioo hx))
    (div_pos (hm.deriv_pos_of_mem_Ioo hy) (hm.pos_of_mem_Ioo hy))).mpr (hdiv hx hy hxy)
  simpa [inv_div] using hlt

private lemma strictAntiOn_uFactor {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    (hcₐ : AntitoneOn (fun s ↦ deriv (deriv mₐ) s / deriv mₐ s) (Set.Ioo 0 1))
    (hc_b : AntitoneOn (fun s ↦ deriv (deriv m_b) s / deriv m_b s) (Set.Ioo 0 1)) :
    StrictAntiOn (uFactor mₐ m_b) (Set.Ioo 0 1) := by
  have h1 : StrictAntiOn
      (fun s ↦ (deriv (deriv mₐ) s / deriv mₐ s) * (m_b (1 - s) / deriv m_b (1 - s)))
      (Set.Ioo 0 1) :=
    strictAntiOn_antitone_pos_mul hcₐ
      (strictMonoOn_comp_one_sub (strictMonoOn_div_deriv_of_antitone hm_b hc_b))
      (fun s hs ↦ div_pos (hmₐ.deriv_deriv_pos_of_mem_Ioo hs) (hmₐ.deriv_pos_of_mem_Ioo hs))
      (fun s hs ↦ div_pos (hm_b.pos_of_mem_Ioo (one_sub_mem_Ioo' hs))
        (hm_b.deriv_pos_of_mem_Ioo (one_sub_mem_Ioo' hs)))
  have h2 : StrictMonoOn
      (fun s ↦ (deriv (deriv m_b) (1 - s) / deriv m_b (1 - s)) * (mₐ s / deriv mₐ s))
      (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (hc_b (one_sub_mem_Ioo' hy) (one_sub_mem_Ioo' hx) (sub_lt_sub_left hxy 1).le)
      (strictMonoOn_div_deriv_of_antitone hmₐ hcₐ hx hy hxy)
      (div_pos (hmₐ.pos_of_mem_Ioo hx) (hmₐ.deriv_pos_of_mem_Ioo hx)).le
      (div_pos (hm_b.deriv_deriv_pos_of_mem_Ioo (one_sub_mem_Ioo' hy))
        (hm_b.deriv_pos_of_mem_Ioo (one_sub_mem_Ioo' hy)))
  have hsub : StrictAntiOn
      (fun s ↦ (deriv (deriv mₐ) s / deriv mₐ s) * (m_b (1 - s) / deriv m_b (1 - s)) -
        (deriv (deriv m_b) (1 - s) / deriv m_b (1 - s)) * (mₐ s / deriv mₐ s))
      (Set.Ioo 0 1) := fun x hx y hy hxy ↦ sub_lt_sub (h1 hx hy hxy) (h2 hx hy hxy)
  refine hsub.congr ?_
  intro s hs
  have hda : deriv mₐ s ≠ 0 := (hmₐ.deriv_pos_of_mem_Ioo hs).ne'
  have hdb : deriv m_b (1 - s) ≠ 0 := (hm_b.deriv_pos_of_mem_Ioo (one_sub_mem_Ioo' hs)).ne'
  dsimp [uFactor]
  rw [deriv_fluxNumer hmₐ hm_b hs]
  field_simp

private lemma hasDerivAt_wFactor_neg {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hM' : deriv (sumMob mₐ m_b) s ≠ 0) :
    ∃ w' < 0, HasDerivAt (wFactor mₐ m_b) w' s := by
  have hs' := one_sub_mem_Ioo' hs
  have hda := hmₐ.hasDerivAt_deriv_of_mem_Ioo hs
  have hdb : HasDerivAt (fun y ↦ deriv m_b (1 - y)) (-deriv (deriv m_b) (1 - s)) s :=
    ((hm_b.hasDerivAt_deriv_of_mem_Ioo hs').comp s (hasDerivAt_one_sub' s)).congr_deriv
      (by ring)
  have hnum := hda.fun_mul hdb
  have hM'd := hasDerivAt_deriv_sumMob hmₐ hm_b hs
  have hMd := hasDerivAt_sumMob hmₐ hm_b hs
  have hden := hM'd.fun_mul hMd
  have hMpos : 0 < sumMob mₐ m_b s :=
    sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)
  have hden_ne : deriv (sumMob mₐ m_b) s * sumMob mₐ m_b s ≠ 0 := mul_ne_zero hM' hMpos.ne'
  have hquot := hnum.fun_div hden hden_ne
  set num_d := deriv (deriv mₐ) s * deriv m_b (1 - s) +
    deriv mₐ s * (-deriv (deriv m_b) (1 - s))
  set den_d := (deriv (deriv mₐ) s + deriv (deriv m_b) (1 - s)) * sumMob mₐ m_b s +
    deriv (sumMob mₐ m_b) s * (deriv mₐ s - deriv m_b (1 - s))
  set w' := (num_d * (deriv (sumMob mₐ m_b) s * sumMob mₐ m_b s) -
    deriv mₐ s * deriv m_b (1 - s) * den_d) /
    (deriv (sumMob mₐ m_b) s * sumMob mₐ m_b s) ^ 2
  have hnum_eq : num_d * (deriv (sumMob mₐ m_b) s * sumMob mₐ m_b s) -
      deriv mₐ s * deriv m_b (1 - s) * den_d =
      -((deriv (deriv mₐ) s * deriv m_b (1 - s) ^ 2 +
        deriv mₐ s ^ 2 * deriv (deriv m_b) (1 - s)) * sumMob mₐ m_b s +
        deriv mₐ s * deriv m_b (1 - s) * deriv (sumMob mₐ m_b) s ^ 2) := by
    dsimp [num_d, den_d]
    rw [deriv_sumMob hmₐ hm_b hs]
    ring
  have ha' : 0 < deriv mₐ s := hmₐ.deriv_pos_of_mem_Ioo hs
  have hb' : 0 < deriv m_b (1 - s) := hm_b.deriv_pos_of_mem_Ioo hs'
  have ha'' : 0 < deriv (deriv mₐ) s := hmₐ.deriv_deriv_pos_of_mem_Ioo hs
  have hb'' : 0 < deriv (deriv m_b) (1 - s) := hm_b.deriv_deriv_pos_of_mem_Ioo hs'
  have hw'_neg : w' < 0 := by
    dsimp [w']
    rw [hnum_eq]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_iff.mpr hden_ne)
    have hM'sq : 0 < deriv (sumMob mₐ m_b) s ^ 2 := sq_pos_iff.mpr hM'
    nlinarith [mul_pos ha'' (sq_pos_of_pos hb'), mul_pos (sq_pos_of_pos ha') hb'',
      mul_pos (mul_pos ha' hb') hM'sq]
  exact ⟨w', hw'_neg, hquot⟩

private lemma deriv_deriv_fractionalFlow_eq_u_mul_w {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hM' : deriv (sumMob mₐ m_b) s ≠ 0) :
    deriv (deriv (fractionalFlow mₐ m_b)) s =
      (deriv (sumMob mₐ m_b) s / sumMob mₐ m_b s) *
        (uFactor mₐ m_b s * wFactor mₐ m_b s - 2 * deriv (fractionalFlow mₐ m_b) s) := by
  have hs' := one_sub_mem_Ioo' hs
  have ha' : deriv mₐ s ≠ 0 := (hmₐ.deriv_pos_of_mem_Ioo hs).ne'
  have hb' : deriv m_b (1 - s) ≠ 0 := (hm_b.deriv_pos_of_mem_Ioo hs').ne'
  have hM : sumMob mₐ m_b s ≠ 0 := (sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)).ne'
  rw [deriv_deriv_fractionalFlow hmₐ hm_b hs, deriv_fractionalFlow hmₐ hm_b hs]
  dsimp [uFactor, wFactor]
  field_simp

private lemma wFactor_pos_of_M'_pos {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hM' : 0 < deriv (sumMob mₐ m_b) s) :
    0 < wFactor mₐ m_b s := by
  dsimp [wFactor]
  exact div_pos
    (mul_pos (hmₐ.deriv_pos_of_mem_Ioo hs) (hm_b.deriv_pos_of_mem_Ioo (one_sub_mem_Ioo' hs)))
    (mul_pos hM' (sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)))

private lemma wFactor_neg_of_M'_neg {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hM' : deriv (sumMob mₐ m_b) s < 0) :
    wFactor mₐ m_b s < 0 := by
  dsimp [wFactor]
  exact div_neg_of_pos_of_neg
    (mul_pos (hmₐ.deriv_pos_of_mem_Ioo hs) (hm_b.deriv_pos_of_mem_Ioo (one_sub_mem_Ioo' hs)))
    (mul_neg_of_neg_of_pos hM' (sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)))

private lemma local_signChange_between {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    (hcₐ : AntitoneOn (fun s ↦ deriv (deriv mₐ) s / deriv mₐ s) (Set.Ioo 0 1))
    (hc_b : AntitoneOn (fun s ↦ deriv (deriv m_b) s / deriv m_b s) (Set.Ioo 0 1))
    {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hM'_sign : (∀ s ∈ Set.Ioo a b, 0 < deriv (sumMob mₐ m_b) s) ∨
      (∀ s ∈ Set.Ioo a b, deriv (sumMob mₐ m_b) s < 0))
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo a b)
    (hz : deriv (deriv (fractionalFlow mₐ m_b)) sStar = 0) :
    (∀ᶠ s in 𝓝[<] sStar, 0 < deriv (deriv (fractionalFlow mₐ m_b)) s) ∧
      (∀ᶠ s in 𝓝[>] sStar, deriv (deriv (fractionalFlow mₐ m_b)) s < 0) := by
  have hsStar_Ioo : sStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1.trans hsStar.1, hsStar.2.trans hb.2⟩
  have hM_star : 0 < sumMob mₐ m_b sStar :=
    sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hsStar_Ioo)
  have hM'_star_ne : deriv (sumMob mₐ m_b) sStar ≠ 0 := by
    rcases hM'_sign with h | h
    · exact (h sStar hsStar).ne'
    · exact (h sStar hsStar).ne
  have hu_anti := strictAntiOn_uFactor hmₐ hm_b hcₐ hc_b
  obtain ⟨w', hw'_neg, hw_deriv⟩ := hasDerivAt_wFactor_neg hmₐ hm_b hsStar_Ioo hM'_star_ne
  have hPhi_eq : uFactor mₐ m_b sStar * wFactor mₐ m_b sStar -
      2 * deriv (fractionalFlow mₐ m_b) sStar = 0 := by
    have hmul := hz
    rw [deriv_deriv_fractionalFlow_eq_u_mul_w hmₐ hm_b hsStar_Ioo hM'_star_ne] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero hM'_star_ne hM_star.ne')
  have hf''_zero : HasDerivAt (deriv (fractionalFlow mₐ m_b)) 0 sStar := by
    rw [← hz]
    exact (hasDerivAt_deriv_fractionalFlow hmₐ hm_b hsStar_Ioo).congr_deriv
      (deriv_deriv_fractionalFlow hmₐ hm_b hsStar_Ioo).symm
  have hprod_pos : 0 < uFactor mₐ m_b sStar * wFactor mₐ m_b sStar := by
    have hf'_pos : 0 < deriv (fractionalFlow mₐ m_b) sStar := by
      rw [deriv_fractionalFlow hmₐ hm_b hsStar_Ioo]
      exact div_pos (fluxNumer_pos_of_mem_Ioo hmₐ hm_b hsStar_Ioo) (sq_pos_of_pos hM_star)
    linarith
  let Φ : ℝ → ℝ := fun s ↦ uFactor mₐ m_b sStar * wFactor mₐ m_b s -
    2 * deriv (fractionalFlow mₐ m_b) s
  have hPhi_deriv : HasDerivAt Φ (uFactor mₐ m_b sStar * w') sStar := by
    simpa [Φ] using (hw_deriv.const_mul (uFactor mₐ m_b sStar)).fun_sub (hf''_zero.const_mul 2)
  rcases hM'_sign with hM'_pos | hM'_neg
  · have hu_pos : 0 < uFactor mₐ m_b sStar :=
      pos_of_mul_pos_left hprod_pos
        (wFactor_pos_of_M'_pos hmₐ hm_b hsStar_Ioo (hM'_pos sStar hsStar)).le
    have hPhi_neg : uFactor mₐ m_b sStar * w' < 0 := mul_neg_of_pos_of_neg hu_pos hw'_neg
    refine ⟨?_, ?_⟩
    · filter_upwards [hPhi_deriv.neg.hasDerivWithinAt.eventually_nhdsLT_lt_of_pos
        (neg_pos.mpr hPhi_neg), Ioo_mem_nhdsLT hsStar.1] with s hs_phi hs_mem
      have hs_in : s ∈ Set.Ioo a b := ⟨hs_mem.1, hs_mem.2.trans hsStar.2⟩
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1.trans hs_in.1, hs_in.2.trans hb.2⟩
      have hM's := hM'_pos s hs_in
      have hMs := sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs_Ioo)
      have hw_pos := wFactor_pos_of_M'_pos hmₐ hm_b hs_Ioo hM's
      have hphi_pos : 0 < Φ s := by simpa [Φ, hPhi_eq] using hs_phi
      have hu_lt := mul_lt_mul_of_pos_right (hu_anti hs_Ioo hsStar_Ioo hs_mem.2) hw_pos
      rw [deriv_deriv_fractionalFlow_eq_u_mul_w hmₐ hm_b hs_Ioo hM's.ne']
      exact mul_pos (div_pos hM's hMs) (by dsimp [Φ] at hphi_pos; linarith)
    · filter_upwards [hPhi_deriv.hasDerivWithinAt.eventually_lt_of_neg hPhi_neg,
        Ioo_mem_nhdsGT hsStar.2] with s hs_phi hs_mem
      have hs_in : s ∈ Set.Ioo a b := ⟨hsStar.1.trans hs_mem.1, hs_mem.2⟩
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1.trans hs_in.1, hs_in.2.trans hb.2⟩
      have hM's := hM'_pos s hs_in
      have hMs := sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs_Ioo)
      have hw_pos := wFactor_pos_of_M'_pos hmₐ hm_b hs_Ioo hM's
      have hphi_neg : Φ s < 0 := by simpa [Φ, hPhi_eq] using hs_phi
      have hu_lt := mul_lt_mul_of_pos_right (hu_anti hsStar_Ioo hs_Ioo hs_mem.1) hw_pos
      rw [deriv_deriv_fractionalFlow_eq_u_mul_w hmₐ hm_b hs_Ioo hM's.ne']
      exact mul_neg_of_pos_of_neg (div_pos hM's hMs) (by dsimp [Φ] at hphi_neg; linarith)
  · have hw_star_neg := wFactor_neg_of_M'_neg hmₐ hm_b hsStar_Ioo (hM'_neg sStar hsStar)
    have hu_neg : uFactor mₐ m_b sStar < 0 := by nlinarith
    have hPhi_pos : 0 < uFactor mₐ m_b sStar * w' := mul_pos_of_neg_of_neg hu_neg hw'_neg
    refine ⟨?_, ?_⟩
    · filter_upwards [hPhi_deriv.hasDerivWithinAt.eventually_nhdsLT_lt_of_pos hPhi_pos,
        Ioo_mem_nhdsLT hsStar.1] with s hs_phi hs_mem
      have hs_in : s ∈ Set.Ioo a b := ⟨hs_mem.1, hs_mem.2.trans hsStar.2⟩
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1.trans hs_in.1, hs_in.2.trans hb.2⟩
      have hM's := hM'_neg s hs_in
      have hMs := sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs_Ioo)
      have hw_neg := wFactor_neg_of_M'_neg hmₐ hm_b hs_Ioo hM's
      have hphi_neg : Φ s < 0 := by simpa [Φ, hPhi_eq] using hs_phi
      have hu_lt := mul_lt_mul_of_neg_right (hu_anti hs_Ioo hsStar_Ioo hs_mem.2) hw_neg
      rw [deriv_deriv_fractionalFlow_eq_u_mul_w hmₐ hm_b hs_Ioo hM's.ne]
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hM's hMs)
        (by dsimp [Φ] at hphi_neg; linarith)
    · filter_upwards [hPhi_deriv.neg.hasDerivWithinAt.eventually_lt_of_neg
        (neg_neg_iff_pos.mpr hPhi_pos), Ioo_mem_nhdsGT hsStar.2] with s hs_phi hs_mem
      have hs_in : s ∈ Set.Ioo a b := ⟨hsStar.1.trans hs_mem.1, hs_mem.2⟩
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1.trans hs_in.1, hs_in.2.trans hb.2⟩
      have hM's := hM'_neg s hs_in
      have hMs := sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs_Ioo)
      have hw_neg := wFactor_neg_of_M'_neg hmₐ hm_b hs_Ioo hM's
      have hphi_pos : 0 < Φ s := by simpa [Φ, hPhi_eq] using hs_phi
      have hu_lt := mul_lt_mul_of_neg_right (hu_anti hsStar_Ioo hs_Ioo hs_mem.1) hw_neg
      rw [deriv_deriv_fractionalFlow_eq_u_mul_w hmₐ hm_b hs_Ioo hM's.ne]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hM's hMs)
        (by dsimp [Φ] at hphi_pos; linarith)

private lemma existsUnique_signChange_of_local {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hga : 0 < g a) (hgb : g b < 0)
    (hloc : ∀ x ∈ Set.Ioo a b, g x = 0 →
      (∀ᶠ t in 𝓝[<] x, 0 < g t) ∧ (∀ᶠ t in 𝓝[>] x, g t < 0)) :
    ∃ sStar ∈ Set.Ioo a b,
      g sStar = 0 ∧ (∀ s ∈ Set.Ioo a sStar, 0 < g s) ∧ (∀ s ∈ Set.Ioo sStar b, g s < 0) := by
  obtain ⟨sStar, hsStar, hgsStar⟩ := intermediate_value_Ioo' hab.le hg_cont ⟨hgb, hga⟩
  have huniq : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, g x = 0 → g y = 0 → x < y → False := by
    intro x hx y hy hgx hgy hxy
    obtain ⟨t₀, ht₀_gt, ht₀_lt⟩ := ((hloc x hx hgx).2.and (Ioo_mem_nhdsGT hxy)).exists
    obtain ⟨t₁, ht₁_gt, ht₁_lt⟩ := ((hloc y hy hgy).1.and (Ioo_mem_nhdsLT ht₀_lt.2)).exists
    have hcont_sub := hg_cont.mono
      (Icc_subset_Icc (hx.1.le.trans ht₀_lt.1.le) (ht₁_lt.2.le.trans hy.2.le))
    let S : Set ℝ := Set.Icc t₀ t₁ ∩ g ⁻¹' Set.Ici 0
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨c, hcS, hc_least⟩ := hS_compact.exists_isLeast
      ⟨t₁, right_mem_Icc.2 ht₁_lt.1.le, ht₁_gt.le⟩
    have hc_gt_t₀ : t₀ < c := lt_of_le_of_ne hcS.1.1 fun h ↦ not_le_of_gt ht₀_gt (h ▸ hcS.2)
    have hc_Ioo : c ∈ Set.Ioo a b :=
      ⟨hx.1.trans (ht₀_lt.1.trans hc_gt_t₀), hcS.1.2.trans_lt (ht₁_lt.2.trans hy.2)⟩
    have hgc_le : g c ≤ 0 := by
      have hlim : Filter.Tendsto g (𝓝[<] c) (𝓝 (g c)) :=
        (hg_cont.continuousAt (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)).continuousWithinAt
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hc_gt_t₀] with t ht
      by_contra! hpos
      exact not_le_of_gt ht.2 (hc_least ⟨⟨ht.1.le, ht.2.le.trans hcS.1.2⟩, hpos.le⟩)
    obtain ⟨t, ht_pos, ht_gt⟩ := ((hloc c hc_Ioo (le_antisymm hgc_le hcS.2)).1.and
      (Ioo_mem_nhdsLT hc_gt_t₀)).exists
    exact not_le_of_gt ht_gt.2 (hc_least ⟨⟨ht_gt.1.le, ht_gt.2.le.trans hcS.1.2⟩, ht_pos.le⟩)
  refine ⟨sStar, hsStar, hgsStar, ?_, ?_⟩
  · intro s hs
    by_contra! hs_le
    rcases eq_or_lt_of_le hs_le with hzs | hneg
    · exact huniq s ⟨hs.1, hs.2.trans hsStar.2⟩ sStar hsStar hzs hgsStar hs.2
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo' hs.1.le
        (hg_cont.mono (Icc_subset_Icc_right (hs.2.le.trans hsStar.2.le))) ⟨hneg, hga⟩
      exact huniq z ⟨hz.1, hz.2.trans (hs.2.trans hsStar.2)⟩
        sStar hsStar hgz hgsStar (hz.2.trans hs.2)
  · intro s hs
    by_contra! hs_ge
    rcases eq_or_lt_of_le hs_ge with hzs | hpos
    · exact huniq sStar hsStar s ⟨hsStar.1.trans hs.1, hs.2⟩ hgsStar hzs.symm hs.1
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo' hs.2.le
        (hg_cont.mono (Icc_subset_Icc_left (hsStar.1.le.trans hs.1.le))) ⟨hgb, hpos⟩
      exact huniq sStar hsStar z
        ⟨hsStar.1.trans (hs.1.trans hz.1), hz.2⟩ hgsStar hgz (hs.1.trans hz.1)

private lemma deriv_deriv_fractionalFlow_pos_of_signs {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hh' : 0 ≤ deriv (fluxNumer mₐ m_b) s) (hM' : deriv (sumMob mₐ m_b) s ≤ 0)
    (hstrict : 0 < deriv (fluxNumer mₐ m_b) s ∨ deriv (sumMob mₐ m_b) s < 0) :
    0 < deriv (deriv (fractionalFlow mₐ m_b)) s := by
  have hM : 0 < sumMob mₐ m_b s := sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)
  have hh : 0 < fluxNumer mₐ m_b s := fluxNumer_pos_of_mem_Ioo hmₐ hm_b hs
  rw [deriv_deriv_fractionalFlow hmₐ hm_b hs]
  refine div_pos ?_ (pow_pos hM 3)
  rcases hstrict with h1 | h2 <;> nlinarith

private lemma deriv_deriv_fractionalFlow_neg_of_signs {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hh' : deriv (fluxNumer mₐ m_b) s ≤ 0) (hM' : 0 ≤ deriv (sumMob mₐ m_b) s)
    (hstrict : deriv (fluxNumer mₐ m_b) s < 0 ∨ 0 < deriv (sumMob mₐ m_b) s) :
    deriv (deriv (fractionalFlow mₐ m_b)) s < 0 := by
  have hM : 0 < sumMob mₐ m_b s := sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)
  have hh : 0 < fluxNumer mₐ m_b s := fluxNumer_pos_of_mem_Ioo hmₐ hm_b hs
  rw [deriv_deriv_fractionalFlow hmₐ hm_b hs]
  refine div_neg_of_neg_of_pos ?_ (pow_pos hM 3)
  rcases hstrict with h1 | h2 <;> nlinarith

/-- Under `IsConvexMobility` and `AntitoneOn (m'' / m') (Set.Ioo 0 1)` for both mobilities
`mₐ` and `m_b` (without `C³` smoothness), `deriv (deriv (fractionalFlow mₐ m_b))` has a unique
zero `sStar ∈ Set.Ioo (0 : ℝ) 1`, is strictly positive on `Set.Ioo 0 sStar`, and is strictly
negative on `Set.Ioo sStar 1`. -/
theorem existsUnique_inflection_signChange_of_antitone {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    (hcₐ : AntitoneOn (fun s ↦ deriv (deriv mₐ) s / deriv mₐ s) (Set.Ioo 0 1))
    (hc_b : AntitoneOn (fun s ↦ deriv (deriv m_b) s / deriv m_b s) (Set.Ioo 0 1)) :
    ∃! sStar ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (fractionalFlow mₐ m_b)) sStar = 0 ∧
      (∀ s ∈ Set.Ioo 0 sStar, 0 < deriv (deriv (fractionalFlow mₐ m_b)) s) ∧
      (∀ s ∈ Set.Ioo sStar 1, deriv (deriv (fractionalFlow mₐ m_b)) s < 0) := by
  obtain ⟨s₁, hs₁, hM'0, hM'_neg, hM'_pos⟩ := existsUnique_signChange_sumMob_deriv hmₐ hm_b
  obtain ⟨s₂, hs₂, hh'0, hh'_pos, hh'_neg⟩ :=
    existsUnique_signChange_fluxNumer_deriv hmₐ hm_b hcₐ hc_b
  have hex : ∃ sStar ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (fractionalFlow mₐ m_b)) sStar = 0 ∧
      (∀ s ∈ Set.Ioo 0 sStar, 0 < deriv (deriv (fractionalFlow mₐ m_b)) s) ∧
      (∀ s ∈ Set.Ioo sStar 1, deriv (deriv (fractionalFlow mₐ m_b)) s < 0) := by
    rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
    · have hf''_s1 : 0 < deriv (deriv (fractionalFlow mₐ m_b)) s₁ :=
        deriv_deriv_fractionalFlow_pos_of_signs hmₐ hm_b hs₁
          (hh'_pos s₁ ⟨hs₁.1, h12⟩).le hM'0.le (Or.inl (hh'_pos s₁ ⟨hs₁.1, h12⟩))
      have hf''_s2 : deriv (deriv (fractionalFlow mₐ m_b)) s₂ < 0 :=
        deriv_deriv_fractionalFlow_neg_of_signs hmₐ hm_b hs₂
          hh'0.le (hM'_pos s₂ ⟨h12, hs₂.2⟩).le (Or.inr (hM'_pos s₂ ⟨h12, hs₂.2⟩))
      obtain ⟨sStar, hsStar, hzs, hpos, hneg⟩ := existsUnique_signChange_of_local h12
        ((continuousOn_deriv_deriv_fractionalFlow_Ioo hmₐ hm_b).mono
          (Icc_subset_Ioo hs₁.1 hs₂.2))
        hf''_s1 hf''_s2 fun x hx hzx ↦ local_signChange_between hmₐ hm_b hcₐ hc_b hs₁ hs₂
          (Or.inl fun s hs ↦ hM'_pos s ⟨hs.1, hs.2.trans hs₂.2⟩) hx hzx
      refine ⟨sStar, ⟨hs₁.1.trans hsStar.1, hsStar.2.trans hs₂.2⟩, hzs, ?_, ?_⟩
      · intro s hs
        rcases lt_trichotomy s s₁ with hss1 | rfl | hs1s
        · exact deriv_deriv_fractionalFlow_pos_of_signs hmₐ hm_b ⟨hs.1, hss1.trans hs₁.2⟩
            (hh'_pos s ⟨hs.1, hss1.trans h12⟩).le (hM'_neg s ⟨hs.1, hss1⟩).le
            (Or.inr (hM'_neg s ⟨hs.1, hss1⟩))
        · exact hf''_s1
        · exact hpos s ⟨hs1s, hs.2⟩
      · intro s hs
        rcases lt_trichotomy s s₂ with hss2 | rfl | hs2s
        · exact hneg s ⟨hs.1, hss2⟩
        · exact hf''_s2
        · exact deriv_deriv_fractionalFlow_neg_of_signs hmₐ hm_b ⟨hs₂.1.trans hs2s, hs.2⟩
            (hh'_neg s ⟨hs2s, hs.2⟩).le (hM'_pos s ⟨h12.trans hs2s, hs.2⟩).le
            (Or.inl (hh'_neg s ⟨hs2s, hs.2⟩))
    · refine ⟨s₁, hs₁, by rw [deriv_deriv_fractionalFlow hmₐ hm_b hs₁, hM'0, hh'0]; simp, ?_, ?_⟩
      · intro s hs
        exact deriv_deriv_fractionalFlow_pos_of_signs hmₐ hm_b ⟨hs.1, hs.2.trans hs₁.2⟩
          (hh'_pos s hs).le (hM'_neg s hs).le (Or.inr (hM'_neg s hs))
      · intro s hs
        exact deriv_deriv_fractionalFlow_neg_of_signs hmₐ hm_b ⟨hs₁.1.trans hs.1, hs.2⟩
          (hh'_neg s hs).le (hM'_pos s hs).le (Or.inl (hh'_neg s hs))
    · have hf''_s2 : 0 < deriv (deriv (fractionalFlow mₐ m_b)) s₂ :=
        deriv_deriv_fractionalFlow_pos_of_signs hmₐ hm_b hs₂
          hh'0.ge (hM'_neg s₂ ⟨hs₂.1, h21⟩).le (Or.inr (hM'_neg s₂ ⟨hs₂.1, h21⟩))
      have hf''_s1 : deriv (deriv (fractionalFlow mₐ m_b)) s₁ < 0 :=
        deriv_deriv_fractionalFlow_neg_of_signs hmₐ hm_b hs₁
          (hh'_neg s₁ ⟨h21, hs₁.2⟩).le hM'0.ge (Or.inl (hh'_neg s₁ ⟨h21, hs₁.2⟩))
      obtain ⟨sStar, hsStar, hzs, hpos, hneg⟩ := existsUnique_signChange_of_local h21
        ((continuousOn_deriv_deriv_fractionalFlow_Ioo hmₐ hm_b).mono
          (Icc_subset_Ioo hs₂.1 hs₁.2))
        hf''_s2 hf''_s1 fun x hx hzx ↦ local_signChange_between hmₐ hm_b hcₐ hc_b hs₂ hs₁
          (Or.inr fun s hs ↦ hM'_neg s ⟨hs₂.1.trans hs.1, hs.2⟩) hx hzx
      refine ⟨sStar, ⟨hs₂.1.trans hsStar.1, hsStar.2.trans hs₁.2⟩, hzs, ?_, ?_⟩
      · intro s hs
        rcases lt_trichotomy s s₂ with hss2 | rfl | hs2s
        · exact deriv_deriv_fractionalFlow_pos_of_signs hmₐ hm_b ⟨hs.1, hss2.trans hs₂.2⟩
            (hh'_pos s ⟨hs.1, hss2⟩).le (hM'_neg s ⟨hs.1, hss2.trans h21⟩).le
            (Or.inl (hh'_pos s ⟨hs.1, hss2⟩))
        · exact hf''_s2
        · exact hpos s ⟨hs2s, hs.2⟩
      · intro s hs
        rcases lt_trichotomy s s₁ with hss1 | rfl | hs1s
        · exact hneg s ⟨hs.1, hss1⟩
        · exact hf''_s1
        · exact deriv_deriv_fractionalFlow_neg_of_signs hmₐ hm_b ⟨hs₁.1.trans hs1s, hs.2⟩
            (hh'_neg s ⟨h21.trans hs1s, hs.2⟩).le (hM'_pos s ⟨hs1s, hs.2⟩).le
            (Or.inr (hM'_pos s ⟨hs1s, hs.2⟩))
  obtain ⟨sStar, hsStar, hzs, hpos, hneg⟩ := hex
  refine ⟨sStar, ⟨hsStar, hzs, hpos, hneg⟩, ?_⟩
  rintro y ⟨hy, hzy, _, _⟩
  rcases lt_trichotomy y sStar with hlt | rfl | hgt
  · exact absurd hzy (hpos y ⟨hy.1, hlt⟩).ne'
  · rfl
  · exact absurd hzy (hneg y ⟨hgt, hy.2⟩).ne

/-- Strict convexity of `fractionalFlow mₐ m_b` on `Set.Icc (0 : ℝ) sStar` from positivity of
its second derivative on `Set.Ioo (0 : ℝ) sStar`. -/
theorem strictConvexOn_fractionalFlow_Icc_of_signChange {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ s ∈ Set.Ioo 0 sStar, 0 < deriv (deriv (fractionalFlow mₐ m_b)) s) :
    StrictConvexOn ℝ (Set.Icc 0 sStar) (fractionalFlow mₐ m_b) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 sStar)
    ((continuousOn_fractionalFlow_Icc hmₐ hm_b).mono (Icc_subset_Icc_right hsStar.2.le)) ?_
  intro s hs
  rw [interior_Icc] at hs
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
    hpos s hs

/-- Strict concavity of `fractionalFlow mₐ m_b` on `Set.Icc sStar 1` from negativity of its
second derivative on `Set.Ioo sStar 1`. -/
theorem strictConcaveOn_fractionalFlow_Icc_of_signChange {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (hneg : ∀ s ∈ Set.Ioo sStar 1, deriv (deriv (fractionalFlow mₐ m_b)) s < 0) :
    StrictConcaveOn ℝ (Set.Icc sStar 1) (fractionalFlow mₐ m_b) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc sStar 1)
    ((continuousOn_fractionalFlow_Icc hmₐ hm_b).mono (Icc_subset_Icc_left hsStar.1.le)) ?_
  intro s hs
  rw [interior_Icc] at hs
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
    hneg s hs

/-- Under `IsConvexMobility` and `AntitoneOn (m'' / m')` on `(0, 1)`, there is a unique
inflection point `sStar ∈ Set.Ioo (0 : ℝ) 1` where `fractionalFlow mₐ m_b` is strictly convex on
`[0, sStar]` and strictly concave on `[sStar, 1]`. -/
theorem existsUnique_inflection_convexity_of_antitone {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    (hcₐ : AntitoneOn (fun s ↦ deriv (deriv mₐ) s / deriv mₐ s) (Set.Ioo 0 1))
    (hc_b : AntitoneOn (fun s ↦ deriv (deriv m_b) s / deriv m_b s) (Set.Ioo 0 1)) :
    ∃! sStar ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (fractionalFlow mₐ m_b)) sStar = 0 ∧
      StrictConvexOn ℝ (Set.Icc 0 sStar) (fractionalFlow mₐ m_b) ∧
      StrictConcaveOn ℝ (Set.Icc sStar 1) (fractionalFlow mₐ m_b) := by
  obtain ⟨sStar, ⟨hsStar, hzs, hpos, hneg⟩, _⟩ :=
    existsUnique_inflection_signChange_of_antitone hmₐ hm_b hcₐ hc_b
  refine ⟨sStar, ⟨hsStar, hzs,
    strictConvexOn_fractionalFlow_Icc_of_signChange hmₐ hm_b hsStar hpos,
    strictConcaveOn_fractionalFlow_Icc_of_signChange hmₐ hm_b hsStar hneg⟩, ?_⟩
  rintro y ⟨hy, hzy, _, _⟩
  rcases lt_trichotomy y sStar with hlt | rfl | hgt
  · exact absurd hzy (hpos y ⟨hy.1, hlt⟩).ne'
  · rfl
  · exact absurd hzy (hneg y ⟨hgt, hy.2⟩).ne

/-- S-shapedness of `fractionalFlow mₐ m_b` under `IsConvexMobility` and `AntitoneOn (m'' / m')`
on `(0, 1)`. -/
theorem isSShaped_fractionalFlow_of_antitone {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    (hcₐ : AntitoneOn (fun s ↦ deriv (deriv mₐ) s / deriv mₐ s) (Set.Ioo 0 1))
    (hc_b : AntitoneOn (fun s ↦ deriv (deriv m_b) s / deriv m_b s) (Set.Ioo 0 1)) :
    IsSShaped (fractionalFlow mₐ m_b) := by
  obtain ⟨sStar, ⟨hsStar, hzs, hpos, hneg⟩, _⟩ :=
    existsUnique_inflection_signChange_of_antitone hmₐ hm_b hcₐ hc_b
  rw [isSShaped_iff]
  refine ⟨sStar, ⟨hsStar, hzs⟩, ?_⟩
  rintro y ⟨hy, hzy⟩
  rcases lt_trichotomy y sStar with hlt | rfl | hgt
  · exact absurd hzy (hpos y ⟨hy.1, hlt⟩).ne'
  · rfl
  · exact absurd hzy (hneg y ⟨hgt, hy.2⟩).ne

/-- For mobilities `mₐ` and `m_b` satisfying `IsMobilityClass`,
`deriv (deriv (fractionalFlow mₐ m_b))` has a unique zero `sStar ∈ Set.Ioo (0 : ℝ) 1`, is
strictly positive on `Set.Ioo 0 sStar`, and is strictly negative on `Set.Ioo sStar 1`. -/
theorem IsMobilityClass.existsUnique_inflection_signChange_fractionalFlow {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsMobilityClass mₐ) (hm_b : IsMobilityClass m_b) :
    ∃! sStar ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (fractionalFlow mₐ m_b)) sStar = 0 ∧
      (∀ s ∈ Set.Ioo 0 sStar, 0 < deriv (deriv (fractionalFlow mₐ m_b)) s) ∧
      (∀ s ∈ Set.Ioo sStar 1, deriv (deriv (fractionalFlow mₐ m_b)) s < 0) :=
  existsUnique_inflection_signChange_of_antitone hmₐ.isConvexMobility hm_b.isConvexMobility
    hmₐ.strictAntiOn_deriv_deriv_div_deriv.antitoneOn
    hm_b.strictAntiOn_deriv_deriv_div_deriv.antitoneOn

/-- For `mₐ, m_b ∈ ℳ`, `fractionalFlow mₐ m_b` has a unique inflection point `sStar ∈ (0, 1)`
and is strictly convex on `[0, sStar]` and strictly concave on `[sStar, 1]`. -/
theorem IsMobilityClass.existsUnique_inflection_convexity_fractionalFlow {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsMobilityClass mₐ) (hm_b : IsMobilityClass m_b) :
    ∃! sStar ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (fractionalFlow mₐ m_b)) sStar = 0 ∧
      StrictConvexOn ℝ (Set.Icc 0 sStar) (fractionalFlow mₐ m_b) ∧
      StrictConcaveOn ℝ (Set.Icc sStar 1) (fractionalFlow mₐ m_b) :=
  existsUnique_inflection_convexity_of_antitone hmₐ.isConvexMobility hm_b.isConvexMobility
    hmₐ.strictAntiOn_deriv_deriv_div_deriv.antitoneOn
    hm_b.strictAntiOn_deriv_deriv_div_deriv.antitoneOn

/-- If `mₐ` and `m_b` satisfy `IsMobilityClass`, then `fractionalFlow mₐ m_b` is S-shaped on
`(0, 1)`. -/
theorem IsMobilityClass.isSShaped_fractionalFlow {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsMobilityClass mₐ) (hm_b : IsMobilityClass m_b) :
    IsSShaped (fractionalFlow mₐ m_b) :=
  isSShaped_fractionalFlow_of_antitone hmₐ.isConvexMobility hm_b.isConvexMobility
    hmₐ.strictAntiOn_deriv_deriv_div_deriv.antitoneOn
    hm_b.strictAntiOn_deriv_deriv_div_deriv.antitoneOn

/-- Compatibility between `ConservationLaw.IsSShapedFlow` and `IsSShaped`. -/
theorem isSShaped_of_isSShapedFlow {f : ℝ → ℝ} {sStar : ℝ}
    (hf : ConservationLaw.IsSShapedFlow f sStar) : IsSShaped f := by
  rw [isSShaped_iff]
  refine ⟨sStar, ⟨hf.mem_Ioo, hf.deriv2_inflection_eq_zero⟩, ?_⟩
  rintro y ⟨hy, hzy⟩
  rcases lt_trichotomy y sStar with hlt | rfl | hgt
  · exact absurd hzy (hf.deriv2_pos ⟨hy.1, hlt⟩).ne'
  · rfl
  · exact absurd hzy (hf.deriv2_neg ⟨hgt, hy.2⟩).ne

/-- Under `IsConvexMobility` and `AntitoneOn (m'' / m')` on `(0, 1)`, `fractionalFlow mₐ m_b`
satisfies the canonical `ConservationLaw.IsSShapedFlow` predicate at a unique inflection point
`sStar`. -/
theorem existsUnique_isSShapedFlow_fractionalFlow_of_antitone {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    (hcₐ : AntitoneOn (fun s ↦ deriv (deriv mₐ) s / deriv mₐ s) (Set.Ioo 0 1))
    (hc_b : AntitoneOn (fun s ↦ deriv (deriv m_b) s / deriv m_b s) (Set.Ioo 0 1)) :
    ∃! sStar, ConservationLaw.IsSShapedFlow (fractionalFlow mₐ m_b) sStar := by
  obtain ⟨sStar, ⟨hsStar, _, hpos, hneg⟩, _⟩ :=
    existsUnique_inflection_signChange_of_antitone hmₐ hm_b hcₐ hc_b
  have hf0 : fractionalFlow mₐ m_b 0 = 0 := fractionalFlow_zero_of_zero hmₐ.zero_eq
  have hf1 : fractionalFlow mₐ m_b 1 = 1 :=
    fractionalFlow_one_of_zero (hmₐ.pos_of_mem_Ioc (right_mem_Ioc.2 zero_lt_one)).ne'
      hm_b.zero_eq
  have hcont : ContinuousOn (fractionalFlow mₐ m_b) (Set.Icc 0 1) :=
    continuousOn_fractionalFlow_Icc hmₐ hm_b
  have hdiff1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fractionalFlow mₐ m_b) s :=
    fun s hs ↦ (hasDerivAt_fractionalFlow hmₐ hm_b hs).differentiableAt
  have hdiff2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (fractionalFlow mₐ m_b)) s :=
    fun s hs ↦ (hasDerivAt_deriv_fractionalFlow hmₐ hm_b hs).differentiableAt
  have hcont_dw := continuousOn_derivWithin_fractionalFlow_Icc hmₐ hm_b
  have htend0 : Filter.Tendsto (deriv (fractionalFlow mₐ m_b)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1))
        (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
      have h := (hcont_dw 0 (left_mem_Icc.2 zero_le_one)).tendsto
      rwa [derivWithin_fractionalFlow_Icc_zero hmₐ hm_b] at h
    have hev : derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1) =ᶠ[𝓝[>] 0]
        deriv (fractionalFlow mₐ m_b) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    exact (h0.mono_left hle).congr' hev
  have htend1 : Filter.Tendsto (deriv (fractionalFlow mₐ m_b)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Filter.Tendsto (derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1))
        (𝓝[Set.Icc 0 1] 1) (𝓝 0) := by
      have h := (hcont_dw 1 (right_mem_Icc.2 zero_le_one)).tendsto
      rwa [derivWithin_fractionalFlow_Icc_one hmₐ hm_b] at h
    have hev : derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1) =ᶠ[𝓝[<] 1]
        deriv (fractionalFlow mₐ m_b) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc 0 1] 1 :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    exact (h1.mono_left hle).congr' hev
  have hflow : ConservationLaw.IsSShapedFlow (fractionalFlow mₐ m_b) sStar :=
    (ConservationLaw.isSShapedFlow_iff _ _).2
      ⟨hsStar, hf0, hf1, hcont, hdiff1, hdiff2, htend0, htend1, hpos, hneg⟩
  exact ⟨sStar, hflow, fun y hy ↦ hy.inflection_unique hflow⟩

/-- For `mₐ, m_b ∈ ℳ`, `fractionalFlow mₐ m_b` satisfies `ConservationLaw.IsSShapedFlow` at a
unique inflection point `sStar`. -/
theorem IsMobilityClass.existsUnique_isSShapedFlow_fractionalFlow {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsMobilityClass mₐ) (hm_b : IsMobilityClass m_b) :
    ∃! sStar, ConservationLaw.IsSShapedFlow (fractionalFlow mₐ m_b) sStar :=
  existsUnique_isSShapedFlow_fractionalFlow_of_antitone hmₐ.isConvexMobility hm_b.isConvexMobility
    hmₐ.strictAntiOn_deriv_deriv_div_deriv.antitoneOn
    hm_b.strictAntiOn_deriv_deriv_div_deriv.antitoneOn

end MainTheorem

/-! ### Remark 1 (`\label{rem:Corey}`) and Appendix B.1: Power-law mobilities -/

section CoreyModel

/-- Power-law mobilities `s ↦ A * s ^ a` with `0 < A` and `1 < a` satisfy
`IsConvexMobility`. -/
theorem isConvexMobility_const_mul_rpow {A a : ℝ} (hA : 0 < A) (ha : 1 < a) :
    IsConvexMobility (fun s ↦ A * s ^ a) := by
  refine isConvexMobility_of_contDiffOn ?_ ?_ ?_ ?_ ?_
  · exact contDiffOn_const.mul
      (Real.contDiff_rpow_const_of_le (n := 1) (by exact_mod_cast ha.le)).contDiffOn
  · refine contDiffOn_const.mul fun s hs ↦ ?_
    exact (Real.contDiffAt_rpow_const_of_ne hs.1.ne').contDiffWithinAt
  · simp [Real.zero_rpow (by linarith : a ≠ 0)]
  · have h0 : HasDerivAt (fun s : ℝ ↦ s ^ a) (a * (0 : ℝ) ^ (a - 1)) 0 :=
      Real.hasDerivAt_rpow_const (Or.inr ha.le)
    have h0' : HasDerivWithinAt (fun s : ℝ ↦ A * s ^ a) 0 (Set.Icc 0 1) 0 := by
      simpa [Real.zero_rpow (by linarith : a - 1 ≠ 0)] using
        (h0.const_mul A).hasDerivWithinAt
    exact h0'.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))
  · intro s hs
    have hd1 : deriv (fun y : ℝ ↦ A * y ^ a) = fun y ↦ A * (a * y ^ (a - 1)) := by
      ext y
      rw [deriv_const_mul_field, Real.deriv_rpow_const]
    rw [hd1, deriv_const_mul_field, deriv_const_mul_field, Real.deriv_rpow_const]
    have hpos_rpow : 0 < s ^ (a - 1 - 1) := Real.rpow_pos_of_pos hs.1 _
    have ha1 : 0 < a - 1 := sub_pos.mpr ha
    have ha0 : 0 < a := by linarith
    positivity

/-- Power-law mobilities `s ↦ A * s ^ a` with `0 < A` and `1 < a` belong to
`IsMobilityClass`. -/
theorem isMobilityClass_const_mul_rpow {A a : ℝ} (hA : 0 < A) (ha : 1 < a) :
    IsMobilityClass (fun s ↦ A * s ^ a) := by
  rw [isMobilityClass_iff]
  refine ⟨isConvexMobility_const_mul_rpow hA ha, ?_⟩
  have hd1 : deriv (fun y : ℝ ↦ A * y ^ a) = fun y ↦ A * (a * y ^ (a - 1)) := by
    ext y
    rw [deriv_const_mul_field, Real.deriv_rpow_const]
  have hratio : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (fun y : ℝ ↦ A * y ^ a)) s / deriv (fun y : ℝ ↦ A * y ^ a) s =
        (a - 1) / s := by
    intro s hs
    rw [hd1, deriv_const_mul_field, deriv_const_mul_field, Real.deriv_rpow_const]
    dsimp only
    have hpow : s ^ (a - 1) = s ^ (a - 1 - 1) * s := by
      conv_lhs => rw [show a - 1 = (a - 1 - 1) + 1 by ring, Real.rpow_add hs.1, Real.rpow_one]
    rw [hpow]
    have hpow_ne : s ^ (a - 1 - 1) ≠ 0 := (Real.rpow_pos_of_pos hs.1 _).ne'
    have hs_ne : s ≠ 0 := hs.1.ne'
    have ha_ne : a ≠ 0 := by linarith
    field_simp
  intro x hx y hy hxy
  dsimp only
  rw [hratio x hx, hratio y hy]
  exact div_lt_div_of_pos_left (sub_pos.mpr ha) hx.1 hxy

/-- For `0 < A, B` and `1 < a, b`, the modified Brooks--Corey power-law fractional flow
`fractionalFlow (fun s ↦ A * s ^ a) (fun s ↦ B * s ^ b)` is S-shaped on `(0, 1)`. -/
theorem isSShaped_fractionalFlow_rpow {A B a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 1 < a) (hb : 1 < b) :
    IsSShaped (fractionalFlow (fun s ↦ A * s ^ a) (fun s ↦ B * s ^ b)) :=
  (isMobilityClass_const_mul_rpow hA ha).isSShaped_fractionalFlow
    (isMobilityClass_const_mul_rpow hB hb)

end CoreyModel

/-! ### Theorem 2 (`\label{thm_closed}`, repaired) and Corollary 1: Closure under multiplication -/

section ClosureUnderMul

private lemma four_var_ratio_lt {a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ : ℝ}
    (hb₁ : 0 < b₁) (hba₁ : b₁ < a₁) (hb₂ : 0 < b₂) (hba₂ : b₂ < a₂)
    (hq₁_nn : 0 ≤ q₁) (hqp₁ : q₁ < p₁) (hq₂_nn : 0 ≤ q₂) (hqp₂ : q₂ < p₂)
    (hqb₁ : q₁ ≤ b₁) (hqb₂ : q₂ ≤ b₂) :
    (b₁ * q₁ + 2 * b₁ * b₂ + b₂ * q₂) / (b₁ + b₂) <
      (a₁ * p₁ + 2 * a₁ * a₂ + a₂ * p₂) / (a₁ + a₂) := by
  have ha₁ : 0 < a₁ := hb₁.trans hba₁
  have ha₂ : 0 < a₂ := hb₂.trans hba₂
  have hstep1 : (b₁ * q₁ + 2 * b₁ * b₂ + b₂ * q₂) / (b₁ + b₂) <
      (a₁ * q₁ + 2 * a₁ * b₂ + b₂ * q₂) / (a₁ + b₂) := by
    rw [div_lt_div_iff₀ (add_pos hb₁ hb₂) (add_pos ha₁ hb₂)]
    have hdiff : (a₁ * q₁ + 2 * a₁ * b₂ + b₂ * q₂) * (b₁ + b₂) -
        (b₁ * q₁ + 2 * b₁ * b₂ + b₂ * q₂) * (a₁ + b₂) =
        (a₁ - b₁) * b₂ * (q₁ + (b₂ - q₂) + b₂) := by ring
    have hpos : 0 < (a₁ - b₁) * b₂ * (q₁ + (b₂ - q₂) + b₂) :=
      mul_pos (mul_pos (sub_pos.mpr hba₁) hb₂) (by linarith)
    linarith
  have hstep2 : (a₁ * q₁ + 2 * a₁ * b₂ + b₂ * q₂) / (a₁ + b₂) <
      (a₁ * q₁ + 2 * a₁ * a₂ + a₂ * q₂) / (a₁ + a₂) := by
    rw [div_lt_div_iff₀ (add_pos ha₁ hb₂) (add_pos ha₁ ha₂)]
    have hdiff : (a₁ * q₁ + 2 * a₁ * a₂ + a₂ * q₂) * (a₁ + b₂) -
        (a₁ * q₁ + 2 * a₁ * b₂ + b₂ * q₂) * (a₁ + a₂) =
        (a₂ - b₂) * a₁ * (q₂ + (a₁ - q₁) + a₁) := by ring
    have hpos : 0 < (a₂ - b₂) * a₁ * (q₂ + (a₁ - q₁) + a₁) :=
      mul_pos (mul_pos (sub_pos.mpr hba₂) ha₁) (by linarith)
    linarith
  have hstep3 : (a₁ * q₁ + 2 * a₁ * a₂ + a₂ * q₂) / (a₁ + a₂) <
      (a₁ * p₁ + 2 * a₁ * a₂ + a₂ * p₂) / (a₁ + a₂) := by
    refine div_lt_div_of_pos_right ?_ (add_pos ha₁ ha₂)
    nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

private lemma deriv_deriv_div_deriv_le_deriv_div_of_anti {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (Set.Ioo 0 1))
    (hm_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < m s)
    (hd_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv m s)
    (hanti : StrictAntiOn (fun s ↦ deriv m s / m s) (Set.Ioo 0 1))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv m) s / deriv m s ≤ deriv m s / m s := by
  have hm_d : HasDerivAt m (deriv m s) s :=
    ((hm s hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt (by norm_num) |>.hasDerivAt
  have hd_d : HasDerivAt (deriv m) (deriv (deriv m) s) s :=
    (((hm.deriv_of_isOpen isOpen_Ioo (by norm_num)) s hs).contDiffAt
      (Ioo_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero |>.hasDerivAt
  have hdiff : DifferentiableAt ℝ (fun y ↦ deriv m y / m y) s :=
    hd_d.differentiableAt.div hm_d.differentiableAt (hm_pos s hs).ne'
  have hnonpos := antitone_deriv_nonpos_of_Ioo hs hanti.antitoneOn hdiff
  have hval : HasDerivAt (fun y ↦ deriv m y / m y)
      ((deriv (deriv m) s * m s - deriv m s * deriv m s) / m s ^ 2) s :=
    (hd_d.fun_div hm_d (hm_pos s hs).ne').congr_deriv (by ring)
  rw [hval.deriv] at hnonpos
  have hms : 0 < m s := hm_pos s hs
  have hds : 0 < deriv m s := hd_pos s hs
  have hnum : deriv (deriv m) s * m s - deriv m s * deriv m s ≤ 0 := by
    by_contra! hgt
    exact not_lt_of_ge hnonpos (div_pos hgt (sq_pos_of_pos hms))
  rw [div_le_div_iff₀ hds hms]
  linarith

/-- For `C²` functions `m₁, m₂` on `Set.Ioo (0 : ℝ) 1` with `0 < mᵢ`, `0 < deriv mᵢ`,
`0 ≤ deriv (deriv mᵢ)` on `Set.Ioo (0 : ℝ) 1`, and `HasC4Star mᵢ` (without requiring `C³`
smoothness), the pointwise product `fun s ↦ m₁ s * m₂ s` satisfies `HasC4Star`. -/
theorem hasC4Star_mul_of_nonneg_secondDeriv {m₁ m₂ : ℝ → ℝ}
    (hm₁ : ContDiffOn ℝ 2 m₁ (Set.Ioo 0 1)) (hm₂ : ContDiffOn ℝ 2 m₂ (Set.Ioo 0 1))
    (hm₁_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < m₁ s)
    (hm₂_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < m₂ s)
    (hd₁_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv m₁ s)
    (hd₂_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv m₂ s)
    (hdd₁_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv m₁) s)
    (hdd₂_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv m₂) s)
    (hc₁ : HasC4Star m₁) (hc₂ : HasC4Star m₂) :
    HasC4Star (fun s ↦ m₁ s * m₂ s) := by
  have hm_deriv1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m₁ (deriv m₁ s) s := fun s hs ↦
    ((hm₁ s hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt (by norm_num) |>.hasDerivAt
  have hm_deriv2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m₂ (deriv m₂ s) s := fun s hs ↦
    ((hm₂ s hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt (by norm_num) |>.hasDerivAt
  have hd_deriv1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv m₁) (deriv (deriv m₁) s) s :=
    fun s hs ↦ (((hm₁.deriv_of_isOpen isOpen_Ioo (by norm_num)) s hs).contDiffAt
      (Ioo_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero |>.hasDerivAt
  have hd_deriv2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv m₂) (deriv (deriv m₂) s) s :=
    fun s hs ↦ (((hm₂.deriv_of_isOpen isOpen_Ioo (by norm_num)) s hs).contDiffAt
      (Ioo_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero |>.hasDerivAt
  have hmul_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun y ↦ m₁ y * m₂ y) s = deriv m₁ s * m₂ s + m₁ s * deriv m₂ s := fun s hs ↦
    ((hm_deriv1 s hs).fun_mul (hm_deriv2 s hs)).deriv
  have hmul_deriv2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (fun y ↦ m₁ y * m₂ y)) s =
        deriv (deriv m₁) s * m₂ s + 2 * deriv m₁ s * deriv m₂ s + m₁ s * deriv (deriv m₂) s := by
    intro s hs
    have hev : deriv (fun y ↦ m₁ y * m₂ y) =ᶠ[𝓝 s]
        fun y ↦ deriv m₁ y * m₂ y + m₁ y * deriv m₂ y := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      exact hmul_deriv y hy
    have hd : HasDerivAt (fun y ↦ deriv m₁ y * m₂ y + m₁ y * deriv m₂ y)
        ((deriv (deriv m₁) s * m₂ s + deriv m₁ s * deriv m₂ s) +
          (deriv m₁ s * deriv m₂ s + m₁ s * deriv (deriv m₂) s)) s :=
      ((hd_deriv1 s hs).fun_mul (hm_deriv2 s hs)).add ((hm_deriv1 s hs).fun_mul (hd_deriv2 s hs))
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    ring
  rw [hasC4Star_iff]
  refine ⟨?_, ?_⟩
  · have hsum_anti : StrictAntiOn (fun s ↦ deriv m₁ s / m₁ s + deriv m₂ s / m₂ s) (Set.Ioo 0 1) :=
      hc₁.strictAntiOn_deriv_div.add hc₂.strictAntiOn_deriv_div
    refine hsum_anti.congr ?_
    intro s hs
    have hm1 : m₁ s ≠ 0 := (hm₁_pos s hs).ne'
    have hm2 : m₂ s ≠ 0 := (hm₂_pos s hs).ne'
    dsimp only
    rw [hmul_deriv s hs]
    field_simp
  · have hv_le_u₁ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv m₁) s / deriv m₁ s ≤ deriv m₁ s / m₁ s := fun s hs ↦
      deriv_deriv_div_deriv_le_deriv_div_of_anti hm₁ hm₁_pos hd₁_pos hc₁.strictAntiOn_deriv_div hs
    have hv_le_u₂ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv m₂) s / deriv m₂ s ≤ deriv m₂ s / m₂ s := fun s hs ↦
      deriv_deriv_div_deriv_le_deriv_div_of_anti hm₂ hm₂_pos hd₂_pos hc₂.strictAntiOn_deriv_div hs
    have hrew : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv (fun y ↦ m₁ y * m₂ y)) s / deriv (fun y ↦ m₁ y * m₂ y) s =
          ((deriv m₁ s / m₁ s) * (deriv (deriv m₁) s / deriv m₁ s) +
            2 * (deriv m₁ s / m₁ s) * (deriv m₂ s / m₂ s) +
            (deriv m₂ s / m₂ s) * (deriv (deriv m₂) s / deriv m₂ s)) /
            (deriv m₁ s / m₁ s + deriv m₂ s / m₂ s) := by
      intro s hs
      have hm1 : m₁ s ≠ 0 := (hm₁_pos s hs).ne'
      have hm2 : m₂ s ≠ 0 := (hm₂_pos s hs).ne'
      have hd1 : deriv m₁ s ≠ 0 := (hd₁_pos s hs).ne'
      have hd2 : deriv m₂ s ≠ 0 := (hd₂_pos s hs).ne'
      have hden_pos : 0 < deriv m₁ s * m₂ s + m₁ s * deriv m₂ s :=
        add_pos (mul_pos (hd₁_pos s hs) (hm₂_pos s hs)) (mul_pos (hm₁_pos s hs) (hd₂_pos s hs))
      have hsum_pos : 0 < deriv m₁ s / m₁ s + deriv m₂ s / m₂ s :=
        add_pos (div_pos (hd₁_pos s hs) (hm₁_pos s hs)) (div_pos (hd₂_pos s hs) (hm₂_pos s hs))
      rw [hmul_deriv s hs, hmul_deriv2 s hs]
      field_simp [hm1, hm2, hd1, hd2, hden_pos.ne', hsum_pos.ne']
    intro x hx y hy hxy
    dsimp only
    rw [hrew x hx, hrew y hy]
    exact four_var_ratio_lt
      (div_pos (hd₁_pos y hy) (hm₁_pos y hy)) (hc₁.strictAntiOn_deriv_div hx hy hxy)
      (div_pos (hd₂_pos y hy) (hm₂_pos y hy)) (hc₂.strictAntiOn_deriv_div hx hy hxy)
      (div_nonneg (hdd₁_nonneg y hy) (hd₁_pos y hy).le)
      (hc₁.strictAntiOn_deriv_deriv_div_deriv hx hy hxy)
      (div_nonneg (hdd₂_nonneg y hy) (hd₂_pos y hy).le)
      (hc₂.strictAntiOn_deriv_deriv_div_deriv hx hy hxy)
      (hv_le_u₁ y hy) (hv_le_u₂ y hy)

/-- Pointwise multiplication preserves the mobility class `ℳ`. -/
theorem IsMobilityClass.mul {m₁ m₂ : ℝ → ℝ}
    (hm₁ : IsMobilityClass m₁) (hm₂ : IsMobilityClass m₂) :
    IsMobilityClass (fun s ↦ m₁ s * m₂ s) := by
  have hc₁ := hm₁.isConvexMobility
  have hc₂ := hm₂.isConvexMobility
  have hconv : IsConvexMobility (fun s ↦ m₁ s * m₂ s) := isConvexMobility_mul hc₁ hc₂
  have hc4star : HasC4Star (fun s ↦ m₁ s * m₂ s) :=
    hasC4Star_mul_of_nonneg_secondDeriv hc₁.contDiffOn_two_Ioo hc₂.contDiffOn_two_Ioo
      (fun s hs ↦ hc₁.pos_of_mem_Ioo hs) (fun s hs ↦ hc₂.pos_of_mem_Ioo hs)
      (fun s hs ↦ hc₁.deriv_pos_of_mem_Ioo hs) (fun s hs ↦ hc₂.deriv_pos_of_mem_Ioo hs)
      (fun s hs ↦ (hc₁.deriv_deriv_pos_of_mem_Ioo hs).le)
      (fun s hs ↦ (hc₂.deriv_deriv_pos_of_mem_Ioo hs).le)
      hm₁.hasC4Star hm₂.hasC4Star
  exact (isMobilityClass_iff _).2 ⟨hconv, hc4star.strictAntiOn_deriv_deriv_div_deriv⟩

/-- Positive scalar multiplication preserves the mobility class `ℳ`. -/
theorem IsMobilityClass.const_mul {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ} (hm : IsMobilityClass m) :
    IsMobilityClass (fun s ↦ c * m s) := by
  refine (isMobilityClass_iff _).2 ⟨isConvexMobility_const_mul hm.isConvexMobility hc, ?_⟩
  have h1 : deriv (fun y ↦ c * m y) = fun y ↦ c * deriv m y := by
    ext y
    exact deriv_const_mul_field c
  have hratio : ∀ s, deriv (deriv (fun y ↦ c * m y)) s / deriv (fun y ↦ c * m y) s =
      deriv (deriv m) s / deriv m s := by
    intro s
    rw [h1, deriv_const_mul_field c]
    exact mul_div_mul_left _ _ hc.ne'
  intro x hx y hy hxy
  dsimp only
  rw [hratio x, hratio y]
  exact hm.strictAntiOn_deriv_deriv_div_deriv hx hy hxy

/-- Non-vacuity witness showing that the hypotheses of `hasC4Star_mul_of_nonneg_secondDeriv` are
jointly satisfiable (witnessed by `s ↦ s ^ (2 : ℝ)` and `s ↦ s ^ (3 : ℝ)`). -/
theorem exists_witness_hasC4Star_mul :
    ∃ m₁ m₂ : ℝ → ℝ,
      ContDiffOn ℝ 2 m₁ (Set.Ioo 0 1) ∧ ContDiffOn ℝ 2 m₂ (Set.Ioo 0 1) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < m₁ s) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < m₂ s) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv m₁ s) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv m₂ s) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv m₁) s) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv m₂) s) ∧
      HasC4Star m₁ ∧ HasC4Star m₂ := by
  have hpow : ∀ {a : ℝ}, 1 < a → IsMobilityClass (fun s : ℝ ↦ s ^ a) := fun ha ↦ by
    simpa only [one_mul] using isMobilityClass_const_mul_rpow one_pos ha
  have hm₁ : IsMobilityClass (fun s : ℝ ↦ s ^ (2 : ℝ)) := hpow (by norm_num)
  have hm₂ : IsMobilityClass (fun s : ℝ ↦ s ^ (3 : ℝ)) := hpow (by norm_num)
  exact ⟨fun s ↦ s ^ (2 : ℝ), fun s ↦ s ^ (3 : ℝ),
    hm₁.isConvexMobility.contDiffOn_two_Ioo, hm₂.isConvexMobility.contDiffOn_two_Ioo,
    fun s hs ↦ hm₁.isConvexMobility.pos_of_mem_Ioo hs,
    fun s hs ↦ hm₂.isConvexMobility.pos_of_mem_Ioo hs,
    fun s hs ↦ hm₁.isConvexMobility.deriv_pos_of_mem_Ioo hs,
    fun s hs ↦ hm₂.isConvexMobility.deriv_pos_of_mem_Ioo hs,
    fun s hs ↦ (hm₁.isConvexMobility.deriv_deriv_pos_of_mem_Ioo hs).le,
    fun s hs ↦ (hm₂.isConvexMobility.deriv_deriv_pos_of_mem_Ioo hs).le,
    hm₁.hasC4Star, hm₂.hasC4Star⟩

end ClosureUnderMul

end

end Papers.arxiv_2303_16803

end
