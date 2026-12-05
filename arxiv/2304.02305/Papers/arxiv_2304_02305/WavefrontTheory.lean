module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2304_02305.BVPSubproblems
public import Papers.arxiv_2304_02305.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02305.WavefrontBackward
import Papers.arxiv_2304_02305.WavefrontForward

/-!
# General Wavefront Solvability and Explicit Speed Criteria

Combines the forward reduction (`WavefrontForward`), the backward reduction (`WavefrontBackward`),
and the singular BVP threshold analysis (`BVPSubproblems`) to establish the general wavefront
solvability theorem, the slope-cone continuum of wavefront profiles, explicit necessary and
sufficient conditions for wavefront existence, and sign criteria for admissible wave speeds.

## Main declarations

- `mem_admissibleSpeeds_of_mem_Ioo`, `exists_wavefront_family_of_mem_Ioo`,
  `admissibleSpeeds_subset_Icc`, `admissibleSpeeds_eq_empty_of_gt`:
  general solvability criterion `c₁ < c₀`, continuum slope-cone family at each speed `c ∈ (c₁, c₀)`,
  and non-existence for `c₀ < c₁`.
- `piecewiseLinearConcave`, `sInf_diffQuot_piecewiseLinearConcave`,
  `sSup_diffQuot_piecewiseLinearConcave`, `exists_wavefronts_of_strictConcaveOn_mul`:
  threshold-shift mechanism for concave convection with large drift amplitude.
- `necessary_condition_wavefronts`, `necessary_condition_deriv_gap`,
  `necessary_condition_diffQuot_gap`: explicit necessary conditions for wavefront existence.
- `sufficient_condition_wavefronts`, `admissibleSpeeds_subset_Ioi_of_cond`,
  `admissibleSpeeds_subset_Iio_of_cond`: explicit sufficient condition ensuring `J` is a nonempty
  bounded interval, and criteria forcing all admissible speeds to be positive or negative.
- `admissibleSpeeds_eq_empty_or_pos_of_cond`: criterion ensuring either no wavefronts or at least
  one strictly positive admissible speed.

## Source correspondence

Formalizes the main theorems of Section 3 (`\label{s:tools}`) of `BCM5-arxiv-april2023.tex`
(`arXiv:2304.02305`):
- Theorem `\ref{t:solvability}` and slope-cone remark: `mem_admissibleSpeeds_of_mem_Ioo`,
  `exists_wavefront_family_of_mem_Ioo`, `admissibleSpeeds_subset_Icc`,
  `admissibleSpeeds_eq_empty_of_gt`.
- Remark `\ref{r:exw-fconcave}`: `piecewiseLinearConcave`,
  `sInf_diffQuot_piecewiseLinearConcave`, `sSup_diffQuot_piecewiseLinearConcave`,
  `exists_wavefronts_of_strictConcaveOn_mul`.
- Corollary `\ref{nec}` (`\eqref{nec0}`, `\eqref{nec1}`, `\eqref{nec2}`):
  `necessary_condition_wavefronts`, `necessary_condition_deriv_gap`,
  `necessary_condition_diffQuot_gap`.
- Corollary `\ref{t:CS}` (`\eqref{e:ssigma}`, `\eqref{e:positive speeds}`,
  `\eqref{e:negative speeds}`): `sufficient_condition_wavefronts`,
  `admissibleSpeeds_subset_Ioi_of_cond`, `admissibleSpeeds_subset_Iio_of_cond`.
- Lemma `\ref{l:sooof}` (`\eqref{e:c>0}`): `admissibleSpeeds_eq_empty_or_pos_of_cond`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2304_02305

/-- If `c ∈ (c₁, c₀)`, then `c` is an admissible wavefront speed. -/
theorem mem_admissibleSpeeds_of_mem_Ioo {α γ β c : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hc : c ∈ Ioo (speedC1 γ β f D g) (speedC0 α γ f D g)) :
    c ∈ admissibleSpeeds f D g := by
  obtain ⟨z, hz⟩ := exists_isSingularBVP_of_mem_Ioo hfb hc
  obtain ⟨φ, hφ, _, _⟩ := exists_isWavefront_of_isSingularBVP hfb hz
  exact mem_admissibleSpeeds.mpr ⟨φ, hφ⟩

/-- Slope-cone family of wavefronts: for every speed `c ∈ (c₁, c₀)`, there exists `λ_c < 0` such
that for every slope `λ ∈ [λ_c, 0)`, there is a decreasing wavefront `φ` with speed `c`,
`φ 0 = γ`, and `deriv φ 0 = λ`. -/
theorem exists_wavefront_family_of_mem_Ioo {α γ β c : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hc : c ∈ Ioo (speedC1 γ β f D g) (speedC0 α γ f D g)) :
    ∃ lamC < 0, ∀ lam ∈ Ico lamC 0,
      ∃ φ, IsWavefront f D g c φ ∧ φ 0 = γ ∧ deriv φ 0 = lam := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hDγ : D γ < 0 := h.2.2.2.2.2.2.2.1 γ ⟨h.2.1, h.2.2.1⟩
  obtain ⟨M, hM, hcont⟩ := exists_isSingularBVP_continuum_of_mem_Ioo hfb hc
  refine ⟨M / D γ, div_neg_of_pos_of_neg hM hDγ, fun lam hlam ↦ ?_⟩
  have hy_pos : 0 < lam * D γ := mul_pos_of_neg_of_neg hlam.2 hDγ
  have hy_le : lam * D γ ≤ M := by
    have hmul := mul_le_mul_of_nonpos_right hlam.1 hDγ.le
    rwa [div_mul_cancel₀ M hDγ.ne] at hmul
  obtain ⟨z, hz, hzγ⟩ := hcont (lam * D γ) ⟨hy_pos, hy_le⟩
  obtain ⟨φ, hφ, hφ0, hφ'0⟩ := exists_isWavefront_of_isSingularBVP hfb hz
  exact ⟨φ, hφ, hφ0, by rw [hφ'0, hzγ, mul_div_cancel_right₀ lam hDγ.ne]⟩

/-- Every admissible wavefront speed lies in the closed threshold interval `[c₁, c₀]`. -/
theorem admissibleSpeeds_subset_Icc {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    admissibleSpeeds f D g ⊆ Icc (speedC1 γ β f D g) (speedC0 α γ f D g) := fun _ hc ↦ by
  obtain ⟨φ, hφ⟩ := mem_admissibleSpeeds.mp hc
  obtain ⟨z, hz⟩ := hφ.exists_isSingularBVP hfb
  exact isSingularBVP_speed_mem_Icc hfb hz

/-- If `c₀ < c₁`, then no decreasing wavefront exists for any wave speed. -/
theorem admissibleSpeeds_eq_empty_of_gt {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hgt : speedC0 α γ f D g < speedC1 γ β f D g) :
    admissibleSpeeds f D g = ∅ := by
  ext c; simp only [mem_empty_iff_false, iff_false]
  intro hc
  have hmem := admissibleSpeeds_subset_Icc hfb hc
  linarith [hmem.1, hmem.2]

/-- General necessary condition for the existence of decreasing wavefronts. -/
theorem necessary_condition_wavefronts {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hne : (admissibleSpeeds f D g).Nonempty) :
    max (sSup (diffQuot f β '' Icc γ 1)) (deriv f β + 2 * Real.sqrt (deriv D β * g β)) ≤
      min (sInf (diffQuot f α '' Icc 0 γ)) (deriv f α - 2 * Real.sqrt (deriv D α * g α)) := by
  obtain ⟨c, hc⟩ := hne
  have hmem := admissibleSpeeds_subset_Icc hfb hc
  exact (max_sSup_le_speedC1 hfb).trans ((hmem.1.trans hmem.2).trans (speedC0_le_min_sInf hfb))

/-- Necessary derivative-gap condition for the existence of decreasing wavefronts. -/
theorem necessary_condition_deriv_gap {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hne : (admissibleSpeeds f D g).Nonempty) :
    2 * Real.sqrt (deriv D α * g α) + 2 * Real.sqrt (deriv D β * g β) ≤
      deriv f α - deriv f β := by
  have hnec := necessary_condition_wavefronts hfb hne
  have hle : deriv f β + 2 * Real.sqrt (deriv D β * g β) ≤
      deriv f α - 2 * Real.sqrt (deriv D α * g α) :=
    (le_max_right _ _).trans (hnec.trans (min_le_right _ _))
  linarith

/-- Necessary difference-quotient gap condition for the existence of decreasing wavefronts. -/
theorem necessary_condition_diffQuot_gap {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hne : (admissibleSpeeds f D g).Nonempty) :
    0 ≤ sInf (diffQuot f α '' Icc 0 γ) - sSup (diffQuot f β '' Icc γ 1) := by
  have hnec := necessary_condition_wavefronts hfb hne
  have hle : sSup (diffQuot f β '' Icc γ 1) ≤ sInf (diffQuot f α '' Icc 0 γ) :=
    (le_max_left _ _).trans (hnec.trans (min_le_left _ _))
  linarith

/-- Explicit sufficient condition ensuring that decreasing wavefronts exist and that the set of
admissible speeds is a nonempty bounded interval. -/
theorem sufficient_condition_wavefronts {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcond :
      2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α φ)) '' Icc 0 γ) +
        2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) β φ)) '' Icc γ 1) <
        sInf (diffQuot f α '' Icc 0 γ) - sSup (diffQuot f β '' Icc γ 1)) :
    (admissibleSpeeds f D g).Nonempty ∧ (admissibleSpeeds f D g).OrdConnected ∧
      Bornology.IsBounded (admissibleSpeeds f D g) := by
  have hlt : speedC1 γ β f D g < speedC0 α γ f D g :=
    speedC1_lt_speedC0_of_upperBound_lt_lowerBound hfb (by
      rw [upperBoundGamma1_def, lowerBound0Gamma_def]; linarith)
  have hsub := admissibleSpeeds_subset_Icc hfb
  refine ⟨⟨(speedC1 γ β f D g + speedC0 α γ f D g) / 2,
      mem_admissibleSpeeds_of_mem_Ioo hfb ⟨by linarith, by linarith⟩⟩,
    ⟨fun x hx y hy z hz ↦ ?_⟩,
    (Metric.isBounded_Icc (speedC1 γ β f D g) (speedC0 α γ f D g)).subset hsub⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hxz
  · exact hx
  · rcases eq_or_lt_of_le hz.2 with rfl | hzy
    · exact hy
    · exact mem_admissibleSpeeds_of_mem_Ioo hfb
        ⟨(hsub hx).1.trans_lt hxz, hzy.trans_le (hsub hy).2⟩

/-- Explicit criterion forcing every admissible wavefront speed to be strictly positive. -/
theorem admissibleSpeeds_subset_Ioi_of_cond {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hpos : 0 < max (sSup (diffQuot f β '' Icc γ 1))
      (deriv f β + 2 * Real.sqrt (deriv D β * g β))) :
    admissibleSpeeds f D g ⊆ Ioi 0 := fun _ hc ↦
  hpos.trans_le ((max_sSup_le_speedC1 hfb).trans (admissibleSpeeds_subset_Icc hfb hc).1)

/-- Explicit criterion forcing every admissible wavefront speed to be strictly negative. -/
theorem admissibleSpeeds_subset_Iio_of_cond {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hneg : min (sInf (diffQuot f α '' Icc 0 γ))
      (deriv f α - 2 * Real.sqrt (deriv D α * g α)) < 0) :
    admissibleSpeeds f D g ⊆ Iio 0 := fun _ hc ↦
  ((admissibleSpeeds_subset_Icc hfb hc).2.trans (speedC0_le_min_sInf hfb)).trans_lt hneg

/-- If `2 sup_{[0, γ]} √(Δ(D g, α)) < inf_{[0, γ]} δ(f, α)`, then either no wavefront exists or
there exists a strictly positive admissible wavefront speed. -/
theorem admissibleSpeeds_eq_empty_or_pos_of_cond {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcond :
      2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α φ)) '' Icc 0 γ) <
        sInf (diffQuot f α '' Icc 0 γ)) :
    admissibleSpeeds f D g = ∅ ∨ (admissibleSpeeds f D g ∩ Ioi 0).Nonempty := by
  by_cases hemp : admissibleSpeeds f D g = ∅
  · exact Or.inl hemp
  · right
    obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hmem := admissibleSpeeds_subset_Icc hfb hc
    have hc0_pos : 0 < speedC0 α γ f D g :=
      (show 0 < lowerBound0Gamma α γ f D g by rw [lowerBound0Gamma_def]; linarith).trans_le
        (lowerBound0Gamma_le_speedC0 hfb)
    rcases eq_or_lt_of_le (hmem.1.trans hmem.2) with heq | hlt
    · exact ⟨c, hc, Set.mem_Ioi.mpr (by linarith [hmem.1, hmem.2])⟩
    · let c' : ℝ := (max (speedC1 γ β f D g) 0 + speedC0 α γ f D g) / 2
      have hmax_lt : max (speedC1 γ β f D g) 0 < speedC0 α γ f D g := max_lt hlt hc0_pos
      refine ⟨c', mem_admissibleSpeeds_of_mem_Ioo hfb ⟨?_, ?_⟩, Set.mem_Ioi.mpr ?_⟩
      · dsimp [c']; linarith [le_max_left (speedC1 γ β f D g) 0]
      · dsimp [c']; linarith
      · dsimp [c']; linarith [le_max_right (speedC1 γ β f D g) 0]

/-- Piecewise-linear concave convection prototype `f_λ(u) = λ u` for `u ≤ γ` and
`f_λ(u) = -λ (u - 2 γ)` for `u > γ`, shifting lower threshold bounds by `+λ` and upper threshold
bounds by `-λ`. -/
def piecewiseLinearConcave (γ lam u : ℝ) : ℝ :=
  if u ≤ γ then lam * u else -lam * (u - 2 * γ)

/-- Definitional unfolding of `piecewiseLinearConcave`. -/
lemma piecewiseLinearConcave_def (γ lam u : ℝ) :
    piecewiseLinearConcave γ lam u = if u ≤ γ then lam * u else -lam * (u - 2 * γ) := by
  rfl

/-- For `0 < α < γ`, the difference quotient of `piecewiseLinearConcave γ lam` at `α` is
identically `lam` on `[0, γ]`, so its infimum over `[0, γ]` equals `lam`. -/
theorem sInf_diffQuot_piecewiseLinearConcave {α γ : ℝ} (h0α : 0 < α) (hαγ : α < γ) (lam : ℝ) :
    sInf (diffQuot (piecewiseLinearConcave γ lam) α '' Icc 0 γ) = lam := by
  have hval : ∀ u ∈ Icc (0 : ℝ) γ, diffQuot (piecewiseLinearConcave γ lam) α u = lam := by
    intro u hu
    by_cases huα : u = α
    · subst huα
      rw [diffQuot_self]
      have hev : piecewiseLinearConcave γ lam =ᶠ[𝓝 u] fun x ↦ lam * x := by
        filter_upwards [Iio_mem_nhds hαγ] with x hx
        simp [piecewiseLinearConcave_def, le_of_lt hx]
      rw [hev.deriv_eq]
      simp
    · rw [diffQuot_of_ne _ huα]
      simp only [piecewiseLinearConcave_def, hu.2, hαγ.le, ↓reduceIte]
      have hne : u - α ≠ 0 := sub_ne_zero.mpr huα
      field_simp [hne]
  have himg : diffQuot (piecewiseLinearConcave γ lam) α '' Icc 0 γ = {lam} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_singleton_iff.mpr (hval u hu)
    · intro hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨α, ⟨h0α.le, hαγ.le⟩, hval α ⟨h0α.le, hαγ.le⟩⟩
  rw [himg, csInf_singleton]

/-- For `γ < β < 1`, the difference quotient of `piecewiseLinearConcave γ lam` at `β` is
identically `-lam` on `[γ, 1]`, so its supremum over `[γ, 1]` equals `-lam`. -/
theorem sSup_diffQuot_piecewiseLinearConcave {γ β : ℝ} (hγβ : γ < β) (hβ1 : β < 1) (lam : ℝ) :
    sSup (diffQuot (piecewiseLinearConcave γ lam) β '' Icc γ 1) = -lam := by
  have hbranch : ∀ u : ℝ, γ ≤ u → piecewiseLinearConcave γ lam u = -lam * (u - 2 * γ) := by
    intro u hu
    rw [piecewiseLinearConcave_def]
    split_ifs with hle
    · have heq : u = γ := le_antisymm hle hu
      subst heq; ring
    · rfl
  have hval : ∀ u ∈ Icc γ 1, diffQuot (piecewiseLinearConcave γ lam) β u = -lam := by
    intro u hu
    by_cases huβ : u = β
    · subst huβ
      rw [diffQuot_self]
      have hev : piecewiseLinearConcave γ lam =ᶠ[𝓝 u] fun x ↦ -lam * (x - 2 * γ) := by
        filter_upwards [Ioi_mem_nhds hγβ] with x hx
        exact hbranch x (le_of_lt hx)
      rw [hev.deriv_eq]
      simp
    · rw [diffQuot_of_ne _ huβ, hbranch u hu.1, hbranch β hγβ.le]
      have hne : u - β ≠ 0 := sub_ne_zero.mpr huβ
      field_simp [hne]
      ring
  have himg : diffQuot (piecewiseLinearConcave γ lam) β '' Icc γ 1 = {-lam} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_singleton_iff.mpr (hval u hu)
    · intro hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨β, ⟨hγβ.le, hβ1.le⟩, hval β ⟨hγβ.le, hβ1.le⟩⟩
  rw [himg, csSup_singleton]

/-- Smooth `C¹` counterpart of the concave threshold-shift argument: for any `C¹` strictly concave
convective profile `f` on `[0, 1]`, scaling `f` by a sufficiently large amplitude `lam > 0`
satisfies `c₁ < c₀` and yields decreasing wavefronts. -/
theorem exists_wavefronts_of_strictConcaveOn_mul {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) f) :
    ∃ Λ > 0, ∀ lam > Λ,
      speedC1 γ β (fun u ↦ lam * f u) D g < speedC0 α γ (fun u ↦ lam * f u) D g ∧
      (admissibleSpeeds (fun u ↦ lam * f u) D g).Nonempty := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1
  have hαγ : α < γ := h.2.1
  have hγβ : γ < β := h.2.2.1
  have hβ1 : β < 1 := h.2.2.2.1
  have hf_cd : ContDiffOn ℝ 1 f (Icc 0 1) := h.2.2.2.2.1
  have hgap : 0 < sInf (diffQuot f α '' Icc 0 γ) - sSup (diffQuot f β '' Icc γ 1) :=
    sInf_diffQuot_sub_sSup_diffQuot_pos_of_strictConcaveOn h0α hαγ hγβ hβ1 hf_cd hconc
  set gap : ℝ := sInf (diffQuot f α '' Icc 0 γ) - sSup (diffQuot f β '' Icc γ 1)
  set rhs : ℝ :=
    2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α φ)) '' Icc 0 γ) +
      2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) β φ)) '' Icc γ 1)
  refine ⟨max 1 (rhs / gap), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hlam
  have hlam_gt : rhs / gap < lam := lt_of_le_of_lt (le_max_right _ _) hlam
  have hfb_lam : IsForwardBackwardBistable α γ β (fun u ↦ lam * f u) D g := by
    rw [isForwardBackwardBistable_iff]
    exact ⟨h0α, hαγ, hγβ, hβ1, contDiffOn_const.mul hf_cd, h.2.2.2.2.2⟩
  have hconc_lam : StrictConcaveOn ℝ (Icc 0 1) (fun u ↦ lam * f u) := by
    refine ⟨hconc.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hxy_lt := hconc.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hxy_lt ⊢
    nlinarith
  have hgap_lam :
      sInf (diffQuot (fun u ↦ lam * f u) α '' Icc 0 γ) -
        sSup (diffQuot (fun u ↦ lam * f u) β '' Icc γ 1) = lam * gap := by
    rw [sInf_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 (contDiffOn_const.mul hf_cd) hconc_lam,
      sSup_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 (contDiffOn_const.mul hf_cd) hconc_lam,
      diffQuot_of_ne _ (ne_of_gt hαγ), diffQuot_of_ne _ (ne_of_lt hγβ)]
    dsimp only [gap]
    rw [sInf_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf_cd hconc,
      sSup_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf_cd hconc,
      diffQuot_of_ne _ (ne_of_gt hαγ), diffQuot_of_ne _ (ne_of_lt hγβ)]
    have h1 : γ - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hαγ)
    have h2 : γ - β ≠ 0 := sub_ne_zero.mpr (ne_of_lt hγβ)
    field_simp [h1, h2]
  have hrhs_lt : rhs < sInf (diffQuot (fun u ↦ lam * f u) α '' Icc 0 γ) -
      sSup (diffQuot (fun u ↦ lam * f u) β '' Icc γ 1) := by
    rw [hgap_lam]
    exact (div_lt_iff₀ hgap).mp hlam_gt
  refine ⟨speedC1_lt_speedC0_of_upperBound_lt_lowerBound hfb_lam (by
      rw [upperBoundGamma1_def, lowerBound0Gamma_def]
      dsimp only [rhs] at hrhs_lt
      linarith),
    (sufficient_condition_wavefronts hfb_lam hrhs_lt).1⟩

end Papers.arxiv_2304_02305

end
