module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Attractor for minimal
   iterated function systems", arXiv:2303.12349, https://arxiv.org/abs/2303.12349. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2303_12349.MinimalAttractor
public import Papers.arxiv_2303_12349.Shadowing

import PaperLib.Dynamics.Circle.ExpandingMap
import PaperLib.Dynamics.Torus.KroneckerClosure

/-!
# Concrete Minimal Iterated Function Systems on the Unit Interval and the Circle

Combined shadowing corollary for forward minimal iterated function systems admitting a generator
with a metric attracting fixed point, together with complete formalizations of the concrete
interval and circle examples from Section 2 of Aliasghar Sarizadeh, *Attractor for minimal iterated
function systems* (`arXiv:2303.12349v1`, *Collectanea Mathematica*,
DOI `10.1007/s13348-023-00422-8`).

## Main declarations

- `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_of_isForwardMinimalIFS`: combined consequence
  of whole-space attraction, hyperspace equicontinuity, and Hutchinson shadowing for forward minimal
  finite continuous IFSs admitting a generator with a metric attracting fixed point.
- `Papers.arxiv_2303_12349.iglesiasPortelaThirdMap`,
  `Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_iglesiasPortelaUnitIFS_zero`,
  `Papers.arxiv_2303_12349.isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_of_pos`,
  `Papers.arxiv_2303_12349.isIFSSensitivePt_iglesiasPortelaUnitIFS_zero`,
  `Papers.arxiv_2303_12349.not_isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_zero`,
  `Papers.arxiv_2303_12349.not_isSensitiveIFS_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.not_isEquicontinuousIFS_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.isIFSAttractor_iglesiasPortelaUnitIFS_top`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.equicontinuousAt_singleton_zero_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.exists_iglesiasPortela_intervalIFS_witness`: the Iglesias--Portela
  3-branch IFS on `unitInterval`, which is forward minimal, neither sensitive nor equicontinuous
  (equicontinuous on $(0, 1]$ and sensitive at $0$), yet induces a globally equicontinuous
  Hutchinson operator with whole-space attractor and shadowing.
- `Papers.arxiv_2303_12349.northSouthLift`,
  `Papers.arxiv_2303_12349.hasDerivAt_northSouthLift`,
  `Papers.arxiv_2303_12349.deriv_northSouthLift_zero`,
  `Papers.arxiv_2303_12349.one_half_lt_deriv_northSouthLift_zero_and_lt_one`,
  `Papers.arxiv_2303_12349.deriv_northSouthLift_half`,
  `Papers.arxiv_2303_12349.one_lt_deriv_northSouthLift_half`,
  `Papers.arxiv_2303_12349.contDiff_northSouthLift`,
  `Papers.arxiv_2303_12349.strictMono_northSouthLift`,
  `Papers.arxiv_2303_12349.surjective_northSouthLift`,
  `Papers.arxiv_2303_12349.northSouthCircleHomeomorph`,
  `Papers.arxiv_2303_12349.coe_northSouthCircleHomeomorph`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_symm_northSouthCircleHomeomorph_half`,
  `Papers.arxiv_2303_12349.tendsto_iterate_northSouthCircleHomeomorph_of_ne_half`:
  explicit $C^\infty$ north--south diffeomorphism lift on $\mathbb{R}$ with multipliers
  $3 / 4 \in (1 / 2, 1)$ at $0$ and $5 / 4 > 1$ at $1 / 2$, its induced homeomorphism on
  `UnitAddCircle`, local attraction and repulsion at the poles, and global convergence to $0$ away
  from the south pole.
- `Papers.arxiv_2303_12349.northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isSensitiveIFS_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.isSensitiveIFS_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.not_isHyperbolicIFS_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.not_isHyperbolicIFS_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isQuasiSymmetricIFS_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isIFSAttractor_northSouthRotTwoIFS_top`,
  `Papers.arxiv_2303_12349.isIFSAttractor_northSouthRotFourIFS_top`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.exists_forwardMinimal_sensitive_circleIFS_attractor_and_shadowing`:
  irrational north--south circle IFSs $\Psi = \{g_1, R_\alpha\}$ and
  $\Phi = \{g_1, g_1^{-1}, R_\alpha, R_\alpha^{-1}\}$ on `UnitAddCircle` with parameter-free
  instantiations at $\alpha = \sqrt{2}$.

## Source correspondence

- Section 1, Theorems A & B (`\label{attfixed}`, lines 185–239):
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_of_isForwardMinimalIFS`.
- Section 2, Example 2.2 (`\label{4.7}`, Figure 1 `ali.jpg`, lines 310–337):
  `Papers.arxiv_2303_12349.iglesiasPortelaThirdMap`,
  `Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_iglesiasPortelaUnitIFS_zero`,
  `Papers.arxiv_2303_12349.isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_of_pos`,
  `Papers.arxiv_2303_12349.isIFSSensitivePt_iglesiasPortelaUnitIFS_zero`,
  `Papers.arxiv_2303_12349.not_isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_zero`,
  `Papers.arxiv_2303_12349.not_isSensitiveIFS_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.not_isEquicontinuousIFS_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.isIFSAttractor_iglesiasPortelaUnitIFS_top`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.equicontinuousAt_singleton_zero_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_iglesiasPortelaUnitIFS`,
  `Papers.arxiv_2303_12349.exists_iglesiasPortela_intervalIFS_witness`.
- Section 2, Example 2.3 (`\label{4.8}`, lines 465–480):
  `Papers.arxiv_2303_12349.northSouthLift`,
  `Papers.arxiv_2303_12349.hasDerivAt_northSouthLift`,
  `Papers.arxiv_2303_12349.deriv_northSouthLift_zero`,
  `Papers.arxiv_2303_12349.one_half_lt_deriv_northSouthLift_zero_and_lt_one`,
  `Papers.arxiv_2303_12349.deriv_northSouthLift_half`,
  `Papers.arxiv_2303_12349.one_lt_deriv_northSouthLift_half`,
  `Papers.arxiv_2303_12349.contDiff_northSouthLift`,
  `Papers.arxiv_2303_12349.strictMono_northSouthLift`,
  `Papers.arxiv_2303_12349.surjective_northSouthLift`,
  `Papers.arxiv_2303_12349.northSouthLiftOrderIso`,
  `Papers.arxiv_2303_12349.northSouthCircleHomeomorph`,
  `Papers.arxiv_2303_12349.coe_northSouthCircleHomeomorph`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_symm_northSouthCircleHomeomorph_half`,
  `Papers.arxiv_2303_12349.tendsto_iterate_northSouthCircleHomeomorph_of_ne_half`,
  `Papers.arxiv_2303_12349.northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isSensitiveIFS_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.isSensitiveIFS_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.not_isHyperbolicIFS_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.not_isHyperbolicIFS_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isQuasiSymmetricIFS_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isIFSAttractor_northSouthRotTwoIFS_top`,
  `Papers.arxiv_2303_12349.isIFSAttractor_northSouthRotFourIFS_top`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_northSouthRotTwoIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_northSouthRotFourIFS`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_northSouthRotTwoIFS_sqrt_two`,
  `Papers.arxiv_2303_12349.isSensitiveIFS_northSouthRotTwoIFS_sqrt_two`,
  `Papers.arxiv_2303_12349.isIFSAttractor_northSouthRotTwoIFS_sqrt_two_top`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_northSouthRotTwoIFS_sqrt_two`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_northSouthRotTwoIFS_sqrt_two`,
  `Papers.arxiv_2303_12349.exists_forwardMinimal_sensitive_circleIFS_attractor_and_shadowing`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_12349

open Set Filter TopologicalSpace Metric Dynamics PaperLib.Dynamics
open scoped NNReal Topology

/-! ### 1. Shadowing consequence for forward minimal IFSs -/

section CombinedShadowing

variable {ι X : Type*}

/-- On a nonempty compact metric space $X$, if a finite continuous IFS $(X, \Phi^+)$ is forward
minimal and some generator admits a metric attracting fixed point, then the Hutchinson operator
`Dynamics.hutchinsonOp` has the shadowing property (`Dynamics.HasShadowing`) on
`NonemptyCompacts X`. -/
theorem hasShadowing_hutchinsonOp_of_isForwardMinimalIFS
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    HasShadowing (hutchinsonOp w hw) :=
  hasShadowing_hutchinsonOp_of_isIFSAttractor_top hw
    (isIFSAttractor_top_of_isForwardMinimalIFS hw hmin hattr)
    (equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS hw hmin hattr)

end CombinedShadowing

/-! ### 2. Iglesias--Portela 3-branch IFS on `unitInterval` -/

section IglesiasPortelaExample

/-- The third piecewise-affine map $f_3(x) = \min(2x, (2x + 1) / 3)$ on `unitInterval` from
Figure 1 (`ali.jpg`) of Sarizadeh, having slope $2$ on $[0, 1 / 4]$ and slope $2 / 3$ on
$[1 / 4, 1]$ and fixing both $0$ and $1$. -/
@[expose] noncomputable def iglesiasPortelaThirdMap (x : unitInterval) : unitInterval :=
  ⟨min (2 * (x : ℝ)) ((2 * (x : ℝ) + 1) / 3),
    le_min (by linarith [x.2.1]) (by linarith [x.2.1]),
    (min_le_right _ _).trans (by linarith [x.2.2])⟩

lemma iglesiasPortelaThirdMap_def : iglesiasPortelaThirdMap = fun x : unitInterval ↦
    ⟨min (2 * (x : ℝ)) ((2 * (x : ℝ) + 1) / 3),
      le_min (by linarith [x.2.1]) (by linarith [x.2.1]),
      (min_le_right _ _).trans (by linarith [x.2.2])⟩ := rfl

@[simp, grind =]
lemma coe_iglesiasPortelaThirdMap_apply (x : unitInterval) :
    (iglesiasPortelaThirdMap x : ℝ) = min (2 * (x : ℝ)) ((2 * (x : ℝ) + 1) / 3) := rfl

@[simp]
lemma iglesiasPortelaThirdMap_zero : iglesiasPortelaThirdMap 0 = 0 := by
  ext
  norm_num [coe_iglesiasPortelaThirdMap_apply]

@[simp]
lemma iglesiasPortelaThirdMap_one : iglesiasPortelaThirdMap 1 = 1 := by
  ext
  norm_num [coe_iglesiasPortelaThirdMap_apply]

/-- Continuity of `Papers.arxiv_2303_12349.iglesiasPortelaThirdMap` on `unitInterval`. -/
theorem continuous_iglesiasPortelaThirdMap : Continuous iglesiasPortelaThirdMap :=
  Continuous.subtype_mk (by fun_prop) _

/-- The Iglesias--Portela 3-branch IFS on `unitInterval` generated by $f_2(x) = x / 2$,
$f_1(x) = (x + 1) / 2$, and $f_3(x) = \min(2x, (2x + 1) / 3)$ from Figure 1 (`ali.jpg`). -/
@[expose] noncomputable def iglesiasPortelaUnitIFS : Fin 3 → unitInterval → unitInterval
  | ⟨0, _⟩ => dyadicUnitIFS 0
  | ⟨1, _⟩ => dyadicUnitIFS 1
  | ⟨2, _⟩ => iglesiasPortelaThirdMap

lemma iglesiasPortelaUnitIFS_def : iglesiasPortelaUnitIFS = fun i : Fin 3 ↦ match i with
    | ⟨0, _⟩ => dyadicUnitIFS 0
    | ⟨1, _⟩ => dyadicUnitIFS 1
    | ⟨2, _⟩ => iglesiasPortelaThirdMap := rfl

@[simp, grind =]
lemma iglesiasPortelaUnitIFS_zero : iglesiasPortelaUnitIFS 0 = dyadicUnitIFS 0 := rfl

@[simp, grind =]
lemma iglesiasPortelaUnitIFS_one : iglesiasPortelaUnitIFS 1 = dyadicUnitIFS 1 := rfl

@[simp, grind =]
lemma iglesiasPortelaUnitIFS_two : iglesiasPortelaUnitIFS 2 = iglesiasPortelaThirdMap := rfl

/-- Every branch of `Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS` is continuous on
`unitInterval`. -/
theorem continuous_iglesiasPortelaUnitIFS (i : Fin 3) : Continuous (iglesiasPortelaUnitIFS i) := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact continuous_dyadicUnitIFS 0
  · exact continuous_dyadicUnitIFS 1
  · exact continuous_iglesiasPortelaThirdMap
  · omega

/-- `Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS` is forward minimal on `unitInterval` because
it contains the minimal dyadic subfamily `Papers.arxiv_2303_12349.dyadicUnitIFS`. -/
theorem isForwardMinimalIFS_iglesiasPortelaUnitIFS :
    IsForwardMinimalIFS iglesiasPortelaUnitIFS :=
  IsForwardMinimalIFS.of_subfamily
    (fun j : Fin 2 ↦ by
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩)
    isForwardMinimalIFS_dyadicUnitIFS

/-- The origin `0 : unitInterval` is a metric attracting fixed point of
`Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS 0`. -/
theorem isMetricAttractingFixedPt_iglesiasPortelaUnitIFS_zero :
    IsMetricAttractingFixedPt (iglesiasPortelaUnitIFS 0) 0 := by
  simpa only [iglesiasPortelaUnitIFS_zero] using isMetricAttractingFixedPt_dyadicUnitIFS_zero

private lemma iglesiasPortelaUnitIFS_gen_interval_ratio (i : Fin 3) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ a' b' : ℝ, 0 < a' ∧ a' ≤ b' ∧ b' ≤ 1 ∧
      iglesiasPortelaUnitIFS i '' {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b} ⊆
        {u : unitInterval | a' ≤ (u : ℝ) ∧ (u : ℝ) ≤ b'} ∧
      (b' - a') / a' ≤ (b - a) / a := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · refine ⟨a / 2, b / 2, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rintro _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      simp only [iglesiasPortelaUnitIFS_zero, coe_dyadicUnitIFS_apply, Fin.val_zero,
        Nat.cast_zero, add_zero, Set.mem_ofPred_eq]
      exact ⟨by linarith, by linarith⟩
    · have hnum : b / 2 - a / 2 = (1 / 2) * (b - a) := by ring
      have hden : a / 2 = (1 / 2) * a := by ring
      rw [hnum, hden, mul_div_mul_left (b - a) a (by norm_num)]
  · refine ⟨(a + 1) / 2, (b + 1) / 2, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rintro _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      simp only [iglesiasPortelaUnitIFS_one, coe_dyadicUnitIFS_apply, Fin.val_one,
        Nat.cast_one, Set.mem_ofPred_eq]
      exact ⟨by linarith, by linarith⟩
    · have hnum : (b + 1) / 2 - (a + 1) / 2 = (1 / 2) * (b - a) := by ring
      have hden : (a + 1) / 2 = (1 / 2) * (a + 1) := by ring
      rw [hnum, hden, mul_div_mul_left (b - a) (a + 1) (by norm_num)]
      exact div_le_div_of_nonneg_left hba ha (by linarith)
  · refine ⟨min (2 * a) ((2 * a + 1) / 3), min (2 * b) ((2 * b + 1) / 3),
      lt_min (by linarith) (by linarith),
      min_le_min (by linarith) (by linarith),
      (min_le_right _ _).trans (by linarith), ?_, ?_⟩
    · rintro _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      simp only [iglesiasPortelaUnitIFS_two, coe_iglesiasPortelaThirdMap_apply, Set.mem_ofPred_eq]
      exact ⟨min_le_min (by linarith) (by linarith), min_le_min (by linarith) (by linarith)⟩
    · rcases le_or_gt a (1 / 4) with haq | haq
      · have ha' : min (2 * a) ((2 * a + 1) / 3) = 2 * a := min_eq_left (by linarith)
        rw [ha']
        calc (min (2 * b) ((2 * b + 1) / 3) - 2 * a) / (2 * a)
            ≤ (2 * (b - a)) / (2 * a) :=
              div_le_div_of_nonneg_right (by linarith [min_le_left (2 * b) ((2 * b + 1) / 3)])
                (by positivity)
          _ = (b - a) / a := mul_div_mul_left (b - a) a two_ne_zero
      · have ha' : min (2 * a) ((2 * a + 1) / 3) = (2 * a + 1) / 3 := min_eq_right (by linarith)
        have hb' : min (2 * b) ((2 * b + 1) / 3) = (2 * b + 1) / 3 := min_eq_right (by linarith)
        rw [ha', hb']
        have hnum : (2 * b + 1) / 3 - (2 * a + 1) / 3 = (1 / 3) * (2 * (b - a)) := by ring
        have hden : (2 * a + 1) / 3 = (1 / 3) * (2 * a + 1) := by ring
        rw [hnum, hden, mul_div_mul_left (2 * (b - a)) (2 * a + 1) (by norm_num)]
        calc (2 * (b - a)) / (2 * a + 1)
            ≤ (2 * (b - a)) / (2 * a) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          _ = (b - a) / a := mul_div_mul_left (b - a) a two_ne_zero

private lemma iglesiasPortelaUnitIFS_step_interval_ratio (k : ℕ) :
    ∀ {φ : unitInterval → unitInterval}, φ ∈ ifsStepSet iglesiasPortelaUnitIFS k →
      ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 →
        ∃ a' b' : ℝ, 0 < a' ∧ a' ≤ b' ∧ b' ≤ 1 ∧
          φ '' {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b} ⊆
            {u : unitInterval | a' ≤ (u : ℝ) ∧ (u : ℝ) ≤ b'} ∧
          (b' - a') / a' ≤ (b - a) / a := by
  induction k with
  | zero =>
    intro φ hφ a b ha hab hb
    rcases mem_ifsStepSet_zero_iff.mp hφ with rfl
    exact ⟨a, b, ha, hab, hb, by simp, le_rfl⟩
  | succ k ih =>
    intro φ hφ a b ha hab hb
    rcases mem_ifsStepSet_succ_iff.mp hφ with ⟨i, ψ, hψ, rfl⟩
    obtain ⟨a₁, b₁, ha₁, ha₁b₁, hb₁, hsub₁, hrat₁⟩ := ih hψ ha hab hb
    obtain ⟨a', b', ha', ha'b', hb', hsub', hrat'⟩ :=
      iglesiasPortelaUnitIFS_gen_interval_ratio i ha₁ ha₁b₁ hb₁
    refine ⟨a', b', ha', ha'b', hb', ?_, hrat'.trans hrat₁⟩
    rw [image_comp]
    exact (image_mono hsub₁).trans hsub'

/-- Every point $x \in (0, 1]$ is an equicontinuous point of
`Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS`, since all three generators contract or preserve
the ratio $(b - a) / a$ on subintervals $[a, b] \subseteq (0, 1]$. -/
theorem isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_of_pos {x : unitInterval}
    (hx : 0 < (x : ℝ)) : IsIFSEquicontinuousPt iglesiasPortelaUnitIFS x := by
  rw [isIFSEquicontinuousPt_iff]
  intro ε hε
  let δ : ℝ := min ((x : ℝ) / 2) (ε * (x : ℝ) / 8)
  have hδ : 0 < δ := lt_min (half_pos hx) (by positivity)
  have hδ_x : δ ≤ (x : ℝ) / 2 := min_le_left _ _
  have hδ_ε : δ ≤ ε * (x : ℝ) / 8 := min_le_right _ _
  let a : ℝ := (x : ℝ) - δ
  let b : ℝ := min 1 ((x : ℝ) + δ)
  have ha : 0 < a := by
    dsimp only [a]
    linarith
  have hx_mem : x ∈ {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b} :=
    ⟨by dsimp only [a]; linarith, le_min x.2.2 (by linarith)⟩
  have hab : a ≤ b := hx_mem.1.trans hx_mem.2
  have hb : b ≤ 1 := min_le_left _ _
  have hba_le : b - a ≤ 2 * δ := by
    dsimp only [a, b]
    linarith [min_le_right (1 : ℝ) ((x : ℝ) + δ)]
  have hrat_lt : (b - a) / a < ε := by
    calc (b - a) / a
        ≤ (2 * δ) / a := div_le_div_of_nonneg_right hba_le ha.le
      _ ≤ (2 * δ) / ((x : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos hx) (by dsimp only [a]; linarith)
      _ = 4 * δ / (x : ℝ) := by rw [div_div_eq_mul_div, show 2 * δ * 2 = 4 * δ by ring]
      _ ≤ 4 * (ε * (x : ℝ) / 8) / (x : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hx.le
      _ = ε / 2 := by
          have h4 : 4 * (ε * (x : ℝ) / 8) = (ε / 2) * (x : ℝ) := by ring
          rw [h4, mul_div_cancel_right₀ (ε / 2) hx.ne']
      _ < ε := half_lt_self hε
  refine ⟨δ, hδ, fun y hy φ hφ ↦ ?_⟩
  have hy_abs : |(y : ℝ) - (x : ℝ)| < δ := hy
  have hy_mem : y ∈ {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b} :=
    ⟨by dsimp only [a]; linarith [(abs_lt.mp hy_abs).1],
      le_min y.2.2 (by linarith [(abs_lt.mp hy_abs).2])⟩
  obtain ⟨k, _, hφk⟩ := mem_ifsSemigroup_iff.mp hφ
  obtain ⟨a', b', ha', ha'b', hb', hsub, hrat⟩ :=
    iglesiasPortelaUnitIFS_step_interval_ratio k hφk ha hab hb
  have hφx : a' ≤ (φ x : ℝ) ∧ (φ x : ℝ) ≤ b' := hsub (mem_image_of_mem φ hx_mem)
  have hφy : a' ≤ (φ y : ℝ) ∧ (φ y : ℝ) ≤ b' := hsub (mem_image_of_mem φ hy_mem)
  have hdist_le : dist (φ x) (φ y) ≤ b' - a' := by
    change |(φ x : ℝ) - (φ y : ℝ)| ≤ b' - a'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlen_le : b' - a' ≤ (b' - a') / a' := by
    simpa only [div_one] using
      div_le_div_of_nonneg_left (sub_nonneg.mpr ha'b') ha' (ha'b'.trans hb')
  exact (hdist_le.trans (hlen_le.trans hrat)).trans_lt hrat_lt

/-- The left endpoint `0 : unitInterval` is a sensitive point of
`Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS`, because
`Papers.arxiv_2303_12349.iglesiasPortelaThirdMap` fixes $0$ while doubling $2^{-(n+1)}$ to
$1 / 2$ in $n$ steps. -/
theorem isIFSSensitivePt_iglesiasPortelaUnitIFS_zero :
    IsIFSSensitivePt iglesiasPortelaUnitIFS 0 := by
  refine isIFSSensitivePt_iff_exists_pos.mpr ⟨1 / 2, by norm_num, fun δ hδ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let n : ℕ := m + 1
  have hn_pos : 1 ≤ n := Nat.succ_pos m
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let y : unitInterval := ⟨(1 / 2 : ℝ) ^ (n + 1), hpow_nonneg, hpow_le⟩
  have hy_dist : dist y 0 < δ := by
    have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hd : dist y 0 = (1 / 2 : ℝ) ^ (n + 1) := by
      change |(1 / 2 : ℝ) ^ (n + 1) - 0| = (1 / 2 : ℝ) ^ (n + 1)
      rw [sub_zero, abs_of_nonneg hpow_nonneg]
    exact hd.trans_lt (hle.trans_lt hm)
  have hiter_y : ∀ k ≤ n, ((iglesiasPortelaThirdMap^[k] y : unitInterval) : ℝ) =
      (1 / 2 : ℝ) ^ (n + 1 - k) := fun k hk ↦ by
    induction k with
    | zero => simp only [Function.iterate_zero_apply, tsub_zero, y]
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hk)
      have hsub_ge : 2 ≤ n + 1 - k := by omega
      have hle_quarter : ((iglesiasPortelaThirdMap^[k] y : unitInterval) : ℝ) ≤ 1 / 4 := by
        rw [ihk]
        calc (1 / 2 : ℝ) ^ (n + 1 - k)
            ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub_ge
          _ = 1 / 4 := by norm_num
      rw [Function.iterate_succ_apply', coe_iglesiasPortelaThirdMap_apply,
        min_eq_left (by linarith), ihk]
      have hexp : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  have hiter_zero : iglesiasPortelaThirdMap^[n] 0 = 0 :=
    (show Function.IsFixedPt iglesiasPortelaThirdMap 0 from iglesiasPortelaThirdMap_zero).iterate n
  have hφ_mem : iglesiasPortelaThirdMap^[n] ∈ ifsSemigroup iglesiasPortelaUnitIFS := by
    simpa only [iglesiasPortelaUnitIFS_two] using
      iterate_mem_ifsSemigroup iglesiasPortelaUnitIFS 2 hn_pos
  refine ⟨y, hy_dist, iglesiasPortelaThirdMap^[n], hφ_mem, ?_⟩
  rw [hiter_zero]
  change (1 / 2 : ℝ) ≤ |(0 : ℝ) - ((iglesiasPortelaThirdMap^[n] y : unitInterval) : ℝ)|
  rw [hiter_y n le_rfl, show n + 1 - n = 1 by omega]
  norm_num

/-- The endpoint `0 : unitInterval` is not an equicontinuous point of
`Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS`. -/
theorem not_isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_zero :
    ¬ IsIFSEquicontinuousPt iglesiasPortelaUnitIFS 0 :=
  isIFSSensitivePt_iff.mp isIFSSensitivePt_iglesiasPortelaUnitIFS_zero

/-- `Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS` is not sensitive because
`1 : unitInterval` is an equicontinuous point. -/
theorem not_isSensitiveIFS_iglesiasPortelaUnitIFS :
    ¬ IsSensitiveIFS iglesiasPortelaUnitIFS :=
  not_isSensitiveIFS_of_exists_isIFSEquicontinuousPt
    ⟨1, isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_of_pos (by simp)⟩

/-- `Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS` is not equicontinuous because
`0 : unitInterval` is a sensitive point. -/
theorem not_isEquicontinuousIFS_iglesiasPortelaUnitIFS :
    ¬ IsEquicontinuousIFS iglesiasPortelaUnitIFS := fun heq ↦
  not_isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_zero (isEquicontinuousIFS_iff.mp heq 0)

/-- The whole unit interval `⊤ : NonemptyCompacts unitInterval` is an attractor of
`Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS`. -/
theorem isIFSAttractor_iglesiasPortelaUnitIFS_top :
    IsIFSAttractor iglesiasPortelaUnitIFS continuous_iglesiasPortelaUnitIFS
      (⊤ : NonemptyCompacts unitInterval) :=
  isIFSAttractor_top_of_subfamily continuous_iglesiasPortelaUnitIFS continuous_dyadicUnitIFS
    (fun j : Fin 2 ↦ by
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩)
    isIFSAttractor_dyadicUnitIFS_top

/-- Although `Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS` is not equicontinuous on
`unitInterval`, its Hutchinson cascade is globally equicontinuous on
`NonemptyCompacts unitInterval`. -/
theorem equicontinuous_iterate_hutchinsonOp_iglesiasPortelaUnitIFS :
    Equicontinuous (fun n : ℕ ↦
      (hutchinsonOp iglesiasPortelaUnitIFS continuous_iglesiasPortelaUnitIFS)^[n]) :=
  equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS continuous_iglesiasPortelaUnitIFS
    isForwardMinimalIFS_iglesiasPortelaUnitIFS
    ⟨0, 0, isMetricAttractingFixedPt_iglesiasPortelaUnitIFS_zero⟩

/-- The singleton `{0}` is an equicontinuous point of the Hutchinson cascade of
`Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS` even though `0` is not an equicontinuous point
of the base IFS. -/
theorem equicontinuousAt_singleton_zero_iglesiasPortelaUnitIFS :
    EquicontinuousAt (fun n : ℕ ↦
      (hutchinsonOp iglesiasPortelaUnitIFS continuous_iglesiasPortelaUnitIFS)^[n])
      ({0} : NonemptyCompacts unitInterval) :=
  equicontinuous_iterate_hutchinsonOp_iglesiasPortelaUnitIFS {0}

/-- The Hutchinson operator of `Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS` has the shadowing
property on `NonemptyCompacts unitInterval`. -/
theorem hasShadowing_hutchinsonOp_iglesiasPortelaUnitIFS :
    HasShadowing (hutchinsonOp iglesiasPortelaUnitIFS continuous_iglesiasPortelaUnitIFS) :=
  hasShadowing_hutchinsonOp_of_isForwardMinimalIFS continuous_iglesiasPortelaUnitIFS
    isForwardMinimalIFS_iglesiasPortelaUnitIFS
    ⟨0, 0, isMetricAttractingFixedPt_iglesiasPortelaUnitIFS_zero⟩

/-- Joint unconditional non-vacuity on the connected compact interval `unitInterval`:
`Papers.arxiv_2303_12349.iglesiasPortelaUnitIFS` simultaneously satisfies forward minimality,
existence of a metric attracting fixed point, existence of both equicontinuous and sensitive
points, failure of both global sensitivity and global equicontinuity, whole-space attraction,
hyperspace equicontinuity, and the Hutchinson shadowing property. -/
theorem exists_iglesiasPortela_intervalIFS_witness :
    ConnectedSpace unitInterval ∧
      ∃ (w : Fin 3 → unitInterval → unitInterval) (hw : ∀ i : Fin 3, Continuous (w i)),
        IsForwardMinimalIFS w ∧
        (∃ i : Fin 3, ∃ p : unitInterval, IsMetricAttractingFixedPt (w i) p) ∧
        (∃ x : unitInterval, IsIFSEquicontinuousPt w x) ∧
        (∃ x : unitInterval, IsIFSSensitivePt w x) ∧
        ¬ IsSensitiveIFS w ∧ ¬ IsEquicontinuousIFS w ∧
        IsIFSAttractor w hw (⊤ : NonemptyCompacts unitInterval) ∧
        Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) ∧
        HasShadowing (hutchinsonOp w hw) :=
  ⟨inferInstance,
    iglesiasPortelaUnitIFS, continuous_iglesiasPortelaUnitIFS,
    isForwardMinimalIFS_iglesiasPortelaUnitIFS,
    ⟨0, 0, isMetricAttractingFixedPt_iglesiasPortelaUnitIFS_zero⟩,
    ⟨1, isIFSEquicontinuousPt_iglesiasPortelaUnitIFS_of_pos (by simp)⟩,
    ⟨0, isIFSSensitivePt_iglesiasPortelaUnitIFS_zero⟩,
    not_isSensitiveIFS_iglesiasPortelaUnitIFS,
    not_isEquicontinuousIFS_iglesiasPortelaUnitIFS,
    isIFSAttractor_iglesiasPortelaUnitIFS_top,
    equicontinuous_iterate_hutchinsonOp_iglesiasPortelaUnitIFS,
    hasShadowing_hutchinsonOp_iglesiasPortelaUnitIFS⟩

end IglesiasPortelaExample

/-! ### 3. North--south circle diffeomorphism and irrational rotation IFSs on `UnitAddCircle` -/

section NorthSouthCircleExample

/-- Smooth degree-$1$ lift $\tilde{g}_1(t) = t - \frac{1}{8\pi}\sin(2\pi t)$ of a north--south
diffeomorphism of $\mathbb{R} / \mathbb{Z}$, with attracting multiplier $3 / 4$ at $0$ and
repelling multiplier $5 / 4$ at $1 / 2$. -/
@[expose] noncomputable def northSouthLift (t : ℝ) : ℝ :=
  t - (1 / (8 * Real.pi)) * Real.sin (2 * Real.pi * t)

lemma northSouthLift_def :
    northSouthLift = fun t : ℝ ↦ t - (1 / (8 * Real.pi)) * Real.sin (2 * Real.pi * t) := rfl

@[simp, grind =]
lemma northSouthLift_apply (t : ℝ) :
    northSouthLift t = t - (1 / (8 * Real.pi)) * Real.sin (2 * Real.pi * t) := rfl

lemma northSouthLift_zero : northSouthLift 0 = 0 := by simp

lemma northSouthLift_half : northSouthLift (1 / 2) = 1 / 2 := by
  rw [northSouthLift_apply, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi,
    mul_zero, sub_zero]

lemma northSouthLift_neg (t : ℝ) : northSouthLift (-t) = -northSouthLift t := by
  rw [northSouthLift_apply, northSouthLift_apply,
    show 2 * Real.pi * -t = -(2 * Real.pi * t) by ring, Real.sin_neg]
  ring

/-- `Papers.arxiv_2303_12349.northSouthLift` commutes with integer translations:
$\tilde{g}_1(t + k) = \tilde{g}_1(t) + k$. -/
theorem northSouthLift_add_int (t : ℝ) (k : ℤ) :
    northSouthLift (t + k) = northSouthLift t + k := by
  rw [northSouthLift_apply, northSouthLift_apply,
    show 2 * Real.pi * (t + (k : ℝ)) = 2 * Real.pi * t + k * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]
  ring

/-- Pointwise derivative $\tilde{g}_1'(t) = 1 - \frac{1}{4}\cos(2\pi t)$ of
`Papers.arxiv_2303_12349.northSouthLift`. -/
theorem hasDerivAt_northSouthLift (t : ℝ) :
    HasDerivAt northSouthLift (1 - (1 / 4) * Real.cos (2 * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun s : ℝ ↦ (1 / (8 * Real.pi)) * Real.sin (2 * Real.pi * s))
      ((1 / 4) * Real.cos (2 * Real.pi * t)) t := by
    have hcomp := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin).const_mul
      (1 / (8 * Real.pi))
    have hval : (1 / (8 * Real.pi)) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) =
        (1 / 4) * Real.cos (2 * Real.pi * t) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rwa [hval] at hcomp
  exact (hasDerivAt_id' t).sub hsin

lemma deriv_northSouthLift (t : ℝ) :
    deriv northSouthLift t = 1 - (1 / 4) * Real.cos (2 * Real.pi * t) :=
  (hasDerivAt_northSouthLift t).deriv

/-- At the north pole $0$, `Papers.arxiv_2303_12349.northSouthLift` has derivative
$3 / 4 \in (1 / 2, 1)$. -/
theorem deriv_northSouthLift_zero : deriv northSouthLift 0 = 3 / 4 := by
  rw [deriv_northSouthLift, mul_zero, Real.cos_zero]
  norm_num

/-- At the south pole $1 / 2$, `Papers.arxiv_2303_12349.northSouthLift` has repelling derivative
$5 / 4 > 1$. -/
theorem deriv_northSouthLift_half : deriv northSouthLift (1 / 2) = 5 / 4 := by
  rw [deriv_northSouthLift, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  norm_num

/-- Multiplier bounds $1 / 2 < \tilde{g}_1'(0) < 1$ at the north pole $0$. -/
theorem one_half_lt_deriv_northSouthLift_zero_and_lt_one :
    1 / 2 < deriv northSouthLift 0 ∧ deriv northSouthLift 0 < 1 := by
  rw [deriv_northSouthLift_zero]
  norm_num

/-- Multiplier bound $1 < \tilde{g}_1'(1 / 2)$ at the south pole $1 / 2$. -/
theorem one_lt_deriv_northSouthLift_half : 1 < deriv northSouthLift (1 / 2) := by
  rw [deriv_northSouthLift_half]
  norm_num

/-- `Papers.arxiv_2303_12349.northSouthLift` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_northSouthLift : ContDiff ℝ ⊤ northSouthLift := by
  rw [northSouthLift_def]
  fun_prop

/-- `Papers.arxiv_2303_12349.northSouthLift` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_northSouthLift : StrictMono northSouthLift := by
  refine strictMono_of_deriv_pos (fun t ↦ ?_)
  rw [deriv_northSouthLift]
  linarith [Real.cos_le_one (2 * Real.pi * t)]

/-- `Papers.arxiv_2303_12349.northSouthLift` is surjective on $\mathbb{R}$. -/
theorem surjective_northSouthLift : Function.Surjective northSouthLift := by
  intro y
  have hpi : 1 ≤ 8 * Real.pi := by linarith [Real.two_le_pi]
  have hcoeff : 1 / (8 * Real.pi) ≤ 1 := div_le_one_of_le₀ hpi (by positivity)
  have hbound : ∀ t : ℝ, |northSouthLift t - t| ≤ 1 := fun t ↦ by
    rw [northSouthLift_apply, sub_sub_cancel_left, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (8 * Real.pi))]
    calc (1 / (8 * Real.pi)) * |Real.sin (2 * Real.pi * t)|
        ≤ (1 / (8 * Real.pi)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ 1 := by linarith
  have hlow : northSouthLift (y - 1) ≤ y := by
    linarith [(abs_le.mp (hbound (y - 1))).2]
  have hhigh : y ≤ northSouthLift (y + 1) := by
    linarith [(abs_le.mp (hbound (y + 1))).1]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1)
    contDiff_northSouthLift.continuous.continuousOn ⟨hlow, hhigh⟩
  exact ⟨x, hx⟩

/-- Order-isomorphism upgrade of `Papers.arxiv_2303_12349.northSouthLift` on $\mathbb{R}$. -/
@[expose] noncomputable def northSouthLiftOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfRightInverse northSouthLift strictMono_northSouthLift
    (Function.surjInv surjective_northSouthLift)
    (Function.rightInverse_surjInv surjective_northSouthLift)

lemma northSouthLiftOrderIso_def :
    northSouthLiftOrderIso =
      StrictMono.orderIsoOfRightInverse northSouthLift strictMono_northSouthLift
        (Function.surjInv surjective_northSouthLift)
        (Function.rightInverse_surjInv surjective_northSouthLift) := rfl

@[simp, grind =]
lemma northSouthLiftOrderIso_apply (t : ℝ) :
    northSouthLiftOrderIso t = northSouthLift t := rfl

private lemma northSouthLiftOrderIso_symm_add_int (s : ℝ) (k : ℤ) :
    northSouthLiftOrderIso.symm (s + k) = northSouthLiftOrderIso.symm s + k := by
  refine northSouthLiftOrderIso.injective ?_
  rw [northSouthLiftOrderIso.apply_symm_apply, northSouthLiftOrderIso_apply,
    northSouthLift_add_int, ← northSouthLiftOrderIso_apply,
    northSouthLiftOrderIso.apply_symm_apply]

private lemma liftIco_coe_eq_of_add_int {h : ℝ → ℝ}
    (hper : ∀ (t : ℝ) (k : ℤ), h (t + k) = h t + k) (t : ℝ) :
    AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ (h x : UnitAddCircle)) (t : UnitAddCircle) =
      (h t : UnitAddCircle) := by
  let k : ℤ := ⌊t⌋
  let u : ℝ := t - k
  have hu : u ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
  have htu : t = u + k := (sub_add_cancel t (k : ℝ)).symm
  calc AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ (h x : UnitAddCircle)) (t : UnitAddCircle)
      = AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ (h x : UnitAddCircle)) (u : UnitAddCircle) := by
          rw [htu, UnitAddCircle.coe_add_int]
    _ = (h u : UnitAddCircle) := AddCircle.liftIco_zero_coe_apply hu
    _ = ((h u + k : ℝ) : UnitAddCircle) := (UnitAddCircle.coe_add_int (h u) k).symm
    _ = (h t : UnitAddCircle) := by rw [htu, hper u k]

/-- The north--south circle homeomorphism $g_1 : \mathbb{R} / \mathbb{Z} \simeq_{\mathrm{t}}
\mathbb{R} / \mathbb{Z}$ induced on `UnitAddCircle` by
`Papers.arxiv_2303_12349.northSouthLift`. -/
@[expose] noncomputable def northSouthCircleHomeomorph : UnitAddCircle ≃ₜ UnitAddCircle where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (northSouthLift t : UnitAddCircle))
  invFun := AddCircle.liftIco (1 : ℝ) 0
    (fun s : ℝ ↦ (northSouthLiftOrderIso.symm s : UnitAddCircle))
  left_inv z := QuotientAddGroup.induction_on z fun t ↦ by
    rw [liftIco_coe_eq_of_add_int northSouthLift_add_int,
      liftIco_coe_eq_of_add_int northSouthLiftOrderIso_symm_add_int,
      ← northSouthLiftOrderIso_apply, northSouthLiftOrderIso.symm_apply_apply]
  right_inv z := QuotientAddGroup.induction_on z fun s ↦ by
    rw [liftIco_coe_eq_of_add_int northSouthLiftOrderIso_symm_add_int,
      liftIco_coe_eq_of_add_int northSouthLift_add_int,
      ← northSouthLiftOrderIso_apply, northSouthLiftOrderIso.apply_symm_apply]
  continuous_toFun := by
    refine AddCircle.liftIco_zero_continuous ?_
      ((UnitAddCircle.uniformContinuous_coe.continuous.comp
        contDiff_northSouthLift.continuous).continuousOn)
    have h01 : northSouthLift 1 = northSouthLift 0 + (1 : ℤ) := by
      simpa only [zero_add, Int.cast_one] using northSouthLift_add_int 0 1
    exact (h01 ▸ UnitAddCircle.coe_add_int (northSouthLift 0) 1).symm
  continuous_invFun := by
    refine AddCircle.liftIco_zero_continuous ?_
      ((UnitAddCircle.uniformContinuous_coe.continuous.comp
        northSouthLiftOrderIso.toHomeomorph.symm.continuous).continuousOn)
    have h01 : northSouthLiftOrderIso.symm 1 = northSouthLiftOrderIso.symm 0 + (1 : ℤ) := by
      have h := congr_arg northSouthLiftOrderIso.symm
        (show (1 : ℝ) = 0 + (1 : ℤ) by simp)
      refine h.trans (northSouthLiftOrderIso.injective ?_)
      rw [northSouthLiftOrderIso.apply_symm_apply, northSouthLiftOrderIso_apply,
        northSouthLift_add_int, ← northSouthLiftOrderIso_apply,
        northSouthLiftOrderIso.apply_symm_apply]
    exact (h01 ▸ UnitAddCircle.coe_add_int (northSouthLiftOrderIso.symm 0) 1).symm

lemma northSouthCircleHomeomorph_def :
    (northSouthCircleHomeomorph : UnitAddCircle → UnitAddCircle) =
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (northSouthLift t : UnitAddCircle)) := rfl

/-- Quotient evaluation formula for `Papers.arxiv_2303_12349.northSouthCircleHomeomorph`:
$g_1([t]) = [\tilde{g}_1(t)]$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem coe_northSouthCircleHomeomorph (t : ℝ) :
    northSouthCircleHomeomorph (t : UnitAddCircle) = (northSouthLift t : UnitAddCircle) :=
  liftIco_coe_eq_of_add_int northSouthLift_add_int t

private lemma coe_northSouthCircleHomeomorph_symm (s : ℝ) :
    northSouthCircleHomeomorph.symm (s : UnitAddCircle) =
      (northSouthLiftOrderIso.symm s : UnitAddCircle) :=
  northSouthCircleHomeomorph.symm_apply_eq.mpr <| by
    rw [coe_northSouthCircleHomeomorph, ← northSouthLiftOrderIso_apply,
      northSouthLiftOrderIso.apply_symm_apply]

@[simp]
theorem northSouthCircleHomeomorph_zero : northSouthCircleHomeomorph 0 = 0 := by
  change northSouthCircleHomeomorph ((0 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
  rw [coe_northSouthCircleHomeomorph, northSouthLift_zero]

/-- The south pole `1 / 2` in `UnitAddCircle` is fixed by
`Papers.arxiv_2303_12349.northSouthCircleHomeomorph`. -/
theorem northSouthCircleHomeomorph_half :
    northSouthCircleHomeomorph ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [coe_northSouthCircleHomeomorph, northSouthLift_half]

@[simp]
theorem northSouthCircleHomeomorph_symm_zero : northSouthCircleHomeomorph.symm 0 = 0 :=
  northSouthCircleHomeomorph.symm_apply_eq.mpr northSouthCircleHomeomorph_zero.symm

/-- The south pole `1 / 2` in `UnitAddCircle` is fixed by the inverse of
`Papers.arxiv_2303_12349.northSouthCircleHomeomorph`. -/
theorem northSouthCircleHomeomorph_symm_half :
    northSouthCircleHomeomorph.symm ((1 / 2 : ℝ) : UnitAddCircle) =
      ((1 / 2 : ℝ) : UnitAddCircle) :=
  northSouthCircleHomeomorph.symm_apply_eq.mpr northSouthCircleHomeomorph_half.symm

private lemma half_le_cos_two_pi_mul_of_abs_le_inv_six {u : ℝ} (hu : |u| ≤ 1 / 6) :
    (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * u) := by
  have hpos : 0 ≤ 2 * Real.pi * |u| := by positivity
  have hle_pi3 : 2 * Real.pi * |u| ≤ Real.pi / 3 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hpi3_le_pi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * |u|) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hpos, hle_pi3.trans hpi3_le_pi⟩
      ⟨by positivity, hpi3_le_pi⟩ hle_pi3
  rw [Real.cos_pi_div_three] at hcos
  rwa [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- The north pole `0 : UnitAddCircle` is a metric attracting fixed point of
`Papers.arxiv_2303_12349.northSouthCircleHomeomorph`. -/
theorem isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero :
    IsMetricAttractingFixedPt northSouthCircleHomeomorph 0 := by
  refine isMetricAttractingFixedPt_of_local_contraction northSouthCircleHomeomorph_zero
    (r := 1 / 6) (c := 7 / 8) (by norm_num) (by norm_num) (by norm_num) fun z hz ↦ ?_
  induction z using QuotientAddGroup.induction_on with | H x =>
  obtain ⟨k, hk⟩ := UnitAddCircle.exists_int_dist_coe_eq_abs_sub x 0
  have hzero_coe : ((0 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_zero 1
  rw [hzero_coe] at hk
  let t : ℝ := x - k
  have ht_coe : (t : UnitAddCircle) = (x : UnitAddCircle) := UnitAddCircle.coe_sub_int x k
  have ht_dist : dist (x : UnitAddCircle) 0 = |t| := by
    simpa only [t, sub_zero] using hk
  have ht_lt : |t| < 1 / 6 := ht_dist ▸ hz
  have ht_mem : t ∈ Icc (-1 / 6 : ℝ) (1 / 6) :=
    ⟨by linarith [(abs_lt.mp ht_lt).1], by linarith [(abs_lt.mp ht_lt).2]⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-1 / 6 : ℝ) (1 / 6) := ⟨by norm_num, by norm_num⟩
  have hderiv_le : ∀ s ∈ Icc (-1 / 6 : ℝ) (1 / 6),
      ‖1 - (1 / 4) * Real.cos (2 * Real.pi * s)‖ ≤ 7 / 8 := fun s hs ↦ by
    have hs_abs : |s| ≤ 1 / 6 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcos_ge := half_le_cos_two_pi_mul_of_abs_le_inv_six hs_abs
    have hcos_le := Real.cos_le_one (2 * Real.pi * s)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := northSouthLift) (f' := fun s ↦ 1 - (1 / 4) * Real.cos (2 * Real.pi * s))
    (s := Icc (-1 / 6 : ℝ) (1 / 6))
    (fun s _ ↦ (hasDerivAt_northSouthLift s).hasDerivWithinAt) hderiv_le
    (convex_Icc _ _) h0_mem ht_mem
  have hlift_le : |northSouthLift t| ≤ (7 / 8) * |t| := by
    simpa only [northSouthLift_zero, sub_zero, Real.norm_eq_abs] using hmvt
  rw [← ht_coe, coe_northSouthCircleHomeomorph, ← hzero_coe]
  calc dist (northSouthLift t : UnitAddCircle) ((0 : ℝ) : UnitAddCircle)
      ≤ |northSouthLift t + (0 : ℤ) - 0| :=
        UnitAddCircle.dist_coe_le_abs_add_int_sub (northSouthLift t) 0 0
    _ = |northSouthLift t| := by simp
    _ ≤ (7 / 8) * |t| := hlift_le
    _ = (7 / 8) * dist (t : UnitAddCircle) ((0 : ℝ) : UnitAddCircle) := by
        rw [ht_coe, hzero_coe, ht_dist]

/-- The south pole `((1 / 2 : ℝ) : UnitAddCircle)` is a repelling fixed point of
`Papers.arxiv_2303_12349.northSouthCircleHomeomorph`, i.e. a metric attracting fixed point of
`northSouthCircleHomeomorph.symm`. -/
theorem isMetricAttractingFixedPt_symm_northSouthCircleHomeomorph_half :
    IsMetricAttractingFixedPt northSouthCircleHomeomorph.symm ((1 / 2 : ℝ) : UnitAddCircle) := by
  refine isMetricAttractingFixedPt_of_local_contraction northSouthCircleHomeomorph_symm_half
    (r := 1 / 6) (c := 8 / 9) (by norm_num) (by norm_num) (by norm_num) fun z hz ↦ ?_
  induction z using QuotientAddGroup.induction_on with | H x =>
  obtain ⟨k, hk⟩ := UnitAddCircle.exists_int_dist_coe_eq_abs_sub x (1 / 2)
  let s : ℝ := x - k
  have hs_coe : (s : UnitAddCircle) = (x : UnitAddCircle) := UnitAddCircle.coe_sub_int x k
  have hs_dist : dist (x : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = |s - 1 / 2| := by
    rw [hk]
    congr 1
    dsimp only [s]
    ring
  have hs_lt : |s - 1 / 2| < 1 / 6 := hs_dist ▸ hz
  let h : ℝ → ℝ := fun u ↦ northSouthLift u - (9 / 8) * u
  have hh_mono : MonotoneOn h (Icc (1 / 3 : ℝ) (2 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact (contDiff_northSouthLift.continuous.sub
        (continuous_const.mul continuous_id)).continuousOn
    · exact fun u _ ↦ ((hasDerivAt_northSouthLift u).differentiableAt.sub
        ((differentiableAt_id).const_mul (9 / 8))).differentiableWithinAt
    · intro u hu
      have hu_Icc : u ∈ Icc (1 / 3 : ℝ) (2 / 3) := interior_subset hu
      have hu_abs : |u - 1 / 2| ≤ 1 / 6 :=
        abs_le.mpr ⟨by linarith [hu_Icc.1], by linarith [hu_Icc.2]⟩
      have hcos_ge := half_le_cos_two_pi_mul_of_abs_le_inv_six hu_abs
      have hcos_u : Real.cos (2 * Real.pi * u) = -Real.cos (2 * Real.pi * (u - 1 / 2)) := by
        rw [show 2 * Real.pi * u = 2 * Real.pi * (u - 1 / 2) + Real.pi by ring, Real.cos_add_pi]
      have hd := ((hasDerivAt_northSouthLift u).sub ((hasDerivAt_id' u).const_mul (9 / 8))).deriv
      change 0 ≤ deriv (northSouthLift - fun y : ℝ ↦ (9 / 8) * y) u
      rw [hd, hcos_u]
      linarith
  have h13 : northSouthLift (1 / 3) < 1 / 3 := by
    have hle := hh_mono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    dsimp only [h] at hle
    rw [northSouthLift_half] at hle
    linarith
  have h23 : (2 / 3 : ℝ) < northSouthLift (2 / 3) := by
    have hle := hh_mono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3)
    dsimp only [h] at hle
    rw [northSouthLift_half] at hle
    linarith
  let t : ℝ := northSouthLiftOrderIso.symm s
  have hst : northSouthLift t = s := by
    rw [← northSouthLiftOrderIso_apply, northSouthLiftOrderIso.apply_symm_apply]
  have hs_bounds := abs_lt.mp hs_lt
  have ht_Icc : t ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    refine ⟨?_, ?_⟩
    · exact (strictMono_northSouthLift.lt_iff_lt.mp
        (by linarith : northSouthLift (1 / 3) < northSouthLift t)).le
    · exact (strictMono_northSouthLift.lt_iff_lt.mp
        (by linarith : northSouthLift t < northSouthLift (2 / 3))).le
  have hexp : (9 / 8) * |t - 1 / 2| ≤ |s - 1 / 2| := by
    rcases le_total (1 / 2 : ℝ) t with hlt | hlt
    · have hle := hh_mono ⟨by norm_num, by norm_num⟩ ht_Icc hlt
      dsimp only [h] at hle
      rw [northSouthLift_half, hst] at hle
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hle := hh_mono ht_Icc ⟨by norm_num, by norm_num⟩ hlt
      dsimp only [h] at hle
      rw [northSouthLift_half, hst] at hle
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  rw [← hs_coe, coe_northSouthCircleHomeomorph_symm]
  calc dist (t : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle)
      ≤ |t + (0 : ℤ) - 1 / 2| := UnitAddCircle.dist_coe_le_abs_add_int_sub t (1 / 2) 0
    _ = |t - 1 / 2| := by simp
    _ ≤ (8 / 9) * |s - 1 / 2| := by linarith
    _ = (8 / 9) * dist (s : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) := by
        rw [hs_coe, hs_dist]

private lemma tendsto_iterate_northSouthLift_of_mem_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ ↦ northSouthLift^[n] t) atTop (𝓝 0) := by
  have hmaps : ∀ u ∈ Ico (0 : ℝ) (1 / 2), 0 ≤ northSouthLift u ∧ northSouthLift u ≤ u := by
    rintro u ⟨hu₀, hu₁⟩
    refine ⟨?_, ?_⟩
    · rw [← northSouthLift_zero]
      exact strictMono_northSouthLift.monotone hu₀
    · have hsin : 0 ≤ Real.sin (2 * Real.pi * u) := by
        rcases eq_or_lt_of_le hu₀ with rfl | hpos
        · simp
        · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by nlinarith [Real.pi_pos])).le
      rw [northSouthLift_apply]
      have hterm : 0 ≤ (1 / (8 * Real.pi)) * Real.sin (2 * Real.pi * u) := by positivity
      linarith
  have hmem : ∀ n : ℕ, northSouthLift^[n] t ∈ Ico (0 : ℝ) (1 / 2) := fun n ↦ by
    induction n with
    | zero => exact ht
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hmaps _ ih).1, (hmaps _ ih).2.trans_lt ih.2⟩
  have hanti : Antitone (fun n : ℕ ↦ northSouthLift^[n] t) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [Function.iterate_succ_apply']
      exact (hmaps _ (hmem n)).2
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ northSouthLift^[n] t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hmem n).1
  obtain ⟨L, hL⟩ := Real.exists_isGLB (range_nonempty _) hbdd
  have htend : Tendsto (fun n : ℕ ↦ northSouthLift^[n] t) atTop (𝓝 L) :=
    tendsto_atTop_isGLB hanti hL
  have hL_nonneg : 0 ≤ L := hL.2 (by rintro _ ⟨n, rfl⟩; exact (hmem n).1)
  have hL_lt : L < 1 / 2 := (hL.1 ⟨0, rfl⟩).trans_lt ht.2
  have hfix : northSouthLift L = L := by
    have h₁ := (tendsto_add_atTop_iff_nat 1).mpr htend
    have h₂ : Tendsto (fun n : ℕ ↦ northSouthLift^[n + 1] t) atTop
        (𝓝 (northSouthLift L)) := by
      simp_rw [Function.iterate_succ_apply']
      exact contDiff_northSouthLift.continuous.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique h₂ h₁
  have hL_zero : L = 0 := by
    rcases eq_or_lt_of_le hL_nonneg with h0 | hpos
    · exact h0.symm
    · exfalso
      have hsin_pos : 0 < Real.sin (2 * Real.pi * L) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hterm_pos : 0 < (1 / (8 * Real.pi)) * Real.sin (2 * Real.pi * L) := by positivity
      rw [northSouthLift_apply] at hfix
      linarith
  exact hL_zero ▸ htend

/-- Every point $z \neq [1 / 2]$ on `UnitAddCircle` converges to the north pole `0` under forward
iterates of `Papers.arxiv_2303_12349.northSouthCircleHomeomorph`. -/
theorem tendsto_iterate_northSouthCircleHomeomorph_of_ne_half {z : UnitAddCircle}
    (hz : z ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    Tendsto (fun n : ℕ ↦ (northSouthCircleHomeomorph : UnitAddCircle → UnitAddCircle)^[n] z)
      atTop (𝓝 0) := by
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) (-1 / 2) z : ℝ)
  have ht_Ico : t ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := (AddCircle.equivIco (1 : ℝ) (-1 / 2) z).2
  have ht_coe : (t : UnitAddCircle) = z := AddCircle.coe_equivIco
  have ht_gt : -1 / 2 < t := by
    refine lt_of_le_of_ne ht_Ico.1 fun h ↦ hz ?_
    rw [← ht_coe, ← h]
    have h12 : ((-1 / 2 + (1 : ℤ) : ℝ) : UnitAddCircle) = ((-1 / 2 : ℝ) : UnitAddCircle) :=
      UnitAddCircle.coe_add_int (-1 / 2) 1
    have hval : (-1 / 2 : ℝ) + (1 : ℤ) = 1 / 2 := by norm_num
    rw [hval] at h12
    exact h12.symm
  have ht_lt : t < 1 / 2 := by linarith [ht_Ico.2]
  have htend_real : Tendsto (fun n : ℕ ↦ northSouthLift^[n] t) atTop (𝓝 0) := by
    rcases le_or_gt 0 t with ht₀ | ht₀
    · exact tendsto_iterate_northSouthLift_of_mem_Ico ⟨ht₀, ht_lt⟩
    · have hodd_iter : ∀ n : ℕ, northSouthLift^[n] t = -(northSouthLift^[n] (-t)) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, northSouthLift_neg]
      simp_rw [hodd_iter]
      simpa only [neg_zero] using
        (tendsto_iterate_northSouthLift_of_mem_Ico ⟨by linarith, by linarith⟩).neg
  have hiter_coe : ∀ n : ℕ,
      (northSouthCircleHomeomorph : UnitAddCircle → UnitAddCircle)^[n] z =
        ((northSouthLift^[n] t : ℝ) : UnitAddCircle) := fun n ↦ by
    rw [← ht_coe]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        coe_northSouthCircleHomeomorph]
  simp_rw [hiter_coe]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (tendsto_iff_dist_tendsto_zero.mp htend_real)
  rw [← AddCircle.coe_zero 1, Real.dist_eq]
  simpa only [Int.cast_zero, add_zero] using
    UnitAddCircle.dist_coe_le_abs_add_int_sub (northSouthLift^[n] t) 0 0

/-- The 2-branch circle IFS $\Psi_\alpha = \{g_1, R_\alpha\}$ on `UnitAddCircle` generated by
`Papers.arxiv_2303_12349.northSouthCircleHomeomorph` and rigid rotation
$z \mapsto z + [\alpha]$. -/
@[expose] noncomputable def northSouthRotTwoIFS (α : ℝ) : Fin 2 → UnitAddCircle → UnitAddCircle
  | ⟨0, _⟩ => northSouthCircleHomeomorph
  | ⟨1, _⟩ => fun z ↦ z + (α : UnitAddCircle)

lemma northSouthRotTwoIFS_def (α : ℝ) :
    northSouthRotTwoIFS α = fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => northSouthCircleHomeomorph
      | ⟨1, _⟩ => fun z ↦ z + (α : UnitAddCircle) := rfl

@[simp, grind =]
lemma northSouthRotTwoIFS_zero (α : ℝ) :
    northSouthRotTwoIFS α 0 = northSouthCircleHomeomorph := rfl

@[simp, grind =]
lemma northSouthRotTwoIFS_one (α : ℝ) :
    northSouthRotTwoIFS α 1 = fun z : UnitAddCircle ↦ z + (α : UnitAddCircle) := rfl

/-- Every branch of `Papers.arxiv_2303_12349.northSouthRotTwoIFS` is continuous on
`UnitAddCircle`. -/
theorem continuous_northSouthRotTwoIFS (α : ℝ) (i : Fin 2) :
    Continuous (northSouthRotTwoIFS α i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact northSouthCircleHomeomorph.continuous
  · exact continuous_id.add continuous_const

/-- The 4-branch symmetric circle IFS $\Phi_\alpha = \{g_1, g_1^{-1}, R_\alpha, R_\alpha^{-1}\}$ on
`UnitAddCircle`. -/
@[expose] noncomputable def northSouthRotFourIFS (α : ℝ) : Fin 4 → UnitAddCircle → UnitAddCircle
  | ⟨0, _⟩ => northSouthCircleHomeomorph
  | ⟨1, _⟩ => northSouthCircleHomeomorph.symm
  | ⟨2, _⟩ => fun z ↦ z + (α : UnitAddCircle)
  | ⟨3, _⟩ => fun z ↦ z - (α : UnitAddCircle)

lemma northSouthRotFourIFS_def (α : ℝ) :
    northSouthRotFourIFS α = fun i : Fin 4 ↦ match i with
      | ⟨0, _⟩ => northSouthCircleHomeomorph
      | ⟨1, _⟩ => northSouthCircleHomeomorph.symm
      | ⟨2, _⟩ => fun z ↦ z + (α : UnitAddCircle)
      | ⟨3, _⟩ => fun z ↦ z - (α : UnitAddCircle) := rfl

@[simp, grind =]
lemma northSouthRotFourIFS_zero (α : ℝ) :
    northSouthRotFourIFS α 0 = northSouthCircleHomeomorph := rfl

@[simp, grind =]
lemma northSouthRotFourIFS_one (α : ℝ) :
    northSouthRotFourIFS α 1 = northSouthCircleHomeomorph.symm := rfl

@[simp, grind =]
lemma northSouthRotFourIFS_two (α : ℝ) :
    northSouthRotFourIFS α 2 = fun z : UnitAddCircle ↦ z + (α : UnitAddCircle) := rfl

@[simp, grind =]
lemma northSouthRotFourIFS_three (α : ℝ) :
    northSouthRotFourIFS α 3 = fun z : UnitAddCircle ↦ z - (α : UnitAddCircle) := rfl

/-- Every branch of `Papers.arxiv_2303_12349.northSouthRotFourIFS` is continuous on
`UnitAddCircle`. -/
theorem continuous_northSouthRotFourIFS (α : ℝ) (i : Fin 4) :
    Continuous (northSouthRotFourIFS α i) := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩
  · exact northSouthCircleHomeomorph.continuous
  · exact northSouthCircleHomeomorph.symm.continuous
  · exact continuous_id.add continuous_const
  · exact continuous_id.sub continuous_const
  · omega

private lemma northSouthRotTwoIFS_subfamily_four (α : ℝ) (j : Fin 2) :
    ∃ i : Fin 4, northSouthRotTwoIFS α j = northSouthRotFourIFS α i := by
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private lemma denseRange_add_succ_nsmul_coe_of_irrational {α : ℝ} (hα : Irrational α)
    (x₀ : UnitAddCircle) :
    DenseRange (fun k : ℕ ↦ x₀ + (k + 1) • (α : UnitAddCircle)) := by
  have hnonres : UnitAddTorus.IsNonResonantModZ (fun _ : Fin 1 ↦ α) := by
    intro γ hγ m hm
    simp only [Fin.sum_univ_one] at hm
    have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (by ext i; rw [Fin.eq_zero i, h0]; rfl)
    exact hα.ne_rational m (γ 0) (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hγ0) (by linarith))
  have hdense_torus := UnitAddTorus.denseRange_add_nsmul_torusMk_of_isNonResonantModZ hnonres
    (fun _ : Fin 1 ↦ x₀ + (α : UnitAddCircle))
  have hproj_surj : Function.Surjective (fun p : UnitAddTorus (Fin 1) ↦ p 0) :=
    fun z ↦ ⟨fun _ ↦ z, rfl⟩
  have hdense := hproj_surj.denseRange.comp hdense_torus (continuous_apply (0 : Fin 1))
  have hfun : ((fun p : UnitAddTorus (Fin 1) ↦ p 0) ∘
      fun k : ℕ ↦ (fun _ : Fin 1 ↦ x₀ + (α : UnitAddCircle)) +
        k • UnitAddTorus.torusMk (fun _ : Fin 1 ↦ α)) =
      fun k : ℕ ↦ x₀ + (k + 1) • (α : UnitAddCircle) := by
    ext k
    change (x₀ + (α : UnitAddCircle)) + k • (α : UnitAddCircle) =
      x₀ + (k + 1) • (α : UnitAddCircle)
    rw [succ_nsmul]
    abel
  rwa [hfun] at hdense

private lemma iterate_add_right_apply (c : UnitAddCircle) (m : ℕ) (z : UnitAddCircle) :
    (fun w : UnitAddCircle ↦ w + c)^[m] z = z + m • c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, succ_nsmul]
    abel

private lemma isForwardMinimalIFS_irrational_rotation {α : ℝ} (hα : Irrational α) :
    IsForwardMinimalIFS (fun _ : Unit ↦ fun z : UnitAddCircle ↦ z + (α : UnitAddCircle)) := by
  refine (isForwardMinimalIFS_iff_forall_isIFSTransitivePt
    (fun _ ↦ continuous_id.add continuous_const)).mpr fun x ↦ ?_
  rw [isIFSTransitivePt_iff, ← dense_iff_closure_eq]
  refine (denseRange_add_succ_nsmul_coe_of_irrational hα x).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨(fun z : UnitAddCircle ↦ z + (α : UnitAddCircle))^[k + 1],
    iterate_mem_ifsSemigroup _ () (Nat.succ_pos k),
    iterate_add_right_apply (α : UnitAddCircle) (k + 1) x⟩

/-- For any irrational $\alpha \in \mathbb{R}$,
`Papers.arxiv_2303_12349.northSouthRotTwoIFS α` is forward minimal on `UnitAddCircle`. -/
theorem isForwardMinimalIFS_northSouthRotTwoIFS {α : ℝ} (hα : Irrational α) :
    IsForwardMinimalIFS (northSouthRotTwoIFS α) :=
  IsForwardMinimalIFS.of_subfamily (fun _ : Unit ↦ ⟨1, rfl⟩)
    (isForwardMinimalIFS_irrational_rotation hα)

/-- For any irrational $\alpha \in \mathbb{R}$,
`Papers.arxiv_2303_12349.northSouthRotFourIFS α` is forward minimal on `UnitAddCircle`. -/
theorem isForwardMinimalIFS_northSouthRotFourIFS {α : ℝ} (hα : Irrational α) :
    IsForwardMinimalIFS (northSouthRotFourIFS α) :=
  IsForwardMinimalIFS.of_subfamily (northSouthRotTwoIFS_subfamily_four α)
    (isForwardMinimalIFS_northSouthRotTwoIFS hα)

private lemma dist_zero_half_unitAddCircle :
    dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
  have h0 : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := (AddCircle.coe_zero 1).symm
  rw [h0, UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]
  norm_num

/-- For any irrational $\alpha \in \mathbb{R}$,
`Papers.arxiv_2303_12349.northSouthRotTwoIFS α` is sensitive on `UnitAddCircle`: every nonempty
open arc contains a point carried onto the repelling south pole $[1 / 2]$ by an iterate of
$R_\alpha$, while any nearby distinct point is pulled arbitrarily close to the attracting north pole
$0$ by iterates of $g_1$. -/
theorem isSensitiveIFS_northSouthRotTwoIFS {α : ℝ} (hα : Irrational α) :
    IsSensitiveIFS (northSouthRotTwoIFS α) := by
  refine isSensitiveIFS_of_forall_open_exists ⟨1 / 3, by norm_num, fun U hU hne ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := min r₀ (1 / 4)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _
  have hball : Metric.ball x₀ r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  let q : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  obtain ⟨_, hy_ball, k, hy_eq⟩ := (denseRange_add_succ_nsmul_coe_of_irrational hα x₀)
    |>.inter_open_nonempty (Metric.ball q r) Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  let m : ℕ := k + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos k
  have hdist_m : dist (x₀ + m • (α : UnitAddCircle)) q < r := by
    simpa only [m, hy_eq] using Metric.mem_ball.mp hy_ball
  let u₁ : UnitAddCircle := q - m • (α : UnitAddCircle)
  have hu₁_ball : u₁ ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_eq : ‖u₁ - x₀‖ = dist (x₀ + m • (α : UnitAddCircle)) q := by
      rw [dist_eq_norm, ← norm_neg]
      congr 1
      dsimp only [u₁]
      abel
    rwa [hnorm_eq]
  have hu₁_U : u₁ ∈ U := hball hu₁_ball
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr
  have hδ_half : |δ - 0| ≤ 1 / 2 := by
    rw [sub_zero, abs_of_pos hδ_pos]
    dsimp only [δ]
    linarith
  have hδ_dist : dist (x₀ + (δ : UnitAddCircle)) x₀ = δ := by
    calc dist (x₀ + (δ : UnitAddCircle)) x₀
        = dist (δ : UnitAddCircle) (0 : UnitAddCircle) := by simp
      _ = dist (δ : UnitAddCircle) ((0 : ℝ) : UnitAddCircle) := by rw [AddCircle.coe_zero 1]
      _ = |δ - 0| := UnitAddCircle.dist_coe_eq_abs_of_le_half hδ_half
      _ = δ := by rw [sub_zero, abs_of_pos hδ_pos]
  have hex_u₂ : ∃ u₂ ∈ U, u₂ ≠ u₁ := by
    by_cases hux : u₁ = x₀
    · refine ⟨x₀ + (δ : UnitAddCircle), hball ?_, ?_⟩
      · rw [Metric.mem_ball, hδ_dist]
        exact half_lt_self hr
      · rw [hux]
        intro heq
        have hd0 : dist (x₀ + (δ : UnitAddCircle)) x₀ = 0 := by rw [heq, dist_self]
        linarith
    · exact ⟨x₀, hx₀, Ne.symm hux⟩
  obtain ⟨u₂, hu₂_U, hu₂_ne⟩ := hex_u₂
  let R : UnitAddCircle → UnitAddCircle := northSouthRotTwoIFS α 1
  have hRu₁ : R^[m] u₁ = q := by
    dsimp only [R, u₁]
    rw [northSouthRotTwoIFS_one, iterate_add_right_apply]
    abel
  have hRu₂_ne : R^[m] u₂ ≠ q := by
    intro heq
    apply hu₂_ne
    have h₁ : u₂ + m • (α : UnitAddCircle) = u₁ + m • (α : UnitAddCircle) := by
      calc u₂ + m • (α : UnitAddCircle) = R^[m] u₂ :=
            (iterate_add_right_apply (α : UnitAddCircle) m u₂).symm
        _ = q := heq
        _ = R^[m] u₁ := hRu₁.symm
        _ = u₁ + m • (α : UnitAddCircle) := iterate_add_right_apply (α : UnitAddCircle) m u₁
    exact add_right_cancel h₁
  have htend := tendsto_iterate_northSouthCircleHomeomorph_of_ne_half hRu₂_ne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 6) (by norm_num)
  let n : ℕ := N + 1
  have hn_pos : 1 ≤ n := Nat.succ_pos N
  have hclose : dist ((northSouthCircleHomeomorph : UnitAddCircle → UnitAddCircle)^[n]
      (R^[m] u₂)) 0 < 1 / 6 := hN n (Nat.le_succ N)
  have hfix_q :
      (northSouthCircleHomeomorph : UnitAddCircle → UnitAddCircle)^[n] (R^[m] u₁) = q := by
    rw [hRu₁]
    exact (show Function.IsFixedPt northSouthCircleHomeomorph q from
      northSouthCircleHomeomorph_half).iterate n
  let φ : UnitAddCircle → UnitAddCircle :=
    (northSouthRotTwoIFS α 0)^[n] ∘ (northSouthRotTwoIFS α 1)^[m]
  have hφ_mem : φ ∈ ifsSemigroup (northSouthRotTwoIFS α) :=
    comp_mem_ifsSemigroup (iterate_mem_ifsSemigroup _ 0 hn_pos)
      (iterate_mem_ifsSemigroup _ 1 hm_pos)
  refine ⟨u₁, hu₁_U, u₂, hu₂_U, φ, hφ_mem, ?_⟩
  have hφu₁ : φ u₁ = q := hfix_q
  have htri : dist (0 : UnitAddCircle) q ≤
      dist (0 : UnitAddCircle) (φ u₂) + dist (φ u₂) (φ u₁) := by
    simpa only [hφu₁] using dist_triangle (0 : UnitAddCircle) (φ u₂) q
  rw [dist_zero_half_unitAddCircle, dist_comm 0 (φ u₂), dist_comm (φ u₂) (φ u₁)] at htri
  have hclose' : dist (φ u₂) 0 < 1 / 6 := hclose
  linarith

/-- For any irrational $\alpha \in \mathbb{R}$,
`Papers.arxiv_2303_12349.northSouthRotFourIFS α` is sensitive on `UnitAddCircle`. -/
theorem isSensitiveIFS_northSouthRotFourIFS {α : ℝ} (hα : Irrational α) :
    IsSensitiveIFS (northSouthRotFourIFS α) :=
  IsSensitiveIFS.of_subfamily (northSouthRotTwoIFS_subfamily_four α)
    (isSensitiveIFS_northSouthRotTwoIFS hα)

/-- `Papers.arxiv_2303_12349.northSouthRotTwoIFS α` is not hyperbolic because
`Papers.arxiv_2303_12349.northSouthCircleHomeomorph` fixes distinct points `0` and `[1 / 2]` on
`UnitAddCircle`. -/
theorem not_isHyperbolicIFS_northSouthRotTwoIFS (α : ℝ) :
    ¬ IsHyperbolicIFS (northSouthRotTwoIFS α) := by
  rintro ⟨r, hr⟩
  have hdist := hr.dist_le_mul 0 (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle)
  rw [northSouthRotTwoIFS_zero, northSouthCircleHomeomorph_zero,
    northSouthCircleHomeomorph_half, dist_zero_half_unitAddCircle] at hdist
  have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr.lt_one
  linarith

/-- `Papers.arxiv_2303_12349.northSouthRotFourIFS α` is not hyperbolic on `UnitAddCircle`. -/
theorem not_isHyperbolicIFS_northSouthRotFourIFS (α : ℝ) :
    ¬ IsHyperbolicIFS (northSouthRotFourIFS α) := by
  rintro ⟨r, hr⟩
  have hdist := hr.dist_le_mul 0 (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle)
  rw [northSouthRotFourIFS_zero, northSouthCircleHomeomorph_zero,
    northSouthCircleHomeomorph_half, dist_zero_half_unitAddCircle] at hdist
  have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr.lt_one
  linarith

/-- `Papers.arxiv_2303_12349.northSouthRotFourIFS α` is quasi-symmetric because its generators
include both `Papers.arxiv_2303_12349.northSouthCircleHomeomorph` and its inverse. -/
theorem isQuasiSymmetricIFS_northSouthRotFourIFS (α : ℝ) :
    IsQuasiSymmetricIFS (northSouthRotFourIFS α) :=
  isQuasiSymmetricIFS_iff.mpr
    ⟨northSouthRotFourIFS α 0, gen_mem_ifsSemigroup _ 0,
      northSouthRotFourIFS α 1, gen_mem_ifsSemigroup _ 1,
      northSouthCircleHomeomorph.left_inv, northSouthCircleHomeomorph.right_inv⟩

/-- For any irrational $\alpha \in \mathbb{R}$, the whole circle
`⊤ : NonemptyCompacts UnitAddCircle` is an attractor of
`Papers.arxiv_2303_12349.northSouthRotTwoIFS α`. -/
theorem isIFSAttractor_northSouthRotTwoIFS_top {α : ℝ} (hα : Irrational α) :
    IsIFSAttractor (northSouthRotTwoIFS α) (continuous_northSouthRotTwoIFS α)
      (⊤ : NonemptyCompacts UnitAddCircle) :=
  isIFSAttractor_top_of_isForwardMinimalIFS (continuous_northSouthRotTwoIFS α)
    (isForwardMinimalIFS_northSouthRotTwoIFS hα)
    ⟨0, 0, isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero⟩

/-- For any irrational $\alpha \in \mathbb{R}$, the whole circle
`⊤ : NonemptyCompacts UnitAddCircle` is an attractor of
`Papers.arxiv_2303_12349.northSouthRotFourIFS α`. -/
theorem isIFSAttractor_northSouthRotFourIFS_top {α : ℝ} (hα : Irrational α) :
    IsIFSAttractor (northSouthRotFourIFS α) (continuous_northSouthRotFourIFS α)
      (⊤ : NonemptyCompacts UnitAddCircle) :=
  isIFSAttractor_top_of_isForwardMinimalIFS (continuous_northSouthRotFourIFS α)
    (isForwardMinimalIFS_northSouthRotFourIFS hα)
    ⟨0, 0, isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero⟩

/-- For any irrational $\alpha \in \mathbb{R}$, the Hutchinson cascade of
`Papers.arxiv_2303_12349.northSouthRotTwoIFS α` is equicontinuous on
`NonemptyCompacts UnitAddCircle`. -/
theorem equicontinuous_iterate_hutchinsonOp_northSouthRotTwoIFS {α : ℝ} (hα : Irrational α) :
    Equicontinuous (fun n : ℕ ↦
      (hutchinsonOp (northSouthRotTwoIFS α) (continuous_northSouthRotTwoIFS α))^[n]) :=
  equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS (continuous_northSouthRotTwoIFS α)
    (isForwardMinimalIFS_northSouthRotTwoIFS hα)
    ⟨0, 0, isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero⟩

/-- For any irrational $\alpha \in \mathbb{R}$, the Hutchinson cascade of
`Papers.arxiv_2303_12349.northSouthRotFourIFS α` is equicontinuous on
`NonemptyCompacts UnitAddCircle`. -/
theorem equicontinuous_iterate_hutchinsonOp_northSouthRotFourIFS {α : ℝ} (hα : Irrational α) :
    Equicontinuous (fun n : ℕ ↦
      (hutchinsonOp (northSouthRotFourIFS α) (continuous_northSouthRotFourIFS α))^[n]) :=
  equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS (continuous_northSouthRotFourIFS α)
    (isForwardMinimalIFS_northSouthRotFourIFS hα)
    ⟨0, 0, isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero⟩

/-- For any irrational $\alpha \in \mathbb{R}$, the Hutchinson operator of
`Papers.arxiv_2303_12349.northSouthRotTwoIFS α` has the shadowing property on
`NonemptyCompacts UnitAddCircle`. -/
theorem hasShadowing_hutchinsonOp_northSouthRotTwoIFS {α : ℝ} (hα : Irrational α) :
    HasShadowing (hutchinsonOp (northSouthRotTwoIFS α) (continuous_northSouthRotTwoIFS α)) :=
  hasShadowing_hutchinsonOp_of_isForwardMinimalIFS (continuous_northSouthRotTwoIFS α)
    (isForwardMinimalIFS_northSouthRotTwoIFS hα)
    ⟨0, 0, isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero⟩

/-- For any irrational $\alpha \in \mathbb{R}$, the Hutchinson operator of
`Papers.arxiv_2303_12349.northSouthRotFourIFS α` has the shadowing property on
`NonemptyCompacts UnitAddCircle`. -/
theorem hasShadowing_hutchinsonOp_northSouthRotFourIFS {α : ℝ} (hα : Irrational α) :
    HasShadowing (hutchinsonOp (northSouthRotFourIFS α) (continuous_northSouthRotFourIFS α)) :=
  hasShadowing_hutchinsonOp_of_isForwardMinimalIFS (continuous_northSouthRotFourIFS α)
    (isForwardMinimalIFS_northSouthRotFourIFS hα)
    ⟨0, 0, isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero⟩

/-- Parameter-free forward minimality of
`Papers.arxiv_2303_12349.northSouthRotTwoIFS (Real.sqrt 2)` on `UnitAddCircle`. -/
theorem isForwardMinimalIFS_northSouthRotTwoIFS_sqrt_two :
    IsForwardMinimalIFS (northSouthRotTwoIFS (Real.sqrt 2)) :=
  isForwardMinimalIFS_northSouthRotTwoIFS irrational_sqrt_two

/-- Parameter-free sensitivity of `Papers.arxiv_2303_12349.northSouthRotTwoIFS (Real.sqrt 2)`
on `UnitAddCircle`. -/
theorem isSensitiveIFS_northSouthRotTwoIFS_sqrt_two :
    IsSensitiveIFS (northSouthRotTwoIFS (Real.sqrt 2)) :=
  isSensitiveIFS_northSouthRotTwoIFS irrational_sqrt_two

/-- Parameter-free whole-circle attraction for
`Papers.arxiv_2303_12349.northSouthRotTwoIFS (Real.sqrt 2)`. -/
theorem isIFSAttractor_northSouthRotTwoIFS_sqrt_two_top :
    IsIFSAttractor (northSouthRotTwoIFS (Real.sqrt 2))
      (continuous_northSouthRotTwoIFS (Real.sqrt 2)) (⊤ : NonemptyCompacts UnitAddCircle) :=
  isIFSAttractor_northSouthRotTwoIFS_top irrational_sqrt_two

/-- Parameter-free hyperspace equicontinuity for
`Papers.arxiv_2303_12349.northSouthRotTwoIFS (Real.sqrt 2)`. -/
theorem equicontinuous_iterate_hutchinsonOp_northSouthRotTwoIFS_sqrt_two :
    Equicontinuous (fun n : ℕ ↦ (hutchinsonOp (northSouthRotTwoIFS (Real.sqrt 2))
      (continuous_northSouthRotTwoIFS (Real.sqrt 2)))^[n]) :=
  equicontinuous_iterate_hutchinsonOp_northSouthRotTwoIFS irrational_sqrt_two

/-- Parameter-free Hutchinson shadowing for
`Papers.arxiv_2303_12349.northSouthRotTwoIFS (Real.sqrt 2)`. -/
theorem hasShadowing_hutchinsonOp_northSouthRotTwoIFS_sqrt_two :
    HasShadowing (hutchinsonOp (northSouthRotTwoIFS (Real.sqrt 2))
      (continuous_northSouthRotTwoIFS (Real.sqrt 2))) :=
  hasShadowing_hutchinsonOp_northSouthRotTwoIFS irrational_sqrt_two

private lemma connectedSpace_unitAddCircle : ConnectedSpace UnitAddCircle :=
  QuotientAddGroup.mk_surjective.connectedSpace UnitAddCircle.uniformContinuous_coe.continuous

/-- Joint unconditional non-vacuity on the connected compact manifold `UnitAddCircle`:
`Papers.arxiv_2303_12349.northSouthRotTwoIFS (Real.sqrt 2)` simultaneously satisfies forward
minimality, existence of a metric attracting fixed point, sensitivity, non-hyperbolicity,
whole-space attraction, hyperspace equicontinuity, and the Hutchinson shadowing property. -/
theorem exists_forwardMinimal_sensitive_circleIFS_attractor_and_shadowing :
    ConnectedSpace UnitAddCircle ∧
      ∃ (w : Fin 2 → UnitAddCircle → UnitAddCircle) (hw : ∀ i : Fin 2, Continuous (w i)),
        IsForwardMinimalIFS w ∧
        (∃ i : Fin 2, ∃ p : UnitAddCircle, IsMetricAttractingFixedPt (w i) p) ∧
        IsSensitiveIFS w ∧ ¬ IsHyperbolicIFS w ∧
        IsIFSAttractor w hw (⊤ : NonemptyCompacts UnitAddCircle) ∧
        Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) ∧
        HasShadowing (hutchinsonOp w hw) :=
  ⟨connectedSpace_unitAddCircle,
    northSouthRotTwoIFS (Real.sqrt 2), continuous_northSouthRotTwoIFS (Real.sqrt 2),
    isForwardMinimalIFS_northSouthRotTwoIFS_sqrt_two,
    ⟨0, 0, isMetricAttractingFixedPt_northSouthCircleHomeomorph_zero⟩,
    isSensitiveIFS_northSouthRotTwoIFS_sqrt_two,
    not_isHyperbolicIFS_northSouthRotTwoIFS (Real.sqrt 2),
    isIFSAttractor_northSouthRotTwoIFS_sqrt_two_top,
    equicontinuous_iterate_hutchinsonOp_northSouthRotTwoIFS_sqrt_two,
    hasShadowing_hutchinsonOp_northSouthRotTwoIFS_sqrt_two⟩

end NorthSouthCircleExample

end Papers.arxiv_2303_12349
