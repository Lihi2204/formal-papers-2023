module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Kamburova, R. Marinov, N. Zlateva,
   "Saddle points in completely regular topological spaces", arXiv:2306.14001,
   https://arxiv.org/abs/2306.14001, DOI: https://doi.org/10.1007/s10013-024-00689-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Papers.arxiv_2306_14001.SaddleDefs
public import Papers.arxiv_2306_14001.WellPosedness

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Sequences
import Papers.arxiv_2306_14001.MinimaxVariational

/-!
# Perturbation Correspondences and Upper Semicontinuity Characterizations

Formalization under standard Lean axioms of the perturbation correspondences and upper
semicontinuity characterizations in Section 4 ("Well-posedness of saddle point problems",
lines 427–475) of Detelina Kamburova, Rumen Marinov, and Nadia Zlateva, *Saddle points in
completely regular topological spaces* (`arXiv:2306.14001v2`), together with concrete
intended-domain joint non-vacuity benchmarks on $\mathbb{R} \times \mathbb{R}$.

Building on `WellPosedness`, we define:
- The separable perturbation solution correspondence
  $S_f : C_b(X) \times C_b(Y) \to \mathrm{Set}(X \times Y)$ (`separableSaddleMap`), assigning to
  $(s, u)$ the set of saddle points of $(x, y) \mapsto f(x, y) + s(x) + u(y)$.
- The joint perturbation solution correspondence
  $\widetilde{S}_f : C_b(X \times Y) \to \mathrm{Set}(X \times Y)$ (`jointSaddleMap`), assigning to
  $z \in C_b(X \times Y)$ the set of saddle points of $(x, y) \mapsto f(x, y) + z(x, y)$.

We establish:
- Equivalence of single-valuedness plus upper semicontinuity (`UpperHemicontinuousAt`) of $S_f$ at
  $(s, u) \in C_b(X) \times C_b(Y)$ with well-posedness of the saddle-point problem for
  $f(x, y) + s(x) + u(y)$ (`isWellPosedSaddlePoint_add_separable_iff_upperHemicontinuousAt`).
- Equivalence of single-valuedness plus upper semicontinuity (`UpperHemicontinuousAt`) of
  $\widetilde{S}_f$ at $z \in C_b(X \times Y)$ with well-posedness of the saddle-point problem for
  $f(x, y) + z(x, y)$ (`isWellPosedSaddlePoint_add_joint_iff_upperHemicontinuousAt`).
- Concrete intended-domain non-vacuity witnesses on $\mathbb{R} \times \mathbb{R}$ for
  $f(x, y) = -x^2 + y^2$ (`quadSaddleFn`): `quadSaddleFn_wellPosed_and_usc` (at $(0, 0)$) and
  `quadSaddleFn_perturbation_wellPosed` (instantiating `saddle_point_variational_wellPosed` at
  $(1, 1)$).

## Main declarations

- `Papers.arxiv_2306_14001.separableSaddleMap`, `Papers.arxiv_2306_14001.jointSaddleMap`,
  `Papers.arxiv_2306_14001.separableSaddleMap_eq_jointSaddleMap`.
- `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_add_joint_iff_upperHemicontinuousAt`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_add_separable_iff_upperHemicontinuousAt`.
- `Papers.arxiv_2306_14001.quadSaddleFn`, `Papers.arxiv_2306_14001.supInfMarginal_quadSaddleFn`,
  `Papers.arxiv_2306_14001.infSupMarginal_quadSaddleFn`,
  `Papers.arxiv_2306_14001.quadSaddleFn_wellPosed_and_usc`,
  `Papers.arxiv_2306_14001.quadSaddleFn_perturbation_wellPosed`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.14001v2`, Section 4,
lines 427–475):

- Line 427, `\label{wellposed_su}` (line 429, upper semicontinuity characterization of $S_f$):
  `Papers.arxiv_2306_14001.separableSaddleMap`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_add_separable_iff_upperHemicontinuousAt`.
- Line 469, `\label{wellposed_z}` (line 472, upper semicontinuity characterization of
  $\widetilde{S}_f$):
  `Papers.arxiv_2306_14001.jointSaddleMap`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_add_joint_iff_upperHemicontinuousAt`.
- Concrete intended-domain non-vacuity benchmarks on $\mathbb{R} \times \mathbb{R}$:
  `Papers.arxiv_2306_14001.quadSaddleFn`,
  `Papers.arxiv_2306_14001.quadSaddleFn_wellPosed_and_usc`,
  `Papers.arxiv_2306_14001.quadSaddleFn_perturbation_wellPosed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_14001

open Filter Set Topology TopologicalSpace VariationalAnalysis
open scoped BoundedContinuousFunction

/-! ### Private `EReal` convergence and algebra helpers -/

private lemma ereal_tendsto_iff_of_finite_sc {α : Type*} {l : Filter α} {g : α → EReal} {c : ℝ} :
    Tendsto g l (𝓝 (c : EReal)) ↔
      (∀ᶠ a in l, g a ≠ ⊥ ∧ g a ≠ ⊤) ∧ Tendsto (fun a ↦ (g a).toReal) l (𝓝 c) := by
  constructor
  · intro h
    have hbot : ∀ᶠ a in l, (((c - 1 : ℝ) : EReal)) < g a :=
      h (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    have htop : ∀ᶠ a in l, g a < (((c + 1 : ℝ) : EReal)) :=
      h (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    have hfin : ∀ᶠ a in l, g a ≠ ⊥ ∧ g a ≠ ⊤ := by
      filter_upwards [hbot, htop] with a ha1 ha2
      exact ⟨(lt_of_le_of_lt bot_le ha1).ne', (lt_of_lt_of_le ha2 le_top).ne⟩
    refine ⟨hfin, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hlo : ∀ᶠ a in l, ((c - ε : ℝ) : EReal) < g a :=
      h (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    have hhi : ∀ᶠ a in l, g a < ((c + ε : ℝ) : EReal) :=
      h (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    filter_upwards [hfin, hlo, hhi] with a ha hal hah
    have hga : ((g a).toReal : EReal) = g a := EReal.coe_toReal ha.2 ha.1
    rw [← hga, EReal.coe_lt_coe_iff] at hal hah
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hfin, hreal⟩
    have htend : Tendsto (fun a ↦ ((g a).toReal : EReal)) l (𝓝 (c : EReal)) :=
      EReal.tendsto_coe.mpr hreal
    refine htend.congr' ?_
    filter_upwards [hfin] with a ha
    exact EReal.coe_toReal ha.2 ha.1

private lemma ereal_add_coe_assoc_sc (a : EReal) (b c : ℝ) :
    a + ((b + c : ℝ) : EReal) = a + (b : EReal) + (c : EReal) := by
  cases a <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_sub_coe_sc (a : EReal) (b : ℝ) :
    a - (b : EReal) = a + ((-b : ℝ) : EReal) := by
  rw [EReal.coe_neg]; rfl

/-! ### Solution correspondences and upper semicontinuity characterizations -/

section UpperSemicontinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The separable perturbation solution correspondence
$S_f : C_b(X) \times C_b(Y) \to \mathrm{Set}(X \times Y)$ assigning to $(s, u)$ the set of saddle
points of $(x, y) \mapsto f(x, y) + s(x) + u(y)$. -/
def separableSaddleMap (f : X × Y → EReal) (su : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) : Set (X × Y) :=
  {p : X × Y | IsSaddlePoint (fun q : X × Y ↦ f q + (su.1 q.1 : EReal) + (su.2 q.2 : EReal)) p}

theorem separableSaddleMap_def (f : X × Y → EReal) (su : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) :
    separableSaddleMap f su =
      {p : X × Y |
        IsSaddlePoint (fun q : X × Y ↦ f q + (su.1 q.1 : EReal) + (su.2 q.2 : EReal)) p} := by
  rfl

@[simp, grind =] theorem mem_separableSaddleMap {f : X × Y → EReal}
    {su : (X →ᵇ ℝ) × (Y →ᵇ ℝ)} {p : X × Y} :
    p ∈ separableSaddleMap f su ↔
      IsSaddlePoint (fun q : X × Y ↦ f q + (su.1 q.1 : EReal) + (su.2 q.2 : EReal)) p := by
  rfl

/-- The joint perturbation solution correspondence
$\widetilde{S}_f : C_b(X \times Y) \to \mathrm{Set}(X \times Y)$ assigning to
$z \in C_b(X \times Y)$ the set of saddle points of $(x, y) \mapsto f(x, y) + z(x, y)$. -/
def jointSaddleMap (f : X × Y → EReal) (z : (X × Y) →ᵇ ℝ) : Set (X × Y) :=
  {p : X × Y | IsSaddlePoint (fun q : X × Y ↦ f q + (z q : EReal)) p}

theorem jointSaddleMap_def (f : X × Y → EReal) (z : (X × Y) →ᵇ ℝ) :
    jointSaddleMap f z =
      {p : X × Y | IsSaddlePoint (fun q : X × Y ↦ f q + (z q : EReal)) p} := by
  rfl

@[simp, grind =] theorem mem_jointSaddleMap {f : X × Y → EReal}
    {z : (X × Y) →ᵇ ℝ} {p : X × Y} :
    p ∈ jointSaddleMap f z ↔
      IsSaddlePoint (fun q : X × Y ↦ f q + (z q : EReal)) p := by
  rfl

/-- `separableSaddleMap f (s, u)` coincides with `jointSaddleMap f (separablePerturbBCF s u)`. -/
theorem separableSaddleMap_eq_jointSaddleMap (f : X × Y → EReal)
    (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) :
    separableSaddleMap f (s, u) = jointSaddleMap f (separablePerturbBCF s u) := by
  ext p
  simp only [mem_separableSaddleMap, mem_jointSaddleMap, separablePerturbBCF_apply]
  have hEq : (fun q : X × Y ↦ f q + (s q.1 : EReal) + (u q.2 : EReal)) =
      fun q : X × Y ↦ f q + (((s q.1 + u q.2 : ℝ) : EReal)) :=
    funext fun q ↦ (ereal_add_coe_assoc_sc (f q) (s q.1) (u q.2)).symm
  rw [hEq]

private lemma joint_perturb_marginal_diff_le {g : X × Y → EReal}
    (dz : (X × Y) →ᵇ ℝ) {x : X} (hx : x ∈ finiteDom (supInfMarginal g)) :
    x ∈ finiteDom (supInfMarginal (fun q ↦ g q + (dz q : EReal))) ∧
      |(supInfMarginal (fun q ↦ g q + (dz q : EReal)) x).toReal - (supInfMarginal g x).toReal| ≤
        ‖dz‖ := by
  have hb := supInfMarginal_add_joint_bounds g dz x
  have hlo_ne : supInfMarginal g x + ((-‖dz‖ : ℝ) : EReal) ≠ ⊥ := by
    rw [← coe_toReal_of_mem_finiteDom hx, ← EReal.coe_add]; exact EReal.coe_ne_bot _
  have hhi_ne : supInfMarginal g x + (‖dz‖ : EReal) ≠ ⊤ := by
    rw [← coe_toReal_of_mem_finiteDom hx, ← EReal.coe_add]; exact EReal.coe_ne_top _
  have hdom : x ∈ finiteDom (supInfMarginal (fun q ↦ g q + (dz q : EReal))) :=
    mem_finiteDom.mpr ⟨ne_bot_of_le_ne_bot hlo_ne hb.1, ne_top_of_le_ne_top hhi_ne hb.2⟩
  refine ⟨hdom, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := hb.1
    rw [← coe_toReal_of_mem_finiteDom hx, ← coe_toReal_of_mem_finiteDom hdom,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  · have h2 := hb.2
    rw [← coe_toReal_of_mem_finiteDom hx, ← coe_toReal_of_mem_finiteDom hdom,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    linarith

private lemma joint_perturb_infSupMarginal_diff_le {g : X × Y → EReal}
    (dz : (X × Y) →ᵇ ℝ) {y : Y} (hy : y ∈ finiteDom (infSupMarginal g)) :
    y ∈ finiteDom (infSupMarginal (fun q ↦ g q + (dz q : EReal))) ∧
      |(infSupMarginal (fun q ↦ g q + (dz q : EReal)) y).toReal - (infSupMarginal g y).toReal| ≤
        ‖dz‖ := by
  have hb := infSupMarginal_add_joint_bounds g dz y
  have hlo_ne : infSupMarginal g y + ((-‖dz‖ : ℝ) : EReal) ≠ ⊥ := by
    rw [← coe_toReal_of_mem_finiteDom hy, ← EReal.coe_add]; exact EReal.coe_ne_bot _
  have hhi_ne : infSupMarginal g y + (‖dz‖ : EReal) ≠ ⊤ := by
    rw [← coe_toReal_of_mem_finiteDom hy, ← EReal.coe_add]; exact EReal.coe_ne_top _
  have hdom : y ∈ finiteDom (infSupMarginal (fun q ↦ g q + (dz q : EReal))) :=
    mem_finiteDom.mpr ⟨ne_bot_of_le_ne_bot hlo_ne hb.1, ne_top_of_le_ne_top hhi_ne hb.2⟩
  refine ⟨hdom, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := hb.1
    rw [← coe_toReal_of_mem_finiteDom hy, ← coe_toReal_of_mem_finiteDom hdom,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  · have h2 := hb.2
    rw [← coe_toReal_of_mem_finiteDom hy, ← coe_toReal_of_mem_finiteDom hdom,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    linarith

private lemma joint_perturb_supInfVal_diff_le {g : X × Y → EReal}
    (hg2 : IsSupInfMarginalBoundedProper g) (dz : (X × Y) →ᵇ ℝ) :
    |(supInfVal (fun q ↦ g q + (dz q : EReal))).toReal - (supInfVal g).toReal| ≤ ‖dz‖ := by
  have hg2' : IsSupInfMarginalBoundedProper (fun q ↦ g q + (dz q : EReal)) :=
    isSupInfMarginalBoundedProper_add_joint hg2 dz
  have hle1 : supInfVal (fun q ↦ g q + (dz q : EReal)) ≤ supInfVal g + (‖dz‖ : EReal) := by
    rw [supInfVal_def]
    refine iSup_le fun x ↦ (supInfMarginal_add_joint_bounds g dz x).2.trans ?_
    exact add_le_add (by rw [supInfVal_def]; exact le_iSup (supInfMarginal g) x) le_rfl
  have hle2 : supInfVal g ≤ supInfVal (fun q ↦ g q + (dz q : EReal)) + (‖dz‖ : EReal) := by
    have hEq : g = fun q ↦ (g q + (dz q : EReal)) + ((-dz) q : EReal) := by
      funext q
      change g q = g q + (dz q : EReal) + ((-dz q : ℝ) : EReal)
      rw [← ereal_add_coe_assoc_sc]; simp
    conv_lhs => rw [hEq]
    rw [supInfVal_def]
    refine iSup_le fun x ↦
      (supInfMarginal_add_joint_bounds (fun q ↦ g q + (dz q : EReal)) (-dz) x).2.trans ?_
    rw [norm_neg]
    exact add_le_add (by rw [supInfVal_def]; exact le_iSup _ x) le_rfl
  rw [← hg2.coe_toReal_supInfVal, ← hg2'.coe_toReal_supInfVal, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle1 hle2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Characterization of saddle-point well-posedness via the joint perturbation correspondence
$\widetilde{S}_f$: on completely regular spaces $X$ and $Y$, under `(A1)`–`(A4)`, the mapping
$\widetilde{S}_f$ is single-valued (a singleton) and upper semicontinuous (`UpperHemicontinuousAt`)
at $z \in C_b(X \times Y)$ if and only if the saddle-point problem for $f(x, y) + z(x, y)$ is
well-posed. -/
theorem isWellPosedSaddlePoint_add_joint_iff_upperHemicontinuousAt
    [T35Space X] [T35Space Y]
    {f : X × Y → EReal}
    (h1 : IsSliceUpperSemicontinuous f) (h2 : IsSupInfMarginalBoundedProper f)
    (h3 : IsSliceLowerSemicontinuous f) (h4 : IsInfSupMarginalBoundedProper f)
    (z : (X × Y) →ᵇ ℝ) :
    ((∃ p₀ : X × Y, jointSaddleMap f z = {p₀}) ∧ UpperHemicontinuousAt (jointSaddleMap f) z) ↔
      IsWellPosedSaddlePoint (fun q : X × Y ↦ f q + (z q : EReal)) := by
  let g : X × Y → EReal := fun q ↦ f q + (z q : EReal)
  have hg1 : IsSliceUpperSemicontinuous g := isSliceUpperSemicontinuous_add_joint h1 z
  have hg2 : IsSupInfMarginalBoundedProper g := isSupInfMarginalBoundedProper_add_joint h2 z
  have hg3 : IsSliceLowerSemicontinuous g := isSliceLowerSemicontinuous_add_joint h3 z
  have hg4 : IsInfSupMarginalBoundedProper g := isInfSupMarginalBoundedProper_add_joint h4 z
  constructor
  · rintro ⟨⟨p₀, hp₀_eq⟩, huhc⟩
    have hp₀_sp : IsSaddlePoint g p₀ := by
      have : p₀ ∈ jointSaddleMap f z := by rw [hp₀_eq]; exact mem_singleton p₀
      exact this
    have huniq : ∀ p : X × Y, IsSaddlePoint g p → p = p₀ := fun p hp ↦ by
      have : p ∈ jointSaddleMap f z := hp
      rwa [hp₀_eq, mem_singleton_iff] at this
    refine isWellPosedSaddlePoint_iff.mpr ⟨p₀, isWellPosedSaddlePointAt_iff.mpr ⟨hp₀_sp, huniq, ?_⟩⟩
    intro seq hseq
    by_contra hnot_tendsto
    rw [tendsto_nhds] at hnot_tendsto
    push Not at hnot_tendsto
    obtain ⟨W, hW_open, hp₀_W, hnot_ev_W⟩ := hnot_tendsto
    have hfreq : ∃ᶠ n in atTop, seq n ∉ W := Filter.not_eventually.mp hnot_ev_W
    have hsub : jointSaddleMap f z ⊆ W := by
      rw [hp₀_eq, singleton_subset_iff]; exact hp₀_W
    have hev_nhds := huhc.forall_isOpen W hW_open hsub
    obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_nhds
    obtain ⟨hv_seq, hw_seq, hgap_g⟩ := isSaddleOptimizingSeq_iff.mp hseq
    have hlo_ev : ∀ᶠ n in atTop,
        supInfVal g - (((ε / 2) / 3 : ℝ) : EReal) < supInfMarginal g (seq n).1 := by
      have hlt : supInfVal g - (((ε / 2) / 3 : ℝ) : EReal) < supInfVal g := by
        rw [← hg2.coe_toReal_supInfVal, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
        linarith
      exact hv_seq (Ioi_mem_nhds hlt)
    have hhi_ev : ∀ᶠ n in atTop,
        infSupMarginal g (seq n).2 < infSupVal g + (((ε / 2) / 3 : ℝ) : EReal) := by
      have hlt : infSupVal g < infSupVal g + (((ε / 2) / 3 : ℝ) : EReal) := by
        rw [← hg4.coe_toReal_infSupVal, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
      exact hw_seq (Iio_mem_nhds hlt)
    obtain ⟨n, hn_notW, hn_lo, hn_hi⟩ := (hfreq.and_eventually (hlo_ev.and hhi_ev)).exists
    have hsp_eps : IsEpsSaddlePoint g (ε / 2) (seq n) :=
      isEpsSaddlePoint_iff.mpr ⟨hgap_g, half_pos hε_pos, hn_lo, hn_hi⟩
    obtain ⟨dk, dr, _, _, _, _, hdk_lt, hdr_lt, hsp_pert⟩ :=
      epsSaddlePoint_variational_principle hg1 hg2 hg3 hg4 hsp_eps
    let dz : (X × Y) →ᵇ ℝ := separablePerturbBCF (-dk) dr
    have hdz_norm : ‖dz‖ < ε := by
      calc
        ‖dz‖ ≤ ‖-dk‖ + ‖dr‖ := norm_separablePerturbBCF_le (-dk) dr
        _ = ‖dk‖ + ‖dr‖ := by rw [norm_neg]
        _ < ε / 2 + ε / 2 := add_lt_add hdk_lt hdr_lt
        _ = ε := add_halves ε
    have hdist : dist (z + dz) z < ε := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hdz_norm
    have hmem_pert : seq n ∈ jointSaddleMap f (z + dz) := by
      rw [mem_jointSaddleMap]
      have hEq : (fun q : X × Y ↦ f q + ((z + dz) q : EReal)) =
          fun q : X × Y ↦ g q - (dk q.1 : EReal) + (dr q.2 : EReal) := by
        funext q
        dsimp [g, dz]
        rw [FunLike.coe_add, Pi.add_apply, separablePerturbBCF_apply,
          FunLike.coe_neg, Pi.neg_apply, ereal_sub_coe_sc,
          ← ereal_add_coe_assoc_sc, ← ereal_add_coe_assoc_sc]
      rwa [hEq]
    exact hn_notW (hball hdist hmem_pert)
  · intro hwp_ex
    obtain ⟨p₀, hwp⟩ := isWellPosedSaddlePoint_iff.mp hwp_ex
    obtain ⟨hp₀_sp, huniq, hseq⟩ := isWellPosedSaddlePointAt_iff.mp hwp
    have hgap_g : dualityGap g = 0 :=
      hp₀_sp.dualityGap_eq_zero (hp₀_sp.mem_finiteDom_of_boundedProper hg2 hg4)
    have hsingle : jointSaddleMap f z = {p₀} :=
      Set.ext fun p ↦ ⟨fun hp ↦ mem_singleton_iff.mpr (huniq p hp),
        fun hp ↦ by rw [mem_singleton_iff.mp hp]; exact hp₀_sp⟩
    refine ⟨⟨p₀, hsingle⟩, UpperHemicontinuousAt.of_forall_isOpen fun W hW_open hsub ↦ ?_⟩
    have hp₀_W : p₀ ∈ W := hsub (by rw [hsingle]; exact mem_singleton p₀)
    by_contra hnot_ev
    have hex : ∀ n : ℕ, ∃ z' : (X × Y) →ᵇ ℝ,
        dist z' z < 1 / ((n : ℝ) + 1) ∧ ∃ p : X × Y, p ∈ jointSaddleMap f z' ∧ p ∉ W := by
      intro n
      rw [Metric.eventually_nhds_iff] at hnot_ev
      push Not at hnot_ev
      obtain ⟨z', hz'_dist, hnot_sub⟩ := hnot_ev (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨p, hp_mem, hp_notW⟩ := not_subset.mp hnot_sub
      exact ⟨z', hz'_dist, p, hp_mem, hp_notW⟩
    choose zn hzn_dist pn hpn_mem hpn_notW using hex
    have hzn_norm_tendsto : Tendsto (fun n : ℕ ↦ ‖zn n - z‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      rw [← dist_eq_norm]
      exact (hzn_dist n).le
    have hpn_opt : IsSaddleOptimizingSeq g pn := by
      refine isSaddleOptimizingSeq_iff.mpr ⟨?_, ?_, hgap_g⟩
      · rw [← hg2.coe_toReal_supInfVal, ereal_tendsto_iff_of_finite_sc]
        have hdom_all : ∀ n : ℕ,
            supInfMarginal g (pn n).1 ≠ ⊥ ∧ supInfMarginal g (pn n).1 ≠ ⊤ ∧
            |(supInfMarginal g (pn n).1).toReal - (supInfVal g).toReal| ≤ 2 * ‖zn n - z‖ := by
          intro n
          let gn : X × Y → EReal := fun q ↦ f q + (zn n q : EReal)
          have hgn2 : IsSupInfMarginalBoundedProper gn :=
            isSupInfMarginalBoundedProper_add_joint h2 (zn n)
          have hgn4 : IsInfSupMarginalBoundedProper gn :=
            isInfSupMarginalBoundedProper_add_joint h4 (zn n)
          have hsp_n : IsSaddlePoint gn (pn n) := (mem_jointSaddleMap.mp (hpn_mem n))
          obtain ⟨hVn, hvn, _, _⟩ := isSaddlePoint_iff_eq_chain.mp hsp_n
          have hpn_dom_gn : pn n ∈ finiteDom gn := hsp_n.mem_finiteDom_of_boundedProper hgn2 hgn4
          have hvn_dom : (pn n).1 ∈ finiteDom (supInfMarginal gn) := by
            rw [mem_finiteDom, hvn]; exact mem_finiteDom.mp hpn_dom_gn
          have hg_eq_gn : g = fun q ↦ gn q + ((z - zn n) q : EReal) := by
            funext q; dsimp [g, gn]
            rw [FunLike.coe_sub, Pi.sub_apply, ← ereal_add_coe_assoc_sc]; congr 2; ring
          obtain ⟨hdom_n, hdiff_v⟩ := joint_perturb_marginal_diff_le (z - zn n) hvn_dom
          rw [← hg_eq_gn] at hdom_n hdiff_v
          rw [norm_sub_rev] at hdiff_v
          have hdiff_V : |(supInfVal gn).toReal - (supInfVal g).toReal| ≤ ‖zn n - z‖ := by
            have h := joint_perturb_supInfVal_diff_le hg2 (zn n - z)
            have hgn_eq : (fun q ↦ g q + ((zn n - z) q : EReal)) = gn := by
              funext q; dsimp [g, gn]
              rw [FunLike.coe_sub, Pi.sub_apply, ← ereal_add_coe_assoc_sc]; congr 2; ring
            rwa [hgn_eq] at h
          have hvn_eq_Vn : (supInfMarginal gn (pn n).1).toReal = (supInfVal gn).toReal := by
            rw [hVn]
          have hdom_pair := mem_finiteDom.mp hdom_n
          refine ⟨hdom_pair.1, hdom_pair.2, ?_⟩
          have htri := abs_add_le
            ((supInfMarginal g (pn n).1).toReal - (supInfMarginal gn (pn n).1).toReal)
            ((supInfVal gn).toReal - (supInfVal g).toReal)
          rw [hvn_eq_Vn, sub_add_sub_cancel] at htri
          rw [hvn_eq_Vn] at hdiff_v
          linarith
        refine ⟨Eventually.of_forall fun n ↦ ⟨(hdom_all n).1, (hdom_all n).2.1⟩, ?_⟩
        refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
        have hev := (hzn_norm_tendsto.const_mul 2)
          (Iio_mem_nhds (show (2 : ℝ) * 0 < η by linarith))
        filter_upwards [hev] with n hn
        rw [Real.dist_eq]
        exact ((hdom_all n).2.2).trans_lt hn
      · rw [← hg4.coe_toReal_infSupVal, ereal_tendsto_iff_of_finite_sc]
        obtain ⟨hVW_g, _, _⟩ := eq_and_finite_of_dualityGap_eq_zero hgap_g
        have hdom_all : ∀ n : ℕ,
            infSupMarginal g (pn n).2 ≠ ⊥ ∧ infSupMarginal g (pn n).2 ≠ ⊤ ∧
            |(infSupMarginal g (pn n).2).toReal - (infSupVal g).toReal| ≤ 2 * ‖zn n - z‖ := by
          intro n
          let gn : X × Y → EReal := fun q ↦ f q + (zn n q : EReal)
          have hgn2 : IsSupInfMarginalBoundedProper gn :=
            isSupInfMarginalBoundedProper_add_joint h2 (zn n)
          have hgn4 : IsInfSupMarginalBoundedProper gn :=
            isInfSupMarginalBoundedProper_add_joint h4 (zn n)
          have hsp_n : IsSaddlePoint gn (pn n) := (mem_jointSaddleMap.mp (hpn_mem n))
          obtain ⟨hVn, hvn, hwn, _⟩ := isSaddlePoint_iff_eq_chain.mp hsp_n
          have hpn_dom_gn : pn n ∈ finiteDom gn := hsp_n.mem_finiteDom_of_boundedProper hgn2 hgn4
          have hwn_dom : (pn n).2 ∈ finiteDom (infSupMarginal gn) := by
            rw [mem_finiteDom, ← hwn]; exact mem_finiteDom.mp hpn_dom_gn
          have hg_eq_gn : g = fun q ↦ gn q + ((z - zn n) q : EReal) := by
            funext q; dsimp [g, gn]
            rw [FunLike.coe_sub, Pi.sub_apply, ← ereal_add_coe_assoc_sc]; congr 2; ring
          obtain ⟨hdom_n, hdiff_w⟩ := joint_perturb_infSupMarginal_diff_le (z - zn n) hwn_dom
          rw [← hg_eq_gn] at hdom_n hdiff_w
          rw [norm_sub_rev] at hdiff_w
          have hWn_eq_Vn : infSupMarginal gn (pn n).2 = supInfVal gn :=
            hwn.symm.trans (hvn.symm.trans hVn.symm)
          have hdiff_V : |(supInfVal gn).toReal - (infSupVal g).toReal| ≤ ‖zn n - z‖ := by
            rw [← hVW_g]
            have h := joint_perturb_supInfVal_diff_le hg2 (zn n - z)
            have hgn_eq : (fun q ↦ g q + ((zn n - z) q : EReal)) = gn := by
              funext q; dsimp [g, gn]
              rw [FunLike.coe_sub, Pi.sub_apply, ← ereal_add_coe_assoc_sc]; congr 2; ring
            rwa [hgn_eq] at h
          have hdom_pair := mem_finiteDom.mp hdom_n
          refine ⟨hdom_pair.1, hdom_pair.2, ?_⟩
          have htri := abs_add_le
            ((infSupMarginal g (pn n).2).toReal - (infSupMarginal gn (pn n).2).toReal)
            ((supInfVal gn).toReal - (infSupVal g).toReal)
          rw [hWn_eq_Vn, sub_add_sub_cancel] at htri
          rw [hWn_eq_Vn] at hdiff_w
          linarith
        refine ⟨Eventually.of_forall fun n ↦ ⟨(hdom_all n).1, (hdom_all n).2.1⟩, ?_⟩
        refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
        have hev := (hzn_norm_tendsto.const_mul 2)
          (Iio_mem_nhds (show (2 : ℝ) * 0 < η by linarith))
        filter_upwards [hev] with n hn
        rw [Real.dist_eq]
        exact ((hdom_all n).2.2).trans_lt hn
    have hpn_tendsto : Tendsto pn atTop (𝓝 p₀) := hseq pn hpn_opt
    obtain ⟨N, hN_W⟩ := (hpn_tendsto.eventually (hW_open.mem_nhds hp₀_W)).exists
    exact hpn_notW N hN_W

/-- Characterization of saddle-point well-posedness via the separable perturbation correspondence
$S_f$: on completely regular spaces $X$ and $Y$, under `(A1)`–`(A4)`, the mapping $S_f$ is
single-valued (a singleton) and upper semicontinuous (`UpperHemicontinuousAt`) at
$(s, u) \in C_b(X) \times C_b(Y)$ if and only if the saddle-point problem for
$f(x, y) + s(x) + u(y)$ is well-posed. -/
theorem isWellPosedSaddlePoint_add_separable_iff_upperHemicontinuousAt
    [T35Space X] [T35Space Y]
    {f : X × Y → EReal}
    (h1 : IsSliceUpperSemicontinuous f) (h2 : IsSupInfMarginalBoundedProper f)
    (h3 : IsSliceLowerSemicontinuous f) (h4 : IsInfSupMarginalBoundedProper f)
    (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) :
    ((∃ p₀ : X × Y, separableSaddleMap f (s, u) = {p₀}) ∧
      UpperHemicontinuousAt (separableSaddleMap f) (s, u)) ↔
      IsWellPosedSaddlePoint
        (fun q : X × Y ↦ f q + (s q.1 : EReal) + (u q.2 : EReal)) := by
  let g : X × Y → EReal := fun q ↦ f q + (s q.1 : EReal) + (u q.2 : EReal)
  have hg1 : IsSliceUpperSemicontinuous g := isSliceUpperSemicontinuous_add_separable h1 s u
  have hg2 : IsSupInfMarginalBoundedProper g := isSupInfMarginalBoundedProper_add_separable h2 s u
  have hg3 : IsSliceLowerSemicontinuous g := isSliceLowerSemicontinuous_add_separable h3 s u
  have hg4 : IsInfSupMarginalBoundedProper g := isInfSupMarginalBoundedProper_add_separable h4 s u
  have hg_eq_joint : g = fun q ↦ f q + (separablePerturbBCF s u q : EReal) := by
    funext q
    rw [separablePerturbBCF_apply]
    exact (ereal_add_coe_assoc_sc (f q) (s q.1) (u q.2)).symm
  constructor
  · rintro ⟨⟨p₀, hp₀_eq⟩, huhc⟩
    have hp₀_sp : IsSaddlePoint g p₀ := by
      have : p₀ ∈ separableSaddleMap f (s, u) := by rw [hp₀_eq]; exact mem_singleton p₀
      exact this
    have huniq : ∀ p : X × Y, IsSaddlePoint g p → p = p₀ := fun p hp ↦ by
      have : p ∈ separableSaddleMap f (s, u) := hp
      rwa [hp₀_eq, mem_singleton_iff] at this
    refine isWellPosedSaddlePoint_iff.mpr ⟨p₀, isWellPosedSaddlePointAt_iff.mpr ⟨hp₀_sp, huniq, ?_⟩⟩
    intro seq hseq
    by_contra hnot_tendsto
    rw [tendsto_nhds] at hnot_tendsto
    push Not at hnot_tendsto
    obtain ⟨W, hW_open, hp₀_W, hnot_ev_W⟩ := hnot_tendsto
    have hfreq : ∃ᶠ n in atTop, seq n ∉ W := Filter.not_eventually.mp hnot_ev_W
    have hsub : separableSaddleMap f (s, u) ⊆ W := by
      rw [hp₀_eq, singleton_subset_iff]; exact hp₀_W
    have hev_nhds := huhc.forall_isOpen W hW_open hsub
    obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_nhds
    obtain ⟨hv_seq, hw_seq, hgap_g⟩ := isSaddleOptimizingSeq_iff.mp hseq
    have hlo_ev : ∀ᶠ n in atTop,
        supInfVal g - ((ε / 3 : ℝ) : EReal) < supInfMarginal g (seq n).1 := by
      have hlt : supInfVal g - ((ε / 3 : ℝ) : EReal) < supInfVal g := by
        rw [← hg2.coe_toReal_supInfVal, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith
      exact hv_seq (Ioi_mem_nhds hlt)
    have hhi_ev : ∀ᶠ n in atTop,
        infSupMarginal g (seq n).2 < infSupVal g + ((ε / 3 : ℝ) : EReal) := by
      have hlt : infSupVal g < infSupVal g + ((ε / 3 : ℝ) : EReal) := by
        rw [← hg4.coe_toReal_infSupVal, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
      exact hw_seq (Iio_mem_nhds hlt)
    obtain ⟨n, hn_notW, hn_lo, hn_hi⟩ := (hfreq.and_eventually (hlo_ev.and hhi_ev)).exists
    have hsp_eps : IsEpsSaddlePoint g ε (seq n) :=
      isEpsSaddlePoint_iff.mpr ⟨hgap_g, hε_pos, hn_lo, hn_hi⟩
    obtain ⟨dk, dr, _, _, _, _, hdk_lt, hdr_lt, hsp_pert⟩ :=
      epsSaddlePoint_variational_principle hg1 hg2 hg3 hg4 hsp_eps
    have hdist : dist (s - dk, u + dr) (s, u) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hdk_lt
      · rw [dist_eq_norm, add_sub_cancel_left]; exact hdr_lt
    have hmem_pert : seq n ∈ separableSaddleMap f (s - dk, u + dr) := by
      rw [mem_separableSaddleMap]
      have hEq : (fun q : X × Y ↦ f q + ((s - dk) q.1 : EReal) + ((u + dr) q.2 : EReal)) =
          fun q : X × Y ↦ g q - (dk q.1 : EReal) + (dr q.2 : EReal) := by
        funext q
        dsimp [g]
        rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
          ereal_sub_coe_sc, ← ereal_add_coe_assoc_sc, ← ereal_add_coe_assoc_sc,
          ← ereal_add_coe_assoc_sc, ← ereal_add_coe_assoc_sc]
        congr 1; congr 1; ring
      rwa [hEq]
    exact hn_notW (hball hdist hmem_pert)
  · intro hwp
    have hwp_joint :
        IsWellPosedSaddlePoint (fun q : X × Y ↦ f q + (separablePerturbBCF s u q : EReal)) := by
      rwa [← hg_eq_joint]
    obtain ⟨⟨p₀, hp₀_joint⟩, huhc_joint⟩ :=
      (isWellPosedSaddlePoint_add_joint_iff_upperHemicontinuousAt h1 h2 h3 h4
        (separablePerturbBCF s u)).mpr hwp_joint
    let embed : (X →ᵇ ℝ) × (Y →ᵇ ℝ) → (X × Y) →ᵇ ℝ := fun su ↦ separablePerturbBCF su.1 su.2
    have hcont_embed : Continuous embed := by
      refine continuous_iff_continuousAt.mpr fun su₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨ε / 2, half_pos hε, fun su hdist ↦ ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hdist
      rw [dist_eq_norm]
      have hsub_eq : embed su - embed su₀ = separablePerturbBCF (su.1 - su₀.1) (su.2 - su₀.2) := by
        ext p
        simp only [embed, FunLike.coe_sub, Pi.sub_apply, separablePerturbBCF_apply]
        ring
      rw [hsub_eq]
      calc
        ‖separablePerturbBCF (su.1 - su₀.1) (su.2 - su₀.2)‖
            ≤ ‖su.1 - su₀.1‖ + ‖su.2 - su₀.2‖ := norm_separablePerturbBCF_le _ _
        _ = dist su.1 su₀.1 + dist su.2 su₀.2 := by rw [dist_eq_norm, dist_eq_norm]
        _ < ε / 2 + ε / 2 := add_lt_add hdist.1 hdist.2
        _ = ε := add_halves ε
    have hcomp_eq : separableSaddleMap f = jointSaddleMap f ∘ embed :=
      funext fun su ↦ separableSaddleMap_eq_jointSaddleMap f su.1 su.2
    rw [hcomp_eq]
    have huhc_emb : UpperHemicontinuousAt (jointSaddleMap f) (embed (s, u)) := huhc_joint
    exact ⟨⟨p₀, hp₀_joint⟩, huhc_emb.comp (hcont_embed.continuousAt (x := (s, u)))⟩

end UpperSemicontinuity

/-! ### Concrete intended-domain non-vacuity benchmark on `ℝ × ℝ` -/

section ConcreteBenchmark

/-- The coercive quadratic saddle function $f(x, y) := -x^2 + y^2$ on
$\mathbb{R} \times \mathbb{R}$. -/
def quadSaddleFn (p : ℝ × ℝ) : EReal :=
  ((-(p.1 ^ 2) + p.2 ^ 2 : ℝ) : EReal)

theorem quadSaddleFn_def (p : ℝ × ℝ) :
    quadSaddleFn p = ((-(p.1 ^ 2) + p.2 ^ 2 : ℝ) : EReal) := by
  rfl

/-- Marginal infimum of `quadSaddleFn` is $v_f(x) = -x^2$. -/
theorem supInfMarginal_quadSaddleFn (x : ℝ) :
    supInfMarginal quadSaddleFn x = ((-(x ^ 2) : ℝ) : EReal) := by
  rw [supInfMarginal_def]
  refine le_antisymm
    ((iInf_le (fun y : ℝ ↦ quadSaddleFn (x, y)) 0).trans_eq (by simp [quadSaddleFn_def]))
    (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (by linarith [sq_nonneg y]))

/-- Marginal supremum of `quadSaddleFn` is $w_f(y) = y^2$. -/
theorem infSupMarginal_quadSaddleFn (y : ℝ) :
    infSupMarginal quadSaddleFn y = ((y ^ 2 : ℝ) : EReal) := by
  rw [infSupMarginal_def]
  refine le_antisymm (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (by linarith [sq_nonneg x]))
    ((show ((y ^ 2 : ℝ) : EReal) = quadSaddleFn (0, y) by simp [quadSaddleFn_def]).le.trans
      (le_iSup (fun x : ℝ ↦ quadSaddleFn (x, y)) 0))

private lemma quadSaddleFn_A1 : IsSliceUpperSemicontinuous quadSaddleFn :=
  isSliceUpperSemicontinuous_iff.mpr fun y ↦ by
    simp_rw [quadSaddleFn_def]
    have hcont : Continuous (fun x : ℝ ↦ ((-(x ^ 2) + y ^ 2 : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr ((continuous_id.pow 2).neg.add continuous_const)
    exact hcont.upperSemicontinuous

private lemma quadSaddleFn_A2 : IsSupInfMarginalBoundedProper quadSaddleFn :=
  isSupInfMarginalBoundedProper_iff.mpr
    ⟨isRealBoundedAbove_iff.mpr ⟨0, fun x ↦ by
        rw [supInfMarginal_quadSaddleFn, EReal.coe_le_coe_iff]; linarith [sq_nonneg x]⟩,
      isFiniteProper_iff.mpr ⟨0, by
        rw [mem_finiteDom, supInfMarginal_quadSaddleFn]
        exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩⟩

private lemma quadSaddleFn_A3 : IsSliceLowerSemicontinuous quadSaddleFn :=
  isSliceLowerSemicontinuous_iff.mpr fun x ↦ by
    simp_rw [quadSaddleFn_def]
    have hcont : Continuous (fun y : ℝ ↦ ((-(x ^ 2) + y ^ 2 : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (continuous_const.add (continuous_id.pow 2))
    exact hcont.lowerSemicontinuous

private lemma quadSaddleFn_A4 : IsInfSupMarginalBoundedProper quadSaddleFn :=
  isInfSupMarginalBoundedProper_iff.mpr
    ⟨isRealBoundedBelow_iff.mpr
      ⟨0, fun y ↦ by rw [infSupMarginal_quadSaddleFn, EReal.coe_le_coe_iff]; exact sq_nonneg y⟩,
      isFiniteProper_iff.mpr ⟨0, by
        rw [mem_finiteDom, infSupMarginal_quadSaddleFn]
        exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩⟩

private lemma supInfVal_quadSaddleFn : supInfVal quadSaddleFn = 0 := by
  rw [supInfVal_def]
  refine le_antisymm (iSup_le fun x ↦ by
    rw [supInfMarginal_quadSaddleFn, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [sq_nonneg x])
    ((show (0 : EReal) = supInfMarginal quadSaddleFn 0 by
      simp [supInfMarginal_quadSaddleFn]).le.trans
      (le_iSup (supInfMarginal quadSaddleFn) 0))

private lemma infSupVal_quadSaddleFn : infSupVal quadSaddleFn = 0 := by
  rw [infSupVal_def]
  refine le_antisymm ((iInf_le (infSupMarginal quadSaddleFn) 0).trans_eq
    (by simp [infSupMarginal_quadSaddleFn]))
    (le_iInf fun y ↦ by
      rw [infSupMarginal_quadSaddleFn, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact sq_nonneg y)

private lemma dualityGap_quadSaddleFn : dualityGap quadSaddleFn = 0 := by
  rw [dualityGap_def, infSupVal_quadSaddleFn, supInfVal_quadSaddleFn]; simp

/-- Joint non-vacuity theorem on $\mathbb{R} \times \mathbb{R}$: `quadSaddleFn` simultaneously
satisfies `(A1)`–`(A4)`, has zero duality gap, is sup-well-posed at $0$, inf-well-posed at $0$,
and saddle-point well-posed at $(0, 0)$, and has single-valued upper semicontinuous solution
correspondences $S_f$ at $(0, 0)$ and $\widetilde{S}_f$ at $0$. -/
theorem quadSaddleFn_wellPosed_and_usc :
    IsSliceUpperSemicontinuous quadSaddleFn ∧ IsSupInfMarginalBoundedProper quadSaddleFn ∧
      IsSliceLowerSemicontinuous quadSaddleFn ∧ IsInfSupMarginalBoundedProper quadSaddleFn ∧
      dualityGap quadSaddleFn = 0 ∧
      IsSupWellPosedAt quadSaddleFn 0 ∧
      IsInfWellPosedAt quadSaddleFn 0 ∧
      IsWellPosedSaddlePointAt quadSaddleFn (0, 0) ∧
      separableSaddleMap quadSaddleFn (0, 0) = {(0, 0)} ∧
      UpperHemicontinuousAt (separableSaddleMap quadSaddleFn) (0, 0) ∧
      jointSaddleMap quadSaddleFn 0 = {(0, 0)} ∧
      UpperHemicontinuousAt (jointSaddleMap quadSaddleFn) 0 := by
  have hA1 := quadSaddleFn_A1
  have hA2 := quadSaddleFn_A2
  have hA3 := quadSaddleFn_A3
  have hA4 := quadSaddleFn_A4
  have hgap := dualityGap_quadSaddleFn
  have hsup : IsSupWellPosedAt quadSaddleFn 0 := by
    rw [isSupWellPosedAt_iff, ← isStrongMinAt_neg_iff]
    have hEq : (-supInfMarginal quadSaddleFn) = fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal) := by
      funext x; simp [supInfMarginal_quadSaddleFn, ← EReal.coe_neg]
    rw [hEq]
    exact isStrongMinAt_sq_zero
  have hinf : IsInfWellPosedAt quadSaddleFn 0 := by
    rw [isInfWellPosedAt_iff]
    have hEq : infSupMarginal quadSaddleFn = fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal) :=
      funext infSupMarginal_quadSaddleFn
    rw [hEq]
    exact isStrongMinAt_sq_zero
  have hwp_at : IsWellPosedSaddlePointAt quadSaddleFn (0, 0) :=
    (isWellPosedSaddlePointAt_and_dualityGap_eq_zero_iff.mpr ⟨hsup, hinf, hgap⟩).1
  have hwp : IsWellPosedSaddlePoint quadSaddleFn := isWellPosedSaddlePoint_iff.mpr ⟨(0, 0), hwp_at⟩
  have hwp_sep : IsWellPosedSaddlePoint
      (fun q : ℝ × ℝ ↦
        quadSaddleFn q + ((0 : ℝ →ᵇ ℝ) q.1 : EReal) + ((0 : ℝ →ᵇ ℝ) q.2 : EReal)) := by
    simpa using hwp
  have hwp_jnt : IsWellPosedSaddlePoint
      (fun q : ℝ × ℝ ↦ quadSaddleFn q + ((0 : (ℝ × ℝ) →ᵇ ℝ) q : EReal)) := by
    simpa using hwp
  obtain ⟨⟨p_sep, hp_sep⟩, huhc_sep⟩ :=
    (isWellPosedSaddlePoint_add_separable_iff_upperHemicontinuousAt hA1 hA2 hA3 hA4 0 0).mpr hwp_sep
  obtain ⟨⟨p_jnt, hp_jnt⟩, huhc_jnt⟩ :=
    (isWellPosedSaddlePoint_add_joint_iff_upperHemicontinuousAt hA1 hA2 hA3 hA4 0).mpr hwp_jnt
  have h0_mem_sep : (0, 0) ∈ separableSaddleMap quadSaddleFn (0, 0) := by
    rw [mem_separableSaddleMap]
    simpa using (isWellPosedSaddlePointAt_iff.mp hwp_at).1
  have h0_mem_jnt : (0, 0) ∈ jointSaddleMap quadSaddleFn 0 := by
    rw [mem_jointSaddleMap]
    simpa using (isWellPosedSaddlePointAt_iff.mp hwp_at).1
  rw [hp_sep, mem_singleton_iff] at h0_mem_sep
  rw [hp_jnt, mem_singleton_iff] at h0_mem_jnt
  subst h0_mem_sep
  subst h0_mem_jnt
  exact ⟨hA1, hA2, hA3, hA4, hgap, hsup, hinf, hwp_at, hp_sep, huhc_sep, hp_jnt, huhc_jnt⟩

/-- Concrete non-degenerate perturbation witness on $\mathbb{R} \times \mathbb{R}$ instantiating
`saddle_point_variational_wellPosed` (Theorems 3.3 and 4.3) for `quadSaddleFn` at $(1, 1)$ with
$\varepsilon' = 2$, $\varepsilon'' = 2$, and $\delta = 1$. -/
theorem quadSaddleFn_perturbation_wellPosed :
    ∃ (k k' : ℝ →ᵇ ℝ) (r r' : ℝ →ᵇ ℝ),
      (∀ x : ℝ, 0 ≤ k x) ∧ (∀ x : ℝ, 0 ≤ k' x) ∧
      (∀ y : ℝ, 0 ≤ r y) ∧ (∀ y : ℝ, 0 ≤ r' y) ∧
      k 1 = 0 ∧ k' 1 = 0 ∧ r 1 = 0 ∧ r' 1 = 0 ∧
      ‖k‖ < 2 * 2 + 2 + (dualityGap quadSaddleFn).toReal ∧
      ‖r‖ < 2 + 2 * 2 + (dualityGap quadSaddleFn).toReal ∧
      ‖k'‖ < 1 ∧ ‖r'‖ < 1 ∧
      IsSaddlePoint
        (fun z : ℝ × ℝ ↦ quadSaddleFn z - (k z.1 : EReal) + (r z.2 : EReal)) (1, 1) ∧
      (let g : ℝ × ℝ → EReal :=
        fun z ↦ quadSaddleFn z - (k z.1 : EReal) + (r z.2 : EReal) -
          (k' z.1 : EReal) + (r' z.2 : EReal)
      IsSupWellPosedAt g 1 ∧ IsInfWellPosedAt g 1 ∧ IsWellPosedSaddlePointAt g (1, 1)) := by
  have hx₀ : supInfVal quadSaddleFn - ((2 : ℝ) : EReal) < supInfMarginal quadSaddleFn 1 := by
    rw [supInfVal_quadSaddleFn, supInfMarginal_quadSaddleFn, ← EReal.coe_zero, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff]
    norm_num
  have hy₀ : infSupMarginal quadSaddleFn 1 < infSupVal quadSaddleFn + ((2 : ℝ) : EReal) := by
    rw [infSupVal_quadSaddleFn, infSupMarginal_quadSaddleFn, ← EReal.coe_zero, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    norm_num
  exact saddle_point_variational_wellPosed quadSaddleFn_A1 quadSaddleFn_A2
    quadSaddleFn_A3 quadSaddleFn_A4 (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) hx₀ hy₀

end ConcreteBenchmark

end Papers.arxiv_2306_14001
