/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2303_10997.NecessaryConditions
public import Papers.arxiv_2303_10997.Sufficiency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.GDelta.Basic
import Papers.arxiv_2303_10997.SchwarzianODE

/-!
# Main Characterization Theorem for Arithmetic-Mean Invariance

Formalization of the main characterization theorem (`main_theorem`) for the invariance of the
$2$-variable arithmetic mean with respect to two generalized Bajraktarević means
`bajraktarevicMean2 I f p` and `bajraktarevicMean2 I g q` on a nonempty open real interval
`Real.IsOpenInterval` when $f, g$ are $C^4$ with nonvanishing first derivatives, $p$ is $C^2$,
$q$ is positive on $I$, and $P := \{x \in I \mid p_0(x) = p_1(x)\}$ is nowhere dense in $I$
(`arXiv:2303.10997v1`, Section 6), proved under standard Lean axioms in `Papers.arxiv_2303_10997`.

Also establishes the subspace/ambient equivalence for nowhere dense subsets of open sets in
$\mathbb{R}$ (`isNowhereDense_preimage_val_iff_of_isOpen`) and verifies joint satisfiability of
all hypotheses and equivalent conditions of `main_theorem` on a non-degenerate hyperbolic witness
with nonempty nowhere dense coincidence set $P = \{0\}$ (`main_theorem_witness`).

## Main declarations

- **Nowhere-dense extension helpers**:
  `isNowhereDense_preimage_val_iff_of_isOpen`, `eq_zero_of_isNowhereDense_subset`.
- **Main characterization theorem and witness**:
  `main_theorem`, `main_theorem_witness`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 6:
    `main_theorem`, `main_theorem_witness`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter PaperLib Set Topology

public section

/-! ### 1. Nowhere-Dense Subsets and Continuous Extension on Open Intervals -/

/-- A subset `P ⊆ I` of an open set `I ⊆ ℝ` is nowhere dense in the subspace topology of `I` if
and only if it is nowhere dense in `ℝ`. -/
theorem isNowhereDense_preimage_val_iff_of_isOpen {I P : Set ℝ} (hI : IsOpen I) (hPI : P ⊆ I) :
    IsNowhereDense ((Subtype.val ⁻¹' P) : Set I) ↔ IsNowhereDense P := by
  let Ps : Set I := Subtype.val ⁻¹' P
  constructor
  · intro hPs
    by_contra hP
    rw [IsNowhereDense] at hP
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hP
    obtain ⟨z, hzV, hzP⟩ :=
      mem_closure_iff.mp (interior_subset hy) (interior (closure P)) isOpen_interior hy
    let U : Set I := Subtype.val ⁻¹' (interior (closure P) ∩ I)
    have hU_open : IsOpen U := (isOpen_interior.inter hI).preimage continuous_subtype_val
    have hz_mem : (⟨z, hPI hzP⟩ : I) ∈ U := ⟨hzV, hPI hzP⟩
    have hU_sub : U ⊆ closure Ps := by
      intro w hw
      have hwcl : (w : ℝ) ∈ closure P := interior_subset hw.1
      rw [mem_closure_iff]
      intro S hS_open hwS
      have hSV_open : IsOpen (Subtype.val '' S) := hI.isOpenMap_subtype_val S hS_open
      obtain ⟨t, htS, htP⟩ := mem_closure_iff.mp hwcl _ hSV_open (mem_image_of_mem _ hwS)
      obtain ⟨u, huS, rfl⟩ := htS
      exact ⟨u, huS, htP⟩
    have hne : (⟨z, hPI hzP⟩ : I) ∈ interior (closure Ps) :=
      mem_interior.mpr ⟨U, hU_sub, hU_open, hz_mem⟩
    rw [IsNowhereDense] at hPs
    rw [hPs] at hne
    exact hne
  · intro hP
    by_contra hPs
    rw [IsNowhereDense] at hPs
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hPs
    have hW_open : IsOpen (Subtype.val '' interior (closure Ps)) :=
      hI.isOpenMap_subtype_val _ isOpen_interior
    have hW_sub : Subtype.val '' interior (closure Ps) ⊆ closure P := by
      refine (image_mono interior_subset).trans ?_
      exact (image_closure_subset_closure_image continuous_subtype_val).trans
        (closure_mono (image_preimage_subset Subtype.val P))
    have hne : (x : ℝ) ∈ interior (closure P) :=
      mem_interior.mpr ⟨_, hW_sub, hW_open, mem_image_of_mem _ hx⟩
    rw [IsNowhereDense] at hP
    rw [hP] at hne
    exact hne

/-- A continuous function on an open set `I ⊆ ℝ` vanishing off a nowhere dense subset `P`
vanishes identically on `I`. -/
theorem eq_zero_of_isNowhereDense_subset {I P : Set ℝ} (hI : IsOpen I) (hP : IsNowhereDense P)
    {h : ℝ → ℝ} (hh : ContinuousOn h I) (h0 : ∀ x ∈ I, x ∉ P → h x = 0) :
    ∀ x ∈ I, h x = 0 := by
  intro x hx
  by_contra hx0
  have hmem : {y : ℝ | h y ≠ 0} ∩ I ∈ 𝓝 x :=
    inter_mem ((hh.continuousAt (hI.mem_nhds hx)).eventually_ne hx0) (hI.mem_nhds hx)
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hmem
  have hVP : V ⊆ P := by
    intro y hyV
    by_contra hyP
    exact (hV_sub hyV).1 (h0 y (hV_sub hyV).2 hyP)
  have hne : x ∈ interior (closure P) :=
    mem_interior.mpr ⟨V, hVP.trans subset_closure, hV_open, hxV⟩
  rw [IsNowhereDense] at hP
  rw [hP] at hne
  exact hne

/-! ### 2. Schwarzian Regularity Helpers -/

private lemma continuousOn_iteratedDeriv_of_contDiffOn {n k : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : Real.IsOpenInterval I) (hf : ContDiffOn ℝ n f I) (hk : k ≤ n) :
    ContinuousOn (iteratedDeriv k f) I := by
  have hcd :=
    (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI.isOpen.uniqueDiffOn).mp hf
  exact (continuousOn_congr (iteratedDerivWithin_of_isOpen hI.isOpen)).mp (hcd.1 k hk)

private lemma continuousOn_schwarzian {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    ContinuousOn (Dynamics.schwarzian f) I := by
  have hc1_raw := continuousOn_iteratedDeriv_of_contDiffOn (n := 4) hI hf (k := 1) (by omega)
  have hc1 : ContinuousOn (deriv f) I := by simpa only [iteratedDeriv_one] using hc1_raw
  have hc2 := continuousOn_iteratedDeriv_of_contDiffOn (n := 4) hI hf (k := 2) (by omega)
  have hc3 := continuousOn_iteratedDeriv_of_contDiffOn (n := 4) hI hf (k := 3) (by omega)
  have hfun : Dynamics.schwarzian f =
      fun t ↦ iteratedDeriv 3 f t / deriv f t -
        (3 / 2 : ℝ) * (iteratedDeriv 2 f t / deriv f t) ^ 2 := by
    ext t
    exact Dynamics.schwarzian_def f t
  rw [hfun]
  exact (hc3.div hc1 hf').sub (continuousOn_const.mul ((hc2.div hc1 hf').pow 2))

private lemma differentiableOn_schwarzian {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    DifferentiableOn ℝ (Dynamics.schwarzian f) I :=
  fun _ hx ↦ (hasDerivAt_schwarzian_on hI hf hf' hx).differentiableAt.differentiableWithinAt

private lemma continuousOn_deriv_schwarzian {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    ContinuousOn (deriv (Dynamics.schwarzian f)) I := by
  have hf4 : DiffOrderOn 4 f I := diffOrderOn_of_contDiffOn hf hI
  have hc1_raw := continuousOn_iteratedDeriv_of_contDiffOn (n := 4) hI hf (k := 1) (by omega)
  have hc1 : ContinuousOn (deriv f) I := by simpa only [iteratedDeriv_one] using hc1_raw
  have hc2 := continuousOn_iteratedDeriv_of_contDiffOn (n := 4) hI hf (k := 2) (by omega)
  have hc3 := continuousOn_iteratedDeriv_of_contDiffOn (n := 4) hI hf (k := 3) (by omega)
  have hc4 := continuousOn_iteratedDeriv_of_contDiffOn (n := 4) hI hf (k := 4) (by omega)
  have hden : ∀ x ∈ I, deriv f x ^ 2 ≠ 0 := fun x hx ↦ pow_ne_zero 2 (hf' x hx)
  have hcont : ContinuousOn
      (fun x ↦ (iteratedDeriv 4 f x * deriv f x - iteratedDeriv 3 f x * iteratedDeriv 2 f x) /
          deriv f x ^ 2 -
        3 * (iteratedDeriv 2 f x / deriv f x) *
          ((iteratedDeriv 3 f x * deriv f x - iteratedDeriv 2 f x ^ 2) / deriv f x ^ 2)) I :=
    (((hc4.mul hc1).sub (hc3.mul hc2)).div (hc1.pow 2) hden).sub
      ((continuousOn_const.mul (hc2.div hc1 hf')).mul
        (((hc3.mul hc1).sub (hc2.pow 2)).div (hc1.pow 2) hden))
  exact hcont.congr fun x hx ↦ (hasDerivAt_schwarzian_on hI hf4 hf' hx).deriv

/-! ### 3. Cycle Implications for `main_theorem` -/

private lemma add_sub_mean_strictBetween {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) :
    min x y < x + y - bajraktarevicMean2 I f p (x, y) ∧
      x + y - bajraktarevicMean2 I f p (x, y) < max x y := by
  have hm := strictBetween_bajraktarevicMean2 hI hfc hfm hp hx hy hne
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hm ⊢
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  · rw [min_eq_right hle, max_eq_left hle] at hm ⊢
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩

private lemma main_ii_to_iii {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f I) (hg : ContDiffOn ℝ 4 g I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (hp0 : ContDiffOn ℝ 2 (p 0) I) (hp1 : ContDiffOn ℝ 2 (p 1) I)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I) (hdiag : diag I ⊆ U)
    (hinv : IsArithmeticInvariantOn f g p q I U) :
    (ContDiffOn ℝ 2 (q 0) I ∧ ContDiffOn ℝ 2 (q 1) I) ∧
      ∀ x ∈ I,
        (_root_.partialFst (bajraktarevicMean2 I f p) (diagMap x) +
          _root_.partialFst (bajraktarevicMean2 I g q) (diagMap x) = 1) ∧
        (_root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
          _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) = 0) ∧
        (_root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
          _root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) = 0) ∧
        (_root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) +
          _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I g q)) (diagMap x) =
            0) := by
  have hf2_cd : ContDiffOn ℝ (2 : ℕ) f I := hf.of_le (by norm_num)
  have hg2_cd : ContDiffOn ℝ (2 : ℕ) g I := hg.of_le (by norm_num)
  have hfm : StrictMonoOn f I ∨ StrictAntiOn f I :=
    hI.strictMonoOn_or_strictAntiOn (hf.differentiableOn (by norm_num)) hf'
  have hgm : StrictMonoOn g I ∨ StrictAntiOn g I :=
    hI.strictMonoOn_or_strictAntiOn (hg.differentiableOn (by norm_num)) hg'
  let F := bajraktarevicMean2 I f p
  let G := bajraktarevicMean2 I g q
  let M : ℝ × ℝ → ℝ := fun z ↦ z.1 + z.2 - F z
  have hF_cd : ContDiffOn ℝ (2 : ℕ) F (I ×ˢ I) :=
    contDiffOn_bajraktarevicMean2 hI (by norm_num) hf2_cd hf' hp hp0 hp1
  have hM_cd : ContDiffOn ℝ (2 : ℕ) M U :=
    ((contDiffOn_fst.add contDiffOn_snd).sub hF_cd).mono hU_sub
  have heqG : EqOn G M U := by
    rintro ⟨x, y⟩ hxy
    have hsum := hinv.apply hxy
    dsimp only [M, G, F]
    linarith
  have hM_strict : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y :=
    fun _ _ hxy hne ↦
      add_sub_mean_strictBetween hI hf.continuousOn hfm hp (hU_sub hxy).1 (hU_sub hxy).2 hne
  have hq_cd : ContDiffOn ℝ 2 (q 0) I ∧ ContDiffOn ℝ 2 (q 1) I :=
    contDiffOn_weights_of_eqOn_strictMeanOn hI hq hg2_cd hgm hU_open hU_sub hdiag heqG hM_strict
      (isSeparatelyContDiffOn_of_contDiffOn hM_cd)
  refine ⟨hq_cd, ?_⟩
  have hf4 : DiffOrderOn 4 f I := diffOrderOn_of_contDiffOn hf hI
  have hg4 : DiffOrderOn 4 g I := diffOrderOn_of_contDiffOn hg hI
  have hp0_d : DiffOrderOn 2 (p 0) I := diffOrderOn_of_contDiffOn hp0 hI
  have hp1_d : DiffOrderOn 2 (p 1) I := diffOrderOn_of_contDiffOn hp1 hI
  have hq0_d : DiffOrderOn 2 (q 0) I := diffOrderOn_of_contDiffOn hq_cd.1 hI
  have hq1_d : DiffOrderOn 2 (q 1) I := diffOrderOn_of_contDiffOn hq_cd.2 hI
  have hF10 : HasPartialOrdOn 1 0 F U :=
    ((isSeparatelyDiffOrderOn_bajraktarevicMean2 hI le_rfl (hf4.of_le (by omega)) hf' hp
      (hp0_d.of_le (by omega)) (hp1_d.of_le (by omega))).hasPartialOrdOn_zero).mono hU_sub
  have hG10 : HasPartialOrdOn 1 0 G U :=
    ((isSeparatelyDiffOrderOn_bajraktarevicMean2 hI le_rfl (hg4.of_le (by omega)) hg' hq
      (hq0_d.of_le (by omega)) (hq1_d.of_le (by omega))).hasPartialOrdOn_zero).mono hU_sub
  have hF11 : HasPartialOrdOn 1 1 F U :=
    (theorem5_part_ii hI (hf4.of_le (by omega)) hf' hp (hp0_d.differentiableOn (by omega))
      (hp1_d.differentiableOn (by omega))).1.mono hU_sub
  have hG11 : HasPartialOrdOn 1 1 G U :=
    (theorem5_part_ii hI (hg4.of_le (by omega)) hg' hq (hq0_d.differentiableOn (by omega))
      (hq1_d.differentiableOn (by omega))).1.mono hU_sub
  have hF21 : HasPartialOrdOn 2 1 F U :=
    (theorem5_part_iii hI (hf4.of_le (by omega)) hf' hp hp0_d hp1_d).1.mono hU_sub
  have hG21 : HasPartialOrdOn 2 1 G U :=
    (theorem5_part_iii hI (hg4.of_le (by omega)) hg' hq hq0_d hq1_d).1.mono hU_sub
  have hF22 : HasPartialOrdOn 2 2 F U :=
    (theorem5_part_iv_diffOrderOn hI hf4 hf' hp hp0_d hp1_d).1.mono hU_sub
  have hG22 : HasPartialOrdOn 2 2 G U :=
    (theorem5_part_iv_diffOrderOn hI hg4 hg' hq hq0_d hq1_d).1.mono hU_sub
  have heq_add : EqOn (fun z : ℝ × ℝ ↦ F z + G z) (fun z : ℝ × ℝ ↦ z.1 + z.2) U :=
    fun z hz ↦ hinv.apply hz
  intro x hx
  have hdx : diagMap x ∈ U := hdiag (diagMap_mem_diag hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← partialFst_add_on hU_open hF10 hG10 hdx]
    have hcon := partialFst_iterate_partialSnd_iterate_congrOn hU_open heq_add 1 0 hdx
    simp only [Function.iterate_one, Function.iterate_zero, id_eq] at hcon
    exact hcon.trans (partialFst_add_fst_snd (diagMap x))
  · rw [← partialFst_partialSnd_add_on hU_open hF11 hG11 hdx]
    have hcon := partialFst_iterate_partialSnd_iterate_congrOn hU_open heq_add 1 1 hdx
    simp only [Function.iterate_one] at hcon
    exact hcon.trans (partialFst_partialSnd_add_fst_snd (diagMap x))
  · rw [← partialFst_two_partialSnd_add_on hU_open hF21 hG21 hdx]
    have hcon := partialFst_iterate_partialSnd_iterate_congrOn hU_open heq_add 2 1 hdx
    simp only [Function.iterate_one] at hcon
    exact hcon.trans (partialFst_two_partialSnd_add_fst_snd (diagMap x))
  · rw [← partialFst_two_partialSnd_two_add_on hU_open hF22 hG22 hdx]
    exact (partialFst_iterate_partialSnd_iterate_congrOn hU_open heq_add 2 2 hdx).trans
      (partialFst_two_partialSnd_two_add_fst_snd (diagMap x))

private lemma deriv_div_of_sol_pair {I : Set ℝ} (hI : Real.IsOpenInterval I) {γ : ℝ}
    {f u v : ℝ → ℝ} (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    (hv_pos : ∀ x ∈ I, 0 < v x) (hf_eq : ∀ x ∈ I, f x = u x / v x) {x : ℝ} (hx : x ∈ I) :
    deriv f x = (deriv u x * v x - u x * deriv v x) / v x ^ 2 := by
  have hev : f =ᶠ[𝓝 x] fun t ↦ u t / v t :=
    Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) hf_eq
  have hd := (hu.diffOrderOn.hasDerivAt hI one_le_two hx).fun_div
    (hv.diffOrderOn.hasDerivAt hI one_le_two hx) (hv_pos x hx).ne'
  rw [hev.deriv_eq, hd.deriv]

private lemma main_iii_to_iv {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f I) (hg : ContDiffOn ℝ 4 g I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (hp0 : ContDiffOn ℝ 2 (p 0) I) (hp1 : ContDiffOn ℝ 2 (p 1) I)
    (hP : IsNowhereDense {x ∈ I | p 0 x = p 1 x})
    (hq0 : ContDiffOn ℝ 2 (q 0) I) (hq1 : ContDiffOn ℝ 2 (q 1) I)
    (hsys : ∀ x ∈ I,
      (_root_.partialFst (bajraktarevicMean2 I f p) (diagMap x) +
        _root_.partialFst (bajraktarevicMean2 I g q) (diagMap x) = 1) ∧
      (_root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
        _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) = 0) ∧
      (_root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
        _root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) = 0) ∧
      (_root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) +
        _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I g q)) (diagMap x) =
          0)) :
    ∃ γ : ℝ, ∃ u v w z : ℝ → ℝ,
      IsSecondOrderConstSolOn I γ u ∧ IsSecondOrderConstSolOn I γ v ∧
      IsSecondOrderConstSolOn I γ w ∧ IsSecondOrderConstSolOn I γ z ∧
      (∀ x ∈ I, 0 < v x) ∧ (∀ x ∈ I, 0 < z x) ∧
      LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v] ∧
      LinearIndependent ℝ ![I.domRestrict w, I.domRestrict z] ∧
      (∀ x ∈ I, f x = u x / v x) ∧ (∀ x ∈ I, g x = w x / z x) ∧
      (∀ x ∈ I, p 0 x * q 0 x = v x * z x) ∧ (∀ x ∈ I, p 1 x * q 1 x = v x * z x) := by
  have hf4 : DiffOrderOn 4 f I := diffOrderOn_of_contDiffOn hf hI
  have hg4 : DiffOrderOn 4 g I := diffOrderOn_of_contDiffOn hg hI
  have hp0_d : DiffOrderOn 2 (p 0) I := diffOrderOn_of_contDiffOn hp0 hI
  have hp1_d : DiffOrderOn 2 (p 1) I := diffOrderOn_of_contDiffOn hp1 hI
  have hq0_d : DiffOrderOn 2 (q 0) I := diffOrderOn_of_contDiffOn hq0 hI
  have hq1_d : DiffOrderOn 2 (q 1) I := diffOrderOn_of_contDiffOn hq1 hI
  obtain ⟨h1oc, hpq_eq⟩ := lemma1OC hI (hf4.of_le (by omega)) (hg4.of_le (by omega)) hf' hg'
    hp hq 0 hp0.continuousOn hq0.continuousOn (fun x hx ↦ by simpa using (hsys x hx).1)
  obtain ⟨h2oc, δ, -, hga⟩ := lemma2OC hI (hf4.of_le (by omega)) (hg4.of_le (by omega)) hf' hg'
    hp hq (hp0_d.differentiableOn (by omega)) (hp1_d.differentiableOn (by omega))
    (hq0_d.differentiableOn (by omega)) (hq1_d.differentiableOn (by omega))
    h1oc (fun x hx ↦ (hsys x hx).2.1)
  obtain ⟨h3oc, hpS⟩ := lemma3OC hI (hf4.of_le (by omega)) (hg4.of_le (by omega)) hf' hg'
    hp hq hp0_d hp1_d hq0_d hq1_d h1oc h2oc (fun x hx ↦ (hsys x hx).2.2.1)
  obtain ⟨-, hpS_add⟩ := lemma4OC hI hf4 hg4 hf' hg' hp hq hp0_d hp1_d hq0_d hq1_d
    h1oc h2oc h3oc (fun x hx ↦ (hsys x hx).2.2.2)
  have hS_sub_cont : ContinuousOn (fun x ↦ Dynamics.schwarzian f x - Dynamics.schwarzian g x) I :=
    (continuousOn_schwarzian hI hf hf').sub (continuousOn_schwarzian hI hg hg')
  have hS_eq : ∀ x ∈ I, Dynamics.schwarzian f x = Dynamics.schwarzian g x := by
    have hzero := eq_zero_of_isNowhereDense_subset hI.isOpen hP hS_sub_cont fun x hx hxP ↦ by
      have hp_ne : p 0 x - p 1 x ≠ 0 := sub_ne_zero.mpr fun heq ↦ hxP ⟨hx, heq⟩
      exact (mul_eq_zero.mp (hpS x hx)).resolve_left hp_ne
    intro x hx
    exact sub_eq_zero.mp (hzero x hx)
  have hSd_add_cont : ContinuousOn
      (fun x ↦ deriv (Dynamics.schwarzian f) x + deriv (Dynamics.schwarzian g) x) I :=
    (continuousOn_deriv_schwarzian hI hf hf').add (continuousOn_deriv_schwarzian hI hg hg')
  have hSd_add : ∀ x ∈ I, deriv (Dynamics.schwarzian f) x + deriv (Dynamics.schwarzian g) x = 0 :=
    eq_zero_of_isNowhereDense_subset hI.isOpen hP hSd_add_cont fun x hx hxP ↦ by
      have hp_ne : p 0 x - p 1 x ≠ 0 := sub_ne_zero.mpr fun heq ↦ hxP ⟨hx, heq⟩
      exact (mul_eq_zero.mp (hpS_add x hx)).resolve_left hp_ne
  have hSd_f : ∀ x ∈ I, deriv (Dynamics.schwarzian f) x = 0 := by
    intro x hx
    have hev : Dynamics.schwarzian f =ᶠ[𝓝 x] Dynamics.schwarzian g :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) hS_eq
    have hdeq : deriv (Dynamics.schwarzian f) x = deriv (Dynamics.schwarzian g) x := hev.deriv_eq
    linarith [hSd_add x hx]
  obtain ⟨x₀, hx₀⟩ := hI.nonempty
  let γ : ℝ := -(1 / 2 : ℝ) * Dynamics.schwarzian f x₀
  have hSf_const : ∀ x ∈ I, Dynamics.schwarzian f x = -2 * γ := fun x hx ↦ by
    have hconst := eq_const_of_deriv_eq_zero hI
      (differentiableOn_schwarzian hI hf4 hf') hSd_f hx hx₀
    dsimp only [γ]
    linarith
  have hSg_const : ∀ x ∈ I, Dynamics.schwarzian g x = -2 * γ := fun x hx ↦ by
    rw [← hS_eq x hx, hSf_const x hx]
  obtain ⟨u₀, v₀, hu₀, hv₀, hv₀_pos, huv₀_li, hf_eq⟩ :=
    exists_pos_sol_pair_of_schwarzian_eq hI γ (hf4.of_le (by omega)) hf' hSf_const
  obtain ⟨w, z, hw, hz, hz_pos, hwz_li, hg_eq⟩ :=
    exists_pos_sol_pair_of_schwarzian_eq hI γ (hg4.of_le (by omega)) hg' hSg_const
  let α : ℝ := deriv u₀ x₀ * v₀ x₀ - u₀ x₀ * deriv v₀ x₀
  let β : ℝ := deriv w x₀ * z x₀ - w x₀ * deriv z x₀
  have hα_ne : α ≠ 0 := wronskian_ne_zero_of_linearIndependent' hI hu₀ hv₀ huv₀_li hx₀
  have hβ_ne : β ≠ 0 := wronskian_ne_zero_of_linearIndependent' hI hw hz hwz_li hx₀
  have hW_u₀ : ∀ x ∈ I, deriv u₀ x * v₀ x - u₀ x * deriv v₀ x = α := fun x hx ↦
    wronskian_const_of_isSecondOrderConstSolOn hI hu₀ hv₀ hx hx₀
  have hW_w : ∀ x ∈ I, deriv w x * z x - w x * deriv z x = β := fun x hx ↦
    wronskian_const_of_isSecondOrderConstSolOn hI hw hz hx hx₀
  have hf_deriv : ∀ x ∈ I, deriv f x = α / v₀ x ^ 2 := fun x hx ↦ by
    rw [deriv_div_of_sol_pair hI hu₀ hv₀ hv₀_pos hf_eq hx, hW_u₀ x hx]
  have hg_deriv : ∀ x ∈ I, deriv g x = β / z x ^ 2 := fun x hx ↦ by
    rw [deriv_div_of_sol_pair hI hw hz hz_pos hg_eq hx, hW_w x hx]
  have hrad_pos : 0 < δ / (deriv f x₀ * deriv g x₀) := by
    rw [← Real.sqrt_pos, ← (hga x₀ hx₀).1]
    exact mul_pos (hp 0 x₀ hx₀) (hq 0 x₀ hx₀)
  have hη_sq_pos : 0 < δ / (α * β) := by
    rw [hf_deriv x₀ hx₀, hg_deriv x₀ hx₀] at hrad_pos
    have hvz0 : 0 < (v₀ x₀ * z x₀) ^ 2 :=
      pow_pos (mul_pos (hv₀_pos x₀ hx₀) (hz_pos x₀ hx₀)) 2
    have hv₀0 : v₀ x₀ ≠ 0 := (hv₀_pos x₀ hx₀).ne'
    have hz0 : z x₀ ≠ 0 := (hz_pos x₀ hx₀).ne'
    have hfac : δ / (α / v₀ x₀ ^ 2 * (β / z x₀ ^ 2)) = (δ / (α * β)) * (v₀ x₀ * z x₀) ^ 2 := by
      field_simp
    rw [hfac] at hrad_pos
    exact pos_of_mul_pos_left hrad_pos hvz0.le
  let η : ℝ := Real.sqrt (δ / (α * β))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hη_sq_pos
  refine ⟨γ, fun x ↦ η * u₀ x, fun x ↦ η * v₀ x, w, z,
    hu₀.smul η, hv₀.smul η, hw, hz,
    fun x hx ↦ mul_pos hη_pos (hv₀_pos x hx), hz_pos,
    linearIndependent_pair_smul_left hη_pos.ne' huv₀_li, hwz_li,
    fun x hx ↦ ?_, hg_eq, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mul_div_mul_left _ _ hη_pos.ne', hf_eq x hx]
  · rw [(hga x hx).1, hf_deriv x hx, hg_deriv x hx]
    have hvx : v₀ x ≠ 0 := (hv₀_pos x hx).ne'
    have hzx : z x ≠ 0 := (hz_pos x hx).ne'
    have hfac : δ / (α / v₀ x ^ 2 * (β / z x ^ 2)) = (δ / (α * β)) * (v₀ x * z x) ^ 2 := by
      field_simp
    rw [hfac, Real.sqrt_mul hη_sq_pos.le, Real.sqrt_sq (mul_pos (hv₀_pos x hx) (hz_pos x hx)).le]
    dsimp only [η]
    ring
  · rw [← hpq_eq x hx, (hga x hx).1, hf_deriv x hx, hg_deriv x hx]
    have hvx : v₀ x ≠ 0 := (hv₀_pos x hx).ne'
    have hzx : z x ≠ 0 := (hz_pos x hx).ne'
    have hfac : δ / (α / v₀ x ^ 2 * (β / z x ^ 2)) = (δ / (α * β)) * (v₀ x * z x) ^ 2 := by
      field_simp
    rw [hfac, Real.sqrt_mul hη_sq_pos.le, Real.sqrt_sq (mul_pos (hv₀_pos x hx) (hz_pos x hx)).le]
    dsimp only [η]
    ring

private lemma tfae_of_cycle4 {P₁ P₂ P₃ P₄ : Prop}
    (h12 : P₁ → P₂) (h23 : P₂ → P₃) (h34 : P₃ → P₄) (h41 : P₄ → P₁) :
    [P₁, P₂, P₃, P₄].TFAE := by
  refine List.tfae_of_forall (b := P₁) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h41 (h34 (h23 h)), h12⟩
  · exact ⟨fun h ↦ h41 (h34 h), fun h ↦ h23 (h12 h)⟩
  · exact ⟨h41, fun h ↦ h34 (h23 (h12 h))⟩

/-! ### 4. Main Characterization Theorem and Non-Degenerate Witness -/

/-- Main characterization theorem for arithmetic-mean invariance of two $2$-variable generalized
Bajraktarević means: on a nonempty open interval `I`, for `C^4` generators `f, g` with nonvanishing
first derivatives, `C^2` positive weights `p`, positive weights `q`, and nowhere dense coincidence
locus `P = {x ∈ I | p 0 x = p 1 x}`, global invariance on `I ×ˢ I`, local invariance on an open
neighborhood `U ⊆ I ×ˢ I` of `diag I`, `C^2` regularity of `q` together with the fourth-order
diagonal differential system, and the representation `f = u / v`, `g = w / z`,
`p 0 * q 0 = p 1 * q 1 = v * z` in terms of linearly independent solution pairs of `F'' = γ * F`
with `v > 0`, `z > 0` are pairwise equivalent. -/
theorem main_theorem {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f I) (hg : ContDiffOn ℝ 4 g I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (hp0 : ContDiffOn ℝ 2 (p 0) I) (hp1 : ContDiffOn ℝ 2 (p 1) I)
    (hP : IsNowhereDense {x ∈ I | p 0 x = p 1 x}) :
    [ IsArithmeticInvariantOn f g p q I (I ×ˢ I),
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U ⊆ I ×ˢ I ∧ diag I ⊆ U ∧
        IsArithmeticInvariantOn f g p q I U,
      (ContDiffOn ℝ 2 (q 0) I ∧ ContDiffOn ℝ 2 (q 1) I) ∧
        ∀ x ∈ I,
          (_root_.partialFst (bajraktarevicMean2 I f p) (diagMap x) +
            _root_.partialFst (bajraktarevicMean2 I g q) (diagMap x) = 1) ∧
          (_root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
            _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) = 0) ∧
          (_root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
            _root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) =
              0) ∧
          (_root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) +
            _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I g q)) (diagMap x) =
              0),
      ∃ γ : ℝ, ∃ u v w z : ℝ → ℝ,
        IsSecondOrderConstSolOn I γ u ∧ IsSecondOrderConstSolOn I γ v ∧
        IsSecondOrderConstSolOn I γ w ∧ IsSecondOrderConstSolOn I γ z ∧
        (∀ x ∈ I, 0 < v x) ∧ (∀ x ∈ I, 0 < z x) ∧
        LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v] ∧
        LinearIndependent ℝ ![I.domRestrict w, I.domRestrict z] ∧
        (∀ x ∈ I, f x = u x / v x) ∧ (∀ x ∈ I, g x = w x / z x) ∧
        (∀ x ∈ I, p 0 x * q 0 x = v x * z x) ∧ (∀ x ∈ I, p 1 x * q 1 x = v x * z x)
    ].TFAE := by
  refine tfae_of_cycle4 ?_ ?_ ?_ ?_
  · intro hi
    exact ⟨I ×ˢ I, hI.isOpen.prod hI.isOpen, Subset.rfl, diag_subset_prod I, hi⟩
  · rintro ⟨U, hU_open, hU_sub, hdiag, hinv⟩
    exact main_ii_to_iii hI hf hg hf' hg' hp hq hp0 hp1 hU_open hU_sub hdiag hinv
  · rintro ⟨⟨hq0, hq1⟩, hsys⟩
    exact main_iii_to_iv hI hf hg hf' hg' hp hq hp0 hp1 hP hq0 hq1 hsys
  · rintro ⟨γ, u, v, w, z, hu, hv, hw, hz, hv_pos, hz_pos, huv_li, hwz_li,
      hf_eq, hg_eq, hpq₀, hpq₁⟩
    exact (sufficiency_theorem hI γ hu hv hw hz hv_pos hz_pos huv_li hwz_li hp hq
      hf_eq hg_eq hpq₀ hpq₁).2.2

/-- Non-degenerate joint witness on `ℝ` (`I = Set.univ`) for all hypotheses and all four
equivalent conditions of `main_theorem`: `f(x) = tanh(x)`, `g(x) = -tanh(x)`,
`p = ![fun x ↦ 1 + x ^ 2, fun _ ↦ 1]` with nonempty nowhere dense coincidence set `{0}`, and
`q = ![fun x ↦ cosh²(x) / (1 + x²), fun x ↦ cosh²(x)]` with `γ = 1`. -/
theorem main_theorem_witness :
    let I : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ Real.sinh x / Real.cosh x
    let g : ℝ → ℝ := fun x ↦ -Real.sinh x / Real.cosh x
    let p : Fin 2 → ℝ → ℝ := ![fun x ↦ 1 + x ^ 2, fun _ ↦ 1]
    let q : Fin 2 → ℝ → ℝ := ![fun x ↦ Real.cosh x ^ 2 / (1 + x ^ 2), fun x ↦ Real.cosh x ^ 2]
    Real.IsOpenInterval I ∧
      ContDiffOn ℝ 4 f I ∧ ContDiffOn ℝ 4 g I ∧
      (∀ x ∈ I, deriv f x ≠ 0) ∧ (∀ x ∈ I, deriv g x ≠ 0) ∧
      (∀ k, ∀ x ∈ I, 0 < p k x) ∧ (∀ k, ∀ x ∈ I, 0 < q k x) ∧
      ContDiffOn ℝ 2 (p 0) I ∧ ContDiffOn ℝ 2 (p 1) I ∧
      IsNowhereDense {x ∈ I | p 0 x = p 1 x} ∧
      IsArithmeticInvariantOn f g p q I (I ×ˢ I) ∧
      (∃ U : Set (ℝ × ℝ), IsOpen U ∧ U ⊆ I ×ˢ I ∧ diag I ⊆ U ∧
        IsArithmeticInvariantOn f g p q I U) ∧
      ((ContDiffOn ℝ 2 (q 0) I ∧ ContDiffOn ℝ 2 (q 1) I) ∧
        ∀ x ∈ I,
          (_root_.partialFst (bajraktarevicMean2 I f p) (diagMap x) +
            _root_.partialFst (bajraktarevicMean2 I g q) (diagMap x) = 1) ∧
          (_root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
            _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) = 0) ∧
          (_root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) +
            _root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I g q)) (diagMap x) =
              0) ∧
          (_root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) +
            _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I g q)) (diagMap x) =
              0)) ∧
      (∃ γ : ℝ, ∃ u v w z : ℝ → ℝ,
        IsSecondOrderConstSolOn I γ u ∧ IsSecondOrderConstSolOn I γ v ∧
        IsSecondOrderConstSolOn I γ w ∧ IsSecondOrderConstSolOn I γ z ∧
        (∀ x ∈ I, 0 < v x) ∧ (∀ x ∈ I, 0 < z x) ∧
        LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v] ∧
        LinearIndependent ℝ ![I.domRestrict w, I.domRestrict z] ∧
        (∀ x ∈ I, f x = u x / v x) ∧ (∀ x ∈ I, g x = w x / z x) ∧
        (∀ x ∈ I, p 0 x * q 0 x = v x * z x) ∧ (∀ x ∈ I, p 1 x * q 1 x = v x * z x)) := by
  let I : Set ℝ := Set.univ
  let f : ℝ → ℝ := fun x ↦ Real.sinh x / Real.cosh x
  let g : ℝ → ℝ := fun x ↦ -Real.sinh x / Real.cosh x
  let p : Fin 2 → ℝ → ℝ := ![fun x ↦ 1 + x ^ 2, fun _ ↦ 1]
  let q : Fin 2 → ℝ → ℝ := ![fun x ↦ Real.cosh x ^ 2 / (1 + x ^ 2), fun x ↦ Real.cosh x ^ 2]
  have hI : Real.IsOpenInterval I := ⟨⟨0, trivial⟩, isOpen_univ, ordConnected_univ⟩
  have hcosh_pos : ∀ x : ℝ, 0 < Real.cosh x := Real.cosh_pos
  have hf_cd : ContDiffOn ℝ 4 f I :=
    (Real.contDiff_sinh.contDiffOn).div (Real.contDiff_cosh.contDiffOn)
      fun x _ ↦ (hcosh_pos x).ne'
  have hg_cd : ContDiffOn ℝ 4 g I :=
    (Real.contDiff_sinh.neg.contDiffOn).div (Real.contDiff_cosh.contDiffOn)
      fun x _ ↦ (hcosh_pos x).ne'
  have hf' : ∀ x ∈ I, deriv f x ≠ 0 := fun x _ ↦ by
    have hd := ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (hcosh_pos x).ne').deriv
    have hid : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
      have h := Real.cosh_sq_sub_sinh_sq x
      linarith [sq (Real.cosh x), sq (Real.sinh x)]
    rw [show deriv f x = (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) /
        Real.cosh x ^ 2 from hd, hid]
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 (hcosh_pos x).ne')
  have hg' : ∀ x ∈ I, deriv g x ≠ 0 := fun x hx ↦ by
    have hgf : g = fun t ↦ -f t := funext fun t ↦ by dsimp only [f, g]; ring
    rw [hgf, deriv.fun_neg]
    exact neg_ne_zero.mpr (hf' x hx)
  have h1x2 : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hp : ∀ k, ∀ x ∈ I, 0 < p k x := fun k x _ ↦ by
    fin_cases k
    · exact h1x2 x
    · exact zero_lt_one
  have hq : ∀ k, ∀ x ∈ I, 0 < q k x := fun k x _ ↦ by
    fin_cases k
    · exact div_pos (pow_pos (hcosh_pos x) 2) (h1x2 x)
    · exact pow_pos (hcosh_pos x) 2
  have hp0 : ContDiffOn ℝ 2 (p 0) I := contDiffOn_const.add (contDiffOn_id.pow 2)
  have hp1 : ContDiffOn ℝ 2 (p 1) I := contDiffOn_const
  have hP_eq : {x ∈ I | p 0 x = p 1 x} = ({0} : Set ℝ) := by
    ext x
    simp only [I, mem_ofPred_eq, mem_univ, true_and, mem_singleton_iff, p,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h
      have hx2 : x ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hx2
    · intro h
      rw [h]
      norm_num
  have hP : IsNowhereDense {x ∈ I | p 0 x = p 1 x} := by
    rw [hP_eq, IsNowhereDense, isClosed_singleton.closure_eq, interior_singleton]
  have hu : IsSecondOrderConstSolOn I 1 (genSin 1) := isSecondOrderConstSolOn_genSin I 1
  have hv : IsSecondOrderConstSolOn I 1 (genCos 1) := isSecondOrderConstSolOn_genCos I 1
  have hw : IsSecondOrderConstSolOn I 1 (fun x ↦ -genSin 1 x) := hu.neg
  have hsin1 : ∀ x : ℝ, genSin 1 x = Real.sinh x := fun x ↦ by
    rw [genSin_pos one_pos, Real.sqrt_one, one_mul, div_one]
  have hcos1 : ∀ x : ℝ, genCos 1 x = Real.cosh x := fun x ↦ by
    rw [genCos_pos one_pos, Real.sqrt_one, one_mul]
  have h4 :
      ∃ γ : ℝ, ∃ u v w z : ℝ → ℝ,
        IsSecondOrderConstSolOn I γ u ∧ IsSecondOrderConstSolOn I γ v ∧
        IsSecondOrderConstSolOn I γ w ∧ IsSecondOrderConstSolOn I γ z ∧
        (∀ x ∈ I, 0 < v x) ∧ (∀ x ∈ I, 0 < z x) ∧
        LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v] ∧
        LinearIndependent ℝ ![I.domRestrict w, I.domRestrict z] ∧
        (∀ x ∈ I, f x = u x / v x) ∧ (∀ x ∈ I, g x = w x / z x) ∧
        (∀ x ∈ I, p 0 x * q 0 x = v x * z x) ∧ (∀ x ∈ I, p 1 x * q 1 x = v x * z x) := by
    refine ⟨1, genSin 1, genCos 1, fun x ↦ -genSin 1 x, genCos 1,
      hu, hv, hw, hv,
      fun x _ ↦ by simpa only [hcos1] using hcosh_pos x,
      fun x _ ↦ by simpa only [hcos1] using hcosh_pos x,
      linearIndependent_genSin_genCos hI 1,
      (linearIndependent_pair_iff_on I _ _).mpr fun c₁ c₂ h ↦ ?_,
      fun x _ ↦ by dsimp only [f]; rw [hsin1, hcos1],
      fun x _ ↦ by dsimp only [g]; rw [hsin1, hcos1],
      fun x _ ↦ ?_,
      fun x _ ↦ ?_⟩
    · have hlin := genSin_genCos_linearIndependent_on hI 1 (c₁ := -c₁) (c₂ := c₂) fun x hx ↦ by
        linear_combination h x hx
      exact ⟨neg_eq_zero.mp hlin.1, hlin.2⟩
    · dsimp only [p, q]
      simp only [Matrix.cons_val_zero, hcos1]
      have hne : 1 + x ^ 2 ≠ 0 := (h1x2 x).ne'
      field_simp
    · dsimp only [p, q]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hcos1]
      ring
  have htfae := main_theorem hI hf_cd hg_cd hf' hg' hp hq hp0 hp1 hP
  have h1 : IsArithmeticInvariantOn f g p q I (I ×ˢ I) := (htfae.out 1 4).mpr h4
  have h2 : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U ⊆ I ×ˢ I ∧ diag I ⊆ U ∧
      IsArithmeticInvariantOn f g p q I U := (htfae.out 2 1).mpr h1
  have h3 := (htfae.out 3 1).mpr h1
  exact ⟨hI, hf_cd, hg_cd, hf', hg', hp, hq, hp0, hp1, hP, h1, h2, h3, h4⟩

end

end Papers.arxiv_2303_10997
