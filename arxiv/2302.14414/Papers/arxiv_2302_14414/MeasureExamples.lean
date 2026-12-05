module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14414.C0Spaces
public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Measure-Space Examples and Cellularity Criterion

This module formalizes the $L^\infty([0, 1])$ counterexample, $\ell_\infty(\kappa)$ examples,
and Proposition 3.4 from Section 3 of Stefano Ciaci,
*On the transfinite symmetric strong diameter two property* (`arXiv:2302.14414`):

- `Papers.arxiv_2302_14414.example_lebesgue_unitInterval_not_hasTransfiniteASSD2P`:
  refuting counterexample showing that for $\mu = \mathrm{volume}|_{[0,1]}$,
  $L^\infty([0, 1], \mu)$ fails $\mathrm{SSD2P}_{\aleph_1}$ and
  $\mathrm{1\text{-}ASSD2P}_{\lvert\mathfrak{B}_\mu\rvert}$
  (Example 3.3(iii)).
- `Papers.arxiv_2302_14414.lp_infty_nat_not_hasTransfiniteSSD2P_aleph1`,
  `Papers.arxiv_2302_14414.lp_infty_hasTransfiniteASSD2P_and_not_hasTransfiniteSSD2P_succ`:
  $\ell_\infty(\mathbb{N})$ fails $\mathrm{SSD2P}_{\aleph_1}$, while for every $\kappa > \aleph_0$,
  $\ell_\infty(\kappa)$ enjoys $\mathrm{1\text{-}ASSD2P}_\kappa$ and fails
  $\mathrm{SSD2P}_{\kappa^+}$ (Example 3.3(iii) and Section 1, line 137).
- `Papers.arxiv_2302_14414.cellularityChar_ge_of_small_intersections`,
  `Papers.arxiv_2302_14414.cellularityChar_ge_of_small_intersections_nat_witness`
  (Proposition 3.4): sufficient criterion
  for $\mathrm{cell}(X) \ge \kappa$ in $T_{2\frac{1}{2}}$ spaces via intersections of at most
  $\kappa$ neighborhoods.

## Source correspondence

- `main.tex`, `\label{section: C_0(X) spaces}` (lines 455–479) and
  Section 1 (line 137).

## Formalization notes

- Example 3.3(iii), paragraphs 2–3 (`main.tex`, lines 456–458, `arXiv:2302.14414v1`): the preprint
  states that for a regular positive Borel measure $\mu$ on a $T_4$ locally compact space,
  $L_\infty(\mu)$ enjoys $\mathrm{1\text{-}ASSD2P}_{\lvert\mathfrak{B}_\mu\rvert}$ whenever
  $\lvert\mathfrak{B}_\mu\rvert > \aleph_0$, and states $\lvert\mathfrak{B}_\mu\rvert = \kappa$
  for the counting measure on $\kappa > \aleph_0$. Theorem 3.1(ii) instead yields the cellularity
  bound $\mathrm{1\text{-}ASSD2P}_{\mathrm{cell}(S(\mathfrak{B}_\mu))}$. See
  `Papers/arxiv_2302_14414/README.md` (`## Formalization Notes`),
  `Papers.arxiv_2302_14414.lp_infty_measure_hasTransfiniteASSD2P`, and
  `example_lebesgue_unitInterval_not_hasTransfiniteASSD2P`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Cardinal ENNReal

namespace Papers.arxiv_2302_14414

universe u

/-! ### Example 3.3(iii): $L_\infty([0, 1])$ and $\ell_\infty(\kappa)$ -/

section MeasureExamples

private lemma ae_abs_le_norm_of_Lp_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ ⊤ μ) : ∀ᵐ x ∂μ, |(f : X → ℝ) x| ≤ ‖f‖ := by
  refine (ae_le_eLpNormEssSup (f := (f : X → ℝ)) (μ := μ)).mono fun x hx ↦ ?_
  rw [Lp.norm_def, ← Real.norm_eq_abs]
  have h1 : (‖(f : X → ℝ) x‖₊ : ℝ≥0∞) ≤ eLpNorm (f : X → ℝ) ⊤ μ := by
    rw [eLpNorm_exponent_top]
    · exact hx
    · exact (Lp.stronglyMeasurable f).aestronglyMeasurable
  have h2 := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne h1
  simpa using h2

private lemma lp_top_norm_le_of_ae_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {C : ℝ} (hC : 0 ≤ C) {f : Lp ℝ ⊤ μ} (hf : ∀ᵐ x ∂μ, |(f : X → ℝ) x| ≤ C) :
    ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.stronglyMeasurable f).aestronglyMeasurable]
  have hle : eLpNormEssSup (f : X → ℝ) μ ≤ ENNReal.ofReal C := by
    refine eLpNormEssSup_le_of_ae_bound (hf.mono fun x hx ↦ ?_)
    simpa [Real.norm_eq_abs] using hx
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC)

private lemma exists_sphere_eval_ge_of_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ x ∈ Metric.sphere (0 : E) 1, r < f x := by
  let r' : ℝ := max r 0
  obtain ⟨w, hw⟩ :=
    f.exists_mul_lt_of_lt_opNorm (le_max_right r 0) (by rw [hf]; exact max_lt hr zero_lt_one)
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [hw0, norm_eq_zero.mp hw0, map_zero, norm_zero, mul_zero] at hw
    exact lt_irrefl 0 hw
  let sgn : ℝ := if 0 ≤ f w then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  refine ⟨(sgn * ‖w‖⁻¹) • w, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : sgn * f w = |f w| := by
      dsimp [sgn]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hfx : f ((sgn * ‖w‖⁻¹) • w) = |f w| * ‖w‖⁻¹ := by
      rw [map_smul, smul_eq_mul, mul_comm sgn ‖w‖⁻¹, mul_assoc, hmul, mul_comm]
    have hlt : r' < |f w| * ‖w‖⁻¹ := by
      rw [← Real.norm_eq_abs]
      exact (lt_mul_inv_iff₀ hw_pos).mpr hw
    exact (le_max_left r 0).trans_lt (hlt.trans_eq hfx.symm)

private noncomputable def dyadicIco (n : ℕ) (k : Fin (2 ^ n)) : Set ℝ :=
  Set.Ico ((k.1 : ℝ) / (2 : ℝ) ^ n) (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)

private lemma dyadicIco_subset_Icc (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicIco n k ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x ⟨hx0, hx1⟩
  refine ⟨le_trans (by positivity) hx0, hx1.le.trans ?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.succ_le_of_lt k.2

private lemma measure_restrict_Icc_dyadicIco (n : ℕ) (k : Fin (2 ^ n)) :
    MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) (dyadicIco n k) =
      ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n) := by
  have hmeas : MeasurableSet (dyadicIco n k) := measurableSet_Ico
  rw [MeasureTheory.Measure.restrict_apply hmeas,
    Set.inter_eq_left.mpr (dyadicIco_subset_Icc n k)]
  dsimp [dyadicIco]
  rw [Real.volume_Ico]
  congr 1
  push_cast
  ring

private def dyadicAncestorFin (p : Σ n : ℕ, Fin (2 ^ n)) (m : ℕ) : Fin (2 ^ m) :=
  ⟨p.2.1 / 2 ^ (p.1 - m), Nat.div_lt_of_lt_mul (by
    calc p.2.1 < 2 ^ p.1 := p.2.2
      _ ≤ 2 ^ ((p.1 - m) + m) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 ^ (p.1 - m) * 2 ^ m := Nat.pow_add 2 (p.1 - m) m)⟩

private lemma dyadicAncestorFin_self (p : Σ n : ℕ, Fin (2 ^ n)) :
    dyadicAncestorFin p p.1 = p.2 := by
  ext
  simp [dyadicAncestorFin]

private lemma dyadicIco_subset_ancestor (p : Σ n : ℕ, Fin (2 ^ n)) (m : ℕ) (hm : m ≤ p.1) :
    dyadicIco p.1 p.2 ⊆ dyadicIco m (dyadicAncestorFin p m) := by
  rintro x ⟨hx0, hx1⟩
  have hpow : (2 : ℝ) ^ p.1 = (2 : ℝ) ^ m * (2 : ℝ) ^ (p.1 - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ p.1 := by positivity
  have hm1 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨?_, ?_⟩
  · dsimp only [dyadicAncestorFin]
    refine le_trans ?_ hx0
    rw [div_le_div_iff₀ hm1 hp1, hpow, ← mul_assoc]
    have hnum : ((p.2.1 / 2 ^ (p.1 - m) * 2 ^ (p.1 - m) : ℕ) : ℝ) ≤ (p.2.1 : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self p.2.1 (2 ^ (p.1 - m))
    push_cast at hnum
    simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hnum hm1.le
  · dsimp only [dyadicAncestorFin]
    refine hx1.trans_le ?_
    rw [div_le_div_iff₀ hp1 hm1, hpow, ← mul_assoc]
    have hnum : ((p.2.1 + 1 : ℕ) : ℝ) ≤
        (((p.2.1 / 2 ^ (p.1 - m) + 1) * 2 ^ (p.1 - m) : ℕ) : ℝ) := by
      have hnat : p.2.1 + 1 ≤ (p.2.1 / 2 ^ (p.1 - m) + 1) * 2 ^ (p.1 - m) := by
        rw [Nat.mul_comm]
        exact Nat.lt_mul_div_succ p.2.1 (Nat.two_pow_pos _)
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm] using
      mul_le_mul_of_nonneg_right hnum hm1.le

private lemma dyadicIco_inter_eq_ancestor (p q : Σ n : ℕ, Fin (2 ^ n)) (hpq : p.1 ≤ q.1)
    {x : ℝ} (hxp : x ∈ dyadicIco p.1 p.2) (hxq : x ∈ dyadicIco q.1 q.2) :
    dyadicAncestorFin q p.1 = p.2 := by
  ext
  change q.2.1 / 2 ^ (q.1 - p.1) = p.2.1
  have hpow : (2 : ℝ) ^ q.1 = (2 : ℝ) ^ p.1 * (2 : ℝ) ^ (q.1 - p.1) := by
    rw [← pow_add, Nat.add_sub_cancel' hpq]
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ p.1 := by positivity
  have hq1 : (0 : ℝ) < (2 : ℝ) ^ q.1 := by positivity
  have hlt1 : (p.2.1 * 2 ^ (q.1 - p.1) : ℕ) < q.2.1 + 1 := by
    have h1 : (p.2.1 : ℝ) / (2 : ℝ) ^ p.1 < ((q.2.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ q.1 :=
      hxp.1.trans_lt hxq.2
    rw [div_lt_div_iff₀ hp1 hq1, hpow, ← mul_assoc, mul_right_comm] at h1
    have h2 : (p.2.1 : ℝ) * (2 : ℝ) ^ (q.1 - p.1) < ((q.2.1 + 1 : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_right h1 hp1.le
    exact_mod_cast h2
  have hlt2 : q.2.1 < (p.2.1 + 1) * 2 ^ (q.1 - p.1) := by
    have h1 : (q.2.1 : ℝ) / (2 : ℝ) ^ q.1 < ((p.2.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ p.1 :=
      hxq.1.trans_lt hxp.2
    rw [div_lt_div_iff₀ hq1 hp1, hpow, ← mul_assoc, mul_right_comm] at h1
    have h2 : (q.2.1 : ℝ) < ((p.2.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (q.1 - p.1) :=
      lt_of_mul_lt_mul_right h1 hp1.le
    exact_mod_cast h2
  exact Nat.div_eq_of_lt_le (Nat.le_of_lt_succ hlt1) hlt2

private lemma exists_dyadicIco_subset_open {U : Set ℝ} (hU : IsOpen U)
    {x : ℝ} (hxU : x ∈ U) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ dyadicIco p.1 p.2 ∧ dyadicIco p.1 p.2 ⊆ U := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let k : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
  have hk_lt : k < 2 ^ n := by
    rw [Nat.floor_lt (mul_nonneg hx0 hpow_pos.le)]
    calc x * (2 : ℝ) ^ n < 1 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hx1 hpow_pos
      _ = ((2 ^ n : ℕ) : ℝ) := by norm_num
  have hlow : (k : ℝ) / (2 : ℝ) ^ n ≤ x := by
    rw [div_le_iff₀ hpow_pos]; exact Nat.floor_le (mul_nonneg hx0 hpow_pos.le)
  have hhigh : x < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [lt_div_iff₀ hpow_pos]
    push_cast
    exact Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)
  refine ⟨⟨n, ⟨k, hk_lt⟩⟩, ⟨hlow, hhigh⟩, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hlen : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
    push_cast; rw [one_div_pow]; ring
  constructor <;> linarith [hy.1, hy.2]

private def maximalDyadic (U : Set ℝ) : Set (Σ n : ℕ, Fin (2 ^ n)) :=
  {p | dyadicIco p.1 p.2 ⊆ U ∧
    ∀ m < p.1, ¬ dyadicIco m (dyadicAncestorFin p m) ⊆ U}

private lemma exists_maximalDyadic_above {U : Set ℝ} (p : Σ n : ℕ, Fin (2 ^ n))
    (hp : dyadicIco p.1 p.2 ⊆ U) :
    ∃ q ∈ maximalDyadic U, dyadicIco p.1 p.2 ⊆ dyadicIco q.1 q.2 := by
  classical
  have hex : ∃ m : ℕ, m ≤ p.1 ∧ dyadicIco m (dyadicAncestorFin p m) ⊆ U :=
    ⟨p.1, le_rfl, by rwa [dyadicAncestorFin_self]⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀, hsub₀⟩ := Nat.find_spec hex
  refine ⟨⟨m₀, dyadicAncestorFin p m₀⟩, ⟨hsub₀, fun m hm hsubm ↦ ?_⟩,
    dyadicIco_subset_ancestor p m₀ hm₀⟩
  have hanc_eq : dyadicAncestorFin ⟨m₀, dyadicAncestorFin p m₀⟩ m =
      dyadicAncestorFin p m := by
    ext
    dsimp only [dyadicAncestorFin]
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    exact Nat.sub_add_sub_cancel hm₀ hm.le
  rw [hanc_eq] at hsubm
  exact Nat.find_min hex hm ⟨hm.le.trans hm₀, hsubm⟩

private lemma maximalDyadic_pairwiseDisjoint (U : Set ℝ) :
    (maximalDyadic U).PairwiseDisjoint fun p ↦ dyadicIco p.1 p.2 := by
  rintro ⟨n₁, k₁⟩ hp ⟨n₂, k₂⟩ hq hpq
  change Disjoint (dyadicIco n₁ k₁) (dyadicIco n₂ k₂)
  rw [Set.disjoint_left]
  intro x hxp hxq
  rcases le_total n₁ n₂ with hle | hle
  · have hanc := dyadicIco_inter_eq_ancestor ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ hle hxp hxq
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hq.2 n₁ hlt (hanc ▸ hp.1)
    · subst heq
      rw [dyadicAncestorFin_self] at hanc
      exact hpq (congrArg (Sigma.mk n₁) hanc.symm)
  · have hanc := dyadicIco_inter_eq_ancestor ⟨n₂, k₂⟩ ⟨n₁, k₁⟩ hle hxq hxp
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hp.2 n₂ hlt (hanc ▸ hq.1)
    · subst heq
      rw [dyadicAncestorFin_self] at hanc
      exact hpq (congrArg (Sigma.mk n₂) hanc)

/-- Compiling counterexample to Example 3.3, `(iii)`,
paragraph 2 (`main.tex:456` in `arXiv:2302.14414v1`):
for Lebesgue measure $\mu = \mathrm{volume}|_{[0,1]}$ on $\mathbb{R}$, $\mu$ is a regular
nonzero finite Borel measure on a $T_4$ locally compact space whose measure algebra
$\mathfrak{B}_\mu$ is uncountable ($\lvert\mathfrak{B}_\mu\rvert = 2^{\aleph_0} > \aleph_0$),
yet $L^\infty([0, 1], \mu)$ fails $\mathrm{SSD2P}_{\aleph_1}$ and therefore fails
$\mathrm{1\text{-}ASSD2P}_{\lvert\mathfrak{B}_\mu\rvert}$. -/
theorem example_lebesgue_unitInterval_not_hasTransfiniteASSD2P :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    μ ≠ 0 ∧ IsFiniteMeasure μ ∧ Measure.Regular μ ∧
      ℵ₀ < #(MeasureAlgebra μ) ∧
      ¬ HasTransfiniteSSD2P (Lp ℝ ⊤ μ) ℵ₁ ∧
      ¬ HasTransfiniteASSD2P (Lp ℝ ⊤ μ) #(MeasureAlgebra μ) := by
  classical
  dsimp only
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have h1 : μ (Set.Icc (0 : ℝ) 1) = 1 := by simp [μ]
    simp [h0] at h1
  have hB_uncount : ℵ₀ < #(MeasureAlgebra μ) := by
    let emb : Set.Icc (0 : ℝ) 1 → MeasureAlgebra μ :=
      fun t ↦ MeasureAlgebra.mk μ (Set.Icc 0 t.1) measurableSet_Icc
    have hemb_inj : Function.Injective emb := by
      intro s t hst
      have hae : Set.Icc (0 : ℝ) s.1 =ᵐ[μ] Set.Icc (0 : ℝ) t.1 :=
        measure_symmDiff_eq_zero_iff.mp (MeasureAlgebra.mk_eq_mk_iff.mp hst)
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub1 : Set.Ioc s.1 t.1 ⊆ Set.Icc 0 t.1 \ Set.Icc 0 s.1 := fun x hx ↦
          ⟨⟨s.2.1.trans hx.1.le, hx.2⟩, fun hxs ↦ not_lt.mpr hxs.2 hx.1⟩
        have hsub2 : Set.Ioc s.1 t.1 ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
          ⟨s.2.1.trans hx.1.le, hx.2.trans t.2.2⟩
        have hdiff0 : μ (Set.Icc 0 t.1 \ Set.Icc 0 s.1) = 0 := (ae_eq_set.mp hae).2
        have hpos : 0 < μ (Set.Ioc s.1 t.1) := by
          rw [Measure.restrict_apply measurableSet_Ioc,
            Set.inter_eq_left.mpr hsub2, Real.volume_Ioc]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
        exact absurd (le_antisymm ((measure_mono hsub1).trans_eq hdiff0)
          bot_le) hpos.ne'
      · have hsub1 : Set.Ioc t.1 s.1 ⊆ Set.Icc 0 s.1 \ Set.Icc 0 t.1 := fun x hx ↦
          ⟨⟨t.2.1.trans hx.1.le, hx.2⟩, fun hxt ↦ not_lt.mpr hxt.2 hx.1⟩
        have hsub2 : Set.Ioc t.1 s.1 ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
          ⟨t.2.1.trans hx.1.le, hx.2.trans s.2.2⟩
        have hdiff0 : μ (Set.Icc 0 s.1 \ Set.Icc 0 t.1) = 0 := (ae_eq_set.mp hae).1
        have hpos : 0 < μ (Set.Ioc t.1 s.1) := by
          rw [Measure.restrict_apply measurableSet_Ioc,
            Set.inter_eq_left.mpr hsub2, Real.volume_Ioc]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hgt)
        exact absurd (le_antisymm ((measure_mono hsub1).trans_eq hdiff0)
          bot_le) hpos.ne'
    have hcard_le : #(Set.Icc (0 : ℝ) 1) ≤ #(MeasureAlgebra μ) :=
      Cardinal.mk_le_of_injective hemb_inj
    rw [Cardinal.mk_Icc_real zero_lt_one] at hcard_le
    exact Cardinal.aleph0_lt_continuum.trans_le hcard_le
  have hnot_ssd : ¬ HasTransfiniteSSD2P (Lp ℝ ⊤ μ) ℵ₁ := by
    intro hssd
    have hae_le_norm : ∀ f : Lp ℝ ⊤ μ, ∀ᵐ x ∂μ, |(f : ℝ → ℝ) x| ≤ ‖f‖ :=
      ae_abs_le_norm_of_Lp_top
    have hint_bound : ∀ (p : Σ n : ℕ, Fin (2 ^ n)) (f : Lp ℝ ⊤ μ),
        abs (∫ x in dyadicIco p.1 p.2, (f : ℝ → ℝ) x ∂μ) ≤
          ((1 : ℝ) / (2 : ℝ) ^ p.1) * ‖f‖ := by
      intro p f
      have hae' : ∀ᵐ x ∂μ, ‖(f : ℝ → ℝ) x‖ ≤ ‖f‖ :=
        (hae_le_norm f).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in dyadicIco p.1 p.2, (f : ℝ → ℝ) x ∂μ‖
          ≤ ∫ x in dyadicIco p.1 p.2, ‖(f : ℝ → ℝ) x‖ ∂μ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _ in dyadicIco p.1 p.2, ‖f‖ ∂μ :=
            MeasureTheory.integral_mono_ae
              ((MeasureTheory.Lp.memLp f).integrable le_top).norm.integrableOn
              (MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ne_top μ _)
                (hC := ENNReal.coe_ne_top))
              (hae'.filter_mono MeasureTheory.ae_restrict_le)
        _ = (1 / (2 : ℝ) ^ p.1) * ‖f‖ := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
              measure_restrict_Icc_dyadicIco, ENNReal.toReal_ofReal (by positivity)]
    let ψ (p : Σ n : ℕ, Fin (2 ^ n)) : MeasureTheory.Lp ℝ ⊤ μ →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∫ x in dyadicIco p.1 p.2, (f : ℝ → ℝ) x ∂μ
        map_add' := fun f g ↦ by
          rw [MeasureTheory.integral_congr_ae (MeasureTheory.Lp.coeFn_add f g).restrict]
          exact MeasureTheory.integral_add
            ((MeasureTheory.Lp.memLp f).integrable le_top).integrableOn
            ((MeasureTheory.Lp.memLp g).integrable le_top).integrableOn
        map_smul' := fun c f ↦ by
          rw [MeasureTheory.integral_congr_ae (MeasureTheory.Lp.coeFn_smul c f).restrict]
          simp [MeasureTheory.integral_const_mul] }
    let φ (p : Σ n : ℕ, Fin (2 ^ n)) : StrongDual ℝ (MeasureTheory.Lp ℝ ⊤ μ) :=
      ((2 : ℝ) ^ p.1) • (ψ p).mkContinuous ((1 : ℝ) / (2 : ℝ) ^ p.1) (hint_bound p)
    have hφ_norm : ∀ p : Σ n : ℕ, Fin (2 ^ n), ‖φ p‖ = 1 := by
      intro p
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
        simp only [φ, smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ p.1), one_mul]
        calc (2 : ℝ) ^ p.1 * |∫ x in dyadicIco p.1 p.2, (f : ℝ → ℝ) x ∂μ|
            ≤ (2 : ℝ) ^ p.1 * ((1 / (2 : ℝ) ^ p.1) * ‖f‖) :=
              mul_le_mul_of_nonneg_left (hint_bound p f) (by positivity)
          _ = ‖f‖ := by field_simp
      · have hIco_meas : MeasurableSet (dyadicIco p.1 p.2) := measurableSet_Ico
        let ind : Lp ℝ ⊤ μ :=
          indicatorConstLp ⊤ hIco_meas (measure_ne_top μ _) (1 : ℝ)
        have hind_norm : ‖ind‖ ≤ 1 := by
          simpa using (norm_indicatorConstLp_le
            (p := (⊤ : ℝ≥0∞)) (hs := hIco_meas)
            (hμs := measure_ne_top μ _) (c := (1 : ℝ)))
        have hind_eval : φ p ind = 1 := by
          have hae := indicatorConstLp_coeFn
            (p := (⊤ : ℝ≥0∞)) (hs := hIco_meas)
            (hμs := measure_ne_top μ _) (c := (1 : ℝ))
          simp only [φ, smul_apply, smul_eq_mul, LinearMap.mkContinuous_apply, ψ,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [integral_congr_ae hae.restrict,
            setIntegral_indicator hIco_meas]
          simp only [μ, Set.inter_self, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def, measure_restrict_Icc_dyadicIco]
          rw [ENNReal.toReal_ofReal (by positivity)]
          field_simp
        calc (1 : ℝ) = |φ p ind| := by rw [hind_eval, abs_one]
          _ ≤ ‖φ p‖ * ‖ind‖ := by rw [← Real.norm_eq_abs]; exact (φ p).le_opNorm ind
          _ ≤ ‖φ p‖ * 1 := mul_le_mul_of_nonneg_left hind_norm (norm_nonneg _)
          _ = ‖φ p‖ := mul_one _
    let A : Set (StrongDual ℝ (Lp ℝ ⊤ μ)) := Set.range φ
    have hA_sph : A ⊆ Metric.sphere 0 1 := by
      rintro _ ⟨p, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      exact hφ_norm p
    have hA_card : #A < ℵ₁ := by
      calc #A ≤ #(Σ n : ℕ, Fin (2 ^ n)) := Cardinal.mk_range_le
        _ ≤ ℵ₀ := Cardinal.mk_le_aleph0
        _ < ℵ₁ := by rw [← Cardinal.succ_aleph0]; exact Order.lt_succ ℵ₀
    obtain ⟨B, g, hB_ball, hB_rnorm, _, hBg_ball, hg_norm⟩ :=
      hssd A hA_sph hA_card (1 / 5) (by norm_num)
    let E : Set ℝ := {x : ℝ | 3 / 5 < |(g : ℝ → ℝ) x|}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_const (Lp.stronglyMeasurable g).measurable.norm
    have hE_pos : 0 < μ E := by
      by_contra h0
      have hnull : μ E = 0 := le_antisymm (not_lt.mp h0) bot_le
      have hae_le : ∀ᵐ x ∂μ, ‖(g : ℝ → ℝ) x‖ ≤ 3 / 5 := by
        rw [ae_iff]
        have hsub : {x | ¬ ‖(g : ℝ → ℝ) x‖ ≤ 3 / 5} ⊆ E := fun x hx ↦ by
          rw [Set.mem_ofPred_eq, not_le, Real.norm_eq_abs] at hx
          exact hx
        exact le_antisymm ((measure_mono hsub).trans_eq hnull) bot_le
      have hgle : ‖g‖ ≤ 3 / 5 := by
        simpa using Lp.norm_le_of_ae_bound (by norm_num) hae_le
      linarith
    have hE_lt_top : μ E < ⊤ := measure_lt_top μ E
    have hlt_54 : μ E < ENNReal.ofReal (5 / 4) * μ E := by
      have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal (5 / 4) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      rw [mul_comm (ENNReal.ofReal (5 / 4))]
      nth_rw 1 [← mul_one (μ E)]
      exact ENNReal.mul_lt_mul_right hE_pos.ne' hE_lt_top.ne h1lt
    obtain ⟨U, hEU, hU_open, hU_lt⟩ :=
      E.exists_isOpen_lt_of_lt (ENNReal.ofReal (5 / 4) * μ E) hlt_54
    have h4U_lt_5E : (4 : ℝ≥0∞) * μ U < (5 : ℝ≥0∞) * μ E := by
      have hmul : (4 : ℝ≥0∞) * μ U < (4 : ℝ≥0∞) * (ENNReal.ofReal (5 / 4) * μ E) :=
        ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofNat_ne_top hU_lt
      have h45 : (4 : ℝ≥0∞) * ENNReal.ofReal (5 / 4) = 5 := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rwa [← mul_assoc, h45] at hmul
    have hE_ico : μ (E ∩ Set.Ico (0 : ℝ) 1) = μ E := by
      have hadd := measure_inter_add_sdiff (μ := μ) E
        (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1))
      have hdiff0 : μ (E \ Set.Ico (0 : ℝ) 1) = 0 := by
        have hcompl : (E \ Set.Ico (0 : ℝ) 1) ∩ Set.Icc (0 : ℝ) 1 ⊆ {(1 : ℝ)} := fun x hx ↦ by
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ico, Set.mem_Icc,
            Set.mem_singleton_iff] at hx ⊢
          by_contra hne
          exact hx.1.2 ⟨hx.2.1, lt_of_le_of_ne hx.2.2 hne⟩
        rw [Measure.restrict_apply' measurableSet_Icc]
        exact le_antisymm ((measure_mono hcompl).trans_eq (by simp)) bot_le
      simpa [hdiff0] using hadd
    have hex_p : ∃ p : Σ n : ℕ, Fin (2 ^ n),
        (4 : ℝ≥0∞) * μ (dyadicIco p.1 p.2) < (5 : ℝ≥0∞) * μ (E ∩ dyadicIco p.1 p.2) := by
      by_contra hnone
      push Not at hnone
      have _ : Countable (maximalDyadic U) := Subtype.countable
      have hcov : E ∩ Set.Ico (0 : ℝ) 1 ⊆ ⋃ p : maximalDyadic U, (E ∩ dyadicIco p.1.1 p.1.2) := by
        rintro x ⟨hxE, hx0, hx1⟩
        obtain ⟨p, hxp, hpU⟩ := exists_dyadicIco_subset_open hU_open (hEU hxE) hx0 hx1
        obtain ⟨q, hqM, hpq⟩ := exists_maximalDyadic_above p hpU
        exact Set.mem_iUnion.mpr ⟨⟨q, hqM⟩, hxE, hpq hxp⟩
      have hdisj : Pairwise fun p q : maximalDyadic U ↦
          Disjoint (dyadicIco p.1.1 p.1.2) (dyadicIco q.1.1 q.1.2) :=
        fun p q hpq ↦ maximalDyadic_pairwiseDisjoint U p.2 q.2 (Subtype.coe_ne_coe.mpr hpq)
      have h5E : (5 : ℝ≥0∞) * μ E ≤
          (5 : ℝ≥0∞) * ∑' p : maximalDyadic U, μ (E ∩ dyadicIco p.1.1 p.1.2) := by
        rw [← hE_ico]
        gcongr
        exact (measure_mono hcov).trans (measure_iUnion_le _)
      have hsum_le :
          (5 : ℝ≥0∞) * ∑' p : maximalDyadic U, μ (E ∩ dyadicIco p.1.1 p.1.2) ≤
            (4 : ℝ≥0∞) * μ U := by
        rw [← ENNReal.tsum_mul_left]
        calc ∑' p : maximalDyadic U, (5 : ℝ≥0∞) * μ (E ∩ dyadicIco p.1.1 p.1.2)
            ≤ ∑' p : maximalDyadic U, (4 : ℝ≥0∞) * μ (dyadicIco p.1.1 p.1.2) :=
              tsum_le_tsum fun p ↦ hnone p.1
          _ = (4 : ℝ≥0∞) * ∑' p : maximalDyadic U, μ (dyadicIco p.1.1 p.1.2) :=
              ENNReal.tsum_mul_left
          _ = (4 : ℝ≥0∞) * μ (⋃ p : maximalDyadic U, dyadicIco p.1.1 p.1.2) := by
              rw [measure_iUnion hdisj fun _ ↦ measurableSet_Ico]
          _ ≤ (4 : ℝ≥0∞) * μ U := by
              gcongr
              exact Set.iUnion_subset fun p ↦ p.2.1
      exact not_lt.mpr (h5E.trans hsum_le) h4U_lt_5E
    obtain ⟨p, hp_gt⟩ := hex_p
    let I := dyadicIco p.1 p.2
    have hI_meas : MeasurableSet I := measurableSet_Ico
    have hI_real_pos : 0 < μ.real I := by
      rw [measureReal_def, measure_restrict_Icc_dyadicIco,
        ENNReal.toReal_ofReal (by positivity)]
      positivity
    obtain ⟨f, hfB, hfp⟩ := hB_rnorm (φ p) ⟨p, rfl⟩
    have hf_le1 : ∀ᵐ x ∂μ, (f : ℝ → ℝ) x ≤ 1 :=
      (hae_le_norm f).mono fun x hx ↦
        (le_abs_self _).trans (hx.trans (by simpa using hB_ball hfB))
    let S_hi : Set ℝ := I ∩ {x : ℝ | 3 / 5 < (f : ℝ → ℝ) x}
    have hShi_meas : MeasurableSet S_hi :=
      hI_meas.inter (measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable)
    have hShi_sub : S_hi ⊆ I := Set.inter_subset_left
    have hint_ge : (4 / 5 : ℝ) * μ.real I ≤ ∫ x in I, (f : ℝ → ℝ) x ∂μ := by
      have h1 : (4 / 5 : ℝ) ≤ ((2 : ℝ) ^ p.1) * ∫ x in I, (f : ℝ → ℝ) x ∂μ := by
        simp only [φ, smul_apply, smul_eq_mul, LinearMap.mkContinuous_apply, ψ,
          LinearMap.coe_mk, AddHom.coe_mk] at hfp
        dsimp only [I]
        norm_num at hfp
        exact hfp
      rw [measureReal_def, measure_restrict_Icc_dyadicIco,
        ENNReal.toReal_ofReal (by positivity)]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ p.1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpow_pos.le)
      calc (4 / 5 : ℝ) * (1 / (2 : ℝ) ^ p.1)
          = ((2 : ℝ) ^ p.1)⁻¹ * (4 / 5) := by ring
        _ ≤ ((2 : ℝ) ^ p.1)⁻¹ * (((2 : ℝ) ^ p.1) * ∫ x in I, (f : ℝ → ℝ) x ∂μ) := hmul
        _ = ∫ x in I, (f : ℝ → ℝ) x ∂μ := by field_simp
    have hint_le : ∫ x in I, (f : ℝ → ℝ) x ∂μ ≤
        (3 / 5 : ℝ) * μ.real I + (2 / 5 : ℝ) * μ.real S_hi := by
      have hsplit := setIntegral_union disjoint_sdiff_self_right
        (hI_meas.diff hShi_meas)
        ((Lp.memLp f).integrable le_top).integrableOn
        ((Lp.memLp f).integrable le_top).integrableOn
      rw [Set.union_sdiff_cancel hShi_sub] at hsplit
      have h1 : ∫ x in S_hi, (f : ℝ → ℝ) x ∂μ ≤ μ.real S_hi := by
        calc ∫ x in S_hi, (f : ℝ → ℝ) x ∂μ
            ≤ ∫ _ in S_hi, (1 : ℝ) ∂μ :=
              integral_mono_ae
                ((Lp.memLp f).integrable le_top).integrableOn
                (integrableOn_const (hs := measure_ne_top μ _)
                  (hC := ENNReal.coe_ne_top))
                (hf_le1.filter_mono ae_restrict_le)
          _ = μ.real S_hi := by simp
      have h2 : ∫ x in I \ S_hi, (f : ℝ → ℝ) x ∂μ ≤ (3 / 5 : ℝ) * μ.real (I \ S_hi) := by
        calc ∫ x in I \ S_hi, (f : ℝ → ℝ) x ∂μ
            ≤ ∫ _ in I \ S_hi, (3 / 5 : ℝ) ∂μ :=
              integral_mono_ae
                ((Lp.memLp f).integrable le_top).integrableOn
                (integrableOn_const (hs := measure_ne_top μ _)
                  (hC := ENNReal.coe_ne_top))
                (ae_restrict_of_forall_mem (hI_meas.diff hShi_meas) fun x hx ↦ by
                  by_contra hgt; exact hx.2 ⟨hx.1, not_le.mp hgt⟩)
          _ = (3 / 5 : ℝ) * μ.real (I \ S_hi) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hdiff_real := measureReal_sdiff (μ := μ) hShi_sub hShi_meas
      linarith
    have hShi_half : (1 / 2 : ℝ) * μ.real I ≤ μ.real S_hi := by linarith
    have hIE_gt : (4 / 5 : ℝ) * μ.real I < μ.real (I ∩ E) := by
      have hlt_real : ((4 : ℝ≥0∞) * μ I).toReal < ((5 : ℝ≥0∞) * μ (E ∩ I)).toReal :=
        ENNReal.toReal_strict_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _)) hp_gt
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def,
        Set.inter_comm E I] at hlt_real
      linarith
    have hinter_pos : 0 < μ (S_hi ∩ (I ∩ E)) := by
      have hunion_le : μ.real (S_hi ∪ (I ∩ E)) ≤ μ.real I :=
        measureReal_mono (Set.union_subset hShi_sub Set.inter_subset_left)
      have hadd := measureReal_union_add_inter (μ := μ)
        (s := S_hi) (t := I ∩ E) (hI_meas.inter hE_meas)
      have hpos_real : 0 < μ.real (S_hi ∩ (I ∩ E)) := by linarith
      exact (ENNReal.toReal_pos_iff.mp hpos_real).1
    have hae_fg : ∀ᵐ x ∂μ,
        |(f : ℝ → ℝ) x + (g : ℝ → ℝ) x| ≤ 1 ∧ |(f : ℝ → ℝ) x - (g : ℝ → ℝ) x| ≤ 1 := by
      filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g,
        hae_le_norm (f + g), hae_le_norm (f - g)] with x hadd hsub h1 h2
      rw [hadd, Pi.add_apply] at h1
      rw [hsub, Pi.sub_apply] at h2
      exact ⟨h1.trans (by simpa using (hBg_ball f hfB).1),
        h2.trans (by simpa using (hBg_ball f hfB).2)⟩
    let goodSet : Set ℝ :=
      {x | |(f : ℝ → ℝ) x + (g : ℝ → ℝ) x| ≤ 1 ∧ |(f : ℝ → ℝ) x - (g : ℝ → ℝ) x| ≤ 1}
    have hgood0 : μ {x | x ∉ goodSet} = 0 := ae_iff.mp hae_fg
    have hnonempty : (S_hi ∩ (I ∩ E) ∩ goodSet).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := μ) fun h0 ↦
        hinter_pos.ne' (le_antisymm ?_ bot_le)
      calc μ (S_hi ∩ (I ∩ E))
          ≤ μ ((S_hi ∩ (I ∩ E) ∩ goodSet) ∪ {x | x ∉ goodSet}) :=
            measure_mono fun x hx ↦ by
              by_cases hp : x ∈ goodSet
              · exact Or.inl ⟨hx, hp⟩
              · exact Or.inr hp
        _ ≤ 0 + 0 := (measure_union_le _ _).trans (by rw [h0, hgood0])
        _ = 0 := zero_add 0
    obtain ⟨x, ⟨⟨_, hfx⟩, _, hgx⟩, hb1, hb2⟩ := hnonempty
    change 3 / 5 < (f : ℝ → ℝ) x at hfx
    change 3 / 5 < |(g : ℝ → ℝ) x| at hgx
    rw [abs_le] at hb1 hb2
    by_cases hsign : 0 ≤ (g : ℝ → ℝ) x
    · rw [abs_of_nonneg hsign] at hgx; linarith
    · rw [abs_of_neg (not_le.mp hsign)] at hgx; linarith
  refine ⟨hμ_ne, inferInstance, inferInstance, hB_uncount, hnot_ssd, fun hassd ↦ ?_⟩
  have hle1 : ℵ₁ ≤ #(MeasureAlgebra μ) := by
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt hB_uncount
  exact hnot_ssd (hassd.hasTransfiniteSSD2P.anti hle1)

private lemma lp_infty_summable_abs_single {α : Type u} [DecidableEq α]
    (φ : StrongDual ℝ (lp (fun _ : α ↦ ℝ) ∞)) :
    Summable (fun i : α ↦ |φ (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1)|) := by
  refine summable_of_sum_le (c := ‖φ‖) (fun _ ↦ abs_nonneg _) fun F ↦ ?_
  let sgn (i : α) : ℝ := if 0 ≤ φ (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1) then 1 else -1
  let v : lp (fun _ : α ↦ ℝ) ∞ := ∑ i ∈ F, lp.single (E := fun _ : α ↦ ℝ) ∞ i (sgn i)
  have hv_norm : ‖v‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    dsimp [v]
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hk : k ∈ F
    · rw [Finset.sum_eq_single k]
      · simp only [lp.single_apply, sgn]
        split_ifs <;> norm_num
      · intro i _ hik; simp [hik]
      · intro hnot; exact absurd hk hnot
    · rw [Finset.sum_eq_zero fun i hi ↦ by
          have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
          exact lp.single_apply_ne (E := fun _ : α ↦ ℝ) _ _ _ hik.symm]
      norm_num
  have hsum_eq : ∑ i ∈ F, |φ (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1)| = φ v := by
    dsimp [v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : lp.single (E := fun _ : α ↦ ℝ) ∞ i (sgn i) =
        sgn i • lp.single (E := fun _ : α ↦ ℝ) ∞ i 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, smul_eq_mul]
    dsimp [sgn]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
  rw [hsum_eq]
  exact (Real.le_norm_self _).trans ((φ.le_opNorm v).trans
    (by simpa using mul_le_mul_of_nonneg_left hv_norm (norm_nonneg φ)))

private lemma lp_infty_not_hasTransfiniteSSD2P_succ {α : Type u} {κ : Cardinal.{u}}
    (hα : #α = κ) :
    ¬ HasTransfiniteSSD2P (lp (fun _ : α ↦ ℝ) ∞) (Order.succ κ) := by
  classical
  intro hssd
  let E := lp (fun _ : α ↦ ℝ) ∞
  let ev (i : α) : StrongDual ℝ E := lp.evalCLM ℝ (fun _ : α ↦ ℝ) ∞ i
  have hev_norm : ∀ i : α, ‖ev i‖ = 1 := by
    intro i
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x i
    · calc (1 : ℝ) = |ev i (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1)| := by
            change 1 = |lp.single (E := fun _ : α ↦ ℝ) ∞ i 1 i|
            simp [lp.single_apply]
        _ ≤ ‖ev i‖ * ‖lp.single (E := fun _ : α ↦ ℝ) ∞ i 1‖ := by
              rw [← Real.norm_eq_abs]
              exact (ev i).le_opNorm _
        _ = ‖ev i‖ := by rw [lp.norm_single (by norm_num), norm_one, mul_one]
  let A : Set (StrongDual ℝ E) := Set.range ev
  have hA_sph : A ⊆ Metric.sphere (0 : StrongDual ℝ E) 1 := by
    rintro _ ⟨i, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact hev_norm i
  have hA_card : #A < Order.succ κ :=
    (Cardinal.mk_range_le.trans_eq hα).trans_lt (Order.lt_succ κ)
  obtain ⟨B, y, _, hB_rnorm, _, hBy_ball, hy_norm⟩ :=
    hssd A hA_sph hA_card (1 / 3) (by norm_num)
  have hy_gt : (1 / 3 : ℝ) < ‖y‖ := by linarith
  have hex_i : ∃ i : α, (1 / 3 : ℝ) < |y i| := by
    by_contra hnone
    push Not at hnone
    have hle : ‖y‖ ≤ 1 / 3 := lp.norm_le_of_forall_le (by norm_num) fun i ↦ by
      rw [Real.norm_eq_abs]; exact hnone i
    linarith
  obtain ⟨i, hi_gt⟩ := hex_i
  obtain ⟨xi, hxiB, hxi_eval⟩ := hB_rnorm (ev i) ⟨i, rfl⟩
  have hxi_ge : (2 / 3 : ℝ) ≤ xi i := by
    have h1 : 1 - (1 / 3 : ℝ) ≤ ev i xi := hxi_eval
    change 1 - (1 / 3 : ℝ) ≤ xi i at h1
    linarith
  have hadd_i : |xi i + y i| ≤ 1 := by
    have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (xi + y) i
    rw [lp.coeFn_add, Pi.add_apply, Real.norm_eq_abs] at hpt
    exact hpt.trans (by simpa using (hBy_ball xi hxiB).1)
  have hsub_i : |xi i - y i| ≤ 1 := by
    have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (xi - y) i
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hpt
    exact hpt.trans (by simpa using (hBy_ball xi hxiB).2)
  rw [abs_le] at hadd_i hsub_i
  by_cases hyi : 0 ≤ y i
  · rw [abs_of_nonneg hyi] at hi_gt; linarith
  · rw [abs_of_neg (not_le.mp hyi)] at hi_gt; linarith

/-- Example 3.3, `(iii)` (see also
`main.tex`, line 137): $\ell_\infty(\mathbb{N})$ fails $\mathrm{SSD2P}_{\aleph_1}$. -/
theorem lp_infty_nat_not_hasTransfiniteSSD2P_aleph1 :
    ¬ HasTransfiniteSSD2P (lp (fun _ : ℕ ↦ ℝ) ∞) ℵ₁ := by
  rw [← Cardinal.succ_aleph0]
  exact lp_infty_not_hasTransfiniteSSD2P_succ (Cardinal.mk_denumerable ℕ)

/-- Example 3.3, `(iii)` ($\ell_\infty(\kappa)$):
for any cardinal $\kappa > \aleph_0$ and index type $\alpha$ with $\#\alpha = \kappa$,
$\ell_\infty(\alpha)$ enjoys $\mathrm{1\text{-}ASSD2P}_\kappa$ and fails
$\mathrm{SSD2P}_{\kappa^+}$. -/
theorem lp_infty_hasTransfiniteASSD2P_and_not_hasTransfiniteSSD2P_succ
    {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hα : #α = κ) :
    HasTransfiniteASSD2P (lp (fun _ : α ↦ ℝ) ∞) κ ∧
      ¬ HasTransfiniteSSD2P (lp (fun _ : α ↦ ℝ) ∞) (Order.succ κ) := by
  classical
  let E := lp (fun _ : α ↦ ℝ) ∞
  refine ⟨?_, lp_infty_not_hasTransfiniteSSD2P_succ hα⟩
  intro A hA_sph hA_card
  let suppUnion : Set α := ⋃ φ : A, {i : α | φ.1 (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1) ≠ 0}
  have hsupp_lt : #suppUnion < κ := by
    by_cases hA_empty : IsEmpty A
    · simp [suppUnion, pos_of_gt hκ]
    · have : Nonempty A := not_isEmpty_iff.mp hA_empty
      refine (Cardinal.mk_iUnion_le _).trans_lt ?_
      have hcount : ∀ φ : A,
          #({i : α | φ.1 (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1) ≠ 0} : Set α) ≤ ℵ₀ :=
        fun φ ↦ Cardinal.le_aleph0_iff_set_countable.mpr
          ((lp_infty_summable_abs_single φ.1).countable_support.mono fun i hi ↦ by
            simpa [Function.mem_support, abs_eq_zero] using hi)
      have hsup := ciSup_le hcount
      calc #A * (⨆ φ : A, #({i : α | φ.1 (lp.single (E := fun _ : α ↦ ℝ) ∞ i 1) ≠ 0} : Set α))
          ≤ #A * ℵ₀ := mul_le_mul_of_nonneg_left hsup zero_le
        _ < κ := Cardinal.mul_lt_of_lt hκ.le hA_card hκ
  have hnot_univ : suppUnion ≠ Set.univ := fun huniv ↦
    lt_irrefl κ (by rwa [huniv, Cardinal.mk_univ, hα] at hsupp_lt)
  obtain ⟨μ, hμ⟩ := Set.nonempty_compl.mpr hnot_univ
  have hφμ : ∀ φ ∈ A, φ (lp.single (E := fun _ : α ↦ ℝ) ∞ μ 1) = 0 := by
    intro φ hφA
    by_contra hne
    exact hμ (Set.mem_iUnion.mpr ⟨⟨φ, hφA⟩, hne⟩)
  let y : E := lp.single (E := fun _ : α ↦ ℝ) ∞ μ 1
  let B : Set E := {x ∈ Metric.sphere (0 : E) 1 | x μ = 0}
  refine ⟨B, y, fun _ hx ↦ hx.1, ?_, ?_, fun x hx ↦ ?_⟩
  · intro r hr φ hφA
    have hφ1 : ‖φ‖ = 1 := by simpa using hA_sph hφA
    obtain ⟨x₀', hx₀'_sph, hx₀'_gt⟩ := exists_sphere_eval_ge_of_unit hφ1 hr.2
    have hx₀'_le : ‖x₀'‖ ≤ 1 := le_of_eq (by simpa using hx₀'_sph)
    let x₁ : E := x₀' - lp.single (E := fun _ : α ↦ ℝ) ∞ μ (x₀' μ)
    have hx₁_μ : x₁ μ = 0 := by
      dsimp [x₁]; simp
    have hx₁_le : ‖x₁‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
      dsimp [x₁]
      by_cases hk : k = μ
      · subst hk; simp
      · rw [Pi.single_eq_of_ne hk, sub_zero]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x₀' k).trans hx₀'_le
    have hφ_x₁ : φ x₁ = φ x₀' := by
      dsimp [x₁]
      have hsmul : lp.single (E := fun _ : α ↦ ℝ) ∞ μ (x₀' μ) =
          x₀' μ • lp.single (E := fun _ : α ↦ ℝ) ∞ μ 1 := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [map_sub, hsmul, map_smul, hφμ φ hφA, smul_eq_mul, mul_zero, sub_zero]
    have hx₁_pos : 0 < ‖x₁‖ := by
      by_contra hle0
      have hx10 : x₁ = 0 := norm_le_zero_iff.mp (not_lt.mp hle0)
      rw [hx10, map_zero] at hφ_x₁
      linarith [hr.1]
    refine ⟨‖x₁‖⁻¹ • x₁, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx₁_pos.le), inv_mul_cancel₀ hx₁_pos.ne']
    · change ‖x₁‖⁻¹ * x₁ μ = 0
      rw [hx₁_μ, mul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hx₁_pos, mul_comm, hφ_x₁]
      have h1 : r * ‖x₁‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hx₁_le hr.1.le
      linarith
  · rw [mem_sphere_zero_iff_norm]; dsimp [y]; rw [lp.norm_single (by norm_num), norm_one]
  · have hx1 : ‖x‖ = 1 := by simpa using hx.1
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ?_ ?_
      · refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
        rw [lp.coeFn_add, Pi.add_apply]
        dsimp [y]
        by_cases hk : k = μ
        · subst hk; simp [hx.2]
        · rw [Pi.single_eq_of_ne hk, add_zero]
          exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x k).trans hx1.le
      · calc (1 : ℝ) = ‖(x + y) μ‖ := by
              rw [lp.coeFn_add, Pi.add_apply]; dsimp [y]; simp [hx.2]
          _ ≤ ‖x + y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x + y) μ
    · rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ?_ ?_
      · refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply]
        dsimp [y]
        by_cases hk : k = μ
        · subst hk; simp [hx.2]
        · rw [Pi.single_eq_of_ne hk, sub_zero]
          exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x k).trans hx1.le
      · calc (1 : ℝ) = ‖(x - y) μ‖ := by
              rw [lp.coeFn_sub, Pi.sub_apply]; dsimp [y]; simp [hx.2]
          _ ≤ ‖x - y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) μ

end MeasureExamples

/-! ### Proposition 3.4: Criterion for cellular families in $T_{2\frac{1}{2}}$ spaces -/

section CriterionCellular

/-- Proposition 3.4 (`\label{proposition: criterion cellular families}`, lines 464–477):
let $X$ be a $T_{2\frac{1}{2}}$ space and $\kappa$ an infinite cardinal. If there exists a set
$A \subset X$ of cardinality $\kappa$ such that for every $x \in A$, every nonempty intersection
of at most $\kappa$ neighborhoods of $x$ is still a neighborhood of $x$, then
$\mathrm{cell}(X) \ge \kappa$. -/
theorem cellularityChar_ge_of_small_intersections {X : Type u} [TopologicalSpace X] [T25Space X]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (A : Set X) (hA : #A = κ)
    (hinter : ∀ x ∈ A, ∀ ℱ : Set (Set X), #ℱ ≤ κ →
      (∀ W ∈ ℱ, W ∈ 𝓝 x) → x ∈ ⋂ W ∈ ℱ, W → (⋂ W ∈ ℱ, W) ∈ 𝓝 x) :
    κ ≤ cellularityChar X := by
  classical
  have hex_cl : ∀ p : A × A, ∃ W : Set X,
      (p.1 ≠ p.2 → W ∈ 𝓝 p.1.1 ∧ IsClosed W ∧ p.2.1 ∉ W) := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · exact ⟨Set.univ, fun hne ↦ absurd hxy hne⟩
    · have hne_val : x.1 ≠ y.1 := fun hval ↦ hxy (Subtype.ext hval)
      obtain ⟨U, hxU, hU_open, V, hyV, hV_open, hdisj⟩ :=
        exists_open_nhds_disjoint_closure hne_val
      refine ⟨closure U, fun _ ↦ ⟨?_, isClosed_closure, fun hy_cl ↦ ?_⟩⟩
      · exact Filter.mem_of_superset (hU_open.mem_nhds hxU) subset_closure
      · exact Set.disjoint_left.mp hdisj hy_cl (subset_closure hyV)
  choose W_cl hW_cl using hex_cl
  let Uof (x : A) : Set X :=
    interior ((⋂ (y : A) (_ : y ≠ x), interior (W_cl (x, y))) ∩
              (⋂ (y : A) (_ : y ≠ x), (W_cl (y, x))ᶜ))
  have hx_mem_U : ∀ x : A, x.1 ∈ Uof x := by
    intro x
    let ℱ₁ : Set (Set X) :=
      Set.range fun y : {y : A // y ≠ x} ↦ interior (W_cl (x, y.1))
    let ℱ₂ : Set (Set X) :=
      Set.range fun y : {y : A // y ≠ x} ↦ (W_cl (y.1, x))ᶜ
    let ℱ : Set (Set X) := ℱ₁ ∪ ℱ₂
    have hℱ₁_le : #ℱ₁ ≤ κ :=
      Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le _).trans hA.le)
    have hℱ₂_le : #ℱ₂ ≤ κ :=
      Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le _).trans hA.le)
    have hℱ_le : #ℱ ≤ κ :=
      (Cardinal.mk_union_le ℱ₁ ℱ₂).trans (Cardinal.add_le_of_le hκ hℱ₁_le hℱ₂_le)
    have hℱ_nhds : ∀ W ∈ ℱ, W ∈ 𝓝 x.1 := by
      rintro W (⟨⟨y, hyx⟩, rfl⟩ | ⟨⟨y, hyx⟩, rfl⟩)
      · exact interior_mem_nhds.mpr (hW_cl (x, y) hyx.symm).1
      · exact (hW_cl (y, x) hyx).2.1.isOpen_compl.mem_nhds (hW_cl (y, x) hyx).2.2
    have hx_inter : x.1 ∈ ⋂ W ∈ ℱ, W := by
      rw [Set.mem_iInter₂]
      exact fun W hW ↦ mem_of_mem_nhds (hℱ_nhds W hW)
    have hinter_nhds : (⋂ W ∈ ℱ, W) ∈ 𝓝 x.1 := hinter x.1 x.2 ℱ hℱ_le hℱ_nhds hx_inter
    have heq_inter : (⋂ W ∈ ℱ, W) =
        (⋂ (y : A) (_ : y ≠ x), interior (W_cl (x, y))) ∩
        (⋂ (y : A) (_ : y ≠ x), (W_cl (y, x))ᶜ) := by
      ext z
      simp only [ℱ, ℱ₁, ℱ₂, Set.mem_iInter, Set.mem_union, Set.mem_range, Set.mem_inter_iff]
      constructor
      · intro hz
        exact ⟨fun y hyx ↦ hz _ (Or.inl ⟨⟨y, hyx⟩, rfl⟩),
               fun y hyx ↦ hz _ (Or.inr ⟨⟨y, hyx⟩, rfl⟩)⟩
      · rintro ⟨hz₁, hz₂⟩ W (⟨⟨y, hyx⟩, rfl⟩ | ⟨⟨y, hyx⟩, rfl⟩)
        · exact hz₁ y hyx
        · exact hz₂ y hyx
    dsimp [Uof]
    rw [← heq_inter]
    exact mem_interior_iff_mem_nhds.mpr hinter_nhds
  have hU_disj : Pairwise (fun x y ↦ Disjoint (Uof x) (Uof y)) := by
    intro x y hxy
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hzx' := interior_subset hzx
    have hzy' := interior_subset hzy
    have hz_in : z ∈ W_cl (x, y) :=
      interior_subset (Set.mem_iInter₂.mp hzx'.1 y hxy.symm)
    have hz_out : z ∉ W_cl (x, y) :=
      Set.mem_iInter₂.mp hzy'.2 x hxy
    exact hz_out hz_in
  have hinj : Function.Injective Uof := by
    intro x y hxy
    by_contra hne
    have hmem_y : x.1 ∈ Uof y := hxy ▸ hx_mem_U x
    exact Set.disjoint_left.mp (hU_disj hne) (hx_mem_U x) hmem_y
  have hfam : TopologicalSpace.IsCellularFamily (Set.range Uof) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨isOpen_interior, ⟨x.1, hx_mem_U x⟩⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      exact hU_disj fun hxy ↦ hne (congrArg Uof hxy)
  calc κ = #A := hA.symm
    _ = #(Set.range Uof) := by simpa using (Cardinal.mk_range_eq_of_injective hinj).symm
    _ ≤ TopologicalSpace.cellularity X :=
        le_csSup (TopologicalSpace.bddAbove_cellularity_set (X := X)) ⟨Set.range Uof, hfam, rfl⟩
    _ ≤ cellularityChar X := le_self_add

/-- Non-vacuity witness for Proposition 3.4: the hypotheses of
`cellularityChar_ge_of_small_intersections` are jointly satisfied on the discrete
$T_{2\frac{1}{2}}$ space $\mathbb{N}$ with $\kappa = \aleph_0$ and $A = \mathbb{N}$,
yielding $\aleph_0 \le \mathrm{cell}(\mathbb{N})$. -/
theorem cellularityChar_ge_of_small_intersections_nat_witness :
    T25Space ℕ ∧ (ℵ₀ : Cardinal.{0}) ≤ ℵ₀ ∧
      #(Set.univ : Set ℕ) = ℵ₀ ∧
      (∀ x ∈ (Set.univ : Set ℕ), ∀ ℱ : Set (Set ℕ), #ℱ ≤ ℵ₀ →
        (∀ W ∈ ℱ, W ∈ 𝓝 x) → x ∈ ⋂ W ∈ ℱ, W → (⋂ W ∈ ℱ, W) ∈ 𝓝 x) ∧
      ℵ₀ ≤ cellularityChar ℕ := by
  have hA : #(Set.univ : Set ℕ) = ℵ₀ := by
    rw [Cardinal.mk_univ, Cardinal.mk_denumerable]
  have hinter : ∀ x ∈ (Set.univ : Set ℕ), ∀ ℱ : Set (Set ℕ), #ℱ ≤ ℵ₀ →
      (∀ W ∈ ℱ, W ∈ 𝓝 x) → x ∈ ⋂ W ∈ ℱ, W → (⋂ W ∈ ℱ, W) ∈ 𝓝 x := by
    intro x _ _ _ _ hx
    rw [nhds_discrete, Filter.mem_pure]
    exact hx
  exact ⟨inferInstance, le_rfl, hA, hinter,
    cellularityChar_ge_of_small_intersections le_rfl Set.univ hA hinter⟩

end CriterionCellular

end Papers.arxiv_2302_14414
