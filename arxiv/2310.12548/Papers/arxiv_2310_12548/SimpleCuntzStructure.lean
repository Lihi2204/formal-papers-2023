module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection
import TauCeti.Analysis.CStarAlgebra.Compression

/-!
# Structural Cuntz Comparison in Simple and Purely Positive $C^*$-Algebras

Formalizes the remaining Cuntz-comparison and simple-$C^*$-algebra structure results from
Section 2 of George A. Elliott, Qingzhai Fan, and Xiaochun Fang, *Non unital generalized tracially
approximated $C^*$-algebras* (`arXiv:2310.12548`):

- `cutDown_cuntzSubequiv_of_norm_lt` (`\label{thm:2.1}` (1)): norm-perturbation cut-down bound
  $\|a - b\| < \varepsilon \implies (a - \varepsilon)_+ \precsim b$.
- `purelyPositive_cfc_split` (`\label{thm:2.1}` (3)): non-vanishing $f(a) \ne 0$ and orthogonal
  splitting $(a - \delta)_+ + f(a) \precsim a$ for purely positive $a \in A_+$.
- `exists_orth_cuntzEquiv_of_isNonElementarySimple` (Phillips `[P3]` Lemma 2.3): existence of
  mutually orthogonal, Cuntz-equivalent norm-one positive elements $b_1, b_2 \in A_+$ with
  $b_1 + b_2 \precsim b$ inside any non-elementary simple $C^*$-algebra $A$.

## Main declarations

- `Papers.arxiv_2310_12548.cutDown_cuntzSubequiv_of_norm_lt`
- `Papers.arxiv_2310_12548.purelyPositive_cfc_split`
- `Papers.arxiv_2310_12548.exists_orth_cuntzEquiv_of_isNonElementarySimple`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{thm:2.1}` (1), (3): `cutDown_cuntzSubequiv_of_norm_lt`, `purelyPositive_cfc_split`
  - Lemma 2.3 of `[P3]`: `exists_orth_cuntzEquiv_of_isNonElementarySimple`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

/-! ### Norm-Perturbation Cut-Down Subequivalence (Theorem 2.1(1)) -/

/-- **Theorem 2.1 (1)** (Cuntz subequivalence form): if $a, b \in A_+$ satisfy $\|a - b\| <
\varepsilon$, then $(a - \varepsilon)_+ \precsim b$. -/
theorem cutDown_cuntzSubequiv_of_norm_lt {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) {ε : ℝ} (hnorm : ‖a - b‖ < ε) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε a) b := by
  have hnorm_inr : ‖(a : Unitization ℂ A) - (b : Unitization ℂ A)‖ ≤ ‖a - b‖ := by
    rw [← Unitization.inr_sub, Unitization.norm_inr]
  have hdiff := ((ha.isSelfAdjoint.sub hb.isSelfAdjoint).inr ℂ).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one, Unitization.inr_sub] at hdiff
  have hle : (a : Unitization ℂ A) ≤
      (b : Unitization ℂ A) + ‖a - b‖ • (1 : Unitization ℂ A) :=
    sub_le_iff_le_add'.mp
      (hdiff.trans (smul_le_smul_of_nonneg_right hnorm_inr zero_le_one))
  exact cutDown_cuntzSubequiv_of_inr_le_add_smul ha (norm_nonneg _) hnorm hle

/-! ### Spectral Gap and Functional Splitting for Purely Positive Elements (Theorem 2.1(3)) -/

section PurelyPositive

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def matOne (x : A) : CStarMatrix (Fin 1) (Fin 1) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun (_ _ : Fin 1) ↦ x

private lemma not_cuntzEquiv_of_isPurelyPositive {a p : A} (ha : IsPurelyPositive a)
    (hp : IsStarProjection p) :
    ¬ CStarAlgebra.CuntzEquiv a p := by
  intro hap
  have hp1 : IsStarProjection (matOne p) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      ext i j
      fin_cases i; fin_cases j
      simp [matOne, CStarMatrix.mul_apply, hp.isIdempotentElem.eq]
    · ext i j
      fin_cases i; fin_cases j
      simp [matOne, CStarMatrix.star_apply, hp.isSelfAdjoint.star_eq]
  have hsub {x y : A} (hxy : CStarAlgebra.CuntzSubequiv x y) :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix (max 1 1) (matOne x)) (padToMatrix (max 1 1) (matOne y)) := by
    intro ε hε
    obtain ⟨d, hd⟩ := hxy ε hε
    refine ⟨matOne d, ?_⟩
    have hpad : ∀ z : A, padToMatrix (max 1 1) (matOne z) = matOne z := by
      intro z; ext i j; fin_cases i; fin_cases j; simp [padToMatrix_apply, matOne]
    rw [hpad x, hpad y]
    have hmul : star (matOne d) * matOne y * matOne d - matOne x =
        matOne (star d * y * d - x) := by
      ext i j; fin_cases i; fin_cases j
      simp [matOne, CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply]
    rw [hmul]
    have hnorm : ‖matOne (star d * y * d - x)‖ ≤ ‖star d * y * d - x‖ := by
      calc ‖matOne (star d * y * d - x)‖
          ≤ ∑ j : Fin 1, ∑ i : Fin 1, ‖matOne (star d * y * d - x) i j‖ :=
            cstarMatrix_norm_le_sum _
        _ = ‖star d * y * d - x‖ := by simp [matOne]
    exact hnorm.trans_lt hd
  exact ha.2 1 (matOne p) hp1 ⟨hsub hap.1, hsub hap.2⟩

private lemma cuntzSubequiv_of_le_smul_simple {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {K : ℝ} (hK : 0 < K) (hle : x ≤ K • y) :
    CStarAlgebra.CuntzSubequiv x y := by
  refine (CStarAlgebra.CuntzSubequiv.of_le hx hle).trans fun ε hε ↦ ?_
  let δ := min 1 ((ε / K) / 4)
  have hδ : 0 < δ := by positivity
  let f := CStarAlgebra.ratSatFun δ
  have hf_c : Continuous f := CStarAlgebra.continuous_ratSatFun hδ
  let e := cfcₙ f y
  have he_sa : IsSelfAdjoint e := IsSelfAdjoint.cfcₙ
  refine ⟨(Real.sqrt K : ℂ) • e, ?_⟩
  have hmul : star ((Real.sqrt K : ℂ) • e) * y * ((Real.sqrt K : ℂ) • e) - K • y =
      K • (e * y * e - y) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, he_sa.star_eq,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hK.le]
    have hsmul : (K : ℂ) • (e * y * e) = K • (e * y * e) := algebraMap_smul ℂ K _
    rw [hsmul, ← smul_sub]
  have he_bound : ‖e * y * e - y‖ < ε / K := by
    have hc : e * y * e - y = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) y := by
      have h1 := cfcₙ_mul f id y hf_c.continuousOn (CStarAlgebra.ratSatFun_zero δ)
        continuousOn_id rfl
      have h2 := cfcₙ_mul (fun t ↦ f t * id t) f y
        (hf_c.mul continuous_id).continuousOn (by simp) hf_c.continuousOn
        (CStarAlgebra.ratSatFun_zero δ)
      have hid : cfcₙ id y = y := cfcₙ_id' ℝ y hy.isSelfAdjoint
      calc e * y * e - y = cfcₙ f y * cfcₙ id y * cfcₙ f y - cfcₙ id y := by rw [hid]
        _ = cfcₙ (fun t ↦ f t * id t * f t) y - cfcₙ id y := by rw [← h1, ← h2]
        _ = cfcₙ (fun t : ℝ ↦ f t * t * f t - t) y :=
            (cfcₙ_sub (fun t ↦ f t * id t * f t) id y
              ((hf_c.mul continuous_id).mul hf_c).continuousOn (by simp)
              continuousOn_id rfl).symm
    rw [hc]
    refine (norm_cfcₙ_le (c := 2 * δ) fun t ht ↦ ?_).trans_lt ?_
    · have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg y hy t ht
      have hden : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ
      have hval : f t * t * f t - t = -(δ * t * (2 * t + δ) / (t + δ) ^ 2) := by
        dsimp [f]; rw [CStarAlgebra.ratSatFun_apply, max_eq_left ht0]; field_simp; ring
      rw [hval, norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hden)]
      nlinarith [sq_nonneg t, sq_nonneg δ, mul_nonneg hδ.le ht0]
    · have hδ_le : δ ≤ (ε / K) / 4 := min_le_right _ _
      linarith
  rw [hmul, norm_smul, Real.norm_of_nonneg hK.le]
  exact (mul_lt_mul_of_pos_left he_bound hK).trans_eq (mul_div_cancel₀ ε hK.ne')

omit [PartialOrder A] [StarOrderedRing A] in
private lemma isStarProjection_zero : IsStarProjection (0 : A) :=
  ⟨by simp [IsIdempotentElem], star_zero A⟩

private lemma cfcₙ_ne_zero_of_isPurelyPositive {a : A} (ha : IsPurelyPositive a)
    {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf0 : f 0 = 0)
    (hf_pos : ∀ t : ℝ, 0 < t → t < δ → 0 < f t) :
    cfcₙ f a ≠ 0 := by
  intro hzero
  have ha_ne : a ≠ 0 := fun ha0 ↦
    not_cuntzEquiv_of_isPurelyPositive ha isStarProjection_zero
      (by rw [ha0]; exact CStarAlgebra.CuntzEquiv.refl (le_rfl : (0 : A) ≤ 0))
  have hspec_zero : ∀ t ∈ quasispectrum ℝ a, f t = 0 := by
    intro t ht
    have hmem : f t ∈ quasispectrum ℝ (cfcₙ f a) := by
      rw [cfcₙ_map_quasispectrum f a hf_cont.continuousOn hf0 ha.1.isSelfAdjoint]
      exact ⟨t, ht, rfl⟩
    have h0_spec := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le
      (0 : A) (hzero ▸ hmem) (show IsSelfAdjoint (0 : A) from star_zero A)
    simp only [norm_zero, Real.norm_eq_abs, abs_le] at h0_spec
    linarith
  have hgap : ∀ t ∈ quasispectrum ℝ a, t = 0 ∨ δ ≤ t := by
    intro t ht
    rcases (quasispectrum_nonneg_of_nonneg a ha.1 t ht).eq_or_lt with rfl | ht_pos
    · exact Or.inl rfl
    · rcases lt_or_ge t δ with hlt | htδ
      · exact absurd (hspec_zero t ht) (hf_pos t ht_pos hlt).ne'
      · exact Or.inr htδ
  let p : A := cfcₙ (CStarAlgebra.plateauFun δ) a
  have hp_c : Continuous (CStarAlgebra.plateauFun δ) := CStarAlgebra.continuous_plateauFun δ
  have hp0 : CStarAlgebra.plateauFun δ 0 = 0 := CStarAlgebra.plateauFun_zero δ
  have hp_val (t : ℝ) (ht : t ∈ quasispectrum ℝ a) :
      t = 0 ∨ CStarAlgebra.plateauFun δ t = 1 := by
    rcases hgap t ht with rfl | htδ
    · exact Or.inl rfl
    · right
      rw [CStarAlgebra.plateauFun_apply]
      have h1 : 1 ≤ t / δ := (one_le_div hδ).mpr htδ
      rw [max_eq_left (zero_le_one.trans h1), min_eq_right h1]
  have hp_proj : IsStarProjection p := by
    rw [isStarProjection_iff]
    refine ⟨?_, IsSelfAdjoint.cfcₙ⟩
    rw [IsIdempotentElem, ← cfcₙ_mul (CStarAlgebra.plateauFun δ) (CStarAlgebra.plateauFun δ) a
      hp_c.continuousOn hp0 hp_c.continuousOn hp0]
    exact cfcₙ_congr fun t ht ↦ by
      rcases hp_val t ht with rfl | h1 <;> [simp [hp0]; rw [h1, one_mul]]
  have hp_nn : 0 ≤ p := cfcₙ_nonneg fun t _ ↦ CStarAlgebra.plateauFun_nonneg δ t
  have hp_le_a : p ≤ (1 / δ) • a := by
    have h1 : cfcₙ (CStarAlgebra.plateauFun δ) a ≤ cfcₙ (fun t : ℝ ↦ (1 / δ) * t) a := by
      refine cfcₙ_mono fun t ht ↦ ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha.1 t ht
      rw [CStarAlgebra.plateauFun_apply]
      exact (min_le_left _ _).trans ((max_le le_rfl (div_nonneg ht0 hδ.le)).trans_eq (by ring))
    rwa [cfcₙ_const_mul_id (1 / δ) a ha.1.isSelfAdjoint] at h1
  have ha_le_p : a ≤ (‖a‖ + 1) • p := by
    have h2 : cfcₙ (fun t : ℝ ↦ t) a ≤
        cfcₙ (fun t : ℝ ↦ (‖a‖ + 1) * CStarAlgebra.plateauFun δ t) a := by
      refine cfcₙ_mono fun t ht ↦ ?_
      rcases hp_val t ht with rfl | h1
      · simp [hp0]
      · rw [h1, mul_one]
        have htn := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht
          ha.1.isSelfAdjoint
        rw [Real.norm_eq_abs, abs_le] at htn
        linarith
    rwa [cfcₙ_id' ℝ a ha.1.isSelfAdjoint,
      cfcₙ_const_mul (‖a‖ + 1) (CStarAlgebra.plateauFun δ) a hp_c.continuousOn hp0] at h2
  exact not_cuntzEquiv_of_isPurelyPositive ha hp_proj
    ⟨cuntzSubequiv_of_le_smul_simple ha.1 hp_nn (by positivity) ha_le_p,
     cuntzSubequiv_of_le_smul_simple hp_nn ha.1 (by positivity) hp_le_a⟩

/-- **Theorem 2.1 (3)**: let $a \in A_+$ be a purely positive element, let $\delta > 0$, and let
$f \in C_0((0, \infty))$ be continuous non-negative with $f(0) = 0$, $f(t) > 0$ on $(0, \delta)$,
and $f(t) = 0$ for $t \ge \delta$. Then $f(a) \ne 0$ and $(a - \delta)_+ + f(a) \precsim a$. -/
theorem purelyPositive_cfc_split {a : A} (ha : IsPurelyPositive a) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ f t) (hf_pos : ∀ t : ℝ, 0 < t → t < δ → 0 < f t) :
    cfcₙ f a ≠ 0 ∧ CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown δ a + cfcₙ f a) a := by
  refine ⟨cfcₙ_ne_zero_of_isPurelyPositive ha hδ hf_cont hf0 hf_pos, ?_⟩
  let g : ℝ → ℝ := fun t ↦ CStarAlgebra.cutFun δ t + f t
  have hg_c : Continuous g := (CStarAlgebra.continuous_cutFun δ).add hf_cont
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [CStarAlgebra.cutFun_zero_of_nonneg hδ.le, hf0, zero_add]
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    add_nonneg (CStarAlgebra.cutFun_nonneg δ t) (hf_nonneg t)
  have hsum_eq : CStarAlgebra.cutDown δ a + cfcₙ f a = cfcₙ g a := by
    rw [CStarAlgebra.cutDown_def,
      ← cfcₙ_add (CStarAlgebra.cutFun δ) f a (CStarAlgebra.continuous_cutFun δ).continuousOn
        (CStarAlgebra.cutFun_zero_of_nonneg hδ.le) hf_cont.continuousOn hf0]
  rw [hsum_eq]
  intro ε hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_c.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -(‖a‖ + 1)) (b := ‖a‖ + 1)).bddAbove_image hg_c.continuousOn
  let M₀ : ℝ := max M 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := (ε * r) / (4 * M₀)
  have hη : 0 < η := by positivity
  let dFun : ℝ → ℝ := fun t ↦ Real.sqrt (g t) * Real.sqrt (max t 0) / (max t 0 + η)
  have hdFun_c : Continuous dFun :=
    ((Real.continuous_sqrt.comp hg_c).mul
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const))).div
      ((continuous_id.max continuous_const).add continuous_const)
      fun t ↦ ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right t 0) hη)
  have hdFun0 : dFun 0 = 0 := by simp [dFun, hg0]
  let d : A := cfcₙ dFun a
  have hd_sa : IsSelfAdjoint d := IsSelfAdjoint.cfcₙ
  refine ⟨d, ?_⟩
  have hconj : star d * a * d - cfcₙ g a =
      cfcₙ (fun t : ℝ ↦ dFun t * t * dFun t - g t) a := by
    have h1 := cfcₙ_mul dFun id a hdFun_c.continuousOn hdFun0 continuousOn_id rfl
    have h2 := cfcₙ_mul (fun t ↦ dFun t * id t) dFun a
      (hdFun_c.mul continuous_id).continuousOn (by simp [hdFun0]) hdFun_c.continuousOn hdFun0
    have hid : cfcₙ id a = a := cfcₙ_id' ℝ a ha.1.isSelfAdjoint
    calc star d * a * d - cfcₙ g a
        = cfcₙ dFun a * cfcₙ id a * cfcₙ dFun a - cfcₙ g a := by rw [hd_sa.star_eq, hid]
      _ = cfcₙ (fun t ↦ dFun t * id t * dFun t) a - cfcₙ g a := by rw [← h1, ← h2]
      _ = cfcₙ (fun t : ℝ ↦ dFun t * t * dFun t - g t) a :=
          (cfcₙ_sub (fun t ↦ dFun t * id t * dFun t) g a
            ((hdFun_c.mul continuous_id).mul hdFun_c).continuousOn (by simp [hdFun0])
            hg_c.continuousOn hg0).symm
  rw [hconj]
  refine (norm_cfcₙ_le (c := ε / 2) fun t ht ↦ ?_).trans_lt (half_lt_self hε)
  have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha.1 t ht
  have hden : 0 < t + η := add_pos_of_nonneg_of_pos ht0 hη
  have hval : dFun t * t * dFun t - g t = -(g t * (η * (2 * t + η) / (t + η) ^ 2)) := by
    dsimp [dFun]
    rw [max_eq_left ht0]
    have hsg : Real.sqrt (g t) * Real.sqrt (g t) = g t := Real.mul_self_sqrt (hg_nn t)
    have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
    calc (Real.sqrt (g t) * Real.sqrt t / (t + η)) * t *
          (Real.sqrt (g t) * Real.sqrt t / (t + η)) - g t
        = ((Real.sqrt (g t) * Real.sqrt (g t)) * ((Real.sqrt t * Real.sqrt t) * t) -
            g t * (t + η) ^ 2) / (t + η) ^ 2 := by field_simp
      _ = (g t * (t * t) - g t * (t + η) ^ 2) / (t + η) ^ 2 := by rw [hsg, hst]
      _ = -(g t * (η * (2 * t + η) / (t + η) ^ 2)) := by field_simp; ring
  rw [hval, norm_neg, Real.norm_of_nonneg (mul_nonneg (hg_nn t) (by positivity))]
  by_cases htr : t < r
  · have hgt_lt : g t < ε / 2 := by
      have hd0 : dist t 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact htr
      have hgd := hr hd0
      rw [Real.dist_eq, hg0, sub_zero, abs_of_nonneg (hg_nn t)] at hgd
      exact hgd
    have hfrac_le : η * (2 * t + η) / (t + η) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hden)]
      nlinarith [sq_nonneg t]
    exact (mul_le_of_le_one_right (hg_nn t) hfrac_le).trans hgt_lt.le
  · push Not at htr
    have htn := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht
      ha.1.isSelfAdjoint
    rw [Real.norm_eq_abs, abs_le] at htn
    have hgt_le : g t ≤ M₀ :=
      (hM ⟨t, ⟨by linarith, by linarith⟩, rfl⟩).trans (le_max_left _ _)
    have hfrac_le : η * (2 * t + η) / (t + η) ^ 2 ≤ 2 * η / r := by
      have h1 : η * (2 * t + η) / (t + η) ^ 2 ≤ 2 * η / (t + η) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hden) hden]
        nlinarith [sq_nonneg t, sq_nonneg η, mul_nonneg hη.le ht0]
      have h2 : 2 * η / (t + η) ≤ 2 * η / r :=
        div_le_div_of_nonneg_left (by positivity) hr_pos (by linarith)
      exact h1.trans h2
    calc g t * (η * (2 * t + η) / (t + η) ^ 2)
        ≤ M₀ * (2 * η / r) := mul_le_mul hgt_le hfrac_le (by positivity) hM₀.le
      _ = ε / 2 := by dsimp [η]; field_simp; norm_num

end PurelyPositive

/-! ### Orthogonal Cuntz-Equivalent Pairs in Non-Elementary Simple $C^*$-Algebras
(Phillips Lemma 2.3) -/

section NonElementarySimple

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma exists_orth_nonzero_in_hereditaryGen {b : A} (hb : 0 ≤ b) (hb_ne : b ≠ 0)
    (hnonel : IsNonElementarySimple A) :
    ∃ x₁ x₂ : A, 0 ≤ x₁ ∧ x₁ ≠ 0 ∧ 0 ≤ x₂ ∧ x₂ ≠ 0 ∧ x₁ * x₂ = 0 ∧
      x₁ ∈ CStarAlgebra.hereditaryGen hb ∧ x₂ ∈ CStarAlgebra.hereditaryGen hb := by
  by_cases htwo : ∃ t₁ t₂ : ℝ, t₁ ∈ quasispectrum ℝ b ∧ t₂ ∈ quasispectrum ℝ b ∧
      0 < t₁ ∧ t₁ < t₂
  · obtain ⟨t₁, t₂, ht₁, ht₂, ht₁_pos, ht₁₂⟩ := htwo
    let δ : ℝ := min (t₁ / 2) ((t₂ - t₁) / 2)
    have hδ : 0 < δ := by positivity
    let f₁ : ℝ → ℝ := fun t ↦ max (1 - |t - t₁| / δ) 0
    let f₂ : ℝ → ℝ := fun t ↦ max (1 - |t - t₂| / δ) 0
    have hf₁_c : Continuous f₁ :=
      (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).max
        continuous_const
    have hf₂_c : Continuous f₂ :=
      (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).max
        continuous_const
    have hf₁_0 : f₁ 0 = 0 := by
      dsimp [f₁]; rw [zero_sub, abs_neg, abs_of_pos ht₁_pos, max_eq_right]
      rw [sub_nonpos, one_le_div hδ]; linarith [min_le_left (t₁ / 2) ((t₂ - t₁) / 2)]
    have hf₂_0 : f₂ 0 = 0 := by
      dsimp [f₂]; rw [zero_sub, abs_neg, abs_of_pos (lt_trans ht₁_pos ht₁₂), max_eq_right]
      rw [sub_nonpos, one_le_div hδ]; linarith [min_le_left (t₁ / 2) ((t₂ - t₁) / 2)]
    have hf_orth : ∀ t : ℝ, f₁ t * f₂ t = 0 := by
      intro t
      by_cases h1 : |t - t₁| < δ
      · have h2 : δ ≤ |t - t₂| := by
          have htri : t₂ - t₁ ≤ |t - t₂| + |t - t₁| := by
            simpa [abs_of_pos (sub_pos.mpr ht₁₂), abs_sub_comm] using abs_sub_le t₂ t t₁
          by_contra hlt
          push Not at hlt
          have hδ_le : δ ≤ (t₂ - t₁) / 2 := min_le_right (t₁ / 2) ((t₂ - t₁) / 2)
          linarith
        have hf₂_t : f₂ t = 0 := by
          dsimp [f₂]; rw [max_eq_right]; rw [sub_nonpos, one_le_div hδ]; exact h2
        rw [hf₂_t, mul_zero]
      · push Not at h1
        have hf₁_t : f₁ t = 0 := by
          dsimp [f₁]; rw [max_eq_right]; rw [sub_nonpos, one_le_div hδ]; exact h1
        rw [hf₁_t, zero_mul]
    let x₁ : A := cfcₙ f₁ b
    let x₂ : A := cfcₙ f₂ b
    have hx₁_nn : 0 ≤ x₁ := cfcₙ_nonneg fun t _ ↦ le_max_right _ _
    have hx₂_nn : 0 ≤ x₂ := cfcₙ_nonneg fun t _ ↦ le_max_right _ _
    have hx₁_ne : x₁ ≠ 0 := by
      intro h0
      have hmem : f₁ t₁ ∈ quasispectrum ℝ x₁ := by
        rw [cfcₙ_map_quasispectrum f₁ b hf₁_c.continuousOn hf₁_0 hb.isSelfAdjoint]
        exact ⟨t₁, ht₁, rfl⟩
      have h0_spec := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le
        (0 : A) (h0 ▸ hmem) (show IsSelfAdjoint (0 : A) from star_zero A)
      have hf₁_s₁ : f₁ t₁ = 1 := by simp [f₁]
      simp [hf₁_s₁] at h0_spec
      linarith
    have hx₂_ne : x₂ ≠ 0 := by
      intro h0
      have hmem : f₂ t₂ ∈ quasispectrum ℝ x₂ := by
        rw [cfcₙ_map_quasispectrum f₂ b hf₂_c.continuousOn hf₂_0 hb.isSelfAdjoint]
        exact ⟨t₂, ht₂, rfl⟩
      have h0_spec := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le
        (0 : A) (h0 ▸ hmem) (show IsSelfAdjoint (0 : A) from star_zero A)
      have hf₂_s₂ : f₂ t₂ = 1 := by simp [f₂]
      simp [hf₂_s₂] at h0_spec
      linarith
    have hx₁₂ : x₁ * x₂ = 0 := by
      rw [← cfcₙ_mul f₁ f₂ b hf₁_c.continuousOn hf₁_0 hf₂_c.continuousOn hf₂_0]
      exact (cfcₙ_congr fun t _ ↦ hf_orth t).trans (cfcₙ_zero ℝ b)
    have hgen_closed : IsClosed (CStarAlgebra.hereditaryGen hb : Set A) :=
      (CStarAlgebra.isHereditary_hereditaryGen hb).isClosed
    exact ⟨x₁, x₂, hx₁_nn, hx₁_ne, hx₂_nn, hx₂_ne, hx₁₂,
      cfcₙ_mem f₁ (CStarAlgebra.self_mem_hereditaryGen hb),
      cfcₙ_mem f₂ (CStarAlgebra.self_mem_hereditaryGen hb)⟩
  · push Not at htwo
    have hex_t₀ : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ quasispectrum ℝ b, t = 0 ∨ t = t₀ := by
      by_cases hall0 : ∀ t ∈ quasispectrum ℝ b, t = 0
      · exfalso
        have hb0 : b = 0 := by
          rw [← cfcₙ_id' ℝ b hb.isSelfAdjoint]
          exact (cfcₙ_congr fun t ht ↦ hall0 t ht).trans (cfcₙ_zero ℝ b)
        exact hb_ne hb0
      · push Not at hall0
        obtain ⟨t₀, ht₀, ht₀_ne⟩ := hall0
        have ht₀_pos : 0 < t₀ :=
          lt_of_le_of_ne (quasispectrum_nonneg_of_nonneg b hb t₀ ht₀) (Ne.symm ht₀_ne)
        refine ⟨t₀, ht₀_pos, fun t ht ↦ ?_⟩
        rcases (quasispectrum_nonneg_of_nonneg b hb t ht).eq_or_lt with rfl | ht_pos
        · exact Or.inl rfl
        · right
          rcases lt_trichotomy t t₀ with hlt | rfl | hgt
          · exact absurd (htwo t t₀ ht ht₀ ht_pos) (not_le_of_gt hlt)
          · rfl
          · exact absurd (htwo t₀ t ht₀ ht ht₀_pos) (not_le_of_gt hgt)
    obtain ⟨t₀, ht₀_pos, ht₀_spec⟩ := hex_t₀
    let p : A := (1 / t₀) • b
    have hp_cfc : p = cfcₙ (fun t : ℝ ↦ (1 / t₀) * t) b :=
      (cfcₙ_const_mul_id (1 / t₀) b hb.isSelfAdjoint).symm
    have hp_proj : IsStarProjection p := by
      rw [isStarProjection_iff, hp_cfc]
      refine ⟨?_, IsSelfAdjoint.cfcₙ⟩
      rw [IsIdempotentElem, ← cfcₙ_mul (fun t : ℝ ↦ (1 / t₀) * t) (fun t : ℝ ↦ (1 / t₀) * t) b
        (continuous_const.mul continuous_id).continuousOn (by simp)
        (continuous_const.mul continuous_id).continuousOn (by simp)]
      refine cfcₙ_congr fun t ht ↦ ?_
      rcases ht₀_spec t ht with rfl | rfl
      · simp
      · field_simp
    have hp_mem : p ∈ CStarAlgebra.hereditaryGen hb := by
      have hsmul : ((1 / t₀ : ℝ) : ℂ) • b = (1 / t₀) • b := algebraMap_smul ℂ (1 / t₀) b
      dsimp [p]
      rw [← hsmul]
      exact (CStarAlgebra.hereditaryGen hb).smul_mem ((1 / t₀ : ℝ) : ℂ)
        (CStarAlgebra.self_mem_hereditaryGen hb)
    have hb_eq_p : b = t₀ • p := by
      dsimp [p]; rw [smul_smul, mul_one_div_cancel ht₀_pos.ne', one_smul]
    obtain ⟨y, hy_mem, hy_not_smul⟩ := hnonel.2 b hb hb_ne
    have hp_mem_corner : p ∈ hp_proj.corner :=
      hp_proj.mem_corner_iff.mpr
        (by rw [hp_proj.isIdempotentElem.eq, hp_proj.isIdempotentElem.eq])
    have hpy : p * y = y ∧ y * p = y := by
      have hgen_le : CStarAlgebra.hereditaryGen hb ≤ hp_proj.corner := by
        rw [CStarAlgebra.hereditaryGen_le_iff hb hp_proj.isHereditary_corner, hb_eq_p]
        have hsmul : (t₀ : ℂ) • p = t₀ • p := algebraMap_smul ℂ t₀ p
        rw [← hsmul]
        exact hp_proj.corner.smul_mem (t₀ : ℂ) hp_mem_corner
      have hp_yp : p * y * p = y := (hp_proj.mem_corner_iff).mp (hgen_le hy_mem)
      refine ⟨?_, ?_⟩
      · calc p * y = p * (p * y * p) := by nth_rw 1 [← hp_yp]
          _ = (p * p) * y * p := by simp only [mul_assoc]
          _ = p * y * p := by rw [hp_proj.isIdempotentElem.eq]
          _ = y := hp_yp
      · calc y * p = (p * y * p) * p := by nth_rw 1 [← hp_yp]
          _ = p * y * (p * p) := by simp only [mul_assoc]
          _ = p * y * p := by rw [hp_proj.isIdempotentElem.eq]
          _ = y := hp_yp
    let h₁ : A := ((1 / 2 : ℝ) : ℂ) • (y + star y)
    let h₂ : A := (-(Complex.I / 2)) • (y - star y)
    have hh₁_mem : h₁ ∈ CStarAlgebra.hereditaryGen hb :=
      (CStarAlgebra.hereditaryGen hb).smul_mem _
        ((CStarAlgebra.hereditaryGen hb).add_mem hy_mem
          ((CStarAlgebra.hereditaryGen hb).star_mem' hy_mem))
    have hh₂_mem : h₂ ∈ CStarAlgebra.hereditaryGen hb :=
      (CStarAlgebra.hereditaryGen hb).smul_mem _
        ((CStarAlgebra.hereditaryGen hb).sub_mem hy_mem
          ((CStarAlgebra.hereditaryGen hb).star_mem' hy_mem))
    have hh₁_sa : IsSelfAdjoint h₁ := by
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_add, star_star,
        add_comm]
    have hh₂_sa : IsSelfAdjoint h₂ := by
      rw [IsSelfAdjoint, star_smul, star_neg, star_div₀, Complex.star_def, Complex.conj_I,
        star_sub, star_star]
      have hsc : -(-Complex.I / (starRingEnd ℂ) 2) = Complex.I / 2 := by
        simp [map_ofNat]; ring
      dsimp [h₂]
      rw [hsc, neg_smul, ← smul_neg, neg_sub]
    have hex_h : ∃ h : A, IsSelfAdjoint h ∧ h ∈ CStarAlgebra.hereditaryGen hb ∧
        (∀ r : ℝ, h ≠ r • p) := by
      by_cases h1r : ∃ r₁ : ℝ, h₁ = r₁ • p
      · obtain ⟨r₁, hr₁⟩ := h1r
        refine ⟨h₂, hh₂_sa, hh₂_mem, fun r₂ hr₂ ↦ ?_⟩
        apply hy_not_smul (((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) * ((1 / t₀ : ℝ) : ℂ))
        have hy_decomp : y = h₁ + Complex.I • h₂ := by
          dsimp [h₁, h₂]
          simp only [smul_smul]
          have hc1 : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
            calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
              _ = -(-1) / 2 := by rw [Complex.I_mul_I]
              _ = 1 / 2 := by norm_num
          rw [hc1]
          module
        have hs1 : (r₁ : ℂ) • p = r₁ • p := algebraMap_smul ℂ r₁ p
        have hs2 : (r₂ : ℂ) • p = r₂ • p := algebraMap_smul ℂ r₂ p
        have hsp : ((1 / t₀ : ℝ) : ℂ) • b = p := algebraMap_smul ℂ (1 / t₀) b
        rw [hy_decomp, hr₁, hr₂, ← hs1, ← hs2, smul_smul, ← add_smul, mul_smul, hsp]
      · push Not at h1r
        exact ⟨h₁, hh₁_sa, hh₁_mem, h1r⟩
    obtain ⟨h, hh_sa, hh_mem, hh_not_smul⟩ := hex_h
    have hph : p * h = h ∧ h * p = h := by
      have hgen_le : CStarAlgebra.hereditaryGen hb ≤ hp_proj.corner := by
        rw [CStarAlgebra.hereditaryGen_le_iff hb hp_proj.isHereditary_corner, hb_eq_p]
        have hsmul : (t₀ : ℂ) • p = t₀ • p := algebraMap_smul ℂ t₀ p
        rw [← hsmul]
        exact hp_proj.corner.smul_mem (t₀ : ℂ) hp_mem_corner
      have hp_hp : p * h * p = h := (hp_proj.mem_corner_iff).mp (hgen_le hh_mem)
      refine ⟨?_, ?_⟩
      · calc p * h = p * (p * h * p) := by nth_rw 1 [← hp_hp]
          _ = (p * p) * h * p := by simp only [mul_assoc]
          _ = p * h * p := by rw [hp_proj.isIdempotentElem.eq]
          _ = h := hp_hp
      · calc h * p = (p * h * p) * p := by nth_rw 1 [← hp_hp]
          _ = p * h * (p * p) := by simp only [mul_assoc]
          _ = p * h * p := by rw [hp_proj.isIdempotentElem.eq]
          _ = h := hp_hp
    by_cases htwo_h : ∃ s₁ s₂ : ℝ, s₁ ∈ quasispectrum ℝ h ∧ s₂ ∈ quasispectrum ℝ h ∧
        s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₁ ≠ s₂
    · obtain ⟨s₁, s₂, hs₁, hs₂, hs₁_ne, hs₂_ne, hs₁₂⟩ := htwo_h
      let δ : ℝ := min (min (|s₁| / 2) (|s₂| / 2)) (|s₁ - s₂| / 2)
      have hδ : 0 < δ := by positivity
      let f₁ : ℝ → ℝ := fun t ↦ max (1 - |t - s₁| / δ) 0
      let f₂ : ℝ → ℝ := fun t ↦ max (1 - |t - s₂| / δ) 0
      have hf₁_c : Continuous f₁ :=
        (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).max
          continuous_const
      have hf₂_c : Continuous f₂ :=
        (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).max
          continuous_const
      have hf₁_0 : f₁ 0 = 0 := by
        dsimp [f₁]; rw [zero_sub, abs_neg, max_eq_right]
        rw [sub_nonpos, one_le_div hδ]
        linarith [(min_le_left (min (|s₁| / 2) (|s₂| / 2)) (|s₁ - s₂| / 2)).trans
          (min_le_left (|s₁| / 2) (|s₂| / 2))]
      have hf₂_0 : f₂ 0 = 0 := by
        dsimp [f₂]; rw [zero_sub, abs_neg, max_eq_right]
        rw [sub_nonpos, one_le_div hδ]
        linarith [(min_le_left (min (|s₁| / 2) (|s₂| / 2)) (|s₁ - s₂| / 2)).trans
          (min_le_right (|s₁| / 2) (|s₂| / 2))]
      have hf_orth : ∀ t : ℝ, f₁ t * f₂ t = 0 := by
        intro t
        by_cases h1 : |t - s₁| < δ
        · have h2 : δ ≤ |t - s₂| := by
            have htri : |s₁ - s₂| ≤ |t - s₂| + |t - s₁| := by
              simpa [abs_sub_comm, add_comm] using abs_sub_le s₁ t s₂
            by_contra hlt
            push Not at hlt
            have hδ_le : δ ≤ |s₁ - s₂| / 2 :=
              min_le_right (min (|s₁| / 2) (|s₂| / 2)) (|s₁ - s₂| / 2)
            linarith
          have hf₂_t : f₂ t = 0 := by
            dsimp [f₂]; rw [max_eq_right]; rw [sub_nonpos, one_le_div hδ]; exact h2
          rw [hf₂_t, mul_zero]
        · push Not at h1
          have hf₁_t : f₁ t = 0 := by
            dsimp [f₁]; rw [max_eq_right]; rw [sub_nonpos, one_le_div hδ]; exact h1
          rw [hf₁_t, zero_mul]
      let x₁ : A := cfcₙ f₁ h
      let x₂ : A := cfcₙ f₂ h
      have hx₁_nn : 0 ≤ x₁ := cfcₙ_nonneg fun t _ ↦ le_max_right _ _
      have hx₂_nn : 0 ≤ x₂ := cfcₙ_nonneg fun t _ ↦ le_max_right _ _
      have hx₁_ne : x₁ ≠ 0 := by
        intro h0
        have hmem : f₁ s₁ ∈ quasispectrum ℝ x₁ := by
          rw [cfcₙ_map_quasispectrum f₁ h hf₁_c.continuousOn hf₁_0 hh_sa]
          exact ⟨s₁, hs₁, rfl⟩
        have h0_spec := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le
          (0 : A) (h0 ▸ hmem) (show IsSelfAdjoint (0 : A) from star_zero A)
        have hf₁_s₁ : f₁ s₁ = 1 := by simp [f₁]
        simp [hf₁_s₁] at h0_spec
        linarith
      have hx₂_ne : x₂ ≠ 0 := by
        intro h0
        have hmem : f₂ s₂ ∈ quasispectrum ℝ x₂ := by
          rw [cfcₙ_map_quasispectrum f₂ h hf₂_c.continuousOn hf₂_0 hh_sa]
          exact ⟨s₂, hs₂, rfl⟩
        have h0_spec := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le
          (0 : A) (h0 ▸ hmem) (show IsSelfAdjoint (0 : A) from star_zero A)
        have hf₂_s₂ : f₂ s₂ = 1 := by simp [f₂]
        simp [hf₂_s₂] at h0_spec
        linarith
      have hx₁₂ : x₁ * x₂ = 0 := by
        rw [← cfcₙ_mul f₁ f₂ h hf₁_c.continuousOn hf₁_0 hf₂_c.continuousOn hf₂_0]
        exact (cfcₙ_congr fun t _ ↦ hf_orth t).trans (cfcₙ_zero ℝ h)
      have hgen_closed : IsClosed (CStarAlgebra.hereditaryGen hb : Set A) :=
        (CStarAlgebra.isHereditary_hereditaryGen hb).isClosed
      have hx₁_mem : x₁ ∈ CStarAlgebra.hereditaryGen hb := cfcₙ_mem f₁ hh_mem
      have hx₂_mem : x₂ ∈ CStarAlgebra.hereditaryGen hb := cfcₙ_mem f₂ hh_mem
      exact ⟨x₁, x₂, hx₁_nn, hx₁_ne, hx₂_nn, hx₂_ne, hx₁₂, hx₁_mem, hx₂_mem⟩
    · push Not at htwo_h
      have hh_ne : h ≠ 0 := fun h0 ↦ hh_not_smul 0 (by simp [h0])
      have hex_s₀ : ∃ s₀ : ℝ, s₀ ≠ 0 ∧ ∀ t ∈ quasispectrum ℝ h, t = 0 ∨ t = s₀ := by
        by_cases hall0 : ∀ t ∈ quasispectrum ℝ h, t = 0
        · exfalso
          have h0 : h = 0 := by
            rw [← cfcₙ_id' ℝ h hh_sa]
            exact (cfcₙ_congr fun t ht ↦ hall0 t ht).trans (cfcₙ_zero ℝ h)
          exact hh_ne h0
        · push Not at hall0
          obtain ⟨s₀, hs₀, hs₀_ne⟩ := hall0
          refine ⟨s₀, hs₀_ne, fun t ht ↦ ?_⟩
          by_cases ht0 : t = 0
          · exact Or.inl ht0
          · exact Or.inr (htwo_h t s₀ ht hs₀ ht0 hs₀_ne)
      obtain ⟨s₀, hs₀_ne, hs₀_spec⟩ := hex_s₀
      let q : A := (1 / s₀) • h
      have hq_cfc : q = cfcₙ (fun t : ℝ ↦ (1 / s₀) * t) h :=
        (cfcₙ_const_mul_id (1 / s₀) h hh_sa).symm
      have hq_proj : IsStarProjection q := by
        rw [isStarProjection_iff, hq_cfc]
        refine ⟨?_, IsSelfAdjoint.cfcₙ⟩
        rw [IsIdempotentElem, ← cfcₙ_mul (fun t : ℝ ↦ (1 / s₀) * t) (fun t : ℝ ↦ (1 / s₀) * t) h
          (continuous_const.mul continuous_id).continuousOn (by simp)
          (continuous_const.mul continuous_id).continuousOn (by simp)]
        refine cfcₙ_congr fun t ht ↦ ?_
        rcases hs₀_spec t ht with rfl | rfl
        · simp
        · field_simp
      have hq_mem : q ∈ CStarAlgebra.hereditaryGen hb := by
        have hsmul : ((1 / s₀ : ℝ) : ℂ) • h = (1 / s₀) • h := algebraMap_smul ℂ (1 / s₀) h
        dsimp [q]
        rw [← hsmul]
        exact (CStarAlgebra.hereditaryGen hb).smul_mem ((1 / s₀ : ℝ) : ℂ) hh_mem
      have hq_ne : q ≠ 0 := fun hq0 ↦ hh_ne (by
        have : h = s₀ • q := by dsimp [q]; rw [smul_smul, mul_one_div_cancel hs₀_ne, one_smul]
        rw [this, hq0, smul_zero])
      have hpq : p * q = q ∧ q * p = q := by
        dsimp [q]; rw [mul_smul_comm, hph.1, smul_mul_assoc, hph.2]; exact ⟨rfl, rfl⟩
      have hqp_le : StarProjection.ProjLe q p :=
        (StarProjection.projLe_iff_mul_eq_right hq_proj hp_proj).mpr hpq.1
      have hpq_sub_proj : IsStarProjection (p - q) := hqp_le.isStarProjection_sub hq_proj hp_proj
      have hpq_sub_ne : p - q ≠ 0 := by
        intro h0
        have hp_eq_q : p = q := sub_eq_zero.mp h0
        apply hh_not_smul s₀
        dsimp [q] at hp_eq_q
        rw [hp_eq_q, smul_smul, mul_one_div_cancel hs₀_ne, one_smul]
      have hpq_sub_mem : p - q ∈ CStarAlgebra.hereditaryGen hb :=
        (CStarAlgebra.hereditaryGen hb).sub_mem hp_mem hq_mem
      have horth : q * (p - q) = 0 := by
        rw [mul_sub, hpq.2, hq_proj.isIdempotentElem.eq, sub_self]
      exact ⟨q, p - q, hq_proj.nonneg, hq_ne, hpq_sub_proj.nonneg, hpq_sub_ne, horth,
        hq_mem, hpq_sub_mem⟩

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_star_self_eq_zero_iff (x : A) : x * star x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have h := CStarRing.norm_self_mul_star (x := x)
  rw [h0, norm_zero] at h
  exact norm_eq_zero.mp (mul_self_eq_zero.mp h.symm)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma star_mul_self_eq_zero_iff (x : A) : star x * x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have h := CStarRing.norm_star_mul_self (x := x)
  rw [h0, norm_zero] at h
  exact norm_eq_zero.mp (mul_self_eq_zero.mp h.symm)

private lemma exists_sandwich_ne_zero_of_simple
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A) {x₁ x₂ : A} (hx₁ : x₁ ≠ 0)
    (hx₂_nn : 0 ≤ x₂) (hx₂ : x₂ ≠ 0) :
    ∃ z : A, x₂ * z * x₁ ≠ 0 := by
  by_contra hall
  push Not at hall
  let S : Set A := { y : A | (∀ u : A, x₂ * u * y = 0) ∧ (∀ u v : A, x₂ * u * y * v = 0) }
  let I : TwoSidedIdeal A :=
    TwoSidedIdeal.mk' S
      ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
      (fun {a b} ha hb ↦
        ⟨fun u ↦ by rw [mul_add, ha.1 u, hb.1 u, add_zero],
         fun u v ↦ by rw [mul_add, add_mul, ha.2 u v, hb.2 u v, add_zero]⟩)
      (fun {a} ha ↦
        ⟨fun u ↦ by rw [mul_neg, ha.1 u, neg_zero],
         fun u v ↦ by rw [mul_neg, neg_mul, ha.2 u v, neg_zero]⟩)
      (fun {w a} ha ↦
        ⟨fun u ↦ by simpa only [mul_assoc] using ha.1 (u * w),
         fun u v ↦ by simpa only [mul_assoc] using ha.2 (u * w) v⟩)
      (fun {a w} ha ↦
        ⟨fun u ↦ by rw [← mul_assoc]; exact ha.2 u w,
         fun u v ↦ by simpa only [mul_assoc] using ha.2 u (w * v)⟩)
  have hI_set : (I : Set A) = S := Set.ext fun x ↦ TwoSidedIdeal.mem_mk' S _ _ _ _ _ x
  have hI_closed : IsClosed (I : Set A) := by
    rw [hI_set]
    have h1 : IsClosed { y : A | ∀ u : A, x₂ * u * y = 0 } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦
        isClosed_eq (f := fun y : A ↦ x₂ * u * y) (g := fun _ ↦ (0 : A))
          (continuous_const_mul (x₂ * u)) continuous_const
    have h2 : IsClosed { y : A | ∀ u v : A, x₂ * u * y * v = 0 } := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun u ↦ ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦
        isClosed_eq (f := fun y : A ↦ x₂ * u * y * v) (g := fun _ ↦ (0 : A))
          ((continuous_mul_const v).comp (continuous_const_mul (x₂ * u))) continuous_const
    exact h1.inter h2
  have hx₁_I : x₁ ∈ I := by
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨fun u ↦ hall u, fun u v ↦ by rw [hall u, zero_mul]⟩
  have hI_top : I = ⊤ := by
    rcases hsimp.2 I hI_closed with hbot | htop
    · exfalso
      have hmem : x₁ ∈ (⊥ : TwoSidedIdeal A) := hbot ▸ hx₁_I
      rw [TwoSidedIdeal.mem_bot] at hmem
      exact hx₁ hmem
    · exact htop
  have hx₂_I : x₂ ∈ I := hI_top ▸ trivial
  have hx₂_S : x₂ ∈ S := (TwoSidedIdeal.mem_mk' S _ _ _ _ _ _).mp hx₂_I
  have hx₂_cube : x₂ * x₂ * x₂ = 0 := hx₂_S.1 x₂
  have hx₂_sq : x₂ * x₂ = 0 := by
    have h4 : (x₂ * x₂) * star (x₂ * x₂) = 0 := by
      rw [star_mul, hx₂_nn.isSelfAdjoint.star_eq]
      calc (x₂ * x₂) * (x₂ * x₂) = (x₂ * x₂ * x₂) * x₂ := by simp only [mul_assoc]
        _ = 0 := by rw [hx₂_cube, zero_mul]
    exact (mul_star_self_eq_zero_iff (x₂ * x₂)).mp h4
  have hx₂_star : x₂ * star x₂ = 0 := by
    rw [hx₂_nn.isSelfAdjoint.star_eq]
    exact hx₂_sq
  exact hx₂ ((mul_star_self_eq_zero_iff x₂).mp hx₂_star)

/-- **Lemma 2.3 of Phillips `[P3]`**: in any non-elementary simple $C^*$-algebra $A$, for every
nonzero $b \in A_+$, there exist mutually orthogonal norm-one positive elements $b_1, b_2 \in A_+$
such that $b_1 \sim b_2$ and $b_1 + b_2 \precsim b$. -/
theorem exists_orth_cuntzEquiv_of_isNonElementarySimple
    (hnonel : IsNonElementarySimple A) {b : A} (hb : 0 ≤ b) (hb_ne : b ≠ 0) :
    ∃ b₁ b₂ : A, 0 ≤ b₁ ∧ ‖b₁‖ = 1 ∧ 0 ≤ b₂ ∧ ‖b₂‖ = 1 ∧
      b₁ * b₂ = 0 ∧ CStarAlgebra.CuntzEquiv b₁ b₂ ∧ CStarAlgebra.CuntzSubequiv (b₁ + b₂) b := by
  obtain ⟨x₁, x₂, hx₁_nn, hx₁_ne, hx₂_nn, hx₂_ne, hx₁₂, hx₁_mem, hx₂_mem⟩ :=
    exists_orth_nonzero_in_hereditaryGen hb hb_ne hnonel
  obtain ⟨z, hz_ne⟩ := exists_sandwich_ne_zero_of_simple hnonel.1 hx₁_ne hx₂_nn hx₂_ne
  let s₁ : A := CFC.sqrt x₁
  let s₂ : A := CFC.sqrt x₂
  have hs₁_nn : 0 ≤ s₁ := CFC.sqrt_nonneg x₁
  have hs₂_nn : 0 ≤ s₂ := CFC.sqrt_nonneg x₂
  have hs₁_mem : s₁ ∈ CStarAlgebra.hereditaryGen hb :=
    cfcₙ_nnreal_mem NNReal.sqrt hx₁_mem
  have hs₂_mem : s₂ ∈ CStarAlgebra.hereditaryGen hb :=
    cfcₙ_nnreal_mem NNReal.sqrt hx₂_mem
  have hs₁₂ : s₁ * s₂ = 0 := by
    have hx₂₁ : x₂ * x₁ = 0 := by
      simpa [star_mul, hx₁_nn.isSelfAdjoint.star_eq, hx₂_nn.isSelfAdjoint.star_eq] using
        congrArg star hx₁₂
    have hsq : (s₁ * s₂) * star (s₁ * s₂) = 0 := by
      rw [star_mul, hs₁_nn.isSelfAdjoint.star_eq, hs₂_nn.isSelfAdjoint.star_eq]
      calc s₁ * s₂ * (s₂ * s₁) = s₁ * (s₂ * s₂) * s₁ := by noncomm_ring
        _ = s₁ * x₂ * s₁ := by rw [CFC.sqrt_mul_sqrt_self x₂ hx₂_nn]
        _ = x₂ * (s₁ * s₁) := by
            have hc : Commute s₁ x₂ :=
              (Commute.symm (show Commute x₂ x₁ from hx₂₁.trans hx₁₂.symm)).cfcₙ_nnreal NNReal.sqrt
            rw [← mul_assoc, hc.eq, mul_assoc]
        _ = x₂ * x₁ := by rw [CFC.sqrt_mul_sqrt_self x₁ hx₁_nn]
        _ = 0 := hx₂₁
    exact (mul_star_self_eq_zero_iff (s₁ * s₂)).mp hsq
  let c : A := s₂ * z * s₁
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hz_ne
    calc x₂ * z * x₁ = (s₂ * s₂) * z * (s₁ * s₁) := by
            rw [CFC.sqrt_mul_sqrt_self x₂ hx₂_nn, CFC.sqrt_mul_sqrt_self x₁ hx₁_nn]
      _ = s₂ * c * s₁ := by dsimp [c]; simp only [mul_assoc]
      _ = 0 := by rw [hc0, mul_zero, zero_mul]
  let n₁ : ℝ := ‖c * star c‖
  let n₂ : ℝ := ‖star c * c‖
  have hn₁_pos : 0 < n₁ :=
    norm_pos_iff.mpr (mt (mul_star_self_eq_zero_iff c).mp hc_ne)
  have hn₂_pos : 0 < n₂ :=
    norm_pos_iff.mpr (mt (star_mul_self_eq_zero_iff c).mp hc_ne)
  let b₁ : A := (1 / n₁) • (c * star c)
  let b₂ : A := (1 / n₂) • (star c * c)
  have hb₁_nn : 0 ≤ b₁ := smul_nonneg (by positivity) (mul_star_self_nonneg c)
  have hb₂_nn : 0 ≤ b₂ := smul_nonneg (by positivity) (star_mul_self_nonneg c)
  have hb₁_norm : ‖b₁‖ = 1 := by
    dsimp [b₁, n₁]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hn₁_pos.ne']
  have hb₂_norm : ‖b₂‖ = 1 := by
    dsimp [b₂, n₂]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hn₂_pos.ne']
  have hb₁₂ : b₁ * b₂ = 0 := by
    dsimp [b₁, b₂, c]
    rw [smul_mul_assoc, mul_smul_comm]
    have hs₂₁ : s₂ * s₁ = 0 := by
      simpa [star_mul, hs₁_nn.isSelfAdjoint.star_eq, hs₂_nn.isSelfAdjoint.star_eq] using
        congrArg star hs₁₂
    have hzero : (s₂ * z * s₁ * star (s₂ * z * s₁)) * (star (s₂ * z * s₁) * (s₂ * z * s₁)) = 0 := by
      simp only [star_mul, hs₁_nn.isSelfAdjoint.star_eq, hs₂_nn.isSelfAdjoint.star_eq]
      calc s₂ * z * s₁ * (s₁ * (star z * s₂)) * (s₁ * (star z * s₂) * (s₂ * z * s₁))
          = s₂ * z * s₁ * s₁ * star z * (s₂ * s₁) * (star z * s₂ * (s₂ * z * s₁)) := by
              simp only [mul_assoc]
        _ = 0 := by rw [hs₂₁, mul_zero, zero_mul]
    rw [hzero, smul_zero, smul_zero]
  have hb₁_equiv : CStarAlgebra.CuntzEquiv b₁ (c * star c) := by
    let α₁ : ℂ := ((Real.sqrt (1 / n₁) : ℝ) : ℂ)
    have hα₁ : α₁ ≠ 0 := by
      dsimp [α₁]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    have hnorm1 : ‖α₁‖ ^ 2 = 1 / n₁ := by
      dsimp [α₁]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.sq_sqrt (by positivity)]
    have h := CStarAlgebra.cuntzEquiv_norm_sq_smul (mul_star_self_nonneg c) hα₁
    rw [hnorm1] at h
    exact h.symm
  have hb₂_equiv : CStarAlgebra.CuntzEquiv (star c * c) b₂ := by
    let α₂ : ℂ := ((Real.sqrt (1 / n₂) : ℝ) : ℂ)
    have hα₂ : α₂ ≠ 0 := by
      dsimp [α₂]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    have hnorm2 : ‖α₂‖ ^ 2 = 1 / n₂ := by
      dsimp [α₂]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.sq_sqrt (by positivity)]
    have h := CStarAlgebra.cuntzEquiv_norm_sq_smul (star_mul_self_nonneg c) hα₂
    rwa [hnorm2] at h
  have hb₁₂_equiv : CStarAlgebra.CuntzEquiv b₁ b₂ :=
    hb₁_equiv.trans ((CStarAlgebra.cuntzEquiv_star_mul_self_comm c).symm.trans hb₂_equiv)
  have hb₁_mem : b₁ ∈ CStarAlgebra.hereditaryGen hb := by
    have h1 : c * star c = s₂ * (z * s₁ * star (z * s₁)) * s₂ := by
      simp only [c, star_mul, hs₁_nn.isSelfAdjoint.star_eq, hs₂_nn.isSelfAdjoint.star_eq, mul_assoc]
    dsimp [b₁]; rw [h1]
    have hsmul : ((1 / n₁ : ℝ) : ℂ) • (s₂ * (z * s₁ * star (z * s₁)) * s₂) =
        (1 / n₁) • (s₂ * (z * s₁ * star (z * s₁)) * s₂) := algebraMap_smul ℂ (1 / n₁) _
    exact hsmul ▸ (CStarAlgebra.hereditaryGen hb).smul_mem ((1 / n₁ : ℝ) : ℂ)
      ((CStarAlgebra.isHereditary_hereditaryGen hb).mul_mem_sandwich hs₂_mem hs₂_mem
        (z * s₁ * star (z * s₁)))
  have hb₂_mem : b₂ ∈ CStarAlgebra.hereditaryGen hb := by
    have h2 : star c * c = s₁ * (star (s₂ * z) * (s₂ * z)) * s₁ := by
      simp only [c, star_mul, hs₁_nn.isSelfAdjoint.star_eq, hs₂_nn.isSelfAdjoint.star_eq, mul_assoc]
    dsimp [b₂]; rw [h2]
    have hsmul : ((1 / n₂ : ℝ) : ℂ) • (s₁ * (star (s₂ * z) * (s₂ * z)) * s₁) =
        (1 / n₂) • (s₁ * (star (s₂ * z) * (s₂ * z)) * s₁) := algebraMap_smul ℂ (1 / n₂) _
    exact hsmul ▸ (CStarAlgebra.hereditaryGen hb).smul_mem ((1 / n₂ : ℝ) : ℂ)
      ((CStarAlgebra.isHereditary_hereditaryGen hb).mul_mem_sandwich hs₁_mem hs₁_mem
        (star (s₂ * z) * (s₂ * z)))
  have hsum_sub : CStarAlgebra.CuntzSubequiv (b₁ + b₂) b :=
    cuntzSubequiv_of_mem_hereditaryGen hb (add_nonneg hb₁_nn hb₂_nn)
      ((CStarAlgebra.hereditaryGen hb).add_mem hb₁_mem hb₂_mem)
  exact ⟨b₁, b₂, hb₁_nn, hb₁_norm, hb₂_nn, hb₂_norm, hb₁₂, hb₁₂_equiv, hsum_sub⟩

end NonElementarySimple

end Papers.arxiv_2310_12548
