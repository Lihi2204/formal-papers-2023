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
public import Papers.arxiv_2310_12548.SimpleCuntzStructure

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection
import TauCeti.Analysis.CStarAlgebra.Ideal

/-!
# Unital Characterizations of $\mathrm{gTA}\Omega$, Equivalence with $\mathrm{WTA}\Omega$,
# and Non-Vacuity Witnesses

Formalizes **Theorems 2.12, 2.13, and 2.14** from Section 2 of George A. Elliott, Qingzhai Fan,
and Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras*
(`arXiv:2310.12548`), together with concrete intended-domain non-vacuity theorems establishing that
$\mathbb{C}$ and simple unital $C^*$-algebras inhabit $\mathrm{gTA}\Omega$, $\mathrm{WTA}\Omega$,
and property $\mathrm{SP}$:

- `inGTA_unital_iff_cutDown`: for a simple unital $C^*$-algebra $A$,
  $A \in \mathrm{gTA}\Omega$ iff the cut-down condition $(1_A - g - \varepsilon)_+ \precsim a$
  holds (without quantifying over general $y \in A_+$).
- `inGTA_unital_iff_one_sub`: for a simple unital $C^*$-algebra $A$,
  $A \in \mathrm{gTA}\Omega$ iff the stronger Cuntz subequivalence $1_A - g \precsim a$ holds.
- `inGTA_iff_inWTA`: for a class $\Omega$ of unital $C^*$-algebras and a
  simple unital $C^*$-algebra $A$, $A \in \mathrm{gTA}\Omega \iff A \in \mathrm{WTA}\Omega$.
- `inGTA_unital_self`, `inWTA_self`, `isSimpleCStarAlgebra_complex`, `inGTA_complex`,
  `inWTA_complex`, `hasPropertySP_complex`: non-vacuity witnesses on $\mathbb{C}$ and general
  simple unital $C^*$-algebras.

## Main declarations

- `Papers.arxiv_2310_12548.inGTA_unital_iff_cutDown`
- `Papers.arxiv_2310_12548.inGTA_unital_iff_one_sub`
- `Papers.arxiv_2310_12548.inGTA_iff_inWTA`
- `Papers.arxiv_2310_12548.inGTA_unital_self`, `Papers.arxiv_2310_12548.inWTA_self`
- `Papers.arxiv_2310_12548.isSimpleCStarAlgebra_complex`,
  `Papers.arxiv_2310_12548.inGTA_complex`, `Papers.arxiv_2310_12548.inWTA_complex`
- `Papers.arxiv_2310_12548.hasPropertySP_complex`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{thm:2.12}`: `inGTA_unital_iff_cutDown`
  - `\label{thm:2.13}`: `inGTA_unital_iff_one_sub`
  - `\label{thm:2.14}`: `inGTA_iff_inWTA`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

universe u

/-! ### Unital Loewner and Contraction Helpers -/

section UnitalHelpers

private lemma le_one_of_nonneg_of_norm_le_one {U : Type*} [CStarAlgebra U] [PartialOrder U]
    [StarOrderedRing U] {g : U} (hg : 0 ≤ g) (hnorm : ‖g‖ ≤ 1) :
    g ≤ 1 := by
  have h1 := hg.isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h1
  exact h1.trans ((smul_le_smul_of_nonneg_right hnorm zero_le_one).trans_eq (one_smul ℝ 1))

private lemma norm_one_le_one (A : Type*) [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
  nlinarith [norm_nonneg (1 : A)]

private lemma monoid_eq_of_mul_one_eq {B : Type*} (M₁ M₂ : Monoid B)
    (hmul : M₁.toMul = M₂.toMul) (h1 : M₁.toOne = M₂.toOne) : M₁ = M₂ := by
  have h0₁ := M₁.npow_zero
  have hs₁ := M₁.npow_succ
  have h0₂ := M₂.npow_zero
  have hs₂ := M₂.npow_succ
  cases M₁
  cases M₂
  cases hmul
  cases h1
  cases ‹NPow B›
  cases ‹NPow B›
  congr 2
  funext n x
  induction n with
  | zero => exact (h0₁ x).trans (h0₂ x).symm
  | succ n ih => exact (hs₁ n x).trans ((congrArg (· * x) ih).trans (hs₂ n x).symm)

private lemma semiring_eq_of_toNonUnitalSemiring_eq {B : Type*} (S₁ S₂ : Semiring B)
    (hnu : S₁.toNonUnitalSemiring = S₂.toNonUnitalSemiring)
    (h1 : S₁.toOne = S₂.toOne) : S₁ = S₂ := by
  have h0₁ := S₁.natCast_zero
  have hs₁ := S₁.natCast_succ
  have h0₂ := S₂.natCast_zero
  have hs₂ := S₂.natCast_succ
  have hm : S₁.toMonoid = S₂.toMonoid :=
    monoid_eq_of_mul_one_eq S₁.toMonoid S₂.toMonoid
      (congrArg (fun s : NonUnitalSemiring B ↦ s.toMul) hnu) h1
  cases S₁
  cases S₂
  dsimp only at hm hnu
  cases hm
  cases hnu
  cases ‹NatCast B›
  cases ‹NatCast B›
  congr 2
  funext n
  induction n with
  | zero => exact h0₁.trans h0₂.symm
  | succ n ih => exact (hs₁ n).trans ((congrArg (· + 1) ih).trans (hs₂ n).symm)

private lemma ring_eq_of_toNonUnitalRing_eq {B : Type*} (R₁ R₂ : Ring B)
    (hnu : R₁.toNonUnitalRing = R₂.toNonUnitalRing)
    (h1 : R₁.toOne = R₂.toOne) : R₁ = R₂ := by
  have ho₁ := R₁.intCast_ofNat
  have hn₁ := R₁.intCast_negSucc
  have ho₂ := R₂.intCast_ofNat
  have hn₂ := R₂.intCast_negSucc
  have hs : R₁.toSemiring = R₂.toSemiring :=
    semiring_eq_of_toNonUnitalSemiring_eq R₁.toSemiring R₂.toSemiring
      (congrArg (@NonUnitalRing.toNonUnitalSemiring B) hnu) h1
  have hneg : R₁.toNeg = R₂.toNeg :=
    congrArg (fun r : NonUnitalRing B ↦ r.toNeg) hnu
  have hsub : R₁.toSub = R₂.toSub :=
    congrArg (fun r : NonUnitalRing B ↦ r.toSub) hnu
  have hzsmul : R₁.toZSMul = R₂.toZSMul :=
    congrArg (fun r : NonUnitalRing B ↦ r.toZSMul) hnu
  cases R₁
  cases R₂
  dsimp only at hs hneg hsub hzsmul
  cases hs
  cases hneg
  cases hsub
  cases hzsmul
  cases ‹IntCast B›
  cases ‹IntCast B›
  congr 2
  funext z
  cases z with
  | ofNat n => exact (ho₁ n).trans (ho₂ n).symm
  | negSucc n => exact (hn₁ n).trans (hn₂ n).symm

private lemma normedRing_eq_of_toNonUnitalNormedRing_eq {B : Type*} (NR₁ NR₂ : NormedRing B)
    (hnu : NR₁.toNonUnitalNormedRing = NR₂.toNonUnitalNormedRing)
    (h1 : NR₁.toRing.toOne = NR₂.toRing.toOne) : NR₁ = NR₂ := by
  have hr : NR₁.toRing = NR₂.toRing :=
    ring_eq_of_toNonUnitalRing_eq NR₁.toRing NR₂.toRing
      (congrArg (@NonUnitalNormedRing.toNonUnitalRing B) hnu) h1
  have hms : NR₁.toMetricSpace = NR₂.toMetricSpace :=
    congrArg (@NonUnitalNormedRing.toMetricSpace B) hnu
  have hnorm : NR₁.toNorm = NR₂.toNorm :=
    congrArg (@NonUnitalNormedRing.toNorm B) hnu
  cases NR₁
  cases NR₂
  cases hr
  cases hms
  cases hnorm
  rfl

private lemma normedAlgebra_eq_of_smul_eq {B : Type*} [NormedRing B]
    (na₁ na₂ : NormedAlgebra ℂ B)
    (hsmul : @SMul.smul ℂ B na₁.toSMul = @SMul.smul ℂ B na₂.toSMul) :
    na₁ = na₂ := by
  have hmod : na₁.toModule = na₂.toModule := Module.ext hsmul
  have halg : na₁.toAlgebra = na₂.toAlgebra :=
    Algebra.algebra_ext _ _ fun r ↦ by
      rw [@Algebra.algebraMap_eq_smul_one ℂ B _ _ na₁.toAlgebra,
        @Algebra.algebraMap_eq_smul_one ℂ B _ _ na₂.toAlgebra]
      exact congrFun (congrFun hsmul r) 1
  cases na₁
  cases na₂
  dsimp only at hmod halg
  cases halg
  rfl

private lemma cstarAlgebra_eq_of_toNonUnital_eq {B : Type*}
    (hC₁ hC₂ : CStarAlgebra B)
    (h : hC₁.toNonUnitalCStarAlgebra = hC₂.toNonUnitalCStarAlgebra) :
    hC₁ = hC₂ := by
  have hmul_eq :
      @HMul.hMul B B B (@instHMul B hC₁.toNonUnitalCStarAlgebra.toMul) =
      @HMul.hMul B B B (@instHMul B hC₂.toNonUnitalCStarAlgebra.toMul) := by
    rw [h]
  have h1 : hC₁.toNormedRing.toRing.toOne = hC₂.toNormedRing.toRing.toOne := by
    have hone_val : @One.one B hC₁.toNormedRing.toRing.toOne =
        @One.one B hC₂.toNormedRing.toRing.toOne := by
      let u₁ : B := @One.one B hC₁.toNormedRing.toRing.toOne
      let u₂ : B := @One.one B hC₂.toNormedRing.toRing.toOne
      have hleft : @HMul.hMul B B B (@instHMul B hC₁.toNonUnitalCStarAlgebra.toMul) u₁ u₂ = u₂ :=
        @one_mul B hC₁.toNormedRing.toRing.toMulOneClass u₂
      have hright : @HMul.hMul B B B (@instHMul B hC₂.toNonUnitalCStarAlgebra.toMul) u₁ u₂ = u₁ :=
        @mul_one B hC₂.toNormedRing.toRing.toMulOneClass u₁
      rw [hmul_eq] at hleft
      exact hright.symm.trans hleft
    generalize hO₁ : hC₁.toNormedRing.toRing.toOne = O₁
    generalize hO₂ : hC₂.toNormedRing.toRing.toOne = O₂
    rw [hO₁, hO₂] at hone_val
    cases O₁ with | mk v₁ =>
    cases O₂ with | mk v₂ =>
    exact congrArg One.mk hone_val
  have hnr : hC₁.toNormedRing = hC₂.toNormedRing :=
    normedRing_eq_of_toNonUnitalNormedRing_eq hC₁.toNormedRing hC₂.toNormedRing
      (congrArg (@NonUnitalCStarAlgebra.toNonUnitalNormedRing B) h) h1
  have hsmul : @SMul.smul ℂ B hC₁.toNormedAlgebra.toSMul =
      @SMul.smul ℂ B hC₂.toNormedAlgebra.toSMul := by
    change @SMul.smul ℂ B hC₁.toNonUnitalCStarAlgebra.toSMul =
      @SMul.smul ℂ B hC₂.toNonUnitalCStarAlgebra.toSMul
    rw [h]
  cases hC₁
  cases hC₂
  dsimp only at hnr h hsmul
  cases hnr
  have hna := normedAlgebra_eq_of_smul_eq _ _ hsmul
  cases hna
  injection h with _ hsr
  cases hsr
  have hcs : ‹CompleteSpace B› = ‹CompleteSpace B› := Subsingleton.elim _ _
  have hcsr : ‹CStarRing B› = ‹CStarRing B› := Subsingleton.elim _ _
  have hsm : ‹StarModule ℂ B› = ‹StarModule ℂ B› := Subsingleton.elim _ _
  cases hcs
  cases hcsr
  cases hsm
  rfl

private lemma class_congr {B : Type u} [PartialOrder B] (Ω : UnitalCStarClass.{u})
    {hC₁ hC₂ : CStarAlgebra B} (hC_eq : hC₁ = hC₂)
    {hSO₁ : @StarOrderedRing B hC₁.toNonUnitalSemiring inferInstance hC₁.toStarRing}
    {hSO₂ : @StarOrderedRing B hC₂.toNonUnitalSemiring inferInstance hC₂.toStarRing}
    (h : @Ω B hC₂ inferInstance hSO₂) :
    @Ω B hC₁ inferInstance hSO₁ := by
  subst hC_eq
  have hSO_eq : hSO₁ = hSO₂ := Subsingleton.elim _ _
  exact hSO_eq ▸ h

private lemma cuntzSubequiv_of_le_smul_self {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℝ} (hc : 0 < c) (hab : a ≤ c • b) :
    CStarAlgebra.CuntzSubequiv a b := by
  let z : ℂ := ((Real.sqrt c : ℝ) : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)
  have hnorm_sq : ‖z‖ ^ 2 = c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
  have hle : a ≤ (‖z‖ ^ 2 : ℝ) • b := hnorm_sq ▸ hab
  exact (CStarAlgebra.CuntzSubequiv.of_le ha hle).trans
    (CStarAlgebra.cuntzEquiv_norm_sq_smul hb hz).subequiv_right

end UnitalHelpers

/-! ### Unital Characterizations of $\mathrm{gTA}\Omega$ and $\mathrm{WTA}\Omega$ -/

section UnitalEquivalences

/-- **Theorem 2.12**: Let $\Omega$ be a class of $C^*$-algebras and let
$A$ be a simple unital $C^*$-algebra. Then $A \in \mathrm{gTA}\Omega$ if and only if for every
$\varepsilon > 0$, finite subset $F \subseteq A$, and nonzero positive element $a \in A_+$, there
exist a closed $C^*$-subalgebra $B \subseteq A$ with $B \in \Omega$ and a positive contraction
$g \in B_+$ ($\|g\| \le 1$) satisfying (1)–(4) with $(1_A - g - \varepsilon)_+ \precsim a$. -/
theorem inGTA_unital_iff_cutDown (Ω : NonUnitalCStarClass.{u}) (A : Type u)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A) :
    InGTA Ω A ↔
      ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a : A), 0 ≤ a → a ≠ 0 →
        ∃ (B : NonUnitalStarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) (g : A),
          @Ω B (@NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ A _ _ _ _ _ B hB) _
            (@instStarOrderedRingNonUnitalStarSubalgebra A _ _ _ B hB) ∧
          g ∈ B ∧ 0 ≤ g ∧ ‖g‖ ≤ 1 ∧
          (∀ x ∈ F, ‖x * g - g * x‖ < ε) ∧
          (∀ x ∈ F, ApproxMemSubalgebra (g * x) ε (B : Set A) ∧
            ApproxMemSubalgebra (x * g) ε (B : Set A)) ∧
          CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (1 - g)) a ∧
          ‖a‖ - ε ≤ ‖g * a * g‖ := by
  constructor
  · intro hGTA ε hε F a ha ha_ne
    obtain ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm, hcomm, hmem, hcut, hnorm⟩ :=
      hGTA.2 ε hε F a (1 : A) ha ha_ne zero_le_one
    have hcut' : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (1 - g)) a := by
      simpa only [one_mul, mul_one] using hcut
    exact ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm, hcomm, hmem, hcut', hnorm⟩
  · intro hcond
    refine ⟨hsimp, fun ε hε F a y ha ha_ne hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · obtain ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm, hcomm, hmem, _, hnorm⟩ :=
        hcond ε hε F a ha ha_ne
      refine ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm, hcomm, hmem, ?_, hnorm⟩
      have hzero : y * y - y * g * y = 0 := by simp [hy0]
      rw [hzero]
      exact (CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg ε 0)
        (CStarAlgebra.cutDown_le_self (a := (0 : A)) le_rfl hε.le)).trans
        (CStarAlgebra.CuntzSubequiv.of_le le_rfl ha)
    · have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_sq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hy_norm_pos
      let ε' : ℝ := min ε (ε / ‖y‖ ^ 2)
      have hε' : 0 < ε' := lt_min hε (div_pos hε hy_sq_pos)
      obtain ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm, hcomm, hmem, hcut, hnorm⟩ :=
        hcond ε' hε' F a ha ha_ne
      have hε'_le_ε : ε' ≤ ε := min_le_left _ _
      have hε'_le_div : ε' ≤ ε / ‖y‖ ^ 2 := min_le_right _ _
      have h1g_nn : 0 ≤ 1 - g := sub_nonneg.mpr (le_one_of_nonneg_of_norm_le_one hg_nn hg_norm)
      refine ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm,
        fun x hx ↦ (hcomm x hx).trans_le hε'_le_ε,
        fun x hx ↦ ⟨(hmem x hx).1.mono hε'_le_ε, (hmem x hx).2.mono hε'_le_ε⟩, ?_,
        (sub_le_sub_left hε'_le_ε ‖a‖).trans hnorm⟩
      have hy_eq : y * y - y * g * y = y * (1 - g) * star y := by
        rw [hy.isSelfAdjoint.star_eq, mul_sub, sub_mul, mul_one]
      have hcut_le : CStarAlgebra.cutDown (ε / ‖y‖ ^ 2) (1 - g) ≤
          CStarAlgebra.cutDown ε' (1 - g) := by
        rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
        refine cfcₙ_mono (hf0 := CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
          (hg0 := CStarAlgebra.cutFun_zero_of_nonneg hε'.le) fun t _ ↦ ?_
        rw [CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
        exact max_le_max_right 0 (by linarith)
      rw [hy_eq]
      have hconj := cutDown_conj_cuntzSubequiv hy0 h1g_nn hε
      exact (hconj.1.trans hconj.2).trans
        ((CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg _ _) hcut_le).trans hcut)

/-- **Theorem 2.13**: Let $\Omega$ be a class of $C^*$-algebras and let
$A$ be a simple unital $C^*$-algebra. Then $A \in \mathrm{gTA}\Omega$ if and only if for every
$\varepsilon > 0$, finite subset $F \subseteq A$, and nonzero positive element $a \in A_+$, there
exist a closed $C^*$-subalgebra $B \subseteq A$ with $B \in \Omega$ and a positive contraction
$g \in B_+$ ($\|g\| \le 1$) satisfying conditions (1)–(4) with $1_A - g \precsim a$. -/
theorem inGTA_unital_iff_one_sub (Ω : NonUnitalCStarClass.{u}) (A : Type u)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A) :
    InGTA Ω A ↔
      ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a : A), 0 ≤ a → a ≠ 0 →
        ∃ (B : NonUnitalStarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) (g : A),
          @Ω B (@NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ A _ _ _ _ _ B hB) _
            (@instStarOrderedRingNonUnitalStarSubalgebra A _ _ _ B hB) ∧
          g ∈ B ∧ 0 ≤ g ∧ ‖g‖ ≤ 1 ∧
          (∀ x ∈ F, ‖x * g - g * x‖ < ε) ∧
          (∀ x ∈ F, ApproxMemSubalgebra (g * x) ε (B : Set A) ∧
            ApproxMemSubalgebra (x * g) ε (B : Set A)) ∧
          CStarAlgebra.CuntzSubequiv (1 - g) a ∧
          ‖a‖ - ε ≤ ‖g * a * g‖ := by
  rw [inGTA_unital_iff_cutDown Ω A hsimp]
  constructor
  · intro hcond ε hε F a ha ha_ne
    let M : ℝ := (∑ x ∈ F, ‖x‖) + 1
    have hsum_nn : 0 ≤ ∑ x ∈ F, ‖x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos hsum_nn zero_lt_one
    have hx_le_M : ∀ x ∈ F, ‖x‖ ≤ M := fun x hx ↦
      (Finset.single_le_sum (fun z _ ↦ norm_nonneg z) hx).trans (le_add_of_nonneg_right zero_le_one)
    let δ : ℝ := min (1 / 2) (ε / (4 * (M + ‖a‖)))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_bound : 4 * (M + ‖a‖) * δ ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity))
    obtain ⟨B, hB, g', hΩ, hg'B, hg'_nn, hg'_norm, hcomm', hmem', hcut', hnorm'⟩ :=
      hcond δ hδ F a ha ha_ne
    let f : ℝ → ℝ := CStarAlgebra.plateauFun (1 - δ)
    have hf_cont : Continuous f := CStarAlgebra.continuous_plateauFun (1 - δ)
    have hf0 : f 0 = 0 := CStarAlgebra.plateauFun_zero (1 - δ)
    let g : A := cfcₙ f g'
    have hg_eq_cfc : g = cfc f g' := cfcₙ_eq_cfc (f := f) (a := g') hf_cont.continuousOn hf0
    have hgB : g ∈ B := cfcₙ_mem f hg'B
    have hg_nn : 0 ≤ g := cfcₙ_nonneg fun t _ ↦ CStarAlgebra.plateauFun_nonneg (1 - δ) t
    have hg_norm : ‖g‖ ≤ 1 := norm_cfcₙ_le (c := 1) fun t _ ↦ by
      dsimp [f]
      rw [abs_of_nonneg (CStarAlgebra.plateauFun_nonneg (1 - δ) t)]
      exact CStarAlgebra.plateauFun_le_one (1 - δ) t
    have hg_sub_norm : ‖g - g'‖ ≤ δ := by
      have hid : g' = cfc (fun t : ℝ ↦ t) g' := (cfc_id' ℝ g' hg'_nn.isSelfAdjoint).symm
      have hdiff : g - g' = cfc (fun t : ℝ ↦ f t - t) g' := by
        rw [hg_eq_cfc]
        nth_rw 2 [hid]
        exact (cfc_sub f (fun t : ℝ ↦ t) g' hf_cont.continuousOn continuousOn_id).symm
      rw [hdiff]
      refine norm_cfc_le hδ.le fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hg'_nn ht
      have ht_q : t ∈ quasispectrum ℝ g' := spectrum_subset_quasispectrum ℝ g' ht
      have ht_norm :=
        NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le g' ht_q
          hg'_nn.isSelfAdjoint
      rw [Real.norm_of_nonneg ht0] at ht_norm
      have ht1 : t ≤ 1 := ht_norm.trans hg'_norm
      have h1δ : 0 < 1 - δ := by linarith
      dsimp [f]
      rw [CStarAlgebra.plateauFun_apply]
      by_cases hle : t ≤ 1 - δ
      · have hdiv0 : 0 ≤ t / (1 - δ) := div_nonneg ht0 h1δ.le
        have hdiv1 : t / (1 - δ) ≤ 1 := (div_le_one h1δ).mpr hle
        rw [max_eq_left hdiv0, min_eq_left hdiv1, abs_of_nonneg]
        · rw [div_sub' h1δ.ne', div_le_iff₀ h1δ]
          nlinarith
        · rw [le_sub_iff_add_le, zero_add]
          exact (le_div_iff₀ h1δ).mpr (by nlinarith)
      · push Not at hle
        have hdiv1 : 1 ≤ t / (1 - δ) := (one_le_div h1δ).mpr hle.le
        rw [max_eq_left (zero_le_one.trans hdiv1), min_eq_right hdiv1,
          abs_of_nonneg (sub_nonneg.mpr ht1)]
        linarith
    have h1g_sub : CStarAlgebra.CuntzSubequiv (1 - g) a := by
      have h1δ : 0 < 1 - δ := by linarith
      have h1_cfc : (1 : A) = cfc (fun _ : ℝ ↦ (1 : ℝ)) g' := (cfc_one ℝ g').symm
      have h1g_eq : 1 - g = (1 / (1 - δ)) • CStarAlgebra.cutDown δ (1 - g') := by
        have h1g'_cfc : 1 - g' = cfc (fun t : ℝ ↦ 1 - t) g' := by
          have hsub := cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) g'
            continuousOn_const continuousOn_id
          rw [← h1_cfc, cfc_id' ℝ g' hg'_nn.isSelfAdjoint] at hsub
          exact hsub.symm
        have hcut_eq : CStarAlgebra.cutDown δ (1 - g') =
            cfc (fun t : ℝ ↦ CStarAlgebra.cutFun δ (1 - t)) g' := by
          rw [CStarAlgebra.cutDown_def,
            cfcₙ_eq_cfc (f := CStarAlgebra.cutFun δ) (a := 1 - g')
              (CStarAlgebra.continuous_cutFun δ).continuousOn
              (CStarAlgebra.cutFun_zero_of_nonneg hδ.le),
            h1g'_cfc]
          exact (cfc_comp (CStarAlgebra.cutFun δ) (fun t : ℝ ↦ 1 - t) g'
            (hg := (CStarAlgebra.continuous_cutFun δ).continuousOn)
            (hf := (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (spectrum ℝ g')))
            (ha := hg'_nn.isSelfAdjoint)).symm
        have hcont_comp : ContinuousOn (fun t : ℝ ↦ CStarAlgebra.cutFun δ (1 - t))
            (spectrum ℝ g') :=
          ((CStarAlgebra.continuous_cutFun δ).comp
            (continuous_const.sub continuous_id)).continuousOn
        rw [hcut_eq, ← cfc_const_mul (1 / (1 - δ)) _ g' hcont_comp,
          hg_eq_cfc, h1_cfc,
          ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) f g' continuousOn_const hf_cont.continuousOn]
        refine cfc_congr fun t ht ↦ ?_
        have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hg'_nn ht
        dsimp [f]
        rw [CStarAlgebra.plateauFun_apply, CStarAlgebra.cutFun_apply]
        by_cases hle : t ≤ 1 - δ
        · have hdiv0 : 0 ≤ t / (1 - δ) := div_nonneg ht0 h1δ.le
          have hdiv1 : t / (1 - δ) ≤ 1 := (div_le_one h1δ).mpr hle
          rw [max_eq_left hdiv0, min_eq_left hdiv1, max_eq_left (by linarith)]
          field_simp
          ring
        · push Not at hle
          have hdiv1 : 1 ≤ t / (1 - δ) := (one_le_div h1δ).mpr hle.le
          rw [max_eq_left (zero_le_one.trans hdiv1), min_eq_right hdiv1, max_eq_right (by linarith)]
          ring
      have h1g_nn : 0 ≤ 1 - g := sub_nonneg.mpr (le_one_of_nonneg_of_norm_le_one hg_nn hg_norm)
      have hcut_nn : 0 ≤ CStarAlgebra.cutDown δ (1 - g') := CStarAlgebra.cutDown_nonneg δ (1 - g')
      have h1g_le : 1 - g ≤ (1 / (1 - δ) + 1) • CStarAlgebra.cutDown δ (1 - g') := by
        rw [h1g_eq, add_smul, one_smul]
        exact le_add_of_nonneg_right hcut_nn
      exact (cuntzSubequiv_of_le_smul_self h1g_nn hcut_nn (by positivity) h1g_le).trans hcut'
    refine ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm, ?_, ?_, h1g_sub, ?_⟩
    · intro x hx
      have hxM := hx_le_M x hx
      have h1 : x * g - g * x =
          x * (g - g') + (x * g' - g' * x) + (g' - g) * x := by noncomm_ring
      calc ‖x * g - g * x‖
          ≤ ‖x * (g - g') + (x * g' - g' * x)‖ + ‖(g' - g) * x‖ := h1 ▸ norm_add_le _ _
        _ ≤ ‖x * (g - g')‖ + ‖x * g' - g' * x‖ + ‖(g' - g) * x‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖x‖ * ‖g - g'‖ + ‖x * g' - g' * x‖ + ‖g' - g‖ * ‖x‖ := by
            gcongr <;> exact norm_mul_le _ _
        _ < M * δ + δ + M * δ := by
            rw [norm_sub_rev g' g]
            have h1' : ‖x‖ * ‖g - g'‖ ≤ M * δ :=
              mul_le_mul hxM hg_sub_norm (norm_nonneg _) hM_pos.le
            have h2' : ‖g - g'‖ * ‖x‖ ≤ M * δ := by
              rw [mul_comm]; exact h1'
            linarith [hcomm' x hx]
        _ ≤ 4 * (M + ‖a‖) * δ := by nlinarith [norm_nonneg a]
        _ ≤ ε := hδ_bound
    · intro x hx
      have hxM := hx_le_M x hx
      refine ⟨?_, ?_⟩
      · obtain ⟨b, hbB, hgb⟩ := (hmem' x hx).1
        refine ⟨b, hbB, ?_⟩
        calc ‖g * x - b‖
            = ‖(g - g') * x + (g' * x - b)‖ := by rw [sub_mul]; abel_nf
          _ ≤ ‖(g - g') * x‖ + ‖g' * x - b‖ := norm_add_le _ _
          _ ≤ ‖g - g'‖ * ‖x‖ + ‖g' * x - b‖ := by gcongr; exact norm_mul_le _ _
          _ < δ * M + δ := by
              have h1' : ‖g - g'‖ * ‖x‖ ≤ δ * M :=
                mul_le_mul hg_sub_norm hxM (norm_nonneg _) hδ.le
              linarith
          _ ≤ 4 * (M + ‖a‖) * δ := by nlinarith [norm_nonneg a]
          _ ≤ ε := hδ_bound
      · obtain ⟨b, hbB, hxb⟩ := (hmem' x hx).2
        refine ⟨b, hbB, ?_⟩
        calc ‖x * g - b‖
            = ‖x * (g - g') + (x * g' - b)‖ := by rw [mul_sub]; abel_nf
          _ ≤ ‖x * (g - g')‖ + ‖x * g' - b‖ := norm_add_le _ _
          _ ≤ ‖x‖ * ‖g - g'‖ + ‖x * g' - b‖ := by gcongr; exact norm_mul_le _ _
          _ < M * δ + δ := by
              have h1' : ‖x‖ * ‖g - g'‖ ≤ M * δ :=
                mul_le_mul hxM hg_sub_norm (norm_nonneg _) hM_pos.le
              linarith
          _ ≤ 4 * (M + ‖a‖) * δ := by nlinarith [norm_nonneg a]
          _ ≤ ε := hδ_bound
    · have hga : ‖g' * a * g' - g * a * g‖ ≤ 2 * ‖a‖ * δ := by
        have hdecomp : g' * a * g' - g * a * g =
            (g' - g) * a * g' + g * a * (g' - g) := by noncomm_ring
        calc ‖g' * a * g' - g * a * g‖
            ≤ ‖(g' - g) * a * g'‖ + ‖g * a * (g' - g)‖ :=
              hdecomp ▸ norm_add_le _ _
          _ ≤ ‖g' - g‖ * ‖a‖ * ‖g'‖ + ‖g‖ * ‖a‖ * ‖g' - g‖ := by
              gcongr
              · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                  (norm_nonneg _))
              · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                  (norm_nonneg _))
          _ ≤ δ * ‖a‖ * 1 + 1 * ‖a‖ * δ := by
              rw [norm_sub_rev g' g]
              gcongr
          _ = 2 * ‖a‖ * δ := by ring
      have htri : ‖g' * a * g'‖ ≤ ‖g * a * g‖ + ‖g' * a * g' - g * a * g‖ := by
        simpa using norm_add_le (g * a * g) (g' * a * g' - g * a * g)
      have htotal : δ + 2 * ‖a‖ * δ ≤ ε := by nlinarith
      linarith
  · intro hcond ε hε F a ha ha_ne
    obtain ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm, hcomm, hmem, hsub1, hnorm⟩ :=
      hcond ε hε F a ha ha_ne
    refine ⟨B, hB, g, hΩ, hgB, hg_nn, hg_norm, hcomm, hmem, ?_, hnorm⟩
    have hcut_nn : 0 ≤ CStarAlgebra.cutDown ε (1 - g) := CStarAlgebra.cutDown_nonneg ε (1 - g)
    have h1g_nn : 0 ≤ 1 - g := sub_nonneg.mpr (le_one_of_nonneg_of_norm_le_one hg_nn hg_norm)
    exact (CStarAlgebra.CuntzSubequiv.of_le hcut_nn
      (CStarAlgebra.cutDown_le_self (a := 1 - g) h1g_nn hε.le)).trans hsub1

/-- **Theorem 2.14**: Let $\Omega$ be a class of unital $C^*$-algebras and
let $A$ be a simple unital $C^*$-algebra. Then $A \in \mathrm{gTA}\Omega$ if and only if
$A \in \mathrm{WTA}\Omega$. -/
theorem inGTA_iff_inWTA (Ω : UnitalCStarClass.{u}) (A : Type u)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    InGTA Ω.toNonUnital A ↔ InWTA Ω A := by
  constructor
  · intro hGTA
    have hsimp := hGTA.1
    rw [inGTA_unital_iff_one_sub Ω.toNonUnital A hsimp] at hGTA
    refine ⟨hsimp, fun ε hε F a ha ha_ne ↦ ?_⟩
    obtain ⟨B, hB, g', ⟨hC, hSO, hnu, hΩ⟩, hg'B, hg'_nn, hg'_norm, hcomm', hmem', hsub1', hnorm'⟩ :=
      hGTA ε hε F a ha ha_ne
    have hmul_compat : ∀ x y : B,
        ((@Mul.mul B hC.toNonUnitalCStarAlgebra.toNonUnitalSemiring.toMul x y : B) : A) =
          (x : A) * (y : A) := by
      intro x y
      have hm : @Mul.mul B hC.toNonUnitalCStarAlgebra.toNonUnitalSemiring.toMul =
          @Mul.mul B
            (NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B).toNonUnitalSemiring.toMul := by
        rw [hnu]
      rw [hm]
      rfl
    have hstar_compat : ∀ x : B,
        ((@Star.star B hC.toStarRing.toStar x : B) : A) = star (x : A) := by
      intro x
      have hst' : hC.toNonUnitalCStarAlgebra.toStar =
          (NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B).toStar := by rw [hnu]
      exact congrArg Subtype.val (congrFun (congrArg (@Star.star B) hst') x)
    let uB : B := @One.one B hC.toNormedRing.toRing.toOne
    let p : A := (uB : A)
    have hpB : p ∈ B := uB.2
    have hp_left : ∀ b ∈ B, p * b = b := fun b hb ↦ by
      have h1 := hmul_compat uB ⟨b, hb⟩
      have h2 : @Mul.mul B hC.toNonUnitalCStarAlgebra.toNonUnitalSemiring.toMul uB ⟨b, hb⟩ =
          ⟨b, hb⟩ := @one_mul B hC.toNormedRing.toRing.toMulOneClass ⟨b, hb⟩
      rw [h2] at h1
      exact h1.symm
    have hp_right : ∀ b ∈ B, b * p = b := fun b hb ↦ by
      have h1 := hmul_compat ⟨b, hb⟩ uB
      have h2 : @Mul.mul B hC.toNonUnitalCStarAlgebra.toNonUnitalSemiring.toMul ⟨b, hb⟩ uB =
          ⟨b, hb⟩ := @mul_one B hC.toNormedRing.toRing.toMulOneClass ⟨b, hb⟩
      rw [h2] at h1
      exact h1.symm
    have hp_proj : IsStarProjection p := by
      refine ⟨hp_left p hpB, ?_⟩
      have hst := hstar_compat uB
      have hst1 : @Star.star B hC.toStarRing.toStar uB = uB :=
        @star_one B hC.toNormedRing.toRing.toMulOneClass hC.toStarRing.toStarMul
      rw [hst1] at hst
      exact hst.symm
    have hC_eq : @cstarAlgebraOfUnitProj A _ B hB p hpB hp_left hp_right = hC :=
      cstarAlgebra_eq_of_toNonUnital_eq _ hC hnu.symm
    have hΩ' : @Ω B (@cstarAlgebraOfUnitProj A _ B hB p hpB hp_left hp_right) _
        (@starOrderedRingOfUnitProj A _ _ _ B hB p hpB hp_left hp_right) :=
      class_congr Ω hC_eq hΩ
    have hg'_le_p : g' ≤ p := by
      have hn : @Norm.norm B hC.toNorm (⟨g', hg'B⟩ : B) = ‖g'‖ := by
        have hn' : hC.toNonUnitalCStarAlgebra.toNorm =
            (NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B).toNorm := by rw [hnu]
        exact congrFun (congrArg (@Norm.norm B) hn') (⟨g', hg'B⟩ : B)
      have h0_eq : @Zero.zero B hC.toNonUnitalSemiring.toZero = (⟨0, B.zero_mem⟩ : B) := by
        have hz' : hC.toNonUnitalCStarAlgebra.toZero =
            (NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B).toZero := by rw [hnu]
        exact congrArg (@Zero.zero B) hz'
      have hnnB :
          @LE.le B inferInstance (@Zero.zero B hC.toNonUnitalSemiring.toZero) ⟨g', hg'B⟩ := by
        rw [h0_eq]
        exact hg'_nn
      exact @le_one_of_nonneg_of_norm_le_one B hC inferInstance hSO ⟨g', hg'B⟩ hnnB
        (hn.le.trans hg'_norm)
    let g : A := p - g'
    have hgB : g ∈ B := B.sub_mem hpB hg'B
    have hg_nn : 0 ≤ g := sub_nonneg.mpr hg'_le_p
    have hg_le_one : g ≤ 1 :=
      (sub_le_self p hg'_nn).trans
        (le_one_of_nonneg_of_norm_le_one hp_proj.nonneg (hp_proj.norm_le p))
    have hpg_eq : p - g = g' := sub_sub_cancel p g'
    refine ⟨p, g, B, hB, hpB, hp_left, hp_right, hp_proj, hg_nn, hg_le_one, hgB, hΩ',
      ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hpg_eq]
      exact hmem' x hx
    · intro x hx
      rw [hpg_eq, norm_sub_rev]
      exact hcomm' x hx
    · rw [hpg_eq]
      exact hsub1'
    · rw [hpg_eq]
      exact hnorm'
  · intro hWTA
    have hsimp := hWTA.1
    rw [inGTA_unital_iff_one_sub Ω.toNonUnital A hsimp]
    intro ε hε F a ha ha_ne
    obtain ⟨p, g, B, hB, hpB, hp_left, hp_right, hp_proj, hg_nn, hg_le_one, hgB, hΩ,
      hmem, hcomm, hsub1, hnorm⟩ := hWTA.2 ε hε F a ha ha_ne
    let g' : A := p - g
    have hg'B : g' ∈ B := B.sub_mem hpB hgB
    have hg_le_p : g ≤ p := by
      have hconj := hp_proj.isSelfAdjoint.conjugate_le_conjugate hg_le_one
      have hpgp : p * g * p = g := by
        rw [hp_left g hgB, hp_right g hgB]
      have hp1p : p * 1 * p = p := by
        rw [mul_one, hp_proj.isIdempotentElem.eq]
      rwa [hpgp, hp1p] at hconj
    have hg'_nn : 0 ≤ g' := sub_nonneg.mpr hg_le_p
    have hg'_le_one : g' ≤ 1 :=
      (sub_le_self p hg_nn).trans
        (le_one_of_nonneg_of_norm_le_one hp_proj.nonneg (hp_proj.norm_le p))
    have hg'_norm : ‖g'‖ ≤ 1 :=
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg hg'_le_one hg'_nn).trans (norm_one_le_one A)
    refine ⟨B, hB, g', ⟨@cstarAlgebraOfUnitProj A _ B hB p hpB hp_left hp_right,
      @starOrderedRingOfUnitProj A _ _ _ B hB p hpB hp_left hp_right, rfl, hΩ⟩,
      hg'B, hg'_nn, hg'_norm, ?_, hmem, hsub1, hnorm⟩
    intro x hx
    rw [norm_sub_rev]
    exact hcomm x hx

end UnitalEquivalences

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Any simple unital $C^*$-algebra $A$ belonging to $\Omega$ belongs to $\mathrm{WTA}\Omega$. -/
theorem inWTA_self (Ω : UnitalCStarClass.{u}) (A : Type u)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A)
    (hΩ : @Ω (⊤ : NonUnitalStarSubalgebra ℂ A)
      (@cstarAlgebraOfUnitProj A _ ⊤ isClosed_univ (1 : A) trivial
        (fun _ _ ↦ one_mul _) (fun _ _ ↦ mul_one _))
      _
      (@starOrderedRingOfUnitProj A _ _ _ ⊤ isClosed_univ (1 : A) trivial
        (fun _ _ ↦ one_mul _) (fun _ _ ↦ mul_one _))) :
    InWTA Ω A := by
  refine ⟨hsimp, fun ε hε F a ha _ ↦ ?_⟩
  refine ⟨(1 : A), (0 : A), (⊤ : NonUnitalStarSubalgebra ℂ A), isClosed_univ, trivial,
    fun _ _ ↦ one_mul _, fun _ _ ↦ mul_one _, ⟨mul_one (1 : A), star_one A⟩,
    le_rfl, zero_le_one, trivial, hΩ, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [sub_zero, one_mul, mul_one]
    exact ⟨ApproxMemSubalgebra.of_mem trivial hε, ApproxMemSubalgebra.of_mem trivial hε⟩
  · intro x _
    rw [sub_zero, one_mul, mul_one, sub_self, norm_zero]
    exact hε
  · rw [sub_zero, sub_self]
    exact CStarAlgebra.CuntzSubequiv.of_le le_rfl ha
  · rw [sub_zero, one_mul, mul_one]
    linarith

/-- Any simple unital $C^*$-algebra $A$ whose top subalgebra lies in $\Omega$ belongs to
$\mathrm{gTA}\Omega$. -/
theorem inGTA_unital_self (Ω : NonUnitalCStarClass.{u}) (A : Type u)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hsimp : CStarAlgebra.IsSimpleCStarAlgebra A)
    (hΩ : @Ω (⊤ : NonUnitalStarSubalgebra ℂ A)
      (@NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ A _ _ _ _ _ ⊤ isClosed_univ) _
      (@instStarOrderedRingNonUnitalStarSubalgebra A _ _ _ ⊤ isClosed_univ)) :
    InGTA Ω A := by
  rw [inGTA_unital_iff_one_sub Ω A hsimp]
  intro ε hε F a ha _
  refine ⟨⊤, isClosed_univ, 1, hΩ, trivial, zero_le_one, norm_one_le_one A, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [mul_one, one_mul, sub_self, norm_zero]
    exact hε
  · intro x _
    rw [one_mul, mul_one]
    exact ⟨ApproxMemSubalgebra.of_mem trivial hε, ApproxMemSubalgebra.of_mem trivial hε⟩
  · rw [sub_self]
    exact CStarAlgebra.CuntzSubequiv.of_le le_rfl ha
  · rw [one_mul, mul_one]
    linarith

/-- The complex numbers $\mathbb{C}$ form a simple unital $C^*$-algebra. -/
theorem isSimpleCStarAlgebra_complex : CStarAlgebra.IsSimpleCStarAlgebra ℂ := by
  refine ⟨inferInstance, fun I _ ↦ ?_⟩
  by_cases hbot : ∀ z ∈ I, z = 0
  · left
    ext z
    simp only [TwoSidedIdeal.mem_bot]
    exact ⟨hbot z, fun h ↦ h ▸ I.zero_mem⟩
  · right
    push Not at hbot
    obtain ⟨z, hzI, hz0⟩ := hbot
    have h1I : (1 : ℂ) ∈ I := by
      have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
      exact h1 ▸ TwoSidedIdeal.mul_mem_left I z⁻¹ z hzI
    ext w
    simp only [TwoSidedIdeal.mem_top, iff_true]
    have hw : w * 1 = w := mul_one w
    exact hw ▸ TwoSidedIdeal.mul_mem_left I w 1 h1I

/-- $\mathbb{C}$ satisfies property $\mathrm{SP}$. -/
theorem hasPropertySP_complex : HasPropertySP ℂ := by
  intro B _ hB_ne
  have hex : ∃ z ∈ B, z ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hB_ne
    rw [← le_bot_iff]
    intro z hz
    rw [hall z hz]
    exact (⊥ : NonUnitalStarSubalgebra ℂ ℂ).zero_mem
  obtain ⟨z, hzB, hz0⟩ := hex
  have h1B : (1 : ℂ) ∈ B := by
    have h1 : (z⁻¹ : ℂ) • z = 1 := (smul_eq_mul z⁻¹ z).trans (inv_mul_cancel₀ hz0)
    exact h1 ▸ B.smul_mem z⁻¹ hzB
  exact ⟨(1 : ℂ), h1B, ⟨mul_one (1 : ℂ), star_one ℂ⟩, one_ne_zero⟩

/-- $\mathbb{C}$ belongs to $\mathrm{WTA}\Omega$ whenever $\Omega$ contains the unital
$1$-dimensional subalgebra $\top \subseteq \mathbb{C}$. -/
theorem inWTA_complex (Ω : UnitalCStarClass.{0})
    (hΩ : @Ω (⊤ : NonUnitalStarSubalgebra ℂ ℂ)
      (@cstarAlgebraOfUnitProj ℂ _ ⊤ isClosed_univ (1 : ℂ) trivial
        (fun _ _ ↦ one_mul _) (fun _ _ ↦ mul_one _))
      _
      (@starOrderedRingOfUnitProj ℂ _ _ _ ⊤ isClosed_univ (1 : ℂ) trivial
        (fun _ _ ↦ one_mul _) (fun _ _ ↦ mul_one _))) :
    InWTA Ω ℂ :=
  inWTA_self Ω ℂ isSimpleCStarAlgebra_complex hΩ

/-- $\mathbb{C}$ belongs to $\mathrm{gTA}\Omega$ whenever $\Omega$ contains the subalgebra
$\top \subseteq \mathbb{C}$. -/
theorem inGTA_complex (Ω : NonUnitalCStarClass.{0})
    (hΩ : @Ω (⊤ : NonUnitalStarSubalgebra ℂ ℂ)
      (@NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ ℂ _ _ _ _ _ ⊤ isClosed_univ) _
      (@instStarOrderedRingNonUnitalStarSubalgebra ℂ _ _ _ ⊤ isClosed_univ)) :
    InGTA Ω ℂ :=
  inGTA_unital_self Ω ℂ isSimpleCStarAlgebra_complex hΩ

end NonVacuity

end Papers.arxiv_2310_12548
