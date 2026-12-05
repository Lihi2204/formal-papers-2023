module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymur Bavula, "The minimal primes of
   localizations of rings", arXiv:2312.17299 (arXiv:2312.17299v1),
   https://arxiv.org/abs/2312.17299v1, DOI: https://doi.org/10.1016/j.jpaa.2024.107776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.RingTheory.OreLocalization.UniversalLocalization
public import Papers.arxiv_2312_17299.PrimeRich
public import Mathlib.Algebra.Ring.Aut

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Two-Sided Ore Reduction and Regular Normal Element Automorphisms (`arXiv:2312.17299v1`)

This module formalizes the foundational two-sided Ore reduction and the regular normal element
automorphism and minimal-prime localization theory from Section 1 (`main.tex:1530-1547`) and
Section 4 (`main.tex:2530-2618`) of V. V. Bavula, *The minimal primes of localizations of rings*
(`arXiv:2312.17299v1`):

1. **Theorem  (`main.tex:1530-1537`) & Definition 4.1
   (`main.tex:2551-2557`)**: left, right, and two-sided localizable sets
   (`IsLeftLocalizableSet`, `IsRightLocalizableSet`, `IsTwoSidedLocalizableSet`), localizability
   of left denominator sets and two-sided Ore sets, and Bavula's Two-Sided Ore Localization
   Theorem in `namespace Papers.arxiv_2312_17299`.
2. **Regular normal element conjugation automorphisms**: for $s \in A^0$ normal, the ring
   automorphism $\omega_s : A \simeq+* A$ characterized by $\omega_s(r) s = s r$, preservation of
   $\mathfrak{n}_A$, permutation action on $\min(A)$, and existence of $n \ge 1$ fixing every
   minimal prime when $|\min(A)| < \infty$.
3. **Disjointness and semiprime minimal-prime localization**: every regular normal element avoids
   all minimal primes when $|\min(A)| < \infty$, yielding regularity modulo $\mathfrak{n}_A$,
   two-sidedness, saturation, and primality of $\bar{S}^{-1}\bar{\mathfrak{p}}$, prime-radical
   containment, and the semiprime minimal-prime bijection (Steps (i)–(xiii) of ).

## Main declarations

* `IsLeftLocalizableSet`, `IsRightLocalizableSet`, `IsTwoSidedLocalizableSet`,
  `IsLeftDenominatorSet.isLeftLocalizableSet`, `IsTwoSidedOreSet.isTwoSidedLocalizableSet`:
  Definition 4.1 (`main.tex:2551-2557`).
* `bavula_twoSidedOre_assIdeal_ne_top`, `bavula_twoSidedOre_quotient_withAss_bot`,
  `bavula_twoSidedOre_theorem`: .
* `normalConjAut`, `minimalPrimesPermHom`, `exists_pow_normalConjAut_map_minimalPrimes_eq`:
  conjugation automorphisms $\omega_s$ and finite permutation action on $\min(A)$.
* `notMem_of_mem_minimalPrimes_bot_of_isNormalElement`,
  `disjoint_of_mem_minimalPrimes_bot_of_regularNormal`: disjointness $\bar{\mathfrak{p}} \cap
  \bar{S} = \emptyset$.
* `map_quotient_primeRadical_isRegularSubmonoid`,
  `map_quotient_primeRadical_isTwoSidedDenominatorSet`,
  `mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot`,
  `saturateTwoSidedIdeal_eq_self_of_mem_minimalPrimes_bot`,
  `mapTwoSidedIdeal_isPrime_of_mem_minimalPrimes_bot`,
  `mapLeftIdeal_primeRadical_bot_isTwoSided`, `mapTwoSidedIdeal_primeRadical_bot_eq_sInf`,
  `primeRadical_bot_le_mapTwoSidedIdeal_primeRadical_bot`,
  `minimalPrimesBotEquivOfRegularNormalSemiprime`.
-/

public section

namespace Papers.arxiv_2312_17299

open scoped nonZeroDivisors
open OreLocalization

/-! ### 1. Bavula's Two-Sided Ore Localization Theorem & Def. 4.1 -/

section BavulaTwoSidedOre

variable {R : Type*} [Ring R]

/-- Definition 4.1 (`main.tex:2551-2553`): a multiplicative subset $S$ of a ring $R$ is a
*left localizable set* if $R\langle S^{-1}\rangle \neq \{0\}$ and every element of
$R\langle S^{-1}\rangle$ is a left fraction $\bar{s}^{-1} \bar{r}$ for some $s \in S$ and
$r \in R$. -/
def IsLeftLocalizableSet (S : Submonoid R) : Prop :=
  IsMultiplicativeSet S ∧ Ring.IsLocalizable S ∧
    ∀ x : Ring.UniversalLocalization R (S : Set R),
      ∃ (s : S) (r : R),
        x = Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
          Ring.UniversalLocalization.mkHom R (S : Set R) r

theorem isLeftLocalizableSet_def (S : Submonoid R) :
    IsLeftLocalizableSet S =
      (IsMultiplicativeSet S ∧ Ring.IsLocalizable S ∧
        ∀ x : Ring.UniversalLocalization R (S : Set R),
          ∃ (s : S) (r : R),
            x = Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
              Ring.UniversalLocalization.mkHom R (S : Set R) r) := by
  unfold IsLeftLocalizableSet; rfl

@[simp]
theorem isLeftLocalizableSet_iff {S : Submonoid R} :
    IsLeftLocalizableSet S ↔
      IsMultiplicativeSet S ∧ Ring.IsLocalizable S ∧
        ∀ x : Ring.UniversalLocalization R (S : Set R),
          ∃ (s : S) (r : R),
            x = Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
              Ring.UniversalLocalization.mkHom R (S : Set R) r :=
  Iff.rfl

/-- Definition 4.1 (`main.tex:2553-2555`): a multiplicative subset $S$ of a ring $R$ is a
*right localizable set* if $R\langle S^{-1}\rangle \neq \{0\}$ and every element of
$R\langle S^{-1}\rangle$ is a right fraction $\bar{r} \bar{s}^{-1}$ for some $r \in R$ and
$s \in S$. -/
def IsRightLocalizableSet (S : Submonoid R) : Prop :=
  IsMultiplicativeSet S ∧ Ring.IsLocalizable S ∧
    ∀ x : Ring.UniversalLocalization R (S : Set R),
      ∃ (r : R) (s : S),
        x = Ring.UniversalLocalization.mkHom R (S : Set R) r *
          Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩

theorem isRightLocalizableSet_def (S : Submonoid R) :
    IsRightLocalizableSet S =
      (IsMultiplicativeSet S ∧ Ring.IsLocalizable S ∧
        ∀ x : Ring.UniversalLocalization R (S : Set R),
          ∃ (r : R) (s : S),
            x = Ring.UniversalLocalization.mkHom R (S : Set R) r *
              Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩) := by
  unfold IsRightLocalizableSet; rfl

@[simp]
theorem isRightLocalizableSet_iff {S : Submonoid R} :
    IsRightLocalizableSet S ↔
      IsMultiplicativeSet S ∧ Ring.IsLocalizable S ∧
        ∀ x : Ring.UniversalLocalization R (S : Set R),
          ∃ (r : R) (s : S),
            x = Ring.UniversalLocalization.mkHom R (S : Set R) r *
              Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ :=
  Iff.rfl

/-- Definition 4.1 (`main.tex:2555`): a multiplicative subset $S$ of a ring $R$ is a
*(two-sided) localizable set* if it is both left localizable and right localizable. -/
def IsTwoSidedLocalizableSet (S : Submonoid R) : Prop :=
  IsLeftLocalizableSet S ∧ IsRightLocalizableSet S

theorem isTwoSidedLocalizableSet_def (S : Submonoid R) :
    IsTwoSidedLocalizableSet S = (IsLeftLocalizableSet S ∧ IsRightLocalizableSet S) := by
  unfold IsTwoSidedLocalizableSet; rfl

@[simp]
theorem isTwoSidedLocalizableSet_iff {S : Submonoid R} :
    IsTwoSidedLocalizableSet S ↔ IsLeftLocalizableSet S ∧ IsRightLocalizableSet S :=
  Iff.rfl

/-- Every left denominator set $S \in \mathrm{Den}_l(R)$ is a left localizable set
(`main.tex:2557`). -/
theorem IsLeftDenominatorSet.isLeftLocalizableSet {S : Submonoid R} (hS : IsLeftDenominatorSet S) :
    IsLeftLocalizableSet S := by
  refine ⟨hS.isMultiplicativeSet, hS.isLocalizable, fun x ↦ ?_⟩
  let _ : OreSet S := hS.oreSet
  let e := hS.universalLocalizationEquiv
  obtain ⟨r, s, hq⟩ : ∃ (r : R) (s : S), e x = r /ₒ s :=
    OreLocalization.ind (fun r s ↦ ⟨r, s, rfl⟩) (e x)
  have h1 : ((1 : R) /ₒ s) * (s.1 /ₒ (1 : S)) = 1 := by
    rw [OreLocalization.oreDiv_mul_char 1 s.1 s 1 1 1 (by simp)]
    simp
  have h2 := congrArg e (Ring.UniversalLocalization.mul_inv R (S : Set R) ⟨s.1, s.2⟩)
  rw [map_mul, map_one, hS.universalLocalizationEquiv_mkHom] at h2
  have hinv : e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩) = (1 : R) /ₒ s := by
    calc e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩)
        = 1 * e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩) := (one_mul _).symm
      _ = (((1 : R) /ₒ s) * (s.1 /ₒ (1 : S))) *
            e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩) := by rw [h1]
      _ = ((1 : R) /ₒ s) *
            (OreLocalization.numeratorRingHom s.1 *
              e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩)) := mul_assoc _ _ _
      _ = (1 : R) /ₒ s := by rw [h2, mul_one]
  refine ⟨s, r, e.injective ?_⟩
  rw [hq, map_mul, hinv, hS.universalLocalizationEquiv_mkHom]
  change r /ₒ s = ((1 : R) /ₒ s) * (r /ₒ (1 : S))
  rw [OreLocalization.oreDiv_mul_char 1 r s 1 1 1 (by simp)]
  simp

/-- Every two-sided Ore set $S \in \mathrm{Ore}(R)$ is a two-sided localizable set
(`main.tex:1535`, `2555`, `2560`). -/
theorem IsTwoSidedOreSet.isTwoSidedLocalizableSet {S : Submonoid R} (hS : IsTwoSidedOreSet S) :
    IsTwoSidedLocalizableSet S := by
  have hmult : IsMultiplicativeSet S := (isTwoSidedOreSet_iff.mp hS).1.isMultiplicativeSet
  have hloc : Ring.IsLocalizable S := hS.isLocalizable
  have hleft_frac : ∀ x : Ring.UniversalLocalization R (S : Set R),
      ∃ (s : S) (r : R),
        x = Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
          Ring.UniversalLocalization.mkHom R (S : Set R) r := by
    intro x
    let I := twoSidedAssocIdeal hS
    let π := TwoSidedIdeal.Quotient.mkRingHom I
    let Sbar := S.map π
    let hden := hS.map_quotient_isDenominatorSet.1
    let _ : OreSet Sbar := hden.oreSet
    let e := hS.universalLocalizationEquiv
    obtain ⟨rbar, sbar, hq⟩ : ∃ (rbar : R ⧸ I) (sbar : Sbar), e x = rbar /ₒ sbar :=
      OreLocalization.ind (fun rbar sbar ↦ ⟨rbar, sbar, rfl⟩) (e x)
    obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I rbar
    obtain ⟨s0, hs0, hsbar⟩ := sbar.2
    simp only [π, TwoSidedIdeal.Quotient.coe_mkRingHom] at hsbar
    let s : S := ⟨s0, hs0⟩
    have h1 : ((1 : R ⧸ I) /ₒ sbar) * (sbar.1 /ₒ (1 : Sbar)) = 1 := by
      rw [OreLocalization.oreDiv_mul_char 1 sbar.1 sbar 1 1 1 (by simp)]
      simp
    have h2 := congrArg e (Ring.UniversalLocalization.mul_inv R (S : Set R) ⟨s.1, s.2⟩)
    rw [map_mul, map_one, hS.universalLocalizationEquiv_mkHom] at h2
    have hnum_s :
        OreLocalization.numeratorRingHom (TwoSidedIdeal.Quotient.mk I s.1) =
          (sbar.1 /ₒ (1 : Sbar)) :=
      congrArg (· /ₒ (1 : Sbar)) hsbar
    rw [hnum_s] at h2
    have hinv : e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩) =
        ((1 : R ⧸ I) /ₒ sbar) := by
      calc e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩)
          = 1 * e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩) := (one_mul _).symm
        _ = (((1 : R ⧸ I) /ₒ sbar) * (sbar.1 /ₒ (1 : Sbar))) *
              e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩) := by rw [h1]
        _ = ((1 : R ⧸ I) /ₒ sbar) *
              ((sbar.1 /ₒ (1 : Sbar)) *
                e (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩)) := mul_assoc _ _ _
        _ = ((1 : R ⧸ I) /ₒ sbar) := by rw [h2, mul_one]
    refine ⟨s, r, e.injective ?_⟩
    rw [hq, map_mul, hinv, hS.universalLocalizationEquiv_mkHom]
    change TwoSidedIdeal.Quotient.mk I r /ₒ sbar =
      ((1 : R ⧸ I) /ₒ sbar) * (TwoSidedIdeal.Quotient.mk I r /ₒ (1 : Sbar))
    rw [OreLocalization.oreDiv_mul_char 1 (TwoSidedIdeal.Quotient.mk I r) sbar 1 1 1 (by simp)]
    simp
  refine ⟨⟨hmult, hloc, hleft_frac⟩, ⟨hmult, hloc, fun x ↦ ?_⟩⟩
  obtain ⟨s, r, hx⟩ := hleft_frac x
  obtain ⟨r', s', hr_ore⟩ :=
    (OreLocalization.satisfiesRightOre_iff.mp (isTwoSidedOreSet_iff.mp hS).2.satisfiesRightOre) r s
  refine ⟨r', s', ?_⟩
  rw [hx]
  calc Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
        Ring.UniversalLocalization.mkHom R (S : Set R) r
      = Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
          (Ring.UniversalLocalization.mkHom R (S : Set R) r * 1) := by rw [mul_one]
    _ = Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
          (Ring.UniversalLocalization.mkHom R (S : Set R) r *
            (Ring.UniversalLocalization.mkHom R (S : Set R) s'.1 *
              Ring.UniversalLocalization.inv R (S : Set R) ⟨s'.1, s'.2⟩)) := by
        rw [Ring.UniversalLocalization.mul_inv R (S : Set R) ⟨s'.1, s'.2⟩]
    _ = Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
          ((Ring.UniversalLocalization.mkHom R (S : Set R) r *
            Ring.UniversalLocalization.mkHom R (S : Set R) s'.1) *
            Ring.UniversalLocalization.inv R (S : Set R) ⟨s'.1, s'.2⟩) := by rw [mul_assoc]
    _ = Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
          ((Ring.UniversalLocalization.mkHom R (S : Set R) s.1 *
            Ring.UniversalLocalization.mkHom R (S : Set R) r') *
            Ring.UniversalLocalization.inv R (S : Set R) ⟨s'.1, s'.2⟩) := by
        rw [← map_mul, hr_ore, map_mul]
    _ = (Ring.UniversalLocalization.inv R (S : Set R) ⟨s.1, s.2⟩ *
          Ring.UniversalLocalization.mkHom R (S : Set R) s.1) *
          (Ring.UniversalLocalization.mkHom R (S : Set R) r' *
            Ring.UniversalLocalization.inv R (S : Set R) ⟨s'.1, s'.2⟩) := by
        simp only [mul_assoc]
    _ = 1 * (Ring.UniversalLocalization.mkHom R (S : Set R) r' *
          Ring.UniversalLocalization.inv R (S : Set R) ⟨s'.1, s'.2⟩) := by
        rw [Ring.UniversalLocalization.inv_mul R (S : Set R) ⟨s.1, s.2⟩]
    _ = Ring.UniversalLocalization.mkHom R (S : Set R) r' *
          Ring.UniversalLocalization.inv R (S : Set R) ⟨s'.1, s'.2⟩ := one_mul _

/-- For any two-sided Ore set $S \subseteq R$,
$\mathfrak{a} = \{r \in R \mid \exists s, t \in S,\; s r t = 0\}$ is a proper two-sided ideal of
$R$ ((1), `main.tex:1533`). -/
theorem bavula_twoSidedOre_assIdeal_ne_top {S : Submonoid R} (hS : IsTwoSidedOreSet S) :
    twoSidedAssocIdeal hS ≠ ⊤ :=
  twoSidedAssocIdeal_ne_top hS

/-- For any two-sided Ore set $S \subseteq R$, the image $\bar{S} = \pi(S)$ in
$\bar{R} = R / \mathfrak{a}$ satisfies $\bar{S} \in \mathrm{Den}_l(\bar{R}, 0)$
((2)). -/
theorem bavula_twoSidedOre_quotient_withAss_bot {S : Submonoid R} (hS : IsTwoSidedOreSet S) :
    IsLeftDenominatorSetWithAss
      (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS))) ⊥ := by
  have hden := hS.map_quotient_isDenominatorSet.1
  exact isLeftDenominatorSetWithAss_iff.mpr
    ⟨hden,
      hden.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mpr hS.map_quotient_isRegularSubmonoid⟩

/-- Bavula's Two-Sided Ore Localization Theorem (, `main.tex:1530-1537`):
for any two-sided Ore set $S \subseteq R$, $\mathfrak{a} = \mathrm{twoSidedAssocIdeal}(S) \neq R$,
$\bar{S} = \pi(S) \in \mathrm{Den}(\bar{R}, 0)$, $\mathrm{ass}_R(S) = \mathfrak{a}$, $S$ is a
two-sided localizable set (`IsTwoSidedLocalizableSet S`), and
$R\langle S^{-1}\rangle \simeq+* \bar{S}^{-1}\bar{R}$ as $R$-rings via
`hS.universalLocalizationEquiv`. -/
theorem bavula_twoSidedOre_theorem {S : Submonoid R} (hS : IsTwoSidedOreSet S) :
    twoSidedAssocIdeal hS ≠ ⊤ ∧
      IsDenominatorSet
        (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS))) ∧
      IsLeftDenominatorSetWithAss
        (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS))) ⊥ ∧
      Ring.UniversalLocalization.assIdeal R (S : Set R) = twoSidedAssocIdeal hS ∧
      Ring.IsLocalizable S ∧
      IsTwoSidedLocalizableSet S ∧
      ∀ r : R,
        hS.universalLocalizationEquiv (Ring.UniversalLocalization.mkHom R (S : Set R) r) =
          @OreLocalization.numeratorRingHom (R ⧸ twoSidedAssocIdeal hS) _
            (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS)))
            hS.map_quotient_isDenominatorSet.1.oreSet
            (TwoSidedIdeal.Quotient.mk (twoSidedAssocIdeal hS) r) :=
  ⟨twoSidedAssocIdeal_ne_top hS, hS.map_quotient_isDenominatorSet,
    bavula_twoSidedOre_quotient_withAss_bot hS, hS.assIdeal_eq_twoSidedAssocIdeal, hS.isLocalizable,
    IsTwoSidedOreSet.isTwoSidedLocalizableSet hS, hS.universalLocalizationEquiv_mkHom⟩

end BavulaTwoSidedOre

/-! ### 2. Normal Element Helpers and Conjugation Automorphisms -/

section NormalHelpers

/-- Powers of a normal element in a monoid are normal elements. -/
theorem isNormalElement_pow {M : Type*} [Monoid M] {s : M} (hs : Ring.IsNormalElement s) :
    ∀ n : ℕ, Ring.IsNormalElement (s ^ n)
  | 0 => by rw [pow_zero]; exact Ring.IsNormalElement.one
  | n + 1 => by rw [pow_succ]; exact (isNormalElement_pow hs n).mul hs

/-- Surjective multiplicative maps preserve normal elements. -/
theorem isNormalElement_map_of_surjective {M N F : Type*} [Mul M] [Mul N] [FunLike F M N]
    [MulHomClass F M N] (f : F) (hf : Function.Surjective f) {s : M}
    (hs : Ring.IsNormalElement s) : Ring.IsNormalElement (f s) := by
  rw [Ring.isNormalElement_iff] at hs ⊢
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hf y; obtain ⟨b, hb⟩ := hs.1 a
    exact ⟨f b, by rw [← map_mul, hb, map_mul]⟩
  · obtain ⟨a, rfl⟩ := hf y; obtain ⟨c, hc⟩ := hs.2 a
    exact ⟨f c, by rw [← map_mul, hc, map_mul]⟩

/-- Left cancellation modulo a prime two-sided ideal for a normal element outside `P`. -/
theorem mem_of_isNormalElement_of_mul_mem_left {R : Type*} [Ring R] {P : TwoSidedIdeal R}
    {s r : R} (hP : P.IsPrime) (hs : Ring.IsNormalElement s) (hsP : s ∉ P) (h : s * r ∈ P) :
    r ∈ P :=
  (TwoSidedIdeal.mem_or_mem_of_isNormalElement_of_mul_mem hs hP h).resolve_left hsP

/-- Right cancellation modulo a prime two-sided ideal for a normal element outside `P`. -/
theorem mem_of_isNormalElement_of_mul_mem_right {R : Type*} [Ring R] {P : TwoSidedIdeal R}
    {s r : R} (hP : P.IsPrime) (hs : Ring.IsNormalElement s) (hsP : s ∉ P) (h : r * s ∈ P) :
    r ∈ P := by
  refine (hP.mem_or_mem_of_forall_mul_mul_mem fun x ↦ ?_).resolve_right hsP
  obtain ⟨c, hc⟩ := (Ring.isNormalElement_iff.mp hs).2 x
  rw [mul_assoc r x s, hc, ← mul_assoc]
  exact P.mul_mem_right (r * s) c h

end NormalHelpers

section NormalConjAut

variable {A : Type*} [Ring A]

private lemma cancel_right_reg {s x y : A} (hs : s ∈ A⁰) (h : x * s = y * s) : x = y :=
  sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).2 (x - y) (by rw [sub_mul, h, sub_self]))

private lemma cancel_left_reg {s x y : A} (hs : s ∈ A⁰) (h : s * x = s * y) : x = y :=
  sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 (x - y) (by rw [mul_sub, h, sub_self]))

/-- The conjugation ring automorphism $\omega_s : A \simeq+* A$ associated to a regular normal
element $s \in A^0$, characterized by $\omega_s(r) s = s r$ (`main.tex:2570`). -/
noncomputable def normalConjAut (s : A) (hs_reg : s ∈ A⁰) (hs_norm : Ring.IsNormalElement s) :
    RingAut A :=
  let f : A → A := fun r ↦ ((Ring.isNormalElement_iff.mp hs_norm).1 r).choose
  let g : A → A := fun b ↦ ((Ring.isNormalElement_iff.mp hs_norm).2 b).choose
  have hf : ∀ r : A, s * r = f r * s := fun r ↦
    ((Ring.isNormalElement_iff.mp hs_norm).1 r).choose_spec
  have hg : ∀ b : A, b * s = s * g b := fun b ↦
    ((Ring.isNormalElement_iff.mp hs_norm).2 b).choose_spec
  { toFun := f
    invFun := g
    left_inv := fun r ↦ cancel_left_reg hs_reg ((hg (f r)).symm.trans (hf r).symm)
    right_inv := fun b ↦ cancel_right_reg hs_reg ((hf (g b)).symm.trans (hg b).symm)
    map_mul' := fun x y ↦ cancel_right_reg hs_reg <| by
      rw [← hf (x * y), ← mul_assoc, hf x, mul_assoc, hf y, ← mul_assoc]
    map_add' := fun x y ↦ cancel_right_reg hs_reg <| by
      rw [← hf (x + y), mul_add, hf x, hf y, add_mul] }

/-- Defining relation $\omega_s(r) s = s r$ for `normalConjAut`. -/
@[simp, grind =]
theorem normalConjAut_apply_mul_self (s : A) (hs_reg : s ∈ A⁰) (hs_norm : Ring.IsNormalElement s)
    (r : A) : normalConjAut s hs_reg hs_norm r * s = s * r :=
  ((Ring.isNormalElement_iff.mp hs_norm).1 r).choose_spec.symm

/-- Inverse relation $s \omega_s^{-1}(r) = r s$ for `normalConjAut`. -/
@[simp, grind =]
theorem self_mul_normalConjAut_symm_apply (s : A) (hs_reg : s ∈ A⁰)
    (hs_norm : Ring.IsNormalElement s) (r : A) :
    s * (normalConjAut s hs_reg hs_norm).symm r = r * s :=
  ((Ring.isNormalElement_iff.mp hs_norm).2 r).choose_spec.symm

/-- Characterization of `normalConjAut s hs_reg hs_norm r = b` via $s r = b s$. -/
theorem normalConjAut_apply_eq_iff (s : A) (hs_reg : s ∈ A⁰) (hs_norm : Ring.IsNormalElement s)
    {r b : A} : normalConjAut s hs_reg hs_norm r = b ↔ s * r = b * s :=
  ⟨fun h ↦ by rw [← h, normalConjAut_apply_mul_self],
    fun h ↦ cancel_right_reg hs_reg (by rw [normalConjAut_apply_mul_self, h])⟩

/-- `normalConjAut` at $1$ is the identity automorphism. -/
theorem normalConjAut_one (h1_reg : (1 : A) ∈ A⁰) (h1_norm : Ring.IsNormalElement (1 : A)) :
    normalConjAut (1 : A) h1_reg h1_norm = 1 := by
  ext r; exact (normalConjAut_apply_eq_iff 1 h1_reg h1_norm).mpr (by rw [one_mul, mul_one]; rfl)

/-- `normalConjAut` is multiplicative in the regular normal element:
$\omega_{s t} = \omega_s \circ \omega_t$. -/
theorem normalConjAut_mul {s t : A} (hs_reg : s ∈ A⁰) (ht_reg : t ∈ A⁰)
    (hs_norm : Ring.IsNormalElement s) (ht_norm : Ring.IsNormalElement t) :
    normalConjAut (s * t) (Submonoid.mul_mem A⁰ hs_reg ht_reg) (hs_norm.mul ht_norm) =
      normalConjAut s hs_reg hs_norm * normalConjAut t ht_reg ht_norm := by
  ext r
  rw [normalConjAut_apply_eq_iff, RingAut.mul_apply, mul_assoc, ← normalConjAut_apply_mul_self t,
    ← mul_assoc, ← normalConjAut_apply_mul_self s, mul_assoc]

/-- Iterated commutation relation $\omega_s^n(r) s^n = s^n r$. -/
theorem normalConjAut_pow_apply_mul_pow (s : A) (hs_reg : s ∈ A⁰)
    (hs_norm : Ring.IsNormalElement s) :
    ∀ (n : ℕ) (r : A), (normalConjAut s hs_reg hs_norm ^ n) r * s ^ n = s ^ n * r
  | 0, r => by simp
  | n + 1, r => by
    rw [pow_succ', RingAut.mul_apply, pow_succ', ← mul_assoc, normalConjAut_apply_mul_self,
      mul_assoc, normalConjAut_pow_apply_mul_pow s hs_reg hs_norm n r, ← mul_assoc]

/-- `normalConjAut` commutes with powers: $\omega_{s^n} = \omega_s^n$. -/
theorem normalConjAut_pow (s : A) (hs_reg : s ∈ A⁰) (hs_norm : Ring.IsNormalElement s) (n : ℕ) :
    normalConjAut (s ^ n) (Submonoid.pow_mem A⁰ hs_reg n) (isNormalElement_pow hs_norm n) =
      normalConjAut s hs_reg hs_norm ^ n := by
  ext r
  rw [normalConjAut_apply_eq_iff, normalConjAut_pow_apply_mul_pow]

/-- Iterated inverse commutation relation $s^n (\omega_s^n)^{-1}(r) = r s^n$. -/
theorem pow_mul_normalConjAut_pow_inv_apply (s : A) (hs_reg : s ∈ A⁰)
    (hs_norm : Ring.IsNormalElement s) (n : ℕ) (r : A) :
    s ^ n * ((normalConjAut s hs_reg hs_norm ^ n)⁻¹ r) = r * s ^ n := by
  rw [← normalConjAut_pow s hs_reg hs_norm n]
  exact self_mul_normalConjAut_symm_apply (s ^ n) _ _ r

/-- Every ring automorphism preserves the prime radical `(⊥ : TwoSidedIdeal A).primeRadical`. -/
theorem ringAut_map_primeRadical_bot (σ : RingAut A) :
    (⊥ : TwoSidedIdeal A).primeRadical.map σ = (⊥ : TwoSidedIdeal A).primeRadical := by
  ext y
  rw [TwoSidedIdeal.map_ringEquiv_eq_comap_symm, TwoSidedIdeal.mem_comap,
    TwoSidedIdeal.mem_primeRadical_iff, TwoSidedIdeal.mem_primeRadical_iff]
  refine ⟨fun h P hP _ ↦ ?_, fun h P hP _ ↦ ?_⟩
  · have hmem : σ.symm y ∈ P.map σ.symm :=
      h (P.map σ.symm) ((TwoSidedIdeal.isPrime_map_ringEquiv_iff σ.symm).mpr hP) bot_le
    rw [TwoSidedIdeal.map_ringEquiv_eq_comap_symm, RingEquiv.symm_symm,
      TwoSidedIdeal.mem_comap, σ.apply_symm_apply] at hmem
    exact hmem
  · have hmem : y ∈ P.map σ :=
      h (P.map σ) ((TwoSidedIdeal.isPrime_map_ringEquiv_iff σ).mpr hP) bot_le
    rwa [TwoSidedIdeal.map_ringEquiv_eq_comap_symm, TwoSidedIdeal.mem_comap] at hmem

/-- Step (i) (`main.tex:2573`): $\omega_s(\mathfrak{n}_A) = \mathfrak{n}_A$ for every regular
normal element $s \in A^0$. -/
theorem normalConjAut_map_primeRadical_bot (s : A) (hs_reg : s ∈ A⁰)
    (hs_norm : Ring.IsNormalElement s) :
    (⊥ : TwoSidedIdeal A).primeRadical.map (normalConjAut s hs_reg hs_norm) =
      (⊥ : TwoSidedIdeal A).primeRadical :=
  ringAut_map_primeRadical_bot _

variable (A) in
/-- Permutation action homomorphism $\mathrm{Aut}(A) \to \mathrm{Perm}(\min(A))$ sending
$\sigma \mapsto (P \mapsto \sigma(P))$. -/
def minimalPrimesPermHom : RingAut A →* Equiv.Perm ↥(⊥ : TwoSidedIdeal A).minimalPrimes where
  toFun σ := σ.minimalPrimesBotEquiv
  map_one' := by
    ext P x
    change x ∈ P.1.map (RingEquiv.refl A) ↔ x ∈ P.1
    rw [TwoSidedIdeal.map_ringEquiv_eq_comap_symm]; rfl
  map_mul' σ τ := by
    ext P x
    change x ∈ P.1.map (σ * τ) ↔ x ∈ (P.1.map τ).map σ
    rw [TwoSidedIdeal.map_ringEquiv_eq_comap_symm, TwoSidedIdeal.map_ringEquiv_eq_comap_symm,
      TwoSidedIdeal.map_ringEquiv_eq_comap_symm]
    rfl

theorem minimalPrimesPermHom_def (σ : RingAut A) :
    minimalPrimesPermHom A σ = σ.minimalPrimesBotEquiv := by
  unfold minimalPrimesPermHom; rfl

@[simp, grind =]
theorem coe_minimalPrimesPermHom_apply (σ : RingAut A)
    (P : (⊥ : TwoSidedIdeal A).minimalPrimes) :
    ((minimalPrimesPermHom A σ P : (⊥ : TwoSidedIdeal A).minimalPrimes) : TwoSidedIdeal A) =
      (P : TwoSidedIdeal A).map σ := by
  unfold minimalPrimesPermHom; rfl

/-- Step (vii) (`main.tex:2594`): when $\min(A)$ is finite and $\bar{S} \subseteq A^0$ is a
submonoid of regular normal elements, the image of $\langle \omega_s \mid s \in \bar{S} \rangle$
in $\mathrm{Perm}(\min(A))$ is finite, yielding $n \ge 1$ such that $\omega_s^n(P) = P$ for all
$s \in \bar{S}$ and $P \in \min(A)$. -/
theorem exists_pow_normalConjAut_map_minimalPrimes_eq
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A}
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (s : A) (hs : s ∈ Sbar) (P : TwoSidedIdeal A),
      P ∈ (⊥ : TwoSidedIdeal A).minimalPrimes →
        P.map (normalConjAut s (hreg hs) (hnorm s hs) ^ n) = P := by
  have : Finite ↥(⊥ : TwoSidedIdeal A).minimalPrimes := hfin.to_subtype
  let G : Subgroup (RingAut A) :=
    Subgroup.closure {σ | ∃ (s : A) (hs : s ∈ Sbar), σ = normalConjAut s (hreg hs) (hnorm s hs)}
  let G' : Subgroup (Equiv.Perm ↥(⊥ : TwoSidedIdeal A).minimalPrimes) :=
    G.map (minimalPrimesPermHom A)
  let : Fintype G' := Fintype.ofFinite G'
  refine ⟨Fintype.card G', Fintype.card_pos, fun s hs P hP ↦ ?_⟩
  let σ := normalConjAut s (hreg hs) (hnorm s hs)
  have hσG' : minimalPrimesPermHom A σ ∈ G' :=
    Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨s, hs, rfl⟩)
  let g' : G' := ⟨minimalPrimesPermHom A σ, hσG'⟩
  have hpow : g' ^ Fintype.card G' = 1 := pow_card_eq_one
  have hperm : minimalPrimesPermHom A (σ ^ Fintype.card G') = 1 := by
    rw [map_pow]; exact congrArg Subtype.val hpow
  have happ := congrArg Subtype.val (Equiv.congr_fun hperm ⟨P, hP⟩)
  rwa [coe_minimalPrimesPermHom_apply] at happ

/-- Single-element specialization: when $\min(A)$ is finite, for any regular normal element
$s \in A^0$ there exists $n \ge 1$ such that $\omega_s^n(P) = P$ for all $P \in \min(A)$. -/
theorem exists_pow_normalConjAut_single_map_minimalPrimes_eq
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) (s : A) (hs_reg : s ∈ A⁰)
    (hs_norm : Ring.IsNormalElement s) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ P ∈ (⊥ : TwoSidedIdeal A).minimalPrimes,
      P.map (normalConjAut s hs_reg hs_norm ^ n) = P := by
  have hreg : IsRegularSubmonoid (Submonoid.powers s) := by
    rintro _ ⟨k, rfl⟩; exact Submonoid.pow_mem A⁰ hs_reg k
  have hnorm : ∀ x ∈ Submonoid.powers s, Ring.IsNormalElement x := by
    rintro _ ⟨k, rfl⟩; exact isNormalElement_pow hs_norm k
  obtain ⟨n, hn, hall⟩ := exists_pow_normalConjAut_map_minimalPrimes_eq hfin hreg hnorm
  exact ⟨n, hn, fun P hP ↦ hall s (Submonoid.mem_powers s) P hP⟩

/-! ### 3. Disjointness of Regular Normal Elements from Minimal Primes -/

private lemma map_ringAut_mem_iff_of_fix {P : TwoSidedIdeal A} {β : RingAut A}
    (hfix : P.map β = P) (r : A) : β r ∈ P ↔ r ∈ P := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rw [← hfix, TwoSidedIdeal.map_ringEquiv_eq_comap_symm, TwoSidedIdeal.mem_comap,
      β.symm_apply_apply] at hr
    exact hr
  · rw [← hfix, TwoSidedIdeal.map_ringEquiv_eq_comap_symm, TwoSidedIdeal.mem_comap,
      β.symm_apply_apply]
    exact hr

private lemma map_ringAut_pow_inv_mem_iff {P : TwoSidedIdeal A} {β : RingAut A}
    (hfix : P.map β = P) : ∀ (m : ℕ) (r : A), ((β ^ m)⁻¹) r ∈ P ↔ r ∈ P
  | 0, r => by simp
  | m + 1, r => by
    have hinv : ((β ^ (m + 1))⁻¹) r = β.symm (((β ^ m)⁻¹) r) := by
      rw [pow_succ, mul_inv_rev]; rfl
    rw [hinv, ← map_ringAut_mem_iff_of_fix hfix, β.apply_symm_apply]
    exact map_ringAut_pow_inv_mem_iff hfix m r

/-- **Critical Disjointness Theorem** (Step (v), `main.tex:2586`): if $\min(A)$ is finite, then
no regular normal element $s \in A^0$ belongs to any minimal prime two-sided ideal
$P \in \min(A)$. -/
theorem notMem_of_mem_minimalPrimes_bot_of_isNormalElement
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {P : TwoSidedIdeal A}
    (hP : P ∈ (⊥ : TwoSidedIdeal A).minimalPrimes) {s : A} (hs_reg : s ∈ A⁰)
    (hs_norm : Ring.IsNormalElement s) : s ∉ P := by
  intro hsP
  have hPp : P.IsPrime := TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP
  obtain ⟨n, hn1, hnfix⟩ :=
    exists_pow_normalConjAut_single_map_minimalPrimes_eq hfin s hs_reg hs_norm
  let t : A := s ^ n
  have ht_reg : t ∈ A⁰ := Submonoid.pow_mem A⁰ hs_reg n
  have ht_norm : Ring.IsNormalElement t := isNormalElement_pow hs_norm n
  have htP : t ∈ P := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn1
    change s ^ n ∈ P
    rw [hk, add_comm 1 k, pow_succ]
    exact P.mul_mem_left (s ^ k) s hsP
  let β : RingAut A := normalConjAut t ht_reg ht_norm
  have hPβ : P.map β = P := by
    change P.map (normalConjAut (s ^ n) ht_reg ht_norm) = P
    rw [normalConjAut_pow]; exact hnfix P hP
  let M : Set A := {x : A | ∃ (k : ℕ) (u : A), u ∉ P ∧ x = t ^ k * u}
  have h1notP : (1 : A) ∉ P := fun h1 ↦ hPp.ne_top (P.one_mem_iff.mp h1)
  have h1M : (1 : A) ∈ M := ⟨0, 1, h1notP, by simp⟩
  have h0notM : (0 : A) ∉ M := by
    rintro ⟨k, u, hu, h0eq⟩
    exact hu (((mem_nonZeroDivisors_iff.mp (Submonoid.pow_mem A⁰ ht_reg k)).1 u h0eq.symm) ▸
      P.zero_mem)
  have hMsys : Ring.IsMSystem M := by
    rw [Ring.isMSystem_iff]
    rintro x ⟨k, u, hu, rfl⟩ y ⟨m, v, hv, rfl⟩
    let u' : A := ((β ^ m)⁻¹) u
    have hu' : u' ∉ P := fun hmem ↦ hu ((map_ringAut_pow_inv_mem_iff hPβ m u).mp hmem)
    obtain ⟨r', hr'⟩ :=
      (TwoSidedIdeal.isPrime_iff_isMSystem_compl.mp hPp).2.exists_mul_mul_mem hu' hv
    refine ⟨(β ^ m) r', k + m, u' * r' * v, hr', ?_⟩
    calc
      (t ^ k * u) * (β ^ m) r' * (t ^ m * v)
        = t ^ k * (u * ((β ^ m) r' * t ^ m)) * v := by simp only [mul_assoc]
      _ = t ^ k * ((u * t ^ m) * r') * v := by
        rw [normalConjAut_pow_apply_mul_pow t ht_reg ht_norm m r']; simp only [mul_assoc]
      _ = (t ^ k * t ^ m) * (u' * r' * v) := by
        rw [← pow_mul_normalConjAut_pow_inv_apply t ht_reg ht_norm m u]
        dsimp only [u', β]; simp only [mul_assoc]
      _ = t ^ (k + m) * (u' * r' * v) := by rw [pow_add]
  have hdisj_bot : Disjoint ((⊥ : TwoSidedIdeal A) : Set A) M :=
    Set.disjoint_left.mpr fun x hx hxM ↦ h0notM ((TwoSidedIdeal.mem_bot A).mp hx ▸ hxM)
  obtain ⟨Q, hQp, _, hQdisj⟩ :=
    TwoSidedIdeal.exists_isPrime_le_and_disjoint_of_isMSystem ⟨1, h1M⟩ hMsys hdisj_bot
  have hQP : Q ≤ P := fun u huQ ↦
    Classical.byContradiction fun huP ↦ Set.disjoint_left.mp hQdisj huQ ⟨0, u, huP, by simp⟩
  have hQP_eq : Q = P := TwoSidedIdeal.eq_of_mem_minimalPrimes_of_le hP hQp bot_le hQP
  have hPdisj : Disjoint (P : Set A) M := hQP_eq ▸ hQdisj
  have htM : t ∈ M := ⟨1, 1, h1notP, by simp⟩
  exact Set.disjoint_left.mp hPdisj htP htM

/-- Every minimal prime of `A` (when $\min(A)$ is finite) is disjoint from any submonoid
`Sbar ≤ A⁰` of regular normal elements (`main.tex:2586`). -/
theorem disjoint_of_mem_minimalPrimes_bot_of_regularNormal
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A}
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s)
    {P : TwoSidedIdeal A} (hP : P ∈ (⊥ : TwoSidedIdeal A).minimalPrimes) :
    Disjoint (P : Set A) (Sbar : Set A) :=
  Set.disjoint_left.mpr fun s hsP hsS ↦
    notMem_of_mem_minimalPrimes_bot_of_isNormalElement hfin hP (hreg hsS) (hnorm s hsS) hsP

/-- Step (ii) (`main.tex:2576`): in a nontrivial ring `A` with $\min(A)$ finite, any regular
normal submonoid `Sbar` is disjoint from the prime radical $\mathfrak{n}_A$. -/
theorem disjoint_primeRadical_bot_of_regularNormal [Nontrivial A]
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A}
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    Disjoint (((⊥ : TwoSidedIdeal A).primeRadical : TwoSidedIdeal A) : Set A) (Sbar : Set A) := by
  obtain ⟨P, hP⟩ := TwoSidedIdeal.minimalPrimes_bot_nonempty (R := A)
  exact Set.disjoint_of_subset_left
    (TwoSidedIdeal.primeRadical_le_of_isPrime
      (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP) bot_le)
    (disjoint_of_mem_minimalPrimes_bot_of_regularNormal hfin hreg hnorm hP)

end NormalConjAut

/-! ### 4. Localization at Regular Normal Submonoids (Steps (iii)–(xiii)) -/

section RegularNormalLocalization

variable {A : Type*} [Ring A]

/-- Every regular submonoid of normal elements in a nontrivial ring is a two-sided denominator
set. -/
theorem isTwoSidedDenominatorSet_of_regularNormal [Nontrivial A] {Sbar : Submonoid A}
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    IsDenominatorSet Sbar := by
  have h0 : (0 : A) ∉ Sbar := fun h0S ↦
    one_ne_zero ((mem_nonZeroDivisors_iff.mp (hreg h0S)).1 1 (zero_mul 1))
  have hOre : IsTwoSidedOreSet Sbar := isTwoSidedOreSet_of_forall_isNormalElement h0 hnorm
  refine ⟨isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre hreg
    hOre.isLeftOreSet.satisfiesLeftOre,
    isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite.mpr ?_⟩
  have hreg_op : IsRegularSubmonoid Sbar.op :=
    fun _ hx ↦ mem_nonZeroDivisors_mulOpposite_iff.mpr (hreg (Submonoid.mem_op.mp hx))
  exact isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre hreg_op
    (isRightOreSet_iff_isLeftOreSet_mulOpposite.mp hOre.isRightOreSet).satisfiesLeftOre

/-- Every regular submonoid of normal elements in a nontrivial ring lies in
$\mathrm{Den}_l(A, 0)$. -/
theorem isLeftDenominatorSetWithAss_bot_of_regularNormal [Nontrivial A] {Sbar : Submonoid A}
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    IsLeftDenominatorSetWithAss Sbar ⊥ := by
  have hden := (isTwoSidedDenominatorSet_of_regularNormal hreg hnorm).1
  exact isLeftDenominatorSetWithAss_iff.mpr
    ⟨hden, hden.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mpr hreg⟩

/-- Step (iii) (`main.tex:2578-2579`): the image $\widetilde{S}$ of a regular normal submonoid in
$\widetilde{A} = A / \mathfrak{n}_A$ is a regular submonoid when $\min(A)$ is finite. -/
theorem map_quotient_primeRadical_isRegularSubmonoid
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A}
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    IsRegularSubmonoid
      (Sbar.map (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal A).primeRadical)) := by
  rw [isRegularSubmonoid_iff]
  rintro _ hx
  rcases Submonoid.mem_map.mp hx with ⟨s, hs, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun q hsq ↦ ?_, fun q hqs ↦ ?_⟩ <;>
  · obtain ⟨r, rfl⟩ :=
      TwoSidedIdeal.Quotient.mk_surjective (⊥ : TwoSidedIdeal A).primeRadical q
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem] at *
    rw [TwoSidedIdeal.primeRadical_eq_sInf_minimalPrimes, TwoSidedIdeal.mem_sInf] at *
    intro P hP
    have hsP : s ∉ P :=
      notMem_of_mem_minimalPrimes_bot_of_isNormalElement hfin hP (hreg hs) (hnorm s hs)
    have hPp := TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP
    first
    | exact mem_of_isNormalElement_of_mul_mem_left hPp (hnorm s hs) hsP (hsq P hP)
    | exact mem_of_isNormalElement_of_mul_mem_right hPp (hnorm s hs) hsP (hqs P hP)

/-- Step (iii) (`main.tex:2578-2579`): in a nontrivial ring `A` with $\min(A)$ finite, the image
$\widetilde{S}$ of `Sbar` in $A / \mathfrak{n}_A$ is a two-sided denominator set. -/
theorem map_quotient_primeRadical_isTwoSidedDenominatorSet [Nontrivial A]
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A}
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    IsDenominatorSet
      (Sbar.map (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal A).primeRadical)) := by
  let nA := (⊥ : TwoSidedIdeal A).primeRadical
  obtain ⟨P, hP⟩ := TwoSidedIdeal.minimalPrimes_bot_nonempty (R := A)
  have hnA_ne_top : nA ≠ ⊤ := fun htop ↦
    (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP).ne_top
      (eq_top_iff.mpr (htop ▸ TwoSidedIdeal.primeRadical_le_of_isPrime
        (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP) bot_le))
  have : Nontrivial (A ⧸ nA) := TwoSidedIdeal.nontrivial_quotient_iff.mpr hnA_ne_top
  refine isTwoSidedDenominatorSet_of_regularNormal
    (map_quotient_primeRadical_isRegularSubmonoid hfin hreg hnorm) ?_
  rintro _ hx
  rcases Submonoid.mem_map.mp hx with ⟨s, hs, rfl⟩
  exact isNormalElement_map_of_surjective (TwoSidedIdeal.Quotient.mkRingHom nA)
    (fun q ↦ let ⟨r, hr⟩ := TwoSidedIdeal.Quotient.mk_surjective nA q
      ⟨r, TwoSidedIdeal.Quotient.coe_mkRingHom nA ▸ hr⟩) (hnorm s hs)

/-- Step (viii) (`main.tex:2596-2597`): for every $P \in \min(A)$ (with $\min(A)$ finite), the
extended left ideal $\bar{S}^{-1} P$ is a two-sided ideal of $A[\bar{S}^{-1}]$. -/
theorem mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A} [OreSet Sbar]
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s)
    {P : TwoSidedIdeal A} (hP : P ∈ (⊥ : TwoSidedIdeal A).minimalPrimes) :
    (mapLeftIdeal Sbar P.asIdeal).IsTwoSided := by
  rw [mapLeftIdeal_isTwoSided_iff_forall_mul_mem]
  intro r s hs hrs
  have hsP : s ∉ P :=
    notMem_of_mem_minimalPrimes_bot_of_isNormalElement hfin hP (hreg hs) (hnorm s hs)
  refine ⟨1, Sbar.one_mem, ?_⟩
  rw [one_mul]
  exact mem_of_isNormalElement_of_mul_mem_right
    (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP) (hnorm s hs) hsP hrs

/-- Step (xii) (`main.tex:2612-2614`): for every $P \in \min(A)$, $\bar{S}$-saturation leaves $P$
fixed (`A ∩ Sbar⁻¹ P = P`). -/
theorem saturateTwoSidedIdeal_eq_self_of_mem_minimalPrimes_bot
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A} [OreSet Sbar]
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s)
    {P : TwoSidedIdeal A} (hP : P ∈ (⊥ : TwoSidedIdeal A).minimalPrimes) :
    saturateTwoSidedIdeal Sbar P = P := by
  refine le_antisymm (fun r hr ↦ ?_) (le_saturateTwoSidedIdeal Sbar P)
  rcases mem_saturateTwoSidedIdeal_iff.mp hr with ⟨s, hs, hsr⟩
  have hsP : s ∉ P :=
    notMem_of_mem_minimalPrimes_bot_of_isNormalElement hfin hP (hreg hs) (hnorm s hs)
  exact mem_of_isNormalElement_of_mul_mem_left
    (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP) (hnorm s hs) hsP hsr

/-- Step (ix) (`main.tex:2598-2600`): for every $P \in \min(A)$, $\bar{S}^{-1} P$ is a prime
two-sided ideal of $A[\bar{S}^{-1}]$. -/
theorem mapTwoSidedIdeal_isPrime_of_mem_minimalPrimes_bot
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A} [OreSet Sbar]
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s)
    {P : TwoSidedIdeal A} (hP : P ∈ (⊥ : TwoSidedIdeal A).minimalPrimes)
    (hP2 : (mapLeftIdeal Sbar P.asIdeal).IsTwoSided :=
      mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot hfin hreg hnorm hP) :
    (mapTwoSidedIdeal Sbar P hP2).IsPrime :=
  mapTwoSidedIdeal_isPrime_of_saturate_eq (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP)
    (saturateTwoSidedIdeal_eq_self_of_mem_minimalPrimes_bot hfin hreg hnorm hP) hP2

/-- Step (x) (`main.tex:2602-2603`): the extended prime radical $\bar{S}^{-1}\mathfrak{n}_A$ is a
two-sided ideal of $A[\bar{S}^{-1}]$. -/
theorem mapLeftIdeal_primeRadical_bot_isTwoSided
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A} [OreSet Sbar]
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    (mapLeftIdeal Sbar (⊥ : TwoSidedIdeal A).primeRadical.asIdeal).IsTwoSided := by
  rw [mapLeftIdeal_isTwoSided_iff_forall_mul_mem]
  intro r s hs hrs
  refine ⟨1, Sbar.one_mem, ?_⟩
  rw [one_mul]
  rw [TwoSidedIdeal.primeRadical_eq_sInf_minimalPrimes, TwoSidedIdeal.mem_sInf] at hrs ⊢
  intro P hP
  have hsP : s ∉ P :=
    notMem_of_mem_minimalPrimes_bot_of_isNormalElement hfin hP (hreg hs) (hnorm s hs)
  exact mem_of_isNormalElement_of_mul_mem_right
    (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP) (hnorm s hs) hsP (hrs P hP)

/-- Step (x) (`main.tex:2602-2603`): in a nontrivial ring `A` with $\min(A)$ finite,
$\bar{S}^{-1}\mathfrak{n}_A = \bigcap_{P \in \min(A)} \bar{S}^{-1} P$. -/
theorem mapTwoSidedIdeal_primeRadical_bot_eq_sInf [Nontrivial A]
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A} [OreSet Sbar]
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s)
    (hn2 : (mapLeftIdeal Sbar (⊥ : TwoSidedIdeal A).primeRadical.asIdeal).IsTwoSided :=
      mapLeftIdeal_primeRadical_bot_isTwoSided hfin hreg hnorm) :
    mapTwoSidedIdeal Sbar (⊥ : TwoSidedIdeal A).primeRadical hn2 =
      sInf (Set.range fun P : (⊥ : TwoSidedIdeal A).minimalPrimes ↦
        mapTwoSidedIdeal Sbar P.1
          (mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot hfin hreg hnorm P.2)) := by
  classical
  let F := hfin.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨P, hP⟩ := TwoSidedIdeal.minimalPrimes_bot_nonempty (R := A)
    exact ⟨P, hfin.mem_toFinset.mpr hP⟩
  have hn_asIdeal : (⊥ : TwoSidedIdeal A).primeRadical.asIdeal = ⨅ P ∈ F, P.asIdeal := by
    ext x
    simp only [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.primeRadical_eq_sInf_minimalPrimes,
      TwoSidedIdeal.mem_sInf, Submodule.mem_iInf]
    exact ⟨fun h P hPF ↦ h P (hfin.mem_toFinset.mp hPF),
      fun h P hP ↦ h P (hfin.mem_toFinset.mpr hP)⟩
  have hmap_inf := mapLeftIdeal_biInf Sbar F hFne (fun P ↦ P.asIdeal)
  refine le_antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · rw [TwoSidedIdeal.mem_sInf, Set.forall_mem_range]
    intro P
    rcases (mem_mapTwoSidedIdeal_iff Sbar _ hn2).mp hw with ⟨a, s, ha, rfl⟩
    have haP : a ∈ P.1 := by
      rw [TwoSidedIdeal.primeRadical_eq_sInf_minimalPrimes, TwoSidedIdeal.mem_sInf] at ha
      exact ha P.1 P.2
    exact (mem_mapTwoSidedIdeal_iff Sbar P.1 _).mpr ⟨a, s, haP, rfl⟩
  · rw [TwoSidedIdeal.mem_sInf, Set.forall_mem_range] at hw
    have hw_left : w ∈ ⨅ P ∈ F, mapLeftIdeal Sbar P.asIdeal := by
      simp only [Submodule.mem_iInf]
      intro P hPF
      rcases (mem_mapTwoSidedIdeal_iff Sbar P _).mp (hw ⟨P, hfin.mem_toFinset.mp hPF⟩)
        with ⟨a, s, ha, hw_eq⟩
      exact (mem_mapLeftIdeal_iff Sbar).mpr ⟨a, s, TwoSidedIdeal.mem_asIdeal.mpr ha, hw_eq⟩
    rw [← hmap_inf, ← hn_asIdeal, mem_mapLeftIdeal_iff] at hw_left
    rcases hw_left with ⟨a, s, ha, hw_eq⟩
    exact (mem_mapTwoSidedIdeal_iff Sbar _ hn2).mpr
      ⟨a, s, TwoSidedIdeal.mem_asIdeal.mp ha, hw_eq⟩

/-- Step (x) (`main.tex:2602`): $\mathfrak{n}_{A[\bar{S}^{-1}]} \le \bar{S}^{-1}\mathfrak{n}_A$. -/
theorem primeRadical_bot_le_mapTwoSidedIdeal_primeRadical_bot [Nontrivial A]
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A} [OreSet Sbar]
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s)
    (hn2 : (mapLeftIdeal Sbar (⊥ : TwoSidedIdeal A).primeRadical.asIdeal).IsTwoSided :=
      mapLeftIdeal_primeRadical_bot_isTwoSided hfin hreg hnorm) :
    (⊥ : TwoSidedIdeal A[Sbar⁻¹]).primeRadical ≤
      mapTwoSidedIdeal Sbar (⊥ : TwoSidedIdeal A).primeRadical hn2 := by
  rw [mapTwoSidedIdeal_primeRadical_bot_eq_sInf hfin hreg hnorm hn2]
  refine le_sInf ?_
  rintro _ ⟨P, rfl⟩
  exact TwoSidedIdeal.primeRadical_le_of_isPrime
    (mapTwoSidedIdeal_isPrime_of_mem_minimalPrimes_bot hfin hreg hnorm P.2) bot_le

private lemma mapTwoSidedIdeal_bot_eq_bot {Sbar : Submonoid A} [OreSet Sbar]
    (h2 : (mapLeftIdeal Sbar (⊥ : TwoSidedIdeal A).asIdeal).IsTwoSided) :
    mapTwoSidedIdeal Sbar (⊥ : TwoSidedIdeal A) h2 = ⊥ := by
  ext w; rw [mem_mapTwoSidedIdeal_iff, TwoSidedIdeal.mem_bot]
  exact ⟨fun ⟨_, _, ha, hw⟩ ↦ by rw [hw, ha, OreLocalization.zero_oreDiv'],
    fun hw ↦ ⟨0, 1, rfl, by rw [hw, OreLocalization.zero_oreDiv']⟩⟩

/-- Localization of a semiprime ring with finitely many minimal primes at a regular normal
submonoid is semiprime. -/
theorem isSemiprimeRing_oreLocalization_of_regularNormal [Nontrivial A] [IsSemiprimeRing A]
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A} [OreSet Sbar]
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    IsSemiprimeRing A[Sbar⁻¹] := by
  rw [isSemiprimeRing_iff_primeRadical_bot_eq_bot, ← le_bot_iff]
  have hn_eq : (⊥ : TwoSidedIdeal A).primeRadical = ⊥ :=
    isSemiprimeRing_iff_primeRadical_bot_eq_bot.mp inferInstance
  have hle := primeRadical_bot_le_mapTwoSidedIdeal_primeRadical_bot hfin hreg hnorm
  have hbot : mapTwoSidedIdeal Sbar (⊥ : TwoSidedIdeal A).primeRadical
      (mapLeftIdeal_primeRadical_bot_isTwoSided hfin hreg hnorm) = ⊥ := by
    have h2 : (mapLeftIdeal Sbar (⊥ : TwoSidedIdeal A).asIdeal).IsTwoSided :=
      hn_eq ▸ mapLeftIdeal_primeRadical_bot_isTwoSided hfin hreg hnorm
    simpa [hn_eq] using mapTwoSidedIdeal_bot_eq_bot h2
  exact hbot ▸ hle

/-- Injectivity of $P \mapsto \bar{S}^{-1} P$ on $\min(A)$ (Steps (vi) & (xiii)). -/
theorem mapTwoSidedIdeal_minimalPrimes_injective
    (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite) {Sbar : Submonoid A} [OreSet Sbar]
    (hreg : IsRegularSubmonoid Sbar) (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    Function.Injective (fun P : (⊥ : TwoSidedIdeal A).minimalPrimes ↦
      mapTwoSidedIdeal Sbar P.1
        (mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot hfin hreg hnorm P.2)) := by
  intro P Q hPQ
  apply Subtype.ext
  calc
    P.1 = saturateTwoSidedIdeal Sbar P.1 :=
      (saturateTwoSidedIdeal_eq_self_of_mem_minimalPrimes_bot hfin hreg hnorm P.2).symm
    _ = contractTwoSidedIdeal Sbar (mapTwoSidedIdeal Sbar P.1 _) :=
      (contractTwoSidedIdeal_mapTwoSidedIdeal Sbar P.1 _).symm
    _ = contractTwoSidedIdeal Sbar (mapTwoSidedIdeal Sbar Q.1 _) := congrArg _ hPQ
    _ = saturateTwoSidedIdeal Sbar Q.1 := contractTwoSidedIdeal_mapTwoSidedIdeal Sbar Q.1 _
    _ = Q.1 := saturateTwoSidedIdeal_eq_self_of_mem_minimalPrimes_bot hfin hreg hnorm Q.2

/-- Step (iv) (`main.tex:2582-2583`): in a nontrivial semiprime ring `A` with $\min(A)$ finite,
$\min(A[\bar{S}^{-1}]) = \{\bar{S}^{-1} P \mid P \in \min(A)\}$. -/
theorem minimalPrimes_oreLocalization_eq_range_of_regularNormal_semiprime
    [Nontrivial A] [IsSemiprimeRing A] (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite)
    {Sbar : Submonoid A} [OreSet Sbar] (hreg : IsRegularSubmonoid Sbar)
    (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    (⊥ : TwoSidedIdeal A[Sbar⁻¹]).minimalPrimes =
      Set.range (fun P : (⊥ : TwoSidedIdeal A).minimalPrimes ↦
        mapTwoSidedIdeal Sbar P.1
          (mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot hfin hreg hnorm P.2)) := by
  have : IsSemiprimeRing A[Sbar⁻¹] :=
    isSemiprimeRing_oreLocalization_of_regularNormal hfin hreg hnorm
  have : Finite ↥(⊥ : TwoSidedIdeal A).minimalPrimes := hfin.to_subtype
  let extP := fun P : (⊥ : TwoSidedIdeal A).minimalPrimes ↦
    mapTwoSidedIdeal Sbar P.1
      (mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot hfin hreg hnorm P.2)
  have hsInf : sInf (Set.range extP) = ⊥ := by
    rw [← mapTwoSidedIdeal_primeRadical_bot_eq_sInf hfin hreg hnorm]
    have hn_eq : (⊥ : TwoSidedIdeal A).primeRadical = ⊥ :=
      isSemiprimeRing_iff_primeRadical_bot_eq_bot.mp inferInstance
    have h2 : (mapLeftIdeal Sbar (⊥ : TwoSidedIdeal A).asIdeal).IsTwoSided :=
      hn_eq ▸ mapLeftIdeal_primeRadical_bot_isTwoSided hfin hreg hnorm
    simpa [hn_eq] using mapTwoSidedIdeal_bot_eq_bot h2
  have hirr : TwoSidedIdeal.IsIrredundant (Set.range extP) := by
    refine TwoSidedIdeal.isIrredundant_iff.mpr ⟨Set.finite_range extP, hsInf, ?_⟩
    rintro _ ⟨P₀, rfl⟩ hbot
    have hirrA := IsSemiprimeRing.isIrredundant_minimalPrimes hfin
    have hne : sInf ((⊥ : TwoSidedIdeal A).minimalPrimes \ {P₀.1}) ≠ ⊥ :=
      (TwoSidedIdeal.isIrredundant_iff.mp hirrA).2.2 P₀.1 P₀.2
    obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
    rw [TwoSidedIdeal.mem_bot] at hx0
    rw [TwoSidedIdeal.mem_sInf] at hx
    have hx_loc : (x /ₒ (1 : Sbar) : A[Sbar⁻¹]) ∈ sInf (Set.range extP \ {extP P₀}) := by
      rw [TwoSidedIdeal.mem_sInf]
      rintro _ ⟨⟨P, rfl⟩, hneP⟩
      have hPne : P.1 ≠ P₀.1 := fun heq ↦ hneP (congrArg extP (Subtype.ext heq))
      exact (mem_mapTwoSidedIdeal_iff Sbar P.1 _).mpr ⟨x, 1, hx P.1 ⟨P.2, hPne⟩, rfl⟩
    rw [hbot, TwoSidedIdeal.mem_bot, oreDiv_one_eq_zero_iff,
      mem_leftTorsionSet_iff_exists_mem] at hx_loc
    rcases hx_loc with ⟨s, hs, hsr⟩
    exact hx0 ((mem_nonZeroDivisors_iff.mp (hreg hs)).1 x hsr)
  refine (IsSemiprimeRing.eq_minimalPrimes_of_isIrredundant hirr ?_).symm
  rintro _ ⟨P, rfl⟩
  exact mapTwoSidedIdeal_isPrime_of_mem_minimalPrimes_bot hfin hreg hnorm P.2

/-- Step (iv) (`main.tex:2582-2583`): bijection $\min(A) \simeq \min(A[\bar{S}^{-1}])$ for a
nontrivial semiprime ring `A` with $\min(A)$ finite. -/
noncomputable def minimalPrimesBotEquivOfRegularNormalSemiprime
    [Nontrivial A] [IsSemiprimeRing A] (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite)
    {Sbar : Submonoid A} [OreSet Sbar] (hreg : IsRegularSubmonoid Sbar)
    (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) :
    (⊥ : TwoSidedIdeal A).minimalPrimes ≃ (⊥ : TwoSidedIdeal A[Sbar⁻¹]).minimalPrimes :=
  Equiv.ofBijective
    (fun P ↦ ⟨mapTwoSidedIdeal Sbar P.1
        (mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot hfin hreg hnorm P.2), by
      rw [minimalPrimes_oreLocalization_eq_range_of_regularNormal_semiprime hfin hreg hnorm]
      exact ⟨P, rfl⟩⟩)
    ⟨fun P Q h ↦ mapTwoSidedIdeal_minimalPrimes_injective hfin hreg hnorm
        (congrArg Subtype.val h),
      fun ⟨Q, hQ⟩ ↦ by
        rw [minimalPrimes_oreLocalization_eq_range_of_regularNormal_semiprime hfin hreg hnorm]
          at hQ
        rcases hQ with ⟨P, hP⟩
        exact ⟨P, Subtype.ext hP⟩⟩

@[simp, grind =]
theorem coe_minimalPrimesBotEquivOfRegularNormalSemiprime_apply
    [Nontrivial A] [IsSemiprimeRing A] (hfin : (⊥ : TwoSidedIdeal A).minimalPrimes.Finite)
    {Sbar : Submonoid A} [OreSet Sbar] (hreg : IsRegularSubmonoid Sbar)
    (hnorm : ∀ s ∈ Sbar, Ring.IsNormalElement s) (P : (⊥ : TwoSidedIdeal A).minimalPrimes) :
    (minimalPrimesBotEquivOfRegularNormalSemiprime hfin hreg hnorm P : TwoSidedIdeal A[Sbar⁻¹]) =
      mapTwoSidedIdeal Sbar P.1
        (mapLeftIdeal_isTwoSided_of_mem_minimalPrimes_bot hfin hreg hnorm P.2) := by
  unfold minimalPrimesBotEquivOfRegularNormalSemiprime; rfl

end RegularNormalLocalization

end Papers.arxiv_2312_17299
