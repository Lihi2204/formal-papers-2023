module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.TAHomRegularity
public import Papers.arxiv_2309_02761.HomUnambiguity
import Papers.arxiv_2309_02761.ZeroDivisors

/-!
# Regularity Reduction and Decidability of the Weighted HOM-Problem

This module proves the main theorems and corollaries of Nász (`arXiv:2309.02761`, Sections 4–5)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Backward direction of Theorem `thm:regularity` (`main.tex:786-798`)** over an *arbitrary*
  commutative semiring `S` (no zero-sum freeness required): if `A` is an unambiguous eq-restricted
  `WTAh` whose support `Function.support A.series` is a regular tree language, then `A.series` is
  a regular tree series (`WTAh.isRegularSeries_of_isRegular_support`).
* **Theorem `thm:regularity` (`main.tex:776-780`)**: over a zero-sum free commutative semiring
  `S` (`[Subsingleton (AddUnits S)]`), for every unambiguous eq-restricted `WTAh` `A`, `A.series`
  is a regular tree series if and only if `Function.support A.series` is a regular tree language
  (`WTAh.isRegularSeries_iff_isRegular_support`).
* **Corollary `cor:reg decid` (`main.tex:800-803`)**: computable decision procedure
  `WTAh.decideRegularity` and `Decidable (IsRegularSeries A.series)` for unambiguous eq-restricted
  zero-divisor-avoiding `WTAh` over zero-sum free commutative semirings (under the paper's standing
  zero-divisor-avoidance assumption at `main.tex:633`, with an explicit specialization for
  `[NoZeroDivisors S]` and nonzero rule weights).
* **Corollary `cor:hom decid` (`main.tex:1041-1045`)**: computable decision procedure
  `homImageDecideRegularity` and `Decidable (IsRegularSeries (TreeHom.homImage h A.series))` for
  nonerasing, nondeleting, tetris-free tree homomorphisms `h` and `h`-unambiguous zero-divisor-free
  `WTA` `A` over zero-sum free commutative semirings.

## Main definitions

* `Papers.arxiv_2309_02761.WTAh.decideRegularity`
* `Papers.arxiv_2309_02761.WTAh.decidableIsRegularSeries`
* `Papers.arxiv_2309_02761.homImageDecideRegularity`
* `Papers.arxiv_2309_02761.decidableIsRegularSeries_homImage`

## Main results

* `Papers.arxiv_2309_02761.WTAh.isRegularSeries_of_isRegular_support`
* `Papers.arxiv_2309_02761.WTAh.isRegularSeries_iff_isRegular_support`
* `Papers.arxiv_2309_02761.WTAh.isRegularSeries_iff_decideRegularity`
* `Papers.arxiv_2309_02761.isRegularSeries_homImage_iff_decideRegularity`
* `Papers.arxiv_2309_02761.isRegularSeries_homImage_iff`

## References

* A.-T. Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*, EPTCS 386 (2023),
  Theorem 1 (`thm:regularity`), Corollary 1 (`cor:reg decid`), Corollary 2 (`cor:hom decid`),
  `arXiv:2309.02761`.
-/

namespace Papers.arxiv_2309_02761

universe u v w

public section

private theorem isRegularSeries_of_subsingleton {S : Type w} [CommSemiring S] [Subsingleton S]
    {Γ : Type u} {rk : Γ → ℕ} [DecidableEq Γ] (φ : GroundTree rk → S) :
    IsRegularSeries φ := by
  let A0 : WTAh S rk (Fin 0) := { final := ∅, rules := ∅, wt := fun _ ↦ 0 }
  refine (isRegularSeries_iff φ).mpr ⟨0, A0, ?_, ?_⟩
  · rw [WTAh.isWTA_iff]; intro r hr; exact False.elim (Finset.notMem_empty r hr)
  · funext t; exact Subsingleton.elim _ _

namespace WTAh

variable {S : Type w} [CommSemiring S] {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

/-! ### Theorem `thm:regularity` (`main.tex:776-798`) -/

/-- Backward direction of Theorem `thm:regularity` (`main.tex:786-798`), holding over an
*arbitrary* commutative semiring `S` (no zero-sum freeness required): if `A` is an unambiguous
eq-restricted `WTAh` whose support is a regular tree language, then `A.series` is a regular tree
series. -/
theorem isRegularSeries_of_isRegular_support [Finite Γ] [Finite Q]
    [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hunamb : A.IsUnambiguous) (hsupp : IsRegular (Function.support A.series)) :
    IsRegularSeries A.series := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  by_cases hnt : Nontrivial S
  · obtain ⟨Q', hF', hD', A', bot', hEqR', hzd', hser', _, hunamb'⟩ :=
      removeZeroDivisors_eqRestricted A bot hEqR
    have hu' : A'.IsUnambiguous := hunamb' hunamb
    let U := A'.booleanize bot' hEqR'
    have hU_unamb : U.IsUnambiguous := isUnambiguous_booleanize hEqR' hzd' hu'
    have hU_lang : U.language = Function.support A.series := by
      rw [language_booleanize A' bot' hEqR' hzd' (Or.inl hu'), hser']
    have hU_reg : IsRegular U.language := hU_lang.symm ▸ hsupp
    obtain ⟨h, hlin_eq⟩ := (TAHom.isRegular_iff_exists_linearize_eq hU_unamb).mp hU_reg
    have hsupp_lin :
        Function.support (A'.linearize bot' hEqR' h).series = Function.support A'.series := by
      rw [support_series_linearize_eq_language_linearize_booleanize A' bot' hEqR' hzd' hu' h,
        hlin_eq, hU_lang, hser']
    have hser_lin : (A'.linearize bot' hEqR' h).series = A'.series := by
      funext t
      rcases series_linearize_eq_or_empty hEqR' h hu' t with heq | hemp
      · exact heq
      · have h0_lin : (A'.linearize bot' hEqR' h).series t = 0 := by
          rw [series_eq_sum_acceptingRuns, hemp, Finset.sum_empty]
        have hnot_supp : t ∉ Function.support A'.series := by
          rw [← hsupp_lin, Function.mem_support, not_not]
          exact h0_lin
        rw [Function.mem_support, not_not] at hnot_supp
        exact h0_lin.trans hnot_supp.symm
    rw [← hser', ← hser_lin]
    exact isRegularSeries_linearize A' bot' hEqR' h
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact isRegularSeries_of_subsingleton A.series

/-- Theorem `thm:regularity` (`main.tex:776-780`): let `S` be a zero-sum free commutative semiring
and `A` an unambiguous eq-restricted `WTAh` over `S`. Then the tree series `⟦A⟧` is regular if and
only if its support `supp(⟦A⟧)` is a regular tree language. -/
theorem isRegularSeries_iff_isRegular_support [Subsingleton (AddUnits S)]
    [Finite Γ] [Finite Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hunamb : A.IsUnambiguous) :
    IsRegularSeries A.series ↔ IsRegular (Function.support A.series) :=
  ⟨isRegular_support_of_isRegularSeries,
   isRegularSeries_of_isRegular_support A bot hEqR hunamb⟩

/-! ### Corollary `cor:reg decid` (`main.tex:800-803`) -/

/-- Computable regularity decision procedure for an unambiguous eq-restricted zero-divisor-avoiding
`WTAh` `A` over a zero-sum free commutative semiring (Corollary `cor:reg decid`,
`main.tex:800-808`). -/
def decideRegularity [Fintype Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) : Bool :=
  (A.booleanize bot hEqR).decideRegularity

theorem decideRegularity_eq [Fintype Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) :
    A.decideRegularity bot hEqR = (A.booleanize bot hEqR).decideRegularity := by
  unfold decideRegularity; rfl

/-- Soundness and completeness of `WTAh.decideRegularity` (Corollary `cor:reg decid`,
`main.tex:800-808`, under the standing zero-divisor-avoidance assumption at `main.tex:633`). -/
theorem isRegularSeries_iff_decideRegularity [Subsingleton (AddUnits S)]
    [Finite Γ] [Fintype Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous) :
    IsRegularSeries A.series ↔ A.decideRegularity bot hEqR = true := by
  rw [isRegularSeries_iff_isRegular_support A bot hEqR hunamb,
    ← language_booleanize A bot hEqR hzd (Or.inl hunamb),
    TAHom.isRegular_iff_decideRegularity (isUnambiguous_booleanize hEqR hzd hunamb)]
  rfl

/-- Computable `Decidable` instance for regularity of an unambiguous eq-restricted
zero-divisor-avoiding `WTAh` over a zero-sum free commutative semiring (Corollary `cor:reg decid`,
`main.tex:800-803`). -/
def decidableIsRegularSeries [Subsingleton (AddUnits S)]
    [Finite Γ] [Fintype Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous) :
    Decidable (IsRegularSeries A.series) :=
  decidable_of_iff (A.decideRegularity bot hEqR = true)
    (isRegularSeries_iff_decideRegularity A bot hEqR hzd hunamb).symm

/-- Specialization of Corollary `cor:reg decid` to zero-sum free, zero-divisor-free nontrivial
commutative semirings (e.g. `𝔹`, `ℕ`, tropical/arctic semirings) when all rule weights are
nonzero. -/
def decidableIsRegularSeries_of_noZeroDivisors [Subsingleton (AddUnits S)]
    [NoZeroDivisors S] [Nontrivial S]
    [Finite Γ] [Fintype Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hwt : ∀ r ∈ A.rules, A.wt r ≠ 0) (hunamb : A.IsUnambiguous) :
    Decidable (IsRegularSeries A.series) :=
  decidableIsRegularSeries A bot hEqR (avoidsZeroDivisors_of_noZeroDivisors hwt) hunamb

end WTAh

/-! ### Corollary `cor:hom decid` (`main.tex:1041-1045`) -/

section HomDecidability

variable {S : Type w} [CommSemiring S]
variable {Γ : Type u} {Δ : Type v} {rk₁ : Γ → ℕ} {rk₂ : Δ → ℕ} {Q : Type*}

/-- Soundness and completeness of `(homImageWTAh A hWTA h hne).decideRegularity` for deciding
regularity of `h_⟦A⟧` over a nontrivial zero-sum free commutative semiring (Corollary
`cor:hom decid`, `main.tex:1041-1045`). -/
theorem isRegularSeries_homImage_iff_decideRegularity [Subsingleton (AddUnits S)] [Nontrivial S]
    [Finite Γ] [Fintype Δ] [Fintype Q]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA) (hzd : A.AvoidsZeroDivisors)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    (htf : h.IsTetrisFree) (hhunamb : A.IsHomUnambiguous h) :
    IsRegularSeries (TreeHom.homImage h A.series) ↔
      (homImageWTAh A hWTA h hne).decideRegularity none
        (isEqRestricted_homImageWTAh A hWTA h hne) = true := by
  rw [← series_homImageWTAh A hWTA h hne hnd]
  exact WTAh.isRegularSeries_iff_decideRegularity (homImageWTAh A hWTA h hne) none
    (isEqRestricted_homImageWTAh A hWTA h hne)
    (avoidsZeroDivisors_homImageWTAh A hWTA hzd h hne hnd)
    (isUnambiguous_homImageWTAh A hWTA h hne hnd htf hhunamb)

/-- Computable decision procedure for the restricted weighted HOM-problem (Corollary
`cor:hom decid`, `main.tex:1041-1045`), handling both trivial (`0 = 1`) and nontrivial zero-sum
free commutative semirings. -/
def homImageDecideRegularity [DecidableEq S]
    [Fintype Δ] [Fintype Q] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) : Bool :=
  if (0 : S) = 1 then true
  else (homImageWTAh A hWTA h hne).decideRegularity none
    (isEqRestricted_homImageWTAh A hWTA h hne)

/-- Soundness and completeness of `homImageDecideRegularity` (Corollary `cor:hom decid`,
`main.tex:1041-1045`). -/
theorem isRegularSeries_homImage_iff [Subsingleton (AddUnits S)] [DecidableEq S]
    [Finite Γ] [Fintype Δ] [Fintype Q]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA) (hzd : A.AvoidsZeroDivisors)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    (htf : h.IsTetrisFree) (hhunamb : A.IsHomUnambiguous h) :
    IsRegularSeries (TreeHom.homImage h A.series) ↔
      homImageDecideRegularity A hWTA h hne = true := by
  unfold homImageDecideRegularity
  by_cases h01 : (0 : S) = 1
  · simp only [h01, ↓reduceIte, iff_true]
    have : Subsingleton S := subsingleton_of_zero_eq_one h01
    exact isRegularSeries_of_subsingleton (S := S) _
  · simp only [h01, ↓reduceIte]
    have : Nontrivial S := nontrivial_of_ne 0 1 h01
    exact isRegularSeries_homImage_iff_decideRegularity A hWTA hzd h hne hnd htf hhunamb

/-- Computable `Decidable` instance for the restricted weighted HOM-problem (Corollary
`cor:hom decid`, `main.tex:1041-1045`). -/
def decidableIsRegularSeries_homImage [Subsingleton (AddUnits S)] [DecidableEq S]
    [Finite Γ] [Fintype Δ] [Fintype Q]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA) (hzd : A.AvoidsZeroDivisors)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    (htf : h.IsTetrisFree) (hhunamb : A.IsHomUnambiguous h) :
    Decidable (IsRegularSeries (TreeHom.homImage h A.series)) :=
  decidable_of_iff (homImageDecideRegularity A hWTA h hne = true)
    (isRegularSeries_homImage_iff A hWTA hzd h hne hnd htf hhunamb).symm

/-- Specialization of Corollary `cor:hom decid` to zero-sum free, zero-divisor-free nontrivial
commutative semirings (e.g. `𝔹`, `ℕ`, tropical/arctic semirings) when all rule weights of `A` are
nonzero. -/
def decidableIsRegularSeries_homImage_of_noZeroDivisors [Subsingleton (AddUnits S)]
    [NoZeroDivisors S] [Nontrivial S] [DecidableEq S]
    [Finite Γ] [Fintype Δ] [Fintype Q]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA) (hwt : ∀ r ∈ A.rules, A.wt r ≠ 0)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    (htf : h.IsTetrisFree) (hhunamb : A.IsHomUnambiguous h) :
    Decidable (IsRegularSeries (TreeHom.homImage h A.series)) :=
  decidableIsRegularSeries_homImage A hWTA (WTAh.avoidsZeroDivisors_of_noZeroDivisors hwt)
    h hne hnd htf hhunamb

end HomDecidability

end

end Papers.arxiv_2309_02761
