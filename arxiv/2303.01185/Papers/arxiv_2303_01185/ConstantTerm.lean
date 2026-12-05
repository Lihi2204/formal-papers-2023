module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoce Xin, Xinyu Xu, "A polynomial time
   algorithm for calculating Fourier-Dedekind sums", arXiv:2303.01185,
   https://arxiv.org/abs/2303.01185v1, DOI: https://doi.org/10.1080/10586458.2024.2364264.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01185.Basic
public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm

import PaperLib.AlgebraicGeometry.Enumerative.QuantumKTheory.CyclotomicFraction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring

/-!
# Underlined-Factor Constant Terms and Parameterized Limit Formula

This module formalizes the underlined-factor constant-term calculus and parameterized limit
representation of Fourier–Dedekind sums from Guoce Xin and Xinyu Xu, *A polynomial time algorithm
for calculating Fourier-Dedekind sums* (`arXiv:2303.01185v1`, `FDsums4.tex`), Section 2.1:

- The underlined-factor constant-term operator `underlineConstTerm` on `RatFunc K` (Definition 2),
  extracting $\sum_{s \in I} A_s(0)$ from a partial-fraction decomposition.
- The cyclotomic underlined constant term $\mathrm{CT}_\lambda \frac{1}{\underline{1 - \lambda^b}}
  F(\lambda)$ and the root-of-unity average identity
  $\frac{1}{b} \sum_{k=1}^{b-1} F(\xi_b^k) = \mathrm{CT}_\lambda \frac{1}{\underline{1 - \lambda^b}}
  F(\lambda) - \frac{1}{b} F(1)$ (Proposition `\label{com-F}`).
- The parameterized rational function $Q_z$ for $n \in \mathbb{Z}$ and limit formula
  $s_n(a_1, \dots, a_d; b) = \lim_{z \to \mathbf{1}} (Q_z - \frac{1}{b \prod_j (1 - z_j)})$
  (Corollary 4).

## Main declarations

- `Papers.arxiv_2303_01185.underlineConstTerm`,
  `Papers.arxiv_2303_01185.underlineConstTerm_div_one_sub_C_mul_X_pow`,
  `Papers.arxiv_2303_01185.underlineConstTerm_eq_sum_eval_zero`: the underlined-factor
  constant-term operator and its partial-fraction evaluation.
- `Papers.arxiv_2303_01185.rootsOfUnityFinset`,
  `Papers.arxiv_2303_01185.cyclotomicUnderlineCT`,
  `Papers.arxiv_2303_01185.cyclotomicUnderlineCT_div_one_sub_X_pow`,
  `Papers.arxiv_2303_01185.avg_rootOfUnity_eval_eq_underlineConstTerm_sub`: cyclotomic
  underlined constant term and root-of-unity average identity.
- `Papers.arxiv_2303_01185.paramIntegrand`,
  `Papers.arxiv_2303_01185.paramFourierDedekindCT`,
  `Papers.arxiv_2303_01185.paramFourierDedekindSum`,
  `Papers.arxiv_2303_01185.paramFourierDedekindSum_eq_CT_sub`,
  `Papers.arxiv_2303_01185.tendsto_paramFourierDedekindCT_sub_eq_fourierDedekindSum`:
  parameterized constant-term representation and limit at $z_i = 1$.

## Source correspondence

- `FDsums4.tex`:
  - Definition 2 (lines 218–223): `Papers.arxiv_2303_01185.underlineConstTerm`,
    `Papers.arxiv_2303_01185.underlineConstTerm_eq_sum_eval_zero`.
  - Proposition `\label{com-F}` (lines 226–239):
    `Papers.arxiv_2303_01185.cyclotomicUnderlineCT_div_one_sub_X_pow`,
    `Papers.arxiv_2303_01185.avg_rootOfUnity_eval_eq_underlineConstTerm_sub`.
  - Corollary 4 (lines 240–254): `Papers.arxiv_2303_01185.paramIntegrand`,
    `Papers.arxiv_2303_01185.paramFourierDedekindCT`,
    `Papers.arxiv_2303_01185.paramFourierDedekindSum`,
    `Papers.arxiv_2303_01185.paramFourierDedekindSum_eq_CT_sub`,
    `Papers.arxiv_2303_01185.tendsto_paramFourierDedekindCT_sub_eq_fourierDedekindSum`.

## Formalization Notes

None for the results in this module. (See `README.md#formalization-notes` for the missing
factor $1/7$ in Example 6.)
-/

public section

open scoped Polynomial
open Finset Filter Topology PaperLib

namespace Papers.arxiv_2303_01185

/-! ### 1. Underlined-factor constant-term operator -/

section UnderlineConstTerm

variable {K : Type*} [Field K]

/-- Given a finite set `R ⊆ Kˣ` of nonzero poles (the roots of the underlined denominator
$\prod_{s \in I} (1 - u_s \lambda^{a_s})$), `underlineConstTerm R hR E` sums
`RatFunc.polarConstTerm r (hR r hr) E` over all `r ∈ R`. When `E` decomposes as
`L + ∑_{s ∈ S} A_s(λ) / (1 - u_s λ^{a_s})` with each `1 - u_s λ^{a_s}` splitting into distinct
linear factors over `K`, this extracts $\sum_{s \in I} A_s(0)$. -/
noncomputable def underlineConstTerm (R : Finset K) (hR : ∀ r ∈ R, r ≠ 0) : RatFunc K →ₗ[K] K where
  toFun E := ∑ r ∈ R.attach, RatFunc.polarConstTerm r.1 (hR r.1 r.2) E
  map_add' E₁ E₂ := by simp [Finset.sum_add_distrib]
  map_smul' c E := by simp [Finset.mul_sum]

/-- Definitional unfolding of `underlineConstTerm`. -/
theorem underlineConstTerm_def (R : Finset K) (hR : ∀ r ∈ R, r ≠ 0) (E : RatFunc K) :
    underlineConstTerm R hR E = ∑ r ∈ R.attach, RatFunc.polarConstTerm r.1 (hR r.1 r.2) E := by
  rfl

@[simp, grind =]
theorem underlineConstTerm_empty (E : RatFunc K) :
    underlineConstTerm (∅ : Finset K) (by simp) E = 0 := by
  simp [underlineConstTerm_def]

/-- `underlineConstTerm` vanishes on every Laurent polynomial `L ∈ K[λ, λ⁻¹]`. -/
theorem underlineConstTerm_eq_zero_of_mem_laurentPoly (R : Finset K) (hR : ∀ r ∈ R, r ≠ 0)
    {L : RatFunc K} (hL : L ∈ RatFunc.laurentPolySubmodule K) :
    underlineConstTerm R hR L = 0 := by
  rw [underlineConstTerm_def]
  exact Finset.sum_eq_zero fun r _ ↦
    RatFunc.polarConstTerm_eq_zero_of_mem_laurentPoly (hR r.1 r.2) hL

/-- `underlineConstTerm` vanishes on `p / g` when `g` has no root in `R`. -/
theorem underlineConstTerm_div_eq_zero_of_forall_eval_ne_zero (R : Finset K) (hR : ∀ r ∈ R, r ≠ 0)
    (p : K[X]) {g : K[X]} (hg : ∀ r ∈ R, g.eval r ≠ 0) :
    underlineConstTerm R hR
        (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) g) = 0 := by
  rw [underlineConstTerm_def]
  exact Finset.sum_eq_zero fun r _ ↦
    RatFunc.polarConstTerm_div_eq_zero_of_eval_ne_zero (hR r.1 r.2) p (hg r.1 r.2)

/-- Evaluation of `underlineConstTerm` on a split partial-fraction term `A(λ) / (1 - u λ^a)`:
if `1 - u λ^a = ∏ r ∈ R, (1 - r⁻¹ λ)` splits into distinct linear factors over `K` with
`deg A < R.card`, then `underlineConstTerm R hR (A(λ) / (1 - u λ^a)) = A(0)`. -/
theorem underlineConstTerm_div_one_sub_C_mul_X_pow {R : Finset K} (hR : ∀ r ∈ R, r ≠ 0)
    {u : K} {a : ℕ}
    (hfac : (1 - Polynomial.C u * Polynomial.X ^ a : K[X]) =
      ∏ r ∈ R, (1 - Polynomial.C r⁻¹ * Polynomial.X))
    {A : K[X]} (hdeg : A.degree < (R.card : WithBot ℕ)) :
    underlineConstTerm R hR
        (algebraMap K[X] (RatFunc K) A / (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a)) =
      A.eval 0 := by
  classical
  have hprod_rat : (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a) =
      ∏ r ∈ R, (1 - RatFunc.C r⁻¹ * (RatFunc.X : RatFunc K)) ^ 1 := by
    have hmap := congrArg (algebraMap K[X] (RatFunc K)) hfac
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hmap
  obtain ⟨⟨L₁, B⟩, ⟨hL₁, _, hBdeg, hEq⟩, _⟩ :=
    RatFunc.existsUnique_pfd_nonzero_poles (K := K) R (a := id) hR
      (fun r₁ _ r₂ _ h ↦ h) (fun _ ↦ 1) (RatFunc.algebraMap_mem_laurentPolySubmodule A)
  dsimp only [id] at hL₁ hBdeg hEq
  have hreduced_lhs :
      algebraMap K[X] (RatFunc K) A / (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a) ∈
        RatFunc.reducedSubmodule K := by
    rw [RatFunc.mem_reducedSubmodule_iff_exists_degree_lt]
    refine ⟨A, 1 - Polynomial.C u * Polynomial.X ^ a, ?_, ?_, ?_⟩
    · rw [hfac, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ by simp
    · rw [hfac, Polynomial.degree_prod]
      have hdeg_lin : ∀ r ∈ R, (1 - Polynomial.C r⁻¹ * Polynomial.X : K[X]).degree = 1 := by
        intro r hr
        have hr' : r⁻¹ ≠ 0 := inv_ne_zero (hR r hr)
        have hlin : (1 - Polynomial.C r⁻¹ * Polynomial.X : K[X]) =
            Polynomial.C (-r⁻¹) * (Polynomial.X - Polynomial.C r) := by
          rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ (hR r hr)]
          simp only [map_neg, map_one]; ring
        rw [hlin, Polynomial.degree_C_mul (neg_ne_zero.mpr hr'), Polynomial.degree_X_sub_C]
      rw [Finset.sum_congr rfl hdeg_lin, Finset.sum_const, nsmul_one]
      exact hdeg
    · simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hreduced_rhs :
      (∑ r ∈ R, algebraMap K[X] (RatFunc K) (B r) / (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1) ∈
        RatFunc.reducedSubmodule K := by
    refine Submodule.sum_mem _ fun r hr ↦ ?_
    rw [RatFunc.mem_reducedSubmodule_iff_exists_degree_lt]
    refine ⟨B r, 1 - Polynomial.C r⁻¹ * Polynomial.X, ?_, ?_, ?_⟩
    · simp
    · have hr' : r⁻¹ ≠ 0 := inv_ne_zero (hR r hr)
      have hlin : (1 - Polynomial.C r⁻¹ * Polynomial.X : K[X]) =
          Polynomial.C (-r⁻¹) * (Polynomial.X - Polynomial.C r) := by
        rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ (hR r hr)]
        simp only [map_neg, map_one]; ring
      rw [hlin, Polynomial.degree_C_mul (neg_ne_zero.mpr hr'), Polynomial.degree_X_sub_C]
      exact hBdeg r hr
    · simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [← hprod_rat] at hEq
  have hL₁_zero : L₁ = 0 := by
    have hL₁_red : L₁ ∈ RatFunc.reducedSubmodule K := by
      have : L₁ = (algebraMap K[X] (RatFunc K) A / (1 - RatFunc.C u * RatFunc.X ^ a)) -
          ∑ r ∈ R, algebraMap K[X] (RatFunc K) (B r) / (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1 := by
        linear_combination -hEq
      rw [this]
      exact Submodule.sub_mem _ hreduced_lhs hreduced_rhs
    exact Submodule.disjoint_def.mp (RatFunc.isCompl_laurentPoly_reduced K).disjoint _ hL₁ hL₁_red
  subst hL₁_zero
  rw [zero_add] at hEq
  have hct : underlineConstTerm R hR
        (algebraMap K[X] (RatFunc K) A / (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a)) =
      ∑ r ∈ R, (B r).eval 0 := by
    rw [underlineConstTerm_def]
    have hterm : ∀ r : {x // x ∈ R},
        RatFunc.polarConstTerm r.1 (hR r.1 r.2)
          (algebraMap K[X] (RatFunc K) A / (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a)) =
        (B r.1).eval 0 := fun r ↦
      RatFunc.polarConstTerm_eq_eval_zero_of_pfd (a := id) hR (fun r₁ _ r₂ _ h ↦ h)
        (Submodule.zero_mem _) hBdeg (by simpa using hEq) r.2
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_attach R fun r ↦ (B r).eval 0]
  have heval_lhs : RatFunc.evalAt 0
      (algebraMap K[X] (RatFunc K) A / (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a)) =
      A.eval 0 := by
    have hq_rat : (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a) =
        algebraMap K[X] (RatFunc K) (1 - Polynomial.C u * Polynomial.X ^ a) := by
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have hq0 : (1 - Polynomial.C u * Polynomial.X ^ a : K[X]).eval 0 = 1 := by
      rw [hfac, Polynomial.eval_prod]
      exact Finset.prod_eq_one fun r _ ↦ by simp
    rw [hq_rat, RatFunc.evalAt_div_of_eval_ne_zero A (by rw [hq0]; exact one_ne_zero), hq0, div_one]
  have heval_rhs : RatFunc.evalAt 0
      (∑ r ∈ R, algebraMap K[X] (RatFunc K) (B r) / (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1) =
      ∑ r ∈ R, (B r).eval 0 := by
    have hreg : ∀ r ∈ R,
        (algebraMap K[X] (RatFunc K) (B r) / (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1).denom.eval 0 ≠
          0 := by
      intro r _
      have hdiv_eq : algebraMap K[X] (RatFunc K) (B r) / (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1 =
          algebraMap K[X] (RatFunc K) (B r) /
            algebraMap K[X] (RatFunc K) (1 - Polynomial.C r⁻¹ * Polynomial.X) := by
        simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [hdiv_eq]
      obtain ⟨w, hw⟩ := RatFunc.denom_div_dvd (B r) (1 - Polynomial.C r⁻¹ * Polynomial.X)
      intro h0
      have h1 : (1 - Polynomial.C r⁻¹ * Polynomial.X : K[X]).eval 0 = 0 := by
        rw [hw, Polynomial.eval_mul, h0, zero_mul]
      simp at h1
    have hsum_eval : ∀ (T : Finset K), T ⊆ R →
        (∑ r ∈ T, algebraMap K[X] (RatFunc K) (B r) /
          (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1).denom.eval 0 ≠ 0 ∧
        RatFunc.evalAt 0
          (∑ r ∈ T, algebraMap K[X] (RatFunc K) (B r) / (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1) =
          ∑ r ∈ T, (B r).eval 0 := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp
      | @insert r₀ T' hr₀ ih =>
        intro hsub
        have hr₀R : r₀ ∈ R := hsub (Finset.mem_insert_self r₀ T')
        have hT'R : T' ⊆ R := (Finset.subset_insert r₀ T').trans hsub
        obtain ⟨hdenT', hevalT'⟩ := ih hT'R
        have hdenr₀ := hreg r₀ hr₀R
        have hevalr₀ : RatFunc.evalAt 0
            (algebraMap K[X] (RatFunc K) (B r₀) / (1 - RatFunc.C r₀⁻¹ * RatFunc.X) ^ 1) =
            (B r₀).eval 0 := by
          have hdiv_eq : algebraMap K[X] (RatFunc K) (B r₀) /
                (1 - RatFunc.C r₀⁻¹ * RatFunc.X) ^ 1 =
              algebraMap K[X] (RatFunc K) (B r₀) /
                algebraMap K[X] (RatFunc K) (1 - Polynomial.C r₀⁻¹ * Polynomial.X) := by
            simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
          rw [hdiv_eq, RatFunc.evalAt_div_of_eval_ne_zero (B r₀) (by simp)]
          simp
        rw [Finset.sum_insert hr₀, Finset.sum_insert hr₀]
        refine ⟨?_, ?_⟩
        · obtain ⟨w, hw⟩ := RatFunc.denom_add_dvd
            (algebraMap K[X] (RatFunc K) (B r₀) / (1 - RatFunc.C r₀⁻¹ * RatFunc.X) ^ 1)
            (∑ r ∈ T', algebraMap K[X] (RatFunc K) (B r) / (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1)
          intro h0
          have hm : (algebraMap K[X] (RatFunc K) (B r₀) /
                (1 - RatFunc.C r₀⁻¹ * RatFunc.X) ^ 1).denom.eval 0 *
              (∑ r ∈ T', algebraMap K[X] (RatFunc K) (B r) /
                (1 - RatFunc.C r⁻¹ * RatFunc.X) ^ 1).denom.eval 0 = 0 := by
            rw [← Polynomial.eval_mul, hw, Polynomial.eval_mul, h0, zero_mul]
          exact mul_ne_zero hdenr₀ hdenT' hm
        · rw [RatFunc.evalAt_add hdenr₀ hdenT', hevalr₀, hevalT']
    exact (hsum_eval R (Subset.refl R)).2
  rw [hct, ← heval_rhs, ← hEq, heval_lhs]

/-- Multi-factor partial fraction evaluation of `underlineConstTerm`: for a decomposition
`E = L + ∑_{s ∈ S} A_s(λ) / (1 - u_s λ^{a_s})` where each factor `1 - u_s λ^{a_s}` splits over `K`
into distinct linear factors with pairwise disjoint root sets `R_s ⊆ Kˣ` and `deg A_s < a_s`,
applying `underlineConstTerm` to `⋃_{s ∈ I} R_s` for `I ⊆ S` extracts `∑_{s ∈ I} A_s(0)`. -/
theorem underlineConstTerm_eq_sum_eval_zero {ι : Type*} [DecidableEq K]
    {S I : Finset ι} (hIS : I ⊆ S) (R : ι → Finset K)
    (hR : ∀ s ∈ S, ∀ r ∈ R s, r ≠ 0)
    (hdisj : Set.Pairwise (S : Set ι) fun s₁ s₂ ↦ Disjoint (R s₁) (R s₂))
    (u : ι → K) (a : ι → ℕ)
    (hfac : ∀ s ∈ S, (1 - Polynomial.C (u s) * Polynomial.X ^ a s : K[X]) =
      ∏ r ∈ R s, (1 - Polynomial.C r⁻¹ * Polynomial.X))
    (A : ι → K[X]) (hdeg : ∀ s ∈ S, (A s).degree < ((R s).card : WithBot ℕ))
    {L : RatFunc K} (hL : L ∈ RatFunc.laurentPolySubmodule K)
    {E : RatFunc K}
    (hE : E = L + ∑ s ∈ S,
      algebraMap K[X] (RatFunc K) (A s) / (1 - RatFunc.C (u s) * (RatFunc.X : RatFunc K) ^ a s)) :
    underlineConstTerm (I.biUnion R)
        (fun r hr ↦ let ⟨s, hs, hrs⟩ := Finset.mem_biUnion.mp hr; hR s (hIS hs) r hrs) E =
      ∑ s ∈ I, (A s).eval 0 := by
  classical
  have hRU : ∀ r ∈ I.biUnion R, r ≠ 0 := fun r hr ↦
    let ⟨s, hs, hrs⟩ := Finset.mem_biUnion.mp hr; hR s (hIS hs) r hrs
  rw [hE, map_add, underlineConstTerm_eq_zero_of_mem_laurentPoly _ _ hL, zero_add, map_sum]
  have hsplit_union : ∀ (f : RatFunc K),
      underlineConstTerm (I.biUnion R) hRU f =
        ∑ t ∈ I.attach, underlineConstTerm (R t.1) (hR t.1 (hIS t.2)) f := by
    intro f
    have hdisjI : Set.Pairwise (I : Set ι) fun s₁ s₂ ↦ Disjoint (R s₁) (R s₂) :=
      hdisj.mono (Finset.coe_subset.mpr hIS)
    rw [underlineConstTerm_def]
    let g : K → K := fun r ↦ if hr : r ≠ 0 then RatFunc.polarConstTerm r hr f else 0
    have h1 : ∑ r ∈ (I.biUnion R).attach, RatFunc.polarConstTerm r.1 (hRU r.1 r.2) f =
        ∑ r ∈ I.biUnion R, g r := by
      rw [← Finset.sum_attach (I.biUnion R) g]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [g, hRU r.1 r.2]
    rw [h1, Finset.sum_biUnion hdisjI, ← Finset.sum_attach I fun t ↦ ∑ r ∈ R t, g r]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [underlineConstTerm_def, ← Finset.sum_attach (R t.1) g]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g, hR t.1 (hIS t.2) r.1 r.2]
  have hterm : ∀ s ∈ S,
      underlineConstTerm (I.biUnion R) hRU
        (algebraMap K[X] (RatFunc K) (A s) /
          (1 - RatFunc.C (u s) * (RatFunc.X : RatFunc K) ^ a s)) =
      if s ∈ I then (A s).eval 0 else 0 := by
    intro s hs
    rw [hsplit_union]
    have hzero_ne : ∀ t : {x // x ∈ I}, t.1 ≠ s →
        underlineConstTerm (R t.1) (hR t.1 (hIS t.2))
          (algebraMap K[X] (RatFunc K) (A s) /
            (1 - RatFunc.C (u s) * (RatFunc.X : RatFunc K) ^ a s)) = 0 := by
      intro t hts
      have hq_rat : (1 - RatFunc.C (u s) * (RatFunc.X : RatFunc K) ^ a s) =
          algebraMap K[X] (RatFunc K) (1 - Polynomial.C (u s) * Polynomial.X ^ a s) := by
        simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [hq_rat]
      refine underlineConstTerm_div_eq_zero_of_forall_eval_ne_zero (R t.1) _ (A s) fun r hr ↦ ?_
      rw [hfac s hs, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun r' hr' ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, sub_ne_zero]
      intro h1
      have hreq : r = r' := by
        have hr'0 := hR s hs r' hr'
        calc r = r' * (r'⁻¹ * r) := by rw [← mul_assoc, mul_inv_cancel₀ hr'0, one_mul]
          _ = r' := by rw [← h1, mul_one]
      subst hreq
      exact Finset.disjoint_left.mp (hdisj (hIS t.2) hs hts) hr hr'
    split_ifs with hsI
    · rw [Finset.sum_eq_single ⟨s, hsI⟩
        (fun t _ hne ↦ hzero_ne t (fun h ↦ hne (Subtype.ext h)))
        (fun h ↦ absurd (Finset.mem_attach I ⟨s, hsI⟩) h)]
      exact underlineConstTerm_div_one_sub_C_mul_X_pow (hR s hs) (hfac s hs) (hdeg s hs)
    · exact Finset.sum_eq_zero fun t _ ↦ hzero_ne t (fun h ↦ hsI (h ▸ t.2))
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIS]

end UnderlineConstTerm

/-! ### 2. Cyclotomic underlined constant term and root-of-unity average -/

section PropositionComF

/-- The finset of all `b`-th roots of unity `{ξ_b^k | k = 0, …, b - 1}` in `ℂ`. -/
noncomputable def rootsOfUnityFinset (b : ℕ) : Finset ℂ :=
  (Finset.range b).image fun k ↦ (rootOfUnity b) ^ k

/-- Definitional unfolding of `rootsOfUnityFinset`. -/
theorem rootsOfUnityFinset_def (b : ℕ) :
    rootsOfUnityFinset b = (Finset.range b).image fun k ↦ (rootOfUnity b) ^ k := by
  rfl

@[simp, grind =]
theorem mem_rootsOfUnityFinset_iff {b : ℕ} {z : ℂ} :
    z ∈ rootsOfUnityFinset b ↔ ∃ k < b, (rootOfUnity b) ^ k = z := by
  simp [rootsOfUnityFinset_def]

/-- Every element of `rootsOfUnityFinset b` is nonzero. -/
theorem rootsOfUnityFinset_ne_zero {b : ℕ} : ∀ r ∈ rootsOfUnityFinset b, r ≠ 0 := by
  intro r hr
  obtain ⟨k, _, rfl⟩ := mem_rootsOfUnityFinset_iff.mp hr
  exact pow_ne_zero k (rootOfUnity_ne_zero b)

/-- The `b`-th roots of unity `ξ_b^k` (`0 ≤ k < b`) are pairwise distinct. -/
theorem injOn_rootOfUnity_pow {b : ℕ} (hb : b ≠ 0) :
    Set.InjOn (fun k : ℕ ↦ (rootOfUnity b) ^ k) (Finset.range b : Set ℕ) :=
  (isPrimitiveRoot_rootOfUnity hb).injOn_pow

/-- The underlined-factor constant term operator `CT_λ (1 / underline(1 - λ^b)) F(λ)` on
`RatFunc ℂ` for `b ≥ 1`, summing `RatFunc.polarConstTerm` over all `b`-th roots of unity. -/
noncomputable def cyclotomicUnderlineCT (b : ℕ) : RatFunc ℂ →ₗ[ℂ] ℂ :=
  underlineConstTerm (rootsOfUnityFinset b) rootsOfUnityFinset_ne_zero

/-- Definitional unfolding of `cyclotomicUnderlineCT`. -/
theorem cyclotomicUnderlineCT_def (b : ℕ) (E : RatFunc ℂ) :
    cyclotomicUnderlineCT b E =
      underlineConstTerm (rootsOfUnityFinset b) rootsOfUnityFinset_ne_zero E := by
  rfl

/-- For `b ≥ 1` and any `F : RatFunc ℂ` regular at every `b`-th root of unity
(`F.denom(ξ_b^k) ≠ 0` for `0 ≤ k < b`),
$$\mathrm{CT}_\lambda \frac{1}{\underline{1 - \lambda^b}} F(\lambda)
  = \frac{1}{b} \sum_{k=0}^{b-1} F(\xi_b^k).$$ -/
theorem cyclotomicUnderlineCT_div_one_sub_X_pow {b : ℕ} (hb : 1 ≤ b) (F : RatFunc ℂ)
    (hF : ∀ k < b, F.denom.eval ((rootOfUnity b) ^ k) ≠ 0) :
    cyclotomicUnderlineCT b (F / (1 - (RatFunc.X : RatFunc ℂ) ^ b)) =
      ((b : ℂ)⁻¹) * ∑ k ∈ Finset.range b, RatFunc.evalAt ((rootOfUnity b) ^ k) F := by
  have hb0 : b ≠ 0 := by omega
  have hprim := isPrimitiveRoot_rootOfUnity hb0
  have hfac : (1 - Polynomial.X ^ b : ℂ[X]) =
      ∏ k ∈ Finset.range b, (1 - Polynomial.C ((rootOfUnity b) ^ k) * Polynomial.X) :=
    PaperLib.IsPrimitiveRoot.one_sub_X_pow_eq_prod hb hprim
  have hterm : ∀ j < b,
      RatFunc.polarConstTerm ((rootOfUnity b) ^ j) (pow_ne_zero j (rootOfUnity_ne_zero b))
        (F / (1 - (RatFunc.X : RatFunc ℂ) ^ b)) =
      ((b : ℂ)⁻¹) * RatFunc.evalAt ((rootOfUnity b) ^ j) F := by
    intro j hj
    have hinv_root : ∃ m < b, (rootOfUnity b) ^ m = ((rootOfUnity b) ^ j)⁻¹ := by
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨0, by omega, by simp⟩
      · refine ⟨b - j, by omega, ?_⟩
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_add, Nat.sub_add_cancel hj.le, rootOfUnity_pow_self hb0]
    obtain ⟨m, hm, hm_eq⟩ := hinv_root
    let G : ℂ[X] := ∏ k ∈ (Finset.range b).erase m,
      (1 - Polynomial.C ((rootOfUnity b) ^ k) * Polynomial.X)
    have h1_sub : (1 - Polynomial.X ^ b : ℂ[X]) =
        (1 - Polynomial.C (((rootOfUnity b) ^ j)⁻¹) * Polynomial.X) * G := by
      rw [hfac, ← hm_eq, ← Finset.mul_prod_erase (Finset.range b) _ (Finset.mem_range.mpr hm)]
    have hG_eval : G.eval ((rootOfUnity b) ^ j) = (b : ℂ) := by
      have hderiv := congrArg (fun p : ℂ[X] ↦ (Polynomial.derivative p).eval ((rootOfUnity b) ^ j))
        h1_sub
      have hmul_inv : ((rootOfUnity b) ^ j)⁻¹ * (rootOfUnity b) ^ j = 1 :=
        inv_mul_cancel₀ (pow_ne_zero j (rootOfUnity_ne_zero b))
      have hpow_b : ((rootOfUnity b) ^ j) ^ b = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, rootOfUnity_pow_self hb0, one_pow]
      have hpow_pred : ((rootOfUnity b) ^ j) ^ (b - 1) = ((rootOfUnity b) ^ j)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_succ, Nat.sub_add_cancel hb, hpow_b]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow,
        Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_neg,
        hmul_inv, sub_self, zero_mul, zero_sub, add_zero, zero_add, mul_one, hpow_pred] at hderiv
      have hne : -(((rootOfUnity b) ^ j)⁻¹) ≠ 0 :=
        neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero j (rootOfUnity_ne_zero b)))
      exact mul_left_cancel₀ hne (by linear_combination -hderiv)
    have hG_ne : G.eval ((rootOfUnity b) ^ j) ≠ 0 := by
      rw [hG_eval]; exact Nat.cast_ne_zero.mpr hb0
    have hden_ne : (F.denom * G).eval ((rootOfUnity b) ^ j) ≠ 0 := by
      rw [Polynomial.eval_mul]; exact mul_ne_zero (hF j hj) hG_ne
    have hrew : F / (1 - (RatFunc.X : RatFunc ℂ) ^ b) =
        (algebraMap ℂ[X] (RatFunc ℂ) F.num / algebraMap ℂ[X] (RatFunc ℂ) (F.denom * G)) /
          (1 - RatFunc.C (((rootOfUnity b) ^ j)⁻¹) * RatFunc.X) := by
      conv_lhs => rw [← RatFunc.num_div_denom F]
      have hfac_rat : (1 - (RatFunc.X : RatFunc ℂ) ^ b) =
          (1 - RatFunc.C (((rootOfUnity b) ^ j)⁻¹) * RatFunc.X) *
            algebraMap ℂ[X] (RatFunc ℂ) G := by
        have hmap := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) h1_sub
        simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hmap
      rw [hfac_rat, map_mul, div_div, div_div, mul_assoc,
        mul_comm (algebraMap ℂ[X] (RatFunc ℂ) G), ← mul_assoc]
    rw [hrew,
      RatFunc.polarConstTerm_div_one_sub (pow_ne_zero j (rootOfUnity_ne_zero b)) F.num hden_ne,
      Polynomial.eval_mul, hG_eval, RatFunc.evalAt_def]
    ring
  rw [cyclotomicUnderlineCT_def, underlineConstTerm_def]
  let g : ℂ → ℂ := fun r ↦
    if hr : r ≠ 0 then RatFunc.polarConstTerm r hr (F / (1 - (RatFunc.X : RatFunc ℂ) ^ b)) else 0
  have h1 : ∑ r ∈ (rootsOfUnityFinset b).attach,
        RatFunc.polarConstTerm r.1 (rootsOfUnityFinset_ne_zero r.1 r.2)
          (F / (1 - (RatFunc.X : RatFunc ℂ) ^ b)) =
      ∑ r ∈ rootsOfUnityFinset b, g r := by
    rw [← Finset.sum_attach (rootsOfUnityFinset b) g]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g, rootsOfUnityFinset_ne_zero r.1 r.2]
  rw [h1, rootsOfUnityFinset_def, Finset.sum_image (injOn_rootOfUnity_pow hb0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkb := Finset.mem_range.mp hk
  have hkne : (rootOfUnity b) ^ k ≠ 0 := pow_ne_zero k (rootOfUnity_ne_zero b)
  simp only [g, dite_eq_left hkne]
  exact hterm k hkb

/-- **Proposition 3:** If `F ∈ ℂ(λ)` is regular at every `b`-th root of unity
`ξ_b^k` (`k = 1, …, b`), then for `b ≥ 1`,
$$\frac{1}{b} \sum_{k=1}^{b-1} F(\xi_b^k) =
  \mathrm{CT}_\lambda \frac{1}{\underline{1 - \lambda^b}} F(\lambda) - \frac{1}{b} F(1).$$ -/
theorem avg_rootOfUnity_eval_eq_underlineConstTerm_sub {b : ℕ} (hb : 1 ≤ b) (F : RatFunc ℂ)
    (hF : ∀ k ∈ Finset.Icc 1 b, F.denom.eval ((rootOfUnity b) ^ k) ≠ 0) :
    ((b : ℂ)⁻¹) * ∑ k ∈ Finset.Ico 1 b, RatFunc.evalAt ((rootOfUnity b) ^ k) F =
      cyclotomicUnderlineCT b (F / (1 - (RatFunc.X : RatFunc ℂ) ^ b)) -
        ((b : ℂ)⁻¹) * RatFunc.evalAt 1 F := by
  have hb0 : b ≠ 0 := by omega
  have hF_range : ∀ k < b, F.denom.eval ((rootOfUnity b) ^ k) ≠ 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simpa [rootOfUnity_pow_self hb0] using hF b (Finset.mem_Icc.mpr ⟨hb, le_rfl⟩)
    · exact hF k (Finset.mem_Icc.mpr ⟨by omega, hk.le⟩)
  rw [cyclotomicUnderlineCT_div_one_sub_X_pow hb F hF_range]
  have hrange : Finset.range b = insert 0 (Finset.Ico 1 b) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero, mul_add]
  ring

end PropositionComF

/-! ### 3. Parameterized constant-term representation and limit at `z_i = 1` -/

section Corollary4

/-- For fixed `z : Fin d → ℂ` and `n : ℤ`, the rational function in `λ`
$$F_z(\lambda) = \frac{\lambda^n}{\prod_{j=1}^d (1 - z_j \lambda^{a_j})}.$$ -/
noncomputable def paramIntegrand {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (z : Fin d → ℂ) : RatFunc ℂ :=
  (RatFunc.X : RatFunc ℂ) ^ n / ∏ j : Fin d, (1 - RatFunc.C (z j) * (RatFunc.X : RatFunc ℂ) ^ a j)

/-- Definitional unfolding of `paramIntegrand`. -/
theorem paramIntegrand_def {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (z : Fin d → ℂ) :
    paramIntegrand n a z =
      (RatFunc.X : RatFunc ℂ) ^ n /
        ∏ j : Fin d, (1 - RatFunc.C (z j) * (RatFunc.X : RatFunc ℂ) ^ a j) := by
  rfl

/-- Representation of `paramIntegrand n a z` as a quotient of explicit polynomials in `ℂ[X]` for
any `n : ℤ` (putting `X ^ n.toNat` in the numerator and `X ^ (-n).toNat` in the denominator). -/
theorem paramIntegrand_eq_div_poly {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (z : Fin d → ℂ) :
    paramIntegrand n a z =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ n.toNat) /
        algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.X ^ (-n).toNat *
            ∏ j : Fin d, (1 - Polynomial.C (z j) * Polynomial.X ^ a j)) := by
  rw [paramIntegrand_def, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
  have hQ : algebraMap ℂ[X] (RatFunc ℂ)
        (∏ j : Fin d, (1 - Polynomial.C (z j) * Polynomial.X ^ a j)) =
      ∏ j : Fin d, (1 - RatFunc.C (z j) * (RatFunc.X : RatFunc ℂ) ^ a j) := by
    simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [hQ, ← div_div]
  congr 1
  have hX_ne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  rcases le_or_gt 0 n with hn | hn
  · have hneg : (-n).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [hneg, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hn]
  · have hpos : n.toNat = 0 := Int.toNat_of_nonpos hn.le
    have hneg : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    rw [hpos, pow_zero, one_div, ← zpow_natCast, hneg, zpow_neg, inv_inv]

/-- Pointwise evaluation of `paramIntegrand n a z` at any nonzero `w ∈ ℂˣ` away from the poles
`1 - z_j w^{a_j} = 0`. -/
theorem evalAt_paramIntegrand {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (z : Fin d → ℂ)
    {w : ℂ} (hw : w ≠ 0) (hz : ∀ j : Fin d, 1 - z j * w ^ a j ≠ 0) :
    (paramIntegrand n a z).denom.eval w ≠ 0 ∧
      RatFunc.evalAt w (paramIntegrand n a z) =
        w ^ n / ∏ j : Fin d, (1 - z j * w ^ a j) := by
  let P : ℂ[X] := Polynomial.X ^ n.toNat
  let D : ℂ[X] :=
    Polynomial.X ^ (-n).toNat * ∏ j : Fin d, (1 - Polynomial.C (z j) * Polynomial.X ^ a j)
  have hD_eval : D.eval w = w ^ (-n).toNat * ∏ j : Fin d, (1 - z j * w ^ a j) := by
    simp [D, Polynomial.eval_prod]
  have hD_ne : D.eval w ≠ 0 := by
    rw [hD_eval]
    exact mul_ne_zero (pow_ne_zero _ hw) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j)
  have hden_ne : (paramIntegrand n a z).denom.eval w ≠ 0 := by
    rw [paramIntegrand_eq_div_poly n a z]
    obtain ⟨q, hq⟩ := RatFunc.denom_div_dvd P D
    intro h0
    exact hD_ne (by rw [hq, Polynomial.eval_mul, h0, zero_mul])
  refine ⟨hden_ne, ?_⟩
  rw [paramIntegrand_eq_div_poly n a z, RatFunc.evalAt_div_of_eval_ne_zero P hD_ne, hD_eval]
  simp only [P, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← div_div]
  congr 1
  rcases le_or_gt 0 n with hn | hn
  · have hneg : (-n).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [hneg, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hn]
  · have hpos : n.toNat = 0 := Int.toNat_of_nonpos hn.le
    have hneg : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    rw [hpos, pow_zero, one_div, ← zpow_natCast, hneg, zpow_neg, inv_inv]

/-- The parameterized constant term
$$Q_z = \mathrm{CT}_\lambda \frac{\lambda^n}{\underline{(1 - \lambda^b)} \prod_{j=1}^d
  (1 - z_j \lambda^{a_j})}.$$ -/
noncomputable def paramFourierDedekindCT {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ)
    (z : Fin d → ℂ) : ℂ :=
  cyclotomicUnderlineCT b (paramIntegrand n a z / (1 - (RatFunc.X : RatFunc ℂ) ^ b))

/-- Definitional unfolding of `paramFourierDedekindCT`. -/
theorem paramFourierDedekindCT_def {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) (z : Fin d → ℂ) :
    paramFourierDedekindCT n a b z =
      cyclotomicUnderlineCT b (paramIntegrand n a z / (1 - (RatFunc.X : RatFunc ℂ) ^ b)) := by
  rfl

/-- The parameterized punctured root-of-unity sum
$$\frac{1}{b} \sum_{k=1}^{b-1} \frac{\xi_b^{kn}}{\prod_{j=1}^d (1 - z_j \xi_b^{k a_j})}.$$ -/
noncomputable def paramFourierDedekindSum {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ)
    (z : Fin d → ℂ) : ℂ :=
  ((b : ℂ)⁻¹) * ∑ k ∈ Finset.Ico 1 b,
    (rootOfUnity b) ^ ((k : ℤ) * n) / ∏ j : Fin d, (1 - z j * (rootOfUnity b) ^ (k * a j))

/-- Definitional unfolding of `paramFourierDedekindSum`. -/
theorem paramFourierDedekindSum_def {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) (z : Fin d → ℂ) :
    paramFourierDedekindSum n a b z =
      ((b : ℂ)⁻¹) * ∑ k ∈ Finset.Ico 1 b,
        (rootOfUnity b) ^ ((k : ℤ) * n) / ∏ j : Fin d, (1 - z j * (rootOfUnity b) ^ (k * a j)) := by
  rfl

@[simp, grind =]
theorem paramFourierDedekindSum_one {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) :
    paramFourierDedekindSum n a b (fun _ ↦ 1) = fourierDedekindSum n a b := by
  simp [paramFourierDedekindSum_def, fourierDedekindSum_def]

/-- Whenever `z : Fin d → ℂ` satisfies `1 - z_j ξ_b^{k a_j} ≠ 0` for all `j` and
`k ∈ {1, …, b}` (in particular, `z_j ≠ 1`), we have
$$\frac{1}{b} \sum_{k=1}^{b-1} \frac{\xi_b^{kn}}{\prod_{j=1}^d (1 - z_j \xi_b^{k a_j})}
  = Q_z - \frac{1}{b \prod_{j=1}^d (1 - z_j)}.$$ -/
theorem paramFourierDedekindSum_eq_CT_sub {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (z : Fin d → ℂ)
    (hz : ∀ j : Fin d, ∀ k ∈ Finset.Icc 1 b, 1 - z j * (rootOfUnity b) ^ (k * a j) ≠ 0) :
    paramFourierDedekindSum n a b z =
      paramFourierDedekindCT n a b z -
        1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j)) := by
  have hb0 : b ≠ 0 := by omega
  have heval_all : ∀ k ∈ Finset.Icc 1 b,
      (paramIntegrand n a z).denom.eval ((rootOfUnity b) ^ k) ≠ 0 ∧
        RatFunc.evalAt ((rootOfUnity b) ^ k) (paramIntegrand n a z) =
          (rootOfUnity b) ^ ((k : ℤ) * n) /
            ∏ j : Fin d, (1 - z j * (rootOfUnity b) ^ (k * a j)) := by
    intro k hk
    have hzk : ∀ j : Fin d, 1 - z j * ((rootOfUnity b) ^ k) ^ a j ≠ 0 := fun j ↦ by
      simpa [← pow_mul] using hz j k hk
    obtain ⟨hden, hev⟩ := evalAt_paramIntegrand n a z (pow_ne_zero k (rootOfUnity_ne_zero b)) hzk
    refine ⟨hden, ?_⟩
    have hnum : ((rootOfUnity b) ^ k) ^ n = (rootOfUnity b) ^ ((k : ℤ) * n) := by
      rw [← zpow_natCast, ← zpow_mul]
    rw [hev, hnum]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
  have hprop := avg_rootOfUnity_eval_eq_underlineConstTerm_sub hb (paramIntegrand n a z)
    fun k hk ↦ (heval_all k hk).1
  rw [paramFourierDedekindSum_def, paramFourierDedekindCT_def]
  have heval_k : ∀ k ∈ Finset.Ico 1 b,
      RatFunc.evalAt ((rootOfUnity b) ^ k) (paramIntegrand n a z) =
        (rootOfUnity b) ^ ((k : ℤ) * n) /
          ∏ j : Fin d, (1 - z j * (rootOfUnity b) ^ (k * a j)) := fun k hk ↦
    (heval_all k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩)).2
  have heval_1 : RatFunc.evalAt 1 (paramIntegrand n a z) = 1 / ∏ j : Fin d, (1 - z j) := by
    have hb_mem : b ∈ Finset.Icc 1 b := Finset.mem_Icc.mpr ⟨hb, le_rfl⟩
    have h1 := (heval_all b hb_mem).2
    simpa [pow_mul, rootOfUnity_pow_self hb0, rootOfUnity_zpow_mul_self hb0] using h1
  rw [← Finset.sum_congr rfl heval_k, hprop, heval_1]
  ring

private lemma continuousAt_finset_sum_helper {α ι : Type*} [TopologicalSpace α] {x : α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_prod_helper {α ι : Type*} [TopologicalSpace α] {x : α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert i t hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Corollary 4:** For any dimension `d : ℕ` (in particular `d ≥ 1`), `n : ℤ`, `b ≥ 1`, and
weights `a₁, …, a_d` each coprime to `b`, as `z → (1, …, 1)` within the punctured region where
`z_j ≠ 1` (for every `j`),
$$Q_z - \frac{1}{b \prod_{j=1}^d (1 - z_j)} \longrightarrow s_n(a_1, \dots, a_d; b).$$ -/
theorem tendsto_paramFourierDedekindCT_sub_eq_fourierDedekindSum {d : ℕ} (n : ℤ) (a : Fin d → ℕ)
    {b : ℕ} (hb : 1 ≤ b) (hcop : ∀ j : Fin d, Nat.Coprime (a j) b) :
    Tendsto (fun z : Fin d → ℂ ↦
        paramFourierDedekindCT n a b z - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j)))
      (𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)))
      (𝓝 (fourierDedekindSum n a b)) := by
  have hb0 : b ≠ 0 := by omega
  have hcont : ContinuousAt (paramFourierDedekindSum n a b) (fun _ ↦ (1 : ℂ)) := by
    unfold paramFourierDedekindSum
    refine continuousAt_const.mul ?_
    refine continuousAt_finset_sum_helper (Finset.Ico 1 b) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkb : k < b := (Finset.mem_Ico.mp hk).2
    refine continuousAt_const.div ?_ ?_
    · refine continuousAt_finset_prod_helper Finset.univ fun j _ ↦ ?_
      exact continuousAt_const.sub ((continuous_apply j).continuousAt.mul continuousAt_const)
    · simpa using prod_one_sub_rootOfUnity_pow_ne_zero hcop hk1 hkb
  have hev : (fun z : Fin d → ℂ ↦
        paramFourierDedekindCT n a b z - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j))) =ᶠ[
        𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ))]
      paramFourierDedekindSum n a b := by
    let U : Set (Fin d → ℂ) :=
      ⋂ j : Fin d, ⋂ k ∈ (Finset.Ico 1 b : Set ℕ),
        {z : Fin d → ℂ | 1 - z j * (rootOfUnity b) ^ (k * a j) ≠ 0}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
      (Finset.Ico 1 b).finite_toSet.isOpen_biInter fun k _ ↦
        isOpen_ne.preimage (continuous_const.sub ((continuous_apply j).mul continuous_const))
    have hU_mem : (fun _ : Fin d ↦ (1 : ℂ)) ∈ U := by
      simp only [U, Set.mem_iInter, Finset.mem_coe, Set.mem_ofPred_eq, one_mul]
      intro j k hk
      exact one_sub_rootOfUnity_pow_ne_zero (hcop j) (Finset.mem_Ico.mp hk).1
        (Finset.mem_Ico.mp hk).2
    have hnhds : U ∈ 𝓝 (fun _ : Fin d ↦ (1 : ℂ)) := hU_open.mem_nhds hU_mem
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hzU hz_ne1
    symm
    refine paramFourierDedekindSum_eq_CT_sub n a hb z fun j k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkb : k ≤ b := (Finset.mem_Icc.mp hk).2
    rcases lt_or_eq_of_le hkb with hlt | rfl
    · simp only [U, Set.mem_iInter, Finset.mem_coe, Set.mem_ofPred_eq] at hzU
      exact hzU j k (Finset.mem_Ico.mpr ⟨hk1, hlt⟩)
    · rw [pow_mul, rootOfUnity_pow_self hb0, one_pow, mul_one]
      exact sub_ne_zero.mpr (hz_ne1 j).symm
  have htend : Tendsto (paramFourierDedekindSum n a b)
      (𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)))
      (𝓝 (fourierDedekindSum n a b)) := by
    rw [← paramFourierDedekindSum_one n a b]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' hev.symm

end Corollary4

end Papers.arxiv_2303_01185
