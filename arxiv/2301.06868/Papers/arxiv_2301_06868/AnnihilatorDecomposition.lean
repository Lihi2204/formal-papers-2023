module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, "Expansivity and periodicity
   in algebraic subshifts", arXiv:2301.06868 (v1), https://arxiv.org/abs/2301.06868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06868.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Low-Complexity Periodizers and Annihilator Decomposition into Difference Binomials

Annihilator integer-support lifting, low-complexity periodizers and annihilators, polynomial
dilation for finite-alphabet subshifts, and decomposition of annihilators into products of
difference binomials.

## Main declarations

- `Papers.arxiv_2301_06868.exists_int_subshift_annihilator_same_support`,
  `Papers.arxiv_2301_06868.exists_int_annihilator_same_support`: existence of integer-coefficient
  annihilators with identical support.
- `Papers.arxiv_2301_06868.exists_periodizer_of_hasLowComplexitySubshiftOn`,
  `Papers.arxiv_2301_06868.exists_periodizer_of_hasLowComplexityOn`,
  `Papers.arxiv_2301_06868.exists_annihilator_of_hasLowComplexity`: non-zero periodizers and
  annihilators from low pattern complexity.
- `Papers.arxiv_2301_06868.AreParallel`, `Papers.arxiv_2301_06868.dilatePolyZ`,
  `Papers.arxiv_2301_06868.dilatePolyZ_mem_subshiftAnnihilatorIdeal_of_hasFiniteAlphabet`:
  parallelism of grid vectors and annihilator dilation over finite alphabets.
- `Papers.arxiv_2301_06868.subshift_annihilator_decomposition`,
  `Papers.arxiv_2301_06868.annihilator_decomposition`: decomposition of subshift and configuration
  annihilators into products of pairwise linearly independent difference binomials.

## Source correspondence

- Source file: `DLT_arXiv.tex` (`arXiv:2301.06868v1`)
- Section 2 (`\label{sec:preliminaries}`, lines 259–349):
  - Remark 1 (`\label{remark:r1}`, lines 259–275): `exists_int_subshift_annihilator_same_support`,
    `exists_int_annihilator_same_support`.
  - Lemma 1 (`\label{th:low_complexity}`, lines 294–299, 338–340):
    `exists_periodizer_of_hasLowComplexitySubshiftOn`, `exists_periodizer_of_hasLowComplexityOn`,
    `exists_annihilator_of_hasLowComplexity`.
  - Dilation Lemma: `dilatePolyZ_mem_subshiftAnnihilatorIdeal_of_hasFiniteAlphabet`.
  - Theorem 1' (`\label{th:decompo2}`, lines 342–349): `subshift_annihilator_decomposition`.
  - Theorem 1 (`\label{th:decompo}`, lines 315–322): `annihilator_decomposition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06868

open Finset Function Ideal Set
open scoped BigOperators

variable {d : ℕ}

/-! ### Remark 1: Integer annihilators with identical support -/

private lemma monomialC_def (v : Grid d) (a : ℂ) :
    monomialC d v a = AddMonoidAlgebra.single v a := rfl
private lemma uMonomialC_def (v : Grid d) : uMonomialC d v = monomialC d v 1 := rfl
private lemma convolveC_def (f : LaurentPolyC d) (c : IntConfig d) :
    convolveC f c = convolve f (intToComplexConfig c) := rfl
private lemma convolveZ_def (f : LaurentPolynomialZ d) (c : IntConfig d) :
    convolveZ f c = convolve f c := rfl

private lemma coeff_sum_single {R : Type*} [Semiring R] (T : Finset (Grid d))
    (a : Grid d → R) (v : Grid d) :
    (∑ w ∈ T, AddMonoidAlgebra.single w (a w)).coeff v = if v ∈ T then a v else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert w T hw ih =>
    rw [Finset.sum_insert hw, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hvw : v = w
    · subst hvw; simp [hw]
    · simp [hvw, Ne.symm hvw]

private lemma exists_rat_dual_ne_zero_on_finset (f : LaurentPolyC d) (T : Finset (Grid d)) :
    ∃ ψ : Module.Dual ℚ ℂ, ∀ v ∈ T, f.coeff v ≠ 0 → ψ (f.coeff v) ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v₀ T hv₀ ih =>
    rcases ih with ⟨ψ₁, hψ₁⟩
    by_cases h₁ : f.coeff v₀ = 0 ∨ ψ₁ (f.coeff v₀) ≠ 0
    · refine ⟨ψ₁, fun v hv hne ↦ ?_⟩; rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact h₁.elim (fun h0 ↦ absurd h0 hne) id
      · exact hψ₁ v hvT hne
    push Not at h₁; rcases h₁ with ⟨hzv₀, h₁⟩
    obtain ⟨ψ₂, hψ₂⟩ := Module.Projective.exists_dual_eq_one ℚ hzv₀
    obtain ⟨q, hq⟩ :=
      Infinite.exists_notMem_finset (T.image (fun v ↦ -ψ₂ (f.coeff v) / ψ₁ (f.coeff v)))
    refine ⟨q • ψ₁ + ψ₂, fun v hv hne ↦ ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · rw [h₁, mul_zero, zero_add, hψ₂]; exact one_ne_zero
    · intro hzero; refine hq (Finset.mem_image.mpr ⟨v, hvT, ?_⟩)
      rw [div_eq_iff (hψ₁ v hvT hne)]; linarith

/-- If $f \in \mathrm{Ann}(X)$ is a complex annihilator of a set of integer configurations $X$,
then there exists an integer Laurent polynomial $f' \in \mathbb{Z}[\vec{x}^{\pm 1}]$ with
$\mathrm{Supp}(f') = \mathrm{Supp}(f)$ such that $f' \in \mathrm{Ann}(X)$. -/
theorem exists_int_subshift_annihilator_same_support {X : Set (IntConfig d)}
    {f : LaurentPolyC d} (hf : f ∈ subshiftAnnihilatorIdeal X) :
    ∃ f' : LaurentPolynomialZ d,
      polySupport f' = polySupport f ∧ intToComplexPoly d f' ∈ subshiftAnnihilatorIdeal X := by
  classical
  let S : Finset (Grid d) := polySupport f
  obtain ⟨ψ, hψ⟩ := exists_rat_dual_ne_zero_on_finset f S
  let D : ℕ := ∏ v ∈ S, (ψ (f.coeff v)).den
  have hD_pos : 0 < D := Finset.prod_pos fun v _ ↦ (ψ (f.coeff v)).pos
  let a : Grid d → ℤ := fun v ↦
    if v ∈ S then (ψ (f.coeff v)).num * ∏ w ∈ S.erase v, ((ψ (f.coeff w)).den : ℤ) else 0
  have ha_cast : ∀ v ∈ S, (a v : ℚ) = (D : ℚ) * ψ (f.coeff v) := fun v hv ↦ by
    have hprod : (D : ℚ) =
        ((ψ (f.coeff v)).den : ℚ) * ∏ w ∈ S.erase v, ((ψ (f.coeff w)).den : ℚ) := by
      dsimp [D]; push_cast
      exact (Finset.mul_prod_erase S (fun w ↦ ((ψ (f.coeff w)).den : ℚ)) hv).symm
    dsimp [a]; simp only [hv, ↓reduceIte]; rw [hprod]
    calc (((ψ (f.coeff v)).num * ∏ w ∈ S.erase v, ((ψ (f.coeff w)).den : ℤ) : ℤ) : ℚ)
        = (∏ w ∈ S.erase v, ((ψ (f.coeff w)).den : ℚ)) * ((ψ (f.coeff v)).num : ℚ) := by
          push_cast; ring
      _ = ((ψ (f.coeff v)).den : ℚ) *
          (∏ w ∈ S.erase v, ((ψ (f.coeff w)).den : ℚ)) * ψ (f.coeff v) := by
          rw [← Rat.mul_den_eq_num (ψ (f.coeff v))]; ring
  let f' : LaurentPolynomialZ d := ∑ v ∈ S, LaurentPolynomialZ.monomialZ d v (a v)
  have hf'_coeff : ∀ v : Grid d, f'.coeff v = a v := fun v ↦ by
    have hsum : f' = ∑ w ∈ S, AddMonoidAlgebra.single w (a w) := by
      simp [f', LaurentPolynomialZ.monomialZ_def]
    rw [hsum, coeff_sum_single]; by_cases hv : v ∈ S <;> simp [a, hv]
  have hsupp : polySupport f' = polySupport f := by
    ext v; rw [mem_polySupport_iff, hf'_coeff]; change (a v ≠ 0) ↔ v ∈ S
    refine ⟨fun hav ↦ by by_contra hv; simp [a, hv] at hav, fun hv ↦ ?_⟩
    have hq : (a v : ℚ) ≠ 0 := by
      rw [ha_cast v hv]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') (hψ v hv (mem_polySupport_iff.mp hv))
    exact fun h0 ↦ hq (by simp [h0])
  refine ⟨f', hsupp, ?_⟩; rw [mem_subshiftAnnihilatorIdeal_iff] at hf ⊢
  intro c hc; ext u; rw [convolveC_intToComplexPoly, intToComplexConfig_apply, Pi.zero_apply]
  suffices h0 : ((convolveZ f' c u : ℤ) : ℚ) = 0 by
    have hz : convolveZ f' c u = 0 := by exact_mod_cast h0
    simp [hz]
  have hsupp' : f'.coeff.support = S := hsupp
  rw [convolveZ_def, convolve_apply, hsupp']; push_cast
  have hsum_eq : ∑ x ∈ S, (f'.coeff x : ℚ) * (c (u - x) : ℚ) =
      (D : ℚ) * ψ (convolveC f c u) := by
    rw [convolveC_apply]
    change ∑ x ∈ S, (f'.coeff x : ℚ) * (c (u - x) : ℚ) =
      (D : ℚ) * ψ (∑ v ∈ S, f.coeff v * (c (u - v) : ℂ))
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hsmul : f.coeff v * (c (u - v) : ℂ) = (c (u - v) : ℚ) • f.coeff v := by
      rw [Algebra.smul_def, mul_comm]; simp
    rw [hf'_coeff, ha_cast v hv, hsmul, LinearMap.map_smul, smul_eq_mul]; ring
  rw [hsum_eq, hf c hc, Pi.zero_apply, map_zero, mul_zero]

/-- If an integer configuration $c$ has an annihilator $f \in \mathrm{Ann}(c)$ with complex
coefficients, then it also has an integer annihilator $f' \in \mathbb{Z}[\vec{x}^{\pm 1}]$ with
$\mathrm{Supp}(f') = \mathrm{Supp}(f)$. -/
theorem exists_int_annihilator_same_support {c : IntConfig d} {f : LaurentPolyC d}
    (hf : f ∈ annihilatorIdeal c) :
    ∃ f' : LaurentPolynomialZ d,
      polySupport f' = polySupport f ∧ intToComplexPoly d f' ∈ annihilatorIdeal c := by
  have hfX : f ∈ subshiftAnnihilatorIdeal ({c} : Set (IntConfig d)) := by
    simpa [mem_subshiftAnnihilatorIdeal_iff] using hf
  rcases exists_int_subshift_annihilator_same_support hfX with ⟨f', hsupp, hf'X⟩
  exact ⟨f', hsupp, by simpa [mem_subshiftAnnihilatorIdeal_iff] using hf'X⟩

/-! ### Lemma 1: Low pattern complexity implies non-zero periodizers and annihilators -/

private lemma exists_const_convolve_of_hasLowComplexitySubshiftOn {X : Set (IntConfig d)}
    {D : Finset (Grid d)} (hX : X.Nonempty) (hlow : HasLowComplexitySubshiftOn X D) :
    ∃ f : LaurentPolyC d, f ≠ 0 ∧ (∀ v ∈ polySupport f, -v ∈ D) ∧
      ∃ C₀ : ℂ, ∀ c ∈ X, convolveC f c = fun _ ↦ C₀ := by
  classical
  rcases hX with ⟨c₀, hc₀⟩; let p₀ : D → ℤ := fun w ↦ c₀ w.1
  have hp₀_mem : p₀ ∈ subshiftShapePatterns X D :=
    mem_subshiftShapePatterns_iff.mpr ⟨c₀, hc₀, mem_shapePatterns_iff.mpr ⟨0, fun w ↦ by simp [p₀]⟩⟩
  let P : Finset (D → ℤ) := hlow.1.toFinset; have hp₀P : p₀ ∈ P := hlow.1.mem_toFinset.mpr hp₀_mem
  have hP_card : P.card ≤ D.card := by rw [← Set.ncard_eq_toFinset_card _ hlow.1]; exact hlow.2
  let P' : Finset (D → ℤ) := P.erase p₀
  have hP'_lt : P'.card < D.card := lt_of_lt_of_le (Finset.card_erase_lt_of_mem hp₀P) hP_card
  let L : (D → ℂ) →ₗ[ℂ] (P' → ℂ) :=
    { toFun := fun α p ↦ ∑ w : D, α w * ((p.1 w : ℂ) - (p₀ w : ℂ))
      map_add' := fun α β ↦ by ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r α ↦ by ext p; simp [Finset.mul_sum, mul_assoc] }
  have hfinrank : Module.finrank ℂ (P' → ℂ) < Module.finrank ℂ (D → ℂ) := by
    simpa [Module.finrank_pi] using hP'_lt
  have hα_ex : ∃ α : D → ℂ, L α = 0 ∧ α ≠ 0 := by
    by_contra! h; exact LinearMap.ker_ne_bot_of_finrank_lt hfinrank (LinearMap.ker_eq_bot'.mpr h)
  obtain ⟨α, hα_ker, hα_ne⟩ := hα_ex
  let f : LaurentPolyC d := ∑ w : D, monomialC d (-w.1) (α w)
  have hf_coeff_all : ∀ v : Grid d, f.coeff v = ∑ w : D, if -w.1 = v then α w else 0 := fun v ↦ by
    have h_ind : ∀ S : Finset {x // x ∈ D},
        (∑ w ∈ S, monomialC d (-w.1) (α w)).coeff v = ∑ w ∈ S, if -w.1 = v then α w else 0 := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert w S hw ih =>
        rw [Finset.sum_insert hw, Finset.sum_insert hw, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih, monomialC_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact h_ind Finset.univ
  have hf_coeff : ∀ w : D, f.coeff (-w.1) = α w := fun w ↦ by
    rw [hf_coeff_all (-w.1), Finset.sum_eq_single w]
    · simp
    · intro w' _ hne; have hneg : -w'.1 ≠ -w.1 := fun h ↦ hne (Subtype.ext (neg_injective h))
      simp [hneg]
    · intro hnot; exact absurd (Finset.mem_univ w) hnot
  have hf_ne : f ≠ 0 := fun h0 ↦ hα_ne <| funext fun w ↦ by
    simpa [hf_coeff w] using congrArg (fun p : LaurentPolyC d ↦ p.coeff (-w.1)) h0
  have hf_supp : ∀ v ∈ polySupport f, -v ∈ D := fun v hv ↦ by
    rw [mem_polySupport_iff, hf_coeff_all v] at hv
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv; split_ifs at hw with h
    · rw [← h, neg_neg]; exact w.2
    · exact absurd rfl hw
  refine ⟨f, hf_ne, hf_supp, ∑ w : D, α w * (p₀ w : ℂ), fun c hc ↦ ?_⟩
  ext u
  have hconv_sum : ∀ S : Finset {x // x ∈ D},
      convolveC (∑ w ∈ S, monomialC d (-w.1) (α w)) c u =
        ∑ w ∈ S, α w * (c (w.1 + u) : ℂ) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert w S hw ih =>
      rw [Finset.sum_insert hw, Finset.sum_insert hw]; rw [convolveC_def] at ih ⊢
      rw [convolve_add_left, Pi.add_apply, ih]; congr 1
      rw [monomialC_def, convolve_single, intToComplexConfig_apply, sub_neg_eq_add, add_comm]
  change convolveC (∑ w ∈ Finset.univ, monomialC d (-w.1) (α w)) c u = _
  rw [hconv_sum Finset.univ]; let p : D → ℤ := fun w ↦ c (w.1 + u)
  have hpP : p ∈ P := by
    rw [Set.Finite.mem_toFinset, mem_subshiftShapePatterns_iff]
    exact ⟨c, hc, mem_shapePatterns_iff.mpr ⟨u, fun _ ↦ rfl⟩⟩
  by_cases hpp₀ : p = p₀
  · exact Finset.sum_congr rfl fun w _ ↦ congrArg (fun z : ℤ ↦ α w * (z : ℂ)) (congrFun hpp₀ w)
  · have hpP' : p ∈ P' := Finset.mem_erase.mpr ⟨hpp₀, hpP⟩
    have hL0 : L α ⟨p, hpP'⟩ = 0 := congrFun hα_ker ⟨p, hpP'⟩
    change ∑ w : D, α w * ((p w : ℂ) - (p₀ w : ℂ)) = 0 at hL0
    simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hL0

private lemma mul_diffBinomialC_ne_zero {f : LaurentPolyC d} (hf_ne : f ≠ 0)
    (i₀ : Fin d) {k : ℤ} (hk_pos : 0 < k) :
    f * diffBinomialC d (k • stdBasisInt d i₀) ≠ 0 := by
  classical
  let t : Grid d := k • stdBasisInt d i₀
  have hsupp_ne : (polySupport f).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (polySupport_eq_empty_iff.not.mpr hf_ne)
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (polySupport f) (fun w ↦ w i₀) hsupp_ne
  intro hmul_zero
  have hcoeff : (f * diffBinomialC d t).coeff (v + t) = 0 :=
    congrArg (fun p : LaurentPolyC d ↦ p.coeff (v + t)) hmul_zero
  have hexpand : f * diffBinomialC d t = uMonomialC d t * f - f := by rw [diffBinomialC_def]; ring
  rw [hexpand, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_uMonomialC_mul,
    add_sub_cancel_right] at hcoeff
  have hvt_zero : f.coeff (v + t) = 0 := by
    by_contra hne; have hle := hv_max (v + t) (mem_polySupport_iff.mpr hne)
    have hti₀ : (v + t) i₀ = v i₀ + k := by simp [t, stdBasisInt_apply]
    omega
  rw [hvt_zero, sub_zero] at hcoeff; exact (mem_polySupport_iff.mp hv_mem) hcoeff

/-- If a non-empty set of integer configurations $X$ has low complexity with respect to a finite
shape $D \subseteq \mathbb{Z}^d$ ($|\mathcal{L}_D(X)| \le |D|$), then there exists a non-zero
$f \in \mathrm{Per}(X)$ with $-\mathrm{Supp}(f) \subseteq D$. -/
theorem exists_periodizer_of_hasLowComplexitySubshiftOn {X : Set (IntConfig d)}
    {D : Finset (Grid d)} (hX : X.Nonempty) (hlow : HasLowComplexitySubshiftOn X D) :
    ∃ f ∈ subshiftPeriodizerIdeal X, f ≠ 0 ∧ ∀ v ∈ polySupport f, -v ∈ D := by
  rcases exists_const_convolve_of_hasLowComplexitySubshiftOn hX hlow with
    ⟨f, hf_ne, hf_supp, C₀, hconst⟩
  refine ⟨f, mem_subshiftPeriodizerIdeal_iff.mpr fun c hc ↦ ?_, hf_ne, hf_supp⟩
  rw [hconst c hc]
  exact isStronglyPeriodic_const _

/-- If an integer configuration $c$ has low complexity with respect to a finite shape
$D \subseteq \mathbb{Z}^d$, then there exists a non-zero $f \in \mathrm{Per}(c)$ with
$-\mathrm{Supp}(f) \subseteq D$. -/
theorem exists_periodizer_of_hasLowComplexityOn {c : IntConfig d} {D : Finset (Grid d)}
    (hlow : HasLowComplexityOn c D) :
    ∃ f ∈ periodizerIdeal c, f ≠ 0 ∧ ∀ v ∈ polySupport f, -v ∈ D := by
  have hlowX : HasLowComplexitySubshiftOn ({c} : Set (IntConfig d)) D := by
    have heq : subshiftShapePatterns ({c} : Set (IntConfig d)) D = shapePatterns c D := by
      ext p; simp
    simpa [hasLowComplexitySubshiftOn_iff, heq] using hlow
  rcases exists_periodizer_of_hasLowComplexitySubshiftOn (Set.singleton_nonempty c) hlowX with
    ⟨f, hf_per, hf_ne, hf_supp⟩
  exact ⟨f, by simpa [mem_subshiftPeriodizerIdeal_iff] using hf_per, hf_ne, hf_supp⟩

/-- For $d \ge 1$, every low-complexity integer configuration $c : \mathbb{Z}^d \to \mathbb{Z}$
has a non-zero annihilator $f \in \mathrm{Ann}(c)$. -/
theorem exists_annihilator_of_hasLowComplexity [NeZero d] {c : IntConfig d}
    (hlow : HasLowComplexity c) :
    ∃ f ∈ annihilatorIdeal c, f ≠ 0 := by
  rcases hlow with ⟨D, hlowD⟩
  rcases exists_periodizer_of_hasLowComplexityOn hlowD with ⟨f, hf_per, hf_ne, _⟩
  rcases exists_coord_period_of_isStronglyPeriodic (mem_periodizerIdeal_iff.mp hf_per) with
    ⟨k, hk_pos, hper⟩
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  exact ⟨f * diffBinomialC d ((k : ℤ) • stdBasisInt d i₀),
    mul_diffBinomialC_mem_annihilatorIdeal_of_isPeriodicWith (hper i₀),
    mul_diffBinomialC_ne_zero hf_ne i₀ (Nat.cast_pos.mpr hk_pos)⟩

/-- For $d \ge 1$, every non-empty low-complexity set of integer configurations
$X \subseteq \mathbb{Z}^{\mathbb{Z}^d}$ has a non-zero annihilator $f \in \mathrm{Ann}(X)$. -/
theorem exists_annihilator_of_hasLowComplexitySubshift [NeZero d] {X : Set (IntConfig d)}
    (hX : X.Nonempty) (hlow : ∃ D : Finset (Grid d), HasLowComplexitySubshiftOn X D) :
    ∃ f ∈ subshiftAnnihilatorIdeal X, f ≠ 0 := by
  rcases hlow with ⟨D, hlowD⟩
  rcases exists_const_convolve_of_hasLowComplexitySubshiftOn hX hlowD with
    ⟨f, hf_ne, _, C₀, hconst⟩
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  refine ⟨f * diffBinomialC d ((1 : ℤ) • stdBasisInt d i₀), ?_,
    mul_diffBinomialC_ne_zero hf_ne i₀ zero_lt_one⟩
  rw [mem_subshiftAnnihilatorIdeal_iff]
  intro c hc
  have hper_c : IsPeriodicWith (convolveC f c) ((1 : ℤ) • stdBasisInt d i₀) := by
    rw [isPeriodicWith_iff]; intro u; rw [hconst c hc]
  exact mem_annihilatorIdeal_iff.mp
    (mul_diffBinomialC_mem_annihilatorIdeal_of_isPeriodicWith hper_c)

/-! ### Parallel grid vectors and integer Laurent polynomial dilation -/

/-- Two non-zero integer grid vectors $\vec{v}, \vec{w} \in \mathbb{Z}^d$ are parallel if
$\vec{v} = r \vec{w}$ in $\mathbb{R}^d$ for some non-zero real scalar $r \neq 0$. -/
def AreParallel (v w : Grid d) : Prop :=
  v ≠ 0 ∧ w ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ gridToReal v = r • gridToReal w

@[simp, grind =] lemma areParallel_iff {v w : Grid d} :
    AreParallel v w ↔ v ≠ 0 ∧ w ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ gridToReal v = r • gridToReal w := Iff.rfl

lemma AreParallel.pos_zsmul_left {v w : Grid d} (h : AreParallel v w) {k : ℤ} (hk : 0 < k) :
    AreParallel (k • v) w := by
  rcases h with ⟨hv, hw, r, hr, hvw⟩
  refine ⟨?_, hw, (k : ℝ) * r, mul_ne_zero (Int.cast_ne_zero.mpr hk.ne') hr, ?_⟩
  · intro h0; have h0' := congrArg gridToReal h0
    rw [gridToReal_smul, gridToReal_zero, smul_eq_zero] at h0'
    exact hv (gridToReal_eq_zero_iff.mp (h0'.resolve_left (Int.cast_ne_zero.mpr hk.ne')))
  · rw [gridToReal_smul, hvw, mul_smul]

lemma areParallel_of_pos_zsmul {v : Grid d} (hv : v ≠ 0) {k : ℤ} (hk : 0 < k) :
    AreParallel (k • v) v :=
  AreParallel.pos_zsmul_left ⟨hv, hv, 1, one_ne_zero, (one_smul ℝ _).symm⟩ hk

/-- Dilation $g(\vec{x}^r) = \sum_{\vec{v}} g_{\vec{v}} \vec{x}^{r\vec{v}}$ of an integer Laurent
polynomial $g \in \mathbb{Z}[\vec{x}^{\pm 1}]$ by an integer scalar $r \in \mathbb{Z}$. -/
noncomputable def dilatePolyZ (d : ℕ) (r : ℤ) (g : LaurentPolynomialZ d) : LaurentPolynomialZ d :=
  AddMonoidAlgebra.ofCoeff (g.coeff.mapDomain (fun v : Grid d ↦ r • v))

@[simp] lemma coeff_dilatePolyZ (r : ℤ) (g : LaurentPolynomialZ d) :
    AddMonoidAlgebra.coeff (dilatePolyZ d r g) = g.coeff.mapDomain (fun v : Grid d ↦ r • v) := rfl

@[simp] lemma dilatePolyZ_zero (r : ℤ) : dilatePolyZ d r (0 : LaurentPolynomialZ d) = 0 := by
  apply AddMonoidAlgebra.coeff_injective; simp

@[simp] lemma dilatePolyZ_add (r : ℤ) (g₁ g₂ : LaurentPolynomialZ d) :
    dilatePolyZ d r (g₁ + g₂) = dilatePolyZ d r g₁ + dilatePolyZ d r g₂ := by
  apply AddMonoidAlgebra.coeff_injective; simp [Finsupp.mapDomain_add]

@[simp] lemma dilatePolyZ_single (r : ℤ) (v : Grid d) (a : ℤ) :
    dilatePolyZ d r (AddMonoidAlgebra.single v a) = AddMonoidAlgebra.single (r • v) a := by
  apply AddMonoidAlgebra.coeff_injective; simp

@[simp] lemma dilatePolyZ_monomialZ (r : ℤ) (v : Grid d) (a : ℤ) :
    dilatePolyZ d r (LaurentPolynomialZ.monomialZ d v a) =
      LaurentPolynomialZ.monomialZ d (r • v) a := by
  rw [LaurentPolynomialZ.monomialZ_def, LaurentPolynomialZ.monomialZ_def]
  exact dilatePolyZ_single r v a

@[simp] lemma dilatePolyZ_one_left (g : LaurentPolynomialZ d) : dilatePolyZ d 1 g = g := by
  apply AddMonoidAlgebra.coeff_injective; simp [one_smul]

lemma convolveZ_dilatePolyZ (r : ℤ) (g : LaurentPolynomialZ d) (c : IntConfig d) (u : Grid d) :
    convolveZ (dilatePolyZ d r g) c u = ∑ v ∈ g.coeff.support, g.coeff v * c (u - r • v) := by
  change (g.coeff.mapDomain (fun v : Grid d ↦ r • v)).sum (fun v a ↦ a * c (u - v)) =
    g.coeff.sum (fun v a ↦ a * c (u - r • v))
  exact Finsupp.sum_mapDomain_index (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)

private noncomputable def intToZModPoly (d p : ℕ) :
    LaurentPolynomialZ d →+* AddMonoidAlgebra (ZMod p) (Grid d) :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom (AddMonoidAlgebra (ZMod p) (Grid d)))
    (AddMonoidAlgebra.of (ZMod p) (Grid d)) (fun _ _ ↦ Commute.all _ _)

private lemma intToZModPoly_single (p : ℕ) (v : Grid d) (a : ℤ) :
    intToZModPoly d p (AddMonoidAlgebra.single v a) = AddMonoidAlgebra.single v (a : ZMod p) := by
  rw [intToZModPoly, AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single (0 : Grid d) (a : ZMod p) * AddMonoidAlgebra.single v 1 =
    AddMonoidAlgebra.single v (a : ZMod p)
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private lemma convolve_intToZModPoly (p : ℕ) (f : LaurentPolynomialZ d) (c : IntConfig d)
    (u : Grid d) :
    convolve (intToZModPoly d p f) (fun w ↦ (c w : ZMod p)) u = (convolveZ f c u : ZMod p) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [convolveZ_def]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [convolveZ_def] at ih₁ ih₂ ⊢; rw [map_add, convolve_add_left, Pi.add_apply, ih₁, ih₂,
      convolve_add_left, Pi.add_apply, Int.cast_add]
  | single v a =>
    rw [intToZModPoly_single, convolve_single, convolveZ_def, convolve_single, Int.cast_mul]

private lemma single_pow_zmod (p : ℕ) (v : Grid d) (a : ZMod p) (n : ℕ) :
    (AddMonoidAlgebra.single v a : AddMonoidAlgebra (ZMod p) (Grid d)) ^ n =
      AddMonoidAlgebra.single (n • v) (a ^ n) := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, add_smul, one_smul, pow_succ]

private lemma intToZModPoly_dilatePolyZ_eq_pow {p : ℕ} [Fact p.Prime]
    (g : LaurentPolynomialZ d) :
    intToZModPoly d p (dilatePolyZ d (p : ℤ) g) = intToZModPoly d p (g ^ p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : CharP (AddMonoidAlgebra (ZMod p) (Grid d)) p := by
    refine ⟨fun n ↦ ?_⟩; rw [← CharP.cast_eq_zero_iff (ZMod p) p n]
    have hcast : (n : AddMonoidAlgebra (ZMod p) (Grid d)) =
        AddMonoidAlgebra.single 0 (n : ZMod p) := by
      induction n with
      | zero => simp
      | succ k ih => push_cast; rw [ih, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]
    rw [hcast, AddMonoidAlgebra.single_eq_zero]
  rw [map_pow]; induction g using AddMonoidAlgebra.induction_linear with
  | zero => rw [dilatePolyZ_zero, map_zero, zero_pow hp_pos.ne']
  | add g₁ g₂ ih₁ ih₂ => rw [dilatePolyZ_add, map_add, map_add, add_pow_char, ih₁, ih₂]
  | single v a =>
    rw [dilatePolyZ_single, intToZModPoly_single, intToZModPoly_single,
      single_pow_zmod, ZMod.pow_card, natCast_zsmul]

private lemma prime_dvd_convolveZ_dilatePolyZ_sub_pow {p : ℕ} (hp : p.Prime)
    (g : LaurentPolynomialZ d) (c : IntConfig d) (u : Grid d) :
    (p : ℤ) ∣ convolveZ (dilatePolyZ d (p : ℤ) g) c u - convolveZ (g ^ p) c u := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero,
    ← convolve_intToZModPoly, ← convolve_intToZModPoly, intToZModPoly_dilatePolyZ_eq_pow]

private lemma convolveZ_dilatePolyZ_prime_eq_zero {M p : ℕ} (hp : p.Prime)
    (g : LaurentPolynomialZ d) (c : IntConfig d) (hcM : ∀ u, (c u).natAbs ≤ M)
    (hgc : convolveZ g c = 0)
    (hpB : (∑ v ∈ g.coeff.support, (g.coeff v).natAbs) * M < p) :
    convolveZ (dilatePolyZ d (p : ℤ) g) c = 0 := by
  classical
  ext u; have hgp : convolveZ (g ^ p) c u = 0 := by
    have hp1 : g ^ p = g ^ (p - 1) * g := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    rw [convolveZ_def, hp1, convolve_mul]
    change convolve (g ^ (p - 1)) (convolveZ g c) u = 0
    rw [hgc, convolve_zero_right, Pi.zero_apply]
  have hdvd : (p : ℤ) ∣ convolveZ (dilatePolyZ d (p : ℤ) g) c u := by
    simpa [hgp] using prime_dvd_convolveZ_dilatePolyZ_sub_pow hp g c u
  have hdvd_nat : p ∣ (convolveZ (dilatePolyZ d (p : ℤ) g) c u).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
  have hbound : (convolveZ (dilatePolyZ d (p : ℤ) g) c u).natAbs ≤
      (∑ v ∈ g.coeff.support, (g.coeff v).natAbs) * M := by
    rw [convolveZ_dilatePolyZ, Finset.sum_mul]
    have hsum_natAbs : ∀ S : Finset (Grid d),
        (∑ v ∈ S, g.coeff v * c (u - (p : ℤ) • v)).natAbs ≤
          ∑ v ∈ S, (g.coeff v).natAbs * M := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert v S hv ih =>
        rw [Finset.sum_insert hv, Finset.sum_insert hv]
        refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hcM _)
    exact hsum_natAbs g.coeff.support
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd_nat (lt_of_le_of_lt hbound hpB))

private lemma convolveZ_dilatePolyZ_eq_zero_of_prime_factors_gt {M : ℕ}
    (g : LaurentPolynomialZ d) :
    ∀ n : ℕ, 0 < n →
      (∀ p : ℕ, p.Prime → p ∣ n → (∑ v ∈ g.coeff.support, (g.coeff v).natAbs) * M < p) →
      ∀ c : IntConfig d, (∀ u, (c u).natAbs ≤ M) → convolveZ g c = 0 →
        convolveZ (dilatePolyZ d (n : ℤ) g) c = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos hprimes c hcM hgc
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with rfl | hn_gt
    · simpa using hgc
    · let p : ℕ := n.minFac; have hp_prime : p.Prime := Nat.minFac_prime hn_gt.ne'
      rcases Nat.minFac_dvd n with ⟨m, hm⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm; omega
      have hm_lt : m < n := by nlinarith [hp_prime.one_lt]
      have hm_primes : ∀ q : ℕ, q.Prime → q ∣ m →
          (∑ v ∈ g.coeff.support, (g.coeff v).natAbs) * M < q :=
        fun q hq hqm ↦ hprimes q hq (hm ▸ dvd_mul_of_dvd_right hqm p)
      have ihm := ih m hm_lt hm_pos hm_primes c hcM hgc
      ext u₀; let c' : IntConfig d := fun v ↦ c (u₀ + (m : ℤ) • v)
      have hc'M : ∀ v, (c' v).natAbs ≤ M := fun _ ↦ hcM _
      have hgc' : convolveZ g c' = 0 := by
        ext w; have hmw := congrFun ihm (u₀ + (m : ℤ) • w)
        rw [convolveZ_dilatePolyZ, Pi.zero_apply] at hmw
        rw [convolveZ_def, convolve_apply, Pi.zero_apply, ← hmw]
        refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp [c']; rw [smul_sub, add_sub_assoc]
      have hpB := hprimes p hp_prime (Nat.minFac_dvd n)
      have hpc' := congrFun (convolveZ_dilatePolyZ_prime_eq_zero hp_prime g c' hc'M hgc' hpB) 0
      rw [convolveZ_dilatePolyZ, Pi.zero_apply] at hpc'
      rw [convolveZ_dilatePolyZ, Pi.zero_apply, ← hpc']
      refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp [c']
      have hsmul : u₀ + (m : ℤ) • (0 - (p : ℤ) • v) = u₀ - (n : ℤ) • v := by
        rw [zero_sub, smul_neg, ← sub_eq_add_neg, ← mul_smul, hm]; congr 2; push_cast; ring
      rw [hsmul]

/-- If a set of integer configurations $X$ uses a finite alphabet and
$g \in \mathbb{Z}[\vec{x}^{\pm 1}]$ annihilates $X$, then there exists $B \in \mathbb{N}$ such
that for every $k \in \mathbb{N}$, $g(\vec{x}^{1 + k \cdot B!})$ annihilates $X$. -/
theorem dilatePolyZ_mem_subshiftAnnihilatorIdeal_of_hasFiniteAlphabet
    {X : Set (IntConfig d)} (hX : HasFiniteAlphabet X) {g : LaurentPolynomialZ d}
    (hg : intToComplexPoly d g ∈ subshiftAnnihilatorIdeal X) :
    ∃ B : ℕ, ∀ k : ℕ,
      intToComplexPoly d (dilatePolyZ d (1 + (k : ℤ) * (Nat.factorial B : ℤ)) g) ∈
        subshiftAnnihilatorIdeal X := by
  classical
  have hX_fin : (⋃ c ∈ X, Set.range c).Finite := hasFiniteAlphabet_iff.mp hX
  let M : ℕ := hX_fin.toFinset.sup Int.natAbs
  have hXM : ∀ c ∈ X, ∀ u : Grid d, (c u).natAbs ≤ M := fun c hc u ↦ by
    apply Finset.le_sup (f := Int.natAbs)
    rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂]; exact ⟨c, hc, u, rfl⟩
  let B : ℕ := (∑ v ∈ g.coeff.support, (g.coeff v).natAbs) * M
  refine ⟨B, fun k ↦ ?_⟩; rw [mem_subshiftAnnihilatorIdeal_iff] at hg ⊢; intro c hc
  have hgc : convolveZ g c = 0 :=
    intToComplexConfig_injective (by rw [← convolveC_intToComplexPoly, hg c hc]; ext u; simp)
  let n : ℕ := 1 + k * Nat.factorial B; have hn_pos : 0 < n := by omega
  have hn_cast : (n : ℤ) = 1 + (k : ℤ) * (Nat.factorial B : ℤ) := by dsimp [n]
  have hprimes : ∀ p : ℕ, p.Prime → p ∣ n → B < p := by
    intro p hp hpn; by_contra hle; push Not at hle
    have hdvd_fact : p ∣ k * Nat.factorial B :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) k
    exact hp.not_dvd_one ((Nat.dvd_add_left hdvd_fact).mp hpn)
  have hzero :=
    convolveZ_dilatePolyZ_eq_zero_of_prime_factors_gt g n hn_pos hprimes c (hXM c hc) hgc
  rw [← hn_cast, convolveC_intToComplexPoly, hzero]; ext u; simp

/-! ### Finite-difference elimination, square reduction, and parallel merging -/

private lemma ideal_mem_prod_one_sub_of_forall_pow_mem {R α : Type*} [CommRing R]
    (I : Ideal R) (S' : Finset α) (a₀ : R) (b Y : α → R)
    (h : ∀ k : ℕ, a₀ + ∑ w ∈ S', b w * (Y w) ^ k ∈ I) :
    a₀ * (∏ w ∈ S', (1 - Y w)) ∈ I := by
  classical
  let P (T : Finset α) (k : ℕ) : R :=
    a₀ * (∏ v ∈ T, (1 - Y v)) + ∑ w ∈ S' \ T, (b w * ∏ v ∈ T, (Y w - Y v)) * (Y w) ^ k
  have hstep : ∀ T : Finset α, T ⊆ S' → ∀ k : ℕ, P T k ∈ I := by
    intro T; induction T using Finset.cons_induction with
    | empty => intro _ k; simpa [P] using h k
    | cons v₀ T hv₀ ih =>
      intro hT k; have hT' : T ⊆ S' := (Finset.subset_cons hv₀).trans hT
      have hv₀_mem : v₀ ∈ S' \ T :=
        Finset.mem_sdiff.mpr ⟨hT (Finset.mem_cons_self v₀ T), hv₀⟩
      have hcomb := I.add_mem (I.mul_mem_left (1 - Y v₀) (ih hT' k))
        (I.sub_mem (ih hT' (k + 1)) (ih hT' k))
      have heq : (1 - Y v₀) * P T k + (P T (k + 1) - P T k) = P (cons v₀ T hv₀) k := by
        dsimp only [P]; rw [Finset.prod_cons]
        have hsdiff : S' \ cons v₀ T hv₀ = (S' \ T).erase v₀ := by ext w; simp [and_left_comm]
        rw [hsdiff]
        have hsum_diff :
            (1 - Y v₀) * (∑ w ∈ S' \ T, (b w * ∏ v ∈ T, (Y w - Y v)) * (Y w) ^ k) +
              ((∑ w ∈ S' \ T, (b w * ∏ v ∈ T, (Y w - Y v)) * (Y w) ^ (k + 1)) -
                ∑ w ∈ S' \ T, (b w * ∏ v ∈ T, (Y w - Y v)) * (Y w) ^ k) =
            ∑ w ∈ S' \ T, (b w * ((Y w - Y v₀) * ∏ v ∈ T, (Y w - Y v))) * (Y w) ^ k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [pow_succ]; ring
        have herase :
            ∑ w ∈ S' \ T, (b w * ((Y w - Y v₀) * ∏ v ∈ T, (Y w - Y v))) * (Y w) ^ k =
            ∑ w ∈ (S' \ T).erase v₀,
              (b w * ∏ v ∈ cons v₀ T hv₀, (Y w - Y v)) * (Y w) ^ k := by
          rw [← Finset.add_sum_erase _ _ hv₀_mem]
          have h0 : (b v₀ * ((Y v₀ - Y v₀) * ∏ v ∈ T, (Y v₀ - Y v))) * (Y v₀) ^ k = 0 := by ring
          rw [h0, zero_add]; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [Finset.prod_cons]
        linear_combination hsum_diff + herase
      rwa [← heq]
  simpa [P] using hstep S' (Subset.refl S') 0

private lemma convolve_diffBinomialC_apply (t : Grid d) (F : ComplexConfig d) (w : Grid d) :
    convolve (diffBinomialC d t) F w = F (w - t) - F w := by
  rw [diffBinomialC_def, convolve_sub_left, convolve_one_left, Pi.sub_apply, uMonomialC_def,
    monomialC_def, convolve_single, one_mul]

private lemma convolveC_diffBinomialC_mul_eq_zero_of_sq {c : IntConfig d}
    (hc : IsFinitaryConfig c) (t : Grid d) (Q : LaurentPolyC d)
    (hsq : convolveC (diffBinomialC d t * diffBinomialC d t * Q) c = 0) :
    convolveC (diffBinomialC d t * Q) c = 0 := by
  let D : ComplexConfig d := convolveC Q c
  let E : ComplexConfig d := convolveC (diffBinomialC d t * Q) c
  have hcC : IsFinitaryConfig (intToComplexConfig c) := by
    change (Set.range (Int.cast ∘ c)).Finite; rw [Set.range_comp]; exact hc.image Int.cast
  have hD_fin : (Set.range D).Finite := IsFinitaryConfig.convolve Q hcC
  have hE_eq : E = convolve (diffBinomialC d t) D := by
    dsimp [E, D]; rw [convolveC_def, convolveC_def, convolve_mul]
  have hE_diff : convolve (diffBinomialC d t) E = 0 := by
    dsimp [E]; rw [convolveC_def, ← convolve_mul, ← mul_assoc, ← convolveC_def]; exact hsq
  have hE_step : ∀ w : Grid d, E (w - t) = E w := fun w ↦ by
    have hw := congrFun hE_diff w
    rwa [convolve_diffBinomialC_apply, Pi.zero_apply, sub_eq_zero] at hw
  have hsub : ∀ (u : Grid d) (n : ℕ), u - ((n + 1 : ℕ) : ℤ) • t = (u - (n : ℤ) • t) - t :=
    fun u n ↦ by push_cast; rw [add_smul, one_smul, sub_sub]
  have hE_iter : ∀ (u : Grid d) (n : ℕ), E (u - (n : ℤ) • t) = E u := by
    intro u n; induction n with
    | zero => simp
    | succ n ih => rw [hsub, hE_step, ih]
  have hD_step : ∀ w : Grid d, D (w - t) = D w + E w := fun w ↦ by
    have hw := congrFun hE_eq w; rw [convolve_diffBinomialC_apply] at hw; linear_combination -hw
  have hD_iter : ∀ (u : Grid d) (n : ℕ), D (u - (n : ℤ) • t) = D u + (n : ℂ) * E u := by
    intro u n; induction n with
    | zero => simp
    | succ n ih => rw [hsub, hD_step, ih, hE_iter]; push_cast; ring
  ext u; change E u = 0; by_contra hEu
  let φ : ℕ → Set.range D := fun n ↦ ⟨D (u - (n : ℤ) • t), u - (n : ℤ) • t, rfl⟩
  have hφ_inj : Injective φ := fun n₁ n₂ h ↦ by
    have hval : D (u - (n₁ : ℤ) • t) = D (u - (n₂ : ℤ) • t) := congrArg Subtype.val h
    rw [hD_iter, hD_iter, add_right_inj, mul_eq_mul_right_iff] at hval
    exact Nat.cast_injective (hval.resolve_right hEu)
  have : Finite (Set.range D) := hD_fin
  have : Infinite (Set.range D) := Infinite.of_injective φ hφ_inj
  exact _root_.not_finite (Set.range D)

private lemma diffBinomialC_dvd_nat_zsmul (v : Grid d) (n : ℕ) :
    diffBinomialC d v ∣ diffBinomialC d ((n : ℤ) • v) := by
  induction n with
  | zero => simp [diffBinomialC_def]
  | succ n ih =>
    have hsplit : diffBinomialC d (((n + 1 : ℕ) : ℤ) • v) =
        uMonomialC d ((n : ℤ) • v) * diffBinomialC d v + diffBinomialC d ((n : ℤ) • v) := by
      simp only [diffBinomialC_def]; push_cast; rw [add_smul, one_smul, ← uMonomialC_mul]; ring
    rw [hsplit]; exact dvd_add (dvd_mul_left _ _) ih

private lemma diffBinomialC_dvd_neg (v : Grid d) :
    diffBinomialC d v ∣ diffBinomialC d (-v) := by
  refine ⟨-uMonomialC d (-v), ?_⟩; simp only [diffBinomialC_def]
  have hmul : uMonomialC d v * uMonomialC d (-v) = 1 := by
    rw [uMonomialC_mul, add_neg_cancel, uMonomialC_zero]
  calc
    uMonomialC d (-v) - 1 = uMonomialC d (-v) - uMonomialC d v * uMonomialC d (-v) := by rw [hmul]
    _ = (uMonomialC d v - 1) * (-uMonomialC d (-v)) := by ring

private lemma exists_pos_nat_diffBinomialC_common_multiple {t₁ t₂ : Grid d}
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (hdep : ¬ LinearIndependent ℝ ![gridToReal t₁, gridToReal t₂]) :
    ∃ a : ℕ, 0 < a ∧
      diffBinomialC d t₁ ∣ diffBinomialC d ((a : ℤ) • t₁) ∧
      diffBinomialC d t₂ ∣ diffBinomialC d ((a : ℤ) • t₁) := by
  have hminor : ∀ k l : Fin d, t₁ k * t₂ l = t₁ l * t₂ k := fun k l ↦ by
    rw [LinearIndependent.pair_iff] at hdep; push Not at hdep
    rcases hdep with ⟨c₀, c₁, hc, hnot⟩
    have hck := congrFun hc k; have hcl := congrFun hc l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gridToReal_apply,
      Pi.zero_apply] at hck hcl
    have hreal : (t₁ k : ℝ) * (t₂ l : ℝ) = (t₁ l : ℝ) * (t₂ k : ℝ) := by
      by_cases hc₀ : c₀ = 0
      · have hc₁ : c₁ ≠ 0 := hnot hc₀; subst hc₀
        simp only [zero_mul, zero_add, mul_eq_zero] at hck hcl
        rw [hck.resolve_left hc₁, hcl.resolve_left hc₁, mul_zero, mul_zero]
      · have h1 : c₀ * ((t₁ k : ℝ) * (t₂ l : ℝ) - (t₁ l : ℝ) * (t₂ k : ℝ)) = 0 := by
          linear_combination (t₂ l : ℝ) * hck - (t₂ k : ℝ) * hcl
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hc₀
        · linarith
    exact_mod_cast hreal
  have hk₀_ex : ∃ k₀ : Fin d, t₁ k₀ ≠ 0 := by by_contra h; push Not at h; exact ht₁ (funext h)
  rcases hk₀_ex with ⟨k₀, hk₀⟩
  have hrel : (t₂ k₀) • t₁ = (t₁ k₀) • t₂ := by
    ext l; simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_comm (t₂ k₀), hminor k₀ l]
  have ht₂k₀ : t₂ k₀ ≠ 0 := fun h0 ↦ by
    have h0' : (t₁ k₀) • t₂ = 0 := by rw [← hrel, h0, zero_smul]
    have hk₀_ex₂ : ∃ l : Fin d, t₂ l ≠ 0 := by by_contra h; push Not at h; exact ht₂ (funext h)
    rcases hk₀_ex₂ with ⟨l, hl⟩; have h0l := congrFun h0' l
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0l
    exact h0l.elim hk₀ hl
  let a : ℕ := (t₂ k₀).natAbs; let b : ℕ := (t₁ k₀).natAbs
  refine ⟨a, Int.natAbs_pos.mpr ht₂k₀, diffBinomialC_dvd_nat_zsmul t₁ a, ?_⟩
  have hab : (a : ℤ) • t₁ = (b : ℤ) • t₂ ∨ (a : ℤ) • t₁ = -((b : ℤ) • t₂) := by
    rcases Int.natAbs_eq (t₂ k₀) with h₁ | h₁ <;> rcases Int.natAbs_eq (t₁ k₀) with h₂ | h₂
    · left; dsimp [a, b]; rw [← h₁, ← h₂, hrel]
    · right; dsimp [a, b]; have h₂' : ((t₁ k₀).natAbs : ℤ) = -t₁ k₀ := by linarith
      rw [← h₁, h₂', neg_smul, neg_neg, hrel]
    · right; dsimp [a, b]; have h₁' : ((t₂ k₀).natAbs : ℤ) = -t₂ k₀ := by linarith
      rw [h₁', ← h₂, neg_smul, hrel]
    · left; dsimp [a, b]; have h₁' : ((t₂ k₀).natAbs : ℤ) = -t₂ k₀ := by linarith
      have h₂' : ((t₁ k₀).natAbs : ℤ) = -t₁ k₀ := by linarith
      rw [h₁', h₂', neg_smul, neg_smul, hrel]
  rcases hab with hab | hab
  · rw [hab]; exact diffBinomialC_dvd_nat_zsmul t₂ b
  · rw [hab]; exact (diffBinomialC_dvd_nat_zsmul t₂ b).trans (diffBinomialC_dvd_neg _)

/-! ### Theorem 1' and Theorem 1: Annihilator decomposition into difference binomials -/

private lemma reduce_to_pairwise_linearIndependent {X : Set (IntConfig d)}
    (hX : HasFiniteAlphabet X) {f : LaurentPolyC d} {u : Grid d} :
    ∀ (n : ℕ) (t u_supp : Fin n → Grid d),
      (∀ i : Fin n, u_supp i ∈ polySupport f ∧ u_supp i ≠ u ∧
        AreParallel (t i) (u_supp i - u)) →
      (∏ i : Fin n, diffBinomialC d (t i)) ∈ subshiftAnnihilatorIdeal X →
      ∃ (m : ℕ) (t' u_supp' : Fin m → Grid d),
        Pairwise (fun i j ↦ LinearIndependent ℝ ![gridToReal (t' i), gridToReal (t' j)]) ∧
        (∀ i : Fin m, u_supp' i ∈ polySupport f ∧ u_supp' i ≠ u ∧
          AreParallel (t' i) (u_supp' i - u)) ∧
        (∏ i : Fin m, diffBinomialC d (t' i)) ∈ subshiftAnnihilatorIdeal X := by
  classical
  intro n; induction n with
  | zero => intro t u_supp hpar hmem; exact ⟨0, t, u_supp, fun i ↦ Fin.elim0 i, hpar, hmem⟩
  | succ m ih =>
    intro t u_supp hpar hmem
    by_cases hpw : Pairwise (fun i j ↦ LinearIndependent ℝ ![gridToReal (t i), gridToReal (t j)])
    · exact ⟨m + 1, t, u_supp, hpw, hpar, hmem⟩
    · unfold Pairwise at hpw; push Not at hpw; rcases hpw with ⟨i, j, hij, hdep⟩
      obtain ⟨a, ha_pos, hdvd_i, hdvd_j⟩ :=
        exists_pos_nat_diffBinomialC_common_multiple (hpar i).2.2.1 (hpar j).2.2.1 hdep
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
      let t' : Fin m → Grid d := Function.update (t ∘ j.succAbove) i' ((a : ℤ) • t i)
      let u_supp' : Fin m → Grid d := u_supp ∘ j.succAbove
      have hpar' : ∀ k : Fin m, u_supp' k ∈ polySupport f ∧ u_supp' k ≠ u ∧
          AreParallel (t' k) (u_supp' k - u) := fun k ↦ by
        by_cases hk : k = i'
        · subst hk; simp only [t', u_supp', Function.update_self, Function.comp_apply, hi']
          exact ⟨(hpar i).1, (hpar i).2.1, (hpar i).2.2.pos_zsmul_left (by exact_mod_cast ha_pos)⟩
        · simp only [t', u_supp', Function.update_of_ne hk, Function.comp_apply]
          exact hpar (j.succAbove k)
      let Q : LaurentPolyC d := ∏ k ∈ Finset.univ.erase i', diffBinomialC d (t (j.succAbove k))
      have hprod_old : (∏ k : Fin (m + 1), diffBinomialC d (t k)) =
          diffBinomialC d (t i) * diffBinomialC d (t j) * Q := by
        rw [Fin.prod_univ_succAbove _ j,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i'), hi']
        dsimp [Q]; ring
      have hprod_new : (∏ k : Fin m, diffBinomialC d (t' k)) =
          diffBinomialC d ((a : ℤ) • t i) * Q := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i')]
        simp only [t', Function.update_self]; congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1, Function.comp_apply]
      rcases mul_dvd_mul hdvd_i hdvd_j with ⟨R, hR⟩
      have hsq_mem : diffBinomialC d ((a : ℤ) • t i) * diffBinomialC d ((a : ℤ) • t i) * Q ∈
          subshiftAnnihilatorIdeal X := by
        have hmul_eq : diffBinomialC d ((a : ℤ) • t i) * diffBinomialC d ((a : ℤ) • t i) * Q =
            R * (∏ k : Fin (m + 1), diffBinomialC d (t k)) := by rw [hprod_old, hR]; ring
        rw [hmul_eq]; exact (subshiftAnnihilatorIdeal X).mul_mem_left R hmem
      have hmem' : (∏ k : Fin m, diffBinomialC d (t' k)) ∈ subshiftAnnihilatorIdeal X := by
        rw [hprod_new, mem_subshiftAnnihilatorIdeal_iff]; intro c hc
        exact convolveC_diffBinomialC_mul_eq_zero_of_sq (hX.isFinitaryConfig hc) _ Q
          (mem_subshiftAnnihilatorIdeal_iff.mp hsq_mem c hc)
      exact ih t' u_supp' hpar' hmem'

/-- Let $X$ be a finite-alphabet set of integer configurations and $f \in \mathrm{Ann}(X)$. For
every $\vec{u} \in \mathrm{Supp}(f)$ there exist pairwise linearly independent vectors
$\vec{t}_1, \dots, \vec{t}_m \in \mathbb{Z}^d$ such that each $\vec{t}_i$ is parallel to
$\vec{u}_i - \vec{u}$ for some $\vec{u}_i \in \mathrm{Supp}(f) \setminus \{\vec{u}\}$, and
$(\vec{x}^{\vec{t}_1} - 1) \cdots (\vec{x}^{\vec{t}_m} - 1) \in \mathrm{Ann}(X)$. -/
theorem subshift_annihilator_decomposition {X : Set (IntConfig d)} (hX : HasFiniteAlphabet X)
    {f : LaurentPolyC d} (hf : f ∈ subshiftAnnihilatorIdeal X) {u : Grid d}
    (hu : u ∈ polySupport f) :
    ∃ (m : ℕ) (t : Fin m → Grid d) (u_supp : Fin m → Grid d),
      Pairwise (fun i j ↦ LinearIndependent ℝ ![gridToReal (t i), gridToReal (t j)]) ∧
      (∀ i : Fin m, u_supp i ∈ polySupport f ∧ u_supp i ≠ u ∧
        AreParallel (t i) (u_supp i - u)) ∧
      (∏ i : Fin m, diffBinomialC d (t i)) ∈ subshiftAnnihilatorIdeal X := by
  classical
  obtain ⟨g, hsupp, hgX⟩ := exists_int_subshift_annihilator_same_support hf
  obtain ⟨B, hB⟩ := dilatePolyZ_mem_subshiftAnnihilatorIdeal_of_hasFiniteAlphabet hX hgX
  let N : ℤ := (Nat.factorial B : ℤ); have hu_g : u ∈ polySupport g := hsupp.symm ▸ hu
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.factorial_pos B)
  let S' : Finset (Grid d) := (polySupport g).erase u
  let a₀ : LaurentPolyC d := monomialC d 0 (g.coeff u : ℂ)
  let b : Grid d → LaurentPolyC d := fun w ↦ monomialC d 0 (g.coeff w : ℂ) * uMonomialC d (w - u)
  let Y : Grid d → LaurentPolyC d := fun w ↦ uMonomialC d (N • (w - u))
  have hdecomp_g : g = ∑ v ∈ polySupport g, LaurentPolynomialZ.monomialZ d v (g.coeff v) := by
    ext v; have hsum : (∑ w ∈ polySupport g, LaurentPolynomialZ.monomialZ d w (g.coeff w)) =
        ∑ w ∈ polySupport g, AddMonoidAlgebra.single w (g.coeff w) := by
      simp [LaurentPolynomialZ.monomialZ_def]
    rw [hsum, coeff_sum_single]; by_cases hv : v ∈ polySupport g
    · simp [hv]
    · simp only [hv, ↓reduceIte]; exact Decidable.not_not.mp fun h ↦ hv (mem_polySupport_iff.mpr h)
  have hYpow : ∀ (w : Grid d) (k : ℕ), (Y w) ^ k = uMonomialC d ((k : ℤ) • (N • (w - u))) := by
    intro w k; dsimp [Y]; induction k with
    | zero => simp
    | succ m ihm => rw [pow_succ, ihm, uMonomialC_mul]; congr 1; push_cast; rw [add_smul, one_smul]
  have hpow_mem : ∀ k : ℕ, a₀ + ∑ w ∈ S', b w * (Y w) ^ k ∈ subshiftAnnihilatorIdeal X := by
    intro k; let r : ℤ := 1 + (k : ℤ) * N
    have hr_mem : uMonomialC d (-(r • u)) * intToComplexPoly d (dilatePolyZ d r g) ∈
        subshiftAnnihilatorIdeal X := (subshiftAnnihilatorIdeal X).mul_mem_left _ (hB k)
    have h_dil_sum : dilatePolyZ d r g =
        ∑ v ∈ polySupport g, LaurentPolynomialZ.monomialZ d (r • v) (g.coeff v) := by
      conv_lhs => rw [hdecomp_g]
      induction (polySupport g) using Finset.induction_on with
      | empty => simp
      | @insert v T hv ih =>
        rw [Finset.sum_insert hv, Finset.sum_insert hv, dilatePolyZ_add, dilatePolyZ_monomialZ, ih]
    have h_eq : uMonomialC d (-(r • u)) * intToComplexPoly d (dilatePolyZ d r g) =
        a₀ + ∑ w ∈ S', b w * (Y w) ^ k := by
      rw [h_dil_sum, map_sum, Finset.mul_sum, ← Finset.add_sum_erase _ _ hu_g]; congr 1
      · rw [intToComplexPoly_monomialZ]; dsimp [a₀]; simp only [uMonomialC_def, monomialC_def]
        rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [intToComplexPoly_monomialZ, hYpow w k]; dsimp [b]
        simp only [uMonomialC_def, monomialC_def]
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, one_mul, mul_one, mul_one]
        have hexp : -(r • u) + r • w = 0 + (w - u) + (k : ℤ) • (N • (w - u)) := by
          ext i; change -(r * u i) + r * w i = 0 + (w i - u i) + (k : ℤ) * (N * (w i - u i))
          dsimp [r]; ring
        rw [hexp]
    rwa [← h_eq]
  have hprod_mem :=
    ideal_mem_prod_one_sub_of_forall_pow_mem (subshiftAnnihilatorIdeal X) S' a₀ b Y hpow_mem
  have hgu_ne : (g.coeff u : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mem_polySupport_iff.mp hu_g)
  let a₀_inv : LaurentPolyC d := monomialC d 0 (g.coeff u : ℂ)⁻¹
  have ha₀_mul : a₀_inv * a₀ = 1 := by
    dsimp [a₀_inv, a₀]; simp only [monomialC_def]
    rw [AddMonoidAlgebra.single_mul_single, add_zero, inv_mul_cancel₀ hgu_ne]; rfl
  have hdiff_prod : ∏ w ∈ S', diffBinomialC d (N • (w - u)) =
      ((-1 : LaurentPolyC d) ^ S'.card * a₀_inv) * (a₀ * ∏ w ∈ S', (1 - Y w)) := by
    have h1 : ∏ w ∈ S', diffBinomialC d (N • (w - u)) =
        (-1 : LaurentPolyC d) ^ S'.card * ∏ w ∈ S', (1 - Y w) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_; dsimp [Y]; rw [diffBinomialC_def]; ring
    rw [h1, mul_assoc, ← mul_assoc a₀_inv, ha₀_mul, one_mul]
  have hdiff_mem : ∏ w ∈ S', diffBinomialC d (N • (w - u)) ∈ subshiftAnnihilatorIdeal X := by
    rw [hdiff_prod]; exact (subshiftAnnihilatorIdeal X).mul_mem_left _ hprod_mem
  let n : ℕ := S'.card; let e : S' ≃ Fin n := S'.equivFin
  let u_supp₀ : Fin n → Grid d := fun i ↦ (e.symm i).1
  let t₀ : Fin n → Grid d := fun i ↦ N • (u_supp₀ i - u)
  have hpar₀ : ∀ i : Fin n, u_supp₀ i ∈ polySupport f ∧ u_supp₀ i ≠ u ∧
      AreParallel (t₀ i) (u_supp₀ i - u) := fun i ↦ by
    have hi : u_supp₀ i ∈ S' := (e.symm i).2; have hne : u_supp₀ i ≠ u := (Finset.mem_erase.mp hi).1
    exact ⟨hsupp ▸ (Finset.mem_erase.mp hi).2, hne,
      areParallel_of_pos_zsmul (sub_ne_zero.mpr hne) hN_pos⟩
  have hprod_fin : (∏ i : Fin n, diffBinomialC d (t₀ i)) =
      ∏ w ∈ S', diffBinomialC d (N • (w - u)) := by
    rw [← Finset.prod_attach S' (fun w ↦ diffBinomialC d (N • (w - u)))]
    exact Fintype.prod_equiv e.symm _ _ (fun _ ↦ rfl)
  rw [← hprod_fin] at hdiff_mem
  exact reduce_to_pairwise_linearIndependent hX n t₀ u_supp₀ hpar₀ hdiff_mem

/-- Let $c : \mathbb{Z}^d \to \mathbb{Z}$ be a finitary configuration and $f \in \mathrm{Ann}(c)$.
For every $\vec{u} \in \mathrm{Supp}(f)$ there exist pairwise linearly independent vectors
$\vec{t}_1, \dots, \vec{t}_m \in \mathbb{Z}^d$ such that each $\vec{t}_i$ is parallel to
$\vec{u}_i - \vec{u}$ for some $\vec{u}_i \in \mathrm{Supp}(f) \setminus \{\vec{u}\}$, and
$(\vec{x}^{\vec{t}_1} - 1) \cdots (\vec{x}^{\vec{t}_m} - 1) \in \mathrm{Ann}(c)$. -/
theorem annihilator_decomposition {c : IntConfig d} (hc : IsFinitaryConfig c)
    {f : LaurentPolyC d} (hf : f ∈ annihilatorIdeal c) {u : Grid d} (hu : u ∈ polySupport f) :
    ∃ (m : ℕ) (t : Fin m → Grid d) (u_supp : Fin m → Grid d),
      Pairwise (fun i j ↦ LinearIndependent ℝ ![gridToReal (t i), gridToReal (t j)]) ∧
      (∀ i : Fin m, u_supp i ∈ polySupport f ∧ u_supp i ≠ u ∧
        AreParallel (t i) (u_supp i - u)) ∧
      (∏ i : Fin m, diffBinomialC d (t i)) ∈ annihilatorIdeal c := by
  have hX : HasFiniteAlphabet ({c} : Set (IntConfig d)) := by rw [hasFiniteAlphabet_iff]; simpa
  have hfX : f ∈ subshiftAnnihilatorIdeal ({c} : Set (IntConfig d)) := by
    simpa [mem_subshiftAnnihilatorIdeal_iff] using hf
  rcases subshift_annihilator_decomposition hX hfX hu with ⟨m, t, u_supp, hpw, hpar, hmem⟩
  exact ⟨m, t, u_supp, hpw, hpar, by simpa [mem_subshiftAnnihilatorIdeal_iff] using hmem⟩

end Papers.arxiv_2301_06868
