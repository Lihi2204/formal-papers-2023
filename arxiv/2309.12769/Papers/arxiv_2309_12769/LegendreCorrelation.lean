module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2309_12769.CorrelationBound
public import Papers.arxiv_2309_12769.Defs
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierWeil
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Mauduit--Sárközy Correlation Bound and 2-Adic Complexity for Legendre Sequences

This module formalizes the order-`2` correlation measure bound and the resulting $2$-adic
complexity lower bounds for $p$-periodic binary Legendre sequences along polynomial values
`legendrePolySeq p f` from Zhiru Chen, Zhixiong Chen, Jakob Obrovsky, and Arne Winterhof,
*Maximum-Order Complexity and 2-Adic Complexity* (`arXiv:2309.12769`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `nthCorrelationMeasure_legendrePolySeq_le`: explicit Mauduit--Sárközy bound
  $C_2(\mathcal{L}, N) \le 15 d \sqrt{p} \log p$ for $1 \le N \le p$, where $p$ is an odd
  prime and $f \in \mathbb{F}_p[X]$ is squarefree of degree $d \ge 1$.
- `ceil_nthTwoAdicComplexity_legendrePolySeq_ge_of_squarefree` and
  `nthTwoAdicComplexity_legendrePolySeq_gt_of_squarefree`: finite lower bounds on
  $\lceil \Phi_2(\mathcal{L}, N) \rceil$ and $\Phi_2(\mathcal{L}, N)$ in terms of $\min(N, p)$,
  together with the `N ≤ p` specializations
  `ceil_nthTwoAdicComplexity_legendrePolySeq_ge_of_le_prime` and
  `nthTwoAdicComplexity_legendrePolySeq_gt_of_le_prime`.
- `legendrePolySeq_twoAdicComplexity_asymptotic_min`: asymptotic lower bounds
  $\lceil \Phi_2(\mathcal{L}_k, N_k) \rceil \ge \log_2(\min(N_k, p_k)) - 1 + o(1)$ and
  $\Phi_2(\mathcal{L}_k, N_k) > \log_2(\min(N_k, p_k)) - 2 + o(1)$ whenever
  $d_k \sqrt{p_k} \log p_k = o(\min(N_k, p_k))$.
- `squarefree_X_pow_sub_X_zmod`, `legendrePolySeq_X_pow_sub_X_eq_zero`,
  `nthTwoAdicComplexity_legendrePolySeq_X_pow_sub_X_eq_zero`, and
  `legendrePolySeq_X_pow_sub_X_asymptotic_counterexample`: for $f(X) = X^p - X$ over
  $\mathbb{F}_p$, $f$ is squarefree of degree $p \ge 3$ and `legendrePolySeq p f` is identically
  zero, giving $\Phi_2(\mathcal{L}, p^2) = 0$ even though $p^{3/2} \log p = o(p^2)$.

## Source correspondence

- Section 2 concluding Legendre polynomial example (`\cite{MS1997}`), `main.tex` lines 387--409.

## Formalization Notes

In `main.tex` line 408 of `arXiv:2309.12769`, the asymptotic bound
$\Phi_2(\mathcal{L}, N) \ge \log_2(\min\{N, p\}) - 1 + o(1)$ is stated under the condition
$d p^{1/2} \log p = o(N)$ rather than $d p^{1/2} \log p = o(\min\{N, p\})$. When $N$ grows
faster than $p$ and $d$ grows with $p$ — for instance $f(X) = X^p - X \in \mathbb{F}_p[X]$
(squarefree of degree $d = p$) and $N = p^2$ — one has $d p^{1/2} \log p = p^{3/2} \log p =
o(N)$, yet $f(n) \equiv 0 \pmod{p}$ for all $n$, so $\ell_n = 0$ identically and
$\Phi_2(\mathcal{L}, N) = 0$ while $\log_2(\min\{N, p\}) - 1 = \log_2(p) - 1 \to \infty$
(`legendrePolySeq_X_pow_sub_X_asymptotic_counterexample`). The sharp condition
$d p^{1/2} \log p = o(\min\{N, p\})$ restores the asymptotic bound (and similarly reflects the
ceiling vs. `-2` distinction from Corollary `\ref{corr}`).
-/

public section

namespace Papers.arxiv_2309_12769

open Polynomial TauCeti
open scoped IntermediateField

/-! ## Squarefree Factorization and Shift Distinctness over Finite Fields -/

private lemma three_le_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) : 3 ≤ p := by
  have := (Fact.out : p.Prime).two_le; have := Nat.odd_iff.mp hp; omega

private lemma two_ne_zero_zmod_of_odd {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (2 : ZMod p) ≠ 0 := fun h2 ↦ by
  have h3 := three_le_of_odd_prime hp
  have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
  rw [ZMod.natCast_eq_zero_iff] at h2'; have := Nat.le_of_dvd (by decide) h2'; omega

private lemma exists_monic_squarefree_mul_sq {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0) :
    ∃ (c : K) (s u : K[X]), c ≠ 0 ∧ s.Monic ∧ Squarefree s ∧ P = C c * s * u ^ 2 ∧
      s.natDegree + 2 * u.natDegree = P.natDegree := by
  obtain ⟨u, s₀, hP_eq, hs₀⟩ := exists_sq_mul_squarefree P
  have hu0 : u ≠ 0 := by rintro rfl; simp [hP.symm] at hP_eq
  set c : K := s₀.leadingCoeff
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hs₀.ne_zero
  set s : K[X] := C c⁻¹ * s₀
  have hcs : C c * s = s₀ := by
    simp only [s, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have hs_mon : s.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc0]
  have hP_split : P = C c * s * u ^ 2 := by rw [← hP_eq, mul_comm, hcs]
  refine ⟨c, s, u, hc0, hs_mon, fun x hx ↦ hs₀ x (hx.trans ⟨C c, by rw [← hcs, mul_comm]⟩),
    hP_split, ?_⟩
  rw [hP_split, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc0) hs_mon.ne_zero)
    (pow_ne_zero 2 hu0), natDegree_C_mul hc0, natDegree_pow]

private lemma taylor_ne_self_of_pos_lt_char {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hdeg : 1 ≤ f.natDegree) (hdeg_lt : f.natDegree < p) {D : ZMod p} (hD : D ≠ 0) :
    Polynomial.taylor D f ≠ f := by
  intro heq
  have hnext := Polynomial.nextCoeff_taylor f D; rw [heq] at hnext
  have hd0 : (f.natDegree : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h0; have := Nat.le_of_dvd hdeg h0; omega
  have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg
  exact mul_ne_zero (mul_ne_zero hd0 hD) (leadingCoeff_ne_zero.mpr hf0)
    (by linear_combination -hnext)

private lemma squarefree_part_comp_prod_natDegree_pos {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : Squarefree f) (hdeg : 1 ≤ f.natDegree) (hdeg_lt : f.natDegree < p)
    {d₀ d₁ : ℕ} (hd : d₀ < d₁) (hdp : d₁ < p) :
    let f₀ := f.comp (X + C (d₀ : ZMod p))
    let f₁ := f.comp (X + C (d₁ : ZMod p))
    f₀ * f₁ ≠ 0 ∧ ∀ {c : ZMod p} {s u : (ZMod p)[X]},
      c ≠ 0 → s.Monic → Squarefree s → f₀ * f₁ = C c * s * u ^ 2 → 1 ≤ s.natDegree := by
  intro f₀ f₁
  have hsq (a : ZMod p) : Squarefree (f.comp (X + C a)) :=
    (TauCeti.squarefree_map_iff (Polynomial.taylorEquiv a).toMulEquiv).mpr hf
  have hdeg_lc (a : ZMod p) : (f.comp (X + C a)).natDegree = f.natDegree ∧
      (f.comp (X + C a)).leadingCoeff = f.leadingCoeff := by rw [← Polynomial.taylor_apply]; simp
  have hf₀_sqf := hsq (d₀ : ZMod p)
  have hf₀0 : f₀ ≠ 0 := hf₀_sqf.ne_zero
  have hf₁0 : f₁ ≠ 0 := (hsq (d₁ : ZMod p)).ne_zero
  refine ⟨mul_ne_zero hf₀0 hf₁0, fun {c s u} hc hs_mon _ hsplit ↦ ?_⟩
  by_contra hnot
  rw [eq_one_of_monic_natDegree_zero hs_mon (by omega), mul_one] at hsplit
  have hdvd_usq : f₀ ∣ u ^ 2 := ⟨C c⁻¹ * f₁, by
    rw [← mul_assoc, mul_comm f₀ (C c⁻¹), mul_assoc, hsplit, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hc, C_1, one_mul]⟩
  obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left hf₀0).mp (show f₀ * f₀ ∣ f₀ * f₁ by
    rw [← sq, hsplit]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((hf₀_sqf.dvd_pow_iff_dvd two_ne_zero).mp
      hdvd_usq) 2) (C c))
  have hq0 : q ≠ 0 := by rintro rfl; simp [hf₁0] at hq
  have hq_deg : q.natDegree = 0 := by
    have hmul := natDegree_mul hf₀0 hq0
    rw [← hq, (hdeg_lc (d₀ : ZMod p)).1, (hdeg_lc (d₁ : ZMod p)).1] at hmul; omega
  have hq_eq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq_deg
  have hq_c : q.coeff 0 = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hq_eq, leadingCoeff_mul, leadingCoeff_C, (hdeg_lc _).2, (hdeg_lc _).2] at hlc
    exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hf.ne_zero)
      (by simpa [mul_one] using hlc.symm)
  have hshift := congrArg (Polynomial.taylor (-(d₀ : ZMod p)))
    (show Polynomial.taylor (d₀ : ZMod p) f = Polynomial.taylor (d₁ : ZMod p) f by
      change f₀ = f₁; rw [hq, hq_eq, hq_c, C_1, mul_one])
  rw [taylor_taylor, taylor_taylor, neg_add_cancel, taylor_zero,
    show -(d₀ : ZMod p) + (d₁ : ZMod p) = ((d₁ - d₀ : ℕ) : ZMod p) by
      rw [Nat.cast_sub hd.le]; ring] at hshift
  have hD_ne : ((d₁ - d₀ : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h0; have := Nat.le_of_dvd (by omega) h0; omega
  exact taylor_ne_self_of_pos_lt_char hdeg hdeg_lt hD_ne hshift.symm

/-! ## Quadratic Function Field Weil Bound for Exponential Sums -/

private lemma irreducible_X_sq_sub_C_of_not_isSquare {L : Type*} [Field L] {c : L}
    (hc : ¬ IsSquare c) : Irreducible (X ^ 2 - C c : L[X]) := by
  have hdeg : (X ^ 2 - C c : L[X]).natDegree = 2 := natDegree_X_pow_sub_C c
  have hne : (X ^ 2 - C c : L[X]) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, ha]; rfl))
  by_cases hb : b.natDegree = 0
  · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hb]; rfl))
  exfalso
  have ha1 : a.natDegree = 1 := by omega
  have hlc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
  have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
    simpa only [← ha1, coeff_natDegree] using eq_X_add_C_of_natDegree_le_one ha1.le
  set r : L := -a.coeff 0 / a.leadingCoeff
  have hroot : eval r (X ^ 2 - C c) = 0 := by
    rw [hab, eval_mul, show eval r a = 0 by rw [ha_eq]; simp [r]; field_simp [hlc]; ring,
      zero_mul]
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot
  exact hc ⟨r, by simpa only [sq] using hroot.symm⟩

private lemma algebraMap_polynomial_mem_integers_adic {p : ℕ} [Fact p.Prime] (a : ZMod p)
    (s : (ZMod p)[X]) :
    ∃ hs : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) s ∈
        (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers,
      IsLocalRing.residue (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers ⟨_, hs⟩ =
        algebraMap (ZMod p) (Place.adicOfIrreducible (irreducible_X_sub_C a)).ResidueField
          (s.eval a) := by
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  set s_int : P.integers := aeval ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩ s
  have hs_coe : (s_int : RatFunc (ZMod p)) = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) s := by
    dsimp only [s_int]; rw [Place.coe_aeval_integers]
    exact (DFunLike.congr_fun (algHom_ext (by simp [RatFunc.algebraMap_X]) :
      IsScalarTower.toAlgHom (ZMod p) (ZMod p)[X] (RatFunc (ZMod p)) =
        aeval (RatFunc.X : RatFunc (ZMod p))) s).symm
  refine ⟨hs_coe ▸ s_int.2, ?_⟩
  rw [show (⟨algebraMap (ZMod p)[X] (RatFunc (ZMod p)) s, hs_coe ▸ s_int.2⟩ : P.integers) =
      s_int from Subtype.ext hs_coe.symm]
  dsimp only [s_int]
  rw [Place.residue_aeval, Place.residue_X_adicOfIrreducible_X_sub_C a, aeval_algebraMap_apply,
    aeval_def, Algebra.algebraMap_self]; rfl

private lemma card_filter_restrict_adic_eq {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    (hK : IsFunctionField (ZMod p) K) (hfr : Module.finrank (RatFunc (ZMod p)) K = 2)
    {s : (ZMod p)[X]} (hs : Squarefree s) {y : K} (hgen : (RatFunc (ZMod p))⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc (ZMod p)) K (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) s))
    (hmin : minpoly (RatFunc (ZMod p)) y =
      X ^ 2 - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) s))
    (a : ZMod p) :
    (Nat.card {P : Place (ZMod p) K | P.degree = 1 ∧
      P.restrict (ZMod p) (RatFunc (ZMod p)) =
        Place.adicOfIrreducible (irreducible_X_sub_C a)} : ℤ) =
      1 + quadraticChar (ZMod p) (s.eval a) := by
  classical
  have _ : Algebra.IsIntegral (RatFunc (ZMod p)) K := Algebra.IsIntegral.of_finite _ _
  set F := RatFunc (ZMod p)
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  set Fa := (finite_setOf_degree_eq_one hK).toFinset.filter (fun Q ↦ Q.restrict (ZMod p) F = P)
  rw [show Nat.card {Q : Place (ZMod p) K | Q.degree = 1 ∧ Q.restrict (ZMod p) F = P} =
      Fa.card by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card
      {Q : Place (ZMod p) K | Q.degree = 1 ∧ Q.restrict (ZMod p) F = P}
      ((finite_setOf_degree_eq_one hK).subset fun _ ⟨h1, _⟩ ↦ h1)]
    congr 1; ext Q; simp [Fa]]
  have hP_deg : P.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C a
  have hQ_deg (Q : Place (ZMod p) K) (hQ : Q.restrict (ZMod p) F = P) :
      Q.degree = Place.relativeDegree (ZMod p) F Q := by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q, hQ, hP_deg, one_mul]
  by_cases hsa : s.eval a = 0
  · rw [hsa, MulChar.map_zero, add_zero]
    have hord : P.ord (algebraMap (ZMod p)[X] F s) = 1 := by
      dsimp only [P]
      rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree (irreducible_X_sub_C a) hs,
        ite_eq_left (dvd_iff_isRoot.mpr hsa)]
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p) (F' := K)
      hF hK P
    change Q₀.restrict (ZMod p) F = P at hQ₀
    have htr := Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (P' := Q₀) (ZMod p) F
      hfr hy two_ne_zero (by rw [hQ₀, hord]; simp)
    have hQ₀_deg : Q₀.degree = 1 := by
      rw [hQ_deg Q₀ hQ₀, Place.relativeDegree_eq_one_of_isTotallyRamified (ZMod p) F htr]
    rw [show Fa = {Q₀} by
      ext Q; simp only [Fa, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, hQr⟩ ↦ Place.eq_of_isTotallyRamified (ZMod p) F htr (hQr.trans hQ₀.symm),
        fun hQ ↦ hQ ▸ ⟨hQ₀_deg, hQ₀⟩⟩, Finset.card_singleton, Nat.cast_one]
  · obtain ⟨hu_mem, hres⟩ := algebraMap_polynomial_mem_integers_adic a s
    set φ : P.integers[X] := X ^ 2 - C ⟨algebraMap (ZMod p)[X] F s, hu_mem⟩
    have hφ_min : φ.map (algebraMap P.integers F) = minpoly F y := by
      dsimp only [φ]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        ValuationSubring.algebraMap_apply, hmin]
    have hφ_res : φ.map (IsLocalRing.residue P.integers) =
        X ^ 2 - C (algebraMap (ZMod p) P.ResidueField (s.eval a)) := by
      dsimp only [φ, P] at hres ⊢
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hres]
    by_cases hsq : IsSquare (s.eval a)
    · rw [(quadraticChar_one_iff_isSquare hsa).mpr hsq]
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by rintro rfl; simp [hsa] at hr
      have hr_ne : r ≠ -r := fun h ↦ (mul_eq_zero.mp
        (show (2 : ZMod p) * r = 0 by linear_combination h)).elim (two_ne_zero_zmod_of_odd hp) hr0
      set r' : P.ResidueField := algebraMap (ZMod p) P.ResidueField r
      have hr'_ne : r' ≠ -r' := fun h ↦
        hr_ne ((algebraMap (ZMod p) P.ResidueField).injective (by rw [map_neg]; exact h))
      let γ : Bool → P.ResidueField[X] := fun b ↦ if b then X - C r' else X - C (-r')
      have hinj : Function.Injective γ := fun b₁ b₂ h ↦ by
        cases b₁ <;> cases b₂ <;> try rfl
        · exact absurd (by simpa [γ] using congrArg (fun q ↦ q.coeff 0) h) hr'_ne
        · exact absurd (by simpa [γ] using (congrArg (fun q ↦ q.coeff 0) h).symm) hr'_ne
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := ZMod p)
        hF P hgen hφ_min (fun b ↦ by cases b <;> exact monic_X_sub_C _)
        (fun b ↦ by cases b <;> exact irreducible_X_sub_C _) hinj (by
          rw [Fintype.prod_bool, hφ_res]
          simp only [γ, ite_true, Bool.false_eq_true, ite_false, hr, map_mul, r', C_neg]; ring)
      have hcard : (Finset.univ : Finset Bool).card = Fa.card :=
        Finset.card_bij (fun b _ ↦ (e b).1)
          (fun b _ ↦ Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            (show (e b).1.degree = 1 by
              rw [hQ_deg (e b).1 (e b).2, he b]; cases b <;> simp [γ]), (e b).2⟩)
          (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
          (fun Q hQ ↦ ⟨e.symm ⟨Q, (Finset.mem_filter.mp hQ).2⟩, Finset.mem_univ _,
            congrArg Subtype.val (e.apply_symm_apply _)⟩)
      rw [← hcard, Finset.card_univ, Fintype.card_bool]; norm_num
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      set c' : P.ResidueField := algebraMap (ZMod p) P.ResidueField (s.eval a)
      let e_res := Place.residueFieldEquivOfDegreeEqOne P hP_deg
      have hc'_nsq : ¬ IsSquare c' := fun ⟨w, hw⟩ ↦ hsq ⟨e_res.symm w, e_res.injective (by
        rw [map_mul, e_res.apply_symm_apply, Place.residueFieldEquivOfDegreeEqOne_apply]
        exact hw)⟩
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := ZMod p)
        hF P hgen hφ_min (fun _ : Unit ↦ monic_X_pow_sub_C c' two_ne_zero)
        (fun _ ↦ irreducible_X_sq_sub_C_of_not_isSquare hc'_nsq) (fun _ _ _ ↦ rfl)
        (by rw [Fintype.prod_unique, hφ_res])
      have hFa_empty : Fa = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
        obtain ⟨hQdeg, hQr⟩ := Finset.mem_filter.mp hQ
        have h1 : Q.degree = 1 := (Set.Finite.mem_toFinset _).mp hQdeg
        have hmem : (e ()).1 = Q := by
          have := congrArg Subtype.val (e.apply_symm_apply ⟨Q, hQr⟩)
          rwa [show e.symm ⟨Q, hQr⟩ = () from rfl] at this
        have h2 : Q.degree = 2 := by rw [hQ_deg Q hQr, ← hmem, he ()]; simp
        omega
      rw [hFa_empty, Finset.card_empty]; norm_num

private lemma placeTraceEval_of_restrict_adic_X_sub_C {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [Algebra.IsIntegral (RatFunc (ZMod p)) K]
    {P : Place (ZMod p) K} (hP : P.degree = 1) {a ξ : ZMod p}
    (hPa : P.restrict (ZMod p) (RatFunc (ZMod p)) =
      Place.adicOfIrreducible (irreducible_X_sub_C a)) :
    TauCeti.placeTraceEval P (algebraMap (RatFunc (ZMod p)) K (RatFunc.C ξ * RatFunc.X)) =
      ξ * a := by
  set F := RatFunc (ZMod p)
  set P₀ := Place.adicOfIrreducible (irreducible_X_sub_C a)
  set xF : F := RatFunc.C ξ * RatFunc.X
  have hxF_mem : xF ∈ P₀.integers := by
    rw [show xF = algebraMap (ZMod p) F ξ * RatFunc.X by rw [RatFunc.algebraMap_eq_C]]
    exact mul_mem (P₀.algebraMap_mem_integers ξ) (Place.X_mem_integers_adicOfIrreducible _)
  have hx_mem : algebraMap F K xF ∈ P.integers :=
    (Place.mem_integers_restrict_iff (ZMod p) F P xF).mp (hPa ▸ hxF_mem)
  have hres₀ : IsLocalRing.residue P₀.integers ⟨xF, hxF_mem⟩ =
      algebraMap (ZMod p) P₀.ResidueField (ξ * a) := by
    have heq : (⟨xF, hxF_mem⟩ : P₀.integers) = algebraMap (ZMod p) P₀.integers ξ *
        ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩ :=
      Subtype.ext (by simp [xF, RatFunc.algebraMap_eq_C])
    rw [heq, map_mul, ← Place.algebraMap_residueField,
      Place.residue_X_adicOfIrreducible_X_sub_C a, ← map_mul]
  have hres_eq : ∀ {Q : Place (ZMod p) F}, P.restrict (ZMod p) F = Q → ∀ (hxQ : xF ∈ Q.integers),
      IsLocalRing.residue Q.integers ⟨xF, hxQ⟩ = algebraMap (ZMod p) Q.ResidueField (ξ * a) →
      IsLocalRing.residue P.integers ⟨algebraMap F K xF, hx_mem⟩ =
        algebraMap (ZMod p) P.ResidueField (ξ * a) := by
    rintro Q rfl hxQ hQ
    rw [show (⟨algebraMap F K xF, hx_mem⟩ : P.integers) =
        algebraMap (P.restrict (ZMod p) F).integers P.integers ⟨xF, hxQ⟩ from rfl,
      ← IsLocalRing.ResidueField.algebraMap_residue, hQ]
    simpa using Place.algebraMap_residueField_algebraMap (k := ZMod p) (k' := ZMod p)
      (F := F) (F' := K) P (ξ * a)
  exact TauCeti.placeTraceEval_eq_of_degree_eq_one hP hx_mem (ξ * a) (hres_eq hPa hxF_mem hres₀)

private lemma norm_sum_quadraticChar_poly_mul_stdAddChar_le {p : ℕ} [Fact p.Prime]
    (hp : Odd p) {s : (ZMod p)[X]} (hs : Squarefree s) (hs_deg : 1 ≤ s.natDegree) (ξ : ZMod p) :
    ‖∑ a : ZMod p, (quadraticChar (ZMod p) (s.eval a) : ℂ) * (ZMod.stdAddChar (ξ * a) : ℂ)‖ ≤
      ((s.natDegree : ℝ) + 1) * Real.sqrt (p : ℝ) := by
  classical
  have hp3 := three_le_of_odd_prime hp
  have hp2' : ((2 : ℕ) : ZMod p) ≠ 0 := by simpa using two_ne_zero_zmod_of_odd hp
  set F := RatFunc (ZMod p)
  set u₀ : F := algebraMap (ZMod p)[X] F s
  obtain ⟨q, hq, hqs⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega) hs.ne_zero
  set P₀ := Place.adicOfIrreducible hq
  have hgcd : Int.gcd 2 (P₀.ord u₀) = 1 := by
    rw [show P₀.ord u₀ = 1 by
      dsimp only [P₀, u₀]
      rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hs, ite_eq_left hqs]]; simp
  have hirr : Irreducible (X ^ 2 - C u₀ : F[X]) :=
    Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one P₀.valuation two_ne_zero
      (by simpa [Place.ord_valuation] using hgcd)
  have _ : Fact (Irreducible (X ^ 2 - C u₀ : F[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ 2 - C u₀ : F[X])
  set y : K := AdjoinRoot.root (X ^ 2 - C u₀ : F[X])
  have hy : y ^ 2 = algebraMap F K u₀ := by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C u₀ : F[X])
    rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0
  have hgen : F⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have _ : FiniteDimensional F K := (monic_X_pow_sub_C u₀ two_ne_zero).finite_adjoinRoot
  have _ : Algebra.IsIntegral F K := Algebra.IsIntegral.of_finite F K
  have hfr : Module.finrank F K = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr.ne_zero,
      natDegree_X_pow_sub_C]
  have hmin : minpoly F y = X ^ 2 - C u₀ :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C u₀ two_ne_zero) hirr.ne_zero
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  have hex : IsIntegrallyClosedIn (ZMod p) K :=
    isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one hF isIntegrallyClosedIn_ratFunc hgen hy
      hp2' P₀ hgcd
  have hgenus_eq := two_mul_genus_eq_of_pow_eq_of_squarefree hgen hy hp2' hs hs_deg
  have hgcd_pos : 1 ≤ Nat.gcd 2 s.natDegree := Nat.gcd_pos_of_pos_left s.natDegree two_pos
  have h2g_le : 2 * (genus (ZMod p) K : ℤ) ≤ (s.natDegree : ℤ) - 1 := by omega
  set R₁ := (finite_setOf_degree_eq_one hK).toFinset
  set Sinf := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
    (Place.infty (ZMod p))).toFinset
  let Fa : ZMod p → Finset (Place (ZMod p) K) := fun a ↦
    R₁.filter (fun P ↦ P.restrict (ZMod p) F = Place.adicOfIrreducible (irreducible_X_sub_C a))
  have hFa_disj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod p)) Fa := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun P hPa hPb ↦ hab <| Place.adicOfIrreducible_X_sub_C_injective <|
      (Finset.mem_filter.mp hPa).2.symm.trans (Finset.mem_filter.mp hPb).2
  have hR₁_part : R₁.filter (· ∉ Sinf) = Finset.univ.biUnion Fa := by
    ext P; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Fa]
    refine ⟨fun ⟨hP, hPnot⟩ ↦ ?_, fun ⟨a, hP, ha⟩ ↦ ⟨hP, fun hm ↦
      Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C a)
        (ha.symm.trans ((Set.Finite.mem_toFinset _).mp hm))⟩⟩
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F P
    rw [(Set.Finite.mem_toFinset _).mp hP] at hmul
    obtain ⟨a, ha⟩ := (Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
      (Nat.eq_one_of_mul_eq_one_right hmul.symm)).resolve_left
      (fun h ↦ hPnot ((Set.Finite.mem_toFinset _).mpr h))
    exact ⟨a, hP, ha⟩
  have hFa_card (a : ZMod p) : ((Fa a).card : ℤ) = 1 + quadraticChar (ZMod p) (s.eval a) := by
    rw [show (Fa a).card = Nat.card {P : Place (ZMod p) K | P.degree = 1 ∧
        P.restrict (ZMod p) F = Place.adicOfIrreducible (irreducible_X_sub_C a)} by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card
        {P : Place (ZMod p) K | P.degree = 1 ∧
          P.restrict (ZMod p) F = Place.adicOfIrreducible (irreducible_X_sub_C a)}
        ((finite_setOf_degree_eq_one hK).subset fun _ ⟨h1, _⟩ ↦ h1)]
      congr 1; ext P; simp [Fa, R₁]]
    exact card_filter_restrict_adic_eq hp hK hfr hs hgen hy hmin a
  have hSinf_card : (R₁.filter (· ∈ Sinf)).card ≤ 2 := by
    refine (Finset.card_le_card fun P hP ↦ (Finset.mem_filter.mp hP).2).trans ?_
    rw [← Set.ncard_eq_toFinset_card _ (Place.finite_setOf_restrict_eq (ZMod p) F
      (k' := ZMod p) (F' := K) (Place.infty (ZMod p)))]
    exact (Place.ncard_setOf_restrict_eq_le_finrank (k' := ZMod p) (F' := K) (ZMod p) F
      (Place.infty (ZMod p))).trans hfr.le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt (by norm_num) hp_pos.le).mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)
  by_cases hξ : ξ = 0
  · subst hξ; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    have hR₁_split : (R₁.card : ℤ) =
        (R₁.filter (· ∈ Sinf)).card + (R₁.filter (· ∉ Sinf)).card := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := R₁) (p := (· ∈ Sinf))).symm
    have hnot_card : ((R₁.filter (· ∉ Sinf)).card : ℤ) =
        (p : ℤ) + ∑ a : ZMod p, quadraticChar (ZMod p) (s.eval a) := by
      rw [hR₁_part, Finset.card_biUnion (fun a ha b hb hab ↦ hFa_disj ha hb hab)]
      push_cast; simp_rw [hFa_card, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    have hHW := TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hK hex
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (finite_setOf_degree_eq_one hK),
      Nat.card_zmod] at hHW
    have hinf_abs : |1 - ((R₁.filter (· ∈ Sinf)).card : ℝ)| ≤ 1 := by
      have : ((R₁.filter (· ∈ Sinf)).card : ℝ) ≤ 2 := by exact_mod_cast hSinf_card
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (R₁.filter (· ∈ Sinf)).card]
    have h2g_real : 2 * (genus (ZMod p) K : ℝ) ≤ (s.natDegree : ℝ) - 1 := by exact_mod_cast h2g_le
    have hsum_split : (∑ a : ZMod p, (quadraticChar (ZMod p) (s.eval a) : ℝ)) =
        ((R₁.card : ℝ) - ((p : ℝ) + 1)) + (1 - ((R₁.filter (· ∈ Sinf)).card : ℝ)) := by
      exact_mod_cast (by linarith : ∑ a : ZMod p, quadraticChar (ZMod p) (s.eval a) =
        ((R₁.card : ℤ) - (p + 1)) + (1 - (R₁.filter (· ∈ Sinf)).card))
    rw [show (∑ a : ZMod p, (quadraticChar (ZMod p) (s.eval a) : ℂ)) =
        ((∑ a : ZMod p, (quadraticChar (ZMod p) (s.eval a) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, hsum_split]
    calc |((R₁.card : ℝ) - ((p : ℝ) + 1)) + (1 - ((R₁.filter (· ∈ Sinf)).card : ℝ))|
        ≤ |(R₁.card : ℝ) - ((p : ℝ) + 1)| + |1 - ((R₁.filter (· ∈ Sinf)).card : ℝ)| :=
          abs_add_le _ _
      _ ≤ 2 * (genus (ZMod p) K : ℝ) * Real.sqrt (p : ℝ) + 1 := add_le_add hHW hinf_abs
      _ ≤ ((s.natDegree : ℝ) - 1) * Real.sqrt (p : ℝ) + Real.sqrt (p : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right h2g_real (Real.sqrt_nonneg _)) hsqrt_ge1
      _ ≤ ((s.natDegree : ℝ) + 1) * Real.sqrt (p : ℝ) := by nlinarith [Real.sqrt_nonneg (p : ℝ)]
  · set m : Place (ZMod p) K → ℕ := fun P ↦ Place.ramificationIdx F P
    set xF : F := RatFunc.C ξ * RatFunc.X
    set x : K := algebraMap F K xF
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p) (F' := K)
      hF hK (Place.infty (ZMod p))
    have hord_xF : (Place.infty (ZMod p)).ord xF = -1 := by
      rw [Place.ord_infty, RatFunc.intDegree_mul (by
          rw [← RatFunc.algebraMap_eq_C]; exact (_root_.map_ne_zero _).mpr hξ) RatFunc.X_ne_zero,
        RatFunc.intDegree_C, RatFunc.intDegree_X]; omega
    have hweil := TauCeti.norm_sum_stdAddChar_placeTraceEval_le hK hex Sinf m
      ⟨Q₀, (Set.Finite.mem_toFinset _).mpr hQ₀⟩
      (fun P hP ↦ by
        rw [Place.ord_algebraMap_restrict (ZMod p) F P xF, (Set.Finite.mem_toFinset _).mp hP,
          hord_xF, mul_neg_one])
      (fun P _ ↦ Nat.not_dvd_of_pos_of_lt (Place.ramificationIdx_pos F P)
        (lt_of_le_of_lt ((Place.ramificationIdx_le_finrank F P).trans hfr.le) (by omega)))
      (fun P hP ↦ by
        rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (P.restrict (ZMod p) F) with
            hinf | ⟨q', hq', hqeq⟩
        · exact absurd ((Set.Finite.mem_toFinset _).mpr hinf) hP
        · rw [← Place.mem_integers_restrict_iff (ZMod p) F P xF, hqeq,
            show xF = algebraMap (ZMod p)[X] F (C ξ * X) by rw [map_mul]; rfl,
            Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq']
          exact Nat.cast_nonneg _)
    have hsum_eq :
        (∑ P ∈ R₁.filter (· ∉ Sinf), (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)) =
        ∑ a : ZMod p,
          (quadraticChar (ZMod p) (s.eval a) : ℂ) * (ZMod.stdAddChar (ξ * a) : ℂ) := by
      rw [hR₁_part, Finset.sum_biUnion (fun a ha b hb hab ↦ hFa_disj ha hb hab)]
      have hfib (a : ZMod p) :
          (∑ P ∈ Fa a, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)) =
            (1 + (quadraticChar (ZMod p) (s.eval a) : ℂ)) * (ZMod.stdAddChar (ξ * a) : ℂ) := by
        rw [Finset.sum_congr rfl fun P hP ↦ by
            obtain ⟨hPdeg, hPa⟩ := Finset.mem_filter.mp hP
            rw [placeTraceEval_of_restrict_adic_X_sub_C ((Set.Finite.mem_toFinset _).mp hPdeg)
              hPa], Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast hFa_card a
      simp_rw [hfib, add_mul, one_mul, Finset.sum_add_distrib]
      have horth : ∑ a : ZMod p, (ZMod.stdAddChar (ξ * a) : ℂ) = 0 := by simp [hξ]
      rw [horth, zero_add]
    have hfund : ∑ P ∈ Sinf, m P * P.degree ≤ 2 := by
      rw [Finset.sum_congr rfl fun P hP ↦ by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F P,
          (Set.Finite.mem_toFinset _).mp hP, Place.degree_infty, one_mul]]
      exact (Place.sum_ramificationIdx_mul_relativeDegree_le_finrank (ZMod p) F
        (Place.infty (ZMod p)) Sinf fun P hP ↦ (Set.Finite.mem_toFinset _).mp hP).trans hfr.le
    have hsum_le : ∑ P ∈ Sinf, (m P + 1) * P.degree ≤ 4 :=
      (Finset.sum_le_sum fun P _ ↦ show (m P + 1) * P.degree ≤ 2 * (m P * P.degree) by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right P.degree
          (by have := Place.ramificationIdx_pos F P; dsimp only [m]; omega)).trans
        (by rw [← Finset.mul_sum]; omega)
    have hcond_le : ((2 * (genus (ZMod p) K : ℤ) - 2 +
        ∑ P ∈ Sinf, ((m P : ℤ) + 1) * (P.degree : ℤ) : ℤ) : ℝ) ≤ (s.natDegree : ℝ) + 1 := by
      have : ∑ P ∈ Sinf, ((m P : ℤ) + 1) * (P.degree : ℤ) ≤ 4 := by exact_mod_cast hsum_le
      exact_mod_cast (by linarith : 2 * (genus (ZMod p) K : ℤ) - 2 +
        ∑ P ∈ Sinf, ((m P : ℤ) + 1) * (P.degree : ℤ) ≤ (s.natDegree : ℤ) + 1)
    rw [← hsum_eq]
    exact hweil.trans (mul_le_mul_of_nonneg_right hcond_le (Real.sqrt_nonneg _))

/-! ## Mauduit--Sárközy Order-2 Correlation Bound -/

private lemma neg_one_pow_legendrePolySeq_of_ne_zero {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} {a : ZMod p} (ha : f.eval a ≠ 0) :
    (-1 : ℤ) ^ (if legendreSym p ((f.eval a).val : ℤ) = 1 then (1 : ZMod 2) else 0).val =
      -quadraticChar (ZMod p) (f.eval a) := by
  rw [show legendreSym p ((f.eval a).val : ℤ) = quadraticChar (ZMod p) (f.eval a) by
    rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]]
  rcases quadraticChar_dichotomy ha with h | h <;> rw [h] <;> decide

private lemma fourier_inversion_zmod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p))
    (Φ : ZMod p → ℂ) :
    ∑ a ∈ I, Φ a = ((p : ℂ)⁻¹) * ∑ ξ : ZMod p,
      ZMod.indicatorFourierSum I (-ξ) * ∑ a : ZMod p, Φ a * (ZMod.stdAddChar (ξ * a) : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  suffices h : (∑ ξ : ZMod p, ZMod.indicatorFourierSum I (-ξ) *
      ∑ a : ZMod p, Φ a * (ZMod.stdAddChar (ξ * a) : ℂ)) = (p : ℂ) * ∑ a ∈ I, Φ a by
    rw [h, inv_mul_cancel_left₀ hp0]
  simp_rw [ZMod.indicatorFourierSum_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  have h1 : (∑ a : ZMod p, ∑ ξ : ZMod p, (ZMod.stdAddChar (-ξ * x) : ℂ) *
      (Φ a * (ZMod.stdAddChar (ξ * a) : ℂ))) =
      ∑ a : ZMod p, Φ a * ∑ ξ : ZMod p, (ZMod.stdAddChar (ξ * (a - x)) : ℂ) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [mul_left_comm, ← AddChar.map_add_eq_mul]; congr 2; ring
  rw [h1, Finset.sum_eq_single x (fun a _ hax ↦ by simp [sub_ne_zero.mpr hax])
    (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [mul_comm]

private lemma one_le_sqrt_and_log_of_three_le {p : ℕ} (hp3 : 3 ≤ p) :
    1 ≤ Real.sqrt (p : ℝ) ∧ 1 ≤ Real.log (p : ℝ) := by
  have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  refine ⟨(Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith), ?_⟩
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))

/-- **Mauduit--Sárközy Order-2 Correlation Bound**: for every odd prime `p`, squarefree
polynomial `f : Polynomial (ZMod p)` of degree `1 ≤ f.natDegree`, and prefix length `1 ≤ N ≤ p`,
the order-`2` correlation measure of `legendrePolySeq p f` satisfies
`nthCorrelationMeasure (legendrePolySeq p f) 2 N ≤ 15 * f.natDegree * √p * log p`. -/
theorem nthCorrelationMeasure_legendrePolySeq_le
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {f : Polynomial (ZMod p)}
    (hf : Squarefree f) (hdeg : 1 ≤ f.natDegree) {N : ℕ} (hN : 1 ≤ N) (hNp : N ≤ p) :
    (nthCorrelationMeasure (legendrePolySeq p f) 2 N : ℝ) ≤
      15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
  obtain ⟨hsqrt1, hlog1⟩ := one_le_sqrt_and_log_of_three_le (three_le_of_odd_prime hp)
  have hsqrt_pos : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hlog_pos : 0 ≤ Real.log (p : ℝ) := by positivity
  by_cases hpdeg : p ≤ f.natDegree
  · have : (nthCorrelationMeasure (legendrePolySeq p f) 2 N : ℝ) ≤ (f.natDegree : ℝ) := by
      exact_mod_cast (nthCorrelationMeasure_two_le_pred (legendrePolySeq p f) hN).trans (by omega)
    nlinarith [show 1 ≤ 15 * Real.sqrt (p : ℝ) * Real.log (p : ℝ) by nlinarith]
  · have hdeg_lt : f.natDegree < p := by omega
    set B : ℝ := 15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ)
    suffices hfloor : nthCorrelationMeasure (legendrePolySeq p f) 2 N ≤ Nat.floor B from
      (Nat.cast_le.mpr hfloor).trans (Nat.floor_le (by positivity))
    refine nthCorrelationMeasure_le_of_forall fun U d hU1 hUN hd hdU ↦ ?_
    rw [Nat.le_floor_iff (by positivity)]
    set d₀ := d 0; set d₁ := d 1
    have hd01 : d₀ < d₁ := hd (show (0 : Fin 2) < 1 by decide)
    have hd₁_lt : d₁ < p := by have := hdU 1; omega
    have hUp : U ≤ p := hUN.trans hNp
    set f₀ := f.comp (X + C (d₀ : ZMod p)); set f₁ := f.comp (X + C (d₁ : ZMod p))
    set g := f₀ * f₁
    obtain ⟨hg0, hs_pos⟩ := squarefree_part_comp_prod_natDegree_pos hf hdeg hdeg_lt hd01 hd₁_lt
    obtain ⟨c, s, u, hc0, hs_mon, hs_sqf, hsplit, hdeg_sum⟩ := exists_monic_squarefree_mul_sq hg0
    have hs1 : 1 ≤ s.natDegree := hs_pos hc0 hs_mon hs_sqf hsplit
    have hu_ne0 : u ≠ 0 := fun h ↦ hg0 (by rw [hsplit, h, zero_pow two_ne_zero, mul_zero])
    have hg_deg : g.natDegree = 2 * f.natDegree := by
      have hf_deg (a : ZMod p) : (f.comp (X + C a)).natDegree = f.natDegree := by
        rw [← Polynomial.taylor_apply]; simp
      dsimp only [g]
      rw [natDegree_mul (fun h ↦ hg0 (by change f₀ * f₁ = 0; rw [h, zero_mul]))
        (fun h ↦ hg0 (by change f₀ * f₁ = 0; rw [h, mul_zero])), hf_deg, hf_deg, two_mul]
    have hdeg_sum' : s.natDegree + 2 * u.natDegree = 2 * f.natDegree := hdeg_sum.trans hg_deg
    let corr : ℕ → ℤ := fun i ↦ (-1 : ℤ) ^ (∑ j : Fin 2, (legendrePolySeq p f (i + d j)).val)
    let ψ : ℕ → ℤ := fun i ↦
      quadraticChar (ZMod p) c * quadraticChar (ZMod p) (s.eval (i : ZMod p))
    have hcorr_abs (i : ℕ) : |((corr i : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, show (corr i).natAbs = 1 by
        dsimp only [corr]; rw [Int.natAbs_pow]; simp]; norm_num
    have hcorr_eq : ∀ i : ℕ, g.eval (i : ZMod p) ≠ 0 → corr i = ψ i := fun i hgi ↦ by
      have hgi' : f.eval ((i : ZMod p) + d₀) * f.eval ((i : ZMod p) + d₁) ≠ 0 := by
        simpa [g, f₀, f₁, eval_mul, eval_comp, eval_add, eval_X, eval_C] using hgi
      rw [show corr i = (-1 : ℤ) ^ (legendrePolySeq p f (i + d₀)).val *
          (-1 : ℤ) ^ (legendrePolySeq p f (i + d₁)).val by
            dsimp only [corr]; rw [Fin.sum_univ_two, pow_add],
        legendrePolySeq_apply, legendrePolySeq_apply]
      push_cast
      rw [neg_one_pow_legendrePolySeq_of_ne_zero (mul_ne_zero_iff.mp hgi').1,
        neg_one_pow_legendrePolySeq_of_ne_zero (mul_ne_zero_iff.mp hgi').2,
        neg_mul_neg, ← map_mul]
      have hgeval : f.eval ((i : ZMod p) + d₀) * f.eval ((i : ZMod p) + d₁) =
          c * s.eval (i : ZMod p) * (u.eval (i : ZMod p)) ^ 2 := by
        simpa [f₀, f₁, eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_pow] using
          congrArg (eval (i : ZMod p)) hsplit
      have hua : u.eval (i : ZMod p) ≠ 0 := fun hu0 ↦
        hgi' (by rw [hgeval, hu0, zero_pow two_ne_zero, mul_zero])
      dsimp only [ψ]; rw [hgeval, map_mul, map_mul, quadraticChar_sq_one' hua, mul_one]
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range U) := fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      rw [← ZMod.val_natCast_of_lt (lt_of_lt_of_le hi hUp),
        ← ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hUp), hij]
    have hroots_card (q : (ZMod p)[X]) (hq : q ≠ 0) :
        ((Finset.range U).filter (fun i : ℕ ↦ q.eval (i : ZMod p) = 0)).card ≤ q.natDegree :=
      (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm.trans_le
        ((Finset.card_le_card fun a ha ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
            rw [Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
            exact (Finset.mem_filter.mp hi).2).trans
          ((Multiset.toFinset_card_le _).trans (card_roots' q)))
    let R₁ := (Finset.range U).filter (fun i : ℕ ↦ s.eval (i : ZMod p) = 0)
    let R₂ := (Finset.range U).filter (fun i : ℕ ↦ u.eval (i : ZMod p) = 0)
    have hR₁_card : R₁.card ≤ s.natDegree := hroots_card s hs_sqf.ne_zero
    have hR₂_card : R₂.card ≤ u.natDegree := hroots_card u hu_ne0
    have hχ_bd (z : ZMod p) : |(quadraticChar (ZMod p) z : ℝ)| ≤ 1 := by
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]
    have hpt_err : ∀ i ∈ Finset.range U, |((corr i : ℤ) : ℝ) - ((ψ i : ℤ) : ℝ)| ≤
        (if i ∈ R₁ then (1 : ℝ) else 0) + (if i ∈ R₂ then 2 else 0) := fun i hi ↦ by
      by_cases hgi : g.eval (i : ZMod p) = 0
      · have hg_ev : c * s.eval (i : ZMod p) * (u.eval (i : ZMod p)) ^ 2 = 0 := by
          rw [← hgi]; simpa [g, f₀, f₁] using (congrArg (eval (i : ZMod p)) hsplit).symm
        by_cases hsi : s.eval (i : ZMod p) = 0
        · have hiR₁ : i ∈ R₁ := Finset.mem_filter.mpr ⟨hi, hsi⟩
          simp only [hiR₁, ↓reduceIte, ψ, hsi, quadraticChar_zero, mul_zero, Int.cast_zero,
            sub_zero, hcorr_abs i]
          linarith [show (0 : ℝ) ≤ if i ∈ R₂ then 2 else 0 by split_ifs <;> norm_num]
        · have hua : u.eval (i : ZMod p) = 0 := (mul_eq_zero.mp hg_ev).elim
            (fun h ↦ absurd ((mul_eq_zero.mp h).resolve_left hc0) hsi) sq_eq_zero_iff.mp
          have hiR₂ : i ∈ R₂ := Finset.mem_filter.mpr ⟨hi, hua⟩
          have hψ : |((ψ i : ℤ) : ℝ)| ≤ 1 := by
            dsimp only [ψ]; rw [Int.cast_mul, abs_mul]
            exact (mul_le_mul (hχ_bd c) (hχ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          simp only [hiR₂, ↓reduceIte]
          linarith [abs_sub ((corr i : ℤ) : ℝ) ((ψ i : ℤ) : ℝ), hcorr_abs i,
            show (0 : ℝ) ≤ if i ∈ R₁ then 1 else 0 by split_ifs <;> norm_num]
      · rw [hcorr_eq i hgi, sub_self, abs_zero]; split_ifs <;> norm_num
    have herr_sum : |∑ i ∈ Finset.range U, ((corr i : ℤ) : ℝ) -
        ∑ i ∈ Finset.range U, ((ψ i : ℤ) : ℝ)| ≤ 2 * (f.natDegree : ℝ) := by
      have hR₁_sub : Finset.range U ∩ R₁ = R₁ :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      have hR₂_sub : Finset.range U ∩ R₂ = R₂ :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ i ∈ Finset.range U, |((corr i : ℤ) : ℝ) - ((ψ i : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range U,
              ((if i ∈ R₁ then (1 : ℝ) else 0) + (if i ∈ R₂ then 2 else 0)) :=
            Finset.sum_le_sum hpt_err
        _ = (R₁.card : ℝ) + 2 * (R₂.card : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, hR₁_sub, hR₂_sub,
              Finset.sum_const, nsmul_eq_mul, mul_one]; ring
        _ ≤ 2 * (f.natDegree : ℝ) := by
            exact_mod_cast (by omega : R₁.card + 2 * R₂.card ≤ 2 * f.natDegree)
    set I : Finset (ZMod p) := (Finset.range U).image (Nat.cast : ℕ → ZMod p)
    have hI_prog : I.IsArithProgression := by
      rw [show I = (Finset.range U).image (fun k : ℕ ↦ (0 : ZMod p) + k • (1 : ZMod p)) by
        simp [I]]
      exact Finset.isArithProgression_image_range 0 1 U
    have hsum_I : ∑ i ∈ Finset.range U, (quadraticChar (ZMod p) (s.eval (i : ZMod p)) : ℂ) =
        ∑ a ∈ I, (quadraticChar (ZMod p) (s.eval a) : ℂ) :=
      (Finset.sum_image (f := fun a : ZMod p ↦ (quadraticChar (ZMod p) (s.eval a) : ℂ))
        (fun _ hx _ hy h ↦ hinj hx hy h)).symm
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hmain_c : ‖∑ a ∈ I, (quadraticChar (ZMod p) (s.eval a) : ℂ)‖ ≤
        3 * ((s.natDegree : ℝ) + 1) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
      rw [fourier_inversion_zmod I (fun a ↦ (quadraticChar (ZMod p) (s.eval a) : ℂ)),
        norm_mul, norm_inv, Complex.norm_natCast]
      calc (p : ℝ)⁻¹ * ‖∑ ξ : ZMod p, ZMod.indicatorFourierSum I (-ξ) *
              ∑ a : ZMod p, (quadraticChar (ZMod p) (s.eval a) : ℂ) *
                (ZMod.stdAddChar (ξ * a) : ℂ)‖
          ≤ (p : ℝ)⁻¹ * ∑ ξ : ZMod p, ‖ZMod.indicatorFourierSum I (-ξ)‖ *
              (((s.natDegree : ℝ) + 1) * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ ↦
              (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left
                (norm_sum_quadraticChar_poly_mul_stdAddChar_le hp hs_sqf hs1 ξ)
                (norm_nonneg _)))) (by positivity)
        _ ≤ (p : ℝ)⁻¹ * ((3 * (p : ℝ) * Real.log (p : ℝ)) *
              (((s.natDegree : ℝ) + 1) * Real.sqrt (p : ℝ))) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              ((Equiv.sum_comp (Equiv.neg (ZMod p)) (fun ξ ↦ ‖ZMod.indicatorFourierSum I ξ‖)
                ).trans_le (ZMod.sum_norm_indicatorFourierSum_le hI_prog)) (by positivity))
              (by positivity)
        _ = 3 * ((s.natDegree : ℝ) + 1) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
            field_simp [hp_pos.ne']
    have hmain_r : |∑ i ∈ Finset.range U, ((ψ i : ℤ) : ℝ)| ≤
        3 * ((s.natDegree : ℝ) + 1) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
      have hfac : ∑ i ∈ Finset.range U, ((ψ i : ℤ) : ℝ) = (quadraticChar (ZMod p) c : ℝ) *
          ∑ i ∈ Finset.range U, (quadraticChar (ZMod p) (s.eval (i : ZMod p)) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ψ]; push_cast; rfl
      have hsum_abs : |∑ i ∈ Finset.range U, (quadraticChar (ZMod p) (s.eval (i : ZMod p)) : ℝ)| =
          ‖∑ a ∈ I, (quadraticChar (ZMod p) (s.eval a) : ℂ)‖ := by
        rw [← hsum_I, show (∑ i ∈ Finset.range U,
            (quadraticChar (ZMod p) (s.eval (i : ZMod p)) : ℂ)) =
            ((∑ i ∈ Finset.range U,
              (quadraticChar (ZMod p) (s.eval (i : ZMod p)) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hfac, abs_mul, hsum_abs]
      exact (mul_le_mul_of_nonneg_right (hχ_bd c) (norm_nonneg _)).trans
        ((one_mul _).le.trans hmain_c)
    have hs_deg_real : (s.natDegree : ℝ) + 1 ≤ 3 * (f.natDegree : ℝ) := by
      have : (s.natDegree : ℝ) ≤ 2 * (f.natDegree : ℝ) := by
        exact_mod_cast (by omega : s.natDegree ≤ 2 * f.natDegree)
      have : (1 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hdeg
      linarith
    have hprod_ge1 : 1 ≤ Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by nlinarith
    rw [show ((∑ i ∈ Finset.range U, corr i).natAbs : ℝ) =
        |∑ i ∈ Finset.range U, ((corr i : ℤ) : ℝ)| by
      rw [← Int.cast_natCast (∑ i ∈ Finset.range U, corr i).natAbs, Int.natCast_natAbs,
        Int.cast_abs]; push_cast; rfl]
    calc |∑ i ∈ Finset.range U, ((corr i : ℤ) : ℝ)|
        ≤ |∑ i ∈ Finset.range U, ((ψ i : ℤ) : ℝ)| +
            |∑ i ∈ Finset.range U, ((corr i : ℤ) : ℝ) -
              ∑ i ∈ Finset.range U, ((ψ i : ℤ) : ℝ)| := by
          linarith [abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range U, ((corr i : ℤ) : ℝ))
            (∑ i ∈ Finset.range U, ((ψ i : ℤ) : ℝ))]
      _ ≤ 3 * ((s.natDegree : ℝ) + 1) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) +
            2 * (f.natDegree : ℝ) := add_le_add hmain_r herr_sum
      _ ≤ 3 * (3 * (f.natDegree : ℝ)) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) +
            2 * (f.natDegree : ℝ) * (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos) hlog_pos)
            (le_mul_of_one_le_right (by positivity) hprod_ge1)
      _ ≤ 15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
          have : 0 ≤ (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by positivity
          linarith

/-! ## Finite and Asymptotic 2-Adic Complexity Bounds for Legendre Sequences -/

private lemma logb_sub_corr_ge {p : ℕ} [Fact p.Prime] (hp : Odd p) {f : Polynomial (ZMod p)}
    (hf : Squarefree f) (hdeg : 1 ≤ f.natDegree) {N : ℕ} (hN : 1 ≤ N)
    (hpos : 15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) < (min N p : ℝ)) :
    Real.logb 2 ((min N p : ℝ) -
        15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) ≤
      Real.logb 2 ((min N p : ℝ) -
        (nthCorrelationMeasure (legendrePolySeq p f) 2 (min N p) : ℝ)) := by
  have hcorr := nthCorrelationMeasure_legendrePolySeq_le hp hf hdeg
    (le_min hN (Fact.out : p.Prime).one_le) (min_le_right N p)
  exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (sub_pos.mpr hpos) (by linarith)

/-- Finite lower bound on the ceiling of the $N$th $2$-adic complexity of `legendrePolySeq p f`
for an odd prime `p` and squarefree `f` of degree `1 ≤ f.natDegree`. -/
theorem ceil_nthTwoAdicComplexity_legendrePolySeq_ge_of_squarefree
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {f : Polynomial (ZMod p)}
    (hf : Squarefree f) (hdeg : 1 ≤ f.natDegree) {N : ℕ} (hN : 1 ≤ N)
    (hpos : 15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) < (min N p : ℝ)) :
    Real.logb 2 ((min N p : ℝ) -
        15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) - 1 ≤
      (⌈nthTwoAdicComplexity (legendrePolySeq p f) N⌉ : ℝ) := by
  linarith [logb_sub_corr_ge hp hf hdeg hN hpos,
    ceil_nthTwoAdicComplexity_legendrePolySeq_ge p f hN]

/-- Unceiled strict lower bound on the $N$th $2$-adic complexity of `legendrePolySeq p f`
for an odd prime `p` and squarefree `f` of degree `1 ≤ f.natDegree`. -/
theorem nthTwoAdicComplexity_legendrePolySeq_gt_of_squarefree
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {f : Polynomial (ZMod p)}
    (hf : Squarefree f) (hdeg : 1 ≤ f.natDegree) {N : ℕ} (hN : 1 ≤ N)
    (hpos : 15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) < (min N p : ℝ)) :
    Real.logb 2 ((min N p : ℝ) -
        15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) - 2 <
      nthTwoAdicComplexity (legendrePolySeq p f) N := by
  linarith [logb_sub_corr_ge hp hf hdeg hN hpos, nthTwoAdicComplexity_legendrePolySeq_gt p f hN]

/-- Ceiling 2-adic complexity bound for `legendrePolySeq p f` when `N ≤ p`. -/
theorem ceil_nthTwoAdicComplexity_legendrePolySeq_ge_of_le_prime
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {f : Polynomial (ZMod p)}
    (hf : Squarefree f) (hdeg : 1 ≤ f.natDegree) {N : ℕ} (hN : 1 ≤ N) (hNp : N ≤ p)
    (hpos : 15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) < (N : ℝ)) :
    Real.logb 2 ((N : ℝ) -
        15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) - 1 ≤
      (⌈nthTwoAdicComplexity (legendrePolySeq p f) N⌉ : ℝ) := by
  rw [← min_eq_left (Nat.cast_le (α := ℝ).mpr hNp)] at hpos ⊢
  exact ceil_nthTwoAdicComplexity_legendrePolySeq_ge_of_squarefree hp hf hdeg hN hpos

/-- Specialization of `nthTwoAdicComplexity_legendrePolySeq_gt_of_squarefree` when `N ≤ p`. -/
theorem nthTwoAdicComplexity_legendrePolySeq_gt_of_le_prime
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {f : Polynomial (ZMod p)}
    (hf : Squarefree f) (hdeg : 1 ≤ f.natDegree) {N : ℕ} (hN : 1 ≤ N) (hNp : N ≤ p)
    (hpos : 15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) < (N : ℝ)) :
    Real.logb 2 ((N : ℝ) -
        15 * (f.natDegree : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) - 2 <
      nthTwoAdicComplexity (legendrePolySeq p f) N := by
  rw [← min_eq_left (Nat.cast_le (α := ℝ).mpr hNp)] at hpos ⊢
  exact nthTwoAdicComplexity_legendrePolySeq_gt_of_squarefree hp hf hdeg hN hpos

/-- Asymptotic $2$-adic complexity lower bound for families of polynomial Legendre sequences:
whenever `f k` is squarefree of degree `≥ 1` over `ZMod (p k)` for odd primes `p k`, `1 ≤ N k`,
and `(f k).natDegree * √(p k) * log (p k) = o(min (N k) (p k))`, there exists `g = o(1)` such that
for all `k` with `15 * (f k).natDegree * √(p k) * log (p k) < min (N k) (p k)` (which holds
eventually), both `log_2 (min (N k) (p k)) - 1 + g k ≤ ⌈Φ_2(L_k, N_k)⌉` and
`log_2 (min (N k) (p k)) - 2 + g k < Φ_2(L_k, N_k)`. -/
theorem legendrePolySeq_twoAdicComplexity_asymptotic_min
    (p : ℕ → ℕ) [∀ k, Fact (p k).Prime] (hp : ∀ k, Odd (p k))
    (f : ∀ k, Polynomial (ZMod (p k))) (hf : ∀ k, Squarefree (f k))
    (hdeg : ∀ k, 1 ≤ (f k).natDegree) (N : ℕ → ℕ) (hN : ∀ k, 1 ≤ N k)
    (ho : (fun k : ℕ ↦ ((f k).natDegree : ℝ) * Real.sqrt (p k : ℝ) * Real.log (p k : ℝ))
      =o[Filter.atTop] (fun k : ℕ ↦ (min (N k) (p k) : ℝ))) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (∀ᶠ k in Filter.atTop,
        15 * ((f k).natDegree : ℝ) * Real.sqrt (p k : ℝ) * Real.log (p k : ℝ) <
          (min (N k) (p k) : ℝ)) ∧
      ∀ k : ℕ,
        15 * ((f k).natDegree : ℝ) * Real.sqrt (p k : ℝ) * Real.log (p k : ℝ) <
            (min (N k) (p k) : ℝ) →
          Real.logb 2 (min (N k) (p k) : ℝ) - 1 + g k ≤
            (⌈nthTwoAdicComplexity (legendrePolySeq (p k) (f k)) (N k)⌉ : ℝ) ∧
          Real.logb 2 (min (N k) (p k) : ℝ) - 2 + g k <
            nthTwoAdicComplexity (legendrePolySeq (p k) (f k)) (N k) := by
  let err : ℕ → ℝ := fun k ↦
    15 * ((f k).natDegree : ℝ) * Real.sqrt (p k : ℝ) * Real.log (p k : ℝ)
  let g : ℕ → ℝ := fun k ↦ Real.logb 2 (1 - err k / (min (N k) (p k) : ℝ))
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ err k / (min (N k) (p k) : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [err, mul_assoc] using (ho.const_mul_left 15).tendsto_div_nhds_zero
  have hsub : Filter.Tendsto (fun k : ℕ ↦ 1 - err k / (min (N k) (p k) : ℝ))
      Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub hdiv
  have hmin_pos (k : ℕ) : (0 : ℝ) < (min (N k) (p k) : ℝ) := by
    exact_mod_cast le_min (hN k) (Fact.out : (p k).Prime).one_le
  refine ⟨g, (Asymptotics.isLittleO_one_iff ℝ).mpr
      (by simpa [g] using hsub.logb (b := 2) one_ne_zero),
    hdiv.eventually_lt_const zero_lt_one |>.mono fun k hk ↦ (div_lt_one (hmin_pos k)).mp hk,
    fun k hk ↦ ?_⟩
  have hfac : (min (N k) (p k) : ℝ) - err k =
      (min (N k) (p k) : ℝ) * (1 - err k / (min (N k) (p k) : ℝ)) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (hmin_pos k).ne']
  have hlog_eq : Real.logb 2 ((min (N k) (p k) : ℝ) - err k) =
      Real.logb 2 (min (N k) (p k) : ℝ) + g k :=
    hfac ▸ Real.logb_mul (hmin_pos k).ne' (fun h0 ↦ by rw [h0, mul_zero] at hfac; linarith)
  have hceil := ceil_nthTwoAdicComplexity_legendrePolySeq_ge_of_squarefree
    (hp k) (hf k) (hdeg k) (hN k) hk
  have hstrict := nthTwoAdicComplexity_legendrePolySeq_gt_of_squarefree
    (hp k) (hf k) (hdeg k) (hN k) hk
  dsimp only [err] at hlog_eq; rw [hlog_eq] at hceil hstrict
  exact ⟨by linarith, by linarith⟩

/-! ## Counterexample to `o(N)` Hypothesis via `X ^ p - X` -/

/-- Over `ZMod p` for a prime `p`, the polynomial `X ^ p - X` is squarefree and has degree `p`. -/
theorem squarefree_X_pow_sub_X_zmod (p : ℕ) [Fact p.Prime] :
    Squarefree (X ^ p - X : Polynomial (ZMod p)) ∧
      (X ^ p - X : Polynomial (ZMod p)).natDegree = p := by
  have hsep : (X ^ p - X : Polynomial (ZMod p)).Separable := by
    rw [Polynomial.Separable, derivative_sub, derivative_X_pow, derivative_X]
    simpa using isCoprime_one_right.neg_right
  exact ⟨hsep.squarefree, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt⟩

/-- For every prime `p` and every `n : ℕ`, `legendrePolySeq p (X ^ p - X) n = 0`. -/
theorem legendrePolySeq_X_pow_sub_X_eq_zero (p : ℕ) [Fact p.Prime] (n : ℕ) :
    legendrePolySeq p (X ^ p - X) n = 0 := by
  rw [legendrePolySeq_apply, show (X ^ p - X : Polynomial (ZMod p)).eval (n : ZMod p) = 0 by
      simp [ZMod.pow_card], ZMod.val_zero, Nat.cast_zero, legendreSym.at_zero]
  simp

/-- For every prime `p` and every `N : ℕ`, the $N$th $2$-adic complexity of
`legendrePolySeq p (X ^ p - X)` vanishes. -/
@[simp]
theorem nthTwoAdicComplexity_legendrePolySeq_X_pow_sub_X_eq_zero (p N : ℕ) [Fact p.Prime] :
    nthTwoAdicComplexity (legendrePolySeq p (X ^ p - X)) N = 0 := by
  have hsum0 : prefixDyadicSum (legendrePolySeq p (X ^ p - X)) N = 0 := by
    rw [prefixDyadicSum_def]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [legendrePolySeq_X_pow_sub_X_eq_zero, ZMod.val_zero, zero_mul]
  have hmin1 : nthTwoAdicMin (legendrePolySeq p (X ^ p - X)) N = 1 := by
    refine le_antisymm ?_ (one_le_nthTwoAdicMin _ _)
    simpa using nthTwoAdicMin_le_of_witness (s := legendrePolySeq p (X ^ p - X)) (N := N)
      (f := 0) (q := 1) odd_one (by rw [hsum0]; simp [Int.ModEq])
  rw [nthTwoAdicComplexity_eq_logb, hmin1, Nat.cast_one, Real.logb_one]

/-- Counterexample showing why `o(N)` cannot replace `o(min N p)` when `N` grows faster than `p`:
along any sequence of odd primes `p k → ∞` with `f k := X ^ (p k) - X` and `N k := (p k) ^ 2`,
each `f k` is squarefree of degree `p k ≥ 3` and `(f k).natDegree * √(p k) * log (p k) = o(N k)`,
yet `nthTwoAdicComplexity (legendrePolySeq (p k) (f k)) (N k) = 0` while
`0 < Real.logb 2 (min (N k) (p k)) - 1` for every `k` and diverges to `+∞`. -/
theorem legendrePolySeq_X_pow_sub_X_asymptotic_counterexample
    (p : ℕ → ℕ) [∀ k, Fact (p k).Prime] (hp : ∀ k, Odd (p k))
    (htend : Filter.Tendsto (fun k ↦ (p k : ℝ)) Filter.atTop Filter.atTop) :
    let f : ∀ k, Polynomial (ZMod (p k)) := fun k ↦ X ^ p k - X
    let N : ℕ → ℕ := fun k ↦ p k ^ 2
    (∀ k, Squarefree (f k) ∧ 2 ≤ (f k).natDegree) ∧
    ((fun k : ℕ ↦ ((f k).natDegree : ℝ) * Real.sqrt (p k : ℝ) * Real.log (p k : ℝ))
      =o[Filter.atTop] (fun k : ℕ ↦ (N k : ℝ))) ∧
    (∀ k, nthTwoAdicComplexity (legendrePolySeq (p k) (f k)) (N k) = 0 ∧
      (⌈nthTwoAdicComplexity (legendrePolySeq (p k) (f k)) (N k)⌉ : ℝ) = 0 ∧
      0 < Real.logb 2 (min (N k) (p k) : ℝ) - 1) ∧
    Filter.Tendsto (fun k ↦ Real.logb 2 (min (N k) (p k) : ℝ) - 1) Filter.atTop Filter.atTop := by
  intro f N
  have hp3 (k : ℕ) : 3 ≤ p k := three_le_of_odd_prime (hp k)
  have hmin_eq (k : ℕ) : min (N k : ℝ) (p k : ℝ) = (p k : ℝ) :=
    min_eq_right (by exact_mod_cast (show p k ≤ N k by dsimp [N]; have := hp3 k; nlinarith))
  refine ⟨fun k ↦ ⟨(squarefree_X_pow_sub_X_zmod (p k)).1, by
      rw [(squarefree_X_pow_sub_X_zmod (p k)).2]; have := hp3 k; omega⟩, ?_, fun k ↦ ?_, ?_⟩
  · have hlog_o : (fun k : ℕ ↦ Real.log (p k : ℝ)) =o[Filter.atTop]
        (fun k : ℕ ↦ (p k : ℝ) ^ (1 / 2 : ℝ)) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto htend
    have hmul_o := (Asymptotics.isBigO_refl (fun k : ℕ ↦ (p k : ℝ) * Real.sqrt (p k : ℝ))
      Filter.atTop).mul_isLittleO hlog_o
    refine hmul_o.congr' (by filter_upwards with k; rw [(squarefree_X_pow_sub_X_zmod (p k)).2])
      (by filter_upwards with k
          rw [← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          dsimp only [N]; push_cast; ring)
  · have h0 := nthTwoAdicComplexity_legendrePolySeq_X_pow_sub_X_eq_zero (p k) (N k)
    have hlog_gt : 1 < Real.logb 2 (min (N k) (p k) : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_lt_logb (by norm_num) (by norm_num)
        (by rw [hmin_eq k]; exact_mod_cast (by have := hp3 k; omega : 2 < p k))
    exact ⟨h0, by rw [h0]; simp, by linarith⟩
  · have hlog_tend : Filter.Tendsto (fun k ↦ Real.logb 2 (p k : ℝ) - 1)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.comp (g := fun x : ℝ ↦ Real.logb 2 x - 1)
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 1 ((2 : ℝ) ^ (b + 1)), fun x hx ↦ by
          linarith [(Real.le_logb_iff_rpow_le (by norm_num)
            (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx))).mpr
            ((le_max_right _ _).trans hx)]⟩) htend
    simpa [hmin_eq] using hlog_tend

end Papers.arxiv_2309_12769
