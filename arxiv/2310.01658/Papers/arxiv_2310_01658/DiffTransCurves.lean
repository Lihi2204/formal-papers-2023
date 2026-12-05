module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.FiniteOrderZeros
public import PaperLib.Analysis.SpecialFunctions.HolderGamma.Holder
public import Mathlib.RingTheory.MvPolynomial.Basic

import PaperLib.Analysis.SpecialFunctions.HolderGamma.Transfer
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Algebraic Plane Curves Meeting Differentially Transcendental Functions

Formalization of Theorem 3.3 (`\label{thm:difftrans}`) and the first proof of Theorem 3.4
(`\label{OneVarEC}`) via Hölder's theorem and Hadamard's factorization theorem in Section 3.1 and
Section 3.2 of Sebastian Eterović and Adele Padgett, *Some equations involving the gamma function*,
`arXiv:2310.01658` (`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».infinite_zeros_of_isDiffTransOn_isFiniteOrder`: Theorem 3.3 for
  finitely-meromorphic finite-order differentially transcendental functions.
- `Papers.«arxiv-2310.01658».infinite_zeros_Gamma_of_not_dvd_Y`,
  `Papers.«arxiv-2310.01658».infinite_zeros_Gamma_of_irreducible`: first proof of Theorem 3.4 for
  Euler's Gamma function.
- `Papers.«arxiv-2310.01658».empty_zeros_Gamma_X_one`: sharpness witness showing `p(X, Y) = Y` has
  no pole-free solutions `Γ(z) = 0`.

## Source correspondence

- Theorem 3.3 (`\label{thm:difftrans}`, lines 631–644):
  `infinite_zeros_of_isDiffTransOn_isFiniteOrder`.
- Theorem 3.4 (`\label{OneVarEC}`, first proof, lines 659–665):
  `infinite_zeros_Gamma_of_irreducible`, `empty_zeros_Gamma_X_one`.

-/

public section

namespace Papers.arxiv_2310_01658

open Complex Filter Set Topology

private theorem finite_roots_poly {p : Polynomial ℂ} (hp : p ≠ 0) :
    {z : ℂ | p.eval z = 0}.Finite :=
  (p.roots.toFinset.finite_toSet).subset fun _ hz ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz)

private theorem poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (Polynomial.lcoeff ℂ k) f s


/-! ### Infinite algebraic zeros for finite-order differentially transcendental functions -/

/-- **Infinite algebraic zeros of finite-order differentially transcendental functions.** Let
`h ≠ 0` be a polynomial such that `h * f` is entire of finite order, and let `f` be differentially
transcendental on an open connected subset `U ⊆ {z | h.eval z ≠ 0}`. Then for every polynomial
`p ∈ ℂ[X, Y]` depending on `Y` (`p.degreeOf 1 ≠ 0`), `p(z, f(z)) = 0` has infinitely many solutions
`z` with `h.eval z ≠ 0`. -/
theorem infinite_zeros_of_isDiffTransOn_isFiniteOrder {f : ℂ → ℂ} {h : Polynomial ℂ} (hh : h ≠ 0)
    (hf_entire : Differentiable ℂ fun z ↦ h.eval z * f z)
    (hf_ord : TauCeti.IsFiniteOrder fun z ↦ h.eval z * f z)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_sub : U ⊆ {z : ℂ | h.eval z ≠ 0}) (hf_trans : IsDiffTransOn U f)
    {p : MvPolynomial (Fin 2) ℂ} (hp : p.degreeOf 1 ≠ 0) :
    {z : ℂ | h.eval z ≠ 0 ∧ MvPolynomial.eval ![z, f z] p = 0}.Infinite := by
  classical
  by_contra hfin; rw [Set.not_infinite] at hfin
  let g : ℂ → ℂ := fun z ↦ MvPolynomial.eval ![z, f z] p
  let d : ℕ := p.degreeOf 1; let H : Polynomial ℂ := h ^ d; have hH : H ≠ 0 := pow_ne_zero d hh
  let F : ℂ → ℂ := fun z ↦ h.eval z * f z
  have hHg_eq : ∀ z : ℂ, H.eval z * g z =
      ∑ m ∈ p.support, p.coeff m * z ^ (m 0) * (h.eval z) ^ (d - m 1) * (F z) ^ (m 1) := fun z ↦ by
    simp only [H, g, F, Polynomial.eval_pow, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [show (h.eval z) ^ d = (h.eval z) ^ (d - m 1) * (h.eval z) ^ (m 1) by
      rw [← pow_add, Nat.sub_add_cancel (MvPolynomial.le_degreeOf_of_mem_support 1 hm)]]; ring
  have hHg_diff : Differentiable ℂ fun z ↦ H.eval z * g z := by
    rw [show (fun z ↦ H.eval z * g z) = fun z ↦ ∑ m ∈ p.support,
        p.coeff m * z ^ (m 0) * (h.eval z) ^ (d - m 1) * (F z) ^ (m 1) from funext hHg_eq]
    exact Differentiable.fun_sum fun m _ ↦
      (((differentiable_const _).mul (differentiable_id.pow _)).mul
        (h.differentiable.pow _)).mul (hf_entire.pow _)
  have hHg_ord : TauCeti.IsFiniteOrder fun z ↦ H.eval z * g z := by
    rw [show (fun z ↦ H.eval z * g z) = fun z ↦ ∑ m ∈ p.support,
        p.coeff m * z ^ (m 0) * (h.eval z) ^ (d - m 1) * (F z) ^ (m 1) from funext hHg_eq]
    have hpow_ord : ∀ (k : ℕ) {φ : ℂ → ℂ}, TauCeti.IsFiniteOrder φ →
        TauCeti.IsFiniteOrder fun z ↦ (φ z) ^ k := fun k φ hφ ↦ by
      induction k with | zero => simp | succ k ih => simpa [pow_succ] using ih.mul hφ
    refine Finset.induction_on p.support (by simp) fun m s hm ih ↦ ?_
    simp_rw [Finset.sum_insert hm]
    exact (((TauCeti.isFiniteOrder_const _).mul
      (hpow_ord (m 0) (by simpa using Polynomial.X.isFiniteOrder_eval))).mul
      (hpow_ord (d - m 1) h.isFiniteOrder_eval)).mul (hpow_ord (m 1) hf_ord) |>.add ih
  have hne_g : ∃ z, H.eval z * g z ≠ 0 := by
    let emb : Fin 2 ↪ Option (Fin 1) :=
      ⟨fun i ↦ if i = 0 then none else some 0, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    have hp_ne : p ≠ 0 := fun hp0 ↦ hp (by rw [hp0, MvPolynomial.degreeOf_zero])
    have hP₀_ne : MvPolynomial.rename emb p ≠ 0 := fun h0 ↦
      hp_ne (MvPolynomial.rename_injective emb emb.injective (by rw [map_zero]; exact h0))
    obtain ⟨z, hzU, hz_ne⟩ :=
      (isDiffTransOn_def U f).mp hf_trans 0 (MvPolynomial.rename emb p) hP₀_ne
    have hev : MvPolynomial.eval (Option.elim' z fun k : Fin 1 ↦ iteratedDeriv k.1 f z)
        (MvPolynomial.rename emb p) = g z := by
      rw [MvPolynomial.eval_rename]
      have harg : (Option.elim' z fun k : Fin 1 ↦ iteratedDeriv k.1 f z) ∘ emb = ![z, f z] := by
        ext i; fin_cases i
        · rfl
        · change iteratedDeriv 0 f z = f z; simp
      rw [harg]
    rw [hev] at hz_ne
    exact ⟨z, mul_ne_zero (by rw [Polynomial.eval_pow]; exact pow_ne_zero d (hU_sub hzU)) hz_ne⟩
  obtain ⟨P, Q, -, hPQ⟩ := Complex.exists_eq_rat_mul_cexp_of_isFiniteOrder_finite_zeros
    hH hHg_diff hHg_ord hne_g
    (hfin.subset fun z hz ↦ ⟨fun hh0 ↦ hz.1 (by simp [H, hh0, d, hp]), hz.2⟩)
  have hf_diff : DifferentiableOn ℂ f U :=
    (hf_entire.differentiableOn.div h.differentiable.differentiableOn fun z hz ↦ hU_sub hz).congr
      fun z hz ↦ (mul_div_cancel_left₀ (f z) (hU_sub hz)).symm
  exact (isDiffTransOn_iff_not_isDiffAlgOn.mp hf_trans)
    ((isDiffAlgOn_of_eq_rat_mul_cexp hU_open hH fun z _ hHz ↦ hPQ z hHz).of_mvPolynomial_comp
      hU_open hU_conn hf_diff hp)

/-- **Infinite algebraic zeros of `Complex.Gamma` (divisibility form).** Every polynomial
`p ∈ ℂ[X, Y]` depending on `Y` and not divisible by `Y` vanishes at `(z, Γ(z))` for infinitely many
`z ∈ ℂ \ (-ℕ)`. -/
theorem infinite_zeros_Gamma_of_not_dvd_Y {p : MvPolynomial (Fin 2) ℂ}
    (hp_deg : p.degreeOf 1 ≠ 0) (hp_ndvd : ¬ MvPolynomial.X 1 ∣ p) :
    {z : ℂ | (∀ n : ℕ, z ≠ -(n : ℂ)) ∧ MvPolynomial.eval ![z, Gamma z] p = 0}.Infinite := by
  classical
  let d : ℕ := p.degreeOf 1; have hd_pos : 0 < d := Nat.pos_of_ne_zero hp_deg
  let rev : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) :=
    fun m ↦ Finsupp.single 0 (m 0) + Finsupp.single 1 (d - m 1)
  have hrev_inj : Set.InjOn rev p.support := fun m₁ hm₁ m₂ hm₂ hEq ↦ by
    have h1 := MvPolynomial.le_degreeOf_of_mem_support 1 hm₁
    have h2 := MvPolynomial.le_degreeOf_of_mem_support 1 hm₂
    have h0 : m₁ 0 = m₂ 0 := by simpa [rev] using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) hEq
    have h1' : d - m₁ 1 = d - m₂ 1 := by simpa [rev] using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) hEq
    ext i; fin_cases i
    · exact h0
    · change m₁ 1 = m₂ 1; omega
  let q : MvPolynomial (Fin 2) ℂ := ∑ m ∈ p.support, MvPolynomial.monomial (rev m) (p.coeff m)
  have hq_coeff : ∀ m ∈ p.support, q.coeff (rev m) = p.coeff m := fun m hm ↦ by
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m (fun m' hm' hne ↦ ite_eq_right fun hEq ↦ hne (hrev_inj hm' hm hEq))
      (fun h ↦ False.elim (h hm)), ite_eq_left rfl]
  have hq_eval : ∀ (z w : ℂ), w ≠ 0 →
      MvPolynomial.eval ![z, w⁻¹] q = w⁻¹ ^ d * MvPolynomial.eval ![z, w] p := fun z w hw ↦ by
    rw [show MvPolynomial.eval ![z, w⁻¹] q =
        ∑ m ∈ p.support, MvPolynomial.eval ![z, w⁻¹] (MvPolynomial.monomial (rev m) (p.coeff m))
        from map_sum _ _ _, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 := MvPolynomial.le_degreeOf_of_mem_support 1 hm
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [rev, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show w⁻¹ ^ (d - m 1) = w⁻¹ ^ d * w ^ (m 1) by
      rw [show w⁻¹ ^ d = w⁻¹ ^ (d - m 1) * w⁻¹ ^ (m 1) by rw [← pow_add, Nat.sub_add_cancel hm1],
        mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, mul_one]]
    ring
  have hex_m0 : ∃ m ∈ p.support, m 1 = 0 := by
    by_contra h; push Not at h; apply hp_ndvd
    refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m - Finsupp.single 1 1) (p.coeff m), ?_⟩
    conv_lhs => rw [p.as_sum]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m 1 := Nat.pos_of_ne_zero (h m hm)
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hmeq : m = Finsupp.single (1 : Fin 2) 1 + (m - Finsupp.single (1 : Fin 2) 1) := by
      ext i; fin_cases i
      · simp
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        change m 1 = Finsupp.single (1 : Fin 2) 1 1 + (m 1 - Finsupp.single (1 : Fin 2) 1 1)
        rw [Finsupp.single_eq_same]; omega
    rw [← hmeq]
  have hq_deg : q.degreeOf 1 ≠ 0 := by
    obtain ⟨m, hm, hm1⟩ := hex_m0
    have hmem : rev m ∈ q.support := MvPolynomial.mem_support_iff.mpr
      (by rw [hq_coeff m hm]; exact MvPolynomial.mem_support_iff.mp hm)
    have hle := MvPolynomial.le_degreeOf_of_mem_support 1 hmem
    simp only [rev, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, hm1, Nat.sub_zero] at hle
    omega
  have hZq_inf : {z : ℂ | MvPolynomial.eval ![z, (Gamma z)⁻¹] q = 0}.Infinite := by
    simpa using infinite_zeros_of_isDiffTransOn_isFiniteOrder (h := 1) one_ne_zero
      (by simpa using differentiable_one_div_Gamma) (by simpa using Complex.isFiniteOrder_inv_Gamma)
      (isOpen_lt continuous_const Complex.continuous_re)
      ⟨⟨1, by simp⟩, (convex_halfSpace_re_gt 0).isPreconnected⟩
      (fun _ _ ↦ by simp) isDiffTransOn_inv_Gamma_re_pos hq_deg
  let L : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] q
  have hL_eval : ∀ z : ℂ, L.eval z = MvPolynomial.eval ![z, 0] q := fun z ↦ by
    change (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] q).eval z = _
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
        MvPolynomial.eval_X, ha]; fin_cases i <;> simp
  have hL_ne : L ≠ 0 := by
    obtain ⟨m, hm, hm_max⟩ := p.support.exists_max_image (fun m ↦ m 1)
      (MvPolynomial.support_nonempty.mpr fun h0 ↦ hp_deg (by simp [h0]))
    have hm1 : m 1 = d := le_antisymm (MvPolynomial.le_degreeOf_of_mem_support 1 hm)
      (by rw [show d = p.degreeOf 1 from rfl, MvPolynomial.degreeOf_eq_sup]
          exact Finset.sup_le hm_max)
    intro hL0
    have hc := congrArg (fun r : Polynomial ℂ ↦ r.coeff (m 0)) hL0
    rw [show L = ∑ m' ∈ p.support,
        MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, (0 : Polynomial ℂ)]
          (MvPolynomial.monomial (rev m') (p.coeff m')) from MvPolynomial.eval₂_sum _ _ _ _,
      poly_coeff_finset_sum, Polynomial.coeff_zero] at hc
    have hterm : ∀ m' ∈ p.support,
        (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, (0 : Polynomial ℂ)]
          (MvPolynomial.monomial (rev m') (p.coeff m'))).coeff (m 0) =
          if m' = m then p.coeff m else 0 := fun m' hm' ↦ by
      rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp only [rev, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h1 : d - m' 1 = 0
      · have hm'1 : m' 1 = d := by have := MvPolynomial.le_degreeOf_of_mem_support 1 hm'; omega
        rw [h1, pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h0 : m 0 = m' 0
        · have heq : m' = m := by
            ext i; fin_cases i
            · exact h0.symm
            · exact hm'1.trans hm1.symm
          rw [ite_eq_left h0, ite_eq_left heq, mul_one, heq]
        · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 (by rw [h])), mul_zero]
      · rw [zero_pow h1, mul_zero, mul_zero, Polynomial.coeff_zero,
          ite_eq_right (fun h ↦ h1 (by rw [h, hm1, Nat.sub_self]))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single m (fun _ _ h ↦ ite_eq_right h)
      (fun h ↦ False.elim (h hm)), ite_eq_left rfl] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  refine (hZq_inf.sdiff (finite_roots_poly hL_ne)).mono fun z hz ↦ ?_
  have hzq : MvPolynomial.eval ![z, (Gamma z)⁻¹] q = 0 := hz.1
  have hne_neg : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n hn ↦ hz.2 (by
    change L.eval z = 0; rw [hL_eval]
    have hG0 : (Gamma z)⁻¹ = 0 := by rw [hn, Gamma_neg_nat_eq_zero, inv_zero]
    simpa [hG0] using hzq)
  refine ⟨hne_neg, ?_⟩
  have hGne := Gamma_ne_zero hne_neg
  have h0 := hq_eval z (Gamma z) hGne; rw [hzq] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero d (inv_ne_zero hGne))

/-- **Infinite algebraic zeros of `Complex.Gamma` (irreducible form).** For every irreducible
polynomial `p ∈ ℂ[X, Y]` depending on `Y` (`p.degreeOf 1 ≠ 0`) that is not a scalar multiple of
`Y`, the equation `p(z, Γ(z)) = 0` has infinitely many solutions `z ∈ ℂ \ (-ℕ)`. -/
theorem infinite_zeros_Gamma_of_irreducible {p : MvPolynomial (Fin 2) ℂ}
    (hp_irred : Irreducible p) (hp_deg : p.degreeOf 1 ≠ 0)
    (hp_ne : ¬ ∃ c : ℂ, p = MvPolynomial.C c * MvPolynomial.X 1) :
    {z : ℂ | (∀ n : ℕ, z ≠ -(n : ℂ)) ∧ MvPolynomial.eval ![z, Gamma z] p = 0}.Infinite := by
  refine infinite_zeros_Gamma_of_not_dvd_Y hp_deg fun ⟨r, hr⟩ ↦ hp_ne ?_
  have hX1_not_unit : ¬ IsUnit (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced]; simp
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
    ((hp_irred.isUnit_or_isUnit hr).resolve_left hX1_not_unit)
  exact ⟨c, by rw [hr, hc, mul_comm]⟩

/-- Sharpness witness for `infinite_zeros_Gamma_of_irreducible`: for `p = Y`, there are no
points `z ∉ -ℕ` with `Γ(z) = 0`. -/
theorem empty_zeros_Gamma_X_one :
    {z : ℂ | (∀ n : ℕ, z ≠ -(n : ℂ)) ∧
      MvPolynomial.eval ![z, Gamma z] (MvPolynomial.X 1) = 0} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, Matrix.cons_val_one,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h ↦ Gamma_ne_zero h


end Papers.arxiv_2310_01658
