module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Birational
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.UniversalReduction
public import Papers.arxiv_2312_16431.UniversalSymmetries
public import Papers.arxiv_2312_16431.WeylGeneratorsA2NA1
public import Papers.arxiv_2312_16431.WeylRelationsA2NA1
public import Papers.arxiv_2312_16431.WeylReviewA2NA1
public import Papers.arxiv_2312_16431.WeylStructureA2NA1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2312_16431.StaircaseCoupling
import Papers.arxiv_2312_16431.StaircaseReduction
import Papers.arxiv_2312_16431.UniversalWindow
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Extended Symmetry $\{\mu_0, \mu_1\}$ of Type $A_1^{(1)}$ and Commutation Relations

Formalizes Section 3.2 (Lemmas 3.1 and 3.2) of Nobutaka Nakazono, *"A higher-order generalization
of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`, under standard Lean axioms:
1. Lemma 3.1 (`\eqref{eqn:relations_si_w1_pi_mu}`) and sharp erratum repair for $s_1(g_2)$.
2. Lemma 3.2 (`\eqref{eqn:def_mu0mu1}`, `\eqref{eqn:fundamental_mu}`) for $\mu_0, \mu_1$.
3. Dihedral / affine $A_1^{(1)}$ Coxeter structure of $\langle \mu_0, \mu_1 \rangle$ and
   orthogonality / disjointness with `weylGroupA2NA1`, plus normalization by `subgroupR`.

## Main declarations

- `s1_g2_ne_g2_counterexample`, `s1_g2l2_eq_mu_s1_f2l2`, `s1Equiv_mul_muEquiv`,
  `w1Equiv_mul_muEquiv`, `piEquiv_sq_mul_muEquiv`, `muEquiv_mul_piEquiv_pow_varC`,
  `not_isOfFinOrder_muEquiv_mul_piEquiv`: Lemma 3.1 and proof erratum repair.
- `mu0Equiv`, `mu1Equiv`, `muMod`, `mu0Equiv_mul_mu1Equiv_pow_varC`,
  `not_isOfFinOrder_mu0_mul_mu1`, `rEquiv_mul_mu0Equiv`, `rEquiv_mul_mu1Equiv`,
  `mu1Equiv_mul_w0Equiv`, `mu1Equiv_mul_w1Equiv`, `mu0Equiv_mul_w0Equiv`, `mu0Equiv_mul_w1Equiv`,
  `mu1Equiv_mul_sMod`, `mu0Equiv_mul_sMod`: `\eqref{eqn:def_mu0mu1}` and Lemma 3.2.
- `subgroupMu`, `dihedralMulEquivMu`, `coxeterSystemMu`, `commute_weylGroupA2NA1_subgroupMu`,
  `weylGroupA2NA1_disjoint_subgroupMu`, `subgroupR_le_normalizer_subgroupMu`.

## Source correspondence

- Section 3.2 (`\eqref{eqn:relations_si_w1_pi_mu}`, `\eqref{eqn:def_mu0mu1}`,
  `\eqref{eqn:fundamental_mu}`): all declarations in this module.

## Formalization Notes

- Case 1 (repairable proof discrepancy): Section 3.2 claims $s_1(g_{2l_2+2}) = g_{2l_2+2}$ for
  $l_2 = 0, \dots, N - 1$ in the proof of `\eqref{eqn:relations_si_w1_pi_mu}`. At $l_2 = 0$,
  $s_1(g_2) = g_2 (\varepsilon^2 a_1^{2N+1} - c^2 g_1) / (\varepsilon^2 - a_1^{2N+1} c^2 g_1) \ne
  g_2$ (`s1_g2_ne_g2_counterexample`), while $s_1(g_2) = \mu(s_1(f_2))$ holds
  (`s1_g2l2_eq_mu_s1_f2l2`) and yields $s_1 \mu = \mu s_1$ (`s1Equiv_mul_muEquiv`).
-/

public section

namespace Papers.arxiv_2312_16431

section Lemma31AndRepair

variable {K : Type*} [Field K] {N : ℕ}

private theorem varA_eq (i : Fin (2 * N)) : varA K N i = RatFunc.mvX K (SymVar.a i) := rfl
private theorem varB_eq : varB K N = RatFunc.mvX K SymVar.b := rfl
private theorem varC_eq : varC K N = RatFunc.mvX K SymVar.c := rfl
private theorem varT_eq : varT K N = RatFunc.mvX K SymVar.t := rfl
private theorem varF_eq (i : Fin (2 * N)) : varF K N i = RatFunc.mvX K (SymVar.f i) := rfl
private theorem varQ_eq : varQ K N = varT K N ^ (2 * (N : ℤ) - 1) := rfl
private theorem varEps_eq : varEps K N = varT K N ^ (-(2 * (N : ℤ) + 1)) := rfl
private theorem varA0_eq : varA0 K N = varQ K N / ∏ i : Fin (2 * N), varA K N i := rfl
private theorem varLambda_eq (l : ℤ) : varLambda K N l = gammaSeq (varC K N) l := rfl

private theorem mvX_pow_ne_one (v : SymVar N) {d : ℕ} (hd : d ≠ 0) :
    RatFunc.mvX K v ^ d ≠ 1 := fun h ↦ by
  rw [RatFunc.mvX_def, ← map_pow,
    ← map_one (algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N))] at h
  have hev := congrArg (MvPolynomial.eval (fun _ : SymVar N ↦ (0 : K)))
    (IsFractionRing.injective (MvPolynomial (SymVar N) K) (RatFuncN K N) h)
  simp [hd] at hev

private theorem varT_pow_ne_one {d : ℕ} (hd : d ≠ 0) : varT K N ^ d ≠ 1 :=
  mvX_pow_ne_one SymVar.t hd

private theorem univV_win_ne_zero (hN : 1 ≤ N) {m : ℤ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ 2 * (N : ℤ) + 1) : univV (K := K) hN m ≠ 0 := by
  have hg : ∀ i : Fin (2 * N), univV (K := K) hN i.1 / univV hN (i.1 + 2) ≠ 0 := fun i ↦ by
    have h1 := ((gfRegular_def _ _ _ _).mp (univGFRegular_ratG (K := K) hN)).1 i
    rwa [← seqRatio_univV hN i, seqRatio_apply, add_sub_cancel_right, add_assoc] at h1
  rcases lt_or_ge m (2 * (N : ℤ)) with hm | hm
  · simpa [Int.toNat_of_nonneg hm0] using (div_ne_zero_iff.mp (hg ⟨m.toNat, by omega⟩)).1
  · have h := (div_ne_zero_iff.mp (hg ⟨(m - 2).toNat, by omega⟩)).2
    rwa [show ((m - 2).toNat : ℤ) + 2 = m by omega] at h

private theorem univ_eqns_g_f (hN : 1 ≤ N) :
    EqnsGF N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varEps K N) (varF K N) (ratG hN) ∧
      GFDenomNonzero N (varC K N) (varQ K N) (varEps K N) (varF K N) (ratG hN) := by
  have hf : (fun j : Fin (2 * N) ↦ seqRatio (univU (K := K) hN) (j.1 + 1)) = varF K N :=
    funext fun j ↦ (seqRatio_univU hN _).trans (ratF_natCast hN j)
  have hg : (fun j : Fin (2 * N) ↦ seqRatio (univV (K := K) hN) (j.1 + 1)) = ratG hN :=
    funext (seqRatio_univV hN)
  have hwin := eqnsGF_of_finiteWindow hN (univParams_nonzero (K := K) (N := N))
    (univParams_gamma_ne_delta hN) (fun m _ _ ↦ univU_ne_zero hN m)
    (fun m hm0 hm1 ↦ univV_win_ne_zero hN hm0 hm1) (fun l hl0 hlN ↦ univUV_ode1DCe hN hl0 hlN)
    (fun l hl0 hlN ↦ univUV_ode1DCo hN hl0 hlN) (univUV_ode1DBo_zero hN)
    (by rw [univParams_a, univParams_c, hf]; exact univGFRegular_varF)
  rwa [univParams_a, univParams_b, univParams_c, univParams_q, univParams_γ, univParams_δ,
    mul_div_cancel₀ _ varC_ne_zero, hf, hg] at hwin

private theorem varAFin_mk_succ (n : ℕ) (hn : n + 1 < 2 * N + 1) :
    varAFin K N ⟨n + 1, hn⟩ = varA K N ⟨n, by omega⟩ := varAFin_succ ⟨n, by omega⟩

private theorem s1_varF_zero (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (varF K N ⟨0, by omega⟩) = varF K N ⟨0, by omega⟩ := by
  rw [sEquiv_varF]; simp [show ¬ (0 : ℕ) + 1 = 0 by omega]

private theorem s1_varF_one (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (varF K N ⟨1, by omega⟩) =
      varF K N ⟨1, by omega⟩ *
        (varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 - varF K N ⟨0, by omega⟩) /
        (varC K N ^ 2 - varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varF K N ⟨0, by omega⟩) := by
  have hlam0 : varLambda K N 0 = varC K N := by rw [varLambda_eq]; exact gammaSeq_even Even.zero
  rw [sEquiv_varF]; simp [show ¬ (1 : ℕ) + 1 = 0 by omega, hlam0]

private theorem s1_varF_ge_two (hN : 1 ≤ N) {j : Fin (2 * N)} (hj : 2 ≤ j.1) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (varF K N j) = varF K N j := by
  rw [sEquiv_varF]; simp [show ¬ (0 : ℕ) + 1 = j.1 by omega]

private theorem s1_varA_zero (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (varA K N ⟨0, by omega⟩) = (varA K N ⟨0, by omega⟩)⁻¹ := by
  rw [sEquiv_varA]; simp

private theorem s1_varA_one (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (varA K N ⟨1, by omega⟩) =
      varA K N ⟨0, by omega⟩ * varA K N ⟨1, by omega⟩ := by rw [sEquiv_varA]; simp [Fin.ext_iff]

private theorem s1_varA_ge_two (hN : 1 ≤ N) {j : Fin (2 * N)} (hj : 2 ≤ j.1) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (varA K N j) = varA K N j := by
  rw [sEquiv_varA]; simp [Fin.ext_iff, show j.1 ≠ 0 by omega, show ¬ (0 : ℕ) + 1 = j.1 by omega]

private theorem s1_varAFin_zero (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (varAFin K N 0) =
      varA K N ⟨0, by omega⟩ * varAFin K N 0 := by rw [varAFin_zero, sEquiv_varA0]; simp

private theorem s1_varAFin_ge_three (hN : 1 ≤ N) {n : ℕ} (hn : 3 ≤ n) (hlt : n < 2 * N + 1) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (varAFin K N ⟨n, hlt⟩) = varAFin K N ⟨n, hlt⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [varAFin_mk_succ]; exact s1_varA_ge_two hN (by dsimp; omega)

private theorem sFactor1_zero_ne (hN : 1 ≤ N) :
    varC K N ^ 2 - varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varF K N ⟨0, by omega⟩ ≠ 0 := by
  simpa [varLambda_eq] using sFactor1_ne_zero (K := K) (N := N) ⟨0, by omega⟩

private theorem sFactor2_zero_ne (hN : 1 ≤ N) :
    varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 - varF K N ⟨0, by omega⟩ ≠ 0 := by
  simpa [varLambda_eq] using sFactor2_ne_zero (K := K) (N := N) ⟨0, by omega⟩

private theorem prod_fin_split_first {M : ℕ} (hM : 1 ≤ M) (g : Fin M → RatFuncN K N) :
    (∏ i : Fin M, g i) = g ⟨0, hM⟩ * ∏ r : Fin (M - 1), g ⟨r.1 + 1, by omega⟩ := by
  rw [← Equiv.prod_comp (finCongr (by omega : (M - 1) + 1 = M)), Fin.prod_univ_succ]; rfl

private theorem s1_prod_a_weight (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩
        (∏ i : Fin (2 * N), varAFin K N i.castSucc ^ (2 * N - i.1)) =
      ∏ i : Fin (2 * N), varAFin K N i.castSucc ^ (2 * N - i.1) := by
  have hA0 : varA K N ⟨0, by omega⟩ ≠ 0 := varA_ne_zero _
  rw [prod_fin_split_first (by omega : 1 ≤ 2 * N) _, Finset.prod_congr rfl fun r _ ↦ by
      rw [show (⟨r.1 + 1, by omega⟩ : Fin (2 * N)).castSucc = ⟨r.1 + 1, by omega⟩ from rfl,
        varAFin_mk_succ, show 2 * N - (r.1 + 1) = 2 * N - 1 - r.1 by omega],
    show (⟨0, _⟩ : Fin (2 * N)).castSucc = 0 from rfl, varAFin_zero, Nat.sub_zero, map_mul,
    map_pow, sEquiv_varA0, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h,
    prod_fin_split_first (by omega : 1 ≤ 2 * N - 1) _, Nat.sub_zero, map_mul, map_pow,
    s1_varA_zero hN, inv_pow, mul_pow]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp only [Nat.reduceMul, Nat.reduceSub, Fin.prod_univ_zero, mul_one, map_one]
    field_simp [hA0]
  · rw [prod_fin_split_first (by omega : 1 ≤ 2 * N - 1 - 1) _]; dsimp only
    rw [show (⟨0 + 1, by omega⟩ : Fin (2 * N)) = ⟨1, by omega⟩ from rfl]
    simp only [Nat.zero_add]
    rw [map_mul, map_pow, s1_varA_one hN, mul_pow, map_prod, Finset.prod_congr rfl fun y _ ↦
      by rw [map_pow, s1_varA_ge_two hN (by dsimp; omega)]]
    field_simp [hA0]
    have hp : varA K N ⟨0, by omega⟩ ^ (2 * N) * varA K N ⟨0, by omega⟩ ^ (2 * N - 1 - 1) =
        varA K N ⟨0, by omega⟩ ^ (2 * N - 1) * varA K N ⟨0, by omega⟩ ^ (2 * N - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination (∏ y : Fin (2 * N - 1 - 1 - 1),
      varA K N ⟨y.1 + 1 + 1, by omega⟩ ^ (2 * N - 1 - (y.1 + 1 + 1))) * hp

private theorem s1_g1RhsSum (hN : 1 ≤ N) :
    let s1 := sEquiv (K := K) hN ⟨0, by omega⟩
    let fac := varA K N ⟨0, by omega⟩ ^ (2 * N + 1) *
      (varC K N ^ 2 - varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varF K N ⟨0, by omega⟩) /
      (varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 - varF K N ⟨0, by omega⟩)
    s1 (g1RhsSum N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varF K N)) =
      fac * g1RhsSum N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varF K N) := by
  intro s1 fac
  have hA0p : varA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
  have hD1 := sFactor1_zero_ne (K := K) hN; have hD2 := sFactor2_zero_ne (K := K) hN
  have hf_even : ∀ (m : ℕ) (_hm : m ≤ N), s1 (∏ i : Fin m, varF K N ⟨2 * i.1, by omega⟩) =
      ∏ i : Fin m, varF K N ⟨2 * i.1, by omega⟩ := fun m _ ↦ by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne i.1 0 with h0 | h0
    · rw [show (⟨2 * i.1, by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ from Fin.ext (by simp [h0])]
      exact s1_varF_zero hN
    · exact s1_varF_ge_two hN (by dsimp; omega)
  have hf_odd : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (_hm : m ≤ N),
      s1 (∏ i : Fin m, varF K N ⟨2 * i.1 + 1, by omega⟩) =
      ((varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 - varF K N ⟨0, by omega⟩) /
        (varC K N ^ 2 - varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varF K N ⟨0, by omega⟩)) *
        ∏ i : Fin m, varF K N ⟨2 * i.1 + 1, by omega⟩ := fun m hm1 _ ↦ by
    rw [prod_fin_split_first hm1 _, map_mul, map_prod,
      Finset.prod_congr rfl fun x _ ↦ s1_varF_ge_two hN (by dsimp; omega),
      show (⟨2 * (⟨0, hm1⟩ : Fin m).1 + 1, by omega⟩ : Fin (2 * N)) = ⟨1, by omega⟩ from rfl,
      s1_varF_one hN]; ring
  have ha_prod : ∀ k : Fin (N - 1),
      s1 (∏ i : Fin (2 * (k.1 + 1)), varAFin K N ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) =
        (varA K N ⟨0, by omega⟩ ^ (2 * N + 1))⁻¹ *
          ∏ i : Fin (2 * (k.1 + 1)), varAFin K N ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) := fun k ↦ by
    rw [prod_fin_split_first (by omega : 1 ≤ 2 * (k.1 + 1)) _,
      prod_fin_split_first (by omega : 1 ≤ 2 * (k.1 + 1) - 1) _]
    simp only [zero_add, varAFin_mk_succ, map_mul, map_pow, map_prod]
    rw [Finset.prod_congr rfl fun x _ ↦ by rw [s1_varA_ge_two hN (by dsimp; omega)],
      s1_varA_zero hN, s1_varA_one hN, mul_pow, inv_pow]; field_simp
  rw [g1RhsSum_def, map_add, map_sum, mul_add fac, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
  · rw [map_mul, map_div₀, map_mul, map_mul, map_pow, map_sub, map_one, map_div₀, map_mul,
      map_pow, map_pow, s1_varF_ge_two hN (by dsimp; omega), varAFin_mk_succ (2 * (k.1 + 1)),
      s1_varA_ge_two hN (by dsimp; omega)]
    change (_ / (s1 (∏ i : Fin (2 * (k.1 + 1)), varAFin K N ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) *
        s1 (varC K N) ^ (4 * (k.1 + 1)) * _)) * _ = _
    rw [hf_even (k.1 + 1) (by omega), hf_odd (k.1 + 1) (by omega) (by omega), ha_prod k]
    simp only [s1, sEquiv_varC]; dsimp only [fac]; field_simp [Finset.prod_ne_zero_iff]
  · rw [map_mul, map_div₀, map_pow, s1_varAFin_zero, mul_pow, map_mul, map_mul, map_pow, map_pow,
      map_add, map_div₀, map_mul, map_mul, map_pow, s1_prod_a_weight hN, hf_even N le_rfl,
      hf_odd N hN le_rfl]
    simp only [s1, sEquiv_varQ, sEquiv_varC, sEquiv_varB]; dsimp only [fac]
    field_simp [Finset.prod_ne_zero_iff]

/-- Action of $s_1$ on $g_1$: $s_1(g_1) = g_1$. -/
theorem s1Equiv_ratG_zero (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨0, by omega⟩) = ratG hN ⟨0, by omega⟩ := by
  set s1 := sEquiv (K := K) hN ⟨0, by omega⟩; have h0 : 0 < 2 * N := by omega
  have hGF := univ_eqns_g_f (K := K) hN
  have h1 := (g1FEq_def N _ _ _ _ _ _ _).mp ((eqnsGF_def N _ _ _ _ _ _ _).mp hGF.1).1 h0
  rw [varAFin_mk_succ 0] at h1
  set L₁ := 1 - varF K N ⟨0, h0⟩ / (varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2)
  set S := g1RhsSum N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varF K N)
  set α₁ := varEps K N ^ (2 * (N : ℤ) - 3) * varC K N ^ (6 - 4 * (N : ℤ))
  set β₁ := varQ K N ^ (2 * N + 1) * varEps K N ^ (2 * (N : ℤ) - 3) * varC K N ^ 4
  set fac := varA K N ⟨0, by omega⟩ ^ (2 * N + 1) *
    (varC K N ^ 2 - varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varF K N ⟨0, by omega⟩) /
    (varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 - varF K N ⟨0, by omega⟩)
  change L₁ * ((varF K N ⟨0, h0⟩ - α₁ * ratG hN ⟨0, h0⟩) /
    (varF K N ⟨0, h0⟩ - β₁ * ratG hN ⟨0, h0⟩)) + S = 0 at h1
  have hA0p : varA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
  have hc2 : varC K N ^ 2 ≠ 0 := pow_ne_zero 2 varC_ne_zero
  have hD1 := sFactor1_zero_ne (K := K) hN; have hD2 := sFactor2_zero_ne (K := K) hN
  have hL₁_ne : L₁ ≠ 0 := by
    dsimp only [L₁]; rw [one_sub_div (mul_ne_zero hA0p hc2)]
    exact div_ne_zero hD2 (mul_ne_zero hA0p hc2)
  have hsL : s1 L₁ = fac * L₁ := by
    dsimp only [L₁, fac]; rw [map_sub, map_one, map_div₀, map_mul, map_pow, map_pow,
      s1_varF_zero, s1_varA_zero]; simp only [s1, sEquiv_varC, inv_pow]; field_simp
  have hsf0 := s1_varF_zero (K := K) hN
  have hαβ : s1 α₁ = α₁ ∧ s1 β₁ = β₁ := by simp [α₁, β₁, s1]
  have hs_eq : s1 L₁ * ((varF K N ⟨0, h0⟩ - α₁ * s1 (ratG hN ⟨0, h0⟩)) /
      (varF K N ⟨0, h0⟩ - β₁ * s1 (ratG hN ⟨0, h0⟩))) + s1 S = 0 := by
    have hs1 := congrArg s1 h1
    rwa [map_add, map_mul s1 L₁, map_div₀, map_sub s1 _ (α₁ * _), map_sub s1 _ (β₁ * _),
      map_mul s1 α₁, map_mul s1 β₁, map_zero, hsf0, hαβ.1, hαβ.2] at hs1
  rw [hsL, s1_g1RhsSum hN] at hs_eq
  have hdiv : L₁ * ((varF K N ⟨0, h0⟩ - α₁ * s1 (ratG hN ⟨0, h0⟩)) /
      (varF K N ⟨0, h0⟩ - β₁ * s1 (ratG hN ⟨0, h0⟩))) + S = 0 :=
    mul_left_cancel₀ (div_ne_zero (mul_ne_zero hA0p hD1) hD2)
      (by rw [mul_zero, mul_add, ← mul_assoc]; exact hs_eq)
  have hden1 := ((gfDenomNonzero_def _ _ _ _ _ _).mp hGF.2).1 h0
  have hden2 : varF K N ⟨0, h0⟩ - β₁ * s1 (ratG hN ⟨0, h0⟩) ≠ 0 := by
    have hm := (map_ne_zero s1).mpr hden1; rwa [map_sub, map_mul, hsf0, hαβ.2] at hm
  have heq : (varF K N ⟨0, h0⟩ - α₁ * s1 (ratG hN ⟨0, h0⟩)) /
        (varF K N ⟨0, h0⟩ - β₁ * s1 (ratG hN ⟨0, h0⟩)) =
      (varF K N ⟨0, h0⟩ - α₁ * ratG hN ⟨0, h0⟩) / (varF K N ⟨0, h0⟩ - β₁ * ratG hN ⟨0, h0⟩) :=
    mul_left_cancel₀ hL₁_ne (by linear_combination hdiv - h1)
  rw [div_eq_div_iff hden2 hden1] at heq
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (show varF K N ⟨0, h0⟩ * (α₁ - β₁) *
      (ratG hN ⟨0, h0⟩ - s1 (ratG hN ⟨0, h0⟩)) = 0 by linear_combination heq)).resolve_left
    (mul_ne_zero (varF_ne_zero _) (sub_ne_zero.mpr (univ_hαβ hN).1)))).symm

private theorem s1Equiv_ratG_even (hN : 1 ≤ N) (k : ℕ) (hk : k < N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨2 * k, by omega⟩) = ratG hN ⟨2 * k, by omega⟩ := by
  induction k with
  | zero => exact s1Equiv_ratG_zero hN
  | succ k ih =>
    set s1 := sEquiv (K := K) hN ⟨0, by omega⟩; have hGF := univ_eqns_g_f (K := K) hN
    have hReg := (gfRegular_def _ _ _ _).mp (univGFRegular_varF (K := K) (N := N))
    have hDen := (gfDenomNonzero_def _ _ _ _ _ _).mp hGF.2
    have hod := (gOddFEq_def N _ _ _ _ _ ⟨k, by omega⟩).mp
      (((eqnsGF_def N _ _ _ _ _ _ _).mp hGF.1).2.1 ⟨k, by omega⟩)
    dsimp only at hod; have hs1 := congrArg s1 hod; have hg_prev := ih (by omega)
    have hdp_ne : varEps K N ^ 2 * varF K N ⟨2 * k, by omega⟩ -
        varC K N ^ 4 * ratG hN ⟨2 * k, by omega⟩ ≠ 0 := by
      rcases eq_or_ne k 0 with rfl | hkpos
      · intro h00; apply hDen.1 (by omega : 0 < 2 * N)
        have hqp := (univParams K N).q_pow_eq_eps_zpow
        rw [univParams_q, univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero] at hqp
        have he2 : varEps K N ^ 2 ≠ 0 := pow_ne_zero 2 varEps_ne_zero
        rw [hqp, ← zpow_add₀ varEps_ne_zero,
          show (1 - 2 * (N : ℤ)) + (2 * (N : ℤ) - 3) = -2 by ring, zpow_neg, zpow_ofNat]
        field_simp; linear_combination h00
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        simpa [Nat.mul_add] using hDen.2 ⟨m, by omega⟩
    have hdn_ne := hDen.2 ⟨k, by omega⟩
    have hs_dn_ne : varEps K N ^ 2 * varF K N ⟨2 * k + 2, by omega⟩ -
        varC K N ^ 4 * s1 (ratG hN ⟨2 * k + 2, by omega⟩) ≠ 0 := by
      simpa [s1, s1_varF_ge_two hN (j := ⟨2 * k + 2, by omega⟩) (by dsimp; omega)] using
        (map_ne_zero s1).mpr hdn_ne
    have hf2_ne : varF K N ⟨2 * k + 1, by omega⟩ ≠ 0 := varF_ne_zero _
    have hA3_ne := (hReg.2 ⟨k + 1, hk⟩).1
    have hfrac : s1 (ratG hN ⟨2 * k + 2, by omega⟩) /
          (varEps K N ^ 2 * varF K N ⟨2 * k + 2, by omega⟩ -
            varC K N ^ 4 * s1 (ratG hN ⟨2 * k + 2, by omega⟩)) =
        ratG hN ⟨2 * k + 2, by omega⟩ /
          (varEps K N ^ 2 * varF K N ⟨2 * k + 2, by omega⟩ -
            varC K N ^ 4 * ratG hN ⟨2 * k + 2, by omega⟩) := by
      rw [div_eq_div_iff hs_dn_ne hdn_ne]; apply mul_left_cancel₀ (mul_ne_zero hdp_ne hA3_ne)
      rcases eq_or_ne k 0 with rfl | hkpos
      · have hA1p : varA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
        have hD1 := sFactor1_zero_ne (K := K) hN; have hD2 := sFactor2_zero_ne (K := K) hN
        have hsf2 := s1_varF_ge_two (K := K) hN (j := ⟨2, by omega⟩) (by dsimp; omega)
        have hsa2 := s1_varA_ge_two (K := K) hN (j := ⟨2, by omega⟩) (by dsimp; omega)
        simp only [Nat.mul_zero, Nat.zero_add, varAFin_mk_succ] at hod hs1 hdp_ne hdn_ne
        simp only [Nat.mul_zero, Nat.zero_add] at hs_dn_ne hf2_ne hg_prev
        simp only [Nat.mul_zero, Nat.zero_add, varAFin_mk_succ] at hA3_ne ⊢
        simp only [s1, map_div₀, map_mul, map_sub, map_pow, sEquiv_varEps, sEquiv_varC,
          s1_varF_zero, s1_varF_one, hsf2, s1_varA_zero, s1_varA_one, hsa2, hg_prev,
          inv_pow, mul_pow] at hs1
        rw [div_eq_iff (mul_ne_zero (mul_ne_zero hf2_ne hdn_ne) hD2)] at hod
        have hD1' : (varA K N ⟨0, by omega⟩ ^ (2 * N + 1))⁻¹ * varC K N ^ 2 -
            varF K N ⟨0, by omega⟩ ≠ 0 := fun h0 ↦
          hD1 (by rw [← mul_zero (varA K N ⟨0, by omega⟩ ^ (2 * N + 1)), ← h0]; field_simp)
        have hD1c : varC K N ^ 2 -
            varF K N ⟨0, by omega⟩ * varA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := by
          rw [mul_comm]; exact hD1
        rw [div_eq_iff (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hf2_ne hD2) hD1)
          hs_dn_ne) hD1')] at hs1
        dsimp only [s1] at hs1; field_simp at hs1
        linear_combination hs1 * (varEps K N ^ 2 * varF K N ⟨2, by omega⟩ -
            varC K N ^ 4 * ratG hN ⟨2, by omega⟩) - hod * (varEps K N ^ 2 *
              varF K N ⟨2, by omega⟩ - varC K N ^ 4 * s1 (ratG hN ⟨2, by omega⟩))
      · have hA1_ne := (hReg.2 ⟨k, by omega⟩).1
        simp only [s1, map_div₀, map_mul, map_sub, map_pow, sEquiv_varEps, sEquiv_varC, hg_prev,
          s1_varF_ge_two hN (j := ⟨2 * k, by omega⟩) (by dsimp; omega),
          s1_varF_ge_two hN (j := ⟨2 * k + 1, by omega⟩) (by dsimp; omega),
          s1_varF_ge_two hN (j := ⟨2 * k + 2, by omega⟩) (by dsimp; omega),
          s1_varAFin_ge_three hN (n := 2 * k + 1) (by omega) (by omega),
          s1_varAFin_ge_three hN (n := 2 * k + 2) (by omega) (by omega),
          s1_varAFin_ge_three hN (n := 2 * k + 3) (by omega) (by omega)] at hs1
        rw [div_eq_iff (mul_ne_zero (mul_ne_zero hf2_ne hs_dn_ne) hA1_ne)] at hs1
        rw [div_eq_iff (mul_ne_zero (mul_ne_zero hf2_ne hdn_ne) hA1_ne)] at hod
        linear_combination hs1 * (varEps K N ^ 2 * varF K N ⟨2 * k + 2, by omega⟩ -
            varC K N ^ 4 * ratG hN ⟨2 * k + 2, by omega⟩) - hod * (varEps K N ^ 2 *
              varF K N ⟨2 * k + 2, by omega⟩ - varC K N ^ 4 * s1 (ratG hN ⟨2 * k + 2, by omega⟩))
    rw [div_eq_div_iff hs_dn_ne hdn_ne] at hfrac
    rw [show (⟨2 * (k + 1), by omega⟩ : Fin (2 * N)) = ⟨2 * k + 2, by omega⟩ from
      Fin.ext (by dsimp; omega)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show varEps K N ^ 2 * varF K N ⟨2 * k + 2, by omega⟩ *
      (s1 (ratG hN ⟨2 * k + 2, by omega⟩) - ratG hN ⟨2 * k + 2, by omega⟩) = 0 by
      linear_combination hfrac)).resolve_left
      (mul_ne_zero (pow_ne_zero 2 varEps_ne_zero) (varF_ne_zero _)))

/-- Action of $s_1$ on $g_{2l_1+3}$ ($0 \le l_1 < N - 1$): $s_1(g_{2l_1+3}) = g_{2l_1+3}$. -/
theorem s1Equiv_ratG_even_ge_two (hN : 1 ≤ N) (l₁ : Fin (N - 1)) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨2 * l₁.1 + 2, by omega⟩) =
      ratG hN ⟨2 * l₁.1 + 2, by omega⟩ := by
  simpa [show 2 * l₁.1 + 2 = 2 * (l₁.1 + 1) by ring] using
    s1Equiv_ratG_even (K := K) hN (l₁.1 + 1) (by omega)

private theorem gReg1_zero_ne (hN : 1 ≤ N) :
    varEps K N ^ 2 * varA K N ⟨0, by omega⟩ ^ (2 * N + 1) -
      varC K N ^ 2 * ratG hN ⟨0, by omega⟩ ≠ 0 := by
  have h := (((gfRegular_def _ _ _ _).mp (univGFRegular_ratG (K := K) hN)).2 ⟨0, hN⟩).1
  dsimp only at h; simp only [Nat.mul_zero, zero_add, varAFin_mk_succ] at h
  have hc2 : varC K N ^ 2 ≠ 0 := pow_ne_zero 2 varC_ne_zero
  intro h0; apply h; rw [div_pow]; field_simp; linear_combination h0

private theorem s_gReg1_zero_ne (hN : 1 ≤ N) :
    varEps K N ^ 2 -
      varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 * ratG hN ⟨0, by omega⟩ ≠ 0 := by
  have hm := (map_ne_zero (sEquiv (K := K) hN ⟨0, by omega⟩)).mpr (gReg1_zero_ne hN)
  have hA0p : varA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
  simp only [map_sub, map_mul, map_pow, sEquiv_varEps, s1_varA_zero, inv_pow, sEquiv_varC,
    s1Equiv_ratG_zero hN] at hm
  intro h0; apply hm; field_simp; linear_combination h0

/-- Sharp repaired action of $s_1$ on $g_2$:
$s_1(g_2) = g_2 (\varepsilon^2 a_1^{2N+1} - c^2 g_1) / (\varepsilon^2 - a_1^{2N+1} c^2 g_1)$. -/
theorem s1Equiv_ratG_one (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨1, by omega⟩) =
      ratG hN ⟨1, by omega⟩ *
        (varEps K N ^ 2 * varA K N ⟨0, by omega⟩ ^ (2 * N + 1) -
          varC K N ^ 2 * ratG hN ⟨0, by omega⟩) /
        (varEps K N ^ 2 -
          varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 * ratG hN ⟨0, by omega⟩) := by
  set s1 := sEquiv (K := K) hN ⟨0, by omega⟩; have hGF := univ_eqns_g_f (K := K) hN
  have hev := (gEvenFEq_def N _ _ _ _ _ ⟨0, hN⟩).mp
    (((eqnsGF_def N _ _ _ _ _ _ _).mp hGF.1).2.2 ⟨0, hN⟩)
  dsimp only at hev; simp only [Nat.mul_zero, zero_add, varAFin_mk_succ] at hev
  have hs1 := congrArg s1 hev
  have hReg := (gfRegular_def _ _ _ _).mp (univGFRegular_varF (K := K) (N := N))
  have hDen1 := mul_ne_zero (hReg.2 ⟨0, hN⟩).2 (hReg.2 ⟨0, hN⟩).1
  simp only [Nat.mul_zero, zero_add, varAFin_mk_succ] at hDen1
  have hev' := (div_eq_iff hDen1).mp hev; rw [map_div₀] at hs1
  have hs1' := ((div_eq_iff ((map_ne_zero s1).mpr hDen1)).mp hs1).trans (map_mul _ _ _).symm
  simp only [s1, map_mul, map_sub, map_one, map_pow, sEquiv_varC, sEquiv_varEps, s1_varA_zero,
    s1_varA_one, s1_varF_zero, s1_varF_one, s1Equiv_ratG_zero hN, inv_pow, mul_pow] at hs1'
  have hA0p : varA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
  have hA1p : varA K N ⟨1, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
  have hc : varC K N ≠ 0 := varC_ne_zero; have he : varEps K N ≠ 0 := varEps_ne_zero
  have hD1 := sFactor1_zero_ne (K := K) hN; rw [eq_div_iff (s_gReg1_zero_ne hN)]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he) hA0p) hA1p)
  field_simp at hs1'; linear_combination varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * hev' - hs1'

private theorem s1Equiv_ratG_odd_aux (hN : 1 ≤ N) {k : ℕ} (_hk0 : 0 < k) (hk : k < N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨2 * k + 1, by omega⟩) =
      ratG hN ⟨2 * k + 1, by omega⟩ := by
  set s1 := sEquiv (K := K) hN ⟨0, by omega⟩; have hGF := univ_eqns_g_f (K := K) hN
  have hev := (gEvenFEq_def N _ _ _ _ _ ⟨k, hk⟩).mp
    (((eqnsGF_def N _ _ _ _ _ _ _).mp hGF.1).2.2 ⟨k, hk⟩)
  dsimp only at hev; have hs1 := congrArg s1 hev
  have hReg := (gfRegular_def _ _ _ _).mp (univGFRegular_varF (K := K) (N := N))
  have hRegG := (gfRegular_def _ _ _ _).mp (univGFRegular_ratG (K := K) hN)
  have hDe_ne := mul_ne_zero (hReg.2 ⟨k, hk⟩).2 (hReg.2 ⟨k, hk⟩).1
  have hM_ne : varEps K N ^ 2 * varAFin K N ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) -
      varC K N ^ 2 * ratG hN ⟨2 * k, by omega⟩ ≠ 0 := by
    have h := (hRegG.2 ⟨k, hk⟩).1; have hc2 : varC K N ^ 2 ≠ 0 := pow_ne_zero 2 varC_ne_zero
    intro h0; apply h; rw [div_pow]; field_simp; linear_combination h0
  simp (disch := first | omega | (dsimp; omega)) only [s1, map_div₀, map_mul, map_sub, map_one,
    map_pow, sEquiv_varC, sEquiv_varEps, s1_varAFin_ge_three hN, s1_varF_ge_two hN,
    s1Equiv_ratG_even hN k hk] at hs1
  have heq := mul_right_cancel₀ hM_ne
    (((div_eq_iff hDe_ne).mp hs1).trans ((div_eq_iff hDe_ne).mp hev).symm)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (show varEps K N ^ 2 *
      varAFin K N ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) *
      (ratG hN ⟨2 * k + 1, by omega⟩ - s1 (ratG hN ⟨2 * k + 1, by omega⟩)) = 0 by
      linear_combination heq)).resolve_left
    (mul_ne_zero (pow_ne_zero 2 varEps_ne_zero) (pow_ne_zero _ (varAFin_ne_zero _))))).symm

/-- Action of $s_1$ on $g_{2l_2+2}$ for $l_2 \ge 1$: $s_1(g_{2l_2+2}) = g_{2l_2+2}$. -/
theorem s1Equiv_ratG_odd_of_pos (hN : 1 ≤ N) {l₂ : Fin N} (hl₂ : 1 ≤ l₂.1) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨2 * l₂.1 + 1, by omega⟩) =
      ratG hN ⟨2 * l₂.1 + 1, by omega⟩ := s1Equiv_ratG_odd_aux hN hl₂ l₂.2

/-- Equality $s_1(g_2) = \mu(s_1(f_2))$ matching `s1Equiv_ratG_one` with $\mu(s_1(f_2))$. -/
theorem s1Equiv_ratG_one_eq_mu_s1_varF (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨1, by omega⟩) =
      muEquiv (K := K) hN (sEquiv hN ⟨0, by omega⟩ (varF K N ⟨1, by omega⟩)) := by
  rw [s1Equiv_ratG_one hN, s1_varF_one hN, map_div₀, map_mul, map_sub, map_sub, map_mul,
    map_mul, map_pow, map_pow, muEquiv_varF, muEquiv_varA, muEquiv_varC, muEquiv_varF]
  have hc : varC K N ≠ 0 := varC_ne_zero; have he : varEps K N ≠ 0 := varEps_ne_zero
  have hD_mu : (varEps K N / varC K N) ^ 2 -
      varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * ratG hN ⟨0, by omega⟩ ≠ 0 := fun h00 ↦
    s_gReg1_zero_ne hN (by rw [div_pow] at h00; field_simp at h00; linear_combination h00)
  field_simp

/-- Sharp repaired action of $s_1$ on $g_{2l_2+2}$ ($0 \le l_2 < N$): for all $l_2$,
$s_1(g_{2l_2+2}) = \mu(s_1(f_{2l_2+2}))$, equaling
$g_2 (\varepsilon^2 a_1^{2N+1} - c^2 g_1) / (\varepsilon^2 - a_1^{2N+1} c^2 g_1)$ at $l_2 = 0$
and $g_{2l_2+2}$ for $l_2 \ge 1$. -/
theorem s1_g2l2_eq_mu_s1_f2l2 (hN : 1 ≤ N) (l₂ : Fin N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨2 * l₂.1 + 1, by omega⟩) =
      muEquiv (K := K) hN (sEquiv hN ⟨0, by omega⟩ (varF K N ⟨2 * l₂.1 + 1, by omega⟩)) := by
  rcases eq_or_ne l₂.1 0 with h0 | hpos
  · have hl : l₂ = ⟨0, hN⟩ := Fin.ext h0; subst hl; exact s1Equiv_ratG_one_eq_mu_s1_varF hN
  · rw [s1Equiv_ratG_odd_of_pos hN (Nat.pos_of_ne_zero hpos),
      s1_varF_ge_two hN (by dsimp only; omega), muEquiv_varF]

private noncomputable def bShiftVals : SymVar N → RatFuncN K N
  | SymVar.b => varB K N + 1 | v => RatFunc.mvX K v
private noncomputable def bShiftEquiv : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  RatFunc.mvRatFuncAlgEquiv bShiftVals (fun | .b => varB K N - 1 | v => RatFunc.mvX K v)
    (fun | .b => MvPolynomial.X .b + 1 | v => MvPolynomial.X v) (fun _ ↦ 1)
    (fun | .b => MvPolynomial.X .b - 1 | v => MvPolynomial.X v) (fun _ ↦ 1)
    (fun v ↦ by cases v <;> simp [bShiftVals, varB_eq, RatFunc.mvX_def])
    (fun v ↦ by cases v <;> simp [varB_eq, RatFunc.mvX_def]) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun v ↦ by cases v <;> simp [varB_eq, RatFunc.mvX_def])
    (fun v ↦ by cases v <;> simp [bShiftVals, varB_eq, RatFunc.mvX_def])
private theorem bShiftEquiv_mvX (v : SymVar N) :
    bShiftEquiv (K := K) (N := N) (RatFunc.mvX K v) = bShiftVals v :=
  RatFunc.mvRatFuncAlgEquiv_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v
@[simp] private theorem bShiftEquiv_varB : bShiftEquiv (varB K N) = varB K N + 1 := by
  rw [varB_eq, bShiftEquiv_mvX]; rfl
@[simp] private theorem bShiftEquiv_varC : bShiftEquiv (varC K N) = varC K N := by
  rw [varC_eq, bShiftEquiv_mvX]; rfl
@[simp] private theorem bShiftEquiv_varF (i : Fin (2 * N)) :
    bShiftEquiv (varF K N i) = varF K N i := by rw [varF_eq, bShiftEquiv_mvX]; rfl
@[simp] private theorem bShiftEquiv_varQ : bShiftEquiv (varQ K N) = varQ K N := by
  rw [varQ_eq, map_zpow₀, varT_eq, bShiftEquiv_mvX]; rfl
@[simp] private theorem bShiftEquiv_varEps : bShiftEquiv (varEps K N) = varEps K N := by
  rw [varEps_eq, map_zpow₀, varT_eq, bShiftEquiv_mvX]; rfl
@[simp] private theorem bShiftEquiv_varAFin (j : Fin (2 * N + 1)) :
    bShiftEquiv (varAFin K N j) = varAFin K N j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [varA0_eq, varA_eq, bShiftEquiv_mvX] <;> rfl

/-- Counterexample refuting the proof claim $s_1(g_2) = g_2$ in Lemma 3.1
(`\label{lemma:fundamental_mu}` section) over every field $K$ and $N \ge 1$. -/
theorem s1_g2_ne_g2_counterexample (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (ratG hN ⟨1, by omega⟩) ≠ ratG hN ⟨1, by omega⟩ := by
  intro heq; rw [s1Equiv_ratG_one hN] at heq
  have hg2_ne := ((gfRegular_def _ _ _ _).mp (univGFRegular_ratG (K := K) hN)).1 ⟨1, by omega⟩
  have hfac : (varA K N ⟨0, by omega⟩ ^ (2 * N + 1) - 1) *
      (varEps K N ^ 2 + varC K N ^ 2 * ratG hN ⟨0, by omega⟩) = 0 :=
    mul_left_cancel₀ hg2_ne (by linear_combination (div_eq_iff (s_gReg1_zero_ne hN)).mp heq)
  have hg0 : varEps K N ^ 2 + varC K N ^ 2 * ratG hN ⟨0, by omega⟩ = 0 :=
    (mul_eq_zero.mp hfac).resolve_left
      (sub_ne_zero.mpr (by rw [varA_eq]; exact mvX_pow_ne_one _ (by omega)))
  have hc2 : varC K N ^ 2 ≠ 0 := pow_ne_zero 2 varC_ne_zero
  have hg1_val : ratG hN ⟨0, by omega⟩ = -(varEps K N ^ 2 / varC K N ^ 2) :=
    mul_left_cancel₀ hc2 (by rw [mul_neg, mul_div_cancel₀ _ hc2]; linear_combination hg0)
  have hb_fix : bShiftEquiv (ratG (K := K) hN ⟨0, by omega⟩) = ratG hN ⟨0, by omega⟩ := by
    rw [hg1_val]; simp
  have h1 := (g1FEq_def N _ _ _ _ _ _ _).mp
    ((eqnsGF_def N _ _ _ _ _ _ _).mp (univ_eqns_g_f (K := K) hN).1).1 (by omega)
  have h1s := congrArg (bShiftEquiv (K := K) (N := N)) h1
  simp only [map_add, map_mul, map_sub, map_one, map_div₀, map_pow, map_zpow₀, map_zero,
    bShiftEquiv_varF, bShiftEquiv_varAFin, bShiftEquiv_varC, bShiftEquiv_varEps, bShiftEquiv_varQ,
    hb_fix] at h1s
  let R := g1RhsSum N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varF K N)
  have hnz : bShiftEquiv R - R ≠ 0 := by
    rw [show bShiftEquiv R - R = (varA0 K N ^ (2 * N + 1) / (varQ K N ^ (2 * N + 1) *
        varC K N ^ (4 * N) * ∏ i : Fin N, varF K N ⟨2 * i.1 + 1, by omega⟩)) *
        (varQ K N ^ (2 * N) * varC K N /
          ∏ i : Fin (2 * N), varAFin K N i.castSucc ^ (2 * N - i.1)) by
      dsimp [R]; rw [g1RhsSum_def, map_add, map_sum, add_sub_add_comm,
        sub_eq_zero.mpr (Finset.sum_congr rfl fun k _ ↦ by
          simp only [map_mul, map_div₀, map_sub, map_one, map_pow, map_prod,
            bShiftEquiv_varF, bShiftEquiv_varAFin, bShiftEquiv_varC]), zero_add]
      simp only [map_mul, map_div₀, map_pow, map_add, map_prod, bShiftEquiv_varAFin,
        bShiftEquiv_varQ, bShiftEquiv_varC, bShiftEquiv_varF, bShiftEquiv_varB]
      rw [varAFin_zero]; ring]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ varA0_ne_zero)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ varQ_ne_zero) (pow_ne_zero _ varC_ne_zero))
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ varF_ne_zero _)))
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ varQ_ne_zero) varC_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (varAFin_ne_zero _)))
  exact hnz (by linear_combination h1s - h1)

/-- Commutativity relation $s_1 \mu = \mu s_1$ (`\eqref{eqn:relations_si_w1_pi_mu}`). -/
theorem s1Equiv_mul_muEquiv (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ * muEquiv hN =
      muEquiv hN * sEquiv hN ⟨0, by omega⟩ := by
  refine algEquiv_ext_coords (fun j ↦ ?_) (by simp [AlgEquiv.mul_apply])
    (by simp [AlgEquiv.mul_apply]) (by simp [AlgEquiv.mul_apply]) (fun j ↦ ?_)
  · simp only [AlgEquiv.mul_apply, muEquiv_varA, sEquiv_varA]; split_ifs <;> simp
  · simp only [AlgEquiv.mul_apply, muEquiv_varF]
    rcases Nat.even_or_odd j.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show j = ⟨2 * k, by omega⟩ from Fin.ext (by dsimp; omega),
        s1Equiv_ratG_even hN k (by omega)]
      rcases eq_or_ne k 0 with rfl | _ <;>
        [simp [s1_varF_zero hN]; (rw [s1_varF_ge_two hN (by dsimp; omega), muEquiv_varF])]
    · rw [show j = ⟨2 * k + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact s1_g2l2_eq_mu_s1_f2l2 hN ⟨k, by omega⟩

/-- Commutativity relation $s_1 \mu = \mu s_1$ written via `sMod hN 1`. -/
theorem sMod_one_mul_muEquiv (hN : 1 ≤ N) :
    sMod (K := K) hN 1 * muEquiv hN = muEquiv hN * sMod hN 1 := by
  rw [sMod_one, s1Equiv_mul_muEquiv]

/-- Commutativity relation $w_1 \mu = \mu w_1$ (`\eqref{eqn:relations_si_w1_pi_mu}`). -/
theorem w1Equiv_mul_muEquiv (hN : 1 ≤ N) :
    w1Equiv (K := K) hN * muEquiv hN = muEquiv hN * w1Equiv hN := by
  simpa [wEquiv_eq_w1Equiv] using wEquiv_mul_muEquiv (K := K) hN

/-- Commutativity relation $\pi^2 \mu = \mu \pi^2$ (`\eqref{eqn:relations_si_w1_pi_mu}`). -/
theorem piEquiv_sq_mul_muEquiv (hN : 1 ≤ N) :
    piEquiv (K := K) hN ^ 2 * muEquiv hN = muEquiv hN * piEquiv hN ^ 2 := by
  simpa [sigmaEquiv_eq_piEquiv_sq] using sigmaEquiv_mul_muEquiv (K := K) hN

/-- Action of $(\mu \pi)^k$ ($k \in \mathbb{N}$) on `varC K N`:
$(\mu \pi)^k(c) = \varepsilon^{-k} c$. -/
theorem muEquiv_mul_piEquiv_pow_varC (hN : 1 ≤ N) (k : ℕ) :
    ((muEquiv (K := K) hN * piEquiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k) (varC K N) =
      varEps K N ^ (-(k : ℤ)) * varC K N := by
  set φ : RatFuncN K N ≃ₐ[K] RatFuncN K N := muEquiv hN * piEquiv hN
  have hstep : φ (varC K N) = varEps K N ^ (-1 : ℤ) * varC K N := by
    simp only [φ, AlgEquiv.mul_apply, piEquiv_varC, map_inv₀, muEquiv_varC, zpow_neg_one,
      div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
  have heps : φ (varEps K N) = varEps K N := by simp [φ]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply]; change φ ((φ ^ k) (varC K N)) = _
    rw [ih, map_mul, map_zpow₀, heps, hstep, ← mul_assoc, ← zpow_add₀ varEps_ne_zero]
    congr 2; push_cast; ring

/-- The product $\mu \pi$ has infinite order (`(\mu \pi)^\infty = 1`,
`\eqref{eqn:relations_si_w1_pi_mu}`). -/
theorem not_isOfFinOrder_muEquiv_mul_piEquiv (hN : 1 ≤ N) :
    ¬ IsOfFinOrder (muEquiv (K := K) hN * piEquiv hN) := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨k, hk_pos, hk_eq⟩
  have he1 : varEps K N ^ (-(k : ℤ)) = 1 :=
    mul_right_cancel₀ (varC_ne_zero (K := K) (N := N)) (by
      simpa [muEquiv_mul_piEquiv_pow_varC hN k] using congrArg (fun φ ↦ φ (varC K N)) hk_eq)
  rw [varEps_eq, ← zpow_mul,
    show -(2 * (N : ℤ) + 1) * -(k : ℤ) = (((2 * N + 1) * k : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast] at he1
  exact varT_pow_ne_one (by positivity : (2 * N + 1) * k ≠ 0) he1

end Lemma31AndRepair

section Mu0Mu1AndLemma32

variable {K : Type*} [Field K] {N : ℕ}

private theorem varT_zpow_eq_one_iff {m : ℤ} : varT K N ^ m = 1 ↔ m = 0 := by
  refine ⟨fun h ↦ Classical.byContradiction fun h0 ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  by_cases hm : 0 ≤ m
  · exact varT_pow_ne_one (K := K) (N := N) (d := m.toNat) (by omega)
      (by rwa [← zpow_natCast, Int.toNat_of_nonneg hm])
  · exact varT_pow_ne_one (K := K) (N := N) (d := (-m).toNat) (by omega)
      (by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h, inv_one])

private theorem varQ_zpow_eq_one_iff (_hN : 1 ≤ N) {m : ℤ} : varQ K N ^ m = 1 ↔ m = 0 := by
  rw [varQ_eq, ← zpow_mul, varT_zpow_eq_one_iff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩

private theorem varEps_zpow_eq_one_iff (_hN : 1 ≤ N) {m : ℤ} : varEps K N ^ m = 1 ↔ m = 0 := by
  rw [varEps_eq, ← zpow_mul, varT_zpow_eq_one_iff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩

private theorem varC_sq_ne_varT_zpow (m : ℤ) : varC K N ^ 2 ≠ varT K N ^ m := fun h ↦ by
  have hpow : ∃ k l : ℕ, (varC K N ^ 2 * varT K N ^ k : RatFuncN K N) = varT K N ^ l := by
    by_cases hm : 0 ≤ m
    · exact ⟨0, m.toNat, by rw [pow_zero, mul_one, h, ← zpow_natCast, Int.toNat_of_nonneg hm]⟩
    · exact ⟨(-m).toNat, 0, by
        rw [pow_zero, h, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
          ← zpow_add₀ varT_ne_zero, add_neg_cancel, zpow_zero]⟩
  rcases hpow with ⟨k, l, hkl⟩
  rw [varC_eq, varT_eq, RatFunc.mvX_def, RatFunc.mvX_def, ← map_pow, ← map_pow, ← map_pow,
    ← map_mul] at hkl
  simpa using congrArg (MvPolynomial.eval (fun | SymVar.c => (0 : K) | _ => 1))
    (IsFractionRing.injective (MvPolynomial (SymVar N) K) (RatFuncN K N) hkl)

private theorem varC_sq_ne_varEps_zpow (_hN : 1 ≤ N) (m : ℤ) :
    varC K N ^ 2 ≠ varEps K N ^ m := by rw [varEps_eq, ← zpow_mul]; exact varC_sq_ne_varT_zpow _

private theorem inv_conj_shift {G : Type*} [Group G] {a b c : G} (h : a * b = c * a) :
    a⁻¹ * c = b * a⁻¹ :=
  inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, eq_mul_inv_iff_mul_eq.mpr h.symm])

/-- Extended symmetry generator $\mu_0 = \pi^{-1} \mu \pi$ (`\eqref{eqn:def_mu0mu1}`). -/
noncomputable def mu0Equiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  (piEquiv hN)⁻¹ * muEquiv hN * piEquiv hN

/-- Definitional formula for `mu0Equiv`. -/
theorem mu0Equiv_def (hN : 1 ≤ N) :
    mu0Equiv (K := K) hN = (piEquiv hN)⁻¹ * muEquiv hN * piEquiv hN := by rfl

/-- Extended symmetry generator $\mu_1 = \mu$ (`\eqref{eqn:def_mu0mu1}`). -/
noncomputable def mu1Equiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N := muEquiv hN

/-- Definitional formula for `mu1Equiv`. -/
theorem mu1Equiv_def (hN : 1 ≤ N) : mu1Equiv (K := K) hN = muEquiv hN := by rfl

/-- Indexed family $\{\mu_0, \mu_1\}$ for `i : Fin 2`. -/
noncomputable def muMod (hN : 1 ≤ N) (i : Fin 2) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  if i = 0 then mu0Equiv hN else mu1Equiv hN

/-- Definitional formula for `muMod`. -/
theorem muMod_def (hN : 1 ≤ N) (i : Fin 2) :
    muMod (K := K) hN i = if i = 0 then mu0Equiv hN else mu1Equiv hN := by rfl

@[simp] theorem muMod_zero (hN : 1 ≤ N) : muMod (K := K) hN 0 = mu0Equiv hN :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h
@[simp] theorem muMod_one (hN : 1 ≤ N) : muMod (K := K) hN 1 = mu1Equiv hN :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

@[simp] theorem mu0Equiv_varT (hN : 1 ≤ N) : mu0Equiv (K := K) hN (varT K N) = varT K N := by
  change (piEquiv hN).symm (muEquiv hN (piEquiv hN (varT K N))) = varT K N; simp
@[simp] theorem mu0Equiv_varQ (hN : 1 ≤ N) : mu0Equiv (K := K) hN (varQ K N) = varQ K N := by
  simp [varQ_eq]
@[simp] theorem mu0Equiv_varEps (hN : 1 ≤ N) :
    mu0Equiv (K := K) hN (varEps K N) = varEps K N := by simp [varEps_eq]
/-- Coordinate action of `mu0Equiv` on `varC`: $\mu_0(c) = (\varepsilon c)^{-1}$. -/
@[simp] theorem mu0Equiv_varC (hN : 1 ≤ N) :
    mu0Equiv (K := K) hN (varC K N) = (varEps K N * varC K N)⁻¹ := by
  change (piEquiv hN).symm (muEquiv hN (piEquiv hN (varC K N))) = _
  rw [piEquiv_varC, map_inv₀, muEquiv_varC, inv_div, map_div₀, piEquiv_symm_varC,
    piEquiv_symm_varEps]; field_simp [varC_ne_zero, varEps_ne_zero]
@[simp] theorem mu0Equiv_varB (hN : 1 ≤ N) : mu0Equiv (K := K) hN (varB K N) = varB K N := by
  change (piEquiv hN).symm (muEquiv hN (piEquiv hN (varB K N))) = varB K N; simp [varQ_ne_zero]
@[simp] theorem mu0Equiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    mu0Equiv (K := K) hN (varAExt K N l) = varAExt K N l := by
  change (piEquiv hN).symm (muEquiv hN (piEquiv hN (varAExt K N l))) = varAExt K N l; simp
@[simp] theorem mu0Equiv_varA0 (hN : 1 ≤ N) : mu0Equiv (K := K) hN (varA0 K N) = varA0 K N := by
  change (piEquiv hN).symm (muEquiv hN (piEquiv hN (varA0 K N))) = varA0 K N; simp
@[simp] theorem mu0Equiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    mu0Equiv (K := K) hN (varA K N i) = varA K N i := by
  rw [← varAExt_succ_nat i, mu0Equiv_varAExt]
theorem mu0Equiv_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    mu0Equiv (K := K) hN (varAFin K N j) = varAFin K N j := by
  rw [varAFin_eq_varAExt, mu0Equiv_varAExt]

@[simp] theorem mu1Equiv_varEps (hN : 1 ≤ N) :
    mu1Equiv (K := K) hN (varEps K N) = varEps K N := muEquiv_varEps hN
@[simp] theorem mu1Equiv_varC (hN : 1 ≤ N) :
    mu1Equiv (K := K) hN (varC K N) = varEps K N / varC K N := muEquiv_varC hN

/-- `mu0Equiv` is an involution (`\mu_0^2 = 1`, `\eqref{eqn:fundamental_mu}`). -/
@[simp] theorem mu0Equiv_mul_self (hN : 1 ≤ N) : mu0Equiv (K := K) hN * mu0Equiv hN = 1 := by
  simp only [mu0Equiv_def, mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc (muEquiv hN), muEquiv_mul_self, one_mul, inv_mul_cancel]
@[simp] theorem mu0Equiv_sq (hN : 1 ≤ N) : mu0Equiv (K := K) hN ^ 2 = 1 := by
  rw [sq, mu0Equiv_mul_self]
@[simp] theorem mu0Equiv_inv (hN : 1 ≤ N) : (mu0Equiv (K := K) hN)⁻¹ = mu0Equiv hN :=
  inv_eq_iff_mul_eq_one.mpr (mu0Equiv_mul_self hN)
@[simp] theorem mu0Equiv_symm (hN : 1 ≤ N) : (mu0Equiv (K := K) hN).symm = mu0Equiv hN :=
  mu0Equiv_inv hN
/-- `mu1Equiv` is an involution (`\mu_1^2 = 1`, `\eqref{eqn:fundamental_mu}`). -/
@[simp] theorem mu1Equiv_mul_self (hN : 1 ≤ N) :
    mu1Equiv (K := K) hN * mu1Equiv hN = 1 := muEquiv_mul_self hN
@[simp] theorem mu1Equiv_sq (hN : 1 ≤ N) : mu1Equiv (K := K) hN ^ 2 = 1 := muEquiv_sq hN
@[simp] theorem mu1Equiv_inv (hN : 1 ≤ N) : (mu1Equiv (K := K) hN)⁻¹ = mu1Equiv hN :=
  muEquiv_inv hN
@[simp] theorem mu1Equiv_symm (hN : 1 ≤ N) :
    (mu1Equiv (K := K) hN).symm = mu1Equiv hN := muEquiv_symm hN
@[simp] theorem muMod_mul_self (hN : 1 ≤ N) (i : Fin 2) :
    muMod (K := K) hN i * muMod hN i = 1 := by fin_cases i <;> simp
@[simp] theorem muMod_sq (hN : 1 ≤ N) (i : Fin 2) : muMod (K := K) hN i ^ 2 = 1 := by
  rw [sq, muMod_mul_self]
@[simp] theorem muMod_inv (hN : 1 ≤ N) (i : Fin 2) :
    (muMod (K := K) hN i)⁻¹ = muMod hN i := inv_eq_iff_mul_eq_one.mpr (muMod_mul_self hN i)
@[simp] theorem muMod_symm (hN : 1 ≤ N) (i : Fin 2) :
    (muMod (K := K) hN i).symm = muMod hN i := muMod_inv hN i

/-- `mu1Equiv hN` is not the identity automorphism. -/
theorem mu1Equiv_ne_one (hN : 1 ≤ N) : mu1Equiv (K := K) hN ≠ 1 := fun h1 ↦ by
  have hc := congrArg (fun φ ↦ φ (varC K N)) h1
  rw [AlgEquiv.one_apply, mu1Equiv_varC, div_eq_iff (varC_ne_zero (K := K) (N := N)), ← sq] at hc
  exact varC_sq_ne_varEps_zpow (K := K) hN 1 (by rw [zpow_one]; exact hc.symm)

/-- `mu0Equiv hN` is not the identity automorphism. -/
theorem mu0Equiv_ne_one (hN : 1 ≤ N) : mu0Equiv (K := K) hN ≠ 1 := fun h1 ↦ by
  have hc := congrArg (fun φ ↦ φ (varC K N)) h1; rw [AlgEquiv.one_apply, mu0Equiv_varC] at hc
  have hmul := inv_mul_cancel₀ (mul_ne_zero (varEps_ne_zero (K := K) (N := N)) varC_ne_zero)
  rw [hc] at hmul; apply varC_sq_ne_varEps_zpow (K := K) hN (-1)
  have he : varEps K N ≠ 0 := varEps_ne_zero
  rw [zpow_neg_one]; field_simp; linear_combination hmul

/-- Action of $(\mu_0 \mu_1)^k$ ($k \in \mathbb{Z}$) on `varC K N`:
$(\mu_0 \mu_1)^k(c) = \varepsilon^{2k} c$. -/
@[simp] theorem mu0Equiv_mul_mu1Equiv_zpow_varC (hN : 1 ≤ N) (k : ℤ) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k) (varC K N) =
      varEps K N ^ (2 * k) * varC K N := by
  set φ : RatFuncN K N ≃ₐ[K] RatFuncN K N := mu0Equiv hN * mu1Equiv hN
  have hstep : φ (varC K N) = varEps K N ^ (2 : ℤ) * varC K N := by
    simp only [φ, AlgEquiv.mul_apply, mu1Equiv_varC, map_div₀, mu0Equiv_varEps, mu0Equiv_varC,
      div_inv_eq_mul, zpow_two]; ring
  have hstep_inv : φ⁻¹ (varC K N) = varEps K N ^ (-2 : ℤ) * varC K N := by
    simp only [φ, mul_inv_rev, mu1Equiv_inv, mu0Equiv_inv, AlgEquiv.mul_apply, mu0Equiv_varC,
      map_inv₀, map_mul, mu1Equiv_varEps, mu1Equiv_varC, show (-2 : ℤ) = -(2 : ℕ) by rfl,
      zpow_neg, zpow_natCast]
    field_simp [varEps_ne_zero (K := K) (N := N), varC_ne_zero (K := K) (N := N)]
  have heps : φ (varEps K N) = varEps K N := by simp [φ]
  have heps_inv : φ⁻¹ (varEps K N) = varEps K N := by simp [φ]
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_one_add, AlgEquiv.mul_apply]
    change φ ((φ ^ (m : ℤ)) (varC K N)) = _
    rw [ih, map_mul, map_zpow₀, heps, hstep, ← mul_assoc, ← zpow_add₀ varEps_ne_zero]
    congr 2; ring
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, AlgEquiv.mul_apply]
    change φ⁻¹ ((φ ^ (-m : ℤ)) (varC K N)) = _
    rw [ih, map_mul, map_zpow₀, heps_inv, hstep_inv, ← mul_assoc, ← zpow_add₀ varEps_ne_zero]
    congr 2; ring

/-- Action of $(\mu_0 \mu_1)^k$ ($k \in \mathbb{N}$) on `varC K N`:
$(\mu_0 \mu_1)^k(c) = \varepsilon^{2k} c$. -/
theorem mu0Equiv_mul_mu1Equiv_pow_varC (hN : 1 ≤ N) (k : ℕ) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k) (varC K N) =
      varEps K N ^ (2 * (k : ℤ)) * varC K N := by
  rw [← zpow_natCast]; exact mu0Equiv_mul_mu1Equiv_zpow_varC hN k

/-- The product $\mu_0 \mu_1$ has infinite order (`(\mu_0 \mu_1)^\infty = 1`,
`\eqref{eqn:fundamental_mu}`). -/
theorem not_isOfFinOrder_mu0_mul_mu1 (hN : 1 ≤ N) :
    ¬ IsOfFinOrder (mu0Equiv (K := K) hN * mu1Equiv hN) := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨k, hk_pos, hk_eq⟩
  have hk0 := (varEps_zpow_eq_one_iff (K := K) hN).mp (mul_right_cancel₀
    (varC_ne_zero (K := K) (N := N)) (by
      simpa [mu0Equiv_mul_mu1Equiv_pow_varC hN k] using congrArg (fun φ ↦ φ (varC K N)) hk_eq))
  omega

/-- Conjugation relation $r \mu_0 = \mu_1 r$ (`\eqref{eqn:fundamental_mu}`). -/
theorem rEquiv_mul_mu0Equiv (hN : 1 ≤ N) :
    rEquiv (K := K) hN * mu0Equiv hN = mu1Equiv hN * rEquiv hN := by
  have hpi2 := inv_conj_shift (piEquiv_sq_mul_muEquiv (K := K) hN)
  have hw := piEquiv_mul_w1Equiv (K := K) hN
  rw [rEquiv_def, mu0Equiv_def, mu1Equiv_def]
  calc piEquiv hN * w1Equiv hN * ((piEquiv hN)⁻¹ * muEquiv hN * piEquiv hN)
      = w1Equiv hN * ((piEquiv hN ^ 2)⁻¹ * muEquiv hN) * piEquiv hN := by
          rw [hw, sq, mul_inv_rev]; group
    _ = muEquiv hN * (w1Equiv hN * (piEquiv hN)⁻¹) := by
          rw [hpi2, ← mul_assoc, w1Equiv_mul_muEquiv hN, sq, mul_inv_rev]; group
    _ = muEquiv hN * (piEquiv hN * w1Equiv hN) := by rw [← hw]

/-- Conjugation relation $r \mu_1 = \mu_0 r$ (`\eqref{eqn:fundamental_mu}`). -/
theorem rEquiv_mul_mu1Equiv (hN : 1 ≤ N) :
    rEquiv (K := K) hN * mu1Equiv hN = mu0Equiv hN * rEquiv hN := by
  have h := congrArg (fun x ↦ rEquiv (K := K) hN * x * rEquiv hN) (rEquiv_mul_mu0Equiv hN).symm
  rwa [mul_assoc (rEquiv hN) _ (rEquiv hN), mul_assoc (mu1Equiv hN), rEquiv_mul_self hN, mul_one,
    ← mul_assoc (rEquiv hN) (rEquiv hN), rEquiv_mul_self hN, one_mul] at h

/-- Commutativity relation $\mu_1 w_1 = w_1 \mu_1$ (`\eqref{eqn:fundamental_mu}`). -/
theorem mu1Equiv_mul_w1Equiv (hN : 1 ≤ N) :
    mu1Equiv (K := K) hN * w1Equiv hN = w1Equiv hN * mu1Equiv hN := (w1Equiv_mul_muEquiv hN).symm

/-- Commutativity relation $\mu_1 w_0 = w_0 \mu_1$ (`\eqref{eqn:fundamental_mu}`). -/
theorem mu1Equiv_mul_w0Equiv (hN : 1 ≤ N) :
    mu1Equiv (K := K) hN * w0Equiv hN = w0Equiv hN * mu1Equiv hN := by
  rw [mu1Equiv_def, w0Equiv_def, ← mul_assoc, ← piEquiv_sq_mul_muEquiv hN, mul_assoc,
    ← w1Equiv_mul_muEquiv hN, ← mul_assoc]

private theorem mu0_comm_of_r_conj (hN : 1 ≤ N) {a b : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (ha : rEquiv (K := K) hN * a = b * rEquiv hN)
    (hb : mu1Equiv (K := K) hN * b = b * mu1Equiv hN) :
    mu0Equiv (K := K) hN * a = a * mu0Equiv hN := by
  have hr2 := rEquiv_mul_self (K := K) hN
  have hb' : rEquiv (K := K) hN * b = a * rEquiv hN :=
    calc rEquiv hN * b = rEquiv hN * (b * rEquiv hN) * rEquiv hN := by
          simp only [mul_assoc, hr2, mul_one]
      _ = a * rEquiv hN := by rw [← ha, ← mul_assoc (rEquiv hN), hr2, one_mul]
  calc mu0Equiv (K := K) hN * a
      = rEquiv hN * mu1Equiv hN * rEquiv hN * a := by
          rw [← mul_one (mu0Equiv hN), ← hr2, ← mul_assoc (mu0Equiv hN), ← rEquiv_mul_mu1Equiv]
    _ = rEquiv hN * (mu1Equiv hN * (b * rEquiv hN)) := by simp only [mul_assoc, ha]
    _ = (rEquiv hN * b) * (mu1Equiv hN * rEquiv hN) := by
          rw [← mul_assoc (mu1Equiv hN), hb]; simp only [mul_assoc]
    _ = a * mu0Equiv hN := by
          rw [hb', ← rEquiv_mul_mu0Equiv, mul_assoc a, ← mul_assoc (rEquiv hN), hr2, one_mul]

/-- Commutativity relation $\mu_0 w_1 = w_1 \mu_0$ (`\eqref{eqn:fundamental_mu}`). -/
theorem mu0Equiv_mul_w1Equiv (hN : 1 ≤ N) :
    mu0Equiv (K := K) hN * w1Equiv hN = w1Equiv hN * mu0Equiv hN :=
  mu0_comm_of_r_conj hN (rEquiv_mul_w1Equiv hN) (mu1Equiv_mul_w0Equiv hN)

/-- Commutativity relation $\mu_0 w_0 = w_0 \mu_0$ (`\eqref{eqn:fundamental_mu}`). -/
theorem mu0Equiv_mul_w0Equiv (hN : 1 ≤ N) :
    mu0Equiv (K := K) hN * w0Equiv hN = w0Equiv hN * mu0Equiv hN :=
  mu0_comm_of_r_conj hN (rEquiv_mul_w0Equiv hN) (mu1Equiv_mul_w1Equiv hN)

/-- Commutativity relation $\mu_i w_0 = w_0 \mu_i$ (`\eqref{eqn:fundamental_mu}`). -/
theorem muMod_mul_w0Equiv (hN : 1 ≤ N) (i : Fin 2) :
    muMod (K := K) hN i * w0Equiv hN = w0Equiv hN * muMod hN i := by
  fin_cases i <;> [exact mu0Equiv_mul_w0Equiv hN; exact mu1Equiv_mul_w0Equiv hN]

/-- Commutativity relation $\mu_i w_1 = w_1 \mu_i$ (`\eqref{eqn:fundamental_mu}`). -/
theorem muMod_mul_w1Equiv (hN : 1 ≤ N) (i : Fin 2) :
    muMod (K := K) hN i * w1Equiv hN = w1Equiv hN * muMod hN i := by
  fin_cases i <;> [exact mu0Equiv_mul_w1Equiv hN; exact mu1Equiv_mul_w1Equiv hN]

/-- Commutativity relation $\mu_1 s_j = s_j \mu_1$ (`\eqref{eqn:fundamental_mu}`). -/
theorem mu1Equiv_mul_sMod (hN : 1 ≤ N) (j : ZMod (2 * N + 1)) :
    mu1Equiv (K := K) hN * sMod hN j = sMod hN j * mu1Equiv hN := by
  have hpi2 := inv_conj_shift (piEquiv_sq_mul_muEquiv (K := K) hN)
  have hind : ∀ m : ℕ, muEquiv (K := K) hN * sMod hN (1 + 2 * (m : ZMod (2 * N + 1))) =
      sMod hN (1 + 2 * (m : ZMod (2 * N + 1))) * muEquiv hN := fun m ↦ by
    induction m with
    | zero => simpa using (sMod_one_mul_muEquiv (K := K) hN).symm
    | succ m ih =>
      rw [show (1 : ZMod (2 * N + 1)) + 2 * ((m + 1 : ℕ) : ZMod (2 * N + 1)) =
        (1 + 2 * (m : ZMod (2 * N + 1))) + 2 by push_cast; ring]
      have hc := conj_piEquiv_pow_sMod (K := K) hN (1 + 2 * (m : ZMod (2 * N + 1))) 2
      rw [Nat.cast_ofNat] at hc
      rw [← hc, ← mul_assoc, ← mul_assoc, ← piEquiv_sq_mul_muEquiv hN, mul_assoc (piEquiv hN ^ 2),
        ih, ← mul_assoc, mul_assoc (piEquiv hN ^ 2 * _), ← hpi2, ← mul_assoc]
  let m : ℕ := (((N + 1 : ℕ) : ZMod (2 * N + 1)) * (j - 1)).val
  have h2N2 : (2 : ZMod (2 * N + 1)) * ((N + 1 : ℕ) : ZMod (2 * N + 1)) = 1 := by
    have hs : ((2 * N + 1 : ℕ) : ZMod (2 * N + 1)) = 0 := ZMod.natCast_self (2 * N + 1)
    push_cast at hs ⊢; linear_combination hs
  have hj : (1 : ZMod (2 * N + 1)) + 2 * (m : ZMod (2 * N + 1)) = j := by
    dsimp [m]; rw [ZMod.natCast_zmod_val, ← mul_assoc, h2N2, one_mul]; ring
  simpa [mu1Equiv_def, hj] using hind m

/-- Commutativity relation $\mu_0 s_j = s_j \mu_0$ (`\eqref{eqn:fundamental_mu}`). -/
theorem mu0Equiv_mul_sMod (hN : 1 ≤ N) (j : ZMod (2 * N + 1)) :
    mu0Equiv (K := K) hN * sMod hN j = sMod hN j * mu0Equiv hN := by
  have hpi := piEquiv_mul_sMod (K := K) hN j
  simp only [mu0Equiv_def, ← mu1Equiv_def, mul_assoc]
  rw [hpi, ← mul_assoc (mu1Equiv hN), mu1Equiv_mul_sMod hN, mul_assoc (sMod hN (j + 1)),
    ← mul_assoc (piEquiv hN)⁻¹, inv_conj_shift hpi, mul_assoc]

/-- Commutativity relation $\mu_i s_j = s_j \mu_i$ (`\eqref{eqn:fundamental_mu}`). -/
theorem muMod_mul_sMod (hN : 1 ≤ N) (i : Fin 2) (j : ZMod (2 * N + 1)) :
    muMod (K := K) hN i * sMod hN j = sMod hN j * muMod hN i := by
  fin_cases i <;> [exact mu0Equiv_mul_sMod hN j; exact mu1Equiv_mul_sMod hN j]

end Mu0Mu1AndLemma32

section SubgroupMuAndOrthogonality

open scoped Pointwise

variable {K : Type*} [Field K] {N : ℕ}

/-- Subgroup $\langle \mu_0, \mu_1\rangle$ of birational $K$-algebra automorphisms. -/
noncomputable def subgroupMu (hN : 1 ≤ N) : Subgroup (RatFuncN K N ≃ₐ[K] RatFuncN K N) :=
  Subgroup.closure {mu0Equiv (K := K) hN, mu1Equiv (K := K) hN}

/-- Definitional expansion of `subgroupMu`. -/
theorem subgroupMu_def (hN : 1 ≤ N) :
    subgroupMu (K := K) hN =
      Subgroup.closure {mu0Equiv (K := K) hN, mu1Equiv (K := K) hN} := by rfl

theorem mu0Equiv_mem_subgroupMu (hN : 1 ≤ N) :
    mu0Equiv (K := K) hN ∈ subgroupMu (K := K) hN := Subgroup.subset_closure (by simp)
theorem mu1Equiv_mem_subgroupMu (hN : 1 ≤ N) :
    mu1Equiv (K := K) hN ∈ subgroupMu (K := K) hN := Subgroup.subset_closure (by simp)
theorem muMod_mem_subgroupMu (hN : 1 ≤ N) (i : Fin 2) :
    muMod (K := K) hN i ∈ subgroupMu (K := K) hN := by
  fin_cases i <;> [exact mu0Equiv_mem_subgroupMu hN; exact mu1Equiv_mem_subgroupMu hN]

private theorem orderOf_mu0_mul_mu1_subgroupMu (hN : 1 ≤ N) :
    orderOf (⟨mu0Equiv (K := K) hN, mu0Equiv_mem_subgroupMu hN⟩ *
      ⟨mu1Equiv (K := K) hN, mu1Equiv_mem_subgroupMu hN⟩ : subgroupMu (K := K) hN) = 0 :=
  orderOf_eq_zero_iff.mpr fun hfin ↦
    let ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    not_isOfFinOrder_mu0_mul_mu1 hN
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, by simpa using congrArg Subtype.val hn_eq⟩)

private theorem closure_mu0_mu1_eq_top (hN : 1 ≤ N) :
    Subgroup.closure ({⟨mu0Equiv (K := K) hN, mu0Equiv_mem_subgroupMu hN⟩,
      ⟨mu1Equiv (K := K) hN, mu1Equiv_mem_subgroupMu hN⟩} :
        Set (subgroupMu (K := K) hN)) = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun ⟨_, hg⟩ ↦ Subgroup.closure_induction
    (fun _ hx ↦ by rcases hx with rfl | rfl <;> exact Subgroup.subset_closure (by simp))
    (one_mem _) (fun _ _ _ _ ↦ mul_mem) (fun _ _ ↦ inv_mem) hg

/-- Isomorphism `DihedralGroup 0 ≃* subgroupMu hN` identifying $\langle \mu_0, \mu_1\rangle$ with
the infinite dihedral group. -/
noncomputable def dihedralMulEquivMu (hN : 1 ≤ N) :
    DihedralGroup 0 ≃* subgroupMu (K := K) hN :=
  TauCeti.dihedralGroupMulEquiv
    (Subtype.ext (mu0Equiv_mul_self hN)) (Subtype.ext (mu1Equiv_mul_self hN))
    (fun h ↦ mu0Equiv_ne_one hN (congrArg Subtype.val h))
    (fun h ↦ mu1Equiv_ne_one hN (congrArg Subtype.val h))
    (orderOf_mu0_mul_mu1_subgroupMu hN) (closure_mu0_mu1_eq_top hN)

@[simp] theorem coe_dihedralMulEquivMu_r (hN : 1 ≤ N) (m : ZMod 0) :
    (dihedralMulEquivMu (K := K) hN (DihedralGroup.r m) : RatFuncN K N ≃ₐ[K] RatFuncN K N) =
      (mu0Equiv (K := K) hN * mu1Equiv hN) ^ (ZMod.cast m : ℤ) := by
  rw [dihedralMulEquivMu, TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_r]; simp

@[simp] theorem coe_dihedralMulEquivMu_sr (hN : 1 ≤ N) (m : ZMod 0) :
    (dihedralMulEquivMu (K := K) hN (DihedralGroup.sr m) : RatFuncN K N ≃ₐ[K] RatFuncN K N) =
      mu0Equiv (K := K) hN * (mu0Equiv (K := K) hN * mu1Equiv hN) ^ (ZMod.cast m : ℤ) := by
  rw [dihedralMulEquivMu, TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_sr]; simp

theorem coe_dihedralMulEquivMu_sr_zero (hN : 1 ≤ N) :
    (dihedralMulEquivMu (K := K) hN (DihedralGroup.sr 0) : RatFuncN K N ≃ₐ[K] RatFuncN K N) =
      mu0Equiv (K := K) hN := by simp

theorem coe_dihedralMulEquivMu_sr_one (hN : 1 ≤ N) :
    (dihedralMulEquivMu (K := K) hN (DihedralGroup.sr 1) : RatFuncN K N ≃ₐ[K] RatFuncN K N) =
      mu1Equiv (K := K) hN := by
  rw [coe_dihedralMulEquivMu_sr, ZMod.cast_one (dvd_refl 0), zpow_one, ← mul_assoc,
    mu0Equiv_mul_self, one_mul]

/-- Normal form for elements of `subgroupMu hN`: $(\mu_0 \mu_1)^k$ or
$\mu_0 (\mu_0 \mu_1)^k$ ($k \in \mathbb{Z}$). -/
theorem mem_subgroupMu_cases (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) :
    (∃ k : ℤ, m = (mu0Equiv (K := K) hN * mu1Equiv hN) ^ k) ∨
      (∃ k : ℤ, m = mu0Equiv (K := K) hN * (mu0Equiv (K := K) hN * mu1Equiv hN) ^ k) := by
  obtain ⟨x, hx⟩ := (dihedralMulEquivMu (K := K) hN).surjective ⟨m, hm⟩
  rcases x with k | k
  · left; exact ⟨(ZMod.cast k : ℤ), by rw [← coe_dihedralMulEquivMu_r hN k, hx]⟩
  · right; exact ⟨(ZMod.cast k : ℤ), by rw [← coe_dihedralMulEquivMu_sr hN k, hx]⟩

/-- `subgroupMu hN` forms a Coxeter system of affine type $A_1^{(1)}$ ($\infty$-dihedral). -/
noncomputable def coxeterSystemMu (hN : 1 ≤ N) :
    CoxeterSystem coxeterMatrixA1Affine (subgroupMu (K := K) hN) :=
  (coxeterSystemW (K := K) hN).map
    ((dihedralMulEquivW (K := K) hN).symm.trans (dihedralMulEquivMu (K := K) hN))

@[simp] theorem coe_coxeterSystemMu_simple_zero (hN : 1 ≤ N) :
    ((coxeterSystemMu (K := K) hN).simple 0 : RatFuncN K N ≃ₐ[K] RatFuncN K N) =
      mu0Equiv (K := K) hN := by
  rw [coxeterSystemMu, CoxeterSystem.map_simple, MulEquiv.trans_apply,
    show (coxeterSystemW (K := K) hN).simple 0 = dihedralMulEquivW hN (DihedralGroup.sr 0) from
      Subtype.ext ((coe_coxeterSystemW_simple_zero hN).trans
        (coe_dihedralMulEquivW_sr_zero hN).symm),
    MulEquiv.symm_apply_apply, coe_dihedralMulEquivMu_sr_zero]

@[simp] theorem coe_coxeterSystemMu_simple_one (hN : 1 ≤ N) :
    ((coxeterSystemMu (K := K) hN).simple 1 : RatFuncN K N ≃ₐ[K] RatFuncN K N) =
      mu1Equiv (K := K) hN := by
  rw [coxeterSystemMu, CoxeterSystem.map_simple, MulEquiv.trans_apply,
    show (coxeterSystemW (K := K) hN).simple 1 = dihedralMulEquivW hN (DihedralGroup.sr 1) from
      Subtype.ext ((coe_coxeterSystemW_simple_one hN).trans
        (coe_dihedralMulEquivW_sr_one hN).symm),
    MulEquiv.symm_apply_apply, coe_dihedralMulEquivMu_sr_one]

private theorem mem_subgroupMu_fix (hN : 1 ≤ N) {a : RatFuncN K N}
    (ha0 : mu0Equiv (K := K) hN a = a) (ha1 : mu1Equiv (K := K) hN a = a)
    {m : RatFuncN K N ≃ₐ[K] RatFuncN K N} (hm : m ∈ subgroupMu (K := K) hN) : m a = a :=
  Subgroup.closure_induction (fun _ hx ↦ by rcases hx with rfl | rfl <;> assumption) rfl
    (fun x y _ _ hxa hya ↦ by rw [AlgEquiv.mul_apply, hya, hxa])
    (fun x _ hxa ↦ x.symm_apply_eq.mpr hxa.symm) hm

theorem mem_subgroupMu_apply_varA (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) (i : Fin (2 * N)) : m (varA K N i) = varA K N i :=
  mem_subgroupMu_fix hN (mu0Equiv_varA hN i) (by rw [mu1Equiv_def]; exact muEquiv_varA hN i) hm
theorem mem_subgroupMu_apply_varA0 (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) : m (varA0 K N) = varA0 K N :=
  mem_subgroupMu_fix hN (mu0Equiv_varA0 hN) (by rw [mu1Equiv_def]; exact muEquiv_varA0 hN) hm
theorem mem_subgroupMu_apply_varAFin (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) (j : Fin (2 * N + 1)) :
    m (varAFin K N j) = varAFin K N j :=
  mem_subgroupMu_fix hN (mu0Equiv_varAFin hN j)
    (by rw [mu1Equiv_def]; exact muEquiv_varAFin hN j) hm
theorem mem_subgroupMu_apply_varAExt (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) (l : ℤ) : m (varAExt K N l) = varAExt K N l :=
  mem_subgroupMu_fix hN (mu0Equiv_varAExt hN l)
    (by rw [mu1Equiv_def]; exact muEquiv_varAExt hN l) hm
theorem mem_subgroupMu_apply_varB (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) : m (varB K N) = varB K N :=
  mem_subgroupMu_fix hN (mu0Equiv_varB hN) (by rw [mu1Equiv_def]; exact muEquiv_varB hN) hm
theorem mem_subgroupMu_apply_varT (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) : m (varT K N) = varT K N :=
  mem_subgroupMu_fix hN (mu0Equiv_varT hN) (by rw [mu1Equiv_def]; exact muEquiv_varT hN) hm
theorem mem_subgroupMu_apply_varQ (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) : m (varQ K N) = varQ K N :=
  mem_subgroupMu_fix hN (mu0Equiv_varQ hN) (by rw [mu1Equiv_def]; exact muEquiv_varQ hN) hm
theorem mem_subgroupMu_apply_varEps (hN : 1 ≤ N) {m : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hm : m ∈ subgroupMu (K := K) hN) : m (varEps K N) = varEps K N :=
  mem_subgroupMu_fix hN (mu0Equiv_varEps hN) (mu1Equiv_varEps hN) hm

private theorem mu0_mul_mu1_zpow_mem (hN : 1 ≤ N) (k : ℤ) :
    (mu0Equiv (K := K) hN * mu1Equiv hN) ^ k ∈ subgroupMu (K := K) hN :=
  Subgroup.zpow_mem _ (Subgroup.mul_mem _ (mu0Equiv_mem_subgroupMu hN)
    (mu1Equiv_mem_subgroupMu hN)) k

@[simp] theorem mu0Equiv_mul_mu1Equiv_zpow_varA (hN : 1 ≤ N) (k : ℤ) (i : Fin (2 * N)) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k)
      (varA K N i) = varA K N i := mem_subgroupMu_apply_varA hN (mu0_mul_mu1_zpow_mem hN k) i
@[simp] theorem mu0Equiv_mul_mu1Equiv_zpow_varA0 (hN : 1 ≤ N) (k : ℤ) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k)
      (varA0 K N) = varA0 K N := mem_subgroupMu_apply_varA0 hN (mu0_mul_mu1_zpow_mem hN k)
theorem mu0Equiv_mul_mu1Equiv_zpow_varAFin (hN : 1 ≤ N) (k : ℤ) (j : Fin (2 * N + 1)) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k)
      (varAFin K N j) = varAFin K N j :=
  mem_subgroupMu_apply_varAFin hN (mu0_mul_mu1_zpow_mem hN k) j
@[simp] theorem mu0Equiv_mul_mu1Equiv_zpow_varB (hN : 1 ≤ N) (k : ℤ) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k)
      (varB K N) = varB K N := mem_subgroupMu_apply_varB hN (mu0_mul_mu1_zpow_mem hN k)
@[simp] theorem mu0Equiv_mul_mu1Equiv_zpow_varT (hN : 1 ≤ N) (k : ℤ) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k)
      (varT K N) = varT K N := mem_subgroupMu_apply_varT hN (mu0_mul_mu1_zpow_mem hN k)
@[simp] theorem mu0Equiv_mul_mu1Equiv_zpow_varQ (hN : 1 ≤ N) (k : ℤ) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k)
      (varQ K N) = varQ K N := mem_subgroupMu_apply_varQ hN (mu0_mul_mu1_zpow_mem hN k)
@[simp] theorem mu0Equiv_mul_mu1Equiv_zpow_varEps (hN : 1 ≤ N) (k : ℤ) :
    ((mu0Equiv (K := K) hN * mu1Equiv hN : RatFuncN K N ≃ₐ[K] RatFuncN K N) ^ k)
      (varEps K N) = varEps K N := mem_subgroupMu_apply_varEps hN (mu0_mul_mu1_zpow_mem hN k)

/-- Orthogonality: every element of `weylGroupA2NA1 hN` commutes with `subgroupMu hN`. -/
theorem commute_weylGroupA2NA1_subgroupMu (hN : 1 ≤ N) :
    ∀ x ∈ weylGroupA2NA1 (K := K) hN, ∀ m ∈ subgroupMu (K := K) hN, Commute x m := by
  intro x hx m hm; rw [weylGroupA2NA1_eq_closure] at hx; rw [subgroupMu_def] at hm
  refine Subgroup.closure_induction (fun y hy m hm ↦ Subgroup.closure_induction
    (fun z hz ↦ by
      rcases hz with rfl | rfl <;> rcases hy with ⟨j, rfl⟩ | rfl | rfl <;>
        first | exact (mu0Equiv_mul_sMod hN j).symm | exact (mu0Equiv_mul_w0Equiv hN).symm |
          exact (mu0Equiv_mul_w1Equiv hN).symm | exact (mu1Equiv_mul_sMod hN j).symm |
          exact (mu1Equiv_mul_w0Equiv hN).symm | exact (mu1Equiv_mul_w1Equiv hN).symm)
    (Commute.one_right _) (fun _ _ _ _ ↦ Commute.mul_right) (fun _ _ ↦ Commute.inv_right) hm)
    (fun _ _ ↦ Commute.one_left _) (fun _ _ _ _ a b m hm ↦ Commute.mul_left (a m hm) (b m hm))
    (fun _ _ a m hm ↦ Commute.inv_left (a m hm)) hx m hm

/-- Every element of `subgroupMu hN` commutes with every element of `weylGroupA2NA1 hN`. -/
theorem subgroupMu_commute_weylGroupA2NA1 (hN : 1 ≤ N) :
    ∀ m ∈ subgroupMu (K := K) hN, ∀ x ∈ weylGroupA2NA1 (K := K) hN, m * x = x * m :=
  fun _ hm _ hx ↦ (commute_weylGroupA2NA1_subgroupMu hN _ hx _ hm).symm

theorem commute_subgroupS_subgroupMu (hN : 1 ≤ N) :
    ∀ s ∈ subgroupS (K := K) hN, ∀ m ∈ subgroupMu (K := K) hN, Commute s m :=
  fun _ hs _ hm ↦ commute_weylGroupA2NA1_subgroupMu hN _ (subgroupS_le_weylGroupA2NA1 hN hs) _ hm

theorem commute_subgroupW_subgroupMu (hN : 1 ≤ N) :
    ∀ w ∈ subgroupW (K := K) hN, ∀ m ∈ subgroupMu (K := K) hN, Commute w m :=
  fun _ hw _ hm ↦ commute_weylGroupA2NA1_subgroupMu hN _ (subgroupW_le_weylGroupA2NA1 hN hw) _ hm

private theorem piEquiv_zpow_varT (hN : 1 ≤ N) (n : ℤ) :
    (piEquiv (K := K) hN ^ n) (varT K N) = varT K N := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_one_add, AlgEquiv.mul_apply, ih, piEquiv_varT]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, AlgEquiv.mul_apply, ih]
    exact piEquiv_symm_varT hN

/-- `weylGroupA2NA1 hN` and `subgroupMu hN` have trivial intersection. -/
theorem weylGroupA2NA1_disjoint_subgroupMu (hN : 1 ≤ N) :
    weylGroupA2NA1 (K := K) hN ⊓ subgroupMu (K := K) hN = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hgW, hgMu⟩; rw [Subgroup.mem_bot]
  have hmul : g ∈ (subgroupS (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) *
      (subgroupW (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) := by
    rw [← coe_weylGroupA2NA1_eq_mul hN]; exact hgW
  rcases Set.mem_mul.mp hmul with ⟨s, hs, w, hw, rfl⟩
  rcases mem_subgroupW_cases hN hw with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hgB := mem_subgroupMu_apply_varB hN hgMu
    rw [AlgEquiv.mul_apply, piEquiv_zpow_varB, map_mul, map_zpow₀, mem_subgroupS_apply_varQ hN hs,
      mem_subgroupS_apply_varB hN hs] at hgB
    have hm0 : 2 * m = 0 := (varQ_zpow_eq_one_iff hN).mp
      (mul_right_cancel₀ (varB_ne_zero (K := K) (N := N)) (hgB.trans (one_mul _).symm))
    rw [hm0, zpow_zero, mul_one] at hgMu ⊢
    have hsC := mem_subgroupS_apply_varC hN hs
    rcases mem_subgroupMu_cases hN hgMu with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, mu0Equiv_mul_mu1Equiv_zpow_varC] at hsC
      have hk0 : 2 * k = 0 := (varEps_zpow_eq_one_iff hN).mp
        (mul_right_cancel₀ (varC_ne_zero (K := K) (N := N)) (hsC.trans (one_mul _).symm))
      rw [hk, show k = 0 by omega, zpow_zero]
    · rw [hk, AlgEquiv.mul_apply, mu0Equiv_mul_mu1Equiv_zpow_varC, map_mul, map_zpow₀,
        mu0Equiv_varEps, mu0Equiv_varC] at hsC
      have hc : varC K N ≠ 0 := varC_ne_zero; have he : varEps K N ≠ 0 := varEps_ne_zero
      exact absurd (by rw [zpow_sub₀ he, zpow_one]; field_simp at hsC ⊢; linear_combination -hsC)
        (varC_sq_ne_varEps_zpow (K := K) hN (2 * k - 1))
  · have hgT := mem_subgroupMu_apply_varT hN hgMu
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, piEquiv_zpow_varT hN (2 * m), w0Equiv_varT,
      map_inv₀, mem_subgroupS_apply_varT hN hs] at hgT
    exact absurd (by rw [sq, ← mul_inv_cancel₀ (varT_ne_zero (K := K) (N := N)), hgT])
      (varT_pow_ne_one (K := K) (N := N) (d := 2) (by decide))

/-- `weylGroupA2NA1 hN` and `subgroupMu hN` are disjoint subgroups. -/
theorem disjoint_weylGroupA2NA1_subgroupMu (hN : 1 ≤ N) :
    Disjoint (weylGroupA2NA1 (K := K) hN) (subgroupMu (K := K) hN) :=
  disjoint_iff.mpr (weylGroupA2NA1_disjoint_subgroupMu hN)

/-- `subgroupR hN` normalizes `subgroupMu hN`. -/
theorem subgroupR_le_normalizer_subgroupMu (hN : 1 ≤ N) :
    subgroupR (K := K) hN ≤ Subgroup.normalizer
      (subgroupMu (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) := by
  rw [subgroupR_def, Subgroup.closure_le]; rintro g rfl
  have hr2 : rEquiv (K := K) hN * rEquiv (K := K) hN = 1 := rEquiv_mul_self hN
  have hconj : ∀ m ∈ subgroupMu (K := K) hN,
      rEquiv (K := K) hN * m * rEquiv hN ∈ subgroupMu (K := K) hN := fun m hm ↦
    Subgroup.closure_induction (fun x hx ↦ by
        rcases hx with rfl | rfl
        · rw [rEquiv_mul_mu0Equiv, mul_assoc, hr2, mul_one]; exact mu1Equiv_mem_subgroupMu hN
        · rw [rEquiv_mul_mu1Equiv, mul_assoc, hr2, mul_one]; exact mu0Equiv_mem_subgroupMu hN)
      (by rw [mul_one, hr2]; exact one_mem _)
      (fun x y _ _ ihx ihy ↦ by
        rw [show rEquiv (K := K) hN * (x * y) * rEquiv hN =
          (rEquiv hN * x * rEquiv hN) * (rEquiv hN * y * rEquiv hN) by
          simp only [mul_assoc]; rw [← mul_assoc (rEquiv hN) (rEquiv hN), hr2, one_mul]]
        exact mul_mem ihx ihy)
      (fun x _ ihx ↦ by
        rw [show rEquiv (K := K) hN * x⁻¹ * rEquiv hN = (rEquiv hN * x * rEquiv hN)⁻¹ by
          rw [mul_inv_rev, mul_inv_rev, rEquiv_inv hN, mul_assoc]]
        exact inv_mem ihx) hm
  rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]; intro m
  refine ⟨fun hm ↦ by rw [rEquiv_inv]; exact hconj m hm, fun hm ↦ ?_⟩
  have hb := hconj (rEquiv hN * m * (rEquiv hN)⁻¹) hm
  rwa [rEquiv_inv, mul_assoc (rEquiv hN) _ (rEquiv hN), mul_assoc (rEquiv hN * m), hr2, mul_one,
    ← mul_assoc (rEquiv hN), hr2, one_mul] at hb

end SubgroupMuAndOrthogonality

end Papers.arxiv_2312_16431
