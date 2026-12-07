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
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.StaircaseCoupling
public import Papers.arxiv_2312_16431.StaircaseReduction
public import Papers.arxiv_2312_16431.UniversalReduction
public import Papers.arxiv_2312_16431.UniversalWindow
public import Papers.arxiv_2312_16431.WeylGeneratorsA2NA1
public import Papers.arxiv_2312_16431.WeylReviewA2NA1

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Birational Automorphisms $\{\sigma, w, \mu\}$ and Their Group Relations on `RatFuncN K N`

Constructs the genuine birational $K$-algebra automorphisms `muEquiv`, `sigmaEquiv`, and `wEquiv`
on `RatFuncN K N`, establishes their coordinate action formulas matching Sections 2.2 and 3.2
of Nobutaka Nakazono, *"A higher-order generalization of an $A_4^{(1)}$-surface type
$q$-Painlev\'e equation with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$
symmetry"*, `arXiv:2312.16431v3`, identifies $\sigma = \pi^2$ and $w = w_1$, and proves the
group relations $\sigma^\infty = w^2 = \mu^2 = 1$, $\sigma w = w \sigma^{-1}$, $w \mu = \mu w$,
and $\sigma \mu = \mu \sigma$.

## Main declarations

- `muEquiv`, `muEquiv_def`, `muEquiv_symm`, `muEquiv_mul_self`, `muEquiv_sq`, `muEquiv_inv`,
  and coordinate evaluation lemmas on `varA`, `varA0`, `varAFin`, `varAExt`, `varB`, `varC`,
  `varT`, `varQ`, `varEps`, `varF`, `ratG`, `varLambda`.
- `sigmaEquiv`, `sigmaEquiv_def`, `sigmaEquiv_eq_piEquiv_sq`, `wEquiv`, `wEquiv_def`,
  `wEquiv_eq_w1Equiv`, and their coordinate evaluation formulas matching
  `\eqref{eqns:sigma_w_mu_abcq}` and `\eqref{eqns:sigma_w_mu_f}`.
- `not_isOfFinOrder_sigmaEquiv`, `wEquiv_mul_self`, `wEquiv_sq`, `wEquiv_inv`, `wEquiv_symm`,
  `sigmaEquiv_mul_wEquiv`, `wEquiv_mul_muEquiv`, `sigmaEquiv_mul_muEquiv`: the group relations
  `\eqref{eqn:relations_sigma_w_mu}`.

## Source correspondence

- Section 2.2 (`\eqref{eqn:relations_sigma_w_mu}`,
  `\eqref{eqns:sigma_w_mu_abcq}`, `\eqref{eqns:sigma_w_mu_f}`): `muEquiv`, `sigmaEquiv`,
  `wEquiv`, coordinate lemmas, and group relations.
- Section 3.2 (`\eqref{eqn:sigma=pi2_w=w1}`): `sigmaEquiv_eq_piEquiv_sq`, `wEquiv_eq_w1Equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section PolyPairsAndWindowHelpers

variable {K : Type*} [Field K] {N : ℕ}

private noncomputable abbrev symPolyToFrac : MvPolynomial (SymVar N) K →+* RatFuncN K N :=
  algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N)

private def HasPair {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    (φ₁ : MvPolynomial (SymVar N) K →+* L₁) (φ₂ : MvPolynomial (SymVar N) K →+* L₂)
    (x : L₁) (y : L₂) : Prop :=
  ∃ p : MvPolynomial (SymVar N) K × MvPolynomial (SymVar N) K,
    φ₁ p.2 ≠ 0 ∧ φ₁ p.1 / φ₁ p.2 = x ∧ φ₂ p.2 ≠ 0 ∧ φ₂ p.1 / φ₂ p.2 = y

section HasPairOps

variable {L₁ L₂ : Type*} [Field L₁] [Field L₂]
  {φ₁ : MvPolynomial (SymVar N) K →+* L₁} {φ₂ : MvPolynomial (SymVar N) K →+* L₂}

private theorem hp_zero : HasPair φ₁ φ₂ 0 0 := ⟨(0, 1), by simp⟩
private theorem hp_one : HasPair φ₁ φ₂ 1 1 := ⟨(1, 1), by simp⟩
private theorem hp_var (v : SymVar N) :
    HasPair φ₁ φ₂ (φ₁ (MvPolynomial.X v)) (φ₂ (MvPolynomial.X v)) :=
  ⟨(MvPolynomial.X v, 1), by simp⟩
private theorem hp_neg {x : L₁} {y : L₂} (hp : HasPair φ₁ φ₂ x y) : HasPair φ₁ φ₂ (-x) (-y) := by
  rcases hp with ⟨p, h1, rfl, h2, rfl⟩
  exact ⟨(-p.1, p.2), h1, by simp [neg_div], h2, by simp [neg_div]⟩
private theorem hp_add {x₁ x₂ : L₁} {y₁ y₂ : L₂} (hp : HasPair φ₁ φ₂ x₁ y₁)
    (hq : HasPair φ₁ φ₂ x₂ y₂) : HasPair φ₁ φ₂ (x₁ + x₂) (y₁ + y₂) := by
  rcases hp with ⟨p, hp1, rfl, hp2, rfl⟩; rcases hq with ⟨q, hq1, rfl, hq2, rfl⟩
  exact ⟨(p.1 * q.2 + q.1 * p.2, p.2 * q.2), by rw [map_mul]; exact mul_ne_zero hp1 hq1,
    by simp only [map_add, map_mul]; rw [div_add_div _ _ hp1 hq1, mul_comm (φ₁ q.1) _],
    by rw [map_mul]; exact mul_ne_zero hp2 hq2,
    by simp only [map_add, map_mul]; rw [div_add_div _ _ hp2 hq2, mul_comm (φ₂ q.1) _]⟩
private theorem hp_sub {x₁ x₂ : L₁} {y₁ y₂ : L₂} (hp : HasPair φ₁ φ₂ x₁ y₁)
    (hq : HasPair φ₁ φ₂ x₂ y₂) : HasPair φ₁ φ₂ (x₁ - x₂) (y₁ - y₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hp_add hp (hp_neg hq)
private theorem hp_mul {x₁ x₂ : L₁} {y₁ y₂ : L₂} (hp : HasPair φ₁ φ₂ x₁ y₁)
    (hq : HasPair φ₁ φ₂ x₂ y₂) : HasPair φ₁ φ₂ (x₁ * x₂) (y₁ * y₂) := by
  rcases hp with ⟨p, hp1, rfl, hp2, rfl⟩; rcases hq with ⟨q, hq1, rfl, hq2, rfl⟩
  exact ⟨(p.1 * q.1, p.2 * q.2), by rw [map_mul]; exact mul_ne_zero hp1 hq1,
    by simp only [map_mul, div_mul_div_comm], by rw [map_mul]; exact mul_ne_zero hp2 hq2,
    by simp only [map_mul, div_mul_div_comm]⟩
private theorem hp_inv {x : L₁} {y : L₂} (hp : HasPair φ₁ φ₂ x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    HasPair φ₁ φ₂ x⁻¹ y⁻¹ := by
  rcases hp with ⟨p, hp1, hx', hp2, hy'⟩
  exact ⟨(p.2, p.1), fun h0 ↦ hx (by rw [← hx', h0, zero_div]), by simp [← hx'],
    fun h0 ↦ hy (by rw [← hy', h0, zero_div]), by simp [← hy']⟩
private theorem hp_div {x₁ x₂ : L₁} {y₁ y₂ : L₂} (hp : HasPair φ₁ φ₂ x₁ y₁)
    (hq : HasPair φ₁ φ₂ x₂ y₂) (hx : x₂ ≠ 0) (hy : y₂ ≠ 0) :
    HasPair φ₁ φ₂ (x₁ / x₂) (y₁ / y₂) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact hp_mul hp (hp_inv hq hx hy)
private theorem hp_pow {x : L₁} {y : L₂} (hp : HasPair φ₁ φ₂ x y) (n : ℕ) :
    HasPair φ₁ φ₂ (x ^ n) (y ^ n) := by
  rcases hp with ⟨p, hp1, rfl, hp2, rfl⟩
  exact ⟨(p.1 ^ n, p.2 ^ n), by rw [map_pow]; exact pow_ne_zero _ hp1, by simp [div_pow],
    by rw [map_pow]; exact pow_ne_zero _ hp2, by simp [div_pow]⟩
private theorem hp_zpow {x : L₁} {y : L₂} (hp : HasPair φ₁ φ₂ x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ z : ℤ, HasPair φ₁ φ₂ (x ^ z) (y ^ z)
  | (n : ℕ) => by simpa only [zpow_natCast] using hp_pow hp n
  | Int.negSucc n => zpow_negSucc x n ▸ zpow_negSucc y n ▸
      hp_inv (hp_pow hp (n + 1)) (pow_ne_zero _ hx) (pow_ne_zero _ hy)
private theorem hp_finProd : ∀ {m : ℕ} {x : Fin m → L₁} {y : Fin m → L₂},
    (∀ i : Fin m, HasPair φ₁ φ₂ (x i) (y i)) → HasPair φ₁ φ₂ (∏ i : Fin m, x i) (∏ i : Fin m, y i)
  | 0, _, _, _ => by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hp_one
  | _ + 1, _, _, hg => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact hp_mul (hp_finProd fun i ↦ hg i.castSucc) (hg (Fin.last _))
private theorem hp_finSum : ∀ {m : ℕ} {x : Fin m → L₁} {y : Fin m → L₂},
    (∀ i : Fin m, HasPair φ₁ φ₂ (x i) (y i)) → HasPair φ₁ φ₂ (∑ i : Fin m, x i) (∑ i : Fin m, y i)
  | 0, _, _, _ => by simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact hp_zero
  | _ + 1, _, _, hg => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact hp_add (hp_finSum fun i ↦ hg i.castSucc) (hg (Fin.last _))

end HasPairOps

private theorem univV_window_ne_zero (hN : 1 ≤ N) {m : ℤ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ 2 * (N : ℤ) + 1) : univV (K := K) hN m ≠ 0 := by
  have hg : ∀ i : Fin (2 * N), univV (K := K) hN i.1 / univV hN (i.1 + 2) ≠ 0 := fun i ↦ by
    have h1 := ((gfRegular_def _ _ _ _).mp (univGFRegular_ratG (K := K) hN)).1 i
    rwa [← seqRatio_univV hN i, seqRatio_apply, add_sub_cancel_right, add_assoc] at h1
  by_cases hm : m < 2 * (N : ℤ)
  · have h := (div_ne_zero_iff.mp (hg ⟨m.toNat, by omega⟩)).1; rwa [Int.toNat_of_nonneg hm0] at h
  · have h := (div_ne_zero_iff.mp (hg ⟨(m - 2).toNat, by omega⟩)).2
    rwa [show ((m - 2).toNat : ℤ) + 2 = m by omega] at h

private theorem ode1DCe_swap {L : Type*} [Field L] {α : ℤ → L} {γ δ : L} {U V : ℤ → L} {l : ℤ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hα : α (2 * l) ≠ 0) (hU : U (2 * l + 1) ≠ 0)
    (hV : V (2 * l + 1) ≠ 0) (h : ode1DCe α γ δ U V l) : ode1DCe α δ γ V U l := by
  rw [ode1DCe_def] at h ⊢; rw [mul_comm δ γ]
  have := zpow_ne_zero (2 * l) (mul_ne_zero hγ hδ); field_simp at h ⊢; linear_combination -h

private theorem ode1DCo_swap {L : Type*} [Field L] {α : ℤ → L} {γ δ : L} {U V : ℤ → L} {l : ℤ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hα : α (2 * l + 1) ≠ 0) (hU : U (2 * l + 1) ≠ 0)
    (hV : V (2 * l + 1) ≠ 0) (h : ode1DCo α γ δ U V l) : ode1DCo α δ γ V U l := by
  rw [ode1DCo_def] at h ⊢; rw [mul_comm δ γ]
  have := zpow_ne_zero (2 * l) (mul_ne_zero hγ hδ); field_simp at h ⊢; linear_combination -h

private theorem ode1DBo_swap {L : Type*} [Field L] {N : ℕ} {β₀ γ δ : L} {U V : ℤ → L} {l : ℤ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hU : U (2 * l + 2 * (N : ℤ) + 1) ≠ 0)
    (hV : V (2 * l + 2 * (N : ℤ) + 1) ≠ 0) (h : ode1DBo N β₀ γ δ U V l) :
    ode1DBo N β₀ δ γ V U l := by
  rw [ode1DBo_def] at h ⊢; rw [mul_comm δ γ]
  have := zpow_ne_zero (2 * (l + (N : ℤ))) (mul_ne_zero hγ hδ)
  field_simp at h ⊢; linear_combination -h

private theorem univ_eqnsGF_and_denom (hN : 1 ≤ N) :
    EqnsGF N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varEps K N) (varF K N) (ratG hN) ∧
      GFDenomNonzero N (varC K N) (varQ K N) (varEps K N) (varF K N) (ratG hN) := by
  have hf : (fun j : Fin (2 * N) ↦ seqRatio (univU (K := K) hN) (j.1 + 1)) = varF K N :=
    funext fun j ↦ (seqRatio_univU hN _).trans (ratF_natCast hN j)
  have hg : (fun j : Fin (2 * N) ↦ seqRatio (univV (K := K) hN) (j.1 + 1)) = ratG hN :=
    funext (seqRatio_univV hN)
  have hwin := eqnsGF_of_finiteWindow hN (univParams_nonzero (K := K) (N := N))
    (univParams_gamma_ne_delta hN) (fun m _ _ ↦ univU_ne_zero hN m)
    (fun m hm0 hm1 ↦ univV_window_ne_zero hN hm0 hm1) (fun l hl0 hlN ↦ univUV_ode1DCe hN hl0 hlN)
    (fun l hl0 hlN ↦ univUV_ode1DCo hN hl0 hlN) (univUV_ode1DBo_zero hN)
    (by rw [univParams_a, univParams_c, hf]; exact univGFRegular_varF)
  rwa [univParams_a, univParams_b, univParams_c, univParams_q, univParams_γ, univParams_δ,
    mul_div_cancel₀ _ varC_ne_zero, hf, hg] at hwin

private theorem univ_mu_eqnsGF_and_denom (hN : 1 ≤ N) :
    EqnsGF N (varAFin K N) (varB K N) (varEps K N / varC K N) (varQ K N) (varEps K N)
        (ratG hN) (varF K N) ∧
      GFDenomNonzero N (varEps K N / varC K N) (varQ K N) (varEps K N) (ratG hN) (varF K N) := by
  have hc0 : (univParams K N).γ ≠ 0 := by rw [univParams_γ]; exact varC_ne_zero
  have hd0 : (univParams K N).δ ≠ 0 := by
    rw [univParams_δ]; exact div_ne_zero varEps_ne_zero varC_ne_zero
  have hg : (fun j : Fin (2 * N) ↦ seqRatio (univV (K := K) hN) (j.1 + 1)) = ratG hN :=
    funext (seqRatio_univV hN)
  have hf : (fun j : Fin (2 * N) ↦ seqRatio (univU (K := K) hN) (j.1 + 1)) = varF K N :=
    funext fun j ↦ (seqRatio_univU hN _).trans (ratF_natCast hN j)
  have hV : ∀ m, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → univV (K := K) hN m ≠ 0 :=
    fun m hm0 hm1 ↦ univV_window_ne_zero hN hm0 hm1
  have hwin := eqnsGF_of_finiteWindow hN (muParams_nonzero (univParams_nonzero (K := K) (N := N)))
    (by rw [muParams_γ, muParams_δ]; exact (univParams_gamma_ne_delta (K := K) hN).symm)
    hV (fun m _ _ ↦ univU_ne_zero hN m) (fun l hl0 hlN ↦ by
      rw [muParams_α, muParams_γ, muParams_δ]; exact ode1DCe_swap hc0 hd0
        (univParams_α_ne_zero _) (univU_ne_zero hN _) (hV _ (by omega) (by omega))
        (univUV_ode1DCe hN hl0 hlN)) (fun l hl0 hlN ↦ by
      rw [muParams_α, muParams_γ, muParams_δ]; exact ode1DCo_swap hc0 hd0
        (univParams_α_ne_zero _) (univU_ne_zero hN _) (hV _ (by omega) (by omega))
        (univUV_ode1DCo hN hl0 hlN)) (by
      rw [muParams_β₀, muParams_γ, muParams_δ]; exact ode1DBo_swap hc0 hd0
        (univU_ne_zero hN _) (hV _ (by omega) (by omega)) (univUV_ode1DBo_zero hN))
    (by rw [muParams_a, univParams_a, muParams_c, univParams_δ, hg]; exact univGFRegular_ratG hN)
  rwa [muParams_a, muParams_b, muParams_c, muParams_q, muParams_γ, muParams_δ, univParams_a,
    univParams_b, univParams_q, univParams_γ, univParams_δ, div_mul_cancel₀ _ varC_ne_zero, hg,
    hf] at hwin

private theorem eqnsGF_g_zero_eq {L : Type*} [Field L] {N : ℕ} (hN : 1 ≤ N)
    {a : Fin (2 * N + 1) → L} {b c q ε : L} {f g : Fin (2 * N) → L} (hc : c ≠ 0)
    (ha : ∀ i, a i ≠ 0) (hαβ : ε ^ (2 * (N : ℤ) - 3) * c ^ (6 - 4 * (N : ℤ)) ≠
      q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4)
    (hReg : GFRegular N a c f) (hDen : GFDenomNonzero N c q ε f g)
    (hGF : EqnsGF N a b c q ε f g) :
    let L₁ := 1 - f ⟨0, by omega⟩ / (a ⟨1, by omega⟩ ^ (2 * N + 1) * c ^ 2)
    let S := g1RhsSum N a b c q f; let α₁ := ε ^ (2 * (N : ℤ) - 3) * c ^ (6 - 4 * (N : ℤ))
    let β₁ := q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4
    (L₁ * α₁ + S * β₁ ≠ 0) ∧ g ⟨0, by omega⟩ = (L₁ + S) * f ⟨0, by omega⟩ / (L₁ * α₁ + S * β₁) :=
    by
  intro L₁ S α₁ β₁; have h0 : 0 < 2 * N := by omega
  have hGF' := (eqnsGF_def N a b c q ε f g).mp hGF; have hReg' := (gfRegular_def N a c f).mp hReg
  have h1 := (g1FEq_def N a b c q ε f g).mp hGF'.1 h0
  have hlin : (L₁ * α₁ + S * β₁) * g ⟨0, h0⟩ = (L₁ + S) * f ⟨0, h0⟩ := by
    rw [← mul_div_assoc, add_eq_zero_iff_eq_neg,
      div_eq_iff (((gfDenomNonzero_def N c q ε f g).mp hDen).1 h0)] at h1; linear_combination -h1
  have hL_ne : L₁ ≠ 0 := by
    dsimp only [L₁]; rw [one_sub_div (mul_ne_zero (pow_ne_zero _ (ha _)) (pow_ne_zero _ hc))]
    exact div_ne_zero (hReg'.2 ⟨0, hN⟩).1 (mul_ne_zero (pow_ne_zero _ (ha _)) (pow_ne_zero _ hc))
  have hcoef_ne : L₁ * α₁ + S * β₁ ≠ 0 := fun hc0 ↦ by
    have hid : (L₁ * α₁ + S * β₁) * (f ⟨0, h0⟩ - β₁ * g ⟨0, h0⟩) =
        L₁ * (α₁ - β₁) * f ⟨0, h0⟩ := by linear_combination -β₁ * hlin
    rw [hc0, zero_mul] at hid
    exact mul_ne_zero (mul_ne_zero hL_ne (sub_ne_zero.mpr hαβ)) (hReg'.1 ⟨0, h0⟩) hid.symm
  exact ⟨hcoef_ne, eq_div_of_mul_eq hcoef_ne (by rw [mul_comm]; exact hlin)⟩

private theorem eqnsGF_g_odd_succ_eq {L : Type*} [Field L] {N : ℕ} (hN : 1 ≤ N)
    {a : Fin (2 * N + 1) → L} {b c q ε : L} {f g : Fin (2 * N) → L}
    (hε : ε ≠ 0) (hqp : q ^ (2 * N + 1) = ε ^ (1 - 2 * (N : ℤ)))
    (hReg : GFRegular N a c f) (hDen : GFDenomNonzero N c q ε f g)
    (hGF : EqnsGF N a b c q ε f g) (k : ℕ) (hk : k + 1 < N) :
    let Un := (ε ^ 2 * f ⟨2 * k, by omega⟩ - c ^ 4 * g ⟨2 * k, by omega⟩) *
      (a ⟨2 * k + 3, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k + 2, by omega⟩)
    let Df := f ⟨2 * k + 1, by omega⟩ * (a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 -
      f ⟨2 * k, by omega⟩)
    let Rr :=
      ε ^ 2 * a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) * a ⟨2 * k + 3, by omega⟩ ^ (2 * N + 1)
    (Un + Rr * Df * c ^ 4 ≠ 0) ∧
      g ⟨2 * (k + 1), by omega⟩ = Rr * Df * ε ^ 2 * f ⟨2 * k + 2, by omega⟩ /
        (Un + Rr * Df * c ^ 4) := by
  intro Un Df Rr; have h0 : 0 < 2 * N := by omega
  have hGF' := (eqnsGF_def N a b c q ε f g).mp hGF; have hReg' := (gfRegular_def N a c f).mp hReg
  have hDen' := (gfDenomNonzero_def N c q ε f g).mp hDen
  have hod := (gOddFEq_def N a c ε f g ⟨k, by omega⟩).mp (hGF'.2.1 ⟨k, by omega⟩)
  set gp := g ⟨2 * k, by omega⟩; set gn := g ⟨2 * k + 2, by omega⟩
  have hDf_ne : Df ≠ 0 := mul_ne_zero (hReg'.1 _) (hReg'.2 ⟨k, by omega⟩).1
  have hdn_ne : ε ^ 2 * f ⟨2 * k + 2, by omega⟩ - c ^ 4 * gn ≠ 0 := hDen'.2 ⟨k, by omega⟩
  have hdp_ne : ε ^ 2 * f ⟨2 * k, by omega⟩ - c ^ 4 * gp ≠ 0 := by
    by_cases hk0 : k = 0
    · subst hk0; intro h00; apply hDen'.1 h0
      rw [show q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) = (ε ^ 2)⁻¹ by rw [hqp, ← zpow_add₀ hε,
        show (1 - 2 * (N : ℤ)) + (2 * (N : ℤ) - 3) = -2 by ring, zpow_neg, zpow_ofNat]]
      field_simp; linear_combination h00
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      dsimp only [gp]; simpa [Nat.mul_add] using hDen'.2 ⟨m, by omega⟩
  have hUn_ne : Un ≠ 0 := mul_ne_zero hdp_ne (hReg'.2 ⟨k + 1, hk⟩).1
  have hod' : gn * Un / (Df * (ε ^ 2 * f ⟨2 * k + 2, by omega⟩ - c ^ 4 * gn)) = Rr := by
    dsimp only [Rr]; rw [← hod]
    exact congrArg₂ (· / ·) (by dsimp [Un]; ring) (by dsimp [Df]; ring)
  rw [div_eq_iff (mul_ne_zero hDf_ne hdn_ne)] at hod'
  have hcoef_ne : Un + Rr * Df * c ^ 4 ≠ 0 := fun hc0 ↦ by
    have hid : (Un + Rr * Df * c ^ 4) * (ε ^ 2 * f ⟨2 * k + 2, by omega⟩ - c ^ 4 * gn) =
        Un * ε ^ 2 * f ⟨2 * k + 2, by omega⟩ := by linear_combination -c ^ 4 * hod'
    rw [hc0, zero_mul] at hid
    exact mul_ne_zero (mul_ne_zero hUn_ne (pow_ne_zero 2 hε)) (hReg'.1 _) hid.symm
  exact ⟨hcoef_ne, eq_div_of_mul_eq hcoef_ne (by
    have hgn : g ⟨2 * (k + 1), by omega⟩ = gn := rfl; rw [hgn]; linear_combination hod')⟩

private theorem eqnsGF_g_even_eq {L : Type*} [Field L] {N : ℕ}
    {a : Fin (2 * N + 1) → L} {b c q ε : L} {f g : Fin (2 * N) → L} (hε : ε ≠ 0)
    (ha : ∀ i, a i ≠ 0) (hReg : GFRegular N a c f) (hGF : EqnsGF N a b c q ε f g)
    (k : ℕ) (hk : k < N) :
    let De := (1 - a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) * c ^ 2 * f ⟨2 * k + 1, by omega⟩) *
      (a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k, by omega⟩)
    let M := ε ^ 2 * a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) - c ^ 2 * g ⟨2 * k, by omega⟩
    M ≠ 0 ∧ g ⟨2 * k + 1, by omega⟩ =
      (c ^ 2 - ε ^ 2 * De / M) / (ε ^ 2 * a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1)) := by
  intro De M
  have hGF' := (eqnsGF_def N a b c q ε f g).mp hGF; have hReg' := (gfRegular_def N a c f).mp hReg
  have hev := (gEvenFEq_def N a c ε f g ⟨k, hk⟩).mp (hGF'.2.2 ⟨k, hk⟩)
  have hDe_ne : De ≠ 0 := mul_ne_zero (hReg'.2 ⟨k, hk⟩).2 (hReg'.2 ⟨k, hk⟩).1
  change (c ^ 2 - ε ^ 2 * a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) * g ⟨2 * k + 1, by omega⟩) *
    M / De = ε ^ 2 at hev
  rw [div_eq_iff hDe_ne] at hev
  have hM_ne : M ≠ 0 := fun hM0 ↦ by
    rw [hM0, mul_zero] at hev; exact mul_ne_zero (pow_ne_zero 2 hε) hDe_ne hev.symm
  refine ⟨hM_ne, eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hε) (pow_ne_zero _ (ha _))) ?_⟩
  apply (mul_left_inj' hM_ne).mp; rw [sub_mul, div_mul_cancel₀ _ hM_ne]; linear_combination -hev

end PolyPairsAndWindowHelpers

section MuAutomorphism

variable {K : Type*} [Field K] {N : ℕ}

private noncomputable def muVals (hN : 1 ≤ N) : SymVar N → RatFuncN K N
  | SymVar.a i => varA K N i | SymVar.b => varB K N
  | SymVar.c => varEps K N / varC K N | SymVar.t => varT K N | SymVar.f i => ratG hN i

private abbrev MuPair (hN : 1 ≤ N) (x y : RatFuncN K N) : Prop :=
  HasPair (symPolyToFrac (K := K) (N := N)) (RatFunc.mvEvalHom (muVals hN)) x y

private theorem mu_pe_var (hN : 1 ≤ N) (v : SymVar N) :
    MuPair hN (RatFunc.mvX K v) (muVals hN v) := by
  simpa [MuPair, RatFunc.mvX_def] using
    hp_var (φ₁ := symPolyToFrac (K := K) (N := N)) (φ₂ := RatFunc.mvEvalHom (muVals hN)) v
private theorem mu_pe_varQ (hN : 1 ≤ N) : MuPair hN (varQ K N) (varQ K N) :=
  hp_zpow (mu_pe_var hN SymVar.t) varT_ne_zero varT_ne_zero _
private theorem mu_pe_varEps (hN : 1 ≤ N) : MuPair hN (varEps K N) (varEps K N) :=
  hp_zpow (mu_pe_var hN SymVar.t) varT_ne_zero varT_ne_zero _
private theorem mu_pe_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    MuPair hN (varAFin K N j) (varAFin K N j) := by
  refine Fin.cases ?_ (fun i ↦ mu_pe_var hN (SymVar.a i)) j
  have hp : (∏ i : Fin (2 * N), varA K N i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ varA_ne_zero i
  exact hp_div (mu_pe_varQ hN) (hp_finProd fun i ↦ mu_pe_var hN (SymVar.a i)) hp hp

private theorem mu_pe_g1RhsSum (hN : 1 ≤ N) :
    MuPair hN (g1RhsSum N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varF K N))
      (g1RhsSum N (varAFin K N) (varB K N) (varEps K N / varC K N) (varQ K N) (ratG hN)) := by
  have hc₁ : varC K N ≠ 0 := varC_ne_zero
  have hc₂ : varEps K N / varC K N ≠ 0 := div_ne_zero varEps_ne_zero hc₁
  have hg_ne : ∀ i, ratG (K := K) hN i ≠ 0 :=
    ((gfRegular_def _ _ _ _).mp (univGFRegular_ratG hN)).1
  have hpa := mu_pe_varAFin (K := K) hN; have hpq := mu_pe_varQ (K := K) hN
  have hpc : MuPair hN (varC K N) (varEps K N / varC K N) := mu_pe_var (K := K) hN SymVar.c
  have hpb : MuPair hN (varB K N) (varB K N) := mu_pe_var (K := K) hN SymVar.b
  have hpf : ∀ i, MuPair hN (varF K N i) (ratG hN i) := fun i ↦ mu_pe_var hN (SymVar.f i)
  rw [g1RhsSum_def, g1RhsSum_def]; refine hp_add (hp_finSum fun k ↦ ?_) (hp_mul ?_ (hp_add ?_ ?_))
  · refine hp_mul (hp_div (hp_finProd fun i ↦ hpf _) (hp_mul (hp_mul
      (hp_finProd fun i ↦ hp_pow (hpa _) _) (hp_pow hpc _)) (hp_finProd fun i ↦ hpf _)) ?_ ?_)
      (hp_sub hp_one (hp_div (hpf _) (hp_mul (hp_pow (hpa _) _) (hp_pow hpc 2)) ?_ ?_)) <;>
      simp [Finset.prod_ne_zero_iff, varAFin_ne_zero, varF_ne_zero, hg_ne, hc₁, hc₂]
  · refine hp_div (hp_pow (hpa 0) _)
      (hp_mul (hp_mul (hp_pow hpq _) (hp_pow hpc _)) (hp_finProd fun i ↦ hpf _)) ?_ ?_ <;>
      simp [Finset.prod_ne_zero_iff, varQ_ne_zero, varF_ne_zero, hg_ne, hc₁, hc₂]
  · refine hp_div (hp_mul (hp_mul (hp_pow hpq _) hpb) hpc)
      (hp_finProd fun i ↦ hp_pow (hpa _) _) ?_ ?_ <;>
      simp [Finset.prod_ne_zero_iff, varAFin_ne_zero]
  · exact hp_finProd fun i ↦ hpf _

private theorem mu_pe_ratG_even (hN : 1 ≤ N) : ∀ (k : ℕ) (hk : k < N),
    MuPair hN (ratG hN ⟨2 * k, by omega⟩) (varF K N ⟨2 * k, by omega⟩) := by
  have hc₁ : varC K N ≠ 0 := varC_ne_zero
  have hc₂ : varEps K N / varC K N ≠ 0 := div_ne_zero varEps_ne_zero hc₁
  have hqp := (univParams K N).q_pow_eq_eps_zpow
  simp only [univParams_q, univParams_γ, univParams_δ, mul_div_cancel₀ _ hc₁] at hqp
  have hGF₁ := univ_eqnsGF_and_denom (K := K) hN
  have hGF₂ := univ_mu_eqnsGF_and_denom (K := K) hN
  have hpa := mu_pe_varAFin (K := K) hN; have hpe := mu_pe_varEps (K := K) hN
  have hpq := mu_pe_varQ (K := K) hN
  have hpc : MuPair hN (varC K N) (varEps K N / varC K N) := mu_pe_var (K := K) hN SymVar.c
  have hpf : ∀ i, MuPair hN (varF K N i) (ratG hN i) := fun i ↦ mu_pe_var hN (SymVar.f i)
  intro k hk; induction k with
  | zero =>
    have hg₁ := eqnsGF_g_zero_eq hN hc₁ varAFin_ne_zero (univ_hαβ hN).1
      univGFRegular_varF hGF₁.2 hGF₁.1
    have hg₂ := eqnsGF_g_zero_eq hN hc₂ varAFin_ne_zero (univ_hαβ hN).2
      (univGFRegular_ratG hN) hGF₂.2 hGF₂.1; dsimp only at hg₁ hg₂
    have hL₁ := hp_sub hp_one (hp_div (hpf ⟨0, by omega⟩) (hp_mul (hp_pow (hpa ⟨1, by omega⟩)
      (2 * N + 1)) (hp_pow hpc 2)) (mul_ne_zero (pow_ne_zero _ (varAFin_ne_zero _))
      (pow_ne_zero 2 hc₁)) (mul_ne_zero (pow_ne_zero _ (varAFin_ne_zero _)) (pow_ne_zero 2 hc₂)))
    have hp := hp_div (hp_mul (hp_add hL₁ (mu_pe_g1RhsSum hN)) (hpf ⟨0, by omega⟩)) (hp_add
      (hp_mul hL₁ (hp_mul (hp_zpow hpe varEps_ne_zero varEps_ne_zero _) (hp_zpow hpc hc₁ hc₂ _)))
      (hp_mul (mu_pe_g1RhsSum hN) (hp_mul (hp_mul (hp_pow hpq _) (hp_zpow hpe varEps_ne_zero
        varEps_ne_zero _)) (hp_pow hpc 4)))) hg₁.1 hg₂.1
    rwa [← hg₁.2, ← hg₂.2] at hp
  | succ k ih =>
    have hg₁ := eqnsGF_g_odd_succ_eq hN varEps_ne_zero hqp univGFRegular_varF hGF₁.2 hGF₁.1 k hk
    have hg₂ := eqnsGF_g_odd_succ_eq hN varEps_ne_zero hqp (univGFRegular_ratG hN) hGF₂.2
      hGF₂.1 k hk; dsimp only at hg₁ hg₂
    have hUn := hp_mul (hp_sub (hp_mul (hp_pow hpe 2) (hpf ⟨2 * k, by omega⟩))
      (hp_mul (hp_pow hpc 4) (ih (by omega)))) (hp_sub (hp_mul (hp_pow
      (hpa ⟨2 * k + 3, by omega⟩) (2 * N + 1)) (hp_pow hpc 2)) (hpf ⟨2 * k + 2, by omega⟩))
    have hDf := hp_mul (hpf ⟨2 * k + 1, by omega⟩) (hp_sub (hp_mul (hp_pow
      (hpa ⟨2 * k + 1, by omega⟩) (2 * N + 1)) (hp_pow hpc 2)) (hpf ⟨2 * k, by omega⟩))
    have hRr := hp_mul (hp_mul (hp_pow hpe 2) (hp_pow (hpa ⟨2 * k + 2, by omega⟩) (2 * N + 1)))
      (hp_pow (hpa ⟨2 * k + 3, by omega⟩) (2 * N + 1))
    have hp := hp_div (hp_mul (hp_mul (hp_mul hRr hDf) (hp_pow hpe 2)) (hpf ⟨2 * k + 2,
      by omega⟩)) (hp_add hUn (hp_mul (hp_mul hRr hDf) (hp_pow hpc 4))) hg₁.1 hg₂.1
    rwa [← hg₁.2, ← hg₂.2] at hp

private theorem mu_pe_ratG_odd (hN : 1 ≤ N) (k : ℕ) (hk : k < N) :
    MuPair hN (ratG hN ⟨2 * k + 1, by omega⟩) (varF K N ⟨2 * k + 1, by omega⟩) := by
  have hGF₁ := univ_eqnsGF_and_denom (K := K) hN
  have hGF₂ := univ_mu_eqnsGF_and_denom (K := K) hN
  have hpa := mu_pe_varAFin (K := K) hN; have hpe := mu_pe_varEps (K := K) hN
  have hpc : MuPair hN (varC K N) (varEps K N / varC K N) := mu_pe_var (K := K) hN SymVar.c
  have hpf : ∀ i, MuPair hN (varF K N i) (ratG hN i) := fun i ↦ mu_pe_var hN (SymVar.f i)
  have hg₁ := eqnsGF_g_even_eq varEps_ne_zero varAFin_ne_zero univGFRegular_varF hGF₁.1 k hk
  have hg₂ := eqnsGF_g_even_eq varEps_ne_zero varAFin_ne_zero (univGFRegular_ratG hN) hGF₂.1 k hk
  dsimp only at hg₁ hg₂
  have hDe := hp_mul (hp_sub hp_one (hp_mul (hp_mul (hp_pow (hpa ⟨2 * k + 2, by omega⟩)
      (2 * N + 1)) (hp_pow hpc 2)) (hpf ⟨2 * k + 1, by omega⟩))) (hp_sub (hp_mul (hp_pow
    (hpa ⟨2 * k + 1, by omega⟩) (2 * N + 1)) (hp_pow hpc 2)) (hpf ⟨2 * k, by omega⟩))
  have hM := hp_sub (hp_mul (hp_pow hpe 2) (hp_pow (hpa ⟨2 * k + 1, by omega⟩) (2 * N + 1)))
    (hp_mul (hp_pow hpc 2) (mu_pe_ratG_even hN k hk))
  have hden := mul_ne_zero (pow_ne_zero 2 (varEps_ne_zero (K := K) (N := N)))
    (pow_ne_zero (2 * N + 1) (varAFin_ne_zero (K := K) ⟨2 * k + 2, by omega⟩))
  have hp := hp_div (hp_sub (hp_pow hpc 2) (hp_div (hp_mul (hp_pow hpe 2) hDe) hM hg₁.1 hg₂.1))
    (hp_mul (hp_pow hpe 2) (hp_pow (hpa ⟨2 * k + 2, by omega⟩) (2 * N + 1))) hden hden
  rwa [← hg₁.2, ← hg₂.2] at hp

private theorem muPair_eval (hN : 1 ≤ N) (v : SymVar N) :
    MuPair hN (muVals hN v) (RatFunc.mvX K v) := by
  cases v with
  | a i => exact mu_pe_var hN (SymVar.a i)
  | b => exact mu_pe_var hN SymVar.b
  | c =>
    have hc₁ : varC K N ≠ 0 := varC_ne_zero
    have hdiv := hp_div (mu_pe_varEps (K := K) hN) (mu_pe_var (K := K) hN SymVar.c) hc₁
      (div_ne_zero varEps_ne_zero hc₁)
    change MuPair hN (varEps K N / varC K N) (varEps K N / (varEps K N / varC K N)) at hdiv
    rwa [div_div_eq_mul_div, mul_div_cancel_left₀ _ (varEps_ne_zero (K := K) (N := N))] at hdiv
  | t => exact mu_pe_var hN SymVar.t
  | f i =>
    dsimp only [muVals]; by_cases hi : Even i.1
    · have hp := mu_pe_ratG_even (K := K) hN (i.1 / 2) (by omega)
      rwa [show (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * N)) = i from
        Fin.ext (by dsimp only; have := Nat.even_iff.mp hi; omega)] at hp
    · have hp := mu_pe_ratG_odd (K := K) hN (i.1 / 2) (by omega)
      rwa [show (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * N)) = i from
        Fin.ext (by dsimp only; have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hi); omega)] at hp

/-- Birational $K$-algebra involution $\mu$ on `RatFuncN K N`. -/
noncomputable def muEquiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  let p := fun v ↦ Classical.choose (muPair_eval (K := K) hN v)
  let hp := fun v ↦ Classical.choose_spec (muPair_eval (K := K) hN v)
  RatFunc.mvRatFuncAlgEquiv (muVals hN) (muVals hN) (fun v ↦ (p v).1) (fun v ↦ (p v).2)
    (fun v ↦ (p v).1) (fun v ↦ (p v).2) (fun v ↦ (hp v).2.1.symm) (fun v ↦ (hp v).2.1.symm)
    (fun v ↦ (hp v).2.2.1) (fun v ↦ (hp v).2.2.1) (fun v ↦ (hp v).2.2.2) (fun v ↦ (hp v).2.2.2)

private theorem muEquiv_mvX (hN : 1 ≤ N) (v : SymVar N) :
    muEquiv (K := K) hN (RatFunc.mvX K v) = muVals hN v :=
  RatFunc.mvRatFuncAlgEquiv_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v

/-- Coordinate characterization of `muEquiv`. -/
theorem muEquiv_def (hN : 1 ≤ N) :
    (∀ i : Fin (2 * N), muEquiv (K := K) hN (varA K N i) = varA K N i) ∧
      muEquiv (K := K) hN (varB K N) = varB K N ∧
      muEquiv (K := K) hN (varC K N) = varEps K N / varC K N ∧
      muEquiv (K := K) hN (varT K N) = varT K N ∧
      ∀ i : Fin (2 * N), muEquiv (K := K) hN (varF K N i) = ratG hN i :=
  ⟨fun i ↦ muEquiv_mvX hN (SymVar.a i), muEquiv_mvX hN SymVar.b,
    muEquiv_mvX hN SymVar.c, muEquiv_mvX hN SymVar.t, fun i ↦ muEquiv_mvX hN (SymVar.f i)⟩

/-- `muEquiv` is self-inverse as an `AlgEquiv`. -/
@[simp] theorem muEquiv_symm (hN : 1 ≤ N) : (muEquiv (K := K) hN).symm = muEquiv hN :=
  RatFunc.mvRatFunc_algEquiv_ext fun v ↦
    (RatFunc.mvRatFuncAlgEquiv_symm_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v).trans
      (muEquiv_mvX hN v).symm
/-- `muEquiv` is an involution under multiplication. -/
@[simp] theorem muEquiv_mul_self (hN : 1 ≤ N) : muEquiv (K := K) hN * muEquiv hN = 1 := by
  ext x; nth_rw 1 [← muEquiv_symm hN]; exact (muEquiv hN).symm_apply_apply x
/-- `muEquiv` squares to $1$. -/
@[simp] theorem muEquiv_sq (hN : 1 ≤ N) : muEquiv (K := K) hN ^ 2 = 1 := by
  rw [sq, muEquiv_mul_self]
/-- Inverse of `muEquiv` equals itself. -/
@[simp] theorem muEquiv_inv (hN : 1 ≤ N) : (muEquiv (K := K) hN)⁻¹ = muEquiv hN :=
  inv_eq_iff_mul_eq_one.mpr (muEquiv_mul_self hN)

/-- Coordinate action of `muEquiv` on `varA`. -/
@[simp] theorem muEquiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    muEquiv (K := K) hN (varA K N i) = varA K N i := muEquiv_mvX hN (SymVar.a i)
/-- Coordinate action of `muEquiv` on `varB`. -/
@[simp] theorem muEquiv_varB (hN : 1 ≤ N) :
    muEquiv (K := K) hN (varB K N) = varB K N := muEquiv_mvX hN SymVar.b
/-- Coordinate action of `muEquiv` on `varC`. -/
@[simp] theorem muEquiv_varC (hN : 1 ≤ N) :
    muEquiv (K := K) hN (varC K N) = varEps K N / varC K N := muEquiv_mvX hN SymVar.c
/-- Coordinate action of `muEquiv` on `varT`. -/
@[simp] theorem muEquiv_varT (hN : 1 ≤ N) :
    muEquiv (K := K) hN (varT K N) = varT K N := muEquiv_mvX hN SymVar.t
/-- Coordinate action of `muEquiv` on `varQ`. -/
@[simp] theorem muEquiv_varQ (hN : 1 ≤ N) : muEquiv (K := K) hN (varQ K N) = varQ K N := by
  rw [show varQ K N = varT K N ^ (2 * (N : ℤ) - 1) from rfl, map_zpow₀, muEquiv_varT]
/-- Coordinate action of `muEquiv` on `varEps`. -/
@[simp] theorem muEquiv_varEps (hN : 1 ≤ N) : muEquiv (K := K) hN (varEps K N) = varEps K N := by
  rw [show varEps K N = varT K N ^ (-(2 * (N : ℤ) + 1)) from rfl, map_zpow₀, muEquiv_varT]
/-- Coordinate action of `muEquiv` on `varA0`. -/
@[simp] theorem muEquiv_varA0 (hN : 1 ≤ N) : muEquiv (K := K) hN (varA0 K N) = varA0 K N := by
  rw [show varA0 K N = varQ K N / ∏ i : Fin (2 * N), varA K N i from rfl, map_div₀,
    muEquiv_varQ, map_prod]; simp
/-- Coordinate action of `muEquiv` on `varAFin`. -/
@[simp] theorem muEquiv_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    muEquiv (K := K) hN (varAFin K N j) = varAFin K N j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
/-- Coordinate action of `muEquiv` on `varAExt`. -/
@[simp] theorem muEquiv_varAExt (hN : 1 ≤ N) (l : ℤ) : muEquiv (K := K) hN (varAExt K N l) =
    varAExt K N l := by rw [varAExt_eq_varAFin_zmod, muEquiv_varAFin]
/-- Coordinate action of `muEquiv` on `varF`. -/
@[simp] theorem muEquiv_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    muEquiv (K := K) hN (varF K N i) = ratG hN i := muEquiv_mvX hN (SymVar.f i)
/-- Coordinate action of `muEquiv` on `ratG`. -/
@[simp] theorem muEquiv_ratG (hN : 1 ≤ N) (i : Fin (2 * N)) : muEquiv (K := K) hN (ratG hN i) =
    varF K N i := by rw [← muEquiv_varF hN i, ← AlgEquiv.mul_apply, muEquiv_mul_self]; rfl
/-- Coordinate action of `muEquiv` on `varLambda`. -/
@[simp] theorem muEquiv_varLambda (hN : 1 ≤ N) (l : ℤ) :
    muEquiv (K := K) hN (varLambda K N l) = deltaSeq (varC K N) (varEps K N) l := by
  change muEquiv hN (gammaSeq (varC K N) l) = _; by_cases hl : Even l
  · rw [gammaSeq_even hl, muEquiv_varC, deltaSeq_even hl]
  · rw [gammaSeq_odd hl, map_inv₀, muEquiv_varC, inv_div, deltaSeq_odd hl]

end MuAutomorphism

section SigmaAndWAutomorphisms

variable {K : Type*} [Field K] {N : ℕ}

/-- Birational $K$-algebra automorphism $\sigma = \pi^2$ on `RatFuncN K N`. -/
noncomputable def sigmaEquiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N := piEquiv hN ^ 2
/-- Birational $K$-algebra automorphism $w = w_1$ on `RatFuncN K N`. -/
noncomputable def wEquiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N := w1Equiv hN
/-- Definitional identification $\sigma = \pi^2$. -/
theorem sigmaEquiv_def (hN : 1 ≤ N) : sigmaEquiv (K := K) hN = piEquiv hN ^ 2 := by rfl
/-- Identification $\sigma = \pi^2$ (`\eqref{eqn:sigma=pi2_w=w1}`). -/
theorem sigmaEquiv_eq_piEquiv_sq (hN : 1 ≤ N) : sigmaEquiv (K := K) hN = piEquiv hN ^ 2 := by rfl
/-- Definitional identification $w = w_1$. -/
theorem wEquiv_def (hN : 1 ≤ N) : wEquiv (K := K) hN = w1Equiv hN := by rfl
/-- Identification $w = w_1$ (`\eqref{eqn:sigma=pi2_w=w1}`). -/
theorem wEquiv_eq_w1Equiv (hN : 1 ≤ N) : wEquiv (K := K) hN = w1Equiv hN := by rfl

/-- Coordinate action of `sigmaEquiv` on `varAExt`. -/
@[simp] theorem sigmaEquiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    sigmaEquiv (K := K) hN (varAExt K N l) = varAExt K N (l + 2) := by
  rw [sigmaEquiv_def, sq, AlgEquiv.mul_apply, piEquiv_varAExt, piEquiv_varAExt, add_assoc]
  norm_num
/-- Coordinate action of `sigmaEquiv` on `varAFin`. -/
@[simp] theorem sigmaEquiv_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) : sigmaEquiv (K := K) hN
    (varAFin K N j) = varAExt K N (j.1 + 2) := by rw [varAFin_eq_varAExt, sigmaEquiv_varAExt]
/-- Coordinate action of `sigmaEquiv` on `varA0`. -/
@[simp] theorem sigmaEquiv_varA0 (hN : 1 ≤ N) :
    sigmaEquiv (K := K) hN (varA0 K N) = varA K N ⟨1, by omega⟩ := by
  rw [← varAExt_zero, sigmaEquiv_varAExt, zero_add]
  simpa using varAExt_succ_nat (K := K) (N := N) ⟨1, by omega⟩
/-- Coordinate action of `sigmaEquiv` on `varA`. -/
@[simp] theorem sigmaEquiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sigmaEquiv (K := K) hN (varA K N i) = varAExt K N (i.1 + 3) := by
  rw [← varAExt_succ_nat i, sigmaEquiv_varAExt]; congr 1
/-- Coordinate action of `sigmaEquiv` on `varB`. -/
@[simp] theorem sigmaEquiv_varB (hN : 1 ≤ N) :
    sigmaEquiv (K := K) hN (varB K N) = varQ K N ^ 2 * varB K N := by
  rw [sigmaEquiv_def, sq, AlgEquiv.mul_apply, piEquiv_varB, map_mul, piEquiv_varQ, piEquiv_varB]
  ring
/-- Coordinate action of `sigmaEquiv` on `varC`. -/
@[simp] theorem sigmaEquiv_varC (hN : 1 ≤ N) : sigmaEquiv (K := K) hN (varC K N) = varC K N := by
  rw [sigmaEquiv_def, sq, AlgEquiv.mul_apply, piEquiv_varC, map_inv₀, piEquiv_varC, inv_inv]
/-- Coordinate action of `sigmaEquiv` on `varT`. -/
@[simp] theorem sigmaEquiv_varT (hN : 1 ≤ N) : sigmaEquiv (K := K) hN (varT K N) = varT K N := by
  rw [sigmaEquiv_def, sq, AlgEquiv.mul_apply, piEquiv_varT, piEquiv_varT]
/-- Coordinate action of `sigmaEquiv` on `varQ`. -/
@[simp] theorem sigmaEquiv_varQ (hN : 1 ≤ N) : sigmaEquiv (K := K) hN (varQ K N) = varQ K N := by
  rw [sigmaEquiv_def, sq, AlgEquiv.mul_apply, piEquiv_varQ, piEquiv_varQ]
/-- Coordinate action of `sigmaEquiv` on `varEps`. -/
@[simp] theorem sigmaEquiv_varEps (hN : 1 ≤ N) : sigmaEquiv (K := K) hN (varEps K N) =
    varEps K N := by rw [sigmaEquiv_def, sq, AlgEquiv.mul_apply, piEquiv_varEps, piEquiv_varEps]
/-- Coordinate action of `sigmaEquiv` on `varLambda`. -/
@[simp] theorem sigmaEquiv_varLambda (hN : 1 ≤ N) (l : ℤ) : sigmaEquiv (K := K) hN
    (varLambda K N l) = varLambda K N l := by
  rw [sigmaEquiv_def, sq, AlgEquiv.mul_apply, piEquiv_varLambda, map_inv₀, piEquiv_varLambda,
    inv_inv]
/-- Coordinate action of `sigmaEquiv` on `ratF`. -/
@[simp] theorem sigmaEquiv_ratF (hN : 1 ≤ N) (l : ℤ) :
    sigmaEquiv (K := K) hN (ratF hN l) = ratF hN (l + 2) := by
  rw [sigmaEquiv_def, sq, AlgEquiv.mul_apply, piEquiv_ratF, piEquiv_ratF]; congr 1; ring
/-- Coordinate action of `sigmaEquiv` on `varF`. -/
@[simp] theorem sigmaEquiv_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sigmaEquiv (K := K) hN (varF K N i) = ratF hN (i.1 + 3) := by
  rw [← ratF_natCast hN i, sigmaEquiv_ratF]; congr 1

/-- Coordinate action of `wEquiv` on `varAExt`. -/
@[simp] theorem wEquiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    wEquiv (K := K) hN (varAExt K N l) = (varAExt K N (-l))⁻¹ := w1Equiv_varAExt hN l
/-- Coordinate action of `wEquiv` on `varAFin`. -/
@[simp] theorem wEquiv_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    wEquiv (K := K) hN (varAFin K N j) = (varAExt K N (2 * (N : ℤ) + 1 - j.1))⁻¹ := by
  rw [wEquiv_def, w1Equiv_varAFin, ← varAExt_add_period (-(j.1 : ℤ)), neg_add_eq_sub]
/-- Coordinate action of `wEquiv` on `varA0`. -/
@[simp] theorem wEquiv_varA0 (hN : 1 ≤ N) :
    wEquiv (K := K) hN (varA0 K N) = (varA0 K N)⁻¹ := w1Equiv_varA0 hN
/-- Coordinate action of `wEquiv` on `varA`. -/
@[simp] theorem wEquiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    wEquiv (K := K) hN (varA K N i) = (varA K N (Fin.rev i))⁻¹ := w1Equiv_varA hN i
/-- Coordinate action of `wEquiv` on `varB`. -/
@[simp] theorem wEquiv_varB (hN : 1 ≤ N) :
    wEquiv (K := K) hN (varB K N) = varQ K N ^ (2 * N + 1) * varB K N := w1Equiv_varB hN
/-- Coordinate action of `wEquiv` on `varC`. -/
@[simp] theorem wEquiv_varC (hN : 1 ≤ N) :
    wEquiv (K := K) hN (varC K N) = (varC K N)⁻¹ := w1Equiv_varC hN
/-- Coordinate action of `wEquiv` on `varT`. -/
@[simp] theorem wEquiv_varT (hN : 1 ≤ N) :
    wEquiv (K := K) hN (varT K N) = (varT K N)⁻¹ := w1Equiv_varT hN
/-- Coordinate action of `wEquiv` on `varQ`. -/
@[simp] theorem wEquiv_varQ (hN : 1 ≤ N) :
    wEquiv (K := K) hN (varQ K N) = (varQ K N)⁻¹ := w1Equiv_varQ hN
/-- Coordinate action of `wEquiv` on `varEps`. -/
@[simp] theorem wEquiv_varEps (hN : 1 ≤ N) :
    wEquiv (K := K) hN (varEps K N) = (varEps K N)⁻¹ := w1Equiv_varEps hN
/-- Coordinate action of `wEquiv` on `varLambda`. -/
@[simp] theorem wEquiv_varLambda (hN : 1 ≤ N) (l : ℤ) :
    wEquiv (K := K) hN (varLambda K N l) = (varLambda K N l)⁻¹ := w1Equiv_varLambda hN l
/-- Coordinate action of `wEquiv` on `varF`. -/
@[simp] theorem wEquiv_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    wEquiv (K := K) hN (varF K N i) = varF K N (Fin.rev i) := w1Equiv_varF hN i

end SigmaAndWAutomorphisms

section GroupRelations

variable {K : Type*} [Field K] {N : ℕ}

/-- The birational automorphism $\sigma$ has infinite order (`\sigma^\infty = 1`). -/
theorem not_isOfFinOrder_sigmaEquiv (hN : 1 ≤ N) : ¬ IsOfFinOrder (sigmaEquiv (K := K) hN) := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨m, hm_pos, hm_eq⟩
  apply not_isOfFinOrder_piEquiv (K := K) hN; rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨2 * m, by omega, ?_⟩; rw [pow_mul, ← sigmaEquiv_def]; exact hm_eq

/-- `wEquiv` is an involution under multiplication (`w^2 = 1`). -/
@[simp] theorem wEquiv_mul_self (hN : 1 ≤ N) : wEquiv (K := K) hN * wEquiv hN = 1 := by
  rw [wEquiv_def, w1Equiv_mul_self]
/-- `wEquiv` squares to $1$. -/
@[simp] theorem wEquiv_sq (hN : 1 ≤ N) : wEquiv (K := K) hN ^ 2 = 1 := by rw [sq, wEquiv_mul_self]
/-- Inverse of `wEquiv` equals itself. -/
@[simp] theorem wEquiv_inv (hN : 1 ≤ N) : (wEquiv (K := K) hN)⁻¹ = wEquiv hN := by
  rw [wEquiv_def, w1Equiv_inv]
/-- `wEquiv` is self-inverse as an `AlgEquiv`. -/
@[simp] theorem wEquiv_symm (hN : 1 ≤ N) : (wEquiv (K := K) hN).symm = wEquiv hN := by
  rw [wEquiv_def, w1Equiv_symm]

/-- Fundamental dihedral relation $\sigma w = w \sigma^{-1}$
(`\eqref{eqn:relations_sigma_w_mu}`). -/
theorem sigmaEquiv_mul_wEquiv (hN : 1 ≤ N) :
    sigmaEquiv (K := K) hN * wEquiv hN = wEquiv hN * (sigmaEquiv hN)⁻¹ := by
  have h := piEquiv_mul_w1Equiv (K := K) hN; rw [sigmaEquiv_def, wEquiv_def, sq]
  calc piEquiv hN * piEquiv hN * w1Equiv hN = piEquiv hN * (piEquiv hN * w1Equiv hN) := by group
    _ = piEquiv hN * w1Equiv hN * (piEquiv hN)⁻¹ := by nth_rw 1 [h]; group
    _ = w1Equiv hN * (piEquiv hN ^ 2)⁻¹ := by rw [h]; group

private theorem ringHom_gfRegular {L₁ L₂ F : Type*} [Field L₁] [Field L₂] [FunLike F L₁ L₂]
    [RingHomClass F L₁ L₂] (φ : F) {N : ℕ} {a : Fin (2 * N + 1) → L₁} {c : L₁}
    {f : Fin (2 * N) → L₁} (h : GFRegular N a c f) :
    GFRegular N (fun i ↦ φ (a i)) (φ c) (fun i ↦ φ (f i)) := by
  rw [gfRegular_def] at h ⊢; refine ⟨fun i ↦ (map_ne_zero φ).mpr (h.1 i), fun k ↦ ⟨?_, ?_⟩⟩
  · simpa only [map_sub, map_mul, map_pow] using (map_ne_zero φ).mpr (h.2 k).1
  · simpa only [map_sub, map_one, map_mul, map_pow] using (map_ne_zero φ).mpr (h.2 k).2

private theorem ringHom_eqnsGF_and_denom {L₁ L₂ F : Type*} [Field L₁] [Field L₂] [FunLike F L₁ L₂]
    [RingHomClass F L₁ L₂] (φ : F) {N : ℕ} {a : Fin (2 * N + 1) → L₁} {b c q ε : L₁}
    {f g : Fin (2 * N) → L₁} (h : EqnsGF N a b c q ε f g ∧ GFDenomNonzero N c q ε f g) :
    EqnsGF N (fun i ↦ φ (a i)) (φ b) (φ c) (φ q) (φ ε) (fun i ↦ φ (f i)) (fun i ↦ φ (g i)) ∧
      GFDenomNonzero N (φ c) (φ q) (φ ε) (fun i ↦ φ (f i)) (fun i ↦ φ (g i)) := by
  have hg1 : g1RhsSum N (fun i ↦ φ (a i)) (φ b) (φ c) (φ q) (fun i ↦ φ (f i)) =
      φ (g1RhsSum N a b c q f) := by simp only [g1RhsSum_def, map_add, map_mul, map_div₀,
    map_sub, map_one, map_pow, map_sum, map_prod]
  rw [eqnsGF_def, g1FEq_def] at h ⊢; refine ⟨⟨fun h0 ↦ ?_, fun l₁ ↦ ?_, fun l₂ ↦ ?_⟩, ?_⟩
  · simpa only [map_zero, map_add, map_mul, map_div₀, map_sub, map_one, map_pow, map_zpow₀,
      ← hg1] using congrArg φ (h.1.1 h0)
  · rw [gOddFEq_def]; simpa only [map_mul, map_div₀, map_sub, map_pow] using
      congrArg φ ((gOddFEq_def N a c ε f g l₁).mp (h.1.2.1 l₁))
  · rw [gEvenFEq_def]; simpa only [map_mul, map_div₀, map_sub, map_pow, map_one] using
      congrArg φ ((gEvenFEq_def N a c ε f g l₂).mp (h.1.2.2 l₂))
  · rw [gfDenomNonzero_def] at h ⊢
    exact ⟨fun h0 ↦ (by simpa only [map_sub, map_mul, map_pow, map_zpow₀] using
        (map_ne_zero φ).mpr (h.2.1 h0)),
      fun l₁ ↦ (by simpa only [map_sub, map_mul, map_pow] using (map_ne_zero φ).mpr (h.2.2 l₁))⟩

private noncomputable def wUnivParams (hN : 1 ≤ N) : StaircaseParams (RatFuncN K N) N where
  α := w2DAlpha N (univParams K N).γ (univParams K N).δ (univParams K N).α
  β₀ := ((univParams K N).γ * (univParams K N).δ) ^ (5 - 4 * (N : ℤ)) * (univParams K N).β₀
  γ := (univParams K N).γ⁻¹; δ := (univParams K N).δ⁻¹
  a i := (varAExt K N (2 * (N : ℤ) + 1 - i.1))⁻¹
  b := (univParams K N).q ^ (2 * N + 1) * (univParams K N).b
  c := (univParams K N).c⁻¹; q := (univParams K N).q⁻¹; t := (univParams K N).t⁻¹
  alpha_periodic l := by
    rcases (StaircaseParams.nonzero_def _).mp (univParams_nonzero (K := K) (N := N)) with
      ⟨_, hγ, hδ, _, _⟩
    exact ((paramPeriodic1D_def _ _ _ _).mp (paramPeriodic1D_invariant hγ hδ
      ((paramPeriodic1D_def N _ (univParams K N).α (fun _ ↦ 0)).mpr
        ⟨(univParams K N).alpha_periodic, fun _ ↦ by simp⟩)).2.1).1 l
  c_eq := by rw [(univParams K N).c_eq]
  q_eq := by rw [(univParams K N).q_eq, inv_zpow]
  eps_eq := by rw [← mul_inv, (univParams K N).eps_eq, inv_zpow]
  a_succ_pow i := by
    have hP := univParams_nonzero (K := K) (N := N)
    have hε := zpow_ne_zero (2 * (N : ℤ) - 4) (mul_ne_zero
      ((StaircaseParams.nonzero_def _).mp hP).2.1 ((StaircaseParams.nonzero_def _).mp hP).2.2.1)
    simp only [Fin.val_succ, w2DAlpha_apply, inv_pow, mul_div_mul_left _ _ hε]
    rw [show 2 * (N : ℤ) + 1 - ((i.1 + 1 : ℕ) : ℤ) = (-(i.1 : ℤ) - 1 + 2 * (N : ℤ)) + 1 by
        push_cast; ring, ← univParams_aExt, (univParams K N).aExt_succ_pow hP, inv_div]
    congr 2 <;> ring
  prod_a := by
    rw [show (∏ i : Fin (2 * N + 1), (varAExt K N (2 * (N : ℤ) + 1 - i.1))⁻¹) =
        ∏ i : Fin (2 * N + 1), wEquiv (K := K) hN (varAFin K N i) by simp [wEquiv_varAFin],
      ← map_prod, prod_varAFin, wEquiv_varQ, univParams_q]
  b_eq := by
    let P := univParams K N; have hP := univParams_nonzero (K := K) (N := N)
    have hε : P.γ * P.δ ≠ 0 := by
      rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero]; exact varEps_ne_zero
    have h2N := P.alpha_natCast_eq hP (2 * N) le_rfl
    rw [show ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) by push_cast; rfl] at h2N
    have hrev : (∏ k : Fin (2 * N), (varAExt K N (2 * (N : ℤ) + 1 - k.succ.1))⁻¹ ^
        (2 * N - k.1)) = ∏ j : Fin (2 * N), (P.a j.succ ^ (j.1 + 1))⁻¹ := by
      rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin (2 * N) ↦ (P.a j.succ ^ (j.1 + 1))⁻¹)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [inv_pow]; congr 1; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_succ]
      rw [show 2 * N - (k.1 + 1) + 1 = 2 * N - k.1 by omega, show 2 * (N : ℤ) + 1 -
          ((k.1 + 1 : ℕ) : ℤ) = ((2 * N - k.1 : ℕ) : ℤ) by omega, ← univParams_aExt,
        P.aExt_natCast (by omega)]
      exact congrArg (· ^ (2 * N - k.1)) (congrArg P.a (Fin.ext (by simp [Fin.val_rev]; omega)))
    have hprod_rel : (∏ i : Fin (2 * N), P.a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) *
        (∏ j : Fin (2 * N), (P.a j.succ ^ (j.1 + 1))⁻¹) =
        ∏ j : Fin (2 * N), P.a j.succ ^ (2 * N - j.1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have haj := ((StaircaseParams.nonzero_def P).mp hP).2.2.2.2 j.succ
      change P.a j.succ ^ (2 * N + 1) * (P.a j.succ ^ (j.1 + 1))⁻¹ = _
      rw [eq_comm, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ haj), ← pow_add,
        show 2 * N - j.1 + (j.1 + 1) = 2 * N + 1 by omega]
    have heps_c : (P.γ * P.δ) ^ (2 * (N : ℤ) - 4) * (P.γ * P.δ) ^ (5 - 4 * (N : ℤ)) =
        P.q ^ (2 * N + 1) := by rw [← zpow_add₀ hε, show (2 * (N : ℤ) - 4) + (5 - 4 * (N : ℤ)) =
      1 - 2 * (N : ℤ) by ring, P.q_pow_eq_eps_zpow]
    simp only [w2DAlpha_apply, neg_zero, zero_add, hrev]
    rw [show P.q ^ (2 * N + 1) * P.b = ((P.γ * P.δ) ^ (2 * (N : ℤ) - 4) * (P.γ * P.δ) ^
        (5 - 4 * (N : ℤ))) * ((P.α 0 * ∏ i : Fin (2 * N), P.a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1))
        * (∏ j : Fin (2 * N), (P.a j.succ ^ (j.1 + 1))⁻¹) * P.β₀) by
        rw [heps_c, P.b_eq, ← hprod_rel]; ring, ← h2N]; ring

private theorem wUnivParams_nonzero (hN : 1 ≤ N) : (wUnivParams (K := K) hN).Nonzero := by
  have hP := (StaircaseParams.nonzero_def _).mp (univParams_nonzero (K := K) (N := N))
  rw [StaircaseParams.nonzero_def]
  refine ⟨fun l ↦ ?_, inv_ne_zero hP.2.1, inv_ne_zero hP.2.2.1, inv_ne_zero hP.2.2.2.1,
    fun _ ↦ inv_ne_zero (varAExt_ne_zero _)⟩
  change w2DAlpha N (univParams K N).γ (univParams K N).δ (univParams K N).α l ≠ 0
  rw [w2DAlpha_apply]; exact mul_ne_zero (zpow_ne_zero _ (mul_ne_zero hP.2.1 hP.2.2.1)) (hP.1 _)

private theorem seqRatio_inv_rev {L : Type*} [Field L] {N : ℕ} (W : ℤ → L)
    (hW : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → W m ≠ 0) (j : Fin (2 * N)) :
    seqRatio (fun m ↦ (W (2 * (N : ℤ) + 1 - m))⁻¹) (j.1 + 1) =
      seqRatio W ((Fin.rev j).1 + 1) := by
  rw [seqRatio_apply, seqRatio_apply]
  have hrev : ((Fin.rev j).1 : ℤ) = 2 * (N : ℤ) - 1 - j.1 := by rw [Fin.val_rev]; omega
  rw [show 2 * (N : ℤ) + 1 - (((j.1 : ℤ) + 1) - 1) = ((Fin.rev j).1 : ℤ) + 1 + 1 by
      rw [hrev]; ring,
    show 2 * (N : ℤ) + 1 - (((j.1 : ℤ) + 1) + 1) = ((Fin.rev j).1 : ℤ) + 1 - 1 by rw [hrev]; ring]
  have := hW (((Fin.rev j).1 : ℤ) + 1 + 1) (by omega) (by omega)
  have := hW (((Fin.rev j).1 : ℤ) + 1 - 1) (by omega) (by omega); field_simp

private theorem map_ratG_eq_seqRatio (hN : 1 ≤ N) (φ : RatFuncN K N ≃ₐ[K] RatFuncN K N)
    {P' : StaircaseParams (RatFuncN K N) N} (hP' : P'.Nonzero) {U' V' : ℤ → RatFuncN K N}
    (ha' : ∀ j, P'.a j = φ (varAFin K N j)) (hb' : P'.b = φ (varB K N))
    (hc' : P'.c = φ (varC K N)) (hq' : P'.q = φ (varQ K N)) (hε' : P'.γ * P'.δ = φ (varEps K N))
    (hf' : ∀ j : Fin (2 * N), seqRatio U' (j.1 + 1) = φ (varF K N j)) (hγδ' : P'.γ ≠ P'.δ)
    (hU' : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U' m ≠ 0)
    (hV' : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → V' m ≠ 0)
    (hCe' : ∀ l : ℤ, 0 ≤ l → l ≤ N → ode1DCe P'.α P'.γ P'.δ U' V' l)
    (hCo' : ∀ l : ℤ, 0 ≤ l → l < N → ode1DCo P'.α P'.γ P'.δ U' V' l)
    (hBo' : ode1DBo N P'.β₀ P'.γ P'.δ U' V' 0) (i : Fin (2 * N)) :
    φ (ratG hN i) = seqRatio V' (i.1 + 1) := by
  have hf_fun : (fun j : Fin (2 * N) ↦ seqRatio U' (j.1 + 1)) = fun j ↦ φ (varF K N j) :=
    funext hf'
  have ha_fun : (fun j ↦ φ (varAFin K N j)) = P'.a := funext fun j ↦ (ha' j).symm
  have hReg' : GFRegular N P'.a P'.c (fun j ↦ seqRatio U' (j.1 + 1)) := by
    rw [hf_fun]; have h := ringHom_gfRegular φ (univGFRegular_varF (K := K) (N := N))
    rwa [ha_fun, ← hc'] at h
  have hwin := eqnsGF_of_finiteWindow hN hP' hγδ' hU' hV' hCe' hCo' hBo' hReg'
  have hmap := ringHom_eqnsGF_and_denom φ (univ_eqnsGF_and_denom (K := K) hN)
  rw [ha_fun, ← hb', ← hc', ← hq', ← hε'] at hmap
  have hP'_nz := (StaircaseParams.nonzero_def _).mp hP'
  have hαβ' : (P'.γ * P'.δ) ^ (2 * (N : ℤ) - 3) * P'.c ^ (6 - 4 * (N : ℤ)) ≠
      P'.q ^ (2 * N + 1) * (P'.γ * P'.δ) ^ (2 * (N : ℤ) - 3) * P'.c ^ 4 := by
    rw [hε', hc', hq']; simpa only [map_sub, map_mul, map_pow, map_zpow₀, sub_ne_zero] using
      (map_ne_zero φ).mpr (sub_ne_zero.mpr (univ_hαβ (K := K) hN).1)
  have hc0 : P'.c ≠ 0 := by rw [hc']; exact (map_ne_zero _).mpr varC_ne_zero
  have hε0 : P'.γ * P'.δ ≠ 0 := by rw [hε']; exact (map_ne_zero _).mpr varEps_ne_zero
  have hu1 := eqns_g_f_unique hN hc0 hε0 P'.q_pow_eq_eps_zpow hP'_nz.2.2.2.2 hαβ'
    (hf_fun ▸ hReg') hmap.2 hmap.1
  have hu2 := eqns_g_f_unique hN hc0 hε0 P'.q_pow_eq_eps_zpow hP'_nz.2.2.2.2 hαβ'
    hReg' hwin.2 hwin.1
  rw [hf_fun] at hu2; exact congrFun (hu1.trans hu2.symm) i

private theorem wEquiv_ratG (hN : 1 ≤ N) (i : Fin (2 * N)) :
    wEquiv (K := K) hN (ratG hN i) = ratG hN (Fin.rev i) := by
  set γ := (univParams K N).γ; set δ := (univParams K N).δ; have hc : varC K N ≠ 0 := varC_ne_zero
  have hγ : γ ≠ 0 := by dsimp [γ]; rw [univParams_γ]; exact hc
  have hδ : δ ≠ 0 := by dsimp [δ]; rw [univParams_δ]; exact div_ne_zero varEps_ne_zero hc
  have hε : γ * δ ≠ 0 := mul_ne_zero hγ hδ; have hU := univU_ne_zero (K := K) hN
  have hV := fun m (hm0 : 0 ≤ m) (hm1 : m ≤ 2 * (N : ℤ) + 1) ↦
    univV_window_ne_zero (K := K) hN (m := m) hm0 hm1
  have hz : ∀ (m k : ℤ) (p : ℕ), -m + (2 * (N : ℤ) - 4) = k - p →
      (γ⁻¹ * δ⁻¹) ^ m * (γ * δ) ^ (2 * (N : ℤ) - 4) = (γ * δ) ^ k / (γ ^ p * δ ^ p) :=
    fun m k p hmk ↦ by rw [← mul_inv, inv_zpow, ← zpow_neg, ← zpow_add₀ hε, hmk, zpow_sub₀ hε,
      zpow_natCast, mul_pow]
  let U' : ℤ → RatFuncN K N := fun m ↦ (univU hN (2 * (N : ℤ) + 1 - m))⁻¹
  let V' : ℤ → RatFuncN K N := fun m ↦ (univV hN (2 * (N : ℤ) + 1 - m))⁻¹
  have h := map_ratG_eq_seqRatio hN (wEquiv (K := K) hN) (wUnivParams_nonzero hN) (U' := U')
    (V' := V') (fun j ↦ by rw [wEquiv_varAFin]; rfl)
    (by rw [wEquiv_varB]; change (univParams K N).q ^ (2 * N + 1) * (univParams K N).b = _
        rw [univParams_q, univParams_b])
    (by rw [wEquiv_varC]; change (univParams K N).c⁻¹ = _; rw [univParams_c])
    (by rw [wEquiv_varQ]; change (univParams K N).q⁻¹ = _; rw [univParams_q])
    (by rw [wEquiv_varEps]; change γ⁻¹ * δ⁻¹ = _; dsimp [γ, δ]; rw [univParams_γ, univParams_δ,
        ← mul_inv, mul_div_cancel₀ _ hc])
    (fun j ↦ by rw [wEquiv_varF, ← ratF_natCast hN (Fin.rev j), ← seqRatio_univU hN]
                exact seqRatio_inv_rev (univU hN) (fun m _ _ ↦ hU m) j)
    (mt inv_inj.mp (univParams_gamma_ne_delta hN)) (fun m _ _ ↦ inv_ne_zero (hU _))
    (fun m hm0 hm1 ↦ inv_ne_zero (hV _ (by omega) (by omega))) (fun l hl0 hlN ↦ by
      set m := (N : ℤ) - l; have hce := (ode1DCe_def _ _ _ _ _ _).mp
        (univUV_ode1DCe (K := K) hN (l := m) (by omega) (by omega))
      rw [ode1DCe_def]; dsimp only [wUnivParams, U', V']
      rw [w2DAlpha_apply, show -(2 * l) + 2 * (N : ℤ) = 2 * m by omega, ← mul_assoc,
        hz (2 * l) (2 * m) 4 (by omega), show 2 * (N : ℤ) + 1 - 2 * l = 2 * m + 1 by omega,
        show 2 * (N : ℤ) + 1 - (2 * l + 1) = 2 * m by omega]
      have := hU (2 * m + 1); have := hU (2 * m); have := zpow_ne_zero (2 * m) hε
      have := hV (2 * m + 1) (by omega) (by omega); have := hV (2 * m) (by omega) (by omega)
      have := univParams_α_ne_zero (K := K) (N := N) (2 * m); dsimp only [γ, δ] at *
      field_simp at hce ⊢; linear_combination -hce) (fun l hl0 hlN ↦ by
      set m := (N : ℤ) - 1 - l; have hco := (ode1DCo_def _ _ _ _ _ _).mp
        (univUV_ode1DCo (K := K) hN (l := m) (by omega) (by omega))
      rw [ode1DCo_def]; dsimp only [wUnivParams, U', V']
      rw [w2DAlpha_apply, show -(2 * l + 1) + 2 * (N : ℤ) = 2 * m + 1 by omega, ← mul_assoc,
        hz (2 * l) (2 * m) 2 (by omega), show 2 * (N : ℤ) + 1 - (2 * l + 2) = 2 * m + 1 by omega,
        show 2 * (N : ℤ) + 1 - (2 * l + 1) = 2 * m + 2 by omega]
      have := hU (2 * m + 1); have := hU (2 * m + 2); have := zpow_ne_zero (2 * m) hε
      have := hV (2 * m + 1) (by omega) (by omega); have := hV (2 * m + 2) (by omega) (by omega)
      have := univParams_α_ne_zero (K := K) (N := N) (2 * m + 1); dsimp only [γ, δ] at *
      field_simp at hco ⊢; linear_combination -hco) (by
      have hbo := (ode1DBo_def _ _ _ _ _ _ _).mp (univUV_ode1DBo_zero (K := K) hN)
      rw [ode1DBo_def]; dsimp only [wUnivParams, U', V']
      simp only [mul_zero, zero_add] at hbo ⊢; rw [sub_zero, sub_self]
      have := hU 0; have := hU (2 * (N : ℤ) + 1); have := zpow_ne_zero (2 * (N : ℤ)) hε
      have := hV 0 (by omega) (by omega); have := hV (2 * (N : ℤ) + 1) (by omega) (by omega)
      have hzBo : (γ * δ) ^ (5 - 4 * (N : ℤ)) / (γ⁻¹ * δ⁻¹) ^ (2 * (N : ℤ)) =
          γ ^ 5 * δ ^ 5 / (γ * δ) ^ (2 * (N : ℤ)) := by
        rw [← mul_inv, inv_zpow, div_inv_eq_mul, ← zpow_add₀ hε, show 5 - 4 * (N : ℤ) +
          2 * (N : ℤ) = 5 - 2 * (N : ℤ) by ring, zpow_sub₀ hε, zpow_ofNat, mul_pow]
      rw [show (γ * δ) ^ (5 - 4 * (N : ℤ)) * (univParams K N).β₀ * γ⁻¹ ^ 4 * (γ⁻¹ - δ⁻¹) /
          (γ⁻¹ * δ⁻¹) ^ (2 * (N : ℤ)) = (univParams K N).β₀ * γ⁻¹ ^ 4 * (γ⁻¹ - δ⁻¹) *
          (γ ^ 5 * δ ^ 5 / (γ * δ) ^ (2 * (N : ℤ))) by rw [← hzBo]; ring]
      dsimp only [γ, δ] at *; field_simp at hbo ⊢; linear_combination -hbo) i
  rw [h, ← seqRatio_univV hN (Fin.rev i)]; exact seqRatio_inv_rev (univV hN) hV i

/-- Commutativity relation $w \mu = \mu w$ (`\eqref{eqn:relations_sigma_w_mu}`). -/
theorem wEquiv_mul_muEquiv (hN : 1 ≤ N) :
    wEquiv (K := K) hN * muEquiv hN = muEquiv hN * wEquiv hN := by
  refine algEquiv_ext_coords (fun _ ↦ by simp [AlgEquiv.mul_apply]) (by simp [AlgEquiv.mul_apply])
    (by simp [AlgEquiv.mul_apply, div_eq_inv_mul]; ring) (by simp [AlgEquiv.mul_apply])
    (fun i ↦ by simp [AlgEquiv.mul_apply, wEquiv_ratG hN i])

private noncomputable def univV2N2 (hN : 1 ≤ N) : RatFuncN K N :=
  univU (K := K) hN (2 * (N : ℤ) + 2) * univU hN 1 / univV hN 1
private noncomputable def univV2N3Den (hN : 1 ≤ N) : RatFuncN K N :=
  univV2N2 (K := K) hN / univU hN (2 * (N : ℤ) + 3) - (varEps K N / varC K N) ^ 3 *
    (varC K N - varEps K N / varC K N) / (varEps K N ^ 3 * (univParams K N).α 1)
private noncomputable def univV2N3 (hN : 1 ≤ N) : RatFuncN K N := univU (K := K) hN
  (2 * (N : ℤ) + 2) / ((varC K N ^ 3 / (varEps K N / varC K N) ^ 3) * univV2N3Den hN)
private noncomputable def univVExt (hN : 1 ≤ N) (m : ℤ) : RatFuncN K N :=
  if 0 ≤ m ∧ m ≤ 2 * (N : ℤ) + 1 then univV hN m
  else if m = 2 * (N : ℤ) + 2 then univV2N2 hN
  else if m = 2 * (N : ℤ) + 3 then univV2N3 hN else 1
private theorem univVExt_win (hN : 1 ≤ N) {m : ℤ} (hm0 : 0 ≤ m) (hm1 : m ≤ 2 * (N : ℤ) + 1) :
    univVExt (K := K) hN m = univV hN m := by simp [univVExt, hm0, hm1]
private theorem univVExt_2N2 (hN : 1 ≤ N) :
    univVExt (K := K) hN (2 * (N : ℤ) + 2) = univV2N2 hN := by
  simp [univVExt, show ¬ (2 * (N : ℤ) + 2 ≤ 2 * (N : ℤ) + 1) by omega]
private theorem univVExt_2N3 (hN : 1 ≤ N) :
    univVExt (K := K) hN (2 * (N : ℤ) + 3) = univV2N3 hN := by
  simp [univVExt, show ¬ (2 * (N : ℤ) + 3 ≤ 2 * (N : ℤ) + 1) by omega,
    show (2 * (N : ℤ) + 3) ≠ 2 * (N : ℤ) + 2 by omega]
private noncomputable def uAuxA (hN : 1 ≤ N) (l : ℕ) : RatFuncN K N :=
  varEps K N ^ (2 * (l : ℤ) - 3) * univV hN (2 * (l : ℤ)) /
    (varC K N ^ (4 * (l : ℤ) - 3) * (varC K N - varEps K N / varC K N) * univU hN (2 * (l : ℤ)))
private theorem varC_sq_sub_varEps_ne_zero (hN : 1 ≤ N) :
    varC K N ^ 2 - varEps K N ≠ 0 := fun h0 ↦ by
  have hγδ := univParams_gamma_ne_delta (K := K) hN; rw [univParams_γ, univParams_δ] at hγδ
  exact hγδ (by rw [eq_div_iff varC_ne_zero, ← sq]; exact sub_eq_zero.mp h0)

private noncomputable def uAuxTerm (hN : 1 ≤ N) (k : Fin N) : RatFuncN K N :=
  -(univU hN (2 * (k.1 : ℤ) + 1) / ((univParams K N).α (2 * (k.1 : ℤ)) *
    varC K N ^ (4 * k.1) * univU hN (2 * (k.1 : ℤ)))) * (1 - varF K N ⟨2 * k.1, by omega⟩ /
    (varA K N ⟨2 * k.1, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2))
private noncomputable def uAuxBc (hN : 1 ≤ N) : RatFuncN K N :=
  (univU hN (2 * (N : ℤ) + 1) / ((univParams K N).α (2 * (N : ℤ)) * varC K N ^ (4 * N) *
    univU hN 0)) * ((univParams K N).α (2 * (N : ℤ)) * (univParams K N).β₀ * varC K N +
    univU hN 0 / univU hN (2 * (N : ℤ)))

private theorem uAuxA0_eq (hN : 1 ≤ N) :
    (1 - varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2)) * uAuxA (K := K) hN 0 =
      uAuxBc hN - ∑ k : Fin N, uAuxTerm hN k := by
  have hc := varC_ne_zero (K := K) (N := N); have he := varEps_ne_zero (K := K) (N := N)
  have hsub2 := varC_sq_sub_varEps_ne_zero (K := K) hN
  have hsub : varC K N - varEps K N / varC K N ≠ 0 := sub_ne_zero.mpr (by
    simpa [univParams_γ, univParams_δ] using univParams_gamma_ne_delta (K := K) hN)
  have hU := univU_ne_zero (K := K) hN; have hαn := univParams_α_ne_zero (K := K) (N := N)
  have hV_ce : ∀ l : ℕ, l ≤ N → univV (K := K) hN (2 * (l : ℤ)) = ((varEps K N / varC K N) ^ 3 *
      univU hN (2 * (l : ℤ) + 1) / varC K N ^ 3) * (univU hN (2 * (l : ℤ)) /
      univV hN (2 * (l : ℤ) + 1) + varC K N ^ 3 * (varC K N - varEps K N / varC K N) /
      (varEps K N ^ (2 * (l : ℤ)) * (univParams K N).α (2 * (l : ℤ)))) := fun l hl ↦ by
    have hce := (ode1DCe_def _ _ _ _ _ _).mp
      (univUV_ode1DCe (K := K) hN (l := l) (by omega) (by omega))
    rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, sub_add_eq_add_sub, sub_eq_zero] at hce
    have := hU (2 * (l : ℤ) + 1); rw [hce]; field_simp
  have hdiff : ∀ k : Fin N, uAuxA (K := K) hN (k.1 + 1) - uAuxA hN k.1 = uAuxTerm hN k :=
    fun k ↦ by
      have ha1 : varA K N ⟨2 * k.1, by omega⟩ ^ (2 * N + 1) = (univParams K N).α
          (2 * (k.1 : ℤ) + 1) / (univParams K N).α (2 * (k.1 : ℤ)) := by
        have h := (univParams K N).a_succ_pow ⟨2 * k.1, by omega⟩
        rw [univParams_a, varAFin_succ] at h; simpa using h
      have hco := (ode1DCo_def _ _ _ _ _ _).mp
        (univUV_ode1DCo (K := K) hN (l := k.1) (by omega) (by omega))
      rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, sub_add_eq_add_sub,
        sub_eq_zero] at hco
      have hV2 : univV hN (2 * (k.1 : ℤ) + 2) = ((varEps K N / varC K N) *
          univU hN (2 * (k.1 : ℤ) + 1) / varC K N) * (univU hN (2 * (k.1 : ℤ) + 2) /
          univV hN (2 * (k.1 : ℤ) + 1) + varC K N * (varC K N - varEps K N / varC K N) /
          (varEps K N ^ (2 * (k.1 : ℤ)) * (univParams K N).α (2 * (k.1 : ℤ) + 1))) := by
        have := hU (2 * (k.1 : ℤ) + 1); rw [hco]; field_simp
      have hf : varF K N ⟨2 * k.1, by omega⟩ =
          univU hN (2 * (k.1 : ℤ)) / univU hN (2 * (k.1 : ℤ) + 2) := by
        rw [← ratF_natCast hN ⟨2 * k.1, by omega⟩, ← seqRatio_univU hN, seqRatio_apply]
        congr 2; push_cast; ring
      dsimp only [uAuxA, uAuxTerm]; push_cast
      rw [ha1, hf, show 2 * ((k.1 : ℤ) + 1) - 3 = 2 * (k.1 : ℤ) - 1 by ring, show 2 * ((k.1 : ℤ)
          + 1) = 2 * (k.1 : ℤ) + 2 by ring, hV_ce k.1 (by omega), hV2, zpow_sub₀ he, zpow_one,
        zpow_sub₀ he, zpow_ofNat, show 4 * ((k.1 : ℤ) + 1) - 3 = 4 * (k.1 : ℤ) + 1 by ring,
        zpow_add_one₀ hc, zpow_sub₀ hc, zpow_ofNat, show (4 : ℤ) * k.1 = ((4 * k.1 : ℕ) : ℤ) by
          push_cast; rfl, zpow_natCast]
      have := zpow_ne_zero (2 * (k.1 : ℤ)) he; have := pow_ne_zero (4 * k.1) hc
      have := hU (2 * k.1); have := hU (2 * (k.1 : ℤ) + 2); have := hαn (2 * k.1)
      have := univV_window_ne_zero (K := K) hN (m := 2 * (k.1 : ℤ) + 1) (by omega) (by omega)
      have := hαn (2 * (k.1 : ℤ) + 1); field_simp; ring
  have htel : uAuxA (K := K) hN N - uAuxA hN 0 =
      ∑ k : Fin N, (uAuxA hN (k.1 + 1) - uAuxA hN k.1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ uAuxA hN (k + 1) - uAuxA hN k), Finset.sum_range_sub]
  have hbo := (ode1DBo_def _ _ _ _ _ _ _).mp (univUV_ode1DBo_zero (K := K) hN)
  rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ hc] at hbo
  simp only [mul_zero, zero_add] at hbo; rw [sub_right_comm, sub_eq_zero] at hbo
  have hV0 : univV hN 0 = ((varEps K N / varC K N) ^ 4 * univU hN (2 * (N : ℤ) + 1) /
      varC K N ^ 4) * (univU hN 0 / univV hN (2 * (N : ℤ) + 1) - (univParams K N).β₀ *
        varC K N ^ 4 * (varC K N - varEps K N / varC K N) / varEps K N ^ (2 * (N : ℤ))) := by
    have := hU (2 * (N : ℤ) + 1); rw [hbo]; field_simp
  have hbc : uAuxA (K := K) hN N - (varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^
      (4 * (N : ℤ) - 2)) * uAuxA hN 0 = uAuxBc hN := by
    dsimp only [uAuxA, uAuxBc]; push_cast
    rw [hV_ce N le_rfl, hV0, zpow_sub₀ he, zpow_ofNat, zpow_sub₀ he, zpow_one, zpow_sub₀ hc,
      zpow_ofNat, zpow_sub₀ hc, zpow_ofNat, show (4 : ℤ) * N = ((4 * N : ℕ) : ℤ) by
        push_cast; rfl, zpow_natCast, zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
    have := zpow_ne_zero (2 * (N : ℤ)) he; have := pow_ne_zero (4 * N) hc; have := hU 0
    have := hU (2 * N); have := hαn (2 * N)
    have := univV_window_ne_zero (K := K) hN (m := 2 * (N : ℤ) + 1) (by omega) (by omega)
    field_simp; ring
  linear_combination hbc - htel - Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hdiff k

private theorem inv_univV1_eq (hN : 1 ≤ N) : (univV (K := K) hN 1)⁻¹ =
    varC K N ^ 3 * (varC K N - varEps K N / varC K N) * (uAuxA hN 0 - 1) := by
  have hc := varC_ne_zero (K := K) (N := N); have he := varEps_ne_zero (K := K) (N := N)
  have hsub2 := varC_sq_sub_varEps_ne_zero (K := K) hN
  have hsub : varC K N - varEps K N / varC K N ≠ 0 := sub_ne_zero.mpr (by
    simpa [univParams_γ, univParams_δ] using univParams_gamma_ne_delta (K := K) hN)
  have hce := univUV_ode1DCe (K := K) hN (l := 0) le_rfl (by omega)
  rw [ode1DCe_def, univParams_γ, univParams_δ, mul_div_cancel₀ _ hc] at hce
  simp only [mul_zero, zpow_zero, one_mul, zero_add, univParams_α_zero, div_one, univU_zero,
    univU_one] at hce
  have hV0 : univV (K := K) hN 0 = uAuxA hN 0 * ((varC K N ^ 3)⁻¹ *
      (varC K N - varEps K N / varC K N)) / (varEps K N ^ 3)⁻¹ := by
    dsimp only [uAuxA]; simp only [Nat.cast_zero, mul_zero, zero_sub, univU_zero, mul_one,
      show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]; field_simp
  rw [hV0, show varC K N ^ 3 * (uAuxA (K := K) hN 0 * ((varC K N ^ 3)⁻¹ * (varC K N - varEps K N
      / varC K N)) / (varEps K N ^ 3)⁻¹) / ((varEps K N / varC K N) ^ 3 * 1) = varC K N ^ 3 *
      (varC K N - varEps K N / varC K N) * uAuxA hN 0 by field_simp, one_div] at hce
  linear_combination hce

private noncomputable def evalZeroB (N : ℕ) : SymVar N → RatFunc K
  | SymVar.a _ => 1 | SymVar.b => 0 | SymVar.c => 1 | SymVar.t => RatFunc.X | SymVar.f _ => 1
private noncomputable def zbHom (N : ℕ) : MvPolynomial (SymVar N) K →+* RatFunc K :=
  MvPolynomial.eval₂Hom (algebraMap K (RatFunc K)) (evalZeroB N)
private abbrev ZB (x : RatFuncN K N) (y : RatFunc K) : Prop :=
  HasPair (symPolyToFrac (K := K) (N := N)) (zbHom (K := K) N) x y
private theorem zb_var (v : SymVar N) : ZB (RatFunc.mvX K v) (evalZeroB N v) := by
  simpa [ZB, RatFunc.mvX_def, zbHom] using
    hp_var (φ₁ := symPolyToFrac (K := K) (N := N)) (φ₂ := zbHom (K := K) N) v
private theorem zb_a (i : Fin (2 * N)) : ZB (varA K N i) (1 : RatFunc K) := zb_var (SymVar.a i)
private theorem zb_b : ZB (varB K N) (0 : RatFunc K) := zb_var SymVar.b
private theorem zb_c : ZB (varC K N) (1 : RatFunc K) := zb_var SymVar.c
private theorem zb_t : ZB (varT K N) (RatFunc.X : RatFunc K) := zb_var SymVar.t
private theorem zb_f (i : Fin (2 * N)) : ZB (varF K N i) (1 : RatFunc K) := zb_var (SymVar.f i)
private theorem zb_of_inv_add_eq_zero {a x d : RatFuncN K N} {ya yd : RatFunc K}
    (ha0 : a ≠ 0) (hx0 : x ≠ 0) (ha : ZB a ya) (hd : ZB d yd) (hyd : yd ≠ 0)
    (heq : a / x + d = 0) : ZB x (-ya / yd) := by
  have hd_eq : a / x = -d := eq_neg_of_add_eq_zero_left heq
  have hd0 : d ≠ 0 := fun h0 ↦ div_ne_zero ha0 hx0 (by rw [hd_eq, h0, neg_zero])
  have hxd : x * d = -a := by
    have h1 := congrArg (· * x) hd_eq; rw [div_mul_cancel₀ _ hx0] at h1; linear_combination h1
  rw [eq_div_of_mul_eq hd0 hxd]; exact hp_div (hp_neg ha) hd hd0 hyd
private theorem zb_univU_nat (hN : 1 ≤ N) : ∀ m : ℕ, m ≤ 2 * N + 1 → ZB (univU (K := K) hN m) 1
  | 0, _ => by rw [Nat.cast_zero, univU_zero]; exact hp_one
  | 1, _ => by rw [Nat.cast_one, univU_one]; exact hp_one
  | m + 2, hm => by
    have hsr := seqRatio_univU (K := K) hN ((m : ℤ) + 1)
    rw [seqRatio_apply, show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, show (m : ℤ) + 1 + 1 =
        ((m + 2 : ℕ) : ℤ) by push_cast; ring, show (m : ℤ) + 1 = ((⟨m, by omega⟩ :
        Fin (2 * N)).1 : ℤ) + 1 by rfl, ratF_natCast hN ⟨m, by omega⟩] at hsr
    rw [show univU (K := K) hN ((m + 2 : ℕ) : ℤ) = univU hN m / varF K N ⟨m, by omega⟩ by
      rw [eq_div_iff (varF_ne_zero _), ← hsr, mul_div_cancel₀ _ (univU_ne_zero hN _)]]
    simpa using hp_div (zb_univU_nat hN m (by omega)) (zb_f ⟨m, by omega⟩)
      (varF_ne_zero _) one_ne_zero

private theorem univV2N3Den_ne_zero (hN : 1 ≤ N) : univV2N3Den (K := K) hN ≠ 0 := by
  have hm1 {x y : RatFuncN K N} (hx : ZB x 1) (hy : ZB y 1) : ZB (x * y) 1 :=
    mul_one (1 : RatFunc K) ▸ hp_mul hx hy
  have hd1 {x y : RatFuncN K N} (hx : ZB x 1) (hy : ZB y 1) (h : y ≠ 0) : ZB (x / y) 1 :=
    div_one (1 : RatFunc K) ▸ hp_div hx hy h one_ne_zero
  have hp1 {x : RatFuncN K N} (n : ℕ) (hx : ZB x 1) : ZB (x ^ n) 1 :=
    @one_pow (RatFunc K) _ n ▸ hp_pow hx n
  set X := (RatFunc.X : RatFunc K); have hX : X ≠ 0 := RatFunc.X_ne_zero
  have h1m : ∀ {m : ℕ}, m ≠ 0 → 1 - X ^ (-(m : ℤ)) ≠ 0 := fun {m} hm h0 ↦ by
    have hm' := congrArg (· * X ^ m) h0
    rw [sub_mul, one_mul, ← zpow_natCast X m, ← zpow_add₀ hX, neg_add_cancel, zpow_zero,
      zero_mul] at hm'
    have hpol : algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ m - 1) = 0 := by
      rw [map_sub, map_pow, map_one, RatFunc.algebraMap_X]; exact hm'
    have hev := congrArg (Polynomial.eval 0) (IsFractionRing.injective (Polynomial K)
      (RatFunc K) (hpol.trans (map_zero _).symm))
    simp [hm] at hev
  let E : RatFunc K := X ^ (-(2 * (N : ℤ) + 1)); have hE : E ≠ 0 := zpow_ne_zero _ hX
  have he : ZB (varEps K N) E := hp_zpow zb_t varT_ne_zero hX _
  have hc : ZB (varC K N) 1 := zb_c; have huZ := zb_univU_nat (K := K) hN
  have hα : ∀ m : ℕ, m ≤ 2 * N → ZB ((univParams K N).α m) 1 := fun m hm ↦ by
    induction m with
    | zero => rw [Nat.cast_zero, univParams_α_zero]; exact hp_one
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, univParams_α_add_one, varAExt_succ_nat ⟨m, by omega⟩]
      exact hm1 (ih (by omega)) (hp1 (2 * N + 1) (zb_a ⟨m, by omega⟩))
  have hα2 (k : ℕ) (hk : k ≤ N) := by simpa [Nat.cast_mul] using hα (2 * k) (by omega)
  have hβ : ZB ((univParams K N).β₀) 0 := by
    have hpa : ZB (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) 1 := by
      rw [← show (∏ _ : Fin (2 * N), (1 : RatFunc K)) = 1 from Finset.prod_const_one]
      exact hp_finProd fun k ↦ hp1 (2 * N - k.1) (zb_a k)
    rw [univParams_β₀]; simpa using hp_div zb_b hpa
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (varA_ne_zero _)) one_ne_zero
  have hu22 : ZB (univU (K := K) hN (2 * (N : ℤ) + 2)) (-1) := by
    have h0 := univU_ode1DA (K := K) hN 0; rw [ode1DA_def, add_assoc] at h0
    simp only [zero_add, gammaSeq_even Even.zero] at h0
    rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero] at h0
    have hd := hp_add (hm1 (hp1 4 hc) (hd1 (huZ 1 (by omega)) (huZ (2 * N + 1) le_rfl)
        (univU_ne_zero hN _))) (hp_div (hp_mul (hp_mul (hα 0 (by omega)) hβ) (hp1 3 hc))
      (hp_zpow he varEps_ne_zero hE (2 * (N : ℤ) - 1)) (zpow_ne_zero _ varEps_ne_zero)
      (zpow_ne_zero _ hE))
    simpa using zb_of_inv_add_eq_zero (univU_ne_zero hN 0) (univU_ne_zero hN _)
      (huZ 0 (by omega)) hd (by simp) h0
  have hu23 : ZB (univU (K := K) hN (2 * (N : ℤ) + 3)) 1 := by
    have h1 := univU_ode1DA (K := K) hN 1; rw [ode1DA_def, add_assoc] at h1
    simp only [gammaSeq_odd Int.not_even_one, show (1 : ℤ) + 1 = 2 by rfl, show 1 + 2 * (N : ℤ) +
      2 = 2 * (N : ℤ) + 3 by ring, show 1 + 2 * (N : ℤ) + 1 = 2 * (N : ℤ) + 2 by ring] at h1
    rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero] at h1
    have hc1 : ZB (varC K N)⁻¹ 1 := one_div (varC K N) ▸ hd1 hp_one hc varC_ne_zero
    have hu1 := huZ 1 (by omega); have hu2 := huZ 2 (by omega); have hα1 := hα 1 (by omega)
    push_cast at hu1 hu2 hα1
    have hd := hp_add (hp_mul (hp1 4 hc1) (hp_div hu2 hu22 (univU_ne_zero hN _) (by norm_num)))
      (hp_div (hp_mul (hp_mul hα1 hβ) (hp1 3 hc1)) (hp_zpow he varEps_ne_zero hE
        (2 * (N : ℤ) - 1)) (zpow_ne_zero _ varEps_ne_zero) (zpow_ne_zero _ hE))
    simpa using zb_of_inv_add_eq_zero (univU_ne_zero hN 1) (univU_ne_zero hN (2 * (N : ℤ) + 3))
      hu1 hd (by simp) h1
  have h1mE : 1 - E ≠ 0 := by dsimp [E]; exact h1m (m := 2 * N + 1) (by omega)
  let M : ℕ := 4 * N ^ 2 - 1; have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have h1mEM : 1 - E ^ (2 * (N : ℤ) - 1) ≠ 0 := by
    rw [show E ^ (2 * (N : ℤ) - 1) = X ^ (-(M : ℤ)) by
      dsimp [E, M]; rw [← zpow_mul]; congr 1; zify [show 1 ≤ 4 * N ^ 2 by omega]; ring]
    exact h1m (by omega)
  let A₀ : RatFunc K := (1 - E ^ (2 * (N : ℤ) - 1))⁻¹
  have ha0 : ZB (uAuxA (K := K) hN 0) A₀ := by
    have hsum_zb : ZB (∑ k : Fin N, uAuxTerm (K := K) hN k) 0 := by
      rw [← show (∑ _ : Fin N, (0 : RatFunc K)) = 0 from Finset.sum_const_zero]
      refine hp_finSum fun k ↦ ?_; dsimp only [uAuxTerm]
      have h1 := hd1 (huZ (2 * k.1 + 1) (by omega)) (hm1 (hm1 (hα2 k.1 (by omega))
          (hp1 (4 * k.1) hc)) (huZ (2 * k.1) (by omega))) (mul_ne_zero (mul_ne_zero
        (univParams_α_ne_zero _) (pow_ne_zero _ varC_ne_zero)) (univU_ne_zero hN _))
      have h2 := hd1 (zb_f ⟨2 * k.1, by omega⟩) (hm1 (hp1 (2 * N + 1) (zb_a ⟨2 * k.1, by omega⟩))
          (hp1 2 hc)) (mul_ne_zero (pow_ne_zero _ (varA_ne_zero _)) (pow_ne_zero 2 varC_ne_zero))
      simpa using hp_mul (hp_neg h1) (hp_sub hp_one h2)
    have hbc_zb : ZB (uAuxBc (K := K) hN) 1 := by
      have hz := hp_mul (hd1 (huZ (2 * N + 1) le_rfl) (hm1 (hm1 (hα2 N le_rfl) (hp1 (4 * N) hc))
          (huZ 0 (by omega))) (mul_ne_zero (mul_ne_zero (univParams_α_ne_zero _)
            (pow_ne_zero _ varC_ne_zero)) (univU_ne_zero hN _))) (hp_add (hp_mul (hp_mul
          (hα2 N le_rfl) hβ) hc) (hd1 (huZ 0 (by omega)) (huZ (2 * N) (by omega))
          (univU_ne_zero hN _)))
      dsimp only [uAuxBc]; rw [mul_zero, zero_mul, zero_add, mul_one] at hz; push_cast at hz
      exact hz
    have hden_zb := hp_sub hp_one (hp_div (hp_zpow he varEps_ne_zero hE (2 * (N : ℤ) - 1))
      (hp_zpow hc varC_ne_zero one_ne_zero (4 * (N : ℤ) - 2))
      (zpow_ne_zero _ varC_ne_zero) (zpow_ne_zero _ one_ne_zero))
    rw [one_zpow, div_one] at hden_zb
    have hnum_zb := hp_sub hbc_zb hsum_zb; rw [sub_zero, ← uAuxA0_eq hN] at hnum_zb
    have hz := hp_div hnum_zb hden_zb (univ_one_sub_eps_div_c_ne_zero hN) h1mEM
    rwa [mul_div_cancel_left₀ _ (univ_one_sub_eps_div_c_ne_zero (K := K) hN), one_div] at hz
  have hD_zb : ZB (varEps K N / varC K N) E :=
    div_one E ▸ hp_div he hc varC_ne_zero one_ne_zero
  have hv22 : ZB (univV2N2 (K := K) hN) (-(1 - E) * (A₀ - 1)) := by
    have hu1 := huZ 1 (by omega); rw [Nat.cast_one] at hu1
    rw [univV2N2, div_eq_mul_inv, inv_univV1_eq hN]; simpa [neg_one_mul, ← neg_mul] using
      hp_mul (hp_mul hu22 hu1) (hp_mul (hp_mul (hp1 3 hc) (hp_sub hc hD_zb)) (hp_sub ha0 hp_one))
  have hden_zb : ZB (univV2N3Den (K := K) hN) (-(1 - E) * A₀) := by
    have hz := hp_sub (hp_div hv22 hu23 (univU_ne_zero hN _) one_ne_zero) (hp_div
        (hp_mul (hp_pow hD_zb 3) (hp_sub hc hD_zb))
        (by simpa using hp_mul (hp_pow he 3) (hα 1 (by omega)))
        (mul_ne_zero (pow_ne_zero 3 varEps_ne_zero) (univParams_α_ne_zero 1)) (pow_ne_zero 3 hE))
    rwa [show -(1 - E) * (A₀ - 1) / 1 - E ^ 3 * (1 - E) / E ^ 3 = -(1 - E) * A₀ by
      field_simp; ring] at hz
  refine fun h0 ↦ ?_; rcases hden_zb with ⟨p, hp1, hx', _, hpx⟩; rw [h0, div_eq_zero_iff] at hx'
  have hp0 : p.1 = 0 := IsFractionRing.injective (MvPolynomial (SymVar N) K) (RatFuncN K N)
    (by simpa using hx'.resolve_right hp1)
  exact mul_ne_zero (neg_ne_zero.mpr h1mE) (inv_ne_zero h1mEM) (by simpa [hp0, A₀] using hpx.symm)

private theorem univVExt_ne_zero (hN : 1 ≤ N) (m : ℤ) : univVExt (K := K) hN m ≠ 0 := by
  dsimp only [univVExt]; split_ifs
  · exact univV_window_ne_zero hN (by omega) (by omega)
  · exact div_ne_zero (mul_ne_zero (univU_ne_zero hN _) (univU_ne_zero hN _))
      (univV_window_ne_zero hN (by omega) (by omega))
  · exact div_ne_zero (univU_ne_zero hN _) (mul_ne_zero (div_ne_zero (pow_ne_zero 3 varC_ne_zero)
      (pow_ne_zero 3 (div_ne_zero varEps_ne_zero varC_ne_zero))) (univV2N3Den_ne_zero hN))
  · exact one_ne_zero

private theorem univVExt_ode1DBe_zero (hN : 1 ≤ N) :
    ode1DBe N (univU (K := K) hN) (univVExt hN) 0 := by
  rw [ode1DBe_def]; simp only [mul_zero, zero_add]
  rw [univVExt_win hN (m := 1) (by omega) (by omega), univVExt_2N2, univV2N2]
  have := univU_ne_zero (K := K) hN (2 * (N : ℤ) + 2)
  have := univV_window_ne_zero (K := K) hN (m := 1) (by omega) (by omega); field_simp; ring

private theorem univVExt_ode1DCe_succ_eq (hN : 1 ≤ N) :
    univU (K := K) hN (2 * (N : ℤ) + 2) / univVExt hN (2 * (N : ℤ) + 3) -
      varC K N ^ 3 * univVExt hN (2 * (N : ℤ) + 2) / ((varEps K N / varC K N) ^ 3 *
        univU hN (2 * (N : ℤ) + 3)) + varC K N ^ 3 * (varC K N - varEps K N / varC K N) /
        (varEps K N ^ 3 * (univParams K N).α 1) = 0 := by
  have hden := univV2N3Den_ne_zero (K := K) hN; rw [univVExt_2N2, univVExt_2N3, univV2N3]
  have := univU_ne_zero (K := K) hN (2 * (N : ℤ) + 2); have := varC_ne_zero (K := K) (N := N)
  have := univU_ne_zero (K := K) hN (2 * (N : ℤ) + 3); have := varEps_ne_zero (K := K) (N := N)
  have := univParams_α_ne_zero (K := K) (N := N) 1
  field_simp; dsimp only [univV2N3Den]; field_simp; ring

private theorem univVExt_ode1DCe_succ (hN : 1 ≤ N) : ode1DCe (univParams K N).α
    (univParams K N).γ (univParams K N).δ (univU (K := K) hN) (univVExt hN) (N + 1) := by
  have hc := varC_ne_zero (K := K) (N := N); have he := varEps_ne_zero (K := K) (N := N)
  have hper := (univParams K N).alpha_periodic 1
  rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ hc] at hper
  rw [ode1DCe_def, univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, show 2 * ((N : ℤ) + 1) =
      1 + (2 * (N : ℤ) + 1) by ring, hper, show 1 + (2 * (N : ℤ) + 1) = 2 * (N : ℤ) + 2 by ring,
    show 2 * (N : ℤ) + 2 + 1 = 2 * (N : ℤ) + 3 by ring, ← mul_assoc,
    show varEps K N ^ (2 * (N : ℤ) + 2) * varEps K N ^ (-2 * (N : ℤ) + 1) = varEps K N ^ 3 by
      rw [← zpow_add₀ he, show (2 * (N : ℤ) + 2) + (-2 * (N : ℤ) + 1) = 3 by ring, zpow_ofNat]]
  exact univVExt_ode1DCe_succ_eq hN

private theorem ode1_pair_alg {L : Type*} [Field L] {u1 u2 u22 u23 v1 v2 v22 v23 c ε d α₁ β₀
    ε2N : L} (hc : c ≠ 0) (hε : ε ≠ 0) (hd_eq : d = ε / c) (hα : α₁ ≠ 0) (hε2N : ε2N ≠ 0)
    (hu1 : u1 ≠ 0) (hu22 : u22 ≠ 0) (hu23 : u23 ≠ 0) (hv1 : v1 ≠ 0) (hv22 : v22 ≠ 0)
    (hv23 : v23 ≠ 0)
    (h1 : u22 / v23 - c ^ 3 * v22 / (d ^ 3 * u23) + c ^ 3 * (c - d) / (ε ^ 3 * α₁) = 0)
    (h2 : u1 / v22 - v1 / u22 = 0) (h3 : u2 / v1 - c * v2 / (d * u1) + c * (c - d) / α₁ = 0)
    (h4 : u1 / u23 + c⁻¹ ^ 4 * (u2 / u22) + α₁ * β₀ * c⁻¹ ^ 3 / (ε2N / ε) = 0) :
    (u2 / v23 - c ^ 4 * v2 / (d ^ 4 * u23) - β₀ * c ^ 4 * (c - d) / (ε2N * ε ^ 2) = 0) ∧
      (v1 / v23 + d⁻¹ ^ 4 * (v2 / v22) + α₁ * β₀ * d⁻¹ ^ 3 / (ε2N / ε) = 0) := by
  subst hd_eq; have := div_ne_zero hε hc; constructor
  · rw [show u2 / v23 - c ^ 4 * v2 / ((ε / c) ^ 4 * u23) - β₀ * c ^ 4 * (c - ε / c) /
        (ε2N * ε ^ 2) = (u2 / u22) * (u22 / v23 - c ^ 3 * v22 / ((ε / c) ^ 3 * u23) +
          c ^ 3 * (c - ε / c) / (ε ^ 3 * α₁)) - (c ^ 3 * u2 * v22 / ((ε / c) ^ 3 * v1 * u23)) *
          (u1 / v22 - v1 / u22) + (c ^ 3 * u1 / ((ε / c) ^ 3 * u23)) * (u2 / v1 -
          c * v2 / ((ε / c) * u1) + c * (c - ε / c) / α₁) - (c ^ 7 * (c - ε / c) /
          (ε ^ 3 * α₁)) * (u1 / u23 + c⁻¹ ^ 4 * (u2 / u22) + α₁ * β₀ * c⁻¹ ^ 3 / (ε2N / ε)) by
        field_simp; ring, h1, h2, h3, h4]; ring
  · rw [show v1 / v23 + (ε / c)⁻¹ ^ 4 * (v2 / v22) + α₁ * β₀ * (ε / c)⁻¹ ^ 3 / (ε2N / ε) =
        (v1 / u22) * (u22 / v23 - c ^ 3 * v22 / ((ε / c) ^ 3 * u23) + c ^ 3 * (c - ε / c) /
          (ε ^ 3 * α₁)) + (-(c ^ 3 * v22 / ((ε / c) ^ 3 * u23)) + u2 / (c * (ε / c) ^ 3 * v1) +
          (c - ε / c) / ((ε / c) ^ 3 * α₁)) * (u1 / v22 - v1 / u22) - (u1 /
          (c * (ε / c) ^ 3 * v22)) * (u2 / v1 - c * v2 / ((ε / c) * u1) + c * (c - ε / c) / α₁) +
        (c ^ 3 / (ε / c) ^ 3) * (u1 / u23 + c⁻¹ ^ 4 * (u2 / u22) +
          α₁ * β₀ * c⁻¹ ^ 3 / (ε2N / ε)) by field_simp; ring, h1, h2, h3, h4]; ring

private theorem univVExt_ode1_pair (hN : 1 ≤ N) :
    ode1DBo N (univParams K N).β₀ (univParams K N).γ (univParams K N).δ
        (univU (K := K) hN) (univVExt hN) 1 ∧
      ode1DA' N (univParams K N).α (univParams K N).β₀ (univParams K N).γ (univParams K N).δ
        (univVExt hN) 1 := by
  have hc := varC_ne_zero (K := K) (N := N); have he := varEps_ne_zero (K := K) (N := N)
  have hzpow : varEps K N ^ (2 * (N : ℤ)) = varEps K N ^ (2 * N) := by
    rw [show 2 * (N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  have hbe0 := (ode1DBe_def _ _ _ _).mp (univVExt_ode1DBe_zero (K := K) hN)
  simp only [mul_zero, zero_add] at hbe0
  have hco0 := (ode1DCo_def _ _ _ _ _ _).mp
    (univUV_ode1DCo (K := K) hN (l := 0) le_rfl (by omega))
  simp only [mul_zero, zpow_zero, one_mul, zero_add] at hco0
  rw [univParams_γ, univParams_δ, ← univVExt_win hN (m := 1) (by omega) (by omega),
    ← univVExt_win hN (m := 2) (by omega) (by omega)] at hco0
  have ha1 := (ode1DA_def _ _ _ _ _ _ _).mp (univU_ode1DA (K := K) hN 1)
  rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, gammaSeq_odd Int.not_even_one,
    show (1 : ℤ) + 1 = 2 by rfl, show 1 + 2 * (N : ℤ) + 2 = 2 * (N : ℤ) + 3 by ring,
    show 1 + 2 * (N : ℤ) + 1 = 2 * (N : ℤ) + 2 by ring, zpow_sub₀ he, zpow_one, hzpow] at ha1
  have halg := ode1_pair_alg hc he rfl (univParams_α_ne_zero 1) (pow_ne_zero (2 * N) he)
    (univU_ne_zero hN 1) (univU_ne_zero hN _) (univU_ne_zero hN _) (univVExt_ne_zero hN 1)
    (univVExt_ne_zero hN _) (univVExt_ne_zero hN _) (univVExt_ode1DCe_succ_eq hN) hbe0 hco0 ha1
  refine ⟨?_, ?_⟩
  · rw [ode1DBo_def, univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, show 2 * (1 : ℤ) +
        2 * (N : ℤ) + 1 = 2 * (N : ℤ) + 3 by ring, show 2 * (1 : ℤ) = 2 by rfl, show 2 *
        (1 + (N : ℤ)) = 2 * (N : ℤ) + 2 by ring, zpow_add₀ he, hzpow, zpow_ofNat]; exact halg.1
  · rw [ode1DA'_def, univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, gammaSeq_odd
        Int.not_even_one, show (1 : ℤ) + 1 = 2 by rfl, show 1 + 2 * (N : ℤ) + 2 =
        2 * (N : ℤ) + 3 by ring, show 1 + 2 * (N : ℤ) + 1 = 2 * (N : ℤ) + 2 by ring,
      zpow_sub₀ he, zpow_one, hzpow]; exact halg.2

private theorem ode0_pair_alg {L : Type*} [Field L] {u0 u1 u21 u22 v0 v1 v21 v22 c ε d β₀ ε2N : L}
    (hc : c ≠ 0) (hε : ε ≠ 0) (hd_eq : d = ε / c) (hε2N : ε2N ≠ 0)
    (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0) (hu21 : u21 ≠ 0) (hu22 : u22 ≠ 0)
    (hv1 : v1 ≠ 0) (hv21 : v21 ≠ 0) (hv22 : v22 ≠ 0)
    (h1 : u0 / v21 - c ^ 4 * v0 / (d ^ 4 * u21) - β₀ * c ^ 4 * (c - d) / ε2N = 0)
    (h2 : u0 / v1 - c ^ 3 * v0 / (d ^ 3 * u1) + c ^ 3 * (c - d) = 0)
    (h3 : u1 / v22 - v1 / u22 = 0)
    (h4 : u0 / u22 + c ^ 4 * (u1 / u21) + β₀ * c ^ 3 / (ε2N / ε) = 0) :
    (u22 / v21 - c * v22 / (d * u21) + c * (c - d) / ε = 0) ∧
      (v0 / v22 + d ^ 4 * (v1 / v21) + β₀ * d ^ 3 / (ε2N / ε) = 0) := by
  subst hd_eq; have := div_ne_zero hε hc; constructor
  · rw [show u22 / v21 - c * v22 / ((ε / c) * u21) + c * (c - ε / c) / ε = (u22 / u0) *
        (u0 / v21 - c ^ 4 * v0 / ((ε / c) ^ 4 * u21) - β₀ * c ^ 4 * (c - ε / c) / ε2N) -
        (c * u1 * u22 / ((ε / c) * u0 * u21)) * (u0 / v1 - c ^ 3 * v0 / ((ε / c) ^ 3 * u1) +
          c ^ 3 * (c - ε / c)) + (c * u22 * v22 / ((ε / c) * v1 * u21)) *
          (u1 / v22 - v1 / u22) + ((c - ε / c) * u22 / ((ε / c) * u0)) *
          (u0 / u22 + c ^ 4 * (u1 / u21) + β₀ * c ^ 3 / (ε2N / ε)) by field_simp; ring,
      h1, h2, h3, h4]; ring
  · rw [show v0 / v22 + (ε / c) ^ 4 * (v1 / v21) + β₀ * (ε / c) ^ 3 / (ε2N / ε) =
        ((ε / c) ^ 4 * v1 / u0) * (u0 / v21 - c ^ 4 * v0 / ((ε / c) ^ 4 * u21) -
          β₀ * c ^ 4 * (c - ε / c) / ε2N) - (c * (ε / c) ^ 3 * u1 * v1 / (u0 * u21) +
          (ε / c) ^ 3 * u1 / (c ^ 3 * v22)) * (u0 / v1 - c ^ 3 * v0 / ((ε / c) ^ 3 * u1) +
          c ^ 3 * (c - ε / c)) + ((ε / c) ^ 3 * u0 / (c ^ 3 * v1) +
          (ε / c) ^ 3 * (c - ε / c)) * (u1 / v22 - v1 / u22) + ((ε / c) ^ 3 / c ^ 3 +
          (ε / c) ^ 3 * (c - ε / c) * v1 / u0) * (u0 / u22 + c ^ 4 * (u1 / u21) +
          β₀ * c ^ 3 / (ε2N / ε)) by field_simp; ring, h1, h2, h3, h4]; ring

private theorem univVExt_ode0_pair (hN : 1 ≤ N) :
    ode1DCo (univParams K N).α (univParams K N).γ (univParams K N).δ
        (univU (K := K) hN) (univVExt hN) N ∧
      ode1DA' N (univParams K N).α (univParams K N).β₀ (univParams K N).γ (univParams K N).δ
        (univVExt hN) 0 := by
  have hc := varC_ne_zero (K := K) (N := N); have he := varEps_ne_zero (K := K) (N := N)
  have hzpow : varEps K N ^ (2 * (N : ℤ)) = varEps K N ^ (2 * N) := by
    rw [show 2 * (N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  have hce0 := (ode1DCe_def _ _ _ _ _ _).mp
    (univUV_ode1DCe (K := K) hN (l := 0) le_rfl (by omega))
  simp only [mul_zero, zpow_zero, one_mul, zero_add, univParams_α_zero, div_one] at hce0
  rw [univParams_γ, univParams_δ, ← univVExt_win hN (m := 0) (by omega) (by omega),
    ← univVExt_win hN (m := 1) (by omega) (by omega)] at hce0
  have hbo0 := (ode1DBo_def _ _ _ _ _ _ _).mp (univUV_ode1DBo_zero (K := K) hN)
  simp only [mul_zero, zero_add] at hbo0
  rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, hzpow, ← univVExt_win hN (m := 0)
      (by omega) (by omega), ← univVExt_win hN (m := 2 * (N : ℤ) + 1) (by omega)
      (by omega)] at hbo0
  have hbe0 := (ode1DBe_def _ _ _ _).mp (univVExt_ode1DBe_zero (K := K) hN)
  simp only [mul_zero, zero_add] at hbe0
  have ha0 := (ode1DA_def _ _ _ _ _ _ _).mp (univU_ode1DA (K := K) hN 0)
  rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, gammaSeq_even Even.zero, zero_add,
    show (0 : ℤ) + 1 = 1 by rfl, univParams_α_zero, one_mul, zpow_sub₀ he, zpow_one, hzpow] at ha0
  have halg := ode0_pair_alg hc he rfl (pow_ne_zero (2 * N) he) (univU_ne_zero hN 0)
    (univU_ne_zero hN 1) (univU_ne_zero hN _) (univU_ne_zero hN _) (univVExt_ne_zero hN 1)
    (univVExt_ne_zero hN _) (univVExt_ne_zero hN _) hbo0 hce0 hbe0 ha0
  refine ⟨?_, ?_⟩
  · have hper := (univParams K N).alpha_periodic 0
    rw [zero_add, univParams_α_zero, mul_one, univParams_γ, univParams_δ,
      mul_div_cancel₀ _ hc] at hper
    rw [ode1DCo_def, univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, hper, show varEps K N ^
        (2 * (N : ℤ)) * varEps K N ^ (-2 * (N : ℤ) + 1) = varEps K N by rw [← zpow_add₀ he,
        show 2 * (N : ℤ) + (-2 * (N : ℤ) + 1) = 1 by ring, zpow_one]]; exact halg.1
  · rw [ode1DA'_def, univParams_γ, univParams_δ, mul_div_cancel₀ _ hc, gammaSeq_even Even.zero,
      zero_add, show (0 : ℤ) + 1 = 1 by rfl, univParams_α_zero, one_mul, zpow_sub₀ he, zpow_one,
      hzpow]; exact halg.2

private noncomputable def sigmaUnivParams (hN : 1 ≤ N) : StaircaseParams (RatFuncN K N) N where
  α := sigma2DAlpha (univParams K N).γ (univParams K N).δ (univParams K N).α
  β₀ := ((univParams K N).γ * (univParams K N).δ) ^ (-2 : ℤ) * (univParams K N).β₀
  γ := (univParams K N).γ; δ := (univParams K N).δ; a i := varAExt K N (i.1 + 2)
  b := (univParams K N).q ^ 2 * (univParams K N).b; c := (univParams K N).c
  q := (univParams K N).q; t := (univParams K N).t
  alpha_periodic l := by
    simp only [sigma2DAlpha_apply, show l + (2 * (N : ℤ) + 1) + 2 = (l + 2) +
      (2 * (N : ℤ) + 1) by ring, (univParams K N).alpha_periodic (l + 2)]; ring
  c_eq := (univParams K N).c_eq; q_eq := (univParams K N).q_eq; eps_eq := (univParams K N).eps_eq
  a_succ_pow i := by
    have hε : (univParams K N).γ * (univParams K N).δ ≠ 0 := by
      rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero]; exact varEps_ne_zero
    simp only [Fin.val_succ, sigma2DAlpha_apply, mul_div_mul_left _ _ (zpow_ne_zero (2 : ℤ) hε)]
    rw [show ((i.1 + 1 : ℕ) : ℤ) + 2 = ((i.1 : ℤ) + 2) + 1 by push_cast; ring, ← univParams_aExt,
      (univParams K N).aExt_succ_pow (univParams_nonzero (K := K) (N := N))]; congr 2
  prod_a := by
    rw [show (∏ i : Fin (2 * N + 1), varAExt K N (i.1 + 2)) = ∏ i, sigmaEquiv (K := K) hN
        (varAFin K N i) by simp [sigmaEquiv_varAFin],
      ← map_prod, prod_varAFin, sigmaEquiv_varQ, univParams_q]
  b_eq := by
    let P := univParams K N; have hε : P.γ * P.δ ≠ 0 := by
      rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero]; exact varEps_ne_zero
    let T : ℤ → RatFuncN K N := fun y ↦ ∏ k : Fin (2 * N), varAExt K N (y + k.1) ^ (2 * N - k.1)
    have hT : ∀ y : ℤ, varAExt K N y ^ (2 * N + 1) * T (y + 1) = varQ K N * T y := fun y ↦ by
      have hq : (∏ i ∈ Finset.range (2 * N + 1), varAExt K N (y + i)) = varQ K N := by
        rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ varAExt K N (y + i)), ← univParams_q,
          ← univParams_aExt]; exact P.prod_aExt_shift y
      dsimp only [T]
      rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ varAExt K N (y + 1 + k) ^ (2 * N - k)),
        Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ varAExt K N (y + k) ^ (2 * N - k)), ← hq,
        Finset.prod_range_succ, mul_right_comm, ← Finset.prod_mul_distrib, show (∏ i ∈
          Finset.range (2 * N), varAExt K N (y + i) * varAExt K N (y + i) ^ (2 * N - i)) =
          ∏ i ∈ Finset.range (2 * N), varAExt K N (y + i) ^ (2 * N + 1 - i) from
          Finset.prod_congr rfl fun i hi ↦ by have := Finset.mem_range.mp hi; rw [← pow_succ',
            show 2 * N - i + 1 = 2 * N + 1 - i by omega]]
      obtain ⟨m, hm⟩ : ∃ m, 2 * N = m + 1 := ⟨2 * N - 1, by omega⟩
      rw [hm, Finset.prod_range_succ, Finset.prod_range_succ', Nat.sub_zero, Nat.cast_zero,
        add_zero, show (∏ k ∈ Finset.range m, varAExt K N (y + 1 + k) ^ (m + 1 - k)) = ∏ x ∈
          Finset.range m, varAExt K N (y + ((x + 1 : ℕ) : ℤ)) ^ (m + 1 + 1 - (x + 1)) from
          Finset.prod_congr rfl fun k _ ↦ by
            rw [show m + 1 + 1 - (k + 1) = m + 1 - k by omega]; congr 2; push_cast; ring,
        show m + 1 - m = 1 by omega, pow_one, show y + 1 + (m : ℤ) = y + ((m + 1 : ℕ) : ℤ) by
          push_cast; ring]; ring
    have hα1 : (univParams K N).α 1 = (univParams K N).α 0 * varAExt K N 1 ^ (2 * N + 1) := by
      simpa using univParams_α_add_one (K := K) (N := N) 0
    have hα2 : (univParams K N).α 2 = (univParams K N).α 1 * varAExt K N 2 ^ (2 * N + 1) := by
      simpa using univParams_α_add_one (K := K) (N := N) 1
    have hT1 : (∏ k : Fin (2 * N), P.a k.succ ^ (2 * N - k.1)) = T 1 := Finset.prod_congr rfl
      fun k _ ↦ by rw [univParams_a, varAFin_succ, ← varAExt_succ_nat k]; congr 2; ring
    have hT3 : (∏ k : Fin (2 * N), varAExt K N (k.succ.1 + 2) ^ (2 * N - k.1)) = T 3 :=
      Finset.prod_congr rfl fun k _ ↦ by congr 2; rw [Fin.val_succ]; push_cast; ring
    have hz : (P.γ * P.δ) ^ (2 : ℤ) * (P.γ * P.δ) ^ (-2 : ℤ) = 1 := by
      rw [← zpow_add₀ hε]; norm_num
    have h1 := hT 1; have h2 := hT 2; norm_num at h1 h2
    simp only [sigma2DAlpha_apply, zero_add, hT3]; dsimp only [P] at *
    rw [show (univParams K N).q ^ 2 * (univParams K N).b = varQ K N * (univParams K N).α 0 *
        (univParams K N).β₀ * (varQ K N * T 1) by
          rw [(univParams K N).b_eq, hT1, univParams_q]; ring,
      ← h1, show varQ K N * (univParams K N).α 0 * (univParams K N).β₀ *
        (varAExt K N 1 ^ (2 * N + 1) * T 2) = (univParams K N).α 0 * (univParams K N).β₀ *
        varAExt K N 1 ^ (2 * N + 1) * (varQ K N * T 2) by ring,
      ← h2, hα2, hα1, ← mul_one ((univParams K N).α 0 * _ * _), ← hz]; ring

private theorem sigmaUnivParams_nonzero (hN : 1 ≤ N) : (sigmaUnivParams (K := K) hN).Nonzero := by
  have hP := (StaircaseParams.nonzero_def _).mp (univParams_nonzero (K := K) (N := N))
  rw [StaircaseParams.nonzero_def]
  refine ⟨fun l ↦ ?_, hP.2.1, hP.2.2.1, hP.2.2.2.1, fun _ ↦ varAExt_ne_zero _⟩
  change sigma2DAlpha (univParams K N).γ (univParams K N).δ (univParams K N).α l ≠ 0
  rw [sigma2DAlpha_apply]
  exact mul_ne_zero (zpow_ne_zero _ (mul_ne_zero hP.2.1 hP.2.2.1)) (hP.1 _)

private theorem sigmaEquiv_ratG (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sigmaEquiv (K := K) hN (ratG hN i) = seqRatio (univVExt hN) (i.1 + 3) := by
  let P := univParams K N; have hc : varC K N ≠ 0 := varC_ne_zero
  have he : P.γ * P.δ = varEps K N := by rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ hc]
  have hpow : ∀ m : ℤ, varEps K N ^ (2 * m) * varEps K N ^ (2 : ℤ) =
      varEps K N ^ (2 * (m + 1)) := fun m ↦ by rw [← zpow_add₀ varEps_ne_zero]; congr 1; ring
  have h := map_ratG_eq_seqRatio hN (sigmaEquiv (K := K) hN) (sigmaUnivParams_nonzero hN)
    (U' := fun m ↦ univU hN (m + 2)) (V' := fun m ↦ univVExt hN (m + 2))
    (fun j ↦ by rw [sigmaEquiv_varAFin]; rfl)
    (by rw [sigmaEquiv_varB]; change P.q ^ 2 * P.b = _; rw [univParams_q, univParams_b])
    (by rw [sigmaEquiv_varC, ← univParams_c]; rfl) (by rw [sigmaEquiv_varQ, ← univParams_q]; rfl)
    (by rw [sigmaEquiv_varEps]; exact he) (fun j ↦ by
      rw [sigmaEquiv_varF, ← seqRatio_univU hN, seqRatio_apply, seqRatio_apply]
      exact congrArg₂ (· / ·) (congrArg (univU hN) (by ring)) (congrArg (univU hN) (by ring)))
    (univParams_gamma_ne_delta hN) (fun m _ _ ↦ univU_ne_zero hN _)
    (fun m _ _ ↦ univVExt_ne_zero hN _) (fun l hl0 hlN ↦ by
      have hce : ode1DCe P.α P.γ P.δ (univU (K := K) hN) (univVExt hN) (l + 1) := by
        rcases eq_or_lt_of_le hlN with rfl | _
        · exact univVExt_ode1DCe_succ hN
        · have h0 := univUV_ode1DCe (K := K) hN (l := l + 1) (by omega) (by omega)
          rw [ode1DCe_def, ← univVExt_win hN (m := 2 * (l + 1)) (by omega) (by omega),
            ← univVExt_win hN (m := 2 * (l + 1) + 1) (by omega) (by omega)] at h0; exact h0
      rw [ode1DCe_def] at hce ⊢; dsimp only [sigmaUnivParams]
      rw [sigma2DAlpha_apply, ← mul_assoc, he, hpow l, ← he, show 2 * l + 2 = 2 * (l + 1) by ring,
        show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring]; exact hce) (fun l hl0 hlN ↦ by
      have hco : ode1DCo P.α P.γ P.δ (univU (K := K) hN) (univVExt hN) (l + 1) := by
        by_cases hln : l + 1 = N
        · rw [hln]; exact (univVExt_ode0_pair hN).1
        · have h0 := univUV_ode1DCo (K := K) hN (l := l + 1) (by omega) (by omega)
          rw [ode1DCo_def, ← univVExt_win hN (m := 2 * (l + 1) + 1) (by omega) (by omega),
            ← univVExt_win hN (m := 2 * (l + 1) + 2) (by omega) (by omega)] at h0; exact h0
      rw [ode1DCo_def] at hco ⊢; dsimp only [sigmaUnivParams]
      rw [sigma2DAlpha_apply, ← mul_assoc, he, hpow l, ← he, show 2 * l + 2 + 2 =
        2 * (l + 1) + 2 by ring, show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring]; exact hco) (by
      have hbo := (univVExt_ode1_pair (K := K) hN).1
      rw [ode1DBo_def] at hbo ⊢; dsimp only [sigmaUnivParams, P] at *
      simp only [mul_zero, zero_add] at hbo ⊢; rw [show (2 : ℤ) * 1 = 2 by rfl] at hbo
      rw [he, show varEps K N ^ (-2 : ℤ) * (univParams K N).β₀ * (univParams K N).γ ^ 4 *
          ((univParams K N).γ - (univParams K N).δ) / varEps K N ^ (2 * (N : ℤ)) =
          (univParams K N).β₀ * (univParams K N).γ ^ 4 * ((univParams K N).γ -
            (univParams K N).δ) / varEps K N ^ (2 * (1 + (N : ℤ))) by
        rw [show 2 * (1 + (N : ℤ)) = 2 * (N : ℤ) + 2 by ring, zpow_add₀ varEps_ne_zero,
          zpow_neg, zpow_ofNat]; field_simp]
      simpa only [he, show (0 : ℤ) + 2 = 2 by rfl,
        show 2 * (N : ℤ) + 1 + 2 = 2 + 2 * (N : ℤ) + 1 by ring] using hbo) i
  rw [h, seqRatio_apply, seqRatio_apply]
  exact congrArg₂ (· / ·) (congrArg (univVExt hN) (by ring)) (congrArg (univVExt hN) (by ring))

private theorem muEquiv_ratF_shift_step (hN : 1 ≤ N) {l : ℤ} (hODE : ode1DA' N
    (univParams K N).α (univParams K N).β₀ (univParams K N).γ (univParams K N).δ (univVExt hN) l)
    (hagree : ∀ j : ℤ, l + 1 ≤ j → j ≤ l + 2 * (N : ℤ) →
      muEquiv (K := K) hN (ratF hN j) = seqRatio (univVExt hN) j) :
    muEquiv (K := K) hN (ratF hN (l + 2 * (N : ℤ) + 1)) =
      seqRatio (univVExt hN) (l + 2 * (N : ℤ) + 1) := by
  have hF := congrArg (muEquiv (K := K) hN) ((redFOdeEq_def _ _ _ _ _ _ _).mp
    (ratF_redFOdeEq (K := K) hN l))
  simp only [map_add, map_mul, map_pow, map_neg, map_div₀, map_prod, map_zpow₀,
    muEquiv_varAExt, muEquiv_varB, muEquiv_varQ] at hF
  rw [show gammaSeq (varC K N) l = varLambda K N l from rfl, muEquiv_varLambda hN l] at hF
  have hG := (ode1DA'_iff_redGOdeEq hN (univParams_nonzero (K := K) (N := N))
    (univVExt_ne_zero hN) l).mp hODE
  rw [redGOdeEq_def, univParams_aExt, univParams_b, univParams_c, univParams_q, univParams_γ,
    univParams_δ, mul_div_cancel₀ _ varC_ne_zero] at hG
  have hpr : ∀ (S : Finset ℕ) (f : ℕ → ℤ), (∀ k ∈ S, l + 1 ≤ f k ∧ f k ≤ l + 2 * (N : ℤ)) →
      (∏ k ∈ S, muEquiv (K := K) hN (ratF hN (f k))) = ∏ k ∈ S, seqRatio (univVExt hN) (f k) :=
    fun S f hf ↦ Finset.prod_congr rfl fun k hk ↦ hagree _ (hf k hk).1 (hf k hk).2
  rw [hpr _ _ (fun k hk ↦ by have := Finset.mem_Icc.mp hk; constructor <;> omega),
    hpr _ _ (fun k hk ↦ by have := Finset.mem_Icc.mp hk; constructor <;> omega),
    hagree (l + 1) (by omega) (by omega)] at hF
  have hmul : (muEquiv (K := K) hN (ratF hN (l + 2 * (N : ℤ) + 1)) - seqRatio (univVExt hN)
      (l + 2 * (N : ℤ) + 1)) * (seqRatio (univVExt hN) (l + 1) * ∏ k ∈ Finset.Icc 1 (N - 1),
      seqRatio (univVExt hN) (l + 2 * (k : ℤ) + 1)) = 0 := by linear_combination hF - hG
  have hfac : seqRatio (univVExt (K := K) hN) (l + 1) * ∏ k ∈ Finset.Icc 1 (N - 1),
      seqRatio (univVExt hN) (l + 2 * (k : ℤ) + 1) ≠ 0 := mul_ne_zero (div_ne_zero
    (univVExt_ne_zero hN _) (univVExt_ne_zero hN _)) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      div_ne_zero (univVExt_ne_zero hN _) (univVExt_ne_zero hN _))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hfac)

/-- Commutativity relation $\sigma \mu = \mu \sigma$ (`\eqref{eqn:relations_sigma_w_mu}`). -/
theorem sigmaEquiv_mul_muEquiv (hN : 1 ≤ N) :
    sigmaEquiv (K := K) hN * muEquiv hN = muEquiv hN * sigmaEquiv hN := by
  refine algEquiv_ext_coords (fun _ ↦ by simp [AlgEquiv.mul_apply]) (by simp [AlgEquiv.mul_apply])
    (by simp [AlgEquiv.mul_apply]) (by simp [AlgEquiv.mul_apply]) fun i ↦ ?_
  simp only [AlgEquiv.mul_apply, muEquiv_varF, sigmaEquiv_varF, sigmaEquiv_ratG hN i]
  have hwin : ∀ j : ℤ, 1 ≤ j → j ≤ 2 * (N : ℤ) → muEquiv (K := K) hN (ratF hN j) =
      seqRatio (univVExt hN) j := fun j hj0 hj1 ↦ by
    let fj : Fin (2 * N) := ⟨(j - 1).toNat, by omega⟩
    rw [← show (fj.1 : ℤ) + 1 = j by dsimp [fj]; omega, ratF_natCast hN fj, muEquiv_varF,
      ← seqRatio_univV hN fj, seqRatio_apply, seqRatio_apply,
      univVExt_win hN (by omega) (by omega), univVExt_win hN (by omega) (by omega)]
  have h2N1 : muEquiv (K := K) hN (ratF hN (2 * (N : ℤ) + 1)) =
      seqRatio (univVExt hN) (2 * (N : ℤ) + 1) := by
    simpa using muEquiv_ratF_shift_step hN (univVExt_ode0_pair hN).2 fun j hj0 hj1 ↦
      hwin j (by omega) (by omega)
  by_cases h1 : i.1 + 3 ≤ 2 * N
  · exact (hwin (i.1 + 3) (by omega) (by omega)).symm
  · by_cases h2 : i.1 + 3 = 2 * N + 1
    · rw [show ((i.1 : ℤ) + 3) = 2 * (N : ℤ) + 1 by omega]; exact h2N1.symm
    · rw [show ((i.1 : ℤ) + 3) = 1 + 2 * (N : ℤ) + 1 by omega]
      refine (muEquiv_ratF_shift_step hN (univVExt_ode1_pair hN).2 fun j hj0 hj1 ↦ ?_).symm
      rcases eq_or_lt_of_le hj1 with rfl | _
      · rw [add_comm 1 (2 * (N : ℤ))]; exact h2N1
      · exact hwin j (by omega) (by omega)

end GroupRelations

end Papers.arxiv_2312_16431
