module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Conner, Mateusz Michalek, Michael
   Schindler, Balazs Szendroi, "Polynomial systems admitting a simultaneous solution",
   arXiv:2306.02085, https://arxiv.org/abs/2306.02085, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.12.015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02085.CascadingMatrix
public import Papers.arxiv_2306_02085.HilbertBound

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Amplified Hilbert Function Lower Bound via Submatrix Cramer Relations

This module amplifies the baseline Hilbert function lower bound of `HilbertBound.lean` by a
factor of $d$ for $2 \le n$ and $1 \le d$, constructing $d$ independent homogeneous families
via Cramer's rule on the $(2d - 2) \times (2d - 1)$ top rows of the cascading matrix $M_{d-1}$.

## Main declarations

- `Papers.arxiv_2306_02085.hilbertFunction_resultantIdeal_ge_amplified`: for $2 \le n$ and
  $1 \le d$, there exists $e_{\mathrm{shift}} \in \mathbb{N}$ such that for all
  $m \ge e_{\mathrm{shift}} + 1$,
  $$d\left(\binom{m - e_{\mathrm{shift}} - 1 + nd}{nd - 1} +
    n\binom{m - e_{\mathrm{shift}} - 1 + nd}{nd}\right) \le H_{K[a_{i,j}]/I_{d,n}}(m).$$

## Source correspondence

- `main.tex` (Section 2, Corollary 2, `\label{cor:degdimdn}`,
  line 132, and Section 3, line 369): supplies the sharp lower bound matching the initial ideal
  upper bound $(nd) \binom{m + nd}{nd}$ so that $\dim X_{d,n} = \deg X_{d,n} = nd$.
-/

@[expose] public section

namespace Papers.arxiv_2306_02085

open MvPolynomial
open scoped Matrix

section HilbertAsymptotics

private lemma lexOpt_lt_of_none_lt {n d : ℕ}
    [instOpt : LinearOrder (Option (Fin n × Fin d))]
    {e₁ e₂ : Option (Fin n × Fin d) →₀ ℕ}
    (h : e₁ none < e₂ none) :
    e₁ none < e₂ none ∨
      e₁ none = e₂ none ∧
        ∃ i, (∀ j, @LT.lt _ instOpt.toLT j i → e₁ j = e₂ j) ∧ e₁ i < e₂ i :=
  Or.inl h

private lemma lexOpt_add_lt_add_of_lt {n d : ℕ}
    [instOpt : LinearOrder (Option (Fin n × Fin d))]
    {e₁ e₂ c : Option (Fin n × Fin d) →₀ ℕ}
    (h : e₁ none < e₂ none ∨
      e₁ none = e₂ none ∧
        ∃ i, (∀ j, @LT.lt _ instOpt.toLT j i → e₁ j = e₂ j) ∧ e₁ i < e₂ i) :
    (e₁ + c) none < (e₂ + c) none ∨
      (e₁ + c) none = (e₂ + c) none ∧
        ∃ i, (∀ j, @LT.lt _ instOpt.toLT j i → (e₁ + c) j = (e₂ + c) j) ∧
          (e₁ + c) i < (e₂ + c) i := by
  simp only [Finsupp.coe_add, Pi.add_apply]
  rcases h with hlt | ⟨heq, v, hv_eq, hv_lt⟩
  · exact Or.inl (by omega)
  · refine Or.inr ⟨by omega, v, fun w hw ↦ ?_, by omega⟩
    have := hv_eq w hw
    omega

private lemma prod_leading_support {σ K : Type*} [Field K]
    (le lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (hle_of_not_lt : ∀ a b, ¬ lt b a → le a b)
    (_hle_of_lt : ∀ a b, lt a b → le a b)
    (hnot_lt_of_le : ∀ a b, le a b → ¬ lt b a)
    (hlt_of_le_of_ne : ∀ a b, le a b → a ≠ b → lt a b)
    (hle_trans : ∀ a b c, le a b → le b c → le a c)
    (_hlt_irrefl : ∀ a, ¬ lt a a)
    (hadd_lt : ∀ a b c, lt a b → lt (a + c) (b + c))
    (hle_add : ∀ a b c, le a b → le (a + c) (b + c))
    {P Q : MvPolynomial σ K} {eP eQ : σ →₀ ℕ}
    (hP_ne : P.coeff eP ≠ 0) (hP_le : ∀ e ∈ P.support, ¬ lt eP e)
    (hQ_ne : Q.coeff eQ ≠ 0) (hQ_le : ∀ e ∈ Q.support, ¬ lt eQ e) :
    (P * Q).coeff (eP + eQ) ≠ 0 ∧
      ∀ e ∈ (P * Q).support, ¬ lt (eP + eQ) e := by
  classical
  have hP_le' : ∀ e ∈ P.support, le e eP := fun e he ↦ hle_of_not_lt e eP (hP_le e he)
  have hQ_le' : ∀ e ∈ Q.support, le e eQ := fun e he ↦ hle_of_not_lt e eQ (hQ_le e he)
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (eP, eQ)]
    · exact mul_ne_zero hP_ne hQ_ne
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : a ∈ P.support
      · by_cases hb : b ∈ Q.support
        · by_cases ha_eq : a = eP
          · subst ha_eq
            have hb_eq : b = eQ := add_left_cancel hab
            exact absurd (Prod.ext (rfl : a = a) hb_eq) hne
          · have ha_lt : lt a eP := hlt_of_le_of_ne a eP (hP_le' a ha) ha_eq
            have hlt1 : lt (a + b) (eP + b) := hadd_lt a eP b ha_lt
            have hle2 : le (eP + b) (eP + eQ) := by
              rw [add_comm eP b, add_comm eP eQ]
              exact hle_add b eQ eP (hQ_le' b hb)
            have hle_tot : le (eP + b) (eP + eQ) := hle2
            rw [hab] at hlt1
            exact absurd hlt1 (hnot_lt_of_le _ _ hle_tot)
        · rw [MvPolynomial.notMem_support_iff] at hb
          simp [hb]
      · rw [MvPolynomial.notMem_support_iff] at ha
        simp [ha]
    · intro hnot
      simp at hnot
  · intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
    have hex : ∃ ab ∈ Finset.antidiagonal e, P.coeff ab.1 * Q.coeff ab.2 ≠ 0 := by
      by_contra! hall
      exact he (Finset.sum_eq_zero hall)
    obtain ⟨⟨a, b⟩, hab, hprod⟩ := hex
    rw [Finset.mem_antidiagonal] at hab
    have ha : a ∈ P.support := MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hprod)
    have hb : b ∈ Q.support := MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hprod)
    have h1 : le (a + b) (eP + b) := hle_add a eP b (hP_le' a ha)
    have h2 : le (eP + b) (eP + eQ) := by
      rw [add_comm eP b, add_comm eP eQ]
      exact hle_add b eQ eP (hQ_le' b hb)
    rw [hab] at h1
    exact hnot_lt_of_le e (eP + eQ) (hle_trans _ _ _ h1 h2)

private lemma elimParamCoeffAlgHom_row_root_aux
    (K : Type*) [CommRing K] {n d : ℕ} (_hd : 1 ≤ d) (i : Fin n) :
    ∑ j : Fin (d + 1),
      elimParamCoeffAlgHom K n d (MvPolynomial.X (i, j)) *
        (MvPolynomial.X (none : Option (Fin n × Fin d))) ^ (d - j.1) = 0 := by
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ j : Fin d,
      elimParamCoeffAlgHom K n d (MvPolynomial.X (i, j.castSucc)) *
        (MvPolynomial.X (none : Option (Fin n × Fin d))) ^ (d - j.castSucc.1) =
      MvPolynomial.X (some (i, j)) *
        (MvPolynomial.X (none : Option (Fin n × Fin d))) ^ (d - j.1) := by
    intro j
    rw [elimParamCoeffAlgHom_X_of_lt K n d i j.castSucc j.2]
    rfl
  simp_rw [hcast]
  have hfin : (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := rfl
  rw [hfin, elimParamCoeffAlgHom_X_last]
  simp only [Nat.sub_self, pow_zero, mul_one, add_neg_cancel]

private abbrev mkOptMonOrder (n d : ℕ) [LinearOrder (Option (Fin n × Fin d))] :
    LinearOrder (Option (Fin n × Fin d) →₀ ℕ) :=
  @LinearOrder.lift' (Option (Fin n × Fin d) →₀ ℕ)
    (Lex (ℕ × Lex (Option (Fin n × Fin d) →₀ ℕ))) inferInstance
    (fun e ↦ toLex (e none, @toLex (Option (Fin n × Fin d) →₀ ℕ) e))
    (fun _ _ h ↦ ofLex.injective (Prod.mk.inj (ofLex.injective h)).2)

private lemma mkOptMonOrder_lt_iff {n d : ℕ} [instOpt : LinearOrder (Option (Fin n × Fin d))]
    (e₁ e₂ : Option (Fin n × Fin d) →₀ ℕ) :
    @LT.lt _ (mkOptMonOrder n d).toLT e₁ e₂ ↔
      e₁ none < e₂ none ∨
        e₁ none = e₂ none ∧
          ∃ i, (∀ j, @LT.lt _ instOpt.toLT j i → e₁ j = e₂ j) ∧ e₁ i < e₂ i := by
  let instL : LinearOrder (Lex (Option (Fin n × Fin d) →₀ ℕ)) := inferInstance
  refine (@Prod.Lex.lt_iff ℕ (Lex (Option (Fin n × Fin d) →₀ ℕ)) _ instL.toLT _ _).trans ?_
  simp only [ofLex_toLex, @Finsupp.Lex.lt_iff (Option (Fin n × Fin d)) ℕ _ instOpt.toLT]

private lemma hilbertFunction_resultantIdeal_mul_ge
    (K : Type*) [Field K] {n d e_h m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : e_h + 1 ≤ m)
    (g : CoeffRing K n d) (hg0 : elimParamCoeffAlgHom K n d g ≠ 0)
    (h : Fin d → CoeffRing K n d)
    (hh_hom : ∀ q : Fin d, (h q).IsHomogeneous e_h)
    (hh_map : ∀ q : Fin d,
      elimParamCoeffAlgHom K n d (h q) =
        (MvPolynomial.X (none : Option (Fin n × Fin d))) ^ q.1 * elimParamCoeffAlgHom K n d g) :
    d * (Nat.choose (m - e_h - 1 + n * d) (n * d - 1) +
        n * Nat.choose (m - e_h - 1 + n * d) (n * d)) ≤
      MvPolynomial.hilbertFunction (resultantIdeal K n d) m := by
  let m' := m - e_h
  have hm' : 1 ≤ m' := by omega
  let z0 : Fin d := ⟨0, hd⟩
  let σ := Fin n × Fin d
  let S_m' : Finset (σ →₀ ℕ) := (Finset.univ : Finset σ).finsuppAntidiag m'
  have hcard_Sm' : S_m'.card = Nat.choose (m' - 1 + n * d) (n * d - 1) := by
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.multichoose_eq]
    have h1 : n * d + m' - 1 = m' - 1 + n * d := by omega
    rw [h1]
    have h2 : m' ≤ m' - 1 + n * d := by
      have : 1 ≤ n * d := Nat.mul_pos hn hd
      omega
    rw [← Nat.choose_symm h2]
    congr 1
    omega
  have hsum_var : ∀ v₀ : σ, ∑ μ ∈ S_m', μ v₀ = Nat.choose (m' - 1 + n * d) (n * d) := by
    intro v₀
    have hsymm : ∀ v : σ, ∑ μ ∈ S_m', μ v = ∑ μ ∈ S_m', μ v₀ := by
      intro v
      let e : σ ≃ σ := Equiv.swap v₀ v
      let mapE : (σ →₀ ℕ) → (σ →₀ ℕ) := Finsupp.mapDomain e
      refine Finset.sum_bij (fun μ _ ↦ mapE μ) ?_ ?_ ?_ ?_
      · intro μ hμ
        rw [Finset.mem_finsuppAntidiag] at hμ ⊢
        obtain ⟨hμ_sum, _⟩ := hμ
        refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
        have hsum_e : ∑ x : σ, mapE μ x = ∑ x : σ, μ (e.symm x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [mapE, Finsupp.mapDomain_equiv_apply]
        rw [hsum_e, e.symm.sum_comp (fun x ↦ μ x)]
        exact hμ_sum
      · intro μ₁ _ μ₂ _ h
        exact Finsupp.mapDomain_injective (Equiv.swap v₀ v).injective h
      · intro μ hμ
        refine ⟨mapE μ, ?_, ?_⟩
        · rw [Finset.mem_finsuppAntidiag] at hμ ⊢
          obtain ⟨hμ_sum, _⟩ := hμ
          refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
          have hsum_e : ∑ x : σ, mapE μ x = ∑ x : σ, μ (e.symm x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [mapE, Finsupp.mapDomain_equiv_apply]
          rw [hsum_e, e.symm.sum_comp (fun x ↦ μ x)]
          exact hμ_sum
        · ext x
          simp [mapE, Finsupp.mapDomain_equiv_apply, e]
      · intro μ _
        have heq : e v₀ = v := Equiv.swap_apply_left v₀ v
        rw [← heq]
        simp [mapE, Finsupp.mapDomain_equiv_apply, e, Equiv.symm_swap]
    have htotal : (n * d) * (∑ μ ∈ S_m', μ v₀) = m' * S_m'.card := by
      calc (n * d) * (∑ μ ∈ S_m', μ v₀)
          = ∑ v : σ, ∑ μ ∈ S_m', μ v := by
            simp_rw [hsymm]
            simp [σ, Fintype.card_prod]
        _ = ∑ μ ∈ S_m', ∑ v : σ, μ v := Finset.sum_comm
        _ = ∑ μ ∈ S_m', m' := by
            refine Finset.sum_congr rfl fun μ hμ ↦ ?_
            exact (Finset.mem_finsuppAntidiag.mp hμ).1
        _ = m' * S_m'.card := by simp [mul_comm]
    rw [hcard_Sm'] at htotal
    have hchoose : m' * Nat.choose (m' - 1 + n * d) (n * d - 1) =
        (n * d) * Nat.choose (m' - 1 + n * d) (n * d) := by
      have hnd : 1 ≤ n * d := Nat.mul_pos hn hd
      have hstep := Nat.choose_succ_right_eq (m' - 1 + n * d) (n * d - 1)
      have ha : n * d - 1 + 1 = n * d := by omega
      have hb : m' - 1 + n * d - (n * d - 1) = m' := by omega
      rw [ha, hb] at hstep
      linarith
    exact Nat.mul_left_cancel (Nat.mul_pos hn hd) (htotal.trans hchoose)
  let Idx := Σ μ : S_m', Fin ((∑ i : Fin n, μ.1 (i, z0)) + 1)
  have hcard_Idx : Fintype.card Idx =
      Nat.choose (m' - 1 + n * d) (n * d - 1) + n * Nat.choose (m' - 1 + n * d) (n * d) := by
    have hinner : ∀ i : Fin n,
        (∑ μ : S_m', μ.1 (i, z0)) = Nat.choose (m' - 1 + n * d) (n * d) := by
      intro i
      rw [Finset.sum_coe_sort S_m' (fun μ ↦ μ (i, z0))]
      exact hsum_var (i, z0)
    calc Fintype.card Idx
        = ∑ μ : S_m', ((∑ i : Fin n, μ.1 (i, z0)) + 1) := by
            dsimp only [Idx]
            rw [Fintype.card_sigma]
            simp only [Fintype.card_fin]
      _ = (∑ μ : S_m', ∑ i : Fin n, μ.1 (i, z0)) + S_m'.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              smul_eq_mul, mul_one]
      _ = (∑ i : Fin n, ∑ μ : S_m', μ.1 (i, z0)) + Nat.choose (m' - 1 + n * d) (n * d - 1) := by
            rw [Finset.sum_comm, hcard_Sm']
      _ = n * Nat.choose (m' - 1 + n * d) (n * d) + Nat.choose (m' - 1 + n * d) (n * d - 1) := by
            congr 1
            rw [Finset.sum_congr rfl (fun i _ ↦ hinner i)]
            simp
      _ = Nat.choose (m' - 1 + n * d) (n * d - 1) + n * Nat.choose (m' - 1 + n * d) (n * d) :=
            Nat.add_comm _ _
  let kCoeff : Idx → Fin n → ℕ := fun α i ↦
    min (α.2.1 - ∑ s ∈ Finset.range i.1, if hs : s < n then α.1.1 (⟨s, hs⟩, z0) else 0)
      (α.1.1 (i, z0))
  have hk_le : ∀ (α : Idx) (i : Fin n), kCoeff α i ≤ α.1.1 (i, z0) := fun _ _ ↦ Nat.min_le_right _ _
  have hk_sum : ∀ α : Idx, ∑ i : Fin n, kCoeff α i = α.2.1 := by
    intro α
    let f : ℕ → ℕ := fun s ↦ if hs : s < n then α.1.1 (⟨s, hs⟩, z0) else 0
    have hK : α.2.1 ≤ ∑ s ∈ Finset.range n, f s := by
      have hfin : ∑ s ∈ Finset.range n, f s = ∑ i : Fin n, α.1.1 (i, z0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [f]
      rw [hfin]
      exact Nat.lt_succ_iff.mp α.2.2
    have h1 := prefix_split_sum f n α.2.1 hK
    rw [← Fin.sum_univ_eq_sum_range] at h1
    simpa [kCoeff, f] using h1
  let liftM : Idx → CoeffVar n d →₀ ℕ := fun α ↦
    ∑ v : CoeffVar n d, Finsupp.single v
      (if hv : v.2.1 < d then
        α.1.1 (v.1, ⟨v.2.1, hv⟩) - if v.2.1 = 0 then kCoeff α v.1 else 0
      else
        kCoeff α v.1)
  have hliftM_apply : ∀ (α : Idx) (v : CoeffVar n d),
      liftM α v =
        if hv : v.2.1 < d then
          α.1.1 (v.1, ⟨v.2.1, hv⟩) - if v.2.1 = 0 then kCoeff α v.1 else 0
        else
          kCoeff α v.1 := by
    intro α v
    dsimp only [liftM]
    rw [Finset.sum_apply', Finset.sum_eq_single v]
    · simp
    · intro u _ huv
      simp [huv]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  have hliftM_last : ∀ α : Idx, lastCount (liftM α) = α.2.1 := by
    intro α
    rw [← hk_sum α]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hliftM_apply]
    simp
  have hliftM_col : ∀ α : Idx, collapseLast (liftM α) = α.1.1 := by
    intro α
    ext ⟨i, j⟩
    rw [collapseLast_apply, hliftM_apply, hliftM_apply]
    simp only [Fin.val_castSucc, j.2, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = z0 := by ext; exact hj0
      subst hj_eq
      simp only [z0, ↓reduceIte]
      exact Nat.sub_add_cancel (hk_le α i)
    · simp [hj0]
  have hliftM_deg : ∀ α : Idx, (liftM α).degree = m' := by
    intro α
    have hdeg_μ : α.1.1.degree = m' := by
      rw [Finsupp.degree_apply]
      have hsub : α.1.1.support.sum (fun p ↦ α.1.1 p) = ∑ p : σ, α.1.1 p :=
        Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx)
      rw [hsub]
      exact (Finset.mem_finsuppAntidiag.mp α.1.2).1
    rw [← degree_collapseLast hd (liftM α), hliftM_col α, hdeg_μ]
  let embOpt : Option (Fin n × Fin d) ≃ Fin (Fintype.card (Option (Fin n × Fin d))) :=
    Fintype.equivFin (Option (Fin n × Fin d))
  let instOpt : LinearOrder (Option (Fin n × Fin d)) :=
    LinearOrder.lift' embOpt embOpt.injective
  let instMon : LinearOrder (Option (Fin n × Fin d) →₀ ℕ) := @mkOptMonOrder n d instOpt
  have hinstMon_none : ∀ e₁ e₂ : Option (Fin n × Fin d) →₀ ℕ,
      e₁ none < e₂ none → @LT.lt _ instMon.toLT e₁ e₂ :=
    fun e₁ e₂ h ↦ (@mkOptMonOrder_lt_iff n d instOpt e₁ e₂).2
      (@lexOpt_lt_of_none_lt n d instOpt e₁ e₂ h)
  have hinstMon_add : ∀ e₁ e₂ c : Option (Fin n × Fin d) →₀ ℕ,
      @LT.lt _ instMon.toLT e₁ e₂ → @LT.lt _ instMon.toLT (e₁ + c) (e₂ + c) :=
    fun e₁ e₂ c h ↦ (@mkOptMonOrder_lt_iff n d instOpt (e₁ + c) (e₂ + c)).2
      (@lexOpt_add_lt_add_of_lt n d instOpt e₁ e₂ c
        ((@mkOptMonOrder_lt_iff n d instOpt e₁ e₂).1 h))
  let g₀ := elimParamCoeffAlgHom K n d g
  have hg₀_supp : g₀.support.Nonempty := MvPolynomial.support_nonempty.2 hg0
  let e_g := g₀.support.max' hg₀_supp
  have he_g_ne : g₀.coeff e_g ≠ 0 := MvPolynomial.mem_support_iff.1 (g₀.support.max'_mem hg₀_supp)
  have he_g_le : ∀ e ∈ g₀.support, ¬ @LT.lt _ instMon.toLT e_g e := by
    intro e he
    have hle : @LE.le _ instMon.toLE e e_g := g₀.support.le_max' e he
    exact @not_lt_of_ge _ instMon.toPreorder _ _ hle
  let elem : Idx × Fin d → MvPolynomial.homogeneousSubmodule (CoeffVar n d) K m := fun ⟨α, q⟩ ↦
    ⟨MvPolynomial.monomial (liftM α) 1 * h q, by
      have hm_add : m' + e_h = m := Nat.sub_add_cancel (by omega)
      rw [← hm_add]
      exact (MvPolynomial.isHomogeneous_monomial 1 (hliftM_deg α)).mul (hh_hom q)⟩
  let fLin := (elimParamCoeffAlgHom K n d).toLinearMap.domRestrict
    (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K m)
  let lead : Idx × Fin d → (Option (Fin n × Fin d) →₀ ℕ) := fun ⟨α, q⟩ ↦
    targetMonom α.1.1 (d * α.2.1) + (Finsupp.single none q.1 + e_g)
  have hlin : LinearIndependent K (fun p : Idx × Fin d ↦ fLin (elem p)) := by
    refine @linearIndependent_of_distinct_leading (Option (Fin n × Fin d)) (Idx × Fin d) K _ instMon
      (fun p : Idx × Fin d ↦ fLin (elem p)) lead ?_ ?_ ?_
    · rintro ⟨α₁, q₁⟩ ⟨α₂, q₂⟩ h
      have hnone : d * α₁.2.1 + q₁.1 = d * α₂.2.1 + q₂.1 := by
        have := DFunLike.congr_fun h none
        simp only [lead, Finsupp.coe_add, Pi.add_apply, targetMonom_none,
          Finsupp.single_apply, ↓reduceIte] at this
        omega
      have hK : α₁.2.1 = α₂.2.1 := by
        have := congrArg (· / d) hnone
        simpa [Nat.mul_add_div (by omega : 0 < d),
          Nat.div_eq_of_lt q₁.2, Nat.div_eq_of_lt q₂.2] using this
      have hq : q₁ = q₂ := Fin.ext (by
        have : d * α₁.2.1 = d * α₂.2.1 := by rw [hK]
        omega)
      have hμ : α₁.1 = α₂.1 := by
        apply Subtype.ext
        ext v
        have := DFunLike.congr_fun h (some v)
        simp only [lead, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add] at this
        rw [targetMonom_some, targetMonom_some] at this
        omega
      rcases α₁ with ⟨μ₁, k₁⟩
      rcases α₂ with ⟨μ₂, k₂⟩
      dsimp only at hμ hK
      subst hμ
      have hk_fin : k₁ = k₂ := Fin.ext hK
      subst hk_fin
      subst hq
      rfl
    · rintro ⟨α, q⟩
      have hmap : fLin (elem ⟨α, q⟩) =
          elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1) *
            ((MvPolynomial.X (none : Option (Fin n × Fin d))) ^ q.1 * g₀) := by
        change elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1 * h q) = _
        rw [map_mul, hh_map q]
      rw [hmap]
      have hP_ne : (elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1)).coeff
          (targetMonom α.1.1 (d * α.2.1)) ≠ 0 := by
        have htop := elimParamCoeffAlgHom_monomial_coeff_top K n d hd (liftM α) α.1.1
        rw [hliftM_last α, hliftM_col α, ite_eq_left rfl] at htop
        rw [htop]
        exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hP_le : ∀ e ∈ (elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1)).support,
          ¬ @LT.lt _ instMon.toLT (targetMonom α.1.1 (d * α.2.1)) e := by
        intro e he
        have he_le : e none ≤ d * α.2.1 := by
          rw [← hliftM_last α]
          exact elimParamCoeffAlgHom_monomial_none_le K n d (liftM α) e
            (MvPolynomial.mem_support_iff.1 he)
        by_cases hlt : e none < d * α.2.1
        · exact @not_lt_of_gt _ instMon.toPreorder _ _
            (hinstMon_none _ _ (by rw [targetMonom_none]; exact hlt))
        · have heq : e none = d * α.2.1 := Nat.le_antisymm he_le (Nat.not_lt.mp hlt)
          let e_dom := e.comapDomain some
            (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d)))
          have he_target : e = targetMonom e_dom (d * lastCount (liftM α)) := by
            ext v
            rcases v with _ | p
            · rw [targetMonom_none, heq, hliftM_last α]
            · rw [targetMonom_some, Finsupp.comapDomain_apply]
          have htop := elimParamCoeffAlgHom_monomial_coeff_top K n d hd (liftM α) e_dom
          rw [← he_target] at htop
          rw [MvPolynomial.mem_support_iff] at he
          rw [htop] at he
          split_ifs at he with hcomap
          · have he_lead : e = targetMonom α.1.1 (d * α.2.1) := by
              rw [he_target, hcomap, hliftM_col α, hliftM_last α]
            rw [he_lead]
            exact @lt_irrefl (Option (Fin n × Fin d) →₀ ℕ) instMon.toPreorder _
          · exact absurd rfl he
      have hQ_eq : (MvPolynomial.X (none : Option (Fin n × Fin d))) ^ q.1 * g₀ =
          MvPolynomial.monomial (Finsupp.single none q.1) (1 : K) * g₀ := by
        rw [MvPolynomial.X_pow_eq_monomial]
      have hQ_ne : ((MvPolynomial.X (none : Option (Fin n × Fin d))) ^ q.1 * g₀).coeff
          (Finsupp.single none q.1 + e_g) ≠ 0 := by
        rw [hQ_eq, MvPolynomial.coeff_monomial_mul, one_mul]
        exact he_g_ne
      exact (prod_leading_support (@LE.le _ instMon.toLE) (@LT.lt _ instMon.toLT)
        (fun a b ↦ (@not_lt _ instMon b a).1)
        (fun a b ↦ @le_of_lt _ instMon.toPreorder _ _)
        (fun a b ↦ @not_lt_of_ge _ instMon.toPreorder _ _)
        (fun a b ↦ @lt_of_le_of_ne _ instMon.toPartialOrder _ _)
        (fun a b c ↦ @le_trans _ instMon.toPreorder _ _ _)
        (fun a ↦ @lt_irrefl _ instMon.toPreorder _)
        (fun a b c hlt ↦ hinstMon_add a b c hlt)
        (fun a b c hle ↦ by
          rcases @eq_or_lt_of_le _ instMon.toPartialOrder _ _ hle with rfl | hlt
          · exact @le_rfl _ instMon.toPreorder _
          · exact @le_of_lt _ instMon.toPreorder _ _ (hinstMon_add a b c hlt))
        hP_ne hP_le hQ_ne (fun e he ↦ by
          rw [hQ_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
          have hex : ∃ ab ∈ Finset.antidiagonal e,
              (MvPolynomial.monomial (Finsupp.single none q.1) (1 : K)).coeff ab.1 *
                g₀.coeff ab.2 ≠ 0 := by
            by_contra! hall
            exact he (Finset.sum_eq_zero hall)
          obtain ⟨⟨a, b⟩, hab, hprod⟩ := hex
          rw [Finset.mem_antidiagonal] at hab
          have ha_eq : a = Finsupp.single none q.1 := by
            by_contra hne
            rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h ↦ absurd h.symm hne),
              zero_mul] at hprod
            exact hprod rfl
          have hb_supp : b ∈ g₀.support :=
            MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hprod)
          subst ha_eq
          rw [← hab]
          by_cases hb_eq : b = e_g
          · subst hb_eq
            exact @lt_irrefl (Option (Fin n × Fin d) →₀ ℕ) instMon.toPreorder _
          · have hle : @LE.le _ instMon.toLE b e_g := g₀.support.le_max' b hb_supp
            have hlt : @LT.lt _ instMon.toLT b e_g :=
              @lt_of_le_of_ne _ instMon.toPartialOrder _ _ hle hb_eq
            rw [add_comm (Finsupp.single none q.1) b, add_comm (Finsupp.single none q.1) e_g]
            exact @not_lt_of_gt _ instMon.toPreorder _ _
              (hinstMon_add b e_g (Finsupp.single none q.1) hlt))).1
    · rintro ⟨α, q⟩ e he
      have hmap : fLin (elem ⟨α, q⟩) =
          elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1) *
            ((MvPolynomial.X (none : Option (Fin n × Fin d))) ^ q.1 * g₀) := by
        change elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1 * h q) = _
        rw [map_mul, hh_map q]
      rw [hmap] at he
      have hP_ne : (elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1)).coeff
          (targetMonom α.1.1 (d * α.2.1)) ≠ 0 := by
        have htop := elimParamCoeffAlgHom_monomial_coeff_top K n d hd (liftM α) α.1.1
        rw [hliftM_last α, hliftM_col α, ite_eq_left rfl] at htop
        rw [htop]
        exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hP_le : ∀ e ∈ (elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1)).support,
          ¬ @LT.lt _ instMon.toLT (targetMonom α.1.1 (d * α.2.1)) e := by
        intro e he'
        have he_le : e none ≤ d * α.2.1 := by
          rw [← hliftM_last α]
          exact elimParamCoeffAlgHom_monomial_none_le K n d (liftM α) e
            (MvPolynomial.mem_support_iff.1 he')
        by_cases hlt : e none < d * α.2.1
        · exact @not_lt_of_gt _ instMon.toPreorder _ _
            (hinstMon_none _ _ (by rw [targetMonom_none]; exact hlt))
        · have heq : e none = d * α.2.1 := Nat.le_antisymm he_le (Nat.not_lt.mp hlt)
          let e_dom := e.comapDomain some
            (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d)))
          have he_target : e = targetMonom e_dom (d * lastCount (liftM α)) := by
            ext v
            rcases v with _ | p
            · rw [targetMonom_none, heq, hliftM_last α]
            · rw [targetMonom_some, Finsupp.comapDomain_apply]
          have htop := elimParamCoeffAlgHom_monomial_coeff_top K n d hd (liftM α) e_dom
          rw [← he_target] at htop
          rw [MvPolynomial.mem_support_iff] at he'
          rw [htop] at he'
          split_ifs at he' with hcomap
          · have he_lead : e = targetMonom α.1.1 (d * α.2.1) := by
              rw [he_target, hcomap, hliftM_col α, hliftM_last α]
            rw [he_lead]
            exact @lt_irrefl (Option (Fin n × Fin d) →₀ ℕ) instMon.toPreorder _
          · exact absurd rfl he'
      have hQ_eq : (MvPolynomial.X (none : Option (Fin n × Fin d))) ^ q.1 * g₀ =
          MvPolynomial.monomial (Finsupp.single none q.1) (1 : K) * g₀ := by
        rw [MvPolynomial.X_pow_eq_monomial]
      have hQ_ne : ((MvPolynomial.X (none : Option (Fin n × Fin d))) ^ q.1 * g₀).coeff
          (Finsupp.single none q.1 + e_g) ≠ 0 := by
        rw [hQ_eq, MvPolynomial.coeff_monomial_mul, one_mul]
        exact he_g_ne
      exact (prod_leading_support (@LE.le _ instMon.toLE) (@LT.lt _ instMon.toLT)
        (fun a b ↦ (@not_lt _ instMon b a).1)
        (fun a b ↦ @le_of_lt _ instMon.toPreorder _ _)
        (fun a b ↦ @not_lt_of_ge _ instMon.toPreorder _ _)
        (fun a b ↦ @lt_of_le_of_ne _ instMon.toPartialOrder _ _)
        (fun a b c ↦ @le_trans _ instMon.toPreorder _ _ _)
        (fun a ↦ @lt_irrefl _ instMon.toPreorder _)
        (fun a b c hlt ↦ hinstMon_add a b c hlt)
        (fun a b c hle ↦ by
          rcases @eq_or_lt_of_le _ instMon.toPartialOrder _ _ hle with rfl | hlt
          · exact @le_rfl _ instMon.toPreorder _
          · exact @le_of_lt _ instMon.toPreorder _ _ (hinstMon_add a b c hlt))
        hP_ne hP_le hQ_ne (fun e' he' ↦ by
          rw [hQ_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he'
          have hex : ∃ ab ∈ Finset.antidiagonal e',
              (MvPolynomial.monomial (Finsupp.single none q.1) (1 : K)).coeff ab.1 *
                g₀.coeff ab.2 ≠ 0 := by
            by_contra! hall
            exact he' (Finset.sum_eq_zero hall)
          obtain ⟨⟨a, b⟩, hab, hprod⟩ := hex
          rw [Finset.mem_antidiagonal] at hab
          have ha_eq : a = Finsupp.single none q.1 := by
            by_contra hne
            rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h ↦ absurd h.symm hne),
              zero_mul] at hprod
            exact hprod rfl
          have hb_supp : b ∈ g₀.support :=
            MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hprod)
          subst ha_eq
          rw [← hab]
          by_cases hb_eq : b = e_g
          · subst hb_eq
            exact @lt_irrefl (Option (Fin n × Fin d) →₀ ℕ) instMon.toPreorder _
          · have hle : @LE.le _ instMon.toLE b e_g := g₀.support.le_max' b hb_supp
            have hlt : @LT.lt _ instMon.toLT b e_g :=
              @lt_of_le_of_ne _ instMon.toPartialOrder _ _ hle hb_eq
            rw [add_comm (Finsupp.single none q.1) b, add_comm (Finsupp.single none q.1) e_g]
            exact @not_lt_of_gt _ instMon.toPreorder _ _
              (hinstMon_add b e_g (Finsupp.single none q.1) hlt))).2 e
        (MvPolynomial.mem_support_iff.2 he)
  let rangeHom : Idx × Fin d → LinearMap.range fLin := fun p ↦ ⟨fLin (elem p), ⟨elem p, rfl⟩⟩
  have hlin_range : LinearIndependent K rangeHom :=
    hlin.of_comp (LinearMap.range fLin).subtype
  have hker : LinearMap.ker fLin =
      MvPolynomial.idealHomogeneousSubmodule (resultantIdeal K n d) m := by
    ext ⟨p, hp⟩
    simp only [fLin, LinearMap.mem_ker, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply,
      MvPolynomial.mem_idealHomogeneousSubmodule_iff, resultantIdeal_eq_ker_coeff K n d,
      RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hquot_equiv : MvPolynomial.GradedQuotient (resultantIdeal K n d) m ≃ₗ[K]
      LinearMap.range fLin :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivRange fLin)
  have heq : Module.finrank K (MvPolynomial.GradedQuotient (resultantIdeal K n d) m) =
      Module.finrank K (LinearMap.range fLin) :=
    LinearEquiv.finrank_eq hquot_equiv
  rw [MvPolynomial.hilbertFunction_def, heq]
  have hcard_prod : Fintype.card (Idx × Fin d) =
      d * (Nat.choose (m - e_h - 1 + n * d) (n * d - 1) +
        n * Nat.choose (m - e_h - 1 + n * d) (n * d)) := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard_Idx, mul_comm]
  rw [← hcard_prod]
  exact hlin_range.fintype_card_le_finrank

/-- **Amplified Hilbert function lower bound (`2 ≤ n`, `1 ≤ d`)**: there exists a degree shift
`e_shift` such that for all `m ≥ e_shift + 1`, the Hilbert function of `resultantIdeal K n d` is
bounded below by `d` times the shifted baseline binomial expression. -/
theorem hilbertFunction_resultantIdeal_ge_amplified
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ e_shift : ℕ, ∀ m : ℕ, e_shift + 1 ≤ m →
      d * (Nat.choose (m - e_shift - 1 + n * d) (n * d - 1) +
        n * Nat.choose (m - e_shift - 1 + n * d) (n * d)) ≤
        MvPolynomial.hilbertFunction (resultantIdeal K n d) m := by
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨0, fun m hm ↦ ?_⟩
    simpa using hilbertFunction_resultantIdeal_ge K (by omega : 1 ≤ n) le_rfl hm
  · have hd2 : 2 ≤ d := by omega
    let k := d - 1
    let e := 2 * d - 2
    have he_pos : 1 ≤ e := by omega
    have hdk : d + k = e + 1 := by omega
    let rowIdx : Fin e → Fin k × Fin n := fun r ↦
      if hr : r.1 < k then
        (⟨r.1, hr⟩, ⟨0, by omega⟩)
      else
        (⟨r.1 - k, by omega⟩, ⟨1, by omega⟩)
    let M_sub : Matrix (Fin e) (Fin (e + 1)) (CoeffRing K n d) := fun r c ↦
      genericCascadingMatrix K k n d (rowIdx r) ⟨c.1, by omega⟩
    let M_sq : Matrix (Fin e) (Fin e) (CoeffRing K n d) := M_sub.submatrix id Fin.castSucc
    let v_last : Fin e → CoeffRing K n d := fun r ↦ M_sub r (Fin.last e)
    let D_poly : CoeffRing K n d := M_sq.det
    let r_last : Fin e := ⟨e - 1, by omega⟩
    let N_poly : CoeffRing K n d := - ∑ r : Fin e, M_sq.adjugate r_last r * v_last r
    let h_poly : Fin d → CoeffRing K n d := fun q ↦
      D_poly ^ (d - 1 - q.1) * N_poly ^ q.1
    have hM_sub_hom : ∀ (r : Fin e) (c : Fin (e + 1)), (M_sub r c).IsHomogeneous 1 := by
      intro r c
      simp only [M_sub, genericCascadingMatrix_def, cascadingMatrix_def, Matrix.of_apply]
      split_ifs
      · exact MvPolynomial.isHomogeneous_X K _
      · exact MvPolynomial.isHomogeneous_zero (CoeffVar n d) K 1
    have hD_hom : D_poly.IsHomogeneous e := by
      dsimp only [D_poly]
      rw [Matrix.det_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
      have hprod : (∏ i : Fin e, M_sq (σ i) i).IsHomogeneous (∑ _i : Fin e, 1) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun i : Fin e ↦ M_sq (σ i) i) (fun _ : Fin e ↦ 1)
          fun i _ ↦ hM_sub_hom (σ i) i.castSucc
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hprod
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K, Algebra.smul_def]
      exact MvPolynomial.IsHomogeneous.C_mul hprod _
    have hadj_hom : ∀ (a b : Fin e), (M_sq.adjugate a b).IsHomogeneous (e - 1) := by
      intro a b
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
      have hprod : (∏ i : Fin e, M_sq.updateRow b (Pi.single a 1) (σ i) i).IsHomogeneous
          (∑ i : Fin e, if σ i = b then 0 else 1) := by
        refine MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun i : Fin e ↦ M_sq.updateRow b (Pi.single a 1) (σ i) i)
          (fun i : Fin e ↦ if σ i = b then 0 else 1) fun i _ ↦ ?_
        rw [Matrix.updateRow_apply]
        split_ifs with hσ
        · simp only [Pi.single_apply]
          split_ifs
          · exact MvPolynomial.isHomogeneous_one (CoeffVar n d) K
          · exact MvPolynomial.isHomogeneous_zero (CoeffVar n d) K 0
        · exact hM_sub_hom (σ i) i.castSucc
      have hsum_deg : (∑ i : Fin e, if σ i = b then 0 else 1) = e - 1 := by
        have h1 : (∑ i : Fin e, if σ i = b then 0 else 1) +
            (∑ i : Fin e, if σ i = b then 1 else 0) = e := by
          rw [← Finset.sum_add_distrib]
          have hitem : ∀ i : Fin e,
              (if σ i = b then (0 : ℕ) else 1) + (if σ i = b then 1 else 0) = 1 := by
            intro i; split_ifs <;> rfl
          simp_rw [hitem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one]
        have hcard1 : (∑ i : Fin e, if σ i = b then 1 else 0) = 1 := by
          simp only [Finset.sum_boole, Nat.cast_id]
          have heq_set : (Finset.univ.filter fun i : Fin e ↦ σ i = b) = {σ.symm b} := by
            ext i
            simp [Equiv.eq_symm_apply, eq_comm]
          rw [heq_set, Finset.card_singleton]
        omega
      rw [hsum_deg] at hprod
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K, Algebra.smul_def]
      exact MvPolynomial.IsHomogeneous.C_mul hprod _
    have hN_hom : N_poly.IsHomogeneous e := by
      refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦ ?_).neg
      have hm := (hadj_hom r_last r).mul (hM_sub_hom r (Fin.last e))
      have he1 : e - 1 + 1 = e := Nat.sub_add_cancel he_pos
      rwa [he1] at hm
    have hh_hom : ∀ q : Fin d, (h_poly q).IsHomogeneous (e * (d - 1)) := by
      intro q
      have h1 := (hD_hom.pow (d - 1 - q.1)).mul (hN_hom.pow q.1)
      have hdeg : e * (d - 1 - q.1) + e * q.1 = e * (d - 1) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      rwa [hdeg] at h1
    let φ := elimParamCoeffAlgHom K n d
    let t : MvPolynomial (Option (Fin n × Fin d)) K := MvPolynomial.X none
    have hN_map : φ N_poly = t * φ D_poly := by
      have hker_row : ∀ r : Fin e,
          ∑ c : Fin (e + 1), φ (M_sub r c) * t ^ (e - c.1) = 0 := by
        intro r
        have hfull := congrFun (cascadingMatrix_mulVec_powerVec_eq_zero
          (fun v ↦ φ (MvPolynomial.X v)) t
          (fun i ↦ elimParamCoeffAlgHom_row_root_aux K hd i)) (rowIdx r)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hfull
        rw [← hfull]
        refine Finset.sum_bij (fun (c : Fin (e + 1)) _ ↦ (⟨c.1, by omega⟩ : Fin (d + k)))
          ?_ ?_ ?_ ?_
        · intro c _; exact Finset.mem_univ _
        · intro c₁ _ c₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro c _; exact ⟨⟨c.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro c _
          simp only [M_sub, genericCascadingMatrix_def, cascadingMatrix_def, Matrix.of_apply,
            powerVec_def]
          have hpow : d + k - 1 - c.1 = e - c.1 := by omega
          rw [hpow]
          split_ifs with h
          · rfl
          · rw [map_zero, zero_mul]
      have hlin_sys : ∀ r : Fin e,
          ∑ c : Fin e, φ (M_sq r c) * t ^ (e - c.1) = - φ (v_last r) := by
        intro r
        have h0 := hker_row r
        rw [Fin.sum_univ_castSucc] at h0
        simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at h0
        exact eq_neg_of_add_eq_zero_left h0
      let M_sq_A : Matrix (Fin e) (Fin e) (MvPolynomial (Option (Fin n × Fin d)) K) :=
        φ.toRingHom.mapMatrix M_sq
      have hdet_A : M_sq_A.det = φ D_poly := (RingHom.map_det φ.toRingHom M_sq).symm
      have hadj_A : M_sq_A.adjugate = φ.toRingHom.mapMatrix M_sq.adjugate :=
        (RingHom.map_adjugate φ.toRingHom M_sq).symm
      have hvec_eq : M_sq_A.mulVec (fun c : Fin e ↦ t ^ (e - c.1)) =
          fun r : Fin e ↦ - φ (v_last r) := by
        funext r
        exact hlin_sys r
      have hadj_mul := congrArg (fun M ↦ M.mulVec (fun c : Fin e ↦ t ^ (e - c.1)))
        (Matrix.adjugate_mul M_sq_A)
      rw [← Matrix.mulVec_mulVec, hvec_eq, Matrix.smul_mulVec, Matrix.one_mulVec,
        hdet_A] at hadj_mul
      have hrow := congrFun hadj_mul r_last
      simp only [Pi.smul_apply, smul_eq_mul, r_last, show e - (e - 1) = 1 by omega, pow_one,
        Matrix.mulVec, dotProduct, hadj_A, RingHom.mapMatrix_apply, Matrix.map_apply,
        mul_neg, Finset.sum_neg_distrib] at hrow
      rw [mul_comm t (φ D_poly), ← hrow]
      dsimp only [N_poly]
      rw [map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul]
      rfl
    have hh_map : ∀ q : Fin d, φ (h_poly q) = t ^ q.1 * φ D_poly ^ (d - 1) := by
      intro q
      dsimp only [h_poly]
      rw [map_mul, map_pow, map_pow, hN_map, mul_pow, ← mul_assoc,
        mul_comm (φ D_poly ^ (d - 1 - q.1)), mul_assoc, ← pow_add]
      congr 2
      omega
    have hD_ne : φ D_poly ≠ 0 := by
      let x_val : Option (Fin n × Fin d) → K := fun o ↦
        match o with
        | none => 1
        | some (i, j) =>
          if i.1 = 0 ∧ j.1 = d - 1 then -1
          else if i.1 = 1 ∧ j.1 = 0 then 1
          else 0
      intro hD0
      let ev : CoeffRing K n d →+* K := (MvPolynomial.eval x_val).comp φ.toRingHom
      have hev_D : ev D_poly = 0 := by
        simp [ev, hD0]
      let M₀ : Matrix (Fin e) (Fin e) K := ev.mapMatrix M_sq
      have hM₀_det : M₀.det = 0 := by
        rw [← RingHom.map_det]
        exact hev_D
      obtain ⟨v, hv_ne, hv_ker⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M₀)).mpr hM₀_det
      have hev_var : ∀ (i : Fin n) (j : Fin (d + 1)),
          ev (MvPolynomial.X (i, j)) =
            if i.1 = 0 ∧ j.1 = d - 1 then -1
            else if i.1 = 0 ∧ j.1 = d then 1
            else if i.1 = 1 ∧ j.1 = 0 then 1
            else if i.1 = 1 ∧ j.1 = d then -1
            else 0 := by
        intro i j
        by_cases hjd : j.1 < d
        · have hj_eq : j = (⟨j.1, hjd⟩ : Fin d).castSucc := Fin.ext rfl
          rw [hj_eq]
          dsimp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
          rw [elimParamCoeffAlgHom_X_of_lt K n d i (⟨j.1, hjd⟩ : Fin d).castSucc hjd,
            MvPolynomial.eval_X]
          dsimp only [x_val, Fin.val_castSucc]
          have hne_d : j.1 ≠ d := by omega
          simp [hne_d]
        · have hj_eq : j = Fin.last d := Fin.ext (by dsimp; omega)
          rw [hj_eq]
          have hfin : (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := rfl
          dsimp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
          rw [hfin, elimParamCoeffAlgHom_X_last, map_neg, map_sum]
          simp only [map_mul, MvPolynomial.eval_X, map_pow, x_val, one_pow, mul_one]
          by_cases hi0 : i.1 = 0
          · rw [Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin d)]
            · simp [hi0, show d ≠ d - 1 by omega]
            · intro r _ hr
              have hr_ne : r.1 ≠ d - 1 := fun h ↦ hr (Fin.ext h)
              simp [hi0, hr_ne]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · by_cases hi1 : i.1 = 1
            · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
              · simp [hi1, show d ≠ 0 by omega]
              · intro r _ hr
                have hr_ne : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
                simp [hi1, hr_ne]
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
            · have hsum0 : ∑ r : Fin d,
                  (if i.1 = 0 ∧ r.1 = d - 1 then (-1 : K)
                    else if i.1 = 1 ∧ r.1 = 0 then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun r _ ↦ ?_
                simp [hi0, hi1]
              rw [hsum0, neg_zero]
              simp [hi0, hi1, show d ≠ d - 1 by omega, show d ≠ 0 by omega]
      have hM₀_bot_last : v ⟨k - 1, by omega⟩ = 0 := by
        have hrow := congrFun hv_ker ⟨k + (k - 1), by omega⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply,
          M₀, RingHom.mapMatrix_apply, Matrix.map_apply, M_sq, Matrix.submatrix,
          id_eq, M_sub, genericCascadingMatrix_def, cascadingMatrix_def, Matrix.of_apply,
          Fin.val_castSucc, rowIdx, show ¬ (k + (k - 1) < k) by omega, ↓reduceDIte,
          show k + (k - 1) - k = k - 1 by omega] at hrow
        rw [Finset.sum_eq_single ⟨k - 1, by omega⟩] at hrow
        · dsimp only at hrow
          have h1 : k - 1 ≤ k - 1 ∧ (k - 1) - (k - 1) ≤ d := ⟨le_rfl, by omega⟩
          rw [dite_eq_left h1, hev_var] at hrow
          simp only [show (1 : ℕ) ≠ 0 by omega, false_and, ↓reduceIte,
            show (k - 1) - (k - 1) = 0 by omega, true_and,
            one_mul] at hrow
          exact hrow
        · intro c _ hc
          have hc_lt := c.2
          have hc_ne : c.1 ≠ k - 1 := fun h ↦ hc (Fin.ext h)
          clear hc
          by_cases h : k - 1 ≤ c.1 ∧ c.1 - (k - 1) ≤ d
          · rw [dite_eq_left h, hev_var]
            simp only [show (1 : ℕ) ≠ 0 by omega, false_and, and_false, ↓reduceIte,
              show c.1 - (k - 1) ≠ 0 by omega, show c.1 - (k - 1) ≠ d by omega, zero_mul]
          · rw [dite_eq_right h, map_zero, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hM₀_bot_shift : ∀ (s : ℕ) (hs : s < k - 1),
          v ⟨s, by omega⟩ = v ⟨s + d, by omega⟩ := by
        intro s hs
        have hrow := congrFun hv_ker ⟨k + s, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply,
          M₀, RingHom.mapMatrix_apply, Matrix.map_apply, M_sq, Matrix.submatrix,
          id_eq, M_sub, genericCascadingMatrix_def, cascadingMatrix_def, Matrix.of_apply,
          Fin.val_castSucc, rowIdx, show ¬ (k + s < k) by omega, ↓reduceDIte,
          show k + s - k = s by omega] at hrow
        rw [Finset.sum_eq_add ⟨s, by omega⟩ ⟨s + d, by omega⟩
          (by intro h; have := Fin.mk.inj h; omega)] at hrow
        · dsimp only at hrow
          have h1 : s ≤ s ∧ s - s ≤ d := ⟨le_rfl, by omega⟩
          have h2 : s ≤ s + d ∧ (s + d) - s ≤ d := ⟨by omega, by omega⟩
          rw [dite_eq_left h1, dite_eq_left h2, hev_var, hev_var] at hrow
          simp only [show (1 : ℕ) ≠ 0 by omega, false_and, ↓reduceIte,
            show s - s = 0 by omega, true_and, show d ≠ 0 by omega,
            show (s + d) - s = d by omega, one_mul] at hrow
          exact sub_eq_zero.1 (by simpa [sub_eq_add_neg] using hrow)
        · rintro c' _ ⟨hc1, hc2⟩
          have hc_lt := c'.2
          have hc_ne1 : c'.1 ≠ s := fun h ↦ hc1 (Fin.ext h)
          have hc_ne2 : c'.1 ≠ s + d := fun h ↦ hc2 (Fin.ext h)
          clear hc1 hc2
          by_cases h : s ≤ c'.1 ∧ c'.1 - s ≤ d
          · rw [dite_eq_left h, hev_var]
            simp only [show (1 : ℕ) ≠ 0 by omega, false_and, and_false, ↓reduceIte,
              show c'.1 - s ≠ 0 by omega, show c'.1 - s ≠ d by omega, zero_mul]
          · rw [dite_eq_right h, map_zero, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hM₀_top_last : v ⟨e - 1, by omega⟩ = 0 := by
        have hrow := congrFun hv_ker ⟨k - 1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply,
          M₀, RingHom.mapMatrix_apply, Matrix.map_apply, M_sq, Matrix.submatrix,
          id_eq, M_sub, genericCascadingMatrix_def, cascadingMatrix_def, Matrix.of_apply,
          Fin.val_castSucc, rowIdx, show k - 1 < k by omega, ↓reduceDIte] at hrow
        rw [Finset.sum_eq_single ⟨e - 1, by omega⟩] at hrow
        · dsimp only at hrow
          have h1 : k - 1 ≤ e - 1 ∧ (e - 1) - (k - 1) ≤ d := ⟨by omega, by omega⟩
          rw [dite_eq_left h1, hev_var] at hrow
          simp only [true_and, show (e - 1) - (k - 1) = d - 1 by omega, ↓reduceIte,
            neg_mul, one_mul, neg_eq_zero] at hrow
          exact hrow
        · intro c _ hc
          have hc_lt := c.2
          have hc_ne : c.1 ≠ e - 1 := fun h ↦ hc (Fin.ext h)
          clear hc
          by_cases h : k - 1 ≤ c.1 ∧ c.1 - (k - 1) ≤ d
          · rw [dite_eq_left h, hev_var]
            simp only [true_and, show (0 : ℕ) ≠ 1 by omega, false_and, ↓reduceIte,
              show c.1 - (k - 1) ≠ d - 1 by omega, show c.1 - (k - 1) ≠ d by omega, zero_mul]
          · rw [dite_eq_right h, map_zero, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hM₀_top_step : ∀ (r : ℕ) (hr : r < k - 1),
          v ⟨r + d - 1, by omega⟩ = v ⟨r + d, by omega⟩ := by
        intro r hr
        have hrow := congrFun hv_ker ⟨r, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply,
          M₀, RingHom.mapMatrix_apply, Matrix.map_apply, M_sq, Matrix.submatrix,
          id_eq, M_sub, genericCascadingMatrix_def, cascadingMatrix_def, Matrix.of_apply,
          Fin.val_castSucc, rowIdx, show r < k by omega, ↓reduceDIte] at hrow
        rw [Finset.sum_eq_add ⟨r + d - 1, by omega⟩ ⟨r + d, by omega⟩
          (by intro h; have := Fin.mk.inj h; omega)] at hrow
        · dsimp only at hrow
          have h1 : r ≤ r + d - 1 ∧ (r + d - 1) - r ≤ d := ⟨by omega, by omega⟩
          have h2 : r ≤ r + d ∧ (r + d) - r ≤ d := ⟨by omega, by omega⟩
          rw [dite_eq_left h1, dite_eq_left h2, hev_var, hev_var] at hrow
          simp only [true_and, show (r + d - 1) - r = d - 1 by omega, ↓reduceIte,
            show (r + d) - r = d by omega, show d ≠ d - 1 by omega,
            neg_mul, one_mul] at hrow
          exact sub_eq_zero.1 (by linear_combination -hrow)
        · rintro c _ ⟨hc1, hc2⟩
          have hc_lt := c.2
          have hc_ne1 : c.1 ≠ r + d - 1 := fun h ↦ hc1 (Fin.ext h)
          have hc_ne2 : c.1 ≠ r + d := fun h ↦ hc2 (Fin.ext h)
          clear hc1 hc2
          by_cases h : r ≤ c.1 ∧ c.1 - r ≤ d
          · rw [dite_eq_left h, hev_var]
            simp only [true_and, show (0 : ℕ) ≠ 1 by omega, false_and, ↓reduceIte,
              show c.1 - r ≠ d - 1 by omega, show c.1 - r ≠ d by omega, zero_mul]
          · rw [dite_eq_right h, map_zero, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hM₀_upper_zero : ∀ (m : ℕ) (hm : m ≤ k - 1),
          v ⟨e - 1 - m, by omega⟩ = 0 := by
        intro m
        induction m with
        | zero =>
          intro _
          exact hM₀_top_last
        | succ m ih =>
          intro hm
          have hstep := hM₀_top_step (k - 2 - m) (by omega)
          have hidx1 : (⟨k - 2 - m + d - 1, by omega⟩ : Fin e) = ⟨e - 1 - (m + 1), by omega⟩ := by
            ext; dsimp only; omega
          have hidx2 : (⟨k - 2 - m + d, by omega⟩ : Fin e) = ⟨e - 1 - m, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx1, hidx2] at hstep
          exact hstep.trans (ih (by omega))
      have hv_zero : v = 0 := by
        ext ⟨c, hc⟩
        rw [Pi.zero_apply]
        by_cases hck : k ≤ c
        · have hu := hM₀_upper_zero (e - 1 - c) (by omega)
          have hidx : (⟨e - 1 - (e - 1 - c), by omega⟩ : Fin e) = ⟨c, hc⟩ := by
            ext; dsimp only; omega
          rwa [hidx] at hu
        · by_cases hclast : c = k - 1
          · subst hclast; exact hM₀_bot_last
          · rw [hM₀_bot_shift c (by omega)]
            have hu := hM₀_upper_zero (e - 1 - (c + d)) (by omega)
            have hidx : (⟨e - 1 - (e - 1 - (c + d)), by omega⟩ : Fin e) = ⟨c + d, by omega⟩ := by
              ext; dsimp only; omega
            rwa [hidx] at hu
      exact hv_ne hv_zero
    have hg_pow_ne : elimParamCoeffAlgHom K n d (D_poly ^ (d - 1)) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ hD_ne
    dsimp only [φ, t] at hh_map
    simp_rw [← map_pow] at hh_map
    refine ⟨e * (d - 1), fun m hm ↦ ?_⟩
    exact hilbertFunction_resultantIdeal_mul_ge K (by omega : 1 ≤ n) hd hm
      (D_poly ^ (d - 1)) hg_pow_ne h_poly hh_hom hh_map

end HilbertAsymptotics

end Papers.arxiv_2306_02085
