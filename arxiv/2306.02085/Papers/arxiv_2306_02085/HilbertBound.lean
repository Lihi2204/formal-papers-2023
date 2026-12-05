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

public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import Papers.arxiv_2306_02085.ResultantIdeal

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Lex
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Hilbert Function Lower Bound for the Resultant Ideal

This module establishes the explicit binomial lower bound on the Hilbert function of the
resultant ideal $I_{d,n} \triangleleft K[a_{i,j}]$: for any field $K$ and integers
$1 \le n$, $1 \le d$, $1 \le m$,
$$\binom{m - 1 + nd}{nd - 1} + n \binom{m - 1 + nd}{nd} \le H_{K[a_{i,j}]/I_{d,n}}(m).$$

## Main declarations

- `Papers.arxiv_2306_02085.finrank_range_elimParamCoeffAlgHom_ge`: lower bound on the
  $K$-dimension of the image of the degree-$m$ homogeneous component under the elimination
  parameterization `elimParamCoeffAlgHom K n d`.
- `Papers.arxiv_2306_02085.hilbertFunction_resultantIdeal_ge`: lower bound on
  `MvPolynomial.hilbertFunction (resultantIdeal K n d) m`.

## Source correspondence

- `main.tex` (Section 2, Corollary 2, `\label{cor:degdimdn}`,
  lines 132–133): supplies the asymptotic dimension and degree lower bound $\dim X_{d,n} \ge nd$
  and $\deg X_{d,n} \ge nd$ via the Hilbert function of $K[a_{i,j}]/I_{d,n}$.
-/

@[expose] public section

namespace Papers.arxiv_2306_02085

section GradedDimension

/-- Target monomial `t^D * ∏_{(i,j) ∈ Fin n × Fin d} x_{i,j}^{μ(i,j)}` in the elimination image
ring `K[t, x_{i,j}]`. -/
noncomputable def targetMonom {n d : ℕ} (μ : (Fin n × Fin d) →₀ ℕ) (D : ℕ) :
    Option (Fin n × Fin d) →₀ ℕ :=
  Finsupp.single none D + μ.mapDomain some

lemma targetMonom_none {n d : ℕ} (μ : (Fin n × Fin d) →₀ ℕ) (D : ℕ) :
    targetMonom μ D none = D := by
  simp [targetMonom, Finsupp.mapDomain_of_notMem_range]

lemma targetMonom_some {n d : ℕ} (μ : (Fin n × Fin d) →₀ ℕ) (D : ℕ)
    (p : Fin n × Fin d) :
    targetMonom μ D (some p) = μ p := by
  simp [targetMonom, Finsupp.mapDomain_apply, Finsupp.single_apply, eq_comm]

lemma targetMonom_injective {n d : ℕ} :
    Function.Injective (fun p : ((Fin n × Fin d) →₀ ℕ) × ℕ ↦ targetMonom p.1 p.2) := by
  rintro ⟨μ₁, D₁⟩ ⟨μ₂, D₂⟩ h
  have hD : D₁ = D₂ := by
    have := DFunLike.congr_fun h none
    simpa [targetMonom_none] using this
  have hμ : μ₁ = μ₂ := by
    ext p
    have := DFunLike.congr_fun h (some p)
    simpa [targetMonom_some] using this
  exact Prod.ext hμ hD

lemma targetMonom_add {n d : ℕ} (μ₁ μ₂ : (Fin n × Fin d) →₀ ℕ) (D₁ D₂ : ℕ) :
    targetMonom (μ₁ + μ₂) (D₁ + D₂) = targetMonom μ₁ D₁ + targetMonom μ₂ D₂ := by
  ext v
  rcases v with _ | p <;> simp [targetMonom_none, targetMonom_some]

/-- Total exponent sum `∑_{i=1}^n M(i, d)` of the last-index variables `a_{i,d}` in a
coefficient monomial `M`. -/
def lastCount {n d : ℕ} (M : CoeffVar n d →₀ ℕ) : ℕ :=
  ∑ i : Fin n, M (i, Fin.last d)

lemma lastCount_single_last {n d : ℕ} (i : Fin n) (c : ℕ) :
    lastCount (Finsupp.single (i, Fin.last d) c) = c := by
  simp only [lastCount, Finsupp.single_apply, Prod.mk.injEq, and_true]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [Ne.symm hi']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Projection of a coefficient monomial `M` on `Fin n × Fin (d + 1)` onto `Fin n × Fin d` by
folding the `a_{i,d}` exponent into `(i, 0)` along the elimination substitution
`a_{i,d} ↦ -∑_{j < d} x_{i,j} t^{d - j}`. -/
noncomputable def collapseLast {n d : ℕ} (M : CoeffVar n d →₀ ℕ) :
    (Fin n × Fin d) →₀ ℕ :=
  ∑ p : Fin n × Fin d,
    Finsupp.single p (M (p.1, p.2.castSucc) + if p.2.1 = 0 then M (p.1, Fin.last d) else 0)

lemma collapseLast_apply {n d : ℕ} (M : CoeffVar n d →₀ ℕ) (p : Fin n × Fin d) :
    collapseLast M p = M (p.1, p.2.castSucc) + if p.2.1 = 0 then M (p.1, Fin.last d) else 0 := by
  simp [collapseLast, Finset.sum_apply, Finsupp.single_apply, Finset.sum_add_distrib]

lemma elimParamCoeffAlgHom_monomial_none_le
    (K : Type*) [Field K] (n d : ℕ) (M : CoeffVar n d →₀ ℕ)
    (e : Option (Fin n × Fin d) →₀ ℕ)
    (he : (elimParamCoeffAlgHom K n d (MvPolynomial.monomial M 1)).coeff e ≠ 0) :
    e none ≤ d * lastCount M := by
  induction M using Finsupp.induction generalizing e with
  | zero =>
    simp only [MvPolynomial.monomial_zero', map_one, MvPolynomial.coeff_one] at he
    split_ifs at he with h0
    · subst h0
      simp
    · exact absurd rfl he
  | single_add v c f _ hc0 ih =>
    clear hc0
    have hmon : MvPolynomial.monomial (Finsupp.single v c + f) (1 : K) =
        MvPolynomial.monomial (Finsupp.single v c) 1 * MvPolynomial.monomial f 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon, map_mul, MvPolynomial.coeff_mul] at he
    obtain ⟨⟨e₁, e₂⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_antidiagonal] at hab
    subst hab
    rw [Finsupp.coe_add, Pi.add_apply]
    have he₁ : e₁ none ≤ d * (if v.2 = Fin.last d then c else 0) := by
      rcases v with ⟨i, j⟩
      have he₁_coeff := left_ne_zero_of_mul hne
      by_cases hj : j.1 < d
      · have hj_ne : j ≠ Fin.last d := fun h ↦ by subst h; simp at hj
        rw [ite_eq_right (fun h ↦ absurd h hj_ne), Nat.mul_zero]
        rw [← MvPolynomial.X_pow_eq_monomial, map_pow,
          elimParamCoeffAlgHom_X_of_lt K n d i j hj, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial] at he₁_coeff
        split_ifs at he₁_coeff with he₁_eq
        · subst he₁_eq
          simp
        · exact absurd rfl he₁_coeff
      · have hj_last : j = Fin.last d := by
          ext
          dsimp only [Fin.val_last]
          omega
        subst hj_last
        have hfin : (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := rfl
        simp only [↓reduceIte]
        rw [← MvPolynomial.X_pow_eq_monomial, map_pow, hfin,
          elimParamCoeffAlgHom_X_last] at he₁_coeff
        clear hmon ih hne he
        induction c generalizing e₁ with
        | zero =>
          rw [pow_zero, MvPolynomial.coeff_one] at he₁_coeff
          split_ifs at he₁_coeff with h0
          · subst h0
            simp
          · exact absurd rfl he₁_coeff
        | succ c ihc =>
          rw [pow_succ, MvPolynomial.coeff_mul] at he₁_coeff
          obtain ⟨⟨a, b⟩, hab, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero he₁_coeff
          rw [Finset.mem_antidiagonal] at hab
          subst hab
          rw [Finsupp.coe_add, Pi.add_apply, Nat.mul_succ]
          have ha_coeff :
              ((-∑ j : Fin d,
                (MvPolynomial.X (some (i, j)) :
                  MvPolynomial (Option (Fin n × Fin d)) K) *
                (MvPolynomial.X none :
                  MvPolynomial (Option (Fin n × Fin d)) K) ^ (d - j.1)) ^ c).coeff a ≠ 0 :=
            left_ne_zero_of_mul hmul
          refine Nat.add_le_add (ihc a ha_coeff) ?_
          have hb := right_ne_zero_of_mul hmul
          rw [MvPolynomial.coeff_neg, neg_ne_zero, MvPolynomial.coeff_sum] at hb
          obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial] at hr
          split_ifs at hr with hb_eq
          · subst hb_eq
            simp
          · exact absurd rfl hr
    have he₂ : e₂ none ≤ d * lastCount f := ih e₂ (right_ne_zero_of_mul hne)
    rcases v with ⟨i, j⟩
    have hlast : lastCount (Finsupp.single (i, j) c + f) =
        lastCount f + if j = Fin.last d then c else 0 := by
      simp only [lastCount, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    by_cases hj : j.1 < d
    · have hj_ne : j ≠ Fin.last d := fun h ↦ by subst h; simp at hj
      have he₁0 : e₁ none = 0 := by
        have he₁_coeff := left_ne_zero_of_mul hne
        rw [← MvPolynomial.X_pow_eq_monomial, map_pow,
          elimParamCoeffAlgHom_X_of_lt K n d i j hj, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial] at he₁_coeff
        split_ifs at he₁_coeff with he₁_eq
        · subst he₁_eq; simp
        · exact absurd rfl he₁_coeff
      rw [hlast, ite_eq_right (fun h ↦ absurd h hj_ne), add_zero, he₁0, zero_add]
      exact he₂
    · have hj_last : j = Fin.last d := by
        ext
        dsimp only [Fin.val_last]
        omega
      subst hj_last
      simp only [↓reduceIte] at he₁
      rw [hlast]
      simp only [↓reduceIte, Nat.mul_add]
      rw [add_comm (d * lastCount f)]
      exact Nat.add_le_add he₁ he₂

lemma elimParamCoeffAlgHom_monomial_coeff_top
    (K : Type*) [Field K] (n d : ℕ) (hd : 1 ≤ d) (M : CoeffVar n d →₀ ℕ)
    (μ : (Fin n × Fin d) →₀ ℕ) :
    (elimParamCoeffAlgHom K n d (MvPolynomial.monomial M 1)).coeff
        (targetMonom μ (d * lastCount M)) =
      if μ = collapseLast M then (-1 : K) ^ lastCount M else 0 := by
  induction M using Finsupp.induction generalizing μ with
  | zero =>
    have hlast : lastCount (0 : CoeffVar n d →₀ ℕ) = 0 := by simp [lastCount]
    have hcol : collapseLast (0 : CoeffVar n d →₀ ℕ) = 0 := by ext p; simp [collapseLast_apply]
    rw [hlast, hcol, Nat.mul_zero, pow_zero, MvPolynomial.monomial_zero', map_one]
    by_cases hμ : μ = 0
    · subst hμ
      have ht0 : targetMonom (0 : (Fin n × Fin d) →₀ ℕ) 0 = 0 := by
        ext v; rcases v with _ | p <;> simp [targetMonom_none, targetMonom_some]
      simp [ht0]
    · have h0_eq : (0 : Option (Fin n × Fin d) →₀ ℕ) =
          targetMonom (0 : (Fin n × Fin d) →₀ ℕ) 0 := by
        ext v; rcases v with _ | p <;> simp [targetMonom_none, targetMonom_some]
      have ht0 : (0 : Option (Fin n × Fin d) →₀ ℕ) ≠ targetMonom μ 0 := fun h ↦ hμ (by
        have hp := @targetMonom_injective n d (0, 0) (μ, 0) (h0_eq.symm.trans h)
        exact (Prod.mk.inj hp).1.symm)
      rw [map_one, MvPolynomial.coeff_one]
      exact (ite_eq_right (fun h ↦ absurd h ht0)).trans (ite_eq_right (fun h ↦ absurd h hμ)).symm
  | single_add v c f _ hc0 ih =>
    clear hc0
    rcases v with ⟨i, j⟩
    have hmon : MvPolynomial.monomial (Finsupp.single (i, j) c + f) (1 : K) =
        MvPolynomial.monomial (Finsupp.single (i, j) c) 1 * MvPolynomial.monomial f 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    have hlast : lastCount (Finsupp.single (i, j) c + f) =
        lastCount f + if j = Fin.last d then c else 0 := by
      simp only [lastCount, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    by_cases hj : j.1 < d
    · have hj_ne : j ≠ Fin.last d := fun h ↦ by subst h; simp at hj
      let j' : Fin d := ⟨j.1, hj⟩
      have hcol : collapseLast (Finsupp.single (i, j) c + f) =
          collapseLast f + Finsupp.single (i, j') c := by
        ext ⟨i', r⟩
        simp only [collapseLast_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Prod.mk.injEq]
        by_cases hi' : i' = i
        · subst hi'
          by_cases hr : r = j'
          · subst hr
            have hrc : j'.castSucc = j := Fin.ext rfl
            simp only [true_and, hrc, ↓reduceIte, hj_ne]
            ring_nf
          · have hrc : j ≠ r.castSucc :=
              fun h ↦ hr (Fin.ext (congr_arg (Fin.val : Fin (d + 1) → ℕ) h.symm))
            have hne_r : j' ≠ r := Ne.symm hr
            simp [hrc, hj_ne, hne_r]
        · simp [Ne.symm hi']
      have hsingle_eq : Finsupp.single (some (i, j')) c =
          targetMonom (Finsupp.single (i, j') c) 0 := by
        ext v
        rcases v with _ | p <;>
          simp [targetMonom_none, targetMonom_some, Finsupp.single_apply]
      rw [hmon, map_mul, ← MvPolynomial.X_pow_eq_monomial, map_pow,
        elimParamCoeffAlgHom_X_of_lt K n d i j hj, MvPolynomial.X_pow_eq_monomial,
        hsingle_eq, hlast, ite_eq_right (fun h ↦ absurd h hj_ne), add_zero, hcol]
      by_cases hle : Finsupp.single (i, j') c ≤ μ
      · obtain ⟨μ', rfl⟩ := exists_add_of_le hle
        have htsub : targetMonom (Finsupp.single (i, j') c + μ') (d * lastCount f) =
            targetMonom (Finsupp.single (i, j') c) 0 + targetMonom μ' (d * lastCount f) := by
          rw [← targetMonom_add, zero_add]
        rw [htsub, MvPolynomial.coeff_monomial_mul, one_mul, ih μ']
        by_cases hμ' : μ' = collapseLast f
        · subst hμ'
          simp [add_comm]
        · have hne_add :
              Finsupp.single (i, j') c + μ' ≠ collapseLast f + Finsupp.single (i, j') c :=
            fun h ↦ hμ' (add_left_cancel (h.trans (add_comm _ _)))
          simp [hμ', hne_add]
      · have hzero : ((MvPolynomial.monomial (targetMonom (Finsupp.single (i, j') c) 0) (1 : K)) *
            elimParamCoeffAlgHom K n d (MvPolynomial.monomial f 1)).coeff
              (targetMonom μ (d * lastCount f)) = 0 := by
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
          rw [Finset.mem_antidiagonal] at hab
          rw [MvPolynomial.coeff_monomial]
          split_ifs with ha
          · subst ha
            exfalso
            apply hle
            intro p
            have hp := DFunLike.congr_fun hab (some p)
            rw [Finsupp.coe_add, Pi.add_apply, targetMonom_some, targetMonom_some] at hp
            omega
          · simp
        have hne_add : μ ≠ collapseLast f + Finsupp.single (i, j') c := by
          intro h
          apply hle
          rw [h, add_comm]
          exact le_add_of_nonneg_right zero_le
        rw [hzero, ite_eq_right (fun h ↦ absurd h hne_add)]
    · have hj_last : j = Fin.last d := by
        ext
        dsimp only [Fin.val_last]
        omega
      subst hj_last
      let z0 : Fin d := ⟨0, hd⟩
      have hne_last : ∀ r : Fin d, Fin.last d ≠ r.castSucc := fun r h ↦ by
        have hv := congr_arg Fin.val h
        dsimp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      have hcol : collapseLast (Finsupp.single (i, Fin.last d) c + f) =
          collapseLast f + Finsupp.single (i, z0) c := by
        ext ⟨i', r⟩
        simp only [collapseLast_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Prod.mk.injEq]
        by_cases hi' : i' = i
        · subst hi'
          by_cases hr0 : r.1 = 0
          · have hr_eq : r = z0 := by ext; exact hr0
            subst hr_eq
            simp only [true_and, hne_last z0, ↓reduceIte, z0]
            ring
          · simp [hr0, hne_last r, show z0 ≠ r from fun h ↦ hr0 (congr_arg Fin.val h.symm)]
        · simp [Ne.symm hi']
      have hfin : (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := rfl
      simp only [↓reduceIte] at hlast
      rw [hlast, Nat.mul_add, pow_add, hcol, hmon, map_mul, MvPolynomial.coeff_mul]
      have hpow_le : ∀ b : Option (Fin n × Fin d) →₀ ℕ,
          (elimParamCoeffAlgHom K n d
            (MvPolynomial.monomial (Finsupp.single (i, Fin.last d) c) 1)).coeff b ≠ 0 →
          b none ≤ d * c := by
        intro b hb
        have h1 := elimParamCoeffAlgHom_monomial_none_le K n d
          (Finsupp.single (i, Fin.last d) c) b hb
        rwa [lastCount_single_last] at h1
      have hpow_top : ∀ ν : (Fin n × Fin d) →₀ ℕ,
          (elimParamCoeffAlgHom K n d
            (MvPolynomial.monomial (Finsupp.single (i, Fin.last d) c) 1)).coeff
              (targetMonom ν (d * c)) =
            if ν = Finsupp.single (i, z0) c then (-1 : K) ^ c else 0 := by
        intro ν
        rw [← MvPolynomial.X_pow_eq_monomial, map_pow, hfin, elimParamCoeffAlgHom_X_last]
        clear ih hcol hlast μ hmon hpow_le
        let stepPoly : MvPolynomial (Option (Fin n × Fin d)) K :=
          -(∑ r : Fin d, MvPolynomial.X (some (i, r)) * MvPolynomial.X none ^ (d - r.1))
        change (stepPoly ^ c).coeff (targetMonom ν (d * c)) = _
        induction c generalizing ν with
        | zero =>
          rw [pow_zero, Nat.mul_zero, Finsupp.single_zero, MvPolynomial.coeff_one]
          by_cases hν : ν = 0
          · subst hν
            have ht0 : targetMonom (0 : (Fin n × Fin d) →₀ ℕ) 0 = 0 := by
              ext v; rcases v with _ | p <;> simp [targetMonom_none, targetMonom_some]
            simp [ht0]
          · have h0_eq : (0 : Option (Fin n × Fin d) →₀ ℕ) =
                targetMonom (0 : (Fin n × Fin d) →₀ ℕ) 0 := by
              ext v; rcases v with _ | p <;> simp [targetMonom_none, targetMonom_some]
            have ht0 : (0 : Option (Fin n × Fin d) →₀ ℕ) ≠ targetMonom ν 0 := fun h ↦ hν (by
              have hp := @targetMonom_injective n d (0, 0) (ν, 0) (h0_eq.symm.trans h)
              exact (Prod.mk.inj hp).1.symm)
            rw [ite_eq_right (fun h ↦ absurd h ht0), ite_eq_right (fun h ↦ absurd h hν)]
        | succ c ihc =>
          rw [pow_succ, MvPolynomial.coeff_mul]
          by_cases hν : ν = Finsupp.single (i, z0) (c + 1)
          · subst hν
            rw [Finset.sum_eq_single (targetMonom (Finsupp.single (i, z0) c) (d * c),
                targetMonom (Finsupp.single (i, z0) 1) d)]
            · rw [ihc (Finsupp.single (i, z0) c)]
              simp only [↓reduceIte]
              dsimp only [stepPoly]
              rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_sum, Finset.sum_eq_single z0]
              · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
                  MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
                have hteq : Finsupp.single (some (i, z0)) 1 + Finsupp.single none (d - z0.1) =
                    targetMonom (Finsupp.single (i, z0) 1) d := by
                  ext v
                  rcases v with _ | p <;>
                    simp [targetMonom_none, targetMonom_some, Finsupp.single_apply, z0, add_comm]
                simp only [hteq, ↓reduceIte, pow_succ]
              · intro r _ hr
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
                  MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
                  ite_eq_right]
                intro heq
                have hnone := DFunLike.congr_fun heq none
                simp [targetMonom_none] at hnone
                apply hr
                ext
                dsimp only [z0]
                omega
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
            · rintro ⟨a, b⟩ hab hne
              rw [Finset.mem_antidiagonal] at hab
              by_cases ha0 : (stepPoly ^ c).coeff a = 0
              · simp [ha0]
              · by_cases hb0 : stepPoly.coeff b = 0
                · simp [hb0]
                · exfalso
                  have ha_le : a none ≤ d * c := by
                    have h' := elimParamCoeffAlgHom_monomial_none_le K n d
                      (Finsupp.single (i, Fin.last d) c) a (by
                        rw [← MvPolynomial.X_pow_eq_monomial, map_pow, hfin,
                          elimParamCoeffAlgHom_X_last]
                        exact ha0)
                    rwa [lastCount_single_last] at h'
                  dsimp only [stepPoly] at hb0
                  rw [MvPolynomial.coeff_neg, neg_eq_zero, MvPolynomial.coeff_sum] at hb0
                  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb0
                  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
                    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial] at hr
                  split_ifs at hr with hb_eq
                  · subst hb_eq
                    have hnone := DFunLike.congr_fun hab none
                    rw [Finsupp.coe_add, Pi.add_apply, targetMonom_none] at hnone
                    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hnone
                    have hsome0 : (Finsupp.single (some (i, r)) 1 :
                        Option (Fin n × Fin d) →₀ ℕ) none = 0 :=
                      Finsupp.single_eq_of_ne (Option.some_ne_none (i, r)).symm
                    rw [hsome0, zero_add, Nat.mul_succ] at hnone
                    have hr0 : r = z0 := by
                      ext
                      dsimp only [z0] at hnone ⊢
                      omega
                    subst hr0
                    have ha_none : a none = d * c := by
                      dsimp only [z0] at hnone
                      omega
                    have ha_eq : a = targetMonom (Finsupp.single (i, z0) c) (d * c) := by
                      have hta : a = targetMonom
                          (a.comapDomain some
                            (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d))))
                          (d * c) := by
                        ext v
                        rcases v with _ | p
                        · rw [targetMonom_none, ha_none]
                        · rw [targetMonom_some, Finsupp.comapDomain_apply]
                      rw [hta, ihc] at ha0
                      split_ifs at ha0 with hcomap
                      · rw [hta, hcomap]
                      · exact absurd rfl ha0
                    apply hne
                    ext1
                    · exact ha_eq
                    · ext v
                      rcases v with _ | p
                      · rw [targetMonom_none]
                        simp [z0]
                      · rw [targetMonom_some, Finsupp.coe_add, Pi.add_apply,
                          Finsupp.single_apply, Finsupp.single_apply]
                        simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, add_zero]
                        rw [Finsupp.single_apply]
                  · exact absurd rfl hr
            · intro hmem
              rw [Finset.mem_antidiagonal] at hmem
              exfalso
              apply hmem
              rw [← targetMonom_add, add_comm, ← Finsupp.single_add]
              congr 1
              rw [add_comm]
          · rw [ite_eq_right (fun h ↦ absurd h hν)]
            refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
            rw [Finset.mem_antidiagonal] at hab
            by_cases ha0 : (stepPoly ^ c).coeff a = 0
            · simp [ha0]
            · by_cases hb0 : stepPoly.coeff b = 0
              · simp [hb0]
              · exfalso
                have ha_le : a none ≤ d * c := by
                  have h' := elimParamCoeffAlgHom_monomial_none_le K n d
                    (Finsupp.single (i, Fin.last d) c) a (by
                      rw [← MvPolynomial.X_pow_eq_monomial, map_pow, hfin,
                        elimParamCoeffAlgHom_X_last]
                      exact ha0)
                  rwa [lastCount_single_last] at h'
                dsimp only [stepPoly] at hb0
                rw [MvPolynomial.coeff_neg, neg_eq_zero, MvPolynomial.coeff_sum] at hb0
                obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb0
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
                  MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial] at hr
                split_ifs at hr with hb_eq
                · subst hb_eq
                  have hnone := DFunLike.congr_fun hab none
                  rw [Finsupp.coe_add, Pi.add_apply, targetMonom_none] at hnone
                  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hnone
                  have hsome0 : (Finsupp.single (some (i, r)) 1 :
                      Option (Fin n × Fin d) →₀ ℕ) none = 0 :=
                    Finsupp.single_eq_of_ne (Option.some_ne_none (i, r)).symm
                  rw [hsome0, zero_add, Nat.mul_succ] at hnone
                  have hr0 : r = z0 := by
                    ext
                    dsimp only [z0] at hnone ⊢
                    omega
                  subst hr0
                  have ha_none : a none = d * c := by
                    dsimp only [z0] at hnone
                    omega
                  have ha_eq : a = targetMonom (Finsupp.single (i, z0) c) (d * c) := by
                    have hta : a = targetMonom
                        (a.comapDomain some
                          (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d))))
                        (d * c) := by
                      ext v
                      rcases v with _ | p
                      · rw [targetMonom_none, ha_none]
                      · rw [targetMonom_some, Finsupp.comapDomain_apply]
                    rw [hta, ihc] at ha0
                    split_ifs at ha0 with hcomap
                    · rw [hta, hcomap]
                    · exact absurd rfl ha0
                  apply hν
                  ext p
                  have hp := DFunLike.congr_fun hab (some p)
                  rw [ha_eq, Finsupp.coe_add, Pi.add_apply, targetMonom_some,
                    targetMonom_some] at hp
                  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
                    reduceCtorEq, ↓reduceIte] at hp
                  by_cases hp0 : (i, z0) = p
                  · subst hp0; simp at hp ⊢; omega
                  · simp [hp0] at hp ⊢; omega
                · exact absurd rfl hr
      by_cases hμ : μ = collapseLast f + Finsupp.single (i, z0) c
      · subst hμ
        rw [Finset.sum_eq_single (targetMonom (Finsupp.single (i, z0) c) (d * c),
            targetMonom (collapseLast f) (d * lastCount f))]
        · rw [hpow_top, ih]
          simp [mul_comm]
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha0 : (elimParamCoeffAlgHom K n d
              (MvPolynomial.monomial (Finsupp.single (i, Fin.last d) c) 1)).coeff a = 0
          · simp [ha0]
          · by_cases hb0 : (elimParamCoeffAlgHom K n d (MvPolynomial.monomial f 1)).coeff b = 0
            · simp [hb0]
            · exfalso
              have ha_le : a none ≤ d * c := hpow_le a ha0
              have hb_le : b none ≤ d * lastCount f :=
                elimParamCoeffAlgHom_monomial_none_le K n d f b hb0
              have hnone := DFunLike.congr_fun hab none
              dsimp only at hnone
              rw [Finsupp.coe_add, Pi.add_apply, targetMonom_none] at hnone
              have ha_none : a none = d * c := by omega
              have hb_none : b none = d * lastCount f := by omega
              have ha_eq : a = targetMonom (Finsupp.single (i, z0) c) (d * c) := by
                have hta : a = targetMonom
                    (a.comapDomain some
                      (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d))))
                    (d * c) := by
                  ext v; rcases v with _ | p
                  · rw [targetMonom_none, ha_none]
                  · rw [targetMonom_some, Finsupp.comapDomain_apply]
                rw [hta, hpow_top] at ha0
                split_ifs at ha0 with hcomap
                · rw [hta, hcomap]
                · exact absurd rfl ha0
              have hb_eq : b = targetMonom (collapseLast f) (d * lastCount f) := by
                have htb : b = targetMonom
                    (b.comapDomain some
                      (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d))))
                    (d * lastCount f) := by
                  ext v; rcases v with _ | p
                  · rw [targetMonom_none, hb_none]
                  · rw [targetMonom_some, Finsupp.comapDomain_apply]
                rw [htb, ih] at hb0
                split_ifs at hb0 with hcomap
                · rw [htb, hcomap]
                · exact absurd rfl hb0
              exact hne (Prod.ext ha_eq hb_eq)
        · intro hmem
          rw [Finset.mem_antidiagonal] at hmem
          exfalso
          apply hmem
          rw [add_comm, ← targetMonom_add, add_comm]
      · rw [ite_eq_right (fun h ↦ absurd h hμ)]
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha0 : (elimParamCoeffAlgHom K n d
            (MvPolynomial.monomial (Finsupp.single (i, Fin.last d) c) 1)).coeff a = 0
        · simp [ha0]
        · by_cases hb0 : (elimParamCoeffAlgHom K n d (MvPolynomial.monomial f 1)).coeff b = 0
          · simp [hb0]
          · exfalso
            have ha_le : a none ≤ d * c := hpow_le a ha0
            have hb_le : b none ≤ d * lastCount f :=
              elimParamCoeffAlgHom_monomial_none_le K n d f b hb0
            have hnone := DFunLike.congr_fun hab none
            dsimp only at hnone
            rw [Finsupp.coe_add, Pi.add_apply, targetMonom_none] at hnone
            have ha_none : a none = d * c := by omega
            have hb_none : b none = d * lastCount f := by omega
            have ha_eq : a = targetMonom (Finsupp.single (i, z0) c) (d * c) := by
              have hta : a = targetMonom
                  (a.comapDomain some
                    (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d))))
                  (d * c) := by
                ext v; rcases v with _ | p
                · rw [targetMonom_none, ha_none]
                · rw [targetMonom_some, Finsupp.comapDomain_apply]
              rw [hta, hpow_top] at ha0
              split_ifs at ha0 with hcomap
              · rw [hta, hcomap]
              · exact absurd rfl ha0
            have hb_eq : b = targetMonom (collapseLast f) (d * lastCount f) := by
              have htb : b = targetMonom
                  (b.comapDomain some
                    (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d))))
                  (d * lastCount f) := by
                ext v; rcases v with _ | p
                · rw [targetMonom_none, hb_none]
                · rw [targetMonom_some, Finsupp.comapDomain_apply]
              rw [htb, ih] at hb0
              split_ifs at hb0 with hcomap
              · rw [htb, hcomap]
              · exact absurd rfl hb0
            apply hμ
            have hsum_t : targetMonom (collapseLast f + Finsupp.single (i, z0) c)
                (d * lastCount f + d * c) = targetMonom μ (d * lastCount f + d * c) := by
              calc targetMonom (collapseLast f + Finsupp.single (i, z0) c)
                      (d * lastCount f + d * c)
                  = targetMonom (collapseLast f) (d * lastCount f) +
                      targetMonom (Finsupp.single (i, z0) c) (d * c) :=
                    targetMonom_add _ _ _ _
                _ = a + b := by rw [ha_eq, hb_eq, add_comm]
                _ = targetMonom μ (d * lastCount f + d * c) := hab
            have hp := @targetMonom_injective n d
              (collapseLast f + Finsupp.single (i, z0) c, d * lastCount f + d * c)
              (μ, d * lastCount f + d * c) hsum_t
            exact (Prod.mk.inj hp).1.symm

lemma linearIndependent_of_distinct_leading {τ ι K : Type*} [Field K]
    (instOrd : LinearOrder (τ →₀ ℕ)) (v : ι → MvPolynomial τ K) (lead : ι → (τ →₀ ℕ))
    (hinj : Function.Injective lead)
    (hcoeff : ∀ i : ι, (v i).coeff (lead i) ≠ 0)
    (hle : ∀ (i : ι) (m : τ →₀ ℕ), (v i).coeff m ≠ 0 → ¬ @LT.lt _ instOrd.toLT (lead i) m) :
    LinearIndependent K v := by
  classical
  let _ : LinearOrder (τ →₀ ℕ) := instOrd
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra hne
  push Not at hne
  let t := s.filter (fun i ↦ c i ≠ 0)
  have ht : t.Nonempty := by
    obtain ⟨i, hi, hci⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image t lead ht
  have hi₀_s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  have h0 := congr_arg (fun p : MvPolynomial τ K ↦ p.coeff (lead i₀)) hsum
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i₀] at h0
  · simp only [MvPolynomial.coeff_smul, smul_eq_mul] at h0
    change c i₀ * (v i₀).coeff (lead i₀) = 0 at h0
    exact hci₀ ((mul_eq_zero.mp h0).resolve_right (hcoeff i₀))
  · intro i hi hne_i
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hci : c i = 0
    · simp [hci]
    · have hi_t : i ∈ t := Finset.mem_filter.mpr ⟨hi, hci⟩
      have hne_lead : lead i ≠ lead i₀ := fun h ↦ hne_i (hinj h)
      have hlt : @LT.lt _ instOrd.toLT (lead i) (lead i₀) :=
        @lt_of_le_of_ne _ instOrd.toPartialOrder _ _ (hmax i hi_t) hne_lead
      have hvi0 : (v i).coeff (lead i₀) = 0 := by
        by_contra hv_ne
        exact hle i (lead i₀) hv_ne hlt
      simp [hvi0]
  · intro hmem
    exact absurd hi₀_s hmem

lemma prefix_split_sum (f : ℕ → ℕ) (N K : ℕ) (hK : K ≤ ∑ t ∈ Finset.range N, f t) :
    ∑ t ∈ Finset.range N, min (K - ∑ s ∈ Finset.range t, f s) (f t) = K := by
  induction N with
  | zero =>
    simp at hK
    simp [hK]
  | succ N ih =>
    rw [Finset.sum_range_succ] at hK ⊢
    by_cases hKN : K ≤ ∑ s ∈ Finset.range N, f s
    · have hmin : min (K - ∑ s ∈ Finset.range N, f s) (f N) = 0 := by
        have hsub : K - ∑ s ∈ Finset.range N, f s = 0 := Nat.sub_eq_zero_of_le hKN
        simp [hsub]
      rw [ih hKN, hmin, add_zero]
    · have hmin : min (K - ∑ s ∈ Finset.range N, f s) (f N) = K - ∑ s ∈ Finset.range N, f s :=
        Nat.min_eq_left (by omega)
      have hsum_eq : ∑ t ∈ Finset.range N, min (K - ∑ s ∈ Finset.range t, f s) (f t) =
          ∑ t ∈ Finset.range N, f t := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht_lt : t < N := Finset.mem_range.mp ht
        have hle_t : ∑ s ∈ Finset.range (t + 1), f s ≤ ∑ s ∈ Finset.range N, f s :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt ht_lt))
        rw [Finset.sum_range_succ] at hle_t
        exact Nat.min_eq_right (by omega)
      rw [hsum_eq, hmin]
      omega

private lemma finsupp_degree_eq_sum {ι : Type*} [Fintype ι] (g : ι →₀ ℕ) :
    g.degree = ∑ p : ι, g p := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx)

lemma degree_collapseLast {n d : ℕ} (hd : 1 ≤ d) (M : CoeffVar n d →₀ ℕ) :
    (collapseLast M).degree = M.degree := by
  let z0 : Fin d := ⟨0, hd⟩
  rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp only [collapseLast_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single z0]
  · simp [z0]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (by ext; exact h)
    simp [hj0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Dimension lower bound for the image of `elimParamCoeffAlgHom`**: for any field `K` and
integers `1 ≤ n`, `1 ≤ d`, `1 ≤ m`, the image of the degree-`m` homogeneous component of
`CoeffRing K n d` under `elimParamCoeffAlgHom K n d` has `K`-dimension at least
`Nat.choose (m - 1 + n * d) (n * d - 1) + n * Nat.choose (m - 1 + n * d) (n * d)`. -/
theorem finrank_range_elimParamCoeffAlgHom_ge
    (K : Type*) [Field K] {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Nat.choose (m - 1 + n * d) (n * d - 1) + n * Nat.choose (m - 1 + n * d) (n * d) ≤
      Module.finrank K (LinearMap.range
        ((elimParamCoeffAlgHom K n d).toLinearMap.domRestrict
          (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K m))) := by
  let z0 : Fin d := ⟨0, hd⟩
  let σ := Fin n × Fin d
  let S_m : Finset (σ →₀ ℕ) := (Finset.univ : Finset σ).finsuppAntidiag m
  have hcard_Sm : S_m.card = Nat.choose (m - 1 + n * d) (n * d - 1) := by
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.multichoose_eq]
    have h1 : n * d + m - 1 = m - 1 + n * d := by omega
    rw [h1]
    have h2 : m ≤ m - 1 + n * d := by
      have : 1 ≤ n * d := Nat.mul_pos hn hd
      omega
    rw [← Nat.choose_symm h2]
    congr 1
    omega
  have hsum_var : ∀ v₀ : σ, ∑ μ ∈ S_m, μ v₀ = Nat.choose (m - 1 + n * d) (n * d) := by
    intro v₀
    have hsymm : ∀ v : σ, ∑ μ ∈ S_m, μ v = ∑ μ ∈ S_m, μ v₀ := by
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
    have htotal : (n * d) * (∑ μ ∈ S_m, μ v₀) = m * S_m.card := by
      calc (n * d) * (∑ μ ∈ S_m, μ v₀)
          = ∑ v : σ, ∑ μ ∈ S_m, μ v := by
            simp_rw [hsymm]
            simp [σ, Fintype.card_prod]
        _ = ∑ μ ∈ S_m, ∑ v : σ, μ v := Finset.sum_comm
        _ = ∑ μ ∈ S_m, m := by
            refine Finset.sum_congr rfl fun μ hμ ↦ ?_
            exact (Finset.mem_finsuppAntidiag.mp hμ).1
        _ = m * S_m.card := by simp [mul_comm]
    rw [hcard_Sm] at htotal
    have hchoose : m * Nat.choose (m - 1 + n * d) (n * d - 1) =
        (n * d) * Nat.choose (m - 1 + n * d) (n * d) := by
      have hnd : 1 ≤ n * d := Nat.mul_pos hn hd
      have hstep := Nat.choose_succ_right_eq (m - 1 + n * d) (n * d - 1)
      have ha : n * d - 1 + 1 = n * d := by omega
      have hb : m - 1 + n * d - (n * d - 1) = m := by omega
      rw [ha, hb] at hstep
      linarith
    exact Nat.mul_left_cancel (Nat.mul_pos hn hd) (htotal.trans hchoose)
  let Idx := Σ μ : S_m, Fin ((∑ i : Fin n, μ.1 (i, z0)) + 1)
  have hcard_Idx : Fintype.card Idx =
      Nat.choose (m - 1 + n * d) (n * d - 1) + n * Nat.choose (m - 1 + n * d) (n * d) := by
    have hinner : ∀ i : Fin n,
        (∑ μ : S_m, μ.1 (i, z0)) = Nat.choose (m - 1 + n * d) (n * d) := by
      intro i
      rw [Finset.sum_coe_sort S_m (fun μ ↦ μ (i, z0))]
      exact hsum_var (i, z0)
    calc Fintype.card Idx
        = ∑ μ : S_m, ((∑ i : Fin n, μ.1 (i, z0)) + 1) := by
            dsimp only [Idx]
            rw [Fintype.card_sigma]
            simp only [Fintype.card_fin]
      _ = (∑ μ : S_m, ∑ i : Fin n, μ.1 (i, z0)) + S_m.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              smul_eq_mul, mul_one]
      _ = (∑ i : Fin n, ∑ μ : S_m, μ.1 (i, z0)) + Nat.choose (m - 1 + n * d) (n * d - 1) := by
            rw [Finset.sum_comm, hcard_Sm]
      _ = n * Nat.choose (m - 1 + n * d) (n * d) + Nat.choose (m - 1 + n * d) (n * d - 1) := by
            congr 1
            rw [Finset.sum_congr rfl (fun i _ ↦ hinner i)]
            simp
      _ = Nat.choose (m - 1 + n * d) (n * d - 1) + n * Nat.choose (m - 1 + n * d) (n * d) :=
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
    simp [liftM, Finset.sum_apply, Finsupp.single_apply]
  have hliftM_last : ∀ α : Idx, lastCount (liftM α) = α.2.1 := by
    intro α
    rw [← hk_sum α]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hliftM_apply]
    simp
  have hliftM_col : ∀ α : Idx, collapseLast (liftM α) = α.1.1 := by
    intro α
    ext ⟨i, j⟩
    rw [collapseLast_apply]
    have h1 : liftM α (i, j.castSucc) =
        α.1.1 (i, j) - if j.1 = 0 then kCoeff α i else 0 := by
      rw [hliftM_apply]
      simp [j.2]
    have h2 : liftM α (i, Fin.last d) = kCoeff α i := by
      rw [hliftM_apply]
      simp
    rw [h1, h2]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = z0 := by ext; exact hj0
      subst hj_eq
      simp only [z0, ↓reduceIte]
      exact Nat.sub_add_cancel (hk_le α i)
    · simp [hj0]
  have hliftM_deg : ∀ α : Idx, (liftM α).degree = m := by
    intro α
    have hdeg_μ : α.1.1.degree = m := by
      rw [finsupp_degree_eq_sum]
      exact (Finset.mem_finsuppAntidiag.mp α.1.2).1
    rw [← degree_collapseLast hd (liftM α), hliftM_col α, hdeg_μ]
  let elem : Idx → MvPolynomial.homogeneousSubmodule (CoeffVar n d) K m := fun α ↦
    ⟨MvPolynomial.monomial (liftM α) 1,
      MvPolynomial.isHomogeneous_monomial 1 (hliftM_deg α)⟩
  let fLin := (elimParamCoeffAlgHom K n d).toLinearMap.domRestrict
    (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K m)
  let emb : Option (Fin n × Fin d) ≃ Fin (Fintype.card (Option (Fin n × Fin d))) :=
    Fintype.equivFin _
  let fMap : (Option (Fin n × Fin d) →₀ ℕ) →
      (Fin (Fintype.card (Option (Fin n × Fin d))) →₀ ℕ) :=
    Finsupp.mapDomain emb
  obtain ⟨instTail⟩ : Nonempty (LinearOrder (Option (Fin n × Fin d) →₀ ℕ)) :=
    ⟨LinearOrder.lift' (fun e : Option (Fin n × Fin d) →₀ ℕ ↦ toLex (fMap e))
      (fun e₁ e₂ h ↦ Finsupp.mapDomain_injective emb.injective (ofLex.injective h))⟩
  let : LinearOrder (Option (Fin n × Fin d) →₀ ℕ) := instTail
  let key : (Option (Fin n × Fin d) →₀ ℕ) → ℕ ×ₗ (Option (Fin n × Fin d) →₀ ℕ) :=
    fun e ↦ toLex (e none, e)
  have hkey_inj : Function.Injective key :=
    fun e₁ e₂ h ↦ (Prod.mk.inj (ofLex.injective h)).2
  let instLex : LinearOrder (ℕ ×ₗ (Option (Fin n × Fin d) →₀ ℕ)) :=
    Prod.Lex.instLinearOrder ℕ (Option (Fin n × Fin d) →₀ ℕ)
  let instMon : LinearOrder (Option (Fin n × Fin d) →₀ ℕ) :=
    { le := fun a b ↦ @LE.le _ instLex.toLE (key a) (key b)
      lt := fun a b ↦ @LT.lt _ instLex.toLT (key a) (key b)
      le_refl := fun a ↦ @le_refl _ instLex.toPreorder (key a)
      le_trans := fun a b c hab hbc ↦ @le_trans _ instLex.toPreorder _ _ _ hab hbc
      lt_iff_le_not_ge := fun a b ↦ @lt_iff_le_not_ge _ instLex.toPreorder _ _
      le_antisymm := fun a b hab hba ↦ hkey_inj (@le_antisymm _ instLex.toPartialOrder _ _ hab hba)
      le_total := fun a b ↦ instLex.le_total (key a) (key b)
      min := fun a b ↦ @ite _ (@LE.le _ instLex.toLE (key a) (key b))
        (instLex.toDecidableLE (key a) (key b)) a b
      max := fun a b ↦ @ite _ (@LE.le _ instLex.toLE (key a) (key b))
        (instLex.toDecidableLE (key a) (key b)) b a
      min_def := fun _ _ ↦ rfl
      max_def := fun _ _ ↦ rfl
      compare := fun a b ↦ @ite _ (@LT.lt _ instLex.toLT (key a) (key b))
        (instLex.toDecidableLT (key a) (key b)) .lt
        (@ite _ (a = b) (inferInstanceAs (Decidable (a = b))) .eq .gt)
      compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl
      toDecidableLE := fun a b ↦ instLex.toDecidableLE (key a) (key b)
      toDecidableLT := fun a b ↦ instLex.toDecidableLT (key a) (key b)
      toDecidableEq := inferInstance }
  let lead : Idx → (Option (Fin n × Fin d) →₀ ℕ) := fun α ↦
    targetMonom α.1.1 (d * α.2.1)
  have hlin : LinearIndependent K (fun α : Idx ↦ fLin (elem α)) := by
    refine linearIndependent_of_distinct_leading instMon
      (fun α : Idx ↦ fLin (elem α)) lead ?_ ?_ ?_
    · intro α₁ α₂ h
      have hp := @targetMonom_injective n d (α₁.1.1, d * α₁.2.1) (α₂.1.1, d * α₂.2.1) h
      have hμ : α₁.1 = α₂.1 := Subtype.ext (Prod.mk.inj hp).1
      have hK_eq : d * α₁.2.1 = d * α₂.2.1 := (Prod.mk.inj hp).2
      have hK : α₁.2.1 = α₂.2.1 := Nat.mul_left_cancel hd hK_eq
      rcases α₁ with ⟨⟨μ₁, hμ₁⟩, k₁⟩
      rcases α₂ with ⟨⟨μ₂, hμ₂⟩, k₂⟩
      simp only [Subtype.mk.injEq] at hμ
      dsimp only at hμ hK
      subst hμ
      have hk_eq : k₁ = k₂ := Fin.ext hK
      subst hk_eq
      rfl
    · intro α
      have htop := elimParamCoeffAlgHom_monomial_coeff_top K n d hd (liftM α) α.1.1
      rw [hliftM_last α, hliftM_col α] at htop
      simp only [↓reduceIte] at htop
      change (elimParamCoeffAlgHom K n d (MvPolynomial.monomial (liftM α) 1)).coeff
        (targetMonom α.1.1 (d * α.2.1)) ≠ 0
      rw [htop]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · intro α e he
      have he_le : e none ≤ d * α.2.1 := by
        rw [← hliftM_last α]
        exact elimParamCoeffAlgHom_monomial_none_le K n d (liftM α) e he
      by_cases hlt : e none < d * α.2.1
      · have hgt : @LT.lt (Option (Fin n × Fin d) →₀ ℕ) instMon.toLT e (lead α) := by
          change @LT.lt _ instLex.toLT (toLex (e none, e)) (toLex ((lead α) none, lead α))
          rw [show (lead α) none = d * α.2.1 from targetMonom_none _ _]
          exact Prod.Lex.left _ _ hlt
        exact @not_lt_of_gt _ instMon.toPreorder _ _ hgt
      · have heq : e none = d * α.2.1 := Nat.le_antisymm he_le (Nat.not_lt.mp hlt)
        let e_dom := e.comapDomain some
          (Function.Injective.injOn (Option.some_injective (α := Fin n × Fin d)))
        have he_target : e = targetMonom e_dom (d * lastCount (liftM α)) := by
          ext v
          rcases v with _ | p
          · rw [targetMonom_none, heq, hliftM_last α]
          · rw [targetMonom_some, Finsupp.comapDomain_apply]
        have htop := elimParamCoeffAlgHom_monomial_coeff_top K n d hd (liftM α) e_dom
        have hlast_eq := hliftM_last α
        have hcol_eq := hliftM_col α
        dsimp only [fLin, elem, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply] at he
        generalize hM : liftM α = M at htop he he_target hlast_eq hcol_eq ⊢
        rw [← he_target] at htop
        rw [htop] at he
        by_cases hcomap : e_dom = α.1.1
        · have he_lead : e = lead α := by
            rw [he_target, hcomap, hlast_eq]
          rw [he_lead]
          exact @lt_irrefl (Option (Fin n × Fin d) →₀ ℕ) instMon.toPreorder _
        · rw [hcol_eq, ite_eq_right (fun h ↦ absurd h hcomap)] at he
          exact absurd rfl he
  let rangeHom : Idx → LinearMap.range fLin := fun α ↦ ⟨fLin (elem α), ⟨elem α, rfl⟩⟩
  have hlin_range : LinearIndependent K rangeHom :=
    hlin.of_comp (LinearMap.range fLin).subtype
  rw [← hcard_Idx]
  exact hlin_range.fintype_card_le_finrank

/-- **Hilbert function lower bound for `resultantIdeal K n d`**: for any field `K` and integers
`1 ≤ n`, `1 ≤ d`, `1 ≤ m`,
`Nat.choose (m - 1 + n * d) (n * d - 1) + n * Nat.choose (m - 1 + n * d) (n * d) ≤
  MvPolynomial.hilbertFunction (resultantIdeal K n d) m`. -/
theorem hilbertFunction_resultantIdeal_ge
    (K : Type*) [Field K] {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Nat.choose (m - 1 + n * d) (n * d - 1) + n * Nat.choose (m - 1 + n * d) (n * d) ≤
      MvPolynomial.hilbertFunction (resultantIdeal K n d) m := by
  let fLin := (elimParamCoeffAlgHom K n d).toLinearMap.domRestrict
    (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K m)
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
  exact finrank_range_elimParamCoeffAlgHom_ge K hn hd hm

end GradedDimension

end Papers.arxiv_2306_02085
