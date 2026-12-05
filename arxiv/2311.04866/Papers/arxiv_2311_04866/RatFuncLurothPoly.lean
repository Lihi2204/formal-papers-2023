module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. I. Efimov, A. P. Petravchuk, M. S.
   Sydorov, "Centralizers of Jacobian derivations", arXiv:2311.04866v1,
   https://arxiv.org/abs/2311.04866v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Univariate Rational Function Subfields Containing a Nonconstant Polynomial

This auxiliary module proves a univariate Lüroth specialization over an algebraically closed field
$\mathbb{K}$: any intermediate field $E \subseteq \mathbb{K}(t)$ containing a nonconstant
polynomial $f \in \mathbb{K}[t] \setminus \mathbb{K}$ is generated over $\mathbb{K}$ by a single
polynomial $w \in \mathbb{K}[t]$, i.e., $E = \mathbb{K}(w)$.

This is used in `Papers.«arxiv-2311.04866».PolyFibration` to specialize bivariate rational
function fields along generic lines $y = y_0$ and deduce the bivariate polynomial Lüroth theorem.
-/

@[expose] public section

namespace Papers.arxiv_2311_04866

open scoped Polynomial

/-- In `RatFunc K`, any intermediate field containing a nonconstant polynomial `f : K[X]` is
generated over `K` by a single polynomial `w_poly : K[X]`. -/
theorem exists_poly_generator_ratFunc {K : Type*} [Field K] [IsAlgClosed K]
    (E : IntermediateField K (RatFunc K)) {f : K[X]} (hf_deg : 0 < f.natDegree)
    (hf_mem : algebraMap K[X] (RatFunc K) f ∈ E) :
    ∃ w_poly : K[X],
      E = IntermediateField.adjoin K ({algebraMap K[X] (RatFunc K) w_poly} : Set (RatFunc K)) := by
  classical
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    rw [hbot, IntermediateField.mem_bot] at hf_mem
    rcases hf_mem with ⟨c, hc⟩
    have hfc : f = Polynomial.C c :=
      IsFractionRing.injective K[X] (RatFunc K) hc.symm
    rw [hfc, Polynomial.natDegree_C] at hf_deg
    omega
  let g : RatFunc K := RatFunc.Luroth.generator E
  have hE_eq : E = IntermediateField.adjoin K ({g} : Set (RatFunc K)) :=
    RatFunc.Luroth.eq_adjoin_generator (E := E)
  have hf_in_g : algebraMap K[X] (RatFunc K) f ∈
      IntermediateField.adjoin K ({g} : Set (RatFunc K)) := hE_eq ▸ hf_mem
  rw [IntermediateField.mem_adjoin_simple_iff] at hf_in_g
  obtain ⟨A, B, hdiv⟩ := hf_in_g
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, map_zero, div_zero] at hdiv
    have hf0 : f = 0 := IsFractionRing.injective K[X] (RatFunc K) (hdiv.trans (map_zero _).symm)
    rw [hf0, Polynomial.natDegree_zero] at hf_deg
    omega
  let d_gcd : K[X] := EuclideanDomain.gcd A B
  have hd0 : d_gcd ≠ 0 := fun h ↦ hB0 (by
    have := EuclideanDomain.gcd_dvd_right A B
    rw [show EuclideanDomain.gcd A B = 0 from h, zero_dvd_iff] at this
    exact this)
  let A' : K[X] := A / d_gcd
  let B' : K[X] := B / d_gcd
  have hA_eq : A = d_gcd * A' := (EuclideanDomain.mul_div_cancel' hd0
    (EuclideanDomain.gcd_dvd_left A B)).symm
  have hB_eq : B = d_gcd * B' := (EuclideanDomain.mul_div_cancel' hd0
    (EuclideanDomain.gcd_dvd_right A B)).symm
  have hB'0 : B' ≠ 0 := fun h ↦ hB0 (by rw [hB_eq, h, mul_zero])
  have hg_tr : Transcendental K g := RatFunc.Luroth.transcendental_generator hE_ne
  have hd_ne : Polynomial.aeval g d_gcd ≠ 0 := by
    intro h
    exact hg_tr ⟨d_gcd, hd0, h⟩
  have hB'_ne : Polynomial.aeval g B' ≠ 0 := by
    intro h
    exact hg_tr ⟨B', hB'0, h⟩
  have hdiv' : algebraMap K[X] (RatFunc K) f =
      Polynomial.aeval g A' / Polynomial.aeval g B' := by
    rw [hdiv, hA_eq, hB_eq, map_mul, map_mul, mul_div_mul_left _ _ hd_ne]
  have hbez : ∃ U V : K[X], U * A' + V * B' = 1 := by
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have h1 := EuclideanDomain.gcd_eq_gcd_ab A B
    apply mul_left_cancel₀ hd0
    calc d_gcd * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B')
        = (d_gcd * A') * EuclideanDomain.gcdA A B +
            (d_gcd * B') * EuclideanDomain.gcdB A B := by ring
      _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hA_eq, ← hB_eq]
      _ = d_gcd * 1 := by rw [← h1, mul_one]
  obtain ⟨U, V, hUV⟩ := hbez
  let u : K[X] := g.num
  let v : K[X] := g.denom
  have hv0 : v ≠ 0 := RatFunc.denom_ne_zero g
  have hg_uv : g = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    (RatFunc.num_div_denom g).symm
  let homPoly (Q : K[X]) : K[X] :=
    ∑ i ∈ Finset.range (Q.natDegree + 1),
      Polynomial.C (Q.coeff i) * u ^ i * v ^ (Q.natDegree - i)
  have hhomPoly_eval : ∀ Q : K[X],
      Polynomial.aeval g Q * algebraMap K[X] (RatFunc K) (v ^ Q.natDegree) =
        algebraMap K[X] (RatFunc K) (homPoly Q) := by
    intro Q
    dsimp only [homPoly]
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ Q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hvR : algebraMap K[X] (RatFunc K) v ≠ 0 :=
      fun h ↦ hv0 (IsFractionRing.injective K[X] (RatFunc K) (h.trans (map_zero _).symm))
    have hvpow : v ^ Q.natDegree = v ^ i * v ^ (Q.natDegree - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hvpow_R : (algebraMap K[X] (RatFunc K) v) ^ Q.natDegree =
        (algebraMap K[X] (RatFunc K) v) ^ i *
          algebraMap K[X] (RatFunc K) (v ^ (Q.natDegree - i)) := by
      rw [← map_pow, hvpow, map_mul, map_pow]
    rw [Algebra.smul_def, hg_uv, div_pow, map_mul, map_mul, map_pow, map_pow,
      IsScalarTower.algebraMap_apply K K[X] (RatFunc K), ← Polynomial.algebraMap_eq,
      hvpow_R, ← mul_assoc,
      mul_assoc (algebraMap K[X] (RatFunc K) ((algebraMap K K[X]) (Q.coeff i))),
      div_mul_cancel₀ _ (pow_ne_zero i hvR)]
  by_cases hB'_deg : B'.natDegree = 0
  · obtain ⟨cB, hcB⟩ := Polynomial.natDegree_eq_zero.mp hB'_deg
    have hcB0 : cB ≠ 0 := fun h ↦ hB'0 (by rw [← hcB, h, map_zero])
    have hA'_eq : Polynomial.aeval g A' =
        algebraMap K[X] (RatFunc K) (Polynomial.C cB * f) := by
      rw [← hcB, Polynomial.aeval_C] at hdiv'
      rw [map_mul, ← Polynomial.algebraMap_eq, hdiv',
        ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
        mul_div_cancel₀ _
          (fun h ↦ hcB0 ((FaithfulSMul.algebraMap_eq_zero_iff K (RatFunc K)).mp h))]
    have hmul_A : homPoly A' = (Polynomial.C cB * f) * v ^ A'.natDegree := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      rw [← hhomPoly_eval A', hA'_eq]
      simp only [map_mul]
    have hv_deg : v.natDegree = 0 := by
      by_contra hv_pos
      have hv_pos' : 0 < v.natDegree := Nat.pos_of_ne_zero hv_pos
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root v
        (Polynomial.natDegree_pos_iff_degree_pos.mp hv_pos').ne'
      have hrdvd : (Polynomial.X - Polynomial.C r) ∣ v := Polynomial.dvd_iff_isRoot.mpr hr
      have hA'_deg : 0 < A'.natDegree := by
        by_contra hA0
        obtain ⟨cA, hcA⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos hA0)
        rw [← hcA, Polynomial.aeval_C] at hA'_eq
        have hfc : Polynomial.C cB * f = Polynomial.C cA :=
          IsFractionRing.injective K[X] (RatFunc K) (hA'_eq.symm.trans (by simp))
        have hdeg0 := congrArg Polynomial.natDegree hfc
        rw [Polynomial.natDegree_C_mul hcB0, Polynomial.natDegree_C] at hdeg0
        omega
      have hrdvd_rhs : (Polynomial.X - Polynomial.C r) ∣ (Polynomial.C cB * f) * v ^ A'.natDegree :=
        dvd_mul_of_dvd_right (dvd_pow hrdvd (Nat.ne_of_gt hA'_deg)) _
      rw [← hmul_A] at hrdvd_rhs
      have heval_r : (homPoly A').eval r = 0 := Polynomial.dvd_iff_isRoot.mp hrdvd_rhs
      dsimp only [homPoly] at heval_r
      change Polynomial.evalRingHom r _ = 0 at heval_r
      rw [map_sum] at heval_r
      rw [Finset.sum_eq_single A'.natDegree] at heval_r
      · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Nat.sub_self, pow_zero, mul_one, mul_eq_zero] at heval_r
        rcases heval_r with hlc | hpow
        · exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hA'_deg) hlc
        · have hur : (Polynomial.X - Polynomial.C r) ∣ u :=
            Polynomial.dvd_iff_isRoot.mpr (eq_zero_of_pow_eq_zero hpow)
          exact (Polynomial.irreducible_X_sub_C r).not_isUnit
            ((RatFunc.isCoprime_num_denom g).isUnit_of_dvd' hur hrdvd)
      · intro i hi hne
        have hilt : i < A'.natDegree :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
        have hsub_pos : 0 < A'.natDegree - i := Nat.sub_pos_of_lt hilt
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
          hr.eq_zero, zero_pow (Nat.ne_of_gt hsub_pos), mul_zero]
      · intro hmem; simp at hmem
    obtain ⟨cv, hcv⟩ := Polynomial.natDegree_eq_zero.mp hv_deg
    have hcv0 : cv ≠ 0 := fun h ↦ hv0 (by rw [← hcv, h, map_zero])
    have hgen_eq : g = algebraMap K[X] (RatFunc K) (Polynomial.C cv⁻¹ * u) := by
      rw [hg_uv, ← hcv, map_mul, ← Polynomial.algebraMap_eq]
      simp only [← IsScalarTower.algebraMap_apply K K[X] (RatFunc K), map_inv₀, div_eq_inv_mul]
    refine ⟨Polynomial.C cv⁻¹ * u, ?_⟩
    rw [hE_eq, hgen_eq]
  · have hB'_pos : 0 < B'.natDegree := Nat.pos_of_ne_zero hB'_deg
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root B'
      (Polynomial.natDegree_pos_iff_degree_pos.mp hB'_pos).ne'
    have hrdvd_B' : (Polynomial.X - Polynomial.C r) ∣ B' := Polynomial.dvd_iff_isRoot.mpr hr
    have hAr_ne : A'.eval r ≠ 0 := by
      intro har0
      have hrdvd_A' : (Polynomial.X - Polynomial.C r) ∣ A' := Polynomial.dvd_iff_isRoot.mpr har0
      have hdvd1 : (Polynomial.X - Polynomial.C r) ∣ (1 : K[X]) := by
        rw [← hUV]
        exact dvd_add (dvd_mul_of_dvd_right hrdvd_A' _) (dvd_mul_of_dvd_right hrdvd_B' _)
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
      simp at hdeg
    let m := max A'.natDegree B'.natDegree
    have hm_pos : 0 < m := lt_of_lt_of_le hB'_pos (le_max_right _ _)
    have hrel : f * homPoly B' * v ^ (m - B'.natDegree) =
        homPoly A' * v ^ (m - A'.natDegree) := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      calc algebraMap K[X] (RatFunc K) (f * homPoly B' * v ^ (m - B'.natDegree))
          = (algebraMap K[X] (RatFunc K) f * (Polynomial.aeval g B' *
              algebraMap K[X] (RatFunc K) (v ^ B'.natDegree))) *
              algebraMap K[X] (RatFunc K) (v ^ (m - B'.natDegree)) := by
            simp only [map_mul, ← hhomPoly_eval]
        _ = ((Polynomial.aeval g A' / Polynomial.aeval g B') * Polynomial.aeval g B') *
              (algebraMap K[X] (RatFunc K) (v ^ B'.natDegree) *
                algebraMap K[X] (RatFunc K) (v ^ (m - B'.natDegree))) := by
            rw [hdiv']; ring
        _ = Polynomial.aeval g A' * algebraMap K[X] (RatFunc K) (v ^ m) := by
            rw [div_mul_cancel₀ _ hB'_ne, ← map_mul, ← pow_add,
              Nat.add_sub_of_le (le_max_right _ _)]
        _ = Polynomial.aeval g A' * (algebraMap K[X] (RatFunc K) (v ^ A'.natDegree) *
              algebraMap K[X] (RatFunc K) (v ^ (m - A'.natDegree))) := by
            rw [← map_mul, ← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
        _ = algebraMap K[X] (RatFunc K) (homPoly A' * v ^ (m - A'.natDegree)) := by
            rw [← mul_assoc, hhomPoly_eval, map_mul]
    have hur_dvd_v : (u - Polynomial.C r * v) ∣ v ^ m := by
      have hdvd_homB : (u - Polynomial.C r * v) ∣ homPoly B' := by
        have hhom_zero : ∑ i ∈ Finset.range (B'.natDegree + 1),
            Polynomial.C (B'.coeff i) * (Polynomial.C r * v) ^ i * v ^ (B'.natDegree - i) = 0 := by
          have hev_r : ∑ i ∈ Finset.range (B'.natDegree + 1), B'.coeff i * r ^ i = 0 := by
            rw [← Polynomial.eval_eq_sum_range]; exact hr
          calc ∑ i ∈ Finset.range (B'.natDegree + 1),
                Polynomial.C (B'.coeff i) * (Polynomial.C r * v) ^ i * v ^ (B'.natDegree - i)
              = (∑ i ∈ Finset.range (B'.natDegree + 1),
                  Polynomial.C (B'.coeff i * r ^ i)) * v ^ B'.natDegree := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
                rw [mul_pow, ← Polynomial.C_pow, map_mul]
                calc Polynomial.C (B'.coeff i) * (Polynomial.C (r ^ i) * v ^ i) *
                      v ^ (B'.natDegree - i)
                    = Polynomial.C (B'.coeff i) * Polynomial.C (r ^ i) *
                        (v ^ i * v ^ (B'.natDegree - i)) := by ring
                  _ = Polynomial.C (B'.coeff i) * Polynomial.C (r ^ i) * v ^ B'.natDegree := by
                      rw [← pow_add, Nat.add_sub_of_le hle]
            _ = Polynomial.C (∑ i ∈ Finset.range (B'.natDegree + 1),
                  B'.coeff i * r ^ i) * v ^ B'.natDegree := by rw [← map_sum]
            _ = 0 := by rw [hev_r, map_zero, zero_mul]
        have hdiff_dvd : ∀ i : ℕ,
            (u - Polynomial.C r * v) ∣ (u ^ i - (Polynomial.C r * v) ^ i) := by
          intro i
          induction i with
          | zero => simp
          | succ n ih =>
            have hid : u ^ (n + 1) - (Polynomial.C r * v) ^ (n + 1) =
                (u - Polynomial.C r * v) * u ^ n +
                  (Polynomial.C r * v) * (u ^ n - (Polynomial.C r * v) ^ n) := by ring
            rw [hid]
            exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)
        have hsub_eq : homPoly B' = homPoly B' - ∑ i ∈ Finset.range (B'.natDegree + 1),
            Polynomial.C (B'.coeff i) * (Polynomial.C r * v) ^ i * v ^ (B'.natDegree - i) := by
          rw [hhom_zero, sub_zero]
        rw [hsub_eq]
        dsimp only [homPoly]
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ ↦ ?_
        have hterm : Polynomial.C (B'.coeff i) * u ^ i * v ^ (B'.natDegree - i) -
            Polynomial.C (B'.coeff i) * (Polynomial.C r * v) ^ i * v ^ (B'.natDegree - i) =
            Polynomial.C (B'.coeff i) * v ^ (B'.natDegree - i) *
              (u ^ i - (Polynomial.C r * v) ^ i) := by ring
        rw [hterm]
        exact dvd_mul_of_dvd_right (hdiff_dvd i) _
      have hdvd_rhs : (u - Polynomial.C r * v) ∣ homPoly A' * v ^ (m - A'.natDegree) := by
        rw [← hrel]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_homB _) _
      have hhomA_cong : ∃ Q_rem : K[X],
          homPoly A' = Polynomial.C (A'.eval r) * v ^ A'.natDegree +
            (u - Polynomial.C r * v) * Q_rem := by
        have hdiff_dvd : ∀ i : ℕ,
            (u - Polynomial.C r * v) ∣ (u ^ i - (Polynomial.C r * v) ^ i) := by
          intro i
          induction i with
          | zero => simp
          | succ n ih =>
            have hid : u ^ (n + 1) - (Polynomial.C r * v) ^ (n + 1) =
                (u - Polynomial.C r * v) * u ^ n +
                  (Polynomial.C r * v) * (u ^ n - (Polynomial.C r * v) ^ n) := by ring
            rw [hid]
            exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)
        have hdvd_diff : (u - Polynomial.C r * v) ∣
            (homPoly A' - ∑ i ∈ Finset.range (A'.natDegree + 1),
              Polynomial.C (A'.coeff i) * (Polynomial.C r * v) ^ i * v ^ (A'.natDegree - i)) := by
          dsimp only [homPoly]
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun i _ ↦ ?_
          have hterm : Polynomial.C (A'.coeff i) * u ^ i * v ^ (A'.natDegree - i) -
              Polynomial.C (A'.coeff i) * (Polynomial.C r * v) ^ i * v ^ (A'.natDegree - i) =
              Polynomial.C (A'.coeff i) * v ^ (A'.natDegree - i) *
                (u ^ i - (Polynomial.C r * v) ^ i) := by ring
          rw [hterm]
          exact dvd_mul_of_dvd_right (hdiff_dvd i) _
        obtain ⟨Q_rem, hQ_rem⟩ := hdvd_diff
        have hsum_A : ∑ i ∈ Finset.range (A'.natDegree + 1),
            Polynomial.C (A'.coeff i) * (Polynomial.C r * v) ^ i * v ^ (A'.natDegree - i) =
            Polynomial.C (A'.eval r) * v ^ A'.natDegree := by
          rw [Polynomial.eval_eq_sum_range, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [mul_pow, ← Polynomial.C_pow, map_mul]
          calc Polynomial.C (A'.coeff i) * (Polynomial.C (r ^ i) * v ^ i) *
                v ^ (A'.natDegree - i)
              = Polynomial.C (A'.coeff i) * Polynomial.C (r ^ i) *
                  (v ^ i * v ^ (A'.natDegree - i)) := by ring
            _ = Polynomial.C (A'.coeff i) * Polynomial.C (r ^ i) * v ^ A'.natDegree := by
                rw [← pow_add, Nat.add_sub_of_le hle]
        refine ⟨Q_rem, ?_⟩
        linear_combination hQ_rem + hsum_A
      obtain ⟨Q_rem, hQ_rem⟩ := hhomA_cong
      rw [hQ_rem, add_mul, mul_assoc (Polynomial.C (A'.eval r)), ← pow_add,
        Nat.add_sub_of_le (le_max_left _ _)] at hdvd_rhs
      have hdvd_lead : (u - Polynomial.C r * v) ∣ Polynomial.C (A'.eval r) * v ^ m := by
        have h1 := dvd_sub hdvd_rhs
          (dvd_mul_of_dvd_left (dvd_mul_right _ Q_rem) (v ^ (m - A'.natDegree)))
        simpa using h1
      exact (IsUnit.map Polynomial.C (Ne.isUnit hAr_ne)).dvd_mul_left.mp hdvd_lead
    have hur_deg : (u - Polynomial.C r * v).natDegree = 0 := by
      by_contra hur_pos
      have hur_pos' : 0 < (u - Polynomial.C r * v).natDegree := Nat.pos_of_ne_zero hur_pos
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (u - Polynomial.C r * v)
        (Polynomial.natDegree_pos_iff_degree_pos.mp hur_pos').ne'
      have hsdvd : (Polynomial.X - Polynomial.C s) ∣ (u - Polynomial.C r * v) :=
        Polynomial.dvd_iff_isRoot.mpr hs
      have hsdvd_vm : (Polynomial.X - Polynomial.C s) ∣ v ^ m := dvd_trans hsdvd hur_dvd_v
      have hsdvd_v : (Polynomial.X - Polynomial.C s) ∣ v :=
        (Polynomial.irreducible_X_sub_C s).prime.dvd_of_dvd_pow hsdvd_vm
      have hsdvd_u : (Polynomial.X - Polynomial.C s) ∣ u := by
        have h1 := dvd_add hsdvd (dvd_mul_of_dvd_right hsdvd_v (Polynomial.C r))
        simpa using h1
      exact (Polynomial.irreducible_X_sub_C s).not_isUnit
        ((RatFunc.isCoprime_num_denom g).isUnit_of_dvd' hsdvd_u hsdvd_v)
    obtain ⟨γ, hγ⟩ := Polynomial.natDegree_eq_zero.mp hur_deg
    have hγ0 : γ ≠ 0 := by
      intro h0
      have huv_eq : u = Polynomial.C r * v := sub_eq_zero.mp (by rw [← hγ, h0, map_zero])
      have hg_eq : g = algebraMap K (RatFunc K) r := by
        rw [hg_uv, huv_eq, map_mul, mul_div_cancel_right₀ _
          (fun h ↦ hv0 (IsFractionRing.injective K[X] (RatFunc K) (h.trans (map_zero _).symm)))]
        rfl
      exact RatFunc.Luroth.generator_spec hE_ne ⟨r, hg_eq.symm⟩
    refine ⟨Polynomial.C γ⁻¹ * v, ?_⟩
    have hg_rel : (g - algebraMap K (RatFunc K) r)⁻¹ =
        algebraMap K[X] (RatFunc K) (Polynomial.C γ⁻¹ * v) := by
      have hvR : algebraMap K[X] (RatFunc K) v ≠ 0 :=
        fun h ↦ hv0 (IsFractionRing.injective K[X] (RatFunc K) (h.trans (map_zero _).symm))
      have hsub_eq : g - algebraMap K (RatFunc K) r =
          algebraMap K[X] (RatFunc K) (Polynomial.C γ) / algebraMap K[X] (RatFunc K) v := by
        rw [hg_uv, hγ]
        have hr_eq : algebraMap K (RatFunc K) r =
            algebraMap K[X] (RatFunc K) (Polynomial.C r) := rfl
        rw [hr_eq, div_sub' hvR, ← map_mul, ← map_sub, mul_comm v (Polynomial.C r)]
      rw [hsub_eq, inv_div, map_mul, ← Polynomial.algebraMap_eq]
      simp only [← IsScalarTower.algebraMap_apply K K[X] (RatFunc K), map_inv₀, div_eq_inv_mul]
    rw [hE_eq, ← hg_rel]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      have hg_mem : g ∈ IntermediateField.adjoin K
          ({(g - algebraMap K (RatFunc K) r)⁻¹} : Set (RatFunc K)) := by
        have h1 : g - algebraMap K (RatFunc K) r ∈ IntermediateField.adjoin K
            ({(g - algebraMap K (RatFunc K) r)⁻¹} : Set (RatFunc K)) := by
          have hinv := inv_mem (IntermediateField.subset_adjoin K
            ({(g - algebraMap K (RatFunc K) r)⁻¹} : Set (RatFunc K)) (Set.mem_singleton _))
          rwa [inv_inv] at hinv
        simpa using add_mem h1 (IntermediateField.algebraMap_mem _ r)
      exact hg_mem
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact inv_mem (sub_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
        (IntermediateField.algebraMap_mem _ r))

end Papers.arxiv_2311_04866
