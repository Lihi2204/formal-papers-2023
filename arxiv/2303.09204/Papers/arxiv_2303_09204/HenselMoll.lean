module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import Papers.arxiv_2303_09204.Computability
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Hensel's Lemma and Moll's Asymptotic Valuation Bounds

This file formalizes Section 3.1 (`subsec:asymval`) of Kenison, Nosan, Shirmohammadi, and
Worrell, *The Membership Problem for Hypergeometric Sequences with Quadratic Parameters*:

- **Theorem 3** (`hensel_lemma`): polynomial-factorization Hensel's lemma over `ℤ[X]` modulo `p^e`.
- **Discriminant separability** (`separable_map_zmod_of_not_dvd_discr`): if `p` does not divide
  `q.discr` and `q mod p ≠ 0`, then `q mod p` is separable (even if `p ∣ q.leadingCoeff`).
- **Proposition 4** (`prop_moll`, plus computable factor-certificate version
  `moll_valuation_bounds_of_separable_factors`): two-sided asymptotic bounds on `v_p(u_n)` for a
  monic recurrence `u_n = ∏_{k=1}^n f(k)` at any Hensel prime `p` of `f`, with explicit
  `Primrec` constants `mollEps f` and `mollThreshold f` independent of `p`.

## Main results

- `Papers.arxiv_2303_09204.hensel_lemma`
- `Papers.arxiv_2303_09204.separable_map_zmod_of_not_dvd_discr`
- `Papers.arxiv_2303_09204.polyListCoeffSum`
- `Papers.arxiv_2303_09204.mollEps`
- `Papers.arxiv_2303_09204.mollThreshold`
- `Papers.arxiv_2303_09204.moll_valuation_bounds_of_separable_factors`
- `Papers.arxiv_2303_09204.prop_moll`
-/

namespace Papers.arxiv_2303_09204

open Polynomial

public section

/-! ### Section 1: Hensel's Lemma (Theorem 3, `main.tex:329-337`) -/

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha]

private lemma map_zmod_eq_iff_C_dvd_sub (a b : ℤ[X]) (m : ℕ) :
    a.map (Int.castRingHom (ZMod m)) = b.map (Int.castRingHom (ZMod m)) ↔
      C (m : ℤ) ∣ (a - b) := by
  constructor
  · intro h
    have hcoeff : ∀ i : ℕ, (m : ℤ) ∣ (a - b).coeff i := by
      intro i
      have hi := congr_arg (fun p : (ZMod m)[X] ↦ p.coeff i) h
      simp only [coeff_map, Int.coe_castRingHom] at hi
      rw [coeff_sub]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub (b.coeff i) (a.coeff i) m).mp hi.symm
    refine ⟨∑ i ∈ (a - b).support, C ((a - b).coeff i / (m : ℤ)) * X ^ i, ?_⟩
    ext j
    rw [coeff_C_mul, coeff_finset_sum]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_support_iff]
    split_ifs with hj
    · exact (Int.mul_ediv_cancel' (hcoeff j)).symm
    · push Not at hj; rw [mul_zero]; exact hj
  · rintro ⟨q, hq⟩
    ext i
    simp only [coeff_map, Int.coe_castRingHom]
    have hi : (a - b).coeff i = (m : ℤ) * q.coeff i := by
      rw [hq, coeff_C_mul]
    rw [coeff_sub] at hi
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (b.coeff i) (a.coeff i) m).mpr ⟨q.coeff i, hi⟩).symm

private lemma exists_int_lift_of_zmod_poly (m : ℕ) [NeZero m] (P : (ZMod m)[X]) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom (ZMod m)) = P := by
  refine ⟨∑ i ∈ P.support, C ((P.coeff i).val : ℤ) * X ^ i, ?_⟩
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (Polynomial.as_sum_support_C_mul_X_pow P).symm

private lemma monic_add_C_mul_of_degree_lt {g s : ℤ[X]} (c : ℤ) (hg : g.Monic)
    (hs : s.degree < g.degree) :
    (g + C c * s).Monic ∧ (g + C c * s).natDegree = g.natDegree := by
  have hdeg : (C c * s).degree < g.degree := by
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_mul, degree_zero]
      exact lt_of_le_of_lt bot_le hs
    · rwa [degree_C_mul hc]
  refine ⟨?_, ?_⟩
  · rw [Monic, add_comm, leadingCoeff_add_of_degree_lt hdeg]; exact hg
  · exact natDegree_add_eq_left_of_degree_lt hdeg

/-- **Theorem 3 (Hensel's Lemma, `main.tex:329-337`)**: if `f, g, h ∈ ℤ[X]` with `g` monic,
`g` and `h` coprime modulo a prime `p`, and `f ≡ g * h (mod p)`, then for every `e > 0` there
exist `g₁, h₁ ∈ ℤ[X]` with `g₁` monic (and `g₁.natDegree = g.natDegree`), `g₁ ≡ g (mod p)`,
`h₁ ≡ h (mod p)`, and `f ≡ g₁ * h₁ (mod p^e)`. -/
theorem hensel_lemma {f g h : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hg_monic : g.Monic)
    (hcop : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    (hfac : f.map (Int.castRingHom (ZMod p)) = (g * h).map (Int.castRingHom (ZMod p)))
    {e : ℕ} (he : 0 < e) :
    ∃ g₁ h₁ : ℤ[X],
      g₁.Monic ∧
      g₁.natDegree = g.natDegree ∧
      g₁.map (Int.castRingHom (ZMod p)) = g.map (Int.castRingHom (ZMod p)) ∧
      h₁.map (Int.castRingHom (ZMod p)) = h.map (Int.castRingHom (ZMod p)) ∧
      f.map (Int.castRingHom (ZMod (p ^ e))) = (g₁ * h₁).map (Int.castRingHom (ZMod (p ^ e))) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hcop with ⟨a₀, b₀, hab₀⟩
  obtain ⟨a, ha⟩ := exists_int_lift_of_zmod_poly p a₀
  obtain ⟨b, hb⟩ := exists_int_lift_of_zmod_poly p b₀
  have hbez : C (p : ℤ) ∣ (a * g + b * h - 1) := by
    rw [← map_zmod_eq_iff_C_dvd_sub]
    simp only [Polynomial.map_add, Polynomial.map_mul, ha, hb, hab₀, Polynomial.map_one]
  suffices hstep : ∀ k : ℕ, ∃ g₁ h₁ : ℤ[X],
      g₁.Monic ∧
      g₁.natDegree = g.natDegree ∧
      C (p : ℤ) ∣ (g₁ - g) ∧
      C (p : ℤ) ∣ (h₁ - h) ∧
      C ((p ^ (k + 1) : ℕ) : ℤ) ∣ (f - g₁ * h₁) by
    obtain ⟨g₁, h₁, hm, hd, hdg, hdh, hdf⟩ := hstep (e - 1)
    rw [Nat.sub_add_cancel he] at hdf
    exact ⟨g₁, h₁, hm, hd,
      (map_zmod_eq_iff_C_dvd_sub g₁ g p).mpr hdg,
      (map_zmod_eq_iff_C_dvd_sub h₁ h p).mpr hdh,
      (map_zmod_eq_iff_C_dvd_sub f (g₁ * h₁) (p ^ e)).mpr hdf⟩
  intro k
  induction k with
  | zero =>
    refine ⟨g, h, hg_monic, rfl, by simp, by simp, ?_⟩
    simpa [pow_one] using (map_zmod_eq_iff_C_dvd_sub f (g * h) p).mp hfac
  | succ k ih =>
    rcases ih with ⟨gk, hk, hgk_m, hgk_d, hdgk, hdhk, hdfk⟩
    rcases hdfk with ⟨r, hr⟩
    set q := (b * r) /ₘ gk
    set s := (b * r) %ₘ gk
    set t := a * r + hk * q
    have hdiv : b * r = s + gk * q := (modByMonic_add_div (b * r) gk).symm
    have hs_deg : s.degree < gk.degree ∨ gk.natDegree = 0 := by
      by_cases h0 : gk.natDegree = 0
      · exact Or.inr h0
      · left; exact degree_modByMonic_lt (b * r) hgk_m
    have hs_zero_of_deg0 : gk.natDegree = 0 → s = 0 := by
      intro h0
      have hgk1 : gk = 1 := eq_one_of_monic_natDegree_zero hgk_m h0
      simp [s, hgk1]
    set pk : ℤ := ((p ^ (k + 1) : ℕ) : ℤ)
    set g1 := gk + C pk * s
    set h1 := hk + C pk * t
    have hg1_md : g1.Monic ∧ g1.natDegree = gk.natDegree := by
      rcases hs_deg with hlt | h0
      · exact monic_add_C_mul_of_degree_lt pk hgk_m hlt
      · simp only [g1, hs_zero_of_deg0 h0, mul_zero, add_zero]
        exact ⟨hgk_m, trivial⟩
    have hp_dvd_pk : C (p : ℤ) ∣ C pk := by
      refine ⟨C ((p ^ k : ℕ) : ℤ), ?_⟩
      simp only [pk, ← map_mul]
      congr 1; push_cast; rw [pow_succ']
    have hdg1 : C (p : ℤ) ∣ (g1 - g) := by
      have h1 : g1 - g = (gk - g) + C pk * s := by simp only [g1]; ring
      rw [h1]
      exact dvd_add hdgk (dvd_mul_of_dvd_left hp_dvd_pk s)
    have hdh1 : C (p : ℤ) ∣ (h1 - h) := by
      have h1' : h1 - h = (hk - h) + C pk * t := by simp only [h1]; ring
      rw [h1']
      exact dvd_add hdhk (dvd_mul_of_dvd_left hp_dvd_pk t)
    have hbez_k : C (p : ℤ) ∣ (a * gk + b * hk - 1) := by
      have hid : a * gk + b * hk - 1 = (a * g + b * h - 1) + a * (gk - g) + b * (hk - h) := by
        ring
      rw [hid]
      exact dvd_add (dvd_add hbez (dvd_mul_of_dvd_right hdgk a)) (dvd_mul_of_dvd_right hdhk b)
    have hlin : gk * t + hk * s = (a * gk + b * hk) * r := by
      have hbr : s = b * r - gk * q := by linear_combination -hdiv
      simp only [t, hbr]; ring
    have hr_sub : C (p : ℤ) ∣ (r - (gk * t + hk * s)) := by
      rw [hlin]
      have hid : r - (a * gk + b * hk) * r = -(a * gk + b * hk - 1) * r := by ring
      rw [hid]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr hbez_k) r
    have hpk2 : C ((p ^ (k + 2) : ℕ) : ℤ) ∣ (C pk * C pk) := by
      refine ⟨C ((p ^ k : ℕ) : ℤ), ?_⟩
      simp only [pk, ← map_mul]
      congr 1; push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
    have hpkp : C ((p ^ (k + 2) : ℕ) : ℤ) = C pk * C (p : ℤ) := by
      rw [← map_mul]
      congr 1
    have hdf1 : C ((p ^ (k + 2) : ℕ) : ℤ) ∣ (f - g1 * h1) := by
      have hid : f - g1 * h1 =
          C pk * (r - (gk * t + hk * s)) - (C pk * C pk) * (s * t) := by
        have hfg : f - gk * hk = C pk * r := hr
        simp only [g1, h1]; linear_combination hfg
      rw [hid]
      refine dvd_sub ?_ (dvd_mul_of_dvd_left hpk2 (s * t))
      rcases hr_sub with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [hpkp, hu]; ring
    exact ⟨g1, h1, hg1_md.1, hg1_md.2.trans hgk_d, hdg1, hdh1, hdf1⟩

/-! ### Section 2: Separability from Non-Divisibility of the Discriminant -/

private lemma sum_fin_ite_Icc {N a d : ℕ} (ha : a + d < N) {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) :
    (∑ i : Fin N, if a ≤ i.val ∧ i.val ≤ a + d then f i.val else 0) =
      ∑ k ∈ Finset.range (d + 1), f (a + k) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ i.val - a) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    ext; omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨⟨a + k, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Nat.add_sub_cancel_left]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    congr 1; omega

private lemma sylvesterDeriv_det_eq_zero_of_repeated_root {q : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hn : 2 ≤ q.natDegree) (hlc : (p : ℤ) ∣ q.leadingCoeff)
    {α : AlgebraicClosure (ZMod p)}
    (hroot : (q.map ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp
      (Int.castRingHom (ZMod p)))).eval α = 0)
    (hderiv : (q.map ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp
      (Int.castRingHom (ZMod p)))).derivative.eval α = 0) :
    (((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp
      (Int.castRingHom (ZMod p))).mapMatrix q.sylvesterDeriv).det = 0 := by
  set ψ : ℤ →+* AlgebraicClosure (ZMod p) :=
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp (Int.castRingHom (ZMod p))
  set n := q.natDegree
  set M : Matrix (Fin (n - 1 + n)) (Fin (n - 1 + n)) (AlgebraicClosure (ZMod p)) :=
    ψ.mapMatrix q.sylvesterDeriv
  have hlcK : ψ (q.coeff n) = 0 := by
    change algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((q.leadingCoeff : ℤ) : ZMod p) = 0
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hlc, map_zero]
  set v : Fin (n - 1 + n) → AlgebraicClosure (ZMod p) :=
    fun i ↦ if i.val < 2 * n - 2 then α ^ i.val else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congr_fun h0 ⟨0, by omega⟩
    have hlt : (0 : ℕ) < 2 * n - 2 := by omega
    simp only [v, hlt, ↓reduceIte, pow_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hvM : Matrix.vecMul v M = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have htop : ∀ i : Fin (n - 1 + n), i.val < 2 * n - 2 →
        M i j = ψ ((q.derivative.sylvester q (n - 1) n) i j) := by
      intro i hi
      simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterDeriv, n]
      rw [dite_eq_right (by omega)]
      have hne_row : i ≠ ⟨2 * q.natDegree - 2, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp only; omega)
      rw [Matrix.updateRow_ne hne_row]
    have hsum_eq : ∑ i : Fin (n - 1 + n), v i * M i j =
        ∑ i : Fin (n - 1 + n),
          (if i.val < 2 * n - 2 then α ^ i.val * ψ ((q.derivative.sylvester q (n - 1) n) i j)
           else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < 2 * n - 2
      · simp only [v, hi, ↓reduceIte, htop i hi]
      · simp only [v, hi, ↓reduceIte, zero_mul]
    rw [hsum_eq]
    by_cases hj : j.val < n - 1
    · have hterm : ∀ i : Fin (n - 1 + n),
          (if i.val < 2 * n - 2 then α ^ i.val * ψ ((q.derivative.sylvester q (n - 1) n) i j)
           else 0) =
          if j.val ≤ i.val ∧ i.val ≤ j.val + n then
            α ^ i.val * ψ (q.coeff (i.val - j.val))
          else 0 := by
        intro i
        by_cases hi : i.val < 2 * n - 2
        · simp only [hi, ↓reduceIte, sylvester, Matrix.of_apply]
          have hj' : j = Fin.castAdd n ⟨j.val, hj⟩ := by ext; simp
          conv_lhs => rw [hj', Fin.addCases_left]
          simp only [Set.mem_Icc]
          split_ifs with h1
          · rfl
          · rw [map_zero, mul_zero]
        · have hi_eq : i.val = 2 * n - 2 := by omega
          simp only [hi, ↓reduceIte]
          split_ifs with h1
          · have hsub : i.val - j.val = n := by omega
            rw [hsub, hlcK, mul_zero]
          · rfl
      simp_rw [hterm]
      rw [sum_fin_ite_Icc (by omega) (fun i ↦ α ^ i * ψ (q.coeff (i - j.val)))]
      have h1 : ∑ k ∈ Finset.range (n + 1), α ^ (j.val + k) * ψ (q.coeff (j.val + k - j.val)) =
          α ^ j.val * (q.map ψ).eval α := by
        rw [eval_eq_sum_range' (n := n + 1)
          (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self n)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel_left, coeff_map, pow_add]; ring
      rw [h1, hroot, mul_zero]
    · set j₁ : ℕ := j.val - (n - 1)
      have hj₁_lt : j₁ < n := by omega
      have hterm : ∀ i : Fin (n - 1 + n),
          (if i.val < 2 * n - 2 then α ^ i.val * ψ ((q.derivative.sylvester q (n - 1) n) i j)
           else 0) =
          if j₁ ≤ i.val ∧ i.val ≤ j₁ + (n - 1) then
            α ^ i.val * ψ (q.derivative.coeff (i.val - j₁))
          else 0 := by
        intro i
        by_cases hi : i.val < 2 * n - 2
        · simp only [hi, ↓reduceIte, sylvester, Matrix.of_apply]
          have hj' : j = Fin.natAdd (n - 1) ⟨j₁, hj₁_lt⟩ := by ext; simp [j₁]; omega
          conv_lhs => rw [hj', Fin.addCases_right]
          simp only [Set.mem_Icc]
          split_ifs with h1
          · rfl
          · rw [map_zero, mul_zero]
        · have hi_eq : i.val = 2 * n - 2 := by omega
          simp only [hi, ↓reduceIte]
          split_ifs with h1
          · have hsub : i.val - j₁ = n - 1 := by omega
            rw [hsub, coeff_derivative, show n - 1 + 1 = n by omega, map_mul, hlcK, zero_mul,
              mul_zero]
          · rfl
      simp_rw [hterm]
      rw [sum_fin_ite_Icc (by omega) (fun i ↦ α ^ i * ψ (q.derivative.coeff (i - j₁)))]
      have h1 : ∑ k ∈ Finset.range (n - 1 + 1),
            α ^ (j₁ + k) * ψ (q.derivative.coeff (j₁ + k - j₁)) =
          α ^ j₁ * (q.map ψ).derivative.eval α := by
        have hdeg : (q.map ψ).derivative.natDegree < n - 1 + 1 := by
          have h1' : (q.map ψ).natDegree ≤ n := natDegree_map_le
          by_cases h0 : (q.map ψ).natDegree = 0
          · have hder0 : (q.map ψ).derivative = 0 := by
              rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
            rw [hder0, natDegree_zero]; omega
          · have h2' : (q.map ψ).derivative.natDegree ≤ (q.map ψ).natDegree - 1 :=
              natDegree_derivative_le _
            omega
        rw [eval_eq_sum_range' (n := n - 1 + 1) hdeg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel_left, derivative_map, coeff_map, pow_add]; ring
      rw [h1, hderiv, mul_zero]
  by_contra hdet
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hv0 : v = 0 := by
    calc v = Matrix.vecMul v 1 := (Matrix.vecMul_one v).symm
      _ = Matrix.vecMul v (M * M⁻¹) := by rw [hinv]
      _ = Matrix.vecMul (Matrix.vecMul v M) M⁻¹ := (Matrix.vecMul_vecMul v M M⁻¹).symm
      _ = 0 := by rw [hvM, Matrix.zero_vecMul]
  exact hv_ne hv0

/-- If `p` is a prime not dividing the discriminant `q.discr` of `q ∈ ℤ[X]` and `q mod p ≠ 0`,
then `q mod p` is separable over `ZMod p` (even when `p ∣ q.leadingCoeff`). -/
theorem separable_map_zmod_of_not_dvd_discr {q : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hnz : q.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdiscr : ¬ (p : ℤ) ∣ q.discr) :
    (q.map (Int.castRingHom (ZMod p))).Separable := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hlc : ¬ (p : ℤ) ∣ q.leadingCoeff
  · exact (Polynomial.separable_map_zmod_iff_not_dvd_discr q p hlc).mpr hdiscr
  push Not at hlc
  by_cases hdeg : q.natDegree < 2
  · have hdeg' : (q.map (Int.castRingHom (ZMod p))).natDegree ≤ 1 :=
      le_trans natDegree_map_le (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg' with h0 | h1
    · rw [eq_C_of_natDegree_eq_zero h0] at hnz ⊢
      have hc : (q.map (Int.castRingHom (ZMod p))).coeff 0 ≠ 0 := fun hc0 ↦
        hnz (by simp [hc0])
      rw [separable_def, derivative_C]
      rcases isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc) with ⟨u, hu⟩
      exact ⟨↑u⁻¹, 0, by rw [← hu]; simp⟩
    · have hlin : q.map (Int.castRingHom (ZMod p)) =
          C ((q.map (Int.castRingHom (ZMod p))).coeff 1) * X +
            C ((q.map (Int.castRingHom (ZMod p))).coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (by omega)
      have hc1 : (q.map (Int.castRingHom (ZMod p))).coeff 1 ≠ 0 := by
        intro hc0
        have hlc' := leadingCoeff_ne_zero.mpr hnz
        rw [leadingCoeff, h1] at hlc'
        exact hlc' hc0
      rw [hlin, separable_def]
      have hder : (C ((q.map (Int.castRingHom (ZMod p))).coeff 1) * X +
          C ((q.map (Int.castRingHom (ZMod p))).coeff 0)).derivative =
          C ((q.map (Int.castRingHom (ZMod p))).coeff 1) := by
        simp [derivative_add, derivative_mul]
      rw [hder]
      rcases isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc1) with ⟨u, hu⟩
      exact ⟨0, ↑u⁻¹, by rw [← hu]; simp⟩
  push Not at hdeg
  classical
  set K := AlgebraicClosure (ZMod p)
  set ψ : ℤ →+* K := (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p))
  have hmap : q.map ψ = (q.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) K) := by
    rw [Polynomial.map_map]
  have hnzK : q.map ψ ≠ 0 := by
    rw [hmap]
    exact Polynomial.map_ne_zero hnz
  by_contra hnotsep
  have hnotsepK : ¬ (q.map ψ).Separable := by
    rw [hmap, Polynomial.separable_map]
    exact hnotsep
  have hnotnodup : ¬ (q.map ψ).roots.Nodup := by
    rwa [Polynomial.nodup_roots_iff_of_splits hnzK (IsAlgClosed.splits (q.map ψ))]
  obtain ⟨α, hα⟩ : ∃ α : K, 2 ≤ (q.map ψ).roots.count α := by
    rw [Multiset.nodup_iff_count_le_one] at hnotnodup
    push Not at hnotnodup
    rcases hnotnodup with ⟨α, hα⟩
    exact ⟨α, hα⟩
  have hdvd2 : (X - C α) ^ 2 ∣ q.map ψ := by
    rw [← Polynomial.le_rootMultiplicity_iff hnzK]
    rwa [Polynomial.count_roots] at hα
  rcases hdvd2 with ⟨h, hh⟩
  have hroot : (q.map ψ).eval α = 0 := by rw [hh]; simp
  have hderiv : (q.map ψ).derivative.eval α = 0 := by
    rw [hh, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp
  have hdet0 : (ψ.mapMatrix q.sylvesterDeriv).det = 0 :=
    sylvesterDeriv_det_eq_zero_of_repeated_root hdeg hlc hroot hderiv
  have hdiscrK : ψ q.discr = 0 := by
    rw [discr, map_mul, RingHom.map_det, hdet0, zero_mul]
  have hdiscrZ : (q.discr : ZMod p) = 0 := by
    apply (algebraMap (ZMod p) K).injective
    simpa [ψ] using hdiscrK
  exact hdiscr ((ZMod.intCast_zmod_eq_zero_iff_dvd q.discr p).mp hdiscrZ)

/-! ### Section 3: Computable Constants and Moll's Valuation Bounds (Proposition 4) -/

/-- Sum of absolute values of all coefficients of a polynomial list. -/
def polyListCoeffSum (l : List ℤ) : ℕ :=
  l.foldl (fun acc c ↦ acc + c.natAbs) 0

theorem primrec_polyListCoeffSum : Primrec polyListCoeffSum := by
  have hstep : Primrec₂ (fun (acc : ℕ) (c : ℤ) ↦ acc + c.natAbs) :=
    Primrec.to₂ (Primrec.nat_add.comp Primrec.fst (primrec_int_natAbs.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0)
    (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma polyListCoeffSum_foldl (l : List ℤ) (init : ℕ) :
    l.foldl (fun acc c ↦ acc + c.natAbs) init = init + (l.map Int.natAbs).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma listToPoly_natDegree_le_length (l : List ℤ) :
    (listToPoly l).natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [listToPoly_cons, List.length_cons]
    refine le_trans (natDegree_add_le _ _) ?_
    simp only [natDegree_C, zero_le, max_eq_right]
    refine le_trans (natDegree_mul_le) ?_
    rw [natDegree_X]; omega

private lemma listToPoly_coeff_natAbs_sum_le (l : List ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((listToPoly l).coeff i).natAbs ≤ (l.map Int.natAbs).sum := by
  induction l generalizing N with
  | nil => simp
  | cons a t ih =>
    cases N with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', List.map_cons, List.sum_cons]
      have h0 : (listToPoly (a :: t)).coeff 0 = a := by simp
      have hs : ∀ i : ℕ, (listToPoly (a :: t)).coeff (i + 1) = (listToPoly t).coeff i := by
        intro i; simp only [listToPoly_cons, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
      rw [h0]
      simp_rw [hs]
      have hih := ih m
      omega

private lemma coeff_natAbs_sum_le_polyListCoeffSum (f : ℤ[X]) :
    ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs ≤
      polyListCoeffSum (polyToList f) := by
  have hsum : polyListCoeffSum (polyToList f) = ((polyToList f).map Int.natAbs).sum := by
    simp [polyListCoeffSum, polyListCoeffSum_foldl]
  rw [hsum]
  simpa [listToPoly_polyToList] using
    listToPoly_coeff_natAbs_sum_le (polyToList f) (f.natDegree + 1)

/-- Explicit computable constant `ε` (depending only on `f`) for Proposition 4 (`prop:moll`),
computed from a polynomial's coefficient list. -/
def mollEpsList (l : List ℤ) : ℕ :=
  3 * (l.length + 1)

theorem primrec_mollEpsList : Primrec mollEpsList :=
  Primrec.nat_mul.comp (Primrec.const 3) (Primrec.succ.comp Primrec.list_length)

/-- Explicit computable threshold `n₀` (depending only on `f`) for Proposition 4 (`prop:moll`),
computed from a polynomial's coefficient list. -/
def mollThresholdList (l : List ℤ) : ℕ :=
  max 2 (polyListCoeffSum l)

theorem primrec_mollThresholdList : Primrec mollThresholdList :=
  Primrec.nat_max.comp (Primrec.const 2) primrec_polyListCoeffSum

/-- Explicit constant `ε > 0` (independent of `p`) for Proposition 4 (`prop:moll`). -/
noncomputable abbrev mollEps (f : ℤ[X]) : ℕ :=
  mollEpsList (polyToList f)

/-- Explicit threshold `n₀ > 0` (independent of `p`) for Proposition 4 (`prop:moll`). -/
noncomputable abbrev mollThreshold (f : ℤ[X]) : ℕ :=
  mollThresholdList (polyToList f)

theorem mollEps_pos (f : ℤ[X]) : 0 < mollEps f := by
  simp [mollEps, mollEpsList]

theorem mollThreshold_pos (f : ℤ[X]) : 0 < mollThreshold f := by
  simp [mollThreshold, mollThresholdList]

private lemma eval_natAbs_lt_pow_of_gt_mollThreshold {f : ℤ[X]} {n k : ℕ}
    (hn : mollThreshold f < n) (hkn : k ≤ n) :
    (f.eval (k : ℤ)).natAbs < n ^ (f.natDegree + 1) := by
  have hsum_le : ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs ≤
      polyListCoeffSum (polyToList f) := coeff_natAbs_sum_le_polyListCoeffSum f
  have hn_gt_sum : polyListCoeffSum (polyToList f) < n := by
    have h1 : polyListCoeffSum (polyToList f) ≤ mollThreshold f := le_max_right _ _
    omega
  have hn_ge3 : 3 ≤ n := by
    have h1 : 2 ≤ mollThreshold f := le_max_left _ _
    omega
  have hev : (f.eval (k : ℤ)).natAbs ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) * n ^ f.natDegree := by
    rw [eval_eq_sum_range]
    calc (∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (k : ℤ) ^ i).natAbs
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * (k : ℤ) ^ i).natAbs := by
          clear hn hkn hsum_le hn_gt_sum hn_ge3
          induction Finset.range (f.natDegree + 1) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs * k ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs * n ^ f.natDegree := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine Nat.mul_le_mul_left _ ?_
          exact le_trans (Nat.pow_le_pow_left hkn i) (Nat.pow_le_pow_right (by omega) hi')
      _ = (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) * n ^ f.natDegree := by
          rw [Finset.sum_mul]
  have hlt : (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) * n ^ f.natDegree <
      n * n ^ f.natDegree :=
    Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hsum_le hn_gt_sum) (Nat.pow_pos (by omega))
  rw [pow_succ']
  exact lt_of_le_of_lt hev hlt

private lemma log_div_antitone_on_Ici_three {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici (Real.exp 1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 1))
    · refine ContinuousOn.div
        (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) ht))
        continuous_id.continuousOn ?_
      intro t ht; exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) ht)
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (interior_subset ht)
      exact ((Real.differentiableAt_log htpos.ne').div differentiableAt_id
        htpos.ne').differentiableWithinAt
    · intro t ht
      have htge : Real.exp 1 ≤ t := interior_subset ht
      have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) htge
      have hhd : HasDerivAt (fun u : ℝ ↦ Real.log u / u)
          ((t⁻¹ * t - Real.log t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_log htpos.ne').div (hasDerivAt_id t) htpos.ne'
      rw [hhd.deriv, inv_mul_cancel₀ htpos.ne', mul_one]
      have hlog : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) htge
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
  exact hanti (le_trans he.le hx) (le_trans he.le (le_trans hx hxy)) hxy

private lemma card_ap_bounds (n M : ℕ) (hM : 0 < M) (β : ℤ) :
    (n : ℝ) / (M : ℝ) - 1 ≤
      ((Finset.Icc 1 n).filter (fun k : ℕ ↦ (M : ℤ) ∣ ((k : ℤ) - β))).card ∧
    (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (M : ℤ) ∣ ((k : ℤ) - β))).card : ℝ) ≤
      (n : ℝ) / (M : ℝ) + 1 := by
  set r : ℕ := (β % (M : ℤ)).toNat
  have hM_int : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
  have hr_lt : r < M := by
    have h1 := Int.emod_lt_of_pos β hM_int
    have h0 := Int.emod_nonneg β hM_int.ne'
    omega
  have hr_cast : (r : ℤ) = β % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg β hM_int.ne')
  have hdvd_iff : ∀ k : ℕ, (M : ℤ) ∣ ((k : ℤ) - β) ↔ k % M = r := by
    intro k
    constructor
    · intro h
      have heq : (k : ℤ) % (M : ℤ) = β % (M : ℤ) := by
        rcases h with ⟨q, hq⟩
        have hk : (k : ℤ) = β + (M : ℤ) * q := by linarith
        rw [hk, Int.add_mul_emod_self_left]
      rw [← Int.natCast_emod, ← hr_cast] at heq
      exact Int.ofNat.inj heq
    · intro h
      have heq : (k : ℤ) % (M : ℤ) = β % (M : ℤ) := by
        rw [← Int.natCast_emod, h, hr_cast]
      have hsub : ((k : ℤ) - β) % (M : ℤ) = 0 := by
        rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
      exact Int.dvd_of_emod_eq_zero hsub
  set S := (Finset.Icc 1 n).filter (fun k : ℕ ↦ (M : ℤ) ∣ ((k : ℤ) - β))
  have hS_eq : S = (Finset.Icc 1 n).filter (fun k : ℕ ↦ k % M = r) := by
    ext k; simp [S, hdvd_iff]
  set r' : ℕ := if r = 0 then M else r
  have hr'_pos : 1 ≤ r' := by simp only [r']; split_ifs <;> omega
  have hr'_le : r' ≤ M := by simp only [r']; split_ifs <;> omega
  have hr'_mod : r' % M = r := by
    simp only [r']; split_ifs with h0
    · simp [h0]
    · exact Nat.mod_eq_of_lt hr_lt
  have hS_lower : n / M ≤ S.card := by
    let f : ℕ → ℕ := fun q ↦ q * M + r'
    have hf_inj : Set.InjOn f (Finset.range (n / M)) := by
      intro q₁ _ q₂ _ heq
      dsimp only [f] at heq
      exact Nat.eq_of_mul_eq_mul_right hM (by omega)
    have hf_mem : Finset.image f (Finset.range (n / M)) ⊆ S := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨q, hq, rfl⟩
      have hq_lt : q < n / M := Finset.mem_range.mp hq
      rw [hS_eq, Finset.mem_filter, Finset.mem_Icc]
      have hle : q * M + r' ≤ n := by
        have h1 : (q + 1) * M ≤ (n / M) * M := Nat.mul_le_mul_right M hq_lt
        have h2 : (n / M) * M ≤ n := by
          have := Nat.div_add_mod n M; rw [mul_comm] at this; omega
        nlinarith
      refine ⟨⟨le_trans hr'_pos (Nat.le_add_left r' (q * M)), hle⟩, ?_⟩
      simp [f, Nat.add_mod, hr'_mod, Nat.mod_eq_of_lt hr_lt]
    calc n / M = (Finset.range (n / M)).card := (Finset.card_range _).symm
      _ = (Finset.image f (Finset.range (n / M))).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ S.card := Finset.card_le_card hf_mem
  have hS_upper : S.card ≤ n / M + 1 := by
    have hsub : S ⊆ Finset.image (fun q : ℕ ↦ q * M + r') (Finset.range (n / M + 1)) := by
      intro k hk
      rw [hS_eq, Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk with ⟨⟨hk1, hkn⟩, hmod⟩
      rw [Finset.mem_image]
      by_cases hr0 : r = 0
      · have hkM : M ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hkM with ⟨t, rfl⟩
        have ht1 : 1 ≤ t := by nlinarith
        refine ⟨t - 1, Finset.mem_range.mpr ?_, ?_⟩
        · have ht_le : t ≤ n / M := by
            rw [Nat.le_div_iff_mul_le hM]; linarith
          omega
        · simp only [r', hr0, ↓reduceIte]
          cases t with
          | zero => omega
          | succ t' => simp; ring
      · refine ⟨k / M, Finset.mem_range.mpr ?_, ?_⟩
        · have hdiv_le : k / M ≤ n / M := Nat.div_le_div_right hkn
          omega
        · simp only [r', hr0, ↓reduceIte]
          have := Nat.div_add_mod k M
          rw [hmod] at this
          linarith
    calc S.card ≤ (Finset.image (fun q : ℕ ↦ q * M + r') (Finset.range (n / M + 1))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (n / M + 1)).card := Finset.card_image_le
      _ = n / M + 1 := Finset.card_range _
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiv_le : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    exact_mod_cast Nat.div_mul_le_self n M
  have hdiv_gt : (n : ℝ) / (M : ℝ) - 1 < ((n / M : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpos]
    have hlt : n < (n / M + 1) * M := by
      have := Nat.div_add_mod n M
      have := Nat.mod_lt n hM
      nlinarith
    exact_mod_cast hlt
  have hlo : ((n / M : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_lower
  have hhi : (S.card : ℝ) ≤ ((n / M : ℕ) : ℝ) + 1 := by exact_mod_cast hS_upper
  exact ⟨by linarith, by linarith⟩

private lemma padicValInt_eq_sum_ap_of_separable {q : ℤ[X]} {p e : ℕ} [Fact p.Prime]
    (hsep : (q.map (Int.castRingHom (ZMod p))).Separable) (he : 0 < e) :
    ∃ β : ZMod p → ℤ,
      ∀ k : ℤ, q.eval k ≠ 0 → (q.eval k).natAbs < p ^ e →
        padicValInt p (q.eval k) =
          ∑ j ∈ Finset.Icc 1 e,
            ∑ r ∈ (q.map (Int.castRingHom (ZMod p))).roots.toFinset,
              if (p : ℤ) ^ j ∣ (k - β r) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  set φ := Int.castRingHom (ZMod p)
  set qbar := q.map φ
  have hlift : ∀ r : ZMod p,
      ∃ b : ℤ, r ∈ qbar.roots →
        (b : ZMod p) = r ∧
        ∃ h₁ : ℤ[X],
          ¬ (p : ℤ) ∣ h₁.eval b ∧
          C ((p ^ e : ℕ) : ℤ) ∣ (q - (X - C b) * h₁) := by
    intro r
    by_cases hr : r ∈ qbar.roots
    · have hroot : qbar.IsRoot r := (mem_roots hsep.ne_zero).mp hr
      rcases dvd_iff_isRoot.mpr hroot with ⟨hbar, hqbar⟩
      have hcop : IsCoprime (X - C r) hbar := by
        have hsep' : ((X - C r) * hbar).Separable := by rwa [← hqbar]
        exact hsep'.isCoprime
      obtain ⟨h0, hh0⟩ := exists_int_lift_of_zmod_poly p hbar
      set g0 : ℤ[X] := X - C (r.val : ℤ)
      have hg0_m : g0.Monic := monic_X_sub_C _
      have hg0_map : g0.map φ = X - C r := by
        simp only [g0, φ, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hfac : q.map φ = (g0 * h0).map φ := by
        rw [Polynomial.map_mul, hg0_map, hh0]
        exact hqbar
      obtain ⟨g₁, h₁, hg₁_m, hg₁_d, hg₁_p, hh₁_p, hpe⟩ :=
        hensel_lemma hp hg0_m (by rwa [hg0_map, hh0]) hfac he
      have hg₁_d1 : g₁.natDegree = 1 := by
        rw [hg₁_d]; exact natDegree_X_sub_C _
      set b : ℤ := -g₁.coeff 0
      have hg₁_eq : g₁ = X - C b := by
        have h1 := eq_X_add_C_of_natDegree_le_one (le_of_eq hg₁_d1)
        have hlc1 : g₁.coeff 1 = 1 := by
          have := hg₁_m.leadingCoeff
          rwa [leadingCoeff, hg₁_d1] at this
        rw [hlc1, map_one, one_mul] at h1
        rw [h1]
        simp only [b, map_neg, sub_neg_eq_add]
      have hb_mod : (b : ZMod p) = r := by
        have hcoeff := congr_arg (fun P : (ZMod p)[X] ↦ P.coeff 0) hg₁_p
        rw [hg₁_eq, hg0_map] at hcoeff
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, coeff_sub,
          coeff_X_zero, coeff_C_zero, zero_sub, Int.coe_castRingHom] at hcoeff
        exact neg_inj.mp hcoeff
      have hh₁_ndvd : ¬ (p : ℤ) ∣ h₁.eval b := by
        intro hdvd
        have hev0 : hbar.eval r = 0 := by
          have h1 : (h₁.map φ).eval (b : ZMod p) = ((h₁.eval b : ℤ) : ZMod p) := by
            simp [eval_map, eval₂_at_intCast, φ]
          rw [hh₁_p, hh0, hb_mod] at h1
          rw [h1]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
        have hdvd_r : (X - C r) ∣ hbar := dvd_iff_isRoot.mpr hev0
        rcases hcop with ⟨u, v, huv⟩
        have hunit : IsUnit (X - C r) := by
          rcases hdvd_r with ⟨w, rfl⟩
          exact isUnit_iff_exists_inv.mpr ⟨u + v * w, by linear_combination huv⟩
        have hdeg0 := natDegree_eq_zero_of_isUnit hunit
        rw [natDegree_X_sub_C] at hdeg0
        exact Nat.one_ne_zero hdeg0
      have hdvd_pe : C ((p ^ e : ℕ) : ℤ) ∣ (q - (X - C b) * h₁) := by
        rw [← hg₁_eq]
        exact (map_zmod_eq_iff_C_dvd_sub q (g₁ * h₁) (p ^ e)).mp hpe
      exact ⟨b, fun _ ↦ ⟨hb_mod, h₁, hh₁_ndvd, hdvd_pe⟩⟩
    · exact ⟨0, fun h ↦ absurd h hr⟩
  choose β hβ using hlift
  refine ⟨β, fun k hqk_ne hqk_lt ↦ ?_⟩
  by_cases hk_root : (k : ZMod p) ∈ qbar.roots
  · rcases hβ (k : ZMod p) hk_root with ⟨hb_mod, h₁, hh₁_ndvd, hdvd_pe⟩
    have hh₁k_ndvd : ¬ (p : ℤ) ∣ h₁.eval k := by
      intro hdvd
      apply hh₁_ndvd
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 : ((h₁.eval k : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      have h2 : ((h₁.eval (β (k : ZMod p)) : ℤ) : ZMod p) = ((h₁.eval k : ℤ) : ZMod p) := by
        have h_eval : ∀ z : ℤ, ((h₁.eval z : ℤ) : ZMod p) = (h₁.map φ).eval (z : ZMod p) := by
          intro z; simp [eval_map, φ]
        rw [h_eval, h_eval, hb_mod]
      rw [h2, h1]
    have hv_lt : padicValInt p (q.eval k) < e := by
      by_contra hge
      push Not at hge
      have hd1 : (p : ℤ) ^ e ∣ (p : ℤ) ^ padicValInt p (q.eval k) := pow_dvd_pow (p : ℤ) hge
      have hd2 : (p : ℤ) ^ padicValInt p (q.eval k) ∣ q.eval k := padicValInt_dvd _
      have hd3 : (p : ℤ) ^ e ∣ q.eval k := dvd_trans hd1 hd2
      have hd_nat : p ^ e ∣ (q.eval k).natAbs := by
        have hcast : ((p ^ e : ℕ) : ℤ) ∣ q.eval k := by simpa using hd3
        exact Int.natCast_dvd.mp hcast
      have hle : p ^ e ≤ (q.eval k).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hqk_ne) hd_nat
      omega
    have hdvd_j : ∀ j : ℕ, j ∈ Finset.Icc 1 e →
        ((p : ℤ) ^ j ∣ (k - β (k : ZMod p)) ↔ j ≤ padicValInt p (q.eval k)) := by
      intro j hj
      have hj_le : j ≤ e := (Finset.mem_Icc.mp hj).2
      have hcong : (p : ℤ) ^ j ∣ (q.eval k - (k - β (k : ZMod p)) * h₁.eval k) := by
        rcases hdvd_pe with ⟨u, hu⟩
        have hev := congr_arg (fun P : ℤ[X] ↦ P.eval k) hu
        simp only [eval_sub, eval_mul, eval_X, eval_C] at hev
        have hpe_dvd : (p : ℤ) ^ j ∣ ((p ^ e : ℕ) : ℤ) := by
          simpa using pow_dvd_pow (p : ℤ) hj_le
        exact dvd_trans hpe_dvd ⟨u.eval k, hev⟩
      have hcop_j : IsCoprime ((p : ℤ) ^ j) (h₁.eval k) := by
        have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact (hpz.coprime_iff_not_dvd.mpr hh₁k_ndvd).pow_left
      rw [← (padicValInt_dvd_iff j (q.eval k)).trans (or_iff_right hqk_ne)]
      constructor
      · intro hd
        have hd_mul : (p : ℤ) ^ j ∣ (k - β (k : ZMod p)) * h₁.eval k := dvd_mul_of_dvd_left hd _
        have hsum : q.eval k =
            (q.eval k - (k - β (k : ZMod p)) * h₁.eval k) + (k - β (k : ZMod p)) * h₁.eval k := by
          ring
        rw [hsum]
        exact dvd_add hcong hd_mul
      · intro hd
        have hd_mul : (p : ℤ) ^ j ∣ (k - β (k : ZMod p)) * h₁.eval k := by
          have hsub : (k - β (k : ZMod p)) * h₁.eval k =
              q.eval k - (q.eval k - (k - β (k : ZMod p)) * h₁.eval k) := by ring
          rw [hsub]
          exact dvd_sub hd hcong
        exact hcop_j.dvd_of_dvd_mul_right hd_mul
    have hinner : ∀ j ∈ Finset.Icc 1 e,
        (∑ r ∈ qbar.roots.toFinset, if (p : ℤ) ^ j ∣ (k - β r) then 1 else 0) =
          if j ≤ padicValInt p (q.eval k) then 1 else 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [Finset.sum_eq_single (k : ZMod p)]
      · simp only [hdvd_j j hj]
      · intro r hr hne
        rw [ite_eq_right_iff]
        intro hd
        exfalso
        have hp_dvd : (p : ℤ) ∣ (k - β r) := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hd
        have hmod : (k : ZMod p) = (β r : ZMod p) :=
          ((ZMod.intCast_eq_intCast_iff_dvd_sub (β r) k p).mpr hp_dvd).symm
        have hr_mem : r ∈ qbar.roots := Multiset.mem_toFinset.mp hr
        have hbr := (hβ r hr_mem).1
        rw [hbr] at hmod
        exact hne hmod.symm
      · intro hnot
        exact absurd (Multiset.mem_toFinset.mpr hk_root) hnot
    rw [Finset.sum_congr rfl hinner]
    have hcard : (∑ j ∈ Finset.Icc 1 e, if j ≤ padicValInt p (q.eval k) then (1 : ℕ) else 0) =
        ((Finset.Icc 1 e).filter (fun j ↦ j ≤ padicValInt p (q.eval k))).card := by
      simp [Finset.sum_boole]
    rw [hcard]
    have hfilt : (Finset.Icc 1 e).filter (fun j ↦ j ≤ padicValInt p (q.eval k)) =
        Finset.Icc 1 (padicValInt p (q.eval k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  · have hndvd : ¬ (p : ℤ) ∣ q.eval k := by
      intro hd
      apply hk_root
      rw [mem_roots hsep.ne_zero, IsRoot.def]
      have h1 : qbar.eval (k : ZMod p) = ((q.eval k : ℤ) : ZMod p) := by
        simp [qbar, eval_map, φ]
      rw [h1]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    rw [padicValInt.eq_zero_of_not_dvd hndvd]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun r hr ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [ite_eq_right_iff]
    intro hd
    exfalso
    have hp_dvd : (p : ℤ) ∣ (k - β r) := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hd
    have hmod : (k : ZMod p) = (β r : ZMod p) :=
      ((ZMod.intCast_eq_intCast_iff_dvd_sub (β r) k p).mpr hp_dvd).symm
    have hr_mem : r ∈ qbar.roots := Multiset.mem_toFinset.mp hr
    rw [(hβ r hr_mem).1] at hmod
    rw [hmod] at hk_root
    exact hk_root hr_mem

private lemma geom_sum_inv_pow (p : ℕ) (hp : p.Prime) (e : ℕ) :
    ∑ j ∈ Finset.Icc 1 e, (1 : ℝ) / ((p : ℝ) ^ j) =
      (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos e), ih]
    field_simp [hp1_ne, hp_ne]
    ring

private lemma moll_bounds_single_separable {q : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hsep : (q.map (Int.castRingHom (ZMod p))).Separable)
    {n e : ℕ} (he : 0 < e)
    (hq_ne : ∀ k ∈ Finset.Icc 1 n, q.eval (k : ℤ) ≠ 0)
    (hq_lt : ∀ k ∈ Finset.Icc 1 n, (q.eval (k : ℤ)).natAbs < p ^ e) :
    (numRootsMod q p : ℝ) *
        ((n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) - (e : ℝ)) ≤
      (padicValInt p (monicSeq q n) : ℝ) ∧
    (padicValInt p (monicSeq q n) : ℝ) ≤
      (numRootsMod q p : ℝ) *
        ((n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) + (e : ℝ)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨β, hβ⟩ := padicValInt_eq_sum_ap_of_separable hsep he
  set qbar := q.map (Int.castRingHom (ZMod p))
  have hm : numRootsMod q p = qbar.roots.toFinset.card := by
    rw [numRootsMod_of_prime, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
  have hval_sum : padicValInt p (monicSeq q n) =
      ∑ k ∈ Finset.Icc 1 n, padicValInt p (q.eval (k : ℤ)) := by
    clear hsep hβ hq_lt hm
    induction n with
    | zero => simp
    | succ n ih =>
      rw [monicSeq_succ, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      have hkn : q.eval ((n + 1 : ℕ) : ℤ) ≠ 0 :=
        hq_ne (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hmn : monicSeq q n ≠ 0 := by
        rw [monicSeq_eq_prod]
        exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
          hq_ne k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ n)⟩)
      rw [padicValInt.mul hkn hmn, ih (fun k hk ↦
        hq_ne k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ n)⟩)), add_comm]
  have hdouble : padicValInt p (monicSeq q n) =
      ∑ j ∈ Finset.Icc 1 e, ∑ r ∈ qbar.roots.toFinset,
        ((Finset.Icc 1 n).filter (fun k : ℕ ↦ (p : ℤ) ^ j ∣ ((k : ℤ) - β r))).card := by
    rw [hval_sum]
    have hstep1 : ∑ k ∈ Finset.Icc 1 n, padicValInt p (q.eval (k : ℤ)) =
        ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 e, ∑ r ∈ qbar.roots.toFinset,
          if (p : ℤ) ^ j ∣ ((k : ℤ) - β r) then 1 else 0 :=
      Finset.sum_congr rfl fun k hk ↦ hβ (k : ℤ) (hq_ne k hk) (hq_lt k hk)
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Finset.sum_boole]
  have hlo_ap : ∀ j ∈ Finset.Icc 1 e, ∀ r ∈ qbar.roots.toFinset,
      (n : ℝ) / ((p : ℝ) ^ j) - 1 ≤
        (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (p : ℤ) ^ j ∣ ((k : ℤ) - β r))).card : ℝ) := by
    intro j _ r _
    have hcard := (card_ap_bounds n (p ^ j) (Nat.pow_pos hp.pos) (β r)).1
    simpa [Nat.cast_pow] using hcard
  have hhi_ap : ∀ j ∈ Finset.Icc 1 e, ∀ r ∈ qbar.roots.toFinset,
      (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (p : ℤ) ^ j ∣ ((k : ℤ) - β r))).card : ℝ) ≤
        (n : ℝ) / ((p : ℝ) ^ j) + 1 := by
    intro j _ r _
    have hcard := (card_ap_bounds n (p ^ j) (Nat.pow_pos hp.pos) (β r)).2
    simpa [Nat.cast_pow] using hcard
  have hgeom := geom_sum_inv_pow p hp e
  have hcard_Icc : ((Finset.Icc 1 e).card : ℝ) = (e : ℝ) := by
    simp [Nat.card_Icc]
  have hsum_lo : (qbar.roots.toFinset.card : ℝ) *
      ((n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) - (e : ℝ)) ≤
      (padicValInt p (monicSeq q n) : ℝ) := by
    rw [hdouble]
    push_cast
    calc (qbar.roots.toFinset.card : ℝ) *
          ((n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) - (e : ℝ))
        = ∑ j ∈ Finset.Icc 1 e, ∑ _r ∈ qbar.roots.toFinset, ((n : ℝ) / ((p : ℝ) ^ j) - 1) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_const, hcard_Icc, mul_one]
          congr 1
          have : ∑ j ∈ Finset.Icc 1 e, (n : ℝ) / ((p : ℝ) ^ j) =
              (n : ℝ) * ∑ j ∈ Finset.Icc 1 e, (1 : ℝ) / ((p : ℝ) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          rw [this, hgeom]; ring
      _ ≤ ∑ j ∈ Finset.Icc 1 e, ∑ r ∈ qbar.roots.toFinset,
            (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (p : ℤ) ^ j ∣ ((k : ℤ) - β r))).card : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun r hr ↦ hlo_ap j hj r hr
  have hsum_hi : (padicValInt p (monicSeq q n) : ℝ) ≤
      (qbar.roots.toFinset.card : ℝ) *
        ((n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) + (e : ℝ)) := by
    rw [hdouble]
    push_cast
    calc ∑ j ∈ Finset.Icc 1 e, ∑ r ∈ qbar.roots.toFinset,
          (((Finset.Icc 1 n).filter (fun k : ℕ ↦ (p : ℤ) ^ j ∣ ((k : ℤ) - β r))).card : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 e, ∑ _r ∈ qbar.roots.toFinset, ((n : ℝ) / ((p : ℝ) ^ j) + 1) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun r hr ↦ hhi_ap j hj r hr
      _ = (qbar.roots.toFinset.card : ℝ) *
            ((n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) + (e : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_const, hcard_Icc, mul_one]
          congr 1
          have : ∑ j ∈ Finset.Icc 1 e, (n : ℝ) / ((p : ℝ) ^ j) =
              (n : ℝ) * ∑ j ∈ Finset.Icc 1 e, (1 : ℝ) / ((p : ℝ) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          rw [this, hgeom]; ring
  rw [hm]
  exact ⟨hsum_lo, hsum_hi⟩

private lemma numRootsMod_C_mul_list_prod {c : ℤ} {qs : List ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hc : ¬ (p : ℤ) ∣ c) (hqs : ∀ q ∈ qs, (q.map (Int.castRingHom (ZMod p))).Separable) :
    numRootsMod (C c * qs.prod) p = (qs.map (fun q ↦ numRootsMod q p)).sum := by
  set φ := Int.castRingHom (ZMod p)
  have hc_ne : φ c ≠ 0 := by
    simpa [φ, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hc
  have hprod_ne : ∀ l : List ℤ[X], (∀ q ∈ l, (q.map φ).Separable) → (l.prod.map φ) ≠ 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.prod_cons, Polynomial.map_mul]
      exact mul_ne_zero (hl a (by simp)).ne_zero (ih fun q hq ↦ hl q (by simp [hq]))
  rw [numRootsMod_of_prime, Polynomial.map_mul, Polynomial.map_C]
  have hrootsC : (C (φ c) * qs.prod.map φ).roots = (qs.prod.map φ).roots :=
    Polynomial.roots_C_mul _ hc_ne
  rw [hrootsC]
  clear hc hc_ne hrootsC
  induction qs with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, Polynomial.map_mul]
    have ha_ne : (a.map φ) ≠ 0 := (hqs a (by simp)).ne_zero
    have ht_ne : (t.prod.map φ) ≠ 0 := hprod_ne t (fun q hq ↦ hqs q (by simp [hq]))
    rw [Polynomial.roots_mul (mul_ne_zero ha_ne ht_ne), Multiset.card_add,
      ← numRootsMod_of_prime, ih (fun q hq ↦ hqs q (by simp [hq]))]

private lemma padicValInt_monicSeq_C_mul_list_prod {c : ℤ} {qs : List ℤ[X]} {p n : ℕ}
    [Fact p.Prime] (hc : ¬ (p : ℤ) ∣ c)
    (hf_ne : ∀ k ∈ Finset.Icc 1 n, (C c * qs.prod).eval (k : ℤ) ≠ 0) :
    padicValInt p (monicSeq (C c * qs.prod) n) =
      (qs.map (fun q ↦ padicValInt p (monicSeq q n))).sum := by
  have hc_ne : c ≠ 0 := fun h0 ↦ hc (by simp [h0])
  have hmonic_mul : ∀ a b : ℤ[X], monicSeq (a * b) n = monicSeq a n * monicSeq b n := by
    intro a b
    rw [monicSeq_eq_prod, monicSeq_eq_prod, monicSeq_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ eval_mul
  have hmonic_C : monicSeq (C c) n = c ^ n := by
    rw [monicSeq_eq_prod]
    simp [Finset.prod_const, Nat.card_Icc]
  have hmonic_list : ∀ l : List ℤ[X],
      monicSeq l.prod n = (l.map (fun q ↦ monicSeq q n)).prod := by
    intro l
    induction l with
    | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil, monicSeq_eq_prod]
      simp
    | cons a t ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, hmonic_mul, ih]
  have hf_monic_ne : monicSeq (C c * qs.prod) n ≠ 0 := by
    rw [monicSeq_eq_prod]
    exact Finset.prod_ne_zero_iff.mpr hf_ne
  rw [hmonic_mul, hmonic_C] at hf_monic_ne ⊢
  have hqs_ne : monicSeq qs.prod n ≠ 0 := right_ne_zero_of_mul hf_monic_ne
  rw [padicValInt.mul (pow_ne_zero n hc_ne) hqs_ne]
  have hvc : padicValInt p (c ^ n) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro hd
    exact hc ((Nat.prime_iff_prime_int.mp Fact.out).dvd_of_dvd_pow hd)
  rw [hvc, zero_add]
  rw [hmonic_list] at hqs_ne ⊢
  clear hc hc_ne hf_ne hf_monic_ne hvc hmonic_C hmonic_list
  induction qs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hqs_ne ⊢
    rw [padicValInt.mul (left_ne_zero_of_mul hqs_ne) (right_ne_zero_of_mul hqs_ne),
      ih (right_ne_zero_of_mul hqs_ne)]

/-- **Explicit computable factor-certificate form of Proposition 4 (`prop:moll`)**: if `p` is prime,
`f = C c * ∏ q ∈ qs` with `p ∤ c` and every `q ∈ qs` separable modulo `p`, and `f(k) ≠ 0` for all
`k ≥ 1`, then for all `n > mollThreshold f`,
`m (n / (p - 1) - ε log n / log p) ≤ v_p(u_n) ≤ m (n / (p - 1) + ε log n / log p)`,
with `m = numRootsMod f p` and `ε = mollEps f`. -/
theorem moll_valuation_bounds_of_separable_factors {f : ℤ[X]} {c : ℤ} {qs : List ℤ[X]} {p : ℕ}
    (hp : p.Prime)
    (hfac : f = C c * qs.prod)
    (hc : ¬ (p : ℤ) ∣ c)
    (hsep : ∀ q ∈ qs, (q.map (Int.castRingHom (ZMod p))).Separable)
    (hf_nz : ∀ k : ℕ, 1 ≤ k → f.eval (k : ℤ) ≠ 0)
    {n : ℕ} (hn : mollThreshold f < n) :
    (numRootsMod f p : ℝ) *
        ((n : ℝ) / ((p : ℝ) - 1) - (mollEps f : ℝ) * Real.log n / Real.log p) ≤
      (padicValInt p (monicSeq f n) : ℝ) ∧
    (padicValInt p (monicSeq f n) : ℝ) ≤
      (numRootsMod f p : ℝ) *
        ((n : ℝ) / ((p : ℝ) - 1) + (mollEps f : ℝ) * Real.log n / Real.log p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn_ge3 : 3 ≤ n := by
    have h2 : 2 ≤ mollThreshold f := le_max_left _ _
    omega
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (numRootsMod f p : ℝ) := Nat.cast_nonneg _
  have heps_ge : 3 * (f.natDegree + 1) ≤ mollEps f := by
    have hdeg : f.natDegree ≤ (polyToList f).length := by
      simpa [listToPoly_polyToList] using listToPoly_natDegree_le_length (polyToList f)
    simp only [mollEps, mollEpsList]
    omega
  have heps_real : (3 : ℝ) * ((f.natDegree + 1 : ℕ) : ℝ) ≤ (mollEps f : ℝ) := by
    exact_mod_cast heps_ge
  by_cases hbig : n ^ (f.natDegree + 1) < p
  · have hval0 : padicValInt p (monicSeq f n) = 0 := by
      have hndvd : ¬ (p : ℤ) ∣ monicSeq f n := by
        rw [monicSeq_eq_prod]
        intro hd
        have hd_nat : p ∣ ∏ k ∈ Finset.Icc 1 n, (f.eval (k : ℤ)).natAbs := by
          have h1 : p ∣ (∏ k ∈ Finset.Icc 1 n, f.eval (k : ℤ)).natAbs := Int.natCast_dvd.mp hd
          simpa [Int.natAbs_prod] using h1
        have hex : ∀ s : Finset ℕ, p ∣ (∏ k ∈ s, (f.eval (k : ℤ)).natAbs) →
            ∃ k ∈ s, p ∣ (f.eval (k : ℤ)).natAbs := by
          intro s
          induction s using Finset.cons_induction with
          | empty =>
            intro h1
            exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by have := hp.two_le; omega)
          | cons a t ha ih =>
            intro h1
            rw [Finset.prod_cons] at h1
            rcases hp.dvd_mul.mp h1 with hpa | hpt
            · exact ⟨a, Finset.mem_cons_self a t, hpa⟩
            · rcases ih hpt with ⟨k, hk, hdk⟩
              exact ⟨k, Finset.mem_cons.mpr (Or.inr hk), hdk⟩
        obtain ⟨k, hk, hdk⟩ := hex (Finset.Icc 1 n) hd_nat
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hfk_ne : f.eval (k : ℤ) ≠ 0 := hf_nz k hk1
        have hfk_lt : (f.eval (k : ℤ)).natAbs < n ^ (f.natDegree + 1) :=
          eval_natAbs_lt_pow_of_gt_mollThreshold hn hkn
        have hple : p ≤ (f.eval (k : ℤ)).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hfk_ne) hdk
        omega
      exact padicValInt.eq_zero_of_not_dvd hndvd
    rw [hval0, Nat.cast_zero]
    have hnp : (n : ℝ) ≤ (p : ℝ) := by
      have h1 : n ≤ n ^ (f.natDegree + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) n
      exact_mod_cast le_of_lt (lt_of_le_of_lt h1 hbig)
    have hlog_anti := log_div_antitone_on_Ici_three (by exact_mod_cast hn_ge3) hnp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hnp_log : (n : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) / Real.log (p : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hlogp_pos]
      have h1 : Real.log (p : ℝ) * (n : ℝ) ≤ Real.log (n : ℝ) * (p : ℝ) := by
        rwa [div_le_div_iff₀ hp_pos hn_pos] at hlog_anti
      linarith
    have h2p : (n : ℝ) / ((p : ℝ) - 1) ≤ 2 * ((n : ℝ) / (p : ℝ)) := by
      rw [div_le_iff₀ hp1_pos]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
      have hmul : (n : ℝ) ≤ 2 * ((n : ℝ) / (p : ℝ)) * ((p : ℝ) - 1) := by
        rw [show 2 * ((n : ℝ) / (p : ℝ)) * ((p : ℝ) - 1) =
            (n : ℝ) * (2 * ((p : ℝ) - 1) / (p : ℝ)) by ring]
        have hge1 : 1 ≤ 2 * ((p : ℝ) - 1) / (p : ℝ) := by
          rw [one_le_div hp_pos]; linarith
        nlinarith
      exact hmul
    have heps_ge2 : (2 : ℝ) ≤ (mollEps f : ℝ) := by
      exact_mod_cast le_trans (by omega : 2 ≤ 3 * (f.natDegree + 1)) heps_ge
    have hbound :
        (n : ℝ) / ((p : ℝ) - 1) ≤ (mollEps f : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ) := by
      calc (n : ℝ) / ((p : ℝ) - 1) ≤ 2 * ((n : ℝ) / (p : ℝ)) := h2p
        _ ≤ 2 * (Real.log (n : ℝ) / Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hnp_log (by norm_num)
        _ ≤ (mollEps f : ℝ) * (Real.log (n : ℝ) / Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right heps_ge2 (div_nonneg hlogn_pos.le hlogp_pos.le)
        _ = (mollEps f : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ) := by ring
    refine ⟨?_, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos hm_nonneg (by linarith)
    · exact mul_nonneg hm_nonneg
        (add_nonneg (div_nonneg hn_pos.le hp1_pos.le)
          (div_nonneg (mul_nonneg (by linarith) hlogn_pos.le) hlogp_pos.le))
  · push Not at hbig
    set e : ℕ := Nat.log p (n ^ (f.natDegree + 1)) + 1
    have he_pos : 0 < e := Nat.succ_pos _
    have hpe_gt : n ^ (f.natDegree + 1) < p ^ e :=
      Nat.lt_pow_succ_log_self hp.one_lt (n ^ (f.natDegree + 1))
    have hpe_le : p ^ (e - 1) ≤ n ^ (f.natDegree + 1) := by
      simp only [e, Nat.add_sub_cancel]
      exact Nat.pow_log_le_self p (pow_ne_zero _ (by omega))
    set R : ℝ := ((f.natDegree + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ)
    have h1_le_R : (1 : ℝ) ≤ R := by
      simp only [R]
      rw [le_div_iff₀ hlogp_pos, one_mul]
      have hlog_le : Real.log (p : ℝ) ≤ Real.log ((n ^ (f.natDegree + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hbig)
      simpa [Nat.cast_pow, Real.log_pow] using hlog_le
    have he_le : (e : ℝ) ≤ 2 * R := by
      have hlog_e : ((e - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ((f.natDegree + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        have h1 : Real.log ((p ^ (e - 1) : ℕ) : ℝ) ≤ Real.log ((n ^ (f.natDegree + 1) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.pow_pos hp.pos) (by exact_mod_cast hpe_le)
        simpa [Nat.cast_pow, Real.log_pow] using h1
      have he1 : ((e - 1 : ℕ) : ℝ) ≤ R := (le_div_iff₀ hlogp_pos).mpr hlog_e
      have he_cast : (e : ℝ) = ((e - 1 : ℕ) : ℝ) + 1 := by
        have : e = (e - 1) + 1 := by omega
        exact_mod_cast this
      linarith
    have htail_le : (n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e) ≤ R := by
      have hpe_ge_n : (n : ℝ) ≤ (p : ℝ) ^ e := by
        have h1 : n ≤ n ^ (f.natDegree + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) n
        exact_mod_cast le_of_lt (lt_of_le_of_lt h1 hpe_gt)
      have hp1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
        linarith
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast hp.pos) e
      have hle1 : (n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e) ≤ 1 := by
        rw [div_le_one (mul_pos hp1_pos hpe_pos)]
        nlinarith
      linarith
    have hfactor_eval_ne : ∀ q ∈ qs, ∀ k ∈ Finset.Icc 1 n, q.eval (k : ℤ) ≠ 0 := by
      intro q hq k hk hq0
      have hfk := hf_nz k (Finset.mem_Icc.mp hk).1
      have hq_dvd : q ∣ f := by
        rw [hfac]
        exact dvd_mul_of_dvd_right (List.dvd_prod hq) _
      rcases hq_dvd with ⟨r, hr⟩
      apply hfk
      rw [hr, eval_mul, hq0, zero_mul]
    have hfactor_eval_lt : ∀ q ∈ qs, ∀ k ∈ Finset.Icc 1 n, (q.eval (k : ℤ)).natAbs < p ^ e := by
      intro q hq k hk
      have hq_dvd : q ∣ f := by
        rw [hfac]
        exact dvd_mul_of_dvd_right (List.dvd_prod hq) _
      rcases hq_dvd with ⟨r, hr⟩
      have hfk_ne : f.eval (k : ℤ) ≠ 0 := hf_nz k (Finset.mem_Icc.mp hk).1
      have hfk_lt : (f.eval (k : ℤ)).natAbs < n ^ (f.natDegree + 1) :=
        eval_natAbs_lt_pow_of_gt_mollThreshold hn (Finset.mem_Icc.mp hk).2
      have hq_le_f : (q.eval (k : ℤ)).natAbs ≤ (f.eval (k : ℤ)).natAbs := by
        have hdvd : (q.eval (k : ℤ)).natAbs ∣ (f.eval (k : ℤ)).natAbs := by
          rw [hr, eval_mul, Int.natAbs_mul]
          exact dvd_mul_right _ _
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hfk_ne) hdvd
      exact lt_trans (lt_of_le_of_lt hq_le_f hfk_lt) hpe_gt
    have hsum_bounds : ∀ l : List ℤ[X],
        (∀ q ∈ l, (q.map (Int.castRingHom (ZMod p))).Separable) →
        (∀ q ∈ l, ∀ k ∈ Finset.Icc 1 n, q.eval (k : ℤ) ≠ 0) →
        (∀ q ∈ l, ∀ k ∈ Finset.Icc 1 n, (q.eval (k : ℤ)).natAbs < p ^ e) →
        ((l.map (fun q ↦ numRootsMod q p)).sum : ℝ) *
            ((n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) - (e : ℝ)) ≤
          ((l.map (fun q ↦ padicValInt p (monicSeq q n))).sum : ℝ) ∧
        ((l.map (fun q ↦ padicValInt p (monicSeq q n))).sum : ℝ) ≤
          ((l.map (fun q ↦ numRootsMod q p)).sum : ℝ) *
            ((n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) + (e : ℝ)) := by
      intro l hl_sep hl_ne hl_lt
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha := moll_bounds_single_separable (hl_sep a (by simp)) he_pos
          (hl_ne a (by simp)) (hl_lt a (by simp))
        have ht := ih (fun q hq ↦ hl_sep q (by simp [hq]))
          (fun q hq ↦ hl_ne q (by simp [hq])) (fun q hq ↦ hl_lt q (by simp [hq]))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        constructor <;> linarith
    have hqs_bounds := hsum_bounds qs hsep hfactor_eval_ne hfactor_eval_lt
    have hm_eq : numRootsMod f p = (qs.map (fun q ↦ numRootsMod q p)).sum := by
      rw [hfac]; exact numRootsMod_C_mul_list_prod hc hsep
    have hv_eq : padicValInt p (monicSeq f n) =
        (qs.map (fun q ↦ padicValInt p (monicSeq q n))).sum := by
      rw [hfac]
      exact padicValInt_monicSeq_C_mul_list_prod hc fun k hk ↦ by
        rw [← hfac]; exact hf_nz k (Finset.mem_Icc.mp hk).1
    rw [← hm_eq, ← hv_eq] at hqs_bounds
    have h3R : 3 * R ≤ (mollEps f : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ) := by
      have hq := div_nonneg hlogn_pos.le hlogp_pos.le
      have h1 := mul_le_mul_of_nonneg_right heps_real hq
      simp only [R]
      linarith [show 3 * (((f.natDegree + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ)) =
          3 * ((f.natDegree + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log (p : ℝ)) by ring,
        show (mollEps f : ℝ) * (Real.log (n : ℝ) / Real.log (p : ℝ)) =
          (mollEps f : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ) by ring]
    have hlo_inner :
        (n : ℝ) / ((p : ℝ) - 1) - (mollEps f : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ) ≤
        (n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) - (e : ℝ) := by
      have hid : (n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) =
          (n : ℝ) / ((p : ℝ) - 1) - (n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e) := by
        have hpe_ne : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp.ne_zero)
        field_simp [hp1_pos.ne', hpe_ne]
      rw [hid]
      linarith
    have hhi_inner : (n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) + (e : ℝ) ≤
        (n : ℝ) / ((p : ℝ) - 1) + (mollEps f : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ) := by
      have h1 : (n : ℝ) * (1 - (1 : ℝ) / ((p : ℝ) ^ e)) / ((p : ℝ) - 1) ≤
          (n : ℝ) / ((p : ℝ) - 1) := by
        refine div_le_div_of_nonneg_right ?_ hp1_pos.le
        have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast hp.pos) e
        have hdiv_nonneg : 0 ≤ (1 : ℝ) / ((p : ℝ) ^ e) := div_nonneg zero_le_one hpe_pos.le
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hR_nonneg : 0 ≤ R := by linarith
      linarith
    exact ⟨le_trans (mul_le_mul_of_nonneg_left hlo_inner hm_nonneg) hqs_bounds.1,
      le_trans hqs_bounds.2 (mul_le_mul_of_nonneg_left hhi_inner hm_nonneg)⟩

/-- **Proposition 4 (`prop:moll`, `main.tex:360-369`)**: for `f ∈ ℤ[X]` with `f(k) ≠ 0` for all
`k ≥ 1`, let `u_n = ∏_{k=1}^n f(k)` (`monicSeq f n`). There exist explicit computable constants
`ε = mollEps f > 0` and `n₀ = mollThreshold f > 0` (independent of `p`) such that for every
Hensel prime `p` of `f` and every `n > n₀`,
`m (n / (p - 1) - ε log n / log p) ≤ v_p(u_n) ≤ m (n / (p - 1) + ε log n / log p)`,
where `m = numRootsMod f p`. -/
theorem prop_moll (f : ℤ[X]) (hf_nz : ∀ k : ℕ, 1 ≤ k → f.eval (k : ℤ) ≠ 0) :
    0 < mollEps f ∧ 0 < mollThreshold f ∧
      ∀ p : ℕ, IsHenselPrime f p → ∀ n : ℕ, mollThreshold f < n →
        (numRootsMod f p : ℝ) *
            ((n : ℝ) / ((p : ℝ) - 1) - (mollEps f : ℝ) * Real.log n / Real.log p) ≤
          (padicValInt p (monicSeq f n) : ℝ) ∧
        (padicValInt p (monicSeq f n) : ℝ) ≤
          (numRootsMod f p : ℝ) *
            ((n : ℝ) / ((p : ℝ) - 1) + (mollEps f : ℝ) * Real.log n / Real.log p) := by
  refine ⟨mollEps_pos f, mollThreshold_pos f, fun p hp_hensel n hn ↦ ?_⟩
  rcases (isHenselPrime_iff f p).mp hp_hensel with ⟨hp, hfnz_mod, hdiscr⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ hf_nz 1 le_rfl (by simp [h0])
  set F : Multiset ℤ[X] := UniqueFactorizationMonoid.factors f
  have hassoc : Associated F.prod f := UniqueFactorizationMonoid.factors_prod hf_ne
  rcases hassoc with ⟨u, hu⟩
  obtain ⟨c, hc_unit, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hfac : f = C c * F.toList.prod := by
    rw [← hu, ← hcu, Multiset.prod_toList, mul_comm]
  have hc_ndvd : ¬ (p : ℤ) ∣ c := by
    intro hd
    have hp_unit : IsUnit (p : ℤ) := isUnit_of_dvd_unit hd hc_unit
    have h1 : (p : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hp_unit
    have : p = 1 := by simpa using h1
    exact hp.ne_one this
  have hsep : ∀ q ∈ F.toList, (q.map (Int.castRingHom (ZMod p))).Separable := by
    intro q hq
    have hq_mem : q ∈ F := Multiset.mem_toList.mp hq
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
    have hq_dvd : q ∣ f := by
      rw [hfac]
      exact dvd_mul_of_dvd_right (List.dvd_prod hq) _
    have hq_mod : q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h0
      rcases hq_dvd with ⟨r, hr⟩
      apply hfnz_mod
      rw [hr, Polynomial.map_mul, h0, zero_mul]
    exact separable_map_zmod_of_not_dvd_discr hp hq_mod (hdiscr q hq_irr hq_dvd)
  exact moll_valuation_bounds_of_separable_factors hp hfac hc_ndvd hsep hf_nz hn

end

end Papers.arxiv_2303_09204
