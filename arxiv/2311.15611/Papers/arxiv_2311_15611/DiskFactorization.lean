module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Rishu Garg, "Some
   factorization results on polynomials having integer coefficients", arXiv:2311.15611,
   https://arxiv.org/abs/2311.15611, DOI: https://doi.org/10.1080/00927872.2023.2301530.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15611.FactorCountHelpers

/-!
# Disk Factorization Criteria via Constant Term and Leading Coefficient

Factorization and irreducibility criteria over $\mathbb{Z}[X]$ combining prime-power
divisibility of the constant term or leading coefficient with root-free disks $\{|z| \le d\}$,
isolated inside `Papers.arxiv_2311_15611`:
1. `irredFactorCount_le_of_coeff_zero_prime_pow`: prime-power constant term
   $a_0 = \pm p^k d$ plus root-free disk $\{|z| \le d\}$ and $p \nmid a_j$ bounds the irreducible
   factor count by $\min\{k, j\}$.
2. `irredFactorCount_le_of_leadingCoeff_prime_pow`: prime-power leading term
   $a_m = \pm p^k d$ with $|a_0 / q| \le |a_m|$ ($q$ smallest prime divisor of $a_0$), root-free
   disk $\{|z| \le d\}$, and $p \nmid a_{m - j}$ bounds the factor count by $\min\{k, j\}$.

## Main declarations

- `irredFactorCount_le_of_coeff_zero_prime_pow`: factor-count bound and irreducibility
  when $a_0 = \pm p^k d$ and roots satisfy $|z| > d$.
- `irredFactorCount_le_of_leadingCoeff_prime_pow`: factor-count bound and
  irreducibility when $a_m = \pm p^k d$, $|a_0 / q| \le |a_m|$, and roots satisfy $|z| > d$.

## Source correspondence

Read against `arXiv:2311.15611v1` (`JSRG-2023v1.tex`):
- Section 2, `\label{th:2}` (lines 136–138):
  `irredFactorCount_le_of_coeff_zero_prime_pow`.
- Section 2, `\label{th:3}` (lines 140–142):
  `irredFactorCount_le_of_leadingCoeff_prime_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15611

open Polynomial

section Helpers

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma exists_list_of_multiset {α : Type*} (s : Multiset α) :
    ∃ L : List α, (L : Multiset α) = s := by
  obtain ⟨L, hL⟩ := Quotient.exists_rep s
  exact ⟨L, hL⟩

private lemma prod_map_abs_real_eq {α : Type*} (s : Multiset α) (v : α → ℤ) :
    (((s.map fun g ↦ |v g|).prod : ℤ) : ℝ) = (s.map fun g ↦ |(v g : ℝ)|).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Int.cast_mul, Int.cast_abs, ih]

private lemma natAbs_eq_prod_map_of_abs {a : ℤ} {s : Multiset (ℤ[X])} {v : ℤ[X] → ℤ}
    (h : |a| = (s.map fun g ↦ |v g|).prod) :
    a.natAbs = (s.map fun g ↦ (v g).natAbs).prod := by
  have h1 : ∀ t : Multiset (ℤ[X]),
      ((t.map fun g ↦ (v g).natAbs).prod : ℤ) = (t.map fun g ↦ |v g|).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons g t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul, Int.natCast_natAbs, ih]
  exact Int.natCast_inj.mp (by rw [Int.natCast_natAbs, h, h1 s])

private lemma dvd_coeff_prod_of_forall_dvd_coeff_zero {p : ℕ} :
    ∀ L : List (ℤ[X]), (∀ g ∈ L, (p : ℤ) ∣ g.coeff 0) →
      ∀ i < L.length, (p : ℤ) ∣ L.prod.coeff i
  | [], _, i, hi => by simp at hi
  | g :: L, hL, i, hi => by
    have hg0 : (p : ℤ) ∣ g.coeff 0 := hL g List.mem_cons_self
    have ih := dvd_coeff_prod_of_forall_dvd_coeff_zero L
      (fun u hu ↦ hL u (List.mem_cons_of_mem g hu))
    rw [List.prod_cons, coeff_mul]
    refine Finset.dvd_sum fun x hx ↦ ?_
    have hxsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 = 0
    · rw [hx1]
      exact dvd_mul_of_dvd_left hg0 _
    · have hx2_lt : x.2 < L.length := by
        simp only [List.length_cons] at hi
        omega
      exact dvd_mul_of_dvd_right (ih x.2 hx2_lt) _

private lemma dvd_coeff_prod_of_forall_dvd_leadingCoeff {p : ℕ} :
    ∀ L : List (ℤ[X]), (∀ g ∈ L, g ≠ 0 ∧ (p : ℤ) ∣ g.leadingCoeff) →
      ∀ i : ℕ, L.prod.natDegree < i + L.length → (p : ℤ) ∣ L.prod.coeff i
  | [], _, i, hi => by
    simp only [List.prod_nil, natDegree_one, List.length_nil, add_zero] at hi
    rw [List.prod_nil, coeff_one, ite_eq_right (Nat.ne_of_gt hi)]
    exact dvd_zero _
  | g :: L, hL, i, hi => by
    have hg := hL g List.mem_cons_self
    have hL' : ∀ u ∈ L, u ≠ 0 ∧ (p : ℤ) ∣ u.leadingCoeff :=
      fun u hu ↦ hL u (List.mem_cons_of_mem g hu)
    have hP0 : L.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ (hL' 0 h0).1 rfl
    have hdeg_mul : (g * L.prod).natDegree = g.natDegree + L.prod.natDegree :=
      natDegree_mul hg.1 hP0
    simp only [List.prod_cons, List.length_cons] at hi ⊢
    rw [hdeg_mul] at hi
    rw [coeff_mul]
    refine Finset.dvd_sum fun x hx ↦ ?_
    have hxsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
    rcases lt_trichotomy x.1 g.natDegree with hlt | heq | hgt
    · have hP_lt : L.prod.natDegree < x.2 + L.length := by omega
      exact dvd_mul_of_dvd_right
        (dvd_coeff_prod_of_forall_dvd_leadingCoeff L hL' x.2 hP_lt) _
    · rw [heq, ← leadingCoeff]
      exact dvd_mul_of_dvd_left hg.2 _
    · rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      exact dvd_zero _

private lemma prod_map_abs_lc_mul_pow (d : ℝ) (t : Multiset (ℤ[X])) :
    (t.map fun u ↦ |(u.leadingCoeff : ℝ)| * d ^ u.natDegree).prod =
      (t.map fun u ↦ |(u.leadingCoeff : ℝ)|).prod * d ^ (t.map natDegree).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons u s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add, ih]
    ring

private lemma card_factors_dvd_of_forall_dvd {p : ℕ} :
    ∀ s : Multiset (ℤ[X]), (∀ g ∈ s, p ∣ (g.coeff 0).natAbs) →
      p ^ s.card ∣ (s.map fun g ↦ (g.coeff 0).natAbs).prod := by
  intro s hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_dvd_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun g hg ↦ hs g (Multiset.mem_cons_of_mem hg))

private lemma card_factors_dvd_lc_of_forall_dvd {p : ℕ} :
    ∀ s : Multiset (ℤ[X]), (∀ g ∈ s, p ∣ g.leadingCoeff.natAbs) →
      p ^ s.card ∣ (s.map fun g ↦ g.leadingCoeff.natAbs).prod := by
  intro s hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_dvd_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun g hg ↦ hs g (Multiset.mem_cons_of_mem hg))

end Helpers

section DiskFactorizationTheorems

/-- **Disk factorization criterion (constant-term prime power)**: if $f \in \mathbb{Z}[X]$ is
primitive, $f_0 = \pm p^k d$ with $p$ prime, $d \ge 1$, $p \nmid d$, every complex root $z$ of $f$
satisfies $\|z\| > d$, and $p \nmid f_j$ for some $j \ge 1$, then $f$ has at most $\min(k, j)$
irreducible factors in $\mathbb{Z}[X]$; in particular, if $k = 1$ or $j = 1$, then $f$ is
irreducible. -/
theorem irredFactorCount_le_of_coeff_zero_prime_pow {f : ℤ[X]} {p k d j : ℕ} {s : ℤ}
    (hf_prim : f.IsPrimitive) (hp : p.Prime) (hd : 1 ≤ d) (hpd : ¬ p ∣ d)
    (hj : 1 ≤ j) (hs : s = 1 ∨ s = -1) (hf0 : f.coeff 0 = s * ((p : ℤ) ^ k * d))
    (hroots : ∀ z : ℂ, aeval z f = 0 → (d : ℝ) < ‖z‖)
    (hpj : ¬ (p : ℤ) ∣ f.coeff j) :
    f.irredFactorCount ≤ min k j ∧ ((k = 1 ∨ j = 1) → Irreducible f) := by
  have hf_ne : f ≠ 0 := fun h0 ↦ hpj (by simp [h0])
  have hf_fj_ne : f.coeff j ≠ 0 := fun h0 ↦ hpj (h0 ▸ dvd_zero _)
  have hf_deg_pos : 1 ≤ f.natDegree := hj.trans (le_natDegree_of_ne_zero hf_fj_ne)
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  set fac := UniqueFactorizationMonoid.factors f
  have hprod_dvd : ∀ g ∈ fac, g ∣ f := fun g hg ↦
    (Multiset.dvd_prod hg).trans (UniqueFactorizationMonoid.factors_prod hf_ne).dvd
  have hfac_dvd : ∀ g ∈ fac, p ∣ (g.coeff 0).natAbs := by
    intro g hg
    have hgirr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_factor g hg
    have hgdvd : g ∣ f := hprod_dvd g hg
    have hg_deg : 1 ≤ g.natDegree :=
      one_le_natDegree_of_isPrimitive_of_irreducible_dvd hf_prim hgirr hgdvd
    have hg_roots : ∀ z : ℂ, aeval z g = 0 → (d : ℝ) < ‖z‖ := fun z hz ↦ by
      obtain ⟨v, hv⟩ := hgdvd
      exact hroots z (by rw [hv, aeval_mul, hz, zero_mul])
    have hbound := abs_leadingCoeff_mul_pow_lt_abs_coeff_zero hg_deg (by positivity) hg_roots
    have hlc1 : (1 : ℝ) ≤ |(g.leadingCoeff : ℝ)| := by
      have hne := leadingCoeff_ne_zero.mpr hgirr.ne_zero
      exact_mod_cast Int.one_le_abs hne
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdpow : (d : ℝ) ≤ (d : ℝ) ^ g.natDegree := le_self_pow₀ hd1 (by omega)
    have hdl : (d : ℝ) < |(g.coeff 0 : ℝ)| := by
      have : (d : ℝ) ≤ |(g.leadingCoeff : ℝ)| * (d : ℝ) ^ g.natDegree := by nlinarith
      linarith
    have hd_nat : d < (g.coeff 0).natAbs := by
      rw [abs_intCast_eq_natAbs] at hdl
      exact_mod_cast hdl
    have hg0_dvd : (g.coeff 0).natAbs ∣ p ^ k * d := by
      have hc0_dvd : g.coeff 0 ∣ f.coeff 0 := by
        obtain ⟨v, hv⟩ := hgdvd
        exact ⟨v.coeff 0, by rw [hv, mul_coeff_zero]⟩
      have hnat_dvd : (g.coeff 0).natAbs ∣ (f.coeff 0).natAbs := Int.natAbs_dvd_natAbs.mpr hc0_dvd
      have hfa0 : (f.coeff 0).natAbs = p ^ k * d := by
        rw [hf0, Int.natAbs_mul]
        have hs1 : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
        rw [hs1, one_mul]
        exact_mod_cast rfl
      exact hfa0 ▸ hnat_dvd
    by_contra hpnot
    have hcop : Nat.Coprime (g.coeff 0).natAbs (p ^ k) := hp.coprime_pow_of_not_dvd hpnot
    have hdvd_d : (g.coeff 0).natAbs ∣ d := hcop.dvd_of_dvd_mul_left hg0_dvd
    exact absurd (Nat.le_of_dvd hd hdvd_d) (by omega)
  have hle_k : f.irredFactorCount ≤ k := by
    rw [irredFactorCount_def]
    have hfac_prod : p ^ fac.card ∣ (f.coeff 0).natAbs := by
      have hcast : (f.coeff 0).natAbs = (fac.map fun g ↦ (g.coeff 0).natAbs).prod :=
        natAbs_eq_prod_map_of_abs (abs_coeff_zero_factors hf_ne)
      rw [hcast]
      exact card_factors_dvd_of_forall_dvd fac hfac_dvd
    have hfa0 : (f.coeff 0).natAbs = p ^ k * d := by
      rw [hf0, Int.natAbs_mul]
      have hs1 : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
      rw [hs1, one_mul]
      exact_mod_cast rfl
    rw [hfa0] at hfac_prod
    have hcop : Nat.Coprime (p ^ fac.card) d := (hp.coprime_iff_not_dvd.mpr hpd).pow_left _
    have hpow_dvd : p ^ fac.card ∣ p ^ k := hcop.dvd_of_dvd_mul_right hfac_prod
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow_dvd
  have hle_j : f.irredFactorCount ≤ j := by
    by_contra! hj_lt
    rw [irredFactorCount_def] at hj_lt
    change j < fac.card at hj_lt
    obtain ⟨L, hL⟩ := exists_list_of_multiset fac
    have hL_len : j < L.length := by
      rwa [← hL, Multiset.coe_card] at hj_lt
    have hL_dvd : ∀ g ∈ L, (p : ℤ) ∣ g.coeff 0 := fun g hg ↦ by
      have hg_fac : g ∈ fac := hL ▸ Multiset.mem_coe.mpr hg
      exact Int.natCast_dvd.mpr (hfac_dvd g hg_fac)
    have hp_prod : (p : ℤ) ∣ L.prod.coeff j :=
      dvd_coeff_prod_of_forall_dvd_coeff_zero L hL_dvd j hL_len
    have hprod_eq : L.prod = fac.prod := by rw [← hL, Multiset.prod_coe]
    rw [hprod_eq] at hp_prod
    rcases factors_prod_eq_or_neg hf_ne with heq | heq
    · exact hpj (heq ▸ hp_prod)
    · rw [heq, coeff_neg, dvd_neg] at hp_prod
      exact hpj hp_prod
  have hmin : f.irredFactorCount ≤ min k j := le_min hle_k hle_j
  refine ⟨hmin, fun h1 ↦ ?_⟩
  have hle1 : f.irredFactorCount ≤ 1 := by
    rcases h1 with rfl | rfl <;> omega
  exact irreducible_of_isPrimitive_of_irredFactorCount_le_one hf_prim hf_nu hle1

/-- **Disk factorization criterion (leading-coefficient prime power)**: if $f \in \mathbb{Z}[X]$ is
primitive with $\deg f \le m$, $f_m = \pm p^k d$ ($p$ prime, $k, d \ge 1$, $p \nmid d$),
$|f_0 / q| \le |f_m|$ where $q$ is the smallest prime divisor of $|f_0|$, every complex root $z$
of $f$ satisfies $\|z\| > d$, and $p \nmid f_{m - j}$ for some $1 \le j \le m$, then $f$ has at most
$\min(k, j)$ irreducible factors in $\mathbb{Z}[X]$; in particular, if $k = 1$ or $j = 1$, then
$f$ is irreducible. -/
theorem irredFactorCount_le_of_leadingCoeff_prime_pow {f : ℤ[X]} {m p k d j : ℕ} {s : ℤ}
    (hf_prim : f.IsPrimitive) (hp : p.Prime) (hk : 1 ≤ k) (hd : 1 ≤ d) (hpd : ¬ p ∣ d)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hdeg : f.natDegree ≤ m) (hs : s = 1 ∨ s = -1)
    (hfm : f.coeff m = s * ((p : ℤ) ^ k * d))
    (hroots : ∀ z : ℂ, aeval z f = 0 → (d : ℝ) < ‖z‖)
    (hq_le : |(f.coeff 0 : ℝ)| / ((f.coeff 0).natAbs.minFac : ℝ) ≤ |(f.coeff m : ℝ)|)
    (hpj : ¬ (p : ℤ) ∣ f.coeff (m - j)) :
    f.irredFactorCount ≤ min k j ∧ ((k = 1 ∨ j = 1) → Irreducible f) := by
  have hm_pos : 1 ≤ m := hj.trans hjm
  have hfm_ne : f.coeff m ≠ 0 := by
    rw [hfm]
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
    exact mul_ne_zero hs0 (mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
      (Int.natCast_ne_zero.mpr (by omega)))
  have hf_deg : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hdeg hfm_ne
  have hfm_nat : f.leadingCoeff.natAbs = p ^ k * d := by
    rw [leadingCoeff, hf_deg, hfm, Int.natAbs_mul]
    have hs1 : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
    rw [hs1, one_mul]
    exact_mod_cast rfl
  have hf_ne : f ≠ 0 := hf_prim.ne_zero
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  set fac := UniqueFactorizationMonoid.factors f
  have hprod_dvd : ∀ g ∈ fac, g ∣ f := fun g hg ↦
    (Multiset.dvd_prod hg).trans (UniqueFactorizationMonoid.factors_prod hf_ne).dvd
  have hle_min : f.irredFactorCount ≤ min k j := by
    by_cases hcard1 : fac.card ≤ 1
    · rw [irredFactorCount_def]
      exact hcard1.trans (le_min hk hj)
    · have hcard_gt : 1 < fac.card := Nat.lt_of_not_ge hcard1
      have hfac_dvd : ∀ g ∈ fac, p ∣ g.leadingCoeff.natAbs := by
        intro g hg
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hg
        have ht_ne : t ≠ 0 := fun h0 ↦ by
          rw [ht, h0, Multiset.cons_zero, Multiset.card_singleton] at hcard_gt
          omega
        have hgirr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_factor g hg
        have hgdvd : g ∣ f := hprod_dvd g hg
        have hg_deg : 1 ≤ g.natDegree :=
          one_le_natDegree_of_isPrimitive_of_irreducible_dvd hf_prim hgirr hgdvd
        have hg_roots : ∀ z : ℂ, aeval z g = 0 → (d : ℝ) < ‖z‖ := fun z hz ↦ by
          obtain ⟨v, hv⟩ := hgdvd
          exact hroots z (by rw [hv, aeval_mul, hz, zero_mul])
        have hg_bound :=
          abs_leadingCoeff_mul_pow_lt_abs_coeff_zero hg_deg (by positivity) hg_roots
        have hglc1 : (1 : ℝ) ≤ |(g.leadingCoeff : ℝ)| := by
          exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hgirr.ne_zero)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hdpow : (d : ℝ) ≤ (d : ℝ) ^ g.natDegree := le_self_pow₀ hd1 (by omega)
        have hg0_gt1 : (1 : ℝ) < |(g.coeff 0 : ℝ)| := by
          have : (1 : ℝ) ≤ |(g.leadingCoeff : ℝ)| * (d : ℝ) ^ g.natDegree := by nlinarith
          linarith
        have hg0_ge2 : 2 ≤ (g.coeff 0).natAbs := by
          rw [abs_intCast_eq_natAbs] at hg0_gt1
          have : 1 < (g.coeff 0).natAbs := by exact_mod_cast hg0_gt1
          omega
        set q : ℕ := (f.coeff 0).natAbs.minFac
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.minFac_pos _)
        have hq_le_g0 : (q : ℝ) ≤ |(g.coeff 0 : ℝ)| := by
          have hqg_prime : ((g.coeff 0).natAbs.minFac).Prime := Nat.minFac_prime (by omega)
          have hc0_dvd : g.coeff 0 ∣ f.coeff 0 := by
            obtain ⟨v, hv⟩ := hgdvd
            exact ⟨v.coeff 0, by rw [hv, mul_coeff_zero]⟩
          have hdvd_mf : (g.coeff 0).natAbs.minFac ∣ (f.coeff 0).natAbs :=
            (Nat.minFac_dvd _).trans (Int.natAbs_dvd_natAbs.mpr hc0_dvd)
          have hq1 : q ≤ (g.coeff 0).natAbs.minFac :=
            Nat.minFac_le_of_dvd hqg_prime.two_le hdvd_mf
          have hq2 : (g.coeff 0).natAbs.minFac ≤ (g.coeff 0).natAbs :=
            Nat.minFac_le (by omega)
          rw [abs_intCast_eq_natAbs]
          exact_mod_cast hq1.trans hq2
        have ht_mem_fac : ∀ u ∈ t, u ∈ fac := fun u hu ↦ by
          rw [ht]; exact Multiset.mem_cons_of_mem hu
        have ht_lt : ∀ u ∈ t, |(u.leadingCoeff : ℝ)| * (d : ℝ) ^ u.natDegree < |(u.coeff 0 : ℝ)| :=
          fun u hu ↦ by
            have hu_mem := ht_mem_fac u hu
            have hu_irr := UniqueFactorizationMonoid.irreducible_of_factor u hu_mem
            have hu_dvd := hprod_dvd u hu_mem
            have hu_deg := one_le_natDegree_of_isPrimitive_of_irreducible_dvd hf_prim hu_irr hu_dvd
            exact abs_leadingCoeff_mul_pow_lt_abs_coeff_zero hu_deg (by positivity) fun z hz ↦ by
              obtain ⟨v, hv⟩ := hu_dvd
              exact hroots z (by rw [hv, aeval_mul, hz, zero_mul])
        have ht_pos_lhs : ∀ u ∈ t, (0 : ℝ) < |(u.leadingCoeff : ℝ)| * (d : ℝ) ^ u.natDegree :=
          fun u hu ↦ by
            have hu_irr := UniqueFactorizationMonoid.irreducible_of_factor u (ht_mem_fac u hu)
            have hlc_pos : (0 : ℝ) < |(u.leadingCoeff : ℝ)| :=
              abs_pos.mpr (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hu_irr.ne_zero))
            exact mul_pos hlc_pos (pow_pos (by positivity) _)
        have hprod_lt : (t.map fun u ↦ |(u.leadingCoeff : ℝ)| * (d : ℝ) ^ u.natDegree).prod <
            (t.map fun u ↦ |(u.coeff 0 : ℝ)|).prod :=
          Multiset.prod_map_lt_prod_map ht_ne _ _ ht_pos_lhs ht_lt
        have hprod_split :
            (t.map fun u ↦ |(u.leadingCoeff : ℝ)| * (d : ℝ) ^ u.natDegree).prod =
              (t.map fun u ↦ |(u.leadingCoeff : ℝ)|).prod *
                (d : ℝ) ^ (t.map natDegree).sum :=
          prod_map_abs_lc_mul_pow (d : ℝ) t
        rw [hprod_split] at hprod_lt
        set Tlc : ℝ := (t.map fun u ↦ |(u.leadingCoeff : ℝ)|).prod
        set T0 : ℝ := (t.map fun u ↦ |(u.coeff 0 : ℝ)|).prod
        have hTlc_pos : 0 < Tlc := by
          refine Multiset.prod_pos fun x hx ↦ ?_
          rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
          have hu_irr := UniqueFactorizationMonoid.irreducible_of_factor u (ht_mem_fac u hu)
          exact abs_pos.mpr (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hu_irr.ne_zero))
        have hT0_nonneg : 0 ≤ T0 := Multiset.prod_nonneg fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩
          exact abs_nonneg _
        have hf0_prod : |(f.coeff 0 : ℝ)| = |(g.coeff 0 : ℝ)| * T0 := by
          have h1 : (|f.coeff 0| : ℝ) = (((fac.map fun u ↦ |u.coeff 0|).prod : ℤ) : ℝ) := by
            exact_mod_cast abs_coeff_zero_factors hf_ne
          rw [ht, Multiset.map_cons, Multiset.prod_cons, Int.cast_mul, Int.cast_abs,
            prod_map_abs_real_eq] at h1
          exact h1
        have hfm_prod : |(f.coeff m : ℝ)| = |(g.leadingCoeff : ℝ)| * Tlc := by
          have h1 : (|f.coeff m| : ℝ) = (((fac.map fun u ↦ |u.leadingCoeff|).prod : ℤ) : ℝ) := by
            have hlc : f.leadingCoeff = f.coeff m := by rw [leadingCoeff, hf_deg]
            exact_mod_cast hlc ▸ abs_leadingCoeff_factors hf_ne
          rw [ht, Multiset.map_cons, Multiset.prod_cons, Int.cast_mul, Int.cast_abs,
            prod_map_abs_real_eq] at h1
          exact h1
        have hf0_le : |(f.coeff 0 : ℝ)| ≤ (q : ℝ) * |(f.coeff m : ℝ)| := by
          rw [mul_comm]
          exact (div_le_iff₀ hq_pos).mp hq_le
        have hmul_lt : ((q : ℝ) * Tlc) * (d : ℝ) ^ (t.map natDegree).sum <
            ((q : ℝ) * Tlc) * |(g.leadingCoeff : ℝ)| := by
          calc ((q : ℝ) * Tlc) * (d : ℝ) ^ (t.map natDegree).sum
              = (q : ℝ) * (Tlc * (d : ℝ) ^ (t.map natDegree).sum) := by ring
            _ < (q : ℝ) * T0 := mul_lt_mul_of_pos_left hprod_lt hq_pos
            _ ≤ |(g.coeff 0 : ℝ)| * T0 := mul_le_mul_of_nonneg_right hq_le_g0 hT0_nonneg
            _ = |(f.coeff 0 : ℝ)| := hf0_prod.symm
            _ ≤ (q : ℝ) * |(f.coeff m : ℝ)| := hf0_le
            _ = ((q : ℝ) * Tlc) * |(g.leadingCoeff : ℝ)| := by rw [hfm_prod]; ring
        have hpow_lt : (d : ℝ) ^ (t.map natDegree).sum < |(g.leadingCoeff : ℝ)| :=
          lt_of_mul_lt_mul_left hmul_lt (mul_pos hq_pos hTlc_pos).le
        have ht_deg_pos : 1 ≤ (t.map natDegree).sum := by
          obtain ⟨u₀, hu₀⟩ := Multiset.exists_mem_of_ne_zero ht_ne
          obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hu₀
          have hu₀_deg : 1 ≤ u₀.natDegree :=
            one_le_natDegree_of_isPrimitive_of_irreducible_dvd hf_prim
              (UniqueFactorizationMonoid.irreducible_of_factor u₀ (ht_mem_fac u₀ hu₀))
              (hprod_dvd u₀ (ht_mem_fac u₀ hu₀))
          rw [ht', Multiset.map_cons, Multiset.sum_cons]
          omega
        have hdpow_t : (d : ℝ) ≤ (d : ℝ) ^ (t.map natDegree).sum :=
          le_self_pow₀ hd1 (Nat.ne_of_gt ht_deg_pos)
        have hd_lt_glc : d < g.leadingCoeff.natAbs := by
          have hreal : (d : ℝ) < |(g.leadingCoeff : ℝ)| := hdpow_t.trans_lt hpow_lt
          rw [abs_intCast_eq_natAbs] at hreal
          exact_mod_cast hreal
        have hglc_dvd : g.leadingCoeff.natAbs ∣ p ^ k * d :=
          hfm_nat ▸ Int.natAbs_dvd_natAbs.mpr (leadingCoeff_dvd_leadingCoeff hgdvd)
        by_contra hpnot
        have hcop : Nat.Coprime g.leadingCoeff.natAbs (p ^ k) := hp.coprime_pow_of_not_dvd hpnot
        have hdvd_d : g.leadingCoeff.natAbs ∣ d := hcop.dvd_of_dvd_mul_left hglc_dvd
        exact absurd (Nat.le_of_dvd hd hdvd_d) (by omega)
      have hle_k : fac.card ≤ k := by
        have hfac_prod : p ^ fac.card ∣ f.leadingCoeff.natAbs := by
          have hcast : f.leadingCoeff.natAbs = (fac.map fun g ↦ g.leadingCoeff.natAbs).prod :=
            natAbs_eq_prod_map_of_abs (abs_leadingCoeff_factors hf_ne)
          rw [hcast]
          exact card_factors_dvd_lc_of_forall_dvd fac hfac_dvd
        rw [hfm_nat] at hfac_prod
        have hcop : Nat.Coprime (p ^ fac.card) d := (hp.coprime_iff_not_dvd.mpr hpd).pow_left _
        have hpow_dvd : p ^ fac.card ∣ p ^ k := hcop.dvd_of_dvd_mul_right hfac_prod
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow_dvd
      have hle_j : fac.card ≤ j := by
        by_contra! hj_lt
        obtain ⟨L, hL⟩ := exists_list_of_multiset fac
        have hL_len : j < L.length := by
          rwa [← hL, Multiset.coe_card] at hj_lt
        have hL_dvd : ∀ g ∈ L, g ≠ 0 ∧ (p : ℤ) ∣ g.leadingCoeff := fun g hg ↦ by
          have hg_fac : g ∈ fac := hL ▸ Multiset.mem_coe.mpr hg
          have hgirr := UniqueFactorizationMonoid.irreducible_of_factor g hg_fac
          exact ⟨hgirr.ne_zero, Int.natCast_dvd.mpr (hfac_dvd g hg_fac)⟩
        have hprod_eq : L.prod = fac.prod := by rw [← hL, Multiset.prod_coe]
        have hL_deg : L.prod.natDegree = m := by
          rw [hprod_eq]
          rcases factors_prod_eq_or_neg hf_ne with heq | heq
          · rw [heq, hf_deg]
          · rw [heq, natDegree_neg, hf_deg]
        have hlt_deg : L.prod.natDegree < (m - j) + L.length := by
          rw [hL_deg]
          omega
        have hp_prod : (p : ℤ) ∣ L.prod.coeff (m - j) :=
          dvd_coeff_prod_of_forall_dvd_leadingCoeff L hL_dvd (m - j) hlt_deg
        rw [hprod_eq] at hp_prod
        rcases factors_prod_eq_or_neg hf_ne with heq | heq
        · exact hpj (heq ▸ hp_prod)
        · rw [heq, coeff_neg, dvd_neg] at hp_prod
          exact hpj hp_prod
      rw [irredFactorCount_def]
      exact le_min hle_k hle_j
  refine ⟨hle_min, fun h1 ↦ ?_⟩
  have hle1 : f.irredFactorCount ≤ 1 := by
    rcases h1 with rfl | rfl <;> omega
  exact irreducible_of_isPrimitive_of_irredFactorCount_le_one hf_prim hf_nu hle1

end DiskFactorizationTheorems

end Papers.arxiv_2311_15611
