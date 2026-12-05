module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran and K Vishnu Namboothiri,
   "Some asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2303.09363 (v1),
   https://arxiv.org/abs/2303.09363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums
public import Papers.arxiv_2303_09363.Background

/-!
# Correlation Estimates for Cohen–Ramanujan Sums (`arXiv:2303.09363v1`)

Finite-interval correlation bounds and asymptotic orthogonality estimates for Cohen–Ramanujan sums
$c_r^s(n)$ supporting the formalization of Arya Chandran and K Vishnu Namboothiri,
*Asymptotic formulas involving Cohen-Ramanujan expansions*
(`main.tex`, `arXiv:2303.09363v1`):

1. **Divisor-sum correlation and mean-square bounds**: via the Cohen–Kluyver representation and
   the Klee-totient divisor identity $\sum_{\delta \mid d} \Phi_s(\delta^s) = d^s$, proves the
   unshifted correlation bound
   $\lvert \sum_{n=1}^N c_r^s(n)\,c_k^s(n) \rvert \le N\,\tau_s(r^s)\,\tau_s(k^s)\,(r^s, k^s)_s$
   (`Papers.arxiv_2303_09363.abs_sum_Icc_cohenRamanujanSum_mul_le`,
   `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_le`) together with the unshifted and
   shifted mean-square estimates
   (`Papers.arxiv_2303_09363.sum_Icc_norm_cohenRamanujanSum_sq_le`,
   `Papers.arxiv_2303_09363.sum_Icc_norm_cohenRamanujanSum_shift_sq_le`).
2. **Shifted asymptotic orthogonality**: expanding both sums as exponential sums over $s$-coprime
   residues, isolating the diagonal integer-frequency contribution ($r = k$), and bounding the
   non-integer frequencies via Korobov's bound and nearest-integer symmetry on
   $\mathbb{Z} / [r^s, k^s]\mathbb{Z}$, proves the uniform explicit bound
   $\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) - \delta_{r,k}\,N\,c_r^s(h) \rVert \le
   3\,r^s k^s \log(r^s k^s)$
   (`Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le`), along with
   Big-$O$ wrappers
   (`Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO`,
   `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_one`,
   `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigOWith_uniform`,
   `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_uniform`).
3. **Cauchy–Schwarz shifted correlation bound**: combining Cauchy–Schwarz with the unshifted and
   shifted mean-square estimates yields
   $\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) \rVert \le
   N^{1/2}(N + h)^{1/2}(r^s k^s)^{1/2}\tau_s(r^s)\tau_s(k^s)$
   (`Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_le`).
4. **Klee-totient and divisor bound for $h \le N$**: expanding only the shifted factor via
   Cohen–Kluyver and applying $\lVert c_r^s(n) \rVert \le \Phi_s(r^s)$ inside the $n$-sum yields
   $\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) \rVert \le 2 N\,\Phi_s(r^s)\,\sigma_0(k)$
   (`Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul`,
   `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul`).
5. **Full-period orthogonality**: recalls the normalized orthogonality identity
   $r^{-s} \sum_{m=1}^{r^s} c_d^s(m)\,c_t^s(m) = \delta_{d,t}\,\Phi_s(d^s)$ for $d, t \mid r$
   (`Papers.arxiv_2303_09363.inv_pow_mul_sum_Icc_cohenRamanujanSum_mul`) from
   `PaperLib.NumberTheory.CohenRamanujan.Sums`.

## Main declarations

- `Papers.arxiv_2303_09363.abs_sum_Icc_cohenRamanujanSum_mul_le`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_le`,
  `Papers.arxiv_2303_09363.sum_Icc_norm_cohenRamanujanSum_sq_le`,
  `Papers.arxiv_2303_09363.sum_Icc_norm_cohenRamanujanSum_shift_sq_le`: divisor-sum correlation
  bound and unshifted/shifted mean-square estimates.
- `Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_one`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigOWith_uniform`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_uniform`: uniform
  shifted correlation asymptotic and Big-$O$ wrappers.
- `Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_le`: Cauchy–Schwarz shifted
  correlation bound.
- `Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul`: linear-in-$N$
  shifted correlation bound for $h \le N$.
- `Papers.arxiv_2303_09363.inv_pow_mul_sum_Icc_cohenRamanujanSum_mul`: normalized full-period
  orthogonality recall from `PaperLib.NumberTheory.CohenRamanujan.Sums`.

## Source correspondence

- `main.tex`, Lemma 3.1 (`\label{lem1}`, lines 200–224):
  `Papers.arxiv_2303_09363.abs_sum_Icc_cohenRamanujanSum_mul_le`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_le`.
- `main.tex`, Lemma 3.2 (`\label{lem2}`, lines 227–313):
  `Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_one`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigOWith_uniform`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_uniform`.
- `main.tex`, Lemma 3.3 (`\label{lem3}`, lines 314–359) and
  mean-square steps (lines 325–353):
  `Papers.arxiv_2303_09363.sum_Icc_norm_cohenRamanujanSum_sq_le`,
  `Papers.arxiv_2303_09363.sum_Icc_norm_cohenRamanujanSum_shift_sq_le`,
  `Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_le`.
- `main.tex`, Lemma 3.4 (`\label{lem4}`, lines 532–547):
  `Papers.arxiv_2303_09363.norm_sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul`,
  `Papers.arxiv_2303_09363.sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul`.
- `main.tex`, Section 3 orthogonality relation (lines 548–551):
  `Papers.arxiv_2303_09363.inv_pow_mul_sum_Icc_cohenRamanujanSum_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_09363

open Filter Finset PaperLib
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma Asymptotics

/-! ### Private Helpers -/

private lemma abs_moebius_le_one (m : ℕ) : |μ m| ≤ 1 := by
  have hsq : μ m ^ 2 ≤ 1 := by
    rw [ArithmeticFunction.moebius_sq]
    split_ifs <;> norm_num
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma eq_of_mul_pow_eq_of_genGcd {s d t a b : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (ha : Nat.genGcd s a (d ^ s) = 1) (hb : Nat.genGcd s b (t ^ s) = 1)
    (heq : a * t ^ s = b * d ^ s) : d = t := by
  have hds0 : d ^ s ≠ 0 := pow_ne_zero s (by omega)
  have hts0 : t ^ s ≠ 0 := pow_ne_zero s (by omega)
  set g := d.gcd t
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t hd
  set d' := d / g
  set t' := t / g
  have hcop : Nat.Coprime d' t' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d t)).symm
  have ht_eq : t = g * t' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d t)).symm
  have hcancel : a * t' ^ s = b * d' ^ s := by
    rw [hd_eq, ht_eq, mul_pow, mul_pow] at heq
    have hgs_pos : 0 < g ^ s := pow_pos hg_pos s
    exact Nat.eq_of_mul_eq_mul_left hgs_pos (by linear_combination heq)
  have hd'1 : d' = 1 := (Nat.pow_eq_one.mp (Nat.dvd_one.mp (ha ▸
    (Nat.pow_dvd_genGcd_iff hs (Or.inr hds0)).mpr
      ⟨(hcop.pow s s).dvd_of_dvd_mul_right (hcancel.symm ▸ dvd_mul_left (d' ^ s) b),
       pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d t)) s⟩))).resolve_right
    (by omega)
  have ht'1 : t' = 1 := (Nat.pow_eq_one.mp (Nat.dvd_one.mp (hb ▸
    (Nat.pow_dvd_genGcd_iff hs (Or.inr hts0)).mpr
      ⟨(hcop.symm.pow s s).dvd_of_dvd_mul_right (hcancel ▸ dvd_mul_left (t' ^ s) a),
       pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d t)) s⟩))).resolve_right
    (by omega)
  rw [hd_eq, ht_eq, hd'1, ht'1]

/-! ### Lemma 3.1: Divisor-Sum Correlation and Mean-Square Bounds -/

section DivisorCorrelation

private lemma sum_divisors_genGcd_pow_le {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s) ≤
      ArithmeticFunction.powDivisorCount s (r ^ s) *
        ArithmeticFunction.powDivisorCount s (k ^ s) *
        Nat.genGcd s (r ^ s) (k ^ s) := by
  have hr0 : r ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hgcd_pos : 1 ≤ r.gcd k := Nat.gcd_pos_of_pos_left k hr
  have hgcd0 : r.gcd k ≠ 0 := by omega
  have hexpand : ∀ d ∈ r.divisors, ∀ e ∈ k.divisors,
      Nat.genGcd s (d ^ s) (e ^ s) =
        ∑ δ ∈ (r.gcd k).divisors,
          if δ ∣ d ∧ δ ∣ e then ArithmeticFunction.kleeTotient s (δ ^ s) else 0 := by
    intro d hd e he
    have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
    have he_dvd : e ∣ k := Nat.dvd_of_mem_divisors he
    have hde_pos : 1 ≤ d.gcd e := Nat.gcd_pos_of_pos_left e (Nat.pos_of_mem_divisors hd)
    rw [Nat.genGcd_pow_eq_pow_gcd hs d e,
      ← ArithmeticFunction.sum_divisors_kleeTotient_pow hs hde_pos, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext δ
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    refine ⟨fun ⟨hδ, _⟩ ↦ ⟨⟨⟨hδ.1.trans hd_dvd, hδ.2.trans he_dvd⟩, hgcd0⟩, hδ⟩,
      fun ⟨_, hδ⟩ ↦ ⟨hδ, by omega⟩⟩
  calc
    ∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s)
      = ∑ d ∈ r.divisors, ∑ e ∈ k.divisors, ∑ δ ∈ (r.gcd k).divisors,
          if δ ∣ d ∧ δ ∣ e then ArithmeticFunction.kleeTotient s (δ ^ s) else 0 :=
        Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ hexpand d hd e he
    _ = ∑ d ∈ r.divisors, ∑ δ ∈ (r.gcd k).divisors, ∑ e ∈ k.divisors,
          if δ ∣ d ∧ δ ∣ e then ArithmeticFunction.kleeTotient s (δ ^ s) else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ δ ∈ (r.gcd k).divisors, ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          if δ ∣ d ∧ δ ∣ e then ArithmeticFunction.kleeTotient s (δ ^ s) else 0 :=
        Finset.sum_comm
    _ = ∑ δ ∈ (r.gcd k).divisors,
          (r.divisors.filter (δ ∣ ·)).card * (k.divisors.filter (δ ∣ ·)).card *
            ArithmeticFunction.kleeTotient s (δ ^ s) := by
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        have hsplit : ∀ d ∈ r.divisors, ∀ e ∈ k.divisors,
            (if δ ∣ d ∧ δ ∣ e then ArithmeticFunction.kleeTotient s (δ ^ s) else 0) =
              (if δ ∣ d then 1 else 0) * (if δ ∣ e then 1 else 0) *
                ArithmeticFunction.kleeTotient s (δ ^ s) := fun d _ e _ ↦ by
          by_cases hd : δ ∣ d <;> by_cases he : δ ∣ e <;> simp [hd, he]
        have hsum_d : ∀ d ∈ r.divisors,
            (∑ e ∈ k.divisors, (if δ ∣ d then 1 else 0) * (if δ ∣ e then 1 else 0) *
                ArithmeticFunction.kleeTotient s (δ ^ s)) =
              (if δ ∣ d then 1 else 0) * (k.divisors.filter (δ ∣ ·)).card *
                ArithmeticFunction.kleeTotient s (δ ^ s) := fun d _ ↦ by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.card_filter]
        rw [Finset.sum_congr rfl fun d hd ↦
              (Finset.sum_congr rfl fun e he ↦ hsplit d hd e he).trans (hsum_d d hd),
            ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.card_filter]
    _ ≤ ∑ δ ∈ (r.gcd k).divisors,
          ArithmeticFunction.powDivisorCount s (r ^ s) *
            ArithmeticFunction.powDivisorCount s (k ^ s) *
            ArithmeticFunction.kleeTotient s (δ ^ s) := by
        refine Finset.sum_le_sum fun δ hδ ↦ ?_
        have hδ_gcd : δ ∣ r.gcd k := Nat.dvd_of_mem_divisors hδ
        have hδr : δ ∣ r := hδ_gcd.trans (Nat.gcd_dvd_left r k)
        have hδk : δ ∣ k := hδ_gcd.trans (Nat.gcd_dvd_right r k)
        have hcard_le : ∀ {m : ℕ}, m ≠ 0 → δ ∣ m →
            (m.divisors.filter (δ ∣ ·)).card ≤ ArithmeticFunction.powDivisorCount s (m ^ s) := by
          intro m hm0 hδm
          have hpow_filt : m.divisors.filter (δ ∣ ·) =
              (m ^ s).divisors.filter fun l ↦ l ^ s ∣ m ^ s ∧ δ ^ s ∣ l ^ s := by
            ext l
            simp only [Finset.mem_filter, Nat.mem_divisors, Nat.pow_dvd_pow_iff (by omega : s ≠ 0)]
            refine ⟨fun ⟨⟨hlm, _⟩, hδl⟩ ↦ ⟨⟨hlm.trans (dvd_pow_self m (by omega)),
              pow_ne_zero s hm0⟩, hlm, hδl⟩, fun ⟨_, hlm, hδl⟩ ↦ ⟨⟨hlm, hm0⟩, hδl⟩⟩
          rw [hpow_filt, Nat.card_pow_divisors_filter_pow_dvd hs (pow_ne_zero s hm0)
            (pow_dvd_pow_of_dvd hδm s)]
          exact ArithmeticFunction.powDivisorCount_div_pow_le hs hδm
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (hcard_le hr0 hδr) (hcard_le hk0 hδk))
    _ = ArithmeticFunction.powDivisorCount s (r ^ s) *
          ArithmeticFunction.powDivisorCount s (k ^ s) *
          Nat.genGcd s (r ^ s) (k ^ s) := by
        rw [← Finset.mul_sum, ArithmeticFunction.sum_divisors_kleeTotient_pow hs hgcd_pos,
          Nat.genGcd_pow_eq_pow_gcd hs r k]

private lemma abs_sum_Icc_int_cohenRamanujanSum_mul_shift_le {s r k : ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 1 ≤ k) (N h : ℕ) :
    |∑ n ∈ Finset.Icc 1 N,
        Int.cohenRamanujanSum s r ((n + h : ℕ) : ℤ) *
          Int.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)| ≤
      ((N + h : ℕ) : ℤ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℤ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℤ) *
        (Nat.genGcd s (r ^ s) (k ^ s) : ℤ) := by
  have hr0 : r ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  have hexpand : ∀ n ∈ Finset.Icc 1 N,
      Int.cohenRamanujanSum s r ((n + h : ℕ) : ℤ) *
          Int.cohenRamanujanSum s k ((n + h : ℕ) : ℤ) =
        ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          if d ^ s ∣ n + h ∧ e ^ s ∣ n + h then
            μ (r / d) * μ (k / e) * ((d ^ s * e ^ s : ℕ) : ℤ)
          else 0 := by
    intro n _
    rw [Int.cohenRamanujanSum_def, ite_eq_right (by omega),
      Int.cohenRamanujanSum_def, ite_eq_right (by omega),
      Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Int.natCast_dvd_natCast]
    by_cases hd : d ^ s ∣ n + h <;> by_cases he : e ^ s ∣ n + h
    · simp only [hd, he, and_self, ↓reduceIte, Nat.cast_mul]; ring
    · simp [hd, he]
    · simp [hd, he]
    · simp [hd, he]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hcomm2 :
      (∑ d ∈ r.divisors, ∑ n ∈ Finset.Icc 1 N, ∑ e ∈ k.divisors,
          if d ^ s ∣ n + h ∧ e ^ s ∣ n + h then
            μ (r / d) * μ (k / e) * ((d ^ s * e ^ s : ℕ) : ℤ)
          else 0) =
        ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          μ (r / d) * μ (k / e) * ((d ^ s * e ^ s : ℕ) : ℤ) *
            (((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℤ) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcomm2]
  have hnat :
      ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          (d ^ s * e ^ s) * ((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card ≤
        (N + h) * (ArithmeticFunction.powDivisorCount s (r ^ s) *
          ArithmeticFunction.powDivisorCount s (k ^ s) *
          Nat.genGcd s (r ^ s) (k ^ s)) := by
    calc
      ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          (d ^ s * e ^ s) *
            ((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card
        ≤ ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
            (d ^ s * e ^ s) * ((N + h) / Nat.lcm (d ^ s) (e ^ s)) := by
          refine Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun e he ↦ ?_
          have hds1 : 1 ≤ d ^ s := Nat.one_le_pow s d (Nat.pos_of_mem_divisors hd)
          have hes1 : 1 ≤ e ^ s := Nat.one_le_pow s e (Nat.pos_of_mem_divisors he)
          exact Nat.mul_le_mul_left _ (Nat.card_Icc_add_dvd_and_dvd_le hds1 hes1)
      _ ≤ ∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s) * (N + h) := by
          refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
          rw [← Nat.genGcd_pow_mul_lcm hs d e, mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = (N + h) * ∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s) := by
          simp_rw [← Finset.sum_mul, mul_comm _ (N + h)]
      _ ≤ (N + h) * (ArithmeticFunction.powDivisorCount s (r ^ s) *
            ArithmeticFunction.powDivisorCount s (k ^ s) *
            Nat.genGcd s (r ^ s) (k ^ s)) :=
          Nat.mul_le_mul_left _ (sum_divisors_genGcd_pow_le hs hr hk)
  calc
    |∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
        μ (r / d) * μ (k / e) * ((d ^ s * e ^ s : ℕ) : ℤ) *
          (((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℤ)|
      ≤ ∑ d ∈ r.divisors, |∑ e ∈ k.divisors,
          μ (r / d) * μ (k / e) * ((d ^ s * e ^ s : ℕ) : ℤ) *
            (((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          |μ (r / d) * μ (k / e) * ((d ^ s * e ^ s : ℕ) : ℤ) *
            (((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℤ)| :=
        Finset.sum_le_sum fun d _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          (((d ^ s * e ^ s) * ((Finset.Icc 1 N).filter
            (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg (d ^ s * e ^ s)),
          abs_of_nonneg (Int.natCast_nonneg _)]
        have hmu : |μ (r / d)| * |μ (k / e)| ≤ 1 := by
          have h1 := abs_moebius_le_one (r / d)
          have h2 := abs_moebius_le_one (k / e)
          nlinarith [abs_nonneg (μ (r / d)), abs_nonneg (μ (k / e))]
        calc
          |μ (r / d)| * |μ (k / e)| * ((d ^ s * e ^ s : ℕ) : ℤ) *
              (((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℤ)
            ≤ 1 * ((d ^ s * e ^ s : ℕ) : ℤ) *
                (((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℤ) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ = (((d ^ s * e ^ s) * ((Finset.Icc 1 N).filter
                (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℕ) : ℤ) := by
              push_cast; ring
    _ ≤ ((N + h : ℕ) : ℤ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℤ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℤ) *
          (Nat.genGcd s (r ^ s) (k ^ s) : ℤ) := by
        have hcast :
            (∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
              (((d ^ s * e ^ s) * ((Finset.Icc 1 N).filter
                (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℕ) : ℤ)) =
              ((∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
                (d ^ s * e ^ s) * ((Finset.Icc 1 N).filter
                  (fun n ↦ d ^ s ∣ n + h ∧ e ^ s ∣ n + h)).card : ℕ) : ℤ) := by
          simp only [Nat.cast_sum]
        rw [hcast]
        exact_mod_cast (by simpa only [mul_assoc] using hnat)

/-- Upper bound for the norm of the unshifted correlation sum of two Cohen–Ramanujan sums:
for $1 \le s, r, k$ and $N \in \mathbb{N}$,
$\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n) \rVert \le N\,\tau_s(r^s)\,\tau_s(k^s)\,(r^s, k^s)_s$. -/
theorem abs_sum_Icc_cohenRamanujanSum_mul_le {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k n‖ ≤
      (N : ℝ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) *
        (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) := by
  have hsum :
      ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k n =
        ((∑ n ∈ Finset.Icc 1 N,
          Int.cohenRamanujanSum s r n * Int.cohenRamanujanSum s k n : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.cohenRamanujanSum_eq_int, Complex.cohenRamanujanSum_eq_int, Int.cast_mul]
  rw [hsum, Complex.norm_intCast]
  have hle := abs_sum_Icc_int_cohenRamanujanSum_mul_shift_le hs hr hk N 0
  simp only [add_zero] at hle
  exact_mod_cast hle

/-- Real-part (signed) upper bound for the unshifted correlation sum of two Cohen–Ramanujan sums:
for $1 \le s, r, k$ and $N \in \mathbb{N}$,
$\mathrm{Re}\bigl(\sum_{n=1}^N c_r^s(n)\,c_k^s(n)\bigr) \le
N\,\tau_s(r^s)\,\tau_s(k^s)\,(r^s, k^s)_s$. -/
theorem sum_Icc_cohenRamanujanSum_mul_le {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k n).re ≤
      (N : ℝ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) *
        (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) :=
  (Complex.re_le_norm _).trans (abs_sum_Icc_cohenRamanujanSum_mul_le hs hr hk N)

/-- Shifted mean-square upper bound for Cohen–Ramanujan sums: for $1 \le s, k$ and
$N, h \in \mathbb{N}$,
$\sum_{n=1}^N \lVert c_k^s(n + h) \rVert^2 \le (N + h)\,k^s\,\tau_s(k^s)^2$. -/
theorem sum_Icc_norm_cohenRamanujanSum_shift_sq_le {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (N h : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s k (n + h)‖ ^ 2 ≤
      ((N + h : ℕ) : ℝ) * (k ^ s : ℝ) *
        ((ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2) := by
  have hsum :
      ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s k (n + h)‖ ^ 2 =
        ((∑ n ∈ Finset.Icc 1 N,
          Int.cohenRamanujanSum s k ((n + h : ℕ) : ℤ) *
            Int.cohenRamanujanSum s k ((n + h : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show ((n : ℤ) + (h : ℤ)) = ((n + h : ℕ) : ℤ) by push_cast; rfl,
      Complex.cohenRamanujanSum_eq_int, Complex.norm_intCast, sq_abs, sq, ← Int.cast_mul]
  rw [hsum]
  have hle := (le_abs_self _).trans (abs_sum_Icc_int_cohenRamanujanSum_mul_shift_le hs hk hk N h)
  have hleR :
      ((∑ n ∈ Finset.Icc 1 N,
          Int.cohenRamanujanSum s k ((n + h : ℕ) : ℤ) *
            Int.cohenRamanujanSum s k ((n + h : ℕ) : ℤ) : ℤ) : ℝ) ≤
        ((N + h : ℕ) : ℝ) * (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) *
          (Nat.genGcd s (k ^ s) (k ^ s) : ℝ) := by
    exact_mod_cast hle
  have hgcd : (Nat.genGcd s (k ^ s) (k ^ s) : ℝ) = (k ^ s : ℝ) := by
    rw [Nat.genGcd_pow_eq_pow_gcd hs k k, Nat.gcd_self]
    push_cast
    rfl
  rw [hgcd] at hleR
  exact hleR.trans_eq (by ring)

/-- Mean-square upper bound for Cohen–Ramanujan sums: for $1 \le s, r$ and $N \in \mathbb{N}$,
$\sum_{n=1}^N \lVert c_r^s(n) \rVert^2 \le N\,r^s\,\tau_s(r^s)^2$. -/
theorem sum_Icc_norm_cohenRamanujanSum_sq_le {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s r n‖ ^ 2 ≤
      (N : ℝ) * (r ^ s : ℝ) * ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2) := by
  simpa using sum_Icc_norm_cohenRamanujanSum_shift_sq_le hs hr N 0

end DivisorCorrelation

/-! ### Lemma 3.2: Shifted Correlation Asymptotic with Explicit Logarithmic Remainder -/

section ShiftedAsymptotic

private noncomputable def pairFreq (s r k a b : ℕ) : ℝ :=
  (a : ℝ) / ((r ^ s : ℕ) : ℝ) + (b : ℝ) / ((k ^ s : ℕ) : ℝ)

private lemma expand_sum_Icc_cohenRamanujanSum_mul_shift {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (h : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h) =
      ∑ p ∈ ((Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1)) ×ˢ
            ((Finset.Icc 1 (k ^ s)).filter (Nat.genGcd s · (k ^ s) = 1)),
        CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * pairFreq s r k p.1 p.2) := by
  let Sr := (Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1)
  let Sk := (Finset.Icc 1 (k ^ s)).filter (Nat.genGcd s · (k ^ s) = 1)
  have hexp : ∀ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h) =
        ∑ p ∈ Sr ×ˢ Sk,
          CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
            CircleMethod.stdExp ((n : ℝ) * pairFreq s r k p.1 p.2) := by
    intro n _
    rw [Complex.cohenRamanujanSum_def, ite_eq_right (by omega),
      Complex.cohenRamanujanSum_def, ite_eq_right (by omega),
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
    congr 1
    dsimp [pairFreq]
    push_cast
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]

private lemma diag_case_of_distInt_pairFreq_eq_zero {s r k a b : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (ha : a ∈ (Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1))
    (hb : b ∈ (Finset.Icc 1 (k ^ s)).filter (Nat.genGcd s · (k ^ s) = 1))
    (hdist : Real.distInt (pairFreq s r k a b) = 0) :
    r = k ∧ b = (if r = 1 then 1 else r ^ s - a) := by
  rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
  obtain ⟨t, ht⟩ := Real.distInt_eq_zero_iff.mp hdist
  have ha1 : 0 < a := by omega
  have hb1 : 0 < b := by omega
  have hrs_pos : (0 : ℝ) < ((r ^ s : ℕ) : ℝ) := by positivity
  have hks_pos : (0 : ℝ) < ((k ^ s : ℕ) : ℝ) := by positivity
  have ha_pos : 0 < (a : ℝ) / ((r ^ s : ℕ) : ℝ) := by positivity
  have ha_le : (a : ℝ) / ((r ^ s : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hrs_pos).mpr (Nat.cast_le.mpr ha.1.2)
  have hb_pos : 0 < (b : ℝ) / ((k ^ s : ℕ) : ℝ) := by positivity
  have hb_le : (b : ℝ) / ((k ^ s : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hks_pos).mpr (Nat.cast_le.mpr hb.1.2)
  have ht_pos : (0 : ℤ) < t := by
    have : (0 : ℝ) < t := by rw [← ht]; dsimp [pairFreq]; linarith
    exact_mod_cast this
  have ht_le : t ≤ 2 := by
    have : (t : ℝ) ≤ 2 := by rw [← ht]; dsimp [pairFreq]; linarith
    exact_mod_cast this
  have ht12 : t = 1 ∨ t = 2 := by omega
  rcases ht12 with rfl | rfl
  · have hnat : a * k ^ s + b * r ^ s = r ^ s * k ^ s := by
      have hrs_ne : ((r ^ s : ℕ) : ℝ) ≠ 0 := hrs_pos.ne'
      have hks_ne : ((k ^ s : ℕ) : ℝ) ≠ 0 := hks_pos.ne'
      dsimp [pairFreq] at ht
      rw [Int.cast_one] at ht
      exact_mod_cast (by
        have hmul := congrArg (fun x ↦ x * ((r ^ s : ℕ) : ℝ) * ((k ^ s : ℕ) : ℝ)) ht
        field_simp at hmul
        linarith : (a : ℝ) * ((k ^ s : ℕ) : ℝ) + (b : ℝ) * ((r ^ s : ℕ) : ℝ) =
          ((r ^ s : ℕ) : ℝ) * ((k ^ s : ℕ) : ℝ))
    have hb_lt : b < k ^ s := by nlinarith [ha.1.1, show 1 ≤ k ^ s from Nat.one_le_pow s k hk]
    have hmul_eq : a * k ^ s = (k ^ s - b) * r ^ s := by zify [hb_lt.le]; linarith
    have hb'_gcd : Nat.genGcd s (k ^ s - b) (k ^ s) = 1 := by
      rw [Nat.genGcd_sub_pow_right hs hb.1.1 hb.1.2]
      exact hb.2
    obtain rfl := eq_of_mul_pow_eq_of_genGcd hs hr hk ha.2 hb'_gcd hmul_eq
    have hrs0 : 0 < r ^ s := Nat.one_le_pow s r hr
    have hab_eq : a + b = r ^ s := by nlinarith
    have hr1 : r ≠ 1 := by
      rintro rfl
      rw [one_pow] at hab_eq
      omega
    exact ⟨rfl, by rw [ite_eq_right hr1]; omega⟩
  · have ha_eq1 : (a : ℝ) / ((r ^ s : ℕ) : ℝ) = 1 := by
      dsimp [pairFreq] at ht; rw [Int.cast_ofNat] at ht; linarith
    have hb_eq1 : (b : ℝ) / ((k ^ s : ℕ) : ℝ) = 1 := by
      dsimp [pairFreq] at ht; rw [Int.cast_ofNat] at ht; linarith
    have ha_rs : a = r ^ s := by
      exact_mod_cast (div_eq_one_iff_eq hrs_pos.ne').mp ha_eq1
    have hb_ks : b = k ^ s := by
      exact_mod_cast (div_eq_one_iff_eq hks_pos.ne').mp hb_eq1
    have hrs1 : r ^ s = 1 := by
      have h1 := ha.2
      rw [ha_rs, Nat.genGcd_pow_eq_pow_gcd hs r r, Nat.gcd_self] at h1
      exact h1
    have hks1 : k ^ s = 1 := by
      have h1 := hb.2
      rw [hb_ks, Nat.genGcd_pow_eq_pow_gcd hs k k, Nat.gcd_self] at h1
      exact h1
    have hr1 : r = 1 := (Nat.pow_eq_one.mp hrs1).resolve_right (by omega)
    have hk1 : k = 1 := (Nat.pow_eq_one.mp hks1).resolve_right (by omega)
    subst hr1 hk1
    rw [one_pow] at hb_ks
    exact ⟨rfl, by simp [hb_ks]⟩

private lemma sum_diag_pairFreq_eq_zero {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (h : ℤ) (N : ℕ) :
    ∑ p ∈ (((Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1)) ×ˢ
            ((Finset.Icc 1 (k ^ s)).filter (Nat.genGcd s · (k ^ s) = 1))).filter
          (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) = 0),
        CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * pairFreq s r k p.1 p.2) =
      if r = k then (N : ℂ) * Complex.cohenRamanujanSum s r h else 0 := by
  let Sr := (Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1)
  let Sk := (Finset.Icc 1 (k ^ s)).filter (Nat.genGcd s · (k ^ s) = 1)
  by_cases hrk : r = k
  · subst hrk
    rw [ite_eq_left rfl, ← Complex.cohenRamanujanSum_neg_right s r h,
      Complex.cohenRamanujanSum_def, ite_eq_right (by omega), Finset.mul_sum]
    refine Finset.sum_nbij (fun p ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      dsimp only at heq
      have h1 := (diag_case_of_distInt_pairFreq_eq_zero hs hr hr hp₁.1.1 hp₁.1.2 hp₁.2).2
      have h2 := (diag_case_of_distInt_pairFreq_eq_zero hs hr hr hp₂.1.1 hp₂.1.2 hp₂.2).2
      ext
      · exact heq
      · rw [h1, h2, heq]
    · intro a ha
      rw [Finset.mem_coe] at ha
      have ha' := Finset.mem_filter.mp ha
      rw [Finset.mem_Icc] at ha'
      let b : ℕ := if r = 1 then 1 else r ^ s - a
      have hb_mem : b ∈ Sr := by
        by_cases hr1 : r = 1
        · subst hr1
          have ha1 : a = 1 := by rw [one_pow] at ha'; omega
          subst ha1
          simpa [Sr, b] using ha
        · have ha_lt : a < r ^ s := by
            rcases eq_or_lt_of_le ha'.1.2 with rfl | hlt
            · have hgcd := ha'.2
              rw [Nat.genGcd_pow_eq_pow_gcd hs r r, Nat.gcd_self] at hgcd
              exact absurd ((Nat.pow_eq_one.mp hgcd).resolve_right (by omega)) hr1
            · exact hlt
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · dsimp [b]; rw [ite_eq_right hr1]; omega
          · dsimp [b]; rw [ite_eq_right hr1]; omega
          · dsimp [b]; rw [ite_eq_right hr1]
            rw [Nat.genGcd_sub_pow_right hs ha'.1.1 ha'.1.2]
            exact ha'.2
      have hdist0 : Real.distInt (pairFreq s r r a b) = 0 := by
        by_cases hr1 : r = 1
        · subst hr1
          have ha1 : a = 1 := by rw [one_pow] at ha'; omega
          simp only [pairFreq, b, ha1, ite_eq_left rfl, one_pow, Nat.cast_one, div_one]
          rw [show (1 + 1 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.distInt_intCast]
        · have hrs_pos : ((r ^ s : ℕ) : ℝ) ≠ 0 := by positivity
          have hpair : pairFreq s r r a b = ((1 : ℤ) : ℝ) := by
            dsimp [pairFreq, b]
            rw [ite_eq_right hr1, Nat.cast_sub ha'.1.2]
            field_simp [hrs_pos]
            ring
          rw [hpair, Real.distInt_intCast]
      refine ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb_mem⟩, hdist0⟩), rfl⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨t, ht⟩ := Real.distInt_eq_zero_iff.mp hp.2
      have hinner : ∑ n ∈ Finset.Icc 1 N,
          CircleMethod.stdExp ((n : ℝ) * pairFreq s r r p.1 p.2) = (N : ℂ) := by
        have hterm : ∀ n ∈ Finset.Icc 1 N,
            CircleMethod.stdExp ((n : ℝ) * pairFreq s r r p.1 p.2) = 1 := fun n _ ↦ by
          rw [ht, ← Int.cast_natCast n, ← Int.cast_mul, CircleMethod.stdExp_intCast]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        simp
      have hb_eq := (diag_case_of_distInt_pairFreq_eq_zero hs hr hr hp.1.1 hp.1.2 hp.2).2
      have hexp :
          CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((r ^ s : ℕ) : ℝ)) =
            CircleMethod.stdExp (((-h : ℤ) : ℝ) * (p.1 : ℝ) / ((r ^ s : ℕ) : ℝ)) := by
        by_cases hr1 : r = 1
        · subst hr1
          have hp1 : p.1 = 1 := by
            have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1.1).1
            rw [one_pow] at this; omega
          rw [hb_eq, ite_eq_left rfl, hp1, one_pow]
          simp only [Nat.cast_one, mul_one, div_one]
          rw [CircleMethod.stdExp_intCast, CircleMethod.stdExp_intCast]
        · have hp1_le : p.1 ≤ r ^ s :=
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1.1).1).2
          have hrs_ne : ((r ^ s : ℕ) : ℝ) ≠ 0 := by positivity
          have hshift : (h : ℝ) * (p.2 : ℝ) / ((r ^ s : ℕ) : ℝ) =
              (((-h : ℤ) : ℝ) * (p.1 : ℝ) / ((r ^ s : ℕ) : ℝ)) + (h : ℝ) := by
            rw [hb_eq, ite_eq_right hr1, Nat.cast_sub hp1_le]
            push_cast
            field_simp [hrs_ne]
            ring
          rw [hshift, CircleMethod.stdExp_add_intCast]
      rw [hinner, hexp, mul_comm]
  · rw [ite_eq_right hrk]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact absurd (diag_case_of_distInt_pairFreq_eq_zero hs hr hk hp.1.1 hp.1.2 hp.2).1 hrk

private lemma nat_mod_eq_of_mul_mod_eq_of_coprime {a₁ a₂ m n : ℕ} (hcop : Nat.Coprime m n)
    (heq : (a₁ * m) % n = (a₂ * m) % n) : a₁ % n = a₂ % n := by
  have hmod_dvd : ∀ x y : ℕ, x ≤ y → (x * m) % n = (y * m) % n → x % n = y % n := by
    intro x y hxy hmod
    have hdvdz : (n : ℤ) ∣ (((y - x) * m : ℕ) : ℤ) := by
      refine ⟨((y * m / n : ℕ) : ℤ) - ((x * m / n : ℕ) : ℤ), ?_⟩
      have hx := Nat.div_add_mod (x * m) n
      have hy := Nat.div_add_mod (y * m) n
      zify [hxy]
      linarith
    have hdvd_mul : n ∣ (y - x) * m := Int.ofNat_dvd.mp hdvdz
    have hdvd : n ∣ y - x := hcop.symm.dvd_of_dvd_mul_right hdvd_mul
    obtain ⟨c, hc⟩ := hdvd
    have hy : y = x + n * c := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  rcases le_total a₁ a₂ with hle | hle
  · exact hmod_dvd a₁ a₂ hle heq
  · exact (hmod_dvd a₂ a₁ hle heq.symm).symm

private lemma card_mod_fiber_le {D A B : ℕ} (hA : 1 ≤ A) (hcop : Nat.Coprime A B) (t : ℕ) :
    (((Finset.Icc 1 (D * A)) ×ˢ (Finset.Icc 1 (D * B))).filter
      (fun p : ℕ × ℕ ↦ (p.1 * B + p.2 * A) % (D * A * B) = t)).card ≤ D := by
  conv_rhs => rw [← Finset.card_range D]
  refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 - 1) / A) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega)]
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    dsimp only at heq
    have hmod_L : (p₁.1 * B + p₁.2 * A) % (D * A * B) =
        (p₂.1 * B + p₂.2 * A) % (D * A * B) := hp₁.2.trans hp₂.2.symm
    have hA_dvd_L : A ∣ D * A * B := ⟨D * B, by ring⟩
    have hmod_A : (p₁.1 * B) % A = (p₂.1 * B) % A := by
      have h1 := congrArg (· % A) hmod_L
      rw [Nat.mod_mod_of_dvd _ hA_dvd_L, Nat.mod_mod_of_dvd _ hA_dvd_L] at h1
      have hdrop : ∀ x y : ℕ, (x * B + y * A) % A = (x * B) % A := fun x y ↦ by
        rw [add_comm, Nat.mul_add_mod_self_right]
      rwa [hdrop, hdrop] at h1
    have hp1_mod : p₁.1 % A = p₂.1 % A := nat_mod_eq_of_mul_mod_eq_of_coprime hcop.symm hmod_A
    have hp1_eq : p₁.1 = p₂.1 := by
      have hle_diff : ∀ x y : ℕ, 1 ≤ x → x ≤ y → (x - 1) / A = (y - 1) / A →
          x % A = y % A → x = y := by
        intro x y hx hxy hd hm
        have hdivx := Nat.div_add_mod (x - 1) A
        have hdivy := Nat.div_add_mod (y - 1) A
        rw [hd] at hdivx
        have hmx : (x - 1) % A < A := Nat.mod_lt _ (by omega)
        have hmy : (y - 1) % A < A := Nat.mod_lt _ (by omega)
        have hlt : y - x < A := by omega
        have hdvdz : (A : ℤ) ∣ ((y - x : ℕ) : ℤ) := by
          refine ⟨((y / A : ℕ) : ℤ) - ((x / A : ℕ) : ℤ), ?_⟩
          have hx' := Nat.div_add_mod x A
          have hy' := Nat.div_add_mod y A
          zify [hxy]
          linarith
        have hdvd : A ∣ y - x := Int.ofNat_dvd.mp hdvdz
        have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      rcases le_total p₁.1 p₂.1 with hle | hle
      · exact hle_diff p₁.1 p₂.1 hp₁.1.1.1 hle heq hp1_mod
      · exact (hle_diff p₂.1 p₁.1 hp₂.1.1.1 hle heq.symm hp1_mod.symm).symm
    have hp2_eq : p₁.2 = p₂.2 := by
      rw [hp1_eq] at hmod_L
      have hle_diff : ∀ y₁ y₂ : ℕ, 1 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ D * B →
          (p₂.1 * B + y₁ * A) % (D * A * B) = (p₂.1 * B + y₂ * A) % (D * A * B) →
            y₁ = y₂ := by
        intro y₁ y₂ hy₁ hy₁₂ hy₂ hm
        have hdvdz : ((D * A * B : ℕ) : ℤ) ∣ (((y₂ - y₁) * A : ℕ) : ℤ) := by
          refine ⟨(((p₂.1 * B + y₂ * A) / (D * A * B) : ℕ) : ℤ) -
              (((p₂.1 * B + y₁ * A) / (D * A * B) : ℕ) : ℤ), ?_⟩
          have hu1 := Nat.div_add_mod (p₂.1 * B + y₁ * A) (D * A * B)
          have hu2 := Nat.div_add_mod (p₂.1 * B + y₂ * A) (D * A * B)
          zify [hy₁₂]
          linarith
        have hdvd_L : D * A * B ∣ (y₂ - y₁) * A := Int.ofNat_dvd.mp hdvdz
        have hdvd_DB : D * B ∣ y₂ - y₁ := by
          rw [show D * A * B = (D * B) * A by ring] at hdvd_L
          exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < A)).mp hdvd_L
        have hz : y₂ - y₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_DB (by omega)
        omega
      rcases le_total p₁.2 p₂.2 with hle | hle
      · exact hle_diff p₁.2 p₂.2 hp₁.1.2.1 hle hp₂.1.2.2 hmod_L
      · exact (hle_diff p₂.2 p₁.2 hp₂.1.2.1 hle hp₁.1.2.2 hmod_L.symm).symm
    exact Prod.ext hp1_eq hp2_eq

private lemma distInt_nat_div_eq_of_two_mul_le {t L : ℕ} (hL : 1 ≤ L) (ht : 2 * t ≤ L) :
    Real.distInt ((t : ℝ) / (L : ℝ)) = (t : ℝ) / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < L := by positivity
  have hle : (t : ℝ) / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hL_pos two_pos]
    exact_mod_cast (by omega : t * 2 ≤ 1 * L)
  have ht_nonneg : 0 ≤ (t : ℝ) / (L : ℝ) := by positivity
  refine le_antisymm ?_ ?_
  · simpa [abs_of_nonneg ht_nonneg] using Real.distInt_le_abs_sub_int ((t : ℝ) / (L : ℝ)) 0
  · obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((t : ℝ) / (L : ℝ))
    rw [hm]
    rcases le_or_gt m 0 with hm0 | hm1
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      exact (by linarith : (t : ℝ) / (L : ℝ) ≤ (t : ℝ) / (L : ℝ) - m).trans (le_abs_self _)
    · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h1 : (t : ℝ) / (L : ℝ) ≤ -((t : ℝ) / (L : ℝ) - m) := by linarith
      exact h1.trans (neg_le_abs _)

private lemma sum_Icc_inv_two_distInt_le {L : ℕ} (hL : 2 ≤ L) :
    ∑ t ∈ Finset.Icc 1 (L - 1), 1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ))) ≤
      (L : ℝ) * ∑ u ∈ Finset.Icc 1 (L / 2), (1 / (u : ℝ)) := by
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < L := by positivity
  have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
  have hsplit_set : Finset.Icc 1 (L - 1) =
      Finset.Icc 1 (L / 2) ∪ Finset.Icc (L / 2 + 1) (L - 1) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (L / 2)) (Finset.Icc (L / 2 + 1) (L - 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_Icc] at ht1 ht2
    omega
  rw [hsplit_set, Finset.sum_union hdisj]
  have hsymm :
      ∑ t ∈ Finset.Icc (L / 2 + 1) (L - 1), 1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ))) ≤
        ∑ u ∈ Finset.Icc 1 (L / 2), 1 / (2 * Real.distInt ((u : ℝ) / (L : ℝ))) := by
    refine Finset.sum_le_sum_of_injOn (fun t ↦ L - t) ?_ ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
      dsimp only at heq
      omega
    · intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨t, ht, rfl⟩
      rw [Finset.mem_Icc] at ht ⊢
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      have heq_arg : (t : ℝ) / (L : ℝ) = -(((L - t : ℕ) : ℝ) / (L : ℝ)) + ((1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega : t ≤ L), Int.cast_one]
        field_simp [hL_ne]
        ring
      rw [heq_arg, Real.distInt_add_intCast, Real.distInt_neg]
    · intro u _ _
      exact div_nonneg zero_le_one (mul_nonneg zero_le_two (Real.distInt_nonneg _))
  have hle_two :
      ∑ t ∈ Finset.Icc 1 (L / 2), 1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ))) +
          ∑ t ∈ Finset.Icc (L / 2 + 1) (L - 1), 1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ))) ≤
        2 * ∑ u ∈ Finset.Icc 1 (L / 2), 1 / (2 * Real.distInt ((u : ℝ) / (L : ℝ))) := by
    linarith
  have heval :
      2 * ∑ u ∈ Finset.Icc 1 (L / 2), 1 / (2 * Real.distInt ((u : ℝ) / (L : ℝ))) =
        (L : ℝ) * ∑ u ∈ Finset.Icc 1 (L / 2), (1 / (u : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
    rw [distInt_nat_div_eq_of_two_mul_le hL1 (by omega : 2 * u ≤ L)]
    field_simp [hL_ne, hu_pos.ne']
  exact hle_two.trans_eq heval

/-- Uniform explicit asymptotic bound for the shifted correlation sum of two Cohen–Ramanujan sums:
for $1 \le s, r, k$, $h \in \mathbb{Z}$, and $N \in \mathbb{N}$,
$\bigl\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) - \delta_{r,k}\,N\,c_r^s(h) \bigr\rVert \le
3\,(r^s k^s)\,\log(r^s k^s)$. -/
theorem norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (h : ℤ) (N : ℕ) :
    ‖(∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)) -
      (if r = k then (N : ℂ) * Complex.cohenRamanujanSum s r h else 0)‖ ≤
      3 * ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by
  let Sr := (Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1)
  let Sk := (Finset.Icc 1 (k ^ s)).filter (Nat.genGcd s · (k ^ s) = 1)
  let F : ℕ × ℕ → ℂ := fun p ↦
    CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
      ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * pairFreq s r k p.1 p.2)
  have hsplit_sum :
      (∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)) -
        (if r = k then (N : ℂ) * Complex.cohenRamanujanSum s r h else 0) =
        ∑ p ∈ (Sr ×ˢ Sk).filter (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) ≠ 0), F p := by
    rw [expand_sum_Icc_cohenRamanujanSum_mul_shift hs hr hk h N,
      ← Finset.sum_filter_add_sum_filter_not (Sr ×ˢ Sk)
        (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) = 0),
      sum_diag_pairFreq_eq_zero hs hr hk h N, add_comm, add_sub_cancel_right]
  rw [hsplit_sum]
  by_cases hrk1 : r = 1 ∧ k = 1
  · rcases hrk1 with ⟨rfl, rfl⟩
    have hemp : (Sr ×ˢ Sk).filter (fun p ↦ Real.distInt (pairFreq s 1 1 p.1 p.2) ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rw [Finset.mem_product] at hp
      have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1
      have hp2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1
      rw [one_pow] at hp1 hp2
      have h1 : p.1 = 1 := by omega
      have h2 : p.2 = 1 := by omega
      simp only [pairFreq, h1, h2, one_pow, Nat.cast_one, div_one]
      rw [show (1 + 1 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.distInt_intCast]
      simp
    rw [hemp, Finset.sum_empty, norm_zero]
    simp
  · set d := r.gcd k
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k hr
    set r₁ := r / d
    set k₁ := k / d
    have hr_eq : r = d * r₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r k)).symm
    have hk_eq : k = d * k₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r k)).symm
    have hr₁_pos : 1 ≤ r₁ := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left r k)) hd_pos
    have hk₁_pos : 1 ≤ k₁ := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right r k)) hd_pos
    have hcop₁ : Nat.Coprime r₁ k₁ := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop_pow : Nat.Coprime (r₁ ^ s) (k₁ ^ s) := hcop₁.pow s s
    have hrs_eq : r ^ s = d ^ s * r₁ ^ s := by rw [hr_eq, mul_pow]
    have hks_eq : k ^ s = d ^ s * k₁ ^ s := by rw [hk_eq, mul_pow]
    set L := d ^ s * r₁ ^ s * k₁ ^ s
    have hds_pos : 1 ≤ d ^ s := Nat.one_le_pow s d hd_pos
    have hr₁s_pos : 1 ≤ r₁ ^ s := Nat.one_le_pow s r₁ hr₁_pos
    have hk₁s_pos : 1 ≤ k₁ ^ s := Nat.one_le_pow s k₁ hk₁_pos
    have hL_ge2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by
        have : 1 ≤ L := by dsimp [L]; exact Nat.mul_pos (Nat.mul_pos hds_pos hr₁s_pos) hk₁s_pos
        omega
      have hds1 : d ^ s = 1 := Nat.eq_one_of_mul_eq_one_right (by
        dsimp [L] at hL1; rw [mul_assoc] at hL1; exact hL1)
      have hrk_s1 : r₁ ^ s * k₁ ^ s = 1 := by
        dsimp [L] at hL1; rw [mul_assoc, hds1, one_mul] at hL1; exact hL1
      have hr₁s1 : r₁ ^ s = 1 := Nat.eq_one_of_mul_eq_one_right hrk_s1
      have hk₁s1 : k₁ ^ s = 1 := Nat.eq_one_of_mul_eq_one_left hrk_s1
      have hd1 : d = 1 := (Nat.pow_eq_one.mp hds1).resolve_right (by omega)
      have hr₁1 : r₁ = 1 := (Nat.pow_eq_one.mp hr₁s1).resolve_right (by omega)
      have hk₁1 : k₁ = 1 := (Nat.pow_eq_one.mp hk₁s1).resolve_right (by omega)
      exact hrk1 ⟨by rw [hr_eq, hd1, hr₁1, mul_one], by rw [hk_eq, hd1, hk₁1, mul_one]⟩
    have hds_L : d ^ s * L = r ^ s * k ^ s := by
      dsimp [L]; rw [hrs_eq, hks_eq]; ring
    have hL_le : L ≤ r ^ s * k ^ s := by
      rw [← hds_L]
      exact Nat.le_mul_of_pos_left L hds_pos
    let Q := ((Finset.Icc 1 (r ^ s)) ×ˢ (Finset.Icc 1 (k ^ s))).filter
      (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) ≠ 0)
    let f : ℕ × ℕ → ℕ := fun p ↦ (p.1 * k₁ ^ s + p.2 * r₁ ^ s) % L
    have hpair_mod : ∀ p : ℕ × ℕ,
        Real.distInt (pairFreq s r k p.1 p.2) = Real.distInt ((f p : ℝ) / (L : ℝ)) := by
      intro p
      have hL_ne : (L : ℝ) ≠ 0 := by positivity
      have hds_ne : ((d ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hr₁s_ne : ((r₁ ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hk₁s_ne : ((k₁ ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hdiv_add :
          pairFreq s r k p.1 p.2 =
            ((f p : ℝ) / (L : ℝ)) + (((p.1 * k₁ ^ s + p.2 * r₁ ^ s) / L : ℕ) : ℤ) := by
        have hnat : L * ((p.1 * k₁ ^ s + p.2 * r₁ ^ s) / L) + f p = p.1 * k₁ ^ s + p.2 * r₁ ^ s :=
          Nat.div_add_mod _ L
        have hreal : ((f p : ℝ) / (L : ℝ)) + (((p.1 * k₁ ^ s + p.2 * r₁ ^ s) / L : ℕ) : ℤ) =
            ((p.1 * k₁ ^ s + p.2 * r₁ ^ s : ℕ) : ℝ) / (L : ℝ) := by
          rw [Int.cast_natCast]
          conv_rhs => rw [← hnat]
          push_cast
          field_simp [hL_ne]
          ring
        rw [hreal]
        dsimp [pairFreq, L]
        rw [hrs_eq, hks_eq]
        push_cast
        field_simp [hds_ne, hr₁s_ne, hk₁s_ne]
      rw [hdiv_add, Real.distInt_add_intCast]
    have hsub : (Sr ×ˢ Sk).filter (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) ≠ 0) ⊆ Q := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨(Finset.mem_filter.mp hp.1.1).1, (Finset.mem_filter.mp hp.1.2).1⟩, hp.2⟩
    have hmaps : ∀ p ∈ Q, f p ∈ Finset.Icc 1 (L - 1) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hne0 : f p ≠ 0 := fun h0 ↦ by
        apply hp.2
        rw [hpair_mod p, h0]
        simp
      have hltL : f p < L := Nat.mod_lt _ (by omega)
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, by omega⟩
    have hbound1 :
        ‖∑ p ∈ (Sr ×ˢ Sk).filter (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) ≠ 0), F p‖ ≤
          ∑ p ∈ Q, 1 / (2 * Real.distInt (pairFreq s r k p.1 p.2)) := by
      calc
        ‖∑ p ∈ (Sr ×ˢ Sk).filter (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) ≠ 0), F p‖
          ≤ ∑ p ∈ (Sr ×ˢ Sk).filter (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) ≠ 0), ‖F p‖ :=
            norm_sum_le _ _
        _ ≤ ∑ p ∈ (Sr ×ˢ Sk).filter (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) ≠ 0),
              1 / (2 * Real.distInt (pairFreq s r k p.1 p.2)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [Finset.mem_filter] at hp
            dsimp [F]
            rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
            exact norm_sum_Icc_stdExp_le_inv_two_distInt N hp.2
        _ ≤ ∑ p ∈ Q, 1 / (2 * Real.distInt (pairFreq s r k p.1 p.2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              div_nonneg zero_le_one (mul_nonneg zero_le_two (Real.distInt_nonneg _))
    have hfiber :
        ∑ p ∈ Q, 1 / (2 * Real.distInt (pairFreq s r k p.1 p.2)) =
          ∑ t ∈ Finset.Icc 1 (L - 1),
            ((Q.filter (fun p ↦ f p = t)).card : ℝ) *
              (1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ)))) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun p ↦ 1 / (2 * Real.distInt (pairFreq s r k p.1 p.2)))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hcongr :
          ∑ p ∈ Q.filter (fun p ↦ f p = t), 1 / (2 * Real.distInt (pairFreq s r k p.1 p.2)) =
            ∑ _p ∈ Q.filter (fun p ↦ f p = t), 1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ))) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hpair_mod p, (Finset.mem_filter.mp hp).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_fiber : ∀ t : ℕ, (Q.filter (fun p ↦ f p = t)).card ≤ d ^ s := fun t ↦ by
      have hsub_t : Q.filter (fun p ↦ f p = t) ⊆
          ((Finset.Icc 1 (d ^ s * r₁ ^ s)) ×ˢ (Finset.Icc 1 (d ^ s * k₁ ^ s))).filter
            (fun p : ℕ × ℕ ↦ (p.1 * k₁ ^ s + p.2 * r₁ ^ s) % (d ^ s * r₁ ^ s * k₁ ^ s) = t) := by
        intro p hp
        simp only [Q, f, Finset.mem_filter, Finset.mem_product] at hp ⊢
        rw [hrs_eq, hks_eq] at hp
        exact ⟨hp.1.1, hp.2⟩
      exact (Finset.card_le_card hsub_t).trans
        (card_mod_fiber_le hr₁s_pos hcop_pow t)
    have hbound2 :
        ∑ t ∈ Finset.Icc 1 (L - 1),
            ((Q.filter (fun p ↦ f p = t)).card : ℝ) *
              (1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ)))) ≤
          ((r ^ s * k ^ s : ℕ) : ℝ) * ∑ u ∈ Finset.Icc 1 (L / 2), (1 / (u : ℝ)) := by
      calc
        ∑ t ∈ Finset.Icc 1 (L - 1),
            ((Q.filter (fun p ↦ f p = t)).card : ℝ) *
              (1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ))))
          ≤ ∑ t ∈ Finset.Icc 1 (L - 1),
              ((d ^ s : ℕ) : ℝ) * (1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ)))) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard_fiber t))
              (div_nonneg zero_le_one (mul_nonneg zero_le_two (Real.distInt_nonneg _)))
        _ = ((d ^ s : ℕ) : ℝ) *
              ∑ t ∈ Finset.Icc 1 (L - 1), 1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ))) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((d ^ s : ℕ) : ℝ) * ((L : ℝ) * ∑ u ∈ Finset.Icc 1 (L / 2), (1 / (u : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_two_distInt_le hL_ge2) (Nat.cast_nonneg _)
        _ = ((r ^ s * k ^ s : ℕ) : ℝ) * ∑ u ∈ Finset.Icc 1 (L / 2), (1 / (u : ℝ)) := by
            rw [← mul_assoc, ← Nat.cast_mul, hds_L]
    have hlog_bound :
        ∑ u ∈ Finset.Icc 1 (L / 2), (1 / (u : ℝ)) ≤
          3 * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by
      have hL2_pos : 1 ≤ L / 2 := Nat.div_pos hL_ge2 zero_lt_two
      have hharm := Real.sum_Icc_one_div_le_one_add_log hL2_pos
      have hL2_le : ((L / 2 : ℕ) : ℝ) ≤ ((r ^ s * k ^ s : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_le_self L 2).trans hL_le
      have hlog_mono : Real.log ((L / 2 : ℕ) : ℝ) ≤ Real.log ((r ^ s * k ^ s : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hL2_pos) hL2_le
      have hlog2 : (1 : ℝ) ≤ 2 * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by
        have h4 : (13 : ℝ) / 12 < Real.log 4 := Real.thirteen_div_twelve_lt_log_four
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        have hle_rk : (2 : ℝ) ≤ ((r ^ s * k ^ s : ℕ) : ℝ) := by
          exact_mod_cast hL_ge2.trans hL_le
        have hlog_rk : Real.log 2 ≤ Real.log ((r ^ s * k ^ s : ℕ) : ℝ) :=
          Real.log_le_log zero_lt_two hle_rk
        linarith
      linarith
    calc
      ‖∑ p ∈ (Sr ×ˢ Sk).filter (fun p ↦ Real.distInt (pairFreq s r k p.1 p.2) ≠ 0), F p‖
        ≤ ∑ p ∈ Q, 1 / (2 * Real.distInt (pairFreq s r k p.1 p.2)) := hbound1
      _ = ∑ t ∈ Finset.Icc 1 (L - 1),
            ((Q.filter (fun p ↦ f p = t)).card : ℝ) *
              (1 / (2 * Real.distInt ((t : ℝ) / (L : ℝ)))) := hfiber
      _ ≤ ((r ^ s * k ^ s : ℕ) : ℝ) * ∑ u ∈ Finset.Icc 1 (L / 2), (1 / (u : ℝ)) := hbound2
      _ ≤ ((r ^ s * k ^ s : ℕ) : ℝ) * (3 * Real.log ((r ^ s * k ^ s : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bound (Nat.cast_nonneg _)
      _ = 3 * ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by ring

/-- Big-$O$ wrapper for the shifted correlation remainder as $N \to \infty$ (with fixed
$s, r, k, h$), bounded by $O(r^s k^s \log(r^s k^s))$. -/
theorem sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (h : ℤ) :
    (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)) -
        (if r = k then (N : ℂ) * Complex.cohenRamanujanSum s r h else 0)) =O[atTop]
      (fun _ : ℕ ↦ ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3, Filter.Eventually.of_forall fun N ↦ ?_⟩
  have hge1 : (1 : ℝ) ≤ ((r ^ s * k ^ s : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.one_le_pow s r hr) (Nat.one_le_pow s k hk)
  have hnonneg : 0 ≤ ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) :=
    mul_nonneg (zero_le_one.trans hge1) (Real.log_nonneg hge1)
  rw [Real.norm_of_nonneg hnonneg, ← mul_assoc]
  exact norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le hs hr hk h N

/-- Big-$O(1)$ wrapper for the shifted correlation remainder as $N \to \infty$ (with fixed
$s, r, k, h$). -/
theorem sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_one {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (h : ℤ) :
    (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)) -
        (if r = k then (N : ℂ) * Complex.cohenRamanujanSum s r h else 0)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨3 * ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ),
      Filter.Eventually.of_forall fun N ↦ ?_⟩
  simpa using norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le hs hr hk h N

/-- Uniform `IsBigOWith 3` bound for the shifted correlation remainder over all $N \in \mathbb{N}$
and $1 \le r, k$. -/
theorem sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigOWith_uniform {s : ℕ} (hs : 1 ≤ s)
    (h : ℤ) :
    Asymptotics.IsBigOWith 3
      (atTop ×ˢ Filter.principal {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2})
      (fun q : ℕ × (ℕ × ℕ) ↦
        (∑ n ∈ Finset.Icc 1 q.1,
          Complex.cohenRamanujanSum s q.2.1 n *
            Complex.cohenRamanujanSum s q.2.2 (n + h)) -
          (if q.2.1 = q.2.2 then (q.1 : ℂ) * Complex.cohenRamanujanSum s q.2.1 h else 0))
      (fun q : ℕ × (ℕ × ℕ) ↦
        ((q.2.1 ^ s * q.2.2 ^ s : ℕ) : ℝ) *
          Real.log ((q.2.1 ^ s * q.2.2 ^ s : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigOWith_iff]
  refine ((Filter.Eventually.of_forall fun _ : ℕ ↦ trivial).prod_mk
    (Filter.eventually_principal.mpr fun p hp ↦ hp)).mono ?_
  · rintro ⟨N, r, k⟩ ⟨_, hr, hk⟩
    have hge1 : (1 : ℝ) ≤ ((r ^ s * k ^ s : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.one_le_pow s r hr) (Nat.one_le_pow s k hk)
    have hnonneg : 0 ≤ ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) :=
      mul_nonneg (zero_le_one.trans hge1) (Real.log_nonneg hge1)
    dsimp only
    rw [Real.norm_of_nonneg hnonneg, ← mul_assoc]
    exact norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le hs hr hk h N

/-- Uniform Big-$O$ bound for the shifted correlation remainder over $N \to \infty$ and
$1 \le r, k$. -/
theorem sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_uniform {s : ℕ} (hs : 1 ≤ s) (h : ℤ) :
    (fun q : ℕ × (ℕ × ℕ) ↦
        (∑ n ∈ Finset.Icc 1 q.1,
          Complex.cohenRamanujanSum s q.2.1 n *
            Complex.cohenRamanujanSum s q.2.2 (n + h)) -
          (if q.2.1 = q.2.2 then (q.1 : ℂ) * Complex.cohenRamanujanSum s q.2.1 h else 0)) =O[
        atTop ×ˢ Filter.principal {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2}]
      (fun q : ℕ × (ℕ × ℕ) ↦
        ((q.2.1 ^ s * q.2.2 ^ s : ℕ) : ℝ) *
          Real.log ((q.2.1 ^ s * q.2.2 ^ s : ℕ) : ℝ)) :=
  (sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigOWith_uniform hs h).isBigO

end ShiftedAsymptotic

/-! ### Lemma 3.3: Cauchy–Schwarz Shifted Correlation Bound -/

section CauchySchwarzCorrelation

/-- Cauchy–Schwarz shifted correlation bound: for $1 \le s, r, k$ and $N, h \in \mathbb{N}$,
$\bigl\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) \bigr\rVert \le
\sqrt{N}\,\sqrt{N + h}\,\sqrt{r^s k^s}\,\tau_s(r^s)\,\tau_s(k^s)$. -/
theorem norm_sum_Icc_cohenRamanujanSum_mul_shift_le {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (N h : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)‖ ≤
      Real.sqrt N * Real.sqrt (N + h) * Real.sqrt ((r ^ s * k ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) := by
  let B : ℝ :=
    Real.sqrt N * Real.sqrt (N + h) * Real.sqrt ((r ^ s * k ^ s : ℕ) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hnorm_le :
      ‖∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)‖ ≤
        ∑ n ∈ Finset.Icc 1 N,
          ‖Complex.cohenRamanujanSum s r n‖ * ‖Complex.cohenRamanujanSum s k (n + h)‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun n _ ↦ norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
    (fun n ↦ ‖Complex.cohenRamanujanSum s r n‖)
    (fun n ↦ ‖Complex.cohenRamanujanSum s k (n + h)‖)
  have hr_sq := sum_Icc_norm_cohenRamanujanSum_sq_le hs hr N
  have hk_sq := sum_Icc_norm_cohenRamanujanSum_shift_sq_le hs hk N h
  have hsq_le :
      (∑ n ∈ Finset.Icc 1 N,
          ‖Complex.cohenRamanujanSum s r n‖ * ‖Complex.cohenRamanujanSum s k (n + h)‖) ^ 2 ≤
        B ^ 2 := by
    have hmul := mul_le_mul hr_sq hk_sq
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have hB_sq :
        B ^ 2 =
          ((N : ℝ) * (r ^ s : ℝ) * ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2)) *
            (((N + h : ℕ) : ℝ) * (k ^ s : ℝ) *
              ((ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2)) := by
      dsimp [B]
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg N),
        Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Nat.cast_nonneg (r ^ s * k ^ s))]
      push_cast
      ring
    exact hcs.trans (hmul.trans_eq hB_sq.symm)
  have hsq_norm :
      ‖∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)‖ ^ 2 ≤
        B ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hsq_le
  exact le_of_sq_le_sq hsq_norm hB_nonneg

end CauchySchwarzCorrelation

/-! ### Lemma 3.4: Linear-in-$N$ Klee-Totient and Divisor Bound for $h \le N$ -/

section LinearShiftBound

/-- Linear-in-$N$ shifted correlation bound for $h \le N$: for $1 \le s, r, k$ and $h \le N$,
$\bigl\lVert \sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) \bigr\rVert \le
2 N\,\Phi_s(r^s)\,\sigma_0(k)$. -/
theorem norm_sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul {s r k h N : ℕ} (hs : 1 ≤ s)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hh : h ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)‖ ≤
      2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
        (ArithmeticFunction.sigma 0 k : ℝ) := by
  have hexpand :
      ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h) =
        ∑ d ∈ k.divisors, (μ (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
            Complex.cohenRamanujanSum s r n := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h) =
          ∑ d ∈ k.divisors,
            if d ^ s ∣ n + h then
              Complex.cohenRamanujanSum s r n * ((μ (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ))
            else 0 := fun n _ ↦ by
      rw [show ((n : ℤ) + (h : ℤ)) = ((n + h : ℕ) : ℤ) by push_cast; rfl,
        Complex.cohenRamanujanSum_eq_int s k ((n + h : ℕ) : ℤ),
        Int.cohenRamanujanSum_def, ite_eq_right (by omega),
        Int.cast_sum, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [Int.natCast_dvd_natCast]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [hexpand]
  calc
    ‖∑ d ∈ k.divisors, (μ (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
          Complex.cohenRamanujanSum s r n‖
      ≤ ∑ d ∈ k.divisors, ‖(μ (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
            Complex.cohenRamanujanSum s r n‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ k.divisors, 2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hds_pos : 1 ≤ d ^ s := Nat.one_le_pow s d hd_pos
        have hmu_le : |(μ (k / d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (k / d)
        have hcard_le : ((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card ≤
            (N + h) / d ^ s := by
          have hle := Nat.card_Icc_add_dvd_and_dvd_le (N := N) (h := h) hds_pos hds_pos
          simpa [Nat.lcm_self] using hle
        have hmul_le : d ^ s * ((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card ≤
            2 * N := by
          calc
            d ^ s * ((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card
              ≤ d ^ s * ((N + h) / d ^ s) := Nat.mul_le_mul_left _ hcard_le
            _ ≤ N + h := Nat.mul_div_le _ _
            _ ≤ 2 * N := by omega
        have hbound_r : ∀ n : ℕ, ‖Complex.cohenRamanujanSum s r n‖ ≤
            (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := fun n ↦ by
          rw [Complex.cohenRamanujanSum_def, ite_eq_right (by omega)]
          refine (norm_sum_le _ _).trans_eq ?_
          simp_rw [CircleMethod.norm_stdExp]
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ArithmeticFunction.kleeTotient_apply,
            ite_eq_right (by omega)]
        have hinner :
            ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
                Complex.cohenRamanujanSum s r n‖ ≤
              (((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card : ℝ) *
                (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
                ‖Complex.cohenRamanujanSum s r n‖
              ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
                  (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) :=
                Finset.sum_le_sum fun n _ ↦ hbound_r n
            _ = (((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card : ℝ) *
                  (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        calc
          ‖(μ (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
              ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
                Complex.cohenRamanujanSum s r n‖
            = ‖(μ (k / d) : ℂ)‖ * ‖((d ^ s : ℕ) : ℂ)‖ *
                ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
                  Complex.cohenRamanujanSum s r n‖ := by
              rw [norm_mul, norm_mul]
          _ = |(μ (k / d) : ℝ)| * ((d ^ s : ℕ) : ℝ) *
                ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
                  Complex.cohenRamanujanSum s r n‖ := by
              rw [Complex.norm_intCast, Complex.norm_natCast]
          _ ≤ 1 * ((d ^ s : ℕ) : ℝ) *
                ((((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card : ℝ) *
                  (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right hmu_le (Nat.cast_nonneg _))
                hinner (norm_nonneg _) (by positivity)
          _ = (((d ^ s * ((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card : ℕ) : ℝ)) *
                (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
              push_cast; ring
          _ ≤ ((2 * N : ℕ) : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmul_le) (Nat.cast_nonneg _)
          _ = 2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
              push_cast; ring
    _ = 2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
          (ArithmeticFunction.sigma 0 k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ArithmeticFunction.sigma_zero_apply]

/-- Real-part (signed) linear-in-$N$ shifted correlation bound for $h \le N$: for $1 \le s, r, k$
and $h \le N$,
$\mathrm{Re}\bigl(\sum_{n=1}^N c_r^s(n)\,c_k^s(n + h)\bigr) \le
2 N\,\Phi_s(r^s)\,\sigma_0(k)$. -/
theorem sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul {s r k h N : ℕ} (hs : 1 ≤ s)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hh : h ≤ N) :
    (∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)).re ≤
      2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
        (ArithmeticFunction.sigma 0 k : ℝ) :=
  (Complex.re_le_norm _).trans (norm_sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul hs hr hk hh)

end LinearShiftBound

/-! ### Full-Period Orthogonality Recall -/

section FullPeriodOrthogonality

/-- Normalized full-period orthogonality of Cohen–Ramanujan sums: for $1 \le s$, $1 \le r$, and
divisors $d \mid r$ and $t \mid r$,
$r^{-s} \sum_{m=1}^{r^s} c_d^s(m)\,c_t^s(m) = \delta_{d,t}\,\Phi_s(d^s)$. -/
theorem inv_pow_mul_sum_Icc_cohenRamanujanSum_mul {s r d t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hd : d ∣ r) (ht : t ∣ r) :
    ((r ^ s : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc 1 (r ^ s),
          Complex.cohenRamanujanSum s d m * Complex.cohenRamanujanSum s t m =
      if d = t then (ArithmeticFunction.kleeTotient s (d ^ s) : ℂ) else 0 :=
  Complex.inv_pow_mul_sum_Icc_cohenRamanujanSum_mul hs hr hd ht

end FullPeriodOrthogonality

end Papers.arxiv_2303_09363
