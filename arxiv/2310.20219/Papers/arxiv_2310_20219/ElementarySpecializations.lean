module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Bhatnagar, Archna Kumari, and Michael J. Schlosser, "An esoteric identity with many
parameters and other elliptic extensions of elementary identities", arXiv:2310.20219 (v1),
https://arxiv.org/abs/2310.20219. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_20219.ElementaryTelescoping

/-!
# Special Cases of Elementary Elliptic Telescoping Identities

Formalization in Lean 4 under standard Lean axioms of the three specialization subsections of
Section 2 (`\label{sec2}`, *"Elementary Examples"*) of Gaurav Bhatnagar, Archna Kumari, and
Michael J. Schlosser, *"An esoteric identity with many parameters and other elliptic extensions of
elementary identities"* (`arXiv:2310.20219v1`):

1. **Special cases of `\eqref{tel-c}`** (`main.tex` L524–581): `abq_odd_telescoping`,
   `aq_odd_telescoping`, `bq_odd_telescoping`, `Filter.Tendsto` limit derivations in $a, b \to 0,
   \infty$, and $q$-specializations `q_odd_telescoping_right`, `q_odd_telescoping_left`,
   `q_odd_telescoping_aq_one`, `q_odd_telescoping_bq_one`, `q_odd_telescoping_aq_self`,
   `q_odd_telescoping_bq_self`.
2. **Special cases of `\eqref{Elliptic-sumofeven}`** (`main.tex` L652–710): `abq_even_sum`,
   `aq_even_sum`, `bq_even_sum`, `Filter.Tendsto` limits, triangular $q$-sums
   `q_triangular_sum_right` and `q_triangular_sum_left`, and `q_even_sum_bq_one`,
   `q_even_sum_aq_self`, `q_even_sum_bq_self` (Item 5(a) `\label{warnaar-cubes}` is proved in
   `IndefiniteSums` as `Papers.arxiv_2310_20219.warnaar_q_cubes`).
3. **Special cases of `\eqref{m3rising2}`** (`main.tex` L775–826): `aq_m3_rising_sum`,
   `q_m3_rising_sum_zero`, `q_m3_rising_sum_one`, `q_m3_rising_sum_self`, `q_m3_rising_sum_q2_q`,
   `not_m3rising2_q2_qinv_printed`, and `m3rising2_q2_qinv`, with concrete rational/complex
   witnesses.

## Main declarations

* `Papers.arxiv_2310_20219.abq_odd_telescoping`, `Papers.arxiv_2310_20219.aq_odd_telescoping`,
  `Papers.arxiv_2310_20219.bq_odd_telescoping`,
  `Papers.arxiv_2310_20219.tendsto_abq_odd_telescoping_zero_right`,
  `Papers.arxiv_2310_20219.tendsto_abq_odd_telescoping_cobounded_right`,
  `Papers.arxiv_2310_20219.tendsto_abq_odd_telescoping_zero_left`,
  `Papers.arxiv_2310_20219.tendsto_abq_odd_telescoping_cobounded_left`
* `Papers.arxiv_2310_20219.q_odd_telescoping_right`,
  `Papers.arxiv_2310_20219.q_odd_telescoping_left`,
  `Papers.arxiv_2310_20219.q_odd_telescoping_aq_one`,
  `Papers.arxiv_2310_20219.q_odd_telescoping_bq_one`,
  `Papers.arxiv_2310_20219.q_odd_telescoping_aq_self`,
  `Papers.arxiv_2310_20219.q_odd_telescoping_bq_self`
* `Papers.arxiv_2310_20219.abq_even_sum`, `Papers.arxiv_2310_20219.aq_even_sum`,
  `Papers.arxiv_2310_20219.bq_even_sum`,
  `Papers.arxiv_2310_20219.tendsto_abq_even_sum_zero_right`,
  `Papers.arxiv_2310_20219.tendsto_abq_even_sum_cobounded_right`,
  `Papers.arxiv_2310_20219.tendsto_abq_even_sum_zero_left`,
  `Papers.arxiv_2310_20219.tendsto_abq_even_sum_cobounded_left`
* `Papers.arxiv_2310_20219.q_triangular_sum_right`,
  `Papers.arxiv_2310_20219.q_triangular_sum_left`, `Papers.arxiv_2310_20219.q_even_sum_bq_one`,
  `Papers.arxiv_2310_20219.q_even_sum_aq_self`, `Papers.arxiv_2310_20219.q_even_sum_bq_self`
* `Papers.arxiv_2310_20219.aq_m3_rising_sum`, `Papers.arxiv_2310_20219.q_m3_rising_sum_zero`,
  `Papers.arxiv_2310_20219.q_m3_rising_sum_one`, `Papers.arxiv_2310_20219.q_m3_rising_sum_self`,
  `Papers.arxiv_2310_20219.q_m3_rising_sum_q2_q`,
  `Papers.arxiv_2310_20219.not_m3rising2_q2_qinv_printed`,
  `Papers.arxiv_2310_20219.m3rising2_q2_qinv`
* `Papers.arxiv_2310_20219.abq_odd_telescoping_witness`,
  `Papers.arxiv_2310_20219.abq_even_sum_witness`,
  `Papers.arxiv_2310_20219.aq_m3_rising_sum_witness`,
  `Papers.arxiv_2310_20219.q_specializations_witness`

## Source correspondence

* `main.tex`:
  * `\label{tel-c-a-b}`, `\label{tel-c-b}` (`L530–546`): `abq_odd_telescoping`,
    `aq_odd_telescoping`, `bq_odd_telescoping`, `tendsto_abq_odd_*`.
  * Special cases of `\eqref{tel-c}`, Items 2–4 (`L553–579`):
    `q_odd_telescoping_right`, `q_odd_telescoping_left`, `q_odd_telescoping_aq_one`,
    `q_odd_telescoping_bq_one`, `q_odd_telescoping_aq_self`, `q_odd_telescoping_bq_self`.
  * `\label{even-a-b-q}`, `\label{even-b-q}` (`L655–670`) and Items 4–5
    (`L674–708`): `abq_even_sum`, `aq_even_sum`, `bq_even_sum`, `tendsto_abq_even_*`,
    `q_triangular_sum_right`, `q_triangular_sum_left`, `q_even_sum_bq_one`, `q_even_sum_aq_self`,
    `q_even_sum_bq_self`.
  * `\label{m3rising2a}` and Items 1–4 (`L779–817`): `aq_m3_rising_sum`, `q_m3_rising_sum_zero`,
    `q_m3_rising_sum_one`, `q_m3_rising_sum_self`, `q_m3_rising_sum_q2_q`,
    `not_m3rising2_q2_qinv_printed`, `m3rising2_q2_qinv`.

## Formalization Notes

* `main.tex` (`arXiv:2310.20219v1`, Section 2, `L814–817`):
  In the $q \mapsto q^2$, $a \to q^{-1}$ specialization of `\eqref{m3rising2a}`, the printed
  right-hand side ends with $[2n + 5]_q$ in place of $[2n + 4]_q$ (disproved at $n = 1, q = 2$ in
  `not_m3rising2_q2_qinv_printed` and repaired in `m3rising2_q2_qinv`).
-/

@[expose] public section

namespace Papers.arxiv_2310_20219

open PaperLib.EllipticHypergeometric

section Helpers

open scoped Topology

private lemma sum_Icc_one_eq_sum_range_es {A : Type*} [AddCommMonoid A] (g : ℕ → A) (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, g j = ∑ j ∈ Finset.range d, g (j + 1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos d), Finset.sum_range_succ, ih]

private lemma cpow_ne_zero_es {q : ℂ} (hq : q ≠ 0) (z : ℂ) : q ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hq)

private lemma mul_cpow_eq_es {a q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u + v = w) :
    a * q ^ u * q ^ v = a * q ^ w := by rw [mul_assoc, ← Complex.cpow_add u v hq, h]

private lemma mul_cpow_one_eq_es {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 1 = w) :
    a * q ^ u * q = a * q ^ w := by rw [mul_assoc, ← h, Complex.cpow_add u 1 hq, Complex.cpow_one]

private lemma mul_cpow_two_eq_es {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 2 = w) :
    a * q ^ u * q ^ 2 = a * q ^ w := by
  rw [mul_assoc, ← h, Complex.cpow_add u 2 hq, Complex.cpow_two]

private lemma mul_cpow_div_cpow_es {a b q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u - v = w) :
    a * q ^ u / (b * q ^ v) = a * q ^ w / b := by
  have hqu : q ^ u = q ^ w * q ^ v := by rw [← Complex.cpow_add w v hq, ← h, sub_add_cancel]
  rw [hqu, ← mul_assoc, mul_div_mul_right _ _ (cpow_ne_zero_es hq v)]

private lemma mul_cpow_mul_div_cpow_es {a b q : ℂ} (hq : q ≠ 0) {u t v w : ℂ}
    (h : u + t - v = w) : a * q ^ u * q ^ t / (b * q ^ v) = a * q ^ w / b := by
  rw [mul_cpow_eq_es hq rfl, mul_cpow_div_cpow_es hq h]

private lemma aqNumber_one_val {a q : ℂ} (hq1 : 1 - q ≠ 0) (haq1 : 1 - a * q ≠ 0) :
    aqNumber a q 1 = 1 := by
  rw [aqNumber_def, Complex.cpow_one, sub_self, Complex.cpow_zero, mul_one,
    div_self (mul_ne_zero hq1 haq1)]

private lemma bqNumber_one_val {b q : ℂ} (hq1 : 1 - q ≠ 0) (hbq2 : 1 - b * q ^ 2 ≠ 0) :
    bqNumber b q 1 = 1 := by
  rw [bqNumber_def, Complex.cpow_one, show (1 : ℂ) + 1 = 2 by norm_num, Complex.cpow_two,
    div_self (mul_ne_zero hq1 hbq2)]

private lemma tendsto_finset_sum_es {ι α : Type*} {f : ι → α → ℂ} {g : ι → ℂ}
    {l : Filter α} (s : Finset ι) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_mul_const_nhds_zero (c : ℂ) :
    Filter.Tendsto (fun a : ℂ ↦ a * c) (nhds 0) (nhds 0) := by
  have h1 : Filter.Tendsto (fun a : ℂ ↦ a) (nhds 0) (nhds 0) := Filter.tendsto_id
  have h2 : Filter.Tendsto (fun _ : ℂ ↦ c) (nhds 0) (nhds c) := tendsto_const_nhds
  simpa only [zero_mul] using h1.mul h2

private lemma tendsto_mul_const_nhdsWithin_zero {c : ℂ} (hc : c ≠ 0) :
    Filter.Tendsto (fun b : ℂ ↦ b * c) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhdsWithin 0 {(0 : ℂ)}ᶜ) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_mul_const_nhds_zero c).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hb ↦ mul_ne_zero hb hc)

private lemma tendsto_mul_const_cocompact {c : ℂ} (hc : c ≠ 0) :
    Filter.Tendsto (fun b : ℂ ↦ b * c) (Filter.cocompact ℂ) (Filter.cocompact ℂ) :=
  Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_mul_right_cobounded hc

private lemma qInt_two_eq {R : Type*} [CommRing R] (q : R) : QAnalogue.qInt q 2 = 1 + q := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]

private lemma qInt_three_eq {R : Type*} [CommRing R] (q : R) :
    QAnalogue.qInt q 3 = 1 + q + q ^ 2 := by rw [QAnalogue.qInt_succ, qInt_two_eq]

private lemma qInt_six_eq {R : Type*} [CommRing R] (q : R) :
    QAnalogue.qInt q 6 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_succ, qInt_three_eq]

private lemma pow_eq_qInt_mul_sub_one {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    q ^ k = QAnalogue.qInt q k * (q - 1) + 1 := by
  have h := QAnalogue.qInt_mul_sub_one q k
  linear_combination -h

private lemma qInt_add_const {R : Type*} [CommRing R] (q : R) (k m : ℕ) :
    QAnalogue.qInt q (k + m) =
      QAnalogue.qInt q k + (QAnalogue.qInt q k * (q - 1) + 1) * QAnalogue.qInt q m := by
  rw [QAnalogue.qInt_add, pow_eq_qInt_mul_sub_one]

private lemma qInt_two_mul_add {R : Type*} [CommRing R] (q : R) (k m : ℕ) :
    QAnalogue.qInt q (2 * k + m) =
      QAnalogue.qInt q k + (QAnalogue.qInt q k * (q - 1) + 1) *
        (QAnalogue.qInt q k + (QAnalogue.qInt q k * (q - 1) + 1) * QAnalogue.qInt q m) := by
  rw [show 2 * k + m = k + (k + m) by omega, qInt_add_const, qInt_add_const]

private lemma qInt_four_mul_add {R : Type*} [CommRing R] (q : R) (k m : ℕ) :
    QAnalogue.qInt q (4 * k + m) =
      QAnalogue.qInt q (2 * k + 0) +
        (QAnalogue.qInt q k * (q - 1) + 1) ^ 2 * QAnalogue.qInt q (2 * k + m) := by
  rw [show 4 * k + m = 2 * k + (2 * k + m) by omega, QAnalogue.qInt_add, pow_mul',
    pow_eq_qInt_mul_sub_one q k, add_zero]

private lemma sum_range_pow_shift {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.range (n + 1), q ^ (c * (n + 1 - k)) * f k =
      q ^ c * ∑ k ∈ Finset.range (n + 1), q ^ (c * (n - k)) * f k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - k = 1 + (n - k) := by omega
  rw [h1, mul_add, mul_one, pow_add, mul_assoc]

private lemma sum_Icc_pow_shift {A : Type*} [CommSemiring A] (q : A) (c n : ℕ) (f : ℕ → A) :
    ∑ k ∈ Finset.Icc 1 n, q ^ (c * (n + 1 - k)) * f k =
      q ^ c * ∑ k ∈ Finset.Icc 1 n, q ^ (c * (n - k)) * f k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have h1 : n + 1 - k = 1 + (n - k) := by omega
  rw [h1, mul_add, mul_one, pow_add, mul_assoc]

end Helpers

/-! ### Special cases of `\eqref{tel-c}` (`main.tex` L524–581) -/

section OddTelescopingSpecialCases

open scoped Topology

/-- **$a,b;q$-analogue of the elliptic odd-sum identity** (`\label{tel-c-a-b}`, $p = 0$):
$\sum_{k=0}^n W_{a,b;q}(k)([k+1]_{a,b;q}[2]_{a q^{2k}, b q^k; q} - 1) =
W_{a,b;q}(1)[n+1]_{a,b;q}[n+1]_{a q^2, b q; q}$. -/
theorem abq_odd_telescoping {a b q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (haq3 : 1 - a * q ^ 3 ≠ 0) (n : ℕ)
    (hk : ∀ k ≤ n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0 ∧
      1 - a * q ^ ((k : ℂ) - 1) / b ≠ 0 ∧
      1 - a * q ^ (k : ℂ) / b ≠ 0 ∧
      1 - a * q ^ ((k : ℂ) + 1) / b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), abqWeight a b q (k : ℂ) *
        (abqNumber a b q ((k : ℂ) + 1) *
          abqNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q 2 - 1) =
      abqWeight a b q 1 * abqNumber a b q ((n : ℂ) + 1) *
        abqNumber (a * q ^ 2) (b * q) q ((n : ℂ) + 1) := by
  simp only [← ellipticNumber_zero_nome, ← ellipticWeight_zero_nome]
  refine elliptic_odd_telescoping (by norm_num) ha hb hq
    (by simpa [theta_zero_left] using hq1) (by simpa [theta_zero_left] using haq3) n ?_
  intro k hkn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk k hkn
  exact ⟨by simpa [theta_zero_left] using h1,
    by simpa [theta_zero_left] using h2,
    by simpa [theta_zero_left] using h3,
    by simpa [theta_zero_left] using h4,
    by simpa [theta_zero_left] using h5,
    by simpa [theta_zero_left] using h6,
    by simpa [theta_zero_left] using h7⟩

/-- **$a;q$-analogue of the elliptic odd-sum identity**:
$\sum_{k=0}^n W_{a;q}(k)([k+1]_{a;q}[2]_{a q^{2k}; q} - 1) =
W_{a;q}(1)[n+1]_{a;q}[n+1]_{a q^2; q}$. -/
theorem aq_odd_telescoping {a q : ℂ} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0)
    (haq3 : 1 - a * q ^ 3 ≠ 0) (n : ℕ)
    (hk : ∀ k ≤ n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), aqWeight a q (k : ℂ) *
        (aqNumber a q ((k : ℂ) + 1) * aqNumber (a * q ^ (2 * (k : ℂ))) q 2 - 1) =
      aqWeight a q 1 * aqNumber a q ((n : ℂ) + 1) * aqNumber (a * q ^ 2) q ((n : ℂ) + 1) := by
  have haq1 : 1 - a * q ≠ 0 := by simpa [Complex.cpow_one] using hk 0 (Nat.zero_le n)
  let u : ℕ → ℂ := fun m ↦ aqNumber a q (m : ℂ) * aqNumber (a * q ^ 2) q (m : ℂ)
  have hcongr : ∑ k ∈ Finset.range (n + 1), aqWeight a q (k : ℂ) *
          (aqNumber a q ((k : ℂ) + 1) * aqNumber (a * q ^ (2 * (k : ℂ))) q 2 - 1) =
        ∑ k ∈ Finset.range (n + 1), aqWeight a q 1 * (u (k + 1) - u k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hak1 := hk k hkn
    have hquad := aqNumber_quad_rel (a := a) hq 1 (k : ℂ) (k : ℂ) hak1
    rw [show (2 : ℂ) * 1 + 2 * (k : ℂ) - 2 * (k : ℂ) = 2 by ring, Complex.cpow_two,
      show (1 : ℂ) + (k : ℂ) - (k : ℂ) = 1 by ring,
      aqNumber_one_val hq1 haq1,
      aqNumber_one_val hq1 (by rwa [mul_cpow_one_eq_es hq rfl]), one_mul, one_mul] at hquad
    have hadd := aqNumber_add (a := a * q ^ 2) hq ((k : ℂ) - 1) 2
      (by rwa [show a * q ^ 2 = a * q ^ (2 : ℂ) by rw [Complex.cpow_two],
        mul_cpow_eq_es hq (by ring : (2 : ℂ) + (2 * ((k : ℂ) - 1) + 1) = 2 * (k : ℂ) + 1)])
    rw [show (k : ℂ) - 1 + 2 = (k : ℂ) + 1 by ring,
      show a * q ^ 2 * q ^ (2 * ((k : ℂ) - 1)) = a * q ^ (2 * (k : ℂ)) by
        rw [show a * q ^ 2 = a * q ^ (2 : ℂ) by rw [Complex.cpow_two],
          mul_cpow_eq_es hq (by ring : (2 : ℂ) + 2 * ((k : ℂ) - 1) = 2 * (k : ℂ))]] at hadd
    have hw := aqWeight_add (a := a) hq 1 ((k : ℂ) - 1)
      (by rwa [show (2 : ℂ) * 1 + 1 = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast])
    rw [show (1 : ℂ) + ((k : ℂ) - 1) = (k : ℂ) by ring,
      show (2 : ℂ) * 1 = 2 by norm_num, Complex.cpow_two] at hw
    simp only [u, Nat.cast_add, Nat.cast_one]
    rw [hw, hadd, ← hquad]
    ring
  rw [hcongr, ← Finset.mul_sum, Finset.sum_range_sub]
  simp only [u, Nat.cast_zero, aqNumber_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one,
    mul_assoc]

/-- **$(b;q)$-analogue of the elliptic odd-sum identity**:
$\sum_{k=0}^n W_{(b;q)}(k)([k+1]_{(b;q)}[2]_{(b q^k; q)} - 1) =
W_{(b;q)}(1)[n+1]_{(b;q)}[n+1]_{(b q; q)}$. -/
theorem bq_odd_telescoping {b q : ℂ} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) (n : ℕ)
    (hk : ∀ k ≤ n, 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), bqWeight b q (k : ℂ) *
        (bqNumber b q ((k : ℂ) + 1) * bqNumber (b * q ^ (k : ℂ)) q 2 - 1) =
      bqWeight b q 1 * bqNumber b q ((n : ℂ) + 1) * bqNumber (b * q) q ((n : ℂ) + 1) := by
  obtain ⟨hbq1_0, hbq2_0, hbq3_0⟩ := hk 0 (Nat.zero_le n)
  have hbq1 : 1 - b * q ≠ 0 := by simpa [Complex.cpow_one] using hbq1_0
  have hbq2 : 1 - b * q ^ 2 ≠ 0 := by simpa [Complex.cpow_two] using hbq2_0
  have hbq3 : 1 - b * q ^ 3 ≠ 0 := by
    rwa [Nat.cast_zero, zero_add, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast] at hbq3_0
  let u : ℕ → ℂ := fun m ↦ bqNumber b q (m : ℂ) * bqNumber (b * q) q (m : ℂ)
  have hcongr : ∑ k ∈ Finset.range (n + 1), bqWeight b q (k : ℂ) *
          (bqNumber b q ((k : ℂ) + 1) * bqNumber (b * q ^ (k : ℂ)) q 2 - 1) =
        ∑ k ∈ Finset.range (n + 1), bqWeight b q 1 * (u (k + 1) - u k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    obtain ⟨hbk1, hbk2, hbk3⟩ := hk k hkn
    have hquad := bqNumber_quad_rel (b := b) hq 1 (k : ℂ) (k : ℂ)
      (by rwa [show (1 : ℂ) + (k : ℂ) - (k : ℂ) + 1 = 2 by ring, Complex.cpow_two]) hbk2
    rw [show (1 : ℂ) + (k : ℂ) - (k : ℂ) = 1 by ring,
      bqNumber_one_val hq1 hbq2,
      bqNumber_one_val hq1 (by rwa [mul_cpow_two_eq_es hq rfl]), one_mul, one_mul] at hquad
    have hb1 : b * q = b * q ^ (1 : ℂ) := by rw [Complex.cpow_one]
    rw [← hb1] at hquad
    have hadd := bqNumber_add (b := b * q) hq ((k : ℂ) - 1) 2
      (by rwa [hb1, mul_cpow_eq_es hq (by ring : (1 : ℂ) + ((k : ℂ) - 1 + 1) = (k : ℂ) + 1)])
      (by rwa [hb1, mul_cpow_eq_es hq (by ring : (1 : ℂ) + ((k : ℂ) - 1 + 2) = (k : ℂ) + 2)])
      (by rwa [hb1, mul_cpow_eq_es hq (by ring : (1 : ℂ) + ((k : ℂ) - 1 + 2 + 1) = (k : ℂ) + 3)])
    rw [show (k : ℂ) - 1 + 2 = (k : ℂ) + 1 by ring,
      show b * q * q ^ ((k : ℂ) - 1) = b * q ^ (k : ℂ) by
        rw [hb1, mul_cpow_eq_es hq (by ring : (1 : ℂ) + ((k : ℂ) - 1) = (k : ℂ))]] at hadd
    have hw := bqWeight_add (b := b) hq 1 ((k : ℂ) - 1)
      (by rwa [show (1 : ℂ) + 1 = 2 by norm_num, Complex.cpow_two])
      (by rwa [show (1 : ℂ) + 2 = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast])
    rw [show (1 : ℂ) + ((k : ℂ) - 1) = (k : ℂ) by ring, Complex.cpow_one] at hw
    simp only [u, Nat.cast_add, Nat.cast_one]
    rw [hw, hadd, ← hquad]
    ring
  rw [hcongr, ← Finset.mul_sum, Finset.sum_range_sub]
  simp only [u, Nat.cast_zero, bqNumber_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one,
    mul_assoc]

/-- Limit degeneration $b \to 0$ ($b \ne 0$) of `\eqref{tel-c-a-b}` to `\eqref{tel-c-a}`. -/
theorem tendsto_abq_odd_telescoping_zero_right {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (haq3 : 1 - a * q ^ 3 ≠ 0) (n : ℕ)
    (hk : ∀ k ≤ n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0) :
    Filter.Tendsto
        (fun b ↦ ∑ k ∈ Finset.range (n + 1), abqWeight a b q (k : ℂ) *
          (abqNumber a b q ((k : ℂ) + 1) *
            abqNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q 2 - 1))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ)
        (nhds (∑ k ∈ Finset.range (n + 1), aqWeight a q (k : ℂ) *
          (aqNumber a q ((k : ℂ) + 1) * aqNumber (a * q ^ (2 * (k : ℂ))) q 2 - 1))) ∧
      Filter.Tendsto
        (fun b ↦ abqWeight a b q 1 * abqNumber a b q ((n : ℂ) + 1) *
          abqNumber (a * q ^ 2) (b * q) q ((n : ℂ) + 1))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ)
        (nhds (aqWeight a q 1 * aqNumber a q ((n : ℂ) + 1) *
          aqNumber (a * q ^ 2) q ((n : ℂ) + 1))) := by
  have haq1 : 1 - a * q ≠ 0 := by simpa [Complex.cpow_one] using hk 0 (Nat.zero_le n)
  have ha2 : a * q ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hq)
  have haq3' : 1 - a * q ^ 2 * q ≠ 0 := by
    rwa [show a * q ^ 2 * q = a * q ^ 3 by ring]
  refine ⟨tendsto_finset_sum_es _ fun k hkr ↦ ?_, ?_⟩
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hak : a * q ^ (2 * (k : ℂ)) ≠ 0 := mul_ne_zero ha (cpow_ne_zero_es hq _)
    have hak1 : 1 - a * q ^ (2 * (k : ℂ)) * q ≠ 0 := by
      rw [mul_cpow_one_eq_es hq rfl]; exact hk k hkn
    exact (tendsto_abqWeight_zero_right ha hq haq1 (k : ℂ)).mul
      (((tendsto_abqNumber_zero_right ha hq hq1 haq1 ((k : ℂ) + 1)).mul
        ((tendsto_abqNumber_zero_right hak hq hq1 hak1 2).comp
          (tendsto_mul_const_nhdsWithin_zero (cpow_ne_zero_es hq _)))).sub tendsto_const_nhds)
  · exact ((tendsto_abqWeight_zero_right ha hq haq1 1).mul
      (tendsto_abqNumber_zero_right ha hq hq1 haq1 ((n : ℂ) + 1))).mul
      ((tendsto_abqNumber_zero_right ha2 hq hq1 haq3' ((n : ℂ) + 1)).comp
        (tendsto_mul_const_nhdsWithin_zero hq))

/-- Limit degeneration $b \to \infty$ of `\eqref{tel-c-a-b}` to `\eqref{tel-c-a}`. -/
theorem tendsto_abq_odd_telescoping_cobounded_right {a q : ℂ} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0)
    (haq3 : 1 - a * q ^ 3 ≠ 0) (n : ℕ) (hk : ∀ k ≤ n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0) :
    Filter.Tendsto
        (fun b ↦ ∑ k ∈ Finset.range (n + 1), abqWeight a b q (k : ℂ) *
          (abqNumber a b q ((k : ℂ) + 1) *
            abqNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q 2 - 1))
        (Filter.cocompact ℂ)
        (nhds (∑ k ∈ Finset.range (n + 1), aqWeight a q (k : ℂ) *
          (aqNumber a q ((k : ℂ) + 1) * aqNumber (a * q ^ (2 * (k : ℂ))) q 2 - 1))) ∧
      Filter.Tendsto
        (fun b ↦ abqWeight a b q 1 * abqNumber a b q ((n : ℂ) + 1) *
          abqNumber (a * q ^ 2) (b * q) q ((n : ℂ) + 1))
        (Filter.cocompact ℂ)
        (nhds (aqWeight a q 1 * aqNumber a q ((n : ℂ) + 1) *
          aqNumber (a * q ^ 2) q ((n : ℂ) + 1))) := by
  have haq1 : 1 - a * q ≠ 0 := by simpa [Complex.cpow_one] using hk 0 (Nat.zero_le n)
  have haq3' : 1 - a * q ^ 2 * q ≠ 0 := by
    rwa [show a * q ^ 2 * q = a * q ^ 3 by ring]
  refine ⟨tendsto_finset_sum_es _ fun k hkr ↦ ?_, ?_⟩
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hak1 : 1 - a * q ^ (2 * (k : ℂ)) * q ≠ 0 := by
      rw [mul_cpow_one_eq_es hq rfl]; exact hk k hkn
    exact (tendsto_abqWeight_cobounded_right hq haq1 (k : ℂ)).mul
      (((tendsto_abqNumber_cobounded_right hq hq1 haq1 ((k : ℂ) + 1)).mul
        ((tendsto_abqNumber_cobounded_right hq hq1 hak1 2).comp
          (tendsto_mul_const_cocompact (cpow_ne_zero_es hq _)))).sub tendsto_const_nhds)
  · exact ((tendsto_abqWeight_cobounded_right hq haq1 1).mul
      (tendsto_abqNumber_cobounded_right hq hq1 haq1 ((n : ℂ) + 1))).mul
      ((tendsto_abqNumber_cobounded_right hq hq1 haq3' ((n : ℂ) + 1)).comp
        (tendsto_mul_const_cocompact hq))

/-- Limit degeneration $a \to 0$ of `\eqref{tel-c-a-b}` to `\eqref{tel-c-b}`. -/
theorem tendsto_abq_odd_telescoping_zero_left {b q : ℂ} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) (n : ℕ)
    (hk : ∀ k ≤ n, 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0) :
    Filter.Tendsto
        (fun a ↦ ∑ k ∈ Finset.range (n + 1), abqWeight a b q (k : ℂ) *
          (abqNumber a b q ((k : ℂ) + 1) *
            abqNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q 2 - 1))
        (nhds 0)
        (nhds (∑ k ∈ Finset.range (n + 1), bqWeight b q (k : ℂ) *
          (bqNumber b q ((k : ℂ) + 1) * bqNumber (b * q ^ (k : ℂ)) q 2 - 1))) ∧
      Filter.Tendsto
        (fun a ↦ abqWeight a b q 1 * abqNumber a b q ((n : ℂ) + 1) *
          abqNumber (a * q ^ 2) (b * q) q ((n : ℂ) + 1))
        (nhds 0)
        (nhds (bqWeight b q 1 * bqNumber b q ((n : ℂ) + 1) *
          bqNumber (b * q) q ((n : ℂ) + 1))) := by
  obtain ⟨_, _, hbq3_0⟩ := hk 0 (Nat.zero_le n)
  have hbq3 : 1 - b * q ^ ((1 : ℂ) + 2) ≠ 0 := by
    rwa [Nat.cast_zero, zero_add, show (3 : ℂ) = (1 : ℂ) + 2 by norm_num] at hbq3_0
  have hbq1 : 1 - b * q ^ ((1 : ℂ) + 1) ≠ 0 := by
    have h := (hk 0 (Nat.zero_le n)).2.1
    rwa [Nat.cast_zero, zero_add, show (2 : ℂ) = (1 : ℂ) + 1 by norm_num] at h
  have hbqn : 1 - b * q ^ (((n : ℂ) + 1) + 1) ≠ 0 := by
    have h := (hk n (le_refl n)).2.1
    rwa [add_assoc, one_add_one_eq_two]
  have hbqn' : 1 - b * q * q ^ (((n : ℂ) + 1) + 1) ≠ 0 := by
    have h := (hk n (le_refl n)).2.2
    rw [show b * q = b * q ^ (1 : ℂ) by rw [Complex.cpow_one],
      mul_cpow_eq_es hq (by ring : (1 : ℂ) + ((n : ℂ) + 1 + 1) = (n : ℂ) + 3)]
    exact h
  refine ⟨tendsto_finset_sum_es _ fun k hkr ↦ ?_, ?_⟩
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    obtain ⟨h1, h2, h3⟩ := hk k hkn
    have h3' : 1 - b * q ^ (k : ℂ) * q ^ ((2 : ℂ) + 1) ≠ 0 := by
      rwa [mul_cpow_eq_es hq (by ring : (k : ℂ) + (2 + 1) = (k : ℂ) + 3)]
    exact (tendsto_abqWeight_zero_left (k : ℂ) h1 h2).mul
      (((tendsto_abqNumber_zero_left hq1 ((k : ℂ) + 1)
          (by rwa [add_assoc, one_add_one_eq_two])).mul
        ((tendsto_abqNumber_zero_left hq1 2 h3').comp
          (tendsto_mul_const_nhds_zero (q ^ (2 * (k : ℂ)))))).sub
        tendsto_const_nhds)
  · exact ((tendsto_abqWeight_zero_left 1 hbq1 hbq3).mul
      (tendsto_abqNumber_zero_left hq1 ((n : ℂ) + 1) hbqn)).mul
      ((tendsto_abqNumber_zero_left hq1 ((n : ℂ) + 1) hbqn').comp
        (tendsto_mul_const_nhds_zero (q ^ 2)))

/-- Limit degeneration $a \to \infty$ of `\eqref{tel-c-a-b}` to `\eqref{tel-c-b}`. -/
theorem tendsto_abq_odd_telescoping_cobounded_left {b q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (n : ℕ)
    (hk : ∀ k ≤ n, 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0) :
    Filter.Tendsto
        (fun a ↦ ∑ k ∈ Finset.range (n + 1), abqWeight a b q (k : ℂ) *
          (abqNumber a b q ((k : ℂ) + 1) *
            abqNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q 2 - 1))
        (Filter.cocompact ℂ)
        (nhds (∑ k ∈ Finset.range (n + 1), bqWeight b q (k : ℂ) *
          (bqNumber b q ((k : ℂ) + 1) * bqNumber (b * q ^ (k : ℂ)) q 2 - 1))) ∧
      Filter.Tendsto
        (fun a ↦ abqWeight a b q 1 * abqNumber a b q ((n : ℂ) + 1) *
          abqNumber (a * q ^ 2) (b * q) q ((n : ℂ) + 1))
        (Filter.cocompact ℂ)
        (nhds (bqWeight b q 1 * bqNumber b q ((n : ℂ) + 1) *
          bqNumber (b * q) q ((n : ℂ) + 1))) := by
  obtain ⟨_, _, hbq3_0⟩ := hk 0 (Nat.zero_le n)
  have hbq3 : 1 - b * q ^ ((1 : ℂ) + 2) ≠ 0 := by
    rwa [Nat.cast_zero, zero_add, show (3 : ℂ) = (1 : ℂ) + 2 by norm_num] at hbq3_0
  have hbq1 : 1 - b * q ^ ((1 : ℂ) + 1) ≠ 0 := by
    have h := (hk 0 (Nat.zero_le n)).2.1
    rwa [Nat.cast_zero, zero_add, show (2 : ℂ) = (1 : ℂ) + 1 by norm_num] at h
  have hbqn : 1 - b * q ^ (((n : ℂ) + 1) + 1) ≠ 0 := by
    have h := (hk n (le_refl n)).2.1
    rwa [add_assoc, one_add_one_eq_two]
  have hbqn' : 1 - b * q * q ^ (((n : ℂ) + 1) + 1) ≠ 0 := by
    have h := (hk n (le_refl n)).2.2
    rw [show b * q = b * q ^ (1 : ℂ) by rw [Complex.cpow_one],
      mul_cpow_eq_es hq (by ring : (1 : ℂ) + ((n : ℂ) + 1 + 1) = (n : ℂ) + 3)]
    exact h
  refine ⟨tendsto_finset_sum_es _ fun k hkr ↦ ?_, ?_⟩
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    obtain ⟨h1, h2, h3⟩ := hk k hkn
    have h3' : 1 - b * q ^ (k : ℂ) * q ^ ((2 : ℂ) + 1) ≠ 0 := by
      rwa [mul_cpow_eq_es hq (by ring : (k : ℂ) + (2 + 1) = (k : ℂ) + 3)]
    exact (tendsto_abqWeight_cobounded_left hb hq (k : ℂ) h1 h2).mul
      (((tendsto_abqNumber_cobounded_left hb hq hq1 ((k : ℂ) + 1)
          (by rwa [add_assoc, one_add_one_eq_two])).mul
        ((tendsto_abqNumber_cobounded_left (mul_ne_zero hb (cpow_ne_zero_es hq _))
          hq hq1 2 h3').comp
          (tendsto_mul_const_cocompact (cpow_ne_zero_es hq _)))).sub tendsto_const_nhds)
  · exact ((tendsto_abqWeight_cobounded_left hb hq 1 hbq1 hbq3).mul
      (tendsto_abqNumber_cobounded_left hb hq hq1 ((n : ℂ) + 1) hbqn)).mul
      ((tendsto_abqNumber_cobounded_left (mul_ne_zero hb hq) hq hq1 ((n : ℂ) + 1) hbqn').comp
        (tendsto_mul_const_cocompact (pow_ne_zero 2 hq)))

/-- First $q$-analogue of `\eqref{sumofodd}` (`\label{sp1}`, $a \to \infty$ in `\eqref{tel-c-a}`
or $b \to 0$ in `\eqref{tel-c-b}`): $\sum_{k=0}^n q^{k-1}([2]_q [k+1]_q - 1) = [n+1]_q^2$. -/
theorem q_odd_telescoping_right {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        q ^ ((k : ℤ) - 1) * (QAnalogue.qInt q 2 * QAnalogue.qInt q (k + 1) - 1) =
      QAnalogue.qInt q (n + 1) ^ 2 := by
  have hcongr : ∑ k ∈ Finset.range (n + 1),
          q ^ ((k : ℤ) - 1) * (QAnalogue.qInt q 2 * QAnalogue.qInt q (k + 1) - 1) =
        ∑ k ∈ Finset.range (n + 1),
          (QAnalogue.qInt q (k + 1) ^ 2 - QAnalogue.qInt q k ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : q ^ ((k : ℤ) - 1) * q = q ^ k := by
      rw [sub_eq_add_neg, zpow_add₀ hq, zpow_neg_one, zpow_natCast, mul_assoc,
        inv_mul_cancel₀ hq, mul_one]
    have hstep : QAnalogue.qInt q 2 * QAnalogue.qInt q (k + 1) - 1 =
        q * (QAnalogue.qInt q (k + 1) + QAnalogue.qInt q k) := by
      rw [qInt_two_eq, QAnalogue.qInt_succ']
      ring
    have hdiff : q ^ k * (QAnalogue.qInt q (k + 1) + QAnalogue.qInt q k) =
        QAnalogue.qInt q (k + 1) ^ 2 - QAnalogue.qInt q k ^ 2 := by
      have hk1 : q ^ k = QAnalogue.qInt q (k + 1) - QAnalogue.qInt q k := by
        rw [QAnalogue.qInt_succ, add_sub_cancel_left]
      rw [hk1]
      ring
    rw [hstep, ← mul_assoc, hpow, hdiff]
  rw [hcongr, Finset.sum_range_sub (fun m ↦ QAnalogue.qInt q m ^ 2)]
  simp

/-- Second $q$-analogue of `\eqref{sumofodd}` (`\label{sp2}`, $a \to 0$ in `\eqref{tel-c-a}`
or $b \to \infty$ in `\eqref{tel-c-b}`):
$\sum_{k=0}^n q^{2n - 2k}([2]_q [k+1]_q - q^{k+1}) = [n+1]_q^2$. -/
theorem q_odd_telescoping_left {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        q ^ (2 * (n - k)) * (QAnalogue.qInt q 2 * QAnalogue.qInt q (k + 1) - q ^ (k + 1)) =
      QAnalogue.qInt q (n + 1) ^ 2 := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_one, Nat.sub_self, mul_zero, pow_zero, one_mul, zero_add,
      pow_one, qInt_two_eq, QAnalogue.qInt_one_right]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, sum_range_pow_shift q 2 n, ih, Nat.sub_self, mul_zero, pow_zero,
      one_mul, qInt_two_eq, QAnalogue.qInt_succ' q (n + 1), pow_succ q (n + 1),
      pow_eq_qInt_mul_sub_one q (n + 1)]
    ring

/-- Specialization $a \to 1$ in `\eqref{tel-c-a}` (`main.tex` L567):
$\sum_{k=0}^n q^{2n - 2k}([2]_q [k+1]_q^2 [2k+2]_q - q^{k+1}[2k+1]_q) = [n+1]_q^3 [n+3]_q$. -/
theorem q_odd_telescoping_aq_one {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        q ^ (2 * (n - k)) *
          (QAnalogue.qInt q 2 * QAnalogue.qInt q (k + 1) ^ 2 * QAnalogue.qInt q (2 * k + 2) -
            q ^ (k + 1) * QAnalogue.qInt q (2 * k + 1)) =
      QAnalogue.qInt q (n + 1) ^ 3 * QAnalogue.qInt q (n + 3) := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_one, Nat.sub_self, mul_zero, pow_zero, one_mul, zero_add,
      pow_one, QAnalogue.qInt_one_right, one_pow, qInt_two_eq, qInt_three_eq]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, sum_range_pow_shift q 2 n, ih, Nat.sub_self, mul_zero, pow_zero,
      one_mul, show n + 1 + 1 = n + 2 by omega, show n + 1 + 3 = n + 4 by omega,
      show 2 * (n + 1) + 2 = 2 * n + 4 by omega, show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
      qInt_two_eq, qInt_add_const q n 1, qInt_add_const q n 2, qInt_add_const q n 3,
      qInt_add_const q n 4, qInt_two_mul_add q n 3, qInt_two_mul_add q n 4,
      pow_add q n 2, pow_eq_qInt_mul_sub_one q n, QAnalogue.qInt_one_right, qInt_two_eq,
      qInt_three_eq, show QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 by
        rw [QAnalogue.qInt_succ, qInt_three_eq]]
    ring

/-- Specialization $b \to 1$ in `\eqref{tel-c-b}` (`main.tex` L569):
$\sum_{k=0}^n \frac{q^{k-1}}{[k+1]_q [k+2]_q}\bigl(\frac{[k+1]_q [2]_q^2}{[k+3]_q} - 1\bigr) =
\frac{[n+1]_q^2}{[n+2]_q [n+3]_q}$. -/
theorem q_odd_telescoping_bq_one {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ)
    (hden : ∀ j ∈ Finset.Icc 2 (n + 3), QAnalogue.qInt q j ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (q ^ ((k : ℤ) - 1) / (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q (k + 2))) *
          (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q 2 ^ 2 / QAnalogue.qInt q (k + 3) - 1) =
      QAnalogue.qInt q (n + 1) ^ 2 / (QAnalogue.qInt q (n + 2) * QAnalogue.qInt q (n + 3)) := by
  let V : ℕ → K := fun m ↦
    QAnalogue.qInt q m ^ 2 / (QAnalogue.qInt q (m + 1) * QAnalogue.qInt q (m + 2))
  have hcongr : ∑ k ∈ Finset.range (n + 1),
          (q ^ ((k : ℤ) - 1) / (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q (k + 2))) *
            (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q 2 ^ 2 / QAnalogue.qInt q (k + 3) - 1) =
        ∑ k ∈ Finset.range (n + 1), (V (k + 1) - V k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hk1 : QAnalogue.qInt q (k + 1) ≠ 0 := by
      rcases k with _ | k
      · simp
      · exact hden (k + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hk2 : QAnalogue.qInt q (k + 2) ≠ 0 :=
      hden (k + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hk3 : QAnalogue.qInt q (k + 3) ≠ 0 :=
      hden (k + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hpow : q ^ ((k : ℤ) - 1) = q ^ k / q := by
      rw [sub_eq_add_neg, zpow_add₀ hq, zpow_neg_one, zpow_natCast, div_eq_mul_inv]
    have hpoly : q ^ k * (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q 2 ^ 2 -
          QAnalogue.qInt q (k + 3)) =
        q * (QAnalogue.qInt q (k + 1) ^ 3 -
          QAnalogue.qInt q k ^ 2 * QAnalogue.qInt q (k + 3)) := by
      rw [pow_eq_qInt_mul_sub_one q k, qInt_add_const q k 1, qInt_add_const q k 3,
        QAnalogue.qInt_one_right, qInt_two_eq, qInt_three_eq]
      ring
    dsimp only [V]
    rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, hpow]
    field_simp [hq, hk1, hk2, hk3]
    linear_combination hpoly
  rw [hcongr, Finset.sum_range_sub V]
  simp [V]

/-- Specialization $a \to q$ in `\eqref{tel-c-a}` (`main.tex` L575):
$\sum_{k=0}^n q^{2n - 2k}([k+1]_q [k+2]_q [2k+3]_q - q^{k+1}[2k+2]_q) =
\frac{[n+1]_q^2 [n+2]_q [n+4]_q}{[2]_q}$. -/
theorem q_odd_telescoping_aq_self {K : Type*} [Field K] {q : K}
    (hq2 : QAnalogue.qInt q 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        q ^ (2 * (n - k)) *
          (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q (k + 2) * QAnalogue.qInt q (2 * k + 3) -
            q ^ (k + 1) * QAnalogue.qInt q (2 * k + 2)) =
      QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (n + 2) * QAnalogue.qInt q (n + 4) /
        QAnalogue.qInt q 2 := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_one, Nat.sub_self, mul_zero, pow_zero, one_mul, zero_add,
      pow_one, QAnalogue.qInt_one_right, one_pow]
    apply mul_left_cancel₀ hq2
    rw [mul_div_cancel₀ _ hq2, qInt_two_eq, qInt_three_eq,
      show QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 by
        rw [QAnalogue.qInt_succ, qInt_three_eq]]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, sum_range_pow_shift q 2 n, ih, Nat.sub_self, mul_zero, pow_zero,
      one_mul, show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 4 = n + 5 by omega, show 2 * (n + 1) + 3 = 2 * n + 5 by omega,
      show 2 * (n + 1) + 2 = 2 * n + 4 by omega]
    apply mul_left_cancel₀ hq2
    have hpoly : q ^ 2 * (QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (n + 2) *
          QAnalogue.qInt q (n + 4)) +
        QAnalogue.qInt q 2 * (QAnalogue.qInt q (n + 2) * QAnalogue.qInt q (n + 3) *
          QAnalogue.qInt q (2 * n + 5) - q ^ (n + 2) * QAnalogue.qInt q (2 * n + 4)) =
      QAnalogue.qInt q (n + 2) ^ 2 * QAnalogue.qInt q (n + 3) * QAnalogue.qInt q (n + 5) := by
      rw [qInt_two_eq, qInt_add_const q n 1, qInt_add_const q n 2, qInt_add_const q n 3,
        qInt_add_const q n 4, qInt_add_const q n 5, qInt_two_mul_add q n 4,
        qInt_two_mul_add q n 5, pow_add q n 2, pow_eq_qInt_mul_sub_one q n,
        QAnalogue.qInt_one_right, qInt_two_eq, qInt_three_eq,
        show QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 by
          rw [QAnalogue.qInt_succ, qInt_three_eq],
        show QAnalogue.qInt q 5 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 by
          rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, qInt_three_eq]]
      ring
    field_simp [hq2]
    linear_combination hpoly

/-- Specialization $b \to q$ in `\eqref{tel-c-b}` (`main.tex` L577):
$\sum_{k=0}^n \frac{q^{k-1}}{[k+2]_q [k+3]_q}\bigl(\frac{[k+1]_q [2]_q [3]_q}{[k+4]_q} - 1\bigr) =
\frac{[n+1]_q^2}{[n+3]_q [n+4]_q}$. -/
theorem q_odd_telescoping_bq_self {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ)
    (hden : ∀ j ∈ Finset.Icc 2 (n + 4), QAnalogue.qInt q j ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (q ^ ((k : ℤ) - 1) / (QAnalogue.qInt q (k + 2) * QAnalogue.qInt q (k + 3))) *
          (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q 2 * QAnalogue.qInt q 3 /
            QAnalogue.qInt q (k + 4) - 1) =
      QAnalogue.qInt q (n + 1) ^ 2 / (QAnalogue.qInt q (n + 3) * QAnalogue.qInt q (n + 4)) := by
  let V : ℕ → K := fun m ↦
    QAnalogue.qInt q m ^ 2 / (QAnalogue.qInt q (m + 2) * QAnalogue.qInt q (m + 3))
  have hcongr : ∑ k ∈ Finset.range (n + 1),
          (q ^ ((k : ℤ) - 1) / (QAnalogue.qInt q (k + 2) * QAnalogue.qInt q (k + 3))) *
            (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q 2 * QAnalogue.qInt q 3 /
              QAnalogue.qInt q (k + 4) - 1) =
        ∑ k ∈ Finset.range (n + 1), (V (k + 1) - V k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hk2 : QAnalogue.qInt q (k + 2) ≠ 0 :=
      hden (k + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hk3 : QAnalogue.qInt q (k + 3) ≠ 0 :=
      hden (k + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hk4 : QAnalogue.qInt q (k + 4) ≠ 0 :=
      hden (k + 4) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hpow : q ^ ((k : ℤ) - 1) = q ^ k / q := by
      rw [sub_eq_add_neg, zpow_add₀ hq, zpow_neg_one, zpow_natCast, div_eq_mul_inv]
    have hpoly : q ^ k * (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q 2 * QAnalogue.qInt q 3 -
          QAnalogue.qInt q (k + 4)) =
        q * (QAnalogue.qInt q (k + 1) ^ 2 * QAnalogue.qInt q (k + 2) -
          QAnalogue.qInt q k ^ 2 * QAnalogue.qInt q (k + 4)) := by
      rw [pow_eq_qInt_mul_sub_one q k, qInt_add_const q k 1, qInt_add_const q k 2,
        qInt_add_const q k 4, QAnalogue.qInt_one_right, qInt_two_eq, qInt_three_eq,
        show QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 by
          rw [QAnalogue.qInt_succ, qInt_three_eq]]
      ring
    dsimp only [V]
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 3 = k + 4 by omega, hpow]
    field_simp [hq, hk2, hk3, hk4]
    linear_combination hpoly
  rw [hcongr, Finset.sum_range_sub V]
  simp [V]

end OddTelescopingSpecialCases

/-! ### Special cases of `\eqref{Elliptic-sumofeven}` (`main.tex` L652–710) -/

section EvenSumSpecialCases

open scoped Topology

/-- **$a,b;q$-analogue of the sum of the first $n$ even integers** (`\label{even-a-b-q}`, $p = 0$):
$\sum_{k=1}^n W_{a,b;q}(k-1)[2]_{a q^{2k-2}, b q^{k-1}; q}[k]_{a,b;q} =
[n]_{a,b;q}[n+1]_{a,b;q}$. -/
theorem abq_even_sum {a b q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (hk : ∀ k < n, 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - a * q ^ ((k : ℂ) - 1) / b ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0 ∧
      1 - a * q ^ ((k : ℂ) + 1) / b ≠ 0 ∧
      1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - a * q ^ (k : ℂ) / b ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, abqWeight a b q ((k : ℂ) - 1) *
        abqNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q 2 *
        abqNumber a b q (k : ℂ) =
      abqNumber a b q (n : ℂ) * abqNumber a b q ((n : ℂ) + 1) := by
  simp only [← ellipticNumber_zero_nome, ← ellipticWeight_zero_nome]
  refine elliptic_even_sum (by norm_num) ha hb hq n ?_
  intro k hkn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk k hkn
  exact ⟨by simpa [theta_zero_left] using h1,
    by simpa [theta_zero_left] using h2,
    by simpa [theta_zero_left] using h3,
    by simpa [theta_zero_left] using h4,
    by simpa [theta_zero_left] using h5,
    by simpa [theta_zero_left] using h6,
    by simpa [theta_zero_left] using h7⟩

/-- **$a;q$-analogue of the sum of the first $n$ even integers**:
$\sum_{k=1}^n W_{a;q}(k-1)[2]_{a q^{2k-2}; q}[k]_{a;q} = [n]_{a;q}[n+1]_{a;q}$. -/
theorem aq_even_sum {a q : ℂ} (hq : q ≠ 0) (n : ℕ)
    (hk : ∀ k < n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, aqWeight a q ((k : ℂ) - 1) *
        aqNumber (a * q ^ (2 * (k : ℂ) - 2)) q 2 * aqNumber a q (k : ℂ) =
      aqNumber a q (n : ℂ) * aqNumber a q ((n : ℂ) + 1) := by
  let V : ℕ → ℂ := fun m ↦ aqNumber a q (m : ℂ) * aqNumber a q ((m : ℂ) + 1)
  rw [sum_Icc_one_eq_sum_range_es]
  have hcongr : ∑ k ∈ Finset.range n, aqWeight a q (((k + 1 : ℕ) : ℂ) - 1) *
          aqNumber (a * q ^ (2 * ((k + 1 : ℕ) : ℂ) - 2)) q 2 *
          aqNumber a q ((k + 1 : ℕ) : ℂ) =
        ∑ k ∈ Finset.range n, (V (k + 1) - V k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    have hadd := aqNumber_add (a := a) hq (k : ℂ) 2 (hk k (Finset.mem_range.mp hkr))
    simp only [V, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [show 2 * ((k : ℂ) + 1) - 2 = 2 * (k : ℂ) by ring,
      show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring, hadd]
    ring
  rw [hcongr, Finset.sum_range_sub V]
  simp [V]

/-- **$(b;q)$-analogue of the sum of the first $n$ even integers**:
$\sum_{k=1}^n W_{(b;q)}(k-1)[2]_{(b q^{k-1}; q)}[k]_{(b;q)} = [n]_{(b;q)}[n+1]_{(b;q)}$. -/
theorem bq_even_sum {b q : ℂ} (hq : q ≠ 0) (n : ℕ)
    (hk : ∀ k < n, 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, bqWeight b q ((k : ℂ) - 1) *
        bqNumber (b * q ^ ((k : ℂ) - 1)) q 2 * bqNumber b q (k : ℂ) =
      bqNumber b q (n : ℂ) * bqNumber b q ((n : ℂ) + 1) := by
  let V : ℕ → ℂ := fun m ↦ bqNumber b q (m : ℂ) * bqNumber b q ((m : ℂ) + 1)
  rw [sum_Icc_one_eq_sum_range_es]
  have hcongr : ∑ k ∈ Finset.range n, bqWeight b q (((k + 1 : ℕ) : ℂ) - 1) *
          bqNumber (b * q ^ (((k + 1 : ℕ) : ℂ) - 1)) q 2 *
          bqNumber b q ((k + 1 : ℕ) : ℂ) =
        ∑ k ∈ Finset.range n, (V (k + 1) - V k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hk k (Finset.mem_range.mp hkr)
    have hadd := bqNumber_add (b := b) hq (k : ℂ) 2 h1 h2
      (by rwa [show (k : ℂ) + 2 + 1 = (k : ℂ) + 3 by ring])
    simp only [V, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring, hadd]
    ring
  rw [hcongr, Finset.sum_range_sub V]
  simp [V]

/-- Limit degeneration $b \to 0$ ($b \ne 0$) of `\eqref{even-a-b-q}` to `\eqref{even-a-q}`. -/
theorem tendsto_abq_even_sum_zero_right {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hq1 : 1 - q ≠ 0)
    (haq1 : 1 - a * q ≠ 0) (n : ℕ) (hk : ∀ k < n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0) :
    Filter.Tendsto
        (fun b ↦ ∑ k ∈ Finset.Icc 1 n, abqWeight a b q ((k : ℂ) - 1) *
          abqNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q 2 *
          abqNumber a b q (k : ℂ))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ)
        (nhds (∑ k ∈ Finset.Icc 1 n, aqWeight a q ((k : ℂ) - 1) *
          aqNumber (a * q ^ (2 * (k : ℂ) - 2)) q 2 * aqNumber a q (k : ℂ))) ∧
      Filter.Tendsto
        (fun b ↦ abqNumber a b q (n : ℂ) * abqNumber a b q ((n : ℂ) + 1))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ)
        (nhds (aqNumber a q (n : ℂ) * aqNumber a q ((n : ℂ) + 1))) := by
  refine ⟨tendsto_finset_sum_es _ fun k hkr ↦ ?_,
    (tendsto_abqNumber_zero_right ha hq hq1 haq1 (n : ℂ)).mul
      (tendsto_abqNumber_zero_right ha hq hq1 haq1 ((n : ℂ) + 1))⟩
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkr
  have hkm1 : k - 1 < n := by omega
  have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
  have hak : a * q ^ (2 * (k : ℂ) - 2) ≠ 0 := mul_ne_zero ha (cpow_ne_zero_es hq _)
  have hak1 : 1 - a * q ^ (2 * (k : ℂ) - 2) * q ≠ 0 := by
    have hexp : 2 * (k : ℂ) - 2 + 1 = 2 * ((k - 1 : ℕ) : ℂ) + 1 := by rw [hcast]; ring
    rw [mul_cpow_one_eq_es hq hexp]
    exact hk (k - 1) hkm1
  exact ((tendsto_abqWeight_zero_right ha hq haq1 ((k : ℂ) - 1)).mul
    ((tendsto_abqNumber_zero_right hak hq hq1 hak1 2).comp
      (tendsto_mul_const_nhdsWithin_zero (cpow_ne_zero_es hq _)))).mul
    (tendsto_abqNumber_zero_right ha hq hq1 haq1 (k : ℂ))

/-- Limit degeneration $b \to \infty$ of `\eqref{even-a-b-q}` to `\eqref{even-a-q}`. -/
theorem tendsto_abq_even_sum_cobounded_right {a q : ℂ} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0)
    (haq1 : 1 - a * q ≠ 0) (n : ℕ) (hk : ∀ k < n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0) :
    Filter.Tendsto
        (fun b ↦ ∑ k ∈ Finset.Icc 1 n, abqWeight a b q ((k : ℂ) - 1) *
          abqNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q 2 *
          abqNumber a b q (k : ℂ))
        (Filter.cocompact ℂ)
        (nhds (∑ k ∈ Finset.Icc 1 n, aqWeight a q ((k : ℂ) - 1) *
          aqNumber (a * q ^ (2 * (k : ℂ) - 2)) q 2 * aqNumber a q (k : ℂ))) ∧
      Filter.Tendsto
        (fun b ↦ abqNumber a b q (n : ℂ) * abqNumber a b q ((n : ℂ) + 1))
        (Filter.cocompact ℂ)
        (nhds (aqNumber a q (n : ℂ) * aqNumber a q ((n : ℂ) + 1))) := by
  refine ⟨tendsto_finset_sum_es _ fun k hkr ↦ ?_,
    (tendsto_abqNumber_cobounded_right hq hq1 haq1 (n : ℂ)).mul
      (tendsto_abqNumber_cobounded_right hq hq1 haq1 ((n : ℂ) + 1))⟩
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkr
  have hkm1 : k - 1 < n := by omega
  have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
  have hak1 : 1 - a * q ^ (2 * (k : ℂ) - 2) * q ≠ 0 := by
    have hexp : 2 * (k : ℂ) - 2 + 1 = 2 * ((k - 1 : ℕ) : ℂ) + 1 := by rw [hcast]; ring
    rw [mul_cpow_one_eq_es hq hexp]
    exact hk (k - 1) hkm1
  exact ((tendsto_abqWeight_cobounded_right hq haq1 ((k : ℂ) - 1)).mul
    ((tendsto_abqNumber_cobounded_right hq hq1 hak1 2).comp
      (tendsto_mul_const_cocompact (cpow_ne_zero_es hq _)))).mul
    (tendsto_abqNumber_cobounded_right hq hq1 haq1 (k : ℂ))

/-- Limit degeneration $a \to 0$ of `\eqref{even-a-b-q}` to `\eqref{even-b-q}`. -/
theorem tendsto_abq_even_sum_zero_left {b q : ℂ} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) (n : ℕ)
    (hbqn1 : 1 - b * q ^ ((n : ℂ) + 1) ≠ 0) (hbqn2 : 1 - b * q ^ ((n : ℂ) + 2) ≠ 0)
    (hk : ∀ k < n, 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0) :
    Filter.Tendsto
        (fun a ↦ ∑ k ∈ Finset.Icc 1 n, abqWeight a b q ((k : ℂ) - 1) *
          abqNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q 2 *
          abqNumber a b q (k : ℂ))
        (nhds 0)
        (nhds (∑ k ∈ Finset.Icc 1 n, bqWeight b q ((k : ℂ) - 1) *
          bqNumber (b * q ^ ((k : ℂ) - 1)) q 2 * bqNumber b q (k : ℂ))) ∧
      Filter.Tendsto
        (fun a ↦ abqNumber a b q (n : ℂ) * abqNumber a b q ((n : ℂ) + 1))
        (nhds 0)
        (nhds (bqNumber b q (n : ℂ) * bqNumber b q ((n : ℂ) + 1))) := by
  refine ⟨tendsto_finset_sum_es _ fun k hkr ↦ ?_,
    (tendsto_abqNumber_zero_left hq1 (n : ℂ) hbqn1).mul
      (tendsto_abqNumber_zero_left hq1 ((n : ℂ) + 1)
        (by rwa [add_assoc, one_add_one_eq_two]))⟩
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkr
  obtain ⟨h1, h2, h3⟩ := hk (k - 1) (by omega)
  have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
  rw [hcast] at h1 h2 h3
  have h2_k : 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 := by
    rw [show (k : ℂ) + 1 = (k : ℂ) - 1 + 2 by ring]
    exact h2
  have h3' : 1 - b * q ^ ((k : ℂ) - 1) * q ^ ((2 : ℂ) + 1) ≠ 0 := by
    rw [mul_cpow_eq_es hq (by ring : (k : ℂ) - 1 + (2 + 1) = (k : ℂ) - 1 + 3)]
    exact h3
  exact ((tendsto_abqWeight_zero_left ((k : ℂ) - 1) h1 h2).mul
    ((tendsto_abqNumber_zero_left hq1 2 h3').comp
      (tendsto_mul_const_nhds_zero (q ^ (2 * (k : ℂ) - 2))))).mul
    (tendsto_abqNumber_zero_left hq1 (k : ℂ) h2_k)

/-- Limit degeneration $a \to \infty$ of `\eqref{even-a-b-q}` to `\eqref{even-b-q}`. -/
theorem tendsto_abq_even_sum_cobounded_left {b q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (n : ℕ)
    (hbqn1 : 1 - b * q ^ ((n : ℂ) + 1) ≠ 0) (hbqn2 : 1 - b * q ^ ((n : ℂ) + 2) ≠ 0)
    (hk : ∀ k < n, 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0) :
    Filter.Tendsto
        (fun a ↦ ∑ k ∈ Finset.Icc 1 n, abqWeight a b q ((k : ℂ) - 1) *
          abqNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q 2 *
          abqNumber a b q (k : ℂ))
        (Filter.cocompact ℂ)
        (nhds (∑ k ∈ Finset.Icc 1 n, bqWeight b q ((k : ℂ) - 1) *
          bqNumber (b * q ^ ((k : ℂ) - 1)) q 2 * bqNumber b q (k : ℂ))) ∧
      Filter.Tendsto
        (fun a ↦ abqNumber a b q (n : ℂ) * abqNumber a b q ((n : ℂ) + 1))
        (Filter.cocompact ℂ)
        (nhds (bqNumber b q (n : ℂ) * bqNumber b q ((n : ℂ) + 1))) := by
  refine ⟨tendsto_finset_sum_es _ fun k hkr ↦ ?_,
    (tendsto_abqNumber_cobounded_left hb hq hq1 (n : ℂ) hbqn1).mul
      (tendsto_abqNumber_cobounded_left hb hq hq1 ((n : ℂ) + 1)
        (by rwa [add_assoc, one_add_one_eq_two]))⟩
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkr
  obtain ⟨h1, h2, h3⟩ := hk (k - 1) (by omega)
  have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
  rw [hcast] at h1 h2 h3
  have h2_k : 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 := by
    rw [show (k : ℂ) + 1 = (k : ℂ) - 1 + 2 by ring]
    exact h2
  have h3' : 1 - b * q ^ ((k : ℂ) - 1) * q ^ ((2 : ℂ) + 1) ≠ 0 := by
    rw [mul_cpow_eq_es hq (by ring : (k : ℂ) - 1 + (2 + 1) = (k : ℂ) - 1 + 3)]
    exact h3
  exact ((tendsto_abqWeight_cobounded_left hb hq ((k : ℂ) - 1) h1 h2).mul
    ((tendsto_abqNumber_cobounded_left (mul_ne_zero hb (cpow_ne_zero_es hq _)) hq hq1 2 h3').comp
      (tendsto_mul_const_cocompact (cpow_ne_zero_es hq _)))).mul
    (tendsto_abqNumber_cobounded_left hb hq hq1 (k : ℂ) h2_k)

/-- First $q$-analogue of `\eqref{triangular}` (`main.tex` L675, $a \to \infty$ in
`\eqref{even-a-q}` or $b \to 0$ in `\eqref{even-b-q}`):
$\sum_{k=1}^n q^{k-1} [k]_q = \binom{n+1}{2}_q$. -/
theorem q_triangular_sum_right {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, q ^ (k - 1) * QAnalogue.qInt q k = QAnalogue.qBinom q (n + 1) 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.add_sub_cancel,
      show n + 1 + 1 = (n + 1) + 1 by omega, show (2 : ℕ) = 1 + 1 from rfl,
      QAnalogue.qBinom_succ_succ' q (n + 1) 1, Nat.add_sub_cancel,
      QAnalogue.qBinom_one_right, add_comm]

/-- Warnaar's $q$-analogue of `\eqref{triangular}` (`main.tex` L680, $a \to 0$ in
`\eqref{even-a-q}` or $b \to \infty$ in `\eqref{even-b-q}`):
$\sum_{k=1}^n q^{2n - 2k} [k]_q = \binom{n+1}{2}_q$. -/
theorem q_triangular_sum_left {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, q ^ (2 * (n - k)) * QAnalogue.qInt q k =
      QAnalogue.qBinom q (n + 1) 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), sum_Icc_pow_shift q 2 n, ih,
      Nat.sub_self, mul_zero, pow_zero, one_mul, show (2 : ℕ) = 1 + 1 from rfl,
      QAnalogue.qBinom_succ_succ q (n + 1) 1, QAnalogue.qBinom_one_right]

/-- Specialization $b \to 1$ in `\eqref{even-b-q}` (`main.tex` L694):
$\sum_{k=1}^n q^{k-1} \frac{[2]_q}{[k+1]_q [k+2]_q} = \frac{[n]_q}{[n+2]_q}$. -/
theorem q_even_sum_bq_one {K : Type*} [Field K] (q : K) (n : ℕ)
    (hden : ∀ j ∈ Finset.Icc 2 (n + 2), QAnalogue.qInt q j ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (k - 1) * (QAnalogue.qInt q 2 / (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q (k + 2))) =
      QAnalogue.qInt q n / QAnalogue.qInt q (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn2 : QAnalogue.qInt q (n + 2) ≠ 0 :=
      hden (n + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hn3 : QAnalogue.qInt q (n + 3) ≠ 0 :=
      hden (n + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n),
      ih fun j hj ↦ hden j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        le_trans (Finset.mem_Icc.mp hj).2 (by omega)⟩),
      Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega]
    have hpoly : QAnalogue.qInt q n * QAnalogue.qInt q (n + 3) + q ^ n * QAnalogue.qInt q 2 =
        QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2) := by
      rw [pow_eq_qInt_mul_sub_one q n, qInt_add_const q n 1, qInt_add_const q n 2,
        qInt_add_const q n 3, QAnalogue.qInt_one_right, qInt_two_eq, qInt_three_eq]
      ring
    field_simp [hn2, hn3]
    linear_combination hpoly

/-- Specialization $a \to q$ in `\eqref{even-a-q}` (`main.tex` L701):
$\sum_{k=1}^n q^{2n - 2k}[k]_q [k+1]_q [2k+1]_q = \frac{[n]_q [n+1]_q^2 [n+2]_q}{[2]_q}$. -/
theorem q_even_sum_aq_self {K : Type*} [Field K] {q : K}
    (hq2 : QAnalogue.qInt q 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (2 * (n - k)) *
          (QAnalogue.qInt q k * QAnalogue.qInt q (k + 1) * QAnalogue.qInt q (2 * k + 1)) =
      QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (n + 2) /
        QAnalogue.qInt q 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), sum_Icc_pow_shift q 2 n, ih,
      Nat.sub_self, mul_zero, pow_zero, one_mul,
      show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
    apply mul_left_cancel₀ hq2
    have hpoly :
        q ^ 2 * (QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (n + 2)) +
          QAnalogue.qInt q 2 * (QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2) *
            QAnalogue.qInt q (2 * n + 3)) =
        QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2) ^ 2 * QAnalogue.qInt q (n + 3) := by
      rw [qInt_two_eq, qInt_add_const q n 1, qInt_add_const q n 2, qInt_add_const q n 3,
        qInt_two_mul_add q n 3, QAnalogue.qInt_one_right, qInt_two_eq, qInt_three_eq]
      ring
    field_simp [hq2]
    linear_combination hpoly

/-- Specialization $b \to q$ in `\eqref{even-b-q}` (`main.tex` L706):
$\sum_{k=1}^n q^{k-1} \frac{[2]_q^2 [k]_q}{[k+1]_q [k+2]_q [k+3]_q} =
\frac{[n]_q [n+1]_q}{[n+2]_q [n+3]_q}$. -/
theorem q_even_sum_bq_self {K : Type*} [Field K] (q : K) (n : ℕ)
    (hden : ∀ j ∈ Finset.Icc 2 (n + 3), QAnalogue.qInt q j ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (k - 1) * (QAnalogue.qInt q 2 ^ 2 * QAnalogue.qInt q k /
          (QAnalogue.qInt q (k + 1) * QAnalogue.qInt q (k + 2) * QAnalogue.qInt q (k + 3))) =
      QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) /
        (QAnalogue.qInt q (n + 2) * QAnalogue.qInt q (n + 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn2 : QAnalogue.qInt q (n + 2) ≠ 0 :=
      hden (n + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hn3 : QAnalogue.qInt q (n + 3) ≠ 0 :=
      hden (n + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hn4 : QAnalogue.qInt q (n + 4) ≠ 0 :=
      hden (n + 4) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n),
      ih fun j hj ↦ hden j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        le_trans (Finset.mem_Icc.mp hj).2 (by omega)⟩),
      Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 3 = n + 4 by omega]
    have hpoly : QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 4) +
        q ^ n * (QAnalogue.qInt q 2 ^ 2 * QAnalogue.qInt q (n + 1)) =
      QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2) ^ 2 := by
      rw [pow_eq_qInt_mul_sub_one q n, qInt_add_const q n 1, qInt_add_const q n 2,
        qInt_add_const q n 4, QAnalogue.qInt_one_right, qInt_two_eq,
        show QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 by
          rw [QAnalogue.qInt_succ, qInt_three_eq]]
      ring
    field_simp [hn2, hn3, hn4]
    linear_combination hpoly

end EvenSumSpecialCases

/-! ### Special cases of `\eqref{m3rising2}` (`main.tex` L775–826) -/

section M3RisingSpecialCases

/-- **$a;q$-analogue of the order-$3$ rising-factorial sum**:
$\sum_{k=1}^n W_{a;q}(k-1)[3]_{a q^{2k-2}; q}[k]_{a;q}[k+1]_{a;q} =
[n]_{a;q}[n+1]_{a;q}[n+2]_{a;q}$. -/
theorem aq_m3_rising_sum {a q : ℂ} (hq : q ≠ 0) (n : ℕ)
    (hk : ∀ k < n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, aqWeight a q ((k : ℂ) - 1) *
        aqNumber (a * q ^ (2 * (k : ℂ) - 2)) q 3 *
        aqNumber a q (k : ℂ) * aqNumber a q ((k : ℂ) + 1) =
      aqNumber a q (n : ℂ) * aqNumber a q ((n : ℂ) + 1) * aqNumber a q ((n : ℂ) + 2) := by
  let V : ℕ → ℂ := fun m ↦
    aqNumber a q (m : ℂ) * aqNumber a q ((m : ℂ) + 1) * aqNumber a q ((m : ℂ) + 2)
  rw [sum_Icc_one_eq_sum_range_es]
  have hcongr : ∑ k ∈ Finset.range n, aqWeight a q (((k + 1 : ℕ) : ℂ) - 1) *
          aqNumber (a * q ^ (2 * ((k + 1 : ℕ) : ℂ) - 2)) q 3 *
          aqNumber a q ((k + 1 : ℕ) : ℂ) * aqNumber a q (((k + 1 : ℕ) : ℂ) + 1) =
        ∑ k ∈ Finset.range n, (V (k + 1) - V k) := by
    refine Finset.sum_congr rfl fun k hkr ↦ ?_
    have hadd := aqNumber_add (a := a) hq (k : ℂ) 3 (hk k (Finset.mem_range.mp hkr))
    simp only [V, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [show 2 * ((k : ℂ) + 1) - 2 = 2 * (k : ℂ) by ring,
      show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring,
      show (k : ℂ) + 1 + 2 = (k : ℂ) + 3 by ring, hadd]
    ring
  rw [hcongr, Finset.sum_range_sub V]
  simp [V]

/-- Specialization $a \to 0$ in `\eqref{m3rising2a}` (`main.tex` L786):
$\sum_{k=1}^n q^{3n - 3k}[k]_q [k+1]_q = \frac{[n]_q [n+1]_q [n+2]_q}{[3]_q}$. -/
theorem q_m3_rising_sum_zero {K : Type*} [Field K] {q : K}
    (hq3 : QAnalogue.qInt q 3 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (3 * (n - k)) * (QAnalogue.qInt q k * QAnalogue.qInt q (k + 1)) =
      QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2) /
        QAnalogue.qInt q 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), sum_Icc_pow_shift q 3 n, ih,
      Nat.sub_self, mul_zero, pow_zero, one_mul,
      show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega]
    apply mul_left_cancel₀ hq3
    have hadd : q ^ 3 * QAnalogue.qInt q n + QAnalogue.qInt q 3 = QAnalogue.qInt q (n + 3) := by
      rw [add_comm, ← QAnalogue.qInt_add q 3 n, add_comm 3 n]
    field_simp [hq3]
    linear_combination (QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2)) * hadd

/-- Specialization $a \to 1$ in `\eqref{m3rising2a}` (`main.tex` L792):
$\sum_{k=1}^n q^{3n - 3k}([k]_q [k+1]_q)^2 [2k+1]_q =
\frac{([n]_q [n+1]_q [n+2]_q)^2}{[3]_q}$. -/
theorem q_m3_rising_sum_one {K : Type*} [Field K] {q : K}
    (hq3 : QAnalogue.qInt q 3 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (3 * (n - k)) *
          ((QAnalogue.qInt q k * QAnalogue.qInt q (k + 1)) ^ 2 * QAnalogue.qInt q (2 * k + 1)) =
      (QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2)) ^ 2 /
        QAnalogue.qInt q 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), sum_Icc_pow_shift q 3 n, ih,
      Nat.sub_self, mul_zero, pow_zero, one_mul,
      show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
    apply mul_left_cancel₀ hq3
    have hpoly : q ^ 3 * QAnalogue.qInt q n ^ 2 +
        QAnalogue.qInt q 3 * QAnalogue.qInt q (2 * n + 3) = QAnalogue.qInt q (n + 3) ^ 2 := by
      rw [qInt_three_eq, qInt_add_const q n 3, qInt_two_mul_add q n 3, qInt_three_eq]
      ring
    field_simp [hq3]
    linear_combination (QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2)) ^ 2 * hpoly

/-- Specialization $a \to q$ in `\eqref{m3rising2a}` (`main.tex` L802):
$\sum_{k=1}^n q^{3n - 3k}[k]_q [k+1]_q^2 [k+2]_q [2k+2]_q =
\frac{[n]_q [n+1]_q^2 [n+2]_q^2 [n+3]_q}{[3]_q}$. -/
theorem q_m3_rising_sum_self {K : Type*} [Field K] {q : K}
    (hq3 : QAnalogue.qInt q 3 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (3 * (n - k)) *
          (QAnalogue.qInt q k * QAnalogue.qInt q (k + 1) ^ 2 * QAnalogue.qInt q (k + 2) *
            QAnalogue.qInt q (2 * k + 2)) =
      QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (n + 2) ^ 2 *
        QAnalogue.qInt q (n + 3) / QAnalogue.qInt q 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), sum_Icc_pow_shift q 3 n, ih,
      Nat.sub_self, mul_zero, pow_zero, one_mul,
      show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 3 = n + 4 by omega, show 2 * (n + 1) + 2 = 2 * n + 4 by omega]
    apply mul_left_cancel₀ hq3
    have hpoly : q ^ 3 * (QAnalogue.qInt q n * QAnalogue.qInt q (n + 1)) +
        QAnalogue.qInt q 3 * QAnalogue.qInt q (2 * n + 4) =
      QAnalogue.qInt q (n + 3) * QAnalogue.qInt q (n + 4) := by
      rw [qInt_three_eq, qInt_add_const q n 1, qInt_add_const q n 3, qInt_add_const q n 4,
        qInt_two_mul_add q n 4, QAnalogue.qInt_one_right, qInt_three_eq,
        show QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 by
          rw [QAnalogue.qInt_succ, qInt_three_eq]]
      ring
    field_simp [hq3]
    linear_combination
      (QAnalogue.qInt q (n + 1) * QAnalogue.qInt q (n + 2) ^ 2 * QAnalogue.qInt q (n + 3)) * hpoly

/-- Specialization $q \mapsto q^2$, $a \to q$ of `\eqref{m3rising2a}` (`main.tex` L810):
$\sum_{k=1}^n q^{6n - 6k}[2k]_q [2k+1]_q [2k+2]_q [2k+3]_q [4k+3]_q =
\frac{[2n]_q [2n+1]_q [2n+2]_q [2n+3]_q [2n+4]_q [2n+5]_q}{[6]_q}$. -/
theorem q_m3_rising_sum_q2_q {K : Type*} [Field K] {q : K}
    (hq6 : QAnalogue.qInt q 6 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (6 * (n - k)) *
          (QAnalogue.qInt q (2 * k) * QAnalogue.qInt q (2 * k + 1) *
            QAnalogue.qInt q (2 * k + 2) * QAnalogue.qInt q (2 * k + 3) *
            QAnalogue.qInt q (4 * k + 3)) =
      QAnalogue.qInt q (2 * n) * QAnalogue.qInt q (2 * n + 1) *
        QAnalogue.qInt q (2 * n + 2) * QAnalogue.qInt q (2 * n + 3) *
        QAnalogue.qInt q (2 * n + 4) * QAnalogue.qInt q (2 * n + 5) /
        QAnalogue.qInt q 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), sum_Icc_pow_shift q 6 n, ih,
      Nat.sub_self, mul_zero, pow_zero, one_mul,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega, show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
      show 2 * (n + 1) + 3 = 2 * n + 5 by omega, show 2 * (n + 1) + 4 = 2 * n + 6 by omega,
      show 2 * (n + 1) + 5 = 2 * n + 7 by omega, show 2 * (n + 1) = 2 * n + 2 by omega,
      show 4 * (n + 1) + 3 = 4 * n + 7 by omega]
    apply mul_left_cancel₀ hq6
    have hpoly : q ^ 6 * (QAnalogue.qInt q (2 * n) * QAnalogue.qInt q (2 * n + 1)) +
        QAnalogue.qInt q 6 * QAnalogue.qInt q (4 * n + 7) =
      QAnalogue.qInt q (2 * n + 6) * QAnalogue.qInt q (2 * n + 7) := by
      rw [qInt_six_eq, qInt_four_mul_add q n 7, show 2 * n = 2 * n + 0 by omega,
        qInt_two_mul_add q n 0, qInt_two_mul_add q n 1, qInt_two_mul_add q n 6,
        qInt_two_mul_add q n 7, QAnalogue.qInt_zero, QAnalogue.qInt_one_right, qInt_six_eq,
        show QAnalogue.qInt q 7 = QAnalogue.qInt q 6 + q ^ 6 by rw [QAnalogue.qInt_succ],
        qInt_six_eq]
      ring
    field_simp [hq6]
    linear_combination
      (QAnalogue.qInt q (2 * n + 2) * QAnalogue.qInt q (2 * n + 3) *
        QAnalogue.qInt q (2 * n + 4) * QAnalogue.qInt q (2 * n + 5)) * hpoly

/-- Disproof of the printed formula in `main.tex` L814–817 (`arXiv:2310.20219v1`): at $n = 1$
and $q = 2 \in \mathbb{C}$ (satisfying $q \ne 0$, $q \ne 1$, and $[6]_q = 63 \ne 0$), the left-hand
side equals $9765$, whereas the printed right-hand side ending in $[2n+5]_q$ equals $19685$. -/
theorem not_m3rising2_q2_qinv_printed :
    ¬ (∀ (n : ℕ) (q : ℂ), q ≠ 0 → q ≠ 1 → QAnalogue.qInt q 6 ≠ 0 →
      ∑ k ∈ Finset.Icc 1 n, q ^ (6 * (n - k)) *
          (QAnalogue.qInt q (2 * k - 1) * QAnalogue.qInt q (2 * k) *
            QAnalogue.qInt q (2 * k + 1) * QAnalogue.qInt q (2 * k + 2) *
            QAnalogue.qInt q (4 * k + 1)) =
        QAnalogue.qInt q (2 * n - 1) * QAnalogue.qInt q (2 * n) *
          QAnalogue.qInt q (2 * n + 1) * QAnalogue.qInt q (2 * n + 2) *
          QAnalogue.qInt q (2 * n + 3) * QAnalogue.qInt q (2 * n + 5) /
          QAnalogue.qInt q 6) := by
  intro h
  have h1 := h 1 2 (by norm_num) (by norm_num) (by norm_num [QAnalogue.qInt_def])
  norm_num [QAnalogue.qInt_def] at h1

/-- Repaired $q \mapsto q^2$, $a \to q^{-1}$ specialization of `\eqref{m3rising2a}` (`main.tex`
L814–817, with $[2n+4]_q$ in place of $[2n+5]_q$):
$\sum_{k=1}^n q^{6n - 6k}[2k-1]_q [2k]_q [2k+1]_q [2k+2]_q [4k+1]_q =
\frac{[2n-1]_q [2n]_q [2n+1]_q [2n+2]_q [2n+3]_q [2n+4]_q}{[6]_q}$. -/
theorem m3rising2_q2_qinv {K : Type*} [Field K] {q : K}
    (hq6 : QAnalogue.qInt q 6 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (6 * (n - k)) *
          (QAnalogue.qInt q (2 * k - 1) * QAnalogue.qInt q (2 * k) *
            QAnalogue.qInt q (2 * k + 1) * QAnalogue.qInt q (2 * k + 2) *
            QAnalogue.qInt q (4 * k + 1)) =
      QAnalogue.qInt q (2 * n - 1) * QAnalogue.qInt q (2 * n) *
        QAnalogue.qInt q (2 * n + 1) * QAnalogue.qInt q (2 * n + 2) *
        QAnalogue.qInt q (2 * n + 3) * QAnalogue.qInt q (2 * n + 4) /
        QAnalogue.qInt q 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, mul_zero, pow_zero,
        one_mul, mul_one, show 2 * 1 - 1 = 1 by omega, show 2 * 1 = 2 by omega,
        show 2 * 1 + 1 = 3 by omega, show 2 * 1 + 2 = 4 by omega, show 4 * 1 + 1 = 5 by omega,
        show 2 * 1 + 4 = 6 by omega]
      rw [mul_div_cancel_right₀ _ hq6]
    | succ m =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), sum_Icc_pow_shift q 6 (m + 1), ih,
        Nat.sub_self, mul_zero, pow_zero, one_mul,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
        show 2 * (m + 1) + 2 = 2 * m + 4 by omega, show 2 * (m + 1) + 3 = 2 * m + 5 by omega,
        show 2 * (m + 1) + 4 = 2 * m + 6 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
        show 2 * (m + 1 + 1) - 1 = 2 * m + 3 by omega,
        show 2 * (m + 1 + 1) + 1 = 2 * m + 5 by omega,
        show 2 * (m + 1 + 1) + 2 = 2 * m + 6 by omega,
        show 2 * (m + 1 + 1) + 3 = 2 * m + 7 by omega,
        show 2 * (m + 1 + 1) + 4 = 2 * m + 8 by omega,
        show 2 * (m + 1 + 1) = 2 * m + 4 by omega,
        show 4 * (m + 1 + 1) + 1 = 4 * m + 9 by omega]
      apply mul_left_cancel₀ hq6
      have hpoly : q ^ 6 * (QAnalogue.qInt q (2 * m + 1) * QAnalogue.qInt q (2 * m + 2)) +
          QAnalogue.qInt q 6 * QAnalogue.qInt q (4 * m + 9) =
        QAnalogue.qInt q (2 * m + 7) * QAnalogue.qInt q (2 * m + 8) := by
        rw [qInt_six_eq, qInt_four_mul_add q m 9, show 2 * m = 2 * m + 0 by omega,
          qInt_two_mul_add q m 0, qInt_two_mul_add q m 1, qInt_two_mul_add q m 2,
          qInt_two_mul_add q m 7, qInt_two_mul_add q m 8, qInt_two_mul_add q m 9,
          QAnalogue.qInt_zero, QAnalogue.qInt_one_right, qInt_two_eq,
          show QAnalogue.qInt q 7 = QAnalogue.qInt q 6 + q ^ 6 by rw [QAnalogue.qInt_succ],
          show QAnalogue.qInt q 8 = QAnalogue.qInt q 6 + q ^ 6 + q ^ 7 by
            rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ],
          show QAnalogue.qInt q 9 = QAnalogue.qInt q 6 + q ^ 6 + q ^ 7 + q ^ 8 by
            rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_succ],
          qInt_six_eq]
        ring
      field_simp [hq6]
      linear_combination
        (QAnalogue.qInt q (2 * m + 3) * QAnalogue.qInt q (2 * m + 4) *
          QAnalogue.qInt q (2 * m + 5) * QAnalogue.qInt q (2 * m + 6)) * hpoly

end M3RisingSpecialCases

/-! ### Concrete joint intended-domain witnesses -/

section Witnesses

private lemma one_sub_pow_third_ne_zero_es {m : ℕ} (hm : m ≠ 0) :
    1 - (1 / 3 : ℂ) ^ m ≠ 0 := by
  intro h
  have hlt : ‖(1 / 3 : ℂ) ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (by norm_num) (by norm_num) hm
  rw [sub_eq_zero.mp h |>.symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_c_pow_third_ne_zero_es {c : ℕ} (hc : 1 < c) (m : ℕ) :
    1 - (1 / (c : ℂ)) * (1 / 3 : ℂ) ^ m ≠ 0 := by
  intro h
  have hlt : ‖(1 / (c : ℂ)) * (1 / 3 : ℂ) ^ m‖ < 1 := by
    rw [norm_mul, norm_pow, one_div, norm_inv, Complex.norm_natCast]
    have hc1 : (1 : ℝ) < (c : ℝ) := Nat.one_lt_cast.mpr hc
    have hinv : ((c : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg c))
      (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hinv
  rw [sub_eq_zero.mp h |>.symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_ab_zpow_third_ne_zero_es (z : ℤ) :
    1 - (1 / 5 : ℂ) * (1 / 3 : ℂ) ^ z / (1 / 7 : ℂ) ≠ 0 := by
  intro h
  have heq : (1 / 3 : ℂ) ^ z = 5 / 7 := by
    linear_combination -(5 / 7 : ℂ) * sub_eq_zero.mp h
  have hnorm : ‖(1 / 3 : ℂ) ^ z‖ = 5 / 7 := by rw [heq]; norm_num
  rw [norm_zpow, norm_div, norm_one, Complex.norm_ofNat, one_div] at hnorm
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz
    rw [zpow_natCast] at hnorm
    rcases z with _ | m
    · simp at hnorm; norm_num at hnorm
    · have hle : (3 : ℝ)⁻¹ ^ (m + 1) ≤ (3 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos m)
      norm_num at hle
      linarith
  · have hneg : 0 ≤ -z := by omega
    lift -z to ℕ using hneg with k hk
    have hzk : z = -(k : ℤ) := by omega
    rw [hzk, zpow_neg, zpow_natCast, inv_pow, inv_inv] at hnorm
    have hk0 : k ≠ 0 := by omega
    have hge : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr hk0)
    linarith

private lemma witness_abqNumber_ne_zero_es (m n z : ℕ) (hz : z ≠ 0) :
    abqNumber ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (m : ℂ))
      ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ (n : ℂ)) (1 / 3) (z : ℂ) ≠ 0 := by
  have hq : (1 / 3 : ℂ) ≠ 0 := by norm_num
  rw [abqNumber_def,
    mul_cpow_eq_es hq (by push_cast; ring : (m : ℂ) + (z : ℂ) = ((m + z : ℕ) : ℂ)),
    mul_cpow_two_eq_es hq (by push_cast; ring : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ)),
    mul_cpow_div_cpow_es hq (by push_cast; ring : (m : ℂ) - (n : ℂ) = (((m : ℤ) - n : ℤ) : ℂ)),
    mul_cpow_one_eq_es hq (by push_cast; ring : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ)),
    mul_cpow_eq_es hq (by push_cast; ring : (n : ℂ) + ((z : ℂ) + 1) = ((n + z + 1 : ℕ) : ℂ)),
    mul_cpow_mul_div_cpow_es hq
      (by push_cast; ring : (m : ℂ) + ((z : ℂ) - 1) - (n : ℂ) = (((m : ℤ) + z - 1 - n : ℤ) : ℂ)),
    Complex.cpow_natCast, Complex.cpow_natCast, Complex.cpow_natCast, Complex.cpow_natCast,
    Complex.cpow_natCast, Complex.cpow_intCast, Complex.cpow_intCast]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (one_sub_pow_third_ne_zero_es hz)
      (one_sub_c_pow_third_ne_zero_es (by norm_num) (m + z)))
      (one_sub_c_pow_third_ne_zero_es (by norm_num) (n + 2)))
      (one_sub_ab_zpow_third_ne_zero_es _))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (one_sub_c_pow_third_ne_zero_es (by norm_num) (m + 1)))
      (one_sub_c_pow_third_ne_zero_es (by norm_num) (n + z + 1)))
      (one_sub_ab_zpow_third_ne_zero_es _))

/-- Concrete joint intended-domain witness for `abq_odd_telescoping` at $a = 1/5$, $b = 1/7$,
$q = 1/3$, and $n = 2$. -/
theorem abq_odd_telescoping_witness :
    let a : ℂ := 1 / 5; let b : ℂ := 1 / 7; let q : ℂ := 1 / 3; let n : ℕ := 2
    a ≠ 0 ∧ b ≠ 0 ∧ q ≠ 0 ∧ 1 - q ≠ 0 ∧ 1 - a * q ^ 3 ≠ 0 ∧
      abqNumber a b q ((n : ℂ) + 1) * abqNumber (a * q ^ 2) (b * q) q ((n : ℂ) + 1) ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), abqWeight a b q (k : ℂ) *
          (abqNumber a b q ((k : ℂ) + 1) *
            abqNumber (a * q ^ (2 * (k : ℂ))) (b * q ^ (k : ℂ)) q 2 - 1) =
        abqWeight a b q 1 * abqNumber a b q ((n : ℂ) + 1) *
          abqNumber (a * q ^ 2) (b * q) q ((n : ℂ) + 1) := by
  intro a b q n
  have haq3 : 1 - a * q ^ 3 ≠ 0 := one_sub_c_pow_third_ne_zero_es (c := 5) (by norm_num) 3
  have hk : ∀ k ≤ n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0 ∧
      1 - a * q ^ ((k : ℂ) - 1) / b ≠ 0 ∧
      1 - a * q ^ (k : ℂ) / b ≠ 0 ∧
      1 - a * q ^ ((k : ℂ) + 1) / b ≠ 0 := fun k _ ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show 2 * (k : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      exact one_sub_c_pow_third_ne_zero_es (by norm_num) (2 * k + 1)
    · rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      exact one_sub_c_pow_third_ne_zero_es (by norm_num) (k + 1)
    · rw [show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      exact one_sub_c_pow_third_ne_zero_es (by norm_num) (k + 2)
    · rw [show (k : ℂ) + 3 = ((k + 3 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      exact one_sub_c_pow_third_ne_zero_es (by norm_num) (k + 3)
    · rw [show (k : ℂ) - 1 = (((k : ℤ) - 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
      exact one_sub_ab_zpow_third_ne_zero_es _
    · rw [Complex.cpow_natCast, ← zpow_natCast]; exact one_sub_ab_zpow_third_ne_zero_es _
    · rw [show (k : ℂ) + 1 = (((k : ℤ) + 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
      exact one_sub_ab_zpow_third_ne_zero_es _
  have hn1 : abqNumber a b q ((n : ℂ) + 1) ≠ 0 := by
    have h := witness_abqNumber_ne_zero_es 0 0 3 (by norm_num)
    rwa [Nat.cast_zero, Complex.cpow_zero, mul_one, mul_one,
      show ((3 : ℕ) : ℂ) = (n : ℂ) + 1 by simp only [n]; norm_num] at h
  have hn2 : abqNumber (a * q ^ 2) (b * q) q ((n : ℂ) + 1) ≠ 0 := by
    have h := witness_abqNumber_ne_zero_es 2 1 3 (by norm_num)
    rwa [show ((2 : ℕ) : ℂ) = 2 by norm_num, Complex.cpow_two,
      show ((1 : ℕ) : ℂ) = 1 by norm_num, Complex.cpow_one,
      show ((3 : ℕ) : ℂ) = (n : ℂ) + 1 by simp only [n]; norm_num] at h
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, haq3, mul_ne_zero hn1 hn2,
    abq_odd_telescoping (by norm_num) (by norm_num) (by norm_num) (by norm_num) haq3 n hk⟩

/-- Concrete joint intended-domain witness for `abq_even_sum` at $a = 1/5$, $b = 1/7$, $q = 1/3$,
and $n = 2$. -/
theorem abq_even_sum_witness :
    let a : ℂ := 1 / 5; let b : ℂ := 1 / 7; let q : ℂ := 1 / 3; let n : ℕ := 2
    abqNumber a b q (n : ℂ) * abqNumber a b q ((n : ℂ) + 1) ≠ 0 ∧
      ∑ k ∈ Finset.Icc 1 n, abqWeight a b q ((k : ℂ) - 1) *
          abqNumber (a * q ^ (2 * (k : ℂ) - 2)) (b * q ^ ((k : ℂ) - 1)) q 2 *
          abqNumber a b q (k : ℂ) =
        abqNumber a b q (n : ℂ) * abqNumber a b q ((n : ℂ) + 1) := by
  intro a b q n
  have hk : ∀ k < n, 1 - b * q ^ ((k : ℂ) + 1) ≠ 0 ∧
      1 - a * q ^ ((k : ℂ) - 1) / b ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 3) ≠ 0 ∧
      1 - a * q ^ ((k : ℂ) + 1) / b ≠ 0 ∧
      1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0 ∧
      1 - b * q ^ ((k : ℂ) + 2) ≠ 0 ∧
      1 - a * q ^ (k : ℂ) / b ≠ 0 := fun k _ ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      exact one_sub_c_pow_third_ne_zero_es (by norm_num) (k + 1)
    · rw [show (k : ℂ) - 1 = (((k : ℤ) - 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
      exact one_sub_ab_zpow_third_ne_zero_es _
    · rw [show (k : ℂ) + 3 = ((k + 3 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      exact one_sub_c_pow_third_ne_zero_es (by norm_num) (k + 3)
    · rw [show (k : ℂ) + 1 = (((k : ℤ) + 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
      exact one_sub_ab_zpow_third_ne_zero_es _
    · rw [show 2 * (k : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      exact one_sub_c_pow_third_ne_zero_es (by norm_num) (2 * k + 1)
    · rw [show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      exact one_sub_c_pow_third_ne_zero_es (by norm_num) (k + 2)
    · rw [Complex.cpow_natCast, ← zpow_natCast]; exact one_sub_ab_zpow_third_ne_zero_es _
  have hn1 : abqNumber a b q (n : ℂ) ≠ 0 := by
    have h := witness_abqNumber_ne_zero_es 0 0 2 (by norm_num)
    rwa [Nat.cast_zero, Complex.cpow_zero, mul_one, mul_one] at h
  have hn2 : abqNumber a b q ((n : ℂ) + 1) ≠ 0 := by
    have h := witness_abqNumber_ne_zero_es 0 0 3 (by norm_num)
    rwa [Nat.cast_zero, Complex.cpow_zero, mul_one, mul_one,
      show ((3 : ℕ) : ℂ) = (n : ℂ) + 1 by simp only [n]; norm_num] at h
  exact ⟨mul_ne_zero hn1 hn2, abq_even_sum (by norm_num) (by norm_num) (by norm_num) n hk⟩

/-- Concrete joint intended-domain witness for `aq_m3_rising_sum` at $a = 1/5$, $q = 1/3$, and
$n = 2$. -/
theorem aq_m3_rising_sum_witness :
    let a : ℂ := 1 / 5; let q : ℂ := 1 / 3; let n : ℕ := 2
    aqNumber a q (n : ℂ) * aqNumber a q ((n : ℂ) + 1) * aqNumber a q ((n : ℂ) + 2) ≠ 0 ∧
      ∑ k ∈ Finset.Icc 1 n, aqWeight a q ((k : ℂ) - 1) *
          aqNumber (a * q ^ (2 * (k : ℂ) - 2)) q 3 *
          aqNumber a q (k : ℂ) * aqNumber a q ((k : ℂ) + 1) =
        aqNumber a q (n : ℂ) * aqNumber a q ((n : ℂ) + 1) * aqNumber a q ((n : ℂ) + 2) := by
  intro a q n
  have haq_ne : ∀ m : ℕ, m ≠ 0 → aqNumber a q (m : ℂ) ≠ 0 := fun m hm ↦ by
    rw [aqNumber_def, Complex.cpow_natCast]
    have h1 : 1 - a * q ^ m ≠ 0 := one_sub_c_pow_third_ne_zero_es (c := 5) (by norm_num) m
    have h2 : 1 - a * q ≠ 0 := by
      rw [← pow_one q]
      exact one_sub_c_pow_third_ne_zero_es (c := 5) (by norm_num) 1
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero (one_sub_pow_third_ne_zero_es hm) h1)
        (mul_ne_zero (by norm_num) h2))
      (cpow_ne_zero_es (by norm_num) _)
  have hk : ∀ k < n, 1 - a * q ^ (2 * (k : ℂ) + 1) ≠ 0 := fun k _ ↦ by
    rw [show 2 * (k : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    exact one_sub_c_pow_third_ne_zero_es (by norm_num) (2 * k + 1)
  have h1 : aqNumber a q (n : ℂ) ≠ 0 := haq_ne 2 (by norm_num)
  have h2 : aqNumber a q ((n : ℂ) + 1) ≠ 0 := by
    convert haq_ne 3 (by norm_num) using 2; dsimp only [n]; norm_num
  have h3 : aqNumber a q ((n : ℂ) + 2) ≠ 0 := by
    convert haq_ne 4 (by norm_num) using 2; dsimp only [n]; norm_num
  exact ⟨mul_ne_zero (mul_ne_zero h1 h2) h3, aq_m3_rising_sum (by norm_num) n hk⟩

/-- Concrete non-vacuity witness at $q = 2 \in \mathbb{Q}$ and $n = 2$ certifying nonzero
$q$-integers and exact rational values for the Section 2 $q$-specializations (including the
repaired `m3rising2_q2_qinv`). -/
theorem q_specializations_witness :
    let q : ℚ := 2; let n : ℕ := 2
    (∀ j ∈ Finset.Icc 1 6, QAnalogue.qInt q j ≠ 0) ∧
      (∑ k ∈ Finset.range (n + 1),
          q ^ ((k : ℤ) - 1) * (QAnalogue.qInt q 2 * QAnalogue.qInt q (k + 1) - 1) =
        QAnalogue.qInt q (n + 1) ^ 2) ∧
      (∑ k ∈ Finset.Icc 1 n, q ^ (k - 1) * QAnalogue.qInt q k = QAnalogue.qBinom q (n + 1) 2) ∧
      (∑ k ∈ Finset.Icc 1 n, q ^ (6 * (n - k)) *
          (QAnalogue.qInt q (2 * k - 1) * QAnalogue.qInt q (2 * k) *
            QAnalogue.qInt q (2 * k + 1) * QAnalogue.qInt q (2 * k + 2) *
            QAnalogue.qInt q (4 * k + 1)) =
        QAnalogue.qInt q (2 * n - 1) * QAnalogue.qInt q (2 * n) *
          QAnalogue.qInt q (2 * n + 1) * QAnalogue.qInt q (2 * n + 2) *
          QAnalogue.qInt q (2 * n + 3) * QAnalogue.qInt q (2 * n + 4) /
          QAnalogue.qInt q 6) := by
  refine ⟨fun j hj ↦ ?_, q_odd_telescoping_right (by norm_num) 2,
    q_triangular_sum_right 2 2, m3rising2_q2_qinv (by norm_num [QAnalogue.qInt_def]) 2⟩
  fin_cases hj <;> norm_num [QAnalogue.qInt_def]

end Witnesses

end Papers.arxiv_2310_20219
