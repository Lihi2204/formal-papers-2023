module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Combinatorial
   Approach to Frobenius Numbers of Some Special Sequences (Complete Version)",
   arXiv:2303.07149v1, https://arxiv.org/abs/2303.07149v1, DOI:
   https://doi.org/10.1016/j.aam.2024.102719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07149.Reduction

/-!
# Almost Arithmetic Sequences and Initial-Gaps Arithmetic Progressions

This module formalizes Section 4 (almost arithmetic sequences and arithmetic progressions with
initial gaps), the concrete numerical example `(5, 16, 19, 22)`, and the Appendix rational-function
identity for initial-gaps progressions from Feihu Liu and Guoce Xin,
*A Combinatorial Approach to Frobenius Numbers of Some Special Sequences* (`arXiv:2303.07149v1`),
building directly on `Papers.arxiv_2303_07149.Reduction`.

## Main declarations

- `Papers.arxiv_2303_07149.optRepCount_arithProg`,
  `Papers.arxiv_2303_07149.aperyMin_arithProg`,
  `Papers.arxiv_2303_07149.numericalFrobenius_arithProg`,
  `Papers.arxiv_2303_07149.numericalGenus_arithProg`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_arithProg`,
  `Papers.arxiv_2303_07149.gapPowerSum_arithProg`:
  optimization count, Apéry minima, Frobenius number, genus, Sylvester sum, and arbitrary-order
  Bernoulli gap power sums for `(a, h*a + d, ..., h*a + k*d)`.
- `Papers.arxiv_2303_07149.notMem_closure_initialGaps_of_le`,
  `Papers.arxiv_2303_07149.optRepCount_initialGaps`,
  `Papers.arxiv_2303_07149.aperyMin_initialGaps`,
  `Papers.arxiv_2303_07149.numericalFrobenius_initialGaps`,
  `Papers.arxiv_2303_07149.numericalGenus_initialGaps`:
  infeasibility of `1 ≤ M ≤ K`, optimization count for `K + 1 ≤ M`, piecewise Apéry minima,
  Frobenius number, and two-branch genus formula for `(a, h*a + (K + 1)*d, ..., h*a + k*d)`
  under the repaired bound `K < a`.
- `Papers.arxiv_2303_07149.aperyPolynomial_initialGaps`,
  `Papers.arxiv_2303_07149.aperyPolynomial_initialGaps_of_one_le`:
  rational-function identity in `RatFunc F` for `S.aperyPolynomial F a` of an initial-gaps
  progression over any field `F`, with `1 +` restored and `q = 0` handled uniformly via
  `zpow ((q : ℤ) - 1)`, plus the `1 ≤ q` `Nat.pow` specialization.
- `Papers.arxiv_2303_07149.invariants_closure_five_sixteen_nineteen_twentyTwo`,
  `Papers.arxiv_2303_07149.initialGaps_sharpness_witness`:
  deduction of `numericalFrobenius = 33`, `numericalGenus = 17`, and `gapPowerSum 1 = 209` for
  `closure {5, 16, 19, 22}`, together with sharpness witnesses for `K < a`, the restored `1 +`,
  and the `r₁ ≤ K` genus branch.

## Source correspondence

Source file: `main.tex` (Section 4, lines 801–920 and 1104–1118;
Appendix, lines 1539–1551).
- `\label{lsf}` (lines 801–816): `Papers.arxiv_2303_07149.optRepCount_arithProg`,
  `Papers.arxiv_2303_07149.aperyMin_arithProg`,
  `Papers.arxiv_2303_07149.numericalFrobenius_arithProg`,
  `Papers.arxiv_2303_07149.numericalGenus_arithProg`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_arithProg`,
  `Papers.arxiv_2303_07149.gapPowerSum_arithProg`.
- Section 4 initial-gaps theorem (lines 875–920):
  `Papers.arxiv_2303_07149.notMem_closure_initialGaps_of_le`,
  `Papers.arxiv_2303_07149.optRepCount_initialGaps`,
  `Papers.arxiv_2303_07149.aperyMin_initialGaps`,
  `Papers.arxiv_2303_07149.numericalFrobenius_initialGaps`,
  `Papers.arxiv_2303_07149.numericalGenus_initialGaps`.
- Concrete example (lines 1104–1118):
  `Papers.arxiv_2303_07149.invariants_closure_five_sixteen_nineteen_twentyTwo`.
- Appendix `f(x)` proposition (lines 1539–1551):
  `Papers.arxiv_2303_07149.aperyPolynomial_initialGaps`,
  `Papers.arxiv_2303_07149.aperyPolynomial_initialGaps_of_one_le`.

Note on generality: unnecessary positivity assumptions (`1 ≤ h`, `1 ≤ d`, `1 ≤ μ`) and redundant
generator bounds (`k ≤ a - 1`, `2 ≤ a` when implied) are omitted where the identities hold, and
`Papers.arxiv_2303_07149.aperyPolynomial_initialGaps` uses `zpow ((q : ℤ) - 1)` so all `q : ℕ`
(including `q = 0`) are covered uniformly.

## Formalization notes

1. Section 4's initial-gaps theorem (lines 875–887) omits `K < a`. When `a ≤ K`, `r = K` exceeds
   `a - 1` and `N_{dr} = N_{dr}(1)` fails to index the nonzero residues modulo `a`: for
   `a = 2, h = 1, d = 1, K = 2, k = 5`, `closure {2, 5, 6, 7}` has Frobenius number `3` and genus
   `2`, whereas the unguarded formulas give `4` and `3`. We include `K < a` explicitly (verified in
   `Papers.arxiv_2303_07149.initialGaps_sharpness_witness`).
2. The Appendix proposition (lines 1539–1551) likewise omits `K < a` and omits the leading `1 +`
   (the `r = 0` term `X^0 = 1`) in `f(x)`.
   `Papers.arxiv_2303_07149.aperyPolynomial_initialGaps` restores both `K < a` and `1 +`.
-/

public section

namespace Papers.arxiv_2303_07149

open AddSubmonoid
open scoped Polynomial

section ArithmeticHelpers

private lemma div_ceil_of_mul_add {q j k : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (q * k + j + k - 1) / k = q + 1 := by
  have heq : q * k + j + k - 1 = (j - 1) + (q + 1) * k := by rw [add_mul, one_mul]; omega
  rw [heq, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]

private lemma div_ceil_eq_one_of_le {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (r + k - 1) / k = 1 := by
  simpa using div_ceil_of_mul_add (q := 0) (by omega) hr1 hrk

private lemma sum_Icc_one_add {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 (a + b), f r =
      (∑ r ∈ Finset.Icc 1 a, f r) + ∑ j ∈ Finset.Icc 1 b, f (a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    simp only [add_assoc]

private lemma sum_Icc_one_mul_add {M : Type*} [AddCommMonoid M] (q k r₁ : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 (q * k + r₁), f r =
      (∑ m ∈ Finset.range q, ∑ j ∈ Finset.Icc 1 k, f (m * k + j)) +
        ∑ j ∈ Finset.Icc 1 r₁, f (q * k + j) := by
  rw [sum_Icc_one_add]; congr 1
  induction q with | zero => simp | succ q ih =>
    rw [Nat.succ_mul, sum_Icc_one_add, ih, Finset.sum_range_succ]

private lemma sum_Icc_ceil_mul_add {M : Type*} [AddCommMonoid M] (s k r₁ : ℕ) (hk : 1 ≤ k)
    (hr₁ : r₁ < k) (g : ℕ → ℕ → M) :
    ∑ r ∈ Finset.Icc 1 (s * k + r₁), g ((r + k - 1) / k) r =
      (∑ m ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 k, g (m + 1) (m * k + j)) +
        ∑ j ∈ Finset.Icc 1 r₁, g (s + 1) (s * k + j) := by
  rw [sum_Icc_one_mul_add]; congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [div_ceil_of_mul_add hk (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [div_ceil_of_mul_add hk (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hr₁.le)]

private lemma sum_Icc_one_cast (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

private lemma sum_Icc_one_sq_cast (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

private lemma sum_range_succ_mul_cast (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℚ) + 1) * (m : ℚ) =
      ((n : ℚ) - 1) * (n : ℚ) * ((n : ℚ) + 1) / 3 := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_succ_sq_cast (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℚ) + 1) ^ 2 =
      (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_succ_cast (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℚ) + 1) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_Ico_one_aperyMin_mul_eq (S : AddSubmonoid ℕ) {a d : ℕ} (ha : 0 < a)
    (had : a.Coprime d) {M : Type*} [AddCommMonoid M] [IsLeftCancelAdd M] (f : ℕ → M) :
    ∑ r ∈ Finset.Ico 1 a, f (S.aperyMin a (d * r)) =
      ∑ r ∈ Finset.Ico 1 a, f (S.aperyMin a r) := by
  have hsum := sum_aperyMin_mul S ha had f
  have hrange : Finset.range a = insert 0 (Finset.Ico 1 a) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp), mul_zero,
    aperyMin_zero_right] at hsum
  exact add_left_cancel hsum

private lemma Ico_one_eq_Icc_one_sub {a : ℕ} (ha : 1 ≤ a) :
    Finset.Ico 1 a = Finset.Icc 1 (a - 1) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma sum_mul_single {n : ℕ} (f : Fin n → ℕ) (j : Fin n) (c : ℕ) :
    ∑ i : Fin n, f i * (Pi.single j c : Fin n → ℕ) i = f j * c := by
  simp [Pi.single_apply]

private lemma sum_single {n : ℕ} (j : Fin n) (c : ℕ) :
    ∑ i : Fin n, (Pi.single j c : Fin n → ℕ) i = c := by
  simp [Pi.single_apply]

private lemma optRepCount_of_witness {n k M : ℕ} {b : Fin n → ℕ}
    (hb : ∀ i, b i ≤ k) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hwit : ∀ s t : ℕ, t < k → M = s * k + (t + 1) →
      ∃ x : Fin n → ℕ, (∑ i, b i * x i = M) ∧ (∑ i, x i = s + 1)) :
    optRepCount b M = (M + k - 1) / k := by
  let s : ℕ := (M - 1) / k; let t : ℕ := (M - 1) % k
  have ht : t < k := Nat.mod_lt (M - 1) hk
  have hM_eq : M = s * k + (t + 1) := by
    have hdiv := Nat.div_add_mod (M - 1) k; rw [mul_comm k ((M - 1) / k)] at hdiv
    dsimp only [s, t]; omega
  obtain ⟨x, hx_sum, hx_cnt⟩ := hwit s t ht hM_eq
  have hopt : optRepCount b M = s + 1 := by
    refine (optRepCount_eq_iff (mem_closure_range_iff.mpr ⟨x, hx_sum⟩) (s + 1)).mpr
      ⟨⟨x, hx_sum, hx_cnt⟩, fun c ⟨y, hy_sum, hc⟩ ↦ ?_⟩
    subst hc
    have hle : M ≤ k * ∑ i, y i := by
      calc M = ∑ i, b i * y i := hy_sum.symm
        _ ≤ ∑ i, k * y i := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (y i) (hb i)
        _ = k * ∑ i, y i := by rw [Finset.mul_sum]
    by_contra! hlt
    have hmul : k * ∑ i, y i ≤ k * s := Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp hlt)
    rw [mul_comm k s] at hmul; omega
  rw [hopt, hM_eq]; exact (div_ceil_of_mul_add hk (by omega) (by omega)).symm

private lemma setGcd_arithProg {a h d k : ℕ} (had : a.Coprime d) (hk : 1 ≤ k) :
    Nat.setGcd (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1)))) = 1 := by
  refine Nat.dvd_one.mp ?_
  set c := Nat.setGcd (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))
  have hca : c ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have hmem : h * a + d * (0 + 1) ∈
      insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))) :=
    Set.mem_insert_of_mem a ⟨⟨0, hk⟩, rfl⟩
  have hcg0 : c ∣ h * a + d := by simpa using Nat.setGcd_dvd_of_mem hmem
  rw [← had.gcd_eq_one]
  exact Nat.dvd_gcd hca ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hca h)).mpr hcg0)

private lemma setGcd_initialGaps {a h d K k : ℕ} (had : a.Coprime d) (hk : 1 ≤ k)
    (hKk : 2 * K ≤ k - 1) :
    Nat.setGcd
        (insert a (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1)))) = 1 := by
  refine Nat.dvd_one.mp ?_
  set S₀ : Set ℕ := insert a (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1)))
  set c := Nat.setGcd S₀
  have hca : c ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have hcd : c ∣ d := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have hmem : h * a + d ∈ S₀ := Set.mem_insert_of_mem a ⟨⟨0, by omega⟩, by simp⟩
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hca h)).mpr (Nat.setGcd_dvd_of_mem hmem)
    · have hmem0 : h * a + d * (K + 1 + 0) ∈ S₀ := Set.mem_insert_of_mem a ⟨⟨0, by omega⟩, rfl⟩
      have h0 : c ∣ h * a + d * (K + 1) := by simpa using Nat.setGcd_dvd_of_mem hmem0
      have hmem1 : h * a + d * (K + 1) + d ∈ S₀ := by
        convert (Set.mem_insert_of_mem a ⟨⟨1, by omega⟩, rfl⟩ :
          h * a + d * (K + 1 + 1) ∈ S₀) using 1; ring
      exact (Nat.dvd_add_iff_right h0).mpr (Nat.setGcd_dvd_of_mem hmem1)
  rw [← had.gcd_eq_one]; exact Nat.dvd_gcd hca hcd

end ArithmeticHelpers

section AlmostArithmetic

private lemma mem_closure_arithProg {k M : ℕ} (hk : 1 ≤ k) :
    M ∈ AddSubmonoid.closure (Set.range (fun i : Fin k ↦ i.1 + 1)) :=
  mem_closure_range_iff.mpr ⟨Pi.single ⟨0, hk⟩ M, by simp [Pi.single_apply]⟩

/-- Minimum representation size `O_B(M)` for `B = (1, 2, ..., k)` and `1 ≤ M`:
`optRepCount (fun i : Fin k ↦ i.1 + 1) M = ⌈M / k⌉ = (M + k - 1) / k`. -/
theorem optRepCount_arithProg {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) :
    optRepCount (fun i : Fin k ↦ i.1 + 1) M = (M + k - 1) / k := by
  refine optRepCount_of_witness (fun i ↦ i.2) hk hM fun s t ht hM_eq ↦ ?_
  let iMax : Fin k := ⟨k - 1, by omega⟩; let iRem : Fin k := ⟨t, ht⟩
  refine ⟨Pi.single iMax s + Pi.single iRem 1, ?_, ?_⟩
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_single]
    rw [show iMax.1 + 1 = k by dsimp [iMax]; omega,
      show iRem.1 + 1 = t + 1 from rfl, mul_one, mul_comm k s, ← hM_eq]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]

/-- Explicit Apéry residue minima for an almost arithmetic sequence
`(a, h*a + d, h*a + 2*d, ..., h*a + k*d)` with `a.Coprime d`, `1 ≤ k`, and `r < a`:
`S.aperyMin a (d * r) = h * a * ((r + k - 1) / k) + d * r`. -/
theorem aperyMin_arithProg {a h d k r : ℕ} (had : a.Coprime d) (hk : 1 ≤ k) (hr : r < a) :
    (AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))).aperyMin a
        (d * r) =
      h * a * ((r + k - 1) / k) + d * r := by
  let b : Fin k → ℕ := fun i ↦ i.1 + 1
  have hopt_r : optRepCount b r = (r + k - 1) / k := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp [Nat.div_eq_of_lt (by omega : k - 1 < k)]
    · exact optRepCount_arithProg hk hr_pos
  have hbase := aperyMin_shift_eq_base (Nat.zero_lt_of_lt hr) had hr (setGcd_arithProg had hk)
    (mem_closure_arithProg hk) (fun m _ ↦ by
      rcases Nat.eq_zero_or_pos (m * a + r) with hm0 | hm_pos
      · have hr0 : r = 0 := by omega
        simp [hr0]
      · rw [hopt_r, optRepCount_arithProg hk hm_pos]
        exact Nat.add_le_add (Nat.mul_le_mul_right (h * a) (Nat.div_le_div_right (by omega)))
          (Nat.mul_le_mul_right d (by omega)))
  rw [hbase, hopt_r, mul_comm ((r + k - 1) / k) (h * a), mul_comm r d]

/-- Frobenius number of an almost arithmetic sequence
`AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h*a + d*(i.1 + 1))))` for `a.Coprime d`,
`2 ≤ a`, and `1 ≤ k`:
`g(A) = h * a * ((a - 2) / k + 1) + (d - 1) * (a - 1) - 1`. -/
theorem numericalFrobenius_arithProg {a h d k : ℕ} (had : a.Coprime d) (ha : 2 ≤ a)
    (hk : 1 ≤ k) :
    (AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 +
      1))))).numericalFrobenius =
      (h : ℤ) * (a : ℤ) * ((((a - 2) / k : ℕ) : ℤ) + 1) +
        ((d : ℤ) - 1) * ((a : ℤ) - 1) - 1 := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))
  have ha_pos : 0 < a := by omega
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_arithProg had hk)
  have hsup_eq : (Finset.range a).sup (S.aperyMin a) =
      h * a * ((a - 2) / k + 1) + d * (a - 1) := by
    rw [← sup_aperyMin_mul S ha_pos had]
    refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
    · have hr_lt : r < a := Finset.mem_range.mp hr
      rw [aperyMin_arithProg had hk hr_lt]
      have hceil : (r + k - 1) / k ≤ (a - 2) / k + 1 := by
        have h1 : (r + k - 1) / k ≤ (a - 1 + k - 1) / k := Nat.div_le_div_right (by omega)
        rwa [show a - 1 + k - 1 = (a - 2) + k by omega, Nat.add_div_right _ hk] at h1
      exact Nat.add_le_add (Nat.mul_le_mul_left (h * a) hceil) (Nat.mul_le_mul_left d (by omega))
    · have hle := Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
        (Finset.mem_range.mpr (by omega : a - 1 < a))
      rwa [aperyMin_arithProg had hk (by omega : a - 1 < a),
        show a - 1 + k - 1 = (a - 2) + k by omega, Nat.add_div_right _ hk] at hle
  rw [numericalFrobenius_eq_sup_aperyMin hS (AddSubmonoid.subset_closure (Set.mem_insert a _))
    ha_pos, hsup_eq]
  push_cast [show 1 ≤ a by omega]; ring

private lemma sum_Ico_ceil_arithProg {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Ico 1 a, (((r + k - 1) / k : ℕ) : ℚ) =
      ((((a - 1) / k : ℕ) : ℚ) + 1) * ((a : ℚ) - 1 - (k : ℚ) / 2 * (((a - 1) / k : ℕ) : ℚ)) := by
  let s : ℕ := (a - 1) / k; let r₁ : ℕ := (a - 1) % k
  have hr₁ : r₁ < k := Nat.mod_lt (a - 1) hk
  have hdiv : a - 1 = s * k + r₁ := by
    have := Nat.div_add_mod (a - 1) k; rw [mul_comm k ((a - 1) / k)] at this; exact this.symm
  have hs_eq : (s * k + r₁) / k = s := by
    rw [mul_comm s k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr₁, add_zero]
  rw [Ico_one_eq_Icc_one_sub ha, hdiv, sum_Icc_ceil_mul_add s k r₁ hk hr₁ (fun c _ ↦ (c : ℚ)),
    hs_eq]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    show k + 1 - 1 = k by omega, Nat.cast_add, Nat.cast_one]
  rw [← Finset.mul_sum, sum_range_succ_cast]
  have haq : (r₁ : ℚ) = (a : ℚ) - 1 - (s : ℚ) * (k : ℚ) := by
    have hnat : ((a - 1 : ℕ) : ℚ) = ((s * k + r₁ : ℕ) : ℚ) := by rw [hdiv]
    push_cast [ha] at hnat; linarith
  rw [haq]; ring

/-- Sylvester number (genus) of an almost arithmetic sequence
`AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h*a + d*(i.1 + 1))))` for `a.Coprime d`,
`1 ≤ a`, and `1 ≤ k`:
`n(A) = h * ((a - 1) / k + 1) * (a - 1 - k / 2 * ((a - 1) / k)) + (d - 1) * (a - 1) / 2`. -/
theorem numericalGenus_arithProg {a h d k : ℕ} (had : a.Coprime d) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ((AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 +
      1))))).numericalGenus : ℚ) =
      (h : ℚ) * ((((a - 1) / k : ℕ) : ℚ) + 1) *
          ((a : ℚ) - 1 - (k : ℚ) / 2 * (((a - 1) / k : ℕ) : ℚ)) +
        ((d : ℚ) - 1) * ((a : ℚ) - 1) / 2 := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))
  have ha_pos : 0 < a := by omega
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_arithProg had hk)
  rw [numericalGenus_eq_sum_Ico_aperyMin hS (AddSubmonoid.subset_closure (Set.mem_insert a _))
      ha_pos,
    ← sum_Ico_one_aperyMin_mul_eq S ha_pos had (fun n ↦ (n : ℚ))]
  have hsum : ∑ r ∈ Finset.Ico 1 a, (S.aperyMin a (d * r) : ℚ) =
      (h : ℚ) * (a : ℚ) * ∑ r ∈ Finset.Ico 1 a, (((r + k - 1) / k : ℕ) : ℚ) +
        (d : ℚ) * ((a : ℚ) * ((a : ℚ) - 1) / 2) := by
    have hr_sum : ∑ r ∈ Finset.Ico 1 a, (r : ℚ) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
      rw [Ico_one_eq_Icc_one_sub ha, sum_Icc_one_cast]; push_cast [ha]; ring
    rw [← hr_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [aperyMin_arithProg had hk (Finset.mem_Ico.mp hr).2]; push_cast; ring
  rw [hsum, sum_Ico_ceil_arithProg ha hk]; field_simp [ha0]; ring

private lemma sum_Icc_ceil_sq_arithProg {s k r₁ : ℕ} (hk : 1 ≤ k) (hr₁ : r₁ < k) :
    ∑ r ∈ Finset.Icc 1 (s * k + r₁), (((r + k - 1) / k : ℕ) : ℚ) ^ 2 =
      (k : ℚ) * ((s : ℚ) * ((s : ℚ) + 1) * (2 * (s : ℚ) + 1) / 6) +
        (r₁ : ℚ) * ((s : ℚ) + 1) ^ 2 := by
  rw [sum_Icc_ceil_mul_add s k r₁ hk hr₁ (fun c _ ↦ (c : ℚ) ^ 2)]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    show k + 1 - 1 = k by omega, Nat.cast_add, Nat.cast_one]
  rw [← Finset.mul_sum, sum_range_succ_sq_cast]

private lemma sum_Icc_mul_ceil_arithProg {s k r₁ : ℕ} (hk : 1 ≤ k) (hr₁ : r₁ < k) :
    ∑ r ∈ Finset.Icc 1 (s * k + r₁), (r : ℚ) * (((r + k - 1) / k : ℕ) : ℚ) =
      (k : ℚ) ^ 2 * (((s : ℚ) - 1) * (s : ℚ) * ((s : ℚ) + 1) / 3) +
        (k : ℚ) * ((k : ℚ) + 1) / 2 * ((s : ℚ) * ((s : ℚ) + 1) / 2) +
        ((s : ℚ) + 1) * ((r₁ : ℚ) * (s : ℚ) * (k : ℚ) + (r₁ : ℚ) * ((r₁ : ℚ) + 1) / 2) := by
  rw [sum_Icc_ceil_mul_add s k r₁ hk hr₁ (fun c r ↦ (r : ℚ) * (c : ℚ))]
  have h1 : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 k, ((m * k + j : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) =
      (k : ℚ) ^ 2 * (((m : ℚ) + 1) * (m : ℚ)) +
        (k : ℚ) * ((k : ℚ) + 1) / 2 * ((m : ℚ) + 1) := fun m ↦ by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_mul, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul, ← Finset.sum_mul,
      sum_Icc_one_cast]; ring
  have h2 : ∑ j ∈ Finset.Icc 1 r₁, ((s * k + j : ℕ) : ℚ) * ((s + 1 : ℕ) : ℚ) =
      ((s : ℚ) + 1) * ((r₁ : ℚ) * (s : ℚ) * (k : ℚ) + (r₁ : ℚ) * ((r₁ : ℚ) + 1) / 2) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_mul, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.sum_mul,
      sum_Icc_one_cast]; ring
  rw [Finset.sum_congr rfl (fun m _ ↦ h1 m), h2, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_range_succ_mul_cast, sum_range_succ_cast]

/-- Sylvester sum `G_1(A)` of an almost arithmetic sequence
`AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h*a + d*(i.1 + 1))))` for `a.Coprime d`,
`1 ≤ a`, `1 ≤ k`, and `a - 1 = s * k + r₁` with `r₁ < k`. -/
theorem gapPowerSum_one_arithProg {a h d k s r₁ : ℕ} (had : a.Coprime d) (ha : 1 ≤ a)
    (hk : 1 ≤ k) (hdiv : a - 1 = s * k + r₁) (hr₁ : r₁ < k) :
    ((AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 +
      1))))).gapPowerSum 1 : ℚ) =
      (a : ℚ) * ((s : ℚ) + 1) * (h : ℚ) ^ 2 / 6 *
          ((k : ℚ) * (s : ℚ) ^ 2 + (k : ℚ) * (s : ℚ) / 2 +
            3 * (s : ℚ) * (r₁ : ℚ) + 3 * (r₁ : ℚ)) +
        ((a : ℚ) - 1) * ((d : ℚ) - 1) / 6 *
          ((a : ℚ) * (d : ℚ) - (d : ℚ) / 2 - (a : ℚ) / 2 - 1 / 2) -
        (h : ℚ) * ((s : ℚ) + 1) / 4 *
          (-(4 / 3 : ℚ) * (d : ℚ) * (k : ℚ) ^ 2 * (s : ℚ) ^ 2 +
            ((k : ℚ) * (d : ℚ) / 3 - 4 * (d : ℚ) * (r₁ : ℚ) - (d : ℚ) + (a : ℚ)) *
              (k : ℚ) * (s : ℚ) +
            2 * (r₁ : ℚ) * (-(r₁ : ℚ) * (d : ℚ) - (d : ℚ) + (a : ℚ))) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))
  have ha_pos : 0 < a := by omega
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_arithProg had hk)
  rw [gapPowerSum_one_eq_sum_Ico_aperyMin hS (AddSubmonoid.subset_closure (Set.mem_insert a _))
      ha_pos,
    ← sum_Ico_one_aperyMin_mul_eq S ha_pos had (fun n ↦ (n : ℚ) ^ 2),
    ← sum_Ico_one_aperyMin_mul_eq S ha_pos had (fun n ↦ (n : ℚ))]
  have hsum1 : ∑ r ∈ Finset.Ico 1 a, (S.aperyMin a (d * r) : ℚ) =
      (h : ℚ) * (a : ℚ) * ∑ r ∈ Finset.Ico 1 a, (((r + k - 1) / k : ℕ) : ℚ) +
        (d : ℚ) * ((a : ℚ) * ((a : ℚ) - 1) / 2) := by
    have hr1 : ∑ r ∈ Finset.Ico 1 a, (r : ℚ) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
      rw [Ico_one_eq_Icc_one_sub ha, sum_Icc_one_cast]; push_cast [ha]; ring
    rw [← hr1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [aperyMin_arithProg had hk (Finset.mem_Ico.mp hr).2]; push_cast; ring
  have hsum2 : ∑ r ∈ Finset.Ico 1 a, (S.aperyMin a (d * r) : ℚ) ^ 2 =
      (h : ℚ) ^ 2 * (a : ℚ) ^ 2 *
          ∑ r ∈ Finset.Ico 1 a, (((r + k - 1) / k : ℕ) : ℚ) ^ 2 +
        2 * (h : ℚ) * (a : ℚ) * (d : ℚ) *
          ∑ r ∈ Finset.Ico 1 a, (r : ℚ) * (((r + k - 1) / k : ℕ) : ℚ) +
        (d : ℚ) ^ 2 * (((a : ℚ) - 1) * (a : ℚ) * (2 * (a : ℚ) - 1) / 6) := by
    have hr2 : ∑ r ∈ Finset.Ico 1 a, (r : ℚ) ^ 2 =
        ((a : ℚ) - 1) * (a : ℚ) * (2 * (a : ℚ) - 1) / 6 := by
      rw [Ico_one_eq_Icc_one_sub ha, sum_Icc_one_sq_cast]; push_cast [ha]; ring
    rw [← hr2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [aperyMin_arithProg had hk (Finset.mem_Ico.mp hr).2]; push_cast; ring
  have hs_eq : (a - 1) / k = s := by
    rw [hdiv, mul_comm s k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr₁, add_zero]
  have haq : (a : ℚ) = (s : ℚ) * (k : ℚ) + (r₁ : ℚ) + 1 := by
    have hq := congrArg (Nat.cast : ℕ → ℚ) (show a = s * k + r₁ + 1 by omega)
    push_cast at hq; exact hq
  rw [hsum2, hsum1, sum_Ico_ceil_arithProg ha hk, hs_eq, Ico_one_eq_Icc_one_sub ha, hdiv,
    sum_Icc_ceil_sq_arithProg hk hr₁, sum_Icc_mul_ceil_arithProg hk hr₁]
  field_simp [ha0]; rw [haq]; ring

/-- Arbitrary-order Bernoulli gap power-sum formula `G_μ(A)` for an almost arithmetic sequence
`AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h*a + d*(i.1 + 1))))` for `a.Coprime d`,
`1 ≤ a`, `1 ≤ k`, and all `μ : ℕ`. -/
theorem gapPowerSum_arithProg {a h d k : ℕ} (had : a.Coprime d) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (μ : ℕ) :
    ((AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 +
      1))))).gapPowerSum μ : ℚ) =
      ((μ + 1 : ℚ)⁻¹) * ∑ κ ∈ Finset.range (μ + 1),
        (((μ + 1).choose κ : ℚ) * bernoulli κ * (a : ℚ) ^ ((κ : ℤ) - 1) *
          ∑ r ∈ Finset.Ico 1 a,
            ((h : ℚ) * (a : ℚ) * (((r + k - 1) / k : ℕ) : ℚ) + (d : ℚ) * (r : ℚ)) ^
              (μ + 1 - κ)) +
        bernoulli (μ + 1) / (μ + 1 : ℚ) * ((a : ℚ) ^ (μ + 1) - 1) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))
  have ha_pos : 0 < a := by omega
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_arithProg had hk)
  rw [gapPowerSum_eq_sum_bernoulli_aperyMin hS (AddSubmonoid.subset_closure (Set.mem_insert a _))
    ha_pos μ]
  congr 2; refine Finset.sum_congr rfl fun κ _ ↦ ?_; congr 1
  rw [← sum_Ico_one_aperyMin_mul_eq S ha_pos had (fun n ↦ (n : ℚ) ^ (μ + 1 - κ))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [aperyMin_arithProg had hk (Finset.mem_Ico.mp hr).2]; push_cast; ring

end AlmostArithmetic

section InitialGaps

/-- No integer `1 ≤ M ≤ K` lies in the submonoid generated by `{K + 1, ..., k}`. -/
theorem notMem_closure_initialGaps_of_le {k K M : ℕ} (hM1 : 1 ≤ M) (hMK : M ≤ K) :
    M ∉ AddSubmonoid.closure (Set.range (fun i : Fin (k - K) ↦ K + 1 + i.1)) := by
  rw [mem_closure_range_iff]; rintro ⟨x, hx⟩
  by_cases hx0 : ∀ i, x i = 0
  · simp [hx0] at hx; omega
  · push Not at hx0; obtain ⟨i, hi⟩ := hx0
    have hsingle : (K + 1 + i.1) * x i ≤ ∑ j : Fin (k - K), (K + 1 + j.1) * x j :=
      Finset.single_le_sum (f := fun j : Fin (k - K) ↦ (K + 1 + j.1) * x j)
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hmul : K + 1 ≤ (K + 1 + i.1) * x i :=
      (Nat.le_mul_of_pos_right (K + 1 + i.1) (Nat.pos_of_ne_zero hi)).trans' (by omega)
    omega

private lemma witness_initialGaps_of_decomp {k K M s t : ℕ} (hKk : 2 * K ≤ k - 1)
    (hM : K + 1 ≤ M) (ht : t < k) (hM_eq : M = s * k + (t + 1)) :
    ∃ x : Fin (k - K) → ℕ,
      (∑ i : Fin (k - K), (K + 1 + i.1) * x i = M) ∧ (∑ i : Fin (k - K), x i = s + 1) := by
  let iMax : Fin (k - K) := ⟨k - K - 1, by omega⟩
  by_cases hKt : K ≤ t
  · let iRem : Fin (k - K) := ⟨t - K, by omega⟩
    refine ⟨Pi.single iMax s + Pi.single iRem 1, ?_, ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_single]
      rw [show K + 1 + iMax.1 = k by dsimp [iMax]; omega,
        show K + 1 + iRem.1 = t + 1 by dsimp [iRem]; omega, mul_one, mul_comm k s, ← hM_eq]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]
  · have ht_lt : t < K := Nat.lt_of_not_ge hKt
    have hs_pos : 1 ≤ s := by
      by_contra! hs0; have hs_eq : s = 0 := Nat.lt_one_iff.mp hs0
      rw [hs_eq, zero_mul, zero_add] at hM_eq; omega
    let jMid : Fin (k - K) := ⟨k + t - 2 * K - 1, by omega⟩
    let iMin : Fin (k - K) := ⟨0, by omega⟩
    refine ⟨Pi.single iMax (s - 1) + Pi.single jMid 1 + Pi.single iMin 1, ?_, ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_single]
      rw [show K + 1 + iMax.1 = k by dsimp [iMax]; omega,
        show K + 1 + jMid.1 = k + t - K by dsimp [jMid]; omega,
        show K + 1 + iMin.1 = K + 1 by rfl, mul_one, mul_one]
      have hsub : k * (s - 1) + k = s * k := by
        rw [mul_comm k (s - 1), ← add_one_mul, Nat.sub_add_cancel hs_pos]
      omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]; omega

/-- Minimum representation size `O_B(M)` for `B = (K + 1, ..., k)` when `1 ≤ k`, `2 * K ≤ k - 1`,
and `K + 1 ≤ M`: `optRepCount (fun i : Fin (k - K) ↦ K + 1 + i.1) M = (M + k - 1) / k`. -/
theorem optRepCount_initialGaps {k K M : ℕ} (hk : 1 ≤ k) (hKk : 2 * K ≤ k - 1)
    (hM : K + 1 ≤ M) :
    optRepCount (fun i : Fin (k - K) ↦ K + 1 + i.1) M = (M + k - 1) / k :=
  optRepCount_of_witness (fun i ↦ by omega) hk (by omega)
    fun _ _ ht hM_eq ↦ witness_initialGaps_of_decomp hKk hM ht hM_eq

private lemma mem_closure_initialGaps_of_le {k K M : ℕ} (hk : 1 ≤ k) (hKk : 2 * K ≤ k - 1)
    (hM : K + 1 ≤ M) :
    M ∈ AddSubmonoid.closure (Set.range (fun i : Fin (k - K) ↦ K + 1 + i.1)) := by
  have hdiv := Nat.div_add_mod (M - 1) k; rw [mul_comm k ((M - 1) / k)] at hdiv
  obtain ⟨x, hx, _⟩ := witness_initialGaps_of_decomp hKk hM (Nat.mod_lt (M - 1) hk)
    (by omega : M = (M - 1) / k * k + ((M - 1) % k + 1))
  exact mem_closure_range_iff.mpr ⟨x, hx⟩

/-- Explicit Apéry residue minima for an initial-gaps arithmetic progression
`AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k - K) ↦ h*a + d*(K + 1 + i.1))))` under
`a.Coprime d`, `1 ≤ k`, `2 * K ≤ k - 1`, `K < a`, and `1 ≤ r < a`. -/
theorem aperyMin_initialGaps {a h d K k r : ℕ} (had : a.Coprime d) (hk : 1 ≤ k)
    (hKk : 2 * K ≤ k - 1) (hKa : K < a) (hr1 : 1 ≤ r) (hra : r < a) :
    (AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 +
      i.1))))).aperyMin
        a (d * r) =
      if r ≤ K then h * a * ((a + r + k - 1) / k) + d * (a + r)
      else h * a * ((r + k - 1) / k) + d * r := by
  let b : Fin (k - K) → ℕ := fun i ↦ K + 1 + i.1
  have ha : 0 < a := Nat.zero_lt_of_lt hra
  have hgcd : Nat.setGcd (insert a (Set.range (fun i : Fin (k - K) ↦ h * a + d * b i))) = 1 :=
    setGcd_initialGaps had hk hKk
  by_cases hrK : r ≤ K
  · simp only [hrK, ↓reduceIte]
    have har_le : K + 1 ≤ a + r := by omega
    have hstep := aperyMin_shift_eq_step_one ha had hra hgcd
      (notMem_closure_initialGaps_of_le hr1 hrK) (mem_closure_initialGaps_of_le hk hKk har_le)
      fun m hm _ ↦ by
        have hle_ma : a + r ≤ m * a + r := Nat.add_le_add_right (Nat.le_mul_of_pos_left a hm) r
        rw [optRepCount_initialGaps hk hKk har_le,
          optRepCount_initialGaps hk hKk (har_le.trans hle_ma)]
        exact Nat.add_le_add (Nat.mul_le_mul_right (h * a) (Nat.div_le_div_right (by omega)))
          (Nat.mul_le_mul_right d hle_ma)
    rw [hstep, optRepCount_initialGaps hk hKk har_le,
      mul_comm ((a + r + k - 1) / k) (h * a), mul_comm (a + r) d]
  · simp only [hrK, ↓reduceIte]
    have hr_le : K + 1 ≤ r := Nat.lt_of_not_ge hrK
    have hbase := aperyMin_shift_eq_base ha had hra hgcd
      (mem_closure_initialGaps_of_le hk hKk hr_le) fun m _ ↦ by
        rw [optRepCount_initialGaps hk hKk hr_le, optRepCount_initialGaps hk hKk (by omega)]
        exact Nat.add_le_add (Nat.mul_le_mul_right (h * a) (Nat.div_le_div_right (by omega)))
          (Nat.mul_le_mul_right d (by omega))
    rw [hbase, optRepCount_initialGaps hk hKk hr_le, mul_comm ((r + k - 1) / k) (h * a),
      mul_comm r d]

/-- Frobenius number of an initial-gaps arithmetic progression
`AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k - K) ↦ h*a + d*(K + 1 + i.1))))` under
`a.Coprime d`, `1 ≤ K`, `2 * K ≤ k - 1`, and `K < a`:
`g(A) = h * a * ((a + K + k - 1) / k) + d * (a + K) - a`. -/
theorem numericalFrobenius_initialGaps {a h d K k : ℕ} (had : a.Coprime d) (hK : 1 ≤ K)
    (hKk : 2 * K ≤ k - 1) (hKa : K < a) :
    (AddSubmonoid.closure (insert a
        (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))))).numericalFrobenius =
      (h : ℤ) * (a : ℤ) * (((a + K + k - 1) / k : ℕ) : ℤ) +
        (d : ℤ) * ((a : ℤ) + (K : ℤ)) - (a : ℤ) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 +
    i.1))))
  have hk : 1 ≤ k := by omega
  have ha_pos : 0 < a := by omega
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_initialGaps had hk hKk)
  have hsup_eq : (Finset.range a).sup (S.aperyMin a) =
      h * a * ((a + K + k - 1) / k) + d * (a + K) := by
    rw [← sup_aperyMin_mul S ha_pos had]
    refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
    · have hr_lt : r < a := Finset.mem_range.mp hr
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp [mul_zero, aperyMin_zero_right]
      · rw [aperyMin_initialGaps had hk hKk hKa hr_pos hr_lt]
        split_ifs <;> exact Nat.add_le_add
          (Nat.mul_le_mul_left (h * a) (Nat.div_le_div_right (by omega)))
          (Nat.mul_le_mul_left d (by omega))
    · have hle := Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r)) (Finset.mem_range.mpr hKa)
      rw [aperyMin_initialGaps had hk hKk hKa hK hKa] at hle; simpa using hle
  rw [numericalFrobenius_eq_sup_aperyMin hS (AddSubmonoid.subset_closure (Set.mem_insert a _))
    ha_pos, hsup_eq]
  push_cast; ring

private lemma sum_Ico_ceil_initialGaps {a K k q r₁ : ℕ} (hk : 1 ≤ k) (hKk : 2 * K ≤ k - 1)
    (hKa : K < a) (hdiv : a + K = q * k + r₁) (hr₁ : r₁ < k) :
    ∑ r ∈ Finset.Ico 1 (K + 1), (((a + r + k - 1) / k : ℕ) : ℚ) +
        ∑ r ∈ Finset.Ico (K + 1) a, (((r + k - 1) / k : ℕ) : ℚ) =
      if K + 1 ≤ r₁ then
        ((q : ℚ) + 1) * ((q : ℚ) * (k : ℚ) / 2 + (r₁ : ℚ) - 1) - (K : ℚ)
      else
        ((q : ℚ) + 1) * ((q : ℚ) * (k : ℚ) / 2 + (r₁ : ℚ)) - (K : ℚ) - (q : ℚ) := by
  let g : ℕ → ℚ := fun r ↦ (((r + k - 1) / k : ℕ) : ℚ)
  have hIcc_a : Finset.Icc 1 a = insert a (Finset.Ico 1 a) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hIcc1K : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hcomb : ∑ r ∈ Finset.Ico 1 (K + 1), g (a + r) + ∑ r ∈ Finset.Ico (K + 1) a, g r =
      ∑ r ∈ Finset.Icc 1 (a + K), g r - ∑ r ∈ Finset.Icc 1 K, g r - g a := by
    rw [sum_Icc_one_add a K g, hIcc_a, Finset.sum_insert (by simp),
      ← Finset.sum_Ico_consecutive g (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ a), ← hIcc1K]
    ring
  have h1K : ∑ r ∈ Finset.Icc 1 K, g r = (K : ℚ) := by
    have hcongr : ∑ r ∈ Finset.Icc 1 K, g r = ∑ _r ∈ Finset.Icc 1 K, (1 : ℚ) :=
      Finset.sum_congr rfl fun r hr ↦ by
        dsimp only [g]
        rw [div_ceil_eq_one_of_le (Finset.mem_Icc.mp hr).1
          ((Finset.mem_Icc.mp hr).2.trans (by omega)), Nat.cast_one]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have htot : ∑ r ∈ Finset.Icc 1 (a + K), g r =
      ((q : ℚ) + 1) * ((q : ℚ) * (k : ℚ) / 2 + (r₁ : ℚ)) := by
    have haK_pos : 1 ≤ a + K + 1 := by omega
    have heq := sum_Ico_ceil_arithProg (a := a + K + 1) haK_pos hk
    rw [Ico_one_eq_Icc_one_sub haK_pos, Nat.add_sub_cancel] at heq
    have hq_eq : (a + K) / k = q := by
      rw [hdiv, mul_comm q k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr₁, add_zero]
    rw [hq_eq] at heq
    have hq : (a : ℚ) + (K : ℚ) = (q : ℚ) * (k : ℚ) + (r₁ : ℚ) := by
      have := congrArg (Nat.cast : ℕ → ℚ) hdiv; push_cast at this; exact this
    change ∑ r ∈ Finset.Icc 1 (a + K), (((r + k - 1) / k : ℕ) : ℚ) = _
    rw [heq]; push_cast; rw [hq]; ring
  rw [hcomb, htot, h1K]
  split_ifs with hKr
  · have ha_eq : a = q * k + (r₁ - K) := by omega
    have hca : g a = (q : ℚ) + 1 := by
      dsimp only [g]; rw [ha_eq, div_ceil_of_mul_add hk (by omega) (by omega)]; push_cast; ring
    rw [hca]; ring
  · have hq_pos : 1 ≤ q := by
      by_contra! hq0; have hq_eq : q = 0 := Nat.lt_one_iff.mp hq0
      rw [hq_eq, zero_mul, zero_add] at hdiv; omega
    have ha_eq : a = (q - 1) * k + (k + r₁ - K) := by
      have hqk : q * k = (q - 1) * k + k := by rw [← add_one_mul, Nat.sub_add_cancel hq_pos]
      omega
    have hca : g a = (q : ℚ) := by
      dsimp only [g]
      rw [ha_eq, div_ceil_of_mul_add hk (by omega) (by omega), Nat.sub_add_cancel hq_pos]
    rw [hca]

/-- Two-branch Sylvester number (genus) formula for an initial-gaps arithmetic progression
`AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k - K) ↦ h*a + d*(K + 1 + i.1))))` under
`a.Coprime d`, `1 ≤ k`, `2 * K ≤ k - 1`, `K < a`, and `a + K = q * k + r₁` with `r₁ < k`. -/
theorem numericalGenus_initialGaps {a h d K k q r₁ : ℕ} (had : a.Coprime d) (hk : 1 ≤ k)
    (hKk : 2 * K ≤ k - 1) (hKa : K < a) (hdiv : a + K = q * k + r₁) (hr₁ : r₁ < k) :
    ((AddSubmonoid.closure (insert a
        (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))))).numericalGenus : ℚ) =
      if K + 1 ≤ r₁ then
        (h : ℚ) * (((q : ℚ) + 1) * ((q : ℚ) * (k : ℚ) / 2 + (r₁ : ℚ) - 1) - (K : ℚ)) +
          ((a : ℚ) - 1) * ((d : ℚ) - 1) / 2 + (K : ℚ) * (d : ℚ)
      else
        (h : ℚ) * (((q : ℚ) + 1) * ((q : ℚ) * (k : ℚ) / 2 + (r₁ : ℚ)) - (K : ℚ) - (q : ℚ)) +
          ((a : ℚ) - 1) * ((d : ℚ) - 1) / 2 + (K : ℚ) * (d : ℚ) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 +
    i.1))))
  have ha_pos : 0 < a := by omega
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_initialGaps had hk hKk)
  rw [numericalGenus_eq_sum_Ico_aperyMin hS (AddSubmonoid.subset_closure (Set.mem_insert a _))
      ha_pos,
    ← sum_Ico_one_aperyMin_mul_eq S ha_pos had (fun n ↦ (n : ℚ)),
    ← Finset.sum_Ico_consecutive (fun r ↦ (S.aperyMin a (d * r) : ℚ))
      (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ a)]
  have hpart1 : ∑ r ∈ Finset.Ico 1 (K + 1), (S.aperyMin a (d * r) : ℚ) =
      (h : ℚ) * (a : ℚ) * ∑ r ∈ Finset.Ico 1 (K + 1), (((a + r + k - 1) / k : ℕ) : ℚ) +
        (d : ℚ) * (K : ℚ) * (a : ℚ) + (d : ℚ) * ∑ r ∈ Finset.Ico 1 (K + 1), (r : ℚ) := by
    have hcongr : ∑ r ∈ Finset.Ico 1 (K + 1), (S.aperyMin a (d * r) : ℚ) =
        ∑ r ∈ Finset.Ico 1 (K + 1), ((h : ℚ) * (a : ℚ) * (((a + r + k - 1) / k : ℕ) : ℚ) +
          (d : ℚ) * (a : ℚ) + (d : ℚ) * (r : ℚ)) :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hrK : r ≤ K := by have := (Finset.mem_Ico.mp hr).2; omega
        rw [aperyMin_initialGaps had hk hKk hKa (Finset.mem_Ico.mp hr).1 (by omega)]
        simp only [hrK, ↓reduceIte]; push_cast; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, Nat.add_sub_cancel]; ring
  have hpart2 : ∑ r ∈ Finset.Ico (K + 1) a, (S.aperyMin a (d * r) : ℚ) =
      (h : ℚ) * (a : ℚ) * ∑ r ∈ Finset.Ico (K + 1) a, (((r + k - 1) / k : ℕ) : ℚ) +
        (d : ℚ) * ∑ r ∈ Finset.Ico (K + 1) a, (r : ℚ) := by
    have hcongr : ∑ r ∈ Finset.Ico (K + 1) a, (S.aperyMin a (d * r) : ℚ) =
        ∑ r ∈ Finset.Ico (K + 1) a, ((h : ℚ) * (a : ℚ) * (((r + k - 1) / k : ℕ) : ℚ) +
          (d : ℚ) * (r : ℚ)) :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hrK : ¬ r ≤ K := by have := (Finset.mem_Ico.mp hr).1; omega
        rw [aperyMin_initialGaps had hk hKk hKa (by have := (Finset.mem_Ico.mp hr).1; omega)
          (Finset.mem_Ico.mp hr).2]
        simp only [hrK, ↓reduceIte]; push_cast; ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_r : ∑ r ∈ Finset.Ico 1 (K + 1), (r : ℚ) + ∑ r ∈ Finset.Ico (K + 1) a, (r : ℚ) =
      (a : ℚ) * ((a : ℚ) - 1) / 2 := by
    rw [Finset.sum_Ico_consecutive (fun r ↦ (r : ℚ)) (by omega) (by omega),
      Ico_one_eq_Icc_one_sub (by omega : 1 ≤ a), sum_Icc_one_cast]
    push_cast [show 1 ≤ a by omega]; ring
  have hsum_all : ∑ r ∈ Finset.Ico 1 (K + 1), (S.aperyMin a (d * r) : ℚ) +
      ∑ r ∈ Finset.Ico (K + 1) a, (S.aperyMin a (d * r) : ℚ) =
      (h : ℚ) * (a : ℚ) *
          (∑ r ∈ Finset.Ico 1 (K + 1), (((a + r + k - 1) / k : ℕ) : ℚ) +
            ∑ r ∈ Finset.Ico (K + 1) a, (((r + k - 1) / k : ℕ) : ℚ)) +
        (d : ℚ) * (K : ℚ) * (a : ℚ) + (d : ℚ) * ((a : ℚ) * ((a : ℚ) - 1) / 2) := by
    rw [hpart1, hpart2]; linear_combination (d : ℚ) * hsum_r
  rw [hsum_all, sum_Ico_ceil_initialGaps hk hKk hKa hdiv hr₁]
  split_ifs <;> · field_simp [ha0]; ring

end InitialGaps

section AppendixProp5

private lemma one_sub_ratFunc_X_pow_ne_zero (F : Type*) [Field F] (m : ℕ) (hm : 1 ≤ m) :
    (1 - (RatFunc.X : RatFunc F) ^ m) ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ m : F[X]) ≠ 0 := by
    intro h0; have hev := congrArg (fun P : F[X] ↦ P.coeff 0) h0
    simp [show 0 ≠ m by omega] at hev
  rw [← map_one (algebraMap F[X] (RatFunc F)), ← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero hpoly

private lemma ratFunc_X_ne_zero (F : Type*) [Field F] : (RatFunc.X : RatFunc F) ≠ 0 := by
  rw [← RatFunc.algebraMap_X]; exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

private lemma sum_Icc_one_ratFunc_X_pow (F : Type*) [Field F] {d : ℕ} (hd : 1 ≤ d) (A n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (RatFunc.X : RatFunc F) ^ (A + d * j) =
      (RatFunc.X : RatFunc F) ^ (A + d) * (1 - RatFunc.X ^ (d * n)) /
        (1 - RatFunc.X ^ d) := by
  have hsum : ∑ j ∈ Finset.Icc 1 n, (RatFunc.X : RatFunc F) ^ (A + d * j) =
      (RatFunc.X : RatFunc F) ^ (A + d) *
        ∑ j ∈ Finset.range n, ((RatFunc.X : RatFunc F) ^ d) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ h1 _ h2 h ↦ by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩)
      fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hd_eq : d * (j - 1) + d = d * j := by rw [← mul_add_one, Nat.sub_add_cancel hj1]
        rw [← pow_mul, ← pow_add, show A + d + d * (j - 1) = A + d * j by omega]
  rw [hsum, eq_div_iff (one_sub_ratFunc_X_pow_ne_zero F d hd)]
  have hgeom := mul_geom_sum ((RatFunc.X : RatFunc F) ^ d) n
  rw [← pow_mul] at hgeom
  linear_combination -(RatFunc.X : RatFunc F) ^ (A + d) * hgeom

private lemma sum_Icc_shift_ratFunc_X_pow (F : Type*) [Field F] {d K m k : ℕ}
    (hd : 1 ≤ d) (hmk : m ≤ k) (A : ℕ) :
    ∑ r ∈ Finset.Icc (K + 1) m, (RatFunc.X : RatFunc F) ^ (A * ((r + k - 1) / k) + d * r) =
      (RatFunc.X : RatFunc F) ^ (A + d * (K + 1)) * (1 - RatFunc.X ^ (d * (m - K))) /
        (1 - RatFunc.X ^ d) := by
  have hreidx :
      ∑ r ∈ Finset.Icc (K + 1) m, (RatFunc.X : RatFunc F) ^ (A * ((r + k - 1) / k) + d * r) =
        ∑ j ∈ Finset.Icc 1 (m - K), (RatFunc.X : RatFunc F) ^ (A + d * K + d * j) :=
    Finset.sum_bij (fun r _ ↦ r - K)
      (fun r hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ h1 _ h2 h ↦ by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        exact ⟨K + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun r hr ↦ by
        simp only [Finset.mem_Icc] at hr
        have hmul : d * K + d * (r - K) = d * r := by
          rw [← mul_add, Nat.add_sub_cancel' (by omega : K ≤ r)]
        rw [div_ceil_eq_one_of_le (by omega) (hr.2.trans hmk), mul_one, add_assoc, hmul]
  rw [hreidx, sum_Icc_one_ratFunc_X_pow F hd, show A + d * K + d = A + d * (K + 1) by ring]

private lemma ratFunc_aperyPolynomial_eq_sum (F : Type*) [Field F] {a h d K k q r₁ : ℕ}
    (had : a.Coprime d) (hk : 1 ≤ k) (hKk : 2 * K ≤ k - 1) (hKa : K < a)
    (hdiv : a + K = q * k + r₁) (hr₁ : r₁ < k) :
    algebraMap F[X] (RatFunc F)
        ((AddSubmonoid.closure (insert a
          (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))))).aperyPolynomial F a) =
      1 + (∑ r ∈ Finset.Icc (K + 1) (a + K),
            (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r)) -
        if r₁ ≤ K then (RatFunc.X : RatFunc F) ^ (q * h * a + d * a)
        else (RatFunc.X : RatFunc F) ^ ((q + 1) * h * a + d * a) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 +
    i.1))))
  have ha_pos : 0 < a := by omega
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_initialGaps had hk hKk)
  rw [aperyPolynomial_eq_sum_range F hS (AddSubmonoid.subset_closure (Set.mem_insert a _)) ha_pos,
    ← sum_aperyMin_mul S ha_pos had (fun n ↦ (Polynomial.X : F[X]) ^ n), map_sum,
    show Finset.range a = insert 0 (Finset.Ico 1 a) by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), mul_zero, aperyMin_zero_right, pow_zero, map_one,
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ a)]
  have hpart1 : ∑ r ∈ Finset.Ico 1 (K + 1), algebraMap F[X] (RatFunc F)
      ((Polynomial.X : F[X]) ^ S.aperyMin a (d * r)) =
      ∑ r ∈ Finset.Icc (a + 1) (a + K),
        (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) :=
    Finset.sum_bij (fun r _ ↦ a + r)
      (fun r hr ↦ by simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ by
        simp only [Finset.mem_Icc] at hr
        exact ⟨r - a, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun r hr ↦ by
        have hrK : r ≤ K := by have := (Finset.mem_Ico.mp hr).2; omega
        rw [aperyMin_initialGaps had hk hKk hKa (Finset.mem_Ico.mp hr).1 (by omega)]
        simp only [hrK, ↓reduceIte, map_pow, RatFunc.algebraMap_X]
  have hpart2 : ∑ r ∈ Finset.Ico (K + 1) a, algebraMap F[X] (RatFunc F)
      ((Polynomial.X : F[X]) ^ S.aperyMin a (d * r)) =
      ∑ r ∈ Finset.Ico (K + 1) a,
        (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) :=
    Finset.sum_congr rfl fun r hr ↦ by
      have hrK : ¬ r ≤ K := by have := (Finset.mem_Ico.mp hr).1; omega
      rw [aperyMin_initialGaps had hk hKk hKa (by have := (Finset.mem_Ico.mp hr).1; omega)
        (Finset.mem_Ico.mp hr).2]
      simp only [hrK, ↓reduceIte, map_pow, RatFunc.algebraMap_X]
  have hIcc_join :
      (∑ r ∈ Finset.Icc (a + 1) (a + K),
          (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r)) +
        (∑ r ∈ Finset.Ico (K + 1) a,
          (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r)) +
        (RatFunc.X : RatFunc F) ^ (h * a * ((a + k - 1) / k) + d * a) =
      ∑ r ∈ Finset.Icc (K + 1) (a + K),
        (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) := by
    have hIcc1 : Finset.Icc (K + 1) a = insert a (Finset.Ico (K + 1) a) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hIcc2 : Finset.Icc (K + 1) (a + K) =
        Finset.Icc (K + 1) a ∪ Finset.Icc (a + 1) (a + K) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (K + 1) a) (Finset.Icc (a + 1) (a + K)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc2, Finset.sum_union hdisj, hIcc1, Finset.sum_insert (by simp)]; ring
  have hsub_term :
      (RatFunc.X : RatFunc F) ^ (h * a * ((a + k - 1) / k) + d * a) =
        if r₁ ≤ K then (RatFunc.X : RatFunc F) ^ (q * h * a + d * a)
        else (RatFunc.X : RatFunc F) ^ ((q + 1) * h * a + d * a) := by
    split_ifs with hKr
    · have hq_pos : 1 ≤ q := by
        by_contra! hq0; have hq_eq : q = 0 := Nat.lt_one_iff.mp hq0
        rw [hq_eq, zero_mul, zero_add] at hdiv; omega
      have ha_eq : a = (q - 1) * k + (k + r₁ - K) := by
        have hqk : q * k = (q - 1) * k + k := by rw [← add_one_mul, Nat.sub_add_cancel hq_pos]
        omega
      rw [ha_eq, div_ceil_of_mul_add hk (by omega) (by omega), Nat.sub_add_cancel hq_pos, ← ha_eq]
      congr 1; ring
    · have ha_eq : a = q * k + (r₁ - K) := by omega
      rw [ha_eq, div_ceil_of_mul_add hk (by omega) (by omega), ← ha_eq]; congr 1; ring
  rw [hpart1, hpart2, ← hsub_term, ← hIcc_join]; ring

private lemma ratFunc_sum_q_zero (F : Type*) [Field F] {a h d K k r₁ : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hr₁ : r₁ < k) (hdiv : a + K = r₁) :
    ∑ r ∈ Finset.Icc (K + 1) r₁,
        (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) =
      RatFunc.X ^ (h * a + d * (K + 1)) * (1 - RatFunc.X ^ (d * (k - K))) /
          (1 - RatFunc.X ^ d) +
        RatFunc.X ^ (2 * h * a + d * (k + 1)) *
            (1 - (RatFunc.X ^ (h * a + d * k) : RatFunc F) ^ ((0 : ℤ) - 1)) *
            (1 - RatFunc.X ^ (d * k)) /
          ((1 - RatFunc.X ^ (h * a + d * k)) * (1 - RatFunc.X ^ d)) +
        RatFunc.X ^ ((0 + 1) * h * a + d * (0 * k + 1)) * (1 - RatFunc.X ^ (d * r₁)) /
          (1 - RatFunc.X ^ d) := by
  have hXd_ne := one_sub_ratFunc_X_pow_ne_zero F d hd
  have hXhk_ne := one_sub_ratFunc_X_pow_ne_zero F (h * a + d * k)
    (by have := Nat.mul_pos hd hk; omega)
  have hXpow_ne : (RatFunc.X : RatFunc F) ^ (h * a + d * k) ≠ 0 :=
    pow_ne_zero _ (ratFunc_X_ne_zero F)
  rw [sum_Icc_shift_ratFunc_X_pow F hd hr₁.le (h * a)]
  simp only [zero_sub, zpow_neg_one, zero_mul, zero_add, one_mul]
  have hX1 : (RatFunc.X : RatFunc F) ^ (d * (k - K)) * (RatFunc.X : RatFunc F) ^ (d * K) =
      (RatFunc.X : RatFunc F) ^ (d * k) := by
    rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega : K ≤ k)]
  have hX2 : (RatFunc.X : RatFunc F) ^ (d * (r₁ - K)) * (RatFunc.X : RatFunc F) ^ (d * K) =
      (RatFunc.X : RatFunc F) ^ (d * r₁) := by
    rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega : K ≤ r₁)]
  have hX3 : (RatFunc.X : RatFunc F) ^ (2 * h * a + d * (k + 1)) =
      (RatFunc.X : RatFunc F) ^ (h * a + d) * (RatFunc.X : RatFunc F) ^ (h * a + d * k) := by
    rw [← pow_add]; congr 1; ring
  have hX4 : (RatFunc.X : RatFunc F) ^ (h * a + d * (K + 1)) =
      (RatFunc.X : RatFunc F) ^ (h * a + d) * (RatFunc.X : RatFunc F) ^ (d * K) := by
    rw [← pow_add]; congr 1; ring
  field_simp [hXd_ne, hXhk_ne, hXpow_ne]; rw [hX3, hX4]
  linear_combination
    -(RatFunc.X : RatFunc F) ^ (h * a + d) * (RatFunc.X : RatFunc F) ^ (h * a + d * k) *
      (1 - (RatFunc.X : RatFunc F) ^ (h * a + d * k)) * (hX2 - hX1)

private lemma ratFunc_sum_term2 (F : Type*) [Field F] {a h d k q : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hq_pos : 1 ≤ q) :
    ∑ r ∈ Finset.Icc (k + 1) (q * k),
        (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) =
      RatFunc.X ^ (2 * h * a + d * (k + 1)) *
          (1 - RatFunc.X ^ ((h * a + d * k) * (q - 1))) * (1 - RatFunc.X ^ (d * k)) /
        ((1 - RatFunc.X ^ (h * a + d * k)) * (1 - RatFunc.X ^ d)) := by
  have hXd_ne := one_sub_ratFunc_X_pow_ne_zero F d hd
  have hXhk_ne := one_sub_ratFunc_X_pow_ne_zero F (h * a + d * k)
    (by have := Nat.mul_pos hd hk; omega)
  have hblock :
      ∑ r ∈ Finset.Icc (k + 1) (q * k),
          (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) =
        ∑ m ∈ Finset.Ico 1 q, ∑ j ∈ Finset.Icc 1 k,
          (RatFunc.X : RatFunc F) ^ ((m + 1) * h * a + d * m * k + d * j) := by
    have hk_le : k ≤ q * k := Nat.le_mul_of_pos_left k hq_pos
    have hsplit : ∑ r ∈ Finset.Icc 1 (q * k),
          (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) =
        (∑ r ∈ Finset.Icc 1 k, (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r)) +
          ∑ r ∈ Finset.Icc (k + 1) (q * k),
            (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) := by
      have hU : Finset.Icc 1 (q * k) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (q * k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hD : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (q * k)) := by
        rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hU, Finset.sum_union hD]
    have hmul_sum := sum_Icc_ceil_mul_add q k 0 hk hk
      (fun c r ↦ (RatFunc.X : RatFunc F) ^ (h * a * c + d * r))
    rw [add_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero,
      show Finset.range q = insert 0 (Finset.Ico 1 q) by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)] at hmul_sum
    rw [hmul_sum] at hsplit
    have hm0 : ∑ j ∈ Finset.Icc 1 k,
          (RatFunc.X : RatFunc F) ^ (h * a * (0 + 1) + d * (0 * k + j)) =
        ∑ r ∈ Finset.Icc 1 k, (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [div_ceil_eq_one_of_le (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2]; simp
    rw [hm0] at hsplit; rw [← add_left_cancel hsplit]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
  rw [hblock]
  have hinner : ∀ m ∈ Finset.Ico 1 q,
      ∑ j ∈ Finset.Icc 1 k, (RatFunc.X : RatFunc F) ^ ((m + 1) * h * a + d * m * k + d * j) =
        (RatFunc.X : RatFunc F) ^ ((m + 1) * h * a + d * m * k + d) *
          (1 - RatFunc.X ^ (d * k)) / (1 - RatFunc.X ^ d) := fun m _ ↦
    sum_Icc_one_ratFunc_X_pow F hd ((m + 1) * h * a + d * m * k) k
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, ← Finset.sum_mul]
  have houter :
      ∑ m ∈ Finset.Ico 1 q, (RatFunc.X : RatFunc F) ^ ((m + 1) * h * a + d * m * k + d) =
        (RatFunc.X : RatFunc F) ^ (2 * h * a + d * (k + 1)) *
          (1 - RatFunc.X ^ ((h * a + d * k) * (q - 1))) /
            (1 - RatFunc.X ^ (h * a + d * k)) := by
    have hreidx :
        ∑ m ∈ Finset.Ico 1 q, (RatFunc.X : RatFunc F) ^ ((m + 1) * h * a + d * m * k + d) =
          (RatFunc.X : RatFunc F) ^ (2 * h * a + d * (k + 1)) *
            ∑ t ∈ Finset.range (q - 1), ((RatFunc.X : RatFunc F) ^ (h * a + d * k)) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m - 1)
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
        (fun _ h1 _ h2 h ↦ by
          have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega)
        (fun t ht ↦ by
          have := Finset.mem_range.mp ht
          exact ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun m hm ↦ by
          have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have ha_eq : 2 * h * a + h * a * (m - 1) = (m + 1) * h * a := by
            rw [show 2 * h * a = h * a * 2 by ring, ← mul_add, show 2 + (m - 1) = m + 1 by omega]
            ring
          have hk_eq : d * (k + 1) + d * k * (m - 1) = d * m * k + d := by
            have hk_m : (k + 1) + k * (m - 1) = m * k + 1 := by
              conv_rhs => rw [← Nat.sub_add_cancel hm1, add_mul, one_mul]
              ring
            calc d * (k + 1) + d * k * (m - 1) = d * ((k + 1) + k * (m - 1)) := by ring
              _ = d * (m * k + 1) := by rw [hk_m]
              _ = d * m * k + d := by ring
          have hmul_dk : (h * a + d * k) * (m - 1) = h * a * (m - 1) + d * k * (m - 1) := by ring
          rw [← pow_mul, ← pow_add, hmul_dk]; congr 1; linarith [ha_eq, hk_eq]
    rw [hreidx, eq_div_iff hXhk_ne]
    have hgeom := mul_geom_sum ((RatFunc.X : RatFunc F) ^ (h * a + d * k)) (q - 1)
    rw [← pow_mul] at hgeom
    linear_combination -(RatFunc.X : RatFunc F) ^ (2 * h * a + d * (k + 1)) * hgeom
  rw [houter]; field_simp [hXd_ne, hXhk_ne]

/-- Rational-function identity in `RatFunc F` over any field `F` for the Apéry polynomial
`S.aperyPolynomial F a` of an initial-gaps arithmetic progression
`(a, h*a + (K + 1)*d, ..., h*a + k*d)`, with the leading `1 +` restored and `q = 0` handled
uniformly via `zpow ((q : ℤ) - 1)`. -/
theorem aperyPolynomial_initialGaps (F : Type*) [Field F] {a h d K k q r₁ : ℕ}
    (had : a.Coprime d) (hd : 1 ≤ d) (hk : 1 ≤ k) (hKk : 2 * K ≤ k - 1) (hKa : K < a)
    (hdiv : a + K = q * k + r₁) (hr₁ : r₁ < k) :
    algebraMap F[X] (RatFunc F)
        ((AddSubmonoid.closure (insert a
          (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))))).aperyPolynomial F a) =
      1 +
        RatFunc.X ^ (h * a + d * (K + 1)) * (1 - RatFunc.X ^ (d * (k - K))) /
          (1 - RatFunc.X ^ d) +
        RatFunc.X ^ (2 * h * a + d * (k + 1)) *
            (1 - (RatFunc.X ^ (h * a + d * k) : RatFunc F) ^ ((q : ℤ) - 1)) *
            (1 - RatFunc.X ^ (d * k)) /
          ((1 - RatFunc.X ^ (h * a + d * k)) * (1 - RatFunc.X ^ d)) +
        RatFunc.X ^ ((q + 1) * h * a + d * (q * k + 1)) * (1 - RatFunc.X ^ (d * r₁)) /
          (1 - RatFunc.X ^ d) -
        if r₁ ≤ K then RatFunc.X ^ (q * h * a + d * a)
        else RatFunc.X ^ ((q + 1) * h * a + d * a) := by
  rw [ratFunc_aperyPolynomial_eq_sum F had hk hKk hKa hdiv hr₁]
  congr 1
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · rw [zero_mul, zero_add] at hdiv
    rw [hdiv, ratFunc_sum_q_zero F hd hk hr₁ hdiv]; simp only [Nat.cast_zero, add_assoc]
  · have hz : ((RatFunc.X : RatFunc F) ^ (h * a + d * k)) ^ ((q : ℤ) - 1) =
        (RatFunc.X : RatFunc F) ^ ((h * a + d * k) * (q - 1)) := by
      rw [show (q : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← pow_mul]
    rw [hz, hdiv]
    have hk_le : k ≤ q * k := Nat.le_mul_of_pos_left k hq_pos
    have hsplit1 :
        ∑ r ∈ Finset.Icc (K + 1) (q * k + r₁),
            (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) =
          (∑ r ∈ Finset.Icc (K + 1) k,
              (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r)) +
            (∑ r ∈ Finset.Icc (k + 1) (q * k),
              (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r)) +
            ∑ r ∈ Finset.Icc (q * k + 1) (q * k + r₁),
              (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) := by
      have hU1 : Finset.Icc (K + 1) (q * k + r₁) =
          Finset.Icc (K + 1) (q * k) ∪ Finset.Icc (q * k + 1) (q * k + r₁) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hD1 : Disjoint (Finset.Icc (K + 1) (q * k)) (Finset.Icc (q * k + 1) (q * k + r₁)) := by
        rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hU2 : Finset.Icc (K + 1) (q * k) =
          Finset.Icc (K + 1) k ∪ Finset.Icc (k + 1) (q * k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hD2 : Disjoint (Finset.Icc (K + 1) k) (Finset.Icc (k + 1) (q * k)) := by
        rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hU1, Finset.sum_union hD1, hU2, Finset.sum_union hD2]
    have hterm1 := sum_Icc_shift_ratFunc_X_pow F (K := K) (m := k) (k := k) hd le_rfl (h * a)
    have hterm2 := ratFunc_sum_term2 F (a := a) (h := h) hd hk hq_pos
    have hterm3 :
        ∑ r ∈ Finset.Icc (q * k + 1) (q * k + r₁),
            (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) =
          RatFunc.X ^ ((q + 1) * h * a + d * (q * k + 1)) * (1 - RatFunc.X ^ (d * r₁)) /
            (1 - RatFunc.X ^ d) := by
      have hreidx :
          ∑ r ∈ Finset.Icc (q * k + 1) (q * k + r₁),
              (RatFunc.X : RatFunc F) ^ (h * a * ((r + k - 1) / k) + d * r) =
            ∑ j ∈ Finset.Icc 1 r₁,
              (RatFunc.X : RatFunc F) ^ ((q + 1) * h * a + d * (q * k) + d * j) :=
        Finset.sum_bij (fun r _ ↦ r - q * k)
          (fun r hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega)
          (fun _ h1 _ h2 h ↦ by simp only [Finset.mem_Icc] at h1 h2; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_Icc] at hj
            exact ⟨q * k + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          fun r hr ↦ by
            simp only [Finset.mem_Icc] at hr
            have hdiv_r : (r + k - 1) / k = q + 1 := by
              rw [show r = q * k + (r - q * k) by omega]
              exact div_ceil_of_mul_add hk (by omega) (by omega)
            have hmul : d * (q * k) + d * (r - q * k) = d * r := by
              rw [← mul_add, Nat.add_sub_cancel' (by omega : q * k ≤ r)]
            rw [hdiv_r, mul_comm (h * a) (q + 1), mul_assoc (q + 1) h a, add_assoc, hmul]
      rw [hreidx, sum_Icc_one_ratFunc_X_pow F hd,
        show (q + 1) * h * a + d * (q * k) + d = (q + 1) * h * a + d * (q * k + 1) by ring]
    rw [hsplit1, hterm1, hterm2, hterm3]; ring

/-- Specialization of `Papers.arxiv_2303_07149.aperyPolynomial_initialGaps` for `1 ≤ q`,
replacing `zpow ((q : ℤ) - 1)` with `Nat.pow (q - 1)`. -/
theorem aperyPolynomial_initialGaps_of_one_le (F : Type*) [Field F] {a h d K k q r₁ : ℕ}
    (had : a.Coprime d) (hd : 1 ≤ d) (hk : 1 ≤ k) (hKk : 2 * K ≤ k - 1) (hKa : K < a)
    (hdiv : a + K = q * k + r₁) (hr₁ : r₁ < k) (hq : 1 ≤ q) :
    algebraMap F[X] (RatFunc F)
        ((AddSubmonoid.closure (insert a
          (Set.range (fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))))).aperyPolynomial F a) =
      1 +
        RatFunc.X ^ (h * a + d * (K + 1)) * (1 - RatFunc.X ^ (d * (k - K))) /
          (1 - RatFunc.X ^ d) +
        RatFunc.X ^ (2 * h * a + d * (k + 1)) *
            (1 - RatFunc.X ^ ((h * a + d * k) * (q - 1))) * (1 - RatFunc.X ^ (d * k)) /
          ((1 - RatFunc.X ^ (h * a + d * k)) * (1 - RatFunc.X ^ d)) +
        RatFunc.X ^ ((q + 1) * h * a + d * (q * k + 1)) * (1 - RatFunc.X ^ (d * r₁)) /
          (1 - RatFunc.X ^ d) -
        if r₁ ≤ K then RatFunc.X ^ (q * h * a + d * a)
        else RatFunc.X ^ ((q + 1) * h * a + d * a) := by
  have hmain := aperyPolynomial_initialGaps F (h := h) had hd hk hKk hKa hdiv hr₁
  have hz : ((RatFunc.X : RatFunc F) ^ (h * a + d * k)) ^ ((q : ℤ) - 1) =
      (RatFunc.X : RatFunc F) ^ ((h * a + d * k) * (q - 1)) := by
    rw [show (q : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← pow_mul]
  rwa [hz] at hmain

end AppendixProp5

section ConcreteExampleAndWitnesses

private lemma set_five_sixteen_nineteen_twentyTwo_eq :
    ({5, 16, 19, 22} : Set ℕ) =
      insert 5 (Set.range (fun i : Fin (4 - 1) ↦ 2 * 5 + 3 * (1 + 1 + i.1))) := by
  ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [Or.inl rfl, Or.inr ⟨0, by decide⟩, Or.inr ⟨1, by decide⟩, Or.inr ⟨2, by decide⟩]
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · fin_cases i <;> decide

/-- Invariants of `closure {5, 16, 19, 22}` (`a = 5, h = 2, d = 3, K = 1, k = 4`), deduced from
the initial-gaps formulas: `numericalFrobenius = 33`, `numericalGenus = 17`, and
`gapPowerSum 1 = 209`. -/
theorem invariants_closure_five_sixteen_nineteen_twentyTwo :
    (AddSubmonoid.closure ({5, 16, 19, 22} : Set ℕ)).numericalFrobenius = 33 ∧
      (AddSubmonoid.closure ({5, 16, 19, 22} : Set ℕ)).numericalGenus = 17 ∧
      (AddSubmonoid.closure ({5, 16, 19, 22} : Set ℕ)).gapPowerSum 1 = 209 := by
  rw [set_five_sixteen_nineteen_twentyTwo_eq]
  have hfrob :
      (AddSubmonoid.closure (insert 5
          (Set.range (fun i : Fin (4 - 1) ↦ 2 * 5 + 3 * (1 + 1 + i.1))))).numericalFrobenius =
        33 := by
    rw [numericalFrobenius_initialGaps (a := 5) (h := 2) (d := 3) (K := 1) (k := 4)
      (by decide) (by decide) (by decide) (by decide)]; norm_num
  have hgen :
      (AddSubmonoid.closure (insert 5
          (Set.range (fun i : Fin (4 - 1) ↦ 2 * 5 + 3 * (1 + 1 + i.1))))).numericalGenus =
        17 := by
    have hq := numericalGenus_initialGaps (a := 5) (h := 2) (d := 3) (K := 1) (k := 4)
      (q := 1) (r₁ := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num at hq; exact Nat.cast_injective hq
  have hgp1 :
      (AddSubmonoid.closure (insert 5
          (Set.range (fun i : Fin (4 - 1) ↦ 2 * 5 + 3 * (1 + 1 + i.1))))).gapPowerSum 1 =
        209 := by
    let S := AddSubmonoid.closure (insert 5 (Set.range (fun i : Fin (4 - 1) ↦ 2 * 5 + 3 * (1 + 1 +
      i.1))))
    have hS : S.IsNumericalSemigroup :=
      (isNumericalSemigroup_closure_iff _).mpr
        (setGcd_initialGaps (by decide) (by decide) (by decide))
    have htri := gapPowerSum_one_eq_sum_Ico_aperyMin hS
      (AddSubmonoid.subset_closure (Set.mem_insert 5 _)) (by decide)
    rw [← sum_Ico_one_aperyMin_mul_eq S (a := 5) (d := 3) (by decide) (by decide)
        (fun n ↦ (n : ℚ) ^ 2),
      ← sum_Ico_one_aperyMin_mul_eq S (a := 5) (d := 3) (by decide) (by decide)
        (fun n ↦ (n : ℚ))] at htri
    have hap : ∀ r, 1 ≤ r → r < 5 → S.aperyMin 5 (3 * r) =
        if r ≤ 1 then 10 * ((5 + r + 3) / 4) + 3 * (5 + r)
        else 10 * ((r + 3) / 4) + 3 * r := fun r hr1 hr5 ↦
      aperyMin_initialGaps (a := 5) (h := 2) (d := 3) (K := 1) (k := 4)
        (by decide) (by decide) (by decide) (by decide) hr1 hr5
    rw [show Finset.Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hap 1 (by decide) (by decide), hap 2 (by decide) (by decide),
      hap 3 (by decide) (by decide), hap 4 (by decide) (by decide)] at htri
    norm_num at htri; exact Nat.cast_injective htri
  exact ⟨hfrob, hgen, hgp1⟩

/-- Sharpness witness for `K < a` and the restored `1 +` in
`Papers.arxiv_2303_07149.aperyPolynomial_initialGaps`:
1. When `a = 2, K = 2, k = 5, h = 1, d = 1` (violating `K < a`), `closure {2, 5, 6, 7}` has
   `numericalFrobenius = 3` and `numericalGenus = 2` (not `4` and `3`).
2. When `a = 3, K = 1, k = 5, h = 1, d = 1` (`q = 0, r₁ = 4`, `A = (3, 5, 6, 7, 8)`), the
   rational-function identity in `RatFunc ℚ` holds with `1 +` (and would differ by `1` without it).
3. When `a = 4, K = 1, k = 5, h = 1, d = 1` (`q = 1, r₁ = 0 ≤ K`, `A = (4, 6, 7, 8, 9)`), the
   `r₁ ≤ K` branch of `Papers.arxiv_2303_07149.numericalGenus_initialGaps` evaluates to `4`. -/
theorem initialGaps_sharpness_witness :
    (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalFrobenius = 3 ∧
      (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalGenus = 2 ∧
      algebraMap ℚ[X] (RatFunc ℚ) ((AddSubmonoid.closure ({3, 5, 6, 7,
        8} : Set ℕ)).aperyPolynomial ℚ 3) =
        1 + RatFunc.X ^ 5 + RatFunc.X ^ 7 ∧
      (AddSubmonoid.closure ({4, 6, 7, 8, 9} : Set ℕ)).numericalGenus = 4 := by
  have hmem2567 : ∀ n : ℕ, n ∈ AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ) ↔
    n = 0 ∨ n = 2 ∨ 4 ≤ n := by
    intro n; constructor
    · intro hn; induction hn using closure_induction with
      | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
      | zero => exact Or.inl rfl
      | add _ _ _ _ ihx ihy => omega
    · rintro (rfl | rfl | hn)
      · exact zero_mem _
      · exact AddSubmonoid.subset_closure (by simp)
      · induction n using Nat.strong_induction_on with
        | ind m ih =>
          rcases le_or_gt m 7 with hm7 | hm7
          · interval_cases m
            · simpa [smul_eq_mul] using
                nsmul_mem (AddSubmonoid.subset_closure (by simp : 2 ∈ ({2, 5, 6, 7} : Set ℕ))) 2
            · exact AddSubmonoid.subset_closure (by simp)
            · exact AddSubmonoid.subset_closure (by simp)
            · exact AddSubmonoid.subset_closure (by simp)
          · have hsub := add_mem (ih (m - 2) (by omega) (by omega))
              (AddSubmonoid.subset_closure (by simp : 2 ∈ ({2, 5, 6, 7} : Set ℕ)))
            simpa [Nat.sub_add_cancel (by omega : 2 ≤ m)] using hsub
  have hfrob2 : (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalFrobenius = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, numericalFrobenius_eq_natCast_iff]
    exact ⟨by rw [hmem2567]; omega, fun k hk ↦ by rw [hmem2567]; omega⟩
  have hgen2 : (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalGenus = 2 := by
    have hg : (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalGaps = {1, 3} := by
      ext n; rw [mem_numericalGaps, hmem2567]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rw [numericalGenus_def, hg, Set.ncard_pair (by decide)]
  have hset3 : ({3, 5, 6, 7, 8} : Set ℕ) =
      insert 3 (Set.range (fun i : Fin (5 - 1) ↦ 1 * 3 + 1 * (1 + 1 + i.1))) := by
    ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr ⟨0, by decide⟩, Or.inr ⟨1, by decide⟩,
        Or.inr ⟨2, by decide⟩, Or.inr ⟨3, by decide⟩]
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · fin_cases i <;> decide
  have hap3 : algebraMap ℚ[X] (RatFunc ℚ)
      ((AddSubmonoid.closure ({3, 5, 6, 7, 8} : Set ℕ)).aperyPolynomial ℚ 3) =
      1 + RatFunc.X ^ 5 + RatFunc.X ^ 7 := by
    rw [hset3, aperyPolynomial_initialGaps ℚ (a := 3) (h := 1) (d := 1) (K := 1) (k := 5)
      (q := 0) (r₁ := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    norm_num
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := ratFunc_X_ne_zero ℚ
    have h1X : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
      simpa using one_sub_ratFunc_X_pow_ne_zero ℚ 1 (by decide)
    have h1X8 : (1 - RatFunc.X ^ 8 : RatFunc ℚ) ≠ 0 :=
      one_sub_ratFunc_X_pow_ne_zero ℚ 8 (by decide)
    field_simp [hX, h1X, h1X8]; ring
  have hset4 : ({4, 6, 7, 8, 9} : Set ℕ) =
      insert 4 (Set.range (fun i : Fin (5 - 1) ↦ 1 * 4 + 1 * (1 + 1 + i.1))) := by
    ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr ⟨0, by decide⟩, Or.inr ⟨1, by decide⟩,
        Or.inr ⟨2, by decide⟩, Or.inr ⟨3, by decide⟩]
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · fin_cases i <;> decide
  have hgen4 : (AddSubmonoid.closure ({4, 6, 7, 8, 9} : Set ℕ)).numericalGenus = 4 := by
    have hq := numericalGenus_initialGaps (a := 4) (h := 1) (d := 1) (K := 1) (k := 5)
      (q := 1) (r₁ := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← hset4] at hq; norm_num at hq; exact Nat.cast_injective hq
  exact ⟨hfrob2, hgen2, hap3, hgen4⟩

end ConcreteExampleAndWitnesses

end Papers.arxiv_2303_07149
