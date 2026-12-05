module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.ExplicitFormulas

/-!
# Explicit Degree-Three Siegel Series: Partition Enumeration and $d = 3$

This module develops the $n = 3$ involution and $\sigma$-stable partition enumeration, geometric-sum
and punctured-continuity algebra, and the Proposition 5.1 identity at $n = 3$ ($d = 3$) giving
$S_{3, 3}(B, s)^\chi = 1$, for Masahiro Watanabe, *On the calculation of the ramified Siegel
series* (`arXiv:2302.04429`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.zpow_sum_Icc`, `Papers.arxiv_2302_04429.zpow_sum_Icc_filter_dvd`,
  `Papers.arxiv_2302_04429.zpow_sum_Icc_filter_not_dvd`,
  `Papers.arxiv_2302_04429.zpow_sum_Icc_tri_not_dvd`: geometric and triangular sum lemmas.
- `Papers.arxiv_2302_04429.involutionSet_three`,
  `Papers.arxiv_2302_04429.sigmaPartitions_three_id`,
  `Papers.arxiv_2302_04429.sigmaPartitions_three_swap01`,
  `Papers.arxiv_2302_04429.sigmaPartitions_three_swap02`,
  `Papers.arxiv_2302_04429.sigmaPartitions_three_swap12`: $n = 3$ partition enumeration.
- `Papers.arxiv_2302_04429.prop51CombinatorialSum_three`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_three`: $d = 3$ evaluation
  $S_3(B, s)^\chi = 1$.

## Source correspondence

- `main.tex` lines 1413–1422 (Proposition 5.1 at $n = 3$) and
  combinatorial preparation for lines 1480–1537 (Theorem 6.3).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section FieldAndExponentialHelpers

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Over any nonarchimedean local field, the residue field cardinality satisfies $1 < q$. -/
private theorem one_lt_natCard_residueField : 1 < Nat.card 𝓀[F] :=
  Finite.one_lt_card

/-- Over a non-dyadic nonarchimedean local field, $3 \le q$. -/
private theorem three_le_natCard_residueField (h2u : IsUnit (2 : 𝒪[F])) : 3 ≤ Nat.card 𝓀[F] := by
  have hlt : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hodd : Odd (Nat.card 𝓀[F]) := odd_card_residueField_of_isUnit_two h2u
  rcases hodd with ⟨m, hm⟩
  omega

private theorem natCard_residueField_cast_ne_zero : (Nat.card 𝓀[F] : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'

/-- For $1 < q$ and $k > 0$, $(q : \mathbb{C})^k - 1 \ne 0$. -/
theorem pow_sub_one_ne_zero_of_one_lt {q : ℕ} (hq : 1 < q) {k : ℕ} (hk : 0 < k) :
    (q : ℂ) ^ k - 1 ≠ 0 := by
  intro h
  have h1 : (q : ℂ) ^ k = 1 := sub_eq_zero.mp h
  have hre : ((q : ℝ) ^ k : ℂ) = 1 := by simpa using h1
  have hreal : (q : ℝ) ^ k = 1 := by exact_mod_cast hre
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlt : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ hq1 hk.ne'
  linarith

/-- Substitution $(q : \mathbb{C})^{a s + b / 2} = (q^{-s})^{-a} (q^{1/2})^b$ for
$a, b \in \mathbb{Z}$. -/
theorem cpow_linear_eq_neg_mul_half {q : ℂ} (hq : q ≠ 0) (a b : ℤ) (s : ℂ) :
    q ^ ((a : ℂ) * s + (b : ℂ) / 2) = (q ^ (-s)) ^ (-a) * (q ^ (1 / 2 : ℂ)) ^ b := by
  rw [Complex.cpow_add _ _ hq,
    show (a : ℂ) * s = ((-a : ℤ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_int_mul,
    show (b : ℂ) / 2 = (b : ℂ) * (1 / 2 : ℂ) by ring, Complex.cpow_int_mul]

/-- $(q^{1/2})^2 = q$ in $\mathbb{C}$. -/
theorem cpow_half_sq_zpow (q : ℂ) : (q ^ (1 / 2 : ℂ)) ^ (2 : ℤ) = q := by
  rw [← Complex.cpow_int_mul, show ((2 : ℤ) : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
    Complex.cpow_one]

private theorem cpow_half_sq (q : ℂ) : (q ^ (1 / 2 : ℂ)) ^ 2 = q := by
  rw [← zpow_natCast, Nat.cast_ofNat, cpow_half_sq_zpow]

/-- $q^{1/2} \ne 0$ when $q \ne 0$. -/
theorem cpow_half_ne_zero {q : ℂ} (hq : q ≠ 0) : q ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have hs := congrArg (· ^ (2 : ℕ)) h
  rw [cpow_half_sq, zero_pow (by decide)] at hs
  exact hq hs

private theorem cpow_neg_ne_zero {q : ℂ} (hq : q ≠ 0) (s : ℂ) : q ^ (-s) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hq)

/-- If $c^2 = 1$ in $\mathbb{C}$, then $c \ne 0$. -/
theorem ne_zero_of_sq_eq_one {c : ℂ} (hc : c ^ 2 = 1) : c ≠ 0 := by
  intro h; rw [h, zero_pow (by decide)] at hc; norm_num at hc

/-- If $c^2 = 1$, then $c^z = 1$ for even $z \in \mathbb{Z}$. -/
theorem zpow_even_eq_one {c : ℂ} (hc : c ^ 2 = 1) {z : ℤ} (hz : Even z) : c ^ z = 1 := by
  rcases hz with ⟨m, rfl⟩
  rw [← two_mul, zpow_mul, show c ^ (2 : ℤ) = c ^ 2 by norm_cast, hc, one_zpow]

/-- If $c^2 = 1$, then $c^z = c$ for odd $z \in \mathbb{Z}$. -/
theorem zpow_odd_eq_self {c : ℂ} (hc : c ^ 2 = 1) {z : ℤ} (hz : Odd z) : c ^ z = c := by
  rcases hz with ⟨m, rfl⟩
  rw [zpow_add_one₀ (ne_zero_of_sq_eq_one hc), zpow_mul,
    show c ^ (2 : ℤ) = c ^ 2 by norm_cast, hc, one_zpow, one_mul]

/-- Square of the uniformizer Weil constant equals `chiNegOne` when $c(\psi) = 0$. -/
theorem weilConstant_sq_eq_chiNegOne (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1) :
    weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 2 = chiNegOne h2u ϖ := by
  rw [weilConstant_sq_uniformizer hψ hc h2u hϖ, chiNegOne_def, ramifiedQuadChar_apply]
  rfl

/-- Finiteness of $\{x \in \mathbb{C} \mid x^k = c\}$ for $k > 0$. -/
theorem finite_setOf_pow_eq {k : ℕ} (hk : 0 < k) (c : ℂ) :
    ({x : ℂ | x ^ k = c}).Finite := by
  have hp : (Polynomial.X ^ k - Polynomial.C c : Polynomial ℂ) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
    omega
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx ⊢
  exact sub_eq_zero.mpr hx

/-- Two functions $\mathbb{C} \to \mathbb{C}$ continuous at $x_0$ that agree away from a finite
set $S$ agree at $x_0$. -/
theorem eq_of_punctured_eq {f g : ℂ → ℂ} {x₀ : ℂ} {S : Set ℂ} (hS : S.Finite)
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (heq : ∀ x, x ∉ S → f x = g x) : f x₀ = g x₀ := by
  let u : ℕ → ℂ := fun n ↦ x₀ + ((n : ℂ) + 1)⁻¹
  have hu_inj : Function.Injective u := by
    intro m n hmn
    have h1 : ((m : ℂ) + 1)⁻¹ = ((n : ℂ) + 1)⁻¹ := add_left_cancel hmn
    have h2 : (m : ℂ) + 1 = (n : ℂ) + 1 := inv_inj.mp h1
    exact_mod_cast add_right_cancel h2
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds x₀) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hnat
      have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero] using hcomp
    simpa [u] using tendsto_const_nhds.add h0
  let B : Finset ℕ := hS.toFinset.preimage u (fun _ _ _ _ h ↦ hu_inj h)
  have hev : ∀ᶠ n in Filter.atTop, f (u n) = g (u n) := by
    refine Filter.eventually_atTop.mpr ⟨B.sup id + 1, fun n hn ↦ heq (u n) ?_⟩
    intro hmem
    have hnB : n ∈ B := Finset.mem_preimage.mpr (hS.mem_toFinset.mpr hmem)
    have hle : n ≤ B.sup id := Finset.le_sup (f := id) hnB
    omega
  exact tendsto_nhds_unique (hf.tendsto.comp hu_tend) ((hg.tendsto.comp hu_tend).congr'
    (hev.mono fun n hn ↦ hn.symm))

end FieldAndExponentialHelpers

section GeometricSums

/-- Closed form of the contiguous integer geometric sum $\sum_{k=a}^b r^k$ when $a \le b + 1$. -/
theorem zpow_sum_Icc {r : ℂ} (hr0 : r ≠ 0) (hr1 : 1 - r ≠ 0) {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, r ^ k = (r ^ a - r ^ (b + 1)) / (1 - r) := by
  have hne : r ≠ 1 := fun h ↦ hr1 (sub_eq_zero.mpr h.symm)
  set m : ℕ := (b + 1 - a).toNat
  have hm : (m : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  have hbij : ∑ k ∈ Finset.Icc a b, r ^ k = ∑ j ∈ Finset.range m, r ^ (a + (j : ℤ)) := by
    refine (Finset.sum_bij (fun (j : ℕ) _ ↦ a + (j : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h
      exact_mod_cast add_left_cancel h
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨(k - a).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · rw [Int.toNat_of_nonneg (by omega)]; ring
    · intro j _; rfl
  rw [hbij]
  have hsplit : ∑ j ∈ Finset.range m, r ^ (a + (j : ℤ)) = r ^ a * ∑ j ∈ Finset.range m, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zpow_add₀ hr0, zpow_natCast]
  rw [hsplit, geom_sum_eq hne m]
  have hpow : r ^ a * (r ^ m - 1) = r ^ (b + 1) - r ^ a := by
    rw [mul_sub, mul_one, ← zpow_natCast, ← zpow_add₀ hr0, hm,
      show a + (b + 1 - a) = b + 1 by ring]
  field_simp [sub_ne_zero.mpr hne, hr1]
  rw [hpow]
  ring

/-- Parity-filtered geometric sum over $k \in [a, b]$ satisfying $2 \mid (k - p)$. -/
theorem zpow_sum_Icc_filter_dvd {r : ℂ} (hr0 : r ≠ 0) (hr2 : 1 - r ^ 2 ≠ 0)
    (a b p : ℤ) :
    ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)), r ^ k =
      if a ≤ b then
        let lo := if (2 : ℤ) ∣ (a - p) then a else a + 1
        let hi := if (2 : ℤ) ∣ (b - p) then b else b - 1
        (r ^ lo - r ^ (hi + 2)) / (1 - r ^ 2)
      else 0 := by
  by_cases hab : a ≤ b
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hab).elim)]
    set lo : ℤ := if (2 : ℤ) ∣ (a - p) then a else a + 1
    set hi : ℤ := if (2 : ℤ) ∣ (b - p) then b else b - 1
    have hlo_dvd : (2 : ℤ) ∣ (lo - p) := by
      by_cases h : (2 : ℤ) ∣ (a - p)
      · rw [show lo = a from ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]; exact h
      · rw [show lo = a + 1 from ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
        omega
    have hhi_dvd : (2 : ℤ) ∣ (hi - p) := by
      by_cases h : (2 : ℤ) ∣ (b - p)
      · rw [show hi = b from ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]; exact h
      · rw [show hi = b - 1 from ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
        omega
    have hstep_dvd : (2 : ℤ) ∣ (hi - lo) := by
      have hsub : hi - lo = (hi - p) - (lo - p) := by ring
      rw [hsub]
      exact dvd_sub hhi_dvd hlo_dvd
    by_cases hlohi : lo ≤ hi
    · rcases hstep_dvd with ⟨m, hm⟩
      have hm0 : 0 ≤ m := by omega
      set n : ℕ := m.toNat
      have hn : (n : ℤ) = m := Int.toNat_of_nonneg hm0
      have hbij :
          ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)), r ^ k =
            ∑ j ∈ Finset.Icc (0 : ℤ) (n : ℤ), r ^ lo * (r ^ 2) ^ j := by
        refine (Finset.sum_bij (fun (j : ℤ) _ ↦ lo + 2 * j) ?_ ?_ ?_ ?_).symm
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hlo_le : a ≤ lo := by by_cases h : (2 : ℤ) ∣ (a - p) <;> simp [lo, h]
          have hhi_le : hi ≤ b := by by_cases h : (2 : ℤ) ∣ (b - p) <;> simp [hi, h]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hsub : lo + 2 * j - p = (lo - p) + 2 * j := by ring
          rw [hsub]
          exact dvd_add hlo_dvd ⟨j, rfl⟩
        · intro j₁ _ j₂ _ h
          omega
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          have hk_dvd : (2 : ℤ) ∣ (k - lo) := by
            have hsub : k - lo = (k - p) - (lo - p) := by ring
            rw [hsub]; exact dvd_sub hk.2 hlo_dvd
          rcases hk_dvd with ⟨j, hj⟩
          have hlo_k : lo ≤ k := by
            by_cases h : (2 : ℤ) ∣ (a - p)
            · rw [show lo = a from ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]; exact hk.1.1
            · rw [show lo = a + 1 from ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
              have hne : k ≠ a := by rintro rfl; exact h hk.2
              omega
          have hk_hi : k ≤ hi := by
            by_cases h : (2 : ℤ) ∣ (b - p)
            · rw [show hi = b from ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]; exact hk.1.2
            · rw [show hi = b - 1 from ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
              have hne : k ≠ b := by rintro rfl; exact h hk.2
              omega
          refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _
          rw [← zpow_natCast r 2, ← zpow_mul, ← zpow_add₀ hr0, Nat.cast_ofNat, mul_comm (2 : ℤ) j]
      rw [hbij, ← Finset.mul_sum, zpow_sum_Icc (pow_ne_zero 2 hr0) hr2 (by omega)]
      have hpow : r ^ lo * (r ^ 2) ^ ((n : ℤ) + 1) = r ^ (hi + 2) := by
        rw [← zpow_natCast r 2, ← zpow_mul, ← zpow_add₀ hr0, Nat.cast_ofNat, hn,
          show lo + 2 * (m + 1) = hi + 2 by omega]
      rw [mul_div_assoc', mul_sub, zpow_zero, mul_one, hpow]
    · have hempty : (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk hk_dvd
        rw [Finset.mem_Icc] at hk
        have h1 : lo ≤ k := by
          by_cases h : (2 : ℤ) ∣ (a - p)
          · rw [show lo = a from ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]; exact hk.1
          · rw [show lo = a + 1 from ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
            have hne : k ≠ a := by rintro rfl; exact h hk_dvd
            omega
        have h2 : k ≤ hi := by
          by_cases h : (2 : ℤ) ∣ (b - p)
          · rw [show hi = b from ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]; exact hk.2
          · rw [show hi = b - 1 from ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
            have hne : k ≠ b := by rintro rfl; exact h hk_dvd
            omega
        omega
      have heq : hi + 2 = lo := by
        have hneg : hi < lo := not_le.mp hlohi
        have hev_diff : (2 : ℤ) ∣ (lo - hi) := by
          have : lo - hi = (lo - p) - (hi - p) := by ring
          rw [this]; exact dvd_sub hlo_dvd hhi_dvd
        rcases hev_diff with ⟨t, ht⟩
        have hbounds : lo ≤ a + 1 ∧ b - 1 ≤ hi := by
          constructor
          · by_cases h : (2 : ℤ) ∣ (a - p) <;> simp [lo, h]
          · by_cases h : (2 : ℤ) ∣ (b - p) <;> simp [hi, h]
        omega
      rw [hempty, Finset.sum_empty]
      change 0 = (r ^ lo - r ^ (hi + 2)) / (1 - r ^ 2)
      rw [heq, sub_self, zero_div]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (hab hp).elim), Finset.Icc_eq_empty hab,
      Finset.filter_empty, Finset.sum_empty]

/-- Parity-filtered geometric sum over $k \in [a, b]$ satisfying $\neg (2 \mid (k - p))$. -/
theorem zpow_sum_Icc_filter_not_dvd {r : ℂ} (hr0 : r ≠ 0) (hr2 : 1 - r ^ 2 ≠ 0)
    (a b p : ℤ) :
    ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k =
      if a ≤ b then
        let lo := if ¬ (2 : ℤ) ∣ (a - p) then a else a + 1
        let hi := if ¬ (2 : ℤ) ∣ (b - p) then b else b - 1
        (r ^ lo - r ^ (hi + 2)) / (1 - r ^ 2)
      else 0 := by
  have heq : ∀ k : ℤ, (¬ (2 : ℤ) ∣ (k - p)) ↔ (2 : ℤ) ∣ (k - (p + 1)) := fun k ↦ by omega
  simp_rw [heq]
  exact zpow_sum_Icc_filter_dvd hr0 hr2 a b (p + 1)

/-- 2D triangular parity-filtered geometric sum over $a \le l_0 < l_1 \le b'$ with
$\neg (2 \mid (l_0 - p))$ and $\neg (2 \mid (l_1 - p))$, assuming $b \le b'$. -/
theorem zpow_sum_Icc_tri_not_dvd {r₀ r₁ : ℂ} (_hr₀0 : r₀ ≠ 0) (hr₁0 : r₁ ≠ 0)
    (hr₁2 : 1 - r₁ ^ 2 ≠ 0) {a b b' : ℤ} (hbb' : b ≤ b') (p : ℤ) :
    ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)),
      r₀ ^ l₀ *
        ∑ l₁ ∈ (Finset.Icc (l₀ + 1) b').filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r₁ ^ l₁ =
      let hi₁ := if ¬ (2 : ℤ) ∣ (b' - p) then b' else b' - 1
      let S₀₁ := ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), (r₀ * r₁) ^ l₀
      let S₀ := ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r₀ ^ l₀
      (r₁ ^ 2 * S₀₁ - r₁ ^ (hi₁ + 2) * S₀) / (1 - r₁ ^ 2) := by
  set hi₁ : ℤ := if ¬ (2 : ℤ) ∣ (b' - p) then b' else b' - 1
  have hinner : ∀ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)),
      r₀ ^ l₀ *
          ∑ l₁ ∈ (Finset.Icc (l₀ + 1) b').filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r₁ ^ l₁ =
        (r₁ ^ 2 * (r₀ * r₁) ^ l₀ - r₁ ^ (hi₁ + 2) * r₀ ^ l₀) / (1 - r₁ ^ 2) := by
    intro l₀ hl₀
    rw [Finset.mem_filter, Finset.mem_Icc] at hl₀
    by_cases hle' : l₀ + 1 ≤ b'
    · rw [zpow_sum_Icc_filter_not_dvd hr₁0 hr₁2 (l₀ + 1) b' p,
        ite_eq_left_iff.mpr (fun hn ↦ (hn hle').elim)]
      dsimp only
      have hpar : (2 : ℤ) ∣ (l₀ + 1 - p) := by have := hl₀.2; omega
      rw [ite_eq_right_iff.mpr (fun hnp ↦ (hnp hpar).elim)]
      have hpow : r₀ ^ l₀ * r₁ ^ (l₀ + 1 + 1) = r₁ ^ 2 * (r₀ * r₁) ^ l₀ := by
        rw [show l₀ + 1 + 1 = l₀ + (2 : ℕ) by ring, zpow_add₀ hr₁0, mul_zpow]
        norm_cast; ring
      rw [mul_div_assoc', mul_sub, hpow]
      change (r₁ ^ 2 * (r₀ * r₁) ^ l₀ - r₀ ^ l₀ * r₁ ^ (hi₁ + 2)) / (1 - r₁ ^ 2) = _
      ring
    · have hl₀eq : l₀ = b' := by omega
      have hempty : (Finset.Icc (l₀ + 1) b').filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)) = ∅ := by
        rw [Finset.Icc_eq_empty hle', Finset.filter_empty]
      have hhi_eq : hi₁ = b' := by
        dsimp only [hi₁]
        exact ite_eq_left_iff.mpr (fun hn ↦ (hn (hl₀eq ▸ hl₀.2)).elim)
      rw [hempty, Finset.sum_empty, mul_zero, hhi_eq, ← hl₀eq, mul_zpow]
      have h0 : r₁ ^ 2 * (r₀ ^ l₀ * r₁ ^ l₀) - r₁ ^ (l₀ + 2) * r₀ ^ l₀ = 0 := by
        rw [show l₀ + 2 = l₀ + (2 : ℕ) by ring, zpow_add₀ hr₁0]; norm_cast; ring
      rw [h0, zero_div]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

end GeometricSums

section DegreeThreeEnumeration

/-- Exact enumeration of `involutionSet 3` (4 elements). -/
theorem involutionSet_three :
    involutionSet 3 =
      ([1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2] :
        List (Equiv.Perm (Fin 3))).toFinset := by
  ext σ
  simp only [mem_involutionSet_iff, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false]
  revert σ
  decide

private lemma isSigmaPartition_three_len_le {σ : Equiv.Perm (Fin 3)}
    {L : List (Finset (Fin 3))} (hL : IsSigmaPartition σ L) : L.length ≤ 3 := by
  have hmem : L ∈ sigmaPartitions 3 σ := mem_sigmaPartitions_iff.mpr hL
  rw [sigmaPartitions_def, Finset.mem_filter, Finset.mem_biUnion] at hmem
  rcases hmem.1 with ⟨k, hk, himg⟩
  rw [Finset.mem_image] at himg
  rcases himg with ⟨f, _, rfl⟩
  rw [Finset.mem_range] at hk
  rw [List.length_ofFn]
  omega

private lemma mem_finset_three_cases (S : Finset (Fin 3)) (hS : S.Nonempty) :
    S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
  · right; right; right; right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · exfalso; rcases hS with ⟨x, hx⟩; fin_cases x <;> contradiction

private lemma finset_three_two_parts {A B : Finset (Fin 3)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : Disjoint A B) (hu : A ∪ B = Finset.univ) :
    (A = {0} ∧ B = {1, 2}) ∨ (A = {1} ∧ B = {0, 2}) ∨ (A = {2} ∧ B = {0, 1}) ∨
      (A = {0, 1} ∧ B = {2}) ∨ (A = {0, 2} ∧ B = {1}) ∨ (A = {1, 2} ∧ B = {0}) := by
  rcases mem_finset_three_cases A hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_finset_three_cases B hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hd (by decide)
    | exact absurd hu (by decide)
    | simp

private lemma finset_three_three_parts {A B C : Finset (Fin 3)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (hu : A ∪ (B ∪ C) = Finset.univ) :
    (A = {0} ∧ B = {1} ∧ C = {2}) ∨ (A = {0} ∧ B = {2} ∧ C = {1}) ∨
      (A = {1} ∧ B = {0} ∧ C = {2}) ∨ (A = {1} ∧ B = {2} ∧ C = {0}) ∨
      (A = {2} ∧ B = {0} ∧ C = {1}) ∨ (A = {2} ∧ B = {1} ∧ C = {0}) := by
  have hcA := Finset.Nonempty.card_pos hA
  have hcB := Finset.Nonempty.card_pos hB
  have hcC := Finset.Nonempty.card_pos hC
  have hdABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hdAB, hdAC⟩
  have hsum : A.card + B.card + C.card = 3 := by
    have := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdBC,
      Finset.card_univ, Fintype.card_fin] at this
    omega
  have hc1A : A.card = 1 := by omega
  have hc1B : B.card = 1 := by omega
  have hc1C : C.card = 1 := by omega
  rcases Finset.card_eq_one.mp hc1A with ⟨a, rfl⟩
  rcases Finset.card_eq_one.mp hc1B with ⟨b, rfl⟩
  rcases Finset.card_eq_one.mp hc1C with ⟨c, rfl⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd hdAB (by decide)
    | exact absurd hdAC (by decide)
    | exact absurd hdBC (by decide)
    | simp

private lemma isSigmaPartition_three_id_iff (L : List (Finset (Fin 3))) :
    IsSigmaPartition (1 : Equiv.Perm (Fin 3)) L ↔
      L ∈ ([
        [{0, 1, 2}],
        [{0}, {1, 2}], [{1}, {0, 2}], [{2}, {0, 1}],
        [{0, 1}, {2}], [{0, 2}, {1}], [{1, 2}, {0}],
        [{0}, {1}, {2}], [{0}, {2}, {1}],
        [{1}, {0}, {2}], [{1}, {2}, {0}],
        [{2}, {0}, {1}], [{2}, {1}, {0}]
      ] : List (List (Finset (Fin 3)))) := by
  constructor
  · intro hL
    have hlen := isSigmaPartition_three_len_le hL
    rcases L with _ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, rest⟩⟩⟩⟩
    · exfalso
      have h := ((isSigmaPartition_def _ _).mp hL).2.2.2
      simp only [List.foldr_nil] at h
      exact Finset.univ_nonempty.ne_empty h.symm
    · have hA : A = Finset.univ := by simpa using ((isSigmaPartition_def _ _).mp hL).2.2.2
      subst hA
      have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      simp [hu]
    · have hne := ((isSigmaPartition_def _ _).mp hL).1
      have hpw := ((isSigmaPartition_def _ _).mp hL).2.1
      have hun := ((isSigmaPartition_def _ _).mp hL).2.2.2
      have hA : A.Nonempty := hne A List.mem_cons_self
      have hB : B.Nonempty := hne B (List.mem_cons_of_mem _ List.mem_cons_self)
      have hd : Disjoint A B := (List.pairwise_cons.mp hpw).1 B List.mem_cons_self
      have hu : A ∪ B = Finset.univ := by simpa using hun
      rcases finset_three_two_parts hA hB hd hu with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have hne := ((isSigmaPartition_def _ _).mp hL).1
      have hpw := ((isSigmaPartition_def _ _).mp hL).2.1
      have hun := ((isSigmaPartition_def _ _).mp hL).2.2.2
      have hA : A.Nonempty := hne A List.mem_cons_self
      have hB : B.Nonempty := hne B (List.mem_cons_of_mem _ List.mem_cons_self)
      have hC : C.Nonempty :=
        hne C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hdAB : Disjoint A B := (List.pairwise_cons.mp hpw).1 B List.mem_cons_self
      have hdAC : Disjoint A C :=
        (List.pairwise_cons.mp hpw).1 C (List.mem_cons_of_mem _ List.mem_cons_self)
      have hdBC : Disjoint B C :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 C List.mem_cons_self
      have hu : A ∪ (B ∪ C) = Finset.univ := by simpa using hun
      rcases finset_three_three_parts hA hB hC hdAB hdAC hdBC hu with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · simp only [List.length_cons] at hlen; omega
  · intro hmem
    rw [isSigmaPartition_def]
    revert L hmem
    decide

private lemma isSigmaPartition_three_swap_iff (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (L : List (Finset (Fin 3))) :
    IsSigmaPartition (Equiv.swap a b) L ↔
      L ∈ ([ [{0, 1, 2}], [{a, b}, {c}], [{c}, {a, b}] ] : List (List (Finset (Fin 3)))) := by
  have hfin3 : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
    intro x; fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> omega
  constructor
  · intro hL
    have hlen := isSigmaPartition_three_len_le hL
    have hne := ((isSigmaPartition_def _ _).mp hL).1
    have hpw := ((isSigmaPartition_def _ _).mp hL).2.1
    have hstab := ((isSigmaPartition_def _ _).mp hL).2.2.1
    have hun := ((isSigmaPartition_def _ _).mp hL).2.2.2
    have hpair_mem : ∀ S ∈ L, a ∈ S ↔ b ∈ S := fun S hS ↦
      ⟨fun ha ↦ by simpa [Equiv.swap_apply_left] using hstab S hS a ha,
       fun hb ↦ by simpa [Equiv.swap_apply_right] using hstab S hS b hb⟩
    rcases L with _ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, rest⟩⟩⟩⟩
    · exfalso
      simp only [List.foldr_nil] at hun
      exact Finset.univ_nonempty.ne_empty hun.symm
    · have hA : A = Finset.univ := by simpa using hun
      subst hA
      have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      simp [hu]
    · have hA : A.Nonempty := hne A List.mem_cons_self
      have hB : B.Nonempty := hne B (List.mem_cons_of_mem _ List.mem_cons_self)
      have hd : Disjoint A B := (List.pairwise_cons.mp hpw).1 B List.mem_cons_self
      have hu : A ∪ B = Finset.univ := by simpa using hun
      have hAa := hpair_mem A List.mem_cons_self
      have hBa := hpair_mem B (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha_mem : a ∈ A ∪ B := hu ▸ Finset.mem_univ a
      have hc_mem : c ∈ A ∪ B := hu ▸ Finset.mem_univ c
      rcases Finset.mem_union.mp ha_mem with haA | haB
      · have hbA : b ∈ A := hAa.mp haA
        have hcB : c ∈ B := by
          rcases Finset.mem_union.mp hc_mem with hcA | hcB
          · exfalso
            have hA_eq : A = Finset.univ := by
              ext x; simp only [Finset.mem_univ, iff_true]
              rcases hfin3 x with rfl | rfl | rfl <;> assumption
            have hnot : B = ∅ := Finset.disjoint_left.mp hd.symm |> fun h ↦
              Finset.eq_empty_of_forall_notMem fun x hx ↦ h hx (hA_eq ▸ Finset.mem_univ x)
            exact hB.ne_empty hnot
          · exact hcB
        have haB : a ∉ B := Finset.disjoint_left.mp hd haA
        have hbB : b ∉ B := Finset.disjoint_left.mp hd hbA
        have hcA : c ∉ A := Finset.disjoint_right.mp hd hcB
        have hAeq : A = {a, b} := by
          ext x
          rcases hfin3 x with rfl | rfl | rfl <;>
            simp [haA, hbA, hcA, hab, hac.symm, hbc.symm]
        have hBeq : B = {c} := by
          ext x; rcases hfin3 x with rfl | rfl | rfl <;> simp [haB, hbB, hcB, hac, hbc]
        simp [hAeq, hBeq]
      · have hbB : b ∈ B := hBa.mp haB
        have hcA : c ∈ A := by
          rcases Finset.mem_union.mp hc_mem with hcA | hcB
          · exact hcA
          · exfalso
            have hB_eq : B = Finset.univ := by
              ext x; simp only [Finset.mem_univ, iff_true]
              rcases hfin3 x with rfl | rfl | rfl <;> assumption
            have hnot : A = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
              Finset.disjoint_left.mp hd hx (hB_eq ▸ Finset.mem_univ x)
            exact hA.ne_empty hnot
        have haA : a ∉ A := Finset.disjoint_right.mp hd haB
        have hbA : b ∉ A := Finset.disjoint_right.mp hd hbB
        have hcB : c ∉ B := Finset.disjoint_left.mp hd hcA
        have hAeq : A = {c} := by
          ext x; rcases hfin3 x with rfl | rfl | rfl <;> simp [haA, hbA, hcA, hac, hbc]
        have hBeq : B = {a, b} := by
          ext x
          rcases hfin3 x with rfl | rfl | rfl <;>
            simp [haB, hbB, hcB, hab, hac.symm, hbc.symm]
        simp [hAeq, hBeq]
    · exfalso
      have hA : A.Nonempty := hne A List.mem_cons_self
      have hB : B.Nonempty := hne B (List.mem_cons_of_mem _ List.mem_cons_self)
      have hC : C.Nonempty :=
        hne C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hdAB : Disjoint A B := (List.pairwise_cons.mp hpw).1 B List.mem_cons_self
      have hdAC : Disjoint A C :=
        (List.pairwise_cons.mp hpw).1 C (List.mem_cons_of_mem _ List.mem_cons_self)
      have hdBC : Disjoint B C :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 C List.mem_cons_self
      have hu : A ∪ (B ∪ C) = Finset.univ := by simpa using hun
      have hAa := hpair_mem A List.mem_cons_self
      have hBa := hpair_mem B (List.mem_cons_of_mem _ List.mem_cons_self)
      have hCa := hpair_mem C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hdABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hdAB, hdAC⟩
      have hsum : A.card + B.card + C.card = 3 := by
        have := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdBC,
          Finset.card_univ, Fintype.card_fin] at this
        omega
      have hcA : A.card ≤ 1 := by have := hB.card_pos; have := hC.card_pos; omega
      have hcB : B.card ≤ 1 := by have := hA.card_pos; have := hC.card_pos; omega
      have hcC : C.card ≤ 1 := by have := hA.card_pos; have := hB.card_pos; omega
      rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ a) with haA | haBC
      · have h2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨a, haA, b, hAa.mp haA, hab⟩
        omega
      · rcases Finset.mem_union.mp haBC with haB | haC
        · have h2 : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨a, haB, b, hBa.mp haB, hab⟩
          omega
        · have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨a, haC, b, hCa.mp haC, hab⟩
          omega
    · simp only [List.length_cons] at hlen; omega
  · intro hmem
    rw [isSigmaPartition_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · intro S hS; rw [List.mem_singleton.mp hS]; exact ⟨0, by simp⟩
      · intro S hS i _
        rw [List.mem_singleton.mp hS]
        generalize Equiv.swap a b i = y
        fin_cases y <;> simp
      · ext x; fin_cases x <;> simp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS
        · exact ⟨a, by simp⟩
        · rw [List.mem_singleton.mp hS]; exact ⟨c, by simp⟩
      · rw [List.pairwise_cons]
        refine ⟨fun T hT ↦ ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton.mp hT]
        exact Finset.disjoint_singleton_right.mpr (by simp [hac.symm, hbc.symm])
      · intro S hS i hi; rcases List.mem_cons.mp hS with rfl | hS
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with hia | hib
          · right; rw [hia, Equiv.swap_apply_left]
          · left; rw [hib, Equiv.swap_apply_right]
        · rw [List.mem_singleton.mp hS] at hi ⊢
          rw [Finset.mem_singleton.mp hi, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
          exact Finset.mem_singleton_self c
      · ext x; simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        rcases hfin3 x with rfl | rfl | rfl <;> simp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS
        · exact ⟨c, by simp⟩
        · rw [List.mem_singleton.mp hS]; exact ⟨a, by simp⟩
      · rw [List.pairwise_cons]
        refine ⟨fun T hT ↦ ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton.mp hT]
        exact Finset.disjoint_singleton_left.mpr (by simp [hac.symm, hbc.symm])
      · intro S hS i hi; rcases List.mem_cons.mp hS with rfl | hS
        · rw [Finset.mem_singleton.mp hi, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
          exact Finset.mem_singleton_self c
        · rw [List.mem_singleton.mp hS] at hi ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with hia | hib
          · right; rw [hia, Equiv.swap_apply_left]
          · left; rw [hib, Equiv.swap_apply_right]
      · ext x; simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        rcases hfin3 x with rfl | rfl | rfl <;> simp

/-- Exact `sigmaPartitions 3 1` enumeration (13 partitions). -/
theorem sigmaPartitions_three_id :
    sigmaPartitions 3 (1 : Equiv.Perm (Fin 3)) =
      ([
        [{0, 1, 2}],
        [{0}, {1, 2}], [{1}, {0, 2}], [{2}, {0, 1}],
        [{0, 1}, {2}], [{0, 2}, {1}], [{1, 2}, {0}],
        [{0}, {1}, {2}], [{0}, {2}, {1}],
        [{1}, {0}, {2}], [{1}, {2}, {0}],
        [{2}, {0}, {1}], [{2}, {1}, {0}]
      ] : List (List (Finset (Fin 3)))).toFinset := by
  ext L
  rw [mem_sigmaPartitions_iff, isSigmaPartition_three_id_iff, List.mem_toFinset]

/-- Exact `sigmaPartitions 3 (Equiv.swap 0 1)` enumeration (3 partitions). -/
theorem sigmaPartitions_three_swap01 :
    sigmaPartitions 3 (Equiv.swap (0 : Fin 3) 1) =
      ([ [{0, 1, 2}], [{0, 1}, {2}], [{2}, {0, 1}] ] :
        List (List (Finset (Fin 3)))).toFinset := by
  ext L
  rw [mem_sigmaPartitions_iff,
    isSigmaPartition_three_swap_iff 0 1 2 (by decide) (by decide) (by decide),
    List.mem_toFinset]

/-- Exact `sigmaPartitions 3 (Equiv.swap 0 2)` enumeration (3 partitions). -/
theorem sigmaPartitions_three_swap02 :
    sigmaPartitions 3 (Equiv.swap (0 : Fin 3) 2) =
      ([ [{0, 1, 2}], [{0, 2}, {1}], [{1}, {0, 2}] ] :
        List (List (Finset (Fin 3)))).toFinset := by
  ext L
  rw [mem_sigmaPartitions_iff,
    isSigmaPartition_three_swap_iff 0 2 1 (by decide) (by decide) (by decide),
    List.mem_toFinset]

/-- Exact `sigmaPartitions 3 (Equiv.swap 1 2)` enumeration (3 partitions). -/
theorem sigmaPartitions_three_swap12 :
    sigmaPartitions 3 (Equiv.swap (1 : Fin 3) 2) =
      ([ [{0, 1, 2}], [{1, 2}, {0}], [{0}, {1, 2}] ] :
        List (List (Finset (Fin 3)))).toFinset := by
  ext L
  rw [mem_sigmaPartitions_iff,
    isSigmaPartition_three_swap_iff 1 2 0 (by decide) (by decide) (by decide),
    List.mem_toFinset]

private lemma twoCycleCount_three_vals :
    twoCycleCount (1 : Equiv.Perm (Fin 3)) = 0 ∧
      twoCycleCount (Equiv.swap (0 : Fin 3) 1) = 1 ∧
      twoCycleCount (Equiv.swap (0 : Fin 3) 2) = 1 ∧
      twoCycleCount (Equiv.swap (1 : Fin 3) 2) = 1 := by
  simp only [twoCycleCount_def]
  have h0 : (Finset.univ.filter fun i : Fin 3 ↦ (1 : Equiv.Perm (Fin 3)) i ≠ i) = ∅ := by decide
  have h01 : (Finset.univ.filter fun i : Fin 3 ↦ Equiv.swap (0 : Fin 3) 1 i ≠ i) = {0, 1} := by
    decide
  have h02 : (Finset.univ.filter fun i : Fin 3 ↦ Equiv.swap (0 : Fin 3) 2 i ≠ i) = {0, 2} := by
    decide
  have h12 : (Finset.univ.filter fun i : Fin 3 ↦ Equiv.swap (1 : Fin 3) 2 i ≠ i) = {1, 2} := by
    decide
  rw [h0, h01, h02, h12]
  refine ⟨by decide, by decide, by decide, by decide⟩

private lemma partitionInversion_three_id_vals :
    partitionInversion [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      partitionInversion [({0} : Finset (Fin 3)), {1, 2}] = 2 ∧
      partitionInversion [({1} : Finset (Fin 3)), {0, 2}] = 1 ∧
      partitionInversion [({2} : Finset (Fin 3)), {0, 1}] = 0 ∧
      partitionInversion [({0, 1} : Finset (Fin 3)), {2}] = 2 ∧
      partitionInversion [({0, 2} : Finset (Fin 3)), {1}] = 1 ∧
      partitionInversion [({1, 2} : Finset (Fin 3)), {0}] = 0 ∧
      partitionInversion [({0} : Finset (Fin 3)), {1}, {2}] = 3 ∧
      partitionInversion [({0} : Finset (Fin 3)), {2}, {1}] = 2 ∧
      partitionInversion [({1} : Finset (Fin 3)), {0}, {2}] = 2 ∧
      partitionInversion [({1} : Finset (Fin 3)), {2}, {0}] = 1 ∧
      partitionInversion [({2} : Finset (Fin 3)), {0}, {1}] = 1 ∧
      partitionInversion [({2} : Finset (Fin 3)), {1}, {0}] = 0 := by
  simp only [partitionInversion_def, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma sigmaCrossing_three_id_zero (L : List (Finset (Fin 3))) :
    sigmaCrossing (1 : Equiv.Perm (Fin 3)) L = 0 := by
  rw [sigmaCrossing_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ _ ⟨h1, h2, _⟩
  exact lt_asymm h1 (by simpa using h2)

private lemma sigmaCrossing_three_swap_vals :
    sigmaCrossing (Equiv.swap (0 : Fin 3) 1) [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 1) [({0, 1} : Finset (Fin 3)), {2}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 1) [({2} : Finset (Fin 3)), {0, 1}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 2) [({0, 1, 2} : Finset (Fin 3))] = 1 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 2) [({0, 2} : Finset (Fin 3)), {1}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 2) [({1} : Finset (Fin 3)), {0, 2}] = 0 ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({1, 2} : Finset (Fin 3)), {0}] = 0 ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({0} : Finset (Fin 3)), {1, 2}] = 0 := by
  simp only [sigmaCrossing_def, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.getD_cons_zero, List.getD_cons_succ]
  have hfilt (S : Finset (Fin 3)) (σ : Equiv.Perm (Fin 3))
      (h : ∀ p ∈ S ×ˢ S, ¬ (p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1)) :
      ((S ×ˢ S).filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card =
        0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p hp hc ↦ h p hp hc
  have h02u : ((({0, 1, 2} : Finset (Fin 3)) ×ˢ ({0, 1, 2} : Finset (Fin 3))).filter
      fun p : Fin 3 × Fin 3 ↦ p.1 < p.2 ∧ p.2 < Equiv.swap 0 2 p.1 ∧
        Equiv.swap 0 2 p.2 < Equiv.swap 0 2 p.1) = {(0, 1)} := by decide
  refine ⟨hfilt _ _ (by decide), add_eq_zero.mpr ⟨hfilt _ _ (by decide), hfilt _ _ (by decide)⟩,
    add_eq_zero.mpr ⟨hfilt _ _ (by decide), hfilt _ _ (by decide)⟩, ?_,
    add_eq_zero.mpr ⟨hfilt _ _ (by decide), hfilt _ _ (by decide)⟩,
    add_eq_zero.mpr ⟨hfilt _ _ (by decide), hfilt _ _ (by decide)⟩,
    hfilt _ _ (by decide), add_eq_zero.mpr ⟨hfilt _ _ (by decide), hfilt _ _ (by decide)⟩,
    add_eq_zero.mpr ⟨hfilt _ _ (by decide), hfilt _ _ (by decide)⟩⟩
  rw [h02u, Finset.card_singleton]

private lemma tailTriangular_three_len1 (S : Finset (Fin 3)) (hS : S = {0, 1, 2}) :
    tailTriangular [S] 0 = 6 := by
  subst hS; simp [tailTriangular_def, tailCount_def]

private lemma tailTriangular_three_1_2 (S : Finset (Fin 3)) (T : Finset (Fin 3))
    (h1 : S.card = 1) (h2 : T.card = 2) :
    tailTriangular [S, T] 0 = 6 ∧ tailTriangular [S, T] 1 = 3 := by
  simp [tailTriangular_def, tailCount_def, h1, h2]

private lemma tailTriangular_three_2_1 (S : Finset (Fin 3)) (T : Finset (Fin 3))
    (h1 : S.card = 2) (h2 : T.card = 1) :
    tailTriangular [S, T] 0 = 6 ∧ tailTriangular [S, T] 1 = 1 := by
  simp [tailTriangular_def, tailCount_def, h1, h2]

private lemma tailTriangular_three_1_1_1 (S T U : Finset (Fin 3))
    (h1 : S.card = 1) (h2 : T.card = 1) (h3 : U.card = 1) :
    tailTriangular [S, T, U] 0 = 6 ∧ tailTriangular [S, T, U] 1 = 3 ∧
      tailTriangular [S, T, U] 2 = 1 := by
  simp [tailTriangular_def, tailCount_def, h1, h2, h3]

/-- **Proposition 5.1 at $n = 3$ (`main.tex` lines 1413–1422):**
`prop51CombinatorialSum q 3 = 1` for every $q > 1$. -/
theorem prop51CombinatorialSum_three {q : ℕ} (hq : 1 < q) :
    prop51CombinatorialSum q 3 = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < q).ne'
  have hq1 : (q : ℂ) ^ 1 - 1 ≠ 0 := pow_sub_one_ne_zero_of_one_lt hq (by decide)
  have hq1' : (q : ℂ) - 1 ≠ 0 := by simpa using hq1
  have hq3 : (q : ℂ) ^ 3 - 1 ≠ 0 := pow_sub_one_ne_zero_of_one_lt hq (by decide)
  have hq6 : (q : ℂ) ^ 6 - 1 ≠ 0 := pow_sub_one_ne_zero_of_one_lt hq (by decide)
  rw [prop51CombinatorialSum_def, involutionSet_three,
    List.sum_toFinset _ (by decide :
      ([1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2] :
        List (Equiv.Perm (Fin 3))).Nodup)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [sigmaPartitions_three_id, sigmaPartitions_three_swap01,
    sigmaPartitions_three_swap02, sigmaPartitions_three_swap12]
  rw [List.sum_toFinset _ (by decide), List.sum_toFinset _ (by decide),
    List.sum_toFinset _ (by decide), List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases twoCycleCount_three_vals with ⟨h2c_id, h2c_01, h2c_02, h2c_12⟩
  rcases partitionInversion_three_id_vals with
    ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12⟩
  rcases sigmaCrossing_three_swap_vals with
    ⟨hs01_0, hs01_1, hs01_2, hs02_0, hs02_1, hs02_2, hs12_0, hs12_1, hs12_2⟩
  simp_rw [sigmaCrossing_three_id_zero]
  rw [h2c_id, h2c_01, h2c_02, h2c_12, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10,
    hi11, hi12, hs01_0, hs01_1, hs01_2, hs02_0, hs02_1, hs02_2, hs12_0, hs12_1, hs12_2]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.cast_zero, neg_zero, zpow_zero, Nat.cast_one,
    mul_one, show (3 * (3 + 1) / 2 : ℕ) = 6 by decide, List.length_cons, List.length_nil,
    Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, add_zero, zero_add]
  have htt0 := tailTriangular_three_len1 {0, 1, 2} rfl
  have htt1 := tailTriangular_three_1_2 {0} {1, 2} (by decide) (by decide)
  have htt2 := tailTriangular_three_1_2 {1} {0, 2} (by decide) (by decide)
  have htt3 := tailTriangular_three_1_2 {2} {0, 1} (by decide) (by decide)
  have htt4 := tailTriangular_three_2_1 {0, 1} {2} (by decide) (by decide)
  have htt5 := tailTriangular_three_2_1 {0, 2} {1} (by decide) (by decide)
  have htt6 := tailTriangular_three_2_1 {1, 2} {0} (by decide) (by decide)
  have htt7 := tailTriangular_three_1_1_1 {0} {1} {2} (by decide) (by decide) (by decide)
  have htt8 := tailTriangular_three_1_1_1 {0} {2} {1} (by decide) (by decide) (by decide)
  have htt9 := tailTriangular_three_1_1_1 {1} {0} {2} (by decide) (by decide) (by decide)
  have htt10 := tailTriangular_three_1_1_1 {1} {2} {0} (by decide) (by decide) (by decide)
  have htt11 := tailTriangular_three_1_1_1 {2} {0} {1} (by decide) (by decide) (by decide)
  have htt12 := tailTriangular_three_1_1_1 {2} {1} {0} (by decide) (by decide) (by decide)
  rw [htt0, htt1.1, htt1.2, htt2.1, htt2.2, htt3.1, htt3.2, htt4.1, htt4.2, htt5.1, htt5.2,
    htt6.1, htt6.2, htt7.1, htt7.2.1, htt7.2.2, htt8.1, htt8.2.1, htt8.2.2, htt9.1, htt9.2.1,
    htt9.2.2, htt10.1, htt10.2.1, htt10.2.2, htt11.1, htt11.2.1, htt11.2.2, htt12.1, htt12.2.1,
    htt12.2.2]
  simp only [Nat.cast_ofNat]
  field_simp [hq0, hq1, hq1', hq3, hq6]
  ring

/-- Specialization of Theorem 6.3 at $d = 3$: $S_{3, 3}(B, s)^\chi = 1$. -/
theorem explicitSiegelSeriesChi_three_three {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (s : ℂ) :
    explicitSiegelSeriesChi h2u hψ ϖ 3 α e s = 1 := by
  rw [explicitSiegelSeriesChi_self]
  exact prop51CombinatorialSum_three one_lt_natCard_residueField

end DegreeThreeEnumeration

end Papers.arxiv_2302_04429
