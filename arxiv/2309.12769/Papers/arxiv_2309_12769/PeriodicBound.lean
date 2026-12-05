module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2309_12769.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Maximum-Order Complexity and 2-Adic Complexity of Periodic Sequences

This module formalizes the periodic complexity stabilization properties, 2-adic rational series
identities, the upper bound relating maximum-order complexity and 2-adic complexity for periodic
binary sequences, and the coset-residue characterization of maximum-order complexity from Zhiru
Chen, Zhixiong Chen, Jakob Obrovsky, and Arne Winterhof, *Maximum-Order Complexity and 2-Adic
Complexity* (`arXiv:2309.12769`, Sections 1, 3, and 4.1):

- Periodic stabilization of maximum-order and linear complexity, Rizomiliotis's distinct-window
  characterization, the Jansen-Boekee bounds, and shift invariance.
- Period-independence and arithmetic properties of the minimal connection integer `connectionInt`
  and numerator `connectionNum`, multiplicative order of `2` modulo `connectionInt`, and the
  2-adic rational generating series in `ℚ_[2]`.
- Stabilization of the $N$th 2-adic complexity for $N > 2T$ together with the $T = 5$ sharpness
  example at $N = 2T$.
- The periodic upper bound $M(\mathcal{S}) \le \lceil \Phi_2(\mathcal{S}) \rceil$ and its
  symmetric refinement via the period-reversed sequence $\mathcal{S}^{\mathrm{rev}}$.
- The necessary and sufficient characterization of $M(\mathcal{S})$ via modulo-$2^k$ separation of
  the coset orbit $D_A = \{A \cdot 2^n \bmod q : 0 \le n < T\}$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2309_12769

/-! ## Periodic Complexity Stabilization, Window Characterization, and Shift Invariance -/

private lemma zmod2_eq_add_of_add_eq {a b c : ZMod 2} (h : a + b = c) : b = a + c := by
  revert a b c; decide

private lemma sum_range_periodic_eq {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (i : ℕ) :
    ∑ r ∈ Finset.range T, s (i + r) = ∑ r ∈ Finset.range T, s r := by
  set m := T - 1
  have hm : T = m + 1 := by omega
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih, hm, Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : s (i + 1 + m) = s (i + 0) := by
      rw [show i + 1 + m = i + T by omega, hs i, Nat.add_zero]
    have hsum : ∑ k ∈ Finset.range m, s (i + 1 + k) =
        ∑ k ∈ Finset.range m, s (i + (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show i + 1 + k = i + (k + 1) by omega]
    rw [hlast, hsum]

/-- For a `T`-periodic binary sequence `s` (`1 ≤ T`), the maximum-order complexity satisfies
`maxOrderComplexity s ≤ T - 1`. -/
theorem maxOrderComplexity_le_pred_period {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    maxOrderComplexity s ≤ T - 1 := by
  apply maxOrderComplexity_le
  rw [generatesSeq_iff]
  let c : ZMod 2 := ∑ r ∈ Finset.range T, s r
  refine ⟨(∑ k : Fin (T - 1), MvPolynomial.X k) + MvPolynomial.C c, fun i ↦ ?_⟩
  have hsplit : (∑ r ∈ Finset.range (T - 1), s (i + r)) + s (i + (T - 1)) = c := by
    rw [← Finset.sum_range_succ, show T - 1 + 1 = T by omega]
    exact sum_range_periodic_eq hT hs i
  rw [zmod2_eq_add_of_add_eq hsplit, map_add, map_sum, MvPolynomial.eval_C]
  simp only [MvPolynomial.eval_X]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ s (i + r)) (T - 1)]

private lemma periodic_mod_eq {s : ℕ → ZMod 2} {T : ℕ} (hs : Function.Periodic s T) (n : ℕ) :
    s n = s (n % T) := by
  conv_lhs => rw [← Nat.div_add_mod n T, Nat.add_comm, Nat.mul_comm]
  exact hs.nat_mul (n / T) (n % T)

/-- For a `T`-periodic binary sequence `s` (`1 ≤ T`) and any `N ≥ 2 * T - 1`, the $N$th
maximum-order complexity equals `maxOrderComplexity s`. -/
theorem nthMaxOrderComplexity_eq_maxOrderComplexity_of_periodic {s : ℕ → ZMod 2} {T N : ℕ}
    (hT : 1 ≤ T) (hs : Function.Periodic s T) (hN : 2 * T - 1 ≤ N) :
    nthMaxOrderComplexity s N = maxOrderComplexity s := by
  have hle : ∀ K : ℕ, nthMaxOrderComplexity s K ≤ maxOrderComplexity s := fun K ↦
    (nthMaxOrderComplexity_le_iff s K _).mpr
      (generatesPrefix_of_generatesSeq K
        (generatesSeq_maxOrderComplexity ⟨T, generatesSeq_of_periodic hT hs⟩))
  refine le_antisymm (hle N) ?_
  set m := nthMaxOrderComplexity s (2 * T - 1)
  have hm_le_T : m ≤ T - 1 :=
    (hle (2 * T - 1)).trans (maxOrderComplexity_le_pred_period hT hs)
  have hm_mono : m ≤ nthMaxOrderComplexity s N := nthMaxOrderComplexity_mono s hN
  obtain ⟨f, hf⟩ := generatesPrefix_iff.mp (generatesPrefix_nthMaxOrderComplexity s (2 * T - 1))
  have hseq : GeneratesSeq s m := by
    rw [generatesSeq_iff]
    refine ⟨f, fun i ↦ ?_⟩
    have hper_add : ∀ x : ℕ, s (i + x) = s (i % T + x) := fun x ↦ by
      rw [periodic_mod_eq hs (i + x), periodic_mod_eq hs (i % T + x), Nat.mod_add_mod]
    have hlt : i % T < T := Nat.mod_lt i hT
    rw [hper_add m, hf (i % T) (by omega)]
    exact congr_arg (fun g ↦ MvPolynomial.eval g f) (funext fun k ↦ (hper_add k.val).symm)
  exact (maxOrderComplexity_le hseq).trans hm_mono

/-- For a `T`-periodic binary sequence `s` (`1 ≤ T`) and any `N ≥ 2 * T`,
`nthMaxOrderComplexity s N = nthMaxOrderComplexity s (2 * T - 1)`. -/
theorem nthMaxOrderComplexity_eq_two_mul_sub_one {s : ℕ → ZMod 2} {T N : ℕ}
    (hT : 1 ≤ T) (hs : Function.Periodic s T) (hN : 2 * T ≤ N) :
    nthMaxOrderComplexity s N = nthMaxOrderComplexity s (2 * T - 1) := by
  rw [nthMaxOrderComplexity_eq_maxOrderComplexity_of_periodic hT hs (by omega),
    nthMaxOrderComplexity_eq_maxOrderComplexity_of_periodic hT hs le_rfl]

/-- For a `T`-periodic binary sequence `s` (`1 ≤ T`), `linearComplexity s ≤ T`. -/
theorem linearComplexity_le_period {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    linearComplexity s ≤ T :=
  linearComplexity_le (generatesLinearSeq_of_periodic hT hs)

/-- For a `T`-periodic binary sequence `s` (`1 ≤ T`) and any `N ≥ 2 * T`, the $N$th linear
complexity equals `linearComplexity s`. -/
theorem nthLinearComplexity_eq_linearComplexity_of_periodic {s : ℕ → ZMod 2} {T N : ℕ}
    (hT : 1 ≤ T) (hs : Function.Periodic s T) (hN : 2 * T ≤ N) :
    nthLinearComplexity s N = linearComplexity s := by
  have hle : ∀ K : ℕ, nthLinearComplexity s K ≤ linearComplexity s := fun K ↦ by
    rw [nthLinearComplexity_le_iff]
    obtain ⟨c, hc⟩ := generatesLinearSeq_iff.mp
      (generatesLinearSeq_linearComplexity ⟨T, generatesLinearSeq_of_periodic hT hs⟩)
    exact generatesLinearPrefix_iff.mpr ⟨c, fun i _ ↦ hc i⟩
  refine le_antisymm (hle N) ?_
  set m := nthLinearComplexity s (2 * T)
  have hm_le_T : m ≤ T := (hle (2 * T)).trans (linearComplexity_le_period hT hs)
  have hm_mono : m ≤ nthLinearComplexity s N := by
    rw [nthLinearComplexity_le_iff]
    obtain ⟨c, hc⟩ := generatesLinearPrefix_iff.mp (generatesLinearPrefix_nthLinearComplexity s N)
    exact generatesLinearPrefix_iff.mpr ⟨c, fun i hi ↦ hc i (by omega)⟩
  obtain ⟨c, hc⟩ := generatesLinearPrefix_iff.mp
    (generatesLinearPrefix_nthLinearComplexity s (2 * T))
  have hseq : GeneratesLinearSeq s m := by
    rw [generatesLinearSeq_iff]
    refine ⟨c, fun i ↦ ?_⟩
    have hper_add : ∀ x : ℕ, s (i + x) = s (i % T + x) := fun x ↦ by
      rw [periodic_mod_eq hs (i + x), periodic_mod_eq hs (i % T + x), Nat.mod_add_mod]
    have hlt : i % T < T := Nat.mod_lt i hT
    rw [hper_add m, hc (i % T) (by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hper_add k.val]
  exact (linearComplexity_le hseq).trans hm_mono

/-- Rizomiliotis's distinct-window characterization: for a `T`-periodic binary sequence `s`
(`1 ≤ T`), `maxOrderComplexity s` is the least window length `k` for which all `minimalPeriodOf s`
cyclic windows of length `k` are pairwise distinct. -/
theorem isLeast_distinct_windows_maxOrderComplexity
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) :
    IsLeast {k : ℕ | ∀ i < minimalPeriodOf s, ∀ j < minimalPeriodOf s,
      (∀ r < k, s (i + r) = s (j + r)) → i = j} (maxOrderComplexity s) := by
  set T₀ := minimalPeriodOf s
  have hT₀_pos : 0 < T₀ := minimalPeriodOf_pos hT hs
  have hper₀ : Function.Periodic s T₀ := periodic_minimalPeriodOf hT hs
  set M := maxOrderComplexity s
  constructor
  · intro i hi j hj hwin
    have hstep := (generatesSeq_iff_windows_agree s M).mp
      (generatesSeq_maxOrderComplexity ⟨T, generatesSeq_of_periodic hT hs⟩)
    have hall : ∀ n : ℕ, s (i + n) = s (j + n) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hn : n < M
        · exact hwin n hn
        · rw [show i + n = (i + (n - M)) + M by omega,
            show j + n = (j + (n - M)) + M by omega]
          exact hstep (i + (n - M)) (j + (n - M)) fun r hr ↦ by
            rw [show i + (n - M) + r = i + (n - M + r) by omega,
              show j + (n - M) + r = j + (n - M + r) by omega]
            exact ih (n - M + r) (by omega)
    have hlt_false : ∀ a b : ℕ, a < b → b < T₀ → (∀ n : ℕ, s (a + n) = s (b + n)) → False := by
      intro a b hab hb hall'
      have hd_per : Function.Periodic s (b - a) := fun n ↦ by
        have hmul : a ≤ n + a * T₀ := by
          have : a * 1 ≤ a * T₀ := Nat.mul_le_mul_left a hT₀_pos
          omega
        set m := n + a * T₀ - a
        rw [(hper₀.nat_mul a (n + (b - a))).symm, (hper₀.nat_mul a n).symm]
        simp only [Nat.cast_id]
        have h1 : n + (b - a) + a * T₀ = b + m := by omega
        have h2 : n + a * T₀ = a + m := by omega
        rw [h1, h2, hall' m]
      have hle : T₀ ≤ b - a := minimalPeriodOf_le (by omega) hd_per
      omega
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim (hlt_false i j hij hj hall)
    · rfl
    · exact False.elim (hlt_false j i hji hi fun n ↦ (hall n).symm)
  · intro k hk
    rw [maxOrderComplexity_le_iff ⟨T, generatesSeq_of_periodic hT hs⟩,
      generatesSeq_iff_windows_agree]
    intro i' j' hwin
    have hper_add : ∀ a x : ℕ, s (a + x) = s (a % T₀ + x) := fun a x ↦ by
      rw [periodic_mod_eq hper₀ (a + x), periodic_mod_eq hper₀ (a % T₀ + x), Nat.mod_add_mod]
    have heq : i' % T₀ = j' % T₀ := hk (i' % T₀) (Nat.mod_lt i' hT₀_pos)
      (j' % T₀) (Nat.mod_lt j' hT₀_pos) fun r hr ↦ by
        rw [← hper_add i' r, ← hper_add j' r]; exact hwin r hr
    rw [hper_add i' k, hper_add j' k, heq]

private lemma periodic_of_one_le_minimalPeriodOf {s : ℕ → ZMod 2} (h : 1 ≤ minimalPeriodOf s) :
    Function.Periodic s (minimalPeriodOf s) := by
  have hne : ({T : ℕ | 0 < T ∧ Function.Periodic s T}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [minimalPeriodOf_def, hemp, Nat.sInf_empty] at h
    omega
  rw [minimalPeriodOf_def]
  exact (Nat.sInf_mem hne).2

/-- Jansen-Boekee bounds for non-constant periodic binary sequences (`2 ≤ minimalPeriodOf s`):
`⌈log₂(T₀)⌉ ≤ M(s) < T₀` where `T₀ = minimalPeriodOf s`. -/
theorem ceil_logb_minimalPeriodOf_le_maxOrderComplexity {s : ℕ → ZMod 2}
    (hT₀ : 2 ≤ minimalPeriodOf s) :
    ⌈Real.logb 2 (minimalPeriodOf s : ℝ)⌉ ≤ (maxOrderComplexity s : ℤ) ∧
      maxOrderComplexity s < minimalPeriodOf s := by
  set T₀ := minimalPeriodOf s
  have hper₀ : Function.Periodic s T₀ := periodic_of_one_le_minimalPeriodOf (by omega)
  set M := maxOrderComplexity s
  have hM_le : M ≤ T₀ - 1 := maxOrderComplexity_le_pred_period (by omega) hper₀
  refine ⟨?_, by omega⟩
  have hdist := (isLeast_distinct_windows_maxOrderComplexity (by omega) hper₀).1
  let w : Fin T₀ → (Fin M → ZMod 2) := fun i r ↦ s (i.val + r.val)
  have hwinj : Function.Injective w := fun i j hij ↦ by
    ext; exact hdist i.val i.isLt j.val j.isLt fun r hr ↦ congr_fun hij ⟨r, hr⟩
  have hcard : T₀ ≤ 2 ^ M := by
    simpa [Fintype.card_pi, ZMod.card] using Fintype.card_le_of_injective w hwinj
  rw [Int.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
    Real.rpow_intCast, zpow_natCast]
  exact_mod_cast hcard

private lemma periodic_shift {s : ℕ → ZMod 2} {P : ℕ} (hs : Function.Periodic s P) (τ : ℕ) :
    Function.Periodic (fun n ↦ s (n + τ)) P := fun n ↦ by
  dsimp only
  rw [show n + P + τ = (n + τ) + P by omega, hs (n + τ)]

private lemma shift_inv_eq {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T)
    (τ : ℕ) :
    (fun n ↦ (fun m ↦ s (m + τ)) (n + τ * (T - 1))) = s := by
  ext n
  dsimp only
  have hmul : τ * (T - 1) + τ = τ * T := by
    calc
      τ * (T - 1) + τ = τ * ((T - 1) + 1) := by ring
      _ = τ * T := by rw [show T - 1 + 1 = T by omega]
  rw [show n + τ * (T - 1) + τ = n + τ * T by omega]
  exact hs.nat_mul τ n

/-- Shifting a `T`-periodic sequence (`1 ≤ T`) preserves `minimalPeriodOf`. -/
theorem minimalPeriodOf_shift {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    minimalPeriodOf (fun n ↦ s (n + τ)) = minimalPeriodOf s := by
  have hle : ∀ {u : ℕ → ZMod 2} (σ : ℕ), (∃ P > 0, Function.Periodic u P) →
      minimalPeriodOf (fun n ↦ u (n + σ)) ≤ minimalPeriodOf u := fun σ ⟨P, hP, huP⟩ ↦
    minimalPeriodOf_le (minimalPeriodOf_pos hP huP)
      (periodic_shift (periodic_minimalPeriodOf hP huP) σ)
  refine le_antisymm (hle τ ⟨T, hT, hs⟩) ?_
  have h1 := hle (u := fun m ↦ s (m + τ)) (τ * (T - 1)) ⟨T, hT, periodic_shift hs τ⟩
  rwa [shift_inv_eq hT hs τ] at h1

/-- Shifting a `T`-periodic sequence (`1 ≤ T`) preserves `maxOrderComplexity`. -/
theorem maxOrderComplexity_shift {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    maxOrderComplexity (fun n ↦ s (n + τ)) = maxOrderComplexity s := by
  have hle : ∀ {u : ℕ → ZMod 2} (σ : ℕ), (∃ P > 0, Function.Periodic u P) →
      maxOrderComplexity (fun n ↦ u (n + σ)) ≤ maxOrderComplexity u := by
    intro u σ ⟨P, hP, huP⟩
    apply maxOrderComplexity_le
    obtain ⟨f, hf⟩ := generatesSeq_iff.mp
      (generatesSeq_maxOrderComplexity ⟨P, generatesSeq_of_periodic hP huP⟩)
    refine generatesSeq_iff.mpr ⟨f, fun i ↦ ?_⟩
    rw [show i + maxOrderComplexity u + σ = (i + σ) + maxOrderComplexity u by omega, hf (i + σ)]
    exact congr_arg (fun g ↦ MvPolynomial.eval g f)
      (funext fun k ↦ by rw [show i + σ + k.val = i + k.val + σ by omega])
  refine le_antisymm (hle τ ⟨T, hT, hs⟩) ?_
  have h1 := hle (u := fun m ↦ s (m + τ)) (τ * (T - 1)) ⟨T, hT, periodic_shift hs τ⟩
  rwa [shift_inv_eq hT hs τ] at h1

/-! ## Connection Integer, Period-Independence, and 2-Adic Rational Series -/

private lemma geom_block_identities {s : ℕ → ZMod 2} {P : ℕ} (hs : Function.Periodic s P)
    (k : ℕ) :
    prefixDyadicSum s (k * P) = prefixDyadicSum s P * (∑ j ∈ Finset.range k, 2 ^ (j * P)) ∧
      2 ^ (k * P) - 1 = (2 ^ P - 1) * (∑ j ∈ Finset.range k, 2 ^ (j * P)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, prefixDyadicSum_add, Finset.sum_range_succ]
    have hshift : prefixDyadicSum (fun n ↦ s (n + k * P)) P = prefixDyadicSum s P :=
      prefixDyadicSum_congr fun n _ ↦ hs.nat_mul k n
    rw [hshift, ih.1]
    refine ⟨by ring, ?_⟩
    rw [Nat.mul_add, ← ih.2]
    have h1 : 1 ≤ 2 ^ (k * P) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 1 ≤ 2 ^ P := Nat.one_le_pow _ 2 (by omega)
    have hmul : (2 ^ P - 1) * 2 ^ (k * P) = 2 ^ (k * P + P) - 2 ^ (k * P) := by
      rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.add_comm P (k * P)]
    have hle : 2 ^ (k * P) ≤ 2 ^ (k * P + P) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Geometric-block identity for dyadic prefix sums of a `P`-periodic sequence across `k`
periods. -/
theorem prefixDyadicSum_mul_period {s : ℕ → ZMod 2} {P : ℕ} (hs : Function.Periodic s P)
    (k : ℕ) :
    prefixDyadicSum s (k * P) * (2 ^ P - 1) = prefixDyadicSum s P * (2 ^ (k * P) - 1) := by
  obtain ⟨h1, h2⟩ := geom_block_identities hs k
  rw [h1, h2]; ring

private lemma period_ratio_identities {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T) = connectionInt s ∧
      prefixDyadicSum s T / Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T) = connectionNum s := by
  set P := minimalPeriodOf s
  have hP_per : Function.Periodic s P := periodic_minimalPeriodOf hT hs
  obtain ⟨k, hk⟩ := minimalPeriodOf_dvd hs
  have hk_comm : T = k * P := by rw [hk, Nat.mul_comm]
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_z : k = 0 := by omega
    rw [hk_z, Nat.mul_zero] at hk
    omega
  obtain ⟨hsum, hpow⟩ := geom_block_identities hP_per k
  have hG_pos : 0 < ∑ j ∈ Finset.range k, 2 ^ (j * P) := by
    rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.zero_mul, pow_zero]; omega
  rw [connectionInt_def, connectionNum_def, hk_comm, hsum, hpow, Nat.gcd_mul_right,
    Nat.mul_div_mul_right _ _ hG_pos, Nat.mul_div_mul_right _ _ hG_pos]
  exact ⟨rfl, rfl⟩

/-- Period-independence of `connectionInt`: for any positive period `T` (`1 ≤ T`) of `s`,
`connectionInt s` equals `(2 ^ T - 1) / gcd(2 ^ T - 1, prefixDyadicSum s T)`. -/
theorem connectionInt_eq_of_periodic {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    connectionInt s = (2 ^ T - 1) / Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T) :=
  (period_ratio_identities hT hs).1.symm

/-- Period-independence of `connectionNum`: for any positive period `T` (`1 ≤ T`) of `s`,
`connectionNum s` equals `prefixDyadicSum s T / gcd(2 ^ T - 1, prefixDyadicSum s T)`. -/
theorem connectionNum_eq_of_periodic {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    connectionNum s = prefixDyadicSum s T / Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T) :=
  (period_ratio_identities hT hs).2.symm

private lemma two_pow_sub_one_pos {T : ℕ} (hT : 1 ≤ T) : 0 < 2 ^ T - 1 := by
  have h2 : 2 ^ 1 ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) hT
  omega

private lemma odd_two_pow_sub_one {T : ℕ} (hT : 1 ≤ T) : Odd (2 ^ T - 1) := by
  refine ⟨2 ^ (T - 1) - 1, ?_⟩
  have hpow : 2 ^ T = 2 * 2 ^ (T - 1) := by
    conv_lhs => rw [show T = 1 + (T - 1) by omega, Nat.pow_add, pow_one]
  have h1 : 1 ≤ 2 ^ (T - 1) := Nat.one_le_pow _ 2 (by omega)
  omega

/-- Cross-multiplication identity
`connectionInt s * prefixDyadicSum s T = connectionNum s * (2 ^ T - 1)` for any positive period `T`
(`1 ≤ T`) of `s`. -/
theorem connectionInt_mul_prefixDyadicSum {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    connectionInt s * prefixDyadicSum s T = connectionNum s * (2 ^ T - 1) := by
  set d := Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (two_pow_sub_one_pos hT)
  have hq : connectionInt s * d = 2 ^ T - 1 := by
    rw [connectionInt_eq_of_periodic hT hs]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hA : connectionNum s * d = prefixDyadicSum s T := by
    rw [connectionNum_eq_of_periodic hT hs]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  apply Nat.eq_of_mul_eq_mul_right hd_pos
  calc
    connectionInt s * prefixDyadicSum s T * d
      = connectionInt s * (connectionNum s * d) * d := by rw [hA]
    _ = connectionNum s * (connectionInt s * d) * d := by ring
    _ = connectionNum s * (2 ^ T - 1) * d := by rw [hq]

theorem connectionInt_dvd_two_pow_sub_one {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    connectionInt s ∣ 2 ^ T - 1 :=
  ⟨Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T), by
    rw [connectionInt_eq_of_periodic hT hs, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]⟩

theorem one_le_connectionInt {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    1 ≤ connectionInt s := by
  have hpos := two_pow_sub_one_pos hT
  rw [connectionInt_eq_of_periodic hT hs]
  exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hpos)

theorem odd_connectionInt {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    Odd (connectionInt s) :=
  Odd.of_dvd_nat (odd_two_pow_sub_one hT) (connectionInt_dvd_two_pow_sub_one hT hs)

theorem connectionInt_le_two_pow_sub_one {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    connectionInt s ≤ 2 ^ T - 1 := by
  rw [connectionInt_eq_of_periodic hT hs]; exact Nat.div_le_self _ _

theorem connectionNum_le_connectionInt {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    connectionNum s ≤ connectionInt s := by
  rw [connectionNum_eq_of_periodic hT hs, connectionInt_eq_of_periodic hT hs]
  have hlt := prefixDyadicSum_lt_two_pow s T
  exact Nat.div_le_div_right (by omega)

theorem coprime_connectionNum_connectionInt {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    Nat.Coprime (connectionNum s) (connectionInt s) := by
  rw [connectionNum_eq_of_periodic hT hs, connectionInt_eq_of_periodic hT hs]
  exact (Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left _ (two_pow_sub_one_pos hT))).symm

private lemma shift_prefixDyadicSum_eq {s : ℕ → ZMod 2} {T : ℕ}
    (hs : Function.Periodic s T) (τ : ℕ) :
    2 ^ τ * prefixDyadicSum (fun n ↦ s (n + τ)) T =
      prefixDyadicSum s T + (2 ^ T - 1) * prefixDyadicSum s τ := by
  have h1 := prefixDyadicSum_add s τ T
  have h2 := prefixDyadicSum_add s T τ
  have hper : prefixDyadicSum (fun n ↦ s (n + T)) τ = prefixDyadicSum s τ :=
    prefixDyadicSum_congr fun n _ ↦ hs n
  rw [Nat.add_comm T τ, h1, hper] at h2
  have hpow : 1 ≤ 2 ^ T := Nat.one_le_pow _ 2 (by omega)
  have hsub : (2 ^ T - 1) * prefixDyadicSum s τ + prefixDyadicSum s τ =
      2 ^ T * prefixDyadicSum s τ := by
    rw [Nat.sub_mul, one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpow)
  omega

private lemma gcd_shift_eq {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    Nat.gcd (2 ^ T - 1) (prefixDyadicSum (fun n ↦ s (n + τ)) T) =
      Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T) := by
  have hid := shift_prefixDyadicSum_eq hs τ
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hd'_dvd : Nat.gcd (2 ^ T - 1) (prefixDyadicSum (fun n ↦ s (n + τ)) T) ∣
        2 ^ τ * prefixDyadicSum (fun n ↦ s (n + τ)) T :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) (2 ^ τ)
    rw [hid] at hd'_dvd
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr hd'_dvd
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hd_dvd : Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T) ∣
        2 ^ τ * prefixDyadicSum (fun n ↦ s (n + τ)) T := by
      rw [hid]
      exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    have hodd : Odd (Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T)) :=
      Odd.of_dvd_nat (odd_two_pow_sub_one hT) (Nat.gcd_dvd_left _ _)
    have hcop : Nat.Coprime (Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T)) (2 ^ τ) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm.pow_right τ
    exact hcop.dvd_of_dvd_mul_left hd_dvd

/-- Shifting a `T`-periodic sequence (`1 ≤ T`) preserves `connectionInt`. -/
theorem connectionInt_shift {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    connectionInt (fun n ↦ s (n + τ)) = connectionInt s := by
  rw [connectionInt_eq_of_periodic hT (periodic_shift hs τ),
    connectionInt_eq_of_periodic hT hs, gcd_shift_eq hT hs τ]

/-- Shifting a `T`-periodic sequence (`1 ≤ T`) preserves `twoAdicComplexity`. -/
theorem twoAdicComplexity_shift {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    twoAdicComplexity (fun n ↦ s (n + τ)) = twoAdicComplexity s := by
  rw [twoAdicComplexity_def, twoAdicComplexity_def, connectionInt_shift hT hs τ]

/-- Exact numerator shift relation `2^τ * A^(τ) = A + q * prefixDyadicSum s τ` for any positive
period `T` (`1 ≤ T`) of `s`. -/
theorem two_pow_mul_connectionNum_shift {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    2 ^ τ * connectionNum (fun n ↦ s (n + τ)) =
      connectionNum s + connectionInt s * prefixDyadicSum s τ := by
  set d := Nat.gcd (2 ^ T - 1) (prefixDyadicSum s T)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (two_pow_sub_one_pos hT)
  have hA : connectionNum s * d = prefixDyadicSum s T := by
    rw [connectionNum_eq_of_periodic hT hs]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hA' : connectionNum (fun n ↦ s (n + τ)) * d = prefixDyadicSum (fun n ↦ s (n + τ)) T := by
    rw [connectionNum_eq_of_periodic hT (periodic_shift hs τ), gcd_shift_eq hT hs τ]
    exact Nat.div_mul_cancel (gcd_shift_eq hT hs τ ▸ Nat.gcd_dvd_right _ _)
  have hq : connectionInt s * d = 2 ^ T - 1 := by
    rw [connectionInt_eq_of_periodic hT hs]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  apply Nat.eq_of_mul_eq_mul_right hd_pos
  calc
    2 ^ τ * connectionNum (fun n ↦ s (n + τ)) * d
      = 2 ^ τ * (connectionNum (fun n ↦ s (n + τ)) * d) := by ring
    _ = 2 ^ τ * prefixDyadicSum (fun n ↦ s (n + τ)) T := by rw [hA']
    _ = prefixDyadicSum s T + (2 ^ T - 1) * prefixDyadicSum s τ := shift_prefixDyadicSum_eq hs τ
    _ = connectionNum s * d + (connectionInt s * d) * prefixDyadicSum s τ := by rw [hA, hq]
    _ = (connectionNum s + connectionInt s * prefixDyadicSum s τ) * d := by ring

/-- Congruence `(2 ^ τ * connectionNum (fun n ↦ s (n + τ))) % connectionInt s =
connectionNum s % connectionInt s` for any `T`-periodic sequence `s` (`1 ≤ T`). -/
theorem mul_connectionNum_shift_mod {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    (2 ^ τ * connectionNum (fun n ↦ s (n + τ))) % connectionInt s =
      connectionNum s % connectionInt s := by
  rw [two_pow_mul_connectionNum_shift hT hs τ, Nat.add_mul_mod_self_left]

/-- For every `N : ℕ` and any `T`-periodic sequence `s` (`1 ≤ T`),
`connectionInt s * prefixDyadicSum s N ≡ -connectionNum s (mod 2^N)`. -/
theorem connectionInt_mul_prefixDyadicSum_modEq {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (N : ℕ) :
    (connectionInt s : ℤ) * (prefixDyadicSum s N : ℤ) ≡
      -(connectionNum s : ℤ) [ZMOD (2 : ℤ) ^ N] := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (N + 1) * T = M := ⟨(N + 1) * T, rfl⟩
  have hM1 : 1 ≤ M := by rw [← hM]; exact Nat.mul_pos (by omega) hT
  have hNM : N ≤ M := by
    have : N + 1 ≤ (N + 1) * T := Nat.le_mul_of_pos_right _ hT
    omega
  have hperM : Function.Periodic s M := hM ▸ hs.nat_mul (N + 1)
  have hmul := connectionInt_mul_prefixDyadicSum hM1 hperM
  have hsplit : prefixDyadicSum s M =
      prefixDyadicSum s N + 2 ^ N * prefixDyadicSum (fun n ↦ s (n + N)) (M - N) := by
    conv_lhs => rw [show M = N + (M - N) by omega]
    exact prefixDyadicSum_add s N (M - N)
  have hpowM : 2 ^ M = 2 ^ N * 2 ^ (M - N) := by
    conv_lhs => rw [show M = N + (M - N) by omega, Nat.pow_add]
  have h1 : 1 ≤ 2 ^ M := Nat.one_le_pow _ 2 (by omega)
  have hcast : (connectionInt s : ℤ) * (prefixDyadicSum s M : ℤ) =
      (connectionNum s : ℤ) * ((2 : ℤ) ^ M - 1) := by
    have := congr_arg (Int.ofNat : ℕ → ℤ) hmul
    simpa [Int.ofNat_sub h1] using this
  rw [Int.modEq_iff_dvd]
  refine ⟨(prefixDyadicSum (fun n ↦ s (n + N)) (M - N) : ℤ) * (connectionInt s : ℤ) -
    (connectionNum s : ℤ) * (2 : ℤ) ^ (M - N), ?_⟩
  have hcast_split : (prefixDyadicSum s M : ℤ) =
      (prefixDyadicSum s N : ℤ) +
        (2 : ℤ) ^ N * (prefixDyadicSum (fun n ↦ s (n + N)) (M - N) : ℤ) := by
    exact_mod_cast hsplit
  have hcast_pow : (2 : ℤ) ^ M = (2 : ℤ) ^ N * (2 : ℤ) ^ (M - N) := by
    exact_mod_cast hpowM
  linear_combination -hcast + (connectionInt s : ℤ) * hcast_split -
    (connectionNum s : ℤ) * hcast_pow

/-- Two binary sequences agree on their first `N` entries if and only if their length-`N` dyadic
prefix sums coincide. -/
theorem prefixDyadicSum_eq_iff {s₁ s₂ : ℕ → ZMod 2} {N : ℕ} :
    prefixDyadicSum s₁ N = prefixDyadicSum s₂ N ↔ ∀ n < N, s₁ n = s₂ n := by
  refine ⟨fun heq ↦ ?_, prefixDyadicSum_congr⟩
  induction N with
  | zero => intro _ hn; omega
  | succ N ih =>
    rw [prefixDyadicSum_succ, prefixDyadicSum_succ] at heq
    have hlt₁ := prefixDyadicSum_lt_two_pow s₁ N
    have hlt₂ := prefixDyadicSum_lt_two_pow s₂ N
    have hv₁ : (s₁ N).val < 2 := ZMod.val_lt (s₁ N)
    have hv₂ : (s₂ N).val < 2 := ZMod.val_lt (s₂ N)
    have hbit : (s₁ N).val = (s₂ N).val ∧ prefixDyadicSum s₁ N = prefixDyadicSum s₂ N := by
      rcases (show (s₁ N).val = 0 ∨ (s₁ N).val = 1 by omega) with h1 | h1 <;>
        rcases (show (s₂ N).val = 0 ∨ (s₂ N).val = 1 by omega) with h2 | h2 <;>
        rw [h1, h2] at heq ⊢ <;> omega
    intro n hn
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | rfl
    · exact ih hbit.2 n hlt
    · exact ZMod.val_injective 2 hbit.1

private lemma prefixDyadicSum_const_one (N : ℕ) :
    prefixDyadicSum (fun _ ↦ (1 : ZMod 2)) N = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prefixDyadicSum_succ, ih, ZMod.val_one]
    have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow _ 2 (by omega)
    have h2 : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
    omega

private lemma nat_eq_of_odd_mul_modEq_two_pow {q a b k : ℕ} (hq : Odd q)
    (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (hmod : (q : ℤ) * (a : ℤ) ≡ (q : ℤ) * (b : ℤ) [ZMOD (2 : ℤ) ^ k]) :
    a = b := by
  have hcop_nat : Nat.Coprime q (2 ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hq.not_two_dvd_nat).symm.pow_right k
  have hcop_int : IsCoprime (q : ℤ) ((2 : ℤ) ^ k) := by simpa using hcop_nat.isCoprime
  have hdvd_q : ((2 : ℤ) ^ k) ∣ (q : ℤ) * ((b : ℤ) - (a : ℤ)) := by
    simpa [mul_sub] using Int.modEq_iff_dvd.mp hmod
  have hdvd : ((2 : ℤ) ^ k) ∣ (b : ℤ) - (a : ℤ) :=
    hcop_int.symm.dvd_of_dvd_mul_left hdvd_q
  have ha_int : (a : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast ha
  have hb_int : (b : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hb
  have ha_nn : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
  have hb_nn : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
  have habs : |(b : ℤ) - (a : ℤ)| < (2 : ℤ) ^ k := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz : (b : ℤ) = (a : ℤ) := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd habs)
  exact_mod_cast hz.symm

/-- For any non-constant periodic binary sequence (`2 ≤ minimalPeriodOf s`), its numerator and
minimal connection integer satisfy `0 < connectionNum s < connectionInt s` and
`3 ≤ connectionInt s`. -/
theorem connectionNum_pos_and_lt_of_two_le_minimalPeriodOf {s : ℕ → ZMod 2}
    (hT₀ : 2 ≤ minimalPeriodOf s) :
    0 < connectionNum s ∧ connectionNum s < connectionInt s ∧ 3 ≤ connectionInt s := by
  set T₀ := minimalPeriodOf s
  have hper₀ : Function.Periodic s T₀ := periodic_of_one_le_minimalPeriodOf (by omega)
  have hq1 : 1 ≤ connectionInt s := one_le_connectionInt (by omega) hper₀
  have hle : connectionNum s ≤ connectionInt s := connectionNum_le_connectionInt (by omega) hper₀
  have hA_pos : 0 < connectionNum s := by
    by_contra h0
    have hA0 : connectionNum s = 0 := by omega
    have hmul := connectionInt_mul_prefixDyadicSum (by omega) hper₀
    rw [hA0, zero_mul] at hmul
    have hsum0 : prefixDyadicSum s T₀ = 0 := (mul_eq_zero.mp hmul).resolve_left (by omega)
    have hconst0 : ∀ n < T₀, s n = 0 :=
      prefixDyadicSum_eq_iff.mp (by simpa [prefixDyadicSum_def] using hsum0)
    have hper1 : Function.Periodic s 1 := fun n ↦ by
      rw [periodic_mod_eq hper₀ (n + 1), periodic_mod_eq hper₀ n,
        hconst0 ((n + 1) % T₀) (Nat.mod_lt _ (by omega)),
        hconst0 (n % T₀) (Nat.mod_lt _ (by omega))]
    have : T₀ ≤ 1 := minimalPeriodOf_le (by omega) hper1
    omega
  have hA_lt : connectionNum s < connectionInt s := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hcop := coprime_connectionNum_connectionInt (by omega) hper₀
    rw [heq, Nat.coprime_self] at hcop
    have hmul := connectionInt_mul_prefixDyadicSum (by omega) hper₀
    rw [heq, hcop, one_mul, one_mul, ← prefixDyadicSum_const_one T₀] at hmul
    have hconst1 : ∀ n < T₀, s n = 1 := prefixDyadicSum_eq_iff.mp hmul
    have hper1 : Function.Periodic s 1 := fun n ↦ by
      rw [periodic_mod_eq hper₀ (n + 1), periodic_mod_eq hper₀ n,
        hconst1 ((n + 1) % T₀) (Nat.mod_lt _ (by omega)),
        hconst1 (n % T₀) (Nat.mod_lt _ (by omega))]
    have : T₀ ≤ 1 := minimalPeriodOf_le (by omega) hper1
    omega
  have hodd : Odd (connectionInt s) := odd_connectionInt (by omega) hper₀
  have hq_ne2 : connectionInt s ≠ 2 := by
    rintro h2; rw [h2] at hodd; rcases hodd with ⟨k, hk⟩; omega
  exact ⟨hA_pos, hA_lt, by omega⟩

/-- For any non-constant periodic binary sequence (`2 ≤ minimalPeriodOf s`), the minimal period
equals the multiplicative order of `2` modulo `connectionInt s`. -/
theorem minimalPeriodOf_eq_orderOf_two {s : ℕ → ZMod 2}
    (hT₀ : 2 ≤ minimalPeriodOf s) :
    minimalPeriodOf s = orderOf (2 : ZMod (connectionInt s)) := by
  set T₀ := minimalPeriodOf s
  have hper₀ : Function.Periodic s T₀ := periodic_of_one_le_minimalPeriodOf (by omega)
  obtain ⟨hA_pos, hAq, hq3⟩ := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀
  set q := connectionInt s
  set A := connectionNum s
  set r := orderOf (2 : ZMod q)
  have hpowT₀ : (2 : ZMod q) ^ T₀ = 1 := by
    have hdvd := connectionInt_dvd_two_pow_sub_one (by omega) hper₀
    have h1 : 1 ≤ 2 ^ T₀ := Nat.one_le_pow _ 2 (by omega)
    have hz : ((2 ^ T₀ - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hr_dvd : r ∣ T₀ := orderOf_dvd_of_pow_eq_one hpowT₀
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
  refine le_antisymm ?_ (Nat.le_of_dvd (by omega) hr_dvd)
  have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 (by omega)
  have hq_dvd_r : q ∣ 2 ^ r - 1 := by
    have hpowr : (2 : ZMod q) ^ r = 1 := pow_orderOf_eq_one (2 : ZMod q)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1r, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, hpowr, sub_self]
  have hodd : Odd q := odd_connectionInt (by omega) hper₀
  have hX_eq_Y : q * prefixDyadicSum s r = A * (2 ^ r - 1) := by
    set X : ℤ := (q : ℤ) * (prefixDyadicSum s r : ℤ)
    set Y : ℤ := (A : ℤ) * ((2 : ℤ) ^ r - 1)
    have hmod2 : X ≡ Y [ZMOD (2 : ℤ) ^ r] :=
      (connectionInt_mul_prefixDyadicSum_modEq (by omega) hper₀ r).trans
        (Int.modEq_iff_dvd.mpr ⟨-(A : ℤ), by ring⟩).symm
    have hdvd_2 : ((2 : ℤ) ^ r) ∣ Y - X := Int.modEq_iff_dvd.mp hmod2
    have hdvd_q : (q : ℤ) ∣ Y - X := by
      refine dvd_sub ?_ (dvd_mul_right (q : ℤ) _)
      have hqd : (q : ℤ) ∣ (2 : ℤ) ^ r - 1 := by
        simpa [Int.ofNat_sub h1r] using Int.ofNat_dvd.mpr hq_dvd_r
      exact dvd_mul_of_dvd_right hqd (A : ℤ)
    have hcop_nat : Nat.Coprime q (2 ^ r) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm.pow_right r
    have hcop_int : IsCoprime (q : ℤ) ((2 : ℤ) ^ r) := by simpa using hcop_nat.isCoprime
    have hdvd_prod : (q : ℤ) * (2 : ℤ) ^ r ∣ Y - X := hcop_int.mul_dvd hdvd_q hdvd_2
    have h2r_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ r := by exact_mod_cast h1r
    have hX_lt : X < (q : ℤ) * (2 : ℤ) ^ r :=
      mul_lt_mul_of_pos_left (by exact_mod_cast prefixDyadicSum_lt_two_pow s r) (by positivity)
    have hAq_int : (A : ℤ) < (q : ℤ) := by exact_mod_cast hAq
    have hA_nn : (0 : ℤ) ≤ (A : ℤ) := Nat.cast_nonneg A
    have hY_lt : Y < (q : ℤ) * (2 : ℤ) ^ r := by dsimp [Y]; nlinarith
    have hX_nn : 0 ≤ X := by positivity
    have hY_nn : 0 ≤ Y := mul_nonneg hA_nn (by linarith)
    have habs : |Y - X| < (q : ℤ) * (2 : ℤ) ^ r := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hXY : X = Y := (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd_prod habs)).symm
    exact_mod_cast (by simpa [X, Y, Int.ofNat_sub h1r] using hXY :
      (q * prefixDyadicSum s r : ℤ) = (A * (2 ^ r - 1) : ℤ))
  have hper_r : Function.Periodic s r := fun n ↦ by
    obtain ⟨N, hN_def⟩ : ∃ N : ℕ, n + 1 = N := ⟨n + 1, rfl⟩
    have hcong1 := connectionInt_mul_prefixDyadicSum_modEq (by omega) hper₀ (r + N)
    have hcong2 := connectionInt_mul_prefixDyadicSum_modEq (by omega) hper₀ N
    have hX_int : (q : ℤ) * (prefixDyadicSum s r : ℤ) = (A : ℤ) * ((2 : ℤ) ^ r - 1) := by
      have := congr_arg (Int.ofNat : ℕ → ℤ) hX_eq_Y
      simpa [Int.ofNat_sub h1r] using this
    rw [Int.modEq_iff_dvd] at hcong1
    rcases hcong1 with ⟨m, hm⟩
    rw [pow_add] at hm
    have hadd_int : (prefixDyadicSum s (r + N) : ℤ) =
        (prefixDyadicSum s r : ℤ) +
          (2 : ℤ) ^ r * (prefixDyadicSum (fun k ↦ s (k + r)) N : ℤ) := by
      exact_mod_cast prefixDyadicSum_add s r N
    have hdiv_shift : ((2 : ℤ) ^ N) ∣
        -(A : ℤ) - (q : ℤ) * (prefixDyadicSum (fun k ↦ s (k + r)) N : ℤ) := by
      refine ⟨m, ?_⟩
      refine mul_left_cancel₀ (by positivity : (2 : ℤ) ^ r ≠ 0) ?_
      have hm' : -(A : ℤ) - (q : ℤ) * (prefixDyadicSum s (r + N) : ℤ) =
          (2 : ℤ) ^ r * (2 : ℤ) ^ N * m := hm
      linear_combination hm' + (q : ℤ) * hadd_int + hX_int
    have hmod_eq : (q : ℤ) * (prefixDyadicSum (fun k ↦ s (k + r)) N : ℤ) ≡
        (q : ℤ) * (prefixDyadicSum s N : ℤ) [ZMOD (2 : ℤ) ^ N] :=
      (Int.modEq_iff_dvd.mpr hdiv_shift).trans hcong2.symm
    have hsum_eq := nat_eq_of_odd_mul_modEq_two_pow hodd
      (prefixDyadicSum_lt_two_pow (fun k ↦ s (k + r)) N)
      (prefixDyadicSum_lt_two_pow s N) hmod_eq
    exact prefixDyadicSum_eq_iff.mp hsum_eq n (by omega)
  exact minimalPeriodOf_le hr_pos hper_r

/-- Rational 2-adic series identity: for any `T`-periodic binary sequence `s` (`1 ≤ T`), the
2-adic series $\sum_{n \ge 0} s_n 2^n$ converges in `ℚ_[2]` to
`-connectionNum s / connectionInt s`. -/
theorem hasSum_twoAdic_periodic {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    HasSum (fun n : ℕ ↦ ((s n).val : ℚ_[2]) * (2 : ℚ_[2]) ^ n)
      (-(connectionNum s : ℚ_[2]) / (connectionInt s : ℚ_[2])) := by
  let f : ℕ → ℚ_[2] := fun n ↦ ((s n).val : ℚ_[2]) * (2 : ℚ_[2]) ^ n
  have hnorm_le : ∀ n : ℕ, ‖f n‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp [f]
    have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [norm_mul, norm_pow, h2]
    have h1 : ‖((s n).val : ℚ_[2])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one ((s n).val : ℤ)
    have hp : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n := pow_nonneg (by norm_num) n
    simpa [one_div] using mul_le_mul_of_nonneg_right h1 hp
  have hsum_norm : Summable (fun n ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le summable_geometric_two
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm, tendsto_iff_norm_sub_tendsto_zero]
  set q := connectionInt s
  set A := connectionNum s
  have hodd : Odd q := odd_connectionInt hT hs
  have hq_pos : 1 ≤ q := one_le_connectionInt hT hs
  have hq_ne : (q : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_norm : ‖(q : ℚ_[2])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat)
  have hbound : ∀ N : ℕ,
      ‖(∑ n ∈ Finset.range N, f n) - (-(A : ℚ_[2]) / (q : ℚ_[2]))‖ ≤ (2⁻¹ : ℝ) ^ N := by
    intro N
    have hpartial : ∑ n ∈ Finset.range N, f n = (prefixDyadicSum s N : ℚ_[2]) := by
      rw [prefixDyadicSum_def]; push_cast; rfl
    rw [hpartial]
    have hrewrite : (prefixDyadicSum s N : ℚ_[2]) - (-(A : ℚ_[2]) / (q : ℚ_[2])) =
        (((q : ℤ) * (prefixDyadicSum s N : ℤ) + (A : ℤ) : ℤ) : ℚ_[2]) / (q : ℚ_[2]) := by
      push_cast; field_simp [hq_ne]; ring
    rw [hrewrite, norm_div, hq_norm, div_one]
    have hdvd : ((2 ^ N : ℤ)) ∣ (q : ℤ) * (prefixDyadicSum s N : ℤ) + (A : ℤ) := by
      have hcong := (connectionInt_mul_prefixDyadicSum_modEq hT hs N).symm
      simpa [sub_neg_eq_add, add_comm] using Int.modEq_iff_dvd.mp hcong
    have hpadic := (Padic.norm_int_le_pow_iff_dvd
      ((q : ℤ) * (prefixDyadicSum s N : ℤ) + (A : ℤ)) N).mpr hdvd
    rwa [zpow_neg, zpow_natCast, ← inv_pow] at hpadic
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

/-! ## Stabilization of the $N$th 2-Adic Complexity at $N > 2T$ -/

/-- For a `T`-periodic binary sequence `s` (`1 ≤ T`) and any `N > 2 * T`, `nthTwoAdicMin s N`
stabilizes at `connectionInt s`. -/
theorem nthTwoAdicMin_eq_connectionInt_of_gt_two_mul
    (s : ℕ → ZMod 2) {T N : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) (hN : 2 * T < N) :
    nthTwoAdicMin s N = connectionInt s := by
  set q := connectionInt s
  set f := connectionNum s
  have hodd : Odd q := odd_connectionInt hT hs
  have hodd_int : Odd (q : ℤ) := by
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by push_cast [hk]; ring⟩
  have hfq : f ≤ q := connectionNum_le_connectionInt hT hs
  have hle : nthTwoAdicMin s N ≤ q := by
    have hw := nthTwoAdicMin_le_of_witness (f := -(f : ℤ)) (q := (q : ℤ))
      hodd_int (connectionInt_mul_prefixDyadicSum_modEq hT hs N)
    simpa [Nat.max_eq_right hfq] using hw
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨ft, qt, hqt_odd, hcongt, hmax⟩ := exists_rep_nthTwoAdicMin s N
  have hq_lt : q < 2 ^ T := by
    have := connectionInt_le_two_pow_sub_one hT hs
    have := two_pow_sub_one_pos hT
    omega
  have hft_lt : ft.natAbs < 2 ^ T := by omega
  have hqt_lt : qt.natAbs < 2 ^ T := by omega
  have hcong0 := connectionInt_mul_prefixDyadicSum_modEq hT hs N
  have hcross : -(f : ℤ) * qt ≡ (q : ℤ) * ft [ZMOD (2 : ℤ) ^ N] := by
    calc
      -(f : ℤ) * qt ≡ ((q : ℤ) * (prefixDyadicSum s N : ℤ)) * qt [ZMOD (2 : ℤ) ^ N] :=
        hcong0.symm.mul_right qt
      _ = (q : ℤ) * (qt * (prefixDyadicSum s N : ℤ)) := by ring
      _ ≡ (q : ℤ) * ft [ZMOD (2 : ℤ) ^ N] := hcongt.mul_left (q : ℤ)
  have hdvd : ((2 : ℤ) ^ N) ∣ (q : ℤ) * ft + qt * (f : ℤ) := by
    simpa [sub_neg_eq_add, mul_comm qt] using Int.modEq_iff_dvd.mp hcross
  have habs_ft : |ft| < (2 : ℤ) ^ T := by rw [← Int.natCast_natAbs]; exact_mod_cast hft_lt
  have habs_qt : |qt| < (2 : ℤ) ^ T := by rw [← Int.natCast_natAbs]; exact_mod_cast hqt_lt
  have hq_int_lt : (q : ℤ) < (2 : ℤ) ^ T := by exact_mod_cast hq_lt
  have hf_int_lt : (f : ℤ) < (2 : ℤ) ^ T := by exact_mod_cast (lt_of_le_of_lt hfq hq_lt)
  have hf_nn : (0 : ℤ) ≤ (f : ℤ) := Nat.cast_nonneg f
  have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
  have hft_nn : 0 ≤ |ft| := abs_nonneg ft
  have hqt_nn : 0 ≤ |qt| := abs_nonneg qt
  have habs_sum : |(q : ℤ) * ft + qt * (f : ℤ)| < (2 : ℤ) ^ N := by
    have h1 : |(q : ℤ) * ft| < (2 : ℤ) ^ (2 * T) := by
      rw [abs_mul, abs_of_nonneg hq_nn, show 2 * T = T + T by ring, pow_add]
      nlinarith
    have h2 : |qt * (f : ℤ)| < (2 : ℤ) ^ (2 * T) := by
      rw [abs_mul, abs_of_nonneg hf_nn, show 2 * T = T + T by ring, pow_add]
      nlinarith
    have hpow : (2 : ℤ) ^ (2 * T + 1) ≤ (2 : ℤ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      |(q : ℤ) * ft + qt * (f : ℤ)| ≤ |(q : ℤ) * ft| + |qt * (f : ℤ)| := abs_add_le _ _
      _ < (2 : ℤ) ^ (2 * T) + (2 : ℤ) ^ (2 * T) := add_lt_add h1 h2
      _ = (2 : ℤ) ^ (2 * T + 1) := by ring
      _ ≤ (2 : ℤ) ^ N := hpow
  have heq_int : (q : ℤ) * ft = -(qt * (f : ℤ)) :=
    eq_neg_of_add_eq_zero_left (Int.eq_zero_of_abs_lt_dvd hdvd habs_sum)
  have heq_nat : q * ft.natAbs = f * qt.natAbs := by
    simpa [Int.natAbs_mul, Nat.mul_comm qt.natAbs f] using congr_arg Int.natAbs heq_int
  have hcop : Nat.Coprime q f := (coprime_connectionNum_connectionInt hT hs).symm
  have hq_dvd_qt : q ∣ qt.natAbs := hcop.dvd_of_dvd_mul_left ⟨ft.natAbs, heq_nat.symm⟩
  have hqt_ne0 : qt ≠ 0 := by rintro rfl; rcases hqt_odd with ⟨k, hk⟩; omega
  have hq_le_qt : q ≤ qt.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hqt_ne0) hq_dvd_qt
  omega

/-- For a `T`-periodic binary sequence `s` (`1 ≤ T`) and any `N > 2 * T`, the $N$th $2$-adic
complexity equals the periodic $2$-adic complexity. -/
theorem twoAdicComplexity_eq_nthTwoAdicComplexity_of_gt_two_mul
    (s : ℕ → ZMod 2) {T N : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) (hN : 2 * T < N) :
    twoAdicComplexity s = nthTwoAdicComplexity s N := by
  rw [twoAdicComplexity_def, nthTwoAdicComplexity_def,
    nthTwoAdicMin_eq_connectionInt_of_gt_two_mul s hT hs hN]

/-- Specialization of `twoAdicComplexity_eq_nthTwoAdicComplexity_of_gt_two_mul` to
`N = 2 * T + 1`. -/
theorem twoAdicComplexity_eq_nthTwoAdicComplexity_two_mul_add_one
    (s : ℕ → ZMod 2) {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) :
    twoAdicComplexity s = nthTwoAdicComplexity s (2 * T + 1) :=
  twoAdicComplexity_eq_nthTwoAdicComplexity_of_gt_two_mul s hT hs (by omega)

/-- Sharpness example at `N = 2 * T`: there exists a `5`-periodic binary sequence `s` (repeating
`[0, 1, 0, 0, 1]`) with `twoAdicComplexity s = log₂ 31` and
`nthTwoAdicComplexity s 10 ≤ log₂ 22 < twoAdicComplexity s`. -/
theorem exists_periodic_nthTwoAdicComplexity_two_mul_lt :
    ∃ s : ℕ → ZMod 2, Function.Periodic s 5 ∧
      twoAdicComplexity s = Real.logb 2 31 ∧
      nthTwoAdicComplexity s 10 ≤ Real.logb 2 22 ∧
      nthTwoAdicComplexity s 10 < twoAdicComplexity s := by
  let s : ℕ → ZMod 2 := fun n ↦ if n % 5 = 1 ∨ n % 5 = 4 then 1 else 0
  have hs : Function.Periodic s 5 := fun n ↦ by dsimp [s]; rw [Nat.add_mod_right]
  have hsum5 : prefixDyadicSum s 5 = 18 := by rw [prefixDyadicSum_def]; decide
  have hq31 : connectionInt s = 31 := by
    rw [connectionInt_eq_of_periodic (by omega) hs, hsum5]; decide
  have hphi : twoAdicComplexity s = Real.logb 2 31 := by
    rw [twoAdicComplexity_def, hq31]; norm_num
  have hsum10 : prefixDyadicSum s 10 = 594 := by rw [prefixDyadicSum_def]; decide
  have hmin10 : nthTwoAdicMin s 10 ≤ 22 := by
    simpa using nthTwoAdicMin_le_of_witness (s := s) (N := 10) (f := 22) (q := 19)
      ⟨9, by omega⟩ (by rw [hsum10]; decide)
  have hmin_pos : (0 : ℝ) < (nthTwoAdicMin s 10 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_nthTwoAdicMin s 10)
  have hle22 : nthTwoAdicComplexity s 10 ≤ Real.logb 2 22 := by
    rw [nthTwoAdicComplexity_def]
    exact Real.logb_le_logb_of_le (by norm_num) hmin_pos (by exact_mod_cast hmin10)
  have hlt31 : Real.logb 2 22 < Real.logb 2 31 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact ⟨s, hs, hphi, hle22, hle22.trans_lt (hphi ▸ hlt31)⟩

/-! ## Periodic Upper Bound and Coset-Orbit Characterization -/

private lemma window_eq_iff_connectionNum_mod_eq {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (i j k : ℕ) :
    (∀ r < k, s (i + r) = s (j + r)) ↔
      connectionNum (fun n ↦ s (n + i)) % 2 ^ k =
        connectionNum (fun n ↦ s (n + j)) % 2 ^ k := by
  set si : ℕ → ZMod 2 := fun n ↦ s (n + i)
  set sj : ℕ → ZMod 2 := fun n ↦ s (n + j)
  set q := connectionInt s
  set hi := connectionNum si
  set hj := connectionNum sj
  have hcongi : (q : ℤ) * (prefixDyadicSum si k : ℤ) ≡ -(hi : ℤ) [ZMOD (2 : ℤ) ^ k] := by
    simpa [connectionInt_shift hT hs i] using
      connectionInt_mul_prefixDyadicSum_modEq hT (periodic_shift hs i) k
  have hcongj : (q : ℤ) * (prefixDyadicSum sj k : ℤ) ≡ -(hj : ℤ) [ZMOD (2 : ℤ) ^ k] := by
    simpa [connectionInt_shift hT hs j] using
      connectionInt_mul_prefixDyadicSum_modEq hT (periodic_shift hs j) k
  have hwin_iff : (∀ r < k, s (i + r) = s (j + r)) ↔
      prefixDyadicSum si k = prefixDyadicSum sj k := by
    rw [prefixDyadicSum_eq_iff]
    exact ⟨fun h r hr ↦ by simpa [si, sj, Nat.add_comm] using h r hr,
      fun h r hr ↦ by simpa [si, sj, Nat.add_comm] using h r hr⟩
  rw [hwin_iff]
  constructor
  · intro hsum
    rw [hsum] at hcongi
    have hmod_int : (hi : ℤ) ≡ (hj : ℤ) [ZMOD (2 : ℤ) ^ k] := by
      simpa using (hcongi.symm.trans hcongj).neg
    exact Int.natCast_modEq_iff.mp (by simpa using hmod_int)
  · intro hmod_nat
    have hmod_int : -(hi : ℤ) ≡ -(hj : ℤ) [ZMOD (2 : ℤ) ^ k] := by
      simpa using (Int.natCast_modEq_iff.mpr hmod_nat).neg
    exact nat_eq_of_odd_mul_modEq_two_pow (odd_connectionInt hT hs)
      (prefixDyadicSum_lt_two_pow si k) (prefixDyadicSum_lt_two_pow sj k)
      (hcongi.trans (hmod_int.trans hcongj.symm))

private lemma connectionNum_shift_lt_connectionInt {s : ℕ → ZMod 2}
    (hT₀ : 2 ≤ minimalPeriodOf s) (τ : ℕ) :
    connectionNum (fun n ↦ s (n + τ)) < connectionInt s := by
  have hper₀ : Function.Periodic s (minimalPeriodOf s) :=
    periodic_of_one_le_minimalPeriodOf (by omega)
  have hT₀τ : 2 ≤ minimalPeriodOf (fun n ↦ s (n + τ)) := by
    rwa [minimalPeriodOf_shift (by omega) hper₀ τ]
  have hlt := (connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀τ).2.1
  rwa [connectionInt_shift (by omega) hper₀ τ] at hlt

private lemma shift_connectionNum_injOn {s : ℕ → ZMod 2} (hT₀ : 2 ≤ minimalPeriodOf s)
    {i j : ℕ} (hi : i < minimalPeriodOf s) (hj : j < minimalPeriodOf s)
    (heq : connectionNum (fun n ↦ s (n + i)) = connectionNum (fun n ↦ s (n + j))) :
    i = j := by
  set T₀ := minimalPeriodOf s
  have hper₀ : Function.Periodic s T₀ := periodic_of_one_le_minimalPeriodOf (by omega)
  set q := connectionInt s
  set h := connectionNum (fun n ↦ s (n + i))
  have h1 := mul_connectionNum_shift_mod (by omega) hper₀ i
  have h2 := mul_connectionNum_shift_mod (by omega) hper₀ j
  rw [← heq] at h2
  have hmod : 2 ^ i * h ≡ 2 ^ j * h [MOD q] := h1.trans h2.symm
  have hcop : Nat.Coprime h q := by
    have hc := coprime_connectionNum_connectionInt (by omega) (periodic_shift hper₀ i)
    rwa [connectionInt_shift (by omega) hper₀ i] at hc
  have hpow_mod : 2 ^ i ≡ 2 ^ j [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
  have hpow_zmod : (2 : ZMod q) ^ i = (2 : ZMod q) ^ j := by
    simpa using (ZMod.natCast_eq_natCast_iff (2 ^ i) (2 ^ j) q).mpr hpow_mod
  have hord : T₀ = orderOf (2 : ZMod q) := minimalPeriodOf_eq_orderOf_two hT₀
  have hfin : IsOfFinOrder (2 : ZMod q) := orderOf_pos_iff.mp (by omega)
  have hij_mod : i ≡ j [MOD T₀] := by
    rw [hord]; exact hfin.pow_eq_pow_iff_modEq.mp hpow_zmod
  have hij_eq : i % T₀ = j % T₀ := hij_mod
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij_eq

/-- For any `T`-periodic binary sequence `s` (`1 ≤ T`), the maximum-order complexity satisfies
`maxOrderComplexity s ≤ ⌈twoAdicComplexity s⌉`. -/
theorem maxOrderComplexity_le_ceil_twoAdicComplexity
    (s : ℕ → ZMod 2) {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) :
    (maxOrderComplexity s : ℤ) ≤ ⌈twoAdicComplexity s⌉ := by
  set T₀ := minimalPeriodOf s
  have hT₀_pos : 0 < T₀ := minimalPeriodOf_pos hT hs
  have hper₀ : Function.Periodic s T₀ := periodic_minimalPeriodOf hT hs
  rcases eq_or_ne T₀ 1 with h1 | hne1
  · have hconst : ∀ n : ℕ, s n = s 0 := fun n ↦ by
      have hp : Function.Periodic s 1 := h1 ▸ hper₀
      rw [periodic_mod_eq hp n, Nat.mod_one]
    rw [maxOrderComplexity_of_const hconst, Nat.cast_zero, twoAdicComplexity_def]
    exact Int.ceil_nonneg (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast one_le_connectionInt hT hs))
  · have hT₀_ge2 : 2 ≤ T₀ := by omega
    obtain ⟨_, _, hq3⟩ := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀_ge2
    set q := connectionInt s
    have hceil_nn : 0 ≤ ⌈twoAdicComplexity s⌉ := Int.ceil_nonneg (by
      rw [twoAdicComplexity_def]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ q)))
    set m := (⌈twoAdicComplexity s⌉).toNat
    have hm_cast : (m : ℤ) = ⌈twoAdicComplexity s⌉ := Int.toNat_of_nonneg hceil_nn
    rw [← hm_cast]
    suffices hle : maxOrderComplexity s ≤ m from by exact_mod_cast hle
    have hq_le_pow : q ≤ 2 ^ m := by
      have hle_real : Real.logb 2 (q : ℝ) ≤ (m : ℝ) := by
        rw [← twoAdicComplexity_def]
        exact (Int.le_ceil (twoAdicComplexity s)).trans (by exact_mod_cast hm_cast.symm.le)
      have hrpow := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hle_real
      rw [Real.rpow_natCast] at hrpow
      exact_mod_cast hrpow
    refine (isLeast_distinct_windows_maxOrderComplexity hT hs).2 ?_
    intro i hi j hj hwin
    have hmod := (window_eq_iff_connectionNum_mod_eq hT hs i j m).mp hwin
    have hhi_lt := lt_of_lt_of_le (connectionNum_shift_lt_connectionInt hT₀_ge2 i) hq_le_pow
    have hhj_lt := lt_of_lt_of_le (connectionNum_shift_lt_connectionInt hT₀_ge2 j) hq_le_pow
    rw [Nat.mod_eq_of_lt hhi_lt, Nat.mod_eq_of_lt hhj_lt] at hmod
    exact shift_connectionNum_injOn hT₀_ge2 hi hj hmod

private lemma periodic_periodRev {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T) :
    Function.Periodic (periodRev s T) T := fun n ↦ by
  have hT0 : T ≠ 0 := by omega
  simp [periodRev_apply, hT0, Nat.add_mod_right]

private lemma periodRev_periodRev {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    periodRev (periodRev s T) T = s := by
  ext n
  have hT0 : T ≠ 0 := by omega
  have hlt : n % T < T := Nat.mod_lt n hT
  have hsub_lt : T - 1 - n % T < T := by omega
  simp only [periodRev_apply, hT0, ↓reduceIte]
  rw [Nat.mod_eq_of_lt hsub_lt, show T - 1 - (T - 1 - n % T) = n % T by omega,
    ← periodic_mod_eq hs n]

private lemma periodRev_eq_sub_of_lt {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) {m n : ℕ} (hn : n < m * T) :
    periodRev s T n = s (m * T - 1 - n) := by
  have hT0 : T ≠ 0 := by omega
  simp only [periodRev_apply, hT0, ↓reduceIte]
  have hdiv : n / T < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmod : n % T < T := Nat.mod_lt n hT
  have hdm : T * (n / T) + n % T = n := Nat.div_add_mod n T
  have hmul_split : (m - 1 - n / T) * T + T * (n / T) + T = m * T := by
    calc
      (m - 1 - n / T) * T + T * (n / T) + T
        = ((m - 1 - n / T) + (n / T) + 1) * T := by ring
      _ = m * T := by rw [show (m - 1 - n / T) + (n / T) + 1 = m by omega]
  rw [show m * T - 1 - n = (T - 1 - n % T) + (m - 1 - n / T) * T by omega]
  exact (hs.nat_mul (m - 1 - n / T) (T - 1 - n % T)).symm

private lemma minimalPeriodOf_periodRev_le {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    minimalPeriodOf (periodRev s T) ≤ minimalPeriodOf s := by
  set P := minimalPeriodOf s
  have hP_per : Function.Periodic s P := periodic_minimalPeriodOf hT hs
  refine minimalPeriodOf_le (minimalPeriodOf_pos hT hs) fun n ↦ ?_
  set m := n + P + 1
  have hm_ge : m ≤ m * T := Nat.le_mul_of_pos_right m hT
  rw [periodRev_eq_sub_of_lt hT hs (m := m) (by omega),
    periodRev_eq_sub_of_lt hT hs (m := m) (by omega),
    show m * T - 1 - n = (m * T - 1 - (n + P)) + P by omega, hP_per _]

private lemma maxOrderComplexity_periodRev_le {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    maxOrderComplexity (periodRev s T) ≤ maxOrderComplexity s := by
  have hr_per : Function.Periodic (periodRev s T) T := periodic_periodRev hT
  have hT₀_eq : minimalPeriodOf (periodRev s T) = minimalPeriodOf s := by
    refine le_antisymm (minimalPeriodOf_periodRev_le hT hs) ?_
    have h2 := minimalPeriodOf_periodRev_le hT hr_per
    rwa [periodRev_periodRev hT hs] at h2
  set T₀ := minimalPeriodOf s
  have hT₀_pos : 0 < T₀ := minimalPeriodOf_pos hT hs
  have hper₀ : Function.Periodic s T₀ := periodic_minimalPeriodOf hT hs
  set k := maxOrderComplexity s
  refine (isLeast_distinct_windows_maxOrderComplexity hT hr_per).2 ?_
  rw [hT₀_eq]
  intro i hi j hj hwin
  set m := T₀ + k + 1
  have hm_ge : m ≤ m * T := Nat.le_mul_of_pos_right m hT
  set a := m * T - k - i
  set b := m * T - k - j
  have hper_add : ∀ x y : ℕ, s (x + y) = s (x % T₀ + y) := fun x y ↦ by
    rw [periodic_mod_eq hper₀ (x + y), periodic_mod_eq hper₀ (x % T₀ + y), Nat.mod_add_mod]
  have hab_win : ∀ t' < k, s (a % T₀ + t') = s (b % T₀ + t') := fun t' ht' ↦ by
    rw [← hper_add a t', ← hper_add b t']
    have h1 := periodRev_eq_sub_of_lt hT hs (m := m) (n := i + (k - 1 - t')) (by omega)
    have h2 := periodRev_eq_sub_of_lt hT hs (m := m) (n := j + (k - 1 - t')) (by omega)
    rw [show m * T - 1 - (i + (k - 1 - t')) = a + t' by omega] at h1
    rw [show m * T - 1 - (j + (k - 1 - t')) = b + t' by omega] at h2
    rw [← h1, ← h2]
    exact hwin (k - 1 - t') (by omega)
  have hab_mod : a % T₀ = b % T₀ :=
    (isLeast_distinct_windows_maxOrderComplexity hT hs).1
      (a % T₀) (Nat.mod_lt a hT₀_pos) (b % T₀) (Nat.mod_lt b hT₀_pos) hab_win
  have hmod_sum : (a % T₀ + i) % T₀ = (b % T₀ + j) % T₀ := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show a + i = b + j by omega]
  rw [hab_mod] at hmod_sum
  have hi_mod : i % T₀ = j % T₀ := Nat.ModEq.add_left_cancel' (b % T₀) hmod_sum
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hi_mod

/-- Reversing each period of a `T`-periodic binary sequence (`1 ≤ T`) preserves
`maxOrderComplexity`. -/
theorem maxOrderComplexity_periodRev
    (s : ℕ → ZMod 2) {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) :
    maxOrderComplexity (periodRev s T) = maxOrderComplexity s := by
  refine le_antisymm (maxOrderComplexity_periodRev_le hT hs) ?_
  have h2 := maxOrderComplexity_periodRev_le hT (periodic_periodRev (s := s) hT)
  rwa [periodRev_periodRev hT hs] at h2

/-- Symmetric $2$-adic complexity upper bound: for any `T`-periodic binary sequence `s` (`1 ≤ T`),
`maxOrderComplexity s ≤ min ⌈twoAdicComplexity s⌉ ⌈twoAdicComplexity (periodRev s T)⌉`. -/
theorem maxOrderComplexity_le_min_ceil_twoAdicComplexity_periodRev
    (s : ℕ → ZMod 2) {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) :
    (maxOrderComplexity s : ℤ) ≤
      min ⌈twoAdicComplexity s⌉ ⌈twoAdicComplexity (periodRev s T)⌉ := by
  refine le_min (maxOrderComplexity_le_ceil_twoAdicComplexity s hT hs) ?_
  rw [← maxOrderComplexity_periodRev s hT hs]
  exact maxOrderComplexity_le_ceil_twoAdicComplexity (periodRev s T) hT (periodic_periodRev hT)

/-- Modular characterization of membership in `orbitResidues A q T` (`0 < q`). -/
theorem mem_orbitResidues_iff_modEq {A q T u : ℕ} (hq : 0 < q) :
    u ∈ orbitResidues A q T ↔ u < q ∧ ∃ n < T, u ≡ A * 2 ^ n [MOD q] := by
  rw [mem_orbitResidues_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨Nat.mod_lt _ hq, n, hn, Nat.mod_mod _ _⟩
  · rintro ⟨hu, n, hn, hmod⟩
    exact ⟨n, hn, by rw [← hmod, Nat.mod_eq_of_lt hu]⟩

private lemma two_pow_period_modEq_one {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) :
    2 ^ T ≡ 1 [MOD connectionInt s] := by
  have hdvd := connectionInt_dvd_two_pow_sub_one hT hs
  have h1 : 1 ≤ 2 ^ T := Nat.one_le_pow _ 2 (by omega)
  have hz : ((2 ^ T - 1 : ℕ) : ZMod (connectionInt s)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_sub h1, Nat.cast_one, sub_eq_zero] at hz
  exact (ZMod.natCast_eq_natCast_iff (2 ^ T) 1 (connectionInt s)).mp (by simpa using hz)

/-- For a non-constant `T`-periodic binary sequence (`2 ≤ minimalPeriodOf s`), the coset residue
set `orbitResidues (connectionNum s) (connectionInt s) T` equals its evaluation at
`minimalPeriodOf s`. -/
theorem orbitResidues_connection_eq_of_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (hT₀ : 2 ≤ minimalPeriodOf s) (hs : Function.Periodic s T) (hT : 1 ≤ T) :
    orbitResidues (connectionNum s) (connectionInt s) T =
      orbitResidues (connectionNum s) (connectionInt s) (minimalPeriodOf s) := by
  set T₀ := minimalPeriodOf s
  have hT₀_le : T₀ ≤ T := minimalPeriodOf_le hT hs
  have hpowT₀ :=
    two_pow_period_modEq_one (T := T₀) (by omega) (periodic_of_one_le_minimalPeriodOf (by omega))
  ext u
  simp only [mem_orbitResidues_iff]
  constructor
  · rintro ⟨n, _, rfl⟩
    refine ⟨n % T₀, Nat.mod_lt n (by omega), ?_⟩
    conv_rhs => rw [← Nat.div_add_mod n T₀, Nat.pow_add, Nat.pow_mul]
    have hp : (2 ^ T₀) ^ (n / T₀) ≡ 1 ^ (n / T₀) [MOD connectionInt s] := hpowT₀.pow (n / T₀)
    rw [one_pow] at hp
    exact (by simpa [Nat.mul_assoc] using
      (hp.mul_right (2 ^ (n % T₀))).symm.mul_left (connectionNum s) :
      connectionNum s * 2 ^ (n % T₀) ≡ connectionNum s * ((2 ^ T₀) ^ (n / T₀) * 2 ^ (n % T₀))
        [MOD connectionInt s])
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, lt_of_lt_of_le hn hT₀_le, rfl⟩

private lemma orbitResidues_eq_image_shift_connectionNum {s : ℕ → ZMod 2}
    (hT₀ : 2 ≤ minimalPeriodOf s) :
    orbitResidues (connectionNum s) (connectionInt s) (minimalPeriodOf s) =
      (Finset.range (minimalPeriodOf s)).image (fun τ ↦ connectionNum (fun n ↦ s (n + τ))) := by
  set T₀ := minimalPeriodOf s
  set A := connectionNum s
  set q := connectionInt s
  have hper₀ : Function.Periodic s T₀ := periodic_of_one_le_minimalPeriodOf (by omega)
  have hpowT₀ : 2 ^ T₀ ≡ 1 [MOD q] := two_pow_period_modEq_one (by omega) hper₀
  have hrel : ∀ n τ : ℕ, (n + τ = 0 ∨ n + τ = T₀) →
      (A * 2 ^ n) % q = connectionNum (fun k ↦ s (k + τ)) := by
    intro n τ hsum
    set hτ := connectionNum (fun k ↦ s (k + τ))
    have hhτ_lt : hτ < q := connectionNum_shift_lt_connectionInt hT₀ τ
    have hshift : 2 ^ τ * hτ ≡ A [MOD q] := mul_connectionNum_shift_mod (by omega) hper₀ τ
    have hpow1 : 2 ^ (n + τ) ≡ 1 [MOD q] := by
      rcases hsum with h0 | hT
      · rw [h0, pow_zero]
      · rw [hT]; exact hpowT₀
    have hhτ_mod : hτ ≡ A * 2 ^ n [MOD q] := by
      calc
        hτ = 1 * hτ := (one_mul hτ).symm
        _ ≡ 2 ^ (n + τ) * hτ [MOD q] := hpow1.symm.mul_right hτ
        _ = 2 ^ n * (2 ^ τ * hτ) := by rw [Nat.pow_add]; ring
        _ ≡ 2 ^ n * A [MOD q] := hshift.mul_left (2 ^ n)
        _ = A * 2 ^ n := by ring
    rw [← hhτ_mod, Nat.mod_eq_of_lt hhτ_lt]
  ext u
  rw [mem_orbitResidues_iff, Finset.mem_image]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨(T₀ - n) % T₀, Nat.mod_lt _ (by omega), (hrel n ((T₀ - n) % T₀) ?_).symm⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · left; simp
    · right; rw [Nat.mod_eq_of_lt (by omega : T₀ - n < T₀)]; omega
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨(T₀ - τ) % T₀, Nat.mod_lt _ (by omega), hrel ((T₀ - τ) % T₀) τ ?_⟩
    rcases eq_or_ne τ 0 with rfl | hτ0
    · left; simp
    · right; rw [Nat.mod_eq_of_lt (by omega : T₀ - τ < T₀)]; omega

/-- Necessary and sufficient coset-residue characterization of `maxOrderComplexity` specialized to
`A = connectionNum s` and `q = connectionInt s` for any non-constant periodic binary sequence
(`2 ≤ minimalPeriodOf s`). -/
theorem maxOrderComplexity_eq_iff_least_orbitResidues_connection
    (s : ℕ → ZMod 2) (hT₀ : 2 ≤ minimalPeriodOf s) (N : ℕ) :
    maxOrderComplexity s = N ↔
      IsLeast {k : ℕ |
        ∀ u ∈ orbitResidues (connectionNum s) (connectionInt s) (minimalPeriodOf s),
        ∀ v ∈ orbitResidues (connectionNum s) (connectionInt s) (minimalPeriodOf s),
          u ≠ v → u % 2 ^ k ≠ v % 2 ^ k} N := by
  set T₀ := minimalPeriodOf s
  have hper₀ : Function.Periodic s T₀ := periodic_of_one_le_minimalPeriodOf (by omega)
  have hset_eq :
      {k : ℕ |
        ∀ u ∈ orbitResidues (connectionNum s) (connectionInt s) T₀,
        ∀ v ∈ orbitResidues (connectionNum s) (connectionInt s) T₀,
          u ≠ v → u % 2 ^ k ≠ v % 2 ^ k} =
      {k : ℕ | ∀ i < T₀, ∀ j < T₀, (∀ r < k, s (i + r) = s (j + r)) → i = j} := by
    rw [orbitResidues_eq_image_shift_connectionNum hT₀]
    ext k
    simp only [Set.mem_ofPred_eq, Finset.forall_mem_image, Finset.mem_range]
    constructor
    · intro horb i hi j hj hwin
      by_contra hij
      have hmod := (window_eq_iff_connectionNum_mod_eq (by omega) hper₀ i j k).mp hwin
      have hne_num : connectionNum (fun n ↦ s (n + i)) ≠ connectionNum (fun n ↦ s (n + j)) :=
        fun heq ↦ hij (shift_connectionNum_injOn hT₀ hi hj heq)
      exact horb hi hj hne_num hmod
    · intro hwin i hi j hj hne_num hmod
      have hw := (window_eq_iff_connectionNum_mod_eq (by omega) hper₀ i j k).mpr hmod
      exact hne_num (congr_arg (fun t ↦ connectionNum (fun n ↦ s (n + t))) (hwin i hi j hj hw))
  rw [hset_eq]
  have hleast := isLeast_distinct_windows_maxOrderComplexity (by omega) hper₀
  exact ⟨fun h ↦ h ▸ hleast, fun h ↦ hleast.unique h⟩

/-- Necessary and sufficient characterization of `maxOrderComplexity` in terms of modulo-$2^k$
separation of the coset orbit `orbitResidues A q T`. -/
theorem maxOrderComplexity_eq_iff_least_mod_two_pow_sep
    (s : ℕ → ZMod 2) {T A q : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hsum : HasSum (fun n : ℕ ↦ ((s n).val : ℚ_[2]) * (2 : ℚ_[2]) ^ n)
      (-(A : ℚ_[2]) / (q : ℚ_[2])))
    (hA_pos : 0 < A) (hAq : A < q) (hcop : Nat.Coprime A q) (N : ℕ) :
    maxOrderComplexity s = N ↔
      IsLeast {k : ℕ | ∀ u ∈ orbitResidues A q T, ∀ v ∈ orbitResidues A q T,
        u ≠ v → u % 2 ^ k ≠ v % 2 ^ k} N := by
  have hT1 : 1 ≤ T := by omega
  have heq_padic : -(A : ℚ_[2]) / (q : ℚ_[2]) =
      -(connectionNum s : ℚ_[2]) / (connectionInt s : ℚ_[2]) :=
    hsum.unique (hasSum_twoAdic_periodic hT1 hs)
  have hq_ne : (q : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0_pos : 1 ≤ connectionInt s := one_le_connectionInt hT1 hs
  have hq0_ne : (connectionInt s : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcross_padic : (A : ℚ_[2]) * (connectionInt s : ℚ_[2]) =
      (connectionNum s : ℚ_[2]) * (q : ℚ_[2]) := by
    have h := (div_eq_div_iff hq_ne hq0_ne).mp heq_padic
    linear_combination -h
  have hcross : A * connectionInt s = connectionNum s * q := by exact_mod_cast hcross_padic
  have hcop0 := coprime_connectionNum_connectionInt hT1 hs
  have hA_eq : A = connectionNum s := Nat.dvd_antisymm
    (hcop.dvd_of_dvd_mul_right ⟨connectionInt s, hcross.symm⟩)
    (hcop0.dvd_of_dvd_mul_right ⟨q, hcross⟩)
  have hq_eq : q = connectionInt s := Nat.eq_of_mul_eq_mul_left hA_pos
    (by rw [hcross, hA_eq, Nat.mul_comm])
  subst hA_eq hq_eq
  have hT₀ : 2 ≤ minimalPeriodOf s := by
    have hpos : 0 < minimalPeriodOf s := minimalPeriodOf_pos hT1 hs
    by_contra hlt2
    have h1 : minimalPeriodOf s = 1 := by omega
    have hper1 : Function.Periodic s 1 := h1 ▸ periodic_minimalPeriodOf hT1 hs
    have hv : (s 0).val < 2 := ZMod.val_lt (s 0)
    rcases (show (s 0).val = 0 ∨ (s 0).val = 1 by omega) with hv0 | hv1
    · have hsum1 : prefixDyadicSum s 1 = 0 := by
        rw [prefixDyadicSum_succ, prefixDyadicSum_zero, hv0]; simp
      have hA0 : connectionNum s = 0 := by
        rw [connectionNum_eq_of_periodic le_rfl hper1, hsum1, Nat.zero_div]
      omega
    · have hsum1 : prefixDyadicSum s 1 = 1 := by
        rw [prefixDyadicSum_succ, prefixDyadicSum_zero, hv1]; simp
      have hAq1 : connectionNum s = 1 ∧ connectionInt s = 1 := by
        rw [connectionNum_eq_of_periodic le_rfl hper1,
          connectionInt_eq_of_periodic le_rfl hper1, hsum1]
        decide
      omega
  rw [orbitResidues_connection_eq_of_periodic hT₀ hs hT1]
  exact maxOrderComplexity_eq_iff_least_orbitResidues_connection s hT₀ N

end Papers.arxiv_2309_12769
