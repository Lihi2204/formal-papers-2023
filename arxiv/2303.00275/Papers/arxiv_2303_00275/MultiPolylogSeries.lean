module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Taekyun Kim, Dae San Kim, and Hye Kyung Kim, "Multi-Stirling
numbers of the second kind", arXiv:2303.00275 (2023-03-01),
https://arxiv.org/abs/2303.00275. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_00275/README.md. -/

public import Papers.arxiv_2303_00275.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Formal Multiple Polylogarithm Power Series (`arXiv:2303.00275`)

Formal power series $\mathrm{Li}_{k_1, \dots, k_r}(X) \in R\llbracket X \rrbracket$
(`multiLogSeries R k`) for integer indices $k = [k_1, \dots, k_r] \in \mathbb{Z}^r$ with
$\mathrm{Li}_{\varnothing}(X) = 1$: Taylor coefficients `multiLogCoeff`, vanishing below depth $r$,
leading coefficient at degree $r$, shifted factorization
$X^r \widetilde{\mathrm{Li}}_k(X) = \mathrm{Li}_k(X)$, differential recurrences \eqref{eq05}
and \eqref{eq06}, the repeated-index-$1$ identity
$\mathrm{Li}_{\{1\}^r}(X) = \frac{1}{r!}(-\log(1 - X))^r$, and open unit-disk convergence
\eqref{eq04} bridging `complexMultiPolylog` to `MultipleZeta.multiplePolylog`.
-/

@[expose] public section

namespace Papers.arxiv_2303_00275

open Finset PaperLib

/-! ### Taylor coefficients `multiLogCoeff` -/

/-- Definitional unfolding of `multiLogCoeff`. -/
theorem multiLogCoeff_def (k : List ℤ) (n : ℕ) :
    multiLogCoeff k n =
      match k.reverse with
      | [] => if n = 0 then 1 else 0
      | a :: rev =>
        match n with
        | 0 => 0
        | m + 1 => ((m + 1 : ℚ) ^ a)⁻¹ * MultiLogarithm.multiHarmonicSum m rev.reverse :=
  MultiLogarithm.multiLogCoeff_def k n

/-- Coefficient of the empty-index multiple polylogarithm $\mathrm{Li}_{\varnothing}(X) = 1$. -/
@[simp, grind =]
theorem multiLogCoeff_nil (n : ℕ) :
    multiLogCoeff [] n = if n = 0 then 1 else 0 :=
  MultiLogarithm.multiLogCoeff_nil n

/-- Constant-term vanishing for appended index lists $ks ++ [a]$. -/
theorem multiLogCoeff_concat_zero (ks : List ℤ) (a : ℤ) :
    multiLogCoeff (ks ++ [a]) 0 = 0 :=
  MultiLogarithm.multiLogCoeff_concat_zero ks a

/-- Appended-tail recurrence for `multiLogCoeff` at $n = m + 1$. -/
theorem multiLogCoeff_concat_succ (ks : List ℤ) (a : ℤ) (m : ℕ) :
    multiLogCoeff (ks ++ [a]) (m + 1) =
      ((m + 1 : ℚ) ^ a)⁻¹ * MultiLogarithm.multiHarmonicSum m ks :=
  MultiLogarithm.multiLogCoeff_concat_succ ks a m

/-- Constant-term vanishing for every nonempty index list $k \neq []$. -/
@[simp, grind =]
theorem multiLogCoeff_zero_of_ne_nil {k : List ℤ} (hk : k ≠ []) :
    multiLogCoeff k 0 = 0 := by
  induction k using List.reverseRecOn with
  | nil => exact absurd rfl hk
  | append_singleton ks a _ => exact multiLogCoeff_concat_zero ks a

/-- Singleton-index coefficient: $[X^n]\mathrm{Li}_{[a]}(X)$ equals $0$ at $n = 0$ and
$(n^a)^{-1}$ for $n \ge 1$. -/
theorem multiLogCoeff_singleton (a : ℤ) (n : ℕ) :
    multiLogCoeff [a] n = if n = 0 then 0 else ((n : ℚ) ^ a)⁻¹ :=
  MultiLogarithm.multiLogCoeff_singleton a n

/-- Vanishing below the depth: for $n < k.\mathrm{length}$, `multiLogCoeff k n = 0`. -/
theorem multiLogCoeff_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    multiLogCoeff k n = 0 :=
  MultiLogarithm.multiLogCoeff_eq_zero_of_lt h

/-- Leading nonzero coefficient at depth $n = k.\mathrm{length}$:
$[X^r]\mathrm{Li}_{k_1, \dots, k_r}(X) = \prod_{i=0}^{r-1} (i + 1)^{-k_i}$. -/
theorem multiLogCoeff_length (k : List ℤ) :
    multiLogCoeff k k.length = ∏ i : Fin k.length, (((i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ := by
  induction k using List.reverseRecOn with
  | nil => simp
  | append_singleton ks a _ =>
    have hlen : (ks ++ [a]).length = ks.length + 1 := by simp
    conv_lhs => rw [hlen]
    rw [multiLogCoeff_concat_succ, MultiLogarithm.multiHarmonicSum_length,
      ← (finCongr hlen.symm).prod_comp, Fin.prod_univ_castSucc, mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) ?_
    · simp [List.getElem_append_left i.isLt]
    · simp [List.getElem_append_right (le_refl ks.length)]

/-- The depth-$r$ coefficient of $\mathrm{Li}_{k_1, \dots, k_r}(X)$ is strictly nonzero for every
index tuple $k \in \mathbb{Z}^r$. -/
theorem multiLogCoeff_length_ne_zero (k : List ℤ) :
    multiLogCoeff k k.length ≠ 0 := by
  rw [multiLogCoeff_length, Finset.prod_ne_zero_iff]
  intro i _
  exact inv_ne_zero (zpow_ne_zero _ (Nat.cast_add_one_pos i.1).ne')

/-- Expansion of `multiLogCoeff k n` as a sum over strictly monotone index tuples ending at
$n$. -/
theorem multiLogCoeff_eq_sum_strictMono {k : List ℤ} (hk : k ≠ []) (n : ℕ) :
    multiLogCoeff k n =
      ∑ u : {u : Fin k.length → Fin n // StrictMono u ∧
        ∀ i : Fin k.length, (i : ℕ) + 1 = k.length → (u i : ℕ) + 1 = n},
        ∏ i : Fin k.length, (((u.1 i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ :=
  MultiLogarithm.multiLogCoeff_eq_sum_strictMono hk n

/-! ### Formal power series `multiLogSeries` and shifted factorization -/

/-- Definitional unfolding of `multiLogSeries`. -/
theorem multiLogSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (k : List ℤ) :
    multiLogSeries R k = PowerSeries.mk fun n ↦ algebraMap ℚ R (multiLogCoeff k n) :=
  PowerSeries.multiLog_def k

/-- Coefficient extraction for `multiLogSeries`. -/
theorem coeff_multiLogSeries (R : Type*) [CommRing R] [Algebra ℚ R] (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (multiLogSeries R k) = algebraMap ℚ R (multiLogCoeff k n) :=
  PowerSeries.coeff_multiLog k n

/-- Empty-index multiple polylogarithm series equals $1$. -/
theorem multiLogSeries_nil (R : Type*) [CommRing R] [Algebra ℚ R] :
    multiLogSeries R [] = 1 :=
  PowerSeries.multiLog_nil

/-- Depth-$1$ multiple polylogarithm series over $\mathbb{Q}$ coincides with
`PowerSeries.polylogSeries`. -/
@[simp, grind =]
theorem multiLogSeries_singleton (a : ℤ) :
    multiLogSeries ℚ [a] = PowerSeries.polylogSeries a := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_polylogSeries_zero]
  | succ m => simp [PowerSeries.coeff_polylogSeries_succ]

/-- Constant coefficient of `multiLogSeries R k` is $1$ when $k = []$ and $0$ otherwise. -/
theorem constantCoeff_multiLogSeries (R : Type*) [CommRing R] [Algebra ℚ R] (k : List ℤ) :
    PowerSeries.constantCoeff (multiLogSeries R k) = if k = [] then 1 else 0 :=
  PowerSeries.constantCoeff_multiLog k

/-- Constant term of `shiftedMultiLogSeries k` equals the leading depth-$|k|$ coefficient
`multiLogCoeff k k.length`. -/
@[simp, grind =]
theorem constantCoeff_shiftedMultiLogSeries (k : List ℤ) :
    PowerSeries.constantCoeff (shiftedMultiLogSeries k) = multiLogCoeff k k.length := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftedMultiLogSeries, zero_add]

/-- Factorization $\mathrm{Li}_k(X) = X^{|k|} \widetilde{\mathrm{Li}}_k(X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem X_pow_mul_shiftedMultiLogSeries (k : List ℤ) :
    (PowerSeries.X : PowerSeries ℚ) ^ k.length * shiftedMultiLogSeries k =
      multiLogSeries ℚ k := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · simp [Nat.sub_add_cancel h]
  · simp [multiLogCoeff_eq_zero_of_lt (Nat.lt_of_not_ge h)]

/-! ### Differential recurrences (equations (5) and (6)) and iterated log power -/

/-- Differential recurrence (equation (5)):
$X \frac{d}{dX} \mathrm{Li}_{k_1, \dots, k_{r-1}, a}(X) =
\mathrm{Li}_{k_1, \dots, k_{r-1}, a - 1}(X)$ in $R\llbracket X \rrbracket$. -/
theorem X_mul_derivative_multiLogSeries_concat
    (R : Type*) [CommRing R] [Algebra ℚ R] (ks : List ℤ) (a : ℤ) :
    PowerSeries.X * PowerSeries.derivative (multiLogSeries R (ks ++ [a])) =
      multiLogSeries R (ks ++ [a - 1]) :=
  PowerSeries.X_mul_derivative_multiLog_concat ks a

/-- Differential recurrence (equation (5)) for any nonempty index list $k \neq []$. -/
theorem X_mul_derivative_multiLogSeries_of_ne_nil
    (R : Type*) [CommRing R] [Algebra ℚ R] {k : List ℤ} (hk : k ≠ []) :
    PowerSeries.X * PowerSeries.derivative (multiLogSeries R k) =
      multiLogSeries R (k.dropLast ++ [k.getLast hk - 1]) := by
  have h := PowerSeries.X_mul_derivative_multiLog_concat (R := R) k.dropLast (k.getLast hk)
  rwa [List.dropLast_append_getLast hk] at h

/-- Differential recurrence at final index $1$ (equation (6)):
$(1 - X) \frac{d}{dX} \mathrm{Li}_{k_1, \dots, k_{r-1}, 1}(X) =
\mathrm{Li}_{k_1, \dots, k_{r-1}}(X)$ in $R\llbracket X \rrbracket$. -/
theorem one_sub_X_mul_derivative_multiLogSeries_concat_one
    (R : Type*) [CommRing R] [Algebra ℚ R] (ks : List ℤ) :
    (1 - PowerSeries.X) * PowerSeries.derivative (multiLogSeries R (ks ++ [1])) =
      multiLogSeries R ks :=
  PowerSeries.one_sub_X_mul_derivative_multiLog_concat_one ks

/-- Formal logarithmic power identity for repeated index $1$:
$\mathrm{Li}_{\{1\}^r}(X) = \frac{1}{r!} (-\log(1 - X))^r$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem multiLogSeries_replicate_one (r : ℕ) :
    multiLogSeries ℚ (List.replicate r 1) =
      (1 / (r.factorial : ℚ)) • (-PowerSeries.evalNegHom (PowerSeries.log ℚ)) ^ r := by
  simpa [PowerSeries.evalNegHom] using PowerSeries.multiLog_replicate_one (R := ℚ) r

/-! ### Unit-disk convergence (equation (4)) and bridge to `MultipleZeta.multiplePolylog` -/

private def strictAntiFinSuccEquiv (r : ℕ) :
    {m : Fin (r + 1) → ℕ // StrictAnti m} ≃
      Σ n : ℕ, {j : Fin r → Fin n // StrictAnti j} where
  toFun m := ⟨m.1 0, ⟨fun i ↦ ⟨m.1 i.succ, m.2 (Fin.succ_pos i)⟩,
    fun _ _ hij ↦ m.2 (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i ↦ (p.2.1 i).val), fun i₁ i₂ ↦ by
    refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
    · exact (lt_irrefl _ hi).elim
    · simp
    · exact (not_lt_of_ge (Fin.zero_le _) hi).elim
    · simp only [Fin.cons_succ]; exact p.2.2 (Fin.succ_lt_succ_iff.mp hi)⟩
  left_inv _ := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

private lemma norm_prod_inv_nat_add_one_le_one {r : ℕ} (e : Fin r → ℕ) (m : Fin r → ℕ) :
    ‖∏ i : Fin r, (1 / ((m i + 1 : ℂ) ^ e i))‖ ≤ (1 : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, norm_mul]
    have ha : ‖1 / ((m 0 + 1 : ℂ) ^ e 0)‖ ≤ (1 : ℝ) := by
      rw [norm_div, norm_one, norm_pow,
        show (m 0 + 1 : ℂ) = ((m 0 + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      have h1 : (1 : ℝ) ≤ (m 0 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (m 0)
      exact div_le_one_of_le₀ (one_le_pow₀ h1) (by positivity)
    exact (mul_le_mul ha (ih (fun i ↦ e i.succ) (fun i ↦ m i.succ)) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

private lemma hasSum_of_nat_add_one_eq {f : ℕ → ℂ} {L : ℂ} (hf0 : f 0 = 0)
    (h : HasSum (fun n : ℕ ↦ f (n + 1)) L) : HasSum f L := by
  have hL : L + ∑ i ∈ Finset.range 1, f i = L := by simp [hf0]
  rw [← hL]
  exact (hasSum_nat_add_iff (f := f) 1).mp (by simpa [add_comm] using h)

private lemma multiLogCoeff_concat_succ_eq_sum_strictAnti (ks : List ℤ) (a : ℤ) (n : ℕ) :
    multiLogCoeff (ks ++ [a]) (n + 1) =
      (((n + 1 : ℕ) : ℚ) ^ a)⁻¹ *
        ∑ j : {j : Fin ks.length → Fin n // StrictAnti j},
          ∏ i : Fin ks.length, (((j.1 i : ℕ) + 1 : ℚ) ^ ks.reverse[i])⁻¹ := by
  rw [multiLogCoeff_concat_succ, MultiLogarithm.multiHarmonicSum_def,
    MultipleZeta.seqHarmonicSum_eq_sum_strictAnti]
  refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
  have hlen : (ks.reverse.map fun ki (m : ℕ) ↦ ((m : ℚ) ^ ki)⁻¹).length = ks.length := by simp
  let e : {j : Fin (ks.reverse.map fun ki (m : ℕ) ↦ ((m : ℚ) ^ ki)⁻¹).length → Fin n //
      StrictAnti j} ≃ {j : Fin ks.length → Fin n // StrictAnti j} :=
    { toFun := fun j ↦ ⟨fun i ↦ j.1 (i.cast hlen.symm), fun _ _ h ↦ j.2 h⟩
      invFun := fun j ↦ ⟨fun i ↦ j.1 (i.cast hlen), fun _ _ h ↦ j.2 h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ ?_
  simp [e]

/-- Absolute summability of the Taylor series of `complexMultiPolylog k z` on the open unit disk
$\lVert z \rVert < 1$ for every integer index tuple $k \in \mathbb{Z}^r$ (equation (4)). -/
theorem summable_norm_multiLogCoeff_mul_pow (k : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(multiLogCoeff k n : ℂ) * z ^ n‖ := by
  let s := k.length + (k.map Int.natAbs).sum
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) ^ s * ‖z‖ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one s (r := ‖z‖) (by simpa using hz)
  have hshift : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ s * ‖z‖ ^ n := by
    refine (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ ?_) (((summable_nat_add_iff 1).mpr hgeom).mul_left ((2 : ℝ) ^ s))
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpow : (((n + 1 : ℕ) : ℝ) + 1) ^ s ≤ (2 : ℝ) ^ s * ((n + 1 : ℕ) : ℝ) ^ s :=
      (pow_le_pow_left₀ (by positivity) (by linarith) s).trans_eq (mul_pow _ _ _)
    nlinarith [pow_nonneg (norm_nonneg z) (n + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hshift
  rw [norm_mul, norm_pow, Complex.norm_ratCast]
  have habs : |(multiLogCoeff k n : ℝ)| ≤ (n + 1 : ℝ) ^ s := by
    exact_mod_cast MultiLogarithm.abs_multiLogCoeff_le k n
  exact mul_le_mul_of_nonneg_right habs (pow_nonneg (norm_nonneg z) _)

/-- Summability of the Taylor series of `complexMultiPolylog k z` on the open unit disk
$\lVert z \rVert < 1$ for every integer index tuple $k \in \mathbb{Z}^r$. -/
theorem summable_multiLogCoeff_mul_pow (k : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (multiLogCoeff k n : ℂ) * z ^ n :=
  (summable_norm_multiLogCoeff_mul_pow k hz).of_norm

/-- `HasSum` expansion of `complexMultiPolylog k z` on the open unit disk $\lVert z \rVert < 1$
(equation (4)). -/
theorem hasSum_complexMultiPolylog (k : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (multiLogCoeff k n : ℂ) * z ^ n) (complexMultiPolylog k z) :=
  (summable_multiLogCoeff_mul_pow k hz).hasSum

private lemma summable_norm_multiPolylog_sigma (a : ℕ) (ks : List ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun p : Σ n : ℕ, {j : Fin ks.reverse.length → Fin n // StrictAnti j} ↦
      ‖z ^ (p.1 + 1) * (1 / ((p.1 + 1 : ℂ) ^ a)) *
        ∏ i : Fin ks.reverse.length, (1 / (((p.2.1 i : ℕ) + 1 : ℂ) ^ ks.reverse[i]))‖ := by
  let r := ks.reverse.length
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one r (r := ‖z‖)
      (by simpa using hz)).mul_right ‖z‖)
  rw [tsum_fintype]
  have hterm : ∀ j : {j : Fin r → Fin n // StrictAnti j},
      ‖z ^ (n + 1) * (1 / ((n + 1 : ℂ) ^ a)) *
        ∏ i : Fin r, (1 / (((j.1 i : ℕ) + 1 : ℂ) ^ ks.reverse[i]))‖ ≤ ‖z‖ ^ (n + 1) := by
    intro j
    rw [norm_mul, norm_mul, norm_pow, norm_div, norm_one, norm_pow,
      show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
    have hle1 : ‖z‖ ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) ^ a) ≤ ‖z‖ ^ (n + 1) :=
      mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) _) (div_le_one_of_le₀ h1 (by positivity))
    exact (mul_le_mul_of_nonneg_left
      (norm_prod_inv_nat_add_one_le_one (fun i ↦ ks.reverse[i]) (fun i ↦ (j.1 i : ℕ)))
      (by positivity)).trans (by simpa using hle1)
  have hcard : (Fintype.card {j : Fin r → Fin n // StrictAnti j} : ℝ) ≤ (n : ℝ) ^ r := by
    exact_mod_cast
      (Fintype.card_subtype_le (fun j : Fin r → Fin n ↦ StrictAnti j)).trans (by simp)
  exact ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hcard (pow_nonneg (norm_nonneg z) _)).trans_eq
      (by rw [pow_succ]; ring))

/-- Complex unit-disk convergence bridge: for every nonnegative index list $k \in \mathbb{N}^r$
and $\lVert z \rVert < 1$, the Taylor series of `multiLogSeries` at `(k.map Int.ofNat)` converges
to `MultipleZeta.multiplePolylog k.reverse z`. -/
theorem hasSum_multiLogCoeff_mul_pow (k : List ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (multiLogCoeff (k.map Int.ofNat) n : ℂ) * z ^ n)
      (MultipleZeta.multiplePolylog k.reverse z) := by
  induction k using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.reverse_nil, MultipleZeta.multiplePolylog_nil]
    have hsingle : (fun n : ℕ ↦ (multiLogCoeff [] n : ℂ) * z ^ n) =
        fun n ↦ if n = 0 then (1 : ℂ) else 0 := by
      ext n; cases n <;> simp
    rw [hsingle]
    exact hasSum_single 0 fun n hn ↦ ite_eq_right hn
  | append_singleton ks a _ =>
    rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    let r := ks.reverse.length
    let g : (Σ n : ℕ, {j : Fin r → Fin n // StrictAnti j}) → ℂ := fun p ↦
      z ^ (p.1 + 1) * (1 / ((p.1 + 1 : ℂ) ^ a)) *
        ∏ i : Fin r, (1 / (((p.2.1 i : ℕ) + 1 : ℂ) ^ ks.reverse[i]))
    have hrew : ∀ m : {m : Fin (a :: ks.reverse).length → ℕ // StrictAnti m},
        z ^ (m.1 0 + 1) *
            ∏ i : Fin (a :: ks.reverse).length, (1 / ((m.1 i + 1 : ℂ) ^ (a :: ks.reverse)[i])) =
          g (strictAntiFinSuccEquiv r m) := fun m ↦ by
      change z ^ (m.1 0 + 1) *
          ∏ i : Fin (r + 1), (1 / ((m.1 i + 1 : ℂ) ^ (a :: ks.reverse)[i])) = _
      rw [Fin.prod_univ_succ, ← mul_assoc]; rfl
    have hnorm_sum : Summable fun p ↦ ‖g p‖ := summable_norm_multiPolylog_sigma a ks hz
    have hcomp : HasSum g (MultipleZeta.multiplePolylog (a :: ks.reverse) z) := by
      have hm_hasSum : HasSum (fun m : {m : Fin (a :: ks.reverse).length → ℕ // StrictAnti m} ↦
          z ^ (m.1 0 + 1) * ∏ i : Fin (a :: ks.reverse).length,
            (1 / ((m.1 i + 1 : ℂ) ^ (a :: ks.reverse)[i])))
          (MultipleZeta.multiplePolylog (a :: ks.reverse) z) := by
        rw [MultipleZeta.multiplePolylog_cons]
        exact ((hnorm_sum.of_norm.comp_injective (strictAntiFinSuccEquiv r).injective).congr
          fun m ↦ (hrew m).symm).hasSum
      exact ((strictAntiFinSuccEquiv r).hasSum_iff (f := g)).mp
        (hm_hasSum.congr_fun fun m ↦ (hrew m).symm)
    have hsigma : HasSum (fun n : ℕ ↦ ∑ j : {j : Fin r → Fin n // StrictAnti j}, g ⟨n, j⟩)
        (MultipleZeta.multiplePolylog (a :: ks.reverse) z) := by
      have hts : ∀ n, (∑ j : {j : Fin r → Fin n // StrictAnti j}, g ⟨n, j⟩) =
          ∑' j : {j : Fin r → Fin n // StrictAnti j}, g ⟨n, j⟩ := fun n ↦ (tsum_fintype _).symm
      have hsum_eq : (∑' n : ℕ, ∑ j : {j : Fin r → Fin n // StrictAnti j}, g ⟨n, j⟩) =
          MultipleZeta.multiplePolylog (a :: ks.reverse) z := by
        simp_rw [hts]
        rw [← hnorm_sum.of_norm.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable), hcomp.tsum_eq]
      rw [← hsum_eq]
      simpa only [tsum_fintype] using (hnorm_sum.of_norm.sigma).hasSum
    have h0 : (multiLogCoeff (ks.map Int.ofNat ++ [Int.ofNat a]) 0 : ℂ) * z ^ 0 = 0 := by
      rw [multiLogCoeff_concat_zero, Rat.cast_zero, zero_mul]
    refine hasSum_of_nat_add_one_eq h0 (hsigma.congr_fun fun n ↦ ?_)
    rw [multiLogCoeff_concat_succ_eq_sum_strictAnti]
    let e : {j : Fin (ks.map Int.ofNat).length → Fin n // StrictAnti j} ≃
        {j : Fin r → Fin n // StrictAnti j} :=
      { toFun := fun j ↦ ⟨fun i ↦ j.1 (i.cast (by simp [r])), fun _ _ h ↦ j.2 h⟩
        invFun := fun j ↦ ⟨fun i ↦ j.1 (i.cast (by simp [r])), fun _ _ h ↦ j.2 h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    dsimp only [g]
    rw [Rat.cast_mul, Rat.cast_sum, ← e.sum_comp, mul_right_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · push_cast; rw [Int.ofNat_eq_natCast, zpow_natCast, one_div, mul_comm]
    · rw [Rat.cast_prod]
      refine Fintype.prod_equiv (finCongr (by simp [r] : (ks.map Int.ofNat).length = r))
        _ _ fun i ↦ ?_
      have hexp : (ks.map Int.ofNat).reverse[i] = Int.ofNat (ks.reverse[i.1]) := by simp
      rw [hexp, Int.ofNat_eq_natCast, zpow_natCast]
      push_cast; simp [e]

/-- On nonnegative integer tuples $k \in \mathbb{N}^r$, `complexMultiPolylog` coincides with
`MultipleZeta.multiplePolylog k.reverse` on the open unit disk $\lVert z \rVert < 1$. -/
theorem complexMultiPolylog_natCast (k : List ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    complexMultiPolylog (k.map Int.ofNat) z = MultipleZeta.multiplePolylog k.reverse z :=
  (hasSum_multiLogCoeff_mul_pow k hz).tsum_eq

/-- Depth-$1$ specialization of `complexMultiPolylog` at nonnegative integer weight
$a \in \mathbb{N}$ to `TauCeti.Polylog.polylog` on the open unit disk $\lVert z \rVert < 1$
(`main.tex` line 117). -/
theorem complexMultiPolylog_singleton_natCast (a : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    complexMultiPolylog [(a : ℤ)] z = TauCeti.Polylog.polylog (a : ℤ) z :=
  (complexMultiPolylog_natCast [a] hz).trans
    (MultipleZeta.multiplePolylog_singleton_eq_tauCeti hz)

/-! ### Non-vacuity witness -/

/-- Leading depth-$2$ coefficient of $\mathrm{Li}_{2, -1}(X)$ equals $2$. -/
theorem multiLogCoeff_two_neg_one_two : multiLogCoeff [2, -1] 2 = 2 := by
  have h := multiLogCoeff_length [2, -1]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.prod_univ_two, Fin.isValue,
    Fin.val_zero, CharP.cast_eq_zero, zero_add, one_zpow, inv_one, Fin.val_one, Nat.cast_one,
    one_add_one_eq_two, one_mul] at h
  norm_num at h
  exact h

/-- Leading depth-$2$ coefficient of $\mathrm{Li}_{1, 1}(X)$ equals $1 / 2$. -/
theorem multiLogCoeff_one_one_two : multiLogCoeff [1, 1] 2 = 1 / 2 := by
  have h := multiLogCoeff_length [1, 1]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.prod_univ_two, Fin.isValue,
    Fin.val_zero, CharP.cast_eq_zero, zero_add, Fin.val_one, Nat.cast_one,
    one_add_one_eq_two] at h
  norm_num at h
  exact h

/-- Non-vacuity witness for `multiLogSeries` and `shiftedMultiLogSeries` on mixed-sign
$[2, -1]$ and $[1, 1]$. -/
theorem exists_multiLogSeries_witness :
    multiLogSeries ℚ [2, -1] ≠ multiLogSeries ℚ [1, 1] ∧
      multiLogCoeff [2, -1] 2 = 2 ∧
      multiLogCoeff [1, 1] 2 = 1 / 2 ∧
      PowerSeries.constantCoeff (shiftedMultiLogSeries [2, -1]) = 2 := by
  refine ⟨?_, multiLogCoeff_two_neg_one_two, multiLogCoeff_one_one_two, ?_⟩
  · intro h
    have hc := congrArg (PowerSeries.coeff 2) h
    simp only [coeff_multiLogSeries, multiLogCoeff_two_neg_one_two,
      multiLogCoeff_one_one_two] at hc
    norm_num at hc
  · rw [constantCoeff_shiftedMultiLogSeries]
    exact multiLogCoeff_two_neg_one_two

end Papers.arxiv_2303_00275
