module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v2,
   https://arxiv.org/abs/2312.13934v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.LatticeIterates

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Combinatorial Right-Inverse and Necessity Engines on Strip Lattice Graphs

This module develops the combinatorial right-inverse construction (`\eqref{sonn}`), binomial
elimination estimates, diagonal subsequence extraction, and space-uniform Banach-space engines
underlying the hypercyclicity and weak mixing characterizations on the rooted strip $G_m$ and
unrooted strip $\tilde{G}_m$ (`arXiv:2312.13934v2`, Sections 3–4), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2312_13934.rootedStrip_diag_of_col_zero`
- `Papers.arxiv_2312_13934.rootedStrip_prodMap_of_lim`
- `Papers.arxiv_2312_13934.rootedStrip_lim_of_isHypercyclic`
- `Papers.arxiv_2312_13934.unrootedStrip_prodMap_of_lim`
- `Papers.arxiv_2312_13934.unrootedStrip_lim_of_isHypercyclic`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Sections 3–4):
`\eqref{sonn}`, `\eqref{sonn1}`, `\eqref{sonn2}`, `\eqref{gop}`, `\eqref{gop5}`, `\eqref{ung}`,
and `\eqref{tve}`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Combinatorial right-inverse construction on strip lattices -/

section StripRightInverse

private def stripRightInvCoeff (n d : ℕ) : ℂ :=
  (-1 : ℂ) ^ d * (Nat.choose (n + d - 1) d : ℂ)

private lemma stripRightInvCoeff_zero (n : ℕ) : stripRightInvCoeff n 0 = 1 := by
  simp [stripRightInvCoeff]

private lemma stripRightInvCoeff_sum_choose (n d : ℕ) (hd : 0 < d) :
    ∑ k ∈ Finset.range (d + 1),
      (Nat.choose n k : ℂ) * stripRightInvCoeff n (d - k) = 0 := by
  rcases d with _ | d
  · omega
  · rcases n with _ | n
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with _ | k <;> simp [stripRightInvCoeff]
    · let P : PowerSeries ℂ := (1 + PowerSeries.X : PowerSeries ℂ) ^ (n + 1)
      let Q : PowerSeries ℂ :=
        PowerSeries.rescale (-1 : ℂ) (PowerSeries.mk fun m ↦ (Nat.choose (n + m) n : ℂ))
      have hPQ : P * Q = 1 := by
        have h1 := (mul_comm _ _).trans (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℂ n)
        have hP : PowerSeries.rescale (-1 : ℂ) ((1 - PowerSeries.X : PowerSeries ℂ) ^ (n + 1)) =
            P := by
          dsimp only [P]; rw [map_pow, map_sub, map_one, PowerSeries.rescale_X, map_neg, map_one,
            neg_mul, one_mul, sub_neg_eq_add]
        simpa only [map_mul, map_one, hP] using congrArg (PowerSeries.rescale (-1 : ℂ)) h1
      have hc := congrArg (PowerSeries.coeff (d + 1)) hPQ
      rw [show PowerSeries.coeff (d + 1) (1 : PowerSeries ℂ) = 0 by simp [PowerSeries.coeff_one],
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ PowerSeries.coeff a P * PowerSeries.coeff b Q) (d + 1)] at hc
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans hc
      have hk_le : k ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hPc : PowerSeries.coeff k P = (Nat.choose (n + 1) k : ℂ) := by
        rw [show P = (((1 + Polynomial.X : Polynomial ℂ) ^ (n + 1) : Polynomial ℂ) :
            PowerSeries ℂ) by dsimp only [P]; push_cast; rfl,
          Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
      rw [hPc]; congr 1
      dsimp only [Q, stripRightInvCoeff]
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
        Nat.choose_symm_add (a := n) (b := d + 1 - k),
        show n + 1 + (d + 1 - k) - 1 = n + (d + 1 - k) by omega]

private lemma stripRightInvCoeff_succ (n d : ℕ) :
    stripRightInvCoeff n (d + 1) =
      -∑ k ∈ (Finset.range (d + 1)).attach,
        (Nat.choose n (k.1 + 1) : ℂ) * stripRightInvCoeff n (d - k.1) := by
  have h := stripRightInvCoeff_sum_choose n (d + 1) (Nat.succ_pos d)
  rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    add_comm] at h
  rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_attach]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ_eq_sub]

private lemma norm_stripRightInvCoeff_le (n d : ℕ) :
    ‖stripRightInvCoeff n d‖ ≤ ((d + 1 : ℕ) : ℝ) ^ d * (n : ℝ) ^ d := by
  rw [stripRightInvCoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  rcases d with _ | d
  · simp
  · rcases n with _ | n
    · simp
    · have hle : (n + 1 + (d + 1) - 1).choose (d + 1) ≤ (d + 2) ^ (d + 1) * (n + 1) ^ (d + 1) := by
        rw [show n + 1 + (d + 1) - 1 = n + d + 1 by omega, ← Nat.mul_pow]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by nlinarith) _)
      exact_mod_cast hle

private lemma norm_stripRightInvCoeff_ge {n l : ℕ} :
    (n : ℝ) ^ l ≤ (l.factorial : ℝ) * ‖stripRightInvCoeff n l‖ := by
  rw [stripRightInvCoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  have h1 : (n : ℕ) ^ l ≤ (l.factorial : ℕ) * Nat.choose (n + l - 1) l := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose']
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, Nat.ascFactorial_succ, mul_comm (n + l)]; exact Nat.mul_le_mul ih (by omega)
  exact_mod_cast h1

private lemma stripRightInv_pow_collapse {X : Type*} [AddCommGroup X] [Module ℂ X]
    (n M : ℕ) (w : ℕ → X) :
    (∑ d ∈ Finset.range (M + 1), stripRightInvCoeff n d •
      ∑ l ∈ Finset.range (M - d + 1), (Nat.choose n l : ℂ) • w (d + l)) = w 0 := by
  induction M with
  | zero => simp [stripRightInvCoeff_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        (∑ d ∈ Finset.range (M + 1), stripRightInvCoeff n d •
          ∑ l ∈ Finset.range (M + 1 - d + 1), (Nat.choose n l : ℂ) • w (d + l)) =
        (∑ d ∈ Finset.range (M + 1), stripRightInvCoeff n d •
          ∑ l ∈ Finset.range (M - d + 1), (Nat.choose n l : ℂ) • w (d + l)) +
        ∑ d ∈ Finset.range (M + 1),
          (stripRightInvCoeff n d * (Nat.choose n (M + 1 - d) : ℂ)) • w (M + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdM : d ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [show M + 1 - d = (M - d) + 1 by omega, Finset.sum_range_succ, smul_add, smul_smul,
        show d + (M - d + 1) = M + 1 by omega]
    rw [hsplit, ih, add_assoc]
    have htop :
        (∑ d ∈ Finset.range (M + 1),
          (stripRightInvCoeff n d * (Nat.choose n (M + 1 - d) : ℂ)) • w (M + 1)) +
          (stripRightInvCoeff n (M + 1) •
            ∑ l ∈ Finset.range (M + 1 - (M + 1) + 1),
              (Nat.choose n l : ℂ) • w (M + 1 + l)) =
        (∑ d ∈ Finset.range (M + 2),
          (Nat.choose n (M + 1 - d) : ℂ) * stripRightInvCoeff n d) • w (M + 1) := by
      rw [Nat.sub_self, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_smul,
        add_zero, Finset.sum_range_succ (f := fun d ↦
          (Nat.choose n (M + 1 - d) : ℂ) * stripRightInvCoeff n d) (M + 1),
        Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, add_smul, Finset.sum_smul]
      congr 1; exact Finset.sum_congr rfl fun d _ ↦ by rw [mul_comm]
    have hflip :
        (∑ d ∈ Finset.range (M + 2),
          (Nat.choose n (M + 1 - d) : ℂ) * stripRightInvCoeff n d) =
        ∑ k ∈ Finset.range (M + 2),
          (Nat.choose n k : ℂ) * stripRightInvCoeff n (M + 1 - k) := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ (Nat.choose n k : ℂ) * stripRightInvCoeff n (M + 1 - k)) (M + 2)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd' : d ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [show M + 2 - 1 - d = M + 1 - d by omega, Nat.sub_sub_self hd']
    rw [htop, hflip, stripRightInvCoeff_sum_choose n (M + 1) (Nat.succ_pos M),
      zero_smul, add_zero]

private noncomputable def stripRightInvVec {X J : Type*} [AddCommGroup X] [Module ℂ X]
    {m : ℕ} (basis : Fin m × J → X) (step : J → ℕ → J) (n : ℕ) (i : Fin m) (j : J) : X :=
  ∑ d ∈ Finset.range (i.1 + 1),
    stripRightInvCoeff n d • basis (⟨i.1 - d, by omega⟩, step j (d + n))

private lemma stripRightInvVec_pow {X J : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {m : ℕ} (basis : Fin m × J → X) (step : J → ℕ → J)
    (hstep_zero : ∀ j : J, step j 0 = j)
    (hstep_add : ∀ (j : J) (a b : ℕ), step (step j a) b = step j (a + b)) {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (i : Fin m) (j : J),
      (B ^ n) (basis (i, step j n)) =
        ∑ l ∈ Finset.range (i.1 + 1), (Nat.choose n l : ℂ) • basis (⟨i.1 - l, by omega⟩, step j l))
    (n : ℕ) (i : Fin m) (j : J) : (B ^ n) (stripRightInvVec basis step n i j) = basis (i, j) := by
  dsimp only [stripRightInvVec]; rw [map_sum]
  let w : ℕ → X := fun s ↦ basis (⟨i.1 - s, by omega⟩, step j s)
  have hsum : (∑ d ∈ Finset.range (i.1 + 1),
        (B ^ n) (stripRightInvCoeff n d • basis (⟨i.1 - d, by omega⟩, step j (d + n)))) =
      ∑ d ∈ Finset.range (i.1 + 1), stripRightInvCoeff n d •
        ∑ l ∈ Finset.range (i.1 - d + 1), (Nat.choose n l : ℂ) • w (d + l) :=
    Finset.sum_congr rfl fun d hd ↦ by
      have hd_le : d ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [map_smul, ← hstep_add j d n, hBpow]; congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hli : l ≤ i.1 - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact congrArg (fun p : Fin m × J ↦ (Nat.choose n l : ℂ) • basis p)
        (Prod.ext (Fin.ext (by dsimp only; omega)) (hstep_add j d l))
  rw [hsum, stripRightInv_pow_collapse]; simp [w, hstep_zero]

private lemma norm_stripRightInvVec_le {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} (μ : Fin m × J → ℂ) (basis : Fin m × J → X) (hnorm : ∀ v, ‖basis v‖ = ‖μ v‖)
    (step : J → ℕ → J) (n : ℕ) (i : Fin m) (j : J) :
    ‖stripRightInvVec basis step n i j‖ ≤
      ∑ d ∈ Finset.range (i.1 + 1),
        ((d + 1 : ℕ) : ℝ) ^ d * (n : ℝ) ^ d *
          ‖μ (⟨i.1 - d, by omega⟩, step j (d + n))‖ := by
  dsimp only [stripRightInvVec]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_smul, hnorm]
  exact mul_le_mul_of_nonneg_right (norm_stripRightInvCoeff_le n d) (norm_nonneg _)

end StripRightInverse

/-! ### 2. Binomial elimination bounds and diagonal subsequence extraction -/

section StripEliminationAndDiagonal

private lemma strip_forward_elim_bound {n m K : ℕ} (hm : 0 < m) (hn : m ≤ n) {δ : ℝ}
    (hδ : 0 < δ) (f : Fin m → ℕ → ℂ)
    (htop : ∀ k < K, ‖f ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (k + n) - 1‖ < δ)
    (hlow : ∀ (i : Fin m), i.1 + 1 < m → ∀ k < K,
      ‖∑ r ∈ Finset.range (m - i.1),
        if h : i.1 + r < m then (Nat.choose n r : ℂ) * f ⟨i.1 + r, h⟩ (k + (n - r)) else 0‖ < δ) :
    ∀ (l : ℕ) (hl : l < m) (k : ℕ), l ≤ k → k < K →
      ‖f ⟨m - 1 - l, by omega⟩ (k + n) - stripRightInvCoeff n l‖ <
        (m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ l := by
  intro l; induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl k hk₁ hk₂
    rcases l with _ | l
    · simpa only [Nat.sub_zero, stripRightInvCoeff_zero, pow_zero, mul_one, one_mul] using
        htop k hk₂
    · let i : Fin m := ⟨m - 1 - (l + 1), by omega⟩
      have hbin := hlow i (by dsimp only [i]; omega) k hk₂
      rw [show m - i.1 = l + 2 by dsimp only [i]; omega, Finset.sum_range_succ'] at hbin
      let S : ℂ := ∑ x ∈ (Finset.range (l + 1)).attach, (Nat.choose n (x.1 + 1) : ℂ) *
        f ⟨m - 1 - (l - x.1), by omega⟩ ((k - (x.1 + 1)) + n)
      let E : ℂ := ∑ x ∈ (Finset.range (l + 1)).attach, (Nat.choose n (x.1 + 1) : ℂ) *
        (f ⟨m - 1 - (l - x.1), by omega⟩ ((k - (x.1 + 1)) + n) - stripRightInvCoeff n (l - x.1))
      have hsum_eq :
          (∑ x ∈ Finset.range (l + 1),
            if h : i.1 + (x + 1) < m then
              (Nat.choose n (x + 1) : ℂ) * f ⟨i.1 + (x + 1), h⟩ (k + (n - (x + 1))) else 0) +
            (if h : i.1 + 0 < m then (Nat.choose n 0 : ℂ) * f ⟨i.1 + 0, h⟩ (k + (n - 0)) else 0) =
          f i (k + n) + S := by
        rw [add_comm]; congr 1
        · simp [i.isLt]
        · rw [← Finset.sum_attach (Finset.range (l + 1))]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx_le : x.1 ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2)
          simp only [show i.1 + (x.1 + 1) < m by dsimp only [i]; omega, ↓reduceDIte]
          congr 2
          · ext; dsimp only [i]; omega
          · omega
      rw [hsum_eq] at hbin
      have hdiff_eq : f i (k + n) - stripRightInvCoeff n (l + 1) = (f i (k + n) + S) - E := by
        dsimp only [S, E]; rw [stripRightInvCoeff_succ, sub_neg_eq_add]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      have hsum_err : ‖E‖ ≤ (l + 1 : ℝ) * ((m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ (l + 1)) := by
        refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ (m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ (l + 1))
            fun x _ ↦ ?_).trans ?_)
        · have hx_le : x.1 ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2)
          have hch : (Nat.choose n (x.1 + 1) : ℝ) ≤ (n : ℝ) ^ (x.1 + 1) := by
            exact_mod_cast Nat.choose_le_pow n (x.1 + 1)
          have ihx := ih (l - x.1) (by omega) (by omega) (k - (x.1 + 1)) (by omega) (by omega)
          have hpow_le : (m + 1 : ℝ) ^ (l - x.1) ≤ (m + 1 : ℝ) ^ l :=
            pow_le_pow_right₀ (by linarith) (by omega)
          rw [norm_mul, Complex.norm_natCast]
          calc (Nat.choose n (x.1 + 1) : ℝ) * ‖f ⟨m - 1 - (l - x.1), by omega⟩
                  ((k - (x.1 + 1)) + n) - stripRightInvCoeff n (l - x.1)‖
              ≤ (n : ℝ) ^ (x.1 + 1) * ((m + 1 : ℝ) ^ (l - x.1) * δ * (n : ℝ) ^ (l - x.1)) :=
                mul_le_mul hch ihx.le (norm_nonneg _) (by positivity)
            _ = (m + 1 : ℝ) ^ (l - x.1) * δ * (n : ℝ) ^ (l + 1) := by
                rw [← mul_assoc, mul_comm ((n : ℝ) ^ (x.1 + 1)), mul_assoc _ ((n : ℝ) ^ _),
                  ← pow_add, show x.1 + 1 + (l - x.1) = l + 1 by omega]
            _ ≤ (m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ (l + 1) := by gcongr
        · rw [Finset.sum_const, Finset.card_attach, Finset.card_range, nsmul_eq_mul]; norm_num
      have hn_pow : (1 : ℝ) ≤ (n : ℝ) ^ (l + 1) :=
        one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (hm.trans_le hn))
      have hm_pow : (1 : ℝ) ≤ (m + 1 : ℝ) ^ l := one_le_pow₀ (by linarith)
      have hl1 : (l + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show l + 1 ≤ m by omega)
      calc ‖f i (k + n) - stripRightInvCoeff n (l + 1)‖
          ≤ ‖f i (k + n) + S‖ + ‖E‖ := by rw [hdiff_eq]; exact norm_sub_le _ _
        _ < δ + (l + 1 : ℝ) * ((m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ (l + 1)) :=
              add_lt_add_of_lt_of_le hbin hsum_err
        _ ≤ ((m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ (l + 1)) +
              (m : ℝ) * ((m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ (l + 1)) := by
              refine add_le_add ?_ (by gcongr)
              nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_pow hδ.le)
                (by positivity : 0 ≤ (n : ℝ) ^ (l + 1)), hn_pow]
        _ = (m + 1 : ℝ) ^ (l + 1) * δ * (n : ℝ) ^ (l + 1) := by rw [pow_succ]; ring

private lemma strip_forward_elim_lower {n m K : ℕ} (hm : 0 < m) (hn : m ≤ n) {δ : ℝ}
    (hδ : 0 < δ) (hδ_small : δ ≤ 1 / (2 * ((m + 1 : ℝ) ^ m * (m.factorial : ℝ))))
    (f : Fin m → ℕ → ℂ)
    (htop : ∀ k < K, ‖f ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (k + n) - 1‖ < δ)
    (hlow : ∀ (i : Fin m), i.1 + 1 < m → ∀ k < K,
      ‖∑ r ∈ Finset.range (m - i.1),
        if h : i.1 + r < m then (Nat.choose n r : ℂ) * f ⟨i.1 + r, h⟩ (k + (n - r)) else 0‖ < δ) :
    ∀ (i : Fin m) (k : ℕ), m - 1 ≤ k → k < K →
      (n : ℝ) ^ (m - 1 - i.1) ≤ 2 * (m.factorial : ℝ) * ‖f i (k + n)‖ := by
  intro i k hk₁ hk₂
  let l : ℕ := m - 1 - i.1
  have hl_lt : l < m := by dsimp only [l]; omega
  have hi_eq : (⟨m - 1 - l, by omega⟩ : Fin m) = i := by ext; dsimp only [l]; omega
  have happrox := strip_forward_elim_bound hm hn hδ f htop hlow l hl_lt k (by omega) hk₂
  rw [hi_eq] at happrox
  have hfac : (l.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hl_lt.le
  have hge : (n : ℝ) ^ l ≤ (m.factorial : ℝ) * ‖stripRightInvCoeff n l‖ :=
    norm_stripRightInvCoeff_ge.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
  have hm_pow : (m + 1 : ℝ) ^ l ≤ (m + 1 : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hl_lt.le
  have hδ1 : 2 * ((m + 1 : ℝ) ^ m * (m.factorial : ℝ)) * δ ≤ 1 := by
    have hp : (0 : ℝ) < 2 * ((m + 1 : ℝ) ^ m * (m.factorial : ℝ)) := by positivity
    exact (mul_le_mul_of_nonneg_left hδ_small hp.le).trans_eq (mul_one_div_cancel hp.ne')
  have herr : 2 * (m.factorial : ℝ) * ((m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ l) ≤ (n : ℝ) ^ l := by
    calc 2 * (m.factorial : ℝ) * ((m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ l)
        = (2 * ((m + 1 : ℝ) ^ l * (m.factorial : ℝ)) * δ) * (n : ℝ) ^ l := by ring
      _ ≤ (2 * ((m + 1 : ℝ) ^ m * (m.factorial : ℝ)) * δ) * (n : ℝ) ^ l := by gcongr
      _ ≤ 1 * (n : ℝ) ^ l := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = (n : ℝ) ^ l := one_mul _
  have htri := norm_sub_norm_le (stripRightInvCoeff n l) (f i (k + n))
  rw [norm_sub_rev] at htri
  have htri' : ‖stripRightInvCoeff n l‖ ≤
      ‖f i (k + n)‖ + (m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ l := by
    linarith [htri, happrox.le]
  have hmul : 2 * (m.factorial : ℝ) * ‖stripRightInvCoeff n l‖ ≤
      2 * (m.factorial : ℝ) * ‖f i (k + n)‖ +
        2 * (m.factorial : ℝ) * ((m + 1 : ℝ) ^ l * δ * (n : ℝ) ^ l) :=
    (mul_le_mul_of_nonneg_left htri' (by positivity)).trans_eq (mul_add _ _ _)
  have h2ge : 2 * (n : ℝ) ^ l ≤ 2 * (m.factorial : ℝ) * ‖stripRightInvCoeff n l‖ :=
    (mul_le_mul_of_nonneg_left hge zero_le_two).trans_eq (mul_assoc _ _ _).symm
  linarith

private lemma strip_backward_sum_lower {n m K : ℕ} (hm : 0 < m) (hn : 2 * m ≤ n) {j₀ : ℤ} {δ : ℝ}
    (hδ : 0 < δ) (hδ_small : δ ≤ 1 / (4 * (2 : ℝ) ^ m * (m : ℝ) * (m.factorial : ℝ)))
    (f : Fin m → ℤ → ℂ)
    (htop : ∀ j : ℤ, j₀ ≤ j → j < j₀ + K →
      (1 : ℝ) / 2 ≤ ‖f ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j‖)
    (hlow : ∀ (i : Fin m), i.1 + 1 < m → ∀ j : ℤ, j₀ ≤ j → j < j₀ + K → ‖f i j‖ < δ) :
    ∀ (i : Fin m) (j : ℤ), j₀ + (m - 1 : ℕ) ≤ j → j < j₀ + K →
      (n : ℝ) ^ (m - 1 - i.1) ≤ 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) *
        ‖∑ r ∈ Finset.range (m - i.1),
          if h : i.1 + r < m then (Nat.choose n r : ℂ) * f ⟨i.1 + r, h⟩ (j - (r : ℤ)) else 0‖ := by
  intro i j hj₁ hj₂
  let l : ℕ := m - 1 - i.1
  have hl_lt : l < m := by dsimp only [l]; omega
  rw [show m - i.1 = l + 1 by dsimp only [l]; omega, Finset.sum_range_succ]
  have hi_l : i.1 + l < m := by dsimp only [l]; omega
  rw [show (if h : i.1 + l < m then (Nat.choose n l : ℂ) * f ⟨i.1 + l, h⟩ (j - (l : ℤ)) else 0) =
      (Nat.choose n l : ℂ) * f ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (j - (l : ℤ)) by
    simp only [hi_l, ↓reduceDIte]; congr 2; ext; dsimp only [l]; omega]
  have hch_nat : n ^ l ≤ 2 ^ m * m.factorial * n.choose l :=
    calc n ^ l ≤ (2 * (n + 1 - l)) ^ l := Nat.pow_le_pow_left (by dsimp only [l]; omega) l
      _ = 2 ^ l * (n + 1 - l) ^ l := Nat.mul_pow 2 (n + 1 - l) l
      _ ≤ 2 ^ m * n.descFactorial l := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) hl_lt.le) (Nat.pow_sub_le_descFactorial n l)
      _ = 2 ^ m * (l.factorial * n.choose l) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 2 ^ m * (m.factorial * n.choose l) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le hl_lt.le))
      _ = 2 ^ m * m.factorial * n.choose l := (Nat.mul_assoc _ _ _).symm
  have hmain : 2 * (n : ℝ) ^ l ≤ 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) *
      ‖(Nat.choose n l : ℂ) * f ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (j - (l : ℤ))‖ := by
    rw [norm_mul, Complex.norm_natCast]
    have hch_r : (n : ℝ) ^ l ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) * (n.choose l : ℝ) := by
      exact_mod_cast hch_nat
    have hfj := htop (j - (l : ℤ)) (by omega) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hfj
      (show (0 : ℝ) ≤ 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) * (n.choose l : ℝ) by positivity)]
  have hrem : 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) *
      ‖∑ r ∈ Finset.range l,
        if h : i.1 + r < m then (Nat.choose n r : ℂ) * f ⟨i.1 + r, h⟩ (j - (r : ℤ)) else 0‖ ≤
      (n : ℝ) ^ l := by
    have hsum_le : ‖∑ r ∈ Finset.range l,
        if h : i.1 + r < m then (Nat.choose n r : ℂ) * f ⟨i.1 + r, h⟩ (j - (r : ℤ)) else 0‖ ≤
        (m : ℝ) * ((n : ℝ) ^ l * δ) := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) ^ l * δ) fun r hr ↦ ?_).trans ?_)
      · have hr_lt : r < l := Finset.mem_range.mp hr
        have hir : i.1 + r < m := by dsimp only [l] at hr_lt; omega
        have hlow_r := hlow ⟨i.1 + r, hir⟩ (by dsimp only [l] at hr_lt ⊢; omega) (j - (r : ℤ))
          (by omega) (by omega)
        have hch : (Nat.choose n r : ℝ) ≤ (n : ℝ) ^ l :=
          (by exact_mod_cast Nat.choose_le_pow n r : (Nat.choose n r : ℝ) ≤ (n : ℝ) ^ r).trans
            (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) hr_lt.le)
        simp only [hir, ↓reduceDIte, norm_mul, Complex.norm_natCast]
        exact mul_le_mul hch hlow_r.le (norm_nonneg _) (by positivity)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hlm : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hl_lt.le
        gcongr
    have hδ1 : (4 * (2 : ℝ) ^ m * (m : ℝ) * (m.factorial : ℝ)) * δ ≤ 1 := by
      have hp : (0 : ℝ) < 4 * (2 : ℝ) ^ m * (m : ℝ) * (m.factorial : ℝ) := by positivity
      exact (mul_le_mul_of_nonneg_left hδ_small hp.le).trans_eq (mul_one_div_cancel hp.ne')
    calc 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) * ‖∑ r ∈ Finset.range l,
            if h : i.1 + r < m then (Nat.choose n r : ℂ) * f ⟨i.1 + r, h⟩ (j - (r : ℤ)) else 0‖
        ≤ 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) * ((m : ℝ) * ((n : ℝ) ^ l * δ)) := by gcongr
      _ = ((4 * (2 : ℝ) ^ m * (m : ℝ) * (m.factorial : ℝ)) * δ) * (n : ℝ) ^ l := by ring
      _ ≤ 1 * (n : ℝ) ^ l := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = (n : ℝ) ^ l := one_mul _
  have htri := norm_sub_norm_le
    ((Nat.choose n l : ℂ) * f ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (j - (l : ℤ)))
    (-∑ r ∈ Finset.range l,
      if h : i.1 + r < m then (Nat.choose n r : ℂ) * f ⟨i.1 + r, h⟩ (j - (r : ℤ)) else 0)
  rw [sub_neg_eq_add, norm_neg, add_comm] at htri
  nlinarith [mul_le_mul_of_nonneg_left htri
    (show (0 : ℝ) ≤ 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) by positivity)]

private lemma extract_strictMono_of_bound (bound : ℕ → ℕ → Prop)
    (hclaim : ∀ K N : ℕ, ∃ n > N, bound K n) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧ ∀ K : ℕ, bound K (seq K) := by
  let seq : ℕ → ℕ := Nat.rec (Classical.choose (hclaim 0 0))
    (fun K prev ↦ Classical.choose (hclaim (K + 1) prev))
  have hmono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun K ↦ (Classical.choose_spec (hclaim (K + 1) (seq K))).1
  have hpos0 : 0 < seq 0 := (Classical.choose_spec (hclaim 0 0)).1
  refine ⟨seq, hmono, fun k ↦ lt_of_lt_of_le hpos0 (hmono.monotone (Nat.zero_le k)),
    fun K ↦ ?_⟩
  rcases K with _ | K <;> exact (Classical.choose_spec (hclaim _ _)).2

private lemma tendsto_zero_of_lt_one_div {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) {K₀ : ℕ}
    (hbd : ∀ k, K₀ ≤ k → f k < 1 / ((k + 1 : ℕ) : ℝ)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨max K₀ M, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn k)]
  exact (hbd k (le_of_max_le_left hk)).trans <| lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (le_of_max_le_right hk))) hM

/-- Diagonal subsequence extraction on the rooted strip $G_m$: if edge weights satisfy
`‖μ v‖ ≤ C * ‖μ u‖` (`0 < C`) along every directed edge `v → u` of `rootedStripDigraph m` and
`(n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, n k)‖ → 0` along a strictly increasing sequence `n`, then
there exists a strictly increasing sequence `p` of positive integers along which
`(p k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + p k)‖ → 0` for all `i : Fin m` and `j : ℕ`, proved under
standard Lean axioms. -/
theorem rootedStrip_diag_of_col_zero {m : ℕ} {μ : Fin m × ℕ → ℂ} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, (rootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖)
    {n : ℕ → ℕ} (hn_mono : StrictMono n)
    (hn_lim : ∀ i : Fin m,
      Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, n k)‖) Filter.atTop (nhds 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ k, 0 < p k) ∧ ∀ (i : Fin m) (j : ℕ),
      Filter.Tendsto (fun k ↦ (p k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + p k)‖)
        Filter.atTop (nhds 0) := by
  have hstep :
      ∀ (i : Fin m) (t : ℕ) {r : ℕ}, t ≤ r → ‖μ (i, r - t)‖ ≤ C ^ t * ‖μ (i, r)‖ := by
    intro i t; induction t with
    | zero => intro r _; simp
    | succ t ih =>
      intro r htr
      have hadj : (rootedStripDigraph m).Adj (i, r - (t + 1)) (i, r - t) := by
        rw [rootedStripDigraph_adj]; left; exact ⟨rfl, by omega⟩
      calc ‖μ (i, r - (t + 1))‖ ≤ C * ‖μ (i, r - t)‖ := hbdd _ _ hadj
        _ ≤ C * (C ^ t * ‖μ (i, r)‖) := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le htr)) hC.le
        _ = C ^ (t + 1) * ‖μ (i, r)‖ := by rw [← mul_assoc, ← pow_succ']
  have hshift_lim : ∀ (i : Fin m) (L : ℕ),
      Filter.Tendsto (fun k ↦ ((n k - L : ℕ) : ℝ) ^ (m - 1 - i.1) * ‖μ (i, n k - L)‖)
        Filter.atTop (nhds 0) := fun i L ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (hn_lim i).const_mul (C ^ L))
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((Filter.eventually_atTop.mpr ⟨L, fun k hk ↦ hk.trans (hn_mono.id_le k)⟩).mono
        fun k hLk ↦ by
          have hp : ((n k - L : ℕ) : ℝ) ^ (m - 1 - i.1) ≤ (n k : ℝ) ^ (m - 1 - i.1) := by
            gcongr; exact Nat.sub_le (n k) L
          exact (mul_le_mul hp (hstep i L hLk) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hclaim : ∀ K N : ℕ, ∃ q > N, ∀ (i : Fin m) (j : ℕ), j ≤ K →
      (q : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + q)‖ < 1 / ((K + 1 : ℕ) : ℝ) := by
    intro K N
    have hfin : ∀ L : ℕ, ∀ᶠ k in Filter.atTop, ∀ i : Fin m,
        ((n k - L : ℕ) : ℝ) ^ (m - 1 - i.1) * ‖μ (i, n k - L)‖ < 1 / ((K + 1 : ℕ) : ℝ) := fun L ↦
      Filter.eventually_all.mpr fun i ↦
        (Metric.tendsto_nhds.mp (hshift_lim i L) (1 / ((K + 1 : ℕ) : ℝ)) (by positivity)).mono
          fun k hk ↦ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    have hbig : ∀ᶠ k in Filter.atTop, N + K < n k :=
      Filter.eventually_atTop.mpr ⟨N + K + 1, fun k hk ↦ by
        have hnk : k ≤ n k := hn_mono.id_le k; omega⟩
    have hfinJ := (Filter.eventually_all_finset (Finset.range (K + 1))).mpr fun j _ ↦ hfin (K - j)
    obtain ⟨k, hk_big, hk_bd⟩ := (hbig.and hfinJ).exists
    refine ⟨n k - K, by omega, fun i j hjK ↦ ?_⟩
    rw [show j + (n k - K) = n k - (K - j) by omega]
    have hpow :
        ((n k - K : ℕ) : ℝ) ^ (m - 1 - i.1) ≤ ((n k - (K - j) : ℕ) : ℝ) ^ (m - 1 - i.1) := by
      gcongr; omega
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_lt
      (hk_bd j (Finset.mem_range.mpr (by omega)) i)
  obtain ⟨p, hp_mono, hp_pos, hp_bd⟩ := extract_strictMono_of_bound _ hclaim
  exact ⟨p, hp_mono, hp_pos, fun i j ↦
    tendsto_zero_of_lt_one_div (fun _ ↦ by positivity) fun k hjk ↦ hp_bd k i j hjk⟩

end StripEliminationAndDiagonal

/-! ### 3. Space-uniform Banach-space sufficiency and necessity engines -/

section StripAbstractEngines

private lemma squeeze_pow_tendsto_zero {n : ℕ → ℕ} (hn : StrictMono n) (a : ℕ) {g : ℕ → ℝ}
    (hg : ∀ k, 0 ≤ g k)
    (hlim : Filter.Tendsto (fun k ↦ (n k : ℝ) ^ a * g k) Filter.atTop (nhds 0)) :
    Filter.Tendsto g Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall hg)
    ((Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ hk.trans (hn.id_le k)⟩).mono fun k hk1 ↦
      le_mul_of_one_le_left (hg k) (one_le_pow₀ (by exact_mod_cast hk1)))

private noncomputable def stripRightInvMap {X J : Type*} [AddCommGroup X] [Module ℂ X]
    {m : ℕ} (basis : Fin m × J → X) (step : J → ℕ → J) (n : ℕ → ℕ) (k : ℕ) (y : X) : X := by
  classical
  exact if hy : y ∈ (Submodule.span ℂ (Set.range basis) : Set X) then
    let c := Classical.choose (Finsupp.mem_span_range_iff_exists_finsupp.mp hy)
    ∑ v ∈ c.support, c v • stripRightInvVec basis step (n k) v.1 v.2
  else 0

private lemma stripRightInvMap_tendsto {m : ℕ} {X J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : Fin m × J → ℂ}
    (basis : Fin m × J → X) (hnorm : ∀ v, ‖basis v‖ = ‖μ v‖)
    (step : J → ℕ → J) (hstep_zero : ∀ j : J, step j 0 = j)
    (hstep_add : ∀ (j : J) (a b : ℕ), step (step j a) b = step j (a + b)) {B : X →L[ℂ] X}
    (hBshift : ∀ (n : ℕ) (i : Fin m) (j : J),
      (B ^ n) (basis (i, step j n)) =
        ∑ l ∈ Finset.range (i.1 + 1), (Nat.choose n l : ℂ) • basis (⟨i.1 - l, by omega⟩, step j l))
    {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : ∀ (i : Fin m) (j : J),
      Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, step j (n k))‖)
        Filter.atTop (nhds 0))
    {y : X} (hy : y ∈ (Submodule.span ℂ (Set.range basis) : Set X)) :
    Filter.Tendsto (fun k ↦ stripRightInvMap basis step n k y) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (B ^ n k) (stripRightInvMap basis step n k y))
        Filter.atTop (nhds y) := by
  classical
  let c := Classical.choose (Finsupp.mem_span_range_iff_exists_finsupp.mp hy)
  have hc_spec : c.sum (fun v a ↦ a • basis v) = y :=
    Classical.choose_spec (Finsupp.mem_span_range_iff_exists_finsupp.mp hy)
  refine ⟨?_, ?_⟩
  · have hS_lim : Filter.Tendsto
        (fun k ↦ ∑ v ∈ c.support, c v • stripRightInvVec basis step (n k) v.1 v.2)
        Filter.atTop (nhds 0) := by
      rw [← Finset.sum_const_zero (s := c.support)]
      refine tendsto_finsetSum c.support fun v _ ↦ ?_
      have hnorm_lim : Filter.Tendsto
          (fun k ↦ ∑ d ∈ Finset.range (v.1.1 + 1),
            ((d + 1 : ℕ) : ℝ) ^ d * (n k : ℝ) ^ d *
              ‖μ (⟨v.1.1 - d, by omega⟩, step v.2 (d + n k))‖)
          Filter.atTop (nhds 0) := by
        rw [← Finset.sum_const_zero (s := Finset.range (v.1.1 + 1))]
        refine tendsto_finsetSum (Finset.range (v.1.1 + 1)) fun d hd ↦ ?_
        have hdv : d ≤ v.1.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have h1 : Filter.Tendsto
            (fun k ↦ (n k : ℝ) ^ (m - 1 - v.1.1) *
              ((n k : ℝ) ^ d * ‖μ (⟨v.1.1 - d, by omega⟩, step v.2 (d + n k))‖))
            Filter.atTop (nhds 0) :=
          (hlim ⟨v.1.1 - d, by omega⟩ (step v.2 d)).congr fun k ↦ by
            dsimp only
            rw [hstep_add, ← mul_assoc, ← pow_add,
              show m - 1 - v.1.1 + d = m - 1 - (v.1.1 - d) by omega]
        simpa only [mul_zero, mul_assoc] using (squeeze_pow_tendsto_zero hn (m - 1 - v.1.1)
          (fun _ ↦ by positivity) h1).const_mul (((d + 1 : ℕ) : ℝ) ^ d)
      simpa only [smul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
          (fun _ ↦ norm_nonneg _)
          (fun k ↦ norm_stripRightInvVec_le μ basis hnorm step (n k) v.1 v.2)).const_smul (c v)
    exact hS_lim.congr fun k ↦ by dsimp only [stripRightInvMap]; rw [dite_eq_left hy]
  · refine tendsto_const_nhds.congr fun k ↦ Eq.symm ?_
    dsimp only [stripRightInvMap]; rw [dite_eq_left hy, map_sum]
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hc_spec
    rw [map_smul, stripRightInvVec_pow basis step hstep_zero hstep_add hBshift (n k) v.1 v.2]

/-- Sufficiency engine on the rooted strip $G_m$: if `B` acts on a separable complex Banach space
`X` with dense vertex-indicator span, eventual nilpotence on each basis vector, and the binomial
shifted-basis action, then uniform column-shift weight decay along a strictly increasing sequence
`n` implies hypercyclicity of `B.prodMap B` under standard Lean axioms. -/
theorem rootedStrip_prodMap_of_lim
    {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {μ : Fin m × ℕ → ℂ} (basis : Fin m × ℕ → X)
    (hnorm : ∀ v, ‖basis v‖ = ‖μ v‖)
    (hDense : Dense (Submodule.span ℂ (Set.range basis) : Set X)) {B : X →L[ℂ] X}
    (hBzero : ∀ {n : ℕ} {i : Fin m} {j : ℕ}, i.1 + j + 1 ≤ n → (B ^ n) (basis (i, j)) = 0)
    (hBshift : ∀ (n : ℕ) (i : Fin m) (j : ℕ),
      (B ^ n) (basis (i, j + n)) =
        ∑ l ∈ Finset.range (i.1 + 1), (Nat.choose n l : ℂ) • basis (⟨i.1 - l, by omega⟩, j + l))
    {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : ∀ (i : Fin m) (j : ℕ),
      Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖)
        Filter.atTop (nhds 0)) :
    Dynamics.IsHypercyclic (B.prodMap B) := by
  classical
  have hS := fun {y : X} hy ↦ stripRightInvMap_tendsto basis hnorm (· + ·) Nat.add_zero
    (fun _ _ _ ↦ add_assoc _ _ _) hBshift hn hlim (y := y) hy
  refine isHypercyclic_prodMap_of_dense_tendsto_zero hDense hDense (n := n)
    (S := stripRightInvMap basis (· + ·) n) ?_ (fun _ hy ↦ (hS hy).1) (fun _ hy ↦ (hS hy).2)
  intro x hx
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ?_)
  let M : ℕ := c.support.sup fun v ↦ v.1.1 + v.2 + 1
  refine ⟨M, fun k hk ↦ Eq.symm ?_⟩
  have hnk : M ≤ n k := hk.trans (hn.id_le k)
  dsimp only; rw [Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun v hv ↦ by
    rw [map_smul,
      hBzero ((Finset.le_sup (f := fun w : Fin m × ℕ ↦ w.1.1 + w.2 + 1) hv).trans hnk), smul_zero]

/-- Sufficiency engine on the unrooted strip $\tilde{G}_m$: if `B` acts on a separable complex
Banach space `X` with dense vertex-indicator span and the binomial basis and shifted-basis actions,
then symmetric column-shift weight decay along a strictly increasing sequence `n` implies
hypercyclicity of `B.prodMap B` under standard Lean axioms. -/
theorem unrootedStrip_prodMap_of_lim
    {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {μ : Fin m × ℤ → ℂ} (basis : Fin m × ℤ → X)
    (hnorm : ∀ v, ‖basis v‖ = ‖μ v‖)
    (hDense : Dense (Submodule.span ℂ (Set.range basis) : Set X))
    {B : X →L[ℂ] X}
    (hBbasis : ∀ (n : ℕ) (i : Fin m) (j : ℤ),
      (B ^ n) (basis (i, j)) =
        ∑ l ∈ Finset.range (i.1 + 1),
          (Nat.choose n l : ℂ) • basis (⟨i.1 - l, by omega⟩, j + (l : ℤ) - (n : ℤ)))
    (hBshift : ∀ (n : ℕ) (i : Fin m) (j : ℤ),
      (B ^ n) (basis (i, j + (n : ℤ))) =
        ∑ l ∈ Finset.range (i.1 + 1),
          (Nat.choose n l : ℂ) • basis (⟨i.1 - l, by omega⟩, j + (l : ℤ)))
    {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : ∀ (i : Fin m) (j : ℤ),
      Filter.Tendsto
        (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖))
        Filter.atTop (nhds 0)) :
    Dynamics.IsHypercyclic (B.prodMap B) := by
  classical
  let step : ℤ → ℕ → ℤ := fun j t ↦ j + (t : ℤ)
  have hlim_plus : ∀ (i : Fin m) (j : ℤ),
      Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, step j (n k))‖)
        Filter.atTop (nhds 0) := fun i j ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim i j)
      (fun _ ↦ by positivity) fun _ ↦
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  have hS := fun {y : X} hy ↦ stripRightInvMap_tendsto basis hnorm step
    (fun _ ↦ by simp [step]) (fun _ _ _ ↦ by dsimp only [step]; push_cast; ring)
    hBshift hn hlim_plus (y := y) hy
  refine isHypercyclic_prodMap_of_dense_tendsto_zero hDense hDense (n := n)
    (S := stripRightInvMap basis step n) ?_ (fun _ hy ↦ (hS hy).1) (fun _ hy ↦ (hS hy).2)
  intro x hx
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hfun : (fun k ↦ (B ^ n k) (c.sum fun v a ↦ a • basis v)) =
      fun k ↦ ∑ v ∈ c.support, c v • (B ^ n k) (basis v) := funext fun _ ↦ by
    rw [Finsupp.sum, map_sum]; exact Finset.sum_congr rfl fun v _ ↦ map_smul _ _ _
  rw [hfun, ← Finset.sum_const_zero (s := c.support)]
  refine tendsto_finsetSum c.support fun v _ ↦ ?_
  have hnorm_lim : Filter.Tendsto
      (fun k ↦ ∑ l ∈ Finset.range (v.1.1 + 1),
        (n k : ℝ) ^ l * ‖μ (⟨v.1.1 - l, by omega⟩, v.2 + (l : ℤ) - (n k : ℤ))‖)
      Filter.atTop (nhds 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range (v.1.1 + 1))]
    refine tendsto_finsetSum (Finset.range (v.1.1 + 1)) fun l hl ↦ ?_
    have hlv : l ≤ v.1.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    refine squeeze_pow_tendsto_zero hn (m - 1 - v.1.1) (fun _ ↦ by positivity) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim ⟨v.1.1 - l, by omega⟩ (v.2 + (l : ℤ))) (fun _ ↦ by positivity) fun k ↦ by
        rw [← mul_assoc, ← pow_add, show m - 1 - v.1.1 + l = m - 1 - (v.1.1 - l) by omega]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  have hvec_lim : Filter.Tendsto (fun k ↦ (B ^ n k) (basis v)) Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hnorm_lim (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [hBbasis]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_smul, Complex.norm_natCast, hnorm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (n k) l) (norm_nonneg _)
  simpa only [smul_zero] using hvec_lim.const_smul (c v)

private lemma sum_range_choose_dite_eq {m n : ℕ} (hm : m ≤ n + 1) (i : Fin m)
    (g : ∀ r, i.1 + r < m → ℂ) :
    (∑ r ∈ Finset.range (m - i.1), if h : i.1 + r < m then g r h else 0) =
      ∑ r ∈ Finset.range (n + 1), if h : i.1 + r < m then g r h else 0 :=
  Finset.sum_subset (Finset.range_mono (Nat.le_trans (Nat.sub_le m i.1) hm)) fun r _ hr ↦ by
    rw [Finset.mem_range] at hr; exact dite_eq_right (by omega)

private lemma nontrivial_of_eval_basis {X V : Type*} [AddCommGroup X] (v₀ : V) (eval : X → V → ℂ)
    (basis : V → X) (heval_sub : ∀ f g v, eval (f - g) v = eval f v - eval g v)
    (heval_basis_self : ∀ v, eval (basis v) v = 1) : Nontrivial X :=
  ⟨⟨basis v₀, 0, fun heq ↦ by
    have h1 := congrArg (fun g : X ↦ eval g v₀) heq
    have h0 : eval (0 : X) v₀ = 0 := by
      have h := heval_sub (0 : X) 0 v₀; rw [sub_zero, sub_self] at h; exact h
    rw [heval_basis_self, h0] at h1; exact one_ne_zero h1⟩⟩

private lemma pow_shift_mul_lt_of_le {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) (i : Fin m)
    {a z ε : ℝ} (hz : 0 ≤ z) (ha : (n : ℝ) ^ (m - 1 - i.1) ≤ 2 * (m.factorial : ℝ) * a)
    (haz : a * z < ε) :
    ((n + (m - 1) : ℕ) : ℝ) ^ (m - 1 - i.1) * z < (2 * (2 : ℝ) ^ m * (m.factorial : ℝ)) * ε := by
  have hpow_le : ((n + (m - 1) : ℕ) : ℝ) ^ (m - 1 - i.1) ≤
      (2 : ℝ) ^ m * (n : ℝ) ^ (m - 1 - i.1) := by
    have hnm : n + (m - 1) ≤ 2 * n := by omega
    have h2m : 2 ^ (m - 1 - i.1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (Nat.pow_le_pow_left hnm (m - 1 - i.1)).trans
      (by rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ h2m)
  calc ((n + (m - 1) : ℕ) : ℝ) ^ (m - 1 - i.1) * z
      ≤ (2 : ℝ) ^ m * ((n : ℝ) ^ (m - 1 - i.1) * z) := by
        nlinarith [mul_le_mul_of_nonneg_right hpow_le hz]
    _ ≤ (2 : ℝ) ^ m * (2 * (m.factorial : ℝ) * (a * z)) := by
        nlinarith [mul_le_mul_of_nonneg_right ha hz, show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
    _ < (2 * (2 : ℝ) ^ m * (m.factorial : ℝ)) * ε := by
        have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
        nlinarith

private lemma top_row_pow_eq {m n : ℕ} (hm : 0 < m) (g : Fin m → ℕ → ℂ) :
    (∑ l ∈ Finset.range (n + 1),
      if h : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).1 + l < m then
        (Nat.choose n l : ℂ) * g ⟨(⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).1 + l, h⟩ l
      else 0) = g ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 0 := by
  dsimp only
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun x _ ↦ dite_eq_right (by omega),
    zero_add, dite_eq_left (by omega : m - 1 + 0 < m), Nat.choose_zero_right, Nat.cast_one, one_mul]
  exact congrArg (fun idx : Fin m ↦ g idx 0) (Fin.ext (Nat.add_zero _))

private lemma eval_sum_top_basis {m : ℕ} {X J : Type*} [AddCommGroup X] (hm : 0 < m)
    (eval : X → Fin m × J → ℂ) (basis : Fin m × J → X)
    (heval_sum : ∀ (s : Finset J) (g : J → X) (v : Fin m × J),
      eval (∑ x ∈ s, g x) v = ∑ x ∈ s, eval (g x) v)
    (heval_self : ∀ v, eval (basis v) v = 1)
    (heval_ne : ∀ {v w}, w ≠ v → eval (basis v) w = 0) (cols : Finset J) :
    let top : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    let tgt : X := ∑ c ∈ cols, basis (top, c)
    (∀ c ∈ cols, eval tgt (top, c) = 1) ∧
      (∀ (i : Fin m), i.1 + 1 < m → ∀ c : J, eval tgt (i, c) = 0) ∧
      (∀ (i : Fin m) (c : J), c ∉ cols → eval tgt (i, c) = 0) := by
  refine ⟨fun c hc ↦ ?_, fun i hi c ↦ ?_, fun i c hc ↦ ?_⟩
  · rw [heval_sum cols _ _, Finset.sum_eq_single c
      (fun c' _ hc' ↦ heval_ne (fun heq ↦ hc' (congrArg Prod.snd heq).symm))
      (fun hnot ↦ absurd hc hnot)]
    exact heval_self _
  · rw [heval_sum cols _ _]; refine Finset.sum_eq_zero fun _ _ ↦ heval_ne fun heq ↦ ?_
    have : i.1 = m - 1 := congrArg (fun p : Fin m × J ↦ p.1.1) heq; omega
  · rw [heval_sum cols _ _]; refine Finset.sum_eq_zero fun c' hc' ↦ heval_ne fun heq ↦ ?_
    have hc_eq : c = c' := congrArg Prod.snd heq; exact hc (hc_eq ▸ hc')

/-- Necessity engine on the rooted strip $G_m$: if a continuous linear operator `B` on a complex
normed space `X` satisfies the rooted-strip binomial iterate formula with coordinate evaluation
bounded against nowhere-zero weights `μ`, then hypercyclicity of `B` yields a strictly increasing
sequence `n` of positive integers along which `(n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖ → 0`
for all `i : Fin m` and `j : ℕ`, proved under standard Lean axioms. -/
theorem rootedStrip_lim_of_isHypercyclic
    {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {μ : Fin m × ℕ → ℂ} (hμ : ∀ v, μ v ≠ 0)
    (eval : X → Fin m × ℕ → ℂ) (basis : Fin m × ℕ → X)
    (heval_sub : ∀ f g v, eval (f - g) v = eval f v - eval g v)
    (heval_sum : ∀ (s : Finset ℕ) (g : ℕ → X) (v : Fin m × ℕ),
      eval (∑ x ∈ s, g x) v = ∑ x ∈ s, eval (g x) v)
    (heval_basis_self : ∀ v, eval (basis v) v = 1)
    (heval_basis_ne : ∀ {v w}, w ≠ v → eval (basis v) w = 0)
    (hnorm_mul_le : ∀ f v, ‖μ v * eval f v‖ ≤ ‖f‖)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (i : Fin m) (j : ℕ),
      eval ((B ^ n) f) (i, j) =
        ∑ l ∈ Finset.range (n + 1),
          if h : i.1 + l < m then
            (Nat.choose n l : ℂ) * eval f (⟨i.1 + l, h⟩, j + (n - l))
          else 0)
    (hB_hyp : Dynamics.IsHypercyclic B) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℕ),
      Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖)
        Filter.atTop (nhds 0) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Nat.succ, fun _ _ h ↦ Nat.succ_lt_succ h, Nat.succ_pos, fun i ↦ i.elim0⟩
  · have hnorm_div : ∀ f v, ‖eval f v‖ ≤ ‖f‖ / ‖μ v‖ := fun f v ↦ by
      rw [le_div_iff₀' (norm_pos_iff.mpr (hμ v)), ← norm_mul]; exact hnorm_mul_le f v
    have hclaim : ∀ (K N : ℕ), ∃ n > N, ∀ (i : Fin m) (j : ℕ), j < K →
        (n : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n)‖ < 1 / ((K + 1 : ℕ) : ℝ) := by
      intro K N
      let top : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      let cols : Finset ℕ := Finset.range (K + m)
      let F : Finset (Fin m × ℕ) := (Finset.univ : Finset (Fin m)).product cols
      have hF_ne : F.Nonempty := ⟨(⟨0, hm⟩, 0), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩⟩
      let ε : ℝ := min (1 / (2 * ((m + 1 : ℝ) ^ m * (m.factorial : ℝ))))
        (1 / (2 * (2 : ℝ) ^ m * (m.factorial : ℝ) * ((K + 1 : ℕ) : ℝ)))
      have hε_pos : 0 < ε := by positivity
      let mMin : ℝ := F.inf' hF_ne fun v ↦ ‖μ v‖
      have hmMin_pos : 0 < mMin :=
        (Finset.lt_inf'_iff hF_ne).mpr fun v _ ↦ norm_pos_iff.mpr (hμ v)
      let tgt : X := ∑ j ∈ cols, basis (top, j)
      obtain ⟨htgt_top, htgt_low, _⟩ :=
        eval_sum_top_basis hm eval basis heval_sum heval_basis_self heval_basis_ne cols
      have := nontrivial_of_eval_basis (⟨0, hm⟩, (0 : ℕ)) eval basis heval_sub heval_basis_self
      obtain ⟨n, hn_gt, f, hfU, hfV⟩ := exists_large_iterate_mem_of_isHypercyclic hB_hyp
        Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε_pos⟩ Metric.isOpen_ball
        ⟨tgt, Metric.mem_ball_self (mul_pos hε_pos hmMin_pos)⟩ (max N (2 * m + 1))
      rw [Metric.mem_ball, dist_zero_right] at hfU; rw [Metric.mem_ball, dist_eq_norm] at hfV
      have hn_big : 2 * m + 1 < n := (le_max_right N _).trans_lt hn_gt
      have hdiv_lt : ∀ (v : Fin m × ℕ), v ∈ F → ‖eval ((B ^ n) f - tgt) v‖ < ε := fun v hv ↦
        (hnorm_div _ v).trans_lt <| (div_lt_iff₀ (norm_pos_iff.mpr (hμ v))).mpr <|
          hfV.trans_le (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hv) hε_pos.le)
      have helim := strip_forward_elim_lower (K := K + m) hm (by omega : m ≤ n) hε_pos
        (min_le_left _ _) (fun i k ↦ eval f (i, k))
        (fun k hk ↦ by
          have hc : k ∈ cols := Finset.mem_range.mpr hk
          have hlt := hdiv_lt (top, k) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hc⟩)
          rw [heval_sub, hBpow,
            top_row_pow_eq hm (fun idx l ↦ eval f (idx, k + (n - l))), htgt_top k hc] at hlt
          simpa using hlt)
        (fun i hi k hk ↦ by
          have hlt := hdiv_lt (i, k)
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hk⟩)
          rwa [heval_sub, htgt_low i hi k, sub_zero, hBpow,
            ← sum_range_choose_dite_eq (by omega)] at hlt)
      refine ⟨n + (m - 1), by omega, fun i j hjK ↦ ?_⟩
      have hlow_f := helim i (j + (m - 1)) (by omega) (by omega)
      rw [show j + (m - 1) + n = j + (n + (m - 1)) by omega] at hlow_f
      let v : Fin m × ℕ := (i, j + (n + (m - 1)))
      have hf_lt : ‖eval f v‖ * ‖μ v‖ < ε := by
        rw [mul_comm, ← norm_mul]; exact (hnorm_mul_le f v).trans_lt hfU
      have hC_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
      have hK_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      exact (pow_shift_mul_lt_of_le hm (by omega : m ≤ n) i (norm_nonneg _) hlow_f hf_lt).trans_le
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq <| by
          field_simp [hC_pos.ne', hK_pos.ne'])
    obtain ⟨seq, hseq_mono, hseq_pos, hseq_bd⟩ := extract_strictMono_of_bound _ hclaim
    exact ⟨seq, hseq_mono, hseq_pos, fun i j ↦
      tendsto_zero_of_lt_one_div (K₀ := j + 1) (fun _ ↦ by positivity) fun k hjk ↦
        hseq_bd k i j hjk⟩

/-- Necessity engine on the unrooted strip $\tilde{G}_m$: if a continuous linear operator `B` on a
complex normed space `X` satisfies the unrooted-strip binomial iterate formula with coordinate
evaluation bounded against nowhere-zero weights `μ`, then hypercyclicity of `B` yields a strictly
increasing sequence `n` of positive integers along which
`(n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖) → 0` for all
`i : Fin m` and `j : ℤ`, proved under standard Lean axioms. -/
theorem unrootedStrip_lim_of_isHypercyclic
    {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {μ : Fin m × ℤ → ℂ} (hμ : ∀ v, μ v ≠ 0)
    (eval : X → Fin m × ℤ → ℂ) (basis : Fin m × ℤ → X)
    (heval_sub : ∀ f g v, eval (f - g) v = eval f v - eval g v)
    (heval_sum : ∀ (s : Finset ℤ) (g : ℤ → X) (v : Fin m × ℤ),
      eval (∑ x ∈ s, g x) v = ∑ x ∈ s, eval (g x) v)
    (heval_basis_self : ∀ v, eval (basis v) v = 1)
    (heval_basis_ne : ∀ {v w}, w ≠ v → eval (basis v) w = 0)
    (hnorm_mul_le : ∀ f v, ‖μ v * eval f v‖ ≤ ‖f‖)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (i : Fin m) (j : ℤ),
      eval ((B ^ n) f) (i, j) =
        ∑ l ∈ Finset.range (n + 1),
          if h : i.1 + l < m then
            (Nat.choose n l : ℂ) * eval f (⟨i.1 + l, h⟩, j + ((n - l : ℕ) : ℤ))
          else 0)
    (hB_hyp : Dynamics.IsHypercyclic B) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℤ),
      Filter.Tendsto
        (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖))
        Filter.atTop (nhds 0) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Nat.succ, fun _ _ h ↦ Nat.succ_lt_succ h, Nat.succ_pos, fun i ↦ i.elim0⟩
  · have hnorm_div : ∀ f v, ‖eval f v‖ ≤ ‖f‖ / ‖μ v‖ := fun f v ↦ by
      rw [le_div_iff₀' (norm_pos_iff.mpr (hμ v)), ← norm_mul]; exact hnorm_mul_le f v
    let MB : ℝ := ‖B ^ (m - 1)‖ + 1
    have hMB_ge1 : 1 ≤ MB := by dsimp only [MB]; linarith [norm_nonneg (B ^ (m - 1))]
    have hclaim : ∀ (K N : ℕ), ∃ n > N,
        ∀ (i : Fin m) (j : ℤ), -(K : ℤ) ≤ j → j ≤ (K : ℤ) →
          (n : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n : ℤ))‖ + ‖μ (i, j - (n : ℤ))‖) <
            1 / ((K + 1 : ℕ) : ℝ) := by
      intro K N
      let top : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      let j₀ : ℤ := -((K + m : ℕ) : ℤ)
      let L : ℕ := 2 * K + 2 * m + 1
      let cols : Finset ℤ := Finset.Ico j₀ (j₀ + (L : ℤ))
      have hcols_iff : ∀ c : ℤ, c ∈ cols ↔ -(K + m : ℤ) ≤ c ∧ c ≤ (K + m : ℤ) := fun c ↦ by
        simp only [cols, Finset.mem_Ico, j₀, L]; omega
      let F : Finset (Fin m × ℤ) := (Finset.univ : Finset (Fin m)).product cols
      have hF_ne : F.Nonempty := ⟨(⟨0, hm⟩, 0), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, (hcols_iff 0).mpr ⟨by omega, by omega⟩⟩⟩
      let C₄ : ℝ := 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) * MB
      have hC₄_pos : 0 < C₄ := by positivity
      let ε : ℝ := min (1 / (2 * ((m + 1 : ℝ) ^ m * (m.factorial : ℝ))))
        (min (1 / (4 * (2 : ℝ) ^ m * (m : ℝ) * (m.factorial : ℝ)))
          (min (1 / (C₄ * (2 * ((K + 1 : ℕ) : ℝ)))) (1 / 2)))
      have hε_pos : 0 < ε := by positivity
      let mMin : ℝ := F.inf' hF_ne fun v ↦ ‖μ v‖
      have hmMin_pos : 0 < mMin :=
        (Finset.lt_inf'_iff hF_ne).mpr fun v _ ↦ norm_pos_iff.mpr (hμ v)
      let tgt : X := ∑ c ∈ cols, basis (top, c)
      obtain ⟨htgt_top, htgt_low, htgt_out⟩ :=
        eval_sum_top_basis hm eval basis heval_sum heval_basis_self heval_basis_ne cols
      have := nontrivial_of_eval_basis (⟨0, hm⟩, (0 : ℤ)) eval basis heval_sub heval_basis_self
      let r : ℝ := ε * min 1 mMin
      have hr_pos : 0 < r := mul_pos hε_pos (lt_min one_pos hmMin_pos)
      obtain ⟨n, hn_gt, f, hfU, hfV⟩ := exists_large_iterate_mem_of_isHypercyclic hB_hyp
        Metric.isOpen_ball ⟨tgt, Metric.mem_ball_self hr_pos⟩
        Metric.isOpen_ball ⟨tgt, Metric.mem_ball_self hr_pos⟩ (max N (2 * K + 2 * m + 3))
      rw [Metric.mem_ball, dist_eq_norm] at hfU hfV
      have hn_big : 2 * K + 2 * m + 3 < n := (le_max_right N _).trans_lt hn_gt
      have hfU_le : ‖f - tgt‖ < ε :=
        hfU.trans_le (mul_le_of_le_one_right hε_pos.le (min_le_left _ _))
      have hfV_le : ‖(B ^ n) f - tgt‖ < ε :=
        hfV.trans_le (mul_le_of_le_one_right hε_pos.le (min_le_left _ _))
      have hdiv_lt : ∀ (w : X), ‖w‖ < r → ∀ (v : Fin m × ℤ), v ∈ F → ‖eval w v‖ < ε :=
        fun w hw v hv ↦ (hnorm_div w v).trans_lt <| (div_lt_iff₀ (norm_pos_iff.mpr (hμ v))).mpr <|
          hw.trans_le <| mul_le_mul_of_nonneg_left
            ((min_le_right 1 mMin).trans (Finset.inf'_le _ hv)) hε_pos.le
      have helim := strip_forward_elim_lower (K := L) hm (by omega : m ≤ n) hε_pos
        (min_le_left _ _) (fun i k ↦ eval f (i, j₀ + (k : ℤ)))
        (fun k hk ↦ by
          have hc : j₀ + (k : ℤ) ∈ cols := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hlt := hdiv_lt ((B ^ n) f - tgt) hfV (top, j₀ + (k : ℤ))
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, hc⟩)
          rw [heval_sub, hBpow,
            top_row_pow_eq hm (fun idx l ↦ eval f (idx, j₀ + (k : ℤ) + ((n - l : ℕ) : ℤ))),
            htgt_top _ hc] at hlt
          simpa only [Nat.sub_zero, Nat.cast_add, add_assoc] using hlt)
        (fun i hi k hk ↦ by
          have hc : j₀ + (k : ℤ) ∈ cols := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hlt := hdiv_lt ((B ^ n) f - tgt) hfV (i, j₀ + (k : ℤ))
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, hc⟩)
          rw [heval_sub, htgt_low i hi _, sub_zero, hBpow,
            ← sum_range_choose_dite_eq (by omega)] at hlt
          simpa only [Nat.cast_add, add_assoc] using hlt)
      let n' : ℕ := n + (m - 1)
      have hbwd := strip_backward_sum_lower (j₀ := j₀) (K := L) hm (show 2 * m ≤ n' by omega)
        hε_pos ((min_le_right _ _).trans (min_le_left _ _)) (fun i c ↦ eval f (i, c))
        (fun c hc₁ hc₂ ↦ by
          have hc : c ∈ cols := Finset.mem_Ico.mpr ⟨hc₁, hc₂⟩
          have hlt := hdiv_lt (f - tgt) hfU (top, c)
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, hc⟩)
          rw [heval_sub, htgt_top c hc] at hlt
          have hε_half : ε ≤ 1 / 2 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have htri := norm_sub_norm_le (1 : ℂ) (eval f (top, c))
          rw [norm_one, norm_sub_rev] at htri; linarith)
        (fun i hi c hc₁ hc₂ ↦ by
          have hlt := hdiv_lt (f - tgt) hfU (i, c)
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨hc₁, hc₂⟩⟩)
          rwa [heval_sub, htgt_low i hi c, sub_zero] at hlt)
      have hε_fin : C₄ * ε ≤ 1 / (2 * ((K + 1 : ℕ) : ℝ)) :=
        (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          hC₄_pos.le).trans_eq <| by
            have hk0 : (2 * ((K + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
            have hc0 : C₄ ≠ 0 := hC₄_pos.ne'
            field_simp [hc0, hk0]
      refine ⟨n', by omega, fun i j hj₁ hj₂ ↦ ?_⟩
      have hplus :
          (n' : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + (n' : ℤ))‖ < 1 / (2 * ((K + 1 : ℕ) : ℝ)) := by
        let k₀ : ℕ := (j - j₀).toNat + (m - 1)
        have hlow_f := helim i k₀ (by dsimp only [k₀]; omega) (by dsimp only [k₀, j₀, L]; omega)
        rw [show j₀ + ((k₀ + n : ℕ) : ℤ) = j + (n' : ℤ) by dsimp only [k₀, j₀, n']; omega]
          at hlow_f
        have hnot_col : j + (n' : ℤ) ∉ cols := by rw [hcols_iff]; omega
        have hf_lt : ‖eval f (i, j + (n' : ℤ))‖ * ‖μ (i, j + (n' : ℤ))‖ < ε := by
          rw [mul_comm, ← norm_mul,
            show eval f (i, j + (n' : ℤ)) = eval (f - tgt) (i, j + (n' : ℤ)) by
              rw [heval_sub, htgt_out i (j + (n' : ℤ)) hnot_col, sub_zero]]
          exact (hnorm_mul_le (f - tgt) (i, j + (n' : ℤ))).trans_lt hfU_le
        have hfac_ge : 2 * (2 : ℝ) ^ m * (m.factorial : ℝ) ≤ C₄ := by
          dsimp only [C₄]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
          nlinarith
        exact (pow_shift_mul_lt_of_le hm (by omega : m ≤ n) i (norm_nonneg _) hlow_f
          hf_lt).trans_le ((mul_le_mul_of_nonneg_right hfac_ge hε_pos.le).trans hε_fin)
      have hminus :
          (n' : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j - (n' : ℤ))‖ < 1 / (2 * ((K + 1 : ℕ) : ℝ)) := by
        have hbwd_ij := hbwd i j (by dsimp only [j₀]; omega) (by dsimp only [j₀, L]; omega)
        have hbpow_eq :
            (∑ r ∈ Finset.range (m - i.1),
              if h : i.1 + r < m then
                (Nat.choose n' r : ℂ) * eval f (⟨i.1 + r, h⟩, j - (r : ℤ))
              else 0) = eval ((B ^ n') f) (i, j - (n' : ℤ)) := by
          rw [hBpow, sum_range_choose_dite_eq (n := n') (by omega)]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrn' : r ≤ n' := by rw [Finset.mem_range] at hr; omega
          by_cases hrm : i.1 + r < m
          · simp [hrm, show (j - (n' : ℤ)) + ((n' - r : ℕ) : ℤ) = j - (r : ℤ) by omega]
          · simp [hrm]
        rw [hbpow_eq] at hbwd_ij
        have htgt_zero : eval ((B ^ (m - 1)) tgt) (i, j - (n' : ℤ)) = 0 := by
          rw [hBpow, show (m - 1) + 1 = m by omega]
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlm : l < m := Finset.mem_range.mp hl
          split_ifs with hil
          · rw [htgt_out _ _ (by rw [hcols_iff]; omega), mul_zero]
          · rfl
        have hmu_lt :
            ‖μ (i, j - (n' : ℤ))‖ * ‖eval ((B ^ n') f) (i, j - (n' : ℤ))‖ < MB * ε := by
          have hpow_split : (B ^ n') f = (B ^ (m - 1)) ((B ^ n) f) := by
            rw [show n' = (m - 1) + n by omega, pow_add, mul_apply_eq_comp]
          have heval_shift : eval ((B ^ n') f) (i, j - (n' : ℤ)) =
              eval ((B ^ (m - 1)) ((B ^ n) f - tgt)) (i, j - (n' : ℤ)) := by
            rw [map_sub, heval_sub, htgt_zero, sub_zero, ← hpow_split]
          rw [heval_shift, ← norm_mul]
          exact ((hnorm_mul_le _ _).trans ((B ^ (m - 1)).le_opNorm _)).trans_lt <|
            (mul_le_mul_of_nonneg_right (by dsimp only [MB]; linarith) (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left hfV_le (by positivity))
        have hc4 : (0 : ℝ) < 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
        calc (n' : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j - (n' : ℤ))‖
            ≤ 4 * (2 : ℝ) ^ m * (m.factorial : ℝ) *
                (‖μ (i, j - (n' : ℤ))‖ * ‖eval ((B ^ n') f) (i, j - (n' : ℤ))‖) := by
              nlinarith [mul_le_mul_of_nonneg_right hbwd_ij (norm_nonneg (μ (i, j - (n' : ℤ))))]
          _ < C₄ * ε := by dsimp only [C₄]; nlinarith
          _ ≤ 1 / (2 * ((K + 1 : ℕ) : ℝ)) := hε_fin
      calc (n' : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n' : ℤ))‖ + ‖μ (i, j - (n' : ℤ))‖)
          = (n' : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + (n' : ℤ))‖ +
              (n' : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j - (n' : ℤ))‖ := mul_add _ _ _
        _ < 1 / (2 * ((K + 1 : ℕ) : ℝ)) + 1 / (2 * ((K + 1 : ℕ) : ℝ)) :=
            add_lt_add hplus hminus
        _ = 1 / ((K + 1 : ℕ) : ℝ) := by ring
    obtain ⟨seq, hseq_mono, hseq_pos, hseq_bd⟩ := extract_strictMono_of_bound _ hclaim
    exact ⟨seq, hseq_mono, hseq_pos, fun i j ↦
      tendsto_zero_of_lt_one_div (K₀ := j.natAbs) (fun _ ↦ by positivity) fun k hjk ↦
        hseq_bd k i j (by omega) (by omega)⟩

end StripAbstractEngines

end Papers.arxiv_2312_13934
