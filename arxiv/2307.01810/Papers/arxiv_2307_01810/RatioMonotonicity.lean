module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Papers.arxiv_2307_01810.KeyRatio

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Monotonicity of $r_{n,k}(x)$ and Lemma 2(d–e)

This module formalizes parts (d) and (e) of Lemma 2 of Isaac M. Sonin
(`arXiv:2307.01810v1`, Sections 3.2 and 6.2), together with Case-1 disproofs and sharp repairs
for the two parameter-sign slips in the source preprint:

- **Ultra-log-concavity and strict log-concavity of `keyPoly`**:
  `keyPoly_hasUltraLogConcaveCoeffsAt` via `PaperLib`'s
  `Polynomial.hasUltraLogConcaveCoeffsAt_prod_linear`, strict log-concavity
  (`keyPoly_strict_logConcave`), and strict ultra-log-concavity for $k \ge 1$, $m \ge 1$,
  $d > 0$, $d \ne 1$ (`keyPoly_strict_ulc`).
- **Lemma 2(d) (`main.tex:870`)**: $r_{n,n-1}(x) = c$ (`lem2_keyRatio_eq_testQuality`), literal
  disproof of unconditioned decrease in $n$ when $a + b < 1$ (`lem2_d_literal_disproof`), and the
  sharp trichotomy in $n$: strictly decreasing when $a + b > 1$ (`lem2_d_strictAnti_in_n`),
  constant $1$ when $a + b = 1$ (`lem2_d_eq_one_in_n`), and strictly increasing when $a + b < 1$
  (`lem2_d_strictMono_in_n`).
- **Lemma 2(e) (`main.tex:872, 1311`)**: literal disproof of decrease in $c$
  (`lem2_e_c_literal_disproof`), strict **increase** in $c$ (`lem2_e_strictMono_in_c`), and
  monotonicity / strict increase in $x$ for $1 \le k < n - 1$ (`lem2_e_mono_in_x`,
  `lem2_e_strictMono_in_x`, proved under standard Lean axioms via strict ultra-log-concavity).
- **Remark 3 (`\label{Rem3}`, `main.tex:946-950`)**: linear balance
  $x p^-(x) + (n - x) p^+(x) = n - k$ (`rem3_sum_pMinus_pPlus`), explicit formula
  $p^+(x) = (n - k) / (n + x (r(x) - 1))$ (`rem3_pPlus_eq_inv_linear`), and strict decrease of
  both $p^-(x)$ and $p^+(x)$ with $x$ when $a + b > 1$ (`rem3_pMinus_strictAnti_in_x`,
  `rem3_pPlus_strictAnti_in_x`).

## Main declarations

- `Papers.arxiv_2307_01810.lem2_keyRatio_eq_testQuality`.
- `Papers.arxiv_2307_01810.lem2_d_literal_disproof`,
  `Papers.arxiv_2307_01810.lem2_d_strictAnti_in_n`,
  `Papers.arxiv_2307_01810.lem2_d_strictMono_in_n`,
  `Papers.arxiv_2307_01810.lem2_d_eq_one_in_n`.
- `Papers.arxiv_2307_01810.lem2_e_c_literal_disproof`,
  `Papers.arxiv_2307_01810.lem2_e_strictMono_in_c`,
  `Papers.arxiv_2307_01810.lem2_e_strictMono_in_x`,
  `Papers.arxiv_2307_01810.lem2_e_mono_in_x`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Lemma 2(d) (`\label{Lem2}`, `main.tex:870, 1315-1316`): `lem2_keyRatio_eq_testQuality`,
  `lem2_d_literal_disproof`, `lem2_d_strictAnti_in_n`, `lem2_d_strictMono_in_n`,
  `lem2_d_eq_one_in_n`.
- Lemma 2(e) (`\label{Lem2}`, `main.tex:872, 1311`): `lem2_e_c_literal_disproof`,
  `lem2_e_strictMono_in_c`, `lem2_e_strictMono_in_x`, `lem2_e_mono_in_x`.

## Formalization Notes

1. In Lemma 2(d) (`main.tex:870`), $r_{n,k}(x)$ is claimed to decrease in $n$ for all
   $a, b \in (0, 1)$; this holds iff $a + b > 1$ ($c > 1$), whereas $r_{n,k}(x)$ is constant $1$
   when $a + b = 1$ and strictly increasing in $n$ when $a + b < 1$ ($0 < c < 1$). Counterexample:
   `lem2_d_literal_disproof` ($k = 1, x = 1, a = b = 1/3$, $r_{2,1}(1) = 1/4 < 2/5 = r_{3,1}(1)$).
2. In Lemma 2(e) (`main.tex:872, 1311`), $r_{n,k}(x)$ is claimed to be decreasing in $c$; in fact
   $r_{n,k}(x)$ is strictly **increasing** in $c > 0$. Counterexample: `lem2_e_c_literal_disproof`
   ($n = 3, k = 1, x = 1$, $r_{3,1}(1 \mid 1/2, 1/2) = 1 < 8/5 = r_{3,1}(1 \mid 2/3, 2/3)$).
-/

public section

open scoped BigOperators

open Polynomial

namespace Papers.arxiv_2307_01810

section StrictULCForKeyPoly

private lemma keyPoly_eq_prod_linear (k m : ℕ) (d : ℝ) :
    keyPoly k m d =
      ∏ s : Fin (k + m), (C (if s.1 < k then d else 1) * X + C 1) := by
  let u : Fin (k + m) → ℝ := fun s ↦ if s.1 < k then d else 1
  have hsplit : ∏ s : Fin (k + m), (C (u s) * X + C (1 : ℝ)) =
      (∏ s : Fin k, (C (u (Fin.castAdd m s)) * X + C 1)) *
        (∏ s : Fin m, (C (u (Fin.natAdd k s)) * X + C 1)) :=
    Fin.prod_univ_add (fun s : Fin (k + m) ↦ C (u s) * X + C 1)
  have hp1 : ∏ s : Fin k, (C (u (Fin.castAdd m s)) * X + C (1 : ℝ)) = (C d * X + 1) ^ k := by
    have heq : ∀ s : Fin k, C (u (Fin.castAdd m s)) * X + C (1 : ℝ) = C d * X + 1 := by
      intro s
      simp only [u, Fin.val_castAdd, s.2, ↓reduceIte, C_1]
    simp_rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hp2 : ∏ s : Fin m, (C (u (Fin.natAdd k s)) * X + C (1 : ℝ)) = (X + 1) ^ m := by
    have heq : ∀ s : Fin m, C (u (Fin.natAdd k s)) * X + C (1 : ℝ) = X + 1 := by
      intro s
      have hnot : ¬ k + s.1 < k := by omega
      simp only [u, Fin.val_natAdd, hnot, ↓reduceIte, C_1, one_mul]
    simp_rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [keyPoly_def, hsplit, hp1, hp2]

lemma keyPoly_hasUltraLogConcaveCoeffsAt (k m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    (keyPoly k m d).HasUltraLogConcaveCoeffsAt (k + m) := by
  rw [keyPoly_eq_prod_linear]
  exact Polynomial.hasUltraLogConcaveCoeffsAt_prod_linear (k + m)
    (fun s ↦ if s.1 < k then d else 1) (fun _ ↦ 1)
    (fun s ↦ by split_ifs <;> [exact hd; exact zero_le_one]) (fun _ ↦ zero_le_one)

lemma keyPoly_ulc_cleared (k m : ℕ) {d : ℝ} (hd : 0 ≤ d) {j : ℕ} (hj : j + 2 ≤ k + m) :
    ((j + 2 : ℝ) * (k + m - j : ℕ)) *
        ((keyPoly k m d).coeff j * (keyPoly k m d).coeff (j + 2)) ≤
      ((j + 1 : ℝ) * (k + m - j - 1 : ℕ)) * ((keyPoly k m d).coeff (j + 1) ^ 2) :=
  (isUltraLogConcaveFin_iff_cleared (R := ℝ)).mp
    (keyPoly_hasUltraLogConcaveCoeffsAt k m hd).2.2.2 j hj

private lemma keyPoly_strict_logConcave (k m : ℕ) {d : ℝ} (hd : 0 < d) {x : ℕ}
    (hx1 : 1 ≤ x) (hx : x ≤ k + m + 1) (hkm : 1 ≤ k + m) :
    (if 2 ≤ x then (keyPoly k m d).coeff (x - 2) else 0) * (keyPoly k m d).coeff x <
      (keyPoly k m d).coeff (x - 1) ^ 2 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx2
  · simp only [Nat.reduceLeDiff, ↓reduceIte, zero_mul, Nat.sub_self]
    exact pow_pos (keyPoly_coeff_pos hd (by omega)) 2
  · rcases eq_or_lt_of_le hx with htop | hx_le
    · have hdeg : (keyPoly k m d).degree ≤ ((k + m : ℕ) : WithBot ℕ) :=
        (keyPoly_hasUltraLogConcaveCoeffsAt k m hd.le).1
      have hlt_deg : (keyPoly k m d).degree < (x : WithBot ℕ) :=
        hdeg.trans_lt (WithBot.coe_lt_coe.mpr (by omega : k + m < x))
      have hx0 : (keyPoly k m d).coeff x = 0 := coeff_eq_zero_of_degree_lt hlt_deg
      rw [hx0, mul_zero]
      exact pow_pos (keyPoly_coeff_pos hd (by omega)) 2
    · have hj : (x - 2) + 2 ≤ k + m := by omega
      have hulc := keyPoly_ulc_cleared k m hd.le hj
      rw [show x - 2 + 2 = x by omega, show x - 2 + 1 = x - 1 by omega] at hulc
      have hc1 : (((x - 2 : ℕ) : ℝ) + 2) * ((k + m - (x - 2) : ℕ) : ℝ) =
          (x : ℝ) * ((k + m + 2 - x : ℕ) : ℝ) := by
        have h1 : (x - 2 : ℕ) + 2 = x := by omega
        have h2 : k + m - (x - 2) = k + m + 2 - x := by omega
        rw [← h2]
        exact_mod_cast congrArg (fun z ↦ z * (k + m - (x - 2))) h1
      have hc2 : (((x - 2 : ℕ) : ℝ) + 1) * ((k + m - (x - 2) - 1 : ℕ) : ℝ) =
          ((x - 1 : ℕ) : ℝ) * ((k + m + 1 - x : ℕ) : ℝ) := by
        have h1 : (x - 2 : ℕ) + 1 = x - 1 := by omega
        have h2 : k + m - (x - 2) - 1 = k + m + 1 - x := by omega
        rw [← h2]
        exact_mod_cast congrArg (fun z ↦ z * (k + m - (x - 2) - 1)) h1
      rw [hc1, hc2] at hulc
      have hposL : (0 : ℝ) < (x : ℝ) * ((k + m + 2 - x : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hx1) (Nat.cast_pos.mpr (by omega))
      have hcoef_lt : ((x - 1 : ℕ) : ℝ) * ((k + m + 1 - x : ℕ) : ℝ) <
          (x : ℝ) * ((k + m + 2 - x : ℕ) : ℝ) := by
        have h1 : (x - 1 : ℕ) < x := by omega
        have h2 : k + m + 1 - x < k + m + 2 - x := by omega
        exact_mod_cast (by nlinarith : (x - 1) * (k + m + 1 - x) < x * (k + m + 2 - x))
      have hp_pos : 0 < (keyPoly k m d).coeff (x - 1) ^ 2 :=
        pow_pos (keyPoly_coeff_pos hd (by omega)) 2
      have hmul_lt := mul_lt_mul_of_pos_right hcoef_lt hp_pos
      have hfin : (x : ℝ) * ((k + m + 2 - x : ℕ) : ℝ) *
            ((keyPoly k m d).coeff (x - 2) * (keyPoly k m d).coeff x) <
          (x : ℝ) * ((k + m + 2 - x : ℕ) : ℝ) * ((keyPoly k m d).coeff (x - 1) ^ 2) :=
        hulc.trans_lt hmul_lt
      have hres := lt_of_mul_lt_mul_left hfin hposL.le
      have hx2' : 2 ≤ x := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx2' h)]
      exact hres

private noncomputable def ulcGap (M j : ℕ) (p : ℝ[X]) : ℝ :=
  ((j + 1 : ℝ) * (M - j - 1 : ℕ)) * (p.coeff (j + 1) ^ 2) -
    ((j + 2 : ℝ) * (M - j : ℕ)) * (p.coeff j * p.coeff (j + 2))

private lemma ulcGap_def (M j : ℕ) (p : ℝ[X]) :
    ulcGap M j p =
      ((j + 1 : ℝ) * (M - j - 1 : ℕ)) * (p.coeff (j + 1) ^ 2) -
        ((j + 2 : ℝ) * (M - j : ℕ)) * (p.coeff j * p.coeff (j + 2)) := by
  rw [ulcGap]

private lemma ulcGap_linear_step {M : ℕ} {p : ℝ[X]} (hp : p.HasUltraLogConcaveCoeffsAt M)
    {d : ℝ} (hd : 0 < d) {j : ℕ} (hj : j + 2 ≤ M + 1) :
    0 ≤ ulcGap (M + 1) j ((C d * X + 1) * p) ∧
      (j + 2 ≤ M → 0 < ulcGap M j p → 0 < ulcGap (M + 1) j ((C d * X + 1) * p)) ∧
      (1 ≤ j → 0 < ulcGap M (j - 1) p → 0 < ulcGap (M + 1) j ((C d * X + 1) * p)) ∧
      (((j + 1 : ℝ) * p.coeff (j + 1) - ((M - j : ℕ) : ℝ) * d * p.coeff j) ^ 2 > 0 →
        0 < ulcGap (M + 1) j ((C d * X + 1) * p)) := by
  let a_1 : ℝ := if j = 0 then 0 else p.coeff (j - 1)
  let a0 : ℝ := p.coeff j
  let a1 : ℝ := p.coeff (j + 1)
  let a2 : ℝ := if j + 2 ≤ M then p.coeff (j + 2) else 0
  have hcoeff_r : ∀ r : ℕ,
      ((C d * X + 1) * p).coeff r =
        p.coeff r + d * (if r = 0 then 0 else p.coeff (r - 1)) := by
    intro r
    rcases r with _ | r'
    · simp [add_mul, mul_assoc, add_comm]
    · simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul, add_comm]
  have hc0 : ((C d * X + 1) * p).coeff j = a0 + d * a_1 := hcoeff_r j
  have hc1 : ((C d * X + 1) * p).coeff (j + 1) = a1 + d * a0 := by
    simpa [a1, a0] using hcoeff_r (j + 1)
  have hc2 : ((C d * X + 1) * p).coeff (j + 2) = a2 + d * a1 := by
    have hdeg : p.degree ≤ (M : WithBot ℕ) := hp.1
    rw [hcoeff_r (j + 2)]
    by_cases hjm : j + 2 ≤ M
    · simp [a2, a1, hjm]
    · have hlt : p.degree < ((j + 2 : ℕ) : WithBot ℕ) :=
        hdeg.trans_lt (WithBot.coe_lt_coe.mpr (by omega : M < j + 2))
      have hzero : p.coeff (j + 2) = 0 := coeff_eq_zero_of_degree_lt hlt
      simp [a2, a1, hjm, hzero]
  let D1 : ℝ := if j + 2 ≤ M then ulcGap M j p else 0
  let D0 : ℝ := if 1 ≤ j then ulcGap M (j - 1) p else 0
  let Dc : ℝ :=
    if 1 ≤ j ∧ j + 2 ≤ M then
      ((j : ℝ) * (M - 1 - j : ℕ)) * (a0 * a1) -
        ((j + 2 : ℝ) * (M + 1 - j : ℕ)) * (a_1 * a2)
    else 0
  let S : ℝ := ((j + 1 : ℝ) * a1 - ((M - j : ℕ) : ℝ) * d * a0) ^ 2
  have hD1_nonneg : 0 ≤ D1 := by
    dsimp [D1]
    split_ifs with hjm
    · have hcl := (isUltraLogConcaveFin_iff_cleared (R := ℝ)).mp hp.2.2.2 j hjm
      rw [ulcGap_def]
      exact sub_nonneg.mpr hcl
    · exact le_rfl
  have hD0_nonneg : 0 ≤ D0 := by
    dsimp [D0]
    split_ifs with hj1
    · have hjm : (j - 1) + 2 ≤ M := by omega
      have hcl := (isUltraLogConcaveFin_iff_cleared (R := ℝ)).mp hp.2.2.2 (j - 1) hjm
      rw [ulcGap_def]
      exact sub_nonneg.mpr hcl
    · exact le_rfl
  have hDc_nonneg : 0 ≤ Dc := by
    dsimp [Dc]
    split_ifs with hboth
    · have hj1 := hboth.1
      have hjm := hboth.2
      have hb0 : ∀ i : Fin (M + 1), 0 ≤ p.coeff i := hp.2.1
      have hb_noz : HasNoInternalZerosFin (fun i : Fin (M + 1) ↦ p.coeff i) := hp.2.2.1
      have hcl := (isUltraLogConcaveFin_iff_cleared (R := ℝ)).mp hp.2.2.2
      have h0 := hcl (j - 1) (by omega)
      have h1 := hcl j hjm
      have hna1 : a_1 = p.coeff (j - 1) := ite_eq_right_iff.mpr fun h ↦ by omega
      have hna2 : a2 = p.coeff (j + 2) := ite_eq_left_iff.mpr fun h ↦ absurd hjm h
      have nat0 : (((j - 1 : ℕ) : ℝ) + 2) = (j + 1 : ℝ) := by
        exact_mod_cast (by omega : j - 1 + 2 = j + 1)
      have nat1 : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
        exact_mod_cast (by omega : j - 1 + 1 = j)
      dsimp only at h0 h1
      rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega,
        nat0, nat1, show M - (j - 1) = M + 1 - j by omega,
        show M + 1 - j - 1 = M - j by omega] at h0
      rw [show M - j - 1 = M - 1 - j by omega] at h1
      rw [hna1, hna2, sub_nonneg]
      dsimp only [a0, a1]
      have ha0_nonneg : 0 ≤ p.coeff j := hb0 ⟨j, by omega⟩
      have ha1_nonneg : 0 ≤ p.coeff (j + 1) := hb0 ⟨j + 1, by omega⟩
      have ha2_nonneg : 0 ≤ p.coeff (j + 2) := hb0 ⟨j + 2, by omega⟩
      have ha_1_nonneg : 0 ≤ p.coeff (j - 1) := hb0 ⟨j - 1, by omega⟩
      rcases eq_or_lt_of_le ha0_nonneg with h0z | h0p
      · rcases eq_or_lt_of_le ha2_nonneg with h2z | h2p
        · simp only [← h0z, ← h2z, mul_zero, zero_mul, le_rfl]
        · have h_1z : p.coeff (j - 1) = 0 := by
            by_contra hnz
            have h_1p : 0 < p.coeff (j - 1) := lt_of_le_of_ne ha_1_nonneg (Ne.symm hnz)
            have hmid : 0 < p.coeff j := hb_noz (i := ⟨j - 1, by omega⟩) (j := ⟨j, by omega⟩)
              (k := ⟨j + 2, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
              (Fin.mk_le_mk.mpr (by omega)) h_1p h2p
            linarith
          simp only [h_1z, ← h0z, mul_zero, zero_mul, le_rfl]
      · rcases eq_or_lt_of_le ha1_nonneg with h1z | h1p
        · rcases eq_or_lt_of_le ha2_nonneg with h2z | h2p
          · simp only [← h1z, ← h2z, mul_zero, le_rfl]
          · exfalso
            have hmid : 0 < p.coeff (j + 1) := hb_noz (i := ⟨j, by omega⟩)
              (j := ⟨j + 1, by omega⟩) (k := ⟨j + 2, by omega⟩)
              (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) h0p h2p
            linarith
        · have hfac : (0 : ℝ) < (j + 1 : ℝ) * ((M - j : ℕ) : ℝ) * p.coeff (j + 1) :=
            mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))) h1p
          have hm0 := mul_le_mul_of_nonneg_right h0
            (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ j + 2)
              (Nat.cast_nonneg (M - j))) ha2_nonneg)
          have hm1 := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ j)
              (Nat.cast_nonneg (M - j))) ha0_nonneg)
          refine le_of_mul_le_mul_left ?_ hfac
          calc ((j + 1 : ℝ) * (M - j : ℕ) * p.coeff (j + 1)) *
                (((j + 2 : ℝ) * (M + 1 - j : ℕ)) * (p.coeff (j - 1) * p.coeff (j + 2)))
              = ((j + 1 : ℝ) * (M + 1 - j : ℕ) * (p.coeff (j - 1) * p.coeff (j + 1))) *
                  ((j + 2 : ℝ) * (M - j : ℕ) * p.coeff (j + 2)) := by ring
            _ ≤ ((j : ℝ) * (M - j : ℕ) * p.coeff j ^ 2) *
                  ((j + 2 : ℝ) * (M - j : ℕ) * p.coeff (j + 2)) := hm0
            _ = ((j : ℝ) * (M - j : ℕ) * p.coeff j) *
                  ((j + 2 : ℝ) * (M - j : ℕ) * (p.coeff j * p.coeff (j + 2))) := by ring
            _ ≤ ((j : ℝ) * (M - j : ℕ) * p.coeff j) *
                  ((j + 1 : ℝ) * (M - 1 - j : ℕ) * p.coeff (j + 1) ^ 2) := hm1
            _ = ((j + 1 : ℝ) * (M - j : ℕ) * p.coeff (j + 1)) *
                  (((j : ℝ) * (M - 1 - j : ℕ)) * (p.coeff j * p.coeff (j + 1))) := by ring
    · exact le_rfl
  have hpos_fac : (0 : ℝ) < (j + 1 : ℝ) * ((M - j : ℕ) : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
  have hident : ((j + 1 : ℝ) * (M - j : ℕ)) * ulcGap (M + 1) j ((C d * X + 1) * p) =
      (j + 1 : ℝ) * (M + 1 - j : ℕ) * D1 +
        (j + 2 : ℝ) * (M - j : ℕ) * d ^ 2 * D0 +
        (j + 1 : ℝ) * (M - j : ℕ) * d * Dc + S := by
    rw [ulcGap_def, hc0, hc1, hc2, show M + 1 - j - 1 = M - j by omega]
    have hcm1 : ((M + 1 - j : ℕ) : ℝ) = ((M - j : ℕ) : ℝ) + 1 :=
      by exact_mod_cast (by omega : M + 1 - j = (M - j) + 1)
    by_cases hjm : j + 2 ≤ M
    · have hcm2 : ((M - j : ℕ) : ℝ) = ((M - 1 - j : ℕ) : ℝ) + 1 :=
        by exact_mod_cast (by omega : M - j = (M - 1 - j) + 1)
      by_cases hj1 : 1 ≤ j
      · have hD1_eq : D1 = ((j + 1 : ℝ) * (M - j - 1 : ℕ)) * (a1 ^ 2) -
            ((j + 2 : ℝ) * (M - j : ℕ)) * (a0 * a2) := by
          simp [D1, hjm, ulcGap_def, a0, a1, a2]
        have hD0_eq : D0 = ((j : ℝ) * (M - j : ℕ)) * (a0 ^ 2) -
            ((j + 1 : ℝ) * (M + 1 - j : ℕ)) * (a_1 * a1) := by
          have hj_s : j - 1 + 1 = j := by omega
          have hj_s2 : j - 1 + 2 = j + 1 := by omega
          have hna : a_1 = p.coeff (j - 1) := ite_eq_right_iff.mpr fun h ↦ by omega
          simp only [D0, hj1, ↓reduceIte, ulcGap_def]
          rw [hj_s, hj_s2, show M - (j - 1) = M + 1 - j by omega,
            show M + 1 - j - 1 = M - j by omega]
          have hjc : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hj_s
          have hjc2 : ((j - 1 : ℕ) : ℝ) + 2 = (j + 1 : ℝ) := by exact_mod_cast hj_s2
          rw [hjc, hjc2, ← hna]
        have hDc_eq : Dc = ((j : ℝ) * (M - 1 - j : ℕ)) * (a0 * a1) -
            ((j + 2 : ℝ) * (M + 1 - j : ℕ)) * (a_1 * a2) := by
          simp [Dc, hj1, hjm]
        rw [hD1_eq, hD0_eq, hDc_eq]
        dsimp [S]
        rw [show M - j - 1 = M - 1 - j by omega, hcm1, hcm2]
        ring
      · have hj0 : j = 0 := by omega
        subst hj0
        have ha1_z : a_1 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have hD1_eq : D1 = ((1 : ℝ) * (M - 1 : ℕ)) * (a1 ^ 2) -
            ((2 : ℝ) * (M : ℕ)) * (a0 * a2) := by
          simp [D1, hjm, ulcGap_def, a0, a1, a2]
        have hD0_eq : D0 = 0 := by simp [D0]
        have hDc_eq : Dc = 0 := by simp [Dc]
        rw [hD1_eq, hD0_eq, hDc_eq, ha1_z]
        dsimp [S]
        have hMr : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 :=
          by exact_mod_cast (by omega : M = (M - 1) + 1)
        have hM1r : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; rfl
        simp only [hM1r]
        rw [hMr]
        ring
    · have ha2_z : a2 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hjm
      have hD1_eq : D1 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hjm
      have hDc_eq : Dc = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2 hjm
      have hMeq : M = j + 1 := by omega
      subst hMeq
      have hsub1 : j + 1 - j = 1 := by omega
      have hsub2 : j + 1 + 1 - j = 2 := by omega
      by_cases hj1 : 1 ≤ j
      · have hD0_eq : D0 = ((j : ℝ) * 1) * (a0 ^ 2) - ((j + 1 : ℝ) * 2) * (a_1 * a1) := by
          have hj_s : j - 1 + 1 = j := by omega
          have hj_s2 : j - 1 + 2 = j + 1 := by omega
          have hna : a_1 = p.coeff (j - 1) := ite_eq_right_iff.mpr fun h ↦ by omega
          simp only [D0, hj1, ↓reduceIte, ulcGap_def]
          rw [hj_s, hj_s2, show j + 1 - (j - 1) = 2 by omega,
            show (2 : ℕ) - 1 = 1 by omega]
          have hjc : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hj_s
          have hjc2 : ((j - 1 : ℕ) : ℝ) + 2 = (j + 1 : ℝ) := by exact_mod_cast hj_s2
          rw [hjc, hjc2, ← hna]
          simp [a0, a1]
        rw [ha2_z, hD1_eq, hD0_eq, hDc_eq, hsub1, hsub2]
        dsimp [S]
        rw [hsub1]
        norm_num
        ring
      · have hj0 : j = 0 := by omega
        subst hj0
        have ha1_z : a_1 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have hD0_eq : D0 = 0 := by simp [D0]
        rw [ha2_z, ha1_z, hD1_eq, hD0_eq, hDc_eq]
        dsimp [S]
        norm_num
        ring
  have hterm1 : 0 ≤ (j + 1 : ℝ) * (M + 1 - j : ℕ) * D1 :=
    mul_nonneg (by positivity) hD1_nonneg
  have hterm2 : 0 ≤ (j + 2 : ℝ) * (M - j : ℕ) * d ^ 2 * D0 :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg d)) hD0_nonneg
  have hterm3 : 0 ≤ (j + 1 : ℝ) * (M - j : ℕ) * d * Dc :=
    mul_nonneg (mul_nonneg (by positivity) hd.le) hDc_nonneg
  have hterm4 : 0 ≤ S := sq_nonneg _
  refine ⟨?_, fun hjm hpos ↦ ?_, fun hj1 hpos ↦ ?_, fun hSpos ↦ ?_⟩
  · have htot : 0 ≤ ((j + 1 : ℝ) * (M - j : ℕ)) * ulcGap (M + 1) j ((C d * X + 1) * p) := by
      rw [hident]; linarith
    exact nonneg_of_mul_nonneg_right htot hpos_fac
  · have ht1_pos : 0 < (j + 1 : ℝ) * (M + 1 - j : ℕ) * D1 := by
      simp only [D1, hjm, ↓reduceIte]
      exact mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))) hpos
    have htot : 0 < ((j + 1 : ℝ) * (M - j : ℕ)) * ulcGap (M + 1) j ((C d * X + 1) * p) := by
      rw [hident]; linarith
    exact pos_of_mul_pos_right htot hpos_fac.le
  · have ht2_pos : 0 < (j + 2 : ℝ) * (M - j : ℕ) * d ^ 2 * D0 := by
      simp only [D0, hj1, ↓reduceIte]
      exact mul_pos (mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))) (pow_pos hd 2))
        hpos
    have htot : 0 < ((j + 1 : ℝ) * (M - j : ℕ)) * ulcGap (M + 1) j ((C d * X + 1) * p) := by
      rw [hident]; linarith
    exact pos_of_mul_pos_right htot hpos_fac.le
  · have htot : 0 < ((j + 1 : ℝ) * (M - j : ℕ)) * ulcGap (M + 1) j ((C d * X + 1) * p) := by
      have hSpos' : 0 < S := hSpos
      rw [hident]; linarith
    exact pos_of_mul_pos_right htot hpos_fac.le

private lemma ulcGap_keyPoly_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ} (hd : 0 < d)
    (hd1 : d ≠ 1) : ∀ {j : ℕ}, j + 2 ≤ k + m → 0 < ulcGap (k + m) j (keyPoly k m d) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro j hj
    have hkp0_ulc : (keyPoly 0 m 1).HasUltraLogConcaveCoeffsAt m := by
      simpa using keyPoly_hasUltraLogConcaveCoeffsAt 0 m zero_le_one
    have hstep := ulcGap_linear_step (M := m) (p := keyPoly 0 m 1) hkp0_ulc hd (j := j)
      (by omega)
    have hkp1 : (C d * X + 1) * keyPoly 0 m 1 = keyPoly 1 m d := by
      rw [keyPoly_def, keyPoly_def, pow_zero, one_mul, pow_one]
    have hp0 : keyPoly 0 m 1 = (X + 1) ^ m := by rw [keyPoly_def, pow_zero, one_mul]
    rw [show 1 + m = m + 1 by omega, ← hkp1]
    refine hstep.2.2.2 ?_
    rw [hp0, coeff_X_add_one_pow, coeff_X_add_one_pow]
    have hid : ((j + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) =
        ((m - j : ℕ) : ℝ) * (m.choose j : ℝ) := by
      exact_mod_cast (Nat.sub_mul_choose_eq m j).symm
    have hdiff : ((j + 1 : ℝ) * (m.choose (j + 1) : ℝ) -
          ((m - j : ℕ) : ℝ) * d * (m.choose j : ℝ)) =
        (1 - d) * (((m - j : ℕ) : ℝ) * (m.choose j : ℝ)) := by
      rw [show (j + 1 : ℝ) = ((j + 1 : ℕ) : ℝ) by norm_cast, hid]
      ring
    rw [hdiff]
    refine sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hd1.symm)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')))
  | succ k' hk' ih =>
    intro j hj
    have hstep := ulcGap_linear_step (M := k' + m) (p := keyPoly k' m d)
      (keyPoly_hasUltraLogConcaveCoeffsAt k' m hd.le) hd (j := j) (by omega)
    have hkp_eq : (C d * X + 1) * keyPoly k' m d = keyPoly (k' + 1) m d := by
      rw [keyPoly_def, keyPoly_def, pow_succ, mul_assoc]; ring
    rw [show k' + 1 + m = k' + m + 1 by omega, ← hkp_eq]
    by_cases hjm : j + 2 ≤ k' + m
    · exact hstep.2.1 hjm (ih hjm)
    · have hj1 : 1 ≤ j := by omega
      exact hstep.2.2.1 hj1 (ih (by omega))

/-- Strict ultra-log-concavity of `keyPoly k m d` for $k \ge 1$, $m \ge 1$, $d > 0$, $d \ne 1$. -/
theorem keyPoly_strict_ulc {k m x : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hx1 : 1 ≤ x)
    (hx : x + 1 ≤ k + m) {d : ℝ} (hd : 0 < d) (hd1 : d ≠ 1) :
    ((x + 1 : ℝ) * (k + m + 1 - x : ℕ)) *
        ((keyPoly k m d).coeff (x - 1) * (keyPoly k m d).coeff (x + 1)) <
      ((x : ℝ) * (k + m - x : ℕ)) * ((keyPoly k m d).coeff x ^ 2) := by
  have hgap := ulcGap_keyPoly_pos hk hm hd hd1 (j := x - 1) (by omega)
  rw [ulcGap_def] at hgap
  have hs1 : x - 1 + 1 = x := by omega
  have hs2 : x - 1 + 2 = x + 1 := by omega
  have hsub1 : k + m - (x - 1) - 1 = k + m - x := by omega
  have hsub2 : k + m - (x - 1) = k + m + 1 - x := by omega
  rw [hs1, hs2, hsub1, hsub2] at hgap
  have hc1 : (((x - 1 : ℕ) : ℝ) + 1) = (x : ℝ) := by exact_mod_cast hs1
  have hc2 : (((x - 1 : ℕ) : ℝ) + 2) = (x + 1 : ℝ) := by exact_mod_cast hs2
  rw [hc1, hc2] at hgap
  linarith

end StrictULCForKeyPoly

section Lemma2D

/-- **Lemma 2(d), case $k = n - 1$**: $r_{n, n - 1}(x) = c$ for $1 \le n$ and
$0 < x < n$. -/
theorem lem2_keyRatio_eq_testQuality {n x : ℕ} (hn1 : 1 ≤ n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    keyRatio n (n - 1) a b x = testQuality a b := by
  have hk : n - 1 < n := by omega
  rw [lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha hb]
  have hsub : n - 1 - (n - 1) = 0 := Nat.sub_self (n - 1)
  rw [hsub, keyPoly_def, pow_zero, mul_one, coeff_linear_pow, coeff_linear_pow]
  have h1 : (n - x) * (n - 1).choose (x - 1) = x * (n - 1).choose x := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (x - 1)
    have h' := Nat.choose_mul_succ_eq (n - 1) x
    have h1n : (n - 1) + 1 = n := by omega
    have hx1 : (x - 1) + 1 = x := by omega
    rw [h1n, hx1] at h
    rw [h1n] at h'
    nlinarith [Nat.choose_pos (by omega : x ≤ n)]
  have hR : ((n - x : ℕ) : ℝ) * ((n - 1).choose (x - 1) : ℝ) =
      (x : ℝ) * ((n - 1).choose x : ℝ) := by exact_mod_cast h1
  have hc_pos : 0 < testQuality a b := testQuality_pos ha hb
  have hd_ne : (testQuality a b)⁻¹ ≠ 0 := (inv_pos.mpr hc_pos).ne'
  have hpow : (testQuality a b)⁻¹ ^ x =
      (testQuality a b)⁻¹ ^ (x - 1) * (testQuality a b)⁻¹ := by
    conv_lhs => rw [show x = (x - 1) + 1 by omega, pow_succ]
  have hxR : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
  have hch_ne : ((n - 1).choose x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : x ≤ n - 1)).ne'
  have hpow_ne : (testQuality a b)⁻¹ ^ (x - 1) ≠ 0 := pow_ne_zero _ hd_ne
  rw [hpow]
  field_simp
  exact hR

private lemma keyPoly_step_cross_diff {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    (hx0 : 0 < x) (hxn : x < n) (d : ℝ) :
    ((n - x : ℕ) : ℝ) * (keyPoly k (n - 1 - k) d).coeff (x - 1) *
          (keyPoly k (n - k) d).coeff x -
        ((n + 1 - x : ℕ) : ℝ) * (keyPoly k (n - 1 - k) d).coeff x *
          (keyPoly k (n - k) d).coeff (x - 1) =
      (k : ℝ) * (1 - d) *
        ((keyPoly (k - 1) (n - 1 - k) d).coeff (x - 1) ^ 2 -
          (if 2 ≤ x then (keyPoly (k - 1) (n - 1 - k) d).coeff (x - 2) else 0) *
            (keyPoly (k - 1) (n - 1 - k) d).coeff x) := by
  let m := n - 1 - k
  have hm_eq : n - k = m + 1 := by omega
  have hkm1 : k + m + 1 - x = n - x := by omega
  have hkm2 : k + (m + 1) + 1 - x = n + 1 - x := by omega
  have hid1 := keyPoly_coeff_diff_identity hk1 hx0 (by omega : x ≤ k + m) d
  have hid2 := keyPoly_coeff_diff_identity hk1 hx0 (by omega : x ≤ k + (m + 1)) d
  rw [hkm1] at hid1
  rw [hkm2] at hid2
  have hA_eq : ((n - x : ℕ) : ℝ) * (keyPoly k m d).coeff (x - 1) * (keyPoly k (m + 1) d).coeff x -
        ((n + 1 - x : ℕ) : ℝ) * (keyPoly k m d).coeff x * (keyPoly k (m + 1) d).coeff (x - 1) =
      (k : ℝ) * (1 - d) *
        ((keyPoly (k - 1) m d).coeff (x - 1) * (keyPoly k (m + 1) d).coeff x -
          (keyPoly k m d).coeff x * (keyPoly (k - 1) (m + 1) d).coeff (x - 1)) := by
    have he1 : ((n - x : ℕ) : ℝ) * (keyPoly k m d).coeff (x - 1) =
        (x : ℝ) * (keyPoly k m d).coeff x +
          (k : ℝ) * (1 - d) * (keyPoly (k - 1) m d).coeff (x - 1) := by linarith
    have he2 : ((n + 1 - x : ℕ) : ℝ) * (keyPoly k (m + 1) d).coeff (x - 1) =
        (x : ℝ) * (keyPoly k (m + 1) d).coeff x +
          (k : ℝ) * (1 - d) * (keyPoly (k - 1) (m + 1) d).coeff (x - 1) := by linarith
    calc ((n - x : ℕ) : ℝ) * (keyPoly k m d).coeff (x - 1) * (keyPoly k (m + 1) d).coeff x -
          ((n + 1 - x : ℕ) : ℝ) * (keyPoly k m d).coeff x * (keyPoly k (m + 1) d).coeff (x - 1)
        = (((n - x : ℕ) : ℝ) * (keyPoly k m d).coeff (x - 1)) * (keyPoly k (m + 1) d).coeff x -
            (keyPoly k m d).coeff x *
              (((n + 1 - x : ℕ) : ℝ) * (keyPoly k (m + 1) d).coeff (x - 1)) := by ring
      _ = ((x : ℝ) * (keyPoly k m d).coeff x +
              (k : ℝ) * (1 - d) * (keyPoly (k - 1) m d).coeff (x - 1)) *
            (keyPoly k (m + 1) d).coeff x -
            (keyPoly k m d).coeff x * ((x : ℝ) * (keyPoly k (m + 1) d).coeff x +
              (k : ℝ) * (1 - d) * (keyPoly (k - 1) (m + 1) d).coeff (x - 1)) := by
          rw [he1, he2]
      _ = (k : ℝ) * (1 - d) *
            ((keyPoly (k - 1) m d).coeff (x - 1) * (keyPoly k (m + 1) d).coeff x -
              (keyPoly k m d).coeff x * (keyPoly (k - 1) (m + 1) d).coeff (x - 1)) := by ring
  rw [show n - k = m + 1 from hm_eq]
  rw [hA_eq]
  congr 1
  let q := keyPoly (k - 1) m d
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  have hkm_eq : keyPoly k m d = (C d * X + 1) * q := by
    simp only [keyPoly_def, q]
    conv_lhs => rw [hk_eq, pow_succ]
    ring
  have hq1_eq : keyPoly (k - 1) (m + 1) d = (X + 1) * q := by
    simp only [keyPoly_def, q, pow_succ]
    ring
  have hk1_eq : keyPoly k (m + 1) d = (C d * X ^ 2 + C (d + 1) * X + 1) * q := by
    have hpoly : (C d * X + 1 : ℝ[X]) * (X + 1) = C d * X ^ 2 + C (d + 1) * X + 1 := by
      rw [C_add, C_1]; ring
    simp only [keyPoly_def, q]
    conv_lhs => rw [hk_eq, pow_succ, pow_succ]
    calc ((C d * X + 1) ^ (k - 1) * (C d * X + 1)) * ((X + 1) ^ m * (X + 1))
        = ((C d * X + 1) * (X + 1)) * ((C d * X + 1) ^ (k - 1) * (X + 1) ^ m) := by ring
      _ = (C d * X ^ 2 + C (d + 1) * X + 1) * ((C d * X + 1) ^ (k - 1) * (X + 1) ^ m) := by
          rw [hpoly]
  have hp_km : (keyPoly k m d).coeff x = d * q.coeff (x - 1) + q.coeff x := by
    rw [hkm_eq, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]
    rcases x with _ | x'
    · omega
    · simp [coeff_X_mul]
  have hq_m1 : (keyPoly (k - 1) (m + 1) d).coeff (x - 1) =
      q.coeff (x - 1) + if 2 ≤ x then q.coeff (x - 2) else 0 := by
    rw [hq1_eq, add_mul, one_mul, coeff_add]
    rcases x with _ | x'
    · omega
    · rcases x' with _ | x''
      · simp
      · simp only [show x'' + 1 + 1 - 1 = x'' + 1 by omega,
          show 2 ≤ x'' + 1 + 1 by omega, ↓reduceIte,
          show x'' + 1 + 1 - 2 = x'' by omega, coeff_X_mul]
        ring
  have hp_km1 : (keyPoly k (m + 1) d).coeff x =
      d * (if 2 ≤ x then q.coeff (x - 2) else 0) + (d + 1) * q.coeff (x - 1) + q.coeff x := by
    rw [hk1_eq, add_mul, add_mul, one_mul, coeff_add, coeff_add, mul_assoc, mul_assoc,
      coeff_C_mul, coeff_C_mul]
    rcases x with _ | x'
    · omega
    · rcases x' with _ | x''
      · simp [coeff_X_pow_mul']
      · rw [coeff_X_mul, show x'' + 1 + 1 = x'' + 2 by omega, coeff_X_pow_mul']
        simp only [show 2 ≤ x'' + 2 by omega, ↓reduceIte, show x'' + 2 - 2 = x'' by omega,
          show x'' + 2 - 1 = x'' + 1 by omega]
  rw [hp_km, hq_m1, hp_km1]
  ring

private lemma keyPoly_step_bracket_pos {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    (hx0 : 0 < x) (hxn : x < n) {d : ℝ} (hd : 0 < d) :
    0 < (keyPoly (k - 1) (n - 1 - k) d).coeff (x - 1) ^ 2 -
      (if 2 ≤ x then (keyPoly (k - 1) (n - 1 - k) d).coeff (x - 2) else 0) *
        (keyPoly (k - 1) (n - 1 - k) d).coeff x := by
  by_cases hnm : k - 1 + (n - 1 - k) = 0
  · have hn2 : n = 2 := by omega
    have hk_eq : k = 1 := by omega
    have hx_eq : x = 1 := by omega
    subst hn2 hk_eq hx_eq
    simp [keyPoly_def]
  · have hpos := keyPoly_strict_logConcave (k - 1) (n - 1 - k) hd hx0 (by omega) (by omega)
    linarith

/-- **Lemma 2(d) literal disproof** (`\label{Lem2}`, `main.tex:870`):
the unconditioned claim that $r_{n,k}(x)$ decreases in $n$ fails when $a + b < 1$. Witness:
$k = 1$, $x = 1$, $a = b = 1/3$, where $r_{2,1}(1) = 1/4 < 2/5 = r_{3,1}(1)$. -/
theorem lem2_d_literal_disproof :
    ∃ (k n x : ℕ) (a b : ℝ), 1 ≤ k ∧ k < n ∧ 0 < x ∧ x < n ∧
      a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ keyRatio n k a b x < keyRatio (n + 1) k a b x := by
  refine ⟨1, 2, 1, 1 / 3, 1 / 3, le_rfl, by omega, zero_lt_one, by omega,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  have ha : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hr2 : keyRatio 2 1 (1 / 3) (1 / 3) 1 = 1 / 4 := by
    have h := lem2_keyRatio_eq_testQuality (n := 2) (x := 1) (by omega) zero_lt_one
      (by omega) ha ha
    rw [show (2 - 1 : ℕ) = 1 by rfl] at h
    rw [h, testQuality_def]
    norm_num
  have hr3 : keyRatio 3 1 (1 / 3) (1 / 3) 1 = 2 / 5 := by
    rw [lem2_keyRatio_eq_keyPoly_div (by omega) zero_lt_one (by omega) ha ha,
      keyPoly_coeff_eq_sum, keyPoly_coeff_eq_sum]
    have hq : testQuality (1 / 3 : ℝ) (1 / 3) = 1 / 4 := by rw [testQuality_def]; norm_num
    rw [hq]
    norm_num [Finset.sum_range_succ]
  rw [hr2, hr3]
  norm_num

/-- **Lemma 2(d), repaired ($a + b > 1$)** (`\label{Lem2}`, `main.tex:870`):
for $1 \le k < n$, $0 < x < n$, and $a, b \in (0, 1)$, if $a + b > 1$ then $r_{n,k}(x)$ is
strictly decreasing in $n$: $r_{n+1, k}(x) < r_{n, k}(x)$. -/
theorem lem2_d_strictAnti_in_n {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n) (hx0 : 0 < x)
    (hxn : x < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) :
    keyRatio (n + 1) k a b x < keyRatio n k a b x := by
  rw [lem2_keyRatio_eq_keyPoly_div (by omega : k < n + 1) hx0 (by omega : x < n + 1) ha hb,
    lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha hb]
  set d := (testQuality a b)⁻¹
  have hc_gt : 1 < testQuality a b := (testQuality_gt_one_iff ha hb).mpr hab
  have hd_pos : 0 < d := inv_pos.mpr (by linarith)
  have hd_lt : d < 1 := inv_lt_one_of_one_lt₀ hc_gt
  have hden1 : 0 < (keyPoly k (n - 1 - k) d).coeff x := keyPoly_coeff_pos hd_pos (by omega)
  have hden2 : 0 < (keyPoly k (n - k) d).coeff x := keyPoly_coeff_pos hd_pos (by omega)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
  have hbr := keyPoly_step_bracket_pos hk1 hk hx0 hxn hd_pos
  have hid := keyPoly_step_cross_diff hk1 hk hx0 hxn d
  have hpos_num : 0 < (k : ℝ) * (1 - d) *
      ((keyPoly (k - 1) (n - 1 - k) d).coeff (x - 1) ^ 2 -
        (if 2 ≤ x then (keyPoly (k - 1) (n - 1 - k) d).coeff (x - 2) else 0) *
          (keyPoly (k - 1) (n - 1 - k) d).coeff x) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hk1) (sub_pos.mpr hd_lt)) hbr
  rw [← sub_pos, show (n + 1 - 1 - k) = n - k by omega]
  have hdiff : ((n - x : ℕ) : ℝ) / x *
          ((keyPoly k (n - 1 - k) d).coeff (x - 1) / (keyPoly k (n - 1 - k) d).coeff x) -
        ((n + 1 - x : ℕ) : ℝ) / x *
          ((keyPoly k (n - k) d).coeff (x - 1) / (keyPoly k (n - k) d).coeff x) =
      (((n - x : ℕ) : ℝ) * (keyPoly k (n - 1 - k) d).coeff (x - 1) *
          (keyPoly k (n - k) d).coeff x -
        ((n + 1 - x : ℕ) : ℝ) * (keyPoly k (n - 1 - k) d).coeff x *
          (keyPoly k (n - k) d).coeff (x - 1)) /
      ((x : ℝ) * (keyPoly k (n - 1 - k) d).coeff x * (keyPoly k (n - k) d).coeff x) := by
    have hx_ne : (x : ℝ) ≠ 0 := hx_pos.ne'
    have h1_ne : (keyPoly k (n - 1 - k) d).coeff x ≠ 0 := hden1.ne'
    have h2_ne : (keyPoly k (n - k) d).coeff x ≠ 0 := hden2.ne'
    field_simp
  rw [hdiff, hid]
  exact div_pos hpos_num (mul_pos (mul_pos hx_pos hden1) hden2)

/-- **Lemma 2(d), opposite-sign case ($a + b < 1$)** (`\label{Lem2}`, `main.tex:870`):
for $1 \le k < n$, $0 < x < n$, and $a, b \in (0, 1)$, if $a + b < 1$ then $r_{n,k}(x)$ is
strictly increasing in $n$: $r_{n, k}(x) < r_{n+1, k}(x)$. -/
theorem lem2_d_strictMono_in_n {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n) (hx0 : 0 < x)
    (hxn : x < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : a + b < 1) :
    keyRatio n k a b x < keyRatio (n + 1) k a b x := by
  rw [lem2_keyRatio_eq_keyPoly_div (by omega : k < n + 1) hx0 (by omega : x < n + 1) ha hb,
    lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha hb]
  set d := (testQuality a b)⁻¹
  have hc_pos : 0 < testQuality a b := testQuality_pos ha hb
  have hc_lt : testQuality a b < 1 := (testQuality_lt_one_iff ha hb).mpr hab
  have hd_pos : 0 < d := inv_pos.mpr hc_pos
  have hd_gt : 1 < d := one_lt_inv₀ hc_pos |>.mpr hc_lt
  have hden1 : 0 < (keyPoly k (n - 1 - k) d).coeff x := keyPoly_coeff_pos hd_pos (by omega)
  have hden2 : 0 < (keyPoly k (n - k) d).coeff x := keyPoly_coeff_pos hd_pos (by omega)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
  have hbr := keyPoly_step_bracket_pos hk1 hk hx0 hxn hd_pos
  have hid := keyPoly_step_cross_diff hk1 hk hx0 hxn d
  have hneg_num : (k : ℝ) * (1 - d) *
      ((keyPoly (k - 1) (n - 1 - k) d).coeff (x - 1) ^ 2 -
        (if 2 ≤ x then (keyPoly (k - 1) (n - 1 - k) d).coeff (x - 2) else 0) *
          (keyPoly (k - 1) (n - 1 - k) d).coeff x) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hk1) (sub_neg.mpr hd_gt)) hbr
  rw [← sub_neg, show (n + 1 - 1 - k) = n - k by omega]
  have hdiff : ((n - x : ℕ) : ℝ) / x *
          ((keyPoly k (n - 1 - k) d).coeff (x - 1) / (keyPoly k (n - 1 - k) d).coeff x) -
        ((n + 1 - x : ℕ) : ℝ) / x *
          ((keyPoly k (n - k) d).coeff (x - 1) / (keyPoly k (n - k) d).coeff x) =
      (((n - x : ℕ) : ℝ) * (keyPoly k (n - 1 - k) d).coeff (x - 1) *
          (keyPoly k (n - k) d).coeff x -
        ((n + 1 - x : ℕ) : ℝ) * (keyPoly k (n - 1 - k) d).coeff x *
          (keyPoly k (n - k) d).coeff (x - 1)) /
      ((x : ℝ) * (keyPoly k (n - 1 - k) d).coeff x * (keyPoly k (n - k) d).coeff x) := by
    have hx_ne : (x : ℝ) ≠ 0 := hx_pos.ne'
    have h1_ne : (keyPoly k (n - 1 - k) d).coeff x ≠ 0 := hden1.ne'
    have h2_ne : (keyPoly k (n - k) d).coeff x ≠ 0 := hden2.ne'
    field_simp
  rw [hdiff, hid]
  exact div_neg_of_neg_of_pos hneg_num (mul_pos (mul_pos hx_pos hden1) hden2)

/-- **Lemma 2(d), boundary case ($a + b = 1$)**: $r_{n+1, k}(x) = r_{n, k}(x) = 1$. -/
theorem lem2_d_eq_one_in_n {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : a + b = 1) :
    keyRatio (n + 1) k a b x = keyRatio n k a b x := by
  rw [lem2_keyRatio_eq_one_of_add_eq_one (by omega : k < n + 1) hx0 (by omega : x < n + 1)
      ha hb hab,
    lem2_keyRatio_eq_one_of_add_eq_one hk hx0 hxn ha hb hab]

end Lemma2D

section Lemma2E

/-- **Lemma 2(e), $c$-monotonicity literal disproof** (`\label{Lem2}`, `main.tex:872, 1311`):
the claim that $r_{n,k}(x)$ decreases in $c$ is false; $r_{n,k}(x)$ strictly **increases** in $c$.
Witness: $n = 3, k = 1, x = 1$, $a_1 = b_1 = 1/2$ ($c_1 = 1$), $a_2 = b_2 = 2/3$ ($c_2 = 4$). -/
theorem lem2_e_c_literal_disproof :
    ∃ (n k x : ℕ) (a₁ b₁ a₂ b₂ : ℝ), 1 ≤ k ∧ k + 1 < n ∧ 0 < x ∧ x < n ∧
      a₁ ∈ Set.Ioo 0 1 ∧ b₁ ∈ Set.Ioo 0 1 ∧ a₂ ∈ Set.Ioo 0 1 ∧ b₂ ∈ Set.Ioo 0 1 ∧
      testQuality a₁ b₁ < testQuality a₂ b₂ ∧ keyRatio n k a₁ b₁ x < keyRatio n k a₂ b₂ x := by
  refine ⟨3, 1, 1, 1 / 2, 1 / 2, 2 / 3, 2 / 3, le_rfl, by omega, zero_lt_one, by omega,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [testQuality_def, testQuality_def]; norm_num
  · have ha₁ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have ha₂ : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hr1 : keyRatio 3 1 (1 / 2) (1 / 2) 1 = 1 :=
      lem2_keyRatio_eq_one_of_add_eq_one (by omega) zero_lt_one (by omega) ha₁ ha₁ (by norm_num)
    have hr2 : keyRatio 3 1 (2 / 3) (2 / 3) 1 = 8 / 5 := by
      have hk_val : (3 - 1 - 1 : ℕ) = 1 := rfl
      have hx_val : (1 - 1 : ℕ) = 0 := rfl
      rw [lem2_keyRatio_eq_keyPoly_div (by omega) zero_lt_one (by omega) ha₂ ha₂,
        hk_val, hx_val, keyPoly_coeff_eq_sum, keyPoly_coeff_eq_sum]
      have hq : testQuality (2 / 3 : ℝ) (2 / 3) = 4 := by rw [testQuality_def]; norm_num
      rw [hq]
      norm_num [Finset.sum_range_succ]
    rw [hr1, hr2]
    norm_num

private lemma choose_pred_mul_choose_le (m : ℕ) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    m.choose (u - 1) * m.choose v ≤ m.choose (v - 1) * m.choose u := by
  by_cases hvm : v ≤ m
  · have hpos : 0 < (m + 1 - u) * (m + 1 - v) :=
      mul_pos (by omega) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hu_eq : (m + 1 - u) * m.choose (u - 1) = u * m.choose u := by
      have h := Nat.sub_mul_choose_eq m (u - 1)
      rwa [show m - (u - 1) = m + 1 - u by omega, show u - 1 + 1 = u by omega] at h
    have hv_eq : (m + 1 - v) * m.choose (v - 1) = v * m.choose v := by
      have h := Nat.sub_mul_choose_eq m (v - 1)
      rwa [show m - (v - 1) = m + 1 - v by omega, show v - 1 + 1 = v by omega] at h
    have hL : (m + 1 - u) * (m + 1 - v) * (m.choose (u - 1) * m.choose v) =
        u * (m + 1 - v) * (m.choose u * m.choose v) := by
      calc (m + 1 - u) * (m + 1 - v) * (m.choose (u - 1) * m.choose v)
          = (m + 1 - v) * ((m + 1 - u) * m.choose (u - 1)) * m.choose v := by ring
        _ = (m + 1 - v) * (u * m.choose u) * m.choose v := by rw [hu_eq]
        _ = u * (m + 1 - v) * (m.choose u * m.choose v) := by ring
    have hR : (m + 1 - u) * (m + 1 - v) * (m.choose (v - 1) * m.choose u) =
        v * (m + 1 - u) * (m.choose u * m.choose v) := by
      calc (m + 1 - u) * (m + 1 - v) * (m.choose (v - 1) * m.choose u)
          = (m + 1 - u) * ((m + 1 - v) * m.choose (v - 1)) * m.choose u := by ring
        _ = (m + 1 - u) * (v * m.choose v) * m.choose u := by rw [hv_eq]
        _ = v * (m + 1 - u) * (m.choose u * m.choose v) := by ring
    rw [hL, hR]
    refine Nat.mul_le_mul_right _ ?_
    calc u * (m + 1 - v)
        ≤ v * (m + 1 - v) := Nat.mul_le_mul_right _ huv
      _ ≤ v * (m + 1 - u) := Nat.mul_le_mul_left _ (by omega)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hvm), mul_zero]
    exact Nat.zero_le _

private lemma choose_pred_mul_choose_lt (m : ℕ) {u v : ℕ} (hu : 1 ≤ u) (huv : u < v)
    (hvm1 : v ≤ m + 1) :
    m.choose (u - 1) * m.choose v < m.choose (v - 1) * m.choose u := by
  by_cases hvm : v ≤ m
  · refine Nat.lt_of_mul_lt_mul_left (a := (m + 1 - u) * (m + 1 - v)) ?_
    have hu_eq : (m + 1 - u) * m.choose (u - 1) = u * m.choose u := by
      have h := Nat.sub_mul_choose_eq m (u - 1)
      rwa [show m - (u - 1) = m + 1 - u by omega, show u - 1 + 1 = u by omega] at h
    have hv_eq : (m + 1 - v) * m.choose (v - 1) = v * m.choose v := by
      have h := Nat.sub_mul_choose_eq m (v - 1)
      rwa [show m - (v - 1) = m + 1 - v by omega, show v - 1 + 1 = v by omega] at h
    have hL : (m + 1 - u) * (m + 1 - v) * (m.choose (u - 1) * m.choose v) =
        u * (m + 1 - v) * (m.choose u * m.choose v) := by
      calc (m + 1 - u) * (m + 1 - v) * (m.choose (u - 1) * m.choose v)
          = (m + 1 - v) * ((m + 1 - u) * m.choose (u - 1)) * m.choose v := by ring
        _ = (m + 1 - v) * (u * m.choose u) * m.choose v := by rw [hu_eq]
        _ = u * (m + 1 - v) * (m.choose u * m.choose v) := by ring
    have hR : (m + 1 - u) * (m + 1 - v) * (m.choose (v - 1) * m.choose u) =
        v * (m + 1 - u) * (m.choose u * m.choose v) := by
      calc (m + 1 - u) * (m + 1 - v) * (m.choose (v - 1) * m.choose u)
          = (m + 1 - u) * ((m + 1 - v) * m.choose (v - 1)) * m.choose u := by ring
        _ = (m + 1 - u) * (v * m.choose v) * m.choose u := by rw [hv_eq]
        _ = v * (m + 1 - u) * (m.choose u * m.choose v) := by ring
    rw [hL, hR]
    have hch_pos : 0 < m.choose u * m.choose v :=
      mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos hvm)
    refine Nat.mul_lt_mul_of_pos_right ?_ hch_pos
    calc u * (m + 1 - v)
        < v * (m + 1 - v) := Nat.mul_lt_mul_of_pos_right huv (by omega)
      _ ≤ v * (m + 1 - u) := Nat.mul_le_mul_left _ (by omega)
  · have hveq : v = m + 1 := by omega
    subst hveq
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero, Nat.add_sub_cancel,
      Nat.choose_self, one_mul]
    exact Nat.choose_pos (by omega)

/-- **Lemma 2(e), $c$-monotonicity repaired** (`\label{Lem2}`, `main.tex:872, 1311`):
for $1 \le k < n$, $0 < x < n$, and $a_i, b_i \in (0, 1)$, $r_{n,k}(x \mid a, b)$ is strictly
**increasing** in $c = \frac{a}{1 - a} \frac{b}{1 - b}$. -/
theorem lem2_e_strictMono_in_c {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n) (hx0 : 0 < x)
    (hxn : x < n) {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ Set.Ioo 0 1) (hb₁ : b₁ ∈ Set.Ioo 0 1)
    (ha₂ : a₂ ∈ Set.Ioo 0 1) (hb₂ : b₂ ∈ Set.Ioo 0 1)
    (hc : testQuality a₁ b₁ < testQuality a₂ b₂) :
    keyRatio n k a₁ b₁ x < keyRatio n k a₂ b₂ x := by
  rw [lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha₁ hb₁,
    lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha₂ hb₂]
  set d₁ := (testQuality a₂ b₂)⁻¹
  set d₂ := (testQuality a₁ b₁)⁻¹
  have hc1_pos : 0 < testQuality a₁ b₁ := testQuality_pos ha₁ hb₁
  have hc2_pos : 0 < testQuality a₂ b₂ := testQuality_pos ha₂ hb₂
  have hd1_pos : 0 < d₁ := inv_pos.mpr hc2_pos
  have hd_lt : d₁ < d₂ := inv_strictAnti₀ hc1_pos hc
  let m := n - 1 - k
  have hden1 : 0 < (keyPoly k m d₂).coeff x := keyPoly_coeff_pos (hd1_pos.trans hd_lt) (by omega)
  have hden2 : 0 < (keyPoly k m d₁).coeff x := keyPoly_coeff_pos hd1_pos (by omega)
  have hnx : (0 : ℝ) < ((n - x : ℕ) : ℝ) / x :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hx0)
  rw [mul_lt_mul_iff_right₀ hnx, div_lt_div_iff₀ hden1 hden2]
  let A : ℕ → ℝ := fun i ↦ if i < x then (k.choose i : ℝ) * (m.choose (x - 1 - i) : ℝ) else 0
  let B : ℕ → ℝ := fun j ↦ (k.choose j : ℝ) * (m.choose (x - j) : ℝ)
  have hp_prev : ∀ d : ℝ,
      (keyPoly k m d).coeff (x - 1) = ∑ i ∈ Finset.range (x + 1), A i * d ^ i := by
    intro d
    rw [keyPoly_coeff_eq_sum, show x - 1 + 1 = x by omega, Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range x, (k.choose i : ℝ) * (m.choose (x - 1 - i) : ℝ) * d ^ i =
        ∑ i ∈ Finset.range x, A i * d ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [A, Finset.mem_range.mp hi]
    rw [hsplit]
    simp [A]
  have hp_cur : ∀ d : ℝ,
      (keyPoly k m d).coeff x = ∑ j ∈ Finset.range (x + 1), B j * d ^ j := by
    intro d
    rw [keyPoly_coeff_eq_sum]
  rw [hp_prev d₁, hp_cur d₂, hp_prev d₂, hp_cur d₁, ← sub_pos]
  let S := Finset.range (x + 1)
  have hprod_diff :
      (∑ i ∈ S, A i * d₁ ^ i) * (∑ j ∈ S, B j * d₂ ^ j) -
          (∑ i ∈ S, A i * d₂ ^ i) * (∑ j ∈ S, B j * d₁ ^ j) =
        ∑ p ∈ S ×ˢ S, A p.1 * B p.2 * (d₁ ^ p.1 * d₂ ^ p.2 - d₂ ^ p.1 * d₁ ^ p.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hskew :
      2 * (∑ p ∈ S ×ˢ S, A p.1 * B p.2 * (d₁ ^ p.1 * d₂ ^ p.2 - d₂ ^ p.1 * d₁ ^ p.2)) =
        ∑ p ∈ S ×ˢ S,
          (A p.1 * B p.2 - A p.2 * B p.1) * (d₁ ^ p.1 * d₂ ^ p.2 - d₂ ^ p.1 * d₁ ^ p.2) := by
    let f : ℕ × ℕ → ℝ := fun p ↦ A p.1 * B p.2 * (d₁ ^ p.1 * d₂ ^ p.2 - d₂ ^ p.1 * d₁ ^ p.2)
    have hswap : ∑ p ∈ S ×ˢ S, f p = ∑ p ∈ S ×ˢ S, f (p.2, p.1) := by
      refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
      · intro p; simp [Finset.mem_product, and_comm]
      · intro _ _; rfl
    rw [two_mul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [f]
    ring
  have hpair :
      ∑ p ∈ S ×ˢ S,
          (A p.1 * B p.2 - A p.2 * B p.1) * (d₁ ^ p.1 * d₂ ^ p.2 - d₂ ^ p.1 * d₁ ^ p.2) =
        2 * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2),
          (A p.1 * B p.2 - A p.2 * B p.1) * (d₁ ^ p.1 * d₂ ^ p.2 - d₂ ^ p.1 * d₁ ^ p.2) := by
    let g : ℕ × ℕ → ℝ := fun p ↦
      (A p.1 * B p.2 - A p.2 * B p.1) * (d₁ ^ p.1 * d₂ ^ p.2 - d₂ ^ p.1 * d₁ ^ p.2)
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p : ℕ × ℕ ↦ p.1 < p.2) g).symm
    have hgt : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ p.1 < p.2), g p =
        ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2), g p := by
      have hdiag : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ p.1 < p.2), g p =
          ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), g p := by
        refine (Finset.sum_subset (fun p hp ↦ by
          simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, by omega⟩)
          fun p hp hnp ↦ ?_).symm
        simp only [Finset.mem_filter] at hp hnp
        have heq : p.1 = p.2 := by
          by_cases hlt : p.2 < p.1
          · exact absurd ⟨hp.1, hlt⟩ hnp
          · omega
        dsimp [g]; rw [heq]; ring
      rw [hdiag]
      refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        (fun q hq ↦ ⟨(q.2, q.1), ?_, by ext <;> rfl⟩) (fun p _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; tauto
      · simp only [Prod.mk.injEq] at h; ext <;> [exact h.2; exact h.1]
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢; tauto
      · dsimp [g]; ring
    rw [hsplit, hgt, two_mul]
  have hmain :
      (∑ i ∈ S, A i * d₁ ^ i) * (∑ j ∈ S, B j * d₂ ^ j) -
          (∑ i ∈ S, A i * d₂ ^ i) * (∑ j ∈ S, B j * d₁ ^ j) =
        ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2),
          (A p.1 * B p.2 - A p.2 * B p.1) * (d₁ ^ p.1 * d₂ ^ p.2 - d₂ ^ p.1 * d₁ ^ p.2) := by
    linarith [hprod_diff, hskew, hpair]
  rw [hmain]
  have hpow_pos : ∀ {i j : ℕ}, i < j → 0 < d₁ ^ i * d₂ ^ j - d₂ ^ i * d₁ ^ j := by
    intro i j hij
    have hsplit_eq : d₁ ^ i * d₂ ^ j - d₂ ^ i * d₁ ^ j =
        (d₁ * d₂) ^ i * (d₂ ^ (j - i) - d₁ ^ (j - i)) := by
      have hj_eq : j = i + (j - i) := (Nat.add_sub_cancel' hij.le).symm
      conv_lhs => rw [hj_eq, pow_add, pow_add]
      ring
    rw [hsplit_eq]
    exact mul_pos (pow_pos (mul_pos hd1_pos (hd1_pos.trans hd_lt)) i)
      (sub_pos.mpr (pow_lt_pow_left₀ hd_lt hd1_pos.le (by omega)))
  have hminor_nonneg : ∀ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2),
      0 ≤ A p.1 * B p.2 - A p.2 * B p.1 := by
    rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hp
    have hij : i < j := hp.2
    have hix : i < x := by omega
    by_cases hjx : j = x
    · subst hjx
      simp only [A, hix, ↓reduceIte, lt_self_iff_false, zero_mul, sub_zero, B]
      positivity
    · have hjx' : j < x := by omega
      simp only [A, B, hix, hjx', ↓reduceIte]
      have hfac :
          (k.choose i : ℝ) * (m.choose (x - 1 - i) : ℝ) *
              ((k.choose j : ℝ) * (m.choose (x - j) : ℝ)) -
            (k.choose j : ℝ) * (m.choose (x - 1 - j) : ℝ) *
              ((k.choose i : ℝ) * (m.choose (x - i) : ℝ)) =
          (k.choose i : ℝ) * (k.choose j : ℝ) *
            ((m.choose (x - 1 - i) : ℝ) * (m.choose (x - j) : ℝ) -
              (m.choose (x - 1 - j) : ℝ) * (m.choose (x - i) : ℝ)) := by ring
      rw [hfac]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      have hnat := choose_pred_mul_choose_le m (u := x - j) (v := x - i) (by omega) (by omega)
      rw [show x - j - 1 = x - 1 - j by omega, show x - i - 1 = x - 1 - i by omega] at hnat
      exact_mod_cast hnat
  let i0 := min (x - 1) (k - 1)
  let j0 := i0 + 1
  have hp0_mem : (i0, j0) ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S, i0, j0]
    omega
  have hp0_pos : 0 < (A i0 * B j0 - A j0 * B i0) * (d₁ ^ i0 * d₂ ^ j0 - d₂ ^ i0 * d₁ ^ j0) := by
    refine mul_pos ?_ (hpow_pos (by omega : i0 < j0))
    by_cases hxk : x ≤ k
    · have hi0_eq : i0 = x - 1 := by omega
      have hj0_eq : j0 = x := by omega
      rw [hi0_eq, hj0_eq]
      simp only [A, B, show x - 1 < x by omega, ↓reduceIte, lt_self_iff_false, zero_mul, sub_zero,
        Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    · have hi0_eq : i0 = k - 1 := by omega
      have hj0_eq : j0 = k := by omega
      have hkx : k < x := by omega
      simp only [A, B, hi0_eq, hj0_eq, show k - 1 < x by omega, hkx, ↓reduceIte]
      have hfac :
          (k.choose (k - 1) : ℝ) * (m.choose (x - 1 - (k - 1)) : ℝ) *
              ((k.choose k : ℝ) * (m.choose (x - k) : ℝ)) -
            (k.choose k : ℝ) * (m.choose (x - 1 - k) : ℝ) *
              ((k.choose (k - 1) : ℝ) * (m.choose (x - (k - 1)) : ℝ)) =
          (k.choose (k - 1) : ℝ) * (k.choose k : ℝ) *
            ((m.choose (x - 1 - (k - 1)) : ℝ) * (m.choose (x - k) : ℝ) -
              (m.choose (x - 1 - k) : ℝ) * (m.choose (x - (k - 1)) : ℝ)) := by ring
      rw [hfac]
      refine mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (Nat.choose_pos le_rfl))) (sub_pos.mpr ?_)
      have hnat := choose_pred_mul_choose_lt m (u := x - k) (v := x - (k - 1))
        (by omega) (by omega) (by omega)
      rw [show x - k - 1 = x - 1 - k by omega,
        show x - (k - 1) - 1 = x - 1 - (k - 1) by omega] at hnat
      exact_mod_cast hnat
  exact Finset.sum_pos' (fun p hp ↦
      mul_nonneg (hminor_nonneg p hp) (hpow_pos (Finset.mem_filter.mp hp).2).le)
    ⟨(i0, j0), hp0_mem, hp0_pos⟩

/-- **Lemma 2(e), strict $x$-monotonicity** (`\label{Lem2}`, `main.tex:872`):
for $1 \le k < n - 1$, $0 < x$, $x + 1 < n$, and $a, b \in (0, 1)$ with $a + b \ne 1$,
$r_{n,k}(x) < r_{n,k}(x + 1)$. Proved under standard Lean axioms via `keyPoly_strict_ulc`. -/
theorem lem2_e_strictMono_in_x {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 < n) (hx0 : 0 < x)
    (hx1 : x + 1 < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hab : a + b ≠ 1) :
    keyRatio n k a b x < keyRatio n k a b (x + 1) := by
  rw [lem2_keyRatio_eq_keyPoly_div (by omega) hx0 (by omega) ha hb,
    lem2_keyRatio_eq_keyPoly_div (by omega) (by omega : 0 < x + 1) hx1 ha hb]
  set d := (testQuality a b)⁻¹
  have hc_pos : 0 < testQuality a b := testQuality_pos ha hb
  have hd_pos : 0 < d := inv_pos.mpr hc_pos
  have hc_ne : testQuality a b ≠ 1 := fun h ↦ hab ((testQuality_eq_one_iff ha hb).mp h)
  have hd1 : d ≠ 1 := fun h ↦ hc_ne (inv_eq_one.mp h)
  let m := n - 1 - k
  have hden1 : 0 < (keyPoly k m d).coeff x := keyPoly_coeff_pos hd_pos (by omega)
  have hden2 : 0 < (keyPoly k m d).coeff (x + 1) := keyPoly_coeff_pos hd_pos (by omega)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
  have hx1_pos : (0 : ℝ) < (x + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [div_mul_div_comm, div_mul_div_comm, Nat.add_sub_cancel,
    div_lt_div_iff₀ (mul_pos hx_pos hden1) (mul_pos hx1_pos hden2)]
  have hulc := keyPoly_strict_ulc hk1 (by omega : 1 ≤ m) hx0 (by omega : x + 1 ≤ k + m) hd_pos hd1
  rw [show k + m + 1 - x = n - x by omega, show k + m - x = n - 1 - x by omega] at hulc
  have heqL : ((n - x : ℕ) : ℝ) * (keyPoly k m d).coeff (x - 1) *
        (((x + 1 : ℕ) : ℝ) * (keyPoly k m d).coeff (x + 1)) =
      ((x + 1 : ℝ) * ((n - x : ℕ) : ℝ)) *
        ((keyPoly k m d).coeff (x - 1) * (keyPoly k m d).coeff (x + 1)) := by
    push_cast; ring
  have heqR : ((n - (x + 1) : ℕ) : ℝ) * (keyPoly k m d).coeff x *
        ((x : ℝ) * (keyPoly k m d).coeff x) =
      ((x : ℝ) * ((n - 1 - x : ℕ) : ℝ)) * ((keyPoly k m d).coeff x ^ 2) := by
    rw [show n - (x + 1) = n - 1 - x by omega]; ring
  rw [heqL, heqR]
  exact hulc

/-- **Lemma 2(e), non-strict $x$-monotonicity** (`\label{Lem2}`, `main.tex:872`):
for all $k < n$, $0 < x$, $x + 1 < n$, and $a, b \in (0, 1)$, $r_{n,k}(x) \le r_{n,k}(x + 1)$. -/
theorem lem2_e_mono_in_x {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hx1 : x + 1 < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    keyRatio n k a b x ≤ keyRatio n k a b (x + 1) := by
  by_cases hab : a + b = 1
  · rw [lem2_keyRatio_eq_one_of_add_eq_one hk hx0 (by omega) ha hb hab,
      lem2_keyRatio_eq_one_of_add_eq_one hk (by omega : 0 < x + 1) hx1 ha hb hab]
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [lem2_keyRatio_zero_locks hx0 (by omega) ha hb,
        lem2_keyRatio_zero_locks (by omega : 0 < x + 1) hx1 ha hb]
    · by_cases hk_top : k + 1 < n
      · exact (lem2_e_strictMono_in_x hk1 hk_top hx0 hx1 ha hb hab).le
      · have hkeq : k = n - 1 := by omega
        subst hkeq
        rw [lem2_keyRatio_eq_testQuality (by omega) hx0 (by omega) ha hb,
          lem2_keyRatio_eq_testQuality (by omega) (by omega : 0 < x + 1) hx1 ha hb]

end Lemma2E

section Remark3Monotonicity

private lemma keyPoly_succ_m_coeff (k m : ℕ) (d : ℝ) {y : ℕ} (hy : 1 ≤ y) :
    (keyPoly k (m + 1) d).coeff y =
      (keyPoly k m d).coeff (y - 1) + (keyPoly k m d).coeff y := by
  have hmul : keyPoly k (m + 1) d = (X + 1) * keyPoly k m d := by
    rw [keyPoly_def, keyPoly_def, pow_succ]
    ring
  rw [hmul, add_mul, one_mul, coeff_add]
  rcases y with _ | y'
  · omega
  · simp [coeff_X_mul]

/-- Polynomial representation of $p^-(x)$ depending on $(a, b)$ only through $c^{-1}$. -/
theorem pMinus_eq_keyPoly_div {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x ≤ n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    pMinus n k a b x =
      ((n - k : ℕ) : ℝ) / x *
        ((keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff (x - 1) /
          (keyPoly k (n - k) (testQuality a b)⁻¹).coeff x) := by
  rw [pMinus_def, lem2_poissonBinomProb_eq_keyPoly (by omega : k ≤ n - 1)
      (by omega : x - 1 ≤ n - 1) ha hb,
    lem2_poissonBinomProb_eq_keyPoly hk.le hxn ha hb]
  have ha0 : a ≠ 0 := ha.1.ne'
  have hb0 : b ≠ 0 := hb.1.ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  have hc_pos : 0 < (testQuality a b)⁻¹ := inv_pos.mpr (testQuality_pos ha hb)
  have hden : (keyPoly k (n - k) (testQuality a b)⁻¹).coeff x ≠ 0 :=
    (keyPoly_coeff_pos hc_pos (by omega : x ≤ k + (n - k))).ne'
  have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
  have hpow_x : (b / (1 - b)) ^ x = (b / (1 - b)) ^ (x - 1) * (b / (1 - b)) := by
    conv_lhs => rw [show x = (x - 1) + 1 by omega, pow_succ]
  have hpow_b : (1 - b) ^ (n - k) = (1 - b) ^ (n - 1 - k) * (1 - b) := by
    conv_lhs => rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]
  have hpow_bx : (b / (1 - b)) ^ (x - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hb0 hb1)
  have hpow_a : a ^ k ≠ 0 := pow_ne_zero _ ha0
  have hpow_1b : (1 - b) ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ hb1
  rw [hpow_x, hpow_b]
  field_simp

/-- Polynomial representation of $p^+(x)$ depending on $(a, b)$ only through $c^{-1}$. -/
theorem pPlus_eq_keyPoly_div {n k x : ℕ} (hk : k < n) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    pPlus n k a b x =
      ((n - k : ℕ) : ℝ) / ((n - x : ℕ) : ℝ) *
        ((keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff x /
          (keyPoly k (n - k) (testQuality a b)⁻¹).coeff x) := by
  rw [pPlus_def, lem2_poissonBinomProb_eq_keyPoly (by omega : k ≤ n - 1)
      (by omega : x ≤ n - 1) ha hb,
    lem2_poissonBinomProb_eq_keyPoly hk.le hxn.le ha hb]
  have ha0 : a ≠ 0 := ha.1.ne'
  have hb0 : b ≠ 0 := hb.1.ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  have hc_pos : 0 < (testQuality a b)⁻¹ := inv_pos.mpr (testQuality_pos ha hb)
  have hden : (keyPoly k (n - k) (testQuality a b)⁻¹).coeff x ≠ 0 :=
    (keyPoly_coeff_pos hc_pos (by omega : x ≤ k + (n - k))).ne'
  have hnx_ne : ((n - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_b : (1 - b) ^ (n - k) = (1 - b) ^ (n - 1 - k) * (1 - b) := by
    conv_lhs => rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]
  have hpow_bx : (b / (1 - b)) ^ x ≠ 0 := pow_ne_zero _ (div_ne_zero hb0 hb1)
  have hpow_a : a ^ k ≠ 0 := pow_ne_zero _ ha0
  have hpow_1b : (1 - b) ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ hb1
  rw [hpow_b]
  field_simp

/-- Linear balance $x p^-(x) + (n - x) p^+(x) = n - k$ for $k \le n$ and $0 < x < n$. -/
theorem rem3_sum_pMinus_pPlus {n k x : ℕ} (hk : k ≤ n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    (x : ℝ) * pMinus n k a b x + ((n - x : ℕ) : ℝ) * pPlus n k a b x = ((n - k : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hklt
  · simp [pMinus_def, pPlus_def]
  · rw [pMinus_eq_keyPoly_div hklt hx0 hxn.le ha hb, pPlus_eq_keyPoly_div hklt hxn ha hb]
    set d := (testQuality a b)⁻¹
    have hd_pos : 0 < d := inv_pos.mpr (testQuality_pos ha hb)
    have hden : (keyPoly k (n - k) d).coeff x ≠ 0 :=
      (keyPoly_coeff_pos hd_pos (by omega : x ≤ k + (n - k))).ne'
    have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
    have hnx_ne : ((n - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : (keyPoly k (n - k) d).coeff x =
        (keyPoly k (n - 1 - k) d).coeff (x - 1) + (keyPoly k (n - 1 - k) d).coeff x := by
      rw [show n - k = (n - 1 - k) + 1 by omega]
      exact keyPoly_succ_m_coeff k (n - 1 - k) d hx0
    calc (x : ℝ) * (((n - k : ℕ) : ℝ) / x *
            ((keyPoly k (n - 1 - k) d).coeff (x - 1) / (keyPoly k (n - k) d).coeff x)) +
          ((n - x : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) / ((n - x : ℕ) : ℝ) *
            ((keyPoly k (n - 1 - k) d).coeff x / (keyPoly k (n - k) d).coeff x))
        = ((n - k : ℕ) : ℝ) *
            (((keyPoly k (n - 1 - k) d).coeff (x - 1) + (keyPoly k (n - 1 - k) d).coeff x) /
              (keyPoly k (n - k) d).coeff x) := by
          field_simp
      _ = ((n - k : ℕ) : ℝ) := by rw [← hstep, div_self hden, mul_one]

/-- Explicit expression $p^+(x) = \frac{n - k}{n + x (r_{n,k}(x) - 1)}$ for $k < n$ and
$0 < x < n$. -/
theorem rem3_pPlus_eq_inv_linear {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    pPlus n k a b x = ((n - k : ℕ) : ℝ) / ((n : ℝ) + (x : ℝ) * (keyRatio n k a b x - 1)) := by
  have hsum := rem3_sum_pMinus_pPlus hk.le hx0 hxn ha hb
  rw [lem2_pMinus_eq_keyRatio_mul_pPlus hk hx0 hxn ha hb] at hsum
  have hcast : ((n - x : ℕ) : ℝ) = (n : ℝ) - x := Nat.cast_sub hxn.le
  rw [hcast] at hsum
  have hlin : pPlus n k a b x * ((n : ℝ) + (x : ℝ) * (keyRatio n k a b x - 1)) =
      ((n - k : ℕ) : ℝ) := by linarith
  have hpp_pos : 0 < pPlus n k a b x := pPlus_pos hk hx0 hxn ha hb
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_ne : (n : ℝ) + (x : ℝ) * (keyRatio n k a b x - 1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hlin
    linarith
  exact (eq_div_iff hden_ne).mpr hlin

/-- **Remark 3, strict decrease of $p^+(x)$** (`\label{Rem3}`, `main.tex:948`):
for $1 \le k < n$, $0 < x$, $x + 1 < n$, and $a, b \in (0, 1)$ with $a + b > 1$,
$p^+(x + 1) < p^+(x)$. -/
theorem rem3_pPlus_strictAnti_in_x {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n) (hx0 : 0 < x)
    (hx1 : x + 1 < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hab : 1 < a + b) :
    pPlus n k a b (x + 1) < pPlus n k a b x := by
  rw [rem3_pPlus_eq_inv_linear hk (by omega : 0 < x + 1) hx1 ha hb,
    rem3_pPlus_eq_inv_linear hk hx0 (by omega : x < n) ha hb]
  have hr_gt1 : 1 < keyRatio n k a b x :=
    lem2_keyRatio_gt_one_of_add_gt_one hk1 hk hx0 (by omega) ha hb hab
  have hr_mono : keyRatio n k a b x ≤ keyRatio n k a b (x + 1) :=
    lem2_e_mono_in_x hk hx0 hx1 ha hb
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_x : 0 < (n : ℝ) + (x : ℝ) * (keyRatio n k a b x - 1) := by
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hden_lt : (n : ℝ) + (x : ℝ) * (keyRatio n k a b x - 1) <
      (n : ℝ) + ((x + 1 : ℕ) : ℝ) * (keyRatio n k a b (x + 1) - 1) := by
    have hx_cast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
    rw [hx_cast]
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
    nlinarith
  exact div_lt_div_of_pos_left hnk_pos hden_x hden_lt

/-- **Remark 3, strict decrease of $p^-(x)$** (`\label{Rem3}`, `main.tex:948`):
for $1 \le k < n$, $0 < x < n$, and $a, b \in (0, 1)$ with $a + b > 1$,
$p^-(x + 1) < p^-(x)$. -/
theorem rem3_pMinus_strictAnti_in_x {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n) (hx0 : 0 < x)
    (hxn : x < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hab : 1 < a + b) :
    pMinus n k a b (x + 1) < pMinus n k a b x := by
  rw [pMinus_eq_keyPoly_div hk (by omega : 0 < x + 1) (by omega : x + 1 ≤ n) ha hb,
    pMinus_eq_keyPoly_div hk hx0 hxn.le ha hb]
  set d := (testQuality a b)⁻¹
  have hc_gt : 1 < testQuality a b := (testQuality_gt_one_iff ha hb).mpr hab
  have hd_pos : 0 < d := inv_pos.mpr (by linarith)
  have hd_lt : d < 1 := inv_lt_one_of_one_lt₀ hc_gt
  let m := n - 1 - k
  have hm_succ : n - k = m + 1 := by omega
  rw [hm_succ, show x + 1 - 1 = x by omega]
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
  have hx1_pos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden1 : 0 < (keyPoly k (m + 1) d).coeff (x + 1) :=
    keyPoly_coeff_pos hd_pos (by omega : x + 1 ≤ k + (m + 1))
  have hden2 : 0 < (keyPoly k (m + 1) d).coeff x :=
    keyPoly_coeff_pos hd_pos (by omega : x ≤ k + (m + 1))
  rw [div_mul_div_comm, div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos hx1_pos hden1) (mul_pos hx_pos hden2), mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hm_pos
  rw [keyPoly_succ_m_coeff k m d hx0, keyPoly_succ_m_coeff k m d (by omega : 1 ≤ x + 1),
    show x + 1 - 1 = x by omega]
  let q := keyPoly k m d
  let s := keyPoly (k - 1) m d
  have hid1 : ((k + m + 1 - x : ℕ) : ℝ) * q.coeff (x - 1) - (x : ℝ) * q.coeff x =
      (k : ℝ) * (1 - d) * s.coeff (x - 1) :=
    keyPoly_coeff_diff_identity hk1 hx0 (by omega : x ≤ k + m) d
  have hid2 : ((k + m - x : ℕ) : ℝ) * q.coeff x - ((x + 1 : ℕ) : ℝ) * q.coeff (x + 1) =
      (k : ℝ) * (1 - d) * s.coeff x := by
    by_cases hxm : x + 1 ≤ k + m
    · have h := keyPoly_coeff_diff_identity hk1 (by omega : 1 ≤ x + 1) hxm d
      rwa [show k + m + 1 - (x + 1) = k + m - x by omega, show x + 1 - 1 = x by omega] at h
    · have hdeg_q : q.degree ≤ ((k + m : ℕ) : WithBot ℕ) :=
        (keyPoly_hasUltraLogConcaveCoeffsAt k m hd_pos.le).1
      have hq0 : q.coeff (x + 1) = 0 := coeff_eq_zero_of_degree_lt
        (hdeg_q.trans_lt (WithBot.coe_lt_coe.mpr (by omega : k + m < x + 1)))
      have hdeg_s : s.degree ≤ ((k - 1 + m : ℕ) : WithBot ℕ) :=
        (keyPoly_hasUltraLogConcaveCoeffsAt (k - 1) m hd_pos.le).1
      have hs0 : s.coeff x = 0 := coeff_eq_zero_of_degree_lt
        (hdeg_s.trans_lt (WithBot.coe_lt_coe.mpr (by omega : k - 1 + m < x)))
      have hsub0 : k + m - x = 0 := by omega
      rw [hsub0, hq0, hs0]
      simp
  have hkm_cast : ((k + m + 1 - x : ℕ) : ℝ) = ((k + m - x : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : k + m + 1 - x = (k + m - x) + 1)
  have hqs_eq : keyPoly k m d = (C d * X + 1) * s := by
    dsimp [s]
    rw [keyPoly_def, keyPoly_def]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hq_prev : q.coeff (x - 1) =
      s.coeff (x - 1) + d * (if 2 ≤ x then s.coeff (x - 2) else 0) := by
    dsimp [q]
    rw [hqs_eq, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]
    rcases x with _ | x'
    · omega
    · rcases x' with _ | x''
      · simp
      · simp only [show x'' + 1 + 1 - 1 = x'' + 1 by omega,
          show 2 ≤ x'' + 1 + 1 by omega, ↓reduceIte,
          show x'' + 1 + 1 - 2 = x'' by omega, coeff_X_mul]
        ring
  have hq_cur : q.coeff x = s.coeff x + d * s.coeff (x - 1) := by
    dsimp [q]
    rw [hqs_eq, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]
    rcases x with _ | x'
    · omega
    · simp [coeff_X_mul]; ring
  have hx1_cast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
  have hbr_pos : 0 < s.coeff (x - 1) ^ 2 -
      (if 2 ≤ x then s.coeff (x - 2) else 0) * s.coeff x :=
    keyPoly_step_bracket_pos hk1 hk hx0 hxn hd_pos
  have hpoly_ident :
      ((x + 1 : ℕ) : ℝ) * (q.coeff x + q.coeff (x + 1)) * q.coeff (x - 1) -
          q.coeff x * ((x : ℝ) * (q.coeff (x - 1) + q.coeff x)) =
        (k : ℝ) * d * (1 - d) *
          (s.coeff (x - 1) ^ 2 - (if 2 ≤ x then s.coeff (x - 2) else 0) * s.coeff x) := by
    have he1 : (x : ℝ) * q.coeff x =
        (((k + m - x : ℕ) : ℝ) + 1) * q.coeff (x - 1) - (k : ℝ) * (1 - d) * s.coeff (x - 1) := by
      rw [hkm_cast] at hid1; linarith
    have he2 : ((x + 1 : ℕ) : ℝ) * q.coeff (x + 1) =
        ((k + m - x : ℕ) : ℝ) * q.coeff x - (k : ℝ) * (1 - d) * s.coeff x := by linarith
    calc ((x + 1 : ℕ) : ℝ) * (q.coeff x + q.coeff (x + 1)) * q.coeff (x - 1) -
            q.coeff x * ((x : ℝ) * (q.coeff (x - 1) + q.coeff x))
        = q.coeff (x - 1) * q.coeff x +
            (((x + 1 : ℕ) : ℝ) * q.coeff (x + 1)) * q.coeff (x - 1) -
            ((x : ℝ) * q.coeff x) * q.coeff x := by rw [hx1_cast]; ring
      _ = q.coeff (x - 1) * q.coeff x +
            (((k + m - x : ℕ) : ℝ) * q.coeff x - (k : ℝ) * (1 - d) * s.coeff x) * q.coeff (x - 1) -
            ((((k + m - x : ℕ) : ℝ) + 1) * q.coeff (x - 1) -
              (k : ℝ) * (1 - d) * s.coeff (x - 1)) * q.coeff x := by rw [he2, he1]
      _ = (k : ℝ) * (1 - d) * (q.coeff x * s.coeff (x - 1) - q.coeff (x - 1) * s.coeff x) := by ring
      _ = (k : ℝ) * d * (1 - d) *
            (s.coeff (x - 1) ^ 2 - (if 2 ≤ x then s.coeff (x - 2) else 0) * s.coeff x) := by
          rw [hq_prev, hq_cur]; ring
  have hrhs_pos : 0 < (k : ℝ) * d * (1 - d) *
      (s.coeff (x - 1) ^ 2 - (if 2 ≤ x then s.coeff (x - 2) else 0) * s.coeff x) :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hk1) hd_pos) (sub_pos.mpr hd_lt)) hbr_pos
  have hgoal_pos : 0 <
      q.coeff (x - 1) * (((x + 1 : ℕ) : ℝ) * (q.coeff x + q.coeff (x + 1))) -
        q.coeff x * ((x : ℝ) * (q.coeff (x - 1) + q.coeff x)) := by
    have hgoal_eq :
        q.coeff (x - 1) * (((x + 1 : ℕ) : ℝ) * (q.coeff x + q.coeff (x + 1))) -
          q.coeff x * ((x : ℝ) * (q.coeff (x - 1) + q.coeff x)) =
        ((x + 1 : ℕ) : ℝ) * (q.coeff x + q.coeff (x + 1)) * q.coeff (x - 1) -
          q.coeff x * ((x : ℝ) * (q.coeff (x - 1) + q.coeff x)) := by ring
    rw [hgoal_eq, hpoly_ident]
    exact hrhs_pos
  exact sub_pos.mp hgoal_pos

end Remark3Monotonicity

end Papers.arxiv_2307_01810
