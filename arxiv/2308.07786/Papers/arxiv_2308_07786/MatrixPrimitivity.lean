module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2308_07786.Defs

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Primitivity of Vertical Scaling Matrices

This module formalizes Section 3.3 of Jiang and Ruan (`arXiv:2308.07786v2`), establishing
primitivity criteria for the level-$k$ vertical scaling matrices $\overline{M}_k$ and
$\underline{M}_k$, together with shared De Bruijn walk bounds used in the graph-theoretic
analysis.

## Main declarations

- `Papers.arxiv_2308_07786.GenAffineFIF.upperMat_pow_entry_le`: entrywise bound
  $(\overline{M}_k^k)_{r, j} \le (s^*)^k$ via the unique length-$k$ De Bruijn walk.
- `Papers.arxiv_2308_07786.GenAffineFIF.card_zero_entries_lowerMat_pow_le`: bound
  $\#\{(r, j) : (\underline{M}_k^k)_{r, j} = 0\} \le 2 m k N^{k-1}$.
- `Papers.arxiv_2308_07786.GenAffineFIF.upperMat_pow_pos`,
  `Papers.arxiv_2308_07786.GenAffineFIF.isPrimitive_upperMat`: Lemma 3.6 (`lem:primitive`).
- `Papers.arxiv_2308_07786.GenAffineFIF.zeroMult_le_sub_two_of_one_le_gammaInf`:
  Lemma 3.7 (`lem:gamma-1-p`).
- `Papers.arxiv_2308_07786.GenAffineFIF.exists_row_col_pos_card_lowerMat`:
  Lemma 3.8 (`lem:zero point separation`).
- `Papers.arxiv_2308_07786.GenAffineFIF.exists_row_col_pos_card_lowerMat_pow`:
  Lemma 3.9 (`lem:mk positive`).
- `Papers.arxiv_2308_07786.isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one`,
  `Papers.arxiv_2308_07786.isPrimitive_of_isIrreducible_of_pos_diag`:
  period-1 primitivity criterion and Lemma 3.10 (`lem:prim-crit`).
- `Papers.arxiv_2308_07786.GenAffineFIF.exists_isPrimitive_lowerMat`,
  `Papers.arxiv_2308_07786.GenAffineFIF.exists_isPrimitive_lowerMat_of_gammaInf`:
  Theorem 3.11 (`th:4-11`) and Theorem 2.1(4) (`thm:Main-Results-1`).
-/

public section

open Set Finset
open scoped BigOperators

namespace Papers.arxiv_2308_07786

/-! ### Private Arithmetic and De Bruijn Walk Engine -/

private lemma nat_pow_split {N k t : ℕ} (ht : t ≤ k) : N ^ t * N ^ (k - t) = N ^ k := by
  rw [← pow_add, Nat.add_sub_cancel' ht]

private lemma nat_mul_pow_pred {N k : ℕ} (hk : 1 ≤ k) : N * N ^ (k - 1) = N ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']

private lemma nat_pow_pred_mul {N k : ℕ} (hk : 1 ≤ k) : N ^ (k - 1) * N = N ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]

private lemma nat_mul_add_div_eq {a b d : ℕ} (hd : 0 < d) (hb : b < d) :
    (a * d + b) / d = a := by
  rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma nat_mul_add_mod_eq {a b d : ℕ} (hb : b < d) : (a * d + b) % d = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

private lemma nat_div_pow_lt {N k t : ℕ} (hN : 0 < N) (ht : t ≤ k) (j : Fin (N ^ k)) :
    j.1 / N ^ (k - t) < N ^ t := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - t)), nat_pow_split ht]; exact j.isLt

private lemma nat_mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  calc a * d + b < a * d + d := Nat.add_lt_add_left hb _
    _ = (a + 1) * d := by ring
    _ ≤ c * d := Nat.mul_le_mul_right d ha

/-- The `t`-th vertex along the unique length-`k` De Bruijn walk from `r` to `j`. -/
private def deBruijnWalk (N k : ℕ) (hN : 0 < N) (r j : Fin (N ^ k)) (t : ℕ) (ht : t ≤ k) :
    Fin (N ^ k) :=
  ⟨(r.1 % N ^ (k - t)) * N ^ t + j.1 / N ^ (k - t), by
    have h := nat_mul_add_lt_mul (Nat.mod_lt r.1 (pow_pos hN (k - t))) (nat_div_pow_lt hN ht j)
    rwa [← pow_add, Nat.sub_add_cancel ht] at h⟩

private lemma deBruijnWalk_zero (N k : ℕ) (hN : 0 < N) (r j : Fin (N ^ k)) :
    deBruijnWalk N k hN r j 0 (Nat.zero_le k) = r := by
  ext; simp [deBruijnWalk, Nat.mod_eq_of_lt r.isLt, Nat.div_eq_of_lt j.isLt]

private lemma deBruijnWalk_self (N k : ℕ) (hN : 0 < N) (r j : Fin (N ^ k)) :
    deBruijnWalk N k hN r j k le_rfl = j := by
  ext; change (r.1 % N ^ (k - k)) * N ^ k + j.1 / N ^ (k - k) = j.1
  rw [Nat.sub_self, pow_zero, Nat.mod_one, zero_mul, zero_add, Nat.div_one]

private lemma deBruijnWalk_div (N k : ℕ) (hN : 0 < N) (r j : Fin (N ^ k)) {t : ℕ} (ht : t ≤ k) :
    (deBruijnWalk N k hN r j t ht).1 / N ^ t = r.1 % N ^ (k - t) :=
  nat_mul_add_div_eq (pow_pos hN t) (nat_div_pow_lt hN ht j)

private lemma deBruijnWalk_mod (N k : ℕ) (hN : 0 < N) (r j : Fin (N ^ k)) {t : ℕ} (ht : t ≤ k) :
    (deBruijnWalk N k hN r j t ht).1 % N ^ t = j.1 / N ^ (k - t) :=
  nat_mul_add_mod_eq (nat_div_pow_lt hN ht j)

private lemma deBruijnWalk_edge (N k : ℕ) (hN : 0 < N) (r j : Fin (N ^ k)) {t : ℕ} (ht : t < k) :
    (deBruijnWalk N k hN r j (t + 1) ht).1 / N =
      (deBruijnWalk N k hN r j t ht.le).1 % N ^ (k - 1) := by
  set s := k - (t + 1)
  have hkt : k - t = s + 1 := by omega
  have hpow_st : N ^ s * N ^ t = N ^ (k - 1) := by rw [← pow_add]; congr 1; omega
  have h_lhs : (deBruijnWalk N k hN r j (t + 1) ht).1 / N =
      (r.1 % N ^ s) * N ^ t + j.1 / N ^ (s + 1) := by
    change ((r.1 % N ^ s) * N ^ (t + 1) + j.1 / N ^ s) / N = _
    rw [pow_succ, ← mul_assoc, mul_comm _ N, Nat.mul_add_div hN, Nat.div_div_eq_div_mul, ← pow_succ]
  have h_rhs : (deBruijnWalk N k hN r j t ht.le).1 % N ^ (k - 1) =
      (r.1 % N ^ s) * N ^ t + j.1 / N ^ (s + 1) := by
    change ((r.1 % N ^ (k - t)) * N ^ t + j.1 / N ^ (k - t)) % N ^ (k - 1) = _
    rw [hkt]
    have hsplit_r : r.1 % N ^ (s + 1) = ((r.1 % N ^ (s + 1)) / N ^ s) * N ^ s + r.1 % N ^ s := by
      have h1 := (Nat.div_add_mod (r.1 % N ^ (s + 1)) (N ^ s)).symm
      rwa [mul_comm (N ^ s), Nat.mod_mod_of_dvd _ (pow_dvd_pow N (Nat.le_succ s))] at h1
    have hlt : (r.1 % N ^ s) * N ^ t + j.1 / N ^ (s + 1) < N ^ (k - 1) := by
      rw [← hpow_st]
      exact nat_mul_add_lt_mul (Nat.mod_lt _ (pow_pos hN s))
        (by rw [← hkt]; exact nat_div_pow_lt hN ht.le j)
    have hrew : (r.1 % N ^ (s + 1)) * N ^ t + j.1 / N ^ (s + 1) =
        ((r.1 % N ^ (s + 1)) / N ^ s) * N ^ (k - 1) +
          ((r.1 % N ^ s) * N ^ t + j.1 / N ^ (s + 1)) := by
      conv_lhs => rw [hsplit_r]
      rw [← hpow_st]; ring
    rw [hrew, nat_mul_add_mod_eq hlt]
  rw [h_lhs, h_rhs]

/-- Entries of the `m`-th power of a De Bruijn-supported matrix vanish off the shift relation. -/
private lemma deBruijn_pow_eq_zero_of_ne {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ}
    (hsupp : ∀ u v : Fin (N ^ k), v.1 / N ≠ u.1 % N ^ (k - 1) → A u v = 0)
    {m : ℕ} (hm : m ≤ k) {r j : Fin (N ^ k)} (hne : j.1 / N ^ m ≠ r.1 % N ^ (k - m)) :
    (A ^ m) r j = 0 := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Nat.div_one, Nat.sub_zero, Nat.mod_eq_of_lt r.isLt] at hne ⊢
    exact by simp [show r ≠ j from fun h ↦ hne (by rw [h])]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases h1 : u.1 / N ^ m = r.1 % N ^ (k - m)
    · by_cases h2 : j.1 / N = u.1 % N ^ (k - 1)
      · exfalso; apply hne
        have hdiv : j.1 / N ^ (m + 1) = (j.1 / N) / N ^ m := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
        have hpow : N ^ (k - 1) = N ^ m * N ^ (k - 1 - m) := by rw [← pow_add]; congr 1; omega
        rw [hdiv, h2, hpow, Nat.mod_mul, Nat.add_comm, Nat.mul_comm (N ^ m),
          nat_mul_add_div_eq (pow_pos hN m) (Nat.mod_lt _ (pow_pos hN m)),
          h1, Nat.mod_mod_of_dvd _ (pow_dvd_pow N (by omega))]
        congr 2; omega
      · rw [hsupp u j h2, mul_zero]
    · rw [ih (by omega) h1, zero_mul]

/-- The `m`-th power along the De Bruijn walk equals the product of the first `m` edge weights. -/
private lemma deBruijn_pow_walk_eq_prod {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ}
    (hsupp : ∀ u v : Fin (N ^ k), v.1 / N ≠ u.1 % N ^ (k - 1) → A u v = 0)
    (r j : Fin (N ^ k)) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (A ^ m) r (deBruijnWalk N k hN r j m hm) =
        ∏ t : Fin m, A (deBruijnWalk N k hN r j t.1 (by omega))
          (deBruijnWalk N k hN r j (t.1 + 1) (by omega))
  | 0, _ => by simp [deBruijnWalk_zero]
  | m + 1, hm => by
    rw [pow_succ, Matrix.mul_apply]
    set w_m := deBruijnWalk N k hN r j m (by omega)
    set w_m1 := deBruijnWalk N k hN r j (m + 1) hm
    rw [Finset.sum_eq_single w_m]
    · rw [deBruijn_pow_walk_eq_prod hN hsupp r j m (by omega), Fin.prod_univ_castSucc]; rfl
    · intro u _ hu
      by_cases h1 : u.1 / N ^ m = r.1 % N ^ (k - m)
      · by_cases h2 : w_m1.1 / N = u.1 % N ^ (k - 1)
        · exfalso; apply hu
          have hdvd : N ^ m ∣ N ^ (k - 1) := pow_dvd_pow N (by omega)
          have hmod_eq : u.1 % N ^ m = w_m.1 % N ^ m := by
            rw [← Nat.mod_mod_of_dvd u.1 hdvd, ← h2, deBruijnWalk_edge N k hN r j hm,
              Nat.mod_mod_of_dvd w_m.1 hdvd]
          have hdiv_eq : u.1 / N ^ m = w_m.1 / N ^ m := by
            rw [h1, deBruijnWalk_div N k hN r j (by omega)]
          ext; rw [← Nat.div_add_mod u.1 (N ^ m), ← Nat.div_add_mod w_m.1 (N ^ m), hdiv_eq, hmod_eq]
        · rw [hsupp u w_m1 h2, mul_zero]
      · rw [deBruijn_pow_eq_zero_of_ne hN hsupp (by omega) h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact formula for `(A ^ k) r j` of any De Bruijn-supported `N^k × N^k` matrix. -/
private lemma deBruijn_pow_eq_prod {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ}
    (hsupp : ∀ u v : Fin (N ^ k), v.1 / N ≠ u.1 % N ^ (k - 1) → A u v = 0)
    (r j : Fin (N ^ k)) :
    (A ^ k) r j =
      ∏ t : Fin k, A (deBruijnWalk N k hN r j t.1 (by omega))
        (deBruijnWalk N k hN r j (t.1 + 1) (by omega)) := by
  have h := deBruijn_pow_walk_eq_prod hN hsupp r j k le_rfl
  rwa [deBruijnWalk_self] at h

private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ (m : ℕ) (i j : ι), 0 ≤ (A ^ m) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (matrix_pow_nonneg hA m i u) (hA u j)

private lemma exists_pos_of_sum_pos {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : 0 < ∑ i, f i) :
    ∃ i : ι, 0 < f i := by
  by_contra hnot; push Not at hnot
  linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hnot i]

private lemma pos_and_pos_of_mul_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a * b) :
    0 < a ∧ 0 < b :=
  ⟨lt_of_le_of_ne ha fun h ↦ by simp [← h] at hab,
   lt_of_le_of_ne hb fun h ↦ by simp [← h] at hab⟩

/-- Source vertex corresponding to a basic entry `(i, v)` in a De Bruijn matrix. -/
private def edgeSrc (N k : ℕ) (hN : 0 < N) (hk : 1 ≤ k) (i : Fin N) (v : Fin (N ^ k)) :
    Fin (N ^ k) :=
  ⟨i.1 * N ^ (k - 1) + v.1 / N, by
    have hv : v.1 / N < N ^ (k - 1) := by
      rw [Nat.div_lt_iff_lt_mul hN, nat_pow_pred_mul hk]; exact v.isLt
    have h := nat_mul_add_lt_mul i.isLt hv
    rwa [nat_mul_pow_pred hk] at h⟩

/-- At most `N ^ (k - 1)` pairs `(r, j)` traverse a given De Bruijn edge `(u, v)` at step `t`. -/
private lemma card_deBruijnWalk_edge_fiber_le (N k : ℕ) (hN : 0 < N) (t : Fin k)
    (u v : Fin (N ^ k)) :
    (Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦
      deBruijnWalk N k hN p.1 p.2 t.1 (by omega) = u ∧
      deBruijnWalk N k hN p.1 p.2 (t.1 + 1) (by omega) = v).card ≤ N ^ (k - 1) := by
  let S := Finset.univ.filter fun p : Fin (N ^ k) × Fin (N ^ k) ↦
    deBruijnWalk N k hN p.1 p.2 t.1 (by omega) = u ∧
    deBruijnWalk N k hN p.1 p.2 (t.1 + 1) (by omega) = v
  let f : Fin (N ^ k) × Fin (N ^ k) → Fin (N ^ t.1) × Fin (N ^ (k - 1 - t.1)) := fun p ↦
    (⟨p.1.1 / N ^ (k - t.1), nat_div_pow_lt hN (by omega) p.1⟩,
     ⟨p.2.1 % N ^ (k - 1 - t.1), Nat.mod_lt _ (pow_pos hN (k - 1 - t.1))⟩)
  have hinj : Set.InjOn f S := fun p₁ hp₁ p₂ hp₂ hf ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 := deBruijnWalk_div N k hN p₁.1 p₁.2 (t := t.1) (by omega)
    have h2 := deBruijnWalk_div N k hN p₂.1 p₂.2 (t := t.1) (by omega)
    have h3 := deBruijnWalk_mod N k hN p₁.1 p₁.2 (t := t.1 + 1) (by omega)
    have h4 := deBruijnWalk_mod N k hN p₂.1 p₂.2 (t := t.1 + 1) (by omega)
    have hsub : k - (t.1 + 1) = k - 1 - t.1 := by omega
    rw [hp₁.1] at h1; rw [hp₂.1] at h2; rw [hp₁.2, hsub] at h3; rw [hp₂.2, hsub] at h4
    have hf1 : p₁.1.1 / N ^ (k - t.1) = p₂.1.1 / N ^ (k - t.1) := congrArg (fun q ↦ q.1.1) hf
    have hf2 : p₁.2.1 % N ^ (k - 1 - t.1) = p₂.2.1 % N ^ (k - 1 - t.1) :=
      congrArg (fun q ↦ q.2.1) hf
    ext
    · rw [← Nat.div_add_mod p₁.1.1 (N ^ (k - t.1)), ← Nat.div_add_mod p₂.1.1 (N ^ (k - t.1)),
        hf1, ← h1, ← h2]
    · rw [← Nat.div_add_mod p₁.2.1 (N ^ (k - 1 - t.1)),
        ← Nat.div_add_mod p₂.2.1 (N ^ (k - 1 - t.1)), ← h3, ← h4, hf2]
  have hexp : t.1 + (k - 1 - t.1) = k - 1 := by omega
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin (N ^ t.1) × Fin (N ^ (k - 1 - t.1))) := Finset.card_le_univ _
    _ = N ^ (k - 1) := by simp [← pow_add, hexp]

/-- At most one diagonal index `j` visits vertex `u` at step `t` along its cyclic De Bruijn walk. -/
private lemma card_deBruijnWalk_diag_fiber_le (N k : ℕ) (hN : 0 < N) (t : Fin k)
    (u v : Fin (N ^ k)) :
    (Finset.univ.filter fun j : Fin (N ^ k) ↦
      deBruijnWalk N k hN j j t.1 (by omega) = u ∧
      deBruijnWalk N k hN j j (t.1 + 1) (by omega) = v).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  have h1 := deBruijnWalk_div N k hN j₁ j₁ (t := t.1) (by omega)
  have h2 := deBruijnWalk_div N k hN j₂ j₂ (t := t.1) (by omega)
  have h3 := deBruijnWalk_mod N k hN j₁ j₁ (t := t.1) (by omega)
  have h4 := deBruijnWalk_mod N k hN j₂ j₂ (t := t.1) (by omega)
  rw [hj₁.1] at h1 h3; rw [hj₂.1] at h2 h4
  ext; rw [← Nat.div_add_mod j₁.1 (N ^ (k - t.1)), ← Nat.div_add_mod j₂.1 (N ^ (k - t.1)),
    ← h3, ← h4, ← h1, ← h2]

/-! ### Shared De Bruijn Bounds -/

namespace GenAffineFIF

variable (G : GenAffineFIF)

private lemma upperMat_support (k : ℕ) (hk : 1 ≤ k) (u v : Fin (G.N ^ k))
    (hne : v.1 / G.N ≠ u.1 % G.N ^ (k - 1)) : G.upperMat k hk u v = 0 := by
  rw [upperMat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma lowerMat_support (k : ℕ) (hk : 1 ≤ k) (u v : Fin (G.N ^ k))
    (hne : v.1 / G.N ≠ u.1 % G.N ^ (k - 1)) : G.lowerMat k hk u v = 0 := by
  rw [lowerMat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Entrywise upper bound $(\overline{M}_k^k)_{r, j} \le (s^*)^k$ via the unique length-$k$
De Bruijn walk from $r$ to $j$. -/
theorem upperMat_pow_entry_le (k : ℕ) (hk : 1 ≤ k) (r j : Fin (G.N ^ k)) :
    (G.upperMat k hk ^ k) r j ≤ G.maxAbsS ^ k := by
  rw [deBruijn_pow_eq_prod G.N_pos (G.upperMat_support k hk) r j]
  calc
    ∏ t : Fin k, G.upperMat k hk (deBruijnWalk G.N k G.N_pos r j t.1 (by omega))
        (deBruijnWalk G.N k G.N_pos r j (t.1 + 1) (by omega))
        ≤ ∏ _t : Fin k, G.maxAbsS :=
          Finset.prod_le_prod₀ (fun t _ ↦ G.upperMat_nonneg k hk _ _) fun t _ ↦ by
            rw [upperMat_apply]; split_ifs
            · exact G.sBar_le_maxAbsS k _ _
            · exact G.maxAbsS_nonneg
    _ = G.maxAbsS ^ k := by simp

/-- At most $2m$ basic entries $\underline{s}_{i, j}^k$ vanish when $S_i$ have $m$ total zeros. -/
private lemma card_zero_basic_sUnder_le
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) (k : ℕ) :
    (Finset.univ.filter fun p : Fin G.N × Fin (G.N ^ k) ↦ G.sUnder k p.1 p.2 = 0).card ≤
      2 * ∑ i : Fin G.N, (hfin i).toFinset.card := by
  classical
  have hpart : (Finset.univ.filter fun p : Fin G.N × Fin (G.N ^ k) ↦ G.sUnder k p.1 p.2 = 0).card =
      ∑ i : Fin G.N, (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ G.sUnder k i j = 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ G.sUnder k i j = 0) ⊆
      (hfin i).toFinset.biUnion fun x ↦
        Finset.univ.filter fun j : Fin (G.N ^ k) ↦ x ∈ subIcc G.N G.x₀ G.xN k j := by
    intro j hj
    obtain ⟨x, hxI, hxEq⟩ := G.exists_eq_sUnder k i j
    exact Finset.mem_biUnion.mpr ⟨x, (hfin i).mem_toFinset.mpr
      ⟨subIcc_subset_Icc G.N_pos G.hx.le k j hxI,
        abs_eq_zero.mp (hxEq.trans (Finset.mem_filter.mp hj).2)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxI⟩⟩
  have hle2 : ∀ x : ℝ,
      (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ x ∈ subIcc G.N G.x₀ G.xN k j).card ≤ 2 := by
    intro x
    set S := Finset.univ.filter fun j : Fin (G.N ^ k) ↦ x ∈ subIcc G.N G.x₀ G.xN k j
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    by_cases hne : (S.image Fin.val).Nonempty
    · obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
      have hj₀ : x ∈ subIcc G.N G.x₀ G.xN k j₀ := (Finset.mem_filter.mp hj₀S).2
      have hsubV : S.image Fin.val ⊆ {j₀.1, j₀.1 + 1} := fun b hb ↦ by
        have hge : j₀.1 ≤ b := hj₀_eq ▸ Finset.min'_le _ b hb
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hb
        have hj : x ∈ subIcc G.N G.x₀ G.xN k j := (Finset.mem_filter.mp hjS).2
        rw [subIcc_def] at hj₀ hj
        have h1 : (j.1 : ℝ) / (G.N : ℝ) ^ k ≤ ((j₀.1 : ℝ) + 1) / (G.N : ℝ) ^ k :=
          le_of_mul_le_mul_right (by linarith [hj.1, hj₀.2]) G.length_pos
        have hle : j.1 ≤ j₀.1 + 1 := by
          exact_mod_cast (div_le_div_iff_of_pos_right (pow_pos G.N_cast_pos k)).mp h1
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsubV).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  calc
    (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ G.sUnder k i j = 0).card
        ≤ ∑ x ∈ (hfin i).toFinset,
            (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ x ∈ subIcc G.N G.x₀ G.xN k j).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ (hfin i).toFinset, 2 := Finset.sum_le_sum fun x _ ↦ hle2 x
    _ = 2 * (hfin i).toFinset.card := by simp [mul_comm]

/-- A vanishing entry of $\underline{M}_k^k$ witnesses a vanishing basic entry along its walk. -/
private lemma exists_zero_basic_of_lowerMat_pow_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {r j : Fin (G.N ^ k)} (h0 : (G.lowerMat k hk ^ k) r j = 0) :
    ∃ iv : Fin G.N × Fin (G.N ^ k), G.sUnder k iv.1 iv.2 = 0 ∧
      ∃ t : Fin k,
        deBruijnWalk G.N k G.N_pos r j t.1 (by omega) = edgeSrc G.N k G.N_pos hk iv.1 iv.2 ∧
        deBruijnWalk G.N k G.N_pos r j (t.1 + 1) (by omega) = iv.2 := by
  rw [deBruijn_pow_eq_prod G.N_pos (G.lowerMat_support k hk) r j, Finset.prod_eq_zero_iff] at h0
  obtain ⟨t, -, ht0⟩ := h0
  set u := deBruijnWalk G.N k G.N_pos r j t.1 (by omega)
  set v := deBruijnWalk G.N k G.N_pos r j (t.1 + 1) (by omega)
  have hedge : v.1 / G.N = u.1 % G.N ^ (k - 1) := deBruijnWalk_edge G.N k G.N_pos r j t.isLt
  let i : Fin G.N := ⟨u.1 / G.N ^ (k - 1), by
    rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1)), nat_mul_pow_pred hk]; exact u.isLt⟩
  have hs0 : G.sUnder k i v = 0 := by
    rwa [lowerMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd hedge h] at ht0
  have hu_eq : u = edgeSrc G.N k G.N_pos hk i v := by
    ext; change u.1 = (u.1 / G.N ^ (k - 1)) * G.N ^ (k - 1) + v.1 / G.N
    rw [hedge, mul_comm, Nat.div_add_mod]
  exact ⟨(i, v), hs0, t, hu_eq, rfl⟩

/-- Zero entries of $\underline{M}_k^k$ number at most $2 m k N^{k-1}$, where $m$ is the total
number of zeros of $S_1, \dots, S_N$ on $I$. -/
theorem card_zero_entries_lowerMat_pow_le
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun p : Fin (G.N ^ k) × Fin (G.N ^ k) ↦
      (G.lowerMat k hk ^ k) p.1 p.2 = 0).card ≤
      2 * (∑ i : Fin G.N, (hfin i).toFinset.card) * k * G.N ^ (k - 1) := by
  set ZB := Finset.univ.filter fun iv : Fin G.N × Fin (G.N ^ k) ↦ G.sUnder k iv.1 iv.2 = 0
  have hsub : (Finset.univ.filter fun p : Fin (G.N ^ k) × Fin (G.N ^ k) ↦
      (G.lowerMat k hk ^ k) p.1 p.2 = 0) ⊆
      ZB.biUnion fun iv ↦ Finset.univ.biUnion fun t : Fin k ↦
        Finset.univ.filter fun p : Fin (G.N ^ k) × Fin (G.N ^ k) ↦
          deBruijnWalk G.N k G.N_pos p.1 p.2 t.1 (by omega) = edgeSrc G.N k G.N_pos hk iv.1 iv.2 ∧
          deBruijnWalk G.N k G.N_pos p.1 p.2 (t.1 + 1) (by omega) = iv.2 := fun p hp ↦ by
    obtain ⟨iv, hiv, t, ht⟩ :=
      G.exists_zero_basic_of_lowerMat_pow_eq_zero hk (Finset.mem_filter.mp hp).2
    exact Finset.mem_biUnion.mpr ⟨iv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv⟩,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ht⟩⟩⟩
  calc
    (Finset.univ.filter fun p : Fin (G.N ^ k) × Fin (G.N ^ k) ↦
        (G.lowerMat k hk ^ k) p.1 p.2 = 0).card
        ≤ ∑ iv ∈ ZB, ∑ t : Fin k,
            (Finset.univ.filter fun p : Fin (G.N ^ k) × Fin (G.N ^ k) ↦
              deBruijnWalk G.N k G.N_pos p.1 p.2 t.1 (by omega) =
                edgeSrc G.N k G.N_pos hk iv.1 iv.2 ∧
              deBruijnWalk G.N k G.N_pos p.1 p.2 (t.1 + 1) (by omega) = iv.2).card :=
          (Finset.card_le_card hsub).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    _ ≤ ∑ _iv ∈ ZB, ∑ _t : Fin k, G.N ^ (k - 1) :=
          Finset.sum_le_sum fun iv _ ↦ Finset.sum_le_sum fun t _ ↦
            card_deBruijnWalk_edge_fiber_le G.N k G.N_pos t _ _
    _ = ZB.card * (k * G.N ^ (k - 1)) := by simp
    _ ≤ (2 * ∑ i : Fin G.N, (hfin i).toFinset.card) * (k * G.N ^ (k - 1)) :=
          Nat.mul_le_mul_right _ (G.card_zero_basic_sUnder_le hfin k)
    _ = 2 * (∑ i : Fin G.N, (hfin i).toFinset.card) * k * G.N ^ (k - 1) := by ring

private lemma card_zero_diag_lowerMat_pow_le
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ (G.lowerMat k hk ^ k) j j = 0).card ≤
      2 * (∑ i : Fin G.N, (hfin i).toFinset.card) * k := by
  set ZB := Finset.univ.filter fun iv : Fin G.N × Fin (G.N ^ k) ↦ G.sUnder k iv.1 iv.2 = 0
  have hsub : (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ (G.lowerMat k hk ^ k) j j = 0) ⊆
      ZB.biUnion fun iv ↦ Finset.univ.biUnion fun t : Fin k ↦
        Finset.univ.filter fun j : Fin (G.N ^ k) ↦
          deBruijnWalk G.N k G.N_pos j j t.1 (by omega) = edgeSrc G.N k G.N_pos hk iv.1 iv.2 ∧
          deBruijnWalk G.N k G.N_pos j j (t.1 + 1) (by omega) = iv.2 := fun j hj ↦ by
    obtain ⟨iv, hiv, t, ht⟩ :=
      G.exists_zero_basic_of_lowerMat_pow_eq_zero hk (Finset.mem_filter.mp hj).2
    exact Finset.mem_biUnion.mpr ⟨iv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv⟩,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩⟩⟩
  calc
    (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ (G.lowerMat k hk ^ k) j j = 0).card
        ≤ ∑ iv ∈ ZB, ∑ t : Fin k,
            (Finset.univ.filter fun j : Fin (G.N ^ k) ↦
              deBruijnWalk G.N k G.N_pos j j t.1 (by omega) =
                edgeSrc G.N k G.N_pos hk iv.1 iv.2 ∧
              deBruijnWalk G.N k G.N_pos j j (t.1 + 1) (by omega) = iv.2).card :=
          (Finset.card_le_card hsub).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    _ ≤ ∑ _iv ∈ ZB, ∑ _t : Fin k, 1 :=
          Finset.sum_le_sum fun iv _ ↦ Finset.sum_le_sum fun t _ ↦
            card_deBruijnWalk_diag_fiber_le G.N k G.N_pos t _ _
    _ = ZB.card * k := by simp
    _ ≤ 2 * (∑ i : Fin G.N, (hfin i).toFinset.card) * k :=
          Nat.mul_le_mul_right k (G.card_zero_basic_sUnder_le hfin k)

/-! ### Primitivity of $\overline{M}_k$ and Strictly Positive $\underline{M}_k$ -/

/-- If no $S_i$ vanishes identically on any non-degenerate subinterval of $I$, then
$(\overline{M}_k)^k$ has strictly positive entries for every $k \ge 1$. -/
theorem upperMat_pow_pos
    (hS : ∀ i : Fin G.N, ∀ a b : ℝ, G.x₀ ≤ a → a < b → b ≤ G.xN → ∃ x ∈ Icc a b, G.S i x ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) (r j : Fin (G.N ^ k)) :
    0 < (G.upperMat k hk ^ k) r j := by
  rw [deBruijn_pow_eq_prod G.N_pos (G.upperMat_support k hk) r j]
  refine Finset.prod_pos fun t _ ↦ ?_
  set v := deBruijnWalk G.N k G.N_pos r j (t.1 + 1) (by omega)
  rw [upperMat_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd (deBruijnWalk_edge G.N k G.N_pos r j t.isLt) h]
  have hsub := subIcc_subset_Icc G.N_pos G.hx.le k v
  have hlt := subIccLeft_lt_subIccRight G.N_pos G.hx k v
  rw [subIcc_eq_Icc] at hsub
  obtain ⟨x, hx, hne⟩ := hS _ _ _ (hsub ⟨le_rfl, hlt.le⟩).1 hlt (hsub ⟨hlt.le, le_rfl⟩).2
  exact lt_of_lt_of_le (abs_pos.mpr hne) (G.abs_S_le_sBar (by rwa [subIcc_eq_Icc]))

/-- If no $S_i$ vanishes identically on any non-degenerate subinterval of $I$, then
$\overline{M}_k$ is primitive for every $k \ge 1$. -/
theorem isPrimitive_upperMat
    (hS : ∀ i : Fin G.N, ∀ a b : ℝ, G.x₀ ≤ a → a < b → b ≤ G.xN → ∃ x ∈ Icc a b, G.S i x ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) : (G.upperMat k hk).IsPrimitive :=
  ⟨G.upperMat_nonneg k hk, k, hk, G.upperMat_pow_pos hS k hk⟩

/-- If $|S_i(x)| > 0$ for all $i$ and $x \in I$, then $(\underline{M}_k)^k$ has strictly positive
entries for every $k \ge 1$. -/
theorem lowerMat_pow_pos_of_pos_S
    (hS : ∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 < |G.S i x|)
    (k : ℕ) (hk : 1 ≤ k) (r j : Fin (G.N ^ k)) :
    0 < (G.lowerMat k hk ^ k) r j := by
  rw [deBruijn_pow_eq_prod G.N_pos (G.lowerMat_support k hk) r j]
  refine Finset.prod_pos fun t _ ↦ ?_
  set v := deBruijnWalk G.N k G.N_pos r j (t.1 + 1) (by omega)
  rw [lowerMat_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd (deBruijnWalk_edge G.N k G.N_pos r j t.isLt) h]
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_sUnder k _ v
  rw [← hEq]; exact hS _ x (subIcc_subset_Icc G.N_pos G.hx.le k v hx)

/-- If $|S_i(x)| > 0$ for all $i$ and $x \in I$, then $\underline{M}_k$ is primitive for every
$k \ge 1$. -/
theorem isPrimitive_lowerMat_of_pos_S
    (hS : ∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 < |G.S i x|)
    (k : ℕ) (hk : 1 ≤ k) : (G.lowerMat k hk).IsPrimitive :=
  ⟨G.lowerMat_nonneg k hk, k, hk, G.lowerMat_pow_pos_of_pos_S hS k hk⟩

/-! ### Zero-Point Multiplicity and the $N = 2$ Case -/

/-- If $\gamma_* \ge 1$, then $\mathcal{ZM}(\mathbf{S}) \le N - 2$. -/
theorem zeroMult_le_sub_two_of_one_le_gammaInf (hγ : 1 ≤ G.gammaInf) :
    G.zeroMult ≤ G.N - 2 := by
  classical
  rw [G.zeroMult_le_iff]
  intro x hx
  by_contra hlt
  have hN := G.hN
  have hge : G.N - 1 ≤ G.zeroMultAt x := by omega
  rw [G.zeroMultAt_eq_card x] at hge
  set zeroI := Finset.univ.filter fun i : Fin G.N ↦ G.S i x = 0
  set nzI := Finset.univ.filter fun i : Fin G.N ↦ G.S i x ≠ 0
  have hdisj : Disjoint zeroI nzI := by
    rw [Finset.disjoint_filter]; intro i _ h0 hne; exact hne h0
  have hunion : zeroI ∪ nzI = Finset.univ := by
    ext i
    simp only [zeroI, nzI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact eq_or_ne (G.S i x) 0
  have hcard_sum : zeroI.card + nzI.card = G.N := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
  have hnz_le : nzI.card ≤ 1 := by omega
  have hsum_eq : G.sumFunc x = ∑ i ∈ nzI, |G.S i x| := by
    rw [sumFunc_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ nzI) fun i _ hi ↦ ?_
    simp only [nzI, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hsum_lt : G.sumFunc x < 1 := by
    rw [hsum_eq]
    rcases Finset.eq_empty_or_nonempty nzI with h_empty | h_ne
    · rw [h_empty, Finset.sum_empty]; exact zero_lt_one
    · have hlt_card : ∑ i ∈ nzI, |G.S i x| < ∑ _i ∈ nzI, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty h_ne fun i _ ↦ G.hS_lt_one i x hx
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt_card
      have hle_one : (nzI.card : ℝ) ≤ 1 := by exact_mod_cast hnz_le
      linarith
  linarith [G.gammaInf_le_sumFunc hx]

/-- When $N = 2$ and $\gamma_* \ge 1$, every scaling function satisfies $|S_i(x)| > 0$ on $I$. -/
theorem abs_S_pos_of_N_eq_two (hN2 : G.N = 2) (hγ : 1 ≤ G.gammaInf)
    (i : Fin G.N) {x : ℝ} (hx : x ∈ G.domainI) : 0 < |G.S i x| := by
  classical
  have h0 : G.zeroMultAt x = 0 := by
    have h1 := G.zeroMultAt_le_zeroMult hx
    have h2 := G.zeroMult_le_sub_two_of_one_le_gammaInf hγ
    omega
  rw [G.zeroMultAt_eq_card x, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact abs_pos.mpr fun hs0 ↦ h0 (Finset.mem_univ i) hs0

/-- When $N = 2$ and $\gamma_* \ge 1$, the lower scaling matrix $\underline{M}_k$ is primitive
for every $k \ge 1$. -/
theorem isPrimitive_lowerMat_of_N_eq_two (hN2 : G.N = 2) (hγ : 1 ≤ G.gammaInf)
    (k : ℕ) (hk : 1 ≤ k) : (G.lowerMat k hk).IsPrimitive :=
  G.isPrimitive_lowerMat_of_pos_S (fun i _ hx ↦ G.abs_S_pos_of_N_eq_two hN2 hγ i hx) k hk

/-! ### Zero-Point Separation and Row/Column Positivity Counts -/

/-- If $\mathcal{ZM}(\mathbf{S}) \le N - 2$ and each scaling function $S_i$ has finitely many
zeros on $I$, then for all sufficiently large $k$, every row of $\underline{M}_k$ has at least
$N - 1$ positive entries and every column has at least $2$ positive entries. -/
theorem exists_row_col_pos_card_lowerMat (hzm : G.zeroMult ≤ G.N - 2)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k : ℕ, k₁ < k → ∀ (hk : 1 ≤ k),
      (∀ r : Fin (G.N ^ k),
        G.N - 1 ≤ (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ 0 < G.lowerMat k hk r j).card) ∧
      (∀ j : Fin (G.N ^ k),
        2 ≤ (Finset.univ.filter fun r : Fin (G.N ^ k) ↦ 0 < G.lowerMat k hk r j).card) := by
  classical
  have hN2_le : 2 ≤ G.N := G.hN
  set Z : Finset ℝ := Finset.univ.biUnion fun i : Fin G.N ↦ (hfin i).toFinset
  let isGrid : ℝ → Prop := fun x ↦ ∃ m p : ℕ, x = G.x₀ + (p : ℝ) / (G.N : ℝ) ^ m * (G.xN - G.x₀)
  let gridLevel : ℝ → ℕ := fun x ↦ if h : isGrid x then h.choose else 0
  set kT := Z.sup gridLevel
  let sepLevel : ℝ × ℝ → ℕ := fun q ↦
    if _h : q.1 ≠ q.2 then (exists_nat_gt ((G.xN - G.x₀) / |q.1 - q.2|)).choose else 0
  set kSep := Z.offDiag.sup sepLevel
  set k₃ := max 1 (max kT kSep)
  refine ⟨k₃, le_max_left 1 (max kT kSep), fun k hk_gt hk ↦ ?_⟩
  have hkm1_T : kT ≤ k - 1 := by omega
  have hkm1_Sep : kSep ≤ k - 1 := by omega
  constructor
  · intro r
    let i : Fin G.N := ⟨r.1 / G.N ^ (k - 1), by
      rw [Nat.div_lt_iff_lt_mul (pow_pos G.N_pos (k - 1)), nat_mul_pow_pred hk]; exact r.isLt⟩
    let ℓ : Fin (G.N ^ (k - 1)) := ⟨r.1 % G.N ^ (k - 1), Nat.mod_lt _ (pow_pos G.N_pos (k - 1))⟩
    let child : Fin G.N → Fin (G.N ^ k) := fun d ↦ ⟨ℓ.1 * G.N + d.1, by
      have h := nat_mul_add_lt_mul ℓ.isLt d.isLt; rwa [nat_pow_pred_mul hk] at h⟩
    have hchild_inj : Function.Injective child := fun d₁ d₂ h ↦ by
      have hv : ℓ.1 * G.N + d₁.1 = ℓ.1 * G.N + d₂.1 := congrArg Fin.val h; ext; omega
    have hchild_div : ∀ d : Fin G.N, (child d).1 / G.N = r.1 % G.N ^ (k - 1) := fun d ↦
      nat_mul_add_div_eq G.N_pos d.isLt
    have hchild_sub : ∀ d : Fin G.N,
        subIcc G.N G.x₀ G.xN k (child d) ⊆ subIcc G.N G.x₀ G.xN (k - 1) ℓ := fun d x hx ↦ by
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
      apply subIcc_succ_subset G.N_pos G.hx.le (k - 1) ℓ d
      rw [subIcc_def] at hx ⊢; simpa only [hk_eq] using hx
    have hcard_zero :
        (Finset.univ.filter fun d : Fin G.N ↦ G.sUnder k i (child d) = 0).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      by_contra hne
      obtain ⟨z₁, hz₁_sub, hz₁_eq⟩ := G.exists_eq_sUnder k i (child d₁)
      obtain ⟨z₂, hz₂_sub, hz₂_eq⟩ := G.exists_eq_sUnder k i (child d₂)
      have hz₁_Z : z₁ ∈ Z := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        (hfin i).mem_toFinset.mpr
          ⟨subIcc_subset_Icc G.N_pos G.hx.le k _ hz₁_sub, abs_eq_zero.mp (hz₁_eq.trans hd₁)⟩⟩
      have hz₂_Z : z₂ ∈ Z := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        (hfin i).mem_toFinset.mpr
          ⟨subIcc_subset_Icc G.N_pos G.hx.le k _ hz₂_sub, abs_eq_zero.mp (hz₂_eq.trans hd₂)⟩⟩
      have hz_eq : z₁ = z₂ := by
        by_contra hz_ne
        have hsep_le : sepLevel (z₁, z₂) ≤ k - 1 :=
          (Finset.le_sup (f := sepLevel) (Finset.mem_offDiag.mpr ⟨hz₁_Z, hz₂_Z, hz_ne⟩)).trans
            hkm1_Sep
        have hgt_spec : (G.xN - G.x₀) / |z₁ - z₂| < (sepLevel (z₁, z₂) : ℝ) := by
          have hdef : sepLevel (z₁, z₂) = (exists_nat_gt ((G.xN - G.x₀) / |z₁ - z₂|)).choose := by
            simp only [sepLevel, dite_eq_left_iff.mpr fun hc ↦ absurd hz_ne hc]
          rw [hdef]; exact (exists_nat_gt ((G.xN - G.x₀) / |z₁ - z₂|)).choose_spec
        have hpow_gt : ((k - 1 : ℕ) : ℝ) < (G.N : ℝ) ^ (k - 1) := by
          exact_mod_cast lt_of_lt_of_le (Nat.lt_two_pow_self (n := k - 1))
            (Nat.pow_le_pow_left hN2_le (k - 1))
        have hsep_lt : (G.xN - G.x₀) / |z₁ - z₂| < (G.N : ℝ) ^ (k - 1) :=
          lt_of_lt_of_le hgt_spec ((Nat.cast_le.mpr hsep_le).trans hpow_gt.le)
        have hlt_dist : (G.xN - G.x₀) / (G.N : ℝ) ^ (k - 1) < |z₁ - z₂| := by
          rw [div_lt_iff₀ (pow_pos G.N_cast_pos (k - 1))]
          rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hz_ne))] at hsep_lt; linarith
        have hz₁_p := hchild_sub d₁ hz₁_sub; have hz₂_p := hchild_sub d₂ hz₂_sub
        rw [subIcc_eq_Icc] at hz₁_p hz₂_p
        have hdist_le : |z₁ - z₂| ≤ (G.xN - G.x₀) / (G.N : ℝ) ^ (k - 1) := by
          have hsub := subIccRight_sub_subIccLeft G.N_pos G.x₀ G.xN (k - 1) ℓ
          rw [abs_le]; constructor <;> linarith [hz₁_p.1, hz₁_p.2, hz₂_p.1, hz₂_p.2]
        linarith
      subst hz_eq
      have hgrid_contra : ∀ {a b : Fin G.N}, a < b →
          z₁ ∈ subIcc G.N G.x₀ G.xN k (child a) →
          z₁ ∈ subIcc G.N G.x₀ G.xN k (child b) → False := fun {a b} hab ha hb ↦ by
        have hNk : (0 : ℝ) < (G.N : ℝ) ^ k := pow_pos G.N_cast_pos k
        have ha_le_b : ((child a).1 : ℝ) + 1 ≤ ((child b).1 : ℝ) := by
          have : (child a).1 + 1 ≤ (child b).1 := by
            change ℓ.1 * G.N + a.1 + 1 ≤ ℓ.1 * G.N + b.1; have : a.1 < b.1 := hab; omega
          exact_mod_cast this
        rw [subIcc_def] at ha hb
        have hz_eq_pt : z₁ = G.x₀ + (((ℓ.1 * G.N + a.1 + 1 : ℕ) : ℝ)) / (G.N : ℝ) ^ k *
            (G.xN - G.x₀) := by
          have hle1 : G.x₀ + (((child a).1 : ℝ) + 1) / (G.N : ℝ) ^ k * (G.xN - G.x₀) ≤
              G.x₀ + ((child b).1 : ℝ) / (G.N : ℝ) ^ k * (G.xN - G.x₀) := by
            linarith [mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_right hNk).mpr ha_le_b) G.length_pos.le]
          rw [le_antisymm ha.2 (hle1.trans hb.1)]; push_cast [child]; ring
        have hgrid : isGrid z₁ := ⟨k, ℓ.1 * G.N + a.1 + 1, hz_eq_pt⟩
        have hm_le : gridLevel z₁ ≤ k - 1 := (Finset.le_sup (f := gridLevel) hz₁_Z).trans hkm1_T
        obtain ⟨p, hp⟩ : ∃ p : ℕ,
            z₁ = G.x₀ + (p : ℝ) / (G.N : ℝ) ^ (gridLevel z₁) * (G.xN - G.x₀) := by
          have hgl : gridLevel z₁ = hgrid.choose := by simp only [gridLevel]; split_ifs; rfl
          rw [hgl]; exact hgrid.choose_spec
        set m := gridLevel z₁
        have hnat_eq : ℓ.1 * G.N + a.1 + 1 = p * G.N ^ (k - m) := by
          have hreal : (((ℓ.1 * G.N + a.1 + 1 : ℕ) : ℝ)) / (G.N : ℝ) ^ k =
              (p : ℝ) / (G.N : ℝ) ^ m := mul_right_cancel₀ G.length_pos.ne' (by linarith)
          have hpow_eq : (G.N : ℝ) ^ k = (G.N : ℝ) ^ m * (G.N : ℝ) ^ (k - m) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hNm_ne : (G.N : ℝ) ^ m ≠ 0 := (pow_pos G.N_cast_pos m).ne'
          have hmul := congrArg (· * (G.N : ℝ) ^ k) hreal
          rw [div_mul_cancel₀ _ hNk.ne', hpow_eq,
            show (p : ℝ) / (G.N : ℝ) ^ m * ((G.N : ℝ) ^ m * (G.N : ℝ) ^ (k - m)) =
              (p : ℝ) * (G.N : ℝ) ^ (k - m) by field_simp [hNm_ne]] at hmul
          exact_mod_cast hmul
        have hdvd_rhs : G.N ∣ ℓ.1 * G.N + (a.1 + 1) := by
          rw [show ℓ.1 * G.N + (a.1 + 1) = ℓ.1 * G.N + a.1 + 1 by omega, hnat_eq]
          exact dvd_mul_of_dvd_right (dvd_pow_self G.N (by omega)) p
        have hdvd_a1 : G.N ∣ a.1 + 1 := (Nat.dvd_add_right (dvd_mul_left G.N ℓ.1)).mp hdvd_rhs
        have : a.1 < b.1 := hab; have : b.1 < G.N := b.isLt
        exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd_a1) (by omega)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hgrid_contra hlt hz₁_sub hz₂_sub
      · exact hgrid_contra hgt hz₂_sub hz₁_sub
    set posD := Finset.univ.filter fun d : Fin G.N ↦ 0 < G.sUnder k i (child d)
    have hposD_card : G.N - 1 ≤ posD.card := by
      have hdisj : Disjoint
          (Finset.univ.filter fun d : Fin G.N ↦ G.sUnder k i (child d) = 0) posD := by
        rw [Finset.disjoint_filter]; intro d _ h0 hpos; linarith
      have hunion : (Finset.univ.filter fun d : Fin G.N ↦ G.sUnder k i (child d) = 0) ∪ posD =
          Finset.univ := by
        ext d; simp only [posD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact (eq_or_lt_of_le (G.sUnder_nonneg k i (child d))).imp Eq.symm id
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot; omega
    have himg_sub : posD.image child ⊆
        Finset.univ.filter fun j : Fin (G.N ^ k) ↦ 0 < G.lowerMat k hk r j := fun j hj ↦ by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
      simp only [posD, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [lowerMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hchild_div d) h]; exact hd
    calc G.N - 1 ≤ posD.card := hposD_card
      _ = (posD.image child).card := (Finset.card_image_of_injective posD hchild_inj).symm
      _ ≤ _ := Finset.card_le_card himg_sub
  · intro j
    have hZ_uniq : ∀ z₁ ∈ Z, z₁ ∈ subIcc G.N G.x₀ G.xN k j →
        ∀ z₂ ∈ Z, z₂ ∈ subIcc G.N G.x₀ G.xN k j → z₁ = z₂ := by
      intro z₁ hz₁_Z hz₁_sub z₂ hz₂_Z hz₂_sub
      by_contra hz_ne
      have hsep_le : sepLevel (z₁, z₂) ≤ k - 1 :=
        (Finset.le_sup (f := sepLevel) (Finset.mem_offDiag.mpr ⟨hz₁_Z, hz₂_Z, hz_ne⟩)).trans
          hkm1_Sep
      have hgt_spec : (G.xN - G.x₀) / |z₁ - z₂| < (sepLevel (z₁, z₂) : ℝ) := by
        have hdef : sepLevel (z₁, z₂) = (exists_nat_gt ((G.xN - G.x₀) / |z₁ - z₂|)).choose := by
          simp only [sepLevel, dite_eq_left_iff.mpr fun hc ↦ absurd hz_ne hc]
        rw [hdef]; exact (exists_nat_gt ((G.xN - G.x₀) / |z₁ - z₂|)).choose_spec
      have hpow_gt : ((k - 1 : ℕ) : ℝ) < (G.N : ℝ) ^ k := by
        have h1 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self (n := k - 1)
        have h2 : 2 ^ (k - 1) ≤ G.N ^ (k - 1) := Nat.pow_le_pow_left hN2_le (k - 1)
        have h3 : G.N ^ (k - 1) ≤ G.N ^ k := Nat.pow_le_pow_right G.N_pos (Nat.sub_le k 1)
        exact_mod_cast (h1.trans_le (h2.trans h3))
      have hsep_lt : (G.xN - G.x₀) / |z₁ - z₂| < (G.N : ℝ) ^ k :=
        lt_of_lt_of_le hgt_spec ((Nat.cast_le.mpr hsep_le).trans hpow_gt.le)
      have hlt_dist : (G.xN - G.x₀) / (G.N : ℝ) ^ k < |z₁ - z₂| := by
        rw [div_lt_iff₀ (pow_pos G.N_cast_pos k)]
        rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hz_ne))] at hsep_lt
        linarith
      rw [subIcc_eq_Icc] at hz₁_sub hz₂_sub
      have hdist_le : |z₁ - z₂| ≤ (G.xN - G.x₀) / (G.N : ℝ) ^ k := by
        have hsub := subIccRight_sub_subIccLeft G.N_pos G.x₀ G.xN k j
        rw [abs_le]; constructor <;> linarith [hz₁_sub.1, hz₁_sub.2, hz₂_sub.1, hz₂_sub.2]
      linarith
    set zeroI := Finset.univ.filter fun i : Fin G.N ↦ G.sUnder k i j = 0
    set posI := Finset.univ.filter fun i : Fin G.N ↦ 0 < G.sUnder k i j
    have hzeroI_le : zeroI.card ≤ G.N - 2 := by
      rcases Finset.eq_empty_or_nonempty zeroI with h_empty | ⟨i₀, hi₀⟩
      · rw [h_empty, Finset.card_empty]; exact Nat.zero_le _
      · have hi₀_eq : G.sUnder k i₀ j = 0 := (Finset.mem_filter.mp hi₀).2
        obtain ⟨z₀, hz₀_sub, hz₀_eq⟩ := G.exists_eq_sUnder k i₀ j
        have hz₀_dom : z₀ ∈ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j hz₀_sub
        have hz₀_Z : z₀ ∈ Z := Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀,
          (hfin i₀).mem_toFinset.mpr ⟨hz₀_dom, abs_eq_zero.mp (hz₀_eq.trans hi₀_eq)⟩⟩
        have hsub_zm : zeroI ⊆ Finset.univ.filter fun i : Fin G.N ↦ G.S i z₀ = 0 := by
          intro i hi
          have hi_eq : G.sUnder k i j = 0 := (Finset.mem_filter.mp hi).2
          obtain ⟨zi, hzi_sub, hzi_eq⟩ := G.exists_eq_sUnder k i j
          have hzi_S0 : G.S i zi = 0 := abs_eq_zero.mp (hzi_eq.trans hi_eq)
          have hzi_Z : zi ∈ Z := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            (hfin i).mem_toFinset.mpr ⟨subIcc_subset_Icc G.N_pos G.hx.le k j hzi_sub, hzi_S0⟩⟩
          have hzi_eq_z₀ : zi = z₀ := hZ_uniq zi hzi_Z hzi_sub z₀ hz₀_Z hz₀_sub
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi_eq_z₀ ▸ hzi_S0⟩
        calc zeroI.card
            ≤ (Finset.univ.filter fun i : Fin G.N ↦ G.S i z₀ = 0).card :=
              Finset.card_le_card hsub_zm
          _ = G.zeroMultAt z₀ := (G.zeroMultAt_eq_card z₀).symm
          _ ≤ G.zeroMult := G.zeroMultAt_le_zeroMult hz₀_dom
          _ ≤ G.N - 2 := hzm
    have hposI_card : 2 ≤ posI.card := by
      have hdisj : Disjoint zeroI posI := by
        rw [Finset.disjoint_filter]; intro i _ h0 hpos; linarith
      have hunion : zeroI ∪ posI = Finset.univ := by
        ext i
        simp only [zeroI, posI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact (eq_or_lt_of_le (G.sUnder_nonneg k i j)).imp Eq.symm id
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot; omega
    let parent : Fin G.N → Fin (G.N ^ k) := fun i ↦ edgeSrc G.N k G.N_pos hk i j
    have hparent_inj : Function.Injective parent := fun i₁ i₂ h ↦ by
      have hv : i₁.1 * G.N ^ (k - 1) + j.1 / G.N = i₂.1 * G.N ^ (k - 1) + j.1 / G.N :=
        congrArg Fin.val h
      ext; exact Nat.eq_of_mul_eq_mul_right (pow_pos G.N_pos (k - 1)) (Nat.add_right_cancel hv)
    have himg_sub : posI.image parent ⊆
        Finset.univ.filter fun r : Fin (G.N ^ k) ↦ 0 < G.lowerMat k hk r j := fun r hr ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      simp only [posI, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hjdiv : j.1 / G.N < G.N ^ (k - 1) := by
        rw [Nat.div_lt_iff_lt_mul G.N_pos, nat_pow_pred_mul hk]; exact j.isLt
      have hmod : (parent i).1 % G.N ^ (k - 1) = j.1 / G.N := nat_mul_add_mod_eq hjdiv
      have hdiv : (parent i).1 / G.N ^ (k - 1) = i.1 :=
        nat_mul_add_div_eq (pow_pos G.N_pos (k - 1)) hjdiv
      rw [lowerMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmod.symm h]
      convert hi using 2; ext; exact hdiv
    calc 2 ≤ posI.card := hposI_card
      _ = (posI.image parent).card := (Finset.card_image_of_injective posI hparent_inj).symm
      _ ≤ _ := Finset.card_le_card himg_sub

/-- If $\mathcal{ZM}(\mathbf{S}) \le N - 2$ and each scaling function $S_i$ has finitely many
zeros on $I$, then for all sufficiently large $k$, every row of $(\underline{M}_k)^k$ has at
least $(N - 1)^k$ positive entries and every column has at least $2^k$ positive entries. -/
theorem exists_row_col_pos_card_lowerMat_pow (hzm : G.zeroMult ≤ G.N - 2)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k : ℕ, k₁ < k → ∀ (hk : 1 ≤ k),
      (∀ r : Fin (G.N ^ k),
        (G.N - 1) ^ k ≤
          (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ 0 < (G.lowerMat k hk ^ k) r j).card) ∧
      (∀ j : Fin (G.N ^ k),
        2 ^ k ≤
          (Finset.univ.filter fun r : Fin (G.N ^ k) ↦ 0 < (G.lowerMat k hk ^ k) r j).card) := by
  obtain ⟨k₁, hk₁, hstep⟩ := G.exists_row_col_pos_card_lowerMat hzm hfin
  refine ⟨k₁, hk₁, fun k hk_gt hk ↦ ?_⟩
  obtain ⟨hrow1, hcol1⟩ := hstep k hk_gt hk
  set M := G.lowerMat k hk
  have hM_nn : ∀ u v, 0 ≤ M u v := G.lowerMat_nonneg k hk
  have hM_supp : ∀ u v : Fin (G.N ^ k), v.1 / G.N ≠ u.1 % G.N ^ (k - 1) → M u v = 0 :=
    G.lowerMat_support k hk
  let rowSet : ℕ → Fin (G.N ^ k) → Finset (Fin (G.N ^ k)) := fun m r ↦
    Finset.univ.filter fun j ↦ 0 < (M ^ m) r j
  let colSet : ℕ → Fin (G.N ^ k) → Finset (Fin (G.N ^ k)) := fun m j ↦
    Finset.univ.filter fun r ↦ 0 < (M ^ m) r j
  have hrow_ind : ∀ m, 1 ≤ m → m ≤ k → ∀ r, (G.N - 1) ^ m ≤ (rowSet m r).card := by
    intro m hm hmk
    induction m with
    | zero => omega
    | succ m ih =>
      intro r
      cases m with
      | zero => simpa [rowSet] using hrow1 r
      | succ m' =>
        set m := m' + 1
        have hmk' : m ≤ k := by omega
        have hbi : rowSet (m + 1) r = (rowSet 1 r).biUnion fun t ↦ rowSet m t := by
          ext j
          simp only [rowSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            pow_one]
          rw [pow_succ', Matrix.mul_apply]
          refine ⟨fun hpos ↦ ?_, fun ⟨t, ht1, ht2⟩ ↦
            Finset.sum_pos' (fun u _ ↦ mul_nonneg (hM_nn r u) (matrix_pow_nonneg hM_nn m u j))
              ⟨t, Finset.mem_univ t, mul_pos ht1 ht2⟩⟩
          obtain ⟨t, ht⟩ := exists_pos_of_sum_pos hpos
          exact ⟨t, pos_and_pos_of_mul_pos (hM_nn r t) (matrix_pow_nonneg hM_nn m t j) ht⟩
        have hdisj : Set.PairwiseDisjoint (rowSet 1 r : Set (Fin (G.N ^ k))) (rowSet m) := by
          intro t₁ ht₁ t₂ ht₂ hne
          simp only [rowSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            pow_one] at ht₁ ht₂
          have hd1 : t₁.1 / G.N = r.1 % G.N ^ (k - 1) := by
            by_contra h; rw [hM_supp r t₁ h] at ht₁; exact lt_irrefl 0 ht₁
          have hd2 : t₂.1 / G.N = r.1 % G.N ^ (k - 1) := by
            by_contra h; rw [hM_supp r t₂ h] at ht₂; exact lt_irrefl 0 ht₂
          change Disjoint (rowSet m t₁) (rowSet m t₂); rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have h1 : j.1 / G.N ^ m = t₁.1 % G.N ^ (k - m) := by
            by_contra h; rw [deBruijn_pow_eq_zero_of_ne G.N_pos hM_supp hmk' h] at hj₁
            exact lt_irrefl 0 hj₁
          have h2 : j.1 / G.N ^ m = t₂.1 % G.N ^ (k - m) := by
            by_contra h; rw [deBruijn_pow_eq_zero_of_ne G.N_pos hM_supp hmk' h] at hj₂
            exact lt_irrefl 0 hj₂
          have hdvd : G.N ∣ G.N ^ (k - m) := dvd_pow_self G.N (by omega)
          apply hne; ext
          rw [← Nat.div_add_mod t₁.1 G.N, ← Nat.div_add_mod t₂.1 G.N, hd1, hd2,
            ← Nat.mod_mod_of_dvd t₁.1 hdvd, ← h1, h2, Nat.mod_mod_of_dvd t₂.1 hdvd]
        rw [hbi, Finset.card_biUnion hdisj]
        calc (G.N - 1) ^ (m + 1) = (G.N - 1) * (G.N - 1) ^ m := by rw [pow_succ']
          _ ≤ (rowSet 1 r).card * (G.N - 1) ^ m :=
              Nat.mul_le_mul_right _ (by simpa [rowSet] using hrow1 r)
          _ = ∑ _t ∈ rowSet 1 r, (G.N - 1) ^ m := by simp
          _ ≤ ∑ t ∈ rowSet 1 r, (rowSet m t).card :=
              Finset.sum_le_sum fun t _ ↦ ih (Nat.succ_pos m') hmk' t
  have hcol_ind : ∀ m, 1 ≤ m → m ≤ k → ∀ j, 2 ^ m ≤ (colSet m j).card := by
    intro m hm hmk
    induction m with
    | zero => omega
    | succ m ih =>
      intro j
      cases m with
      | zero => simpa [colSet] using hcol1 j
      | succ m' =>
        set m := m' + 1
        have hmk' : m ≤ k := by omega
        have hbi : colSet (m + 1) j = (colSet 1 j).biUnion fun t ↦ colSet m t := by
          ext r
          simp only [colSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            pow_one]
          rw [pow_succ, Matrix.mul_apply]
          refine ⟨fun hpos ↦ ?_, fun ⟨t, ht2, ht1⟩ ↦
            Finset.sum_pos' (fun u _ ↦ mul_nonneg (matrix_pow_nonneg hM_nn m r u) (hM_nn u j))
              ⟨t, Finset.mem_univ t, mul_pos ht1 ht2⟩⟩
          obtain ⟨t, ht⟩ := exists_pos_of_sum_pos hpos
          exact ⟨t, (pos_and_pos_of_mul_pos (matrix_pow_nonneg hM_nn m r t) (hM_nn t j) ht).symm⟩
        have hdisj : Set.PairwiseDisjoint (colSet 1 j : Set (Fin (G.N ^ k))) (colSet m) := by
          intro t₁ ht₁ t₂ ht₂ hne
          simp only [colSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            pow_one] at ht₁ ht₂
          have hm1' : j.1 / G.N = t₁.1 % G.N ^ (k - 1) := by
            by_contra h; rw [hM_supp t₁ j h] at ht₁; exact lt_irrefl 0 ht₁
          have hm2' : j.1 / G.N = t₂.1 % G.N ^ (k - 1) := by
            by_contra h; rw [hM_supp t₂ j h] at ht₂; exact lt_irrefl 0 ht₂
          change Disjoint (colSet m t₁) (colSet m t₂); rw [Finset.disjoint_left]
          intro r hr₁ hr₂
          simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
          have h1 : t₁.1 / G.N ^ m = r.1 % G.N ^ (k - m) := by
            by_contra h; rw [deBruijn_pow_eq_zero_of_ne G.N_pos hM_supp hmk' h] at hr₁
            exact lt_irrefl 0 hr₁
          have h2 : t₂.1 / G.N ^ m = r.1 % G.N ^ (k - m) := by
            by_contra h; rw [deBruijn_pow_eq_zero_of_ne G.N_pos hM_supp hmk' h] at hr₂
            exact lt_irrefl 0 hr₂
          have hpow : G.N ^ (k - 1) = G.N ^ m * G.N ^ (k - 1 - m) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hdiv_eq : t₁.1 / G.N ^ (k - 1) = t₂.1 / G.N ^ (k - 1) := by
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1, h2]
          apply hne; ext
          rw [← Nat.div_add_mod t₁.1 (G.N ^ (k - 1)), ← Nat.div_add_mod t₂.1 (G.N ^ (k - 1)),
            hdiv_eq, ← hm1', ← hm2']
        rw [hbi, Finset.card_biUnion hdisj]
        calc 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          _ ≤ (colSet 1 j).card * 2 ^ m := Nat.mul_le_mul_right _ (by simpa [colSet] using hcol1 j)
          _ = ∑ _t ∈ colSet 1 j, 2 ^ m := by simp
          _ ≤ ∑ t ∈ colSet 1 j, (colSet m t).card :=
              Finset.sum_le_sum fun t _ ↦ ih (Nat.succ_pos m') hmk' t
  exact ⟨hrow_ind k hk le_rfl, hcol_ind k hk le_rfl⟩

end GenAffineFIF

/-! ### Primitivity Criterion and Main Primitivity Theorem -/

/-- An irreducible nonnegative matrix of period `1` is primitive. -/
theorem isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι ι R} (hA : A.IsIrreducible) (hper : Matrix.matrixPeriod A = 1) :
    A.IsPrimitive := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨hA.nonneg, 1, Nat.one_pos, fun i ↦ isEmptyElim i⟩
  | inr _ =>
    have hdiag : ∀ i : ι, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < (A ^ m) i i := fun i ↦ by
      let s : Set ℕ := {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i}
      obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge s
      refine ⟨N, fun m hm ↦ ?_⟩
      have hg : Nat.setGcd s = 1 := by
        rw [← Matrix.statePeriod_def, ← Matrix.matrixPeriod_eq_statePeriod hA i, hper]
      exact AddSubmonoid.closure_induction (fun _ hx ↦ hx.2) (by simp)
        (fun _ _ _ _ ha hb ↦ Matrix.pow_apply_add_pos_of_pos hA.nonneg ha hb)
        (hN m hm (by rw [hg]; exact one_dvd m))
    choose N hN using hdiag
    let Nmax : ℕ := Finset.univ.sup N
    let Tmax : ℕ := Finset.univ.sup fun p : ι × ι ↦ Matrix.firstPassageTime A p.1 p.2
    let K : ℕ := max 1 (Nmax + Tmax)
    refine ⟨hA.nonneg, K, lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun i j ↦ ?_⟩
    set t := Matrix.firstPassageTime A i j
    have ht_le : t ≤ Tmax :=
      Finset.le_sup (f := fun p : ι × ι ↦ Matrix.firstPassageTime A p.1 p.2)
        (Finset.mem_univ (i, j))
    have hNi_le : N i ≤ Nmax := Finset.le_sup (Finset.mem_univ i)
    have hK : Nmax + Tmax ≤ K := le_max_right _ _
    rw [show K = (K - t) + t by omega]
    exact Matrix.pow_apply_add_pos_of_pos hA.nonneg (hN i (K - t) (by omega))
      (Matrix.pow_firstPassageTime_pos (hA.hasAccess i j))

/-- An irreducible nonnegative matrix with at least one strictly positive main diagonal entry
is primitive. -/
theorem isPrimitive_of_isIrreducible_of_pos_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι ι R} (hA : A.IsIrreducible) (hdiag : ∃ i : ι, 0 < A i i) :
    A.IsPrimitive := by
  refine isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one hA ?_
  obtain ⟨i, hi⟩ := hdiag
  rw [Matrix.matrixPeriod_eq_statePeriod hA i]
  exact Nat.dvd_one.mp (Matrix.statePeriod_dvd_of_pow_pos (k := 1) le_rfl (by simpa using hi))

private lemma sq_lt_two_pow {k : ℕ} (hk : 5 ≤ k) : k * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ']; nlinarith

private lemma two_pow_lt_three_pow_pred {k : ℕ} (hk : 3 ≤ k) : 2 ^ k < 3 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [hsub, pow_succ', pow_succ']; omega

namespace GenAffineFIF

variable (G : GenAffineFIF)

/-- If $\mathcal{ZM}(\mathbf{S}) \le N - 2$ and each scaling function $S_i$ has finitely many
zeros on $I$, then $\underline{M}_k$ is primitive for all sufficiently large $k$. -/
theorem exists_isPrimitive_lowerMat (hzm : G.zeroMult ≤ G.N - 2)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ < k → ∀ (hk : 1 ≤ k), (G.lowerMat k hk).IsPrimitive := by
  by_cases hN2 : G.N = 2
  · refine ⟨1, le_rfl, fun k _ hk ↦ G.isPrimitive_lowerMat_of_pos_S (fun i x hx ↦ ?_) k hk⟩
    classical
    have h0 : G.zeroMultAt x = 0 := by
      have h1 := G.zeroMultAt_le_zeroMult hx
      omega
    rw [G.zeroMultAt_eq_card x, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact abs_pos.mpr fun hs0 ↦ h0 (Finset.mem_univ i) hs0
  · have hN3 : 3 ≤ G.N := by have := G.hN; omega
    obtain ⟨k₁, hk₁, hcard⟩ := G.exists_row_col_pos_card_lowerMat_pow hzm hfin
    set m := ∑ i : Fin G.N, (hfin i).toFinset.card
    set k₀ := max (max 5 (2 * m)) k₁
    refine ⟨k₀, le_trans hk₁ (le_max_right _ _), fun k hk_gt hk ↦ ?_⟩
    have hk_gt1 : k₁ < k := lt_of_le_of_lt (le_max_right _ _) hk_gt
    have hk5 : 5 ≤ k := by omega
    have h2m_lt : 2 * m < k := by omega
    obtain ⟨hrow, hcol⟩ := hcard k hk_gt1 hk
    set B := G.lowerMat k hk ^ k
    have hB_nn : ∀ u v, 0 ≤ B u v := matrix_pow_nonneg (G.lowerMat_nonneg k hk) k
    have h2mk_lt_2k : 2 * m * k < 2 ^ k :=
      (Nat.mul_lt_mul_of_pos_right h2m_lt (by omega)).trans (sq_lt_two_pow hk5)
    have h2k_lt_Npred : 2 ^ k < G.N ^ (k - 1) :=
      (two_pow_lt_three_pow_pred (by omega)).trans_le (Nat.pow_le_pow_left hN3 (k - 1))
    have hNpred_le_sub : G.N ^ (k - 1) ≤ G.N ^ k - 2 ^ k := by
      have hmul : 3 * G.N ^ (k - 1) ≤ G.N ^ k := by
        rw [← nat_mul_pow_pred hk]; exact Nat.mul_le_mul_right _ hN3
      omega
    have hB_irred : B.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_exists_pow_pos hB_nn]
      by_contra hnot; push Not at hnot
      obtain ⟨i₀, j₀, hno⟩ := hnot
      classical
      set A := Finset.univ.filter fun u : Fin (G.N ^ k) ↦ ∃ p > 0, 0 < (B ^ p) i₀ u
      set C := Finset.univ \ A
      have hA_card : 2 ^ k ≤ A.card := by
        have hsub : (Finset.univ.filter fun u : Fin (G.N ^ k) ↦ 0 < B i₀ u) ⊆ A := fun u hu ↦ by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨1, Nat.one_pos, by simpa using hu⟩
        exact ((Nat.pow_le_pow_left (by omega) k).trans (hrow i₀)).trans (Finset.card_le_card hsub)
      have hzero_AC : ∀ u ∈ A, ∀ v ∈ C, B u v = 0 := fun u hu v hv ↦ by
        simp only [A, C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        obtain ⟨p, hp, hpu⟩ := hu
        by_contra hne
        apply hv; refine ⟨p + 1, Nat.succ_pos p, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (matrix_pow_nonneg hB_nn p i₀ w) (hB_nn w v))
          ⟨u, Finset.mem_univ u, mul_pos hpu (lt_of_le_of_ne (hB_nn u v) (Ne.symm hne))⟩
      have hj₀_C : j₀ ∈ C := by
        simp only [A, C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨p, hp, hpos⟩; exact absurd hpos (not_lt.mpr (hno p hp))
      have hC_card : 2 ^ k ≤ C.card := by
        have hsub : (Finset.univ.filter fun u : Fin (G.N ^ k) ↦ 0 < B u j₀) ⊆ C := fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          by_contra hu_notC
          simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu_notC
          linarith [hzero_AC u hu_notC j₀ hj₀_C]
        exact (hcol j₀).trans (Finset.card_le_card hsub)
      have hsum_card : A.card + C.card = G.N ^ k := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        rw [Finset.card_univ, Fintype.card_fin] at h; exact (add_comm _ _).trans h
      have h2k_le_Nk : 2 ^ k ≤ G.N ^ k := by omega
      have hprod_ge : 2 ^ k * (G.N ^ k - 2 ^ k) ≤ A.card * C.card := by
        zify [h2k_le_Nk] at hsum_card hA_card hC_card ⊢; nlinarith
      have hprod_sub : A ×ˢ C ⊆
          Finset.univ.filter fun p : Fin (G.N ^ k) × Fin (G.N ^ k) ↦ B p.1 p.2 = 0 := fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hzero_AC p.1 hp1 p.2 hp2⟩
      have hzero_le : A.card * C.card ≤ 2 * m * k * G.N ^ (k - 1) := by
        rw [← Finset.card_product]
        exact (Finset.card_le_card hprod_sub).trans (G.card_zero_entries_lowerMat_pow_le hfin k hk)
      have hstrict : 2 * m * k * G.N ^ (k - 1) < 2 ^ k * (G.N ^ k - 2 ^ k) :=
        (Nat.mul_lt_mul_of_pos_right h2mk_lt_2k (pow_pos G.N_pos (k - 1))).trans_le
          (Nat.mul_le_mul_left _ hNpred_le_sub)
      omega
    have hdiag : ∃ j : Fin (G.N ^ k), 0 < B j j := by
      have hlt_Nk : 2 * m * k < G.N ^ k := by
        have hle : G.N ^ (k - 1) ≤ G.N ^ k := Nat.pow_le_pow_right G.N_pos (by omega)
        omega
      have hlt_card : (Finset.univ.filter fun j : Fin (G.N ^ k) ↦ B j j = 0).card <
          (Finset.univ : Finset (Fin (G.N ^ k))).card := by
        simpa [Fintype.card_fin] using
          lt_of_le_of_lt (G.card_zero_diag_lowerMat_pow_le hfin k hk) hlt_Nk
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j, lt_of_le_of_ne (hB_nn j j) (Ne.symm hj)⟩
    obtain ⟨p, hp_pos, hp_all⟩ :=
      (isPrimitive_of_isIrreducible_of_pos_diag hB_irred hdiag).exists_pos_pow
    exact ⟨G.lowerMat_nonneg k hk, k * p, Nat.mul_pos hk hp_pos, fun r j ↦ by
      rw [pow_mul]; exact hp_all r j⟩

/-- If $\gamma_* \ge 1$ and each scaling function $S_i$ has finitely many zeros on $I$, then
$\underline{M}_k$ is primitive for all sufficiently large $k$. -/
theorem exists_isPrimitive_lowerMat_of_gammaInf (hγ : 1 ≤ G.gammaInf)
    (hfin : ∀ i : Fin G.N, {x ∈ G.domainI | G.S i x = 0}.Finite) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ < k → ∀ (hk : 1 ≤ k), (G.lowerMat k hk).IsPrimitive :=
  G.exists_isPrimitive_lowerMat (G.zeroMult_le_sub_two_of_one_le_gammaInf hγ) hfin

end GenAffineFIF

end Papers.arxiv_2308_07786
