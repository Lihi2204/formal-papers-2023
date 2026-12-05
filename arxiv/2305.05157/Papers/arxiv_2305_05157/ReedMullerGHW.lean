module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05157.ReedMullerBlock

/-!
# Chained Generator Matrix Property for $q$-ary Reed–Muller Codes (Theorem 11)

This module proves **Theorem 11** (`\label{theorem:RMqChainedMatrix}`) of Langton and Raviv
(`arXiv:2305.05157v1`, Section 4.1): for every finite field $F$ of cardinality $q$ and all
$r, m \in \mathbb{N}$, the recursive block lower-triangular matrix `rmChainedGeneratorMatrix F r m`
is a chained generator matrix of `TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)`,
and hence `reedMullerCode F (r : ℤ) m` is a chained code (`IsChainedCode`).

## Main declarations

* `radixVal`, `prefixSupport_rmChainedGeneratorMatrix`: Exact characterization of the cumulative
  support of the first $s + 1$ rows of `rmChainedGeneratorMatrix F r m` as the initial coordinate
  interval $\{j \in \mathrm{Fin}(q^m) \mid j \le \mathrm{radix}_q(q - 1 - e^{(s)})\}$ of
  cardinality $1 + \mathrm{radix}_q(q - 1 - e^{(s)})$.
* `upShadow`, `upShadow_card_le_ncard_subcodeSupport`: Graded-lexicographic monomial footprint
  lower bound (Heijnen–Pellikaan) showing that any $t$-dimensional subcode
  $D \le \mathrm{RM}_q(r, m)$ has support cardinality at least $|\mathrm{UpShadow}(A)|$ for a
  $t$-element set $A$ of leading exponents.
* `radixDownset`, `radixDownset_weight_count_ge`: Clements–Lindström radix-order downset
  compression bound, proving $|\mathrm{UpShadow}(A)| \ge 1 + \mathrm{radix}_q(q - 1 - e^{(t-1)})$.
* `isChainedGeneratorMatrix_rmChainedGeneratorMatrix`, `isChainedCode_reedMullerCode`:
  **Theorem 11** for arbitrary finite fields $F$.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 4.1,
  `\label{theorem:RMqChainedMatrix}`): `isChainedGeneratorMatrix_rmChainedGeneratorMatrix`,
  `isChainedCode_reedMullerCode`.
-/

public section

open Finset Function Matrix MvPolynomial Polynomial Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section RadixOrderAndPrefixSupport

/-- Little-endian base-$q$ radix value $\sum_{i=0}^{m-1} y_i q^i$ of an exponent tuple
$y : \mathrm{Fin}\, m \to \mathbb{N}$. -/
def radixVal (q : ℕ) : ∀ m : ℕ, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, y => y (Fin.last m) * q ^ m + radixVal q m (fun j ↦ y j.castSucc)

/-- Recursive equation for `radixVal q (m + 1)`. -/
theorem radixVal_def (q m : ℕ) (y : Fin (m + 1) → ℕ) :
    radixVal q (m + 1) y = y (Fin.last m) * q ^ m + radixVal q m (fun j ↦ y j.castSucc) := by
  simp only [radixVal]

/-- `radixVal` on `Fin 0 → ℕ` is `0`. -/
@[simp]
theorem radixVal_zero_vars (q : ℕ) (y : Fin 0 → ℕ) : radixVal q 0 y = 0 := by
  simp only [radixVal]

/-- Zero tuple has `radixVal` equal to `0`. -/
@[simp]
theorem radixVal_zero (q m : ℕ) : radixVal q m (fun _ ↦ 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [radixVal, ih]

/-- `radixVal` of `Fin.snoc y' c`. -/
@[simp]
theorem radixVal_snoc (q m : ℕ) (y' : Fin m → ℕ) (c : ℕ) :
    radixVal q (m + 1) (Fin.snoc y' c) = c * q ^ m + radixVal q m y' := by
  simp [radixVal]

/-- Upper bound `radixVal q m y < q ^ m` when every digit satisfies `y i < q`. -/
theorem radixVal_lt_pow {q : ℕ} :
    ∀ (m : ℕ) {y : Fin m → ℕ}, (∀ i, y i < q) → radixVal q m y < q ^ m
  | 0, _, _ => by simp [radixVal]
  | m + 1, y, hy => by
      have hlast : y (Fin.last m) ≤ q - 1 := Nat.le_pred_of_lt (hy (Fin.last m))
      have hpref : radixVal q m (fun j ↦ y j.castSucc) < q ^ m :=
        radixVal_lt_pow m (fun j ↦ hy j.castSucc)
      have hmul : y (Fin.last m) * q ^ m ≤ (q - 1) * q ^ m :=
        Nat.mul_le_mul_right _ hlast
      have hq_pos : 1 ≤ q := Nat.one_le_of_lt (hy (Fin.last m))
      have hpow : (q - 1) * q ^ m + q ^ m = q ^ (m + 1) := by
        calc
          (q - 1) * q ^ m + q ^ m = (q - 1 + 1) * q ^ m := by ring
          _ = q ^ (m + 1) := by rw [Nat.sub_add_cancel hq_pos, pow_succ']
      simp only [radixVal]
      omega

/-- Coordinatewise monotonicity of `radixVal`: if `a i ≤ b i` for all `i`, then
`radixVal q m a ≤ radixVal q m b`. -/
theorem radixVal_le_of_forall_le {q : ℕ} :
    ∀ (m : ℕ) {a b : Fin m → ℕ}, (∀ i, a i ≤ b i) → radixVal q m a ≤ radixVal q m b
  | 0, _, _, _ => le_rfl
  | m + 1, a, b, hle => by
      simp only [radixVal]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (hle (Fin.last m)))
        (radixVal_le_of_forall_le m (fun j ↦ hle j.castSucc))

/-- Additivity of `radixVal` on `a + b`. -/
theorem radixVal_add (q : ℕ) :
    ∀ (m : ℕ) (a b : Fin m → ℕ), radixVal q m (a + b) = radixVal q m a + radixVal q m b
  | 0, _, _ => rfl
  | m + 1, a, b => by
      simp only [radixVal, Pi.add_apply]
      have hih : radixVal q m (fun j ↦ a j.castSucc + b j.castSucc) =
          radixVal q m (fun j ↦ a j.castSucc) + radixVal q m (fun j ↦ b j.castSucc) :=
        radixVal_add q m (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc)
      rw [hih]
      ring

/-- Injectivity of `radixVal` on tuples with digits `< q`. -/
theorem radixVal_injective {q : ℕ} :
    ∀ (m : ℕ) {a b : Fin m → ℕ},
      (∀ i, a i < q) → (∀ i, b i < q) → radixVal q m a = radixVal q m b → a = b
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | m + 1, a, b, ha, hb, heq => by
      simp only [radixVal] at heq
      have hpa := radixVal_lt_pow m (fun j ↦ ha j.castSucc)
      have hpb := radixVal_lt_pow m (fun j ↦ hb j.castSucc)
      have hlast : a (Fin.last m) = b (Fin.last m) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (a (Fin.last m) + 1) * q ^ m ≤ b (Fin.last m) * q ^ m :=
            Nat.mul_le_mul_right _ hlt
          nlinarith
        · have h1 : (b (Fin.last m) + 1) * q ^ m ≤ a (Fin.last m) * q ^ m :=
            Nat.mul_le_mul_right _ hgt
          nlinarith
      have hlast_eq : a (Fin.last m) * q ^ m = b (Fin.last m) * q ^ m := by rw [hlast]
      have hpref : (fun j : Fin m ↦ a j.castSucc) = (fun j : Fin m ↦ b j.castSucc) :=
        radixVal_injective m (fun j ↦ ha j.castSucc) (fun j ↦ hb j.castSucc) (by omega)
      ext j
      exact Fin.lastCases hlast (fun k ↦ congrFun hpref k) j

/-- Exact numeric value of `col : Fin (Fintype.card F ^ m)` as `radixVal` of the digit coordinates
of `vecEquivFin F m col`. -/
theorem col_val_eq_radixVal (F : Type*) [Field F] [Fintype F] :
    ∀ (m : ℕ) (col : Fin (Fintype.card F ^ m)),
      col.1 = radixVal (Fintype.card F) m
        (fun i ↦ ((fieldEquivFin F).symm (vecEquivFin F m col i)).1)
  | 0, col => by
      have hlt : col.1 < 1 := by simpa using col.2
      simp [radixVal]
      omega
  | m + 1, col => by
      let q := Fintype.card F
      obtain ⟨c, j', rfl⟩ := exists_rmBlockCol q m col
      rw [rmBlockCol_val, rmBlockCol_apply, vecEquivFin_succ_block, radixVal]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Equiv.symm_apply_apply]
      rw [col_val_eq_radixVal F m j']

private def rmBlockOffset (q r m idx : ℕ) : ℕ :=
  ((List.range idx).map fun i ↦ (rmExponentsList q (r - (min r (q - 1) - i)) m).length).sum

private lemma rmBlockRow_val (q r m idx : ℕ) (hidx : idx < min r (q - 1) + 1)
    (r' : Fin (rmExponentsList q (r - (min r (q - 1) - idx)) m).length) :
    (rmBlockRow q r m idx hidx r').1 = rmBlockOffset q r m idx + r'.1 := by
  let w := min r (q - 1)
  have hnodup := nodup_rmExponentsList q r (m + 1)
  have hlist_eq : rmExponentsList q r (m + 1) =
      ((List.range (w + 1)).map fun i ↦
        let d := w - i
        (rmExponentsList q (r - d) m).map fun e' ↦
          Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) e' d).flatten :=
    rmExponentsList_succ_vars q r m
  let pref := ((List.range idx).map fun i ↦
    let d := w - i
    (rmExponentsList q (r - d) m).map fun e' ↦
      Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) e' d).flatten
  let cur := (rmExponentsList q (r - (w - idx)) m).map fun e' ↦
    Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) e' (w - idx)
  let suff := ((List.drop (idx + 1) (List.range (w + 1))).map fun i ↦
    let d := w - i
    (rmExponentsList q (r - d) m).map fun e' ↦
      Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) e' d).flatten
  have hsplit_range : List.range (w + 1) =
      List.range idx ++ idx :: List.drop (idx + 1) (List.range (w + 1)) := by
    have htd := (List.take_append_drop idx (List.range (w + 1))).symm
    have htake : List.take idx (List.range (w + 1)) = List.range idx := by
      rw [List.take_range, Nat.min_eq_left (by dsimp [w]; omega)]
    have hdrop : List.drop idx (List.range (w + 1)) =
        idx :: List.drop (idx + 1) (List.range (w + 1)) := by
      have hlen : idx < (List.range (w + 1)).length := by
        simp only [List.length_range]; dsimp [w]; omega
      rw [List.drop_eq_getElem_cons hlen, List.getElem_range]
    conv_lhs => rw [htd, htake, hdrop]
  have hL_split : rmExponentsList q r (m + 1) = pref ++ (cur ++ suff) := by
    rw [hlist_eq, hsplit_range, List.map_append, List.flatten_append,
      List.map_cons, List.flatten_cons]
  have hnodup_split : (pref ++ (cur ++ suff)).Nodup := hL_split ▸ hnodup
  have hcur_nodup : cur.Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hnodup_split).2.1).1
  have hr_len : r'.1 < cur.length := by simp only [cur, List.length_map]; exact r'.2
  have hr_mem : cur[r'.1]'hr_len ∈ cur := List.getElem_mem hr_len
  have hidx_eq : (pref ++ (cur ++ suff)).idxOf (cur[r'.1]'hr_len) =
      pref.length + r'.1 := by
    rw [List.idxOf_append_of_notMem, List.idxOf_append_of_mem hr_mem,
      List.Nodup.idxOf_getElem hcur_nodup]
    intro hmem_p
    exact (List.nodup_append.mp hnodup_split).2.2 _ hmem_p _
      (List.mem_append_left suff hr_mem) rfl
  have hpref_len : pref.length = rmBlockOffset q r m idx := by
    simp [pref, rmBlockOffset, List.length_flatten, Function.comp_def, w]
  rw [rmBlockRow_val_def]
  change (rmExponentsList q r (m + 1)).idxOf
      (Fin.snoc ((rmExponentsList q (r - (w - idx)) m)[r']) (w - idx)) =
    rmBlockOffset q r m idx + r'.1
  simp only [hL_split, cur, List.getElem_map, Fin.getElem_fin] at hidx_eq ⊢
  rw [hidx_eq, hpref_len]

private lemma rmBlockOffset_add_length_le {q r m : ℕ} :
    ∀ {idx₁ idx₂ : ℕ}, idx₁ < idx₂ →
      rmBlockOffset q r m idx₁ + (rmExponentsList q (r - (min r (q - 1) - idx₁)) m).length ≤
        rmBlockOffset q r m idx₂
  | idx₁, idx₂, hlt => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      induction k with
      | zero =>
          simp [rmBlockOffset, List.range_succ]
      | succ k ih =>
          have h1 : idx₁ < idx₁ + k + 1 := by omega
          have hih := ih h1
          have hstep : rmBlockOffset q r m (idx₁ + (k + 1) + 1) =
              rmBlockOffset q r m (idx₁ + k + 1) +
                (rmExponentsList q (r - (min r (q - 1) - (idx₁ + k + 1))) m).length := by
            have heq : idx₁ + (k + 1) + 1 = (idx₁ + k + 1) + 1 := by omega
            rw [heq]
            simp only [rmBlockOffset, List.range_succ, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton]
          omega

/-- Strictly increasing radix order of `q - 1 - e` along `rmExponentsList q r m`. -/
theorem radixVal_complement_strictMono {q : ℕ} (hq : 0 < q) :
    ∀ (r m : ℕ) (s₁ s₂ : Fin (rmExponentsList q r m).length),
      s₁ < s₂ →
      radixVal q m (fun i ↦ q - 1 - (rmExponentsList q r m)[s₁] i) <
        radixVal q m (fun i ↦ q - 1 - (rmExponentsList q r m)[s₂] i)
  | r, 0, s₁, s₂, hs => by
      have hlen : (rmExponentsList q r 0).length = 1 := by
        rw [rmExponentsList_zero_vars]
        rfl
      omega
  | r, m + 1, s₁, s₂, hs => by
      let w := min r (q - 1)
      have hw_lt : w < q := by
        have : w ≤ q - 1 := Nat.min_le_right r (q - 1)
        omega
      let e₁ := (rmExponentsList q r (m + 1))[s₁]
      let e₂ := (rmExponentsList q r (m + 1))[s₂]
      let d₁ := e₁ (Fin.last m)
      let d₂ := e₂ (Fin.last m)
      have he₁_mem := mem_reducedExponentsLE_of_mem_rmExponentsList hq (List.getElem_mem s₁.2)
      have he₂_mem := mem_reducedExponentsLE_of_mem_rmExponentsList hq (List.getElem_mem s₂.2)
      rw [mem_reducedExponentsLE_iff] at he₁_mem he₂_mem
      have hd₁_le : d₁ ≤ w := by
        have h1 : e₁ (Fin.last m) ≤ ∑ j : Fin (m + 1), e₁ j :=
          Finset.single_le_sum (f := e₁) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last m))
        have h2 : (∑ j : Fin (m + 1), (e₁ j : ℤ)) ≤ (r : ℤ) := he₁_mem.2
        have h2n : ∑ j : Fin (m + 1), e₁ j ≤ r := by exact_mod_cast h2
        have h3 : e₁ (Fin.last m) < q := he₁_mem.1 (Fin.last m)
        dsimp [w, d₁]; omega
      have hd₂_le : d₂ ≤ w := by
        have h1 : e₂ (Fin.last m) ≤ ∑ j : Fin (m + 1), e₂ j :=
          Finset.single_le_sum (f := e₂) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last m))
        have h2 : (∑ j : Fin (m + 1), (e₂ j : ℤ)) ≤ (r : ℤ) := he₂_mem.2
        have h2n : ∑ j : Fin (m + 1), e₂ j ≤ r := by exact_mod_cast h2
        have h3 : e₂ (Fin.last m) < q := he₂_mem.1 (Fin.last m)
        dsimp [w, d₂]; omega
      let idx₁ := w - d₁
      let idx₂ := w - d₂
      have hidx₁ : idx₁ < w + 1 := by omega
      have hidx₂ : idx₂ < w + 1 := by omega
      let e₁' : Fin m → ℕ := fun j ↦ e₁ j.castSucc
      let e₂' : Fin m → ℕ := fun j ↦ e₂ j.castSucc
      have he₁'_mem : e₁' ∈ rmExponentsList q (r - (w - idx₁)) m := by
        refine mem_rmExponentsList_of_mem_reducedExponentsLE ?_
        rw [mem_reducedExponentsLE_iff]
        refine ⟨fun j ↦ he₁_mem.1 j.castSucc, ?_⟩
        have h2 : (∑ j : Fin (m + 1), (e₁ j : ℤ)) ≤ (r : ℤ) := he₁_mem.2
        have h2n : ∑ j : Fin (m + 1), e₁ j ≤ r := by exact_mod_cast h2
        rw [Fin.sum_univ_castSucc] at h2n
        have hle : ∑ j : Fin m, e₁' j ≤ r - (w - idx₁) := by
          dsimp [e₁', idx₁, d₁]; omega
        exact_mod_cast hle
      have he₂'_mem : e₂' ∈ rmExponentsList q (r - (w - idx₂)) m := by
        refine mem_rmExponentsList_of_mem_reducedExponentsLE ?_
        rw [mem_reducedExponentsLE_iff]
        refine ⟨fun j ↦ he₂_mem.1 j.castSucc, ?_⟩
        have h2 : (∑ j : Fin (m + 1), (e₂ j : ℤ)) ≤ (r : ℤ) := he₂_mem.2
        have h2n : ∑ j : Fin (m + 1), e₂ j ≤ r := by exact_mod_cast h2
        rw [Fin.sum_univ_castSucc] at h2n
        have hle : ∑ j : Fin m, e₂' j ≤ r - (w - idx₂) := by
          dsimp [e₂', idx₂, d₂]; omega
        exact_mod_cast hle
      let r₁' : Fin (rmExponentsList q (r - (w - idx₁)) m).length :=
        ⟨(rmExponentsList q (r - (w - idx₁)) m).idxOf e₁', List.idxOf_lt_length_iff.mpr he₁'_mem⟩
      let r₂' : Fin (rmExponentsList q (r - (w - idx₂)) m).length :=
        ⟨(rmExponentsList q (r - (w - idx₂)) m).idxOf e₂', List.idxOf_lt_length_iff.mpr he₂'_mem⟩
      have hs₁_eq : rmBlockRow q r m idx₁ hidx₁ r₁' = s₁ := by
        refine Fin.ext ?_
        have heq : (rmExponentsList q r (m + 1))[rmBlockRow q r m idx₁ hidx₁ r₁'] = e₁ := by
          rw [rmExponentsList_rmBlockRow]
          have hget : (rmExponentsList q (r - (w - idx₁)) m)[r₁'] = e₁' := List.getElem_idxOf _
          rw [hget]
          ext j; refine Fin.lastCases (by simp [idx₁, d₁]; omega) (fun k ↦ by simp [e₁']) j
        exact (List.Nodup.getElem_inj_iff (nodup_rmExponentsList q r (m + 1))).mp heq
      have hs₂_eq : rmBlockRow q r m idx₂ hidx₂ r₂' = s₂ := by
        refine Fin.ext ?_
        have heq : (rmExponentsList q r (m + 1))[rmBlockRow q r m idx₂ hidx₂ r₂'] = e₂ := by
          rw [rmExponentsList_rmBlockRow]
          have hget : (rmExponentsList q (r - (w - idx₂)) m)[r₂'] = e₂' := List.getElem_idxOf _
          rw [hget]
          ext j; refine Fin.lastCases (by simp [idx₂, d₂]; omega) (fun k ↦ by simp [e₂']) j
        exact (List.Nodup.getElem_inj_iff (nodup_rmExponentsList q r (m + 1))).mp heq
      have hpref₁ : radixVal q m (fun j ↦ q - 1 - e₁ j.castSucc) < q ^ m :=
        radixVal_lt_pow m (fun j ↦ by have := he₁_mem.1 j.castSucc; omega)
      have hpref₂ : radixVal q m (fun j ↦ q - 1 - e₂ j.castSucc) < q ^ m :=
        radixVal_lt_pow m (fun j ↦ by have := he₂_mem.1 j.castSucc; omega)
      have hq_pos : 0 < q ^ m := Nat.pow_pos hq
      rcases lt_trichotomy idx₁ idx₂ with hlt_idx | heq_idx | hgt_idx
      · have hd_gt : d₂ < d₁ := by dsimp [idx₁, idx₂] at hlt_idx; omega
        have hcomp_lt : q - 1 - d₁ < q - 1 - d₂ := by omega
        have h1 : (q - 1 - d₁ + 1) * q ^ m ≤ (q - 1 - d₂) * q ^ m :=
          Nat.mul_le_mul_right _ hcomp_lt
        have h2 : (q - 1 - d₁) * q ^ m + q ^ m = (q - 1 - d₁ + 1) * q ^ m := by ring
        simp only [radixVal]
        change (q - 1 - d₁) * q ^ m + radixVal q m (fun j ↦ q - 1 - e₁ j.castSucc) <
          (q - 1 - d₂) * q ^ m + radixVal q m (fun j ↦ q - 1 - e₂ j.castSucc)
        omega
      · have hd_eq : d₁ = d₂ := by dsimp [idx₁, idx₂] at heq_idx; omega
        have hr'_lt : r₁'.1 < r₂'.1 := by
          by_contra hge
          have hle := Nat.not_lt.mp hge
          have hv₁ := rmBlockRow_val q r m idx₁ hidx₁ r₁'
          have hv₂ := rmBlockRow_val q r m idx₂ hidx₂ r₂'
          have hoff_eq : rmBlockOffset q r m idx₁ = rmBlockOffset q r m idx₂ :=
            congrArg (rmBlockOffset q r m) heq_idx
          rw [hs₁_eq] at hv₁
          rw [hs₂_eq] at hv₂
          omega
        let r₂'' : Fin (rmExponentsList q (r - (w - idx₁)) m).length :=
          ⟨r₂'.1, by rw [heq_idx]; exact r₂'.2⟩
        have hih := radixVal_complement_strictMono hq (r - (w - idx₁)) m r₁' r₂''
          (Fin.lt_def.mpr hr'_lt)
        have hget₁ : (rmExponentsList q (r - (w - idx₁)) m)[r₁'] = e₁' := List.getElem_idxOf _
        have hget₂ : (rmExponentsList q (r - (w - idx₁)) m)[r₂''] = e₂' := by
          have hidx_eq : r₂''.1 = (rmExponentsList q (r - (w - idx₁)) m).idxOf e₂' := by
            dsimp only [r₂'', r₂']
            rw [heq_idx]
          simp only [Fin.getElem_fin, hidx_eq]
          exact List.getElem_idxOf _
        rw [hget₁, hget₂] at hih
        have hmul_eq : (q - 1 - d₁) * q ^ m = (q - 1 - d₂) * q ^ m := by rw [hd_eq]
        simp only [radixVal]
        change (q - 1 - d₁) * q ^ m + radixVal q m (fun j ↦ q - 1 - e₁' j) <
          (q - 1 - d₂) * q ^ m + radixVal q m (fun j ↦ q - 1 - e₂' j)
        omega
      · exfalso
        have hv₁ := rmBlockRow_val q r m idx₁ hidx₁ r₁'
        have hv₂ := rmBlockRow_val q r m idx₂ hidx₂ r₂'
        rw [hs₁_eq] at hv₁
        rw [hs₂_eq] at hv₂
        have hoff := rmBlockOffset_add_length_le (q := q) (r := r) (m := m) hgt_idx
        have hr₂_lt := r₂'.2
        omega

private lemma rmChainedGeneratorMatrix_block_apply' (F : Type*) [Field F] [Fintype F]
    (r m : ℕ) (idx : ℕ) (hidx : idx < min r (Fintype.card F - 1) + 1)
    (r' : Fin (rmExponentsList (Fintype.card F)
      (r - (min r (Fintype.card F - 1) - idx)) m).length)
    (c : Fin (Fintype.card F)) (j' : Fin (Fintype.card F ^ m))
    (row : Fin (rmExponentsList (Fintype.card F) r (m + 1)).length)
    (hrow : rmBlockRow (Fintype.card F) r m idx hidx r' = row) :
    rmChainedGeneratorMatrix F r (m + 1) row (rmBlockCol (Fintype.card F) m c j') =
      (rmNewtonPoly F (min r (Fintype.card F - 1) - idx)).eval (fieldEquivFin F c) *
        rmChainedGeneratorMatrix F (r - (min r (Fintype.card F - 1) - idx)) m r' j' := by
  subst hrow
  exact rmChainedGeneratorMatrix_block_apply_row_col F r m idx hidx r' c j'

/-- Exact cumulative support of the first $s + 1$ rows of `rmChainedGeneratorMatrix F r m`:
$\bigcup_{s' \le s} \mathrm{supp}(\Gamma(G_{r,m})_{s'}) =
 \{ \mathrm{col} \in \mathrm{Fin}(q^m) \mid
    \mathrm{col}.1 \le \mathrm{radix}_q(q - 1 - e^{(s)}) \}$. -/
theorem prefixSupport_rmChainedGeneratorMatrix (F : Type*) [Field F] [Fintype F] :
    ∀ (r m : ℕ) (s : Fin (rmExponentsList (Fintype.card F) r m).length),
      (⋃ s' ≤ s, Function.support ((rmChainedGeneratorMatrix F r m).row s')) =
        {col : Fin (Fintype.card F ^ m) |
          col.1 ≤ radixVal (Fintype.card F) m
            (fun i ↦ Fintype.card F - 1 - (rmExponentsList (Fintype.card F) r m)[s] i)}
  | r, 0, s => by
      ext col
      have hcol0 : col.1 < 1 := by simpa using col.2
      simp only [Set.mem_iUnion, Function.mem_support, Matrix.row_apply, Set.mem_ofPred_eq,
        radixVal]
      exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨s, le_rfl, by simp [rmChainedGeneratorMatrix_apply]⟩⟩
  | r, m + 1, s => by
      let q := Fintype.card F
      let w := min r (q - 1)
      have hw_lt : w < q := by
        have : w ≤ q - 1 := Nat.min_le_right r (q - 1)
        have : 0 < q := Fintype.card_pos
        omega
      let e := (rmExponentsList q r (m + 1))[s]
      let d := e (Fin.last m)
      have he_mem := mem_reducedExponentsLE_of_mem_rmExponentsList Fintype.card_pos
        (List.getElem_mem s.2)
      rw [mem_reducedExponentsLE_iff] at he_mem
      have hd_lt_q : d < q := he_mem.1 (Fin.last m)
      have hd_le : d ≤ w := by
        have h1 : e (Fin.last m) ≤ ∑ j : Fin (m + 1), e j :=
          Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (Fin.last m))
        have h2 : (∑ j : Fin (m + 1), (e j : ℤ)) ≤ (r : ℤ) := he_mem.2
        have h2n : ∑ j : Fin (m + 1), e j ≤ r := by exact_mod_cast h2
        dsimp [w, d]; omega
      let idx := w - d
      have hidx : idx < w + 1 := by omega
      let e' : Fin m → ℕ := fun j ↦ e j.castSucc
      have he'_mem : e' ∈ rmExponentsList q (r - (w - idx)) m := by
        refine mem_rmExponentsList_of_mem_reducedExponentsLE ?_
        rw [mem_reducedExponentsLE_iff]
        refine ⟨fun j ↦ he_mem.1 j.castSucc, ?_⟩
        have h2 : (∑ j : Fin (m + 1), (e j : ℤ)) ≤ (r : ℤ) := he_mem.2
        have h2n : ∑ j : Fin (m + 1), e j ≤ r := by exact_mod_cast h2
        rw [Fin.sum_univ_castSucc] at h2n
        have hle : ∑ j : Fin m, e' j ≤ r - (w - idx) := by
          dsimp [e', idx, d]; omega
        exact_mod_cast hle
      let r' : Fin (rmExponentsList q (r - (w - idx)) m).length :=
        ⟨(rmExponentsList q (r - (w - idx)) m).idxOf e', List.idxOf_lt_length_iff.mpr he'_mem⟩
      have hs_eq : rmBlockRow q r m idx hidx r' = s := by
        refine Fin.ext ?_
        have heq : (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx r'] = e := by
          rw [rmExponentsList_rmBlockRow]
          have hget : (rmExponentsList q (r - (w - idx)) m)[r'] = e' := List.getElem_idxOf _
          rw [hget]
          ext j; refine Fin.lastCases (by simp [idx, d]; omega) (fun k ↦ by simp [e']) j
        exact (List.Nodup.getElem_inj_iff (nodup_rmExponentsList q r (m + 1))).mp heq
      have hpref_lt : radixVal q m (fun j ↦ q - 1 - e j.castSucc) < q ^ m :=
        radixVal_lt_pow m (fun j ↦ by have := he_mem.1 j.castSucc; omega)
      have hq_pos : 0 < q ^ m := Nat.pow_pos Fintype.card_pos
      ext col
      obtain ⟨c, j', rfl⟩ := exists_rmBlockCol q m col
      have hcol_val : (rmBlockCol q m c j').1 = c.1 * q ^ m + j'.1 := rmBlockCol_val q m c j'
      simp only [Set.mem_iUnion, Function.mem_support, Matrix.row_apply, Set.mem_ofPred_eq,
        radixVal]
      constructor
      · rintro ⟨s₀, hs₀_le, hne⟩
        let e₀ := (rmExponentsList q r (m + 1))[s₀]
        let d₀ := e₀ (Fin.last m)
        have he₀_mem := mem_reducedExponentsLE_of_mem_rmExponentsList Fintype.card_pos
          (List.getElem_mem s₀.2)
        rw [mem_reducedExponentsLE_iff] at he₀_mem
        have hd₀_le : d₀ ≤ w := by
          have h1 : e₀ (Fin.last m) ≤ ∑ j : Fin (m + 1), e₀ j :=
            Finset.single_le_sum (f := e₀) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last m))
          have h2 : (∑ j : Fin (m + 1), (e₀ j : ℤ)) ≤ (r : ℤ) := he₀_mem.2
          have h2n : ∑ j : Fin (m + 1), e₀ j ≤ r := by exact_mod_cast h2
          have h3 : e₀ (Fin.last m) < q := he₀_mem.1 (Fin.last m)
          dsimp [w, d₀]; omega
        let idx₀ := w - d₀
        have hidx₀ : idx₀ < w + 1 := by omega
        let e₀' : Fin m → ℕ := fun j ↦ e₀ j.castSucc
        have he₀'_mem : e₀' ∈ rmExponentsList q (r - (w - idx₀)) m := by
          refine mem_rmExponentsList_of_mem_reducedExponentsLE ?_
          rw [mem_reducedExponentsLE_iff]
          refine ⟨fun j ↦ he₀_mem.1 j.castSucc, ?_⟩
          have h2 : (∑ j : Fin (m + 1), (e₀ j : ℤ)) ≤ (r : ℤ) := he₀_mem.2
          have h2n : ∑ j : Fin (m + 1), e₀ j ≤ r := by exact_mod_cast h2
          rw [Fin.sum_univ_castSucc] at h2n
          have hle : ∑ j : Fin m, e₀' j ≤ r - (w - idx₀) := by
            dsimp [e₀', idx₀, d₀]; omega
          exact_mod_cast hle
        let r₀' : Fin (rmExponentsList q (r - (w - idx₀)) m).length :=
          ⟨(rmExponentsList q (r - (w - idx₀)) m).idxOf e₀',
            List.idxOf_lt_length_iff.mpr he₀'_mem⟩
        have hs₀_eq : rmBlockRow q r m idx₀ hidx₀ r₀' = s₀ := by
          refine Fin.ext ?_
          have heq : (rmExponentsList q r (m + 1))[rmBlockRow q r m idx₀ hidx₀ r₀'] = e₀ := by
            rw [rmExponentsList_rmBlockRow]
            have hget : (rmExponentsList q (r - (w - idx₀)) m)[r₀'] = e₀' := List.getElem_idxOf _
            rw [hget]
            ext j; refine Fin.lastCases (by simp [idx₀, d₀]; omega) (fun k ↦ by simp [e₀']) j
          exact (List.Nodup.getElem_inj_iff (nodup_rmExponentsList q r (m + 1))).mp heq
        have hblk := rmChainedGeneratorMatrix_block_apply' F r m idx₀ hidx₀ r₀' c j' s₀ hs₀_eq
        rw [hblk, mul_ne_zero_iff] at hne
        have hc_le : c.1 ≤ q - 1 - d₀ := by
          have h := (eval_rmNewtonPoly_ne_zero_iff F (by omega : w - idx₀ < q) c).mp hne.1
          dsimp [idx₀, d₀, q] at h ⊢
          omega
        have hidx₀_le : idx₀ ≤ idx := by
          by_contra hgt
          have hgt' := Nat.not_le.mp hgt
          have hv₀ := rmBlockRow_val q r m idx₀ hidx₀ r₀'
          have hv := rmBlockRow_val q r m idx hidx r'
          rw [hs₀_eq] at hv₀
          rw [hs_eq] at hv
          have hoff := rmBlockOffset_add_length_le (q := q) (r := r) (m := m) hgt'
          have hr'_lt := r'.2
          omega
        rcases lt_or_eq_of_le hidx₀_le with hidx₀_lt | heq_idx
        · have hd_lt : d < d₀ := by dsimp [idx₀, idx] at hidx₀_lt; omega
          have h1 : (c.1 + 1) * q ^ m ≤ (q - 1 - d) * q ^ m :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : c.1 * q ^ m + q ^ m = (c.1 + 1) * q ^ m := by ring
          have hj'_lt := j'.2
          change (rmBlockCol q m c j').1 ≤
            (q - 1 - d) * q ^ m + radixVal q m (fun j ↦ q - 1 - e j.castSucc)
          omega
        · have hd_eq : d₀ = d := by dsimp [idx₀, idx] at heq_idx; omega
          let r'' : Fin (rmExponentsList q (r - (w - idx₀)) m).length :=
            ⟨r'.1, by rw [heq_idx]; exact r'.2⟩
          have hr₀'_le : r₀' ≤ r'' := by
            have hv₀ := rmBlockRow_val q r m idx₀ hidx₀ r₀'
            have hv := rmBlockRow_val q r m idx hidx r'
            have hoff_eq : rmBlockOffset q r m idx₀ = rmBlockOffset q r m idx :=
              congrArg (rmBlockOffset q r m) heq_idx
            rw [hs₀_eq] at hv₀
            rw [hs_eq] at hv
            exact Fin.le_def.mpr (by dsimp [r'']; omega)
          have hih := prefixSupport_rmChainedGeneratorMatrix F (r - (w - idx₀)) m r''
          have hj'_mem : j' ∈ ⋃ u ≤ r'',
              Function.support ((rmChainedGeneratorMatrix F (r - (w - idx₀)) m).row u) :=
            Set.mem_iUnion.mpr ⟨r₀', Set.mem_iUnion.mpr ⟨hr₀'_le, hne.2⟩⟩
          rw [hih, Set.mem_ofPred_eq] at hj'_mem
          have hget' : (rmExponentsList q (r - (w - idx₀)) m)[r''] = e' := by
            have hidx_eq : r''.1 = (rmExponentsList q (r - (w - idx₀)) m).idxOf e' := by
              dsimp only [r'', r']
              rw [heq_idx]
            simp only [Fin.getElem_fin, hidx_eq]
            exact List.getElem_idxOf _
          rw [hget'] at hj'_mem
          change j'.1 ≤ radixVal q m (fun j ↦ q - 1 - e j.castSucc) at hj'_mem
          have hmul_le : c.1 * q ^ m ≤ (q - 1 - d) * q ^ m :=
            Nat.mul_le_mul_right _ (by omega)
          change (rmBlockCol q m c j').1 ≤
            (q - 1 - d) * q ^ m + radixVal q m (fun j ↦ q - 1 - e j.castSucc)
          omega
      · intro hle
        change (rmBlockCol q m c j').1 ≤
          (q - 1 - d) * q ^ m + radixVal q m (fun j ↦ q - 1 - e j.castSucc) at hle
        have hj'_lt := j'.2
        have hc_lt_q : c.1 < q := c.2
        have hw_le_q : w ≤ q - 1 := Nat.min_le_right r (q - 1)
        have hc_le_d : c.1 ≤ q - 1 - d := by
          by_contra hgt
          have hgt' := Nat.not_le.mp hgt
          have h1 : (q - 1 - d + 1) * q ^ m ≤ c.1 * q ^ m :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : (q - 1 - d) * q ^ m + q ^ m = (q - 1 - d + 1) * q ^ m := by ring
          omega
        rcases lt_or_eq_of_le hc_le_d with hc_lt | hc_eq
        · rcases lt_or_eq_of_le hd_le with hd_lt_w | hd_eq_w
          · have h_d0 : e (Fin.last m) < q - 1 - c.1 := by dsimp [d, q] at hc_lt ⊢; omega
            let d₀ := min w (q - 1 - c.1)
            have hd_lt_d₀ : d < d₀ := by
              change e (Fin.last m) < min w (q - 1 - c.1)
              rcases le_total w (q - 1 - c.1) with hle_w | hle_c
              · rw [min_eq_left hle_w]; exact hd_lt_w
              · rw [min_eq_right hle_c]; exact h_d0
            have hd₀_le_w : d₀ ≤ w := Nat.min_le_left _ _
            let idx₀ := w - d₀
            have hidx₀ : idx₀ < w + 1 := by omega
            have hzero_mem : (fun _ : Fin m ↦ 0) ∈ rmExponentsList q (r - (w - idx₀)) m := by
              rw [← Nat.sub_zero (r - (w - idx₀))]
              exact mem_rmExponentsList_of_le (Nat.zero_le _)
                (by rw [rmExponentsList_zero q Fintype.card_pos]; exact List.mem_singleton_self _)
            let r₀' : Fin (rmExponentsList q (r - (w - idx₀)) m).length :=
              ⟨(rmExponentsList q (r - (w - idx₀)) m).idxOf (fun _ ↦ 0),
                List.idxOf_lt_length_iff.mpr hzero_mem⟩
            let s₀ := rmBlockRow q r m idx₀ hidx₀ r₀'
            have hs₀_lt : s₀ < s := by
              have hv₀ := rmBlockRow_val q r m idx₀ hidx₀ r₀'
              have hv := rmBlockRow_val q r m idx hidx r'
              rw [hs_eq] at hv
              have hoff := rmBlockOffset_add_length_le (q := q) (r := r) (m := m)
                (by dsimp [idx₀, idx]; omega : idx₀ < idx)
              have hr₀'_lt := r₀'.2
              omega
            refine ⟨s₀, le_of_lt hs₀_lt, ?_⟩
            have hblk := rmChainedGeneratorMatrix_block_apply' F r m idx₀ hidx₀ r₀' c j' s₀ rfl
            rw [hblk, mul_ne_zero_iff]
            refine ⟨(eval_rmNewtonPoly_ne_zero_iff F (by omega : w - idx₀ < q) c).mpr
              (by dsimp [idx₀, d₀]; omega), ?_⟩
            have hrow0 : (rmExponentsList q (r - (w - idx₀)) m)[r₀'] = fun _ ↦ 0 :=
              List.getElem_idxOf _
            rw [rmChainedGeneratorMatrix_apply]
            refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
            have hi0 : (rmExponentsList (Fintype.card F)
                (r - (min r (Fintype.card F - 1) - idx₀)) m)[r₀'] i = 0 := congrFun hrow0 i
            rw [hi0]
            simp
          · have hr_eq_w : r = w := by
              dsimp [d, w, q] at hd_eq_w hc_lt ⊢
              omega
            have hr_sub : r - (w - idx) = 0 := by
              dsimp [idx, d]; omega
            have hrow0 : (rmExponentsList q (r - (w - idx)) m)[r'] = fun _ ↦ 0 := by
              have hmem : (rmExponentsList q (r - (w - idx)) m)[r'] ∈
                  ([fun _ ↦ 0] : List (Fin m → ℕ)) := by
                rw [← rmExponentsList_zero q Fintype.card_pos m, ← hr_sub]
                exact List.getElem_mem r'.2
              exact List.mem_singleton.mp hmem
            refine ⟨s, le_rfl, ?_⟩
            have hblk := rmChainedGeneratorMatrix_block_apply' F r m idx hidx r' c j' s hs_eq
            rw [hblk, mul_ne_zero_iff]
            refine ⟨(eval_rmNewtonPoly_ne_zero_iff F (by omega : w - idx < q) c).mpr
              (by dsimp [idx, d, q] at hc_lt ⊢; omega), ?_⟩
            rw [rmChainedGeneratorMatrix_apply]
            refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
            have hi0 : (rmExponentsList (Fintype.card F)
                (r - (min r (Fintype.card F - 1) - idx)) m)[r'] i = 0 := congrFun hrow0 i
            rw [hi0]
            simp
        · have hj'_le : j'.1 ≤ radixVal q m (fun j ↦ q - 1 - e' j) := by
            have hmul : (q - 1 - d) * q ^ m = c.1 * q ^ m := by rw [hc_eq]
            dsimp [e']
            omega
          have hih := prefixSupport_rmChainedGeneratorMatrix F (r - (w - idx)) m r'
          have hget' : (rmExponentsList q (r - (w - idx)) m)[r'] = e' := List.getElem_idxOf _
          have hj'_mem : j' ∈ ⋃ u ≤ r',
              Function.support ((rmChainedGeneratorMatrix F (r - (w - idx)) m).row u) := by
            rw [hih, Set.mem_ofPred_eq, hget']
            exact hj'_le
          rcases Set.mem_iUnion.mp hj'_mem with ⟨r₀', hr₀'⟩
          rcases Set.mem_iUnion.mp hr₀' with ⟨hr₀'_le, hr₀'_ne⟩
          let s₀ := rmBlockRow q r m idx hidx r₀'
          have hs₀_le : s₀ ≤ s := by
            have hv₀ := rmBlockRow_val q r m idx hidx r₀'
            have hv := rmBlockRow_val q r m idx hidx r'
            rw [hs_eq] at hv
            exact Fin.le_def.mpr (by omega)
          refine ⟨s₀, hs₀_le, ?_⟩
          have hblk := rmChainedGeneratorMatrix_block_apply' F r m idx hidx r₀' c j' s₀ rfl
          rw [hblk, mul_ne_zero_iff]
          refine ⟨(eval_rmNewtonPoly_ne_zero_iff F (by omega : w - idx < q) c).mpr
            (by dsimp [idx]; omega), hr₀'_ne⟩

/-- Cardinality of the cumulative support of the first $s + 1$ rows of
`rmChainedGeneratorMatrix F r m`. -/
theorem ncard_prefixSupport_rmChainedGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    (r m : ℕ) (s : Fin (rmExponentsList (Fintype.card F) r m).length) :
    (⋃ s' ≤ s, Function.support ((rmChainedGeneratorMatrix F r m).row s')).ncard =
      1 + radixVal (Fintype.card F) m
        (fun i ↦ Fintype.card F - 1 - (rmExponentsList (Fintype.card F) r m)[s] i) := by
  let q := Fintype.card F
  let B := 1 + radixVal q m (fun i ↦ q - 1 - (rmExponentsList q r m)[s] i)
  have he_mem := mem_reducedExponentsLE_of_mem_rmExponentsList Fintype.card_pos
    (List.getElem_mem s.2)
  rw [mem_reducedExponentsLE_iff] at he_mem
  have hB_le : B ≤ q ^ m := by
    have hlt : radixVal q m (fun i ↦ q - 1 - (rmExponentsList q r m)[s.1] i) < q ^ m :=
      radixVal_lt_pow m (fun i ↦ by have := he_mem.1 i; dsimp [q]; omega)
    have hq_pos : 0 < q ^ m := Nat.pow_pos Fintype.card_pos
    dsimp [B]; omega
  rw [prefixSupport_rmChainedGeneratorMatrix F r m s]
  let emb : Fin B → Fin (q ^ m) := fun x ↦ ⟨x.1, lt_of_lt_of_le x.2 hB_le⟩
  have heq :
      {col : Fin (q ^ m) |
        col.1 ≤ radixVal q m (fun i ↦ q - 1 - (rmExponentsList q r m)[s] i)} =
      Set.range emb := by
    ext col
    simp only [Set.mem_ofPred_eq, Set.mem_range, Fin.ext_iff, emb, B]
    exact ⟨fun h ↦ ⟨⟨col.1, by omega⟩, rfl⟩, fun ⟨x, hx⟩ ↦ by have := x.2; omega⟩
  have hcard := Set.ncard_range_of_injective (f := emb)
    (fun x y h ↦ Fin.ext (congrArg (Fin.val : Fin (q ^ m) → ℕ) h))
  rw [heq, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

end RadixOrderAndPrefixSupport

end Papers.arxiv_2305_05157
