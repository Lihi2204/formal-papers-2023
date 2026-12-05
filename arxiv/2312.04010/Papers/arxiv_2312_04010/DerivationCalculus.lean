module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Huang, Xueqing Chen, Zhiqi Chen,
   Ming Ding, "On a conjecture of transposed Poisson $n$-Lie algebras", arXiv:2312.04010,
   https://arxiv.org/abs/2312.04010v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04010.Identities

/-!
# Common Derivations and Derivation Sum Calculus (Section 3 of arXiv:2312.04010v1)

Formalization of Definition 3.1 and Lemma 3.2(1)--(2) in Section 3 (*Proof of the conjecture for
strong transposed Poisson $n$-Lie algebras*) of Junyuan Huang, Xueqing Chen, Zhiqi Chen, and Ming
Ding, *On a conjecture of transposed Poisson $n$-Lie algebras* (`arXiv:2312.04010v1`):

* Common derivations of `(L, *, μ)` (`def3_1_common_derivation`).
* Derivation sum expansion `(3.1)` (`lem3_3_deriv_sum_double`) and ordered alternating
  double-derivation sum identity `(3.2)` (`lem3_3_deriv_sum_triple`).

## Main declarations

* `Papers.arxiv_2312_04010.def3_1_common_derivation`
* `Papers.arxiv_2312_04010.lem3_3_deriv_sum_double`
* `Papers.arxiv_2312_04010.lem3_3_deriv_sum_triple`

## Source correspondence

From `main.tex` (`arXiv:2312.04010v1`, lines 461--652):
* `\label{der}` (Definition 3.1): `def3_1_common_derivation`.
* `\label{3.3}` (Lemma 3.2; `\label{(3.1)}`): `lem3_3_deriv_sum_double`,
  `lem3_3_deriv_sum_triple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04010

section Helpers

private lemma eq_zero_of_nsmul_eq_zero (K : Type*) {L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (k : ℕ) [Invertible (k : K)] {x : L} (hx : k • x = 0) : x = 0 := by
  have hk : (k : K) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  calc
    x = ⅟(k : K) • ((k : K) • x) := (invOf_smul_smul (k : K) x).symm
    _ = 0 := by rw [hk, smul_zero]

private lemma removeNth_update_succAbove {L : Type*} {k : ℕ} (v : Fin (k + 1) → L)
    (i : Fin (k + 1)) (r : Fin k) (z : L) :
    i.removeNth (Function.update v (i.succAbove r) z) = Function.update (i.removeNth v) r z := by
  ext s
  simp [Fin.removeNth_apply, Function.update_apply]

private lemma removeNth_update_of_le {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {i j : Fin (n + 1)} (hij : i ≤ j) (z : L) :
    i.castSucc.removeNth (Function.update v j.succ z) =
      j.insertNth z (j.removeNth (i.castSucc.removeNth v)) := by
  rw [Fin.insertNth_removeNth]
  ext k
  simp only [Fin.removeNth_apply, Function.update_apply]
  have hs : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hiff : i.castSucc.succAbove k = j.succ ↔ k = j :=
    ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hs.symm), fun h ↦ h ▸ hs⟩
  simp [hiff]

private lemma removeNth_update_of_lt {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {i j : Fin (n + 1)} (hij : i ≤ j) (z : L) :
    j.succ.removeNth (Function.update v i.castSucc z) =
      i.insertNth z (i.removeNth (j.succ.removeNth v)) := by
  rw [Fin.insertNth_removeNth]
  ext k
  simp only [Fin.removeNth_apply, Function.update_apply]
  have hs : j.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
  have hiff : j.succ.succAbove k = i.castSucc ↔ k = i :=
    ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hs.symm), fun h ↦ h ▸ hs⟩
  simp [hiff]

private lemma neg_one_pow_smul_removeNth_update_add_eq_zero {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (v : Fin (n + 2) → L)
    {i j : Fin (n + 2)} (hij : i ≠ j) (z : L) :
    (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update v j z)) +
        (-1 : ℤ) ^ (j : ℕ) • μ (j.removeNth (Function.update v i z)) = 0 := by
  suffices hlt : ∀ {a b : Fin (n + 2)}, a < b →
      (-1 : ℤ) ^ (a : ℕ) • μ (a.removeNth (Function.update v b z)) +
        (-1 : ℤ) ^ (b : ℕ) • μ (b.removeNth (Function.update v a z)) = 0 by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · rw [add_comm]; exact hlt h
  intro a b hab
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.castSucc = a :=
    Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hab)
  obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), q.succ = b :=
    Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hab)
  subst hp hq
  have hpq : p ≤ q := by simpa [Fin.castSucc_lt_succ_iff] using hab
  have hswap_rem : p.removeNth (q.succ.removeNth v) = q.removeNth (p.castSucc.removeNth v) := by
    rw [Fin.removeNth_removeNth_eq_swap]
    have hp1 : p.predAbove q.succ = q := by simp [Fin.predAbove, hpq]
    have hp2 : q.succ.succAbove p = p.castSucc :=
      Fin.succAbove_of_castSucc_lt q.succ p (Fin.castSucc_lt_succ_iff.mpr hpq)
    rw [hp1, hp2]
  rw [removeNth_update_of_le v hpq z, removeNth_update_of_lt v hpq z,
    ← hswap_rem, μ.map_insertNth, μ.map_insertNth]
  simp only [smul_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg, mul_one]
  rw [← pow_add, neg_mul, ← pow_add, add_comm (q : ℕ) (p : ℕ), neg_smul, add_neg_cancel]

private lemma sum_eq_add_sum_ite_ne {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin n) (f : Fin n → L) :
    ∑ i : Fin n, f i = f j + ∑ i : Fin n, if i = j then 0 else f i := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then 0 else f i)
    (Finset.mem_univ j)).symm
  rw [ite_eq_left rfl, zero_add] at h2
  rw [h1, h2]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

private lemma sum_ite_ne_eq_sum_succAbove {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin (n + 1)) (f : Fin (n + 1) → L) :
    (∑ i : Fin (n + 1), if i = j then 0 else f i) = ∑ k : Fin n, f (j.succAbove k) := by
  have hsplit : ∑ i : Fin (n + 1), f i = f j + ∑ k : Fin n, f (j.succAbove k) :=
    Fin.sum_univ_succAbove f j
  rw [sum_eq_add_sum_ite_ne j f] at hsplit
  exact add_left_cancel hsplit

private lemma sum_sum_eq_zero_of_skew {L : Type*} [AddCommGroup L] {n : ℕ}
    (f : Fin (n + 2) → Fin (n + 2) → L) (hf0 : ∀ i, f i i = 0)
    (hskew : ∀ i j, i ≠ j → f i j + f j i = 0) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), f i j) = 0 := by
  let g : Fin (n + 2) → Fin (n + 1) → L := fun i k ↦ f i (i.succAbove k)
  have hrow : ∀ i : Fin (n + 2), ∑ j : Fin (n + 2), f i j = ∑ k : Fin (n + 1), g i k :=
    fun i ↦ by rw [Fin.sum_univ_succAbove (f i) i, hf0 i, zero_add]
  simp_rw [hrow]
  rw [Fin.sum_sum_eq_sum_triangle_add (f := g)]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≤ j := Finset.mem_Ici.mp hj
  have h1 : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
  have h2 : j.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
  have hne : i.castSucc ≠ j.succ := Fin.ne_of_lt (Fin.castSucc_lt_succ_iff.mpr hij)
  simpa only [g, h1, h2] using hskew i.castSucc j.succ hne

private lemma sum_removeNth_update_eq_zero_of_symm {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (v : Fin (n + 2) → L)
    (a : Fin (n + 2) → Fin (n + 2) → L) (ha : ∀ i j, i ≠ j → a i j = a j i) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      if j = i then 0 else (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update v j (a i j)))) =
      0 := by
  refine sum_sum_eq_zero_of_skew _ (fun i ↦ ite_eq_left rfl) fun i j hij ↦ ?_
  rw [ite_eq_right hij.symm, ite_eq_right hij, ha i j hij]
  exact neg_one_pow_smul_removeNth_update_add_eq_zero μ v hij (a j i)

end Helpers

section CommonDerivations

variable {K L : Type*} [Field K] [NonUnitalCommRing L] [Module K L]

/-- A `K`-linear endomorphism `D : L →ₗ[K] L` is a common derivation of `(L, *, μ)` iff `D` is a
derivation of both the commutative associative algebra `(L, *)` and the `(m + 2)`-ary bracket
`(L, μ)`. -/
theorem def3_1_common_derivation {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[K] L) (D : L →ₗ[K] L) :
    (D.IsMulDerivation ∧ μ.IsNLieDerivation D) ↔
      (∀ u v : L, D (u * v) = D u * v + u * D v) ∧
        (∀ x : Fin (m + 2) → L,
          D (μ x) = ∑ i : Fin (m + 2), μ (Function.update x i (D (x i)))) := by
  rw [LinearMap.isMulDerivation_iff, AlternatingMap.isNLieDerivation_iff]
  exact and_congr
    ⟨fun h u v ↦ by rw [h u v, mul_comm v, add_comm],
      fun h u v ↦ by rw [h u v, mul_comm (D u), add_comm]⟩
    Iff.rfl

/-- Expanding `D (μ (i.removeNth y))` via the `(m + 2)`-Lie derivation condition rewrites
`∑ i, (-1)^i • (D (y i) * D (μ (i.removeNth y)))` as a double sum over `j ≠ i`. -/
theorem lem3_3_deriv_sum_double {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    {D : L →ₗ[K] L} (hD : μ.IsNLieDerivation D) (y : Fin (m + 3) → L) :
    ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (y i) * D (μ (i.removeNth y))) =
      ∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
        if j = i then 0 else
          (-1 : ℤ) ^ (i : ℕ) • (D (y i) * μ (i.removeNth (Function.update y j (D (y j))))) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (-1 : ℤ) ^ (i : ℕ) • (D (y i) * D (μ (i.removeNth y)))
        = (-1 : ℤ) ^ (i : ℕ) • (D (y i) * ∑ r : Fin (m + 2),
            μ (Function.update (i.removeNth y) r (D ((i.removeNth y) r)))) := by
          rw [hD.map_apply (i.removeNth y)]
    _ = ∑ r : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (D (y i) *
          μ (i.removeNth (Function.update y (i.succAbove r) (D (y (i.succAbove r)))))) := by
          rw [Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [removeNth_update_succAbove]
          rfl
    _ = ∑ j : Fin (m + 3), if j = i then 0 else
          (-1 : ℤ) ^ (i : ℕ) • (D (y i) * μ (i.removeNth (Function.update y j (D (y j))))) :=
          (sum_ite_ne_eq_sum_succAbove i (fun j ↦
            (-1 : ℤ) ^ (i : ℕ) •
              (D (y i) * μ (i.removeNth (Function.update y j (D (y j))))))).symm

private lemma eq_3_2_T1_vanish {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[K] L)
    (D : L →ₗ[K] L) (y : Fin (m + 3) → L) :
    (∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
      if j = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j (D (y i) * D (y j))))) = 0 :=
  sum_removeNth_update_eq_zero_of_symm μ y (fun i j ↦ D (y i) * D (y j))
    (fun _ _ _ ↦ mul_comm _ _)

private lemma eq_3_2_lhs_split {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (D : L →ₗ[K] L) (y : Fin (m + 3) → L) :
    (m + 2 : ℕ) • (∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
      if j = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) • (D (y i) * μ (i.removeNth (Function.update y j (D (y j)))))) =
      ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
        if j = i ∨ k = i ∨ k = j then 0 else
          (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth
            (Function.update (Function.update y j (D (y j))) k (y k * D (y i)))) := by
  have hterm : ∀ i j : Fin (m + 3), j ≠ i →
      (m + 2 : ℕ) • ((-1 : ℤ) ^ (i : ℕ) •
        (D (y i) * μ (i.removeNth (Function.update y j (D (y j)))))) =
        (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j (D (y i) * D (y j)))) +
          ∑ k : Fin (m + 3), if k = i ∨ k = j then 0 else
            (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth
              (Function.update (Function.update y j (D (y j))) k (y k * D (y i)))) := by
    intro i j hji
    rw [smul_comm, hμ.transposedLeibniz (D (y i)) (i.removeNth (Function.update y j (D (y j))))]
    have hs1 : (∑ r : Fin (m + 2), μ (Function.update (i.removeNth (Function.update y j (D (y j))))
        r (D (y i) * (i.removeNth (Function.update y j (D (y j)))) r))) =
        ∑ k : Fin (m + 3), if k = i then 0 else
          μ (i.removeNth (Function.update (Function.update y j (D (y j))) k
            ((Function.update y j (D (y j))) k * D (y i)))) := by
      rw [sum_ite_ne_eq_sum_succAbove i]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [removeNth_update_succAbove, Fin.removeNth_apply, mul_comm (D (y i))]
    rw [hs1, Finset.smul_sum]
    have hsplit : ∀ k : Fin (m + 3),
        (if k = i then (0 : L) else
          (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update (Function.update y j (D (y j))) k
            ((Function.update y j (D (y j))) k * D (y i))))) =
        (if k = j then
          (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j (D (y i) * D (y j)))) else 0) +
          (if k = i ∨ k = j then 0 else
            (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update (Function.update y j (D (y j))) k
              (y k * D (y i))))) := by
      intro k
      by_cases hki : k = i
      · simp [hki, hji.symm]
      · by_cases hkj : k = j
        · simp [hkj, hji, mul_comm (D (y j)) (D (y i))]
        · rw [ite_eq_right hki, ite_eq_right hkj, ite_eq_right (not_or.mpr ⟨hki, hkj⟩), zero_add,
            Function.update_of_ne hkj]
    simp_rw [smul_ite, smul_zero, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  calc
    (m + 2 : ℕ) • (∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
        if j = i then 0 else
          (-1 : ℤ) ^ (i : ℕ) • (D (y i) * μ (i.removeNth (Function.update y j (D (y j))))))
        = ∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
            if j = i then 0 else
              ((-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j (D (y i) * D (y j)))) +
                ∑ k : Fin (m + 3), if k = i ∨ k = j then 0 else
                  (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth
                    (Function.update (Function.update y j (D (y j))) k (y k * D (y i))))) := by
          simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hji
          · rw [smul_zero]
          · exact hterm i j hji
    _ = (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), if j = i then 0 else
            (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j (D (y i) * D (y j))))) +
          ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
            if j = i ∨ k = i ∨ k = j then 0 else
              (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth
                (Function.update (Function.update y j (D (y j))) k (y k * D (y i)))) := by
          have hsep : ∀ i j : Fin (m + 3),
              (if j = i then (0 : L) else
                ((-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j (D (y i) * D (y j)))) +
                  ∑ k : Fin (m + 3), if k = i ∨ k = j then 0 else
                    (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth
                      (Function.update (Function.update y j (D (y j))) k (y k * D (y i)))))) =
              (if j = i then 0 else
                (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j (D (y i) * D (y j))))) +
              (∑ k : Fin (m + 3), if j = i ∨ k = i ∨ k = j then 0 else
                (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth
                  (Function.update (Function.update y j (D (y j))) k (y k * D (y i))))) := by
            intro i j
            split_ifs with hji <;> simp [hji]
          simp_rw [hsep, Finset.sum_add_distrib]
    _ = _ := by rw [eq_3_2_T1_vanish μ D y, zero_add]

private lemma eq_3_2_M1_vanish {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[K] L)
    (D : L →ₗ[K] L) (y : Fin (m + 3) → L) :
    (∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
      if j < k then
        ∑ i : Fin (m + 3), ∑ t : Fin (m + 3),
          if j ≠ i ∧ k ≠ i ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k then
            (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth (Function.update
              (Function.update (Function.update y j (D (y j))) k (D (y k))) t (y t * y i)))
          else 0
      else 0) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hjk
  · let y' := Function.update (Function.update y j (D (y j))) k (D (y k))
    refine sum_sum_eq_zero_of_skew (fun i t ↦
      if j ≠ i ∧ k ≠ i ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k then
        (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth (Function.update y' t (y t * y i)))
      else 0) (fun i ↦ by simp) (fun i t hit ↦ ?_)
    by_cases hcond : j ≠ i ∧ k ≠ i ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k
    · have hcond' : j ≠ t ∧ k ≠ t ∧ i ≠ t ∧ i ≠ j ∧ i ≠ k :=
        ⟨hcond.2.2.2.1.symm, hcond.2.2.2.2.symm, hit, hcond.1.symm, hcond.2.1.symm⟩
      rw [ite_eq_left hcond, ite_eq_left hcond']
      have hswap := neg_one_pow_smul_removeNth_update_add_eq_zero μ y' hit (y t * y i)
      simp only [pow_succ, mul_neg, mul_one, neg_smul]
      rw [mul_comm (y i) (y t), ← neg_add, neg_eq_zero]
      exact hswap
    · have hcond' : ¬ (j ≠ t ∧ k ≠ t ∧ i ≠ t ∧ i ≠ j ∧ i ≠ k) := fun h ↦
        hcond ⟨h.2.2.2.1.symm, h.2.2.2.2.symm, hit.symm, h.1.symm, h.2.1.symm⟩
      rw [ite_eq_right hcond, ite_eq_right hcond', add_zero]
  · rfl

private lemma eq_3_2_rhs_split {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (D : L →ₗ[K] L) (y : Fin (m + 3) → L) :
    (m + 2 : ℕ) • (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
      if j < k ∧ j ≠ i ∧ k ≠ i then
        (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (y i * μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (D (y k)))))
      else 0) =
      ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
        if j = i ∨ k = i ∨ k = j then 0 else
          (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth
            (Function.update (Function.update y j (D (y j))) k (y i * D (y k)))) := by
  have hterm : ∀ i j k : Fin (m + 3), j < k → j ≠ i → k ≠ i →
      (m + 2 : ℕ) • ((-1 : ℤ) ^ ((i : ℕ) + 1) •
        (y i * μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (D (y k)))))) =
        (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (y i * D (y j))) k (D (y k)))) +
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (y i * D (y k)))) +
          ∑ t : Fin (m + 3), if t = i ∨ t = j ∨ t = k then 0 else
            (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth (Function.update
              (Function.update (Function.update y j (D (y j))) k (D (y k))) t (y t * y i))) := by
    intro i j k hjk hji hki
    let y' := Function.update (Function.update y j (D (y j))) k (D (y k))
    have hjk_ne : j ≠ k := ne_of_lt hjk
    rw [smul_comm, hμ.transposedLeibniz (y i) (i.removeNth y')]
    have hs1 :
        (∑ r : Fin (m + 2), μ (Function.update (i.removeNth y') r (y i * (i.removeNth y') r))) =
        ∑ t : Fin (m + 3), if t = i then 0 else
          μ (i.removeNth (Function.update y' t (y' t * y i))) := by
      rw [sum_ite_ne_eq_sum_succAbove i]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [removeNth_update_succAbove, Fin.removeNth_apply, mul_comm (y i)]
    rw [hs1, Finset.smul_sum]
    have hpart : ∀ t : Fin (m + 3),
        (if t = i then (0 : L) else
          (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth (Function.update y' t (y' t * y i)))) =
        (if t = j then (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth
          (Function.update (Function.update y j (y i * D (y j))) k (D (y k)))) else 0) +
        (if t = k then (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth
          (Function.update (Function.update y j (D (y j))) k (y i * D (y k)))) else 0) +
        (if t = i ∨ t = j ∨ t = k then 0 else
          (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth (Function.update y' t (y t * y i)))) := by
      intro t
      by_cases hti : t = i
      · rw [hti]; simp [hji.symm, hki.symm]
      · by_cases htj : t = j
        · have hy'j : y' j = D (y j) := by
            simp only [y', Function.update_of_ne hjk_ne, Function.update_self]
          have hupd : Function.update y' j (y' j * y i) =
              Function.update (Function.update y j (y i * D (y j))) k (D (y k)) := by
            rw [hy'j, mul_comm (D (y j)) (y i)]
            simp only [y']
            rw [Function.update_comm hjk_ne, Function.update_idem, Function.update_comm hjk_ne.symm]
          rw [htj, hupd]; simp [hji, hjk_ne]
        · by_cases htk : t = k
          · have hy'k : y' k = D (y k) := by simp only [y', Function.update_self]
            have hupd : Function.update y' k (y' k * y i) =
                Function.update (Function.update y j (D (y j))) k (y i * D (y k)) := by
              rw [hy'k, mul_comm (D (y k)) (y i)]
              simp only [y', Function.update_idem]
            rw [htk, hupd]; simp [hki, hjk_ne.symm]
          · have hy't : y' t = y t := by
              simp only [y', Function.update_of_ne htk, Function.update_of_ne htj]
            rw [ite_eq_right hti, ite_eq_right htj, ite_eq_right htk,
              ite_eq_right (not_or.mpr ⟨hti, not_or.mpr ⟨htj, htk⟩⟩), zero_add, zero_add, hy't]
    simp_rw [smul_ite, smul_zero, hpart, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  have hM1 : (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
      if j < k ∧ j ≠ i ∧ k ≠ i then
        ∑ t : Fin (m + 3), if t = i ∨ t = j ∨ t = k then 0 else
          (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth (Function.update
            (Function.update (Function.update y j (D (y j))) k (D (y k))) t (y t * y i)))
      else 0) = 0 := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    refine Eq.trans ?_ (eq_3_2_M1_vanish μ D y)
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j < k
    · simp only [hjk, true_and, ite_true]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : j ≠ i ∧ k ≠ i
      · rw [ite_eq_left hij]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t = i ∨ t = j ∨ t = k
        · have ht' : ¬ (j ≠ i ∧ k ≠ i ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k) := by tauto
          rw [ite_eq_left ht, ite_eq_right ht']
        · have ht' : j ≠ i ∧ k ≠ i ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k := by tauto
          rw [ite_eq_right ht, ite_eq_left ht']
      · have hzero : ∀ t : Fin (m + 3),
            ¬ (j ≠ i ∧ k ≠ i ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k) := fun t h ↦ hij ⟨h.1, h.2.1⟩
        rw [ite_eq_right hij]
        exact (Finset.sum_eq_zero fun t _ ↦ ite_eq_right (hzero t)).symm
    · simp [hjk]
  have hM23 :
      (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
        if j < k ∧ j ≠ i ∧ k ≠ i then
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (y i * D (y j))) k (D (y k)))) +
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (y i * D (y k))))
        else 0) =
      ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
        if j = i ∨ k = i ∨ k = j then 0 else
          (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth
            (Function.update (Function.update y j (D (y j))) k (y i * D (y k)))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : (∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
        if j < k ∧ j ≠ i ∧ k ≠ i then
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (y i * D (y j))) k (D (y k)))) +
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (y i * D (y k))))
        else 0) =
        (∑ j : Fin (m + 3), ∑ k : Fin (m + 3), if k < j ∧ k ≠ i ∧ j ≠ i then
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (y i * D (y k))))
          else 0) +
        (∑ j : Fin (m + 3), ∑ k : Fin (m + 3), if j < k ∧ j ≠ i ∧ k ≠ i then
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (y i * D (y k))))
          else 0) := by
      have hsep : ∀ j k : Fin (m + 3),
          (if j < k ∧ j ≠ i ∧ k ≠ i then
            (-1 : ℤ) ^ ((i : ℕ) + 1) •
              μ (i.removeNth (Function.update (Function.update y j (y i * D (y j))) k (D (y k)))) +
            (-1 : ℤ) ^ ((i : ℕ) + 1) •
              μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (y i * D (y k))))
          else 0) =
          (if j < k ∧ j ≠ i ∧ k ≠ i then (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (y i * D (y j))) k (D (y k))))
            else 0) +
          (if j < k ∧ j ≠ i ∧ k ≠ i then (-1 : ℤ) ^ ((i : ℕ) + 1) •
            μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (y i * D (y k))))
            else 0) := by
        intro j k; split_ifs <;> simp
      simp_rw [hsep, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hcond
      · rw [Function.update_comm (ne_of_lt hcond.1)]
      · rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hji : j = i <;> by_cases hki : k = i <;>
      rcases lt_trichotomy j k with hlt | rfl | hgt
    all_goals simp [*, lt_asymm, ne_of_lt, ne_of_gt]
  calc
    (m + 2 : ℕ) • (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
        if j < k ∧ j ≠ i ∧ k ≠ i then
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            (y i * μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (D (y k)))))
        else 0)
        = (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
            if j < k ∧ j ≠ i ∧ k ≠ i then
              (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth
                (Function.update (Function.update y j (y i * D (y j))) k (D (y k)))) +
              (-1 : ℤ) ^ ((i : ℕ) + 1) •
                μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (y i * D (y k))))
            else 0) +
          (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
            if j < k ∧ j ≠ i ∧ k ≠ i then
              ∑ t : Fin (m + 3), if t = i ∨ t = j ∨ t = k then 0 else
                (-1 : ℤ) ^ ((i : ℕ) + 1) • μ (i.removeNth (Function.update
                  (Function.update (Function.update y j (D (y j))) k (D (y k))) t (y t * y i)))
            else 0) := by
          simp_rw [Finset.smul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hcond
          · rw [hterm i j k hcond.1 hcond.2.1 hcond.2.2]
          · rw [smul_zero, add_zero]
    _ = _ := by rw [hM1, add_zero, hM23]

private lemma eq_3_2_core {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (D : L →ₗ[K] L) (y : Fin (m + 3) → L) :
    (m + 2 : ℕ) • (∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
      if j = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) • (D (y i) * μ (i.removeNth (Function.update y j (D (y j)))))) =
      (m + 2 : ℕ) • (∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
        if j < k ∧ j ≠ i ∧ k ≠ i then
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            (y i * μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (D (y k)))))
        else 0) := by
  rw [eq_3_2_lhs_split hμ D y, eq_3_2_rhs_split hμ D y]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext j; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hcond : j = i ∨ k = i ∨ k = j
  · have hcond' : j = k ∨ i = k ∨ i = j := by tauto
    rw [ite_eq_left hcond, ite_eq_left hcond']
  · have hcond' : ¬ (j = k ∨ i = k ∨ i = j) := by tauto
    have hik : i ≠ k := fun h ↦ hcond (Or.inr (Or.inl h.symm))
    rw [ite_eq_right hcond, ite_eq_right hcond']
    have hpair := neg_one_pow_smul_removeNth_update_add_eq_zero μ
      (Function.update y j (D (y j))) hik (y k * D (y i))
    have hneg := eq_neg_of_add_eq_zero_left hpair
    simpa only [pow_succ, mul_neg, mul_one, neg_smul, neg_neg] using hneg

variable [CharZero K]

/-- Over a characteristic-zero field `K`, for any transposed Poisson `(m + 2)`-Lie bracket `μ` and
`(m + 2)`-Lie derivation `D`, `∑ i, (-1)^i • (D (y i) * D (μ (i.removeNth y)))` equals the ordered
alternating double-derivation sum over `j < k` with `j ≠ i` and `k ≠ i`. -/
theorem lem3_3_deriv_sum_triple {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) {D : L →ₗ[K] L} (hD : μ.IsNLieDerivation D)
    (y : Fin (m + 3) → L) :
    ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (y i) * D (μ (i.removeNth y))) =
      ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ∑ k : Fin (m + 3),
        if j < k ∧ j ≠ i ∧ k ≠ i then
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            (y i * μ (i.removeNth (Function.update (Function.update y j (D (y j))) k (D (y k)))))
        else 0 := by
  have hinv : Invertible ((m + 2 : ℕ) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1)))
  rw [lem3_3_deriv_sum_double hD y]
  refine sub_eq_zero.mp (eq_zero_of_nsmul_eq_zero K (m + 2) ?_)
  rw [smul_sub, sub_eq_zero]
  exact eq_3_2_core hμ D y

end CommonDerivations

end Papers.arxiv_2312_04010
