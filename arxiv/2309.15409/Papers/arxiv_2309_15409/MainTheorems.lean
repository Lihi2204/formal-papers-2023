module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, Elżbieta
   Kleszcz, Monika Pilśniak, "The Sierpi\'{n}ski Domination Number", arXiv:2309.15409,
   https://arxiv.org/abs/2309.15409. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15409.CycleModOne
public import Papers.arxiv_2309_15409.CycleModTwoZero

/-!
# Main Cycle Domination Theorems and Concluding Remarks (`arXiv:2309.15409`)

This module formalizes Theorem 3.8 (`main.tex:331-507`), Section 3.3 (`main.tex:683-705`), the
headline Theorems 3.2 (`t:thm-main-1`, `main.tex:179-193`) and 3.3 (`t:thm-main-2`,
`main.tex:195-208`), and the Concluding Remarks example (`main.tex:707-723`) of Michael A. Henning,
Sandi Klavžar, Elżbieta Kleszcz, and Monika Pilśniak, *The Sierpiński Domination Number*
(`arXiv:2309.15409v1`):

* Theorem 3.8 (`t:thm-3k1dom`, `main.tex:331-507`):
  `le_sierpinskiDominationNumber_cycleGraph_three_mul_add_one`,
  `sierpinskiDominationNumber_cycleGraph_three_mul_add_one_le`,
  `sierpinskiDominationNumber_cycleGraph_three_mul_add_one_mem`, and
  `sierpinskiDominationNumber_cycleGraph_three_mul_add_one_of_mod_four_eq_zero`.
* Theorem 3.11 (`t:thm-3kdom`, `main.tex:687-705`):
  `dominationNumber_sierpinskiProduct_cycleGraph_three_mul`,
  `sierpinskiDominationNumber_cycleGraph_three_mul`, and
  `upperSierpinskiDominationNumber_cycleGraph_three_mul`.
* Theorem 3.2 (`t:thm-main-1`, `main.tex:179-193`):
  `sierpinskiDominationNumber_cycleGraph_main` and
  `sierpinskiDominationNumber_cycleGraph_main_of_mod_four_eq_zero`.
* Theorem 3.3 (`t:thm-main-2`, `main.tex:195-208`):
  `upperSierpinskiDominationNumber_cycleGraph_main`.
* Concluding Remarks example (`main.tex:711-722`):
  `concludingRemarksF`, `dominationNumber_sierpinskiProduct_concludingRemarksF`, and
  `sierpinskiDominationNumber_cycleGraph_eighteen_cycleGraph_seven`.
-/

public section

namespace Papers.arxiv_2309_15409

open SimpleGraph

/-! ## Theorem 3.8 (`t:thm-3k1dom`, `main.tex:331-507`) -/

/-- Theorem 3.8 lower bound (`main.tex:359`): For $n \ge 3$ and $k \ge 1$,
$\gamma_{\mathrm{S}}(C_n, C_{3k+1}) \ge kn$. -/
theorem le_sierpinskiDominationNumber_cycleGraph_three_mul_add_one {n k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) :
    k * n ≤ sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 1)) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (3 * k + 1) := ⟨by omega⟩
  rw [le_sierpinskiDominationNumber_iff]
  intro f
  obtain ⟨D, hD, hcard⟩ :=
    (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 1))
      f).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard, ← sum_card_layerSlice D]
  have hle : ∀ i : Fin n, k ≤ (layerSlice D i).card := by
    intro i
    have h := sub_two_le_three_mul_card_layerSlice_cycleGraph hD i
    omega
  calc
    k * n = ∑ _i : Fin n, k := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin n, (layerSlice D i).card := Finset.sum_le_sum fun i _ ↦ hle i

/-- The witness function $f : \mathrm{Fin}\ n \to \mathrm{Fin}\ (3k + 1)$ from the upper-bound
proof of Theorem 3.8 (`main.tex:462-471`), taking values $0$ and $2$ according to $i \bmod 4$. -/
private def thm38WitnessF {n k : ℕ} (hk : 1 ≤ k) (i : Fin n) : Fin (3 * k + 1) :=
  if i.val % 4 < 2 then 0 else ⟨2, by omega⟩

private lemma mem_step3Finset_thm38WitnessF_of_ne {n k : ℕ} (hk : 1 ≤ k)
    {a b : Fin n} (h : (a.val % 4 < 2) ≠ (b.val % 4 < 2)) :
    thm38WitnessF hk b ∈ step3Finset k (thm38WitnessF hk a) 2 k := by
  have : NeZero (3 * k + 1) := ⟨by omega⟩
  unfold thm38WitnessF
  by_cases ha : a.val % 4 < 2
  · have hb : ¬ (b.val % 4 < 2) := fun hb ↦ h (by simp [ha, hb])
    simp only [ha, hb, ↓reduceIte]
    have h0 := mem_step3Finset_of_lt (0 : Fin (3 * k + 1)) (a := 2) (r := k) (j := 0)
      (by omega) (by omega)
    simpa using h0
  · have hb : b.val % 4 < 2 := by
      by_contra hb
      exact h (by simp [ha, hb])
    simp only [ha, hb, ↓reduceIte]
    have hlast := mem_step3Finset_of_lt (⟨2, by omega⟩ : Fin (3 * k + 1))
      (a := 2) (r := k) (j := k - 1) (by omega) (by omega)
    have hsum : (⟨2, by omega⟩ : Fin (3 * k + 1)) +
        ⟨3 * (k - 1) + 2, by omega⟩ = 0 := by
      ext
      rw [Fin.val_add, Fin.val_zero]
      have : 2 + (3 * (k - 1) + 2) = 3 * k + 1 := by omega
      rw [this, Nat.mod_self]
    simpa [hsum] using hlast

private lemma val_sub_one_of_pos {n : ℕ} [NeZero n] (hn : 3 ≤ n) {m : Fin n}
    (hm : 0 < m.val) : (m - 1).val = m.val - 1 := by
  have hlt : (m.val - 1) + 1 < n := by
    have := m.isLt
    omega
  have hm1 : m - 1 = ⟨m.val - 1, by omega⟩ := by
    apply add_right_cancel (b := 1)
    rw [sub_add_cancel, fin_mk_add_one hn hlt]
    ext
    dsimp
    omega
  rw [hm1]

private lemma val_zero_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ((0 : Fin n) - 1).val = n - 1 := by
  have hm1 : (0 : Fin n) - 1 = ⟨n - 1, by omega⟩ := by
    apply add_right_cancel (b := 1)
    rw [sub_add_cancel, fin_mk_last_add_one hn]
  rw [hm1]

/-- Theorem 3.8 upper bound (`main.tex:460-506`): For $n \ge 3$ and $k \ge 1$,
$\gamma_{\mathrm{S}}(C_n, C_{3k+1}) \le kn + \lceil n / 4 \rceil - \lfloor n / 4 \rfloor$. -/
theorem sierpinskiDominationNumber_cycleGraph_three_mul_add_one_le {n k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) :
    sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 1)) ≤
      k * n + ((n + 3) / 4 - n / 4) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (3 * k + 1) := ⟨by omega⟩
  let f : Fin n → Fin (3 * k + 1) := thm38WitnessF hk
  refine (sierpinskiDominationNumber_le (cycleGraph n) (cycleGraph (3 * k + 1)) f).trans ?_
  let baseD : Fin n → Finset (Fin (3 * k + 1)) := fun i ↦
    step3Finset k (f (i - 1)) 2 k
  let bIdx : Fin n := if n % 4 = 3 then ⟨n - 1, by omega⟩ else 0
  let D : Fin n → Finset (Fin (3 * k + 1)) := fun i ↦
    if n % 4 ≠ 0 ∧ i = bIdx then insert 0 (baseD i) else baseD i
  have hbase_sub : ∀ i : Fin n, baseD i ⊆ D i := by
    intro i
    dsimp [D]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.rfl
  have hdom : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 1)) f).IsDominatingSet
      (layerBiUnion D : Set (Fin n × Fin (3 * k + 1))) := by
    rw [isDominatingSet_layerBiUnion_iff]
    intro i w
    by_cases hw : w = f (i - 1)
    · subst hw
      have hconn : f (i - 1) ∈ D i ∨ f i ∈ D (i - 1) := by
        let m := i - 1
        have hi : i = m + 1 := (sub_add_cancel i 1).symm
        by_cases hm0 : m.val = 0
        · have hm_eq : m = 0 := Fin.ext hm0
          have hmp1_val : (m + 1).val = 1 := by
            rw [hm_eq, zero_add, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          by_cases hmod : n % 4 = 0 ∨ n % 4 = 3
          · right
            apply hbase_sub m
            rw [hi]
            apply mem_step3Finset_thm38WitnessF_of_ne hk
            have hmm1_val : (m - 1).val = n - 1 := by
              rw [hm_eq]
              exact val_zero_sub_one hn
            intro hEq
            have : (n - 1) % 4 < 2 ↔ 1 % 4 < 2 := by simpa [hmm1_val, hmp1_val] using hEq
            omega
          · right
            have hmod0 : n % 4 ≠ 0 := by omega
            have hmod3 : n % 4 ≠ 3 := by omega
            have hDm : D m = insert 0 (baseD m) := by
              simp [D, bIdx, hm_eq, hmod0, hmod3]
            rw [hDm, hi]
            have hlt1 : (m + 1).val % 4 < 2 := by omega
            have hfm1 : f (m + 1) = 0 := by simp [f, thm38WitnessF, hlt1]
            exact Finset.mem_insert.mpr (Or.inl hfm1)
        · by_cases hmlast : m.val = n - 1
          · have hm_eq : m = ⟨n - 1, by omega⟩ := Fin.ext hmlast
            have hi_eq : i = 0 := by
              rw [hi, hm_eq]
              exact fin_mk_last_add_one hn
            have hmm1_val : (m - 1).val = n - 2 := by
              rw [val_sub_one_of_pos hn (by omega), hmlast]
              omega
            by_cases hmod0 : n % 4 = 0
            · right
              apply hbase_sub m
              rw [hi]
              apply mem_step3Finset_thm38WitnessF_of_ne hk
              have hmp1_val : (m + 1).val = 0 := by rw [← hi, hi_eq, Fin.val_zero]
              intro hEq
              have : (n - 2) % 4 < 2 ↔ 0 % 4 < 2 := by simpa [hmm1_val, hmp1_val] using hEq
              omega
            · by_cases hmod3 : n % 4 = 3
              · right
                have hDm : D m = insert 0 (baseD m) := by
                  simp [D, bIdx, hm_eq, hmod3]
                rw [hDm, hi_eq]
                have hf0 : f 0 = 0 := by simp [f, thm38WitnessF]
                exact Finset.mem_insert.mpr (Or.inl hf0)
              · left
                have hDi : D i = insert 0 (baseD i) := by
                  simp [D, bIdx, hi_eq, hmod0, hmod3]
                rw [hDi]
                have hltm : m.val % 4 < 2 := by omega
                have hfm : f m = 0 := by simp [f, thm38WitnessF, hltm]
                exact Finset.mem_insert.mpr (Or.inl hfm)
          · right
            apply hbase_sub m
            rw [hi]
            apply mem_step3Finset_thm38WitnessF_of_ne hk
            have hmm1_val : (m - 1).val = m.val - 1 := val_sub_one_of_pos hn (by omega)
            have hlt : m.val + 1 < n := by
              have := m.isLt
              omega
            have hmp1_val : (m + 1).val = m.val + 1 := val_add_one_of_lt hn hlt
            intro hEq
            have : (m.val - 1) % 4 < 2 ↔ (m.val + 1) % 4 < 2 := by
              simpa [hmm1_val, hmp1_val] using hEq
            omega
      rcases hconn with hmem | hmem
      · exact Or.inl (Or.inl hmem)
      · exact Or.inr ⟨i - 1, cycleGraph_adj_sub_one hn i, rfl, hmem⟩
    · left
      rcases mem_or_adj_step3Finset_two_of_ne hk (f (i - 1)) w hw with hmem | ⟨u, hu, hadj⟩
      · exact Or.inl (hbase_sub i hmem)
      · exact Or.inr ⟨u, hbase_sub i hu, hadj⟩
  have hcard : (layerBiUnion D).card ≤ k * n + ((n + 3) / 4 - n / 4) := by
    rw [card_layerBiUnion]
    have hle_i : ∀ i : Fin n,
        (D i).card ≤ k + if i = bIdx then (if n % 4 = 0 then 0 else 1) else 0 := by
      intro i
      dsimp [D, baseD]
      have hbase := card_step3Finset_le k (f (i - 1)) 2 k
      have hins := (Finset.card_insert_le 0 (step3Finset k (f (i - 1)) 2 k)).trans
        (Nat.add_le_add_right hbase 1)
      split_ifs <;> omega
    refine (Finset.sum_le_sum fun i _ ↦ hle_i i).trans ?_
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Nat.mul_comm n k]
    split_ifs <;> omega
  exact ((sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 1))
    f).dominationNumber_le_of_isDominatingSet hdom).trans hcard

/-- Theorem 3.8 (`t:thm-3k1dom`, `main.tex:331-336`): For $n \ge 3$ and $k \ge 1$,
$\gamma_{\mathrm{S}}(C_n, C_{3k+1}) \in \{kn, kn + 1\}$. -/
theorem sierpinskiDominationNumber_cycleGraph_three_mul_add_one_mem {n k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) :
    sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 1)) = k * n ∨
      sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 1)) = k * n + 1 := by
  have hlo := le_sierpinskiDominationNumber_cycleGraph_three_mul_add_one hn hk
  have hhi := sierpinskiDominationNumber_cycleGraph_three_mul_add_one_le hn hk
  omega

/-- Theorem 3.8 (`t:thm-3k1dom`, `main.tex:337`): For $n \ge 3$ and $k \ge 1$, if
$n \equiv 0 \pmod{4}$, then $\gamma_{\mathrm{S}}(C_n, C_{3k+1}) = kn$. -/
theorem sierpinskiDominationNumber_cycleGraph_three_mul_add_one_of_mod_four_eq_zero {n k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hmod : n % 4 = 0) :
    sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 1)) = k * n := by
  have hlo := le_sierpinskiDominationNumber_cycleGraph_three_mul_add_one hn hk
  have hhi := sierpinskiDominationNumber_cycleGraph_three_mul_add_one_le hn hk
  omega

/-! ## Section 3.3: The Cycle $C_n$ and Cycles $C_{3k}$ (`main.tex:683-705`) -/

/-- In Theorem 3.11 (`t:thm-3kdom`, `main.tex:687-705`), every Sierpiński product
$C_n \otimes_f C_{3k}$ ($n \ge 3$, $k \ge 1$) has domination number $k n$. -/
theorem dominationNumber_sierpinskiProduct_cycleGraph_three_mul
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (f : Fin n → Fin (3 * k)) :
    (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k)) f).dominationNumber = k * n := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · have hle := dominationNumber_sierpinskiProduct_le_card_mul
      (cycleGraph n) (cycleGraph (3 * k)) f
    rw [Fintype.card_fin, dominationNumber_cycleGraph] at hle
    have hdiv : (3 * k + 2) / 3 = k := by omega
    rw [hdiv] at hle
    exact hle.trans_eq (Nat.mul_comm n k)
  · obtain ⟨D, hD, hcard⟩ :=
      (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k))
        f).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard, ← sum_card_layerSlice D]
    have hslice : ∀ i : Fin n, k ≤ (layerSlice D i).card := by
      intro i
      have h := sub_two_le_three_mul_card_layerSlice_cycleGraph hD i
      omega
    calc
      k * n = ∑ _i : Fin n, k := by
        simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin n, (layerSlice D i).card :=
        Finset.sum_le_sum fun i _ ↦ hslice i

/-- Theorem 3.11, lower Sierpiński domination number (`t:thm-3kdom`, `main.tex:687-705`):
For $n \ge 3$ and $k \ge 1$, $\gamma_{\mathrm{S}}(C_n, C_{3k}) = k n$. -/
theorem sierpinskiDominationNumber_cycleGraph_three_mul
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k)) = k * n := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (3 * k) := ⟨by omega⟩
  obtain ⟨f, hf⟩ := exists_eq_sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k))
  rw [← hf, dominationNumber_sierpinskiProduct_cycleGraph_three_mul hn hk f]

/-- Theorem 3.11, upper Sierpiński domination number (`t:thm-3kdom`, `main.tex:687-705`):
For $n \ge 3$ and $k \ge 1$, $\Gamma_{\mathrm{S}}(C_n, C_{3k}) = k n$. -/
theorem upperSierpinskiDominationNumber_cycleGraph_three_mul
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    upperSierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k)) = k * n := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (3 * k) := ⟨by omega⟩
  obtain ⟨f, hf⟩ := exists_eq_upperSierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k))
  rw [← hf, dominationNumber_sierpinskiProduct_cycleGraph_three_mul hn hk f]

/-! ## Main Theorems 3.2 and 3.3 (`t:thm-main-1`, `t:thm-main-2`, `main.tex:179-208`) -/

/-- Theorem 3.2 (`t:thm-main-1`, `main.tex:179-191`): For $n \ge 3$, $k \ge 1$, and
$p \in \{0, 1, 2\}$,
* if $p = 0$, then $\gamma_{\mathrm{S}}(C_n, C_{3k+p}) = kn$;
* if $p = 1$, then $\gamma_{\mathrm{S}}(C_n, C_{3k+p}) \in \{kn, kn + 1\}$;
* if $p = 2$, then
  $\gamma_{\mathrm{S}}(C_n, C_{3k+p}) \in \{kn + \lfloor n / 2 \rfloor,
  kn + \lfloor n / 2 \rfloor + 1\}$. -/
theorem sierpinskiDominationNumber_cycleGraph_main {n k p : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hp : p ≤ 2) :
    (p = 0 → sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + p)) = k * n) ∧
    (p = 1 →
      sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + p)) = k * n ∨
        sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + p)) = k * n + 1) ∧
    (p = 2 →
      sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + p)) = k * n + n / 2 ∨
        sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + p)) =
          k * n + n / 2 + 1) := by
  refine ⟨fun hp0 ↦ ?_, fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩
  · subst hp0
    simpa using sierpinskiDominationNumber_cycleGraph_three_mul hn hk
  · subst hp1
    exact sierpinskiDominationNumber_cycleGraph_three_mul_add_one_mem hn hk
  · subst hp2
    exact sierpinskiDominationNumber_cycleGraph_three_mul_add_two_mem hn hk

/-- Theorem 3.2, second part (`t:thm-main-1`, `main.tex:192`): For $n \ge 3$ and $k \ge 1$, if
$n \equiv 0 \pmod{4}$, then $\gamma_{\mathrm{S}}(C_n, C_{3k+1}) = kn$ and
$\gamma_{\mathrm{S}}(C_n, C_{3k+2}) = kn + \lfloor n / 2 \rfloor$. -/
theorem sierpinskiDominationNumber_cycleGraph_main_of_mod_four_eq_zero {n k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hmod : n % 4 = 0) :
    sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 1)) = k * n ∧
      sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 2)) = k * n + n / 2 :=
  ⟨sierpinskiDominationNumber_cycleGraph_three_mul_add_one_of_mod_four_eq_zero hn hk hmod,
    sierpinskiDominationNumber_cycleGraph_three_mul_add_two_of_mod_four_eq_zero hn hk hmod⟩

/-- Theorem 3.3 (`t:thm-main-2`, `main.tex:195-208`): For $n \ge 3$, $k \ge 1$, and
$p \in \{0, 1, 2\}$,
* if $p = 0$, then $\Gamma_{\mathrm{S}}(C_n, C_{3k+p}) = kn$;
* if $p = 1$, then $\Gamma_{\mathrm{S}}(C_n, C_{3k+p}) = kn + \lceil n / 3 \rceil$;
* if $p = 2$, then $\Gamma_{\mathrm{S}}(C_n, C_{3k+p}) = (k + 1)n$. -/
theorem upperSierpinskiDominationNumber_cycleGraph_main {n k p : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hp : p ≤ 2) :
    upperSierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + p)) =
      if p = 0 then k * n
      else if p = 1 then k * n + (n + 2) / 3
      else (k + 1) * n := by
  have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hp_cases with rfl | rfl | rfl
  · simpa using upperSierpinskiDominationNumber_cycleGraph_three_mul hn hk
  · simpa using upperSierpinskiDominationNumber_cycleGraph_three_mul_add_one hn hk
  · simpa using upperSierpinskiDominationNumber_cycleGraph_three_mul_add_two hn hk

/-! ## Concluding Remarks Example (`main.tex:707-723`) -/

/-- The function $f : V(C_{18}) \to V(C_7)$ from the Concluding Remarks (`main.tex:711-720`),
0-indexed on $\mathrm{Fin}\ 18 \to \mathrm{Fin}\ 7$. -/
def concludingRemarksF (i : Fin 18) : Fin 7 :=
  if i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 17 then 3
  else if i.val = 1 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 6 then 1
  else if i.val = 7 ∨ i.val = 8 then 6
  else if i.val = 9 ∨ i.val = 10 then 4
  else if i.val = 11 ∨ i.val = 12 then 2
  else if i.val = 13 ∨ i.val = 14 then 0
  else 5

private lemma concludingRemarksF_add_one_mem_step3Finset :
    ∀ i : Fin 18,
      concludingRemarksF (i + 1) ∈ step3Finset 2 (concludingRemarksF (i - 1)) 2 2 := by
  decide

/-- The witness dominating set of size $36$ in $C_{18} \otimes_f C_7$ for the Concluding Remarks
example (`main.tex:711-722`). -/
private def concludingRemarksDomFinset : Finset (Fin 18 × Fin 7) :=
  layerBiUnion fun i : Fin 18 ↦ step3Finset 2 (concludingRemarksF (i - 1)) 2 2

private lemma isDominatingSet_concludingRemarksDomFinset :
    (sierpinskiProduct (cycleGraph 18) (cycleGraph 7) concludingRemarksF).IsDominatingSet
      (concludingRemarksDomFinset : Set (Fin 18 × Fin 7)) := by
  unfold concludingRemarksDomFinset
  rw [isDominatingSet_layerBiUnion_iff]
  intro i w
  by_cases hw : w = concludingRemarksF (i - 1)
  · right
    refine ⟨i - 1, cycleGraph_adj_sub_one (by omega) i, hw, ?_⟩
    simpa [sub_add_cancel] using concludingRemarksF_add_one_mem_step3Finset (i - 1)
  · exact Or.inl (mem_or_adj_step3Finset_two_of_ne (k := 2) (by omega)
      (concludingRemarksF (i - 1)) w hw)

private lemma card_concludingRemarksDomFinset_le :
    concludingRemarksDomFinset.card ≤ 36 := by
  unfold concludingRemarksDomFinset
  rw [card_layerBiUnion]
  calc
    ∑ i : Fin 18, (step3Finset 2 (concludingRemarksF (i - 1)) 2 2).card
      ≤ ∑ _i : Fin 18, 2 :=
        Finset.sum_le_sum fun i _ ↦ card_step3Finset_le 2 (concludingRemarksF (i - 1)) 2 2
    _ = 36 := by simp

/-- In the Concluding Remarks example (`main.tex:711-722`),
$\gamma(C_{18} \otimes_f C_7) = 36$. -/
theorem dominationNumber_sierpinskiProduct_concludingRemarksF :
    (sierpinskiProduct (cycleGraph 18) (cycleGraph 7) concludingRemarksF).dominationNumber =
      36 := by
  apply le_antisymm
  · exact ((sierpinskiProduct (cycleGraph 18) (cycleGraph 7)
      concludingRemarksF).dominationNumber_le_of_isDominatingSet
        isDominatingSet_concludingRemarksDomFinset).trans card_concludingRemarksDomFinset_le
  · have hlo := le_sierpinskiDominationNumber_cycleGraph_three_mul_add_one
      (n := 18) (k := 2) (by omega) (by omega)
    exact hlo.trans (sierpinskiDominationNumber_le (cycleGraph 18) (cycleGraph 7)
      concludingRemarksF)

/-- In the Concluding Remarks example (`main.tex:711-722`),
$\gamma_{\mathrm{S}}(C_{18}, C_7) = 36$. -/
theorem sierpinskiDominationNumber_cycleGraph_eighteen_cycleGraph_seven :
    sierpinskiDominationNumber (cycleGraph 18) (cycleGraph 7) = 36 := by
  apply le_antisymm
  · rw [← dominationNumber_sierpinskiProduct_concludingRemarksF]
    exact sierpinskiDominationNumber_le (cycleGraph 18) (cycleGraph 7) concludingRemarksF
  · exact le_sierpinskiDominationNumber_cycleGraph_three_mul_add_one
      (n := 18) (k := 2) (by omega) (by omega)

end Papers.arxiv_2309_15409
