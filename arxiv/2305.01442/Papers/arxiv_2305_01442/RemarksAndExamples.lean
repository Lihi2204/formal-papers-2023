module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Kumar, Sudhan Majhi, Subhabrata
   Paul, "A Direct Construction of Optimal Symmetrical Z-Complementary Code Sets of Prime Power
   Lengths", arXiv:2305.01442 (v1), https://arxiv.org/abs/2305.01442v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01442.MainTheorem

/-!
# Remarks 1–5, Section IV Comparison, Example 1, Table 1, and Figures 1–2

This module formalizes all special-case corollaries, structural comparisons, and the worked
ternary example of Kumar, Majhi, and Paul (`arXiv:2305.01442v1`, `accepted_isit_v1.tex`,
lines 380–490):

1. **Remark 1 (`\label{rem1}`, `remark1_delta_zero_isCCC`)**: Setting $\delta = 0$ (for $0 < m$)
   yields an optimal $(p^k, p^k, p^m)$-complete complementary code (`IsQaryCCC`).
2. **Remark 2 (`\label{rem2}`, `remark2_binary_isOptimalZCCS`)**: Setting $p = 2$ yields an
   optimal binary $(2^{k+\delta}, 2^k, 2^m, 2^{m-\delta})$-ZCCS (`IsQaryOptimalZCCS`).
3. **Remark 3 (`\label{rem3}`, `remark3_k_eq_one_isOptimalZCCS`)**: Setting $k = 1$ yields an
   optimal $(p^{\delta+1}, p, p^m, p^{m-\delta})$-ZCCS (`IsQaryOptimalZCCS`).
4. **Section IV & Remark 4 (`\label{rem4}`, `IsQarySZCCS.isQaryZCCS`,
   `IsQaryOptimalSZCCS.isQaryOptimalZCCS`, `remark4_general_isOptimalZCCS`)**: Every
   $(K, M, N, Z)$-SZCCS with $0 < Z < N$ is a $(K, M, N, Z + 1)$-ZCCS, and optimality of
   SZCCS implies optimality of ZCCS whenever $(Z + 1) \mid N$, yielding optimal
   $(p^{k+\delta}, p^k, p^m, p^{m-\delta})$-ZCCSs for all parameters in Theorem 1.
5. **Remark 5 (`\label{rem5}`, `remark5_binary_8_2_isOptimalSZCCS`)**: Setting $p = 2$,
   $\delta = 2$, $k = 1$ (with $2 < m$) yields an optimal $(8, 2, 2^m, 2^{m-2}-1)$-SZCCS.
6. **Example 1, Table 1, Figure 1 (`\label{fig5.1}`,
   `aacs.eps`), and Figure 2 (`\label{fig5.2}`, `accs.eps`)**:
   - `example1Partition`, `example1CodeSet`, and `example1_isOptimalSZCCS` for
     $(p, q, m, \delta, k) = (3, 3, 3, 1, 1)$ and $g(x_1, x_2, x_3) = x_1 x_2$.
   - `table1CodeSet` encoding all 9 codes $A^0, \dots, A^8$ of Table 1,
     `table1_eq_example1CodeSet_swap` proving exact agreement with `example1CodeSet` up to the
     row swap $\sigma_1 \in \{0, 2, 1\}$ (`Equiv.swap 1 2`), and `table1_isOptimalSZCCS`.
   - `figure1_A0_aacf_values` verifying the plotted AACF curve of $A^0$ in Figure 1
     (`81` at $\tau = 0$, `54` at $\tau = 9$, `27` at $\tau = 18$, and `0` elsewhere on
     $0 \le \tau \le 26$).
   - `figure2_A2_A8_accf_values` verifying the plotted ACCF magnitude curve between $A^2$ and
     $A^8$ in Figure 2 (`27` at $\tau = 9, 18$, and `0` elsewhere on $0 \le \tau \le 26$).

## Main declarations

* `Papers.arxiv_2305_01442.IsQarySZCCS.isQaryZCCS`,
  `Papers.arxiv_2305_01442.IsQaryOptimalSZCCS.isQaryOptimalZCCS`: Section IV bridge from
  SZCCS (and optimal SZCCS) to ZCCS (and optimal ZCCS).
* `Papers.arxiv_2305_01442.remark1_delta_zero_isCCC`: Remark 1 ($\delta = 0 \implies$ CCC).
* `Papers.arxiv_2305_01442.remark2_binary_isOptimalZCCS`: Remark 2 ($p = 2$).
* `Papers.arxiv_2305_01442.remark3_k_eq_one_isOptimalZCCS`: Remark 3 ($k = 1$).
* `Papers.arxiv_2305_01442.remark4_general_isOptimalZCCS`: Remark 4 (general ZCCS specialization).
* `Papers.arxiv_2305_01442.remark5_binary_8_2_isOptimalSZCCS`:
  Remark 5 ($p = 2, \delta = 2, k = 1$).
* `Papers.arxiv_2305_01442.example1Partition`, `Papers.arxiv_2305_01442.example1CodeSet`,
  `Papers.arxiv_2305_01442.example1_isOptimalSZCCS`: Example 1.
* `Papers.arxiv_2305_01442.table1CodeSet`,
  `Papers.arxiv_2305_01442.table1_eq_example1CodeSet_swap`,
  `Papers.arxiv_2305_01442.table1_isOptimalSZCCS`: Table 1.
* `Papers.arxiv_2305_01442.figure1_A0_aacf_values`,
  `Papers.arxiv_2305_01442.figure2_A2_A8_accf_values`: Figures 1 and 2 (`fig5.1`, `fig5.2`).

## Source correspondence

* `accepted_isit_v1.tex` (`arXiv:2305.01442v1`):
  - Remark 1 (`\label{rem1}`, lines 380–382): `remark1_delta_zero_isCCC`.
  - Remark 2 (`\label{rem2}`, lines 383–385): `remark2_binary_isOptimalZCCS`.
  - Remark 3 (`\label{rem3}`, lines 386–388): `remark3_k_eq_one_isOptimalZCCS`.
  - Remark 4 (`\label{rem4}`, lines 389–391) & Section IV (lines 489–490):
    `IsQarySZCCS.isQaryZCCS`, `IsQaryOptimalSZCCS.isQaryOptimalZCCS`,
    `remark4_general_isOptimalZCCS`.
  - Remark 5 (`\label{rem5}`, lines 392–394): `remark5_binary_8_2_isOptimalSZCCS`.
  - Example 1 (`\label{ex5.1}`, lines 396–399): `example1Partition`, `example1CodeSet`,
    `example1_isOptimalSZCCS`.
  - Table 1 (`\label{table 5.1}`, lines 400–467): `table1Partition`, `table1CodeSet`,
    `table1_eq_constructedCodeSet`, `table1_isOptimalSZCCS`.
  - Figure 1 (`\label{fig5.1}`, `aacs.eps`, lines 468–473): `figure1_A0_aacf_values`.
  - Figure 2 (`\label{fig5.2}`, `accs.eps`, lines 474–479): `figure2_A2_A8_accf_values`.

## Formalization Notes

* In Table 1 (`\label{table 5.1}`, lines 406–465), the explicit $9 \times 3 \times 27$ array
  is generated by Theorem 1 with the transposed permutation $\pi(1) = 2, \pi(2) = 1$
  (`table1Partition`, giving $a^t_{\sigma_1} = x_1 x_2 + \sigma_1 x_2 + t_1 x_1 + t_2 x_3$),
  whereas Example 1 (`\label{ex5.1}`, line 397) states $\pi(1) = 1, \pi(2) = 2$ (exchanging
  $(t_1, \sigma_1)$). `table1_eq_constructedCodeSet` proves exact entrywise equality across all
  $729$ entries (`table1CodeSet t σ r = constructedCodeSet ... table1Partition ... t σ r`), and
  `table1_isOptimalSZCCS` proves Table 1 is an optimal $(9, 3, 27, 8)$-SZCCS.
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2305_01442

/-! ### Section IV Bridge & Remarks 1–5 -/

section Remarks

/-- **Section IV & Remark 4 (SZCCS implies ZCCS)**: Any $q$-ary symmetrical
$(K, M, N, Z)$-ZCCS with $Z < N$ is a $q$-ary $(K, M, N, Z + 1)$-ZCCS. -/
theorem IsQarySZCCS.isQaryZCCS {q K M N Z : ℕ} {hq : 0 < q}
    {C : Fin K → Fin M → Fin N → ZMod q} (hC : IsQarySZCCS hq C Z) (hZN : Z < N) :
    IsQaryZCCS hq C (Z + 1) := by
  rw [isQarySZCCS_def] at hC
  rw [isQaryZCCS_def]
  exact ⟨Nat.succ_pos Z, hC.isTypeIZCCS (norm_phaseCodeSet hq C) hZN⟩

/-- **Section IV (Optimality of SZCCS implies optimality of ZCCS)**: If $Z < N$ and
$(Z + 1) \mid N$, any optimal $q$-ary $(K, M, N, Z)$-SZCCS is an optimal
$q$-ary $(K, M, N, Z + 1)$-ZCCS. -/
theorem IsQaryOptimalSZCCS.isQaryOptimalZCCS {q K M N Z : ℕ} {hq : 0 < q}
    {C : Fin K → Fin M → Fin N → ZMod q} (hC : IsQaryOptimalSZCCS hq C Z)
    (hZN : Z < N) (hdvd : (Z + 1) ∣ N) :
    IsQaryOptimalZCCS hq C (Z + 1) := by
  rw [isQaryOptimalSZCCS_def, InformationTheory.isOptimalSymmetricalZCCS_iff] at hC
  rw [isQaryOptimalZCCS_def]
  exact ⟨IsQarySZCCS.isQaryZCCS ((isQarySZCCS_def hq C Z).mpr hC.1) hZN,
    hC.2.trans (Nat.mul_div_assoc M hdvd)⟩

/-- **Remark 1**: Setting $\delta = 0$ (for $0 < m$) in Theorem 1 produces a
$q$-ary $(p^k, p^k, p^m)$-complete complementary code (`IsQaryCCC`). -/
theorem remark1_delta_zero_isCCC {p q m k : ℕ} (hp : p.Prime) (hq : 0 < q) (hpq : p ∣ q)
    (hm : 0 < m) (P : PathPartition m 0 k) (lam : Fin m → ZMod q) (lam0 : ZMod q) :
    IsQaryCCC hq (fun (t σ : Fin (p ^ k)) ↦
      constructedCodeSet hp.pos (Nat.zero_le m) P lam lam0 (t.cast (by simp)) σ) := by
  have hsz := theorem1_constructedCodeSet_isSZCCS hp hq hpq hm P lam lam0
  have hsz' : InformationTheory.IsSymmetricalZCCS
      (phaseCodeSet hq (fun (t σ : Fin (p ^ k)) ↦
        constructedCodeSet hp.pos (Nat.zero_le m) P lam lam0 (t.cast (by simp)) σ))
      (p ^ m - 1) := by
    rw [isQarySZCCS_def, InformationTheory.isSymmetricalZCCS_iff] at hsz
    rw [InformationTheory.isSymmetricalZCCS_iff]
    refine ⟨fun t₁ t₂ h ↦ Fin.ext (congrArg Fin.val (hsz.1 h)),
      fun t τ hτ ↦ hsz.2.1 (t.cast (by simp)) τ (by simpa using hτ),
      fun t₁ t₂ ht τ hτ ↦ hsz.2.2 (t₁.cast (by simp)) (t₂.cast (by simp))
        (fun h ↦ ht (Fin.ext (congrArg Fin.val h))) τ (by simpa using hτ)⟩
  rw [isQaryCCC_def]
  exact hsz'.isCompleteComplementaryCode (norm_phaseCodeSet hq _) (pow_pos hp.pos m)

/-- **Remark 4 (`\label{rem4}`, general ZCCS specialization)**: For all prime $p$, $q > 0$ with
$p \mid q$, $0 \le \delta < m$, and `PathPartition m δ k`, `constructedCodeSet` is an optimal
$q$-ary $(p^{k+\delta}, p^k, p^m, p^{m-\delta})$-ZCCS. -/
theorem remark4_general_isOptimalZCCS {p q m δ k : ℕ} (hp : p.Prime) (hq : 0 < q) (hpq : p ∣ q)
    (hδm : δ < m) (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q) :
    IsQaryOptimalZCCS hq (constructedCodeSet hp.pos hδm.le P lam lam0) (p ^ (m - δ)) := by
  have hopt := theorem1_constructedCodeSet_isOptimalSZCCS hp hq hpq hδm P lam lam0
  have hpow_pos : 1 ≤ p ^ (m - δ) := Nat.one_le_pow (m - δ) p hp.pos
  have hlt : p ^ (m - δ) - 1 < p ^ m := by
    have hle : p ^ (m - δ) ≤ p ^ m := Nat.pow_le_pow_right hp.pos (Nat.sub_le m δ)
    omega
  have hdvd : (p ^ (m - δ) - 1) + 1 ∣ p ^ m := by
    rw [show (p ^ (m - δ) - 1) + 1 = p ^ (m - δ) by omega]
    exact pow_dvd_pow p (Nat.sub_le m δ)
  have hzccs := hopt.isQaryOptimalZCCS hlt hdvd
  rwa [show (p ^ (m - δ) - 1) + 1 = p ^ (m - δ) by omega] at hzccs

/-- **Remark 2**: For $p = 2$, Theorem 1 generates an optimal binary-base
$(2^{k+\delta}, 2^k, 2^m, 2^{m-\delta})$-ZCCS. -/
theorem remark2_binary_isOptimalZCCS {q m δ k : ℕ} (hq : 0 < q) (h2q : 2 ∣ q) (hδm : δ < m)
    (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q) :
    IsQaryOptimalZCCS hq (constructedCodeSet Nat.two_pos hδm.le P lam lam0) (2 ^ (m - δ)) :=
  remark4_general_isOptimalZCCS Nat.prime_two hq h2q hδm P lam lam0

/-- **Remark 3**: For $k = 1$, Theorem 1 generates an optimal
$(p^{\delta+1}, p, p^m, p^{m-\delta})$-ZCCS. -/
theorem remark3_k_eq_one_isOptimalZCCS {p q m δ : ℕ} (hp : p.Prime) (hq : 0 < q) (hpq : p ∣ q)
    (hδm : δ < m) (P : PathPartition m δ 1) (lam : Fin m → ZMod q) (lam0 : ZMod q) :
    IsQaryOptimalZCCS hq (constructedCodeSet hp.pos hδm.le P lam lam0) (p ^ (m - δ)) :=
  remark4_general_isOptimalZCCS hp hq hpq hδm P lam lam0

/-- **Remark 5**: Setting $p = 2$, $\delta = 2$, $k = 1$ (with $2 < m$) in
Theorem 1 generates an optimal $(8, 2, 2^m, 2^{m-2} - 1)$-SZCCS. -/
theorem remark5_binary_8_2_isOptimalSZCCS {q m : ℕ} (hq : 0 < q) (h2q : 2 ∣ q) (hm : 2 < m)
    (P : PathPartition m 2 1) (lam : Fin m → ZMod q) (lam0 : ZMod q) :
    IsQaryOptimalSZCCS hq (constructedCodeSet Nat.two_pos (by omega : 2 ≤ m) P lam lam0)
      (2 ^ (m - 2) - 1) :=
  theorem1_constructedCodeSet_isOptimalSZCCS Nat.prime_two hq h2q hm P lam lam0

end Remarks

/-! ### Example 1, Table 1, and Figures 1–2 -/

section Example1AndFigures

/-- **Example 1 path partition**: identity permutation $\pi(1) = 1, \pi(2) = 2$
on $\{1, 2\}$ (0-indexed `{0, 1}`) for $m = 3, \delta = 1, k = 1$. -/
def example1Partition : PathPartition 3 1 1 :=
  contiguousPartition (by decide : 0 < 1) (by decide : 1 ≤ 3 - 1)

/-- **Example 1 constructed code set**: $A = \{A^0, \dots, A^8\}$ over
$\mathbb{Z}_3$ generated by $g(x_1, x_2, x_3) = x_1 x_2$ (`lam = 0`, `lam0 = 0`). -/
def example1CodeSet : Fin 9 → Fin 3 → Fin 27 → ZMod 3 :=
  constructedCodeSet (by decide : 0 < 3) (by decide : 1 ≤ 3) example1Partition (fun _ ↦ 0) 0

/-- **Example 1 optimality**: `example1CodeSet` is an optimal ternary
symmetrical $(9, 3, 27, 8)$-ZCCS. -/
theorem example1_isOptimalSZCCS :
    IsQaryOptimalSZCCS (by decide : 0 < 3) example1CodeSet 8 :=
  theorem1_constructedCodeSet_isOptimalSZCCS (by decide : Nat.Prime 3)
    (by decide : 0 < 3) (by decide : 3 ∣ 3) (by decide : 1 < 3)
    example1Partition (fun _ ↦ 0) 0

/-- **Table 1 path partition**: transposed permutation
$\pi(1) = 2, \pi(2) = 1$ on $\{1, 2\}$ (0-indexed `{0, 1}`) for $m = 3, \delta = 1, k = 1$. -/
def table1Partition : PathPartition 3 1 1 where
  len _ := 2
  len_pos _ := by decide
  π _ :=
    { toFun := fun γ ↦ ⟨1 - γ.1, by omega⟩
      inj' := fun γ₁ γ₂ h ↦ by
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega) }
  disjoint {β₁ β₂} hne := absurd (Subsingleton.elim β₁ β₂) hne
  cover i := by
    refine ⟨0, ⟨1 - i.1, by omega⟩, Fin.ext ?_⟩
    change 1 - (1 - i.1) = i.1
    omega

@[simp]
private lemma table1Partition_len (β : Fin 1) : table1Partition.len β = 2 := by
  rfl

@[simp]
private lemma table1Partition_embed (β : Fin 1) (γ : Fin (table1Partition.len β)) :
    table1Partition.embed β γ = ⟨1 - γ.1, by omega⟩ := by
  rw [PathPartition.embed_def]
  rfl

private def table1Row0Block : Fin 9 → ZMod 3
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 0 | 4 => 1 | 5 => 2
  | 6 => 0 | 7 => 2 | 8 => 1

private def table1Row1Block : Fin 9 → ZMod 3
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 1 | 4 => 2 | 5 => 0
  | 6 => 2 | 7 => 1 | 8 => 0

private def table1Row2Block : Fin 9 → ZMod 3
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 2 | 4 => 0 | 5 => 1
  | 6 => 1 | 7 => 0 | 8 => 2

/-- **Table 1 (`\label{table 5.1}`, lines 400–467)**: explicit $9 \times 3 \times 27$ array of
ternary codes $A^0, A^1, \dots, A^8$ tabulated in Table 1 of the paper. -/
def table1CodeSet (t : Fin 9) (σ : Fin 3) (r : Fin 27) : ZMod 3 :=
  let base : ZMod 3 :=
    match σ with
    | 0 => table1Row0Block ⟨r.1 % 9, Nat.mod_lt _ (by decide)⟩
    | 1 => table1Row1Block ⟨r.1 % 9, Nat.mod_lt _ (by decide)⟩
    | 2 => table1Row2Block ⟨r.1 % 9, Nat.mod_lt _ (by decide)⟩
  let t1 : ZMod 3 := ((t.1 % 3 : ℕ) : ZMod 3)
  let t2 : ZMod 3 := ((t.1 / 3 : ℕ) : ZMod 3)
  let x1 : ZMod 3 := ((r.1 % 3 : ℕ) : ZMod 3)
  let x3 : ZMod 3 := ((r.1 / 9 : ℕ) : ZMod 3)
  base + t1 * x1 + t2 * x3

private lemma example1CodeSet_formula (t : Fin 9) (σ : Fin 3) (r : Fin 27) :
    example1CodeSet t σ r =
      ((r.1 % 3 : ℕ) : ZMod 3) * (((r.1 / 3) % 3 : ℕ) : ZMod 3) +
        (σ.1 : ZMod 3) * ((r.1 % 3 : ℕ) : ZMod 3) +
        ((t.1 % 3 : ℕ) : ZMod 3) * (((r.1 / 3) % 3 : ℕ) : ZMod 3) +
        ((t.1 / 3 : ℕ) : ZMod 3) * ((r.1 / 9 : ℕ) : ZMod 3) := by
  simp only [example1CodeSet, example1Partition, constructedCodeSet_apply, codeMVF_def,
    baseMVF_def, PathPartition.first_def, PathPartition.last_def, tailCoord_def,
    contiguousPartition_len, contiguousPartition_embed,
    InformationTheory.littleEndianDigit_val, zero_mul, Finset.sum_const_zero]
  simp only [Fin.sum_univ_def, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.val_zero, add_zero]
  erw [contiguousPartition_len]
  simp only [Fin.val_zero]
  norm_num [Nat.mod_eq_of_lt σ.2]
  ring

private lemma table1_constructed_formula (t : Fin 9) (σ : Fin 3) (r : Fin 27) :
    constructedCodeSet (by decide : 0 < 3) (by decide : 1 ≤ 3)
        table1Partition (fun _ ↦ 0) 0 t σ r =
      (((r.1 / 3) % 3 : ℕ) : ZMod 3) * ((r.1 % 3 : ℕ) : ZMod 3) +
        (σ.1 : ZMod 3) * (((r.1 / 3) % 3 : ℕ) : ZMod 3) +
        ((t.1 % 3 : ℕ) : ZMod 3) * ((r.1 % 3 : ℕ) : ZMod 3) +
        ((t.1 / 3 : ℕ) : ZMod 3) * ((r.1 / 9 : ℕ) : ZMod 3) := by
  simp only [constructedCodeSet_apply, codeMVF_def, baseMVF_def, PathPartition.first_def,
    PathPartition.last_def, tailCoord_def, table1Partition_len,
    table1Partition_embed, InformationTheory.littleEndianDigit_val,
    zero_mul, Finset.sum_const_zero]
  simp only [Fin.sum_univ_def, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.val_zero, add_zero]
  erw [table1Partition_len]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.val_zero, add_zero]
  norm_num [Nat.mod_eq_of_lt σ.2]
  ring

/-- **Table 1 exact construction match**: every one of the $9 \times 3 \times 27 = 729$ entries of
`table1CodeSet` matches `constructedCodeSet` for `table1Partition` ($\pi(1) = 2, \pi(2) = 1$). -/
theorem table1_eq_constructedCodeSet (t : Fin 9) (σ : Fin 3) (r : Fin 27) :
    table1CodeSet t σ r =
      constructedCodeSet (by decide : 0 < 3) (by decide : 1 ≤ 3)
        table1Partition (fun _ ↦ 0) 0 t σ r := by
  simp only [table1CodeSet, table1Row0Block, table1Row1Block, table1Row2Block,
    table1_constructed_formula]
  fin_cases t <;> fin_cases σ <;> revert r <;> decide

/-- **Table 1 optimality**: `table1CodeSet` is an optimal ternary symmetrical $(9, 3, 27, 8)$-ZCCS.
-/
theorem table1_isOptimalSZCCS :
    IsQaryOptimalSZCCS (by decide : 0 < 3) table1CodeSet 8 := by
  have heq : table1CodeSet =
      constructedCodeSet (by decide : 0 < 3) (by decide : 1 ≤ 3)
        table1Partition (fun _ ↦ 0) 0 := by
    ext t σ r
    exact table1_eq_constructedCodeSet t σ r
  rw [heq]
  exact theorem1_constructedCodeSet_isOptimalSZCCS (by decide : Nat.Prime 3)
    (by decide : 0 < 3) (by decide : 3 ∣ 3) (by decide : 1 < 3)
    table1Partition (fun _ ↦ 0) 0

private noncomputable def zmod3Cyclo (ω : ℂ) (x : ZMod 3) : ℂ :=
  match x.val with
  | 0 => 1
  | 1 => ω
  | _ => ω ^ 2

private lemma zmod3Cyclo_0 (ω : ℂ) : zmod3Cyclo ω 0 = 1 := rfl
private lemma zmod3Cyclo_1 (ω : ℂ) : zmod3Cyclo ω 1 = ω := rfl
private lemma zmod3Cyclo_2 (ω : ℂ) : zmod3Cyclo ω 2 = ω ^ 2 := rfl

private lemma rootOfUnity_three_cyclotomic :
    let ω := InformationTheory.rootOfUnity 3 (by decide) 1
    1 + ω + ω ^ 2 = 0 := by
  intro ω
  have hsum := InformationTheory.sum_rootOfUnity_eq_zero (by decide : 2 ≤ 3)
    (by decide : ¬ ((3 : ℤ) ∣ 1))
  rw [Fin.sum_univ_three] at hsum
  have h0 :
      InformationTheory.rootOfUnity 3 (by decide) ((1 : ℤ) * ((0 : Fin 3).val : ZMod 3)) = 1 := by
    simp
  have h1 :
      InformationTheory.rootOfUnity 3 (by decide) ((1 : ℤ) * ((1 : Fin 3).val : ZMod 3)) = ω := by
    congr 1
  have h2 :
      InformationTheory.rootOfUnity 3 (by decide) ((1 : ℤ) * ((2 : Fin 3).val : ZMod 3)) =
        ω ^ 2 := by
    rw [← InformationTheory.rootOfUnity_natCast_mul (by decide) 2 1]
    congr 1
  rw [h0, h1, h2] at hsum
  linear_combination hsum

private lemma rootOfUnity_three_eq_zmod3Cyclo (x : ZMod 3) :
    InformationTheory.rootOfUnity 3 (by decide) x =
      zmod3Cyclo (InformationTheory.rootOfUnity 3 (by decide) 1) x := by
  let ω := InformationTheory.rootOfUnity 3 (by decide) 1
  have h0 : InformationTheory.rootOfUnity 3 (by decide) 0 = 1 :=
    InformationTheory.rootOfUnity_zero 3 (by decide)
  have h1 : InformationTheory.rootOfUnity 3 (by decide) 1 = ω := rfl
  have h2 : InformationTheory.rootOfUnity 3 (by decide) 2 = ω ^ 2 := by
    rw [← show ((2 : ℕ) : ZMod 3) * 1 = 2 by decide,
      InformationTheory.rootOfUnity_natCast_mul (by decide) 2 1]
  fin_cases x <;> dsimp only <;> first | exact h0 | exact h1 | exact h2

private def codeSetPhaseHist3 (C₁ C₂ : Fin 3 → Fin 27 → ZMod 3) (τ : ℕ) : ℕ × ℕ × ℕ :=
  let diffs : List (ZMod 3) :=
    (List.finRange 3).flatMap fun σ ↦
      (List.finRange (27 - τ)).map fun i ↦
        C₁ σ ⟨i.1, by omega⟩ - C₂ σ ⟨i.1 + τ, by omega⟩
  (diffs.count 0, diffs.count 1, diffs.count 2)

private lemma list_sum_zmod3Cyclo (ω : ℂ) (xs : List (ZMod 3)) :
    (xs.map (zmod3Cyclo ω)).sum =
      ((xs.count 0 : ℕ) : ℂ) + ((xs.count 1 : ℕ) : ℂ) * ω + ((xs.count 2 : ℕ) : ℂ) * ω ^ 2 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    rcases eq_or_ne a 0 with rfl | h0
    · have h01 : ((0 : ZMod 3) == 1) = false := by decide
      have h02 : ((0 : ZMod 3) == 2) = false := by decide
      simp [zmod3Cyclo_0, h01, h02]
      ring
    · rcases eq_or_ne a 1 with rfl | h1
      · have h10 : ((1 : ZMod 3) == 0) = false := by decide
        have h12 : ((1 : ZMod 3) == 2) = false := by decide
        simp [zmod3Cyclo_1, h10, h12]
        ring
      · have ha2 : a = 2 := by
          fin_cases a
          · exact absurd rfl h0
          · exact absurd rfl h1
          · rfl
        subst ha2
        have h20 : ((2 : ZMod 3) == 0) = false := by decide
        have h21 : ((2 : ZMod 3) == 1) = false := by decide
        simp [zmod3Cyclo_2, h20, h21]
        ring

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α → List β) :
    ((xs.flatMap f).sum) = (xs.map fun x ↦ (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma qaryCodeSetACCF_natCast_eq_hist (C₁ C₂ : Fin 3 → Fin 27 → ZMod 3)
    {τ : ℕ} (hτ : τ ≤ 26) :
    let ω := InformationTheory.rootOfUnity 3 (by decide) 1
    let h := codeSetPhaseHist3 C₁ C₂ τ
    qaryCodeSetACCF (by decide : 0 < 3) C₁ C₂ (τ : ℤ) =
      (h.1 : ℂ) + (h.2.1 : ℂ) * ω + (h.2.2 : ℂ) * ω ^ 2 := by
  intro ω h
  rw [qaryCodeSetACCF_def]
  have h26 : (0 : ℤ) ≤ (τ : ℤ) ∧ (τ : ℤ) ≤ ((27 : ℕ) : ℤ) - 1 := by omega
  have hrow : ∀ σ : Fin 3,
      qaryACCF (by decide : 0 < 3) (C₁ σ) (C₂ σ) (τ : ℤ) =
      ∑ i : Fin (27 - τ),
        zmod3Cyclo ω (C₁ σ ⟨i.1, by omega⟩ - C₂ σ ⟨i.1 + τ, by omega⟩) := by
    intro σ
    rw [qaryACCF_eq_piecewise, dite_eq_left h26]
    simp only [Int.toNat_natCast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact rootOfUnity_three_eq_zmod3Cyclo _
  simp_rw [hrow, Fin.sum_univ_def]
  have hflat :
      ((List.finRange 3).map fun σ ↦
        ((List.finRange (27 - τ)).map fun i ↦
          zmod3Cyclo ω (C₁ σ ⟨i.1, by omega⟩ - C₂ σ ⟨i.1 + τ, by omega⟩)).sum).sum =
      (((List.finRange 3).flatMap fun σ ↦
        (List.finRange (27 - τ)).map fun i ↦
          C₁ σ ⟨i.1, by omega⟩ - C₂ σ ⟨i.1 + τ, by omega⟩).map (zmod3Cyclo ω)).sum := by
    rw [← list_sum_flatMap, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun σ _ ↦ ?_
    rw [List.map_map]
    rfl
  rw [hflat]
  exact list_sum_zmod3Cyclo ω _

private lemma figure1_hist_check (τ : Fin 27) :
    let h := codeSetPhaseHist3 (example1CodeSet 0) (example1CodeSet 0) τ.1
    if τ.1 = 0 then h = (81, 0, 0)
    else if τ.1 = 9 then h = (54, 0, 0)
    else if τ.1 = 18 then h = (27, 0, 0)
    else h.1 = h.2.1 ∧ h.2.1 = h.2.2 := by
  simp only [codeSetPhaseHist3, example1CodeSet_formula]
  fin_cases τ <;> decide

private lemma figure2_hist_check (τ : Fin 27) :
    let h := codeSetPhaseHist3 (example1CodeSet 2) (example1CodeSet 8) τ.1
    if τ.1 = 9 then
      h = (27, 27, 0) ∨ h = (27, 0, 27) ∨ h = (0, 27, 27)
    else if τ.1 = 18 then
      h = (27, 0, 0) ∨ h = (0, 27, 0) ∨ h = (0, 0, 27)
    else h.1 = h.2.1 ∧ h.2.1 = h.2.2 := by
  simp only [codeSetPhaseHist3, example1CodeSet_formula]
  fin_cases τ <;> decide

/-- **Figure 1 (`\label{fig5.1}`, `aacs.eps`)**: Exact aperiodic auto-correlation values of
code $A^0$ from Example 1 across all shifts $0 \le \tau \le 26$:
$\mathcal{C}(A^0, A^0)(0) = 81$, $\mathcal{C}(A^0, A^0)(9) = 54$, $\mathcal{C}(A^0, A^0)(18) = 27$,
and $\mathcal{C}(A^0, A^0)(\tau) = 0$ for all other $0 \le \tau \le 26$. -/
theorem figure1_A0_aacf_values :
    qaryCodeSetACCF (by decide : 0 < 3) (example1CodeSet 0) (example1CodeSet 0) 0 = 81 ∧
    qaryCodeSetACCF (by decide : 0 < 3) (example1CodeSet 0) (example1CodeSet 0) 9 = 54 ∧
    qaryCodeSetACCF (by decide : 0 < 3) (example1CodeSet 0) (example1CodeSet 0) 18 = 27 ∧
    ∀ τ : ℤ, 0 ≤ τ → τ ≤ 26 → τ ≠ 0 → τ ≠ 9 → τ ≠ 18 →
      qaryCodeSetACCF (by decide : 0 < 3) (example1CodeSet 0) (example1CodeSet 0) τ = 0 := by
  have hcyc := rootOfUnity_three_cyclotomic
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := qaryCodeSetACCF_natCast_eq_hist (example1CodeSet 0) (example1CodeSet 0)
      (τ := 0) (by decide)
    have hc := figure1_hist_check ⟨0, by decide⟩
    dsimp only at h hc
    rw [hc] at h
    simpa using h
  · have h := qaryCodeSetACCF_natCast_eq_hist (example1CodeSet 0) (example1CodeSet 0)
      (τ := 9) (by decide)
    have hc := figure1_hist_check ⟨9, by decide⟩
    dsimp only at h hc
    rw [hc] at h
    simpa using h
  · have h := qaryCodeSetACCF_natCast_eq_hist (example1CodeSet 0) (example1CodeSet 0)
      (τ := 18) (by decide)
    have hc := figure1_hist_check ⟨18, by decide⟩
    dsimp only at h hc
    rw [hc] at h
    simpa using h
  · intro τ h0 h26 hne0 hne9 hne18
    have hτ_eq : τ = (τ.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
    have hlt : τ.toNat < 27 := by omega
    have h := qaryCodeSetACCF_natCast_eq_hist (example1CodeSet 0) (example1CodeSet 0)
      (τ := τ.toNat) (by omega)
    have hc := figure1_hist_check ⟨τ.toNat, hlt⟩
    dsimp only at h hc
    have hn0 : τ.toNat ≠ 0 := by omega
    have hn9 : τ.toNat ≠ 9 := by omega
    have hn18 : τ.toNat ≠ 18 := by omega
    rw [ite_eq_right hn0, ite_eq_right hn9, ite_eq_right hn18] at hc
    rw [hτ_eq, h, hc.1, hc.2]
    linear_combination
      ((codeSetPhaseHist3 (example1CodeSet 0) (example1CodeSet 0) τ.toNat).2.2 : ℂ) * hcyc

/-- **Figure 2 (`\label{fig5.2}`, `accs.eps`)**: Exact aperiodic cross-correlation magnitudes
between codes $A^2$ and $A^8$ from Example 1 across all shifts $0 \le \tau \le 26$:
$|\mathcal{C}(A^2, A^8)(9)| = |\mathcal{C}(A^2, A^8)(18)| = 27$, and
$\mathcal{C}(A^2, A^8)(\tau) = 0$ for all other $0 \le \tau \le 26$. -/
theorem figure2_A2_A8_accf_values :
    ‖qaryCodeSetACCF (by decide : 0 < 3) (example1CodeSet 2) (example1CodeSet 8) 9‖ = 27 ∧
    ‖qaryCodeSetACCF (by decide : 0 < 3) (example1CodeSet 2) (example1CodeSet 8) 18‖ = 27 ∧
    ∀ τ : ℤ, 0 ≤ τ → τ ≤ 26 → τ ≠ 9 → τ ≠ 18 →
      qaryCodeSetACCF (by decide : 0 < 3) (example1CodeSet 2) (example1CodeSet 8) τ = 0 := by
  have hcyc := rootOfUnity_three_cyclotomic
  let ω := InformationTheory.rootOfUnity 3 (by decide) 1
  have hω_norm : ‖ω‖ = 1 := InformationTheory.norm_rootOfUnity (by decide) 1
  have hnorm_pair :
      ∀ h : ℕ × ℕ × ℕ,
        h = (27, 27, 0) ∨ h = (27, 0, 27) ∨ h = (0, 27, 27) →
        ‖(h.1 : ℂ) + (h.2.1 : ℂ) * ω + (h.2.2 : ℂ) * ω ^ 2‖ = 27 := by
    intro h hor
    rcases hor with rfl | rfl | rfl
    · have heq : ((27 : ℕ) : ℂ) + ((27 : ℕ) : ℂ) * ω + ((0 : ℕ) : ℂ) * ω ^ 2 =
          (-27 : ℂ) * ω ^ 2 := by
        linear_combination (27 : ℂ) * hcyc
      rw [heq, norm_mul, norm_pow, hω_norm]
      norm_num
    · have heq : ((27 : ℕ) : ℂ) + ((0 : ℕ) : ℂ) * ω + ((27 : ℕ) : ℂ) * ω ^ 2 =
          (-27 : ℂ) * ω := by
        linear_combination (27 : ℂ) * hcyc
      rw [heq, norm_mul, hω_norm]
      norm_num
    · have heq : ((0 : ℕ) : ℂ) + ((27 : ℕ) : ℂ) * ω + ((27 : ℕ) : ℂ) * ω ^ 2 =
          (-27 : ℂ) := by
        linear_combination (27 : ℂ) * hcyc
      rw [heq]
      norm_num
  have hnorm_single :
      ∀ h : ℕ × ℕ × ℕ,
        h = (27, 0, 0) ∨ h = (0, 27, 0) ∨ h = (0, 0, 27) →
        ‖(h.1 : ℂ) + (h.2.1 : ℂ) * ω + (h.2.2 : ℂ) * ω ^ 2‖ = 27 := by
    intro h hor
    rcases hor with rfl | rfl | rfl
    · simp
    · simp [hω_norm]
    · simp [norm_pow, hω_norm]
  refine ⟨?_, ?_, ?_⟩
  · have h := qaryCodeSetACCF_natCast_eq_hist (example1CodeSet 2) (example1CodeSet 8)
      (τ := 9) (by decide)
    have hc := figure2_hist_check ⟨9, by decide⟩
    dsimp only at h hc
    rw [ite_eq_left rfl] at hc
    rw [show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, h]
    exact hnorm_pair _ hc
  · have h := qaryCodeSetACCF_natCast_eq_hist (example1CodeSet 2) (example1CodeSet 8)
      (τ := 18) (by decide)
    have hc := figure2_hist_check ⟨18, by decide⟩
    dsimp only at h hc
    rw [ite_eq_right (by decide), ite_eq_left rfl] at hc
    rw [show (18 : ℤ) = ((18 : ℕ) : ℤ) from rfl, h]
    exact hnorm_single _ hc
  · intro τ h0 h26 hne9 hne18
    have hτ_eq : τ = (τ.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
    have hlt : τ.toNat < 27 := by omega
    have h := qaryCodeSetACCF_natCast_eq_hist (example1CodeSet 2) (example1CodeSet 8)
      (τ := τ.toNat) (by omega)
    have hc := figure2_hist_check ⟨τ.toNat, hlt⟩
    dsimp only at h hc
    have hn9 : τ.toNat ≠ 9 := by omega
    have hn18 : τ.toNat ≠ 18 := by omega
    rw [ite_eq_right hn9, ite_eq_right hn18] at hc
    rw [hτ_eq, h, hc.1, hc.2]
    linear_combination
      ((codeSetPhaseHist3 (example1CodeSet 2) (example1CodeSet 8) τ.toNat).2.2 : ℂ) * hcyc

end Example1AndFigures

end Papers.arxiv_2305_01442
