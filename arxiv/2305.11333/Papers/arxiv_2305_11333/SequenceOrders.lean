module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Mazurkiewicz and
   Szymon Żeberski, "Sequences with increasing subsequence", arXiv:2305.11333
   (v1), https://arxiv.org/abs/2305.11333v1. Original paper copyright (c) 2023
   Łukasz Mazurkiewicz and Szymon Żeberski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2305_11333/README.md. -/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Lex
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.List
public import Papers.arxiv_2305_11333.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.OrderIsoNat

/-!
# $\boldsymbol{\Sigma}^1_1$-Completeness of Sequence Orders, Lusin's Set, Words, and $\mathbb{Q}$

This module formalizes the concrete $\boldsymbol{\Sigma}^1_1$-completeness constructions of
Łukasz Mazurkiewicz and Szymon Żeberski, *Sequences with increasing subsequence*
(`arXiv:2305.11333v1`):

1. **Prefix-monotone enumeration and tree reduction (`hard.tex:L39-53`)**:
   an explicit bijection `natEquivListNat : ℕ ≃ List ℕ` satisfying
   `natEquivListNat n <+: natEquivListNat m → n ≤ m`, the continuous reduction
   `treeToListSeq : Descriptive.tree ℕ → (ℕ → List ℕ)`, and Theorem 3.4 proving
   $\boldsymbol{\Sigma}^1_1$-completeness of $L_{(\omega^{<\omega}, \subseteq)}$.
2. **Lusin's divisibility set (`introduction.tex:L45-50`)**:
   Theorem 1.2 proving $\boldsymbol{\Sigma}^1_1$-completeness of $L_{(\mathbb{N}, \mid)}$ on
   `ℕ → ℕ+` via a squarefree prime-prefix embedding $(\omega^{<\omega}, \subseteq) \hookrightarrow
   (\mathbb{N}, \mid)$ and Theorem 3.1.
3. **Binary finite sequences (`hard.tex:L54-63`)**:
   doubled-bit plus `01`-delimiter prefix encoding `encodeListNatToBool : List ℕ → List Bool` and
   Theorem 3.5 proving $\boldsymbol{\Sigma}^1_1$-completeness of $L_{(2^{<\omega}, \subseteq)}$.
4. **Reverse-lexicographic order $\le_{\mathrm{RL}}$ (`hard.tex:L65-84`)**:
   the linear order `rlLe` on $\omega^{<\omega}$, bounded-coordinate pigeonhole branch extraction,
   and Theorem 3.6 proving $\boldsymbol{\Sigma}^1_1$-completeness of
   $L_{(\omega^{<\omega}, \le_{\mathrm{RL}})}$.
5. **Rational numbers (`hard.tex:L87-94`)**:
   the dyadic run-length order embedding `rlToRat : List ℕ → ℚ` mapping
   $a_0 \dots a_n \mapsto (0.0^{a_0}1 \dots 0^{a_n}1)_2$ and Theorem 3.7 proving
   $\boldsymbol{\Sigma}^1_1$-completeness of $L_{(\mathbb{Q}, \le)}$.

## Main declarations

- `Papers.arxiv_2305_11333.natEquivListNat`,
  `Papers.arxiv_2305_11333.natEquivListNat_le_of_prefix`,
  `Papers.arxiv_2305_11333.treeToListSeq`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_listNat_prefix`: Theorem 3.4.
- `Papers.arxiv_2305_11333.lusinDivSet`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_lusinDivSet`: Theorem 1.2 [Lusin].
- `Papers.arxiv_2305_11333.encodeListNatToBool`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_listBool_prefix`: Theorem 3.5.
- `Papers.arxiv_2305_11333.rlLe`, `Papers.arxiv_2305_11333.rlLt`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_rlLe`: Theorem 3.6.
- `Papers.arxiv_2305_11333.rlToRat`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_rat_le`: Theorem 3.7.

## Source correspondence

- `introduction.tex` (`arXiv:2305.11333v1`):
  Theorem 1.2 [Lusin].
- `hard.tex` (`arXiv:2305.11333v1`):
  Theorem 3.4, Theorem 3.5, $\le_{\mathrm{RL}}$, Theorem 3.6, and Theorem 3.7.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_11333

open Descriptive Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Descriptive.Tree

/-! ### 1. Prefix-Monotone Enumeration of $\omega^{<\omega}$ and Theorem 3.4 -/

section ListNatPrefix

/-- Dyadic bijection code `List ℕ → ℕ` sending `[] ↦ 0` and `a :: u ↦ 2 ^ a * (2 * listCode u + 1)`,
strictly monotone with respect to proper list prefixes. -/
def listCode : List ℕ → ℕ
  | [] => 0
  | a :: u => 2 ^ a * (2 * listCode u + 1)

@[simp]
lemma listCode_nil : listCode [] = 0 := rfl

@[simp]
lemma listCode_cons (a : ℕ) (u : List ℕ) :
    listCode (a :: u) = 2 ^ a * (2 * listCode u + 1) := rfl

lemma listCode_cons_pos (a : ℕ) (u : List ℕ) : 0 < listCode (a :: u) :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

/-- Head-increment helper used by `listDecode`. -/
def incHeadNat : List ℕ → List ℕ
  | [] => []
  | a :: u => (a + 1) :: u

/-- Inverse decoding `ℕ → List ℕ` for `listCode`. -/
def listDecode : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      0 :: listDecode ((n + 1) / 2)
    else
      incHeadNat (listDecode ((n + 1) / 2))
termination_by n => n

private lemma listDecode_ne_nil_of_pos : ∀ {n : ℕ}, 0 < n → listDecode n ≠ [] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases n with _ | m
    · omega
    · rw [listDecode]
      split_ifs with hodd
      · simp
      · have hq_pos : 0 < (m + 1) / 2 := by omega
        have hq_lt : (m + 1) / 2 < m + 1 := by omega
        have hne := ih ((m + 1) / 2) hq_lt hq_pos
        rcases hdec : listDecode ((m + 1) / 2) with _ | ⟨a, u⟩
        · exact absurd hdec hne
        · simp [incHeadNat]

lemma listCode_listDecode : ∀ n : ℕ, listCode (listDecode n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · simp [listDecode]
    · rw [listDecode]
      split_ifs with hodd
      · have hlt : (m + 1) / 2 < m + 1 := by omega
        simp only [listCode_cons, pow_zero, one_mul, ih ((m + 1) / 2) hlt]
        omega
      · have hq_pos : 0 < (m + 1) / 2 := by omega
        have hq_lt : (m + 1) / 2 < m + 1 := by omega
        have hne := listDecode_ne_nil_of_pos hq_pos
        rcases hdec : listDecode ((m + 1) / 2) with _ | ⟨a, u⟩
        · exact absurd hdec hne
        · have hcode := ih ((m + 1) / 2) hq_lt
          rw [hdec, listCode_cons] at hcode
          simp only [incHeadNat, listCode_cons, pow_succ', mul_assoc, hcode]
          omega

lemma listDecode_listCode : ∀ u : List ℕ, listDecode (listCode u) = u
  | [] => by simp [listDecode]
  | 0 :: u => by
    have hval : listCode (0 :: u) = 2 * listCode u + 1 := by simp
    rw [hval, listDecode]
    have hodd : (2 * listCode u + 1) % 2 = 1 := by omega
    have hdiv : (2 * listCode u + 1) / 2 = listCode u := by omega
    simp [hodd, hdiv, listDecode_listCode u]
  | (a + 1) :: u => by
    have ih := listDecode_listCode (a :: u)
    set q := listCode (a :: u)
    have hq_pos : 0 < q := listCode_cons_pos a u
    have hval : listCode ((a + 1) :: u) = 2 * q := by
      simp [q, pow_succ', mul_assoc]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * q = m + 1 := ⟨2 * q - 1, by omega⟩
    rw [hval, hm, listDecode]
    have heven : ¬ (m + 1) % 2 = 1 := by omega
    have hdiv : (m + 1) / 2 = q := by omega
    simp [heven, hdiv, ih, incHeadNat]

/-- Prefix-monotone enumeration `ℕ ≃ List ℕ` of $\omega^{<\omega}$ (`hard.tex:L45-46`). -/
def natEquivListNat : ℕ ≃ List ℕ where
  toFun := listDecode
  invFun := listCode
  left_inv := listCode_listDecode
  right_inv := listDecode_listCode

lemma natEquivListNat_apply (n : ℕ) : natEquivListNat n = listDecode n := rfl

lemma natEquivListNat_symm_apply (u : List ℕ) : natEquivListNat.symm u = listCode u := rfl

lemma listCode_le_of_prefix {u v : List ℕ} (h : u <+: v) : listCode u ≤ listCode v := by
  induction u generalizing v with
  | nil => exact Nat.zero_le _
  | cons a u ih =>
    rcases v with _ | ⟨b, v⟩
    · simp at h
    · obtain ⟨rfl, huv⟩ := List.cons_prefix_cons.mp h
      have hle := ih huv
      exact Nat.mul_le_mul_left (2 ^ a) (by omega)

/-- Key enumeration property (`hard.tex:L46`): `natEquivListNat n <+: natEquivListNat m → n ≤ m`. -/
theorem natEquivListNat_le_of_prefix {n m : ℕ}
    (h : natEquivListNat n <+: natEquivListNat m) : n ≤ m := by
  simpa [natEquivListNat_apply, listCode_listDecode] using listCode_le_of_prefix h

/-- Strict index growth on proper prefixes under `natEquivListNat`. -/
lemma natEquivListNat_lt_of_prefix_of_ne {n m : ℕ}
    (h : natEquivListNat n <+: natEquivListNat m) (hne : natEquivListNat n ≠ natEquivListNat m) :
    n < m :=
  lt_of_le_of_ne (natEquivListNat_le_of_prefix h) fun heq ↦ hne (heq ▸ rfl)

/-- Fallback word $1^n 0 \in \omega^{<\omega}$ (`hard.tex:L50, L77`). -/
def onePowZero (n : ℕ) : List ℕ :=
  List.replicate n 1 ++ [0]

@[simp]
lemma length_onePowZero (n : ℕ) : (onePowZero n).length = n + 1 := by
  simp [onePowZero]

private lemma onePowZero_getElem_self (n : ℕ) :
    (onePowZero n)[n]'(by simp) = 0 := by
  change (List.replicate n 1 ++ [0])[n]'(by simp) = 0
  simp

private lemma onePowZero_getElem_of_lt {i m : ℕ} (hi : i < m) :
    (onePowZero m)[i]'(by simp; omega) = 1 := by
  change (List.replicate m 1 ++ [0])[i]'(by simp; omega) = 1
  rw [List.getElem_append_left (by simp [hi])]
  simp

private lemma not_onePowZero_prefix_of_lt {n m : ℕ} (hnm : n < m) :
    ¬ (onePowZero n <+: onePowZero m) := by
  rintro ⟨t, ht⟩
  have hget : (onePowZero n ++ t)[n]'(by simp; omega) = (onePowZero m)[n]'(by simp; omega) := by
    simp [ht]
  rw [List.getElem_append_left (by simp), onePowZero_getElem_self,
    onePowZero_getElem_of_lt hnm] at hget
  omega

/-- Continuous reduction $f : \mathrm{Tr}_\omega \to (\omega^{<\omega})^\omega$ (`hard.tex:L48-51`
and `hard.tex:L75-78`) mapping $T$ at coordinate $n$ to $\sigma_n$ when $\sigma_n \in T$ and
$1^n 0$ otherwise. -/
noncomputable def treeToListSeq (T : Descriptive.tree ℕ) (n : ℕ) : List ℕ := by
  classical exact if natEquivListNat n ∈ T then natEquivListNat n else onePowZero n

lemma treeToListSeq_of_mem {T : Descriptive.tree ℕ} {n : ℕ} (h : natEquivListNat n ∈ T) :
    treeToListSeq T n = natEquivListNat n := by
  classical simp [treeToListSeq, h]

lemma treeToListSeq_of_notMem {T : Descriptive.tree ℕ} {n : ℕ} (h : natEquivListNat n ∉ T) :
    treeToListSeq T n = onePowZero n := by
  classical simp [treeToListSeq, h]

/-- Continuity of `treeToListSeq : Descriptive.tree ℕ → (ℕ → List ℕ)` (`hard.tex:L44, L74`). -/
theorem continuous_treeToListSeq : Continuous treeToListSeq := by
  refine continuous_pi fun n ↦ ?_
  rw [continuous_def]
  intro U _
  classical
  have hpre : (fun T : Descriptive.tree ℕ ↦ treeToListSeq T n) ⁻¹' U =
      (if natEquivListNat n ∈ U then Descriptive.Tree.cylinder (natEquivListNat n) else ∅) ∪
        (if onePowZero n ∈ U then (Descriptive.Tree.cylinder (natEquivListNat n))ᶜ else ∅) := by
    ext T
    by_cases hT : natEquivListNat n ∈ T <;>
      by_cases h1 : natEquivListNat n ∈ U <;>
      by_cases h2 : onePowZero n ∈ U <;>
      simp [hT, h1, h2, treeToListSeq_of_mem, treeToListSeq_of_notMem]
  rw [hpre]
  refine IsOpen.union ?_ ?_
  · split_ifs
    · exact Descriptive.Tree.isOpen_cylinder _
    · exact isOpen_empty
  · split_ifs
    · exact (Descriptive.Tree.isClosed_cylinder _).isOpen_compl
    · exact isOpen_empty

/-- Preimage identity `treeToListSeq ⁻¹' L_{(ω^{<ω}, ⊆)} = IF_ω` (`hard.tex:L44-52`). -/
theorem preimage_treeToListSeq_prefix :
    treeToListSeq ⁻¹' incSubseqSet ((· <+: ·) : List ℕ → List ℕ → Prop) =
      Descriptive.Tree.illFoundedSet ℕ := by
  ext T
  rw [mem_preimage, mem_incSubseqSet_iff, mem_illFoundedSet_iff_body_nonempty]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, hpref⟩
    have htrans : ∀ ⦃i j : ℕ⦄, i ≤ j → treeToListSeq T (k i) <+: treeToListSeq T (k j) := by
      intro i j hij
      induction hij with
      | refl => exact List.prefix_refl _
      | step _ ih => exact ih.trans (hpref _)
    have hex_tail : ∃ i₀ : ℕ, ∀ j ≥ i₀, natEquivListNat (k j) ∈ T := by
      by_cases hall : ∀ j : ℕ, natEquivListNat (k j) ∈ T
      · exact ⟨0, fun j _ ↦ hall j⟩
      · push Not at hall
        rcases hall with ⟨i₁, hi₁⟩
        refine ⟨i₁ + 1, fun j hj ↦ ?_⟩
        by_contra hj_not
        have hlt : k i₁ < k j := hk (by omega)
        have hp : onePowZero (k i₁) <+: onePowZero (k j) := by
          rw [← treeToListSeq_of_notMem hi₁, ← treeToListSeq_of_notMem hj_not]
          exact htrans (by omega)
        exact not_onePowZero_prefix_of_lt hlt hp
    rcases hex_tail with ⟨i₀, hi₀⟩
    let u : ℕ → List ℕ := fun m ↦ natEquivListNat (k (i₀ + m))
    have hu_mem : ∀ m : ℕ, u m ∈ T := fun m ↦ hi₀ (i₀ + m) (by omega)
    have hu_pref : ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → u m₁ <+: u m₂ := by
      intro m₁ m₂ hm
      have h1 : u m₁ = treeToListSeq T (k (i₀ + m₁)) :=
        (treeToListSeq_of_mem (hu_mem m₁)).symm
      have h2 : u m₂ = treeToListSeq T (k (i₀ + m₂)) :=
        (treeToListSeq_of_mem (hu_mem m₂)).symm
      rw [h1, h2]
      exact htrans (by omega)
    have hu_len : ∀ m : ℕ, m ≤ (u m).length := by
      intro m
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hp : u m <+: u (m + 1) := hu_pref (Nat.le_succ m)
        have hne : u m ≠ u (m + 1) := by
          intro heq
          have hk_eq : k (i₀ + m) = k (i₀ + (m + 1)) := natEquivListNat.injective heq
          have hk_lt : k (i₀ + m) < k (i₀ + (m + 1)) := hk (by omega)
          omega
        have hlen_le : (u m).length ≤ (u (m + 1)).length := hp.length_le
        have hlen_lt : (u m).length < (u (m + 1)).length := by
          refine lt_of_le_of_ne hlen_le fun hlen_eq ↦ hne ?_
          rcases hp with ⟨r, hr⟩
          have hr_len : r.length = 0 := by
            have := congrArg List.length hr
            simp at this
            omega
          rw [← hr, List.eq_nil_of_length_eq_zero hr_len, List.append_nil]
        omega
    let b : ℕ → ℕ := fun d ↦ (u (d + 1))[d]'(by have := hu_len (d + 1); omega)
    refine ⟨b, fun n ↦ ?_⟩
    have hseq : Descriptive.seqPrefix b n = (u (n + 1)).take n := by
      apply List.ext_getElem
      · have := hu_len (n + 1)
        simp [Descriptive.length_seqPrefix]
        omega
      · intro d hd₁ hd₂
        simp only [Descriptive.length_seqPrefix] at hd₁
        rw [Descriptive.getElem_seqPrefix, List.getElem_take]
        have hp : u (d + 1) <+: u (n + 1) := hu_pref (by omega)
        exact hp.getElem (by have := hu_len (d + 1); omega)
    rw [hseq]
    exact Descriptive.Tree.mem_of_prefix (List.take_prefix n (u (n + 1))) (hu_mem (n + 1))
  · rintro ⟨b, hb⟩
    let k : ℕ → ℕ := fun i ↦ natEquivListNat.symm (Descriptive.seqPrefix b i)
    have hk_strict : StrictMono k := by
      refine strictMono_nat_of_lt_succ fun i ↦ ?_
      have hp : Descriptive.seqPrefix b i <+: Descriptive.seqPrefix b (i + 1) :=
        Descriptive.seqPrefix_prefix_of_le b (Nat.le_succ i)
      have hne : Descriptive.seqPrefix b i ≠ Descriptive.seqPrefix b (i + 1) := by
        intro heq
        have := congrArg List.length heq
        simp [Descriptive.length_seqPrefix] at this
      have hp' : natEquivListNat (k i) <+: natEquivListNat (k (i + 1)) := by
        simpa [k] using hp
      have hne' : natEquivListNat (k i) ≠ natEquivListNat (k (i + 1)) := by
        simpa [k] using hne
      exact natEquivListNat_lt_of_prefix_of_ne hp' hne'
    refine ⟨k, hk_strict, fun i ↦ ?_⟩
    have hmem_i : natEquivListNat (k i) ∈ T := by simpa [k] using hb i
    have hmem_i1 : natEquivListNat (k (i + 1)) ∈ T := by simpa [k] using hb (i + 1)
    rw [treeToListSeq_of_mem hmem_i, treeToListSeq_of_mem hmem_i1]
    simpa [k] using Descriptive.seqPrefix_prefix_of_le b (Nat.le_succ i)

/-- Theorem 3.4 (`\label{ciagi_nad_omega}`, `hard.tex:L39-53`): the set
$L_{(\omega^{<\omega}, \subseteq)}$ is $\boldsymbol{\Sigma}^1_1$-complete in
$(\omega^{<\omega})^\omega$. -/
theorem isAnalyticComplete_incSubseqSet_listNat_prefix :
    IsAnalyticComplete (incSubseqSet ((· <+: ·) : List ℕ → List ℕ → Prop)) :=
  isAnalyticComplete_of_borelReducible
    (analyticSet_incSubseqSet_of_countable _)
    (Set.BorelReducible.of_continuous continuous_treeToListSeq preimage_treeToListSeq_prefix)
    isAnalyticComplete_illFoundedTrees

end ListNatPrefix

/-! ### 2. Theorem 1.2 [Lusin]: Divisibility on $\mathbb{N}_+$ -/

section LusinDivisibility

/-- Lusin's classical divisibility set $L = L_{(\mathbb{N}_+, \mid)} \subseteq \mathbb{N}_+^\omega$
(`introduction.tex:L48`). -/
def lusinDivSet : Set (ℕ → ℕ+) :=
  incSubseqSet ((· ∣ ·) : ℕ+ → ℕ+ → Prop)

lemma lusinDivSet_def : lusinDivSet = incSubseqSet ((· ∣ ·) : ℕ+ → ℕ+ → Prop) := rfl

private noncomputable def primeEnum : ℕ ≃o {p : ℕ // p ∈ {q : ℕ | Nat.Prime q}} :=
  @Nat.Subtype.orderIsoOfNat {q : ℕ | Nat.Prime q}
    (Set.Infinite.to_subtype Nat.infinite_setOfPred_prime)

private noncomputable def primeOfList (u : List ℕ) : ℕ :=
  (primeEnum (natEquivListNat.symm u)).1

private lemma prime_primeOfList (u : List ℕ) : Nat.Prime (primeOfList u) :=
  (primeEnum (natEquivListNat.symm u)).2

private lemma primeOfList_injective : Injective primeOfList :=
  (Subtype.val_injective.comp primeEnum.injective).comp natEquivListNat.symm.injective

private lemma exists_mem_dvd_of_prime_dvd_finset_prod {α : Type*} {p : ℕ}
    (hp : Nat.Prime p) {s : Finset α} {f : α → ℕ} (hdvd : p ∣ ∏ a ∈ s, f a) :
    ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one
  | insert b s hbs ih =>
    rw [Finset.prod_insert hbs] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpb | hps
    · exact ⟨b, Finset.mem_insert_self b s, hpb⟩
    · obtain ⟨a, has, hpa⟩ := ih hps
      exact ⟨a, Finset.mem_insert_of_mem has, hpa⟩

private def prefixFinset (u : List ℕ) : Finset (List ℕ) :=
  (Finset.range (u.length + 1)).image (fun i ↦ u.take i)

private lemma mem_prefixFinset_iff {v u : List ℕ} :
    v ∈ prefixFinset u ↔ v <+: u := by
  simp only [prefixFinset, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, rfl⟩
    exact List.take_prefix i u
  · intro hv
    refine ⟨v.length, Nat.lt_succ_of_le hv.length_le, ?_⟩
    rcases hv with ⟨r, rfl⟩
    simp

private noncomputable def listToPNat (u : List ℕ) : ℕ+ :=
  ⟨∏ v ∈ prefixFinset u, primeOfList v,
    Finset.prod_pos fun v _ ↦ (prime_primeOfList v).pos⟩

private lemma prefix_iff_listToPNat_dvd {u w : List ℕ} :
    u <+: w ↔ listToPNat u ∣ listToPNat w := by
  classical
  rw [PNat.dvd_iff]
  change u <+: w ↔ (∏ v ∈ prefixFinset u, primeOfList v) ∣ (∏ v ∈ prefixFinset w, primeOfList v)
  refine ⟨fun huw ↦ ?_, fun hdvd ↦ ?_⟩
  · refine Finset.prod_dvd_prod_of_subset _ _ _ fun v hv ↦ ?_
    rw [mem_prefixFinset_iff] at hv ⊢
    exact hv.trans huw
  · have hu_mem : u ∈ prefixFinset u := mem_prefixFinset_iff.mpr (List.prefix_refl u)
    have hp_dvd : primeOfList u ∣ ∏ v ∈ prefixFinset w, primeOfList v :=
      dvd_trans (Finset.dvd_prod_of_mem primeOfList hu_mem) hdvd
    obtain ⟨v, hv_mem, huv_dvd⟩ :=
      exists_mem_dvd_of_prime_dvd_finset_prod (prime_primeOfList u) hp_dvd
    have hp_eq : primeOfList u = primeOfList v :=
      (((prime_primeOfList v).dvd_iff_eq (prime_primeOfList u).ne_one).mp huv_dvd).symm
    obtain rfl : u = v := primeOfList_injective hp_eq
    exact mem_prefixFinset_iff.mp hv_mem

/-- Theorem 1.2 [Lusin] (`\label{lusin}`, `introduction.tex:L45-50`): Lusin's set
$L = \{y \in \mathbb{N}^\omega : \exists k_0 < k_1 < \dots, \forall i, y(k_i) \mid y(k_{i+1})\}$
is a $\boldsymbol{\Sigma}^1_1$-complete subset of $\mathbb{N}^\omega$ (`ℕ → ℕ+`). -/
theorem isAnalyticComplete_lusinDivSet : IsAnalyticComplete lusinDivSet :=
  isAnalyticComplete_incSubseqSet_of_rel_iff listToPNat
    (fun _ _ ↦ prefix_iff_listToPNat_dvd)
    isAnalyticComplete_incSubseqSet_listNat_prefix

end LusinDivisibility

/-! ### 3. Theorem 3.5: Binary Words $L_{(2^{<\omega}, \subseteq)}$ -/

section ListBoolPrefix

/-- Little-endian binary bits of `n : ℕ` (empty for `0`). -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

lemma natToBits_injective : Injective natToBits := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    rcases a with _ | a'
    · rcases b with _ | b'
      · rfl
      · simp [natToBits] at hab
    · rcases b with _ | b'
      · simp [natToBits] at hab
      · rw [natToBits, natToBits, List.cons.injEq] at hab
        rcases hab with ⟨hmod, hdiv⟩
        have hq := ih ((a' + 1) / 2) (by omega) hdiv
        have hrem : (a' + 1) % 2 = (b' + 1) % 2 := by
          by_cases ha : (a' + 1) % 2 = 1 <;> by_cases hb : (b' + 1) % 2 = 1
          · omega
          · simp [ha, hb] at hmod
          · simp [ha, hb] at hmod
          · omega
        omega

/-- Bit-doubling helper $a_0 a_1 \dots a_m \mapsto a_0 a_0 a_1 a_1 \dots a_m a_m$
(`hard.tex:L59`). -/
def doubleBoolList : List Bool → List Bool
  | [] => []
  | c :: L => c :: c :: doubleBoolList L

private lemma doubleBoolList_delim_prefix_iff {L₁ L₂ r₁ r₂ : List Bool} :
    (doubleBoolList L₁ ++ [false, true] ++ r₁) <+:
      (doubleBoolList L₂ ++ [false, true] ++ r₂) ↔ L₁ = L₂ ∧ r₁ <+: r₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    rcases L₂ with _ | ⟨c₂, L₂⟩
    · simp [doubleBoolList]
    · simp only [doubleBoolList, List.nil_append, List.cons_append, List.cons_prefix_cons]
      exact ⟨fun ⟨hf, ht, _⟩ ↦ (nomatch hf.trans ht.symm), fun ⟨heq, _⟩ ↦ (nomatch heq)⟩
  | cons c₁ L₁ ih =>
    rcases L₂ with _ | ⟨c₂, L₂⟩
    · simp only [doubleBoolList, List.nil_append, List.cons_append, List.cons_prefix_cons]
      exact ⟨fun ⟨hf, ht, _⟩ ↦ (nomatch hf.symm.trans ht), fun ⟨heq, _⟩ ↦ (nomatch heq)⟩
    · simp only [doubleBoolList, List.cons_append, List.cons_prefix_cons, List.cons.injEq]
      refine ⟨fun ⟨hc, _, hrest⟩ ↦ ?_, fun ⟨⟨hc, hL⟩, hr⟩ ↦ ?_⟩
      · subst hc
        obtain ⟨hL, hr⟩ := ih.mp hrest
        exact ⟨⟨rfl, hL⟩, hr⟩
      · subst hc; subst hL
        exact ⟨rfl, rfl, ih.mpr ⟨rfl, hr⟩⟩

/-- Prefix-preserving encoding $\varphi : \omega^{<\omega} \to 2^{<\omega}$ (`hard.tex:L58-61`),
mapping $[b_0, \dots, b_{k-1}]$ to $f(b_0) \string^ 01 \string^ \dots \string^ f(b_{k-1}) \string^
01$ where $f(n)$ doubles the binary bits of $n$. -/
def encodeListNatToBool : List ℕ → List Bool
  | [] => []
  | b :: u => doubleBoolList (natToBits b) ++ [false, true] ++ encodeListNatToBool u

@[simp]
lemma encodeListNatToBool_nil : encodeListNatToBool [] = [] := rfl

@[simp]
lemma encodeListNatToBool_cons (b : ℕ) (u : List ℕ) :
    encodeListNatToBool (b :: u) =
      doubleBoolList (natToBits b) ++ [false, true] ++ encodeListNatToBool u := rfl

/-- Exact prefix preservation and reflection of `encodeListNatToBool` (`hard.tex:L62`). -/
theorem encodeListNatToBool_prefix_iff {u v : List ℕ} :
    u <+: v ↔ encodeListNatToBool u <+: encodeListNatToBool v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    rcases v with _ | ⟨b, v⟩
    · refine ⟨fun ⟨t, ht⟩ ↦ by simp at ht, fun ⟨t, ht⟩ ↦ ?_⟩
      have hlen := congrArg List.length ht
      simp [encodeListNatToBool_cons] at hlen
    · rw [List.cons_prefix_cons, encodeListNatToBool_cons, encodeListNatToBool_cons,
        doubleBoolList_delim_prefix_iff, natToBits_injective.eq_iff, ih]

/-- Theorem 3.5 (`hard.tex:L54-63`): the set $L_{(2^{<\omega}, \subseteq)}$ is
$\boldsymbol{\Sigma}^1_1$-complete in $(2^{<\omega})^\omega$. -/
theorem isAnalyticComplete_incSubseqSet_listBool_prefix :
    IsAnalyticComplete (incSubseqSet ((· <+: ·) : List Bool → List Bool → Prop)) :=
  isAnalyticComplete_incSubseqSet_of_rel_iff encodeListNatToBool
    (fun _ _ ↦ encodeListNatToBool_prefix_iff)
    isAnalyticComplete_incSubseqSet_listNat_prefix

end ListBoolPrefix

/-! ### 4. Reverse-Lexicographic Order $\le_{\mathrm{RL}}$ and Theorem 3.6 -/

section ReverseLexOrder

/-- Reverse-coordinate lexicographical order $\le_{\mathrm{RL}}$ on $\omega^{<\omega}$
(`hard.tex:L66`):
`x ≤_{RL} y ↔ (∃ n, x = y.take n) ∨ (∃ n < |x|, n < |y| ∧ x.take n = y.take n ∧ x[n] > y[n])`. -/
def rlLe (x y : List ℕ) : Prop :=
  (∃ n : ℕ, x = y.take n) ∨
    ∃ (n : ℕ) (hx : n < x.length) (hy : n < y.length),
      x.take n = y.take n ∧ y[n] < x[n]

/-- Strict reverse-lexicographical order $<_{\mathrm{RL}}$ on $\omega^{<\omega}$. -/
def rlLt (x y : List ℕ) : Prop :=
  rlLe x y ∧ ¬ rlLe y x

lemma exists_eq_take_iff_prefix {x y : List ℕ} :
    (∃ n : ℕ, x = y.take n) ↔ x <+: y := by
  refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ List.take_prefix n y, fun h ↦ ?_⟩
  rcases h with ⟨r, rfl⟩
  exact ⟨x.length, by simp⟩

lemma rlLe_iff_prefix_or {x y : List ℕ} :
    rlLe x y ↔
      x <+: y ∨ ∃ (n : ℕ) (hx : n < x.length) (hy : n < y.length),
        x.take n = y.take n ∧ y[n] < x[n] := by
  rw [rlLe, exists_eq_take_iff_prefix]

lemma rlLe_of_prefix {x y : List ℕ} (h : x <+: y) : rlLe x y :=
  rlLe_iff_prefix_or.mpr (Or.inl h)

private def toDualList (x : List ℕ) : List ℕᵒᵈ :=
  x.map OrderDual.toDual

private lemma toDualList_injective : Injective toDualList :=
  List.map_injective_iff.mpr OrderDual.toDual.injective

private lemma nil_le_list {α : Type*} [LinearOrder α] (l : List α) : ([] : List α) ≤ l := by
  rw [le_iff_lt_or_eq]
  rcases l with _ | ⟨a, l⟩
  · exact Or.inr rfl
  · exact Or.inl List.Lex.nil

private lemma not_cons_le_nil {α : Type*} [LinearOrder α] (a : α) (l : List α) :
    ¬ ((a :: l : List α) ≤ []) := by
  intro h
  exact not_lt_of_ge h List.Lex.nil

private lemma cons_lt_cons_iff_list {α : Type*} [LinearOrder α] (a : α) {x y : List α} :
    (a :: x : List α) < a :: y ↔ x < y :=
  List.lex_cons_iff

private lemma cons_le_cons_iff_list {α : Type*} [LinearOrder α] (a : α) {x y : List α} :
    (a :: x : List α) ≤ a :: y ↔ x ≤ y := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, List.cons.injEq, cons_lt_cons_iff_list]
  simp

private lemma rlLe_iff_toDualList_le {x y : List ℕ} :
    rlLe x y ↔ toDualList x ≤ toDualList y := by
  induction x generalizing y with
  | nil =>
    have hlhs : rlLe [] y := rlLe_of_prefix List.nil_prefix
    have hrhs : toDualList [] ≤ toDualList y := nil_le_list _
    exact ⟨fun _ ↦ hrhs, fun _ ↦ hlhs⟩
  | cons a x ih =>
    rcases y with _ | ⟨b, y⟩
    · have hlhs : ¬ rlLe (a :: x) [] := by
        rw [rlLe_iff_prefix_or]
        rintro (⟨t, ht⟩ | ⟨n, _, hy, _, _⟩)
        · simp at ht
        · simp at hy
      have hrhs : ¬ (toDualList (a :: x) ≤ toDualList []) := not_cons_le_nil _ _
      exact ⟨fun h ↦ absurd h hlhs, fun h ↦ absurd h hrhs⟩
    · by_cases hab : a = b
      · subst hab
        have hcons_le :
            toDualList (a :: x) ≤ toDualList (a :: y) ↔ toDualList x ≤ toDualList y :=
          cons_le_cons_iff_list (OrderDual.toDual a)
        rw [hcons_le, ← ih, rlLe_iff_prefix_or, rlLe_iff_prefix_or, List.cons_prefix_cons]
        refine or_congr ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩ ⟨?_, ?_⟩
        · rintro ⟨n, hx, hy, htake, hlt⟩
          rcases n with _ | m
          · simp at hlt
          · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hx hy
            simp only [List.take_succ_cons, List.cons.injEq, true_and] at htake
            simp only [List.getElem_cons_succ] at hlt
            exact ⟨m, hx, hy, htake, hlt⟩
        · rintro ⟨m, hx, hy, htake, hlt⟩
          exact ⟨m + 1, Nat.succ_lt_succ hx, Nat.succ_lt_succ hy,
            by simp [htake], by simpa using hlt⟩
      · have hnot_pref : ¬ ((a :: x) <+: (b :: y)) := by
          rw [List.cons_prefix_cons]
          exact fun h ↦ hab h.1
        have hex_iff : (∃ (n : ℕ) (hx : n < (a :: x).length) (hy : n < (b :: y).length),
            (a :: x).take n = (b :: y).take n ∧ (b :: y)[n] < (a :: x)[n]) ↔ b < a := by
          refine ⟨?_, fun hba ↦ ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, hba⟩⟩
          rintro ⟨n, _, _, htake, hlt⟩
          rcases n with _ | m
          · simpa using hlt
          · simp only [List.take_succ_cons, List.cons.injEq] at htake
            exact absurd htake.1 hab
        have hlex_iff : toDualList (a :: x) ≤ toDualList (b :: y) ↔ b < a := by
          have hne_dual : OrderDual.toDual a ≠ OrderDual.toDual b :=
            fun h ↦ hab (OrderDual.toDual.injective h)
          have hne_list : toDualList (a :: x) ≠ toDualList (b :: y) :=
            fun h ↦ hab (List.cons.inj (toDualList_injective h)).1
          rw [le_iff_lt_or_eq]
          refine ⟨fun h ↦ ?_, fun hba ↦ Or.inl ?_⟩
          · rcases h with hlt | heq
            · change List.Lex (· < ·)
                (OrderDual.toDual a :: toDualList x)
                (OrderDual.toDual b :: toDualList y) at hlt
              cases hlt with
              | rel hlt' => exact hlt'
              | cons _ => exact absurd rfl hne_dual
            · exact absurd heq hne_list
          · change List.Lex (· < ·)
              (OrderDual.toDual a :: toDualList x)
              (OrderDual.toDual b :: toDualList y)
            exact List.Lex.rel hba
        rw [rlLe_iff_prefix_or, hlex_iff]
        exact ⟨fun h ↦ h.elim (fun hp ↦ absurd hp hnot_pref) hex_iff.mp,
          fun hba ↦ Or.inr (hex_iff.mpr hba)⟩

private lemma rlLt_iff_toDualList_lt {x y : List ℕ} :
    rlLt x y ↔ toDualList x < toDualList y := by
  rw [rlLt, rlLe_iff_toDualList_le, rlLe_iff_toDualList_le, lt_iff_le_not_ge]

private lemma not_rlLt_onePowZero_of_lt {n m : ℕ} (hnm : n < m) :
    ¬ rlLt (onePowZero n) (onePowZero m) := by
  intro hlt
  have hrev : rlLe (onePowZero m) (onePowZero n) := by
    rw [rlLe_iff_prefix_or]
    refine Or.inr ⟨n, by simp; omega, by simp, ?_, ?_⟩
    · have hlen_m : n ≤ (List.replicate m 1).length := by simp; omega
      have hlen_n : n ≤ (List.replicate n 1).length := by simp
      dsimp only [onePowZero]
      rw [List.take_append_of_le_length hlen_m, List.take_append_of_le_length hlen_n,
        List.take_replicate, List.take_replicate, Nat.min_eq_left (le_of_lt hnm), Nat.min_self]
    · rw [onePowZero_getElem_self, onePowZero_getElem_of_lt hnm]
      omega
  exact hlt.2 hrev

private lemma not_three_eq_treeToListSeq (T : Descriptive.tree ℕ) {n₁ n₂ n₃ : ℕ}
    (h12 : n₁ < n₂) (h23 : n₂ < n₃) (v : List ℕ) :
    ¬ (treeToListSeq T n₁ = v ∧ treeToListSeq T n₂ = v ∧ treeToListSeq T n₃ = v) := by
  rintro ⟨h1, h2, h3⟩
  by_cases hm1 : natEquivListNat n₁ ∈ T <;>
    by_cases hm2 : natEquivListNat n₂ ∈ T <;>
    by_cases hm3 : natEquivListNat n₃ ∈ T
  · rw [treeToListSeq_of_mem hm1] at h1
    rw [treeToListSeq_of_mem hm2] at h2
    have := natEquivListNat.injective (h1.trans h2.symm)
    omega
  · rw [treeToListSeq_of_mem hm1] at h1
    rw [treeToListSeq_of_mem hm2] at h2
    have := natEquivListNat.injective (h1.trans h2.symm)
    omega
  · rw [treeToListSeq_of_mem hm1] at h1
    rw [treeToListSeq_of_mem hm3] at h3
    have := natEquivListNat.injective (h1.trans h3.symm)
    omega
  · rw [treeToListSeq_of_notMem hm2] at h2
    rw [treeToListSeq_of_notMem hm3] at h3
    have := congrArg List.length (h2.trans h3.symm)
    simp at this
    omega
  · rw [treeToListSeq_of_mem hm2] at h2
    rw [treeToListSeq_of_mem hm3] at h3
    have := natEquivListNat.injective (h2.trans h3.symm)
    omega
  · rw [treeToListSeq_of_notMem hm1] at h1
    rw [treeToListSeq_of_notMem hm3] at h3
    have := congrArg List.length (h1.trans h3.symm)
    simp at this
    omega
  · rw [treeToListSeq_of_notMem hm1] at h1
    rw [treeToListSeq_of_notMem hm2] at h2
    have := congrArg List.length (h1.trans h2.symm)
    simp at this
    omega
  · rw [treeToListSeq_of_notMem hm1] at h1
    rw [treeToListSeq_of_notMem hm2] at h2
    have := congrArg List.length (h1.trans h2.symm)
    simp at this
    omega

private lemma exists_infinite_ext_of_rlLt_seq {u : ℕ → List ℕ}
    (hu : StrictMono (toDualList ∘ u)) {p : List ℕ} (hp : {j : ℕ | p <+: u j}.Infinite) :
    ∃ a : ℕ, {j : ℕ | (p ++ [a]) <+: u j}.Infinite := by
  have hu_inj : Injective u := fun i j hij ↦ hu.injective (by simp [hij])
  have hneq_fin : {j : ℕ | u j = p}.Finite :=
    Set.Subsingleton.finite fun i hi j hj ↦ hu_inj (hi.trans hj.symm)
  have hS_inf : {j : ℕ | p <+: u j ∧ u j ≠ p}.Infinite := by
    intro hfin
    refine hp ((hfin.union hneq_fin).subset fun j hj ↦ ?_)
    by_cases hjp : u j = p
    · exact Or.inr hjp
    · exact Or.inl ⟨hj, hjp⟩
  obtain ⟨j₀, hj₀_pref, hj₀_ne⟩ := hS_inf.nonempty
  have hj₀_len : p.length < (u j₀).length := by
    refine lt_of_le_of_ne hj₀_pref.length_le fun heq ↦ hj₀_ne ?_
    rcases hj₀_pref with ⟨r, hr⟩
    have hr0 : r.length = 0 := by
      have := congrArg List.length hr
      simp at this
      omega
    rw [← hr, List.eq_nil_of_length_eq_zero hr0, List.append_nil]
  let M : ℕ := (u j₀)[p.length]'hj₀_len
  let tailSet : Set ℕ := {j : ℕ | p <+: u j ∧ u j ≠ p ∧ j₀ < j}
  have htail_inf : tailSet.Infinite := by
    intro hfin
    refine hS_inf ((hfin.union (Set.finite_le_nat j₀)).subset fun j hj ↦ ?_)
    by_cases hj_le : j ≤ j₀
    · exact Or.inr hj_le
    · exact Or.inl ⟨hj.1, hj.2, Nat.lt_of_not_ge hj_le⟩
  have hcover : tailSet ⊆ ⋃ a ∈ Finset.range (M + 1), {j : ℕ | (p ++ [a]) <+: u j} := by
    intro j ⟨hj_pref, hj_ne, hj_gt⟩
    have hj_len : p.length < (u j).length := by
      refine lt_of_le_of_ne hj_pref.length_le fun heq ↦ hj_ne ?_
      rcases hj_pref with ⟨r, hr⟩
      have hr0 : r.length = 0 := by
        have := congrArg List.length hr
        simp at this
        omega
      rw [← hr, List.eq_nil_of_length_eq_zero hr0, List.append_nil]
    let a : ℕ := (u j)[p.length]'hj_len
    have ha_le : a ≤ M := by
      by_contra hgt
      have hM_lt : M < a := Nat.lt_of_not_ge hgt
      have hrev : rlLe (u j) (u j₀) := by
        rw [rlLe_iff_prefix_or]
        refine Or.inr ⟨p.length, hj_len, hj₀_len, ?_, hM_lt⟩
        have ht1 : (u j).take p.length = p := by
          rcases hj_pref with ⟨r, hr⟩
          rw [← hr, List.take_append_of_le_length (le_refl _), List.take_length]
        have ht0 : (u j₀).take p.length = p := by
          rcases hj₀_pref with ⟨r, hr⟩
          rw [← hr, List.take_append_of_le_length (le_refl _), List.take_length]
        exact ht1.trans ht0.symm
      have hlt_0j : rlLt (u j₀) (u j) := rlLt_iff_toDualList_lt.mpr (hu hj_gt)
      exact hlt_0j.2 hrev
    refine mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le), ?_⟩
    rcases hj_pref with ⟨r, hr⟩
    rcases r with _ | ⟨c, r'⟩
    · simp at hr
      exact absurd hr.symm hj_ne
    · have hc_eq : c = a := by
        have hget : (p ++ c :: r')[p.length]'(by simp) = (u j)[p.length]'hj_len := by
          simp [hr]
        simpa [a] using hget
      subst hc_eq
      exact ⟨r', by simpa [List.append_assoc] using hr⟩
  have hunion_inf : (⋃ a ∈ Finset.range (M + 1), {j : ℕ | (p ++ [a]) <+: u j}).Infinite :=
    htail_inf.mono hcover
  by_contra hnone
  push Not at hnone
  have hfin : (⋃ a ∈ (Finset.range (M + 1) : Set ℕ), {j : ℕ | (p ++ [a]) <+: u j}).Finite :=
    (Finset.range (M + 1)).finite_toSet.biUnion fun a _ ↦ hnone a
  exact hunion_inf hfin

/-- Preimage identity `treeToListSeq ⁻¹' L_{(ω^{<ω}, ≤_{RL})} = IF_ω` (`hard.tex:L74-83`). -/
theorem preimage_treeToListSeq_rlLe :
    treeToListSeq ⁻¹' incSubseqSet rlLe = Descriptive.Tree.illFoundedSet ℕ := by
  ext T
  refine ⟨?_, fun hT ↦ ?_⟩
  · intro hmem
    rw [mem_preimage, mem_incSubseqSet_iff] at hmem
    rcases hmem with ⟨k, hk, hrl⟩
    have hmono : Monotone (fun i ↦ toDualList (treeToListSeq T (k i))) :=
      monotone_nat_of_le_succ fun i ↦ rlLe_iff_toDualList_le.mp (hrl i)
    have hnext : ∀ i : ℕ, ∃ j > i,
        toDualList (treeToListSeq T (k i)) < toDualList (treeToListSeq T (k j)) := by
      intro i
      by_contra hnot
      push Not at hnot
      have heq1 : treeToListSeq T (k (i + 1)) = treeToListSeq T (k i) :=
        toDualList_injective (le_antisymm (hnot (i + 1) (by omega)) (hmono (by omega)))
      have heq2 : treeToListSeq T (k (i + 2)) = treeToListSeq T (k i) :=
        toDualList_injective (le_antisymm (hnot (i + 2) (by omega)) (hmono (by omega)))
      exact not_three_eq_treeToListSeq T (hk (Nat.lt_succ_self i))
        (hk (Nat.lt_succ_self (i + 1))) (treeToListSeq T (k i)) ⟨rfl, heq1, heq2⟩
    let sub : ℕ → ℕ := fun m ↦ (fun i ↦ Classical.choose (hnext i))^[m] 0
    have hsub_lt : ∀ m : ℕ, sub m < sub (m + 1) := fun m ↦ by
      simpa [sub, Function.iterate_succ_apply'] using (Classical.choose_spec (hnext (sub m))).1
    let k' : ℕ → ℕ := k ∘ sub
    have hk' : StrictMono k' := hk.comp (strictMono_nat_of_lt_succ hsub_lt)
    have hstrict : StrictMono (fun m ↦ toDualList (treeToListSeq T (k' m))) :=
      strictMono_nat_of_lt_succ fun m ↦ by
        simpa [k', sub, Function.iterate_succ_apply'] using
          (Classical.choose_spec (hnext (sub m))).2
    have hex_tail : ∃ m₀ : ℕ, ∀ m ≥ m₀, natEquivListNat (k' m) ∈ T := by
      by_cases hall : ∀ m : ℕ, natEquivListNat (k' m) ∈ T
      · exact ⟨0, fun m _ ↦ hall m⟩
      · push Not at hall
        rcases hall with ⟨m₁, hm₁⟩
        refine ⟨m₁ + 1, fun m hm ↦ ?_⟩
        by_contra hm_not
        have hlt_rl : rlLt (treeToListSeq T (k' m₁)) (treeToListSeq T (k' m)) :=
          rlLt_iff_toDualList_lt.mpr (hstrict (by omega))
        rw [treeToListSeq_of_notMem hm₁, treeToListSeq_of_notMem hm_not] at hlt_rl
        exact not_rlLt_onePowZero_of_lt (hk' (by omega)) hlt_rl
    rcases hex_tail with ⟨m₀, hm₀⟩
    let u : ℕ → List ℕ := fun j ↦ natEquivListNat (k' (m₀ + j))
    have hu_mem : ∀ j : ℕ, u j ∈ T := fun j ↦ hm₀ (m₀ + j) (by omega)
    have hu_strict : StrictMono (toDualList ∘ u) := fun a b hab ↦ by
      have ha : u a = treeToListSeq T (k' (m₀ + a)) := (treeToListSeq_of_mem (hu_mem a)).symm
      have hb : u b = treeToListSeq T (k' (m₀ + b)) := (treeToListSeq_of_mem (hu_mem b)).symm
      dsimp only [Function.comp_apply]
      rw [ha, hb]
      exact hstrict (by omega)
    let stepChain : {p : List ℕ // {j : ℕ | p <+: u j}.Infinite} →
        {p : List ℕ // {j : ℕ | p <+: u j}.Infinite} := fun q ↦
      ⟨q.1 ++ [Classical.choose (exists_infinite_ext_of_rlLt_seq hu_strict q.2)],
        Classical.choose_spec (exists_infinite_ext_of_rlLt_seq hu_strict q.2)⟩
    let q₀ : {p : List ℕ // {j : ℕ | p <+: u j}.Infinite} :=
      ⟨[], by simpa using Set.infinite_univ⟩
    let chain : ℕ → {p : List ℕ // {j : ℕ | p <+: u j}.Infinite} := fun d ↦ stepChain^[d] q₀
    let b : ℕ → ℕ := fun d ↦
      Classical.choose (exists_infinite_ext_of_rlLt_seq hu_strict (chain d).2)
    have hseq_eq : ∀ d : ℕ, Descriptive.seqPrefix b d = (chain d).1 := by
      intro d
      induction d with
      | zero => simp [chain, q₀]
      | succ d ih =>
        rw [Descriptive.seqPrefix_succ, ih]
        simp [chain, stepChain, b, Function.iterate_succ_apply']
    rw [mem_illFoundedSet_iff_body_nonempty]
    refine ⟨b, fun d ↦ ?_⟩
    rw [hseq_eq d]
    obtain ⟨j, hj⟩ := (chain d).2.nonempty
    exact Descriptive.Tree.mem_of_prefix hj (hu_mem j)
  · rw [← preimage_treeToListSeq_prefix] at hT
    rw [mem_preimage] at hT ⊢
    exact incSubseqSet_mono (R₁ := (· <+: ·)) (R₂ := rlLe) (fun _ _ ↦ rlLe_of_prefix) hT

/-- Theorem 3.6 (`\label{RLorder_theorem}`, `hard.tex:L69-84`): the set
$L_{(\omega^{<\omega}, \le_{\mathrm{RL}})}$ is $\boldsymbol{\Sigma}^1_1$-complete in
$(\omega^{<\omega})^\omega$. -/
theorem isAnalyticComplete_incSubseqSet_rlLe :
    IsAnalyticComplete (incSubseqSet rlLe) :=
  isAnalyticComplete_of_borelReducible
    (analyticSet_incSubseqSet_of_countable _)
    (Set.BorelReducible.of_continuous continuous_treeToListSeq preimage_treeToListSeq_rlLe)
    isAnalyticComplete_illFoundedTrees

end ReverseLexOrder

/-! ### 5. Theorem 3.7: Rational Numbers $L_{(\mathbb{Q}, \le)}$ -/

section RationalsComplete

/-- Dyadic run-length embedding $\varphi : \omega^{<\omega} \to \mathbb{Q}$ (`hard.tex:L91-92`),
defined by $\varphi(\varepsilon) = 0$ and $\varphi(a_0 a_1 \dots a_n) =
(0.\underbrace{0\dots 0}_{a_0} 1 \dots \underbrace{0\dots 0}_{a_n} 1)_2$. -/
def rlToRat : List ℕ → ℚ
  | [] => 0
  | a :: u => (1 + rlToRat u) / (2 : ℚ) ^ (a + 1)

@[simp]
lemma rlToRat_nil : rlToRat [] = 0 := rfl

@[simp]
lemma rlToRat_cons (a : ℕ) (u : List ℕ) :
    rlToRat (a :: u) = (1 + rlToRat u) / (2 : ℚ) ^ (a + 1) := rfl

lemma rlToRat_bounds (u : List ℕ) : 0 ≤ rlToRat u ∧ rlToRat u < 1 := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rcases ih with ⟨h0, h1⟩
    have hpow_ge : (2 : ℚ) ≤ (2 : ℚ) ^ (a + 1) := by
      have hnat : 2 ≤ 2 ^ (a + 1) := Nat.le_self_pow (Nat.succ_ne_zero a) 2
      exact_mod_cast hnat
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (a + 1) := by linarith
    refine ⟨div_nonneg (by linarith) (le_of_lt hpow_pos), ?_⟩
    rw [rlToRat_cons, div_lt_one hpow_pos]
    linarith

lemma rlToRat_cons_pos (a : ℕ) (u : List ℕ) : 0 < rlToRat (a :: u) := by
  have h0 := (rlToRat_bounds u).1
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (a + 1) := by positivity
  exact div_pos (by linarith) hpow_pos

private lemma rlToRat_strictMono_of_rlLt {u v : List ℕ} (h : rlLt u v) :
    rlToRat u < rlToRat v := by
  induction u generalizing v with
  | nil =>
    rcases v with _ | ⟨b, v⟩
    · exfalso; exact h.2 (rlLe_of_prefix (List.prefix_refl []))
    · simpa using rlToRat_cons_pos b v
  | cons a u ih =>
    rcases v with _ | ⟨b, v⟩
    · exfalso
      exact h.2 (rlLe_of_prefix List.nil_prefix)
    · by_cases hab : a = b
      · subst hab
        have huv : rlLt u v := by
          rw [rlLt_iff_toDualList_lt] at h ⊢
          exact (cons_lt_cons_iff_list (OrderDual.toDual a)).mp h
        have hlt := ih huv
        have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (a + 1) := by positivity
        exact div_lt_div_of_pos_right (by linarith) hpow_pos
      · have hba : b < a := by
          rw [rlLt_iff_toDualList_lt] at h
          cases h with
          | rel hlt => exact hlt
          | cons _ => exact absurd rfl hab
        have hpow_le : (2 : ℚ) ^ (b + 1) * 2 ≤ (2 : ℚ) ^ (a + 1) := by
          have hnat : 2 ^ (b + 1) * 2 ≤ 2 ^ (a + 1) := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast hnat
        have hu_lt1 : rlToRat u < 1 := (rlToRat_bounds u).2
        have hv_ge0 : 0 ≤ rlToRat v := (rlToRat_bounds v).1
        have hpow_a : (0 : ℚ) < (2 : ℚ) ^ (a + 1) := by positivity
        have hpow_b : (0 : ℚ) < (2 : ℚ) ^ (b + 1) := by positivity
        have hleft : (1 + rlToRat u) / (2 : ℚ) ^ (a + 1) < 1 / (2 : ℚ) ^ (b + 1) := by
          rw [div_lt_div_iff₀ hpow_a hpow_b]
          nlinarith
        have hright : 1 / (2 : ℚ) ^ (b + 1) ≤ (1 + rlToRat v) / (2 : ℚ) ^ (b + 1) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hpow_b)
        simpa only [rlToRat_cons] using lt_of_lt_of_le hleft hright

/-- Exact order-embedding equivalence `rlLe u v ↔ rlToRat u ≤ rlToRat v` (`hard.tex:L93`). -/
theorem rlLe_iff_rlToRat_le {u v : List ℕ} :
    rlLe u v ↔ rlToRat u ≤ rlToRat v := by
  rw [rlLe_iff_toDualList_le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt (rlToRat_strictMono_of_rlLt (rlLt_iff_toDualList_lt.mpr hlt))
    · rw [toDualList_injective heq]
  · by_contra hnot
    have hlt : toDualList v < toDualList u := lt_of_not_ge hnot
    have hrat_lt := rlToRat_strictMono_of_rlLt (rlLt_iff_toDualList_lt.mpr hlt)
    linarith

/-- Theorem 3.7 (`\label{wymierne}`, `hard.tex:L87-94`): the set $L_{(\mathbb{Q}, \le)}$ is
$\boldsymbol{\Sigma}^1_1$-complete in $\mathbb{Q}^\omega$. -/
theorem isAnalyticComplete_incSubseqSet_rat_le :
    IsAnalyticComplete (incSubseqSet ((· ≤ ·) : ℚ → ℚ → Prop)) :=
  isAnalyticComplete_incSubseqSet_of_rel_iff rlToRat
    (fun _ _ ↦ rlLe_iff_rlToRat_le)
    isAnalyticComplete_incSubseqSet_rlLe

end RationalsComplete

end Papers.arxiv_2305_11333

end
