module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Marjan Kaedi, Mahdi
   Kalbasi, "Random generation of group elements using combinatorial group theory and automata
   theory, along with a hardware example", arXiv:2311.16347 (v1),
   https://arxiv.org/abs/2311.16347v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2311_16347.WordGroup

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fisher–Yates Shuffling and Hardware ROM Roulette Shuffle Circuit

This module formalizes the Fisher–Yates baseline shuffling algorithms and the ROM-based roulette
hardware shuffle architecture of `arXiv:2311.16347v1` under standard Lean axioms:

1. **Descending and Ascending Fisher–Yates shuffling**: choice spaces `FisherYatesDescChoice` and
   `FisherYatesAscChoice` of cardinality `n!`, swap evaluators `fisherYatesDescPerm` and
   `fisherYatesAscPerm` executing `n - 1` rounds, conjugation via `finRevPerm`, bijectivity onto
   `Equiv.Perm (Fin n)`, and uniform output probability `1 / n!`.
2. **Hardware ROM table and canonical column order**: strict column order `TranspColLt` on
   `TranspIndex n`, zero-based rank `transpColRank`, computable order isomorphism
   `transpColOrderEquiv n : Fin (n.choose 2) ≃ TranspIndex n`, integer-scaled cumulative ROM table
   `romEntry` and transition weights `romTransWeight`, real-cast agreement with the rational
   formula, telescoping closed form, row monotonicity, `< n!` bound, and exact `S_4` table check.
3. **Comparator, first-false index encoder, DPRAM swap, and roulette probabilities**: comparator
   `romComparator`, first-false scanner `indexEncoder`, dual-port RAM swap `dpramSwap`, clock-round
   step `hardwareStep`, last-column termination equivalence, and uniform transition and halting
   probabilities `(s + 1)! / (j + 1)!` and `(s + 1)! / n!` over `r ∈ {1, ..., n!}`.

## Main declarations

* `Papers.arxiv_2311_16347.FisherYatesDescChoice`,
  `Papers.arxiv_2311_16347.FisherYatesAscChoice`, `Papers.arxiv_2311_16347.fisherYatesDescPerm`,
  `Papers.arxiv_2311_16347.fisherYatesAscPerm`,
  `Papers.arxiv_2311_16347.fisherYatesAscPerm_bijective`,
  `Papers.arxiv_2311_16347.fisherYatesDescPerm_bijective`,
  `Papers.arxiv_2311_16347.fisherYatesDescPerm_uniform_prob`,
  `Papers.arxiv_2311_16347.fisherYatesAscPerm_uniform_prob`: Fisher–Yates choice spaces,
  bijectivity, and `1 / n!` uniformity.
* `Papers.arxiv_2311_16347.TranspColLt`, `Papers.arxiv_2311_16347.transpColRank`,
  `Papers.arxiv_2311_16347.transpColOrderEquiv`: canonical column order and enumeration of the
  `n.choose 2` transpositions.
* `Papers.arxiv_2311_16347.romEntry`, `Papers.arxiv_2311_16347.romTransWeight`,
  `Papers.arxiv_2311_16347.romEntry_cast_real_eq`, `Papers.arxiv_2311_16347.romEntry_eq_closed`,
  `Papers.arxiv_2311_16347.romEntry_eq_sum_Iic`, `Papers.arxiv_2311_16347.romEntry_mono_col`,
  `Papers.arxiv_2311_16347.romEntry_last_col`, `Papers.arxiv_2311_16347.romEntry_lt_factorial`,
  `Papers.arxiv_2311_16347.romEntry_s4_table`: hardware ROM entries, identities, bounds, and `S_4`
  table verification.
* `Papers.arxiv_2311_16347.romComparator`, `Papers.arxiv_2311_16347.indexEncoder`,
  `Papers.arxiv_2311_16347.dpramSwap`, `Papers.arxiv_2311_16347.hardwareStep`,
  `Papers.arxiv_2311_16347.indexEncoder_eq_none_iff_last`,
  `Papers.arxiv_2311_16347.prob_indexEncoder_eq_some`,
  `Papers.arxiv_2311_16347.prob_indexEncoder_eq_none`: roulette circuit step, termination check,
  and exact transition/halting probabilities.
* `Papers.arxiv_2311_16347.indexEncoderStrictGt`,
  `Papers.arxiv_2311_16347.indexEncoderStrictGt_s4_counterexample`: literal `r > s[k]` encoder
  restatement and `S_4` counterexample.

## Source correspondence

* `main.tex` (`arXiv:2311.16347v1`):
  - Section 1, Algorithms 1–2 (`lines 481-504`): `FisherYatesDescChoice`, `FisherYatesAscChoice`,
    `fisherYatesDescSwaps`, `fisherYatesDescPerm`, `fisherYatesAscSwaps`, `fisherYatesAscPerm`,
    `card_fisherYatesDescChoice`, `card_fisherYatesAscChoice`, `fisherYatesDescEquivAsc`,
    `finRevPerm`, `fisherYatesDescPerm_eq_conj_asc`, `fisherYatesAscPerm_bijective`,
    `fisherYatesDescPerm_bijective`, `fisherYatesDescPerm_uniform_prob`,
    `fisherYatesAscPerm_uniform_prob`.
  - Section 4, Hardware ROM, Footnote 9, and Figures 7–9 (`lines 908-936`): `TranspColLt`,
    `choose_two_add_lt`, `transpColRank`, `transpColOrderEquiv`, `romEntry`, `romTransWeight`,
    `romEntry_cast_real_eq`, `romEntry_eq_closed`, `romEntry_last_row`, `romEntry_eq_sum_Iic`,
    `romEntry_mono_col`, `romEntry_last_col`, `romEntry_lt_factorial`, `s4ExpectedRom`,
    `romEntry_s4_table`.
  - Section 4, Comparator, Index Encoder, DPRAM, and Figure 10 (`lines 938-947`): `romComparator`,
    `indexEncoder`, `dpramSwap`, `hardwareStep`, `indexEncoder_eq_none_iff_last`,
    `card_indexEncoder_eq_some`, `prob_indexEncoder_eq_some`, `card_indexEncoder_eq_none`,
    `prob_indexEncoder_eq_none`.

## Formalization Notes

* Section 4 (`line 940` of `arXiv:2311.16347v1`): after defining the comparator to output `"true"`
  when `r > s[k]` (`line 938`) and stating that the first column whose comparator outputs `"false"`
  determines `(i, j)` (`line 940`, formalized by `indexEncoder`, i.e. the first `k` with
  `r ≤ s[k]`), the parenthetical restatement `"the first k such that r > s[k] determines (i, j)"`
  reverses the inequality sign. Formalizing that literal `r > s[k]` rule as `indexEncoderStrictGt`,
  `indexEncoderStrictGt_s4_counterexample` shows on `S_4` at initial state `s = 0` that for
  `r = 24 ∈ {1, ..., 4!}` every column satisfies `s[k] < 24` yet `indexEncoderStrictGt 4 0 24 ≠
  none`, and `12` of the `24` inputs in `{1, ..., 4!}` return `none` instead of `1`.
-/

public section

namespace Papers.arxiv_2311_16347

section FisherYates

/-- Choice tuple for descending Fisher–Yates: at round `k : Fin (n - 1)`, choose `j ≤ n - 1 - k`. -/
abbrev FisherYatesDescChoice (n : ℕ) : Type :=
  ∀ k : Fin (n - 1), {j : Fin n // j.val ≤ n - 1 - k.val}

/-- Choice tuple for ascending Fisher–Yates: at round `k : Fin (n - 1)`, choose `k ≤ j`. -/
abbrev FisherYatesAscChoice (n : ℕ) : Type :=
  ∀ k : Fin (n - 1), {j : Fin n // k.val ≤ j.val}

/-- Sequence of `n - 1` transpositions executed by descending Fisher–Yates shuffling. -/
def fisherYatesDescSwaps (n : ℕ) (c : FisherYatesDescChoice n) : List (Equiv.Perm (Fin n)) :=
  List.ofFn fun k : Fin (n - 1) ↦ Equiv.swap ⟨n - 1 - k.val, by omega⟩ (c k).1

/-- Definitional unfolding of `fisherYatesDescSwaps`. -/
theorem fisherYatesDescSwaps_def (n : ℕ) (c : FisherYatesDescChoice n) :
    fisherYatesDescSwaps n c =
      List.ofFn fun k : Fin (n - 1) ↦ Equiv.swap ⟨n - 1 - k.val, by omega⟩ (c k).1 := by rfl

/-- Descending Fisher–Yates shuffling executes `n - 1` swap rounds. -/
@[simp, grind =]
theorem fisherYatesDescSwaps_length (n : ℕ) (c : FisherYatesDescChoice n) :
    (fisherYatesDescSwaps n c).length = n - 1 := by simp [fisherYatesDescSwaps]

/-- Permutation produced by descending Fisher–Yates shuffling. -/
def fisherYatesDescPerm (n : ℕ) (c : FisherYatesDescChoice n) : Equiv.Perm (Fin n) :=
  (fisherYatesDescSwaps n c).prod

/-- Definitional unfolding of `fisherYatesDescPerm`. -/
theorem fisherYatesDescPerm_def (n : ℕ) (c : FisherYatesDescChoice n) :
    fisherYatesDescPerm n c = (fisherYatesDescSwaps n c).prod := by rfl

/-- Sequence of `n - 1` transpositions executed by ascending Fisher–Yates shuffling. -/
def fisherYatesAscSwaps (n : ℕ) (c : FisherYatesAscChoice n) : List (Equiv.Perm (Fin n)) :=
  List.ofFn fun k : Fin (n - 1) ↦ Equiv.swap ⟨k.val, by omega⟩ (c k).1

/-- Definitional unfolding of `fisherYatesAscSwaps`. -/
theorem fisherYatesAscSwaps_def (n : ℕ) (c : FisherYatesAscChoice n) :
    fisherYatesAscSwaps n c =
      List.ofFn fun k : Fin (n - 1) ↦ Equiv.swap ⟨k.val, by omega⟩ (c k).1 := by rfl

/-- Ascending Fisher–Yates shuffling executes `n - 1` swap rounds. -/
@[simp, grind =]
theorem fisherYatesAscSwaps_length (n : ℕ) (c : FisherYatesAscChoice n) :
    (fisherYatesAscSwaps n c).length = n - 1 := by simp [fisherYatesAscSwaps]

/-- Permutation produced by ascending Fisher–Yates shuffling. -/
def fisherYatesAscPerm (n : ℕ) (c : FisherYatesAscChoice n) : Equiv.Perm (Fin n) :=
  (fisherYatesAscSwaps n c).prod

/-- Definitional unfolding of `fisherYatesAscPerm`. -/
theorem fisherYatesAscPerm_def (n : ℕ) (c : FisherYatesAscChoice n) :
    fisherYatesAscPerm n c = (fisherYatesAscSwaps n c).prod := by rfl

private def descFiberEquiv (n : ℕ) (k : Fin (n - 1)) :
    {j : Fin n // j.val ≤ n - 1 - k.val} ≃ Fin (n - k.val) :=
  ⟨fun j ↦ ⟨j.1.val, by omega⟩, fun m ↦ ⟨⟨m.val, by omega⟩, by dsimp; omega⟩,
    fun j ↦ by ext; rfl, fun m ↦ by ext; rfl⟩

private def ascFiberEquiv (n : ℕ) (k : Fin (n - 1)) :
    {j : Fin n // k.val ≤ j.val} ≃ Fin (n - k.val) :=
  ⟨fun j ↦ ⟨j.1.val - k.val, by omega⟩, fun m ↦ ⟨⟨k.val + m.val, by omega⟩, by dsimp; omega⟩,
    fun j ↦ by ext; dsimp; omega, fun m ↦ by ext; dsimp; omega⟩

private lemma prod_sub_eq_factorial : ∀ n : ℕ, (∏ k : Fin (n - 1), (n - k.val)) = n.factorial
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := prod_sub_eq_factorial (n + 1)
    change (∏ k : Fin (n + 1), (n + 2 - k.val)) = (n + 2).factorial
    rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    rw [Finset.prod_congr rfl fun i : Fin n ↦ fun _ ↦ show n + 2 - (i.val + 1) = n + 1 - i.val by
      omega]
    change (n + 2) * (∏ i : Fin ((n + 1) - 1), (n + 1 - i.val)) = (n + 2).factorial
    rw [ih]; exact (Nat.factorial_succ (n + 1)).symm

/-- The choice space of descending Fisher–Yates shuffling has cardinality `n!`. -/
theorem card_fisherYatesDescChoice (n : ℕ) :
    Fintype.card (FisherYatesDescChoice n) = n.factorial := by
  rw [Fintype.card_pi, ← prod_sub_eq_factorial]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Fintype.card_congr (descFiberEquiv n k), Fintype.card_fin]

/-- The choice space of ascending Fisher–Yates shuffling has cardinality `n!`. -/
theorem card_fisherYatesAscChoice (n : ℕ) :
    Fintype.card (FisherYatesAscChoice n) = n.factorial := by
  rw [Fintype.card_pi, ← prod_sub_eq_factorial]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Fintype.card_congr (ascFiberEquiv n k), Fintype.card_fin]

private def liftSuccMonoidHom (m : ℕ) : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) where
  toFun e := Equiv.Perm.decomposeFin.symm (0, e)
  map_one' := by simp; rfl
  map_mul' e₁ e₂ := by ext x; refine Fin.cases (by simp) (fun i ↦ by simp [Equiv.Perm.mul_apply]) x

private lemma liftSuccMonoidHom_swap {m : ℕ} (a b : Fin m) :
    liftSuccMonoidHom m (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext x; refine Fin.cases ?_ (fun i ↦ ?_) x
  · simp [liftSuccMonoidHom,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  · simp only [liftSuccMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl

private lemma mul_liftSucc_eq_decomposeFin_symm {m : ℕ} (p : Fin (m + 1)) (e : Equiv.Perm (Fin m)) :
    Equiv.swap 0 p * liftSuccMonoidHom m e = Equiv.Perm.decomposeFin.symm (p, e) := by
  ext x; refine Fin.cases (by simp [liftSuccMonoidHom]) (fun _ ↦ by simp [liftSuccMonoidHom]) x

/-- Bijection between descending and ascending Fisher–Yates choice tuples via `Fin.rev`. -/
def fisherYatesDescEquivAsc (n : ℕ) : FisherYatesDescChoice n ≃ FisherYatesAscChoice n :=
  ⟨fun c k ↦ ⟨(c k).1.rev, by have := (c k).2; simp [Fin.rev]; omega⟩,
    fun c k ↦ ⟨(c k).1.rev, by have := (c k).2; simp [Fin.rev]; omega⟩,
    fun c ↦ by ext k; simp, fun c ↦ by ext k; simp⟩

/-- Order-reversal involution `Fin.rev` viewed as a permutation in `Equiv.Perm (Fin n)`. -/
def finRevPerm (n : ℕ) : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

@[simp, grind =]
theorem finRevPerm_apply (n : ℕ) (x : Fin n) : finRevPerm n x = x.rev := by rfl

@[simp, grind =]
theorem finRevPerm_inv (n : ℕ) : (finRevPerm n)⁻¹ = finRevPerm n := by ext x; simp [finRevPerm]

private lemma finRevPerm_conj_swap {n : ℕ} (a b : Fin n) :
    finRevPerm n * Equiv.swap a b * (finRevPerm n)⁻¹ = Equiv.swap a.rev b.rev := by
  have hrev : ∀ u v : Fin n, u.rev = v ↔ u = v.rev :=
    fun u v ↦ ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  apply Equiv.Perm.ext; intro x
  simp only [Equiv.Perm.mul_apply, finRevPerm_inv, finRevPerm_apply, Equiv.swap_apply_def, hrev]
  split_ifs <;> simp

/-- Descending Fisher–Yates shuffling is conjugate to ascending Fisher–Yates shuffling under
`finRevPerm`. -/
theorem fisherYatesDescPerm_eq_conj_asc (n : ℕ) (c : FisherYatesDescChoice n) :
    fisherYatesDescPerm n c =
      finRevPerm n * fisherYatesAscPerm n (fisherYatesDescEquivAsc n c) * (finRevPerm n)⁻¹ := by
  let conjHom : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) := MulAut.conj (finRevPerm n)
  change (fisherYatesDescSwaps n c).prod = conjHom (fisherYatesAscSwaps n _).prod
  rw [map_list_prod]; congr 1
  simp only [fisherYatesDescSwaps, fisherYatesAscSwaps, List.map_ofFn]
  refine congrArg List.ofFn (funext fun k ↦ ?_)
  change Equiv.swap ⟨n - 1 - k.val, _⟩ (c k).1 =
    finRevPerm n * Equiv.swap ⟨k.val, _⟩ (c k).1.rev * (finRevPerm n)⁻¹
  rw [finRevPerm_conj_swap, show (⟨k.val, by omega⟩ : Fin n).rev = ⟨n - 1 - k.val, by omega⟩ by
    ext; simp [Fin.rev]; omega, Fin.rev_rev]

/-- Ascending Fisher–Yates shuffling is a bijection from `FisherYatesAscChoice n` onto
`Equiv.Perm (Fin n)`. -/
theorem fisherYatesAscPerm_bijective : ∀ n : ℕ, Function.Bijective (fisherYatesAscPerm n)
  | 0 => (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ _ ↦ by ext k; exact Fin.elim0 k, by rw [card_fisherYatesAscChoice]; simp⟩
  | 1 => (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ _ ↦ by ext k; exact Fin.elim0 k, by rw [card_fisherYatesAscChoice]; simp⟩
  | n + 2 => by
    have ih := (fisherYatesAscPerm_bijective (n + 1)).1
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨?_, by rw [card_fisherYatesAscChoice, Fintype.card_perm, Fintype.card_fin]⟩
    intro c₁ c₂ hEq
    let z0 : Fin ((n + 2) - 1) := ⟨0, by omega⟩
    have step_decomp : ∀ c : FisherYatesAscChoice (n + 2),
        fisherYatesAscPerm (n + 2) c =
          Equiv.Perm.decomposeFin.symm ((c z0).1,
            fisherYatesAscPerm (n + 1) fun k : Fin n ↦
              ⟨⟨(c k.succ).1.val - 1, by have := (c k.succ).2; omega⟩,
                by have := (c k.succ).2; simp at this ⊢; omega⟩) := by
      intro c
      let cTail : FisherYatesAscChoice (n + 1) := fun k : Fin n ↦
        ⟨⟨(c k.succ).1.val - 1, by have := (c k.succ).2; omega⟩,
          by have := (c k.succ).2; simp at this ⊢; omega⟩
      rw [fisherYatesAscPerm_def, fisherYatesAscSwaps_def]
      change (List.ofFn fun k : Fin (n + 1) ↦ Equiv.swap ⟨k.val, by omega⟩ (c k).1).prod =
        Equiv.Perm.decomposeFin.symm ((c z0).1, fisherYatesAscPerm (n + 1) cTail)
      rw [List.ofFn_succ, List.prod_cons, ← mul_liftSucc_eq_decomposeFin_symm]; congr 1
      rw [fisherYatesAscPerm_def, fisherYatesAscSwaps_def, map_list_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun k : Fin n ↦ ?_))
      dsimp [Function.comp]; rw [liftSuccMonoidHom_swap]; congr 1; ext
      have hk := (c k.succ).2; simp [cTail] at hk ⊢; omega
    rw [step_decomp c₁, step_decomp c₂] at hEq
    have hPair := Equiv.Perm.decomposeFin.symm.injective hEq
    have h0 : (c₁ z0).1 = (c₂ z0).1 := (Prod.mk.inj hPair).1
    have hTail := ih (Prod.mk.inj hPair).2
    ext k; refine Fin.cases (congrArg Fin.val h0) (fun m ↦ ?_) k
    have hm := congrArg (fun f ↦ (f m).1.val) hTail
    have hm₁ := (c₁ m.succ).2; have hm₂ := (c₂ m.succ).2
    simp at hm hm₁ hm₂ ⊢; omega

/-- Descending Fisher–Yates shuffling is a bijection from `FisherYatesDescChoice n` onto
`Equiv.Perm (Fin n)`. -/
theorem fisherYatesDescPerm_bijective (n : ℕ) : Function.Bijective (fisherYatesDescPerm n) := by
  have hEq : fisherYatesDescPerm n =
      (MulAut.conj (finRevPerm n)) ∘ fisherYatesAscPerm n ∘ fisherYatesDescEquivAsc n :=
    funext (fisherYatesDescPerm_eq_conj_asc n)
  rw [hEq]
  exact (MulAut.conj (finRevPerm n)).bijective.comp
    ((fisherYatesAscPerm_bijective n).comp (fisherYatesDescEquivAsc n).bijective)

/-- Under uniform random choices in `FisherYatesDescChoice n`, every permutation `σ` in
`Equiv.Perm (Fin n)` is generated with exact probability `1 / n!`. -/
theorem fisherYatesDescPerm_uniform_prob (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun c : FisherYatesDescChoice n ↦ fisherYatesDescPerm n c = σ).card : ℝ) /
        (Fintype.card (FisherYatesDescChoice n) : ℝ) =
      1 / (n.factorial : ℝ) := by
  obtain ⟨c₀, rfl⟩ := (fisherYatesDescPerm_bijective n).2 σ
  have huniq : (Finset.univ.filter fun c : FisherYatesDescChoice n ↦
      fisherYatesDescPerm n c = fisherYatesDescPerm n c₀) = {c₀} := by
    ext c; simp [(fisherYatesDescPerm_bijective n).1.eq_iff]
  rw [huniq, Finset.card_singleton, Nat.cast_one, card_fisherYatesDescChoice]

/-- Under uniform random choices in `FisherYatesAscChoice n`, every permutation `σ` in
`Equiv.Perm (Fin n)` is generated with exact probability `1 / n!`. -/
theorem fisherYatesAscPerm_uniform_prob (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun c : FisherYatesAscChoice n ↦ fisherYatesAscPerm n c = σ).card : ℝ) /
        (Fintype.card (FisherYatesAscChoice n) : ℝ) =
      1 / (n.factorial : ℝ) := by
  obtain ⟨c₀, rfl⟩ := (fisherYatesAscPerm_bijective n).2 σ
  have huniq : (Finset.univ.filter fun c : FisherYatesAscChoice n ↦
      fisherYatesAscPerm n c = fisherYatesAscPerm n c₀) = {c₀} := by
    ext c; simp [(fisherYatesAscPerm_bijective n).1.eq_iff]
  rw [huniq, Finset.card_singleton, Nat.cast_one, card_fisherYatesAscChoice]

end FisherYates

section HardwareDesign

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  simpa [add_comm] using Nat.choose_succ_succ m 1

/-- Canonical column order on transpositions `(i, j)` (`i < j`): ordered first by `j`, then `i`. -/
def TranspColLt {n : ℕ} (e₁ e₂ : TranspIndex n) : Prop :=
  e₁.1.2 < e₂.1.2 ∨ (e₁.1.2 = e₂.1.2 ∧ e₁.1.1 < e₂.1.1)

/-- Definitional unfolding of `TranspColLt`. -/
theorem transpColLt_def {n : ℕ} (e₁ e₂ : TranspIndex n) :
    TranspColLt e₁ e₂ = (e₁.1.2 < e₂.1.2 ∨ (e₁.1.2 = e₂.1.2 ∧ e₁.1.1 < e₂.1.1)) := by rfl

@[simp, grind =]
theorem transpColLt_iff {n : ℕ} {e₁ e₂ : TranspIndex n} :
    TranspColLt e₁ e₂ ↔ e₁.1.2 < e₂.1.2 ∨ (e₁.1.2 = e₂.1.2 ∧ e₁.1.1 < e₂.1.1) := by rfl

/-- For `i < j` and `j < n`, the triangular rank `j.choose 2 + i` is strictly less than
`n.choose 2`. -/
theorem choose_two_add_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    j.choose 2 + i < n.choose 2 := by
  have hsucc := choose_two_succ j
  have hmono : (j + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hjn
  omega

/-- Zero-based column index `j.choose 2 + i` of a transposition `(i, j)` in `Fin (n.choose 2)`. -/
def transpColRank {n : ℕ} (e : TranspIndex n) : Fin (n.choose 2) :=
  ⟨e.1.2.val.choose 2 + e.1.1.val, choose_two_add_lt e.2 e.1.2.isLt⟩

/-- Definitional unfolding of `transpColRank`. -/
theorem transpColRank_def {n : ℕ} (e : TranspIndex n) :
    transpColRank e = ⟨e.1.2.val.choose 2 + e.1.1.val, choose_two_add_lt e.2 e.1.2.isLt⟩ := by rfl

@[simp, grind =]
theorem transpColRank_val {n : ℕ} (e : TranspIndex n) :
    (transpColRank e).val = e.1.2.val.choose 2 + e.1.1.val := by rfl

private def transpOfCol : ∀ {n : ℕ}, Fin (n.choose 2) → TranspIndex n
  | 0, k => Fin.elim0 k
  | n + 1, k =>
    if hk : k.val < n.choose 2 then
      let e := transpOfCol ⟨k.val, hk⟩
      ⟨(e.1.1.castSucc, e.1.2.castSucc), e.2⟩
    else
      have hsucc := choose_two_succ n
      ⟨(⟨k.val - n.choose 2, by omega⟩, Fin.last n), by simp [Fin.lt_def]; omega⟩

private lemma transpColRank_transpOfCol : ∀ {n : ℕ} (k : Fin (n.choose 2)),
    transpColRank (transpOfCol k) = k
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    ext; simp only [transpOfCol]
    split_ifs with hk
    · simpa [transpColRank] using
        congrArg Fin.val (transpColRank_transpOfCol (n := n) ⟨k.val, hk⟩)
    · simp only [transpColRank, Fin.val_last]; omega

private lemma transpColLt_iff_rank_lt {n : ℕ} {e₁ e₂ : TranspIndex n} :
    TranspColLt e₁ e₂ ↔ transpColRank e₁ < transpColRank e₂ := by
  simp only [transpColLt_iff, Fin.lt_def, transpColRank_val]
  constructor
  · rintro (hj | ⟨hj, hi⟩)
    · have := choose_two_succ e₁.1.2.val
      have : (e₁.1.2.val + 1).choose 2 ≤ e₂.1.2.val.choose 2 := Nat.choose_le_choose 2 hj
      have : e₁.1.1.val < e₁.1.2.val := e₁.2
      omega
    · rw [congrArg Fin.val hj]; omega
  · intro hlt
    rcases lt_trichotomy e₁.1.2 e₂.1.2 with hj | hj | hj
    · exact Or.inl hj
    · have hjeq := congrArg Fin.val hj
      rw [hjeq] at hlt
      exact Or.inr ⟨hj, Fin.lt_def.mpr (by omega)⟩
    · exfalso
      have := choose_two_succ e₂.1.2.val
      have : (e₂.1.2.val + 1).choose 2 ≤ e₁.1.2.val.choose 2 := Nat.choose_le_choose 2 hj
      have : e₂.1.1.val < e₂.1.2.val := e₂.2
      omega

private lemma transpColRank_injective {n : ℕ} : Function.Injective (transpColRank (n := n)) := by
  intro e₁ e₂ hEq
  rcases lt_trichotomy e₁.1.2 e₂.1.2 with hj | hj | hj
  · exact absurd (transpColLt_iff_rank_lt.mp (Or.inl hj)) (by simp [hEq])
  · rcases lt_trichotomy e₁.1.1 e₂.1.1 with hi | hi | hi
    · exact absurd (transpColLt_iff_rank_lt.mp (Or.inr ⟨hj, hi⟩)) (by simp [hEq])
    · ext <;> simp [hi, hj]
    · exact absurd (transpColLt_iff_rank_lt.mp (Or.inr ⟨hj.symm, hi⟩)) (by simp [hEq])
  · exact absurd (transpColLt_iff_rank_lt.mp (Or.inl hj)) (by simp [hEq])

/-- Computable equivalence `Fin (n.choose 2) ≃ TranspIndex n` enumerating the `n(n - 1)/2`
transpositions in canonical column order. -/
def transpColOrderEquiv (n : ℕ) : Fin (n.choose 2) ≃ TranspIndex n where
  toFun := transpOfCol
  invFun := transpColRank
  left_inv := transpColRank_transpOfCol
  right_inv e := transpColRank_injective (transpColRank_transpOfCol (transpColRank e))

@[simp, grind =]
theorem transpColOrderEquiv_symm_apply (n : ℕ) (e : TranspIndex n) :
    (transpColOrderEquiv n).symm e = transpColRank e := by rfl

/-- `transpColOrderEquiv n` is strictly order-preserving from `Fin (n.choose 2)` to
`TranspColLt`. -/
theorem transpColOrderEquiv_lt_iff {n : ℕ} {c₁ c₂ : Fin (n.choose 2)} :
    TranspColLt (transpColOrderEquiv n c₁) (transpColOrderEquiv n c₂) ↔ c₁ < c₂ := by
  rw [transpColLt_iff_rank_lt]
  change (transpColOrderEquiv n).symm (transpColOrderEquiv n c₁) <
    (transpColOrderEquiv n).symm (transpColOrderEquiv n c₂) ↔ c₁ < c₂
  simp

/-- Integer-scaled cumulative ROM entry at state `a : Fin n` and column `e = (i, j)`. -/
def romEntry (n : ℕ) (a : Fin n) (e : TranspIndex n) : ℕ :=
  (∑ k ∈ Finset.Icc (a.val + 2) e.1.2.val,
    (n.factorial * (a.val + 1).factorial / k.factorial) * (k - 1)) +
    if a.val < e.1.2.val then
      (n.factorial * (a.val + 1).factorial / (e.1.2.val + 1).factorial) * (e.1.1.val + 1)
    else 0

/-- Definitional unfolding of `romEntry`. -/
theorem romEntry_def (n : ℕ) (a : Fin n) (e : TranspIndex n) :
    romEntry n a e =
      (∑ k ∈ Finset.Icc (a.val + 2) e.1.2.val,
        (n.factorial * (a.val + 1).factorial / k.factorial) * (k - 1)) +
        if a.val < e.1.2.val then
          (n.factorial * (a.val + 1).factorial / (e.1.2.val + 1).factorial) * (e.1.1.val + 1)
        else 0 := by rfl

/-- Integer transition weight `n! (a + 1)! / (j + 1)!` when `a < j`, and `0` otherwise. -/
def romTransWeight (n : ℕ) (a : Fin n) (e : TranspIndex n) : ℕ :=
  if a.val < e.1.2.val then n.factorial * (a.val + 1).factorial / (e.1.2.val + 1).factorial else 0

/-- Definitional unfolding of `romTransWeight`. -/
theorem romTransWeight_def (n : ℕ) (a : Fin n) (e : TranspIndex n) :
    romTransWeight n a e =
      if a.val < e.1.2.val then n.factorial * (a.val + 1).factorial / (e.1.2.val + 1).factorial
      else 0 := by rfl

@[simp, grind =]
theorem romTransWeight_of_lt {n : ℕ} {a : Fin n} {e : TranspIndex n} (h : a.val < e.1.2.val) :
    romTransWeight n a e = n.factorial * (a.val + 1).factorial / (e.1.2.val + 1).factorial := by
  simp [romTransWeight, h]

@[simp, grind =]
theorem romTransWeight_of_le {n : ℕ} {a : Fin n} {e : TranspIndex n} (h : e.1.2.val ≤ a.val) :
    romTransWeight n a e = 0 := by simp [romTransWeight, show ¬ a.val < e.1.2.val by omega]

/-- Exact agreement between the integer `romEntry` and the rational cumulative transition formula
in `ℝ`. -/
theorem romEntry_cast_real_eq (n : ℕ) (a : Fin n) (e : TranspIndex n) :
    (romEntry n a e : ℝ) =
      (n.factorial : ℝ) * ((a.val + 1).factorial : ℝ) *
        ((∑ k ∈ Finset.Icc (a.val + 2) e.1.2.val, ((k : ℝ) - 1) / (k.factorial : ℝ)) +
          if a.val < e.1.2.val then
            ((e.1.1.val : ℝ) + 1) / ((e.1.2.val + 1).factorial : ℝ)
          else 0) := by
  rw [romEntry_def, Nat.cast_add, Nat.cast_sum]
  conv_rhs => rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := by have := (Finset.mem_Icc.mp hk).2; have := e.1.2.isLt; omega
    have hk_ge : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hdvd : k.factorial ∣ n.factorial * (a.val + 1).factorial :=
      dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial hk_le) _
    have hkpos : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.cast_mul, Nat.cast_div hdvd hkpos, Nat.cast_mul, Nat.cast_sub hk_ge, Nat.cast_one]
    ring
  · split_ifs with hlt
    · have hdvd : (e.1.2.val + 1).factorial ∣ n.factorial * (a.val + 1).factorial :=
        dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial e.1.2.isLt) _
      have hjpos : ((e.1.2.val + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.cast_mul, Nat.cast_div hdvd hjpos, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
    · simp

private lemma fac_div_step {n b m : ℕ} (hmn : m + 1 ≤ n) :
    (n.factorial * b / (m + 1).factorial) * (m + 1) = n.factorial * b / m.factorial := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hmn
  have h1 : n.factorial * b / (m + 1).factorial = q * b := by
    rw [hq, mul_assoc, Nat.mul_div_right _ (Nat.factorial_pos _)]
  have h2 : n.factorial * b / m.factorial = q * b * (m + 1) := by
    rw [show n.factorial * b = m.factorial * (q * b * (m + 1)) by rw [hq, Nat.factorial_succ]; ring,
      Nat.mul_div_right _ (Nat.factorial_pos _)]
  rw [h1, h2]

private lemma fac_div_le_factorial {n a m : ℕ} (ham : a ≤ m) :
    n.factorial * a.factorial / m.factorial ≤ n.factorial :=
  Nat.div_le_of_le_mul (by
    rw [mul_comm m.factorial n.factorial]
    exact Nat.mul_le_mul_left n.factorial (Nat.factorial_le ham))

private lemma telescoping_rom_sum (n a j : ℕ) (haj : a < j) (hjn : j < n) :
    (∑ k ∈ Finset.Icc (a + 2) j, (n.factorial * (a + 1).factorial / k.factorial) * (k - 1)) =
      n.factorial - n.factorial * (a + 1).factorial / j.factorial := by
  obtain ⟨d, rfl⟩ : ∃ d, j = a + 1 + d := ⟨j - (a + 1), by omega⟩
  induction d with
  | zero =>
    have hempty : Finset.Icc (a + 2) (a + 1 + 0) = ∅ := by ext x; simp
    rw [hempty, Finset.sum_empty, Nat.mul_div_cancel _ (Nat.factorial_pos (a + 1)), Nat.sub_self]
  | succ d ih =>
    set m := a + 1 + d
    have hIcc : Finset.Icc (a + 2) (a + 1 + (d + 1)) = insert (m + 1) (Finset.Icc (a + 2) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, m]; omega
    have hnotmem : m + 1 ∉ Finset.Icc (a + 2) m := by simp [m]
    rw [hIcc, Finset.sum_insert hnotmem, ih (by omega) (by omega)]
    have hstep := fac_div_step (n := n) (b := (a + 1).factorial) (m := m) (by omega)
    have hle : n.factorial * (a + 1).factorial / m.factorial ≤ n.factorial :=
      fac_div_le_factorial (by omega)
    rw [← hstep] at hle
    rw [show a + 1 + (d + 1) = m + 1 by omega, show m + 1 - 1 = m by omega, ← hstep]
    generalize n.factorial * (a + 1).factorial / (m + 1).factorial = W at hle ⊢
    have hsplit : W * (m + 1) = W * m + W := by ring
    omega

/-- Closed-form identity for `romEntry`: `0` when `j ≤ a`, and
`n! - (n! (a + 1)! / (j + 1)!) (j - i)` when `a < j`. -/
theorem romEntry_eq_closed (n : ℕ) (a : Fin n) (e : TranspIndex n) :
    romEntry n a e = if a.val < e.1.2.val then
      n.factorial -
        (n.factorial * (a.val + 1).factorial / (e.1.2.val + 1).factorial) * (e.1.2.val - e.1.1.val)
    else 0 := by
  rw [romEntry_def]; split_ifs with hlt
  · rw [telescoping_rom_sum n a.val e.1.2.val hlt e.1.2.isLt]
    set j := e.1.2.val; set i := e.1.1.val
    have hstep := fac_div_step (n := n) (b := (a.val + 1).factorial) (m := j) e.1.2.isLt
    have hle : n.factorial * (a.val + 1).factorial / j.factorial ≤ n.factorial :=
      fac_div_le_factorial hlt
    have hij : i < j := e.2; rw [← hstep] at hle ⊢
    generalize n.factorial * (a.val + 1).factorial / (j + 1).factorial = W at hle ⊢
    have hsplit : W * (j + 1) = W * (j - i) + W * (i + 1) := by
      rw [show j + 1 = (j - i) + (i + 1) by omega, mul_add]
    omega
  · have hempty : Finset.Icc (a.val + 2) e.1.2.val = ∅ := by ext x; simp; omega
    rw [hempty, Finset.sum_empty, add_zero]

/-- Every ROM entry in the last row `a = Fin.last n` is `0`. -/
@[simp, grind =]
theorem romEntry_last_row (n : ℕ) (e : TranspIndex (n + 1)) :
    romEntry (n + 1) (Fin.last n) e = 0 := by
  rw [romEntry_eq_closed]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by have := e.1.2.isLt; rw [Fin.val_last]; omega)

/-- Cumulative-sum characterization: `romEntry` at column `c` equals the sum of `romTransWeight`
over all columns `≤ c`. -/
theorem romEntry_eq_sum_Iic (n : ℕ) (a : Fin n) (c : Fin (n.choose 2)) :
    romEntry n a (transpColOrderEquiv n c) =
      ∑ m ∈ Finset.Iic c, romTransWeight n a (transpColOrderEquiv n m) := by
  obtain ⟨k, hk⟩ := c
  induction k with
  | zero =>
    have hIic : Finset.Iic (⟨0, hk⟩ : Fin (n.choose 2)) = {⟨0, hk⟩} := by
      ext m; simp [Fin.le_iff_val_le_val, Fin.ext_iff]
    rw [hIic, Finset.sum_singleton]; set e0 := transpColOrderEquiv n ⟨0, hk⟩
    have hrk : (transpColRank e0).val = 0 := by
      change ((transpColOrderEquiv n).symm e0).val = 0; simp [e0]
    have hi0 : e0.1.1.val = 0 := by simp [transpColRank] at hrk; omega
    have hj1 : e0.1.2.val = 1 := by
      have hij : e0.1.1.val < e0.1.2.val := e0.2; by_contra hne
      have h2 : (2 : ℕ).choose 2 ≤ e0.1.2.val.choose 2 := Nat.choose_le_choose 2 (by omega)
      change 1 ≤ e0.1.2.val.choose 2 at h2; simp [transpColRank] at hrk; omega
    have hn2 : 2 ≤ n := by have hlt := e0.1.2.isLt; rw [hj1] at hlt; omega
    rw [romEntry_eq_closed, romTransWeight_def, hi0, hj1]; split_ifs with ha
    · rw [show a.val = 0 by omega]; obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hn2
      rw [hq]; change 2 * q - 2 * q * 1 / 2 * 1 = 2 * q * 1 / 2; omega
    · rfl
  | succ k ih =>
    have hk' : k < n.choose 2 := by omega
    let c₀ : Fin (n.choose 2) := ⟨k, hk'⟩; let c₁ : Fin (n.choose 2) := ⟨k + 1, hk⟩
    have hIic : Finset.Iic c₁ = insert c₁ (Finset.Iic c₀) := by
      ext m; simp [Fin.le_iff_val_le_val, Fin.ext_iff, c₀, c₁]; omega
    rw [hIic, Finset.sum_insert (by simp [Fin.le_iff_val_le_val, c₀, c₁]), ← ih hk']
    set e₀ := transpColOrderEquiv n c₀; set e₁ := transpColOrderEquiv n c₁
    have hr₀ : e₀.1.2.val.choose 2 + e₀.1.1.val = k := by
      change ((transpColOrderEquiv n).symm e₀).val = k; simp [e₀, c₀]
    have hr₁ : e₁.1.2.val.choose 2 + e₁.1.1.val = k + 1 := by
      change ((transpColOrderEquiv n).symm e₁).val = k + 1; simp [e₁, c₁]
    have hlt01 : TranspColLt e₀ e₁ := transpColOrderEquiv_lt_iff.mpr (by simp [Fin.lt_def, c₀, c₁])
    rw [romEntry_eq_closed n a e₁, romEntry_eq_closed n a e₀, romTransWeight_def n a e₁]
    rcases transpColLt_iff.mp hlt01 with hjlt | ⟨hjeq, _⟩
    · have hj_succ : e₁.1.2.val = e₀.1.2.val + 1 ∧ e₁.1.1.val = 0 ∧
          e₀.1.1.val + 1 = e₀.1.2.val := by
        have hs₀ := choose_two_succ e₀.1.2.val
        have hm : (e₀.1.2.val + 1).choose 2 ≤ e₁.1.2.val.choose 2 := Nat.choose_le_choose 2 hjlt
        have hi₀ : e₀.1.1.val < e₀.1.2.val := e₀.2
        have hje : e₁.1.2.val = e₀.1.2.val + 1 := by
          by_contra hne; have hs₁ := choose_two_succ (e₀.1.2.val + 1)
          have hm₂ : (e₀.1.2.val + 1 + 1).choose 2 ≤ e₁.1.2.val.choose 2 :=
            Nat.choose_le_choose 2 (by omega)
          omega
        exact ⟨hje, by omega, by omega⟩
      rcases hj_succ with ⟨hj1, hi1, hi0⟩
      split_ifs with ha1 ha0
      · set j₀ := e₀.1.2.val
        have hstep := fac_div_step (n := n) (b := (a.val + 1).factorial) (m := j₀ + 1)
          (by have := e₁.1.2.isLt; omega)
        have hle0 : n.factorial * (a.val + 1).factorial / (j₀ + 1).factorial ≤ n.factorial :=
          fac_div_le_factorial (by omega)
        rw [← hstep] at hle0
        rw [hj1, hi1, show j₀ + 1 - 0 = j₀ + 1 by omega, show j₀ - e₀.1.1.val = 1 by omega,
          mul_one, ← hstep]
        generalize n.factorial * (a.val + 1).factorial / (j₀ + 1 + 1).factorial = W at hle0 ⊢
        have hsplit : W * (j₀ + 1 + 1) = W * (j₀ + 1) + W := by ring
        omega
      · have ha_eq : a.val = e₀.1.2.val := by omega
        rw [hj1, hi1, ← ha_eq, show a.val + 1 - 0 = a.val + 1 by omega, add_zero]
        set m := a.val + 1
        have hW : (n.factorial * m.factorial / (m + 1).factorial) * (m + 1) = n.factorial :=
          (fac_div_step (n := n) (b := m.factorial) (m := m)
            (by have := e₁.1.2.isLt; omega)).trans (Nat.mul_div_cancel _ (Nat.factorial_pos m))
        generalize n.factorial * m.factorial / (m + 1).factorial = W at hW ⊢
        have hsplit : W * (m + 1) = W * m + W := by ring
        omega
      · omega
      · rfl
    · have hje : e₁.1.2.val = e₀.1.2.val := (congrArg Fin.val hjeq).symm
      have hie : e₁.1.1.val = e₀.1.1.val + 1 := by rw [hje] at hr₁; omega
      rw [hje, hie]; split_ifs with ha0
      · have hi_lt : e₀.1.1.val + 1 ≤ e₀.1.2.val := by have := e₁.2; omega
        have hstep := fac_div_step (n := n) (b := (a.val + 1).factorial) (m := e₀.1.2.val)
          e₀.1.2.isLt
        have hle_j : (n.factorial * (a.val + 1).factorial / (e₀.1.2.val + 1).factorial) *
            (e₀.1.2.val + 1) ≤ n.factorial := by rw [hstep]; exact fac_div_le_factorial ha0
        generalize n.factorial * (a.val + 1).factorial / (e₀.1.2.val + 1).factorial = W at hle_j ⊢
        have hW_le : W * (e₀.1.2.val - e₀.1.1.val) ≤ n.factorial :=
          le_trans (Nat.mul_le_mul_left W (by omega)) hle_j
        have hsub : W * (e₀.1.2.val - e₀.1.1.val) =
            W * (e₀.1.2.val - (e₀.1.1.val + 1)) + W := by
          rw [show e₀.1.2.val - e₀.1.1.val = (e₀.1.2.val - (e₀.1.1.val + 1)) + 1 by omega,
            mul_add, mul_one]
        omega
      · rfl

/-- Each row of the hardware ROM is nondecreasing across columns. -/
theorem romEntry_mono_col {n : ℕ} (a : Fin n) {c₁ c₂ : Fin (n.choose 2)} (hc : c₁ ≤ c₂) :
    romEntry n a (transpColOrderEquiv n c₁) ≤ romEntry n a (transpColOrderEquiv n c₂) := by
  rw [romEntry_eq_sum_Iic, romEntry_eq_sum_Iic]
  exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hc)

/-- Entry in the last column `⟨n.choose 2 - 1, _⟩` (`2 ≤ n`) equals `n! - (a + 1)!`. -/
theorem romEntry_last_col {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    have hpos : 0 < n.choose 2 := Nat.choose_pos hn
    romEntry n a (transpColOrderEquiv n ⟨n.choose 2 - 1, Nat.sub_lt hpos Nat.one_pos⟩) =
      n.factorial - (a.val + 1).factorial := by
  intro hpos
  let cLast : Fin (n.choose 2) := ⟨n.choose 2 - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let eLast : TranspIndex n := ⟨(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩), by simp [Fin.lt_def]; omega⟩
  have heq : transpColOrderEquiv n cLast = eLast := by
    apply (transpColOrderEquiv n).symm.injective; ext
    simp only [Equiv.symm_apply_apply, transpColOrderEquiv_symm_apply, transpColRank_val, cLast,
      eLast]
    have hs : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      exact choose_two_succ (n - 1)
    omega
  rw [heq, romEntry_eq_closed]; simp only [eLast]; split_ifs with ha
  · rw [show n - 1 + 1 = n by omega, show n - 1 - (n - 2) = 1 by omega, mul_one,
      Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]
  · rw [show a.val + 1 = n by have := a.isLt; omega, Nat.sub_self]

/-- Every ROM entry is strictly less than `n!`. -/
theorem romEntry_lt_factorial (n : ℕ) (a : Fin n) (e : TranspIndex n) :
    romEntry n a e < n.factorial := by
  rw [romEntry_eq_closed]; split_ifs with hlt
  · obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (e.1.2.isLt : e.1.2.val + 1 ≤ n)
    have hq_pos : 0 < q := by
      by_contra hq0; have hfac := Nat.factorial_pos n
      rw [hq, show q = 0 by omega, mul_zero] at hfac; omega
    have hdiv : n.factorial * (a.val + 1).factorial / (e.1.2.val + 1).factorial =
        q * (a.val + 1).factorial := by
      rw [hq, mul_assoc, Nat.mul_div_right _ (Nat.factorial_pos _)]
    rw [hdiv]; exact Nat.sub_lt (Nat.factorial_pos n)
      (Nat.mul_pos (Nat.mul_pos hq_pos (Nat.factorial_pos _)) (Nat.sub_pos_of_lt e.2))
  · exact Nat.factorial_pos n

/-- Expected `4 × 6` cumulative integer ROM table for `S_4`. -/
def s4ExpectedRom : List (List ℕ) :=
  [[12, 16, 20, 21, 22, 23], [0, 8, 16, 18, 20, 22], [0, 0, 0, 6, 12, 18], [0, 0, 0, 0, 0, 0]]

/-- Verification of the exact `4 × 6` `S_4` hardware ROM entries. -/
theorem romEntry_s4_table :
    (List.ofFn fun a : Fin 4 ↦ List.ofFn fun col : Fin (Nat.choose 4 2) ↦
      romEntry 4 a (transpColOrderEquiv 4 col)) = s4ExpectedRom := by decide

/-- Comparator output at state `s`, random input `r`, and column `col`: outputs `true` iff
`romEntry n s col < r`. -/
def romComparator (n : ℕ) (s : Fin n) (r : ℕ) (col : Fin (n.choose 2)) : Bool :=
  decide (romEntry n s (transpColOrderEquiv n col) < r)

/-- Definitional unfolding of `romComparator`. -/
theorem romComparator_def (n : ℕ) (s : Fin n) (r : ℕ) (col : Fin (n.choose 2)) :
    romComparator n s r col = decide (romEntry n s (transpColOrderEquiv n col) < r) := by rfl

@[simp, grind =]
theorem romComparator_eq_true_iff {n : ℕ} {s : Fin n} {r : ℕ} {col : Fin (n.choose 2)} :
    romComparator n s r col = true ↔ romEntry n s (transpColOrderEquiv n col) < r :=
  decide_eq_true_iff

@[simp, grind =]
theorem romComparator_eq_false_iff {n : ℕ} {s : Fin n} {r : ℕ} {col : Fin (n.choose 2)} :
    romComparator n s r col = false ↔ r ≤ romEntry n s (transpColOrderEquiv n col) := by
  rw [romComparator_def, decide_eq_false_iff_not, not_lt]

/-- First-false index encoder: scans columns `0, ..., n.choose 2 - 1` and returns the
transposition `e = (i, j)` of the first column whose comparator outputs `false`, or `none` when
all comparators output `true` (asserting the terminate signal). -/
def indexEncoder (n : ℕ) (s : Fin n) (r : ℕ) : Option (TranspIndex n) :=
  ((List.finRange (n.choose 2)).find? fun c ↦ !romComparator n s r c).map (transpColOrderEquiv n)

/-- Definitional unfolding of `indexEncoder`. -/
theorem indexEncoder_def (n : ℕ) (s : Fin n) (r : ℕ) :
    indexEncoder n s r = ((List.finRange (n.choose 2)).find? fun c ↦ !romComparator n s r c).map
      (transpColOrderEquiv n) := by rfl

/-- True dual-port RAM (DPRAM) swap of addresses `i` and `j` for `e = (i, j)`. -/
def dpramSwap {α : Type*} {n : ℕ} (ram : Fin n → α) (e : TranspIndex n) : Fin n → α :=
  ram ∘ transpToPerm e

/-- Definitional unfolding of `dpramSwap`. -/
theorem dpramSwap_def {α : Type*} {n : ℕ} (ram : Fin n → α) (e : TranspIndex n) :
    dpramSwap ram e = ram ∘ transpToPerm e := by rfl

@[simp, grind =]
theorem dpramSwap_apply_fst {α : Type*} {n : ℕ} (ram : Fin n → α) (e : TranspIndex n) :
    dpramSwap ram e e.1.1 = ram e.1.2 := by simp [dpramSwap]

@[simp, grind =]
theorem dpramSwap_apply_snd {α : Type*} {n : ℕ} (ram : Fin n → α) (e : TranspIndex n) :
    dpramSwap ram e e.1.2 = ram e.1.1 := by simp [dpramSwap]

/-- Single clock-round transition of the hardware shuffle circuit: if `indexEncoder` selects
`e = (i, j)`, swaps `ram[i]` and `ram[j]` in the DPRAM and advances the state to `some j`;
otherwise halts (`none`) with `ram` ready. -/
def hardwareStep {α : Type*} (n : ℕ) (s : Fin n) (ram : Fin n → α) (r : ℕ) :
    Option (Fin n) × (Fin n → α) :=
  match indexEncoder n s r with
  | some e => (some e.1.2, dpramSwap ram e)
  | none => (none, ram)

/-- Definitional unfolding of `hardwareStep`. -/
theorem hardwareStep_def {α : Type*} (n : ℕ) (s : Fin n) (ram : Fin n → α) (r : ℕ) :
    hardwareStep n s ram r =
      match indexEncoder n s r with
      | some e => (some e.1.2, dpramSwap ram e)
      | none => (none, ram) := by rfl

@[simp, grind =]
theorem hardwareStep_fst_eq_none_iff {α : Type*} {n : ℕ} {s : Fin n} {ram : Fin n → α} {r : ℕ} :
    (hardwareStep n s ram r).1 = none ↔ indexEncoder n s r = none := by
  rw [hardwareStep_def]; cases indexEncoder n s r <;> simp

/-- Because each ROM row is nondecreasing, termination (`indexEncoder n s r = none`) occurs iff
the last column's comparator outputs `true` (`2 ≤ n`). -/
theorem indexEncoder_eq_none_iff_last {n : ℕ} (hn : 2 ≤ n) (s : Fin n) (r : ℕ) :
    have hpos : 0 < n.choose 2 := Nat.choose_pos hn
    indexEncoder n s r = none ↔
      romComparator n s r ⟨n.choose 2 - 1, Nat.sub_lt hpos Nat.one_pos⟩ = true := by
  intro hpos
  let cLast : Fin (n.choose 2) := ⟨n.choose 2 - 1, Nat.sub_lt hpos Nat.one_pos⟩
  rw [indexEncoder_def, Option.map_eq_none_iff, List.find?_eq_none]
  simp only [List.mem_finRange, Bool.not_eq_true', Bool.not_eq_false, forall_true_left,
    romComparator_eq_true_iff]
  exact ⟨fun hall ↦ hall cLast, fun hlast col ↦
    lt_of_le_of_lt (romEntry_mono_col s (Fin.le_iff_val_le_val.mpr (by dsimp [cLast]; omega)))
      hlast⟩

private lemma find_finRange_eq_some_iff : ∀ {m : ℕ} (p : Fin m → Bool) (c : Fin m),
    (List.finRange m).find? p = some c ↔ p c = true ∧ ∀ j : Fin m, j < c → p j = false
  | 0, _, c => Fin.elim0 c
  | m + 1, p, c => by
    rw [List.finRange_succ, List.find?_cons]
    cases hp0 : p 0
    · rw [List.find?_map]
      refine Fin.cases (by simp [hp0]) (fun c' ↦ ?_) c
      have hmap : Option.map Fin.succ (List.find? (p ∘ Fin.succ) (List.finRange m)) =
          some c'.succ ↔ List.find? (p ∘ Fin.succ) (List.finRange m) = some c' := by
        simp [Option.map_eq_some_iff]
      rw [hmap, find_finRange_eq_some_iff (p ∘ Fin.succ) c']; dsimp only [Function.comp_apply]
      refine ⟨fun ⟨hpc', hall⟩ ↦ ⟨hpc', ?_⟩,
        fun ⟨hpc', hall⟩ ↦ ⟨hpc', fun j' hj' ↦ hall j'.succ (Fin.succ_lt_succ_iff.mpr hj')⟩⟩
      intro j; refine Fin.cases (fun _ ↦ hp0) (fun j' hj' ↦ hall j' (Fin.succ_lt_succ_iff.mp hj')) j
    · refine Fin.cases (by simp [hp0]) (fun c' ↦ ?_) c
      simp only [Option.some.injEq]
      refine ⟨fun h ↦ absurd h.symm (Fin.succ_ne_zero c'), fun ⟨_, hall⟩ ↦ ?_⟩
      have h0 := hall 0 (by simp [Fin.lt_def]); rw [hp0] at h0; cases h0

private lemma indexEncoder_eq_some_iff {n : ℕ} (s : Fin n) {r : ℕ} (hr : 1 ≤ r)
    (e : TranspIndex n) :
    indexEncoder n s r = some e ↔
      (∑ m ∈ Finset.Iio ((transpColOrderEquiv n).symm e),
          romTransWeight n s (transpColOrderEquiv n m)) < r ∧
        r ≤ ∑ m ∈ Finset.Iic ((transpColOrderEquiv n).symm e),
          romTransWeight n s (transpColOrderEquiv n m) := by
  set c := (transpColOrderEquiv n).symm e
  have he : transpColOrderEquiv n c = e := (transpColOrderEquiv n).apply_symm_apply e
  rw [indexEncoder_def, Option.map_eq_some_iff]
  have hEquiv : (∃ a, List.find? (fun col ↦ !romComparator n s r col)
        (List.finRange (n.choose 2)) = some a ∧ transpColOrderEquiv n a = e) ↔
      List.find? (fun col ↦ !romComparator n s r col) (List.finRange (n.choose 2)) = some c :=
    ⟨fun ⟨a, ha, hEq⟩ ↦ by
      rwa [show a = c from (transpColOrderEquiv n).injective (hEq.trans he.symm)] at ha,
      fun hc ↦ ⟨c, hc, he⟩⟩
  rw [hEquiv, find_finRange_eq_some_iff]
  have hp_true : ((!romComparator n s r c) = true) ↔
      r ≤ ∑ m ∈ Finset.Iic c, romTransWeight n s (transpColOrderEquiv n m) := by
    rw [← romEntry_eq_sum_Iic, ← romComparator_eq_false_iff]; cases romComparator n s r c <;> simp
  have hp_false : ∀ j : Fin (n.choose 2),
      ((!romComparator n s r j) = false) ↔ romEntry n s (transpColOrderEquiv n j) < r := fun j ↦ by
    rw [← romComparator_eq_true_iff]; cases romComparator n s r j <;> simp
  rw [hp_true]
  refine ⟨fun ⟨hle, hall⟩ ↦ ⟨?_, hle⟩, fun ⟨hprev, hle⟩ ↦ ⟨hle, fun j hj ↦ (hp_false j).mpr ?_⟩⟩
  · by_cases hc0 : c.val = 0
    · have hempty : Finset.Iio c = ∅ := by ext m; simp [Fin.lt_def, hc0]
      rw [hempty, Finset.sum_empty]; omega
    · let cPrev : Fin (n.choose 2) := ⟨c.val - 1, by omega⟩
      have hIio : Finset.Iio c = Finset.Iic cPrev := by
        ext m; simp only [Finset.mem_Iio, Finset.mem_Iic]
        rw [Fin.lt_def, Fin.le_iff_val_le_val]; dsimp [cPrev]; omega
      rw [hIio, ← romEntry_eq_sum_Iic]
      exact (hp_false cPrev).mp (hall cPrev (by rw [Fin.lt_def]; dsimp [cPrev]; omega))
  · have hsub : Finset.Iic j ⊆ Finset.Iio c := fun m hm ↦
      Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hm) hj)
    rw [romEntry_eq_sum_Iic]; exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) hprev

/-- Count of uniform inputs `r ∈ {1, ..., n!}` selecting transition `e = (i, j)` from state `s`:
equals `n! (s + 1)! / (j + 1)!` when `s < j`, and `0` when `j ≤ s`. -/
theorem card_indexEncoder_eq_some (n : ℕ) (s : Fin n) (e : TranspIndex n) :
    ((Finset.Icc 1 n.factorial).filter fun r ↦ indexEncoder n s r = some e).card =
      romTransWeight n s e := by
  set c := (transpColOrderEquiv n).symm e
  set prev := ∑ m ∈ Finset.Iio c, romTransWeight n s (transpColOrderEquiv n m)
  have hsum_Iic : (∑ m ∈ Finset.Iic c, romTransWeight n s (transpColOrderEquiv n m)) =
      prev + romTransWeight n s e := by
    have hIic : Finset.Iic c = insert c (Finset.Iio c) := by
      ext m; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
      rw [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.lt_def]; omega
    rw [hIic, Finset.sum_insert (by simp), (transpColOrderEquiv n).apply_symm_apply, add_comm]
  have hub : prev + romTransWeight n s e ≤ n.factorial := by
    rw [← hsum_Iic, ← romEntry_eq_sum_Iic, (transpColOrderEquiv n).apply_symm_apply]
    exact le_of_lt (romEntry_lt_factorial n s e)
  have hfilt : ((Finset.Icc 1 n.factorial).filter fun r ↦ indexEncoder n s r = some e) =
      Finset.Ioc prev (prev + romTransWeight n s e) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨hr1, _⟩, henc⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have ⟨h1, h2⟩ := (indexEncoder_eq_some_iff s hr1 e).mp henc
      rw [hsum_Iic] at h2; exact ⟨h1, h2⟩
    · have hr1 : 1 ≤ r := by omega
      exact ⟨⟨hr1, by omega⟩, (indexEncoder_eq_some_iff s hr1 e).mpr ⟨h1, by rwa [hsum_Iic]⟩⟩
  rw [hfilt, Nat.card_Ioc, add_tsub_cancel_left]

/-- Exact uniform probability `(s + 1)! / (j + 1)!` of selecting transition `e = (i, j)` (`s < j`)
from state `s` as `r` varies uniformly over `{1, ..., n!}`. -/
theorem prob_indexEncoder_eq_some (n : ℕ) (s : Fin n) (e : TranspIndex n)
    (hsj : s.val < e.1.2.val) :
    (((Finset.Icc 1 n.factorial).filter fun r ↦ indexEncoder n s r = some e).card : ℝ) /
        (n.factorial : ℝ) = ((s.val + 1).factorial : ℝ) / ((e.1.2.val + 1).factorial : ℝ) := by
  rw [card_indexEncoder_eq_some, romTransWeight_of_lt hsj]
  have hdvd : (e.1.2.val + 1).factorial ∣ n.factorial * (s.val + 1).factorial :=
    dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial e.1.2.isLt) _
  have hne_j : ((e.1.2.val + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.cast_div hdvd hne_j, Nat.cast_mul]; field_simp

/-- Count of uniform inputs `r ∈ {1, ..., n!}` triggering termination (`indexEncoder n s r = none`)
at state `s` equals `(s + 1)!`. -/
theorem card_indexEncoder_eq_none (n : ℕ) (s : Fin n) :
    ((Finset.Icc 1 n.factorial).filter fun r ↦ indexEncoder n s r = none).card =
      (s.val + 1).factorial := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt s.isLt
  by_cases hn2 : 2 ≤ n
  · have hle_fac : (s.val + 1).factorial ≤ n.factorial := Nat.factorial_le s.isLt
    have hfilt : ((Finset.Icc 1 n.factorial).filter fun r ↦ indexEncoder n s r = none) =
        Finset.Ioc (n.factorial - (s.val + 1).factorial) n.factorial := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
        indexEncoder_eq_none_iff_last hn2 s r, romComparator_eq_true_iff, romEntry_last_col hn2 s]
      have hpos_fac : 0 < (s.val + 1).factorial := Nat.factorial_pos (s.val + 1)
      omega
    rw [hfilt, Nat.card_Ioc]; omega
  · have hn_eq : n = 1 := by omega
    subst hn_eq; rw [Fin.eq_zero s]; decide

/-- Exact uniform probability `(s + 1)! / n!` of halting at state `s` as `r` varies uniformly over
`{1, ..., n!}`. -/
theorem prob_indexEncoder_eq_none (n : ℕ) (s : Fin n) :
    (((Finset.Icc 1 n.factorial).filter fun r ↦ indexEncoder n s r = none).card : ℝ) /
        (n.factorial : ℝ) = ((s.val + 1).factorial : ℝ) / (n.factorial : ℝ) := by
  rw [card_indexEncoder_eq_none]

/-- Variant encoder selecting the first column where `romComparator` outputs `true` (`s[k] < r`),
formalizing the literal strict-greater prose restatement for comparison with `indexEncoder`. -/
def indexEncoderStrictGt (n : ℕ) (s : Fin n) (r : ℕ) : Option (TranspIndex n) :=
  ((List.finRange (n.choose 2)).find? fun c ↦ romComparator n s r c).map (transpColOrderEquiv n)

/-- Definitional unfolding of `indexEncoderStrictGt`. -/
theorem indexEncoderStrictGt_def (n : ℕ) (s : Fin n) (r : ℕ) :
    indexEncoderStrictGt n s r = ((List.finRange (n.choose 2)).find? fun c ↦
      romComparator n s r c).map (transpColOrderEquiv n) := by rfl

/-- Counterexample on `S_4` at initial state `s = 0` showing that `indexEncoderStrictGt` conflicts
with the all-columns-greater termination condition at `r = 24` (`s[k] < 24` for every column, yet
`indexEncoderStrictGt 4 0 24 ≠ none`) and halts on `12` of the `24` inputs in `{1, ..., 4!}`
instead of `1`. -/
theorem indexEncoderStrictGt_s4_counterexample :
    (24 ∈ Finset.Icc 1 (Nat.factorial 4) ∧
      (∀ col : Fin (Nat.choose 4 2), romEntry 4 0 (transpColOrderEquiv 4 col) < 24) ∧
      indexEncoder 4 0 24 = none ∧
      indexEncoderStrictGt 4 0 24 = some ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩ ∧
      indexEncoderStrictGt 4 0 24 ≠ none) ∧
      ((Finset.Icc 1 (Nat.factorial 4)).filter fun r ↦ indexEncoderStrictGt 4 0 r = none).card =
        12 := by
  decide

end HardwareDesign

end Papers.arxiv_2311_16347
