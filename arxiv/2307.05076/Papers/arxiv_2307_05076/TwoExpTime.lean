module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.Alternation.DeterministicTime
import CslibFrontier.Computability.Complexity.Classes.Alternation.TimeInSpace
import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Complexity.Classes.Constructible.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Doubly Exponential Time (`2EXPTIME`) and Alternating Exponential Space (`AEXPSPACE`)

Defines the complexity classes `TwoEXP` (`2EXPTIME = ⋃_k DTIME(2^(2^(n^k)))`) and `AEXPSPACE`
(`⋃_k ASPACE(2^(n^k))`), together with `TwoEXPHard` and `TwoEXPComplete` under polynomial-time
many-one reductions, built directly on `Cslib.Complexity` and `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2307_05076.TwoEXP`: deterministic doubly exponential time `2EXPTIME`.
* `Papers.arxiv_2307_05076.AEXPSPACE`: alternating exponential space `AEXPSPACE`.
* `Papers.arxiv_2307_05076.TwoEXPHard`, `Papers.arxiv_2307_05076.TwoEXPComplete`:
  `2EXPTIME`-hardness and `2EXPTIME`-completeness under polynomial-time many-one reductions.

## Main results

* `Papers.arxiv_2307_05076.TwoEXP_eq_AEXPSPACE`: Chandra–Kozen–Stockmeyer identity
  `2EXPTIME = AEXPSPACE`.
* `Papers.arxiv_2307_05076.polyTimeReducible_mem_TwoEXP`: `TwoEXP` is closed under
  polynomial-time many-one reductions.
* `Papers.arxiv_2307_05076.setOf_mem_TwoEXP_of_computableInPolyTime_doublePad`: double-padding
  bridge turning any polynomial-time decider on `(a, 2^(2^(L a)))` (with unary budget) into
  membership in `TwoEXP`.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing Turing.MultiTapeTM Filter

public section

/-- Deterministic doubly exponential time `2EXPTIME = ⋃_k DTIME(2^(2^(n^k)))` relative to binary
encoding `enc`. -/
def TwoEXP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, DTIME enc fun n => 2 ^ (2 ^ (n ^ k))

/-- Alternating exponential space `AEXPSPACE = ⋃_k ASPACE(2^(n^k))` relative to binary encoding
`enc`. -/
def AEXPSPACE {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, ASPACE enc fun n => 2 ^ (n ^ k)

/-- `2EXPTIME`-hardness under polynomial-time many-one reductions. -/
def TwoEXPHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeHard @TwoEXP encB B

/-- `2EXPTIME`-completeness under polynomial-time many-one reductions. -/
def TwoEXPComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeComplete @TwoEXP encB B

theorem mem_TwoEXP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ TwoEXP enc ↔ ∃ k : ℕ, A ∈ DTIME enc fun n => 2 ^ (2 ^ (n ^ k)) := by
  unfold TwoEXP; exact Set.mem_iUnion

theorem mem_AEXPSPACE_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ AEXPSPACE enc ↔ ∃ k : ℕ, A ∈ ASPACE enc fun n => 2 ^ (n ^ k) := by
  unfold AEXPSPACE; exact Set.mem_iUnion

theorem twoEXPHard_iff {β : Type} {encB : β ↪ List Bool} {B : Set β} :
    TwoEXPHard encB B ↔
      ∀ (α : Type) (encA : α ↪ List Bool) (A : Set α),
        A ∈ TwoEXP encA → PolyTimeReducible encA encB A B := by
  unfold TwoEXPHard; rfl

theorem twoEXPComplete_iff {β : Type} {encB : β ↪ List Bool} {B : Set β} :
    TwoEXPComplete encB B ↔ B ∈ TwoEXP encB ∧ TwoEXPHard encB B := by
  unfold TwoEXPComplete TwoEXPHard; rfl

theorem TwoEXPHard.trans {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hA : TwoEXPHard encA A)
    (hAB : PolyTimeReducible encA encB A B) : TwoEXPHard encB B :=
  PolyTimeHard.trans hA hAB

/-- Any problem decided within deterministic time `2^(2^(h n))` for a polynomially bounded `h`
belongs to `TwoEXP`. -/
theorem DTIME_two_pow_two_pow_subset_TwoEXP {α : Type} {enc : α ↪ List Bool} {h : ℕ → ℕ}
    (hh : Cslib.PolynomiallyBounded h) :
    DTIME enc (fun n => 2 ^ (2 ^ h n)) ⊆ TwoEXP enc := fun _ hA =>
  let ⟨k, hk⟩ := hh
  mem_TwoEXP_iff.mpr ⟨k, DTIME_mono_of_eventually_le
    (hk.mono fun _ hn => Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) hn)) hA⟩

/-- `TwoEXP` is closed under polynomial-time many-one reductions. -/
theorem polyTimeReducible_mem_TwoEXP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hAB : PolyTimeReducible encA encB A B) (hB : B ∈ TwoEXP encB) :
    A ∈ TwoEXP encA := by
  obtain ⟨f, hf, hred⟩ := hAB
  obtain ⟨k, hk⟩ := mem_TwoEXP_iff.mp hB
  obtain ⟨T, S, hT, -, hfO⟩ := hf.exists_computableInO
  obtain ⟨c, d, hcd⟩ := (hT.add hf.polyBounded_length).exists_le
  have hpre : f ⁻¹' B ∈ DTIME encA
      (fun n => c * (n + 1) ^ d + 2 ^ (2 ^ ((c * (n + 1) ^ d) ^ k))) := by
    refine preimage_mem_DTIME (C := 1) hk hfO fun a => ?_
    have hca := hcd a
    have hpow : 2 ^ (2 ^ ((encB (f a)).length ^ k)) ≤
        2 ^ (2 ^ ((c * ((encA a).length + 1) ^ d) ^ k)) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (by omega) k))
    omega
  have hA_eq : A = f ⁻¹' B := Set.ext hred
  rw [hA_eq]
  refine DTIME_two_pow_two_pow_subset_TwoEXP
    (h := fun n => c * (n + 1) ^ d + (c * (n + 1) ^ d) ^ k + 1) (by fun_prop)
    (DTIME_mono (fun n => ?_) hpre)
  set M := c * (n + 1) ^ d + (c * (n + 1) ^ d) ^ k
  have h1 : c * (n + 1) ^ d ≤ 2 ^ (2 ^ M) :=
    ((Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le).trans Nat.lt_two_pow_self.le
  have h2 : 2 ^ (2 ^ ((c * (n + 1) ^ d) ^ k)) ≤ 2 ^ (2 ^ M) :=
    Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  have h3 : 2 ^ M + 1 ≤ 2 ^ (M + 1) := by
    rw [pow_succ']
    have hpos : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    omega
  calc c * (n + 1) ^ d + 2 ^ (2 ^ ((c * (n + 1) ^ d) ^ k))
      ≤ 2 ^ (2 ^ M) + 2 ^ (2 ^ M) := Nat.add_le_add h1 h2
    _ = 2 ^ (2 ^ M + 1) := by rw [← two_mul, pow_succ']
    _ ≤ 2 ^ (2 ^ (M + 1)) := Nat.pow_le_pow_right (by norm_num) h3

/-- **Chandra–Kozen–Stockmeyer characterization**: `2EXPTIME = AEXPSPACE`. -/
theorem TwoEXP_eq_AEXPSPACE {α : Type} (enc : α ↪ List Bool) :
    TwoEXP enc = AEXPSPACE enc := by
  ext A
  constructor
  · intro hA
    obtain ⟨k, hk⟩ := mem_TwoEXP_iff.mp hA
    let s : ℕ → ℕ := fun n => 2 ^ ((n + 1) ^ (k + 1))
    have hs_tc : TimeConstructible s := by
      have hbase := (timeConstructible_succ_pow (k + 1)).two_pow_div (k := 1) (by omega)
      simpa [s] using hbase
    have hs_sc : SpaceConstructible s := hs_tc.spaceConstructible
    have hlog : ∀ n, Nat.log2 n ≤ s n := by
      intro n
      have h1 : Nat.log2 n ≤ n := Nat.log2_le_self n
      have h2 : n ≤ (n + 1) ^ (k + 1) :=
        (Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1))
      exact (h1.trans h2).trans Nat.lt_two_pow_self.le
    have hpow_le : ∀ n, 2 ^ (2 ^ (n ^ k)) ≤ 2 ^ (1 * s n) := by
      intro n
      rw [one_mul]
      refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
      calc n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
        _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)
    have hASP : A ∈ ASPACE enc s :=
      DTIME_two_pow_mul_subset_ASPACE_of_spaceConstructible hs_sc hlog 1
        (DTIME_mono hpow_le hk)
    refine mem_AEXPSPACE_iff.mpr ⟨k + 2, ASPACE_mono_of_eventually_le ?_ hASP⟩
    filter_upwards [eventually_ge_atTop (max 2 (2 ^ (k + 1)))] with n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hnp : 2 ^ (k + 1) ≤ n := (le_max_right _ _).trans hn
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc (n + 1) ^ (k + 1)
        ≤ (2 * n) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
      _ = 2 ^ (k + 1) * n ^ (k + 1) := Nat.mul_pow 2 n (k + 1)
      _ ≤ n * n ^ (k + 1) := Nat.mul_le_mul_right _ hnp
      _ = n ^ (k + 2) := by ring
  · intro hA
    obtain ⟨k, hk⟩ := mem_AEXPSPACE_iff.mp hA
    obtain ⟨c, hc⟩ := exists_mem_DTIME_of_mem_ASPACE hk
    refine DTIME_two_pow_two_pow_subset_TwoEXP (h := fun n => (n + 1) ^ (k + 1) + c + 3)
      (by fun_prop) (DTIME_mono (fun n => ?_) hc)
    refine Nat.pow_le_pow_right (by norm_num) ?_
    set E := (n + 1) ^ (k + 1)
    have hlog : Nat.log2 n ≤ 2 ^ E := by
      have h1 : Nat.log2 n ≤ n := Nat.log2_le_self n
      have h2 : n ≤ E := (Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1))
      exact (h1.trans h2).trans Nat.lt_two_pow_self.le
    have hnk : 2 ^ (n ^ k) ≤ 2 ^ E := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
        _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)
    have h1 : (1 : ℕ) ≤ 2 ^ E := Nat.one_le_two_pow
    have hc_le : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    calc c * (Nat.log2 n + 2 ^ (n ^ k) + 1)
        ≤ 2 ^ c * (2 ^ E + 2 ^ E + 2 ^ E) := Nat.mul_le_mul hc_le (by omega)
      _ ≤ 2 ^ c * (8 * 2 ^ E) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (E + c + 3) := by rw [pow_add, pow_add]; ring

/-- **Double-exponential unary padding**: if `L : α → ℕ` is computable in unary in polynomial time
and `Ψ : α × ℕ → Bool` is computable in polynomial time (with the second argument in unary), then
`{a | Ψ (a, 2^(2^(L a))) = true} ∈ TwoEXP enc`. -/
theorem setOf_mem_TwoEXP_of_computableInPolyTime_doublePad {α : Type} {enc : α ↪ List Bool}
    {L : α → ℕ} {Ψ : α × ℕ → Bool}
    (hL : ComputableInPolyTime L enc encUnary)
    (hΨ : ComputableInPolyTime Ψ (encPair enc encUnary) encBool) :
    {a : α | Ψ (a, 2 ^ (2 ^ L a)) = true} ∈ TwoEXP enc := by
  obtain ⟨TL, SL, hTL, hSL, hLO⟩ := hL.exists_computableInO
  obtain ⟨TΨ, SΨ, hTΨ, -, hΨO⟩ := hΨ.exists_computableInO
  obtain ⟨cL, dL, hLlen⟩ := hL.polyBounded_length.exists_le
  obtain ⟨c₁, d₁, hTLle⟩ := hTL.exists_le
  obtain ⟨c₂, d₂, hTΨle⟩ := hTΨ.exists_le
  have h1 : ComputableInO (fun a => 2 ^ L a) enc encUnary
      (fun a => TL a + (L a + 1) * 2 ^ L a)
      (fun a => SL a + 2 ^ L a) :=
    ComputableInO.unary_two_pow.comp hLO
  have h2 : ComputableInO (fun a => 2 ^ (2 ^ L a)) enc encUnary
      (fun a => (TL a + (L a + 1) * 2 ^ L a) + (2 ^ L a + 1) * 2 ^ (2 ^ L a))
      (fun a => (SL a + 2 ^ L a) + 2 ^ (2 ^ L a)) :=
    ComputableInO.unary_two_pow.comp h1
  have hpair :=
    (ComputableInO.of_eq (f := fun a : α => a) (encMid := enc) fun _ => rfl).prod h2
  have hcomp := hΨO.comp hpair
  let E : ℕ → ℕ := fun n => cL * (n + 1) ^ dL + n + 1
  let H : ℕ → ℕ := fun n => E n + d₂ + d₁ + c₁ + c₂ + 6
  have hH_poly : Cslib.PolynomiallyBounded H := by
    unfold H E
    fun_prop
  refine DTIME_two_pow_two_pow_subset_TwoEXP hH_poly ?_
  refine setOf_mem_DTIME_of_computableInO hcomp fun a => ?_
  set n := (enc a).length
  have hLa : L a ≤ E n := by
    have hlen : (encUnary (L a)).length ≤ cL * (n + 1) ^ dL := hLlen a
    simp only [encUnary_apply, List.length_replicate] at hlen
    dsimp only [E]
    omega
  set M := 2 ^ E n
  have h2L : 2 ^ L a ≤ M := Nat.pow_le_pow_right (by norm_num) hLa
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have h22L : 2 ^ (2 ^ L a) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h2L
  have hnM : n + 1 ≤ M := by
    have h1 : n + 1 ≤ E n := by dsimp only [E]; omega
    exact h1.trans Nat.lt_two_pow_self.le
  have hTL_le : TL a ≤ c₁ * M ^ d₁ :=
    (hTLle a).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hnM d₁))
  have hpair_len : (encPair enc encUnary (a, 2 ^ (2 ^ L a))).length + 1 ≤ 4 * 2 ^ M := by
    rw [length_encPair, encUnary_apply, List.length_replicate]
    change 2 * n + 1 + 2 ^ (2 ^ L a) + 1 ≤ 4 * 2 ^ M
    have hn2M : n ≤ 2 ^ M := (Nat.le_trans (Nat.le_succ n) hnM).trans Nat.lt_two_pow_self.le
    have h2_le : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM1
    omega
  have hTΨ_le : TΨ (a, 2 ^ (2 ^ L a)) ≤ c₂ * (4 * 2 ^ M) ^ d₂ :=
    (hTΨle (a, 2 ^ (2 ^ L a))).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hpair_len d₂))
  have hterm0 : n ≤ 2 ^ M := (Nat.le_trans (Nat.le_succ n) hnM).trans Nat.lt_two_pow_self.le
  have hterm1 : (L a + 1) * 2 ^ L a ≤ M * M := by
    have hL1 : L a + 1 ≤ M := by
      have hle : L a + 1 ≤ E n + 1 := by omega
      exact (Nat.le_of_lt_succ (Nat.succ_lt_succ (hLa.trans_lt Nat.lt_two_pow_self)))
    exact Nat.mul_le_mul hL1 h2L
  have hterm2 : (2 ^ L a + 1) * 2 ^ (2 ^ L a) ≤ (2 * M) * 2 ^ M :=
    Nat.mul_le_mul (by omega) h22L
  have hM_le_pow : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  have hpowM : ∀ e : ℕ, M ^ e ≤ (2 ^ M) ^ e := fun e => Nat.pow_le_pow_left hM_le_pow e
  have h4pow : (4 * 2 ^ M) ^ d₂ = 2 ^ (2 * d₂ + M * d₂) := by
    rw [Nat.mul_pow, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_add]
  have hbound : n + (TL a + (L a + 1) * 2 ^ L a + (2 ^ L a + 1) * 2 ^ (2 ^ L a)) +
      TΨ (a, 2 ^ (2 ^ L a)) ≤ 2 ^ (2 ^ H n) := by
    have hExp : 2 ^ H n = 2 ^ (d₂ + d₁ + c₁ + c₂ + 6) * M := by
      dsimp only [H, M]
      rw [pow_add]
      ring
    have hBig : 4 + c₁ + c₂ + 2 * d₂ + d₁ * M + M * d₂ + 2 * M + 4 ≤ 2 ^ H n := by
      rw [hExp]
      have h2pow : 8 + c₁ + c₂ + 2 * d₂ + d₁ + d₂ + 2 ≤ 2 ^ (d₂ + d₁ + c₁ + c₂ + 6) := by
        have h1 : d₂ + d₁ + c₁ + c₂ + 6 ≥ 6 := by omega
        have h3 : 4 * (d₂ + d₁ + c₁ + c₂ + 6) ≤ 2 ^ (d₂ + d₁ + c₁ + c₂ + 6) := by
          have : ∀ m ≥ 6, 4 * m ≤ 2 ^ m := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [pow_succ']; omega
          exact this _ h1
        omega
      have hmul : (8 + c₁ + c₂ + 2 * d₂ + d₁ + d₂ + 2) * M ≤
          2 ^ (d₂ + d₁ + c₁ + c₂ + 6) * M := Nat.mul_le_mul_right M h2pow
      have hlin : 4 + c₁ + c₂ + 2 * d₂ + d₁ * M + M * d₂ + 2 * M + 4 ≤
          (8 + c₁ + c₂ + 2 * d₂ + d₁ + d₂ + 2) * M := by
        have h4 : 4 + c₁ + c₂ + 2 * d₂ + 4 ≤ (8 + c₁ + c₂ + 2 * d₂) * M := by
          nlinarith
        nlinarith
      exact hlin.trans hmul
    set K := 2 ^ H n
    have hK_ge : 4 + c₁ + c₂ + 2 * d₂ + d₁ * M + M * d₂ + 2 * M + 4 ≤ K := hBig
    have h0' : n ≤ 2 ^ (K - 3) :=
      hterm0.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1' : TL a ≤ 2 ^ (K - 3) := by
      have hc1 : c₁ ≤ 2 ^ c₁ := Nat.lt_two_pow_self.le
      calc TL a ≤ c₁ * M ^ d₁ := hTL_le
        _ ≤ 2 ^ c₁ * (2 ^ M) ^ d₁ := Nat.mul_le_mul hc1 (hpowM d₁)
        _ = 2 ^ (c₁ + M * d₁) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (K - 3) := Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm M d₁]; omega)
    have h2' : (L a + 1) * 2 ^ L a ≤ 2 ^ (K - 3) := by
      calc (L a + 1) * 2 ^ L a ≤ M * M := hterm1
        _ ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul hM_le_pow hM_le_pow
        _ = 2 ^ (M + M) := by rw [← pow_add]
        _ ≤ 2 ^ (K - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3' : (2 ^ L a + 1) * 2 ^ (2 ^ L a) ≤ 2 ^ (K - 3) := by
      calc (2 ^ L a + 1) * 2 ^ (2 ^ L a) ≤ (2 * M) * 2 ^ M := hterm2
        _ ≤ (2 * 2 ^ M) * 2 ^ M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM_le_pow)
        _ = 2 ^ (1 + M + M) := by rw [pow_add, pow_add, pow_one]
        _ ≤ 2 ^ (K - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4' : TΨ (a, 2 ^ (2 ^ L a)) ≤ 2 ^ (K - 3) := by
      have hc2 : c₂ ≤ 2 ^ c₂ := Nat.lt_two_pow_self.le
      calc TΨ (a, 2 ^ (2 ^ L a)) ≤ c₂ * (4 * 2 ^ M) ^ d₂ := hTΨ_le
        _ = c₂ * 2 ^ (2 * d₂ + M * d₂) := by rw [h4pow]
        _ ≤ 2 ^ c₂ * 2 ^ (2 * d₂ + M * d₂) := Nat.mul_le_mul_right _ hc2
        _ = 2 ^ (c₂ + (2 * d₂ + M * d₂)) := by rw [← pow_add]
        _ ≤ 2 ^ (K - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsum : n + (TL a + (L a + 1) * 2 ^ L a + (2 ^ L a + 1) * 2 ^ (2 ^ L a)) +
        TΨ (a, 2 ^ (2 ^ L a)) ≤ 8 * 2 ^ (K - 3) := by omega
    have h8 : 8 * 2 ^ (K - 3) = 2 ^ K := by
      have hK3 : 3 ≤ K := by omega
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, show 3 + (K - 3) = K by omega]
    exact hsum.trans_eq h8
  exact hbound

end

end Papers.arxiv_2307_05076
