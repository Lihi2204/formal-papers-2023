module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MarginalInfoBounds
public import Papers.arxiv_2312_03076.RoundSim
public import Papers.arxiv_2312_03076.SendFin
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Finite-PMF Threshold Coupling, Pairwise-Independent Hashing, and Rejection Stage

Shared Step-3 simulation primitives used across `SimGeneral`, `SimBoundedRound`, `SimExternal`, and
`SimBraverman`:

* `exists_exact_threshold_pmf`: given any finite family of thresholds `t : α → ℝ` in `[0, 1]`,
  constructs an exact finite `PMF` coupling with `Pr[accept a] = t a` and
  `Pr[accept a ≠ accept b] = |t a - t b|` (zero quantization error).
* `evalHash`, `hashProb_eq`, `hashCollision_le`: exact pairwise-independent finite hash family
  `Fin (2 * B + 1) → Fin H` covering integer range `[-B, B]`.
* `protoAdvDist_of_abort_protocol`: exact advantage formula for a public-coin protocol that outputs
  an independent uniform random bit upon abort.
* `candZ`, `candZ_card_le`, `reject_prob_Q_on_S`, `reject_prob_Z_on_S`, `reject_prob_Z_on_Sc`,
  `expect_signAdv_eq`: shared rejection-sampling + hashing analysis of Steps 5–6 in Sections 6–9.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimReject

/-! ### Exact finite-PMF threshold coupling -/

/-- Exact finite-`PMF` threshold coupling: for any finite family of thresholds `t : α → ℝ` with
`0 ≤ t a ≤ 1`, there exists a finite `PMF` `(Ω, ν)` and `accept : α → Ω → Bool` such that
`Pr[accept a] = t a` and `Pr[accept a ≠ accept b] = |t a - t b|` for all `a, b : α`. -/
theorem exists_exact_threshold_pmf {α : Type*} [Finite α] (t : α → ℝ)
    (ht : ∀ a, 0 ≤ t a ∧ t a ≤ 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (ν : PMF Ω) (accept : α → Ω → Bool),
      (∀ a, ∑ ω : Ω, (if accept a ω then (ν ω).toReal else 0) = t a) ∧
      (∀ a b, ∑ ω : Ω, (if accept a ω ≠ accept b ω then (ν ω).toReal else 0) = |t a - t b|) := by
  classical
  have := Fintype.ofFinite α
  let S : Finset ℝ := insert 0 (insert 1 (Finset.univ.image t))
  let L : List ℝ := S.sort (· ≤ ·)
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hmemL : ∀ x : ℝ, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hnodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hstrict : L.Pairwise (· < ·) := by
    unfold List.Nodup at hnodup
    rw [List.pairwise_iff_getElem] at hsorted hnodup ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hsorted i j hi hj hij) (hnodup i j hi hj hij)
  have hlen : 2 ≤ L.length := by
    have hcard : 2 ≤ S.card := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h0S
        · exact h1S
      calc
        2 = ({0, 1} : Finset ℝ).card := by rw [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)]
        _ ≤ S.card := Finset.card_le_card hsub
    simpa [L, Finset.length_sort] using hcard
  have hS_bounds : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨a, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ht a
  have hL0 : L[0]'(by omega) = 0 := by
    have h0L : (0 : ℝ) ∈ L := (hmemL 0).mpr h0S
    obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp h0L
    have h0_le : (0 : ℝ) ≤ L[0]'(by omega) :=
      (hS_bounds (L[0]'(by omega)) ((hmemL _).mp (List.getElem_mem (by omega)))).1
    by_cases hj0 : j = 0
    · subst hj0; exact hLj
    · have hlt : L[0]'(by omega) < L[j]'hj :=
        (List.pairwise_iff_getElem.mp hstrict) 0 j (by omega) hj (by omega)
      linarith
  have hLN : L[L.length - 1]'(by omega) = 1 := by
    have h1L : (1 : ℝ) ∈ L := (hmemL 1).mpr h1S
    obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp h1L
    have h_le1 : L[L.length - 1]'(by omega) ≤ 1 :=
      (hS_bounds _ ((hmemL _).mp (List.getElem_mem _))).2
    by_cases hjN : j = L.length - 1
    · subst hjN; exact hLj
    · have hlt : L[j]'hj < L[L.length - 1]'(by omega) :=
        (List.pairwise_iff_getElem.mp hstrict) j (L.length - 1) hj (by omega) (by omega)
      linarith
  set N : ℕ := L.length - 1
  have hN_pos : 0 < N := by omega
  let w : Fin N → ℝ := fun k => L[k.val + 1]'(by omega) - L[k.val]'(by omega)
  have hw_nn : ∀ k : Fin N, 0 ≤ w k := fun k => by
    dsimp [w]
    have hlt := (List.pairwise_iff_getElem.mp hstrict) k.val (k.val + 1) (by omega) (by omega)
      (by omega)
    linarith
  have htele : ∀ (m : ℕ) (hm : m ≤ N),
      (∑ k : Fin N, if k.val < m then w k else 0) = L[m]'(by omega) - L[0]'(by omega) := by
    intro m
    induction m with
    | zero =>
      intro _; simp
    | succ m ih =>
      intro hm
      have hsplit : (∑ k : Fin N, if k.val < m + 1 then w k else 0) =
          (∑ k : Fin N, if k.val < m then w k else 0) + w ⟨m, by omega⟩ := by
        let km : Fin N := ⟨m, by omega⟩
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ km),
          ← Finset.sum_erase_add Finset.univ (fun k : Fin N => if k.val < m then w k else 0)
            (Finset.mem_univ km)]
        simp only [km, lt_irrefl, ↓reduceIte, Nat.lt_succ_self, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k.val ≠ m := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have : (k.val < m + 1) ↔ (k.val < m) := by omega
        simp [this]
      rw [hsplit, ih (by omega)]
      dsimp [w]; ring
  have hw_sum : ∑ k : Fin N, w k = 1 := by
    have h := htele N le_rfl
    have hall : ∀ k : Fin N, k.val < N := fun k => k.isLt
    simp only [hall, ↓reduceIte] at h
    rw [h, hLN, hL0, sub_zero]
  let ν : PMF (Fin N) := PMF.ofFintype (fun k => ENNReal.ofReal (w k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw_nn k), hw_sum, ENNReal.ofReal_one])
  have hν_toReal : ∀ k : Fin N, (ν k).toReal = w k := fun k => by
    dsimp only [ν]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn k)]
  let accept : α → Fin N → Bool := fun a k => decide (L[k.val + 1]'(by omega) ≤ t a)
  have hidx : ∀ a : α, ∃ j : ℕ, ∃ hj : j < L.length, L[j]'hj = t a := fun a =>
    List.mem_iff_getElem.mp ((hmemL (t a)).mpr (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ a)))))
  have hacc_iff : ∀ (a : α) (j : ℕ) (hj : j < L.length), L[j]'hj = t a →
      ∀ k : Fin N, accept a k = true ↔ k.val < j := by
    intro a j hj hLj k
    simp only [accept, decide_eq_true_eq, ← hLj]
    constructor
    · intro hle
      by_contra hnot
      have hlt : j < k.val + 1 := by omega
      have := (List.pairwise_iff_getElem.mp hstrict) j (k.val + 1) hj (by omega) hlt
      linarith
    · intro hlt
      by_cases heq : k.val + 1 = j
      · simp [heq]
      · exact ((List.pairwise_iff_getElem.mp hstrict) (k.val + 1) j (by omega) hj (by omega)).le
  refine ⟨Fin N, inferInstance, ν, accept, ?_, ?_⟩
  · intro a
    obtain ⟨j, hj, hLj⟩ := hidx a
    simp_rw [hν_toReal, hacc_iff a j hj hLj]
    rw [htele j (by omega), hLj, hL0, sub_zero]
  · intro a b
    obtain ⟨ja, hja, hLja⟩ := hidx a
    obtain ⟨jb, hjb, hLjb⟩ := hidx b
    have hne_iff : ∀ k : Fin N, (accept a k ≠ accept b k) ↔
        ((k.val < ja ∧ ¬ k.val < jb) ∨ (k.val < jb ∧ ¬ k.val < ja)) := fun k => by
      have ha := hacc_iff a ja hja hLja k
      have hb := hacc_iff b jb hjb hLjb k
      cases h1 : accept a k <;> cases h2 : accept b k <;> simp_all
    rcases le_or_gt ja jb with hle | hlt
    · have hiff : ∀ k : Fin N, (accept a k ≠ accept b k) ↔ (ja ≤ k.val ∧ k.val < jb) := fun k => by
        rw [hne_iff]; omega
      have hsub : (∑ k : Fin N, if ja ≤ k.val ∧ k.val < jb then w k else 0) =
          (∑ k : Fin N, if k.val < jb then w k else 0) -
          (∑ k : Fin N, if k.val < ja then w k else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k.val < ja
        · have h2 : k.val < jb := by omega
          simp [h1, h2, show ¬ (ja ≤ k.val) by omega]
        · by_cases h2 : k.val < jb
          · simp [h1, h2, show ja ≤ k.val by omega]
          · simp [h1, h2]
      have hle_t : t a ≤ t b := by
        rw [← hLja, ← hLjb]
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp hstrict) ja jb hja hjb hlt').le
      simp_rw [hν_toReal, hiff]
      rw [hsub, htele jb (by omega), htele ja (by omega), hLjb, hLja, abs_of_nonpos (by linarith)]
      ring
    · have hiff : ∀ k : Fin N, (accept a k ≠ accept b k) ↔ (jb ≤ k.val ∧ k.val < ja) := fun k => by
        rw [hne_iff]; omega
      have hsub : (∑ k : Fin N, if jb ≤ k.val ∧ k.val < ja then w k else 0) =
          (∑ k : Fin N, if k.val < ja then w k else 0) -
          (∑ k : Fin N, if k.val < jb then w k else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k.val < jb
        · have h2 : k.val < ja := by omega
          simp [h1, h2, show ¬ (jb ≤ k.val) by omega]
        · by_cases h2 : k.val < ja
          · simp [h1, h2, show jb ≤ k.val by omega]
          · simp [h1, h2]
      have hlt_t : t b < t a := by
        rw [← hLja, ← hLjb]
        exact (List.pairwise_iff_getElem.mp hstrict) jb ja hjb hja hlt
      simp_rw [hν_toReal, hiff]
      rw [hsub, htele ja (by omega), htele jb (by omega), hLja, hLjb, abs_of_pos (by linarith)]
      ring

/-! ### Exact finite pairwise-independent hash family on `[-B, B] ⊆ ℤ` -/

/-- Evaluate a hash function `h : Fin (2 * B + 1) → Fin H` on an integer `z ∈ [-B, B]`. -/
def evalHash {B H : ℕ} (hH : 0 < H) (h : Fin (2 * B + 1) → Fin H) (z : ℤ) : Fin H :=
  if hz : -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ) then
    h ⟨(z + (B : ℤ)).toNat, by omega⟩
  else
    ⟨0, hH⟩

/-- Pairwise independence: for distinct `z₁, z₂ ∈ [-B, B]`,
`Pr_h[evalHash h z₁ = evalHash h z₂] = 1 / H`. -/
theorem hashCollision_prob_eq {B H : ℕ} (hH : 0 < H) {z₁ z₂ : ℤ}
    (hz₁ : -(B : ℤ) ≤ z₁ ∧ z₁ ≤ (B : ℤ)) (hz₂ : -(B : ℤ) ≤ z₂ ∧ z₂ ≤ (B : ℤ))
    (hne : z₁ ≠ z₂) :
    ∑ h : Fin (2 * B + 1) → Fin H,
      (if evalHash hH h z₁ = evalHash hH h z₂ then
        (@PMF.uniformOfFintype (Fin (2 * B + 1) → Fin H) _ ⟨fun _ => ⟨0, hH⟩⟩ h).toReal else 0) =
      1 / (H : ℝ) := by
  classical
  let : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  let i₁ : Fin (2 * B + 1) := ⟨(z₁ + (B : ℤ)).toNat, by omega⟩
  let i₂ : Fin (2 * B + 1) := ⟨(z₂ + (B : ℤ)).toNat, by omega⟩
  have hi_ne : i₁ ≠ i₂ := by
    intro hc; apply hne
    have := congrArg Fin.val hc; dsimp [i₁, i₂] at this; omega
  have hev : ∀ h : Fin (2 * B + 1) → Fin H,
      (evalHash hH h z₁ = evalHash hH h z₂) ↔ (h i₁ = h i₂) := fun h => by
    simp [evalHash, hz₁, hz₂, i₁, i₂]
  simp_rw [hev, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Count `h : Fin (2*B+1) → Fin H` with `h i₁ = h i₂`: bijection with `(Fin (2*B+1) \ {i₂}) → Fin
  -- H`!
  let e : { h : Fin (2 * B + 1) → Fin H // h i₁ = h i₂ } ≃
      ({ i : Fin (2 * B + 1) // i ≠ i₂ } → Fin H) :=
    { toFun := fun h i => h.1 i.1
      invFun := fun g => ⟨fun i => if hi : i = i₂ then g ⟨i₁, hi_ne⟩ else g ⟨i, hi⟩, by
        simp [hi_ne]⟩
      left_inv := fun ⟨h, hh⟩ => Subtype.ext (funext fun i => by
        by_cases hi : i = i₂
        · subst hi; simp [hh]
        · simp [hi])
      right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
  have hcard : (Finset.univ.filter fun h : Fin (2 * B + 1) → Fin H => h i₁ = h i₂).card =
      H ^ (2 * B) := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at h1
    have hsub : Fintype.card { i : Fin (2 * B + 1) // i ≠ i₂ } = 2 * B := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
    rw [hsub] at h1
    exact h1
  rw [hcard]
  have hH_ne : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  push_cast
  rw [show 2 * B + 1 = 2 * B + 1 from rfl, pow_succ]
  field_simp [hH_ne]

/-- Union bound on hash collisions against a finite set `s ⊆ [-B, B]`:
`Pr_h[∃ z ∈ s, z ≠ z₀ ∧ h z = h z₀] ≤ s.card / H`. -/
theorem hashCollision_set_le {B H : ℕ} (hH : 0 < H) {z₀ : ℤ}
    (hz₀ : -(B : ℤ) ≤ z₀ ∧ z₀ ≤ (B : ℤ)) (s : Finset ℤ)
    (hs : ∀ z ∈ s, -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ)) :
    ∑ h : Fin (2 * B + 1) → Fin H,
      (if ∃ z ∈ s, z ≠ z₀ ∧ evalHash hH h z = evalHash hH h z₀ then
        (@PMF.uniformOfFintype (Fin (2 * B + 1) → Fin H) _ ⟨fun _ => ⟨0, hH⟩⟩ h).toReal else 0) ≤
      (s.card : ℝ) / (H : ℝ) := by
  classical
  let : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  calc
    _ ≤ ∑ h : Fin (2 * B + 1) → Fin H, ∑ z ∈ s,
          if z ≠ z₀ ∧ evalHash hH h z = evalHash hH h z₀ then
            (@PMF.uniformOfFintype (Fin (2 * B + 1) → Fin H) _ ⟨fun _ => ⟨0, hH⟩⟩ h).toReal
          else 0 := by
        refine Finset.sum_le_sum fun h _ => ?_
        split_ifs with hex
        · obtain ⟨z, hzs, hz_ne, hcol⟩ := hex
          exact (Finset.single_le_sum
            (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            hzs).trans' (by simp [hz_ne, hcol])
        · exact Finset.sum_nonneg fun _ _ => by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    _ = ∑ z ∈ s, ∑ h : Fin (2 * B + 1) → Fin H,
          if z ≠ z₀ ∧ evalHash hH h z = evalHash hH h z₀ then
            (@PMF.uniformOfFintype (Fin (2 * B + 1) → Fin H) _ ⟨fun _ => ⟨0, hH⟩⟩ h).toReal
          else 0 := Finset.sum_comm
    _ ≤ ∑ _z ∈ s, (1 / (H : ℝ)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        by_cases hne : z = z₀
        · simp only [hne, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
          positivity
        · simp only [hne, ne_eq, not_false_eq_true, true_and]
          exact le_of_eq (hashCollision_prob_eq hH (hs z hz) hz₀ hne)
    _ = (s.card : ℝ) / (H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Exact advantage of an abort-to-random-bit public-coin protocol -/

/-- Boolean sign convention matching `condAdv`: `boolSign false = 1`, `boolSign true = -1`,
so `boolSign (xor b c) = 1` iff `b = c` and `-1` iff `b ≠ c`. -/
theorem boolSign_xor_eq {b c : Bool} :
    boolSign (xor b c) = if b = c then 1 else -1 := by
  cases b <;> cases c <;> simp [boolSign_eq_ite]

/-- If a public-coin protocol samples `(ω, b_rand)` from `pmfProd ν (PMF.uniformOfFintype Bool)` and
runs a deterministic protocol `π ω b_rand` whose output is `out x y ω` when `G x y ω` holds and
`b_rand` otherwise, then its average-case advantage is
`E_{μ, ν}[if G x y ω then boolSign (xor (out x y ω) (f x y)) else 0]`. -/
theorem protoAdvDist_of_abort_protocol {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
    (μ : PMF (X × Y)) (ν : PMF Ω) (f : X → Y → Bool)
    (G : X → Y → Ω → Prop) [∀ x y ω, Decidable (G x y ω)]
    (out : X → Y → Ω → Bool)
    (proto : Ω → Bool → Protocol X Y Bool)
    (hrun : ∀ x y ω b, (proto ω b).run x y = if G x y ω then out x y ω else b) :
    protoAdvDist ((pmfProd ν (PMF.uniformOfFintype Bool)).map (fun z => proto z.1 z.2)) μ f =
      ∑ xy : X × Y, (μ xy).toReal *
        ∑ ω : Ω, (ν ω).toReal *
          (if G xy.1 xy.2 ω then boolSign (xor (out xy.1 xy.2 ω) (f xy.1 xy.2)) else 0) := by
  classical
  simp_rw [protoAdvDist_eq_sum]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  congr 1
  simp_rw [protoAdvAt_eq_sub]; unfold PublicCoin.errorProb PMF.errorProb
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal]
  simp_rw [pmfProd_apply, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_bool, Nat.cast_ofNat]
  rw [Fintype.sum_prod_type]
  have h1 : (1 : ℝ) = ∑ ω : Ω, (ν ω).toReal * 1 := by simp [PMF.sum_toReal]
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrun, Fintype.sum_bool]
  by_cases hG : G x y ω
  · simp only [hG, ↓reduceIte]
    cases ho : out x y ω <;> cases hf : f x y <;> simp [boolSign_eq_ite] <;> ring
  · simp only [hG, ↓reduceIte]
    cases hf : f x y <;> simp <;> ring

/-! ### Shared Step-3 rejection-sampling & hashing lemmas -/

/-- Candidate integer set for Bob's hash lookup: integers `z` with `|z + log₂ g₂(y, m)| ≤ K_ratio`.
-/
noncomputable def candZ (g₂_val K_ratio : ℝ) : Finset ℤ :=
  Finset.Icc (Int.floor (-Real.logb 2 g₂_val - K_ratio))
    (Int.ceil (-Real.logb 2 g₂_val + K_ratio))

theorem mem_candZ_iff {g₂_val K_ratio : ℝ} {z : ℤ} :
    z ∈ candZ g₂_val K_ratio ↔
      Int.floor (-Real.logb 2 g₂_val - K_ratio) ≤ z ∧
      z ≤ Int.ceil (-Real.logb 2 g₂_val + K_ratio) := by
  simp [candZ]

theorem abs_le_implies_mem_candZ {g₂_val K_ratio : ℝ} {z : ℤ}
    (h : |(z : ℝ) + Real.logb 2 g₂_val| ≤ K_ratio) :
    z ∈ candZ g₂_val K_ratio := by
  rw [abs_le] at h
  rw [candZ, Finset.mem_Icc]
  exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩

theorem candZ_card_le {g₂_val K_ratio : ℝ} (hK : 0 ≤ K_ratio) :
    ((candZ g₂_val K_ratio).card : ℝ) ≤ 2 * K_ratio + 3 := by
  unfold candZ
  rw [Int.card_Icc]
  set a : ℤ := Int.floor (-Real.logb 2 g₂_val - K_ratio)
  set b : ℤ := Int.ceil (-Real.logb 2 g₂_val + K_ratio)
  have ha : (-Real.logb 2 g₂_val - K_ratio) - 1 < (a : ℝ) := Int.sub_one_lt_floor _
  have hb : (b : ℝ) < (-Real.logb 2 g₂_val + K_ratio) + 1 := Int.ceil_lt_add_one _
  have hle : (Int.toNat (b + 1 - a) : ℝ) ≤ max ((b : ℝ) + 1 - (a : ℝ)) 0 := by
    by_cases h : 0 ≤ b + 1 - a
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h]; push_cast; exact le_max_left _ _
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonpos (le_of_not_ge h)]
      push_cast; exact le_max_right _ _
  refine hle.trans (max_le (by linarith) (by linarith))

/-- Acceptance probability of `(ηA, ηB)` on `xym ∈ setS ∩ q.support`:
equals `q(xym) / (p(xym) * 2^(3 * M / I))` exactly! -/
theorem reject_prob_Q_on_S {X Y M : Type*}
    {p q : PMF (X × Y × M)} {g₁ : X → M → ℝ} {g₂ : Y → M → ℝ}
    {I Mval K : ℝ} (_hI : 0 < I)
    {x : X} {y : Y} {m : M}
    (hS : (x, y, m) ∈ setS g₁ g₂ I Mval K)
    (hg₁ : 0 < g₁ x m) (hg₂ : 0 < g₂ y m)
    (hfac : (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m) :
    let K_ratio := 3 * (Mval + K * I) / I
    let z₁ := Int.ceil (Real.logb 2 (g₁ x m))
    (g₁ x m * (2 : ℝ) ^ (-(z₁ : ℝ))) * (g₂ y m * (2 : ℝ) ^ ((z₁ : ℝ) - K_ratio)) =
      ((q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-K_ratio) ∧
    0 ≤ g₁ x m * (2 : ℝ) ^ (-(z₁ : ℝ)) ∧ g₁ x m * (2 : ℝ) ^ (-(z₁ : ℝ)) ≤ 1 ∧
    0 ≤ g₂ y m * (2 : ℝ) ^ ((z₁ : ℝ) - K_ratio) ∧ g₂ y m * (2 : ℝ) ^ ((z₁ : ℝ) - K_ratio) ≤ 1 := by
  intro K_ratio z₁
  have h1 : (g₁ x m * (2 : ℝ) ^ (-(z₁ : ℝ))) * (g₂ y m * (2 : ℝ) ^ ((z₁ : ℝ) - K_ratio)) =
      (g₁ x m * g₂ y m) * (2 : ℝ) ^ (-K_ratio) := by
    calc
      _ = (g₁ x m * g₂ y m) * ((2 : ℝ) ^ (-(z₁ : ℝ)) * (2 : ℝ) ^ ((z₁ : ℝ) - K_ratio)) := by ring
      _ = (g₁ x m * g₂ y m) * (2 : ℝ) ^ (-(z₁ : ℝ) + ((z₁ : ℝ) - K_ratio)) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = (g₁ x m * g₂ y m) * (2 : ℝ) ^ (-K_ratio) := by ring_nf
  have hle1 : g₁ x m * (2 : ℝ) ^ (-(z₁ : ℝ)) ≤ 1 := by
    have hceil : Real.logb 2 (g₁ x m) ≤ (z₁ : ℝ) := Int.le_ceil _
    have hpow : g₁ x m ≤ (2 : ℝ) ^ (z₁ : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hg₁] at this
    rw [Real.rpow_neg (by norm_num), mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    linarith
  have hle2 : g₂ y m * (2 : ℝ) ^ ((z₁ : ℝ) - K_ratio) ≤ 1 := by
    have hmem : |(z₁ : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio := hS
    rw [abs_le] at hmem
    have hsum : Real.logb 2 (g₂ y m) + ((z₁ : ℝ) - K_ratio) ≤ 0 := by linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsum
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hg₂,
      Real.rpow_zero] at hpow
    exact hpow
  exact ⟨by rw [h1, hfac], by positivity, hle1, by positivity, hle2⟩

/-- Expected sign advantage identity:
`∑_{x,y,m} q(x,y,m) * (sign(condAdv q f m) * boolSign (f x y)) =
  ∑_m margM q m * |condAdv q f m|`. -/
theorem expect_signAdv_eq {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]
    (q : PMF (X × Y × M)) (f : X → Y → Bool) :
    (∑ t : X × Y × M, (q t).toReal *
      boolSign (xor (decide (condAdv q f t.2.2 < 0)) (f t.1 t.2.1))) =
    ∑ m : M, (margM q m).toReal * |condAdv q f m| := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hswap : (∑ x : X, ∑ y : Y, ∑ m : M, (q (x, y, m)).toReal *
      boolSign (xor (decide (condAdv q f m < 0)) (f x y))) =
      ∑ m : M, ∑ x : X, ∑ y : Y, (q (x, y, m)).toReal *
        boolSign (xor (decide (condAdv q f m < 0)) (f x y)) := by
    calc
      (∑ x : X, ∑ y : Y, ∑ m : M, (q (x, y, m)).toReal *
          boolSign (xor (decide (condAdv q f m < 0)) (f x y))) =
          ∑ x : X, ∑ m : M, ∑ y : Y, (q (x, y, m)).toReal *
            boolSign (xor (decide (condAdv q f m < 0)) (f x y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : (margM q m).toReal = 0
  · have hq0 : ∀ x y, (q (x, y, m)).toReal = 0 := fun x y => by
      have hle : (q (x, y, m)).toReal ≤ (margM q m).toReal := by
        rw [margM_apply_toReal]
        exact (Finset.single_le_sum (f := fun y => (q (x, y, m)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y)).trans
          (Finset.single_le_sum (f := fun x => ∑ y : Y, (q (x, y, m)).toReal)
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
            (Finset.mem_univ x))
      linarith [ENNReal.toReal_nonneg (a := q (x, y, m))]
    simp [hm, hq0]
  · have hcond : (∑ x : X, ∑ y : Y, (q (x, y, m)).toReal * boolSign (f x y)) =
        (margM q m).toReal * condAdv q f m := by
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hm]
    have hsign : ∀ x y, boolSign (xor (decide (condAdv q f m < 0)) (f x y)) =
        (if condAdv q f m < 0 then -1 else 1) * boolSign (f x y) := fun x y => by
      by_cases h : condAdv q f m < 0 <;> cases f x y <;> simp [h, boolSign_eq_ite]
    simp_rw [hsign, show ∀ (a b c : ℝ), a * (b * c) = b * (a * c) by intros; ring,
      ← Finset.mul_sum, hcond]
    by_cases h : condAdv q f m < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.mp h)]

/-- Strict version of `exists_g1_g2_factorization` that additionally records
`0 < g₁ x m ∧ 0 < g₂ y m → (x, y, m) ∈ q.support` on `p.support`. -/
theorem exists_g1_g2_factorization_strict {X Y : Type*} [Finite X] [Finite Y]
    {r : ℕ} {M : Fin (r + 1) → Type*}
    {p q : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (hq : IsRectangularDist (margXY p) q) (hsupp : q.support ⊆ p.support) :
    ∃ (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ),
      (∀ x m, 0 ≤ g₁ x m) ∧ (∀ y m, 0 ≤ g₂ y m) ∧
      (∀ x y m, (x, y, m) ∈ q.support →
        0 < g₁ x m ∧ 0 < g₂ y m ∧
        (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m) ∧
      (∀ x y m, (x, y, m) ∈ p.support → 0 < g₁ x m → 0 < g₂ y m → (x, y, m) ∈ q.support) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨A, B, hA, hB, hq_eq⟩ := hq
  let P₁ : X → Transcript M → ℝ := fun x m =>
    (margM0 p (m 0)).toReal *
      ∏ i : { i : Fin (r + 1) // 0 < i.val },
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else 1
  let P₂ : Y → Transcript M → ℝ := fun y m =>
    ∏ i : { i : Fin (r + 1) // 0 < i.val },
      if i.1.val % 2 = 1 then 1 else condMsgGivenY p i.1 y m
  have hp_eq : ∀ x y m, (p (x, y, m)).toReal = (margXY p (x, y)).toReal * P₁ x m * P₂ y m := by
    intro x y m; rw [hp x y m, mul_assoc, mul_assoc]; congr 1; rw [mul_assoc]; congr 1
    dsimp only [P₁, P₂]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
  have hP₁_nn : ∀ x m, 0 ≤ P₁ x m := fun x m =>
    mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => by
      split_ifs <;>
        [exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg; exact zero_le_one])
  have hP₂_nn : ∀ y m, 0 ≤ P₂ y m := fun y m =>
    Finset.prod_nonneg fun _ _ => by
      split_ifs <;>
        [exact zero_le_one; exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  refine ⟨fun x m => A x m / P₁ x m, fun y m => B y m / P₂ y m,
    fun x m => div_nonneg (hA x m) (hP₁_nn x m),
    fun y m => div_nonneg (hB y m) (hP₂_nn y m),
    ?_, ?_⟩
  · intro x y m hmem
    have hq_pos : 0 < (q (x, y, m)).toReal := (pmf_toReal_pos_iff q _).mpr hmem
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr (hsupp hmem)
    have hA_pos : 0 < A x m := by
      have := hq_eq x y m; by_contra hle; push Not at hle
      have h0 : A x m = 0 := le_antisymm hle (hA x m); rw [h0, mul_zero, zero_mul] at this; linarith
    have hB_pos : 0 < B y m := by
      have := hq_eq x y m; by_contra hle; push Not at hle
      have h0 : B y m = 0 := le_antisymm hle (hB y m); rw [h0, mul_zero] at this; linarith
    have hP₁_pos : 0 < P₁ x m := by
      have := hp_eq x y m; by_contra hle; push Not at hle
      have h0 : P₁ x m = 0 :=
        le_antisymm hle (hP₁_nn x m); rw [h0, mul_zero, zero_mul] at this; linarith
    have hP₂_pos : 0 < P₂ y m := by
      have := hp_eq x y m; by_contra hle; push Not at hle
      have h0 : P₂ y m = 0 := le_antisymm hle (hP₂_nn y m); rw [h0, mul_zero] at this; linarith
    have hμ_pos : 0 < (margXY p (x, y)).toReal := (marg_pos_of_mem_support (hsupp hmem)).2.1
    refine ⟨div_pos hA_pos hP₁_pos, div_pos hB_pos hP₂_pos, ?_⟩
    rw [hq_eq x y m, hp_eq x y m]
    field_simp [hμ_pos.ne', hP₁_pos.ne', hP₂_pos.ne']
  · intro x y m hpm hg1 hg2
    dsimp only at hg1 hg2
    have hμ_pos : 0 < (margXY p (x, y)).toReal := (marg_pos_of_mem_support hpm).2.1
    have hA_pos : 0 < A x m := by
      by_contra hle; push Not at hle
      have h0 : A x m = 0 := le_antisymm hle (hA x m); rw [h0, zero_div] at hg1; linarith
    have hB_pos : 0 < B y m := by
      by_contra hle; push Not at hle
      have h0 : B y m = 0 := le_antisymm hle (hB y m); rw [h0, zero_div] at hg2; linarith
    exact (pmf_toReal_pos_iff q _).mp (by rw [hq_eq]; positivity)

/-! ### Protocol composition (`protocolComap`, `protocolBind`) and `RoundSimPkg` -/

/-- Pull back a deterministic protocol along local input maps `fA : X' → X` and `fB : Y' → Y`. -/
def protocolComap {X X' Y Y' Z : Type*} (fA : X' → X) (fB : Y' → Y) :
    Protocol X Y Z → Protocol X' Y' Z
  | .output z => .output z
  | .alice a p₀ p₁ => .alice (fun x' => a (fA x')) (protocolComap fA fB p₀) (protocolComap fA fB p₁)
  | .bob b p₀ p₁ => .bob (fun y' => b (fB y')) (protocolComap fA fB p₀) (protocolComap fA fB p₁)

@[simp]
theorem run_protocolComap {X X' Y Y' Z : Type*} (fA : X' → X) (fB : Y' → Y)
    (p : Protocol X Y Z) (x' : X') (y' : Y') :
    (protocolComap fA fB p).run x' y' = p.run (fA x') (fB y') := by
  induction p with
  | output _ => rfl
  | alice a _ _ ih₀ ih₁ =>
    simp only [protocolComap, Protocol.run]; cases a (fA x') <;> simp [ih₀, ih₁]
  | bob b _ _ ih₀ ih₁ =>
    simp only [protocolComap, Protocol.run]; cases b (fB y') <;> simp [ih₀, ih₁]

@[simp]
theorem depth_protocolComap {X X' Y Y' Z : Type*} (fA : X' → X) (fB : Y' → Y)
    (p : Protocol X Y Z) : (protocolComap fA fB p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [protocolComap, Protocol.depth_alice, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [protocolComap, Protocol.depth_bob, ih₀, ih₁]

/-- Sequentially compose a deterministic protocol `p` with a continuation `k`. -/
def protocolBind {X Y Z W : Type*} : Protocol X Y Z → (Z → Protocol X Y W) → Protocol X Y W
  | .output z, k => k z
  | .alice a p₀ p₁, k => .alice a (protocolBind p₀ k) (protocolBind p₁ k)
  | .bob b p₀ p₁, k => .bob b (protocolBind p₀ k) (protocolBind p₁ k)

@[simp]
theorem run_protocolBind {X Y Z W : Type*} (p : Protocol X Y Z) (k : Z → Protocol X Y W)
    (x : X) (y : Y) :
    (protocolBind p k).run x y = (k (p.run x y)).run x y := by
  induction p with
  | output _ => rfl
  | alice a _ _ ih₀ ih₁ =>
    simp only [protocolBind, Protocol.run]; cases a x <;> simp [ih₀, ih₁]
  | bob b _ _ ih₀ ih₁ =>
    simp only [protocolBind, Protocol.run]; cases b y <;> simp [ih₀, ih₁]

theorem depth_protocolBind_le {X Y Z W : Type*} (p : Protocol X Y Z) (k : Z → Protocol X Y W)
    {d : ℕ} (hk : ∀ z, (k z).depth ≤ d) :
    (protocolBind p k).depth ≤ p.depth + d := by
  induction p with
  | output z => simpa [protocolBind, Protocol.depth_output] using hk z
  | alice _ _ _ ih₀ ih₁ =>
    simp only [protocolBind, Protocol.depth_alice]
    have := max_le_max ih₀ ih₁; omega
  | bob _ _ _ ih₀ ih₁ =>
    simp only [protocolBind, Protocol.depth_bob]
    have := max_le_max ih₀ ih₁; omega

/-- Packaged `round_sim` data for clean access to all four guarantees. -/
structure RoundSimPkg.{u, v, w} {A : Type u} {B : Type v} {M : Type w}
    [Fintype A] [Fintype B] [Fintype M]
    (u : A → PMF M) (v : B → PMF M) (L ε : ℝ) where
  /-- Public randomness alphabet. -/
  R : Type w
  /-- One-way message alphabet sent by the sender. -/
  Msg : Type
  /-- Finiteness of the public randomness alphabet. -/
  instFR : Fintype R
  /-- Finiteness of the message alphabet. -/
  instFMsg : Fintype Msg
  /-- Distribution over public randomness. -/
  ρ : PMF R
  /-- Sender message map. -/
  sendA : A → R → Msg
  /-- Sender sampled output. -/
  outA : A → R → M
  /-- Receiver decoded output (`none` on abort). -/
  outB : B → R → Msg → Option M
  hcard : (Fintype.card Msg : ℝ) ≤
    (2 : ℝ) ^ (L + Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / ε) + 4) + 12)
  hdist : ∀ a z, (ρ.map (outA a) z).toReal = (u a z).toReal
  hmatch : ∀ a b z,
    (ρ.toOuterMeasure { r | outA a r = z ∧ outB b r (sendA a r) ≠ some z }).toReal ≤
      (ε + max 0 (1 - (2 : ℝ) ^ L * (v b z).toReal / (u a z).toReal)) * (u a z).toReal
  hwrong : ∀ a b,
    (ρ.toOuterMeasure { r | outB b r (sendA a r) ≠ some (outA a r) ∧
      outB b r (sendA a r) ≠ none }).toReal ≤ ε

/-- Package the witness of `round_sim` into a `RoundSimPkg`. -/
noncomputable def mkRoundSimPkg.{u, v, w} {A : Type u} {B : Type v} {M : Type w}
    [Fintype A] [Fintype B] [Fintype M] [Nonempty M]
    (u : A → PMF M) (v : B → PMF M) {L ε : ℝ} (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    RoundSimPkg u v L ε := by
  classical
  have h := round_sim u v hL hε0 hε1
  let R := Classical.choose h; have h1 := Classical.choose_spec h
  let Msg := Classical.choose h1; have h2 := Classical.choose_spec h1
  let instFR := Classical.choose h2; have h3 := Classical.choose_spec h2
  let instFMsg := Classical.choose h3; have h4 := Classical.choose_spec h3
  let ρ := Classical.choose h4; have h5 := Classical.choose_spec h4
  let sendA := Classical.choose h5; have h6 := Classical.choose_spec h5
  let outA := Classical.choose h6; have h7 := Classical.choose_spec h6
  let outB := Classical.choose h7; have h8 := Classical.choose_spec h7
  exact ⟨R, Msg, instFR, instFMsg, ρ, sendA, outA, outB, h8.1, h8.2.1, h8.2.2.1, h8.2.2.2⟩

/-- Extend a strict prefix `pre : PrefixLT M i` by `v : M i` to `PrefixLE M i`. -/
@[expose] def extendPrefix {r : ℕ} {M : Fin (r + 1) → Type*}
    {i : Fin (r + 1)} (pre : PrefixLT M i) (v : M i) : PrefixLE M i :=
  fun k => if h : k.1.val < i.val then pre ⟨k.1, h⟩
           else cast (congrArg M (Fin.ext (le_antisymm k.2 (not_lt.mp h))).symm) v

/-- Lift a prefix `pre : PrefixLT M i` and value `v : M i` to a full transcript. -/
@[expose] noncomputable def liftPrefix {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Nonempty (M j)]
    {i : Fin (r + 1)} (pre : PrefixLT M i) (v : M i) : Transcript M :=
  fun j => if hlt : j.val < i.val then pre ⟨j, hlt⟩
           else if heq : j = i then cast (congrArg M heq.symm) v
           else Classical.arbitrary (M j)

theorem prefixLT_liftPrefix {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Nonempty (M j)]
    {i : Fin (r + 1)} (pre : PrefixLT M i) (v : M i) :
    prefixLT (liftPrefix pre v) i = pre := by
  funext k; simp [prefixLT_apply, liftPrefix, k.2]

theorem prefixLE_liftPrefix {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Nonempty (M j)]
    {i : Fin (r + 1)} (pre : PrefixLT M i) (v : M i) :
    prefixLE (liftPrefix pre v) i = extendPrefix pre v := by
  funext k; by_cases hk : k.1.val < i.val
  · simp [prefixLE_apply, liftPrefix, extendPrefix, hk]
  · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
    rcases k with ⟨k1, hk1⟩; dsimp only at hki; subst hki
    simp [prefixLE_apply, liftPrefix, extendPrefix]

/-- Append `v : M ⟨k, _⟩` to `pre : PrefixLT M ⟨k, _⟩` to obtain `PrefixLT M ⟨k + 1, _⟩`. -/
@[expose] def snocPrefix {r : ℕ} {M : Fin (r + 1) → Type*} {k : ℕ} (hk : k + 1 < r + 1)
    (pre : PrefixLT M ⟨k, by omega⟩) (v : M ⟨k, by omega⟩) : PrefixLT M ⟨k + 1, hk⟩ :=
  fun j => if h : j.1.val < k then pre ⟨j.1, h⟩
           else cast (congrArg M (show (⟨k, by omega⟩ : Fin (r + 1)) = j.1 from
             Fin.ext (by have hj : j.1.val < k + 1 := j.2; dsimp only at hj ⊢; omega))) v

/-- Conditional PMF $p(m_i \mid x, \mathrm{pre})$, defaulting to uniform when `p(x, pre) = 0`. -/
noncomputable def condPMFX {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (x : X) (pre : PrefixLT M i) :
    PMF (M i) := by
  classical
  by_cases hpos : 0 < (margXPrefixLT p i (x, pre)).toReal
  · refine PMF.ofFintype (fun v => ENNReal.ofReal (condMsgGivenX p i x (liftPrefix pre v))) ?_
    have hsum : ∑ v : M i, condMsgGivenX p i x (liftPrefix pre v) = 1 := by
      simp_rw [condMsgGivenX_eq_div]; simp_rw [prefixLT_liftPrefix, prefixLE_liftPrefix]
      rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
      rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]; simp_rw [margXPrefixLE_eq_map,
        PMF.map_apply_toReal]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : (x, pre) = (u.1, prefixLT u.2.2 i)
      · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 i)]
        · have heq : (x, extendPrefix pre (u.2.2 i)) = (u.1, prefixLE u.2.2 i) := by
            simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, funext fun k => ?_⟩
            by_cases hk : k.1.val < i.val
            · simpa [extendPrefix, prefixLE_apply, prefixLT_apply, hk] using congrFun hu.2 ⟨k.1, hk⟩
            · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
              rcases k with ⟨k1, hk1⟩; dsimp only at hki; subst hki
              simp [extendPrefix, prefixLE_apply]
          simp [heq]
        · intro v _ hv; split_ifs with h'
          · exfalso; apply hv; have := congrFun (Prod.mk.inj h').2 ⟨i, le_rfl⟩
            simpa [extendPrefix, prefixLE_apply] using this
          · rfl
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · simp only [hu, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with h'
        · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
          exact ⟨h'.1, funext fun k => by
            have := congrFun h'.2 ⟨k.1, le_of_lt k.2⟩; simpa [extendPrefix, prefixLE_apply,
              prefixLT_apply,
              k.2] using this⟩
        · rfl
    calc
      (∑ v : M i, ENNReal.ofReal (condMsgGivenX p i x (liftPrefix pre v))) =
          ENNReal.ofReal (∑ v : M i, condMsgGivenX p i x (liftPrefix pre v)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
      _ = ENNReal.ofReal 1 := by rw [hsum]
      _ = 1 := ENNReal.ofReal_one
  · exact PMF.uniformOfFintype (M i)

/-- Conditional PMF $p(m_i \mid y, \mathrm{pre})$, defaulting to uniform when `p(y, pre) = 0`. -/
noncomputable def condPMFY {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (y : Y) (pre : PrefixLT M i) :
    PMF (M i) := by
  classical
  by_cases hpos : 0 < (margYPrefixLT p i (y, pre)).toReal
  · refine PMF.ofFintype (fun v => ENNReal.ofReal (condMsgGivenY p i y (liftPrefix pre v))) ?_
    have hsum : ∑ v : M i, condMsgGivenY p i y (liftPrefix pre v) = 1 := by
      simp_rw [condMsgGivenY_eq_div]; simp_rw [prefixLT_liftPrefix, prefixLE_liftPrefix]
      rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
      rw [margYPrefixLT_eq_map, PMF.map_apply_toReal]; simp_rw [margYPrefixLE_eq_map,
        PMF.map_apply_toReal]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : (y, pre) = (u.2.1, prefixLT u.2.2 i)
      · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 i)]
        · have heq : (y, extendPrefix pre (u.2.2 i)) = (u.2.1, prefixLE u.2.2 i) := by
            simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, funext fun k => ?_⟩
            by_cases hk : k.1.val < i.val
            · simpa [extendPrefix, prefixLE_apply, prefixLT_apply, hk] using congrFun hu.2 ⟨k.1, hk⟩
            · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
              rcases k with ⟨k1, hk1⟩; dsimp only at hki; subst hki
              simp [extendPrefix, prefixLE_apply]
          simp [heq]
        · intro v _ hv; split_ifs with h'
          · exfalso; apply hv; have := congrFun (Prod.mk.inj h').2 ⟨i, le_rfl⟩
            simpa [extendPrefix, prefixLE_apply] using this
          · rfl
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · simp only [hu, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with h'
        · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
          exact ⟨h'.1, funext fun k => by
            have := congrFun h'.2 ⟨k.1, le_of_lt k.2⟩; simpa [extendPrefix, prefixLE_apply,
              prefixLT_apply,
              k.2] using this⟩
        · rfl
    calc
      (∑ v : M i, ENNReal.ofReal (condMsgGivenY p i y (liftPrefix pre v))) =
          ENNReal.ofReal (∑ v : M i, condMsgGivenY p i y (liftPrefix pre v)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
      _ = ENNReal.ofReal 1 := by rw [hsum]
      _ = 1 := ENNReal.ofReal_one
  · exact PMF.uniformOfFintype (M i)

theorem condPMFX_apply_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (x : X) (m : Transcript M)
    (hpos : 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal) :
    (condPMFX p i x (prefixLT m i) (m i)).toReal = condMsgGivenX p i x m := by
  dsimp only [condPMFX]; simp only [hpos, ↓reduceDIte, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (show 0 ≤ condMsgGivenX p i x (liftPrefix (prefixLT m i) (m i)) from
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  simp_rw [condMsgGivenX_eq_div]; rw [prefixLT_liftPrefix, prefixLE_liftPrefix]
  have heq : extendPrefix (prefixLT m i) (m i) = prefixLE m i := by
    funext k; by_cases hk : k.1.val < i.val
    · simp [extendPrefix, prefixLT_apply, prefixLE_apply, hk]
    · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
      rcases k with ⟨k1, hk1⟩; dsimp only at hki; subst hki
      simp [extendPrefix, prefixLE_apply]
  rw [heq]

theorem condPMFY_apply_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (y : Y) (m : Transcript M)
    (hpos : 0 < (margYPrefixLT p i (y, prefixLT m i)).toReal) :
    (condPMFY p i y (prefixLT m i) (m i)).toReal = condMsgGivenY p i y m := by
  dsimp only [condPMFY]; simp only [hpos, ↓reduceDIte, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (show 0 ≤ condMsgGivenY p i y (liftPrefix (prefixLT m i) (m i)) from
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  simp_rw [condMsgGivenY_eq_div]; rw [prefixLT_liftPrefix, prefixLE_liftPrefix]
  have heq : extendPrefix (prefixLT m i) (m i) = prefixLE m i := by
    funext k; by_cases hk : k.1.val < i.val
    · simp [extendPrefix, prefixLT_apply, prefixLE_apply, hk]
    · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
      rcases k with ⟨k1, hk1⟩; dsimp only at hki; subst hki
      simp [extendPrefix, prefixLE_apply]
  rw [heq]

end SimReject

section SimRejectAPI

theorem liftPrefix_apply {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Nonempty (M j)]
    {i : Fin (r + 1)} (pre : PrefixLT M i) (v : M i) (j : Fin (r + 1)) :
    liftPrefix pre v j =
      if hlt : j.val < i.val then pre ⟨j, hlt⟩
      else if heq : j = i then cast (congrArg M heq.symm) v
      else Classical.arbitrary (M j) := rfl

theorem snocPrefix_apply {r : ℕ} {M : Fin (r + 1) → Type*} {k : ℕ} (hk : k + 1 < r + 1)
    (pre : PrefixLT M ⟨k, by omega⟩) (v : M ⟨k, by omega⟩)
    (j : {j : Fin (r + 1) // j.val < (⟨k + 1, hk⟩ : Fin (r + 1)).val}) :
    snocPrefix hk pre v j =
      if h : j.1.val < k then pre ⟨j.1, h⟩
      else cast (congrArg M (show (⟨k, by omega⟩ : Fin (r + 1)) = j.1 from
        Fin.ext (by have hj : j.1.val < k + 1 := j.2; dsimp only at hj ⊢; omega))) v := rfl

end SimRejectAPI

end Papers.arxiv_2312_03076
