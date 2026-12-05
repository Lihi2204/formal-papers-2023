module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2307_03529.Defs
public import Papers.arxiv_2307_03529.SISHardnessVecMat
public import Papers.arxiv_2307_03529.ZModGauss

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Deterministic Sparse Recovery via Prony's Method (Theorem 3.2, `thm:fast`)

This module proves **Theorem 3.2 (`thm:fast`, `main.tex:652-655`)** unconditionally under standard
Lean axioms via **Prony's method over a prime finite field `ZMod p`**:

* `pronyPrime n β`: smallest prime `p > max n (2 * β)` (`p ≤ 2 * max n (2 * β) + 2`).
* `pronyStreamAlg n k β`: deterministic turnstile streaming algorithm maintaining the `2k`
  power-sum syndromes `s_j = ∑_{i=0}^{n-1} x_i (i + 1)^j (mod p)` in
  `2 * k * Nat.clog 2 p = Õ(k)` bits (`pronyStreamAlg_spaceLE`).
* `zmodGaussSolve`: executable Gauss–Jordan elimination over `ZMod p` using modular exponentiation
  (`powMod p a (p - 2)`), proved sound and complete (`zmodGaussSolve_isSome_iff_det_ne_zero`,
  `zmodGaussSolve_spec`) and polynomial-time (`computableInPolyTime_zmodGaussSolve`).
* `pronyRecover` and `thm_fast`: exact recovery of every `k`-sparse integer vector
  `x ∈ [-β, β]^n` in `Õ(k)` bits of space and certified polynomial time
  (`computableInPolyTime_pronyRecover`).
-/

public section

namespace Papers.arxiv_2307_03529

open Cslib Polynomial Turing Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Part 1: Prime Field Selection and Streaming Syndrome Maintenance -/

section PronyStream

/-- Prime modulus `p > max n (2 * β)` used for deterministic Prony sparse recovery. -/
@[expose] def pronyPrime (n β : ℕ) : ℕ :=
  nextPrimeAfter (max n (2 * β))

theorem pronyPrime_spec (n β : ℕ) :
    (pronyPrime n β).Prime ∧ n < pronyPrime n β ∧ 2 * β < pronyPrime n β ∧
      pronyPrime n β ≤ 2 * max n (2 * β) + 2 := by
  obtain ⟨hp, hgt, hle⟩ := nextPrimeAfter_spec (max n (2 * β))
  exact ⟨hp, lt_of_le_of_lt (le_max_left _ _) hgt, lt_of_le_of_lt (le_max_right _ _) hgt, hle⟩

theorem computableInPolyTime_pronyPrime :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ pronyPrime p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold pronyPrime
  have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encUnary)
  have h2β := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hp.snd')
  have hmax : ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 (2 * p.2))
      (encPair encUnary encUnary) encUnary := by
    have hle : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 ≤ 2 * p.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    exact (hle.ite_decide h2β hp.fst').of_enc_eq fun p ↦ by
      by_cases h : p.1 ≤ 2 * p.2
      · simp [h]
      · simp [max_eq_left (Nat.le_of_not_ge h), h]
  exact computableInPolyTime_nextPrimeAfter.comp hmax

/-- Power-sum syndrome `s_j = ∑_i (x i : ZMod p) * (i + 1)^j`. -/
@[expose] def pronySyndrome {n p : ℕ} (x : Fin n → ℤ) (j : ℕ) : ZMod p :=
  ∑ i : Fin n, (x i : ZMod p) * ((i.val + 1 : ℕ) : ZMod p) ^ j

/-- Update step for the `2k` Prony syndromes under a turnstile update `(idx, delta)`. -/
@[expose] def pronyUpdate {n k p : ℕ} (s : Fin (2 * k) → ZMod p) (u : TurnstileUpdate n) :
    Fin (2 * k) → ZMod p :=
  fun j ↦ s j + (u.delta : ZMod p) * ((u.idx.val + 1 : ℕ) : ZMod p) ^ j.val

theorem pronyUpdate_foldl_eq {n k p : ℕ} (stream : List (TurnstileUpdate n)) :
    stream.foldl pronyUpdate (0 : Fin (2 * k) → ZMod p) =
      fun j ↦ pronySyndrome (streamVec stream) j.val := by
  induction stream using List.reverseRecOn with
  | nil =>
    funext j
    simp [pronySyndrome, streamVec_nil]
  | append_singleton s u ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    funext j
    simp only [pronyUpdate, pronySyndrome, streamVec_concat_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single u.idx]
    · simp
    · intro i _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ u.idx) h

end PronyStream

/-! ### Part 3: Prony Recovery Algorithm, Exactness Proof, and Theorem 3.2 -/

section PronyRecovery

private def evalLocatorMod (p : ℕ) (coeffs : List ℕ) (z : ℕ) : ℕ :=
  let t := coeffs.length
  (powMod p z t +
    ((List.range t).map fun j ↦ (coeffs.getD j 0 * powMod p z j) % p).sum) % p

private def hankelAug (p t : ℕ) (syns : List ℕ) : List (List ℕ) :=
  (List.range t).map fun r ↦
    ((List.range t).map fun c ↦ syns.getD (r + c) 0 % p) ++
      [(p - syns.getD (t + r) 0 % p) % p]

private def vandermondeAug (p : ℕ) (supp : List ℕ) (syns : List ℕ) : List (List ℕ) :=
  let t := supp.length
  (List.range t).map fun r ↦
    ((List.range t).map fun c ↦ powMod p (supp.getD c 0 + 1) r) ++ [syns.getD r 0 % p]

/-- Executable deterministic Prony recovery from `2k` syndromes modulo `p`. -/
def pronyRecover (n k p : ℕ) (syns : List ℕ) : List ℤ :=
  let candTs := (List.range k).map fun i ↦ k - i
  match candTs.find? fun t ↦ (zmodGaussSolve p t (hankelAug p t syns)).isSome with
  | none => List.replicate n 0
  | some t =>
    match zmodGaussSolve p t (hankelAug p t syns) with
    | none => List.replicate n 0
    | some coeffs =>
      let supp := (List.range n).filter fun i ↦ decide (evalLocatorMod p coeffs (i + 1) = 0)
      if supp.length = t then
        match zmodGaussSolve p t (vandermondeAug p supp syns) with
        | none => List.replicate n 0
        | some vals =>
          (List.range n).map fun i ↦
            match (List.range t).find? fun r ↦ decide (supp.getD r 0 = i) with
            | some r => centeredLift p (vals.getD r 0)
            | none => 0
      else List.replicate n 0

private theorem evalLocatorMod_eq {p : ℕ} (hp : p.Prime) (coeffs : List ℕ) (z : ℕ) :
    ((evalLocatorMod p coeffs z : ℕ) : ZMod p) =
      (z : ZMod p) ^ coeffs.length +
        ∑ j : Fin coeffs.length, ((coeffs.getD j.val 0 : ℕ) : ZMod p) * (z : ZMod p) ^ j.val := by
  have hp0 : p ≠ 0 := hp.ne_zero
  unfold evalLocatorMod
  rw [ZMod.natCast_mod, Nat.cast_add, powMod_of_ne_zero hp0, ZMod.natCast_mod, Nat.cast_pow]
  congr 1
  have hsum_map : ∀ l : List ℕ, ((l.sum : ℕ) : ZMod p) = (l.map (Nat.cast : ℕ → ZMod p)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp [ih]
  rw [hsum_map, List.map_map]
  have hof : (((List.range coeffs.length).map
      ((Nat.cast : ℕ → ZMod p) ∘ fun j ↦ (coeffs.getD j 0 * powMod p z j) % p))) =
      List.ofFn fun j : Fin coeffs.length ↦
        ((coeffs.getD j.val 0 : ℕ) : ZMod p) * (z : ZMod p) ^ j.val := by
    apply List.ext_getElem (by simp)
    intro j _ hj₂
    have hj : j < coeffs.length := by simpa using hj₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def,
      ZMod.natCast_mod, Nat.cast_mul, powMod_of_ne_zero hp0, Nat.cast_pow]
  rw [hof, List.sum_ofFn]

/-- Algebraic exactness of Prony's method: for every `k`-sparse integer vector `x ∈ [-β, β]^n`
and every prime `p > max n (2β)`, `pronyRecover n k p` applied to the `2k` syndromes
`s_j = ∑_i x_i (i + 1)^j mod p` recovers `x` entrywise. -/
theorem pronyRecover_eq_of_isKSparse {n k β p : ℕ} (hp : p.Prime)
    (hnp : n < p) (h2β : 2 * β < p)
    (x : Fin n → ℤ) (hxb : InEntryBound β x) (hxs : IsKSparse k x) :
    let syns : List ℕ := (List.range (2 * k)).map fun j ↦ (pronySyndrome (p := p) x j).val
    ∀ i : Fin n, (pronyRecover n k p syns).getD i.val 0 = x i := by
  have : Fact p.Prime := ⟨hp⟩
  intro syns i
  let S : Finset (Fin n) := vecSupport x
  let t₀ : ℕ := S.card
  have ht₀_le : t₀ ≤ k := hxs
  have hsyn_get : ∀ j < 2 * k, ((syns.getD j 0 : ℕ) : ZMod p) = pronySyndrome (p := p) x j := by
    intro j hj
    simp only [syns, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, ZMod.natCast_zmod_val]
  -- Enumerate `S` in strictly increasing order via `S.orderEmbOfFin rfl`.
  let emb : Fin t₀ ↪o Fin n := S.orderEmbOfFin rfl
  let α : Fin t₀ → ZMod p := fun r ↦ (((emb r).val + 1 : ℕ) : ZMod p)
  let v : Fin t₀ → ZMod p := fun r ↦ (x (emb r) : ZMod p)
  have hα_inj : Function.Injective α := by
    intro a b hab
    have h1 : (emb a).val + 1 < p := by have := (emb a).isLt; omega
    have h2 : (emb b).val + 1 < p := by have := (emb b).isLt; omega
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact emb.injective (Fin.ext (by omega))
  have hv_ne0 : ∀ r : Fin t₀, v r ≠ 0 := by
    intro r hr0
    have hmem : emb r ∈ S := S.orderEmbOfFin_mem rfl r
    have hneZ : x (emb r) ≠ 0 := mem_vecSupport.mp hmem
    have habs : 2 * (x (emb r)).natAbs < p := by
      have hle : (x (emb r)).natAbs ≤ β :=
        Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hxb (emb r))
      omega
    have hlift := TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt habs
    rw [show (x (emb r) : ZMod p) = 0 from hr0, ZMod.valMinAbs_zero] at hlift
    exact hneZ hlift.symm
  have hsyn_supp : ∀ j : ℕ, pronySyndrome (p := p) x j = ∑ r : Fin t₀, v r * α r ^ j := by
    intro j
    unfold pronySyndrome
    have hsub : ∑ idx : Fin n, (x idx : ZMod p) * ((idx.val + 1 : ℕ) : ZMod p) ^ j =
        ∑ idx ∈ S, (x idx : ZMod p) * ((idx.val + 1 : ℕ) : ZMod p) ^ j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun idx _ hnot ↦ ?_
      have hx0 : x idx = 0 := by
        by_contra hne
        exact hnot (mem_vecSupport.mpr hne)
      simp [hx0]
    rw [hsub]
    refine (Finset.sum_bij (fun r _ ↦ emb r) (fun r _ ↦ S.orderEmbOfFin_mem rfl r)
      (fun a _ b _ h ↦ emb.injective h) (fun idx hidx ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hrange : Set.range emb = (S : Set (Fin n)) := S.range_orderEmbOfFin rfl
    have : idx ∈ Set.range emb := by rw [hrange]; exact hidx
    rcases this with ⟨r, rfl⟩
    exact ⟨r, Finset.mem_univ r, rfl⟩
  -- For any `t ≤ k`, `TableMat p t (hankelAug p t syns)` factors as `Vᵀ * diag(v) * V`.
  have hHankel_factor : ∀ t (ht : t ≤ k),
      TableMat p t (hankelAug p t syns) =
        (Matrix.of fun (r : Fin t₀) (c : Fin t) ↦ α r ^ c.val)ᵀ *
        Matrix.diagonal v *
        (Matrix.of fun (r : Fin t₀) (c : Fin t) ↦ α r ^ c.val) := by
    intro t ht
    ext a b
    have hab_lt : a.val + b.val < 2 * k := by omega
    have hLHS : TableMat p t (hankelAug p t syns) a b =
        pronySyndrome (p := p) x (a.val + b.val) := by
      have hrow : (hankelAug p t syns).getD a.val [] =
          ((List.range t).map fun c ↦ syns.getD (a.val + c) 0 % p) ++
            [(p - syns.getD (t + a.val) 0 % p) % p] := by
        rw [hankelAug, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a.isLt]
        rfl
      rw [tableMat_apply, hrow, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [b.isLt]), List.getElem?_map,
        List.getElem?_range b.isLt]
      simp only [Option.map_some, Option.getD_some, ZMod.natCast_mod]
      exact hsyn_get (a.val + b.val) hab_lt
    rw [hLHS, hsyn_supp (a.val + b.val), Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add]
    ring
  have hHankel_det_gt : ∀ t, t₀ < t → t ≤ k → (TableMat p t (hankelAug p t syns)).det = 0 := by
    intro t hgt hle
    rw [hHankel_factor t hle]
    have hrank_le :
        ((Matrix.of fun (r : Fin t₀) (c : Fin t) ↦ α r ^ c.val)ᵀ * Matrix.diagonal v *
          (Matrix.of fun (r : Fin t₀) (c : Fin t) ↦ α r ^ c.val)).rank ≤ t₀ := by
      have h1 := Matrix.rank_mul_le_left
        ((Matrix.of fun (r : Fin t₀) (c : Fin t) ↦ α r ^ c.val)ᵀ * Matrix.diagonal v)
        (Matrix.of fun (r : Fin t₀) (c : Fin t) ↦ α r ^ c.val)
      have h2 := Matrix.rank_mul_le_right
        ((Matrix.of fun (r : Fin t₀) (c : Fin t) ↦ α r ^ c.val)ᵀ) (Matrix.diagonal v)
      have h3 : (Matrix.diagonal v).rank ≤ t₀ := by
        simpa [Fintype.card_fin] using Matrix.rank_le_card_height (Matrix.diagonal v)
      omega
    by_contra hdet
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj := Matrix.mulVec_injective_of_isUnit hu
    have hreq := (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj
    rw [Fintype.card_fin] at hreq
    omega
  by_cases ht₀0 : t₀ = 0
  · have hx0 : x = 0 := by
      funext j
      by_contra hne
      have : j ∈ S := mem_vecSupport.mpr hne
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j, this⟩
      omega
    have hnone : (((List.range k).map fun idx ↦ k - idx).find? fun t ↦
        (zmodGaussSolve p t (hankelAug p t syns)).isSome) = none := by
      rw [List.find?_eq_none]
      intro t ht_mem
      rcases List.mem_map.mp ht_mem with ⟨idx, hidx, rfl⟩
      have hidx_lt : idx < k := List.mem_range.mp hidx
      have hgt : t₀ < k - idx := by omega
      have hle : k - idx ≤ k := by omega
      have hdet0 := hHankel_det_gt (k - idx) hgt hle
      have hiff := (zmodGaussSolve_spec (t := k - idx) hp (hankelAug p (k - idx) syns)).1
      intro his
      exact (hiff.mpr his) hdet0
    rw [pronyRecover]
    dsimp only
    rw [hnone, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left i.isLt,
      Option.getD_some, hx0, Pi.zero_apply]
  · have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero ht₀0
    have hHankel_det_t₀ : (TableMat p t₀ (hankelAug p t₀ syns)).det ≠ 0 := by
      rw [hHankel_factor t₀ ht₀_le]
      have hVeq : (Matrix.of fun (r : Fin t₀) (c : Fin t₀) ↦ α r ^ c.val) =
          Matrix.vandermonde α := rfl
      rw [hVeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
      have hVne : (Matrix.vandermonde α).det ≠ 0 :=
        Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj
      have hPne : ∏ r : Fin t₀, v r ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ hv_ne0 r
      exact mul_ne_zero (mul_ne_zero hVne hPne) hVne
    have hfind_t₀ : (((List.range k).map fun idx ↦ k - idx).find? fun t ↦
        (zmodGaussSolve p t (hankelAug p t syns)).isSome) = some t₀ := by
      rw [List.find?_eq_some_iff_getElem]
      have hidx_lt : k - t₀ < k := by omega
      refine ⟨(zmodGaussSolve_spec hp (hankelAug p t₀ syns)).1.mp hHankel_det_t₀, k - t₀,
        by simp [hidx_lt], by simp; omega, fun j hj ↦ ?_⟩
      simp only [List.getElem_map, List.getElem_range]
      have hgt : t₀ < k - j := by omega
      have hle : k - j ≤ k := by omega
      have hdet0 := hHankel_det_gt (k - j) hgt hle
      have hiff := (zmodGaussSolve_spec (t := k - j) hp (hankelAug p (k - j) syns)).1
      cases hgs : zmodGaussSolve p (k - j) (hankelAug p (k - j) syns) with
      | none => simp
      | some _ => exfalso; exact (hiff.mpr (by simp [hgs])) hdet0
    have hgs_isSome : (zmodGaussSolve p t₀ (hankelAug p t₀ syns)).isSome = true :=
      (zmodGaussSolve_spec hp (hankelAug p t₀ syns)).1.mp hHankel_det_t₀
    obtain ⟨coeffs, hcoeffs_eq⟩ := Option.isSome_iff_exists.mp hgs_isSome
    obtain ⟨hcoeffs_len, _, hcoeffs_sol⟩ :=
      (zmodGaussSolve_spec hp (hankelAug p t₀ syns)).2 coeffs hcoeffs_eq
    -- Identify `coeffs` with the coefficients of the monic locator polynomial `∏ r, (X - C (α r))`.
    let Λ : Polynomial (ZMod p) := ∏ r : Fin t₀, (Polynomial.X - Polynomial.C (α r))
    have hΛ_monic : Λ.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (α r)
    have hΛ_deg : Λ.natDegree = t₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (α r)]
      simp
    have hΛ_eval : ∀ z : ZMod p,
        Λ.eval z = z ^ t₀ + ∑ c : Fin t₀, Λ.coeff c.val * z ^ c.val := by
      intro z
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
        hΛ_monic.coeff_natDegree, one_mul, add_comm, hΛ_deg, ← Fin.sum_univ_eq_sum_range]
    have hΛ_sol : TableMat p t₀ (hankelAug p t₀ syns) *ᵥ (fun c : Fin t₀ ↦ Λ.coeff c.val) =
        TableRhs p t₀ (hankelAug p t₀ syns) := by
      funext a
      have ha_rhs : TableRhs p t₀ (hankelAug p t₀ syns) a =
          -pronySyndrome (p := p) x (t₀ + a.val) := by
        have hlt : t₀ + a.val < 2 * k := by omega
        have hget := hsyn_get (t₀ + a.val) hlt
        have hrow : (hankelAug p t₀ syns).getD a.val [] =
            ((List.range t₀).map fun c ↦ syns.getD (a.val + c) 0 % p) ++
              [(p - syns.getD (t₀ + a.val) 0 % p) % p] := by
          rw [hankelAug, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a.isLt]
          rfl
        rw [tableRhs_apply, hrow, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
        simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
        have hmod_lt : syns.getD (t₀ + a.val) 0 % p < p := Nat.mod_lt _ hp.pos
        rw [ZMod.natCast_mod, Nat.cast_sub hmod_lt.le, ZMod.natCast_self, zero_sub,
          ZMod.natCast_mod, hget]
      rw [ha_rhs, hHankel_factor t₀ ht₀_le, hsyn_supp (t₀ + a.val)]
      have hM : ∀ c : Fin t₀,
          (((Matrix.of fun (r : Fin t₀) (c : Fin t₀) ↦ α r ^ c.val)ᵀ * Matrix.diagonal v *
            Matrix.of fun (r : Fin t₀) (c : Fin t₀) ↦ α r ^ c.val) a c) =
          ∑ r : Fin t₀, α r ^ a.val * v r * α r ^ c.val := by
        intro c
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_diagonal]
        simp only [Matrix.transpose_apply, Matrix.of_apply]
      simp only [Matrix.mulVec, dotProduct, hM]
      have hzero : ∑ r : Fin t₀, v r * α r ^ a.val * Λ.eval (α r) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hroot : Λ.eval (α r) = 0 := by
          simp only [Λ, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
        rw [hroot, mul_zero]
      have hexp : ∑ r : Fin t₀, v r * α r ^ a.val * Λ.eval (α r) =
          (∑ r : Fin t₀, v r * α r ^ (t₀ + a.val)) +
          ∑ c : Fin t₀, (∑ r : Fin t₀, α r ^ a.val * v r * α r ^ c.val) * Λ.coeff c.val := by
        simp_rw [hΛ_eval, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pow_add]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hexp] at hzero
      exact eq_neg_of_add_eq_zero_right hzero
    have hcoeffs_eq_Λ : (fun c : Fin t₀ ↦ ((coeffs.getD c.val 0 : ℕ) : ZMod p)) =
        fun c : Fin t₀ ↦ Λ.coeff c.val := by
      have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hHankel_det_t₀)
      exact Matrix.mulVec_injective_of_isUnit hu (hcoeffs_sol.trans hΛ_sol.symm)
    -- Therefore `supp` equals `List.ofFn (fun r => (emb r).val)`.
    let supp := (List.range n).filter fun idx ↦ decide (evalLocatorMod p coeffs (idx + 1) = 0)
    have heval_iff : ∀ idx (hidx : idx < n),
        evalLocatorMod p coeffs (idx + 1) = 0 ↔ (⟨idx, hidx⟩ : Fin n) ∈ S := by
      intro idx hidx
      have hev : ((evalLocatorMod p coeffs (idx + 1) : ℕ) : ZMod p) =
          Λ.eval ((idx + 1 : ℕ) : ZMod p) := by
        rw [evalLocatorMod_eq hp coeffs (idx + 1), hΛ_eval]
        congr 1
        · rw [hcoeffs_len]
        · refine Finset.sum_equiv (finCongr hcoeffs_len) (by simp) fun j _ ↦ ?_
          have hj := congrFun hcoeffs_eq_Λ (finCongr hcoeffs_len j)
          simpa using congrArg (· * ((idx + 1 : ℕ) : ZMod p) ^ j.val) hj
      have hltp : evalLocatorMod p coeffs (idx + 1) < p := Nat.mod_lt _ hp.pos
      constructor
      · intro h0
        have hΛ0 : Λ.eval ((idx + 1 : ℕ) : ZMod p) = 0 := by rw [← hev, h0, Nat.cast_zero]
        simp only [Λ, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Finset.prod_eq_zero_iff] at hΛ0
        rcases hΛ0 with ⟨r, _, hr⟩
        have heq_mod : (((idx + 1 : ℕ) : ZMod p)) = α r := sub_eq_zero.mp hr
        have h1 : idx + 1 < p := by omega
        have h2 : (emb r).val + 1 < p := by have := (emb r).isLt; omega
        have hv := congrArg ZMod.val heq_mod
        dsimp only [α] at hv
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        have hfin : (⟨idx, hidx⟩ : Fin n) = emb r := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact S.orderEmbOfFin_mem rfl r
      · intro hmem
        have hrange : Set.range emb = (S : Set (Fin n)) := S.range_orderEmbOfFin rfl
        have : (⟨idx, hidx⟩ : Fin n) ∈ Set.range emb := by rw [hrange]; exact hmem
        rcases this with ⟨r, hr⟩
        have hΛ0 : Λ.eval ((idx + 1 : ℕ) : ZMod p) = 0 := by
          have heq_α : ((idx + 1 : ℕ) : ZMod p) = α r := by
            have hv : (emb r).val = idx := congrArg Fin.val hr
            simp [α, hv]
          rw [heq_α]
          simp only [Λ, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
        have hmod0 : ((evalLocatorMod p coeffs (idx + 1) : ℕ) : ZMod p) = 0 := by rw [hev, hΛ0]
        exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hmod0) hltp
    have hsupp_eq : supp = List.ofFn fun r : Fin t₀ ↦ (emb r).val := by
      have hsort1 : supp.Pairwise (· < ·) :=
        List.Pairwise.filter _ List.pairwise_lt_range
      have hsort2 : (List.ofFn fun r : Fin t₀ ↦ (emb r).val).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.getElem_ofFn]
        exact emb.strictMono (show (⟨a, by simpa using ha⟩ : Fin t₀) < ⟨b, by simpa using hb⟩ from
          Fin.mk_lt_mk.mpr hab)
      have hperm : supp.Perm (List.ofFn fun r : Fin t₀ ↦ (emb r).val) := by
        refine (List.perm_ext_iff_of_nodup (hsort1.imp ne_of_lt)
          (hsort2.imp ne_of_lt)).mpr fun m ↦ ?_
        simp only [supp, List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_ofFn]
        constructor
        · rintro ⟨hm, h0⟩
          have hmem : (⟨m, hm⟩ : Fin n) ∈ S := (heval_iff m hm).mp h0
          have hrange : Set.range emb = (S : Set (Fin n)) := S.range_orderEmbOfFin rfl
          have : (⟨m, hm⟩ : Fin n) ∈ Set.range emb := by rw [hrange]; exact hmem
          rcases this with ⟨r, hr⟩
          exact ⟨r, congrArg Fin.val hr⟩
        · rintro ⟨r, rfl⟩
          exact ⟨(emb r).isLt, (heval_iff (emb r).val (emb r).isLt).mpr (S.orderEmbOfFin_mem rfl r)⟩
      have hpw_eq : ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· < ·) →
          l₂.Pairwise (· < ·) → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ hp _ _; exact hp.nil_eq
        | cons a as ih =>
          intro l₂ hp hs1 hs2
          cases l₂ with
          | nil => exact (hp.symm.nil_eq).symm
          | cons b bs =>
            have h1 := List.pairwise_cons.mp hs1
            have h2 := List.pairwise_cons.mp hs2
            have hab : a = b := by
              have ha_in : a ∈ b :: bs := hp.subset (by simp)
              have hb_in : b ∈ a :: as := hp.symm.subset (by simp)
              rcases List.mem_cons.mp ha_in with rfl | ha_bs
              · rfl
              · rcases List.mem_cons.mp hb_in with rfl | hb_as
                · rfl
                · exact absurd (h2.1 a ha_bs) (not_lt.mpr (le_of_lt (h1.1 b hb_as)))
            subst hab
            congr 1
            exact ih ((List.perm_cons a).mp hp) h1.2 h2.2
      exact hpw_eq hperm hsort1 hsort2
    have hsupp_len : supp.length = t₀ := by rw [hsupp_eq, List.length_ofFn]
    have hsupp_get : ∀ r : Fin t₀, supp.getD r.val 0 = (emb r).val := by
      intro r
      rw [hsupp_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact r.isLt),
        Option.getD_some, List.getElem_ofFn]
    -- Now the Vandermonde system recovers `v` uniquely!
    have hV_mat : TableMat p t₀ (vandermondeAug p supp syns) = (Matrix.vandermonde α)ᵀ := by
      ext r c
      have hrow : (vandermondeAug p supp syns).getD r.val [] =
          ((List.range t₀).map fun c ↦ powMod p (supp.getD c 0 + 1) r.val) ++
            [syns.getD r.val 0 % p] := by
        rw [vandermondeAug, hsupp_len, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range r.isLt]
        rfl
      rw [tableMat_apply]
      simp only [Matrix.transpose_apply, Matrix.vandermonde, Matrix.of_apply]
      rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [c.isLt]),
        List.getElem?_map, List.getElem?_range c.isLt]
      simp only [Option.map_some, Option.getD_some, powMod_of_ne_zero hp.ne_zero,
        ZMod.natCast_mod, Nat.cast_pow, hsupp_get c]
      rfl
    have hV_rhs : TableRhs p t₀ (vandermondeAug p supp syns) =
        (Matrix.vandermonde α)ᵀ *ᵥ v := by
      funext r
      have hr_lt : r.val < 2 * k := by omega
      have hget := hsyn_get r.val hr_lt
      have hrow : (vandermondeAug p supp syns).getD r.val [] =
          ((List.range t₀).map fun c ↦ powMod p (supp.getD c 0 + 1) r.val) ++
            [syns.getD r.val 0 % p] := by
        rw [vandermondeAug, hsupp_len, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range r.isLt]
        rfl
      rw [tableRhs_apply, hrow, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some, ZMod.natCast_mod]
      rw [hget, hsyn_supp r.val]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    have hV_det : (TableMat p t₀ (vandermondeAug p supp syns)).det ≠ 0 := by
      rw [hV_mat, Matrix.det_transpose]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj
    have hvs_isSome : (zmodGaussSolve p t₀ (vandermondeAug p supp syns)).isSome = true :=
      (zmodGaussSolve_spec hp (vandermondeAug p supp syns)).1.mp hV_det
    obtain ⟨vals, hvals_eq⟩ := Option.isSome_iff_exists.mp hvs_isSome
    obtain ⟨hvals_len, hvals_lt, hvals_sol⟩ :=
      (zmodGaussSolve_spec hp (vandermondeAug p supp syns)).2 vals hvals_eq
    have hvals_eq_v : ∀ r : Fin t₀, ((vals.getD r.val 0 : ℕ) : ZMod p) = v r := by
      have hu : IsUnit ((Matrix.vandermonde α)ᵀ) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [← hV_mat]; exact isUnit_iff_ne_zero.mpr hV_det)
      rw [hV_mat, hV_rhs] at hvals_sol
      exact congrFun (Matrix.mulVec_injective_of_isUnit hu hvals_sol)
    -- Finish by evaluating `pronyRecover` at coordinate `i`.
    rw [pronyRecover]
    dsimp only
    rw [hfind_t₀]
    dsimp only
    rw [hcoeffs_eq]
    dsimp only
    change (if supp.length = t₀ then
        match zmodGaussSolve p t₀ (vandermondeAug p supp syns) with
        | none => List.replicate n (0 : ℤ)
        | some vals => (List.range n).map fun i ↦
            match (List.range t₀).find? fun r ↦ decide (supp.getD r 0 = i) with
            | some r => centeredLift p (vals.getD r 0)
            | none => 0
      else List.replicate n (0 : ℤ)).getD i.val 0 = x i
    rw [ite_eq_left hsupp_len, hvals_eq]
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    simp only [Option.map_some, Option.getD_some]
    by_cases hiS : i ∈ S
    · have hrange : Set.range emb = (S : Set (Fin n)) := S.range_orderEmbOfFin rfl
      have : i ∈ Set.range emb := by rw [hrange]; exact hiS
      rcases this with ⟨r, hr⟩
      have hfind_r : ((List.range t₀).find? fun r' ↦ decide (supp.getD r' 0 = i.val)) =
          some r.val := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by rw [hsupp_get r, hr]; simp, r.val, by simp [r.isLt], by simp, fun q hq ↦ ?_⟩
        simp only [List.getElem_range]
        have hqt : q < t₀ := lt_trans hq r.isLt
        rw [hsupp_get ⟨q, hqt⟩]
        have hne : (emb ⟨q, hqt⟩).val ≠ i.val := by
          intro heq
          have : emb ⟨q, hqt⟩ = emb r := by rw [hr]; exact Fin.ext heq
          have hq_eq : q = r.val := congrArg Fin.val (emb.injective this)
          omega
        simp [hne]
      rw [hfind_r]
      dsimp only
      have hval_lt : vals.getD r.val 0 < p := by
        have hr_v : r.val < vals.length := by rw [hvals_len]; exact r.isLt
        have hmem : vals.getD r.val 0 ∈ vals := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_v, Option.getD_some]
          exact List.getElem_mem hr_v
        exact hvals_lt _ hmem
      have hval_eq : vals.getD r.val 0 = (v r).val := by
        have := congrArg ZMod.val (hvals_eq_v r)
        rwa [ZMod.val_natCast_of_lt hval_lt] at this
      rw [hval_eq, centeredLift_eq_valMinAbs]
      have hnat : 2 * (x (emb r)).natAbs < p := by
        have hle : (x (emb r)).natAbs ≤ β :=
          Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hxb (emb r))
        omega
      rw [← hr]
      exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hnat
    · have hx0 : x i = 0 := by
        by_contra hne
        exact hiS (mem_vecSupport.mpr hne)
      have hnone_r : ((List.range t₀).find? fun r' ↦ decide (supp.getD r' 0 = i.val)) = none := by
        rw [List.find?_eq_none]
        intro r' hr'
        have hr't : r' < t₀ := List.mem_range.mp hr'
        rw [hsupp_get ⟨r', hr't⟩]
        have hne : (emb ⟨r', hr't⟩).val ≠ i.val := fun heq ↦
          hiS (Fin.ext heq ▸ S.orderEmbOfFin_mem rfl ⟨r', hr't⟩)
        simp [hne]
      rw [hnone_r, hx0]

private theorem computableInPolyTime_evalLocatorMod :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ evalLocatorMod q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList encNat)) encNat) encNat := by
  let encQ := encPair (encPair encNat (encList encNat)) encNat
  have hq := ComputableInPolyTime.id' (encIn := encQ)
  have hp := hq.fst'.fst'
  have hc := hq.fst'.snd'
  have hz := hq.snd'
  have ht := (ComputableInPolyTime.length_list encNat).comp hc
  have htBin := ComputableInPolyTime.unary_to_binary.comp ht
  have hpowT := computableInPolyTime_powMod hp hz htBin
  let termFn : ((ℕ × List ℕ) × ℕ) → ℕ → ℕ := fun q j ↦
    (q.1.2.getD j 0 * powMod q.1.1 q.2 j) % q.1.1
  have hterm : ComputableInPolyTime (fun a : ((ℕ × List ℕ) × ℕ) × ℕ ↦ termFn a.1 a.2)
      (encPair encQ encUnary) encNat := by
    have ha := ComputableInPolyTime.id' (encIn := encPair encQ encUnary)
    have hcj := ComputableInPolyTime.listGetDWithInput (hc.comp ha.fst') ha.snd' 0
    have hjBin := ComputableInPolyTime.unary_to_binary.comp ha.snd'
    have hpowJ := computableInPolyTime_powMod (hp.comp ha.fst') (hz.comp ha.fst') hjBin
    exact ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.binary_mul' hcj hpowJ).prod (hp.comp ha.fst'))
  have hterms := ComputableInPolyTime.mapWithInput (f := termFn)
    (ComputableInPolyTime.range.comp ht) hterm
  have hsumZ := ComputableInPolyTime.intBin_sum.comp
    ((ComputableInPolyTime.map ComputableInPolyTime.intBin_natCast).comp hterms)
  have hsumMod := ComputableInPolyTime.intBin_emodNat' hsumZ hp
  have htot := ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.binary_add' hpowT hsumMod).prod hp)
  refine htot.of_enc_eq fun q ↦ ?_
  congr 1
  unfold evalLocatorMod
  have hsum_cast : ∀ (l : List ℕ) (p : ℕ),
      (((l.map fun x : ℕ ↦ (x : ℤ)).sum) % (p : ℤ)).toNat = l.sum % p := by
    intro l p
    have hs : (l.map fun x : ℕ ↦ (x : ℤ)).sum = (l.sum : ℤ) := by
      induction l with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
    rw [hs, ← Int.natCast_emod, Int.toNat_natCast]
  simp only [Function.comp_apply, termFn]
  rw [hsum_cast, Nat.add_mod_mod]

private theorem computableInPolyTime_hankelAug :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ ↦ hankelAug q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encUnary) (encList encNat)) (encList (encList encNat)) := by
  let encQ := encPair (encPair encNat encUnary) (encList encNat)
  have hq := ComputableInPolyTime.id' (encIn := encQ)
  have hp := hq.fst'.fst'
  have ht := hq.fst'.snd'
  have hsyns := hq.snd'
  let rowFn : ((ℕ × ℕ) × List ℕ) → ℕ → List ℕ := fun q r ↦
    ((List.range q.1.2).map fun c ↦ q.2.getD (r + c) 0 % q.1.1) ++
      [(q.1.1 - q.2.getD (q.1.2 + r) 0 % q.1.1) % q.1.1]
  have hrow : ComputableInPolyTime (fun a : ((ℕ × ℕ) × List ℕ) × ℕ ↦ rowFn a.1 a.2)
      (encPair encQ encUnary) (encList encNat) := by
    let encA := encPair encQ encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hpA := hp.comp ha.fst'
    have htA := ht.comp ha.fst'
    have hsA := hsyns.comp ha.fst'
    have hrA := ha.snd'
    let cellFn : (((ℕ × ℕ) × List ℕ) × ℕ) → ℕ → ℕ := fun a c ↦
      a.1.2.getD (a.2 + c) 0 % a.1.1.1
    have hcell : ComputableInPolyTime (fun b : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) ↦ cellFn b.1 b.2)
        (encPair encA encUnary) encNat := by
      have hb := ComputableInPolyTime.id' (encIn := encPair encA encUnary)
      have hidx := ComputableInPolyTime.unary_add.comp ((hrA.comp hb.fst').prod hb.snd')
      have hget := ComputableInPolyTime.listGetDWithInput (hsA.comp hb.fst') hidx 0
      exact ComputableInPolyTime.binary_mod.comp (hget.prod (hpA.comp hb.fst'))
    have hleft := ComputableInPolyTime.mapWithInput (f := cellFn)
      (ComputableInPolyTime.range.comp htA) hcell
    have htr := ComputableInPolyTime.unary_add.comp (htA.prod hrA)
    have hrhs0 := ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.listGetDWithInput hsA htr 0).prod hpA)
    have hrhs := ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.binary_sub' hpA hrhs0).prod hpA)
    have hsing := (ComputableInPolyTime.cons encNat).comp
      (hrhs.prod (ComputableInPolyTime.const ([] : List ℕ)))
    exact ((ComputableInPolyTime.listAppend encNat).comp (hleft.prod hsing)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWithInput (f := rowFn)
    (ComputableInPolyTime.range.comp ht) hrow).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_vandermondeAug :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List ℕ ↦ vandermondeAug q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList encUnary)) (encList encNat))
      (encList (encList encNat)) := by
  let encQ := encPair (encPair encNat (encList encUnary)) (encList encNat)
  have hq := ComputableInPolyTime.id' (encIn := encQ)
  have hp := hq.fst'.fst'
  have hsupp := hq.fst'.snd'
  have hsyns := hq.snd'
  have ht := (ComputableInPolyTime.length_list encUnary).comp hsupp
  let rowFn : ((ℕ × List ℕ) × List ℕ) → ℕ → List ℕ := fun q r ↦
    ((List.range q.1.2.length).map fun c ↦ powMod q.1.1 (q.1.2.getD c 0 + 1) r) ++
      [q.2.getD r 0 % q.1.1]
  have hrow : ComputableInPolyTime (fun a : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ rowFn a.1 a.2)
      (encPair encQ encUnary) (encList encNat) := by
    let encA := encPair encQ encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hpA := hp.comp ha.fst'
    have hsuppA := hsupp.comp ha.fst'
    have hsA := hsyns.comp ha.fst'
    have hrA := ha.snd'
    let cellFn : (((ℕ × List ℕ) × List ℕ) × ℕ) → ℕ → ℕ := fun a c ↦
      powMod a.1.1.1 (a.1.1.2.getD c 0 + 1) a.2
    have hcell : ComputableInPolyTime (fun b : ((((ℕ × List ℕ) × List ℕ) × ℕ) × ℕ) ↦ cellFn b.1 b.2)
        (encPair encA encUnary) encNat := by
      have hb := ComputableInPolyTime.id' (encIn := encPair encA encUnary)
      have hsc := ComputableInPolyTime.listGetDWithInput (hsuppA.comp hb.fst') hb.snd' 0
      have hbase := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hsc.prod (ComputableInPolyTime.const 1)))
      have hexp := ComputableInPolyTime.unary_to_binary.comp (hrA.comp hb.fst')
      exact computableInPolyTime_powMod (hpA.comp hb.fst') hbase hexp
    have hleft := ComputableInPolyTime.mapWithInput (f := cellFn)
      (ComputableInPolyTime.range.comp (ht.comp ha.fst')) hcell
    have hrhs := ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.listGetDWithInput hsA hrA 0).prod hpA)
    have hsing := (ComputableInPolyTime.cons encNat).comp
      (hrhs.prod (ComputableInPolyTime.const ([] : List ℕ)))
    exact ((ComputableInPolyTime.listAppend encNat).comp (hleft.prod hsing)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWithInput (f := rowFn)
    (ComputableInPolyTime.range.comp ht) hrow).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time computability certificate for `pronyRecover` (`poly(n)` recovery time). -/
theorem computableInPolyTime_pronyRecover :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ pronyRecover q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encNat) (encList encNat))
      (encList encIntBin) := by
  let encQ := encPair (encPair (encPair encUnary encUnary) encNat) (encList encNat)
  have hq := ComputableInPolyTime.id' (encIn := encQ)
  have hn := hq.fst'.fst'.fst'
  have hk := hq.fst'.fst'.snd'
  have hp := hq.fst'.snd'
  have hsyns := hq.snd'
  have hzeroVec := ComputableInPolyTime.replicate hn
    (ComputableInPolyTime.const (encOut := encIntBin) (0 : ℤ))
  have hcandTs : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ (List.range q.1.1.2).map fun i ↦ q.1.1.2 - i)
      encQ (encList encUnary) := by
    have hsub : ComputableInPolyTime
        (fun a : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ ↦ a.1.1.1.2 - a.2)
        (encPair encQ encUnary) encUnary :=
      ComputableInPolyTime.unary_sub.comp
        ((hk.comp (ComputableInPolyTime.fst encQ encUnary)).prod
          (ComputableInPolyTime.snd encQ encUnary))
    exact ComputableInPolyTime.mapWithInput
      (f := fun (q : ((ℕ × ℕ) × ℕ) × List ℕ) (i : ℕ) ↦ q.1.1.2 - i)
      (ComputableInPolyTime.range.comp hk) hsub
  let solveHankel : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ → Option (List ℕ) := fun a ↦
    zmodGaussSolve a.1.1.2 a.2 (hankelAug a.1.1.2 a.2 a.1.2)
  have hsolveHankel : ComputableInPolyTime solveHankel (encPair encQ encUnary)
      (encOption (encList encNat)) := by
    have ha := ComputableInPolyTime.id' (encIn := encPair encQ encUnary)
    have haug := computableInPolyTime_hankelAug.comp
      (((hp.comp ha.fst').prod ha.snd').prod (hsyns.comp ha.fst'))
    exact computableInPolyTime_zmodGaussSolve.comp
      (((hp.comp ha.fst').prod ha.snd').prod haug)
  have hfindT := ComputableInPolyTime.findWithInput
    (test := fun (q : ((ℕ × ℕ) × ℕ) × List ℕ) (t : ℕ) ↦ (solveHankel (q, t)).isSome)
    hcandTs (ComputableInPolyTime.optionIsSome hsolveHankel)
  -- Given `t`, compute `coeffs`, `supp`, `vals`, and scatter.
  let bodyT : (((ℕ × ℕ) × ℕ) × List ℕ) → ℕ → List ℤ := fun q t ↦
    match zmodGaussSolve q.1.2 t (hankelAug q.1.2 t q.2) with
    | none => List.replicate q.1.1.1 0
    | some coeffs =>
      let supp := (List.range q.1.1.1).filter fun i ↦
        decide (evalLocatorMod q.1.2 coeffs (i + 1) = 0)
      if supp.length = t then
        match zmodGaussSolve q.1.2 t (vandermondeAug q.1.2 supp q.2) with
        | none => List.replicate q.1.1.1 0
        | some vals =>
          (List.range q.1.1.1).map fun i ↦
            match (List.range t).find? fun r ↦ decide (supp.getD r 0 = i) with
            | some r => centeredLift q.1.2 (vals.getD r 0)
            | none => 0
      else List.replicate q.1.1.1 0
  have hbodyT : ComputableInPolyTime (fun a : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ ↦ bodyT a.1 a.2)
      (encPair encQ encUnary) (encList encIntBin) := by
    let encA := encPair encQ encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hzeroA := hzeroVec.comp ha.fst'
    let bodyC : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) → List ℕ → List ℤ := fun a coeffs ↦
      let supp := (List.range a.1.1.1.1).filter fun i ↦
        decide (evalLocatorMod a.1.1.2 coeffs (i + 1) = 0)
      if supp.length = a.2 then
        match zmodGaussSolve a.1.1.2 a.2 (vandermondeAug a.1.1.2 supp a.1.2) with
        | none => List.replicate a.1.1.1.1 0
        | some vals =>
          (List.range a.1.1.1.1).map fun i ↦
            match (List.range a.2).find? fun r ↦ decide (supp.getD r 0 = i) with
            | some r => centeredLift a.1.1.2 (vals.getD r 0)
            | none => 0
      else List.replicate a.1.1.1.1 0
    have hbodyC : ComputableInPolyTime
        (fun b : (((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) ↦ bodyC b.1 b.2)
        (encPair encA (encList encNat)) (encList encIntBin) := by
      let encB := encPair encA (encList encNat)
      have hb := ComputableInPolyTime.id' (encIn := encB)
      have hnB := hn.comp (ha.fst'.comp hb.fst')
      have hpB := hp.comp (ha.fst'.comp hb.fst')
      have hsB := hsyns.comp (ha.fst'.comp hb.fst')
      have htB := ha.snd'.comp hb.fst'
      have hcB := hb.snd'
      have hzeroB := hzeroA.comp hb.fst'
      have hrootTest : ComputableInPolyTime
          (fun c : ((((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × ℕ) ↦
            decide (evalLocatorMod c.1.1.1.1.2 c.1.2 (c.2 + 1) = 0))
          (encPair encB encUnary) encBool := by
        have hc := ComputableInPolyTime.id' (encIn := encPair encB encUnary)
        have hi1 := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add.comp (hc.snd'.prod (ComputableInPolyTime.const 1)))
        have hev := computableInPolyTime_evalLocatorMod.comp
          (((hpB.comp hc.fst').prod (hcB.comp hc.fst')).prod hi1)
        exact ComputableInPolyTime.decide_eq' hev (ComputableInPolyTime.const 0)
      have hsupp := ComputableInPolyTime.filterWithInput
        (test := fun (b : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) (i : ℕ) ↦
          decide (evalLocatorMod b.1.1.1.2 b.2 (i + 1) = 0))
        (ComputableInPolyTime.range.comp hnB) hrootTest
      have hcond := ComputableInPolyTime.unary_eq'
        ((ComputableInPolyTime.length_list encUnary).comp hsupp) htB
      have hVaug := computableInPolyTime_vandermondeAug.comp ((hpB.prod hsupp).prod hsB)
      have hVsolve := computableInPolyTime_zmodGaussSolve.comp ((hpB.prod htB).prod hVaug)
      let scatterFn : (((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) → List ℕ → List ℤ :=
        fun b vals ↦
          let supp := (List.range b.1.1.1.1.1).filter fun i ↦
            decide (evalLocatorMod b.1.1.1.2 b.2 (i + 1) = 0)
          (List.range b.1.1.1.1.1).map fun i ↦
            match (List.range b.1.2).find? fun r ↦ decide (supp.getD r 0 = i) with
            | some r => centeredLift b.1.1.1.2 (vals.getD r 0)
            | none => 0
      have hscatter : ComputableInPolyTime
          (fun c : ((((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × List ℕ) ↦ scatterFn c.1 c.2)
          (encPair encB (encList encNat)) (encList encIntBin) := by
        let encC := encPair encB (encList encNat)
        have hc := ComputableInPolyTime.id' (encIn := encC)
        have hsuppC := hsupp.comp hc.fst'
        have htC := htB.comp hc.fst'
        have hpC := hpB.comp hc.fst'
        have hvalsC := hc.snd'
        let scCoord : ((((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × List ℕ) → ℕ → ℤ :=
          fun c i ↦
            let supp := (List.range c.1.1.1.1.1.1).filter fun j ↦
              decide (evalLocatorMod c.1.1.1.1.2 c.1.2 (j + 1) = 0)
            match (List.range c.1.1.2).find? fun r ↦ decide (supp.getD r 0 = i) with
            | some r => centeredLift c.1.1.1.1.2 (c.2.getD r 0)
            | none => 0
        have hscCoord : ComputableInPolyTime
            (fun d : (((((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × List ℕ) × ℕ) ↦
              scCoord d.1 d.2)
            (encPair encC encUnary) encIntBin := by
          let encD := encPair encC encUnary
          have hd := ComputableInPolyTime.id' (encIn := encD)
          have hidxTest : ComputableInPolyTime
              (fun e : ((((((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ) ↦
                decide (((((List.range e.1.1.1.1.1.1.1.1).filter fun j ↦
                  decide (evalLocatorMod e.1.1.1.1.1.1.2 e.1.1.1.2 (j + 1) = 0))).getD e.2 0) =
                  e.1.2))
              (encPair encD encUnary) encBool := by
            have he := ComputableInPolyTime.id' (encIn := encPair encD encUnary)
            have hsr := ComputableInPolyTime.listGetDWithInput
              ((hsuppC.comp hd.fst').comp he.fst') he.snd' 0
            exact ComputableInPolyTime.unary_eq' hsr (hd.snd'.comp he.fst')
          have hfindR := ComputableInPolyTime.findWithInput
            (test := fun (d : ((((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × List ℕ) × ℕ) (r : ℕ) ↦
              decide (((((List.range d.1.1.1.1.1.1.1).filter fun j ↦
                decide (evalLocatorMod d.1.1.1.1.1.2 d.1.1.2 (j + 1) = 0))).getD r 0) = d.2))
            (ComputableInPolyTime.range.comp (htC.comp hd.fst')) hidxTest
          have hlift : ComputableInPolyTime
              (fun e : ((((((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ) ↦
                centeredLift e.1.1.1.1.1.1.2 (e.1.1.2.getD e.2 0))
              (encPair encD encUnary) encIntBin := by
            have he := ComputableInPolyTime.id' (encIn := encPair encD encUnary)
            have hv := ComputableInPolyTime.listGetDWithInput
              ((hvalsC.comp hd.fst').comp he.fst') he.snd' 0
            exact computableInPolyTime_centeredLift.comp
              (((hpC.comp hd.fst').comp he.fst').prod hv)
          have helimR := ComputableInPolyTime.optionElimWithInput
            (body := fun (d : ((((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × List ℕ) × ℕ) (r : ℕ) ↦
              centeredLift d.1.1.1.1.1.2 (d.1.2.getD r 0))
            hfindR (ComputableInPolyTime.const (0 : ℤ)) hlift
          refine helimR.of_enc_eq fun d ↦ ?_
          dsimp only [scCoord, Function.comp_def]
          cases (List.range d.1.1.1.2).find? _ <;> rfl
        exact (ComputableInPolyTime.mapWithInput (f := scCoord)
          (ComputableInPolyTime.range.comp (hnB.comp hc.fst')) hscCoord).of_enc_eq fun _ ↦ rfl
      have hbranch := ComputableInPolyTime.optionElimWithInput (body := scatterFn)
        hVsolve hzeroB hscatter
      refine (hcond.ite_decide hbranch hzeroB).of_enc_eq fun b ↦ ?_
      dsimp only [bodyC, scatterFn]
      simp only [Function.comp_apply]
      split_ifs <;> try rfl
      cases zmodGaussSolve _ _ _ <;> rfl
    have helimC := ComputableInPolyTime.optionElimWithInput (body := bodyC)
      hsolveHankel hzeroA hbodyC
    refine helimC.of_enc_eq fun a ↦ ?_
    dsimp only [bodyT, bodyC, solveHankel]
    cases zmodGaussSolve a.1.1.2 a.2 (hankelAug a.1.1.2 a.2 a.1.2) <;> rfl
  have helimT := ComputableInPolyTime.optionElimWithInput (body := bodyT) hfindT hzeroVec hbodyT
  refine helimT.of_enc_eq fun q ↦ ?_
  dsimp only [pronyRecover, bodyT, solveHankel]
  cases ((List.range q.1.1.2).map fun i ↦ q.1.1.2 - i).find? _ <;> rfl

/-- The deterministic `k`-sparse turnstile streaming algorithm (Theorem 3.2, `thm:fast`):
maintains `2k` power-sum syndromes modulo `pronyPrime n β` and recovers via `pronyRecover`. -/
@[expose] def pronyStreamAlg (n k β : ℕ) :
    Cslib.Streaming.Algorithm (Fin (2 * k) → ZMod (pronyPrime n β))
      (TurnstileUpdate n) (Fin n → ℤ) where
  init := 0
  update := pronyUpdate
  output s :=
    let syns := (List.range (2 * k)).map fun j ↦
      if hj : j < 2 * k then (s ⟨j, hj⟩).val else 0
    fun i ↦ (pronyRecover n k (pronyPrime n β) syns).getD i.val 0

/-- **Space bound for Theorem 3.2 (`thm:fast`)**: `pronyStreamAlg n k β` uses at most
`2 * k * Nat.clog 2 (pronyPrime n β)` bits (`Õ(k)` bits when `β ∈ poly(n)`). -/
theorem pronyStreamAlg_spaceLE (n k β m : ℕ) :
    (pronyStreamAlg n k β).SpaceLE m (2 * k * Nat.clog 2 (pronyPrime n β)) := by
  have : NeZero (pronyPrime n β) := ⟨(pronyPrime_spec n β).1.ne_zero⟩
  refine Cslib.Streaming.Algorithm.spaceLE_of_card_le ?_
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  calc pronyPrime n β ^ (2 * k)
      ≤ (2 ^ Nat.clog 2 (pronyPrime n β)) ^ (2 * k) :=
        Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two (pronyPrime n β)) (2 * k)
    _ = 2 ^ (2 * k * Nat.clog 2 (pronyPrime n β)) := by
        rw [← pow_mul, Nat.mul_comm]

/-- **Exactness for Theorem 3.2 (`thm:fast`)**: on every turnstile stream whose final vector
`x = streamVec stream` is `k`-sparse and entry-bounded by `β`, `pronyStreamAlg n k β` recovers
`x` deterministically and exactly. -/
theorem thm_fast (n k β : ℕ) (stream : List (TurnstileUpdate n))
    (hxb : InEntryBound β (streamVec stream)) (hxs : IsKSparse k (streamVec stream)) :
    (pronyStreamAlg n k β).run stream = streamVec stream := by
  obtain ⟨hp, hnp, h2β, _⟩ := pronyPrime_spec n β
  funext i
  change (pronyRecover n k (pronyPrime n β)
    ((List.range (2 * k)).map fun j ↦
      if hj : j < 2 * k then (stream.foldl pronyUpdate (0 : Fin (2 * k) → ZMod (pronyPrime n β))
        ⟨j, hj⟩).val else 0)).getD i.val 0 = streamVec stream i
  have hsyns : ((List.range (2 * k)).map fun j ↦
      if hj : j < 2 * k then (stream.foldl pronyUpdate (0 : Fin (2 * k) → ZMod (pronyPrime n β))
        ⟨j, hj⟩).val else 0) =
      (List.range (2 * k)).map fun j ↦
        (pronySyndrome (p := pronyPrime n β) (streamVec stream) j).val := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hj2k : j < 2 * k := List.mem_range.mp hj
    rw [dite_eq_left hj2k, pronyUpdate_foldl_eq]
  rw [hsyns]
  exact pronyRecover_eq_of_isKSparse hp hnp h2β (streamVec stream) hxb hxs i

end PronyRecovery

end Papers.arxiv_2307_03529
