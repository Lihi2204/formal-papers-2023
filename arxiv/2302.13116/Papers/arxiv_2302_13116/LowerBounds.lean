module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.LowerBoundsElem
public import Papers.arxiv_2302_13116.BarringtonGeneral
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit Lower Bounds: Non-Quasi-Aperiodic and Non-Solvable VPLs (Section 5.2, Part 3)

This module formalizes Propositions `prop notAC0` and `prop notsolvable` of Section 5.2 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* Proposition `prop notAC0`: if $L$ is not quasi-aperiodic, one can effectively compute a prime
  $m \ge 2$ such that $\mathsf{MOD}_m \le_{\mathrm{cd}} L$, hence $L \notin \mathsf{AC}^0$.
* Proposition `prop notsolvable`: if $(R_L, O_L)$ is not solvable, then $L$ is
  $\mathsf{NC}^1$-hard (via general Barrington's theorem) and hence $L \notin \mathsf{AC}^0$.

## Main definitions

* `computeModPrime`

## Main results

* `modLang_cdReduces_of_prime_group`, `prop_notAC0_exists`, `computeModPrime_spec`
* `exists_nonSolvable_subgroup_in_slice`, `isSolvableExtAlgebra_of_isQuasiAperiodic`,
  `prop_notsolvable`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open scoped commutatorElement

/-! ### Proposition `prop notAC0`: non-quasi-aperiodic VPLs reduce $\mathsf{MOD}_m$ -/

/-- Helper: context product along a Boolean list of commuting elements `(c₀, c₁)` with `c₀`
representing identity `e₀` and `c₁` representing generator `e₁` of a cyclic group of order `m`. -/
private theorem eval_mod_contexts {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) {c₀ c₁ : Context V} {e₀ e₁ : E.O}
    (h0 : f.toFunO c₀ = e₀) (h1 : f.toFunO c₁ = e₁)
    (hid : e₀ * e₀ = e₀ ∧ e₀ * e₁ = e₁ ∧ e₁ * e₀ = e₁) (l : List Bool) :
    let C : Context V := c₀ * (l.map fun b => if b then c₁ else c₀).prod
    C.left = c₀.left ++ l.flatMap (fun b => if b then c₁.left else c₀.left) ∧
    C.right = l.reverse.flatMap (fun b => if b then c₁.right else c₀.right) ++ c₀.right ∧
    f.toFunO C = if l.count true = 0 then e₀ else e₁ ^ (l.count true) := by
  induction l with
  | nil => simp [h0]
  | cons b l ih =>
    obtain ⟨ihl, ihr, ihf⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.reverse_cons,
      List.flatMap_append, List.flatMap_nil, List.append_nil]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Context.mul_left] at ihl ⊢
      have hl1 : ((l.map fun (b : Bool) => if b then c₁ else c₀).prod).left =
          l.flatMap (fun (b : Bool) => if b then c₁.left else c₀.left) :=
        List.append_cancel_left ihl
      rw [hl1]
      cases b <;> simp
    · simp only [Context.mul_right] at ihr ⊢
      have hr1 : ((l.map fun (b : Bool) => if b then c₁ else c₀).prod).right =
          l.reverse.flatMap (fun (b : Bool) => if b then c₁.right else c₀.right) :=
        List.append_cancel_right ihr
      rw [hr1]
      cases b <;> simp [List.append_assoc]
    · rw [map_mul, map_mul, h0]
      have htail : e₀ * f.toFunO ((l.map fun b => if b then c₁ else c₀).prod) =
          if l.count true = 0 then e₀ else e₁ ^ (l.count true) := by
        simpa [map_mul, h0] using ihf
      have hcomm : e₀ * f.toFunO (if b then c₁ else c₀) =
          f.toFunO (if b then c₁ else c₀) * e₀ := by
        cases b <;> simp [h0, h1, hid.1, hid.2.1, hid.2.2]
      rw [← mul_assoc, hcomm, mul_assoc, htail]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, h0,
          List.count_cons_of_ne (by decide : (false : Bool) ≠ true)]
        by_cases hc0 : l.count true = 0
        · simp only [hc0, ↓reduceIte]; exact hid.1
        · simp only [hc0, ↓reduceIte]
          cases hcnt : l.count true with
          | zero => exact absurd hcnt hc0
          | succ k => rw [pow_succ', ← mul_assoc, hid.2.1]
      | true =>
        simp only [↓reduceIte, h1, List.count_cons_self, Nat.succ_ne_zero]
        by_cases hc0 : l.count true = 0
        · simp only [hc0, ↓reduceIte]; rw [zero_add, pow_one, hid.2.2]
        · simp only [hc0, ↓reduceIte]; rw [pow_succ']

/-- Reduction from $\mathsf{MOD}_m$ to $L$ given any prime $m$ and a cyclic group of order $m$
inside $\psi_L(\mathrm{Con}(\Sigma)^{k, l})$ (core of Proposition `prop notAC0`,
`longversion.tex:3512`). -/
theorem modLang_cdReduces_of_prime_group {α : Type*} {V : VPAlphabet α} {L : Language α}
    (Eα : AlphabetEncoding α)
    {k l m : ℕ} (hm : Nat.Prime m)
    {G : Set (syntacticExtAlgebra V L).O}
    (hGsub : G ⊆ (syntacticHom V L).toFunO '' contextOfLengths V k l)
    (hGgrp : IsGroupSubset G) [Fintype (LocalGroup hGgrp)]
    (hdvd : m ∣ Fintype.card (LocalGroup hGgrp)) :
    CDReduces boolEncoding Eα (modLang m) L := by
  classical
  have : Fact (Nat.Prime m) := ⟨hm⟩
  obtain ⟨g₁, hg₁_ord⟩ := exists_prime_orderOf_dvd_card m hdvd
  let e₀ : (syntacticExtAlgebra V L).O := (1 : LocalGroup hGgrp).val
  let e₁ : (syntacticExtAlgebra V L).O := g₁.val
  have he_ne : e₀ ≠ e₁ := fun h => by
    have h1 : g₁ = 1 := LocalGroup.ext h.symm
    rw [h1, orderOf_one] at hg₁_ord
    exact hm.ne_one hg₁_ord.symm
  have hid : e₀ * e₀ = e₀ ∧ e₀ * e₁ = e₁ ∧ e₁ * e₀ = e₁ :=
    ⟨congrArg LocalGroup.val (mul_one (1 : LocalGroup hGgrp)),
     congrArg LocalGroup.val (one_mul g₁),
     congrArg LocalGroup.val (mul_one g₁)⟩
  have hpow_g1 : ∀ t : ℕ, 0 < t → e₁ ^ t = (g₁ ^ t).val := fun t ht => by
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => simp [e₁]
      | succ t =>
        rw [pow_succ _ (t + 1), pow_succ _ (t + 1)]
        change e₁ ^ (t + 1) * e₁ = (g₁ ^ (t + 1)).val * g₁.val
        rw [ih (Nat.succ_pos t)]
  obtain ⟨c₀, ⟨hc₀l, hc₀r⟩, hψc₀⟩ := hGsub (1 : LocalGroup hGgrp).mem
  obtain ⟨c₁, ⟨hc₁l, hc₁r⟩, hψc₁⟩ := hGsub g₁.mem
  -- Syntactic distinguishing context `(χ, z)` for `e₀ ≠ e₁`
  have hnot_eq : ¬ contextEquiv V L c₀ c₁ := fun h =>
    he_ne (hψc₀.symm.trans ((contextEquiv_iff_syntacticHom_eq.mp h).trans hψc₁))
  rw [contextEquiv_iff] at hnot_eq
  push Not at hnot_eq
  obtain ⟨χ, z, hχz⟩ := hnot_eq
  -- For each `i ∈ [1, m - 1]`, define `Li i = { w | w_i ∈ L }` raising `C(w)` to `i^(m-2)`.
  let repExp : ℕ → ℕ := fun i => i ^ (m - 2)
  have hrep_pos : ∀ i : ℕ, 1 ≤ i → 0 < repExp i := fun i hi =>
    Nat.pow_pos (by omega)
  let hUp : Bool → List α := fun b => if b then c₁.left else c₀.left
  let hDn : Bool → List α := fun b => if b then c₁.right else c₀.right
  have hUp_len : ∀ b, (hUp b).length = k := fun b => by cases b <;> simp [hUp, hc₀l, hc₁l]
  have hDn_len : ∀ b, (hDn b).length = l := fun b => by cases b <;> simp [hDn, hc₀r, hc₁r]
  let Li : Fin (m - 1) → Language Bool := fun idx =>
    let p := repExp (idx.val + 1)
    { w | χ.left ++ c₀.left ++ listPow (w.flatMap hUp) p ++ z.val ++
            listPow (w.reverse.flatMap hDn) p ++ c₀.right ++ χ.right ∈ L }
  have hLi_red : ∀ idx : Fin (m - 1), CDReduces boolEncoding Eα (Li idx) L := by
    intro idx
    let p := repExp (idx.val + 1)
    let M : ℕ → ℕ := fun r =>
      χ.left.length + k + p * (r * k) + z.val.length + p * (r * l) + l + χ.right.length
    refine CDReduces.of_localMap boolEncoding Eα M (by fun_prop) fun r => ?_
    let gen : Fin (M r) → (Fin r × (Bool → α)) ⊕ α := fun j =>
      if h1 : j.val < χ.left.length then .inr χ.left[j.val]
      else if h2 : j.val < χ.left.length + k then
        .inr (c₀.left[j.val - χ.left.length]'(by omega))
      else if h3 : j.val < χ.left.length + k + p * (r * k) then
        have h1pos : 0 < r * k := by
          by_contra h0; have : r * k = 0 := by omega
          rw [this, Nat.mul_zero] at h3; omega
        have hkpos : 0 < k := Nat.pos_of_mul_pos_left h1pos
        let off := (j.val - (χ.left.length + k)) % (r * k)
        let i : Fin r :=
          ⟨off / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ h1pos)⟩
        .inl (i, fun b => (hUp b)[off % k]'(by rw [hUp_len b]; exact Nat.mod_lt _ hkpos))
      else if h4 : j.val < χ.left.length + k + p * (r * k) + z.val.length then
        .inr (z.val[j.val - (χ.left.length + k + p * (r * k))]'(by omega))
      else if h5 : j.val < χ.left.length + k + p * (r * k) + z.val.length + p * (r * l) then
        have h1pos : 0 < r * l := by
          by_contra h0; have : r * l = 0 := by omega
          rw [this, Nat.mul_zero] at h5; omega
        have hlpos : 0 < l := Nat.pos_of_mul_pos_left h1pos
        have hrpos : 0 < r := Nat.pos_of_mul_pos_right h1pos
        let off := (j.val - (χ.left.length + k + p * (r * k) + z.val.length)) % (r * l)
        let i_rev := off / l
        let i : Fin r := ⟨r - 1 - i_rev, by
          rw [Nat.sub_sub]; exact Nat.sub_lt hrpos (Nat.add_pos_left Nat.one_pos _)⟩
        .inl (i, fun b => (hDn b)[off % l]'(by rw [hDn_len b]; exact Nat.mod_lt _ hlpos))
      else if h6 : j.val < χ.left.length + k + p * (r * k) + z.val.length + p * (r * l) + l then
        .inr (c₀.right[j.val - (χ.left.length + k + p * (r * k) + z.val.length + p * (r * l))]'(by
          omega))
      else
        .inr (χ.right[j.val -
          (χ.left.length + k + p * (r * k) + z.val.length + p * (r * l) + l)]'(by
          have := j.isLt; dsimp only [M] at this; omega))
    refine ⟨gen, fun w => ?_⟩
    have hflat_len : ∀ (f : Bool → List α) (c : ℕ), (∀ b, (f b).length = c) →
        ∀ u : List Bool, (u.flatMap f).length = u.length * c := fun f c hfc u => by
      induction u with
      | nil => simp
      | cons b u ih => simp [List.flatMap_cons, hfc b, ih, Nat.succ_mul, Nat.add_comm]
    have hflat_get : ∀ (f : Bool → List α) (c : ℕ) (hfc : ∀ b, (f b).length = c)
        (u : List Bool) (i t : ℕ) (hi : i < u.length) (ht : t < c)
        (hidx : i * c + t < (u.flatMap f).length),
        (u.flatMap f)[i * c + t] = (f u[i])[t]'(by rw [hfc]; exact ht) := by
      intro f c hfc u
      induction u with
      | nil => intro i _ hi; cases hi
      | cons b u ih =>
        intro i t hi ht hidx
        simp only [List.flatMap_cons]
        cases i with
        | zero =>
          simp only [zero_mul, zero_add, List.getElem_cons_zero]
          rw [List.getElem_append_left (by rw [hfc]; exact ht)]
        | succ i =>
          have hge : (f b).length ≤ (i + 1) * c + t := by rw [hfc, Nat.add_mul, one_mul]; omega
          rw [List.getElem_append_right hge]
          have hsub : (i + 1) * c + t - (f b).length = i * c + t := by
            rw [hfc, Nat.add_mul, one_mul]; omega
          have hidx' : i * c + t < (u.flatMap f).length := by
            simp only [List.flatMap_cons, List.length_append, hfc, Nat.add_mul, one_mul] at hidx
            omega
          simpa only [hsub, List.getElem_cons_succ] using
            ih i t (Nat.lt_of_succ_lt_succ hi) ht hidx'
    have hpow_get : ∀ (u : List α) (q t : ℕ) (hu : 0 < u.length) (ht : t < (listPow u q).length),
        (listPow u q)[t] = u[t % u.length]'(Nat.mod_lt t hu) := by
      intro u q
      induction q with
      | zero => intro t _ ht; simp [listPow_zero] at ht
      | succ q ih =>
        intro t hu ht
        have hsp : listPow u (q + 1) = listPow u q ++ u := listPow_succ' u q
        simp only [hsp]
        by_cases hlt : t < (listPow u q).length
        · rw [List.getElem_append_left hlt, ih t hu hlt]
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
          have hlen_q : (listPow u q).length = q * u.length := listPow_length u q
          have hlt' : ¬ t < q * u.length := by rwa [← hlen_q]
          have ht' : t < (q + 1) * u.length := by rwa [← listPow_length u (q + 1)]
          have hsub : t - q * u.length < u.length := by
            rw [Nat.add_mul, one_mul] at ht'; omega
          have hmod : t % u.length = t - (listPow u q).length := by
            rw [hlen_q]
            have : t = (t - q * u.length) + q * u.length := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
          congr 1; exact hmod.symm
    have huL : ((List.ofFn w).flatMap hUp).length = r * k := by
      simpa using hflat_len hUp k hUp_len (List.ofFn w)
    have hdL : ((List.ofFn w).reverse.flatMap hDn).length = r * l := by
      simpa using hflat_len hDn l hDn_len (List.ofFn w).reverse
    have hout : List.ofFn (fun j : Fin (M r) => (gen j).elim (fun q => q.2 (w q.1)) id) =
        χ.left ++ c₀.left ++ listPow ((List.ofFn w).flatMap hUp) p ++ z.val ++
          listPow ((List.ofFn w).reverse.flatMap hDn) p ++ c₀.right ++ χ.right := by
      refine List.ext_getElem
        (by simp [M, hc₀l, hc₀r, listPow_length, huL, hdL, Nat.add_assoc])
        fun t ht₁ ht₂ => ?_
      rw [List.getElem_ofFn]; dsimp only [gen]; split_ifs with h1 h2 h3 h4 h5 h6
      · simp only [Sum.elim_inr, id_eq]
        rw [List.getElem_append_left (by simp [hc₀l, hc₀r, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL]; omega),
          List.getElem_append_left (by simp [hc₀l]; omega),
          List.getElem_append_left h1]
      · simp only [Sum.elim_inr, id_eq]
        rw [List.getElem_append_left (by simp [hc₀l, hc₀r, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL]; omega),
          List.getElem_append_left (by simp [hc₀l]; omega),
          List.getElem_append_right (by omega)]
      · simp only [Sum.elim_inl]
        have h1pos : 0 < r * k := by
          by_contra h0; have hrk0 : r * k = 0 := by omega
          rw [hrk0, Nat.mul_zero, add_zero] at h3; exact h2 h3
        have hkpos : 0 < k := Nat.pos_of_mul_pos_left h1pos
        rw [List.getElem_append_left (by simp [hc₀l, hc₀r, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL]; omega),
          List.getElem_append_right (by simp [hc₀l]; omega)]
        rw [hpow_get _ p _ (by rw [huL]; exact h1pos)]
        have hoff : ((t - (χ.left.length + k)) % (r * k)) / k * k +
            ((t - (χ.left.length + k)) % (r * k)) % k = (t - (χ.left.length + k)) % (r * k) := by
          rw [Nat.mul_comm _ k]; exact Nat.div_add_mod _ k
        have hg := hflat_get hUp k hUp_len (List.ofFn w)
          (((t - (χ.left.length + k)) % (r * k)) / k) (((t - (χ.left.length + k)) % (r * k)) % k)
          (by
            rw [List.length_ofFn]
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k r]; exact Nat.mod_lt _ h1pos))
          (Nat.mod_lt _ hkpos) (by rw [hoff, huL]; exact Nat.mod_lt _ h1pos)
        simp only [List.length_append, hc₀l, huL]
        have hcongr : ∀ {xs : List α} {a b : ℕ} (h : a = b) (ha : a < xs.length),
            xs[a]'ha = xs[b]'(h ▸ ha) := fun h _ => by subst h; rfl
        simpa [List.getElem_ofFn] using hg.symm.trans (hcongr hoff _)
      · simp only [Sum.elim_inr, id_eq]
        rw [List.getElem_append_left (by simp [hc₀l, hc₀r, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL]; omega),
          List.getElem_append_right (by simp [hc₀l, listPow_length, huL]; omega)]
        simp only [List.length_append, hc₀l, listPow_length, huL]
      · simp only [Sum.elim_inl]
        have h1pos : 0 < r * l := by
          by_contra h0; have hrl0 : r * l = 0 := by omega
          rw [hrl0, Nat.mul_zero, add_zero] at h5; exact h4 h5
        have hlpos : 0 < l := Nat.pos_of_mul_pos_left h1pos
        have hrpos : 0 < r := Nat.pos_of_mul_pos_right h1pos
        rw [List.getElem_append_left (by simp [hc₀l, hc₀r, listPow_length, huL, hdL]; omega),
          List.getElem_append_left (by simp [hc₀l, listPow_length, huL, hdL]; omega),
          List.getElem_append_right (by simp [hc₀l, listPow_length, huL]; omega)]
        rw [hpow_get _ p _ (by rw [hdL]; exact h1pos)]
        let base := χ.left.length + k + p * (r * k) + z.val.length
        have hoff : ((t - base) % (r * l)) / l * l + ((t - base) % (r * l)) % l =
            (t - base) % (r * l) := by
          rw [Nat.mul_comm _ l]; exact Nat.div_add_mod _ l
        have hi_lt : ((t - base) % (r * l)) / l < (List.ofFn w).reverse.length := by
          rw [List.length_reverse, List.length_ofFn]
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm l r]; exact Nat.mod_lt _ h1pos)
        have hg := hflat_get hDn l hDn_len (List.ofFn w).reverse
          (((t - base) % (r * l)) / l) (((t - base) % (r * l)) % l)
          hi_lt (Nat.mod_lt _ hlpos) (by rw [hoff, hdL]; exact Nat.mod_lt _ h1pos)
        simp only [List.length_append, hc₀l, listPow_length, huL, hdL]
        have hrev_get : ((List.ofFn w).reverse)[((t - base) % (r * l)) / l] =
            w ⟨r - 1 - ((t - base) % (r * l)) / l, by
              rw [Nat.sub_sub]; exact Nat.sub_lt hrpos (Nat.add_pos_left Nat.one_pos _)⟩ := by
          rw [List.getElem_reverse]; simp
        rw [← hrev_get]
        have hcongr : ∀ {xs : List α} {a b : ℕ} (h : a = b) (ha : a < xs.length),
            xs[a]'ha = xs[b]'(h ▸ ha) := fun h _ => by subst h; rfl
        simpa [base] using hg.symm.trans (hcongr hoff _)
      · simp only [Sum.elim_inr, id_eq]
        rw [List.getElem_append_left (by simp [hc₀l, hc₀r, listPow_length, huL, hdL]; omega),
          List.getElem_append_right (by simp [hc₀l, listPow_length, huL, hdL]; omega)]
        simp only [List.length_append, hc₀l, listPow_length, huL, hdL]
      · simp only [Sum.elim_inr, id_eq]
        rw [List.getElem_append_right (by simp [hc₀l, hc₀r, listPow_length, huL, hdL]; omega)]
        simp only [List.length_append, hc₀l, hc₀r, listPow_length, huL, hdL]
    rw [hout]; rfl
  -- Evaluate `w ∈ Li idx` using `eval_mod_contexts` and Fermat's Little Theorem!
  have hLi_eval : ∀ (idx : Fin (m - 1)) (w : List Bool),
      (m ∣ w.count true → (w ∈ Li idx ↔ (χ.apply (c₀.apply z)).val ∈ L)) ∧
      (w.count true % m = idx.val + 1 → (w ∈ Li idx ↔ (χ.apply (c₁.apply z)).val ∈ L)) := by
    intro idx w
    let p := repExp (idx.val + 1)
    have hp_pos : 0 < p := hrep_pos (idx.val + 1) (by omega)
    let C : Context V := c₀ * (listPow w p |>.map fun b => if b then c₁ else c₀).prod
    obtain ⟨hCl, hCr, hCf⟩ := eval_mod_contexts (syntacticHom V L) hψc₀ hψc₁ hid (listPow w p)
    have hfm_pow : ∀ (g : Bool → List α) (l : List Bool) (q : ℕ),
        (listPow l q).flatMap g = listPow (l.flatMap g) q := fun g l q => by
      induction q with
      | zero => simp [listPow_zero]
      | succ q ih => simp [listPow_succ, List.flatMap_append, ih]
    have hrev_pow : ∀ (l : List Bool) (q : ℕ), (listPow l q).reverse = listPow l.reverse q := by
      intro l q; induction q with
      | zero => simp [listPow_zero]
      | succ q ih =>
        rw [listPow_succ, List.reverse_append, ih, listPow_succ']
    have hcnt_pow : (listPow w p).count true = p * w.count true := by
      induction p with
      | zero => simp [listPow_zero]
      | succ q ih =>
        rw [listPow_succ, List.count_append, ih, Nat.succ_mul, Nat.add_comm]
    have hword_eq : χ.left ++ c₀.left ++ listPow (w.flatMap hUp) p ++ z.val ++
          listPow (w.reverse.flatMap hDn) p ++ c₀.right ++ χ.right =
        (χ.apply (C.apply z)).val := by
      dsimp only [C, hUp, hDn]
      simp only [Context.apply_val, hCl, hCr, hfm_pow, hrev_pow, List.append_assoc]
    have hmem_of_op : ∀ d : Context V, (syntacticHom V L).toFunO C = (syntacticHom V L).toFunO d →
        (w ∈ Li idx ↔ (χ.apply (d.apply z)).val ∈ L) := fun d hCd => by
      change (χ.left ++ c₀.left ++ listPow (w.flatMap hUp) p ++ z.val ++
          listPow (w.reverse.flatMap hDn) p ++ c₀.right ++ χ.right ∈ L) ↔ _
      rw [hword_eq]
      have hrel := contextEquiv_iff_syntacticHom_eq.mpr hCd χ z
      simpa only [Context.mul_apply] using hrel
    constructor
    · intro hdvd_w
      refine hmem_of_op c₀ (hCf.trans ?_)
      rw [hcnt_pow, hψc₀]
      split_ifs with h0
      · rfl
      · have hmdvd : m ∣ p * w.count true := dvd_mul_of_dvd_right hdvd_w p
        rw [hpow_g1 _ (Nat.pos_of_ne_zero h0)]
        have : g₁ ^ (p * w.count true) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hg₁_ord ▸ hmdvd)
        rw [this]
    · intro hmod_w
      refine hmem_of_op c₁ (hCf.trans ?_)
      rw [hcnt_pow, hψc₁]
      have hne0 : p * w.count true ≠ 0 := fun h => by
        rcases mul_eq_zero.mp h with h1 | h2
        · omega
        · rw [h2, Nat.zero_mod] at hmod_w; omega
      simp only [hne0, ↓reduceIte]
      -- Fermat's Little Theorem in `ZMod m`: `(idx.val + 1)^(m-2) * (idx.val + 1) ≡ 1 [MOD m]`
      have hflt : (p * w.count true) % m = 1 := by
        have hpos_i : 1 ≤ idx.val + 1 := by omega
        have hlt_m : idx.val + 1 < m := by omega
        have hcast_ne : ((idx.val + 1 : ℕ) : ZMod m) ≠ 0 := by
          intro hz
          have hd := (ZMod.natCast_eq_zero_iff (idx.val + 1) m).mp hz
          have := Nat.le_of_dvd (by omega) hd; omega
        have hpow_z : ((idx.val + 1 : ℕ) : ZMod m) ^ (m - 1) = 1 :=
          ZMod.pow_card_sub_one_eq_one hcast_ne
        have h1 : ((p * w.count true : ℕ) : ZMod m) = (1 : ZMod m) := by
          have hw_z : ((w.count true : ℕ) : ZMod m) = ((idx.val + 1 : ℕ) : ZMod m) := by
            rw [← ZMod.natCast_mod, hmod_w]
          have hm2 : m - 2 + 1 = m - 1 := by have := hm.two_le; omega
          simp only [p, repExp, Nat.cast_mul, Nat.cast_pow, hw_z, ← pow_succ, hm2, hpow_z]
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_one] at h2
        exact h2
      have hpow_eq : g₁ ^ (p * w.count true) = g₁ := by
        have hdiv := (Nat.div_add_mod (p * w.count true) m).symm
        rw [hflt] at hdiv
        conv_lhs => rw [hdiv]
        rw [pow_add, pow_mul, ← hg₁_ord, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
      rw [hpow_g1 _ (Nat.pos_of_ne_zero hne0), hpow_eq]
  -- Combine `Li idx` over `idx : Fin (m - 1)` depending on whether `χ.apply (c₀.apply z) ∈ L`!
  by_cases hc0L : (χ.apply (c₀.apply z)).val ∈ L
  · have hc1L : (χ.apply (c₁.apply z)).val ∉ L := fun h => by
      simp only [Context.mul_apply] at hχz; tauto
    have heq : modLang m = { w | ∀ idx ∈ (Finset.univ : Finset (Fin (m - 1))), w ∈ Li idx } := by
      ext w
      simp only [mem_modLang, Finset.mem_univ, forall_true_left]
      constructor
      · intro hdvd idx; exact (hLi_eval idx w).1 hdvd |>.mpr hc0L
      · intro hall
        by_contra hndvd
        have hmod_pos : 0 < w.count true % m := Nat.pos_of_ne_zero fun h0 =>
          hndvd (Nat.dvd_of_mod_eq_zero h0)
        have hmod_lt : w.count true % m < m := Nat.mod_lt _ hm.pos
        let idx : Fin (m - 1) := ⟨w.count true % m - 1, by omega⟩
        exact hc1L ((hLi_eval idx w).2 (by dsimp only [idx]; omega) |>.mp (hall idx))
    rw [heq]
    exact CDReduces.biInter_finset Finset.univ Li L fun idx _ => hLi_red idx
  · have hc1L : (χ.apply (c₁.apply z)).val ∈ L := by
      simp only [Context.mul_apply] at hχz; tauto
    have heq : modLang m = { w | ∀ idx ∈ (Finset.univ : Finset (Fin (m - 1))), w ∈ (Li idx)ᶜ } := by
      ext w
      simp only [mem_modLang, Finset.mem_univ, forall_true_left]
      constructor
      · intro hdvd idx hw; exact hc0L ((hLi_eval idx w).1 hdvd |>.mp hw)
      · intro hall
        by_contra hndvd
        have hmod_pos : 0 < w.count true % m := Nat.pos_of_ne_zero fun h0 =>
          hndvd (Nat.dvd_of_mod_eq_zero h0)
        have hmod_lt : w.count true % m < m := Nat.mod_lt _ hm.pos
        let idx : Fin (m - 1) := ⟨w.count true % m - 1, by omega⟩
        exact hall idx ((hLi_eval idx w).2 (by dsimp only [idx]; omega) |>.mpr hc1L)
    rw [heq]
    exact CDReduces.biInter_finset Finset.univ (fun idx => (Li idx)ᶜ) L
      fun idx _ => (hLi_red idx).compl

/-- Proposition `prop notAC0` (semantic version, `longversion.tex:3512`): if $L$ is a VPL that is
not quasi-aperiodic, there exists a prime $m \ge 2$ with $\mathsf{MOD}_m \le_{\mathrm{cd}} L$
(hence $L \notin \mathsf{AC}^0$). -/
theorem prop_notAC0_exists {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (Eα : AlphabetEncoding α) (hL : IsVPL V L) (hnot : ¬ IsQuasiAperiodicVPL V L) :
    ∃ m : ℕ, 2 ≤ m ∧ Nat.Prime m ∧ CDReduces boolEncoding Eα (modLang m) L ∧ ¬ InAC0 Eα L := by
  classical
  have hfinO := (finite_syntacticR_of_isVPL hL).2
  rw [isQuasiAperiodicVPL_iff] at hnot
  push Not at hnot
  obtain ⟨k, l, G, hGsub, hGgrp, hnt⟩ := hnot
  have : Fintype (LocalGroup hGgrp) := Fintype.ofFinite _
  have hcard : 2 ≤ Fintype.card (LocalGroup hGgrp) := by
    by_contra hlt
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    have hle1 : Fintype.card (LocalGroup hGgrp) ≤ 1 := by omega
    have : Subsingleton (LocalGroup hGgrp) := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact hab (congrArg LocalGroup.val (Subsingleton.elim (⟨a, ha⟩ : LocalGroup hGgrp) ⟨b, hb⟩))
  let m := Nat.minFac (Fintype.card (LocalGroup hGgrp))
  have hm : Nat.Prime m := Nat.minFac_prime (by omega)
  have hdvd : m ∣ Fintype.card (LocalGroup hGgrp) := Nat.minFac_dvd _
  have hred := modLang_cdReduces_of_prime_group Eα hm hGsub hGgrp hdvd
  have hredBool : CDReducesBool (modLang m) (encodeLang Eα L) := by
    simpa [cdReduces_iff, encodeLang_boolEncoding] using hred
  exact ⟨m, hm.two_le, hm, hred, fun hAC0 => modLang_not_inAC0 hm.two_le (hredBool.mem_AC0 hAC0)⟩

/-- Computable procedure for Proposition `prop notAC0` (`longversion.tex:3512`): given a DVPA `A`,
finds a nontrivial group `U` inside some $\psi_L(\mathrm{Con}^{k,l})$ (if `A` is not
quasi-aperiodic) and returns its smallest prime factor `m = Nat.minFac U.card ≥ 2`. -/
def computeModPrime {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : Option ℕ :=
  let f := computedSyntacticHom A
  let feΓ : FinEnum (Option (LeMonoid (ComputedSyntacticR A)
      (computedSyntacticExtAlgebra A) × Option α)) :=
    @finEnumOption (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A) × Option α)
      (@FinEnum.prod (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A))
        (Option α) _ finEnumOption)
  let repOf : (computedSyntacticExtAlgebra A).O → SemilinearRep 2 := fun e =>
    @dvpaMarkedParikhRep α (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A))
      (Option (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A) × Option α))
      _ _ feΓ _ _ V (dvpaLe f e)
  (FinEnum.toList (Finset (computedSyntacticExtAlgebra A).O)).findSome? fun U =>
    if isNontrivialGroupFinset U then
      match (FinEnum.toList (computedSyntacticExtAlgebra A).O).filter (fun e => decide (e ∈ U)) with
      | [] => none
      | e₀ :: rest =>
        (decideSemilinearInterWitness (repOf e₀) (rest.map repOf)).map fun _ =>
          Nat.minFac U.card
    else none

/-- Soundness and completeness of `computeModPrime` (Proposition `prop notAC0`,
`longversion.tex:3512`). -/
theorem computeModPrime_spec {α Q Γ : Type} [FinEnum α] [DecidableEq α]
    [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (Eα : AlphabetEncoding α) :
    (computeModPrime A = none ↔ IsQuasiAperiodicVPL V A.language) ∧
    (∀ m : ℕ, computeModPrime A = some m →
      2 ≤ m ∧ Nat.Prime m ∧ CDReduces boolEncoding Eα (modLang m) A.language ∧
        ¬ InAC0 Eα A.language) := by
  obtain ⟨iso, _, hbijO, hiso_hom, _⟩ := computedSyntactic_iso A
  let f := computedSyntacticHom A
  let feΓ : FinEnum (Option (LeMonoid (ComputedSyntacticR A)
      (computedSyntacticExtAlgebra A) × Option α)) :=
    @finEnumOption (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A) × Option α)
      (@FinEnum.prod (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A))
        (Option α) _ finEnumOption)
  let repOf : (computedSyntacticExtAlgebra A).O → SemilinearRep 2 := fun e =>
    @dvpaMarkedParikhRep α (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A))
      (Option (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A) × Option α))
      _ _ feΓ _ _ V (dvpaLe f e)
  have hEqO : ∀ c : Context V, iso.toFunO (f.toFunO c) = (syntacticHom V A.language).toFunO c :=
    fun c => congrArg (fun h : FreeExtHom V (syntacticExtAlgebra V A.language) => h.toFunO c)
      hiso_hom
  have hrep_iff : ∀ (e : (computedSyntacticExtAlgebra A).O) (p : Fin 2 → ℕ),
      p ∈ (repOf e).toSet ↔ e ∈ f.toFunO '' contextOfLengths V (p 0) (p 1) := by
    intro e p
    have hsp := @dvpaMarkedParikhRep_spec α
      (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A))
      (Option (LeMonoid (ComputedSyntacticR A) (computedSyntacticExtAlgebra A) × Option α))
      _ _ _ feΓ _ V (dvpaLe f e)
    dsimp only [repOf]
    rw [hsp]
    simp only [Set.mem_ofPred_eq, dvpaLe_language]
    constructor
    · rintro ⟨u, v, ⟨c, hceq, hfe⟩, hp0, hp1⟩
      have hlen_u : u.length = c.left.length := by
        by_contra hne
        wlog hlt : u.length < c.left.length generalizing u v c
        · have hgt : c.left.length < u.length := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
          have hget := congrArg (fun l => l[c.left.length]?) hceq
          have hl : (u.map some ++ [none] ++ v.map some)[c.left.length]? =
              some (some u[c.left.length]) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
              List.getElem?_eq_getElem hgt]; rfl
          have hr : (c.left.map some ++ [none] ++ c.right.map some)[c.left.length]? =
              some none := by
            rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
          rw [hl, hr] at hget; cases hget
        have hget := congrArg (fun l => l[u.length]?) hceq
        have hl : (u.map some ++ [none] ++ v.map some)[u.length]? = some none := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        have hr : (c.left.map some ++ [none] ++ c.right.map some)[u.length]? =
            some (some c.left[u.length]) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
            List.getElem?_eq_getElem hlt]; rfl
        rw [hl, hr] at hget; cases hget
      have hlen_v : v.length = c.right.length := by
        have := congrArg List.length hceq
        simp only [List.length_append, List.length_map, List.length_singleton] at this; omega
      exact ⟨c, ⟨by omega, by omega⟩, hfe⟩
    · rintro ⟨c, ⟨hcl, hcr⟩, hfe⟩
      exact ⟨c.left, c.right, ⟨c, rfl, hfe⟩, hcl.symm, hcr.symm⟩
  have hqa_iff : IsQuasiAperiodicExtHom f ↔ IsQuasiAperiodicVPL V A.language := by
    constructor
    · intro hf k l G hGsub hGgrp
      let G' : Set (computedSyntacticExtAlgebra A).O := iso.toFunO ⁻¹' G
      have hG'sub : G' ⊆ f.toFunO '' contextOfLengths V k l := by
        intro e he
        obtain ⟨c, hc, hfc⟩ := hGsub he
        exact ⟨c, hc, hbijO.1 (by rw [hEqO c, hfc])⟩
      have hG'grp : IsGroupSubset G' := by
        obtain ⟨e, heG, hmul, hid, hinv⟩ := hGgrp
        obtain ⟨e', he'⟩ := hbijO.2 e
        refine ⟨e', by change iso.toFunO e' ∈ G; rwa [he'], ?_, ?_, ?_⟩
        · intro x hx y hy; change iso.toFunO (x * y) ∈ G; rw [map_mul]; exact hmul _ hx _ hy
        · intro x hx
          exact ⟨hbijO.1 (by rw [map_mul, he']; exact (hid _ hx).1),
                 hbijO.1 (by rw [map_mul, he']; exact (hid _ hx).2)⟩
        · intro x hx
          obtain ⟨y, hyG, hxy, hyx⟩ := hinv (iso.toFunO x) hx
          obtain ⟨y', hy'⟩ := hbijO.2 y
          exact ⟨y', by change iso.toFunO y' ∈ G; rwa [hy'],
            hbijO.1 (by rw [map_mul, hy', he']; exact hxy),
            hbijO.1 (by rw [map_mul, hy', he']; exact hyx)⟩
      have htriv := hf k l G' hG'sub hG'grp
      intro a ha b hb
      obtain ⟨a', rfl⟩ := hbijO.2 a
      obtain ⟨b', rfl⟩ := hbijO.2 b
      exact congrArg iso.toFunO (htriv ha hb)
    · intro hs k l G hGsub hGgrp
      let G' : Set (syntacticExtAlgebra V A.language).O := iso.toFunO '' G
      have hG'sub : G' ⊆ (syntacticHom V A.language).toFunO '' contextOfLengths V k l := by
        rintro _ ⟨e, he, rfl⟩
        obtain ⟨c, hc, rfl⟩ := hGsub he
        exact ⟨c, hc, (hEqO c).symm⟩
      have hG'grp : IsGroupSubset G' := by
        obtain ⟨e, heG, hmul, hid, hinv⟩ := hGgrp
        refine ⟨iso.toFunO e, ⟨e, heG, rfl⟩, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          exact ⟨x * y, hmul x hx y hy, map_mul iso.toFunO x y⟩
        · rintro _ ⟨x, hx, rfl⟩
          exact ⟨by rw [← map_mul, (hid x hx).1], by rw [← map_mul, (hid x hx).2]⟩
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hxy, hyx⟩ := hinv x hx
          exact ⟨iso.toFunO y, ⟨y, hy, rfl⟩,
            by rw [← map_mul, hxy], by rw [← map_mul, hyx]⟩
      have htriv := hs k l G' hG'sub hG'grp
      intro a ha b hb
      exact hbijO.1 (htriv ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  have hsound_all : ∀ m : ℕ, computeModPrime A = some m →
      ¬ IsQuasiAperiodicVPL V A.language ∧
      2 ≤ m ∧ Nat.Prime m ∧ CDReduces boolEncoding Eα (modLang m) A.language ∧
        ¬ InAC0 Eα A.language := by
    intro m hm_some
    unfold computeModPrime at hm_some
    obtain ⟨U, _, hUres⟩ := List.exists_of_findSome?_eq_some hm_some
    dsimp only at hUres
    split_ifs at hUres with hgrp
    · obtain ⟨hG, hnt⟩ := (isNontrivialGroupFinset_iff U).mp hgrp
      cases hfilt : (FinEnum.toList (computedSyntacticExtAlgebra A).O).filter
          (fun e => decide (e ∈ U)) with
      | nil => rw [hfilt] at hUres; cases hUres
      | cons e₀ rest =>
        rw [hfilt] at hUres
        change Option.map (fun _ => Nat.minFac U.card)
          (decideSemilinearInterWitness (repOf e₀) (rest.map repOf)) = some m at hUres
        cases hinter : decideSemilinearInterWitness (repOf e₀) (rest.map repOf) with
        | none => rw [hinter] at hUres; cases hUres
        | some p =>
          rw [hinter] at hUres
          injection hUres with hm_eq; subst hm_eq
          obtain ⟨hp_e0, hp_rest⟩ := (decideSemilinearInterWitness_spec _ _).1 p hinter
          let G' : Set (syntacticExtAlgebra V A.language).O := iso.toFunO '' (U : Set _)
          have hG'sub :
              G' ⊆ (syntacticHom V A.language).toFunO '' contextOfLengths V (p 0) (p 1) := by
            rintro _ ⟨e, he, rfl⟩
            have he_filt : e ∈ e₀ :: rest := by
              rw [← hfilt, List.mem_filter]; exact ⟨FinEnum.mem_toList e, decide_eq_true he⟩
            have hpe : p ∈ (repOf e).toSet := by
              rcases List.mem_cons.mp he_filt with rfl | hrest
              · exact hp_e0
              · exact hp_rest (repOf e) (List.mem_map_of_mem hrest)
            obtain ⟨c, hc, hfc⟩ := (hrep_iff e p).mp hpe
            exact ⟨c, hc, by rw [← hEqO, hfc]⟩
          have hG'grp : IsGroupSubset G' := by
            obtain ⟨e, heU, hmul, hid, hinv⟩ := hG
            refine ⟨iso.toFunO e, ⟨e, heU, rfl⟩, ?_, ?_, ?_⟩
            · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
              exact ⟨x * y, hmul x hx y hy, map_mul iso.toFunO x y⟩
            · rintro _ ⟨x, hx, rfl⟩
              exact ⟨by rw [← map_mul, (hid x hx).1], by rw [← map_mul, (hid x hx).2]⟩
            · rintro _ ⟨x, hx, rfl⟩
              obtain ⟨y, hy, hxy, hyx⟩ := hinv x hx
              exact ⟨iso.toFunO y, ⟨y, hy, rfl⟩,
                by rw [← map_mul, hxy], by rw [← map_mul, hyx]⟩
          let eEquiv : U ≃ LocalGroup hG'grp :=
            Equiv.ofBijective (fun x => ⟨iso.toFunO x.1, ⟨x.1, x.2, rfl⟩⟩)
              ⟨fun x y h => Subtype.ext (hbijO.1 (congrArg LocalGroup.val h)),
               fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
          let _instFinLG : Fintype (LocalGroup hG'grp) := Fintype.ofEquiv U eEquiv
          have hcard_eq : Fintype.card (LocalGroup hG'grp) = U.card := by
            rw [← Fintype.card_congr eEquiv, Fintype.card_coe]
          have hcard_ge2 : 2 ≤ U.card := by
            by_contra hlt
            apply hnt
            exact Finset.card_le_one.mp (by omega)
          have hnot_qa : ¬ IsQuasiAperiodicVPL V A.language := fun hqa => by
            have htriv := hqa (p 0) (p 1) G' hG'sub hG'grp
            apply hnt
            intro a ha b hb
            exact hbijO.1 (htriv ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
          have hprime : Nat.Prime (Nat.minFac U.card) := Nat.minFac_prime (by omega)
          have hdvd : Nat.minFac U.card ∣ Fintype.card (LocalGroup hG'grp) := by
            rw [hcard_eq]; exact Nat.minFac_dvd U.card
          have hred := modLang_cdReduces_of_prime_group Eα hprime hG'sub hG'grp hdvd
          have hredBool :
              CDReducesBool (modLang (Nat.minFac U.card)) (encodeLang Eα A.language) := by
            simpa [cdReduces_iff, encodeLang_boolEncoding] using hred
          exact ⟨hnot_qa, hprime.two_le, hprime, hred,
            fun hAC0 => modLang_not_inAC0 hprime.two_le (hredBool.mem_AC0 hAC0)⟩
  refine ⟨⟨fun hnone => hqa_iff.mp ?_, fun hqa => ?_⟩, fun m hm => (hsound_all m hm).2⟩
  · intro k l G hGsub hGgrp
    by_contra hnt
    let _instDecG : DecidablePred (· ∈ G) := Classical.decPred _
    let U : Finset (computedSyntacticExtAlgebra A).O := Finset.univ.filter (· ∈ G)
    have hUcoe : (U : Set (computedSyntacticExtAlgebra A).O) = G := by
      ext x; simp [U]
    unfold computeModPrime at hnone
    have hU_none := List.findSome?_eq_none_iff.mp hnone U (FinEnum.mem_toList U)
    dsimp only at hU_none
    split_ifs at hU_none with hgrp
    swap
    · exact hgrp ((isNontrivialGroupFinset_iff U).mpr (by rw [hUcoe]; exact ⟨hGgrp, hnt⟩))
    cases hfilt : (FinEnum.toList (computedSyntacticExtAlgebra A).O).filter
        (fun e => decide (e ∈ U)) with
    | nil =>
      obtain ⟨e, he, _⟩ := hGgrp
      have heU : e ∈ U := by rw [← Finset.mem_coe, hUcoe]; exact he
      have : e ∈ (FinEnum.toList (computedSyntacticExtAlgebra A).O).filter
          (fun x => decide (x ∈ U)) :=
        List.mem_filter.mpr ⟨FinEnum.mem_toList e, decide_eq_true heU⟩
      rw [hfilt] at this; simp at this
    | cons e₀ rest =>
      rw [hfilt] at hU_none
      let p : Fin 2 → ℕ := ![k, l]
      have hp_mem : ∀ e ∈ e₀ :: rest, p ∈ (repOf e).toSet := by
        intro e he
        rw [← hfilt, List.mem_filter, decide_eq_true_eq] at he
        have heG : e ∈ G := by rw [← hUcoe]; exact he.2
        exact (hrep_iff e p).mpr (hGsub heG)
      obtain ⟨q, hq⟩ := (decideSemilinearInterWitness_spec (repOf e₀) (rest.map repOf)).2
        ⟨p, hp_mem e₀ List.mem_cons_self, fun S hS => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hS
          exact hp_mem e (List.mem_cons_of_mem _ he)⟩
      change Option.map (fun _ => Nat.minFac U.card)
        (decideSemilinearInterWitness (repOf e₀) (rest.map repOf)) = none at hU_none
      rw [hq] at hU_none
      cases hU_none
  · cases hres : computeModPrime A with
    | none => rfl
    | some m => exact absurd hqa (hsound_all m hres).1

/-! ### Proposition `prop notsolvable`: non-solvable syntactic $\mathrm{Ext}$-algebras are
$\mathsf{NC}^1$-hard -/

/-- Helper: every nontrivial perfect subgroup `H` (every element is a product of `K` commutators
from `H`) is itself non-solvable. -/
private theorem not_isSolvable_of_commutator_prod {G : Type*} [Group G] {H : Subgroup G}
    (hHne : H ≠ ⊥) (K : ℕ)
    (hcomm : ∀ x ∈ H, ∃ cs : Fin K → H × H,
      x = (List.ofFn fun i => ⁅(cs i).1.1, (cs i).2.1⁆).prod) :
    ¬ Group.IsSolvable H := by
  intro hsolv
  -- In `H`, every element belongs to `Subgroup.derivedSeries H n` for all `n`!
  have hmem_all : ∀ n : ℕ, ∀ x : H, x ∈ Subgroup.derivedSeries H n := by
    intro n
    induction n with
    | zero => intro x; simp [Subgroup.derivedSeries_zero]
    | succ n ih =>
      intro x
      obtain ⟨cs, hcs⟩ := hcomm x.1 x.2
      have hx_eq : x = (List.ofFn fun i : Fin K => ⁅(cs i).1, (cs i).2⁆).prod := by
        apply Subtype.ext
        rw [hcs]
        clear hcs
        have hmap : ∀ (l : List H), (l.prod : G) = (l.map Subtype.val).prod := fun l => by
          induction l with | nil => rfl | cons a t iht => simp
        rw [hmap, List.map_ofFn]; rfl
      rw [hx_eq]
      refine Subgroup.list_prod_mem _ fun y hy => ?_
      simp only [List.mem_ofFn] at hy
      obtain ⟨i, rfl⟩ := hy
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator (ih (cs i).1) (ih (cs i).2)
  obtain ⟨n, hn⟩ := hsolv
  apply hHne
  ext g
  simp only [Subgroup.mem_bot]
  refine ⟨fun hg => ?_, fun h => h ▸ H.one_mem⟩
  have h1 : (⟨g, hg⟩ : H) ∈ Subgroup.derivedSeries H n := hmem_all n ⟨g, hg⟩
  rw [hn, Subgroup.mem_bot] at h1
  exact congrArg Subtype.val h1

/-- Embedding any nontrivial perfect subgroup $H \subseteq O_L$ into a fixed length-slice
$\psi_L(\mathrm{Con}(\Sigma)^{K \cdot k, K \cdot l})$ (`longversion.tex:3627–3650`). -/
theorem exists_nonSolvable_subgroup_in_slice {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (hL : IsVPL V L)
    (hns : ¬ IsSolvableExtAlgebra (syntacticExtAlgebra V L)) :
    ∃ (k l : ℕ) (S : Set (syntacticExtAlgebra V L).O) (hS : IsGroupSubset S),
      S ⊆ (syntacticHom V L).toFunO '' contextOfLengths V k l ∧
      ¬ Group.IsSolvable (LocalGroup hS) := by
  classical
  have hfinO := (finite_syntacticR_of_isVPL hL).2
  rw [isSolvableExtAlgebra_iff_O, isSolvableMonoid_iff] at hns
  push Not at hns
  obtain ⟨S₀, hS₀, hS₀_ns⟩ := hns
  obtain ⟨H, K, hKpos, hHne, hcomm⟩ := exists_perfect_subgroup_commutator_prod hS₀_ns
  have hH_ns : ¬ Group.IsSolvable H :=
    not_isSolvable_of_commutator_prod hHne K fun x hx =>
      let ⟨cs, hcs⟩ := hcomm x hx; ⟨cs, hcs.symm⟩
  have : Fintype H := Fintype.ofFinite _
  -- Lift each `h : H` to a context `ctx h : Context V` with `ψ_L(ctx h) = h.1.val`
  have hlift : ∀ h : H, ∃ c : Context V, (syntacticHom V L).toFunO c = h.1.val :=
    fun h => (syntacticHom_surjective V L).2 h.1.val
  choose ctx hctx using hlift
  let ω : ℕ := 2 * Fintype.card H
  have hω_ge2 : 2 ≤ ω := by
    have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
    omega
  have hpow_H : ∀ h : H, ∀ n : ℕ, 0 < n → (h.1.val) ^ n = (h.1 ^ n).val := fun h n hn => by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ _ (n + 1), pow_succ _ (n + 1)]
        change h.1.val ^ (n + 1) * h.1.val = (h.1 ^ (n + 1)).val * h.1.val
        rw [ih (Nat.succ_pos n)]
  have hpow_ω : ∀ h : H, (h.1.val) ^ ω = (1 : LocalGroup hS₀).val := fun h => by
    rw [hpow_H h ω (by omega)]
    have hcard : h ^ Fintype.card H = 1 := pow_card_eq_one
    have : h.1 ^ ω = 1 := by
      have hsub : (h ^ ω).1 = h.1 ^ ω := rfl
      rw [← hsub, show ω = Fintype.card H * 2 by ring, pow_mul, hcard, one_pow]; rfl
    rw [this]
  have hpow_ω1 : ∀ h : H, (h.1.val) ^ (ω - 1) = (h.1⁻¹).val := fun h => by
    rw [hpow_H h (ω - 1) (by omega)]
    have hmul : h.1 * h.1 ^ (ω - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hcard : h ^ Fintype.card H = 1 := pow_card_eq_one
      have hsub : (h ^ ω).1 = h.1 ^ ω := rfl
      rw [← hsub, show ω = Fintype.card H * 2 by ring, pow_mul, hcard, one_pow]; rfl
    rw [eq_inv_of_mul_eq_one_right hmul]
  let cComm : H × H → Context V := fun p =>
    ctx p.1 * ctx p.2 * ctx p.1 ^ (ω - 1) * ctx p.2 ^ (ω - 1)
  let cId : H × H → Context V := fun p => ctx p.1 ^ ω * ctx p.2 ^ ω
  have hComm_eval : ∀ p : H × H, (syntacticHom V L).toFunO (cComm p) = (⁅p.1.1, p.2.1⁆).val :=
    fun p => by
      simp only [cComm, map_mul, map_pow, hctx, hpow_ω1]
      rfl
  have hId_eval : ∀ p : H × H, (syntacticHom V L).toFunO (cId p) = (1 : LocalGroup hS₀).val :=
    fun p => by
      simp only [cId, map_mul, map_pow, hctx, hpow_ω]
      exact congrArg LocalGroup.val (mul_one (1 : LocalGroup hS₀))
  have hlen_eq : ∀ p : H × H,
      (cComm p).left.length = (cId p).left.length ∧
      (cComm p).right.length = (cId p).right.length := fun p => by
    simp only [cComm, cId, Context.mul_left, Context.mul_right, List.length_append,
      context_pow_left, context_pow_right, listPow_length]
    have h1 : 1 + (ω - 1) = ω := by omega
    constructor <;> nlinarith
  -- Multiply across a fixed enumeration of `H × H`!
  let pairs : List (H × H) := (Finset.univ : Finset (H × H)).toList
  have hpairs_nodup : pairs.Nodup := Finset.nodup_toList _
  have hpairs_mem : ∀ p : H × H, p ∈ pairs := fun p => Finset.mem_toList.mpr (Finset.mem_univ p)
  let padComm : H × H → Context V := fun target =>
    (pairs.map fun p => if p = target then cComm p else cId p).prod
  let k0 : ℕ := ((pairs.map cId).prod).left.length
  let l0 : ℕ := ((pairs.map cId).prod).right.length
  have hpad_len : ∀ target : H × H,
      (padComm target).left.length = k0 ∧ (padComm target).right.length = l0 := by
    intro target
    have hgen : ∀ ls : List (H × H),
        ((ls.map fun p => if p = target then cComm p else cId p).prod).left.length =
          ((ls.map cId).prod).left.length ∧
        ((ls.map fun p => if p = target then cComm p else cId p).prod).right.length =
          ((ls.map cId).prod).right.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons p ls ih =>
        simp only [List.map_cons, List.prod_cons, Context.mul_left, Context.mul_right,
          List.length_append]
        split_ifs
        · rw [(hlen_eq p).1, (hlen_eq p).2, ih.1, ih.2]; exact ⟨rfl, rfl⟩
        · rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
    exact hgen pairs
  have hpad_eval : ∀ target : H × H,
      (syntacticHom V L).toFunO (padComm target) = (⁅target.1.1, target.2.1⁆).val := by
    intro target
    have hgen : ∀ ls : List (H × H), ls.Nodup →
        (target ∈ ls →
          (syntacticHom V L).toFunO
            ((ls.map fun p => if p = target then cComm p else cId p).prod) =
            (⁅target.1.1, target.2.1⁆).val) ∧
        (target ∉ ls → ls ≠ [] →
          (syntacticHom V L).toFunO
            ((ls.map fun p => if p = target then cComm p else cId p).prod) =
            (1 : LocalGroup hS₀).val) := by
      intro ls hnd
      induction ls with
      | nil => simp
      | cons p ls ih =>
        obtain ⟨hp_not, hls_nd⟩ := List.nodup_cons.mp hnd
        obtain ⟨ih_in, ih_out⟩ := ih hls_nd
        constructor
        · intro hmem
          simp only [List.map_cons, List.prod_cons, map_mul]
          by_cases hpt : p = target
          · subst hpt
            simp only [↓reduceIte, hComm_eval]
            cases ls with
            | nil => simp
            | cons q ls' =>
              rw [ih_out hp_not (List.cons_ne_nil q ls')]
              exact congrArg LocalGroup.val (mul_one ⁅p.1.1, p.2.1⁆)
          · simp only [hpt, ↓reduceIte, hId_eval]
            have hin : target ∈ ls := (List.mem_cons.mp hmem).resolve_left (Ne.symm hpt)
            rw [ih_in hin]
            exact congrArg LocalGroup.val (one_mul ⁅target.1.1, target.2.1⁆)
        · intro hnot _
          simp only [List.map_cons, List.prod_cons, map_mul]
          have hpt : p ≠ target := fun h => hnot (h ▸ List.mem_cons_self)
          have hnot_ls : target ∉ ls := fun h => hnot (List.mem_cons_of_mem p h)
          simp only [hpt, ↓reduceIte, hId_eval]
          cases ls with
          | nil => simp
          | cons q ls' =>
            rw [ih_out hnot_ls (List.cons_ne_nil q ls')]
            exact congrArg LocalGroup.val (mul_one (1 : LocalGroup hS₀))
    exact (hgen pairs hpairs_nodup).1 (hpairs_mem target)
  -- Now every element of `H` is a product of `K` commutators, hence in `ψ_L(Con^{K*k0, K*l0})`!
  let SH : Set (syntacticExtAlgebra V L).O := { x | ∃ h : H, h.1.val = x }
  have hSH_grp : IsGroupSubset SH := by
    refine ⟨(1 : LocalGroup hS₀).val, ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨congrArg LocalGroup.val (one_mul a.1), congrArg LocalGroup.val (mul_one a.1)⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨(a⁻¹).1.val, ⟨a⁻¹, rfl⟩, congrArg LocalGroup.val (mul_inv_cancel a.1),
        congrArg LocalGroup.val (inv_mul_cancel a.1)⟩
  have hSH_sub : SH ⊆ (syntacticHom V L).toFunO '' contextOfLengths V (K * k0) (K * l0) := by
    rintro _ ⟨h, rfl⟩
    obtain ⟨cs, hcs⟩ := hcomm h.1 h.2
    let C : Context V := (List.ofFn fun i : Fin K => padComm (cs i)).prod
    have hlen_C : ∀ {n : ℕ} (f : Fin n → H × H),
        ((List.ofFn fun i => padComm (f i)).prod).left.length = n * k0 ∧
        ((List.ofFn fun i => padComm (f i)).prod).right.length = n * l0 := by
      intro n
      induction n with
      | zero => intro f; simp
      | succ n ih =>
        intro f
        rw [List.ofFn_succ, List.prod_cons]
        simp only [Context.mul_left, Context.mul_right, List.length_append, (hpad_len (f 0)).1,
          (hpad_len (f 0)).2, (ih (fun i => f i.succ)).1, (ih (fun i => f i.succ)).2]
        constructor <;> ring
    have heval_C : (syntacticHom V L).toFunO C = h.1.val := by
      rw [map_list_prod]
      have hmap : (List.ofFn fun i : Fin K => padComm (cs i)).map (syntacticHom V L).toFunO =
          (List.ofFn fun i : Fin K => ⁅(cs i).1.1, (cs i).2.1⁆).map LocalGroup.val := by
        rw [List.map_ofFn, List.map_ofFn]
        congr 1; funext i; exact hpad_eval (cs i)
      rw [hmap, ← LocalGroup.val_list_prod _ (by simp [Nat.ne_of_gt hKpos]), ← hcs]
    exact ⟨C, hlen_C cs, heval_C⟩
  -- `LocalGroup hSH_grp` is isomorphic to `H`, hence non-solvable!
  have hSH_ns : ¬ Group.IsSolvable (LocalGroup hSH_grp) := by
    intro hsolv
    let φ : H →* LocalGroup hSH_grp := {
      toFun := fun h => ⟨h.1.val, ⟨h, rfl⟩⟩
      map_one' := by
        apply LocalGroup.ext
        have h1 : (⟨(1 : LocalGroup hS₀).val, ⟨1, rfl⟩⟩ : LocalGroup hSH_grp) *
            ⟨(1 : LocalGroup hS₀).val, ⟨1, rfl⟩⟩ = ⟨(1 : LocalGroup hS₀).val, ⟨1, rfl⟩⟩ :=
          LocalGroup.ext (show (1 : LocalGroup hS₀).val * (1 : LocalGroup hS₀).val =
            (1 : LocalGroup hS₀).val from congrArg LocalGroup.val (mul_one (1 : LocalGroup hS₀)))
        exact congrArg LocalGroup.val (mul_left_cancel (h1.trans (mul_one _).symm))
      map_mul' := fun _ _ => LocalGroup.ext rfl
    }
    have hφ_inj : Function.Injective φ := fun a b h => by
      have h1 : (φ a).val = (φ b).val := congrArg LocalGroup.val h
      exact Subtype.ext (LocalGroup.ext h1)
    have hmap_ds : ∀ n : ℕ, ∀ x : H, x ∈ Subgroup.derivedSeries H n →
        φ x ∈ Subgroup.derivedSeries (LocalGroup hSH_grp) n := by
      intro n
      induction n with
      | zero => intro x _; simp [Subgroup.derivedSeries_zero]
      | succ n ih =>
        intro x hx
        rw [Subgroup.derivedSeries_succ] at hx ⊢
        have hsub : Subgroup.map φ ⁅Subgroup.derivedSeries H n, Subgroup.derivedSeries H n⁆ ≤
            ⁅Subgroup.derivedSeries (LocalGroup hSH_grp) n,
              Subgroup.derivedSeries (LocalGroup hSH_grp) n⁆ := by
          rw [Subgroup.map_commutator]
          exact Subgroup.commutator_mono (by rintro _ ⟨a, ha, rfl⟩; exact ih a ha)
            (by rintro _ ⟨a, ha, rfl⟩; exact ih a ha)
        exact hsub ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hsolv
    apply hH_ns
    refine ⟨n, ?_⟩
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    have h1 := hmap_ds n x hx
    rw [hn, Subgroup.mem_bot] at h1
    exact hφ_inj (h1.trans φ.map_one.symm)
  exact ⟨K * k0, K * l0, SH, hSH_grp, hSH_sub, hSH_ns⟩

/-- Corollary (`longversion.tex:3600`): if a VPL is quasi-aperiodic, then its syntactic
$\mathrm{Ext}$-algebra is solvable. -/
theorem isSolvableExtAlgebra_of_isQuasiAperiodic {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (hL : IsVPL V L)
    (hqa : IsQuasiAperiodicVPL V L) :
    IsSolvableExtAlgebra (syntacticExtAlgebra V L) := by
  by_contra hns
  obtain ⟨k, l, S, hS, hSsub, hSns⟩ := exists_nonSolvable_subgroup_in_slice hL hns
  have htriv : S.Subsingleton := hqa k l S hSsub hS
  have : Subsingleton (LocalGroup hS) := ⟨fun a b => LocalGroup.ext (htriv a.mem b.mem)⟩
  exact hSns inferInstance

/-- Proposition `prop notsolvable` (`longversion.tex:3610`): if $(R_L, O_L)$ is not solvable,
then $L$ is $\mathsf{NC}^1$-hard under constant-depth reductions (and in particular
$L \notin \mathsf{AC}^0$). -/
theorem prop_notsolvable {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (Eα : AlphabetEncoding α) (hL : IsVPL V L)
    (hns : ¬ IsSolvableExtAlgebra (syntacticExtAlgebra V L)) :
    (∀ A : Language Bool, A ∈ NC 1 → CDReduces boolEncoding Eα A L) ∧ ¬ InAC0 Eα L := by
  classical
  have hfinO := (finite_syntacticR_of_isVPL hL).2
  obtain ⟨k, l, S, hS, hSsub, hSns⟩ := exists_nonSolvable_subgroup_in_slice hL hns
  let G := LocalGroup hS
  have : Fintype G := Fintype.ofFinite _
  let EG : AlphabetEncoding G := canonicalEncoding G
  obtain ⟨g₀, hg₀_ne, hbar⟩ := wordProblem_NC1_hard_of_not_isSolvable hSns EG
  -- Choose uniform-length contexts `D : G → Context V` in `contextOfLengths V k l`
  have hlift : ∀ g : G, ∃ c ∈ contextOfLengths V k l, (syntacticHom V L).toFunO c = g.val :=
    fun g => hSsub g.mem
  choose D hD_len hD_eval using hlift
  -- Reduce `groupWordLang g₀` to `L` by distinguishing `g₀` from every `g ≠ g₀` in `G`!
  have hdist : ∀ g : G, g ≠ g₀ →
      ∃ (χ : Context V) (z : WellMatchedWord V),
        ((χ.apply ((D g₀).apply z)).val ∈ L) ↔ ((χ.apply ((D g).apply z)).val ∉ L) := by
    intro g hne
    have hnot : ¬ contextEquiv V L (D g₀) (D g) := fun h => by
      have heq := contextEquiv_iff_syntacticHom_eq.mp h
      rw [hD_eval g₀, hD_eval g] at heq
      exact hne (LocalGroup.ext heq.symm)
    rw [contextEquiv_iff] at hnot
    push Not at hnot
    obtain ⟨χ, z, hχz⟩ := hnot
    refine ⟨χ, z, ?_⟩
    simp only [Context.mul_apply] at hχz
    tauto
  let others : Finset G := Finset.univ.filter (· ≠ g₀)
  let evalCtx : List G → Context V := fun w => D 1 * (w.map D).prod
  have heval_ctx : ∀ w : List G,
      (evalCtx w).left = (D 1).left ++ w.flatMap (fun g => (D g).left) ∧
      (evalCtx w).right = w.reverse.flatMap (fun g => (D g).right) ++ (D 1).right ∧
      (syntacticHom V L).toFunO (evalCtx w) = w.prod.val := by
    intro w
    induction w with
    | nil => simp [evalCtx, hD_eval 1]
    | cons a w ih =>
      obtain ⟨ihl, ihr, ihf⟩ := ih
      simp only [evalCtx, List.map_cons, List.prod_cons, List.flatMap_cons, List.reverse_cons,
        List.flatMap_append, List.flatMap_nil, List.append_nil] at ihl ihr ihf ⊢
      refine ⟨?_, ?_, ?_⟩
      · simp only [Context.mul_left] at ihl ⊢
        have hl1 : ((w.map D).prod).left = w.flatMap (fun g => (D g).left) :=
          List.append_cancel_left ihl
        rw [hl1]
      · simp only [Context.mul_right] at ihr ⊢
        have hr1 : ((w.map D).prod).right = w.reverse.flatMap (fun g => (D g).right) :=
          List.append_cancel_right ihr
        rw [hr1]
      · rw [map_mul, map_mul, hD_eval 1, hD_eval a]
        have htail : (1 : G).val * (syntacticHom V L).toFunO (w.map D).prod = w.prod.val := by
          simpa [map_mul, hD_eval 1] using ihf
        have hcomm : (1 : G).val * a.val = a.val * (1 : G).val :=
          (congrArg LocalGroup.val (one_mul a)).trans (congrArg LocalGroup.val (mul_one a)).symm
        rw [← mul_assoc, hcomm, mul_assoc, htail]
        rfl
  let mkLangG : Set (List G) → Language G := fun T => T
  let Ag : G → Language G := fun g =>
    if hne : g ≠ g₀ then
      let χ := Classical.choose (hdist g hne)
      let z := Classical.choose (Classical.choose_spec (hdist g hne))
      let Lw : Language G :=
        mkLangG { w | χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
                w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right ∈ L }
      if (χ.apply ((D g₀).apply z)).val ∈ L then Lw else Lwᶜ
    else mkLangG Set.univ
  have hAg_ne : ∀ g (hne : g ≠ g₀), Ag g =
      let χ := Classical.choose (hdist g hne)
      let z := Classical.choose (Classical.choose_spec (hdist g hne))
      let Lw : Language G :=
        mkLangG { w | χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
                w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right ∈ L }
      if (χ.apply ((D g₀).apply z)).val ∈ L then Lw else Lwᶜ := fun g hne => by
    dsimp only [Ag]; split_ifs <;> rfl
  have hAg_red : ∀ g ∈ others, CDReduces EG Eα (Ag g) L := by
    intro g hg
    have hne : g ≠ g₀ := (Finset.mem_filter.mp hg).2
    rw [hAg_ne g hne]; dsimp only
    let χ := Classical.choose (hdist g hne)
    let z := Classical.choose (Classical.choose_spec (hdist g hne))
    have hLw : CDReduces EG Eα
        (mkLangG { w | χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
                w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right ∈ L }) L := by
      let M : ℕ → ℕ := fun r =>
        χ.left.length + k + r * k + z.val.length + r * l + l + χ.right.length
      refine CDReduces.of_localMap EG Eα M (by fun_prop) fun r => ?_
      let gen : Fin (M r) → (Fin r × (G → α)) ⊕ α := fun j =>
        if h1 : j.val < χ.left.length then .inr χ.left[j.val]
        else if h2 : j.val < χ.left.length + k then
          .inr ((D 1).left[j.val - χ.left.length]'(by rw [(hD_len 1).1]; omega))
        else if h3 : j.val < χ.left.length + k + r * k then
          have hkpos : 0 < k := by
            by_contra h0; have hk0 : k = 0 := by omega
            have hrk0 : r * k = 0 := by rw [hk0, Nat.mul_zero]
            omega
          let off := j.val - (χ.left.length + k)
          let i : Fin r := ⟨off / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
          .inl (i, fun x => (D x).left[off % k]'(by rw [(hD_len x).1]; exact Nat.mod_lt _ hkpos))
        else if h4 : j.val < χ.left.length + k + r * k + z.val.length then
          .inr (z.val[j.val - (χ.left.length + k + r * k)]'(by omega))
        else if h5 : j.val < χ.left.length + k + r * k + z.val.length + r * l then
          have hlpos : 0 < l := by
            by_contra h0; have hl0 : l = 0 := by omega
            have hrl0 : r * l = 0 := by rw [hl0, Nat.mul_zero]
            omega
          let off := j.val - (χ.left.length + k + r * k + z.val.length)
          let i_rev := off / l
          have hi_lt : i_rev < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have hrpos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
            rw [hr0] at hi_lt; exact Nat.not_lt_zero _ hi_lt
          let i : Fin r := ⟨r - 1 - i_rev, by
            rw [Nat.sub_sub]; exact Nat.sub_lt hrpos (Nat.add_pos_left Nat.one_pos _)⟩
          .inl (i, fun x => (D x).right[off % l]'(by rw [(hD_len x).2]; exact Nat.mod_lt _ hlpos))
        else if h6 : j.val < χ.left.length + k + r * k + z.val.length + r * l + l then
          .inr ((D 1).right[j.val - (χ.left.length + k + r * k + z.val.length + r * l)]'(by
            rw [(hD_len 1).2]; omega))
        else
          .inr (χ.right[j.val - (χ.left.length + k + r * k + z.val.length + r * l + l)]'(by
            have := j.isLt; dsimp only [M] at this; omega))
      refine ⟨gen, fun w => ?_⟩
      have hflat_len : ∀ (f : G → List α) (c : ℕ), (∀ x, (f x).length = c) →
          ∀ u : List G, (u.flatMap f).length = u.length * c := fun f c hfc u => by
        induction u with
        | nil => simp
        | cons a u ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, hfc a, ih]; ring
      have hflat_get : ∀ (f : G → List α) (c : ℕ) (hfc : ∀ x, (f x).length = c)
          (u : List G) (i t : ℕ) (hi : i < u.length) (ht : t < c)
          (hidx : i * c + t < (u.flatMap f).length),
          (u.flatMap f)[i * c + t] = (f u[i])[t]'(by rw [hfc]; exact ht) := by
        intro f c hfc u
        induction u with
        | nil => intro i _ hi; cases hi
        | cons a u ih =>
          intro i t hi ht hidx
          simp only [List.flatMap_cons]
          cases i with
          | zero =>
            simp only [zero_mul, zero_add, List.getElem_cons_zero]
            rw [List.getElem_append_left (by rw [hfc]; exact ht)]
          | succ i =>
            have hge : (f a).length ≤ (i + 1) * c + t := by rw [hfc, Nat.add_mul, one_mul]; omega
            rw [List.getElem_append_right hge]
            have hsub : (i + 1) * c + t - (f a).length = i * c + t := by
              rw [hfc, Nat.add_mul, one_mul]; omega
            have hidx' : i * c + t < (u.flatMap f).length := by
              simp only [List.flatMap_cons, List.length_append, hfc, Nat.add_mul, one_mul] at hidx
              omega
            simpa only [hsub, List.getElem_cons_succ] using
              ih i t (Nat.lt_of_succ_lt_succ hi) ht hidx'
      have huL : ((List.ofFn w).flatMap (fun x => (D x).left)).length = r * k := by
        simpa using hflat_len _ k (fun x => (hD_len x).1) (List.ofFn w)
      have hdL : ((List.ofFn w).reverse.flatMap (fun x => (D x).right)).length = r * l := by
        simpa using hflat_len _ l (fun x => (hD_len x).2) (List.ofFn w).reverse
      have hout : List.ofFn (fun j : Fin (M r) => (gen j).elim (fun q => q.2 (w q.1)) id) =
          χ.left ++ (D 1).left ++ (List.ofFn w).flatMap (fun x => (D x).left) ++ z.val ++
            (List.ofFn w).reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right := by
        refine List.ext_getElem
          (by simp [M, (hD_len 1).1, (hD_len 1).2, huL, hdL, Nat.add_assoc])
          fun t ht₁ ht₂ => ?_
        rw [List.getElem_ofFn]; dsimp only [gen]; split_ifs with h1 h2 h3 h4 h5 h6
        · simp only [Sum.elim_inr, id_eq]
          rw [List.getElem_append_left (by simp [(hD_len 1).1, (hD_len 1).2, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1]; omega),
            List.getElem_append_left h1]
        · simp only [Sum.elim_inr, id_eq]
          rw [List.getElem_append_left (by simp [(hD_len 1).1, (hD_len 1).2, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1]; omega),
            List.getElem_append_right (by omega)]
        · simp only [Sum.elim_inl]
          have hkpos : 0 < k := by
            by_contra h0; have hk0 : k = 0 := by omega
            have hrk0 : r * k = 0 := by rw [hk0, Nat.mul_zero]
            omega
          rw [List.getElem_append_left (by simp [(hD_len 1).1, (hD_len 1).2, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL]; omega),
            List.getElem_append_right (by simp [(hD_len 1).1]; omega)]
          have hoff : (t - (χ.left.length + k)) / k * k + (t - (χ.left.length + k)) % k =
              t - (χ.left.length + k) := by
            simpa [Nat.mul_comm] using Nat.div_add_mod _ k
          have hg := hflat_get (fun x => (D x).left) k (fun x => (hD_len x).1) (List.ofFn w)
            ((t - (χ.left.length + k)) / k) ((t - (χ.left.length + k)) % k)
            (by rw [List.length_ofFn]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega))
            (Nat.mod_lt _ hkpos) (by rw [hoff, huL]; omega)
          simp only [List.length_append, (hD_len 1).1]
          have hcongr : ∀ {xs : List α} {a b : ℕ} (h : a = b) (ha : a < xs.length),
              xs[a]'ha = xs[b]'(h ▸ ha) := fun h _ => by subst h; rfl
          simpa [List.getElem_ofFn] using hg.symm.trans (hcongr hoff _)
        · simp only [Sum.elim_inr, id_eq]
          rw [List.getElem_append_left (by simp [(hD_len 1).1, (hD_len 1).2, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL]; omega),
            List.getElem_append_right (by simp [(hD_len 1).1, huL]; omega)]
          simp only [List.length_append, (hD_len 1).1, huL]
        · simp only [Sum.elim_inl]
          have hlpos : 0 < l := by
            by_contra h0; have hl0 : l = 0 := by omega
            have hrl0 : r * l = 0 := by rw [hl0, Nat.mul_zero]
            omega
          rw [List.getElem_append_left (by simp [(hD_len 1).1, (hD_len 1).2, huL, hdL]; omega),
            List.getElem_append_left (by simp [(hD_len 1).1, huL, hdL]; omega),
            List.getElem_append_right (by simp [(hD_len 1).1, huL]; omega)]
          let base := χ.left.length + k + r * k + z.val.length
          have hoff : (t - base) / l * l + (t - base) % l = t - base := by
            simpa [Nat.mul_comm] using Nat.div_add_mod _ l
          have hi_lt' : (t - base) / l < r :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have hrpos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
            rw [hr0] at hi_lt'; exact Nat.not_lt_zero _ hi_lt'
          have hi_lt : (t - base) / l < (List.ofFn w).reverse.length := by
            rw [List.length_reverse, List.length_ofFn]; exact hi_lt'
          have hg := hflat_get (fun x => (D x).right) l (fun x => (hD_len x).2)
            (List.ofFn w).reverse
            ((t - base) / l) ((t - base) % l) hi_lt (Nat.mod_lt _ hlpos) (by rw [hoff, hdL]; omega)
          simp only [List.length_append, (hD_len 1).1, huL]
          have hrev_get : ((List.ofFn w).reverse)[(t - base) / l] =
              w ⟨r - 1 - (t - base) / l, by
                rw [Nat.sub_sub]; exact Nat.sub_lt hrpos (Nat.add_pos_left Nat.one_pos _)⟩ := by
            rw [List.getElem_reverse]; simp
          rw [← hrev_get]
          have hcongr : ∀ {xs : List α} {a b : ℕ} (h : a = b) (ha : a < xs.length),
              xs[a]'ha = xs[b]'(h ▸ ha) := fun h _ => by subst h; rfl
          simpa [base] using hg.symm.trans (hcongr hoff _)
        · simp only [Sum.elim_inr, id_eq]
          rw [List.getElem_append_left (by simp [(hD_len 1).1, (hD_len 1).2, huL, hdL]; omega),
            List.getElem_append_right (by simp [(hD_len 1).1, huL, hdL]; omega)]
          simp only [List.length_append, (hD_len 1).1, huL, hdL]
        · simp only [Sum.elim_inr, id_eq]
          rw [List.getElem_append_right (by simp [(hD_len 1).1, (hD_len 1).2, huL, hdL]; omega)]
          simp only [List.length_append, (hD_len 1).1, (hD_len 1).2, huL, hdL]
      rw [hout]; rfl
    split_ifs with hL0
    · exact hLw
    · exact hLw.compl
  have hwp_red : CDReduces EG Eα (groupWordLang g₀) L := by
    have heq : groupWordLang g₀ = { w | ∀ g ∈ others, w ∈ Ag g } := by
      ext w
      simp only [mem_groupWordLang]
      obtain ⟨hCl, hCr, hCf⟩ := heval_ctx w
      constructor
      · intro hw g hg
        have hne : g ≠ g₀ := (Finset.mem_filter.mp hg).2
        rw [hAg_ne g hne]; dsimp only
        split_ifs with hL0
        · let χ := Classical.choose (hdist g hne)
          let z := Classical.choose (Classical.choose_spec (hdist g hne))
          have hword : χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
                w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right =
              (χ.apply ((evalCtx w).apply z)).val := by
            simp only [Context.apply_val, hCl, hCr, List.append_assoc]
          have hrel := contextEquiv_iff_syntacticHom_eq.mpr
            (hCf.trans (by rw [hw, hD_eval g₀])) χ z
          simp only [Context.mul_apply] at hrel
          change χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
            w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right ∈ L
          rw [hword]; exact hrel.mpr hL0
        · let χ := Classical.choose (hdist g hne)
          let z := Classical.choose (Classical.choose_spec (hdist g hne))
          have hword : χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
                w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right =
              (χ.apply ((evalCtx w).apply z)).val := by
            simp only [Context.apply_val, hCl, hCr, List.append_assoc]
          have hrel := contextEquiv_iff_syntacticHom_eq.mpr
            (hCf.trans (by rw [hw, hD_eval g₀])) χ z
          simp only [Context.mul_apply] at hrel
          intro hmem
          change χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
            w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right ∈ L at hmem
          rw [hword] at hmem; exact hL0 (hrel.mp hmem)
      · intro hall
        by_contra hne
        have hmem := hall w.prod (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hAg_ne w.prod hne] at hmem; dsimp only at hmem
        split_ifs at hmem with hL0
        · let χ := Classical.choose (hdist w.prod hne)
          let z := Classical.choose (Classical.choose_spec (hdist w.prod hne))
          have hspec := Classical.choose_spec (Classical.choose_spec (hdist w.prod hne))
          have hword : χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
                w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right =
              (χ.apply ((evalCtx w).apply z)).val := by
            simp only [Context.apply_val, hCl, hCr, List.append_assoc]
          have hrel := contextEquiv_iff_syntacticHom_eq.mpr
            (hCf.trans (hD_eval w.prod).symm) χ z
          simp only [Context.mul_apply] at hrel
          change χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
            w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right ∈ L at hmem
          rw [hword] at hmem
          exact hspec.mp hL0 (hrel.mp hmem)
        · let χ := Classical.choose (hdist w.prod hne)
          let z := Classical.choose (Classical.choose_spec (hdist w.prod hne))
          have hspec := Classical.choose_spec (Classical.choose_spec (hdist w.prod hne))
          have hword : χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
                w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right =
              (χ.apply ((evalCtx w).apply z)).val := by
            simp only [Context.apply_val, hCl, hCr, List.append_assoc]
          have hrel := contextEquiv_iff_syntacticHom_eq.mpr
            (hCf.trans (hD_eval w.prod).symm) χ z
          simp only [Context.mul_apply] at hrel
          apply hmem
          change χ.left ++ (D 1).left ++ w.flatMap (fun x => (D x).left) ++ z.val ++
            w.reverse.flatMap (fun x => (D x).right) ++ (D 1).right ++ χ.right ∈ L
          rw [hword, hrel]
          by_contra hnot; exact hL0 (hspec.mpr hnot)
    rw [heq]
    exact CDReduces.biInter_finset others Ag L hAg_red
  refine ⟨fun A hA => (hbar A hA).trans hwp_red, ?_⟩
  have hnot_qa : ¬ IsQuasiAperiodicVPL V L := fun hqa =>
    hns (isSolvableExtAlgebra_of_isQuasiAperiodic hL hqa)
  exact (prop_notAC0_exists Eα hL hnot_qa).choose_spec.2.2.2

end Papers.arxiv_2302_13116
