module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galina Jirásková, "Operations on Boolean
   and Alternating Finite Automata", arXiv:2309.02748, https://arxiv.org/abs/2309.02748, DOI:
   https://doi.org/10.4204/EPTCS.386.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02748.Operations

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Tightness Witnesses for Theorem 14 and Boolean Operations

Formalizes tightness lower bounds for all binary Boolean operations on BFAs and AFAs
(`main.tex:708-748`):

* **Theorem 14 (tightness)** (`main.tex:708-740`):
  - For `1 ≤ m`, `1 ≤ n` with `2 ≤ m ∨ 2 ≤ n` over ANY nonempty alphabet (`1 ≤ |Σ|`), there exist
    an `m`-state AFA language `K` and an `n`-state AFA language `L` such that every AFA accepting
    `K + L` has at least `m + n + 1` states (`thm_union_afa_tight`).
  - For `m = 1, n = 1`, `thm_union_afa_one_one_unary_bound` (in `Operations.lean`) shows that over
    a unary alphabet (`|Σ| = 1`), `2 < 3` AFA states always suffice; over a binary alphabet
    (`|Σ| ≥ 2`), `m + n + 1 = 3` is tight (`thm_union_afa_tight_binary`).
* **Boolean operations on BFAs and AFAs (tightness)** (`main.tex:742-748`):
  - Union, intersection, difference, and symmetric difference on BFAs (`m + n` for ALL `m, n ≥ 1`,
    `|Σ| ≥ 1`).
  - Symmetric difference on AFAs (`m + n` for ALL `m, n ≥ 1`, `|Σ| ≥ 1`).
  - Intersection and difference on AFAs (`m + n + 1` for `2 ≤ m ∨ 2 ≤ n`, `|Σ| ≥ 1`, and for all
    `m, n ≥ 1` when `|Σ| ≥ 2`), deduced cleanly from union tightness via Proposition 13
    (complementation) and De Morgan's laws.
-/

public section

namespace Papers.arxiv_2309_02748

universe u

section LengthCycleWitness

variable {α : Type u}

/-- Length-modulo-`P` DFA accepting lengths `w` with `low ≤ w.length % P`. Because acceptance
depends only on `w.length`, its language is automatically reversal-invariant over any alphabet. -/
private def modLenDFA (P low : ℕ) (hP : 1 ≤ P) : DFA α (Fin P) where
  step q _ := ⟨(q.val + 1) % P, Nat.mod_lt _ (by omega)⟩
  start := ⟨0, by omega⟩
  accept := { q | low ≤ q.val }

private theorem modLenDFA_eval (P low : ℕ) (hP : 1 ≤ P) (w : List α) :
    (modLenDFA P low hP).eval w = ⟨w.length % P, Nat.mod_lt _ (by omega)⟩ := by
  induction w using List.reverseRecOn with
  | nil =>
    ext; simp [modLenDFA]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih, List.length_append, List.length_singleton]
    ext
    change (w.length % P + 1) % P = (w.length + 1) % P
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem modLenDFA_mem_accepts (P low : ℕ) (hP : 1 ≤ P) (w : List α) :
    w ∈ (modLenDFA (α := α) P low hP).accepts ↔ low ≤ w.length % P := by
  rw [DFA.mem_accepts, modLenDFA_eval]
  rfl

private theorem modLenDFA_reverse (P low : ℕ) (hP : 1 ≤ P) :
    (modLenDFA (α := α) P low hP).accepts.reverse = (modLenDFA P low hP).accepts := by
  ext w
  rw [Language.mem_reverse, modLenDFA_mem_accepts, modLenDFA_mem_accepts, List.length_reverse]

private theorem modLenDFA_accept_card (P low : ℕ) (hP : 1 ≤ P) (hlow : low ≤ P) :
    Nat.card (modLenDFA (α := α) P low hP).accept = P - low := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e : (modLenDFA (α := α) P low hP).accept ≃ Fin (P - low) :=
    { toFun := fun q ↦ ⟨q.1.val - low, by
        have hlt := q.1.isLt
        have hge : low ≤ q.1.val := q.2
        omega⟩
      invFun := fun i ↦ ⟨⟨low + i.val, by have := i.isLt; omega⟩, by
        change low ≤ low + i.val; omega⟩
      left_inv := fun ⟨⟨q, hq⟩, hge⟩ ↦ by
        ext
        change low + (q - low) = q
        change low ≤ q at hge
        omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext
        change low + i - low = i
        omega }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- In a cyclic interval `{low, ..., P - 1}` of `Fin P` with `0 < low < P`, any two distinct
residues `r ≠ s` can be separated by some shift `t < P`. -/
private theorem exists_shift_sep_interval {P low : ℕ} (hlow_pos : 1 ≤ low) (hlow_lt : low < P)
    {r s : Fin P} (hne : r ≠ s) :
    ∃ t : ℕ, (low ≤ (r.val + t) % P) ∧ ¬(low ≤ (s.val + t) % P) := by
  have hr := r.isLt
  have hs := s.isLt
  have hval_ne : r.val ≠ s.val := fun h ↦ hne (Fin.ext h)
  -- Pick `t = (low + P - r.val) % P` so `(r + t) % P = low` (left endpoint of interval).
  -- If `(s + t) % P < low`, done! Otherwise `(s + t) % P > low`, so instead align `s` to `low - 1`
  -- or step until `r` is in and `s` is out.
  -- Direct construction: let `d = (s.val + P - r.val) % P`; `1 ≤ d < P`.
  let d := (s.val + P - r.val) % P
  have hd_pos : 1 ≤ d := by
    dsimp [d]
    by_cases hle : r.val ≤ s.val
    · have : s.val + P - r.val = (s.val - r.val) + P := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hd_lt : d < P := Nat.mod_lt _ (by omega)
  -- Align `r` to `P - 1` (`t = P - 1 - r.val`): `(r + t) % P = P - 1 ≥ low`,
  -- and `(s + t) % P = (d - 1) % P = d - 1`!
  -- If `d - 1 < low`, then `t = P - 1 - r.val` works!
  -- Otherwise `low ≤ d - 1`, so `d ≥ low + 1`, hence aligning `s` to `0` (`t = (P - s.val) % P`)
  -- gives `(s + t) % P = 0 < low` and `(r + t) % P = P - d`... wait if `P - d < low`,
  -- align `s` to `low - 1` (`t = (low - 1 + P - s.val) % P`)?
  -- Even simpler: align `r` to `low` (`t₁`): `(s + t₁) % P = (low + d) % P`.
  -- If `low + d ≥ P`, then `(low + d) % P = low + d - P < low`! Works!
  -- If `low + d < P`, then `P - d > low`, so aligning `s` to `0` separates `r` and `s`.
  by_cases hsum : low + d < P
  · -- Align `s` to `0`: `t = P - s.val`
    refine ⟨P - s.val, ?_, ?_⟩
    · have h1 : (r.val + (P - s.val)) % P = P - d := by
        dsimp [d]
        by_cases hle : r.val ≤ s.val
        · have hsub : s.val + P - r.val = (s.val - r.val) + P := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · have hd_eq : (s.val + P - r.val) % P = s.val + P - r.val := Nat.mod_eq_of_lt (by omega)
          have hsub : r.val + (P - s.val) = (r.val - s.val) + P := by omega
          rw [hd_eq, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      rw [h1]; omega
    · have h2 : (s.val + (P - s.val)) % P = 0 := by
        rw [show s.val + (P - s.val) = P by omega, Nat.mod_self]
      rw [h2]; omega
  · -- `P ≤ low + d`: align `r` to `low`: `t = low + P - r.val`
    refine ⟨low + P - r.val, ?_, ?_⟩
    · have h1 : (r.val + (low + P - r.val)) % P = low := by
        rw [show r.val + (low + P - r.val) = low + P by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlow_lt]
      rw [h1]
    · have h2 : (s.val + (low + P - r.val)) % P = low + d - P := by
        have hmod : (s.val + (low + P - r.val)) % P = (low + d) % P := by
          dsimp [d]
          rw [Nat.add_mod low, Nat.mod_mod, ← Nat.add_mod]
          have heq : s.val + (low + P - r.val) = low + (s.val + P - r.val) := by omega
          rw [heq]
        rw [hmod]
        have hsub : low + d = (low + d - P) + P := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2]; omega

/-- For odd `P` and any two residues `r, s : Fin P`, there is a shift `t` such that
`low ≤ (r + t) % P ↔ low ≤ (s + t) % P` (since `2 * (P - low) ≠ P`). -/
private theorem exists_shift_agree_odd {P low : ℕ} (hodd : P % 2 = 1) (hlow : low ≤ P)
    (r s : Fin P) :
    ∃ t : ℕ, (low ≤ (r.val + t) % P) ↔ (low ≤ (s.val + t) % P) := by
  classical
  by_contra hall
  push Not at hall
  have hdisj : ∀ t : Fin P,
      (low ≤ (r.val + t.val) % P) ↔ ¬(low ≤ (s.val + t.val) % P) := by
    intro t
    have ht := hall t.val
    by_cases h1 : low ≤ (r.val + t.val) % P <;> by_cases h2 : low ≤ (s.val + t.val) % P
    · exfalso; rcases ht with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso; rcases ht with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  let S₁ : Finset (Fin P) := Finset.univ.filter fun t ↦ low ≤ (r.val + t.val) % P
  let S₂ : Finset (Fin P) := Finset.univ.filter fun t ↦ low ≤ (s.val + t.val) % P
  have hcard : ∀ u : Fin P,
      (Finset.univ.filter fun t : Fin P ↦ low ≤ (u.val + t.val) % P).card = P - low := by
    intro u
    let f : Fin P → Fin P := fun t ↦ ⟨(u.val + t.val) % P, Nat.mod_lt _ (by omega)⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
      · have hval : (u.val + x.val) % P = (u.val + y.val) % P := congrArg Fin.val hxy
        ext
        have hx := x.isLt; have hy := y.isLt; have hu := u.isLt
        by_cases h1 : u.val + x.val < P <;> by_cases h2 : u.val + y.val < P
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · have hy2 : u.val + y.val = (u.val + y.val - P) + P := by omega
          rw [Nat.mod_eq_of_lt h1, hy2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
          omega
        · have hx2 : u.val + x.val = (u.val + x.val - P) + P := by omega
          rw [hx2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval
          omega
        · have hx2 : u.val + x.val = (u.val + x.val - P) + P := by omega
          have hy2 : u.val + y.val = (u.val + y.val - P) + P := by omega
          rw [hx2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            hy2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
          omega
      · refine ⟨⟨(y.val + P - u.val) % P, Nat.mod_lt _ (by omega)⟩, ?_⟩
        ext
        change (u.val + (y.val + P - u.val) % P) % P = y.val
        have hu := u.isLt; have hy := y.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show u.val + (y.val + P - u.val) = y.val + P by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hy]
    have himg : (Finset.univ.filter fun t : Fin P ↦ low ≤ (u.val + t.val) % P).image f =
        Finset.univ.filter fun y : Fin P ↦ low ≤ y.val := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hy
        rcases hbij.2 y with ⟨t, rfl⟩
        exact ⟨t, hy, rfl⟩
    rw [← Finset.card_image_of_injective _ hbij.1, himg]
    have hcard_int : (Finset.univ.filter fun y : Fin P ↦ low ≤ y.val).card = P - low := by
      let e : { y : Fin P // low ≤ y.val } ≃ Fin (P - low) :=
        { toFun := fun y ↦ ⟨y.1.val - low, by have := y.1.isLt; have := y.2; omega⟩
          invFun := fun i ↦ ⟨⟨low + i.val, by have := i.isLt; omega⟩, by dsimp; omega⟩
          left_inv := fun ⟨⟨y, hy⟩, hge⟩ ↦ by
            ext
            change low + (y - low) = y
            change low ≤ y at hge
            omega
          right_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
    exact hcard_int
  have hS1 : S₁.card = P - low := hcard r
  have hS2 : S₂.card = P - low := hcard s
  have hcompl : S₂ = S₁ᶜ := by
    ext t
    simp only [S₁, S₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    have ht := hdisj t
    tauto
  have hsum := Finset.card_add_card_compl S₁
  rw [← hcompl, hS1, hS2, Fintype.card_fin] at hsum
  omega

/-- Unary witness pair `(K, L)` for `1 ≤ m` and `2 ≤ n` (`main.tex:722-748`):
- `K` is length modulo `2^m` with `2^(m - 1)` accepting residues (`HasAFA K m`),
- `L` is length modulo `2^n - 1` with `2^(n - 1)` accepting residues (`HasAFA L n`),
- `K + L` has `2^m (2^n - 1)` pairwise distinct left quotients, of which
  `2^(m+n-1) + 2^(m-1)(2^(n-1) - 1) > 2^(m+n-1)` are accepting,
- `symmDiff K L` has `2^m (2^n - 1) > 2^(m+n-1)` pairwise distinct left quotients. -/
private theorem unary_coprime_witness {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ∃ K L : Language α,
      HasAFA K m ∧ HasAFA L n ∧
      (∀ k, HasAFA (K + L) k → m + n + 1 ≤ k) ∧
      (∀ k, HasBFA (K + L) k → m + n ≤ k) ∧
      (∀ k, HasBFA (symmDiff K L) k → m + n ≤ k) := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let a : α := Classical.arbitrary α
  let P₁ := 2 ^ m
  let P₂ := 2 ^ n - 1
  have hP1_ge : 2 ≤ P₁ := by
    dsimp [P₁]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hP2_ge : 3 ≤ P₂ := by
    dsimp [P₂]
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  have hpow_m : P₁ = 2 * 2 ^ (m - 1) := by
    dsimp [P₁]
    conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.pow_succ, Nat.mul_comm]
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.pow_succ, Nat.mul_comm]
  have hhalf_n : 2 ≤ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP2_odd : P₂ % 2 = 1 := by dsimp [P₂]; omega
  have hcop : Nat.Coprime P₁ P₂ := by
    dsimp [P₁]
    have hcop2 : Nat.Coprime 2 P₂ := by
      rw [Nat.Coprime, Nat.gcd_rec, hP2_odd]
      rfl
    exact hcop2.pow_left m
  let low₁ := 2 ^ (m - 1)
  let low₂ := 2 ^ (n - 1) - 1
  let D₁ := modLenDFA (α := α) P₁ low₁ (by omega)
  let D₂ := modLenDFA (α := α) P₂ low₂ (by omega)
  let K := D₁.accepts
  let L := D₂.accepts
  have hK_rev : K.reverse = K := modLenDFA_reverse P₁ low₁ (by omega)
  have hL_rev : L.reverse = L := modLenDFA_reverse P₂ low₂ (by omega)
  have hK_afa : HasAFA K m := by
    have : Nonempty (Fin P₁) := Fin.pos_iff_nonempty.mp (by omega)
    have hdfa : HasDFAWithFinal K.reverse (2 ^ m) (2 ^ (m - 1)) := by
      rw [hK_rev]
      refine hasDFAWithFinal_iff.mpr ⟨Fin P₁, inferInstance, inferInstance, D₁,
        Fintype.card_fin P₁, ?_, rfl⟩
      rw [modLenDFA_accept_card P₁ low₁ (by omega) (by dsimp [low₁]; omega)]
      dsimp [low₁]; omega
    simpa only [Language.reverse_reverse] using co_dfa_to_afa hm hdfa
  have hL_afa : HasAFA L n := by
    have : Nonempty (Fin P₂) := Fin.pos_iff_nonempty.mp (by omega)
    have hD2_fin : Nat.card D₂.accept = 2 ^ (n - 1) := by
      rw [modLenDFA_accept_card P₂ low₂ (by omega) (by dsimp [P₂, low₂]; omega)]
      dsimp [P₂, low₂]; omega
    have hdfa : HasDFAWithFinal L.reverse (2 ^ n) (2 ^ (n - 1)) := by
      rw [hL_rev]
      exact hasDFAWithFinal_of_le D₂ (m := 2 ^ n) (f := 2 ^ (n - 1))
        (by omega) (by omega) (by omega)
        (by rw [Fintype.card_fin, hD2_fin]; dsimp [P₂]; omega)
    simpa only [Language.reverse_reverse] using co_dfa_to_afa (by omega) hdfa
  -- CRT helper: for every `(r₁, r₂)`, pick `k` with `k % P₁ = r₁` and `k % P₂ = r₂`
  have hcrt : ∀ (r₁ : Fin P₁) (r₂ : Fin P₂), ∃ k : ℕ, k % P₁ = r₁.val ∧ k % P₂ = r₂.val := by
    intro r₁ r₂
    refine ⟨(Nat.chineseRemainder hcop r₁.val r₂.val).1, ?_, ?_⟩
    · have h := (Nat.chineseRemainder hcop r₁.val r₂.val).2.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt] at h
      exact h
    · have h := (Nat.chineseRemainder hcop r₁.val r₂.val).2.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt r₂.isLt] at h
      exact h
  choose idx hidx₁ hidx₂ using hcrt
  let ws : Fin P₁ × Fin P₂ → List α := fun p ↦ List.replicate (idx p.1 p.2) a
  have hmem_K : ∀ (p : Fin P₁ × Fin P₂) (t : ℕ),
      ws p ++ List.replicate t a ∈ K ↔ low₁ ≤ (p.1.val + t) % P₁ := by
    intro p t
    rw [modLenDFA_mem_accepts, List.length_append, List.length_replicate, List.length_replicate]
    have hmod : (idx p.1 p.2 + t) % P₁ = (p.1.val + t) % P₁ := by
      rw [Nat.add_mod, hidx₁ p.1 p.2, ← Nat.mod_eq_of_lt p.1.isLt]
      conv_lhs => rw [← Nat.add_mod]
      rw [Nat.mod_eq_of_lt p.1.isLt]
    rw [hmod]
  have hmem_L : ∀ (p : Fin P₁ × Fin P₂) (t : ℕ),
      ws p ++ List.replicate t a ∈ L ↔ low₂ ≤ (p.2.val + t) % P₂ := by
    intro p t
    rw [modLenDFA_mem_accepts, List.length_append, List.length_replicate, List.length_replicate]
    have hmod : (idx p.1 p.2 + t) % P₂ = (p.2.val + t) % P₂ := by
      rw [Nat.add_mod, hidx₂ p.1 p.2, ← Nat.mod_eq_of_lt p.2.isLt]
      conv_lhs => rw [← Nat.add_mod]
      rw [Nat.mod_eq_of_lt p.2.isLt]
    rw [hmod]
  have hadd_rev : (K + L).reverse = K + L := by
    ext w
    rw [Language.mem_reverse, Language.mem_add, Language.mem_add]
    have h1 : w.reverse ∈ K ↔ w ∈ K := by
      have : w ∈ K.reverse ↔ w ∈ K := by rw [hK_rev]
      simpa only [Language.mem_reverse] using this
    have h2 : w.reverse ∈ L ↔ w ∈ L := by
      have : w ∈ L.reverse ↔ w ∈ L := by rw [hL_rev]
      simpa only [Language.mem_reverse] using this
    rw [h1, h2]
  have hsym_rev : (symmDiff K L).reverse = symmDiff K L := by
    ext w
    rw [Language.mem_reverse]
    change (w.reverse ∈ K ∧ w.reverse ∉ L) ∨ (w.reverse ∈ L ∧ w.reverse ∉ K) ↔
      (w ∈ K ∧ w ∉ L) ∨ (w ∈ L ∧ w ∉ K)
    have h1 : w.reverse ∈ K ↔ w ∈ K := by
      have : w ∈ K.reverse ↔ w ∈ K := by rw [hK_rev]
      simpa only [Language.mem_reverse] using this
    have h2 : w.reverse ∈ L ↔ w ∈ L := by
      have : w ∈ L.reverse ↔ w ∈ L := by rw [hL_rev]
      simpa only [Language.mem_reverse] using this
    rw [h1, h2]
  -- Pairwise distinct left quotients of K + L on all P₁ * P₂ pairs
  have hdist_add : Pairwise fun p q : Fin P₁ × Fin P₂ ↦
      (K + L).reverse.leftQuotient (ws p) ≠ (K + L).reverse.leftQuotient (ws q) := by
    rw [hadd_rev]
    intro p q hne heq
    have hiff : ∀ t : ℕ, (ws p ++ List.replicate t a ∈ K + L) ↔
        (ws q ++ List.replicate t a ∈ K + L) := by
      intro t
      have h : List.replicate t a ∈ (K + L).leftQuotient (ws p) ↔
          List.replicate t a ∈ (K + L).leftQuotient (ws q) := by rw [heq]
      simpa only [Language.mem_leftQuotient] using h
    by_cases hpq1 : p.1 = q.1
    · have hpq2 : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext hpq1 h2)
      obtain ⟨t₂, ht2p, ht2q⟩ := exists_shift_sep_interval (low := low₂)
        (by dsimp [low₂]; omega) (by dsimp [P₂, low₂]; omega) hpq2
      let t₁ : Fin P₁ := ⟨(P₁ - p.1.val) % P₁, Nat.mod_lt _ (by omega)⟩
      let t₂' : Fin P₂ := ⟨t₂ % P₂, Nat.mod_lt _ (by omega)⟩
      let t := idx t₁ t₂'
      have ht1 : (p.1.val + t) % P₁ = 0 := by
        rw [Nat.add_mod, hidx₁ t₁ t₂']
        dsimp [t₁]
        rw [← Nat.add_mod, show p.1.val + (P₁ - p.1.val) = P₁ by have := p.1.isLt; omega,
          Nat.mod_self]
      have ht2_mod : t % P₂ = t₂ % P₂ := hidx₂ t₁ t₂'
      have hp_in : ws p ++ List.replicate t a ∈ K + L := by
        rw [Language.mem_add, hmem_L]
        right
        rw [Nat.add_mod, ht2_mod, ← Nat.add_mod]
        exact ht2p
      have hq_in := (hiff t).mp hp_in
      rw [Language.mem_add, hmem_K, hmem_L] at hq_in
      rcases hq_in with hqK | hqL
      · rw [← hpq1, ht1] at hqK
        have : 1 ≤ low₁ := by dsimp [low₁]; exact Nat.one_le_pow _ _ (by omega)
        omega
      · rw [Nat.add_mod, ht2_mod, ← Nat.add_mod] at hqL
        exact ht2q hqL
    · obtain ⟨t₁, ht1p, ht1q⟩ := exists_shift_sep_interval (low := low₁)
        (by dsimp [low₁]; exact Nat.one_le_pow _ _ (by omega)) (by dsimp [low₁]; omega) hpq1
      let t₁' : Fin P₁ := ⟨t₁ % P₁, Nat.mod_lt _ (by omega)⟩
      let t₂' : Fin P₂ := ⟨(P₂ - q.2.val) % P₂, Nat.mod_lt _ (by omega)⟩
      let t := idx t₁' t₂'
      have ht1_mod : t % P₁ = t₁ % P₁ := hidx₁ t₁' t₂'
      have ht2q : (q.2.val + t) % P₂ = 0 := by
        rw [Nat.add_mod, hidx₂ t₁' t₂']
        dsimp [t₂']
        rw [← Nat.add_mod, show q.2.val + (P₂ - q.2.val) = P₂ by have := q.2.isLt; omega,
          Nat.mod_self]
      have hp_in : ws p ++ List.replicate t a ∈ K + L := by
        rw [Language.mem_add, hmem_K]
        left
        rw [Nat.add_mod, ht1_mod, ← Nat.add_mod]
        exact ht1p
      have hq_in := (hiff t).mp hp_in
      rw [Language.mem_add, hmem_K, hmem_L] at hq_in
      rcases hq_in with hqK | hqL
      · rw [Nat.add_mod, ht1_mod, ← Nat.add_mod] at hqK
        exact ht1q hqK
      · rw [ht2q] at hqL
        dsimp [low₂] at hqL; omega
  -- Pairwise distinct left quotients of symmDiff K L on all P₁ * P₂ pairs
  have hdist_sym : Pairwise fun p q : Fin P₁ × Fin P₂ ↦
      (symmDiff K L).reverse.leftQuotient (ws p) ≠ (symmDiff K L).reverse.leftQuotient (ws q) := by
    rw [hsym_rev]
    intro p q hne heq
    have hiff : ∀ t : ℕ, (ws p ++ List.replicate t a ∈ symmDiff K L) ↔
        (ws q ++ List.replicate t a ∈ symmDiff K L) := by
      intro t
      have h : List.replicate t a ∈ (symmDiff K L).leftQuotient (ws p) ↔
          List.replicate t a ∈ (symmDiff K L).leftQuotient (ws q) := by rw [heq]
      simpa only [Language.mem_leftQuotient] using h
    have hsym_mem : ∀ (u : Fin P₁ × Fin P₂) (t : ℕ),
        (ws u ++ List.replicate t a ∈ symmDiff K L) ↔
          ((low₁ ≤ (u.1.val + t) % P₁) ≠ (low₂ ≤ (u.2.val + t) % P₂)) := by
      intro u t
      change ((ws u ++ List.replicate t a ∈ K ∧ ws u ++ List.replicate t a ∉ L) ∨
        (ws u ++ List.replicate t a ∈ L ∧ ws u ++ List.replicate t a ∉ K)) ↔ _
      rw [hmem_K, hmem_L]
      by_cases h1 : low₁ ≤ (u.1.val + t) % P₁ <;> by_cases h2 : low₂ ≤ (u.2.val + t) % P₂ <;>
        simp [h1, h2]
    by_cases hpq1 : p.1 = q.1
    · have hpq2 : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext hpq1 h2)
      obtain ⟨t₂, ht2p, ht2q⟩ := exists_shift_sep_interval (low := low₂)
        (by dsimp [low₂]; omega) (by dsimp [P₂, low₂]; omega) hpq2
      let t := t₂
      have h := hiff t
      rw [hsym_mem p t, hsym_mem q t, hpq1] at h
      simp only [ne_eq, eq_iff_iff] at h
      tauto
    · obtain ⟨t₁, ht1p, ht1q⟩ := exists_shift_sep_interval (low := low₁)
        (by dsimp [low₁]; exact Nat.one_le_pow _ _ (by omega)) (by dsimp [low₁]; omega) hpq1
      obtain ⟨t₂, ht2_agree⟩ := exists_shift_agree_odd (low := low₂) hP2_odd
        (by dsimp [P₂, low₂]; omega) p.2 q.2
      let t₁' : Fin P₁ := ⟨t₁ % P₁, Nat.mod_lt _ (by omega)⟩
      let t₂' : Fin P₂ := ⟨t₂ % P₂, Nat.mod_lt _ (by omega)⟩
      let t := idx t₁' t₂'
      have ht1_mod : t % P₁ = t₁ % P₁ := hidx₁ t₁' t₂'
      have ht2_mod : t % P₂ = t₂ % P₂ := hidx₂ t₁' t₂'
      have h := hiff t
      rw [hsym_mem p t, hsym_mem q t] at h
      simp only [ne_eq, eq_iff_iff] at h
      have hp1 : low₁ ≤ (p.1.val + t) % P₁ := by
        rw [Nat.add_mod, ht1_mod, ← Nat.add_mod]; exact ht1p
      have hq1 : ¬(low₁ ≤ (q.1.val + t) % P₁) := by
        rw [Nat.add_mod, ht1_mod, ← Nat.add_mod]; exact ht1q
      have hpq2 : (low₂ ≤ (p.2.val + t) % P₂) ↔ (low₂ ≤ (q.2.val + t) % P₂) := by
        rw [Nat.add_mod p.2.val, Nat.add_mod q.2.val, ht2_mod, ← Nat.add_mod, ← Nat.add_mod]
        exact ht2_agree
      tauto
  -- Count final pairs in K + L
  let FinPairs := { p : Fin P₁ × Fin P₂ // low₁ ≤ p.1.val ∨ low₂ ≤ p.2.val }
  have hfin_gt : 2 ^ (m + n - 1) < Fintype.card FinPairs := by
    have hcomp : Fintype.card { p : Fin P₁ × Fin P₂ // ¬(low₁ ≤ p.1.val ∨ low₂ ≤ p.2.val) } =
        low₁ * low₂ := by
      let e : { p : Fin P₁ × Fin P₂ // ¬(low₁ ≤ p.1.val ∨ low₂ ≤ p.2.val) } ≃
          Fin low₁ × Fin low₂ :=
        { toFun := fun ⟨⟨p₁, p₂⟩, h⟩ ↦
            ⟨⟨p₁.val, by dsimp only at h; push Not at h; omega⟩,
              ⟨p₂.val, by dsimp only at h; push Not at h; omega⟩⟩
          invFun := fun ⟨i₁, i₂⟩ ↦
            ⟨(⟨i₁.val, by have := i₁.isLt; dsimp [low₁] at *; omega⟩,
              ⟨i₂.val, by have := i₂.isLt; dsimp [P₂, low₂] at *; omega⟩),
              by have := i₁.isLt; have := i₂.isLt; dsimp; omega⟩
          left_inv := fun ⟨⟨p₁, p₂⟩, _⟩ ↦ by rfl
          right_inv := fun ⟨i₁, i₂⟩ ↦ by rfl }
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have htot : Fintype.card FinPairs +
        Fintype.card { p : Fin P₁ × Fin P₂ // ¬(low₁ ≤ p.1.val ∨ low₂ ≤ p.2.val) } = P₁ * P₂ := by
      have h1 := Fintype.card_subtype_compl (p := fun p : Fin P₁ × Fin P₂ ↦
        low₁ ≤ p.1.val ∨ low₂ ≤ p.2.val)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
      have hle : Fintype.card FinPairs ≤ P₁ * P₂ := by
        simpa [Fintype.card_prod, Fintype.card_fin] using
          Fintype.card_subtype_le (fun p : Fin P₁ × Fin P₂ ↦ low₁ ≤ p.1.val ∨ low₂ ≤ p.2.val)
      dsimp only [FinPairs] at hle ⊢
      omega
    rw [hcomp] at htot
    have hpow_mn : 2 ^ (m + n - 1) = 2 * (2 ^ (m - 1) * 2 ^ (n - 1)) := by
      rw [show m + n - 1 = (m - 1) + (n - 1) + 1 by omega, Nat.pow_succ, Nat.pow_add]
      ring
    have hP12 : P₁ * P₂ = 4 * (2 ^ (m - 1) * 2 ^ (n - 1)) - 2 * 2 ^ (m - 1) := by
      have h1 : P₂ = 2 * 2 ^ (n - 1) - 1 := by dsimp [P₂]; omega
      rw [hpow_m, h1, Nat.mul_sub, mul_one]
      have : 2 * 2 ^ (m - 1) * (2 * 2 ^ (n - 1)) = 4 * (2 ^ (m - 1) * 2 ^ (n - 1)) := by ring
      rw [this]
    have hlow12 : low₁ * low₂ = 2 ^ (m - 1) * 2 ^ (n - 1) - 2 ^ (m - 1) := by
      dsimp [low₁, low₂]
      rw [Nat.mul_sub, mul_one]
    have hge1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have hprod_ge : 2 * 2 ^ (m - 1) ≤ 2 ^ (m - 1) * 2 ^ (n - 1) := by
      calc 2 * 2 ^ (m - 1) = 2 ^ (m - 1) * 2 := Nat.mul_comm _ _
        _ ≤ 2 ^ (m - 1) * 2 ^ (n - 1) := Nat.mul_le_mul_left _ hhalf_n
    omega
  have htot_gt : 2 ^ (m + n - 1) < Fintype.card (Fin P₁ × Fin P₂) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hpow_mn : 2 ^ (m + n - 1) = 2 ^ m * 2 ^ (n - 1) := by
      rw [show m + n - 1 = m + (n - 1) by omega, Nat.pow_add]
    rw [hpow_mn]
    have hlt : 2 ^ (n - 1) < P₂ := by dsimp [P₂]; omega
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  refine ⟨K, L, hK_afa, hL_afa, ?_, ?_, ?_⟩
  · -- AFA lower bound for K + L
    intro k hk
    rcases hasAFA_iff.mp hk with ⟨σ, _, _, M, hAFA, hMcard, hMacc⟩
    rw [← hMcard]
    refine afa_card_ge_of_rev_final_leftQuotient (by omega) M hAFA hMacc
      (fun x : FinPairs ↦ ws x.1) ?_ ?_ hfin_gt
    · intro x
      rw [hadd_rev, Language.mem_add]
      have h0K := hmem_K x.1 0
      have h0L := hmem_L x.1 0
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero,
        Nat.mod_eq_of_lt x.1.1.isLt, Nat.mod_eq_of_lt x.1.2.isLt] at h0K h0L
      rw [h0K, h0L]
      exact x.2
    · intro x y hne
      exact hdist_add (fun h ↦ hne (Subtype.ext h))
  · -- BFA lower bound for K + L
    intro k hk
    rcases hasBFA_iff.mp hk with ⟨σ, _, _, M, hMcard, hMacc⟩
    rw [← hMcard]
    exact bfa_card_ge_of_rev_leftQuotient (by omega) M hMacc ws hdist_add htot_gt
  · -- BFA lower bound for symmDiff K L
    intro k hk
    rcases hasBFA_iff.mp hk with ⟨σ, _, _, M, hMcard, hMacc⟩
    rw [← hMcard]
    exact bfa_card_ge_of_rev_leftQuotient (by omega) M hMacc ws hdist_sym htot_gt

/-- Unary `m = 1, n = 1` witness for BFA union and BFA/AFA symmetric difference:
`K = {[]}` and `L = {w | w.length % 2 = 1}` are `1`-state AFA languages whose union equals their
symmetric difference and has `3 > 2^1` pairwise distinct left quotients. -/
private theorem unary_one_one_bfa_witness {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α) :
    ∃ K L : Language α,
      HasAFA K 1 ∧ HasAFA L 1 ∧
      (∀ k, HasBFA (K + L) k → 2 ≤ k) ∧
      (∀ k, HasBFA (symmDiff K L) k → 2 ≤ k) := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let a : α := Classical.arbitrary α
  let D₁ : DFA α Bool :=
    { step := fun _ _ ↦ false
      start := true
      accept := {true} }
  let D₂ : DFA α Bool :=
    { step := fun q _ ↦ !q
      start := false
      accept := {true} }
  have hD1_mem : ∀ w : List α, w ∈ D₁.accepts ↔ w = [] := by
    intro w
    cases w with
    | nil => simp [D₁, DFA.mem_accepts]
    | cons x xs =>
      have hfl : ∀ u : List α, D₁.evalFrom false u = false := by
        intro u; induction u with | nil => rfl | cons _ _ ih => exact ih
      simp [D₁, DFA.mem_accepts, DFA.eval, hfl]
  have hD2_eval : ∀ w : List α, D₂.eval w = decide (w.length % 2 = 1) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w x ih =>
      rw [DFA.eval_append_singleton, ih, List.length_append, List.length_singleton]
      change (!decide (w.length % 2 = 1)) = decide ((w.length + 1) % 2 = 1)
      by_cases h : w.length % 2 = 1
      · have h' : (w.length + 1) % 2 ≠ 1 := by omega
        simp [h, h']
      · have h' : (w.length + 1) % 2 = 1 := by omega
        simp [h, h']
  have hD2_mem : ∀ w : List α, w ∈ D₂.accepts ↔ w.length % 2 = 1 := by
    intro w
    rw [DFA.mem_accepts, hD2_eval]
    change decide (w.length % 2 = 1) = true ↔ _
    simp
  have hD1_rev : D₁.accepts.reverse = D₁.accepts := by
    ext w; rw [Language.mem_reverse, hD1_mem, hD1_mem, List.reverse_eq_nil_iff]
  have hD2_rev : D₂.accepts.reverse = D₂.accepts := by
    ext w; rw [Language.mem_reverse, hD2_mem, hD2_mem, List.length_reverse]
  have hfin1 : Nat.card D₁.accept = 1 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card { x : Bool // x = true } = 1
    exact Fintype.card_subtype_eq true
  have hfin2 : Nat.card D₂.accept = 1 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card { x : Bool // x = true } = 1
    exact Fintype.card_subtype_eq true
  have hK : HasAFA D₁.accepts 1 := by
    have hdfa : HasDFAWithFinal D₁.accepts.reverse (2 ^ 1) (2 ^ (1 - 1)) := by
      rw [hD1_rev]
      exact hasDFAWithFinal_iff.mpr ⟨Bool, inferInstance, inferInstance, D₁, by simp,
        by rw [hfin1]; norm_num, rfl⟩
    simpa only [Language.reverse_reverse] using co_dfa_to_afa (le_refl 1) hdfa
  have hL : HasAFA D₂.accepts 1 := by
    have hdfa : HasDFAWithFinal D₂.accepts.reverse (2 ^ 1) (2 ^ (1 - 1)) := by
      rw [hD2_rev]
      exact hasDFAWithFinal_iff.mpr ⟨Bool, inferInstance, inferInstance, D₂, by simp,
        by rw [hfin2]; norm_num, rfl⟩
    simpa only [Language.reverse_reverse] using co_dfa_to_afa (le_refl 1) hdfa
  have heq_op : D₁.accepts + D₂.accepts = symmDiff D₁.accepts D₂.accepts := by
    ext w
    rw [Language.mem_add]
    change (w ∈ D₁.accepts ∨ w ∈ D₂.accepts) ↔
      (w ∈ D₁.accepts ∧ w ∉ D₂.accepts) ∨ (w ∈ D₂.accepts ∧ w ∉ D₁.accepts)
    rw [hD1_mem, hD2_mem]
    by_cases hw : w = []
    · subst hw; simp
    · simp [hw]
  have hrev_add : (D₁.accepts + D₂.accepts).reverse = D₁.accepts + D₂.accepts := by
    ext w
    rw [Language.mem_reverse, Language.mem_add, Language.mem_add, hD1_mem, hD1_mem,
      hD2_mem, hD2_mem, List.reverse_eq_nil_iff, List.length_reverse]
  let ws : Fin 3 → List α
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [a]
    | ⟨2, _⟩ => [a, a]
  have hdist : Pairwise fun i j : Fin 3 ↦
      (D₁.accepts + D₂.accepts).reverse.leftQuotient (ws i) ≠
      (D₁.accepts + D₂.accepts).reverse.leftQuotient (ws j) := by
    rw [hrev_add]
    intro i j hne heq
    have hiff : ∀ u, (ws i ++ u ∈ D₁.accepts + D₂.accepts) ↔
        (ws j ++ u ∈ D₁.accepts + D₂.accepts) := by
      intro u
      have h : u ∈ (D₁.accepts + D₂.accepts).leftQuotient (ws i) ↔
          u ∈ (D₁.accepts + D₂.accepts).leftQuotient (ws j) := by rw [heq]
      simpa only [Language.mem_leftQuotient] using h
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · have h := hiff [a]
      simp [ws, Language.mem_add, hD1_mem, hD2_mem] at h
    · have h := hiff []
      simp [ws, Language.mem_add, hD1_mem, hD2_mem] at h
    · have h := hiff [a]
      simp [ws, Language.mem_add, hD1_mem, hD2_mem] at h
    · exact hne rfl
    · have h := hiff []
      simp [ws, Language.mem_add, hD1_mem, hD2_mem] at h
    · have h := hiff []
      simp [ws, Language.mem_add, hD1_mem, hD2_mem] at h
    · have h := hiff []
      simp [ws, Language.mem_add, hD1_mem, hD2_mem] at h
    · exact hne rfl
  refine ⟨D₁.accepts, D₂.accepts, hK, hL, ?_, ?_⟩
  · intro k hk
    rcases hasBFA_iff.mp hk with ⟨σ, _, _, M, hMcard, hMacc⟩
    rw [← hMcard]
    exact bfa_card_ge_of_rev_leftQuotient (by omega) M hMacc ws hdist (by simp)
  · rw [← heq_op]
    intro k hk
    rcases hasBFA_iff.mp hk with ⟨σ, _, _, M, hMcard, hMacc⟩
    rw [← hMcard]
    exact bfa_card_ge_of_rev_leftQuotient (by omega) M hMacc ws hdist (by simp)

end LengthCycleWitness

/-! ### Theorem 14 Tightness & Binary `(1, 1)` Witness -/

/-- **Theorem 14 (tightness, `|Σ| ≥ 1`, `2 ≤ m ∨ 2 ≤ n`)** (`main.tex:708-740`): over any nonempty
alphabet, whenever `1 ≤ m`, `1 ≤ n`, and `2 ≤ m ∨ 2 ≤ n`, there exist an `m`-state AFA language
`K` and an `n`-state AFA language `L` such that every AFA accepting `K + L` has at least
`m + n + 1` states. -/
theorem thm_union_afa_tight {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 2 ≤ m ∨ 2 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasAFA (K + L) k → m + n + 1 ≤ k := by
  rcases hmn with hm2 | hn2
  · obtain ⟨L, K, hL, hK, hafa, _, _⟩ := unary_coprime_witness hα hn hm2
    refine ⟨K, L, hK, hL, fun k hk ↦ ?_⟩
    rw [add_comm] at hk
    have := hafa k hk
    omega
  · obtain ⟨K, L, hK, hL, hafa, _, _⟩ := unary_coprime_witness hα hm hn2
    exact ⟨K, L, hK, hL, hafa⟩

/-- **Theorem 14 (binary `m = n = 1` tightness)**: over a binary alphabet (`|Σ| ≥ 2`), the
`m + n + 1 = 3` bound for union on AFAs is also tight at `m = 1, n = 1`, witnessed by
`K = {odd # of a}` and `L = {odd # of b}` (whose union has `3 > 2^1` distinguishable final states).
-/
theorem thm_union_afa_tight_binary {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasAFA (K + L) k → m + n + 1 ≤ k := by
  classical
  by_cases hmn : 2 ≤ m ∨ 2 ≤ n
  · exact thm_union_afa_tight (by omega) hm hn hmn
  · have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    subst hm1 hn1
    have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have hba : b ≠ a := Ne.symm hab
    let D₁ : DFA α Bool :=
      { step := fun q c ↦ if c = a then !q else q
        start := false
        accept := {true} }
    let D₂ : DFA α Bool :=
      { step := fun q c ↦ if c = b then !q else q
        start := false
        accept := {true} }
    have hcount : ∀ (x : α) (w : List α),
        ({ step := fun q c ↦ if c = x then !q else q, start := false, accept := {true} } :
          DFA α Bool).eval w = decide ((w.count x) % 2 = 1) := by
      intro x w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w c ih =>
        rw [DFA.eval_append_singleton, ih, List.count_append, List.count_singleton]
        by_cases hcx : c = x
        · subst hcx
          simp only [↓reduceIte, beq_self_eq_true]
          by_cases hp : w.count c % 2 = 1
          · have hp' : (w.count c + 1) % 2 ≠ 1 := by omega
            simp [hp, hp']
          · have hp' : (w.count c + 1) % 2 = 1 := by omega
            simp [hp, hp']
        · simp [hcx]
    have hD1_mem : ∀ w : List α, w ∈ D₁.accepts ↔ w.count a % 2 = 1 := by
      intro w; rw [DFA.mem_accepts, hcount a w]; change decide _ = true ↔ _; simp
    have hD2_mem : ∀ w : List α, w ∈ D₂.accepts ↔ w.count b % 2 = 1 := by
      intro w; rw [DFA.mem_accepts, hcount b w]; change decide _ = true ↔ _; simp
    have hD1_rev : D₁.accepts.reverse = D₁.accepts := by
      ext w; rw [Language.mem_reverse, hD1_mem, hD1_mem, List.count_reverse]
    have hD2_rev : D₂.accepts.reverse = D₂.accepts := by
      ext w; rw [Language.mem_reverse, hD2_mem, hD2_mem, List.count_reverse]
    have hfin1 : Nat.card D₁.accept = 1 := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card { x : Bool // x = true } = 1
      exact Fintype.card_subtype_eq true
    have hfin2 : Nat.card D₂.accept = 1 := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card { x : Bool // x = true } = 1
      exact Fintype.card_subtype_eq true
    have hK : HasAFA D₁.accepts 1 := by
      have hdfa : HasDFAWithFinal D₁.accepts.reverse (2 ^ 1) (2 ^ (1 - 1)) := by
        rw [hD1_rev]
        exact hasDFAWithFinal_iff.mpr ⟨Bool, inferInstance, inferInstance, D₁, by simp,
          by rw [hfin1]; norm_num, rfl⟩
      simpa only [Language.reverse_reverse] using co_dfa_to_afa (le_refl 1) hdfa
    have hL : HasAFA D₂.accepts 1 := by
      have hdfa : HasDFAWithFinal D₂.accepts.reverse (2 ^ 1) (2 ^ (1 - 1)) := by
        rw [hD2_rev]
        exact hasDFAWithFinal_iff.mpr ⟨Bool, inferInstance, inferInstance, D₂, by simp,
          by rw [hfin2]; norm_num, rfl⟩
      simpa only [Language.reverse_reverse] using co_dfa_to_afa (le_refl 1) hdfa
    have hrev_add : (D₁.accepts + D₂.accepts).reverse = D₁.accepts + D₂.accepts := by
      ext w
      rw [Language.mem_reverse, Language.mem_add, Language.mem_add, hD1_mem, hD1_mem,
        hD2_mem, hD2_mem, List.count_reverse, List.count_reverse]
    let ws : Fin 3 → List α
      | ⟨0, _⟩ => [a]
      | ⟨1, _⟩ => [b]
      | ⟨2, _⟩ => [a, b]
    have hmem : ∀ i : Fin 3, ws i ∈ (D₁.accepts + D₂.accepts).reverse := by
      intro i
      rw [hrev_add, Language.mem_add, hD1_mem, hD2_mem]
      fin_cases i
      · left; simp [ws]
      · right; simp [ws]
      · left; simp [ws, hab]
    have hdist : Pairwise fun i j : Fin 3 ↦
        (D₁.accepts + D₂.accepts).reverse.leftQuotient (ws i) ≠
        (D₁.accepts + D₂.accepts).reverse.leftQuotient (ws j) := by
      rw [hrev_add]
      intro i j hne heq
      have hiff : ∀ u, (ws i ++ u ∈ D₁.accepts + D₂.accepts) ↔
          (ws j ++ u ∈ D₁.accepts + D₂.accepts) := by
        intro u
        have h : u ∈ (D₁.accepts + D₂.accepts).leftQuotient (ws i) ↔
            u ∈ (D₁.accepts + D₂.accepts).leftQuotient (ws j) := by rw [heq]
        simpa only [Language.mem_leftQuotient] using h
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · have h := hiff [a]
        simp [ws, Language.mem_add, hD1_mem, hD2_mem, hab, hba] at h
      · have h := hiff [a]
        simp [ws, Language.mem_add, hD1_mem, hD2_mem, hab, hba] at h
      · have h := hiff [a]
        simp [ws, Language.mem_add, hD1_mem, hD2_mem, hab, hba] at h
      · exact hne rfl
      · have h := hiff [b]
        simp [ws, Language.mem_add, hD1_mem, hD2_mem, hab, hba] at h
      · have h := hiff [a]
        simp [ws, Language.mem_add, hD1_mem, hD2_mem, hab, hba] at h
      · have h := hiff [b]
        simp [ws, Language.mem_add, hD1_mem, hD2_mem, hab, hba] at h
      · exact hne rfl
    refine ⟨D₁.accepts, D₂.accepts, hK, hL, fun k hk ↦ ?_⟩
    rcases hasAFA_iff.mp hk with ⟨σ, _, _, M, hAFA, hMcard, hMacc⟩
    rw [← hMcard]
    exact afa_card_ge_of_rev_final_leftQuotient (by omega) M hAFA hMacc ws hmem hdist (by simp)

/-! ### Tightness for Remaining Boolean Operations (`main.tex:742-748`) -/

/-- **Union on BFAs (tightness)** (`main.tex:748`): for all `1 ≤ m`, `1 ≤ n` over any nonempty
alphabet (`|Σ| ≥ 1`), there exist an `m`-state AFA language `K` and an `n`-state AFA language `L`
such that every BFA accepting `K + L` has at least `m + n` states. -/
theorem thm_union_bfa_tight {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasBFA (K + L) k → m + n ≤ k := by
  by_cases hmn : 2 ≤ m ∨ 2 ≤ n
  · rcases hmn with hm2 | hn2
    · obtain ⟨L, K, hL, hK, _, hbfa, _⟩ := unary_coprime_witness hα hn hm2
      refine ⟨K, L, hK, hL, fun k hk ↦ ?_⟩
      rw [add_comm] at hk
      have := hbfa k hk
      omega
    · obtain ⟨K, L, hK, hL, _, hbfa, _⟩ := unary_coprime_witness hα hm hn2
      exact ⟨K, L, hK, hL, hbfa⟩
  · have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    subst hm1 hn1
    obtain ⟨K, L, hK, hL, hbfa, _⟩ := unary_one_one_bfa_witness hα
    exact ⟨K, L, hK, hL, hbfa⟩

/-- **Symmetric difference on BFAs and AFAs (tightness)** (`main.tex:744-748`): for all `1 ≤ m`,
`1 ≤ n` over any nonempty alphabet (`|Σ| ≥ 1`), there exist an `m`-state AFA language `K` and an
`n`-state AFA language `L` such that every BFA (hence every AFA) accepting `symmDiff K L` has at
least `m + n` states. -/
theorem thm_symmDiff_bfa_tight {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧
      ∀ k, HasBFA (symmDiff K L) k → m + n ≤ k := by
  by_cases hmn : 2 ≤ m ∨ 2 ≤ n
  · rcases hmn with hm2 | hn2
    · obtain ⟨L, K, hL, hK, _, _, hsym⟩ := unary_coprime_witness hα hn hm2
      refine ⟨K, L, hK, hL, fun k hk ↦ ?_⟩
      rw [symmDiff_comm] at hk
      have := hsym k hk
      omega
    · obtain ⟨K, L, hK, hL, _, _, hsym⟩ := unary_coprime_witness hα hm hn2
      exact ⟨K, L, hK, hL, hsym⟩
  · have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    subst hm1 hn1
    obtain ⟨K, L, hK, hL, _, hsym⟩ := unary_one_one_bfa_witness hα
    exact ⟨K, L, hK, hL, hsym⟩

private theorem compl_inf_compl_eq_add {α : Type u} (K L : Language α) :
    ((Kᶜ : Language α) ⊓ (Lᶜ : Language α))ᶜ = K + L := by
  ext w; change ¬(w ∉ K ∧ w ∉ L) ↔ w ∈ K ∨ w ∈ L; tauto

private theorem compl_sdiff_left_eq_add {α : Type u} (K L : Language α) :
    ((Kᶜ : Language α) - L)ᶜ = K + L := by
  ext w; change ¬(w ∉ K ∧ w ∉ L) ↔ w ∈ K ∨ w ∈ L; tauto

/-- **Intersection on BFAs (tightness)** (`main.tex:742-748`): by De Morgan's law and
Proposition 13, for all `1 ≤ m`, `1 ≤ n` (`|Σ| ≥ 1`), `m + n` is tight. -/
theorem thm_inter_bfa_tight {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasBFA (K ⊓ L) k → m + n ≤ k := by
  obtain ⟨K, L, hK, hL, htight⟩ := thm_union_bfa_tight hα hm hn
  exact ⟨Kᶜ, Lᶜ, hasAFA_compl hK, hasAFA_compl hL, fun k hk ↦
    htight k (compl_inf_compl_eq_add K L ▸ hasBFA_compl hk)⟩

/-- **Intersection on AFAs (tightness, `|Σ| ≥ 1`, `2 ≤ m ∨ 2 ≤ n`)** (`main.tex:742-743`): by De
Morgan's law and Proposition 13, `m + n + 1` is tight. -/
theorem thm_inter_afa_tight {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 2 ≤ m ∨ 2 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasAFA (K ⊓ L) k → m + n + 1 ≤ k := by
  obtain ⟨K, L, hK, hL, htight⟩ := thm_union_afa_tight hα hm hn hmn
  exact ⟨Kᶜ, Lᶜ, hasAFA_compl hK, hasAFA_compl hL, fun k hk ↦
    htight k (compl_inf_compl_eq_add K L ▸ hasAFA_compl hk)⟩

/-- **Intersection on AFAs (tightness, `|Σ| ≥ 2`, all `m, n ≥ 1`)** (`main.tex:742-743`): by De
Morgan's law and Proposition 13, `m + n + 1` is tight for all `1 ≤ m`, `1 ≤ n` over a binary
alphabet. -/
theorem thm_inter_afa_tight_binary {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasAFA (K ⊓ L) k → m + n + 1 ≤ k := by
  obtain ⟨K, L, hK, hL, htight⟩ := thm_union_afa_tight_binary hα hm hn
  exact ⟨Kᶜ, Lᶜ, hasAFA_compl hK, hasAFA_compl hL, fun k hk ↦
    htight k (compl_inf_compl_eq_add K L ▸ hasAFA_compl hk)⟩

/-- **Difference on BFAs (tightness)** (`main.tex:743, 748`): for all `1 ≤ m`, `1 ≤ n`
(`|Σ| ≥ 1`), `m + n` is tight. -/
theorem thm_sdiff_bfa_tight {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasBFA (K - L) k → m + n ≤ k := by
  obtain ⟨K, L, hK, hL, htight⟩ := thm_union_bfa_tight hα hm hn
  exact ⟨Kᶜ, L, hasAFA_compl hK, hL, fun k hk ↦
    htight k (compl_sdiff_left_eq_add K L ▸ hasBFA_compl hk)⟩

/-- **Difference on AFAs (tightness, `|Σ| ≥ 1`, `2 ≤ m ∨ 2 ≤ n`)** (`main.tex:743`): `m + n + 1`
is tight. -/
theorem thm_sdiff_afa_tight {α : Type u} [Fintype α] (hα : 1 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 2 ≤ m ∨ 2 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasAFA (K - L) k → m + n + 1 ≤ k := by
  obtain ⟨K, L, hK, hL, htight⟩ := thm_union_afa_tight hα hm hn hmn
  exact ⟨Kᶜ, L, hasAFA_compl hK, hL, fun k hk ↦
    htight k (compl_sdiff_left_eq_add K L ▸ hasAFA_compl hk)⟩

/-- **Difference on AFAs (tightness, `|Σ| ≥ 2`, all `m, n ≥ 1`)** (`main.tex:743`): `m + n + 1` is
tight for all `1 ≤ m`, `1 ≤ n` over a binary alphabet. -/
theorem thm_sdiff_afa_tight_binary {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧ ∀ k, HasAFA (K - L) k → m + n + 1 ≤ k := by
  obtain ⟨K, L, hK, hL, htight⟩ := thm_union_afa_tight_binary hα hm hn
  exact ⟨Kᶜ, L, hasAFA_compl hK, hL, fun k hk ↦
    htight k (compl_sdiff_left_eq_add K L ▸ hasAFA_compl hk)⟩

end Papers.arxiv_2309_02748
