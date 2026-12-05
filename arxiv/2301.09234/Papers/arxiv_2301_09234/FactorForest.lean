module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.TwoWayDFT
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order

/-!
# Colcombet's Deterministic Two-Sided Ramseyan Split

This module formalizes Colcombet's deterministic forward and two-sided Ramseyan splits over any
finite monoid `M`, used in the proof of Theorem `thm:interp-polyreg` (Bojańczyk–Kiefer–Lhote 2019,
`main.tex` Section 5.1: every two-dimensional first-order interpretation is polyregular).

For any morphism `h : Γ → M` into a finite monoid `M`:
* `colcombetFwdDFA h` is a deterministic left-to-right `SimpleDFA` emitting colors in `FwdCol M`
  satisfying the forward Ramseyan property `u * v = u` (`colcombetFwd_ramseyan`).
* `colcombetBwdDFA h` is a deterministic right-to-left `SimpleDFA` on `Γ × FwdCol M` that upgrades
  the forward split to a full two-sided split `colcombetFull h w : Fin w.length → FullCol M`
  satisfying `u = v ∧ u * u = u` (`colcombetFull_idempotent`).

## Main definitions

* `Papers.arxiv_2301_09234.evalList`, `evalSlice`: monoid evaluation on words and slices.
* `Papers.arxiv_2301_09234.FwdState`, `FwdCol`, `colcombetFwdDFA`, `colcombetFwdColor`:
  Colcombet's forward Green-`L` Ramseyan split automaton.
* `Papers.arxiv_2301_09234.BwdState`, `FullCol`, `colcombetBwdDFA`, `colcombetFull`:
  two-sided idempotent Ramseyan split via a forward DFA followed by a backward DFA.

## Main results

* `Papers.arxiv_2301_09234.colcombetFwd_ramseyan`: forward Ramseyan property `u * v = u`.
* `Papers.arxiv_2301_09234.colcombetFull_idempotent`: two-sided idempotence `u = v ∧ u * u = u`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Monoid evaluation on lists and slices -/

/-- Evaluate a letter map `h : Γ → M` into a monoid `M` on a list `w` from left to right. -/
@[expose] def evalList {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ) : M :=
  (w.map h).prod

@[simp] theorem evalList_nil {Γ M : Type*} [Monoid M] (h : Γ → M) :
    evalList h [] = 1 := rfl

theorem evalList_singleton {Γ M : Type*} [Monoid M] (h : Γ → M) (c : Γ) :
    evalList h [c] = h c := by
  simp [evalList]

@[simp] theorem evalList_cons {Γ M : Type*} [Monoid M] (h : Γ → M) (c : Γ) (w : List Γ) :
    evalList h (c :: w) = h c * evalList h w := by
  simp [evalList]

@[simp] theorem evalList_append {Γ M : Type*} [Monoid M] (h : Γ → M) (u v : List Γ) :
    evalList h (u ++ v) = evalList h u * evalList h v := by
  simp [evalList]

/-- Evaluate `h : Γ → M` on the half-open slice `w[a..b) = (w.drop a).take (b - a)`. -/
@[expose] def evalSlice {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ) (a b : ℕ) : M :=
  evalList h ((w.drop a).take (b - a))

theorem evalSlice_eq {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ) (a b : ℕ) :
    evalSlice h w a b = evalList h ((w.drop a).take (b - a)) := rfl

theorem list_slice_append {Γ : Type*} (w : List Γ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (w.drop a).take (b - a) ++ (w.drop b).take (c - b) = (w.drop a).take (c - a) := by
  have h1 : w.drop b = (w.drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [h1]
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h2, List.take_add]

theorem evalSlice_refl {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ) (a : ℕ) :
    evalSlice h w a a = 1 := by
  simp [evalSlice]

theorem evalSlice_append {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    evalSlice h w a b * evalSlice h w b c = evalSlice h w a c := by
  rw [evalSlice, evalSlice, evalSlice, ← evalList_append, list_slice_append w hab hbc]

theorem evalSlice_step {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ) {a : ℕ}
    (ha : a < w.length) :
    evalSlice h w a (a + 1) = h w[a] := by
  have hdrop : (w.drop a).take 1 = [w[a]] := by
    rw [List.drop_eq_getElem_cons ha]; rfl
  simp [evalSlice, hdrop]

theorem evalSlice_succ_right {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ) {a b : ℕ}
    (hab : a ≤ b) (hb : b < w.length) :
    evalSlice h w a (b + 1) = evalSlice h w a b * h w[b] := by
  rw [← evalSlice_append h w hab (Nat.le_succ b), evalSlice_step h w hb]

theorem evalSlice_succ_left {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ) {a b : ℕ}
    (ha : a < b) (hb : b ≤ w.length) :
    evalSlice h w a b = h w[a] * evalSlice h w (a + 1) b := by
  rw [← evalSlice_append h w (Nat.le_succ a) ha, evalSlice_step h w (by omega)]

/-! ## Green's `L`-preorder on a finite monoid -/

/-- Green's `L`-preorder `a ≤_L b` in a monoid `M`: `a` lies in the left ideal generated by `b`. -/
def Lle {M : Type*} [Monoid M] (a b : M) : Prop :=
  ∃ c : M, c * b = a

/-- Strict Green `L`-order `a <_L b`. -/
def Llt {M : Type*} [Monoid M] (a b : M) : Prop :=
  Lle a b ∧ ¬ Lle b a

theorem Lle.refl {M : Type*} [Monoid M] (a : M) : Lle a a :=
  ⟨1, one_mul a⟩

theorem Lle.trans {M : Type*} [Monoid M] {a b c : M} (h₁ : Lle a b) (h₂ : Lle b c) :
    Lle a c := by
  rcases h₁ with ⟨x, rfl⟩
  rcases h₂ with ⟨y, rfl⟩
  exact ⟨x * y, by rw [mul_assoc]⟩

theorem Lle.mul_right {M : Type*} [Monoid M] {a b : M} (h : Lle a b) (x : M) :
    Lle (a * x) (b * x) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c, by rw [mul_assoc]⟩

theorem Lle.one {M : Type*} [Monoid M] (a : M) : Lle a 1 :=
  ⟨a, mul_one a⟩

theorem Lle.mul_left {M : Type*} [Monoid M] (a b : M) : Lle (a * b) b :=
  ⟨a, rfl⟩

theorem Llt.irrefl {M : Type*} [Monoid M] (a : M) : ¬ Llt a a :=
  fun h => h.2 (Lle.refl a)

theorem Llt.trans {M : Type*} [Monoid M] {a b c : M} (h₁ : Llt a b) (h₂ : Llt b c) :
    Llt a c :=
  ⟨h₁.1.trans h₂.1, fun hca => h₁.2 (h₂.1.trans hca)⟩

theorem Llt.ne {M : Type*} [Monoid M] {a b : M} (h : Llt a b) : a ≠ b :=
  fun heq => Llt.irrefl a (heq ▸ h)

/-- In a finite monoid, left inverses are right inverses. -/
theorem mul_eq_one_comm_of_finite {M : Type*} [Monoid M] [Finite M] {a b : M}
    (h : a * b = 1) : b * a = 1 := by
  have hinj : Function.Injective (b * ·) := fun x y hxy => by
    have := congrArg (a * ·) hxy
    simpa [← mul_assoc, h] using this
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.1 hinj) 1
  change b * c = 1 at hc
  have hac : a = c := by
    calc a = a * (b * c) := by rw [hc, mul_one]
      _ = (a * b) * c := (mul_assoc _ _ _).symm
      _ = c := by rw [h, one_mul]
  exact hac ▸ hc

/-- In a finite monoid, if `1 ≰_L y` then `1 ≰_L y * x` for every `x`. -/
theorem not_lle_one_mul {M : Type*} [Monoid M] [Finite M] {y x : M}
    (hy : ¬ Lle (1 : M) y) : ¬ Lle (1 : M) (y * x) := by
  rintro ⟨z, hz⟩
  have h1 : (z * y) * x = 1 := by rwa [mul_assoc]
  have h2 : x * (z * y) = 1 := mul_eq_one_comm_of_finite h1
  exact hy ⟨x * z, by rwa [mul_assoc]⟩

/-! ## Colcombet's forward deterministic Ramseyan split -/

/-- State of Colcombet's forward automaton: a nonempty list strictly increasing in `<_L`. -/
@[expose] def FwdState (M : Type*) [Monoid M] : Type _ :=
  { st : List M // st ≠ [] ∧ st.Pairwise Llt }

private theorem pairwise_llt_nodup {M : Type*} [Monoid M] {l : List M}
    (h : l.Pairwise Llt) : l.Nodup :=
  h.imp fun hab => Llt.ne hab

private theorem fwdState_length_le {M : Type*} [Monoid M] [Fintype M] (s : FwdState M) :
    s.1.length ≤ Fintype.card M :=
  (pairwise_llt_nodup s.2.2).length_le_card

noncomputable instance instFiniteFwdState {M : Type*} [Monoid M] [Finite M] :
    Finite (FwdState M) := by
  classical
  have _ : Fintype M := Fintype.ofFinite M
  let emb : FwdState M → Fin (Fintype.card M + 1) × (Fin (Fintype.card M) → Option M) :=
    fun s => (⟨s.1.length, Nat.lt_succ_of_le (fwdState_length_le s)⟩, fun i => s.1[i.1]?)
  refine Finite.of_injective emb fun s₁ s₂ h => ?_
  apply Subtype.ext
  have hlen : s₁.1.length = s₂.1.length := congrArg Fin.val (Prod.mk.inj h).1
  have hget : ∀ i : Fin (Fintype.card M), s₁.1[i.1]? = s₂.1[i.1]? :=
    congr_fun (Prod.mk.inj h).2
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hi_card : i < Fintype.card M := lt_of_lt_of_le hi₁ (fwdState_length_le s₁)
  have hopt := hget ⟨i, hi_card⟩
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hopt
  exact Option.some.inj hopt

noncomputable instance instFintypeFwdState {M : Type*} [Monoid M] [Fintype M] :
    Fintype (FwdState M) :=
  Fintype.ofFinite (FwdState M)

/-- Initial state `[1]` of Colcombet's forward automaton. -/
def fwdStart (M : Type*) [Monoid M] : FwdState M :=
  ⟨[1], List.cons_ne_nil _ _, List.pairwise_singleton _ _⟩

/-- Colors emitted by Colcombet's forward automaton: `(rank, val) ∈ Fin |M| × M`.
Smaller `rank` corresponds to a strictly LARGER color. -/
structure FwdCol (M : Type*) [Fintype M] where
  /-- Collapsed-checkpoint rank (smaller rank = higher color). -/
  rank : Fin (Fintype.card M)
  /-- Monoid element at the collapsed checkpoint. -/
  val : M
  deriving DecidableEq

noncomputable instance instFintypeFwdCol {M : Type*} [Fintype M] : Fintype (FwdCol M) :=
  Fintype.ofEquiv (Fin (Fintype.card M) × M)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun c => (c.rank, c.val)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Encoding of `FwdCol M` into `Lex (OrderDual (Fin |M|) × Fin |M|)` giving a linear order
where smaller `rank` is strictly larger. -/
noncomputable def fwdColKey {M : Type*} [Fintype M] (c : FwdCol M) :
    Lex (OrderDual (Fin (Fintype.card M)) × Fin (Fintype.card M)) :=
  toLex (OrderDual.toDual c.rank, Fintype.equivFin M c.val)

theorem fwdColKey_injective {M : Type*} [Fintype M] :
    Function.Injective (fwdColKey (M := M)) := by
  intro a b h
  have h' : (OrderDual.toDual a.rank, Fintype.equivFin M a.val) =
      (OrderDual.toDual b.rank, Fintype.equivFin M b.val) :=
    ofLex.congr_arg h
  have hr : a.rank = b.rank := congrArg OrderDual.ofDual (Prod.mk.inj h').1
  have hv : a.val = b.val := (Fintype.equivFin M).injective (Prod.mk.inj h').2
  cases a; cases b; cases hr; cases hv; rfl

noncomputable instance instLinearOrderFwdCol {M : Type*} [Fintype M] :
    LinearOrder (FwdCol M) :=
  LinearOrder.lift' fwdColKey fwdColKey_injective

theorem FwdCol.rank_le_of_le {M : Type*} [Fintype M] {c₁ c₂ : FwdCol M} (h : c₁ ≤ c₂) :
    c₂.rank ≤ c₁.rank := by
  have hlex : fwdColKey c₁ ≤ fwdColKey c₂ := h
  rcases Prod.Lex.le_iff.1 hlex with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

private theorem pairwise_of_adj {M : Type*} [Monoid M] {l : List M}
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → Llt l[i] l[i + 1]) :
    l.Pairwise Llt := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact hadj i hj
  | succ d ih =>
    have hm : i + d + 1 < l.length := by omega
    have hstep := hadj (i + d + 1) (by omega)
    exact (ih hm (by omega)).trans hstep

private theorem bs_adj_lle {M : Type*} [Monoid M] (s : FwdState M) (m : M) :
    let bs := s.1.map (· * m) ++ [1]
    ∀ i : ℕ, (hi : i + 1 < bs.length) → Lle bs[i] bs[i + 1] := by
  intro bs i hi
  have hmap_len : (s.1.map (· * m)).length = s.1.length := List.length_map _
  have hlen : bs.length = s.1.length + 1 := by simp [bs]
  have hpw := List.pairwise_iff_getElem.1 s.2.2
  by_cases hlt : i + 1 < s.1.length
  · have hi_m : i < (s.1.map (· * m)).length := by omega
    have hi1_m : i + 1 < (s.1.map (· * m)).length := by omega
    have h1 : bs[i] = s.1[i] * m := by
      rw [List.getElem_append_left hi_m, List.getElem_map]
    have h2 : bs[i + 1] = s.1[i + 1] * m := by
      rw [List.getElem_append_left hi1_m, List.getElem_map]
    rw [h1, h2]
    exact (hpw i (i + 1) (by omega) hlt (by omega)).1.mul_right m
  · have hi_eq : i + 1 = s.1.length := by omega
    have h2 : bs[i + 1] = 1 := by
      rw [List.getElem_append_right (by omega)]
      simp [hi_eq, hmap_len]
    rw [h2]
    exact Lle.one _

private noncomputable def findCollapse {M : Type*} [Monoid M] (bs : List M) : Option ℕ := by
  classical
  exact (List.range (bs.length - 1)).find? fun r =>
    if h : r + 1 < bs.length then decide (Lle bs[r + 1] bs[r]) else false

private theorem findCollapse_some {M : Type*} [Monoid M] {bs : List M} {r : ℕ}
    (hr : findCollapse bs = some r) :
    ∃ hlt : r + 1 < bs.length, Lle bs[r + 1] bs[r] ∧
      ∀ a : ℕ, a < r → ∀ ha : a + 1 < bs.length, ¬ Lle bs[a + 1] bs[a] := by
  classical
  unfold findCollapse at hr
  have hmem := List.mem_of_find?_eq_some hr
  have hsat := List.find?_some hr
  rw [List.mem_range] at hmem
  have hlt : r + 1 < bs.length := by omega
  simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at hsat
  refine ⟨hlt, hsat, fun a har ha => ?_⟩
  have hlt_len : a < bs.length - 1 := by omega
  have hfalse := List.find?_eq_some_iff_append.1 hr
  rcases hfalse with ⟨_, xs, ys, hrng, hxs⟩
  have ha_mem : a ∈ xs := by
    have h_in : a ∈ List.range (bs.length - 1) := List.mem_range.2 hlt_len
    rw [hrng] at h_in
    rcases List.mem_append.1 h_in with h1 | h2
    · exact h1
    · exfalso
      have hsub : ∀ z ∈ r :: ys, r ≤ z := by
        intro z hz
        have hsorted : (List.range (bs.length - 1)).Pairwise (· < ·) := List.pairwise_lt_range
        rw [hrng] at hsorted
        have hpw_r := (List.pairwise_append.1 hsorted).2.1
        rcases List.mem_cons.1 hz with rfl | hzy
        · exact le_refl _
        · exact le_of_lt ((List.pairwise_cons.1 hpw_r).1 z hzy)
      have := hsub a h2
      omega
  have hnot := hxs a ha_mem
  simp only [ha, ↓reduceDIte, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
  exact hnot

private theorem findCollapse_none {M : Type*} [Monoid M] {bs : List M}
    (hn : findCollapse bs = none) :
    ∀ a : ℕ, (ha : a + 1 < bs.length) → ¬ Lle bs[a + 1] bs[a] := by
  classical
  unfold findCollapse at hn
  intro a ha
  have hmem : a ∈ List.range (bs.length - 1) := List.mem_range.2 (by omega)
  have hfalse := List.find?_eq_none.1 hn a hmem
  simp only [ha, ↓reduceDIte, decide_eq_true_eq] at hfalse
  exact hfalse

/-- Auxiliary equation-friendly step of Colcombet's forward automaton parameterized by the
collapse index `opt = findCollapse (s.1.map (· * m) ++ [1])`. -/
private noncomputable def colcombetFwdStepAux {M : Type*} [Monoid M] [Fintype M]
    (s : FwdState M) (m : M) :
    (opt : Option ℕ) → findCollapse (s.1.map (· * m) ++ [1]) = opt → FwdState M × FwdCol M
  | some r, hc => by
    classical
    let bs : List M := s.1.map (· * m) ++ [1]
    have hadj := bs_adj_lle s m
    have hlt : r + 1 < bs.length := (findCollapse_some hc).1
    have hmin : ∀ a : ℕ, a < r → ∀ ha : a + 1 < bs.length, ¬ Lle bs[a + 1] bs[a] :=
      (findCollapse_some hc).2.2
    have htake_pw : (bs.take (r + 1)).Pairwise Llt := by
      refine pairwise_of_adj fun a ha => ?_
      have har : a < r := by rw [List.length_take] at ha; omega
      have ha_bs : a + 1 < bs.length := by omega
      rw [List.getElem_take, List.getElem_take]
      exact ⟨hadj a ha_bs, hmin a har ha_bs⟩
    have htake_ne : bs.take (r + 1) ≠ [] := by
      intro h
      have hlen0 : (bs.take (r + 1)).length = 0 := by rw [h]; rfl
      rw [List.length_take] at hlen0; omega
    have hr_lt_card : r < Fintype.card M := by
      have hcard := (pairwise_llt_nodup htake_pw).length_le_card
      rw [List.length_take, Nat.min_eq_left (by omega)] at hcard
      omega
    exact
      if h1 : Lle (1 : M) (bs[r]'(by omega)) then
        (⟨bs.take (r + 1), htake_ne, htake_pw⟩, ⟨⟨r, hr_lt_card⟩, bs[r]'(by omega)⟩)
      else
        have happ_pw : (bs.take (r + 1) ++ [1]).Pairwise Llt := by
          refine List.pairwise_append.2 ⟨htake_pw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton] at hy; subst hy
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
          rw [List.length_take, Nat.min_eq_left (by omega)] at ha
          rw [List.getElem_take]
          have hle_r : Lle (bs[a]'(by omega)) (bs[r]'(by omega)) := by
            by_cases har : a = r
            · subst har; exact Lle.refl _
            · have hpw := List.pairwise_iff_getElem.1 htake_pw
              have ha' : a < (bs.take (r + 1)).length := by
                rw [List.length_take, Nat.min_eq_left (by omega)]; exact ha
              have hr' : r < (bs.take (r + 1)).length := by
                rw [List.length_take, Nat.min_eq_left (by omega)]; omega
              have hlt_ar := hpw a r ha' hr' (by omega)
              simpa [List.getElem_take] using hlt_ar.1
          exact ⟨Lle.one _, fun h1a => h1 (h1a.trans hle_r)⟩
        (⟨bs.take (r + 1) ++ [1], by simp, happ_pw⟩, ⟨⟨r, hr_lt_card⟩, bs[r]'(by omega)⟩)
  | none, hc => by
    let bs : List M := s.1.map (· * m) ++ [1]
    have hlen_bs : bs.length = s.1.length + 1 := by simp [bs]
    have hadj := bs_adj_lle s m
    have hmin := findCollapse_none hc
    have hbs_pw : bs.Pairwise Llt :=
      pairwise_of_adj fun a ha => ⟨hadj a ha, hmin a ha⟩
    have hcard : bs.length ≤ Fintype.card M := (pairwise_llt_nodup hbs_pw).length_le_card
    have hk_lt : s.1.length < Fintype.card M := by omega
    exact (⟨bs, by simp [bs], hbs_pw⟩, ⟨⟨s.1.length, hk_lt⟩, 1⟩)

/-- Single step of Colcombet's forward automaton, returning `(nextState, emittedColor)`. -/
noncomputable def colcombetFwdStep {M : Type*} [Monoid M] [Fintype M]
    (s : FwdState M) (m : M) : FwdState M × FwdCol M :=
  colcombetFwdStepAux s m (findCollapse (s.1.map (· * m) ++ [1])) rfl

/-- Deterministic forward `SimpleDFA` computing Colcombet's forward state along a word. -/
noncomputable def colcombetFwdDFA {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M) :
    SimpleDFA (FwdState M) Γ where
  start := fwdStart M
  step := fun s c => (colcombetFwdStep s (h c)).1

/-- Color emitted by Colcombet's forward automaton at position `i : Fin w.length`
(corresponding to cut `i + 1` immediately after `w[i]`). -/
noncomputable def colcombetFwdColor {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M)
    (w : List Γ) (i : Fin w.length) : FwdCol M :=
  (colcombetFwdStep ((colcombetFwdDFA h).run (w.take i.1)) (h w[i])).2

/-- Characterizes `colcombetFwdColor` via the forward automaton state on `w.take i`. -/
theorem colcombetFwdColor_eq_step {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M)
    (w : List Γ) (i : Fin w.length) :
    colcombetFwdColor h w i =
      (colcombetFwdStep ((colcombetFwdDFA h).run (w.take i.1)) (h w[i])).2 := by rfl

/-- Checkpoint step paired with `colcombetFwdStep` for the proof of `colcombetFwd_ramseyan`. -/
private noncomputable def colcombetPtsStep {M : Type*} [Monoid M]
    (s : FwdState M) (ps : List ℕ) (m : M) (t : ℕ) : List ℕ := by
  classical
  let bs : List M := s.1.map (· * m) ++ [1]
  let qs : List ℕ := ps ++ [t]
  exact match findCollapse bs with
  | some r =>
    if hr : r < bs.length then
      if Lle (1 : M) (bs[r]'hr) then qs.take (r + 1)
      else qs.take (r + 1) ++ [t]
    else qs
  | none => qs

/-- Checkpoint list at time `t ≤ w.length`. -/
private noncomputable def colcombetPts {Γ M : Type*} [Monoid M] [Fintype M]
    (h : Γ → M) (w : List Γ) : ℕ → List ℕ
  | 0 => [0]
  | t + 1 =>
    if ht : t < w.length then
      colcombetPtsStep ((colcombetFwdDFA h).run (w.take t))
        (colcombetPts h w t) (h w[t]) (t + 1)
    else colcombetPts h w t

private theorem fwdStep_cases {M : Type*} [Monoid M] [Fintype M]
    (s : FwdState M) (ps : List ℕ) (m : M) (t : ℕ) :
    let bs : List M := s.1.map (· * m) ++ [1]
    let qs : List ℕ := ps ++ [t]
    let res := colcombetFwdStep s m
    let ps' := colcombetPtsStep s ps m t
    (∃ (r : ℕ) (hlt : r + 1 < bs.length),
      Lle bs[r + 1] bs[r] ∧
      res.2.rank.1 = r ∧ res.2.val = bs[r] ∧
      ((Lle (1 : M) bs[r] ∧ res.1.1 = bs.take (r + 1) ∧ ps' = qs.take (r + 1)) ∨
       (¬ Lle (1 : M) bs[r] ∧ res.1.1 = bs.take (r + 1) ++ [1] ∧
         ps' = qs.take (r + 1) ++ [t]))) ∨
    (res.2.rank.1 = s.1.length ∧ res.2.val = 1 ∧ res.1.1 = bs ∧ ps' = qs) := by
  classical
  intro bs qs res ps'
  have haux : ∀ (opt : Option ℕ) (hc : findCollapse (s.1.map (· * m) ++ [1]) = opt),
      colcombetFwdStep s m = colcombetFwdStepAux s m opt hc := by
    intro opt hc
    unfold colcombetFwdStep
    cases hc; rfl
  rcases Option.eq_none_or_eq_some (findCollapse (s.1.map (· * m) ++ [1])) with hc | ⟨r, hc⟩
  · right
    have hstep := haux none hc
    have hpts : colcombetPtsStep s ps m t = ps ++ [t] := by
      unfold colcombetPtsStep; simp [hc]
    dsimp only [res, ps']
    rw [hstep, hpts]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨hlt, hcoll, _⟩ := findCollapse_some hc
    have hr_lt : r < (s.1.map (· * m) ++ [1]).length := by omega
    left
    refine ⟨r, hlt, hcoll, ?_⟩
    have hstep := haux (some r) hc
    have hpts_eq : colcombetPtsStep s ps m t =
        if Lle (1 : M) ((s.1.map (· * m) ++ [1])[r]'hr_lt) then (ps ++ [t]).take (r + 1)
        else (ps ++ [t]).take (r + 1) ++ [t] := by
      unfold colcombetPtsStep
      simp only [hc, hr_lt, ↓reduceDIte]
    by_cases h1 : Lle (1 : M) ((s.1.map (· * m) ++ [1])[r]'hr_lt)
    · have hpts1 : colcombetPtsStep s ps m t = (ps ++ [t]).take (r + 1) := by
        rw [hpts_eq]; simp [h1]
      dsimp only [res, ps']
      rw [hstep, hpts1]
      dsimp only [colcombetFwdStepAux]
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      exact ⟨rfl, rfl, Or.inl ⟨h1, rfl, rfl⟩⟩
    · have hpts1 : colcombetPtsStep s ps m t = (ps ++ [t]).take (r + 1) ++ [t] := by
        rw [hpts_eq]; simp [h1]
      dsimp only [res, ps']
      rw [hstep, hpts1]
      dsimp only [colcombetFwdStepAux]
      rw [dite_eq_right_of_eq_false (eq_false h1)]
      exact ⟨rfl, rfl, Or.inr ⟨h1, rfl, rfl⟩⟩

private theorem colcombetPts_inv {Γ M : Type*} [Monoid M] [Fintype M]
    (h : Γ → M) (w : List Γ) (t : ℕ) (ht : t ≤ w.length) :
    let s := (colcombetFwdDFA h).run (w.take t)
    let ps := colcombetPts h w t
    ps.length = s.1.length ∧
    (∀ a (ha : a < ps.length), ps[a] ≤ t) ∧
    (∀ a (ha1 : a < s.1.length) (ha2 : a < ps.length), s.1[a] = evalSlice h w ps[a] t) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun a ha => ?_, fun a ha1 ha2 => ?_⟩
    · have ha0 : a = 0 := by simp [colcombetPts] at ha; omega
      subst ha0; simp [colcombetPts]
    · have ha0 : a = 0 := by simp [colcombetFwdDFA, fwdStart] at ha1; omega
      subst ha0; simp [colcombetFwdDFA, fwdStart, colcombetPts, evalSlice_refl]
  | succ t ih =>
    obtain ⟨hlen, hple, heval⟩ := ih (by omega)
    have hlt : t < w.length := by omega
    have hrun : (colcombetFwdDFA h).run (w.take (t + 1)) =
        (colcombetFwdStep ((colcombetFwdDFA h).run (w.take t)) (h w[t])).1 := by
      rw [list_take_succ_eq w hlt, SimpleDFA.run_append_singleton]; rfl
    have hpts : colcombetPts h w (t + 1) =
        colcombetPtsStep ((colcombetFwdDFA h).run (w.take t))
          (colcombetPts h w t) (h w[t]) (t + 1) := by
      simp [colcombetPts, hlt]
    dsimp only
    rw [hrun, hpts]
    set s := (colcombetFwdDFA h).run (w.take t)
    set ps := colcombetPts h w t
    have hlen_bs : (s.1.map (· * h w[t]) ++ [1]).length = s.1.length + 1 := by simp
    have hlen_qs : (ps ++ [t + 1]).length = s.1.length + 1 := by simp [hlen]
    have hqs_le : ∀ a (ha : a < (ps ++ [t + 1]).length), (ps ++ [t + 1])[a] ≤ t + 1 := by
      intro a ha
      by_cases hat : a < ps.length
      · rw [List.getElem_append_left hat]; exact Nat.le_succ_of_le (hple a hat)
      · have hae : a = ps.length := by simp at ha; omega
        subst hae; simp
    have hbs_eval : ∀ a (ha : a < s.1.length + 1),
        (s.1.map (· * h w[t]) ++ [1])[a]'(by rw [hlen_bs]; exact ha) =
          evalSlice h w ((ps ++ [t + 1])[a]'(by rw [hlen_qs]; exact ha)) (t + 1) := by
      intro a ha
      by_cases hat : a < s.1.length
      · have hap : a < ps.length := by omega
        have hb : (s.1.map (· * h w[t]) ++ [1])[a]'(by rw [hlen_bs]; exact ha) =
            s.1[a] * h w[t] := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_map]
        have hq : (ps ++ [t + 1])[a]'(by rw [hlen_qs]; exact ha) = ps[a] :=
          List.getElem_append_left hap
        rw [hb, hq, heval a hat hap, evalSlice_succ_right h w (hple a hap) hlt]
      · have hae : a = s.1.length := by omega
        subst hae
        have hb : (s.1.map (· * h w[t]) ++ [1])[s.1.length]'(by rw [hlen_bs]; exact ha) = 1 := by
          rw [List.getElem_append_right (by simp)]; simp
        have hq : (ps ++ [t + 1])[s.1.length]'(by rw [hlen_qs]; exact ha) = t + 1 := by
          rw [List.getElem_append_right (by omega)]; simp [hlen]
        rw [hb, hq, evalSlice_refl]
    rcases fwdStep_cases s ps (h w[t]) (t + 1) with
      ⟨r, hrt, _, _, _, ⟨_, hst_eq, hps_eq⟩ | ⟨_, hst_eq, hps_eq⟩⟩ |
      ⟨_, _, hst_eq, hps_eq⟩
    · rw [hst_eq, hps_eq]
      have hl1 : ((s.1.map (· * h w[t]) ++ [1]).take (r + 1)).length = r + 1 :=
        List.length_take_of_le (by omega)
      have hl2 : ((ps ++ [t + 1]).take (r + 1)).length = r + 1 :=
        List.length_take_of_le (by omega)
      refine ⟨by rw [hl1, hl2], fun a ha => ?_, fun a ha1 ha2 => ?_⟩
      · rw [List.getElem_take]; exact hqs_le a (by omega)
      · rw [List.getElem_take, List.getElem_take]
        exact hbs_eval a (by omega)
    · rw [hst_eq, hps_eq]
      have hl1 : ((s.1.map (· * h w[t]) ++ [1]).take (r + 1)).length = r + 1 :=
        List.length_take_of_le (by omega)
      have hl2 : ((ps ++ [t + 1]).take (r + 1)).length = r + 1 :=
        List.length_take_of_le (by omega)
      refine ⟨by simp [hl1, hl2], fun a ha => ?_, fun a ha1 ha2 => ?_⟩
      · by_cases har : a < r + 1
        · rw [List.getElem_append_left (by omega), List.getElem_take]
          exact hqs_le a (by omega)
        · have hae : a = r + 1 := by simp [hl2] at ha; omega
          subst hae; simp [hl2]
      · by_cases har : a < r + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
          exact hbs_eval a (by omega)
        · have hae : a = r + 1 := by simp [hl1] at ha1; omega
          subst hae; simp [hl1, hl2, evalSlice_refl]
    · rw [hst_eq, hps_eq]
      exact ⟨by omega, hqs_le, fun a ha1 _ => hbs_eval a (by omega)⟩

private theorem colcombetFwd_step_at_rank {Γ M : Type*} [Monoid M] [Fintype M]
    (h : Γ → M) (w : List Γ) (i : Fin w.length) :
    let s' := (colcombetFwdDFA h).run (w.take (i.1 + 1))
    let col := colcombetFwdColor h w i
    ∃ hlt : col.rank.1 < s'.1.length, s'.1[col.rank.1] = col.val := by
  have hrun : (colcombetFwdDFA h).run (w.take (i.1 + 1)) =
      (colcombetFwdStep ((colcombetFwdDFA h).run (w.take i.1)) (h w[i])).1 := by
    rw [list_take_succ_eq w i.2, SimpleDFA.run_append_singleton]; rfl
  dsimp only [colcombetFwdColor]
  rw [hrun]
  set s := (colcombetFwdDFA h).run (w.take i.1)
  have hlen_bs : (s.1.map (· * h w[i]) ++ [1]).length = s.1.length + 1 := by simp
  rcases fwdStep_cases s (colcombetPts h w i.1) (h w[i]) (i.1 + 1) with
    ⟨r, hrt, _, hrk, hval, ⟨_, hst_eq, _⟩ | ⟨_, hst_eq, _⟩⟩ | ⟨hrk, hval, hst_eq, _⟩
  · refine ⟨by rw [hrk, hst_eq, List.length_take]; omega, ?_⟩
    simp only [hrk, hval, hst_eq, List.getElem_take]
  · refine ⟨by rw [hrk, hst_eq]; simp; omega, ?_⟩
    have hlt_take : r < ((s.1.map (· * h w[i]) ++ [1]).take (r + 1)).length := by
      rw [List.length_take]; omega
    simp only [hrk, hval, hst_eq, List.getElem_append_left hlt_take, List.getElem_take]
  · refine ⟨by rw [hrk, hst_eq]; simp, ?_⟩
    simp only [hrk, hval, hst_eq]
    rw [List.getElem_append_right (by simp)]
    simp

private theorem colcombetPts_preserve_rank {Γ M : Type*} [Monoid M] [Fintype M]
    (h : Γ → M) (w : List Γ) {r t : ℕ} (ht : t < w.length)
    (hlen_prev : r < (colcombetPts h w t).length)
    (hrk : r ≤ (colcombetFwdColor h w ⟨t, ht⟩).rank.1) :
    ∃ hlen_next : r < (colcombetPts h w (t + 1)).length,
      (colcombetPts h w (t + 1))[r] = (colcombetPts h w t)[r] := by
  have hpts : colcombetPts h w (t + 1) =
      colcombetPtsStep ((colcombetFwdDFA h).run (w.take t))
        (colcombetPts h w t) (h w[t]) (t + 1) := by
    simp [colcombetPts, ht]
  rw [hpts]
  set s := (colcombetFwdDFA h).run (w.take t)
  set ps := colcombetPts h w t
  rcases fwdStep_cases s ps (h w[t]) (t + 1) with
    ⟨r', hrt, _, hrk', _, ⟨_, _, hps_eq⟩ | ⟨_, _, hps_eq⟩⟩ | ⟨_, _, _, hps_eq⟩
  · have hrr' : r ≤ r' := by
      change r ≤ (colcombetFwdStep s (h w[t])).2.rank.1 at hrk; omega
    rw [hps_eq]
    refine ⟨by rw [List.length_take]; simp; omega, ?_⟩
    rw [List.getElem_take, List.getElem_append_left hlen_prev]
  · have hrr' : r ≤ r' := by
      change r ≤ (colcombetFwdStep s (h w[t])).2.rank.1 at hrk; omega
    have hlt_take : r < ((ps ++ [t + 1]).take (r' + 1)).length := by
      rw [List.length_take]; simp; omega
    rw [hps_eq]
    refine ⟨by simp; omega, ?_⟩
    rw [List.getElem_append_left hlt_take, List.getElem_take, List.getElem_append_left hlen_prev]
  · rw [hps_eq]
    refine ⟨by simp; omega, List.getElem_append_left hlen_prev⟩

/-- **Colcombet's forward Ramseyan property**: whenever `i < j < k` share the same forward color
and all intermediate positions have color `≤ col i`, the adjacent factors satisfy `u * v = u`. -/
theorem colcombetFwd_ramseyan {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M) (w : List Γ)
    {i j k : Fin w.length} (hij : i < j) (hjk : j < k)
    (hcol_ij : colcombetFwdColor h w i = colcombetFwdColor h w j)
    (hcol_jk : colcombetFwdColor h w j = colcombetFwdColor h w k)
    (hmax : ∀ t : Fin w.length, i < t → t < k →
      colcombetFwdColor h w t ≤ colcombetFwdColor h w i) :
    evalSlice h w (i.1 + 1) (j.1 + 1) * evalSlice h w (j.1 + 1) (k.1 + 1) =
      evalSlice h w (i.1 + 1) (j.1 + 1) := by
  set col := colcombetFwdColor h w i
  set r := col.rank.1
  set y := col.val
  set u := evalSlice h w (i.1 + 1) (j.1 + 1)
  set v := evalSlice h w (j.1 + 1) (k.1 + 1)
  have hr_ge : ∀ t : ℕ, i.1 < t → (ht : t ≤ k.1) →
      r ≤ (colcombetFwdColor h w ⟨t, by omega⟩).rank.1 := by
    intro t hit htk
    by_cases hteq : t = k.1
    · have hk_eq : (⟨t, by omega⟩ : Fin w.length) = k := Fin.ext hteq
      rw [hk_eq, ← hcol_jk, ← hcol_ij]
    · exact FwdCol.rank_le_of_le (hmax ⟨t, by omega⟩ hit (Fin.mk_lt_mk.2 (by omega)))
  obtain ⟨hr_i_s, hval_i⟩ := colcombetFwd_step_at_rank h w i
  have hlen_i := (colcombetPts_inv h w (i.1 + 1) (by omega)).1
  have hr_i_s' : r < ((colcombetFwdDFA h).run (w.take (i.1 + 1))).1.length := hr_i_s
  have hr_i_p : r < (colcombetPts h w (i.1 + 1)).length := by omega
  set p₀ := (colcombetPts h w (i.1 + 1))[r]
  have hp₀_le : p₀ ≤ i.1 + 1 := (colcombetPts_inv h w (i.1 + 1) (by omega)).2.1 r hr_i_p
  have hpres : ∀ t : ℕ, i.1 + 1 ≤ t → t ≤ k.1 + 1 →
      ∃ hlen : r < (colcombetPts h w t).length, (colcombetPts h w t)[r] = p₀ := by
    intro t hlo hhi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
    induction d with
    | zero => exact ⟨hr_i_p, rfl⟩
    | succ d ih =>
      obtain ⟨hlen_d, heq_d⟩ := ih (by omega) (by omega)
      have ht_lt : i.1 + 1 + d < w.length := by omega
      obtain ⟨hlen_s, heq_s⟩ := colcombetPts_preserve_rank h w ht_lt hlen_d
        (hr_ge (i.1 + 1 + d) (by omega) (by omega))
      exact ⟨hlen_s, heq_s.trans heq_d⟩
  have hy_i : y = evalSlice h w p₀ (i.1 + 1) := by
    have hev := (colcombetPts_inv h w (i.1 + 1) (by omega)).2.2 r hr_i_s' hr_i_p
    change ((colcombetFwdDFA h).run (w.take (i.1 + 1))).1[r] = y at hval_i
    rw [hval_i] at hev
    exact hev
  have hy_j : y = evalSlice h w p₀ (j.1 + 1) := by
    obtain ⟨hr_j_s, hval_j⟩ := colcombetFwd_step_at_rank h w j
    obtain ⟨hr_j_p, hpj⟩ := hpres (j.1 + 1) (by omega) (by omega)
    have hcolj : colcombetFwdColor h w j = col := hcol_ij.symm
    have hr_j_s' : r < ((colcombetFwdDFA h).run (w.take (j.1 + 1))).1.length := by
      simpa [hcolj] using hr_j_s
    have hval_j' : ((colcombetFwdDFA h).run (w.take (j.1 + 1))).1[r] = y := by
      simpa [hcolj] using hval_j
    have hev := (colcombetPts_inv h w (j.1 + 1) (by omega)).2.2 r hr_j_s' hr_j_p
    rw [hval_j', hpj] at hev
    exact hev
  have hy_k : y = evalSlice h w p₀ (k.1 + 1) := by
    obtain ⟨hr_k_s, hval_k⟩ := colcombetFwd_step_at_rank h w k
    obtain ⟨hr_k_p, hpk⟩ := hpres (k.1 + 1) (by omega) (by omega)
    have hcolk : colcombetFwdColor h w k = col := (hcol_ij.trans hcol_jk).symm
    have hr_k_s' : r < ((colcombetFwdDFA h).run (w.take (k.1 + 1))).1.length := by
      simpa [hcolk] using hr_k_s
    have hval_k' : ((colcombetFwdDFA h).run (w.take (k.1 + 1))).1[r] = y := by
      simpa [hcolk] using hval_k
    have hev := (colcombetPts_inv h w (k.1 + 1) (by omega)).2.2 r hr_k_s' hr_k_p
    rw [hval_k', hpk] at hev
    exact hev
  have hyv : y * v = y := by
    calc y * v = evalSlice h w p₀ (j.1 + 1) * evalSlice h w (j.1 + 1) (k.1 + 1) := by rw [← hy_j]
      _ = evalSlice h w p₀ (k.1 + 1) := evalSlice_append h w (by omega) (by omega)
      _ = y := hy_k.symm
  by_cases h1 : Lle (1 : M) y
  · rcases h1 with ⟨z, hz⟩
    have hv1 : v = 1 := by
      calc v = (z * y) * v := by rw [hz, one_mul]
        _ = z * (y * v) := by rw [mul_assoc]
        _ = z * y := by rw [hyv]
        _ = 1 := hz
    rw [hv1, mul_one]
  · -- Case `¬ Lle 1 y`: track `ps[r + 1]` on `[i.1 + 1, j.1]`.
    have hnext_inv : ∀ t : ℕ, i.1 + 1 ≤ t → t ≤ j.1 →
        ∃ hlen : r + 1 < (colcombetPts h w t).length,
          i.1 + 1 ≤ (colcombetPts h w t)[r + 1] ∧ (colcombetPts h w t)[r + 1] ≤ t := by
      intro t hlo hhi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
      induction d with
      | zero =>
        simp only [Nat.add_zero]
        have hpts_i : colcombetPts h w (i.1 + 1) =
            colcombetPtsStep ((colcombetFwdDFA h).run (w.take i.1))
              (colcombetPts h w i.1) (h w[i]) (i.1 + 1) := by
          simp [colcombetPts, i.2]
        have hlen_prev := (colcombetPts_inv h w i.1 (Nat.le_of_lt i.2)).1
        set s0 := (colcombetFwdDFA h).run (w.take i.1)
        set ps0 := colcombetPts h w i.1
        rw [hpts_i]
        rcases fwdStep_cases s0 ps0 (h w[i]) (i.1 + 1) with
          ⟨r', hrt, _, hrk', hval', ⟨h1', _, _⟩ | ⟨_, _, hps_eq⟩⟩ | ⟨_, hval', _, _⟩
        · exfalso
          have hyeq : y = (s0.1.map (· * h w[i]) ++ [1])[r'] := hval'
          exact h1 (hyeq ▸ h1')
        · have hr_eq : r' = r := hrk'.symm
          subst hr_eq
          have hl : ((ps0 ++ [i.1 + 1]).take (r + 1)).length = r + 1 :=
            List.length_take_of_le (by simp at hrt ⊢; omega)
          rw [hps_eq]
          refine ⟨by simp [hl], ?_, ?_⟩
          · simp [hl]
          · simp [hl]
        · exfalso
          have hyeq : y = (1 : M) := hval'
          exact h1 (hyeq ▸ Lle.refl (1 : M))
      | succ d ih =>
        obtain ⟨hlen_d, hlo_d, hhi_d⟩ := ih (by omega) (by omega)
        set t := i.1 + 1 + d
        have ht_lt : t < w.length := by omega
        have hlen_inv := (colcombetPts_inv h w t (Nat.le_of_lt ht_lt)).1
        have hpts_t : colcombetPts h w (t + 1) =
            colcombetPtsStep ((colcombetFwdDFA h).run (w.take t))
              (colcombetPts h w t) (h w[t]) (t + 1) := by
          simp [colcombetPts, ht_lt]
        have hrk_t : r ≤ (colcombetFwdColor h w ⟨t, ht_lt⟩).rank.1 :=
          hr_ge t (by omega) (by omega)
        set st := (colcombetFwdDFA h).run (w.take t)
        set pst := colcombetPts h w t
        rw [show i.1 + 1 + (d + 1) = t + 1 by omega, hpts_t]
        rcases fwdStep_cases st pst (h w[t]) (t + 1) with
          ⟨r', hrt, _, hrk', _, ⟨h1', _, hps_eq⟩ | ⟨_, _, hps_eq⟩⟩ | ⟨_, _, _, hps_eq⟩
        · have hrr' : r ≤ r' := by
            change r ≤ (colcombetFwdStep st (h w[t])).2.rank.1 at hrk_t; omega
          by_cases hreq : r = r'
          · exfalso
            subst hreq
            obtain ⟨hr_p_t, hp_r_t⟩ := hpres t (by omega) (by omega)
            have hr_lt_st : r < st.1.length := by omega
            have hst_r : st.1[r] = evalSlice h w p₀ t := by
              have hev := (colcombetPts_inv h w t (Nat.le_of_lt ht_lt)).2.2 r hr_lt_st hr_p_t
              change st.1[r] = evalSlice h w ((colcombetPts h w t)[r]'hr_p_t) t at hev
              rw [hev, hp_r_t]
            have hbs_r : (st.1.map (· * h w[t]) ++ [1])[r]'(by omega) =
                y * evalSlice h w (i.1 + 1) (t + 1) := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_map, hst_r,
                ← evalSlice_succ_right h w (by omega) ht_lt, hy_i,
                evalSlice_append h w hp₀_le (by omega)]
            rw [hbs_r] at h1'
            exact not_lle_one_mul h1 h1'
          · rw [hps_eq]
            have hlt_take : r + 1 < ((pst ++ [t + 1]).take (r' + 1)).length := by
              rw [List.length_take]; simp; omega
            refine ⟨hlt_take, ?_, ?_⟩
            · rw [List.getElem_take, List.getElem_append_left hlen_d]; exact hlo_d
            · rw [List.getElem_take, List.getElem_append_left hlen_d]; omega
        · have hrr' : r ≤ r' := by
            change r ≤ (colcombetFwdStep st (h w[t])).2.rank.1 at hrk_t; omega
          rw [hps_eq]
          by_cases hreq : r = r'
          · subst hreq
            have hl : ((pst ++ [t + 1]).take (r + 1)).length = r + 1 :=
              List.length_take_of_le (by simp at hrt ⊢; omega)
            refine ⟨by simp [hl], ?_, ?_⟩
            · simp [hl]; omega
            · simp [hl]
          · have hlt_take : r + 1 < ((pst ++ [t + 1]).take (r' + 1)).length := by
              rw [List.length_take]; simp; omega
            refine ⟨by simp; omega, ?_, ?_⟩
            · rw [List.getElem_append_left hlt_take, List.getElem_take,
                List.getElem_append_left hlen_d]
              exact hlo_d
            · rw [List.getElem_append_left hlt_take, List.getElem_take,
                List.getElem_append_left hlen_d]
              omega
        · rw [hps_eq]
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [List.getElem_append_left hlen_d]; exact hlo_d
          · rw [List.getElem_append_left hlen_d]; omega
    -- Examine step `j` (from `j.1` to `j.1 + 1`), where `ps[r + 1] ∈ [i.1 + 1, j.1]`.
    obtain ⟨hlen_jprev, hlo_j, hhi_j⟩ := hnext_inv j.1 (by omega) (le_refl _)
    have hlen_inv_j := (colcombetPts_inv h w j.1 (Nat.le_of_lt j.2)).1
    set sj := (colcombetFwdDFA h).run (w.take j.1)
    set psj := colcombetPts h w j.1
    set p₁ := psj[r + 1]
    have hcoll_j : Lle ((sj.1.map (· * h w[j]) ++ [1])[r + 1]'(by simp; omega))
        ((sj.1.map (· * h w[j]) ++ [1])[r]'(by simp; omega)) ∧
        (sj.1.map (· * h w[j]) ++ [1])[r]'(by simp; omega) = y := by
      have hcolj : (colcombetFwdStep sj (h w[j])).2 = col := hcol_ij.symm
      rcases fwdStep_cases sj psj (h w[j]) (j.1 + 1) with
        ⟨r', hrt, hcoll, hrk', hval', _⟩ | ⟨hrk', _, _, _⟩
      · have hr_eq : r' = r := by rw [hcolj] at hrk'; exact hrk'.symm
        subst hr_eq
        rw [hcolj] at hval'
        exact ⟨hcoll, hval'.symm⟩
      · exfalso
        rw [hcolj] at hrk'
        have : r = sj.1.length := hrk'
        omega
    have hbsj_r1 : (sj.1.map (· * h w[j]) ++ [1])[r + 1]'(by simp; omega) =
        evalSlice h w p₁ (j.1 + 1) := by
      have hlt_s : r + 1 < sj.1.length := by omega
      have hev := (colcombetPts_inv h w j.1 (Nat.le_of_lt j.2)).2.2 (r + 1) hlt_s hlen_jprev
      change sj.1[r + 1] = evalSlice h w p₁ j.1 at hev
      rw [List.getElem_append_left (by simp; omega), List.getElem_map, hev]
      simpa using (evalSlice_succ_right h w hhi_j j.2).symm
    have hu_lle_y : Lle u y := by
      have hcoll : Lle (evalSlice h w p₁ (j.1 + 1)) y := by
        rw [← hbsj_r1, ← hcoll_j.2]; exact hcoll_j.1
      have hu_eq : u = evalSlice h w (i.1 + 1) p₁ * evalSlice h w p₁ (j.1 + 1) :=
        (evalSlice_append h w hlo_j (by omega)).symm
      rw [hu_eq]
      exact (Lle.mul_left _ _).trans hcoll
    rcases hu_lle_y with ⟨z, hz⟩
    calc u * v = (z * y) * v := by rw [hz]
      _ = z * (y * v) := by rw [mul_assoc]
      _ = z * y := by rw [hyv]
      _ = u := hz

/-! ## Opposite monoid wrapper and full two-sided idempotent Ramseyan split -/

/-- Opposite-multiplication wrapper for a monoid `M`, avoiding orphan instances on `MulOpposite`. -/
structure RevMonoid (M : Type*) where
  /-- Underlying element of `M`. -/
  val : M
  deriving DecidableEq

instance instMonoidRevMonoid {M : Type*} [Monoid M] : Monoid (RevMonoid M) where
  one := ⟨1⟩
  mul a b := ⟨b.val * a.val⟩
  mul_assoc a b c := by
    change RevMonoid.mk (c.val * (b.val * a.val)) = RevMonoid.mk ((c.val * b.val) * a.val)
    rw [mul_assoc]
  one_mul a := by change RevMonoid.mk (a.val * 1) = a; cases a; simp
  mul_one a := by change RevMonoid.mk (1 * a.val) = a; cases a; simp

instance instFintypeRevMonoid {M : Type*} [Fintype M] : Fintype (RevMonoid M) :=
  Fintype.ofEquiv M
    { toFun := RevMonoid.mk
      invFun := RevMonoid.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

/-- State of the backward per-level Colcombet DFA running right-to-left over `Γ × FwdCol M`.
For each forward color `L`, tracks `(bwdState, pendingFactor, hasSeenLevelL)`. -/
abbrev BwdState (M : Type*) [Monoid M] [Fintype M] : Type _ :=
  FwdCol M → FwdState (RevMonoid M) × M × Bool

/-- Initial state of the backward DFA before scanning from the right end. -/
def bwdStart (M : Type*) [Monoid M] [Fintype M] : BwdState M :=
  fun _ => (fwdStart (RevMonoid M), 1, false)

/-- Backward color emitted at a position `(c, L)` given the backward state `s` from its right
suffix: `⊥` if this is the rightmost occurrence of `L` in its `(> L)`-block, otherwise `↑col`
from stepping level `L`'s backward automaton on `RevMonoid.mk (s L).2.1`. -/
noncomputable def colcombetBwdEmit {M : Type*} [Monoid M] [Fintype M]
    (s : BwdState M) (L : FwdCol M) : WithBot (FwdCol (RevMonoid M)) :=
  if (s L).2.2 then
    ↑(colcombetFwdStep (s L).1 (RevMonoid.mk (s L).2.1)).2
  else ⊥

/-- Backward DFA transition reading `(c, L)` from right to left. -/
noncomputable def colcombetBwdStep {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M)
    (s : BwdState M) (x : Γ × FwdCol M) : BwdState M :=
  fun L =>
    if L < x.2 then
      (fwdStart (RevMonoid M), 1, false)
    else if L = x.2 then
      if (s L).2.2 then
        ((colcombetFwdStep (s L).1 (RevMonoid.mk (s L).2.1)).1, h x.1, true)
      else
        (fwdStart (RevMonoid M), h x.1, true)
    else
      ((s L).1, if (s L).2.2 then h x.1 * (s L).2.1 else 1, (s L).2.2)

/-- Backward `SimpleDFA` running on the reversed forward-colored word. -/
noncomputable def colcombetBwdDFA {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M) :
    SimpleDFA (BwdState M) (Γ × FwdCol M) where
  start := bwdStart M
  step := colcombetBwdStep h

/-- Full two-sided Ramseyan color `Lex (FwdCol M × WithBot (FwdCol (RevMonoid M)))`. -/
abbrev FullCol (M : Type*) [Fintype M] :=
  Lex (FwdCol M × WithBot (FwdCol (RevMonoid M)))

/-- Forward-colored word `[(w[0], σ_F 0), ..., (w[n-1], σ_F (n-1))]`. -/
noncomputable def colcombetFwdWord {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M)
    (w : List Γ) : List (Γ × FwdCol M) :=
  List.ofFn fun i : Fin w.length => (w[i], colcombetFwdColor h w i)

theorem colcombetFwdWord_length {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M) (w : List Γ) :
    (colcombetFwdWord h w).length = w.length := by
  simp [colcombetFwdWord]

theorem colcombetFwdWord_getElem {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M) (w : List Γ)
    {i : ℕ} (hi : i < (colcombetFwdWord h w).length) :
    (colcombetFwdWord h w)[i] =
      (w[i]'(by rw [colcombetFwdWord_length] at hi; exact hi),
        colcombetFwdColor h w ⟨i, by rw [colcombetFwdWord_length] at hi; exact hi⟩) := by
  simp [colcombetFwdWord]

/-- Full two-sided Ramseyan color at position `i : Fin w.length`. -/
noncomputable def colcombetFull {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M)
    (w : List Γ) (i : Fin w.length) : FullCol M :=
  let w₁ := colcombetFwdWord h w
  let L := colcombetFwdColor h w i
  let sb := (colcombetBwdDFA h).run (w₁.drop (i.1 + 1)).reverse
  toLex (L, colcombetBwdEmit sb L)

/-- Characterizes `colcombetFull` via the forward color and backward DFA state on the suffix. -/
theorem colcombetFull_eq_toLex {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M)
    (w : List Γ) (i : Fin w.length) :
    colcombetFull h w i =
      toLex (colcombetFwdColor h w i,
        colcombetBwdEmit ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (i.1 + 1)).reverse)
          (colcombetFwdColor h w i)) := by rfl

private theorem bwdState_step_from_right {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M)
    (w : List Γ) {t : ℕ} (ht : t < w.length) :
    let w₁ := colcombetFwdWord h w
    (colcombetBwdDFA h).run (w₁.drop t).reverse =
      colcombetBwdStep h ((colcombetBwdDFA h).run (w₁.drop (t + 1)).reverse)
        (w[t], colcombetFwdColor h w ⟨t, ht⟩) := by
  intro w₁
  have ht1 : t < w₁.length := by rw [colcombetFwdWord_length]; exact ht
  have hdrop : w₁.drop t = w₁[t] :: w₁.drop (t + 1) := List.drop_eq_getElem_cons ht1
  rw [hdrop, List.reverse_cons, SimpleDFA.run_append_singleton, colcombetFwdWord_getElem]
  rfl

private theorem bwdState_scan_lt {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M) (w : List Γ)
    (L : FwdCol M) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (hlt : ∀ t : ℕ, a ≤ t → (ht : t < b) → colcombetFwdColor h w ⟨t, by omega⟩ < L) :
    let w₁ := colcombetFwdWord h w
    let sa := (colcombetBwdDFA h).run (w₁.drop a).reverse L
    let sb := (colcombetBwdDFA h).run (w₁.drop b).reverse L
    (sb.2.2 = false → sa.2.2 = false) ∧
    (sb.2.2 = true → sa.1 = sb.1 ∧ sa.2.2 = true ∧ sa.2.1 = evalSlice h w a b * sb.2.1) := by
  intro w₁
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d generalizing a with
  | zero =>
    refine ⟨fun hf => hf, fun hs => ⟨rfl, hs, ?_⟩⟩
    simp only [Nat.add_zero, evalSlice_refl, one_mul]
  | succ d ih =>
    have ha_lt : a < w.length := by omega
    have hstep := bwdState_step_from_right h w ha_lt
    have hlt_a : colcombetFwdColor h w ⟨a, ha_lt⟩ < L := hlt a (le_refl a) (by omega)
    have hnot_lt : ¬ L < colcombetFwdColor h w ⟨a, ha_lt⟩ := not_lt.2 (le_of_lt hlt_a)
    have hne : L ≠ colcombetFwdColor h w ⟨a, ha_lt⟩ := ne_of_gt hlt_a
    have hih := ih (a := a + 1) (by omega)
      (fun t ht1 ht2 => hlt t (by omega) (by omega))
    have heq_add : a + 1 + d = a + (d + 1) := by omega
    rw [heq_add] at hih
    dsimp only [w₁] at hih hstep ⊢
    rw [hstep]
    simp only [colcombetBwdStep, hnot_lt, hne, ↓reduceIte]
    constructor
    · intro hf
      exact hih.1 hf
    · intro ht
      obtain ⟨h1, h2, h3⟩ := hih.2 ht
      refine ⟨h1, h2, ?_⟩
      simp only [h2, ↓reduceIte, h3]
      rw [← mul_assoc, ← evalSlice_succ_left h w (by omega) hb]

private theorem bwdState_seen_false_of_gt {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M)
    (w : List Γ) (L : FwdCol M) {q : ℕ}
    (hgt : q = w.length ∨ ∃ hql : q < w.length, L < colcombetFwdColor h w ⟨q, hql⟩) :
    ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop q).reverse L).2.2 = false := by
  rcases hgt with rfl | ⟨hql, hlt⟩
  · have hd : (colcombetFwdWord h w).drop w.length = [] := by
      rw [List.drop_eq_nil_iff, colcombetFwdWord_length]
    rw [hd]; rfl
  · rw [bwdState_step_from_right h w hql]
    simp [colcombetBwdStep, hlt]

private theorem evalSlice_rev_telescope {Γ M : Type*} [Monoid M] (h : Γ → M) (w : List Γ)
    (idxs : List ℕ) (hdec : idxs.Pairwise (· > ·)) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < idxs.length),
      let facs : List (RevMonoid M) :=
        List.ofFn fun r : Fin (idxs.length - 1) =>
          RevMonoid.mk (evalSlice h w (idxs[r.1 + 1]'(by omega) + 1) (idxs[r.1]'(by omega) + 1))
      evalSlice (id : RevMonoid M → RevMonoid M) facs a b =
        RevMonoid.mk (evalSlice h w (idxs[b] + 1) (idxs[a] + 1)) := by
  intro a b hab hb facs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp only [Nat.add_zero, evalSlice_refl]
    rfl
  | succ d ih =>
    have hlt_f : a + d < facs.length := by simp [facs]; omega
    have hlt_idx : a + d < idxs.length := by omega
    conv_lhs => rw [show a + (d + 1) = (a + d) + 1 by omega]
    rw [evalSlice_succ_right (id : RevMonoid M → RevMonoid M) facs (by omega) hlt_f,
      ih (by omega) hlt_idx]
    have hget : facs[a + d] =
        RevMonoid.mk (evalSlice h w (idxs[a + d + 1]'(by omega) + 1) (idxs[a + d] + 1)) := by
      simp [facs]
    rw [id, hget]
    change RevMonoid.mk (evalSlice h w (idxs[a + d + 1]'(by omega) + 1) (idxs[a + d] + 1) *
      evalSlice h w (idxs[a + d] + 1) (idxs[a] + 1)) = _
    congr 1
    have hpw := List.pairwise_iff_getElem.1 hdec
    have h1 : idxs[a + d + 1]'(by omega) < idxs[a + d] :=
      hpw (a + d) (a + d + 1) hlt_idx (by omega) (by omega)
    have h2 : idxs[a + d] ≤ idxs[a] := by
      by_cases hd0 : d = 0
      · subst hd0; exact le_refl _
      · exact le_of_lt (hpw a (a + d) (by omega) hlt_idx (by omega))
    exact evalSlice_append h w (by omega) (by omega)

/-- **Two-sided idempotent Ramseyan split theorem (`colcombetFull_idempotent`)**:
whenever `i < j < k` share the same full color `c` and every intermediate position `t ∈ (i, k)` has
full color `≤ c`, the two adjacent factors `u = h*(w[i+1..j+1))` and `v = h*(w[j+1..k+1))` are
equal and idempotent (`u = v ∧ u * u = u`). -/
theorem colcombetFull_idempotent {Γ M : Type*} [Monoid M] [Fintype M] (h : Γ → M) (w : List Γ)
    {i j k : Fin w.length} (hij : i < j) (hjk : j < k)
    (hcol_ij : colcombetFull h w i = colcombetFull h w j)
    (hcol_jk : colcombetFull h w j = colcombetFull h w k)
    (hmax : ∀ t : Fin w.length, i < t → t < k →
      colcombetFull h w t ≤ colcombetFull h w i) :
    let u := evalSlice h w (i.1 + 1) (j.1 + 1)
    let v := evalSlice h w (j.1 + 1) (k.1 + 1)
    u = v ∧ u * u = u := by
  classical
  intro u v
  set L := colcombetFwdColor h w i
  have hL_ij : colcombetFwdColor h w i = colcombetFwdColor h w j :=
    congrArg (fun x => (ofLex x).1) hcol_ij
  have hL_jk : colcombetFwdColor h w j = colcombetFwdColor h w k :=
    congrArg (fun x => (ofLex x).1) hcol_jk
  have hL_max : ∀ t : Fin w.length, i < t → t < k →
      colcombetFwdColor h w t ≤ L := by
    intro t hit htk
    have hle := Prod.Lex.le_iff.1 (hmax t hit htk)
    rcases hle with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have huv_u : u * v = u :=
    colcombetFwd_ramseyan h w hij hjk hL_ij hL_jk hL_max
  have hB_ij : colcombetBwdEmit
      ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (i.1 + 1)).reverse) L =
      colcombetBwdEmit
      ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (j.1 + 1)).reverse) L := by
    have := congrArg (fun x => (ofLex x).2) hcol_ij
    simpa [colcombetFull, L, ← hL_ij] using this
  have hB_jk : colcombetBwdEmit
      ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (j.1 + 1)).reverse) L =
      colcombetBwdEmit
      ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (k.1 + 1)).reverse) L := by
    have := congrArg (fun x => (ofLex x).2) hcol_jk
    simpa [colcombetFull, L, ← hL_ij, ← hL_jk] using this
  have hq_ex : ∃ q : ℕ, k.1 < q ∧ q ≤ w.length ∧
      (q = w.length ∨ ∃ hql : q < w.length, L < colcombetFwdColor h w ⟨q, hql⟩) :=
    ⟨w.length, k.2, le_refl _, Or.inl rfl⟩
  set q := Nat.find hq_ex
  have hq_spec := Nat.find_spec hq_ex
  have hq_gt : k.1 < q := hq_spec.1
  have hq_le : q ≤ w.length := hq_spec.2.1
  have hq_end : q = w.length ∨ ∃ hql : q < w.length, L < colcombetFwdColor h w ⟨q, hql⟩ :=
    hq_spec.2.2
  have hq_min : ∀ t : ℕ, k.1 < t → (htq : t < q) →
      colcombetFwdColor h w ⟨t, by omega⟩ ≤ L := by
    intro t hkt htq
    by_contra hnot
    have hgt : L < colcombetFwdColor h w ⟨t, by omega⟩ := lt_of_not_ge hnot
    exact Nat.find_min hq_ex htq ⟨hkt, by omega, Or.inr ⟨by omega, hgt⟩⟩
  have hle_iq : ∀ t : ℕ, i.1 ≤ t → (htq : t < q) → colcombetFwdColor h w ⟨t, by omega⟩ ≤ L := by
    intro t hit htq
    by_cases hti : t = i.1
    · subst hti; exact le_refl _
    · by_cases htk : t < k.1
      · exact hL_max ⟨t, by omega⟩ (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 htk)
      · by_cases hteq : t = k.1
        · have hk_eq : (⟨t, by omega⟩ : Fin w.length) = k := Fin.ext hteq
          rw [hk_eq, ← hL_jk, ← hL_ij]
        · exact hq_min t (by omega) htq
  let pIdx : ℕ → Bool := fun t =>
    if ht : i.1 ≤ t ∧ t < w.length then decide (colcombetFwdColor h w ⟨t, ht.2⟩ = L)
    else false
  let idxs : List ℕ := ((List.range q).filter pIdx).reverse
  have hidxs_mem : ∀ t : ℕ, t ∈ idxs ↔
      ∃ ht : i.1 ≤ t ∧ t < q, colcombetFwdColor h w ⟨t, by omega⟩ = L := by
    intro t
    simp only [idxs, pIdx, List.mem_reverse, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨htq, hcond⟩
      split_ifs at hcond with ht
      rw [decide_eq_true_eq] at hcond
      exact ⟨⟨ht.1, htq⟩, hcond⟩
    · rintro ⟨⟨hi, htq⟩, heq⟩
      have ht : i.1 ≤ t ∧ t < w.length := ⟨hi, by omega⟩
      refine ⟨htq, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true ht), decide_eq_true_eq]
      exact heq
  have hidxs_dec : idxs.Pairwise (· > ·) := by
    have hinc : ((List.range q).filter pIdx).Pairwise (· < ·) :=
      List.Pairwise.filter pIdx List.pairwise_lt_range
    exact List.pairwise_reverse.2 hinc
  have hidxs_bounds : ∀ r : ℕ, (hr : r < idxs.length) →
      i.1 ≤ idxs[r] ∧ idxs[r] < q ∧
      colcombetFwdColor h w ⟨idxs[r], by
        have hmem := (hidxs_mem idxs[r]).1 (List.getElem_mem hr)
        have hlt := hmem.1.2
        omega⟩ = L := by
    intro r hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hidxs_mem idxs[r]).1 (List.getElem_mem hr)
    exact ⟨h1, h2, h3⟩
  have hidxs_gap : ∀ r : ℕ, (hr : r + 1 < idxs.length) →
      ∀ t : ℕ, idxs[r + 1] < t → (ht2 : t < idxs[r]'(by omega)) →
        colcombetFwdColor h w ⟨t, by
          have := (hidxs_bounds r (by omega)).2.1; omega⟩ < L := by
    intro r hr t ht1 ht2
    have hr_b := hidxs_bounds r (by omega)
    have hr1_b := hidxs_bounds (r + 1) hr
    have hle := hle_iq t (by omega) (by omega)
    refine lt_of_le_of_ne hle fun heq => ?_
    have ht_mem : t ∈ idxs := (hidxs_mem t).2 ⟨⟨by omega, by omega⟩, heq⟩
    obtain ⟨m, hm, hmt⟩ := List.getElem_of_mem ht_mem
    have hpw := List.pairwise_iff_getElem.1 hidxs_dec
    by_cases hmr : m ≤ r
    · by_cases hmeq : m = r
      · subst hmeq; omega
      · have := hpw m r hm (by omega) (by omega); omega
    · by_cases hmr1 : r + 1 ≤ m
      · by_cases hmeq : m = r + 1
        · subst hmeq; omega
        · have := hpw (r + 1) m hr hm (by omega); omega
      · omega
  have hidxs_top_gap : (h0 : 0 < idxs.length) →
      ∀ t : ℕ, idxs[0] < t → (ht2 : t < q) →
        colcombetFwdColor h w ⟨t, by omega⟩ < L := by
    intro h0 t ht1 ht2
    have h0_b := hidxs_bounds 0 h0
    have hle := hle_iq t (by omega) ht2
    refine lt_of_le_of_ne hle fun heq => ?_
    have ht_mem : t ∈ idxs := (hidxs_mem t).2 ⟨⟨by omega, ht2⟩, heq⟩
    obtain ⟨m, hm, hmt⟩ := List.getElem_of_mem ht_mem
    by_cases hm0 : m = 0
    · subst hm0; omega
    · have := (List.pairwise_iff_getElem.1 hidxs_dec) 0 m h0 hm (by omega); omega
  let facs : List (RevMonoid M) :=
    List.ofFn fun r : Fin (idxs.length - 1) =>
      RevMonoid.mk (evalSlice h w (idxs[r.1 + 1]'(by omega) + 1) (idxs[r.1]'(by omega) + 1))
  have hsim : ∀ r : ℕ, (hr : r < idxs.length) →
      let s := (colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (idxs[r] + 1)).reverse L
      (r = 0 → s.2.2 = false) ∧
      (∀ _hrp : 0 < r,
        s.2.2 = true ∧
        s.1 = (colcombetFwdDFA (id : RevMonoid M → RevMonoid M)).run (facs.take (r - 1)) ∧
        s.2.1 = evalSlice h w (idxs[r] + 1) (idxs[r - 1]'(by omega) + 1)) := by
    intro r
    induction r with
    | zero =>
      intro h0
      refine ⟨fun _ => ?_, fun h => by omega⟩
      have h0_b := hidxs_bounds 0 h0
      have hq_f := bwdState_seen_false_of_gt h w L hq_end
      have hscan := (bwdState_scan_lt h w L (a := idxs[0] + 1) (b := q)
        (by omega) hq_le (fun t ht1 ht2 => hidxs_top_gap h0 t (by omega) ht2)).1
      exact hscan hq_f
    | succ r ih =>
      intro hr
      refine ⟨fun h => by omega, fun _ => ?_⟩
      have hr_lt : r < idxs.length := by omega
      have hih := ih hr_lt
      have hr_b := hidxs_bounds r hr_lt
      have hr1_b := hidxs_bounds (r + 1) hr
      have hr_w : idxs[r] < w.length := by omega
      have hdec_r : idxs[r + 1] < idxs[r] :=
        (List.pairwise_iff_getElem.1 hidxs_dec) r (r + 1) hr_lt hr (by omega)
      have hscan := (bwdState_scan_lt h w L (a := idxs[r + 1] + 1) (b := idxs[r])
        (by omega) (by omega) (fun t ht1 ht2 => hidxs_gap r hr t (by omega) ht2)).2
      have hstep := bwdState_step_from_right h w hr_w
      have hLr : colcombetFwdColor h w ⟨idxs[r], hr_w⟩ = L := hr_b.2.2
      cases r with
      | zero =>
        have hf0 : ((colcombetBwdDFA h).run
            ((colcombetFwdWord h w).drop (idxs[0] + 1)).reverse L).2.2 = false := hih.1 rfl
        have hstepL : (colcombetBwdDFA h).run
            ((colcombetFwdWord h w).drop idxs[0]).reverse L =
            (fwdStart (RevMonoid M), h w[idxs[0]], true) := by
          rw [hstep]; simp [colcombetBwdStep, hLr, hf0]
        obtain ⟨h1, h2, h3⟩ := hscan (by rw [hstepL])
        rw [hstepL] at h1 h3
        refine ⟨h2, h1, ?_⟩
        rw [h3, ← evalSlice_succ_right h w (by omega) hr_w]
      | succ r' =>
        obtain ⟨hseen, hst, hacc⟩ := hih.2 (Nat.zero_lt_succ r')
        have hstepL : (colcombetBwdDFA h).run
            ((colcombetFwdWord h w).drop idxs[r' + 1]).reverse L =
            ((colcombetFwdStep
              ((colcombetBwdDFA h).run
                ((colcombetFwdWord h w).drop (idxs[r' + 1] + 1)).reverse L).1
              (RevMonoid.mk
                ((colcombetBwdDFA h).run
                  ((colcombetFwdWord h w).drop (idxs[r' + 1] + 1)).reverse L).2.1)).1,
             h w[idxs[r' + 1]], true) := by
          rw [hstep]; simp [colcombetBwdStep, hLr, hseen]
        obtain ⟨h1, h2, h3⟩ := hscan (by rw [hstepL])
        rw [hstepL] at h1 h3
        refine ⟨h2, ?_, ?_⟩
        · have hr'_lt_f : r' < facs.length := by simp [facs]; omega
          have htake : facs.take (r' + 1) = facs.take r' ++ [facs[r']] :=
            list_take_succ_eq facs hr'_lt_f
          have hfac : facs[r'] =
              RevMonoid.mk (evalSlice h w (idxs[r' + 1] + 1) (idxs[r'] + 1)) := by
            simp [facs]
          change ((colcombetBwdDFA h).run
            ((colcombetFwdWord h w).drop (idxs[r' + 2] + 1)).reverse L).1 =
            (colcombetFwdDFA (id : RevMonoid M → RevMonoid M)).run (facs.take (r' + 1))
          rw [h1, hst, hacc, htake, SimpleDFA.run_append_singleton, hfac]
          rfl
        · rw [h3, ← evalSlice_succ_right h w (by omega) hr_w]
          rfl
  have hk_mem : k.1 ∈ idxs := (hidxs_mem k.1).2 ⟨⟨by omega, hq_gt⟩, by
    simpa using (hL_ij.trans hL_jk).symm⟩
  have hj_mem : j.1 ∈ idxs := (hidxs_mem j.1).2 ⟨⟨by omega, by omega⟩, by
    simpa using hL_ij.symm⟩
  have hi_mem : i.1 ∈ idxs := (hidxs_mem i.1).2 ⟨⟨le_refl _, by omega⟩, by simp [L]⟩
  obtain ⟨rk, hrk, hget_k⟩ := List.getElem_of_mem hk_mem
  obtain ⟨rj, hrj, hget_j⟩ := List.getElem_of_mem hj_mem
  obtain ⟨ri, hri, hget_i⟩ := List.getElem_of_mem hi_mem
  have hpw := List.pairwise_iff_getElem.1 hidxs_dec
  have hrk_lt_rj : rk < rj := by
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.1 hnot) with hlt | heq
    · have := hpw rj rk hrj hrk hlt; omega
    · subst heq; omega
  have hrj_lt_ri : rj < ri := by
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.1 hnot) with hlt | heq
    · have := hpw ri rj hri hrj hlt; omega
    · subst heq; omega
  have hrk_pos : 0 < rk := by
    by_contra h0
    have hrk0 : rk = 0 := by omega
    have hf_k : ((colcombetBwdDFA h).run
        ((colcombetFwdWord h w).drop (k.1 + 1)).reverse L).2.2 = false := by
      rw [← hget_k]; exact (hsim rk hrk).1 hrk0
    have ht_j : ((colcombetBwdDFA h).run
        ((colcombetFwdWord h w).drop (j.1 + 1)).reverse L).2.2 = true := by
      rw [← hget_j]; exact ((hsim rj hrj).2 (by omega)).1
    rw [colcombetBwdEmit, colcombetBwdEmit, hf_k, ht_j] at hB_jk
    simp at hB_jk
  have hbwd_emit : ∀ r : ℕ, (hr : r < idxs.length) → (hrp : 0 < r) →
      colcombetBwdEmit
        ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (idxs[r] + 1)).reverse) L =
        ↑(colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs
          ⟨r - 1, by simp [facs]; omega⟩) := by
    intro r hr hrp
    obtain ⟨hseen, hst, hacc⟩ := (hsim r hr).2 hrp
    simp only [colcombetBwdEmit, hseen, ↓reduceIte, hst, hacc]
    congr 1
    simp only [colcombetFwdColor, id]
    have hfac : facs[(⟨r - 1, by simp [facs]; omega⟩ : Fin facs.length)] =
        RevMonoid.mk (evalSlice h w (idxs[r] + 1) (idxs[r - 1]'(by omega) + 1)) := by
      simp only [facs, Fin.getElem_fin, List.getElem_ofFn, show r - 1 + 1 = r by omega]
    rw [hfac]
  let a : Fin facs.length := ⟨rk - 1, by simp [facs]; omega⟩
  let b : Fin facs.length := ⟨rj - 1, by simp [facs]; omega⟩
  let c : Fin facs.length := ⟨ri - 1, by simp [facs]; omega⟩
  have hab : a < b := Fin.mk_lt_mk.2 (by omega)
  have hbc : b < c := Fin.mk_lt_mk.2 (by omega)
  have hcol_ab : colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs a =
      colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs b := by
    have h1 := hbwd_emit rk hrk hrk_pos
    have h2 := hbwd_emit rj hrj (by omega)
    rw [hget_k] at h1; rw [hget_j] at h2
    exact WithBot.coe_injective (h1.symm.trans (hB_jk.symm.trans h2))
  have hcol_bc : colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs b =
      colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs c := by
    have h1 := hbwd_emit rj hrj (by omega)
    have h2 := hbwd_emit ri hri (by omega)
    rw [hget_j] at h1; rw [hget_i] at h2
    exact WithBot.coe_injective (h1.symm.trans (hB_ij.symm.trans h2))
  have hcol_max : ∀ t : Fin facs.length, a < t → t < c →
      colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs t ≤
        colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs a := by
    intro t hat htc
    have hatv : rk - 1 < t.1 := hat
    have htcv : t.1 < ri - 1 := htc
    have ht1 : t.1 + 1 < idxs.length := by have := t.2; simp [facs] at this; omega
    have ht_b := hidxs_bounds (t.1 + 1) ht1
    have ht_gt_i : i.1 < idxs[t.1 + 1] := by
      rw [← hget_i]; exact hpw (t.1 + 1) ri ht1 hri (by omega)
    have ht_lt_k : idxs[t.1 + 1] < k.1 := by
      rw [← hget_k]; exact hpw rk (t.1 + 1) hrk ht1 (by omega)
    have hfull := hmax ⟨idxs[t.1 + 1], by omega⟩ (Fin.mk_lt_mk.2 ht_gt_i) (Fin.mk_lt_mk.2 ht_lt_k)
    have hL_t : colcombetFwdColor h w ⟨idxs[t.1 + 1], by omega⟩ = L := ht_b.2.2
    have hB_le : colcombetBwdEmit
        ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (idxs[t.1 + 1] + 1)).reverse) L ≤
        colcombetBwdEmit
        ((colcombetBwdDFA h).run ((colcombetFwdWord h w).drop (i.1 + 1)).reverse) L := by
      rcases Prod.Lex.le_iff.1 hfull with hlt | ⟨_, hle⟩
      · exfalso
        have : colcombetFwdColor h w ⟨idxs[t.1 + 1], by omega⟩ < L := hlt
        rw [hL_t] at this; exact lt_irrefl L this
      · simpa [colcombetFull, hL_t, L] using hle
    have h1 := hbwd_emit (t.1 + 1) ht1 (by omega)
    have h2 := hbwd_emit ri hri (by omega)
    rw [hget_i] at h2
    have h3 : (↑(colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs t) :
          WithBot (FwdCol (RevMonoid M))) ≤
        ↑(colcombetFwdColor (id : RevMonoid M → RevMonoid M) facs c) := by
      have ht_eq : (⟨t.1 + 1 - 1, by simp [facs]; omega⟩ : Fin facs.length) = t := Fin.ext (by simp)
      rw [ht_eq] at h1
      rw [← h1, ← h2]; exact hB_le
    rw [hcol_ab, hcol_bc]
    exact WithBot.coe_le_coe.1 h3
  have hram_op :=
    colcombetFwd_ramseyan (id : RevMonoid M → RevMonoid M) facs hab hbc hcol_ab hcol_bc hcol_max
  have htel1 := evalSlice_rev_telescope h w idxs hidxs_dec (a := rk) (b := rj) (by omega) hrj
  have htel2 := evalSlice_rev_telescope h w idxs hidxs_dec (a := rj) (b := ri) (by omega) hri
  have hget_rk : a.1 + 1 = rk := by simp [a]; omega
  have hget_rj : b.1 + 1 = rj := by simp [b]; omega
  have hget_ri : c.1 + 1 = ri := by simp [c]; omega
  rw [hget_rk, hget_rj, hget_ri] at hram_op
  rw [htel1, htel2, hget_k, hget_j, hget_i] at hram_op
  have huv_v : u * v = v := congrArg RevMonoid.val hram_op
  have huv_eq : u = v := huv_u.symm.trans huv_v
  exact ⟨huv_eq, by rw [← huv_eq] at huv_u; exact huv_u⟩

end Papers.arxiv_2301_09234
