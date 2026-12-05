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

public import Papers.arxiv_2301_09234.FOExamples
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# HD0L Boundedness for `{(a^m b)^m | m ∈ ℕ}`

This module establishes the elementary HD0L boundedness lemma used in our proof of Engelfriet's
(1982) Theorem 3.16 (`interp0.image ∉ Image(SO(MTT^1))`): any HD0L sequence whose words all lie in
`{(a^m b)^m | m ∈ ℕ}` has bounded word length.

## Main definitions

* `Papers.arxiv_2301_09234.hStep`: one parallel morphism step `w.flatMap h`.

## Main results

* `Papers.arxiv_2301_09234.abSqWord_length_eq`: `(abSqWord m).length = m * (m + 1)`.
* `Papers.arxiv_2301_09234.hd0l_not_abSqWord_unbounded`: boundedness of any HD0L sequence
  contained in `{(a^m b)^m | m ∈ ℕ}`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Spacing between `b`-positions in `abSqWord m = (a^m b)^m` -/

/-- Length of `abSqWord m = (a^m b)^m`. -/
theorem abSqWord_length_eq (m : ℕ) : (abSqWord m).length = m * (m + 1) := by
  rw [abSqWord_eq]
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]

private theorem abSqWord_getElem_eq_b_iff (m : ℕ) (i : ℕ) (hi : i < (abSqWord m).length) :
    (abSqWord m)[i] = AB.b ↔ i % (m + 1) = m := by
  have hi' : i < m * (m + 1) := by simpa [abSqWord_length_eq] using hi
  let blk : List AB := List.replicate m AB.a ++ [AB.b]
  have hblk_len : blk.length = m + 1 := by simp [blk]
  have hget_rep : ∀ k r c (hr : r < k) (hc : c < m + 1),
      (List.replicate k blk).flatten[r * (m + 1) + c]'(by
        simp [List.length_flatten, List.map_replicate, List.sum_replicate, hblk_len]; nlinarith) =
        blk[c]'(by omega) := by
    intro k
    induction k with
    | zero => intro r _ hr; omega
    | succ k ih =>
      intro r c hr hc
      cases r with
      | zero =>
        simp only [List.replicate_succ, List.flatten_cons, zero_mul, zero_add]
        rw [List.getElem_append_left (by omega)]
      | succ r =>
        simp only [List.replicate_succ, List.flatten_cons]
        rw [List.getElem_append_right (by rw [hblk_len]; nlinarith)]
        have hidx : (r + 1) * (m + 1) + c - blk.length = r * (m + 1) + c := by
          rw [hblk_len]; ring_nf; omega
        simp only [hidx]
        exact ih r c (by omega) hc
  have hq : i / (m + 1) < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : i % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
  have hdivmod : i / (m + 1) * (m + 1) + i % (m + 1) = i := by
    rw [mul_comm]; exact Nat.div_add_mod i (m + 1)
  have hval : (abSqWord m)[i] = blk[i % (m + 1)]'(by omega) := by
    have h := hget_rep m (i / (m + 1)) (i % (m + 1)) hq hr
    simp only [abSqWord_eq]
    simpa only [hdivmod] using h
  rw [hval]
  by_cases hlt : i % (m + 1) < m
  · have hblk_a : blk[i % (m + 1)]'(by omega) = AB.a := by
      dsimp only [blk]
      rw [List.getElem_append_left (by simp [hlt])]
      simp
    rw [hblk_a]
    constructor
    · intro h; cases h
    · intro h; omega
  · have heq : i % (m + 1) = m := by omega
    have hblk_b : blk[i % (m + 1)]'(by omega) = AB.b := by
      dsimp only [blk]
      rw [List.getElem_append_right (by simp; omega)]
      simp [heq]
    rw [hblk_b]
    simp [heq]

private theorem abSqWord_count_b (m : ℕ) : (abSqWord m).count AB.b = m := by
  have hblk : (List.replicate m AB.a ++ [AB.b]).count AB.b = 1 := by
    rw [List.count_append, List.count_replicate]
    simp
  have hflat : ∀ k (l : List AB), (List.replicate k l).flatten.count AB.b = k * l.count AB.b := by
    intro k l
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul]
      omega
  rw [abSqWord_eq]
  simpa [hblk] using hflat m (List.replicate m AB.a ++ [AB.b])

/-- Any contiguous subword of `abSqWord m` containing at least two `b`'s has length at least
`m + 2`. -/
private theorem length_ge_of_infix_abSqWord {m : ℕ} {u : List AB}
    (hinf : ∃ p s, p ++ u ++ s = abSqWord m) (hb : 2 ≤ u.count AB.b) : m + 2 ≤ u.length := by
  rcases hinf with ⟨p, s, hps⟩
  have hex : ∃ (i j : ℕ) (hij : i < j) (hj : j < u.length),
      u[i]'(by omega) = AB.b ∧ u[j] = AB.b := by
    clear hps p s
    induction u with
    | nil => simp at hb
    | cons x xs ih =>
      rw [List.count_cons] at hb
      by_cases hx : x = AB.b
      · subst hx
        simp only [beq_self_eq_true, ↓reduceIte] at hb
        have hmem : AB.b ∈ xs := List.count_pos_iff.1 (by omega)
        rcases List.getElem_of_mem hmem with ⟨j, hj, hxj⟩
        exact ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, rfl, hxj⟩
      · have hbeq : (x == AB.b) = false := beq_false_of_ne hx
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hb
        rcases ih hb with ⟨i, j, hij, hj, hi_eq, hj_eq⟩
        exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj, hi_eq, hj_eq⟩
  rcases hex with ⟨i, j, hij, hj, hi_eq, hj_eq⟩
  have hpi : p.length + i < (abSqWord m).length := by
    rw [← hps]; simp; omega
  have hpj : p.length + j < (abSqWord m).length := by
    rw [← hps]; simp; omega
  have hbi : (abSqWord m)[p.length + i] = AB.b := by
    have h1 : (p ++ u ++ s)[p.length + i]'(by rw [hps]; exact hpi) = u[i]'(by omega) := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    simpa [hps, hi_eq] using h1
  have hbj : (abSqWord m)[p.length + j] = AB.b := by
    have h1 : (p ++ u ++ s)[p.length + j]'(by rw [hps]; exact hpj) = u[j] := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    simpa [hps, hj_eq] using h1
  have hmi : (p.length + i) % (m + 1) = m := (abSqWord_getElem_eq_b_iff m _ hpi).1 hbi
  have hmj : (p.length + j) % (m + 1) = m := (abSqWord_getElem_eq_b_iff m _ hpj).1 hbj
  have hdi : p.length + i = (p.length + i) / (m + 1) * (m + 1) + m := by
    have := Nat.div_add_mod (p.length + i) (m + 1)
    rw [hmi, mul_comm] at this; omega
  have hdj : p.length + j = (p.length + j) / (m + 1) * (m + 1) + m := by
    have := Nat.div_add_mod (p.length + j) (m + 1)
    rw [hmj, mul_comm] at this; omega
  have hqlt : (p.length + i) / (m + 1) < (p.length + j) / (m + 1) := by
    by_contra hge
    have : (p.length + j) / (m + 1) ≤ (p.length + i) / (m + 1) := by omega
    nlinarith
  nlinarith

/-! ## Parallel morphism steps (`hStep`) and shortest graph cycles -/

/-- One parallel morphism step `w ↦ w.flatMap h`. -/
def hStep {V : Type*} (h : V → List V) (w : List V) : List V :=
  w.flatMap h

theorem hStep_eq {V : Type*} (h : V → List V) (w : List V) : hStep h w = w.flatMap h := by rfl

theorem hStep_append {V : Type*} (h : V → List V) (w₁ w₂ : List V) :
    hStep h (w₁ ++ w₂) = hStep h w₁ ++ hStep h w₂ :=
  List.flatMap_append

theorem hStep_iter_append {V : Type*} (h : V → List V) (k : ℕ) (w₁ w₂ : List V) :
    (hStep h)^[k] (w₁ ++ w₂) = (hStep h)^[k] w₁ ++ (hStep h)^[k] w₂ := by
  induction k generalizing w₁ w₂ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, hStep_append]
    exact ih _ _

theorem hStep_iter_flatMap {V : Type*} (h : V → List V) (k : ℕ) (w : List V) :
    (hStep h)^[k] w = w.flatMap (fun x => (hStep h)^[k] [x]) := by
  induction w with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, hStep] using ih
  | cons x xs ih =>
    rw [List.flatMap_cons, show x :: xs = [x] ++ xs from rfl, hStep_iter_append, ih]

private theorem mem_hStep_iter_trans {V : Type*} {h : V → List V} {k₁ k₂ : ℕ} {w : List V}
    {x y : V} (hx : x ∈ (hStep h)^[k₁] w) (hy : y ∈ (hStep h)^[k₂] [x]) :
    y ∈ (hStep h)^[k₁ + k₂] w := by
  rw [Nat.add_comm, Function.iterate_add_apply, hStep_iter_flatMap]
  exact List.mem_flatMap.2 ⟨x, hx, hy⟩

private theorem mem_hStep_iter_mul {V : Type*} {h : V → List V} {L : ℕ} {x : V}
    (hcyc : x ∈ (hStep h)^[L] [x]) (r : ℕ) : x ∈ (hStep h)^[r * L] [x] := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul]
    exact mem_hStep_iter_trans ih hcyc

private theorem infix_of_mem_hStep_iter {V : Type*} {h : V → List V} (τ : V → List AB)
    {k : ℕ} {w : List V} {x : V} (hx : x ∈ (hStep h)^[k] w) (r : ℕ) :
    ∃ p s, p ++ ((hStep h)^[r] [x]).flatMap τ ++ s = ((hStep h)^[k + r] w).flatMap τ := by
  rcases List.append_of_mem hx with ⟨l₁, l₂, hl⟩
  refine ⟨((hStep h)^[r] l₁).flatMap τ, ((hStep h)^[r] l₂).flatMap τ, ?_⟩
  have hl' : l₁ ++ [x] ++ l₂ = (hStep h)^[k] w := by
    rw [List.append_assoc, List.singleton_append]; exact hl.symm
  rw [Nat.add_comm k r, Function.iterate_add_apply, ← hl']
  simp only [hStep_iter_append, List.flatMap_append, List.append_assoc]

private theorem length_hStep_iter_le {V : Type*} (h : V → List V) (M : ℕ)
    (hM : ∀ v : V, (h v).length ≤ M) (k : ℕ) (w : List V) :
    ((hStep h)^[k] w).length ≤ w.length * M ^ k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (hStep h w).length ≤ w.length * M := by
      dsimp only [hStep]
      induction w with
      | nil => simp
      | cons x xs ihw =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have := hM x
        omega
    calc ((hStep h)^[k] (hStep h w)).length
        ≤ (hStep h w).length * M ^ k := ih (hStep h w)
      _ ≤ (w.length * M) * M ^ k := Nat.mul_le_mul_right _ h1
      _ = w.length * M ^ (k + 1) := by rw [pow_succ', mul_assoc]

private theorem length_flatMap_le {V : Type*} (τ : V → List AB) (T : ℕ)
    (hT : ∀ v : V, (τ v).length ≤ T) (w : List V) :
    (w.flatMap τ).length ≤ w.length * T := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hT x
    omega

/-- Directed positive-length walk relation on a graph `E`. -/
private inductive WalkPos {α : Type*} (E : α → α → Prop) : α → α → ℕ → Prop
  | single {a b} : E a b → WalkPos E a b 1
  | step {a b c n} : E a b → WalkPos E b c n → WalkPos E a c (n + 1)

private theorem walkPos_pos {α : Type*} {E : α → α → Prop} {a b : α} {n : ℕ}
    (w : WalkPos E a b n) : 1 ≤ n := by
  cases w with
  | single _ => exact le_rfl
  | step _ _ => omega

private theorem walkPos_trans {α : Type*} {E : α → α → Prop} {a b c : α} {m n : ℕ}
    (w₁ : WalkPos E a b m) (w₂ : WalkPos E b c n) : WalkPos E a c (m + n) := by
  induction w₁ with
  | single h => simpa [Nat.add_comm] using WalkPos.step h w₂
  | step h _ ih =>
    have := ih w₂
    simpa [Nat.add_right_comm] using WalkPos.step h this

private theorem walkPos_to_vec {α : Type*} {E : α → α → Prop} {a b : α} {n : ℕ}
    (w : WalkPos E a b n) :
    ∃ f : Fin (n + 1) → α, f 0 = a ∧ f (Fin.last n) = b ∧
      ∀ i : Fin n, E (f i.castSucc) (f i.succ) := by
  induction w with
  | @single a b h =>
    refine ⟨fun i => if i.1 = 0 then a else b, by simp, by simp, fun i => ?_⟩
    simp [h]
  | @step a b c n h _ ih =>
    rcases ih with ⟨f, hf0, hfl, hstep⟩
    refine ⟨Fin.cons a f, by simp, by simp [hfl], fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [hf0] using h
    · intro j; simpa using hstep j

private theorem walkPos_of_vec {α : Type*} {E : α → α → Prop} {n : ℕ} (f : Fin (n + 1) → α)
    (hstep : ∀ i : Fin n, E (f i.castSucc) (f i.succ)) :
    ∀ (i j : Fin (n + 1)), i.1 < j.1 → WalkPos E (f i) (f j) (j.1 - i.1) := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hij
  have hsub : j.1 - i.1 = d + 1 := by omega
  rw [hsub]
  clear hsub hij
  induction d generalizing i j with
  | zero =>
    have hidx : i.1 < n := by omega
    have h1 := hstep ⟨i.1, hidx⟩
    have heq1 : (⟨i.1, hidx⟩ : Fin n).castSucc = i := Fin.ext rfl
    have heq2 : (⟨i.1, hidx⟩ : Fin n).succ = j := Fin.ext (by simp; omega)
    rw [heq1, heq2] at h1
    exact WalkPos.single h1
  | succ d ih =>
    have hidx : i.1 < n := by omega
    have h1 := hstep ⟨i.1, hidx⟩
    have heq1 : (⟨i.1, hidx⟩ : Fin n).castSucc = i := Fin.ext rfl
    rw [heq1] at h1
    have hrest := ih ⟨i.1 + 1, by omega⟩ j (by simp; omega)
    exact WalkPos.step h1 hrest

private theorem exists_short_cycle {α : Type*} [Fintype α] {E : α → α → Prop} {a : α}
    (hex : ∃ n, WalkPos E a a n) : ∃ L, 1 ≤ L ∧ L ≤ Fintype.card α ∧ WalkPos E a a L := by
  classical
  let L := Nat.find hex
  have hL : WalkPos E a a L := Nat.find_spec hex
  have hpos : 1 ≤ L := walkPos_pos hL
  refine ⟨L, hpos, ?_, hL⟩
  by_contra hgt
  push Not at hgt
  rcases walkPos_to_vec hL with ⟨f, hf0, hfl, hstep⟩
  have hlt : Fintype.card α < Fintype.card (Fin L) := by simp; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin L => f i.castSucc) hlt with
    ⟨i, j, hij, hfeq⟩
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  have hwalk : WalkPos E a a (L - (j.1 - i.1)) := by
    have htail : WalkPos E (f j.castSucc) a (L - j.1) := by
      have h0 := walkPos_of_vec f hstep j.castSucc (Fin.last L) (by simp)
      simpa [hfl] using h0
    rw [← hfeq] at htail
    by_cases hi0 : i.1 = 0
    · have hi_eq : i.castSucc = 0 := Fin.ext hi0
      rw [hi_eq, hf0] at htail
      have hlen : L - j.1 = L - (j.1 - i.1) := by omega
      rwa [hlen] at htail
    · have hhead : WalkPos E a (f i.castSucc) i.1 := by
        have h0 := walkPos_of_vec f hstep 0 i.castSucc (by simp; omega)
        simpa [hf0] using h0
      have hcomb := walkPos_trans hhead htail
      have hlen : i.1 + (L - j.1) = L - (j.1 - i.1) := by omega
      rwa [hlen] at hcomb
  exact Nat.find_min hex (show L - (j.1 - i.1) < L by omega) hwalk

/-! ## Elementary HD0L boundedness theorem for `{(a^m b)^m | m ∈ ℕ}` -/

/-- Elementary HD0L boundedness theorem: if an HD0L sequence `n ↦ ((hStep h)^[n] w₀).flatMap τ`
lies inside `{(a^m b)^m | m ∈ ℕ}`, then its outputs are bounded in length. -/
theorem hd0l_not_abSqWord_unbounded {V : Type*} [Finite V]
    (h : V → List V) (τ : V → List AB) (w₀ : List V)
    (hall : ∀ n : ℕ, ∃ m : ℕ, ((hStep h)^[n] w₀).flatMap τ = abSqWord m) :
    ∃ B : ℕ, ∀ n : ℕ, (((hStep h)^[n] w₀).flatMap τ).length ≤ B := by
  classical
  rcases nonempty_fintype V with ⟨_⟩
  let M : ℕ := 1 + Finset.univ.sup (fun v : V => (h v).length)
  let T : ℕ := Finset.univ.sup (fun v : V => (τ v).length)
  have hM_pos : 1 ≤ M := Nat.le_add_right 1 _
  have hM : ∀ v : V, (h v).length ≤ M := fun v =>
    le_trans (Finset.le_sup (f := fun v : V => (h v).length) (Finset.mem_univ v))
      (Nat.le_add_left _ 1)
  have hT : ∀ v : V, (τ v).length ≤ T := fun v =>
    Finset.le_sup (f := fun v : V => (τ v).length) (Finset.mem_univ v)
  let bCount : V → ℕ → ℕ := fun v k => (((hStep h)^[k] [v]).flatMap τ).count AB.b
  have hbCount_succ : ∀ v k, bCount v (k + 1) = ((h v).map (fun y => bCount y k)).sum := by
    intro v k
    dsimp only [bCount]
    rw [Function.iterate_succ_apply, show hStep h [v] = h v by simp [hStep]]
    rw [hStep_iter_flatMap]
    induction h v with
    | nil => simp
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.flatMap_append, List.count_append, List.map_cons,
        List.sum_cons, ih]
  let Bset : ℕ → Finset V := fun k => Finset.univ.filter (fun v => 1 ≤ bCount v k)
  have hBset_step : ∀ k, Bset (k + 1) =
      Finset.univ.filter (fun v => ∃ y ∈ h v, y ∈ Bset k) := by
    intro k
    ext v
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, hbCount_succ]
    constructor
    · intro hge
      by_contra hall0
      push Not at hall0
      have hzero : ((h v).map (fun y => bCount y k)).sum = 0 :=
        List.sum_eq_zero (fun x hx => by
          rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
          have := hall0 y hy; omega)
      omega
    · rintro ⟨y, hy, hge⟩
      have hle : bCount y k ≤ ((h v).map (fun z => bCount z k)).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨y, hy, rfl⟩)
      omega
  have hlt_card : Fintype.card (Finset V) < Fintype.card (Fin (Fintype.card (Finset V) + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card (Finset V) + 1) => Bset i.1)
      hlt_card with ⟨i₁, i₂, hne, hBeq⟩
  obtain ⟨μ, P, hP, hBper⟩ : ∃ μ P, 1 ≤ P ∧ ∀ k, μ ≤ k → Bset (k + P) = Bset k := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨i₁.1, i₂.1 - i₁.1, by omega, fun k hk => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => simpa [show i₁.1 + (i₂.1 - i₁.1) = i₂.1 by omega] using hBeq.symm
      | succ d ih =>
        have h1 : i₁.1 + (d + 1) + (i₂.1 - i₁.1) = i₁.1 + d + (i₂.1 - i₁.1) + 1 := by omega
        have h2 : i₁.1 + (d + 1) = i₁.1 + d + 1 := by omega
        rw [h1, h2, hBset_step, hBset_step, ih]
    · refine ⟨i₂.1, i₁.1 - i₂.1, by omega, fun k hk => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => simpa [show i₂.1 + (i₁.1 - i₂.1) = i₁.1 by omega] using hBeq
      | succ d ih =>
        have h1 : i₂.1 + (d + 1) + (i₁.1 - i₂.1) = i₂.1 + d + (i₁.1 - i₂.1) + 1 := by omega
        have h2 : i₂.1 + (d + 1) = i₂.1 + d + 1 := by omega
        rw [h1, h2, hBset_step, hBset_step, ih]
  have hBper_mul : ∀ k c, μ ≤ k → Bset (k + c * P) = Bset k := by
    intro k c hk
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hBper _ (by omega), ih]
  let K : ℕ := μ + Fintype.card V * P
  let M_lim : ℕ := max (M ^ K * T) (w₀.length * M ^ (Fintype.card V * P))
  refine ⟨M_lim * (M_lim + 1), fun n => ?_⟩
  rcases hall n with ⟨m, hm⟩
  suffices hm_le : m ≤ M_lim by
    rw [hm, abSqWord_length_eq]
    exact Nat.mul_le_mul hm_le (Nat.add_le_add_right hm_le 1)
  let IsSplit : V → ℕ → Prop := fun x k =>
    1 ≤ k ∧ 2 ≤ (h x).countP (fun y => decide (y ∈ Bset (k - 1)))
  have hsplit_per : ∀ x k c, μ + 1 ≤ k → (IsSplit x (k + c * P) ↔ IsSplit x k) := by
    intro x k c hk
    simp only [IsSplit, show k + c * P - 1 = (k - 1) + c * P by omega, hBper_mul (k - 1) c
      (by omega)]
    omega
  by_cases hbase : (∃ x ∈ (hStep h)^[n] w₀, 2 ≤ bCount x 0) ∨
      (∃ k, 1 ≤ k ∧ k ≤ K ∧ k ≤ n ∧ ∃ x ∈ (hStep h)^[n - k] w₀, IsSplit x k)
  · rcases hbase with ⟨x, hx, h2⟩ | ⟨k, hk1, hkK, hkn, x, hx, hsp⟩
    · have hinf := infix_of_mem_hStep_iter τ hx 0
      simp only [Nat.add_zero, Function.iterate_zero, id_eq] at hinf
      rw [hm] at hinf
      have hlen_ge := length_ge_of_infix_abSqWord hinf h2
      have hlen_le : (τ x).length ≤ M ^ K * T := by
        have h1 : 1 ≤ M ^ K := Nat.one_le_pow K M hM_pos
        have h2' := hT x
        nlinarith
      have h1 : (([x] : List V).flatMap τ).length = (τ x).length := by simp
      rw [h1] at hlen_ge
      exact le_trans (by omega) (le_max_left _ _)
    · have h2 : 2 ≤ bCount x k := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [hbCount_succ]
        have hcp : 2 ≤ (h x).countP (fun y => decide (y ∈ Bset k')) := by
          simpa using hsp.2
        have hgen : ∀ l : List V, l.countP (fun y => decide (y ∈ Bset k')) ≤
            (l.map (fun y => bCount y k')).sum := by
          intro l
          induction l with
          | nil => simp
          | cons y ys ihl =>
            simp only [List.countP_cons, List.map_cons, List.sum_cons]
            by_cases hy : y ∈ Bset k'
            · have hy1 : 1 ≤ bCount y k' := (Finset.mem_filter.1 hy).2
              simp only [hy, decide_true, ↓reduceIte]
              omega
            · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              omega
        exact le_trans hcp (hgen (h x))
      have hinf := infix_of_mem_hStep_iter τ hx k
      rw [Nat.sub_add_cancel hkn, hm] at hinf
      have hlen_ge := length_ge_of_infix_abSqWord hinf h2
      have hlen_le : (((hStep h)^[k] [x]).flatMap τ).length ≤ M ^ K * T := by
        calc (((hStep h)^[k] [x]).flatMap τ).length
            ≤ ((hStep h)^[k] [x]).length * T := length_flatMap_le τ T hT _
          _ ≤ (([x] : List V).length * M ^ k) * T :=
              Nat.mul_le_mul_right T (length_hStep_iter_le h M hM k [x])
          _ = M ^ k * T := by simp
          _ ≤ M ^ K * T := Nat.mul_le_mul_right T (Nat.pow_le_pow_right hM_pos hkK)
      exact le_trans (by omega) (le_max_left _ _)
  · push Not at hbase
    rcases hbase with ⟨hno0, hnoK⟩
    let prevP : Fin P → Fin P := fun r => ⟨(r.1 + P - 1) % P, Nat.mod_lt _ (by omega)⟩
    have hprevP_mod : ∀ k : ℕ,
        prevP ⟨(k + 1) % P, Nat.mod_lt _ (by omega)⟩ = ⟨k % P, Nat.mod_lt _ (by omega)⟩ := by
      intro k
      apply Fin.ext
      dsimp only [prevP]
      have h1 : (k + 1) % P + P - 1 = (k + 1) % P + (P - 1) := by omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k + 1 + (P - 1) = k + P by omega, Nat.add_mod_right]
    have hprevP_add : ∀ r : Fin P, ((prevP r).1 + 1) % P = r.1 := by
      intro r
      dsimp only [prevP]
      have h1 : ((r.1 + P - 1) % P + 1) % P = (r.1 + P - 1 + 1) % P := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show r.1 + P - 1 + 1 = r.1 + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
    let E : (V × Fin P) → (V × Fin P) → Prop := fun a b => b.1 ∈ h a.1 ∧ b.2 = prevP a.2
    have hwalk_step : ∀ {a b : V × Fin P} {L : ℕ}, WalkPos E a b L →
        b.1 ∈ (hStep h)^[L] [a.1] ∧ (b.2.1 + L) % P = a.2.1 := by
      intro a b L hw
      induction hw with
      | @single a b he =>
        refine ⟨by simpa [hStep] using he.1, ?_⟩
        rw [he.2]
        exact hprevP_add a.2
      | @step a b c L' he _ ih =>
        refine ⟨?_, ?_⟩
        · rw [Nat.add_comm L' 1]
          exact mem_hStep_iter_trans (by simpa [hStep] using he.1) ih.1
        · have hmod := ih.2
          rw [he.2] at hmod
          have h1 : (c.2.1 + (L' + 1)) % P = ((c.2.1 + L') % P + 1) % P := by
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [Nat.add_assoc]
          rw [h1, hmod]
          exact hprevP_add a.2
    let GoodAnc : V → ℕ → Finset (V × Fin P) := fun x k =>
      Finset.univ.filter fun p =>
        ∃ ku, k < ku ∧ ku ≤ n ∧ p.1 ∈ (hStep h)^[n - ku] w₀ ∧ IsSplit p.1 ku ∧
          ku % P = p.2.1 ∧ ∃ L, WalkPos E p (x, ⟨k % P, Nat.mod_lt _ (by omega)⟩) L
    have hno_self : ∀ x k, k ≤ n → x ∈ (hStep h)^[n - k] w₀ → IsSplit x k →
        (x, ⟨k % P, Nat.mod_lt _ (by omega)⟩) ∉ GoodAnc x k := by
      intro x k hkn hx hsp hmem
      have hk_gt_K : K < k := by
        by_contra hle; exact hnoK k hsp.1 (by omega) hkn x hx hsp
      rcases (Finset.mem_filter.1 hmem).2 with ⟨ku, hku_gt, hku_le, hxu, hspu, hkumod, L0, hw0⟩
      rcases exists_short_cycle ⟨L0, hw0⟩ with ⟨L, hL1, hLcard, hwL⟩
      have hcard : Fintype.card (V × Fin P) = Fintype.card V * P := by simp
      rw [hcard] at hLcard
      rcases hwalk_step hwL with ⟨hxcyc, hLmod⟩
      have hP_dvd : P ∣ L := by
        have hlt1 : k % P < P := Nat.mod_lt _ (by omega)
        have hlt2 : L % P < P := Nat.mod_lt _ (by omega)
        have hmod_sum : (k % P + L % P) % P = k % P := by
          have h0 := Nat.add_mod (k % P) L P
          rw [Nat.mod_mod] at h0
          rw [← h0, hLmod]
        have hL0 : L % P = 0 := by
          by_cases hlt : k % P + L % P < P
          · rw [Nat.mod_eq_of_lt hlt] at hmod_sum; omega
          · have hsub : (k % P + L % P) % P = k % P + L % P - P := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod_sum; omega
        exact Nat.dvd_of_mod_eq_zero hL0
      rcases hP_dvd with ⟨c, rfl⟩
      have hc1 : 1 ≤ c := by
        rcases c with _ | c
        · simp at hL1
        · omega
      let r : ℕ := (k - (μ + 1)) / (P * c)
      let k' : ℕ := k - r * (P * c)
      have hr_le : r * (P * c) ≤ k - (μ + 1) := by
        rw [mul_comm]; exact Nat.mul_div_le (k - (μ + 1)) (P * c)
      have hk'_lo : μ + 1 ≤ k' := by dsimp only [k']; omega
      have hk'_hi : k' ≤ K := by
        have hrem : (k - (μ + 1)) % (P * c) < P * c := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod (k - (μ + 1)) (P * c)
        dsimp only [k', r]
        rw [mul_comm] at hdm
        omega
      have hk'_eq : k' + (r * c) * P = k := by
        have : r * (P * c) = (r * c) * P := by ring
        dsimp only [k']; omega
      have hxk' : x ∈ (hStep h)^[n - k'] w₀ := by
        have hsub : n - k' = (n - k) + r * (P * c) := by dsimp only [k']; omega
        rw [hsub]
        exact mem_hStep_iter_trans hx (mem_hStep_iter_mul hxcyc r)
      have hspk' : IsSplit x k' := by
        have h := (hsplit_per x k' (r * c) hk'_lo).1
        rw [hk'_eq] at h
        exact h hsp
      exact hnoK k' (by omega) hk'_hi (by omega) x hxk' hspk'
    have hanc_sub : ∀ x k y, k + 1 ≤ n → y ∈ h x → GoodAnc x (k + 1) ⊆ GoodAnc y k := by
      intro x k y _ hy p hp
      rcases (Finset.mem_filter.1 hp).2 with ⟨ku, hku_gt, hku_le, hpu, hspu, hkumod, L, hw⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ku, by omega, hku_le, hpu, hspu, hkumod,
        L + 1, walkPos_trans hw (WalkPos.single ⟨hy, (hprevP_mod k).symm⟩)⟩
    have hanc_ins : ∀ x k y, k + 1 ≤ n → x ∈ (hStep h)^[n - (k + 1)] w₀ → IsSplit x (k + 1) →
        y ∈ h x → (x, ⟨(k + 1) % P, Nat.mod_lt _ (by omega)⟩) ∈ GoodAnc y k := by
      intro x k y hkn hx hsp hy
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, k + 1, by omega, hkn, hx, hsp, rfl, 1,
        WalkPos.single ⟨hy, (hprevP_mod k).symm⟩⟩
    have hbound : ∀ k, k ≤ n → ∀ x ∈ (hStep h)^[n - k] w₀,
        bCount x k ≤ M ^ (Fintype.card V * P - (GoodAnc x k).card) := by
      intro k
      induction k with
      | zero =>
        intro _ x hx
        have hlt2 := hno0 x hx
        have h1 : 1 ≤ M ^ (Fintype.card V * P - (GoodAnc x 0).card) :=
          Nat.one_le_pow _ M hM_pos
        omega
      | succ k ih =>
        intro hkn x hx
        rw [hbCount_succ]
        by_cases hsp : IsSplit x (k + 1)
        · have hnot : (x, ⟨(k + 1) % P, Nat.mod_lt _ (by omega)⟩) ∉ GoodAnc x (k + 1) :=
            hno_self x (k + 1) hkn hx hsp
          have hcard_lt : (GoodAnc x (k + 1)).card < Fintype.card V * P := by
            have hlt : (GoodAnc x (k + 1)).card < (Finset.univ : Finset (V × Fin P)).card :=
              Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun hu =>
                hnot (hu.symm ▸ Finset.mem_univ _))
            simpa using hlt
          let rem := Fintype.card V * P - (GoodAnc x (k + 1)).card
          have hrem_pos : 1 ≤ rem := by dsimp only [rem]; omega
          have hchild : ∀ y ∈ h x, bCount y k ≤ M ^ (rem - 1) := by
            intro y hy
            have hy_mem : y ∈ (hStep h)^[n - k] w₀ := by
              have hsub : n - k = (n - (k + 1)) + 1 := by omega
              rw [hsub]
              exact mem_hStep_iter_trans hx (by simpa [hStep] using hy)
            have hle_ih := ih (by omega) y hy_mem
            have hcard_inc : (GoodAnc x (k + 1)).card + 1 ≤ (GoodAnc y k).card := by
              have hsub : insert (x, ⟨(k + 1) % P, Nat.mod_lt _ (by omega)⟩) (GoodAnc x (k + 1)) ⊆
                  GoodAnc y k :=
                Finset.insert_subset (hanc_ins x k y hkn hx hsp hy) (hanc_sub x k y hkn hy)
              have := Finset.card_le_card hsub
              rwa [Finset.card_insert_of_notMem hnot] at this
            exact le_trans hle_ih (Nat.pow_le_pow_right hM_pos (by dsimp only [rem]; omega))
          have hsum_le : ((h x).map (fun y => bCount y k)).sum ≤ (h x).length * M ^ (rem - 1) := by
            have hgen : ∀ l : List V, (∀ y ∈ l, bCount y k ≤ M ^ (rem - 1)) →
                (l.map (fun y => bCount y k)).sum ≤ l.length * M ^ (rem - 1) := by
              intro l hl
              induction l with
              | nil => simp
              | cons y ys ihl =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                have h1 := hl y List.mem_cons_self
                have h2 := ihl (fun z hz => hl z (List.mem_cons_of_mem _ hz))
                omega
            exact hgen (h x) hchild
          calc ((h x).map (fun y => bCount y k)).sum
              ≤ (h x).length * M ^ (rem - 1) := hsum_le
            _ ≤ M * M ^ (rem - 1) := Nat.mul_le_mul_right _ (hM x)
            _ = M ^ rem := by
              conv_rhs => rw [show rem = (rem - 1) + 1 by omega, pow_succ']
        · have hcp_le : (h x).countP (fun y => decide (y ∈ Bset k)) ≤ 1 := by
            dsimp only [IsSplit] at hsp
            push Not at hsp
            have hlt2 := hsp (Nat.succ_pos k)
            simp only [Nat.add_sub_cancel] at hlt2
            omega
          have hchild : ∀ y ∈ h x,
              bCount y k ≤ M ^ (Fintype.card V * P - (GoodAnc x (k + 1)).card) := by
            intro y hy
            have hy_mem : y ∈ (hStep h)^[n - k] w₀ := by
              have hsub : n - k = (n - (k + 1)) + 1 := by omega
              rw [hsub]
              exact mem_hStep_iter_trans hx (by simpa [hStep] using hy)
            have hle_ih := ih (by omega) y hy_mem
            have hcard_le : (GoodAnc x (k + 1)).card ≤ (GoodAnc y k).card :=
              Finset.card_le_card (hanc_sub x k y hkn hy)
            exact le_trans hle_ih (Nat.pow_le_pow_right hM_pos (by omega))
          have hsum_le : ∀ l : List V, l.countP (fun y => decide (y ∈ Bset k)) ≤ 1 →
              (∀ y ∈ l, bCount y k ≤ M ^ (Fintype.card V * P - (GoodAnc x (k + 1)).card)) →
              (l.map (fun y => bCount y k)).sum ≤
                M ^ (Fintype.card V * P - (GoodAnc x (k + 1)).card) := by
            intro l hcp hl
            induction l with
            | nil => simp
            | cons y ys ihl =>
              simp only [List.countP_cons, List.map_cons, List.sum_cons] at hcp ⊢
              by_cases hy : y ∈ Bset k
              · simp only [hy, decide_true, ↓reduceIte] at hcp
                have hcp0 : ys.countP (fun z => decide (z ∈ Bset k)) = 0 := by omega
                have hys0 : (ys.map (fun z => bCount z k)).sum = 0 :=
                  List.sum_eq_zero fun v hv => by
                    rcases List.mem_map.1 hv with ⟨z, hz, rfl⟩
                    have hnot : z ∉ Bset k := by
                      intro hmem
                      have := (List.countP_pos_iff (p := fun w => decide (w ∈ Bset k))).2
                        ⟨z, hz, by simpa using hmem⟩
                      omega
                    have hlt : ¬ (1 ≤ bCount z k) := fun h1 =>
                      hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
                    omega
                rw [hys0, Nat.add_zero]
                exact hl y List.mem_cons_self
              · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcp
                have hy0 : bCount y k = 0 := by
                  have hlt : ¬ (1 ≤ bCount y k) := fun h1 =>
                    hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
                  omega
                rw [hy0, Nat.zero_add]
                exact ihl hcp (fun z hz => hl z (List.mem_cons_of_mem _ hz))
          exact hsum_le (h x) hcp_le hchild
    have hm_count : m = (w₀.map (fun v => bCount v n)).sum := by
      rw [← abSqWord_count_b m, ← hm, hStep_iter_flatMap]
      have hcount_flat : ∀ l : List V,
          ((l.flatMap fun x => (hStep h)^[n] [x]).flatMap τ).count AB.b =
            (l.map fun v => bCount v n).sum := by
        intro l
        induction l with
        | nil => simp
        | cons v vs ihw =>
          simp only [List.flatMap_cons, List.flatMap_append, List.count_append, List.map_cons,
            List.sum_cons]
          rw [ihw]
      exact hcount_flat w₀
    have hm_le' : m ≤ w₀.length * M ^ (Fintype.card V * P) := by
      rw [hm_count]
      have hgen : ∀ l : List V, (∀ v ∈ l, bCount v n ≤ M ^ (Fintype.card V * P)) →
          (l.map (fun v => bCount v n)).sum ≤ l.length * M ^ (Fintype.card V * P) := by
        intro l hl
        induction l with
        | nil => simp
        | cons v vs ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hl v List.mem_cons_self
          have h2 := ihl (fun z hz => hl z (List.mem_cons_of_mem _ hz))
          omega
      refine hgen w₀ (fun v hv => ?_)
      have h1 := hbound n le_rfl v (by simpa using hv)
      exact le_trans h1 (Nat.pow_le_pow_right hM_pos (Nat.sub_le _ _))
    exact le_trans hm_le' (le_max_right _ _)

end Papers.arxiv_2301_09234

end
