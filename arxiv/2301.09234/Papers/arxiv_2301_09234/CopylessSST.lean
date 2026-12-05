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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup

/-!
# Copyless Substitutions, Finite Ramsey Lemma, and Idempotent Pumping

This module provides the finite-combinatorial engine behind Rozoy's pumping lemma for output
languages of deterministic two-way finite transducers (`lem:2dftoutpump` in `main.tex`).

## Main definitions

* `Papers.arxiv_2301_09234.pumpWord`: alternating pumped word
  `u₀ v₁^n u₁ ... v_k^n u_k`.
* `Papers.arxiv_2301_09234.Subst`: symbolic string-register substitution `R → List (Δ ⊕ R)`.
* `Papers.arxiv_2301_09234.IsCopyless`: copylessness of a register skeleton `R → List R`.
* `Papers.arxiv_2301_09234.evalSubst`: evaluation of a substitution on register valuations.

## Main results

* `Papers.arxiv_2301_09234.ramsey_triangle`: monochromatic triangle theorem for edge colorings
  of complete graphs into finite color sets.
* `Papers.arxiv_2301_09234.copyless_idempotent_iter`: exact iteration formula for an idempotent
  copyless substitution agreeing with the initial valuation on dead registers, valid for all
  `n : ℕ` (including `n = 0`).
* `Papers.arxiv_2301_09234.evalSymWord_iter_eq_pumpWord`: converting an iterated copyless
  substitution into `pumpWord u v n` with `k = 2 * Fintype.card R`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Alternating pumped words -/

/-- Alternating pumped word `u₀ v₁^n u₁ ⋯ u_{k-1} v_k^n u_k`. -/
@[expose] def pumpWord {Δ : Type*} :
    {k : ℕ} → (Fin (k + 1) → List Δ) → (Fin k → List Δ) → ℕ → List Δ
  | 0, u, _, _ => u 0
  | _ + 1, u, v, n =>
    u 0 ++ (List.replicate n (v 0)).flatten ++
      pumpWord (fun i => u i.succ) (fun i => v i.succ) n

theorem pumpWord_zero {Δ : Type*} (u : Fin 1 → List Δ) (v : Fin 0 → List Δ) (n : ℕ) :
    pumpWord u v n = u 0 := rfl

theorem pumpWord_succ {Δ : Type*} {k : ℕ} (u : Fin (k + 2) → List Δ) (v : Fin (k + 1) → List Δ)
    (n : ℕ) :
    pumpWord u v n = u 0 ++ (List.replicate n (v 0)).flatten ++
      pumpWord (fun i => u i.succ) (fun i => v i.succ) n := rfl

theorem pumpWord_length {Δ : Type*} :
    ∀ {k : ℕ} (u : Fin (k + 1) → List Δ) (v : Fin k → List Δ) (n : ℕ),
      (pumpWord u v n).length =
        (∑ i : Fin (k + 1), (u i).length) + n * (∑ i : Fin k, (v i).length)
  | 0, u, _, _ => by simp [pumpWord]
  | k + 1, u, v, n => by
    simp only [pumpWord, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul, pumpWord_length, Fin.sum_univ_succ]
    ring

theorem pumpWord_eq_of_v_nil {Δ : Type*} :
    ∀ {k : ℕ} (u : Fin (k + 1) → List Δ) (v : Fin k → List Δ)
      (_ : ∀ i, v i = []) (n m : ℕ),
      pumpWord u v n = pumpWord u v m
  | 0, _, _, _, _, _ => rfl
  | k + 1, u, v, hv, n, m => by
    simp only [pumpWord, hv 0, List.flatten_replicate_nil, List.append_nil]
    rw [pumpWord_eq_of_v_nil (fun i => u i.succ) (fun i => v i.succ) (fun i => hv i.succ) n m]

/-! ## Finite Ramsey lemma for monochromatic triangles -/

/-- Explicit Ramsey threshold guaranteeing a monochromatic triangle in `m`-colored `K_{N+1}`. -/
@[expose] def ramseyNum : ℕ → ℕ
  | 0 => 1
  | m + 1 => (m + 1) * ramseyNum m + 2

private theorem pigeonhole_fin {m B : ℕ} (_hm : 0 < m) (f : Fin (m * B + 1) → Fin m) :
    ∃ c : Fin m, B + 1 ≤ (Finset.univ.filter (fun i => f i = c)).card := by
  by_contra h
  push Not at h
  have hsum : (Finset.univ : Finset (Fin (m * B + 1))).card =
      ∑ c : Fin m, (Finset.univ.filter (fun i => f i = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hle : ∑ c : Fin m, (Finset.univ.filter (fun i => f i = c)).card ≤
      ∑ _c : Fin m, B :=
    Finset.sum_le_sum (fun c _ => Nat.le_of_lt_succ (h c))
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at hsum hle
  omega

/-- Every coloring of pairs `(i, j)` (`i < j < ramseyNum m`) in `Fin m` has a monochromatic
triangle `i < j < k` with `col i j = col j k = col i k`. -/
theorem ramsey_triangle_fin :
    ∀ (m : ℕ) (col : ℕ → ℕ → Fin m),
      ∃ i j k, i < j ∧ j < k ∧ k < ramseyNum m ∧ col i j = col j k ∧ col i j = col i k
  | 0, col => (col 0 1).elim0
  | m + 1, col => by
    let B := ramseyNum m
    let f : Fin ((m + 1) * B + 1) → Fin (m + 1) := fun idx => col 0 (idx.1 + 1)
    obtain ⟨c, hc⟩ := pigeonhole_fin (Nat.succ_pos m) f
    let S := (Finset.univ.filter (fun idx : Fin ((m + 1) * B + 1) => f idx = c)).sort (· ≤ ·)
    have hS_len : B + 1 ≤ S.length := by simpa [S] using hc
    have hS_sorted : S.Pairwise (· < ·) := by
      have hs : S.Pairwise (· ≤ ·) := Finset.pairwise_sort
        (Finset.univ.filter (fun idx : Fin ((m + 1) * B + 1) => f idx = c)) (· ≤ ·)
      have hnd : S.Pairwise (· ≠ ·) := Finset.sort_nodup
        (Finset.univ.filter (fun idx : Fin ((m + 1) * B + 1) => f idx = c)) (· ≤ ·)
      exact (List.pairwise_and_iff.2 ⟨hs, hnd⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have hS_get_lt : ∀ {a b : ℕ} (ha : a < S.length) (hb : b < S.length),
        a < b → S[a].1 < S[b].1 := fun ha hb hab =>
      (List.pairwise_iff_getElem.1 hS_sorted) _ _ ha hb hab
    have hS_mem : ∀ {a : ℕ} (ha : a < S.length), col 0 (S[a].1 + 1) = c := by
      intro a ha
      have hmem : S[a] ∈ Finset.univ.filter (fun idx : Fin ((m + 1) * B + 1) => f idx = c) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem ha
      simpa [f] using (Finset.mem_filter.1 hmem).2
    by_cases hhit : ∃ (a b : ℕ) (ha : a < S.length) (hb : b < S.length),
        a < b ∧ col (S[a].1 + 1) (S[b].1 + 1) = c
    · rcases hhit with ⟨a, b, ha, hb, hab, hcol⟩
      refine ⟨0, S[a].1 + 1, S[b].1 + 1, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
      · exact Nat.add_lt_add_right (hS_get_lt ha hb hab) 1
      · have hsb := S[b].2; simp only [ramseyNum, B] at hsb ⊢; omega
      · rw [hS_mem ha, hcol]
      · rw [hS_mem ha, hS_mem hb]
    · push Not at hhit
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm' : m = 0 := by omega
        subst hm'
        have hB : B = 1 := rfl
        exact hhit 0 1 (by omega) (by omega) (by omega) (Fin.ext (by omega))
      let dropC (x : Fin (m + 1)) : Fin m :=
        if h : x.1 < c.1 then ⟨x.1, by have := c.2; omega⟩
        else if h2 : x.1 - 1 < m then ⟨x.1 - 1, h2⟩
        else ⟨0, hm_pos⟩
      have hdrop_inj : ∀ {x y : Fin (m + 1)}, x ≠ c → y ≠ c → dropC x = dropC y → x = y := by
        intro x y hx hy hxy
        have hxv : x.1 ≠ c.1 := fun h => hx (Fin.ext h)
        have hyv : y.1 ≠ c.1 := fun h => hy (Fin.ext h)
        dsimp only [dropC] at hxy
        by_cases h1 : x.1 < c.1 <;> by_cases h2 : y.1 < c.1
        · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hxy; exact Fin.ext hxy
        · have hy2 : y.1 - 1 < m := by have := y.2; omega
          simp only [h1, h2, hy2, ↓reduceDIte, Fin.mk.injEq] at hxy; omega
        · have hx2 : x.1 - 1 < m := by have := x.2; omega
          simp only [h1, h2, hx2, ↓reduceDIte, Fin.mk.injEq] at hxy; omega
        · have hx2 : x.1 - 1 < m := by have := x.2; omega
          have hy2 : y.1 - 1 < m := by have := y.2; omega
          simp only [h1, h2, hx2, hy2, ↓reduceDIte, Fin.mk.injEq] at hxy
          exact Fin.ext (by omega)
      let pos (a : ℕ) : ℕ := if ha : a < S.length then S[a].1 + 1 else 0
      let col' (a b : ℕ) : Fin m := dropC (col (pos a) (pos b))
      obtain ⟨a, b, d, hab, hbd, hdB, h1, h2⟩ := ramsey_triangle_fin m col'
      have haS : a < S.length := by omega
      have hbS : b < S.length := by omega
      have hdS : d < S.length := by omega
      have hpa : pos a = S[a].1 + 1 := by simp [pos, haS]
      have hpb : pos b = S[b].1 + 1 := by simp [pos, hbS]
      have hpd : pos d = S[d].1 + 1 := by simp [pos, hdS]
      have hne_ab : col (pos a) (pos b) ≠ c := by rw [hpa, hpb]; exact hhit a b haS hbS hab
      have hne_bd : col (pos b) (pos d) ≠ c := by rw [hpb, hpd]; exact hhit b d hbS hdS hbd
      have hne_ad : col (pos a) (pos d) ≠ c := by
        rw [hpa, hpd]; exact hhit a d haS hdS (lt_trans hab hbd)
      refine ⟨pos a, pos b, pos d, ?_, ?_, ?_, hdrop_inj hne_ab hne_bd h1,
        hdrop_inj hne_ab hne_ad h2⟩
      · rw [hpa, hpb]; exact Nat.add_lt_add_right (hS_get_lt haS hbS hab) 1
      · rw [hpb, hpd]; exact Nat.add_lt_add_right (hS_get_lt hbS hdS hbd) 1
      · rw [hpd]; have hsd := S[d].2; simp only [ramseyNum, B] at hsd ⊢; omega

/-- Monochromatic triangle theorem for edge colorings into any finite type `α`. -/
theorem ramsey_triangle {α : Type*} [Fintype α] (col : ℕ → ℕ → α) :
    ∃ i j k, i < j ∧ j < k ∧ k < ramseyNum (Fintype.card α) ∧
      col i j = col j k ∧ col i j = col i k := by
  let e := Fintype.equivFin α
  obtain ⟨i, j, k, hij, hjk, hk, h1, h2⟩ :=
    ramsey_triangle_fin (Fintype.card α) (fun a b => e (col a b))
  exact ⟨i, j, k, hij, hjk, hk, e.injective h1, e.injective h2⟩

/-! ## Copyless substitutions and register skeletons -/

/-- A symbolic register substitution mapping each register `r : R` to a word over letters `Δ` and
register references `R`. -/
abbrev Subst (R Δ : Type*) := R → List (Δ ⊕ R)

/-- A register skeleton forgetting output letters and keeping only register references. -/
abbrev Skel (R : Type*) := R → List R

/-- Extract the register skeleton of a symbolic substitution. -/
@[expose] def substSkel {R Δ : Type*} (U : Subst R Δ) (r : R) : List R :=
  (U r).filterMap fun
    | .inl _ => none
    | .inr x => some x

theorem substSkel_eq {R Δ : Type*} (U : Subst R Δ) (r : R) :
    substSkel U r = (U r).filterMap (fun | .inl _ => none | .inr x => some x) := rfl

/-- A register skeleton `S` is *copyless* if each register occurs at most once across all right-hand
sides `S r` combined. -/
@[expose] def IsCopyless {R : Type*} (S : Skel R) : Prop :=
  (∀ r, (S r).Nodup) ∧ (∀ r₁ r₂ x, x ∈ S r₁ → x ∈ S r₂ → r₁ = r₂)

instance instDecidableIsCopyless {R : Type*} [Fintype R] [DecidableEq R] (S : Skel R) :
    Decidable (IsCopyless S) := by
  unfold IsCopyless
  infer_instance

/-- Identity skeleton. -/
@[expose] def idSkel {R : Type*} : Skel R := fun r => [r]

/-- Composition of skeletons (`compSkel S₂ S₁` applies `S₁` first, then `S₂`). -/
@[expose] def compSkel {R : Type*} (S₂ S₁ : Skel R) : Skel R :=
  fun r => (S₂ r).flatMap S₁

theorem compSkel_eq {R : Type*} (S₂ S₁ : Skel R) (r : R) :
    compSkel S₂ S₁ r = (S₂ r).flatMap S₁ := rfl

theorem isCopyless_idSkel {R : Type*} : IsCopyless (idSkel (R := R)) := by
  refine ⟨fun _ => List.nodup_singleton _, fun r₁ r₂ x h1 h2 => ?_⟩
  simp only [idSkel, List.mem_singleton] at h1 h2
  exact h1.symm.trans h2

theorem isCopyless_compSkel {R : Type*} {S₂ S₁ : Skel R}
    (h₂ : IsCopyless S₂) (h₁ : IsCopyless S₁) : IsCopyless (compSkel S₂ S₁) := by
  refine ⟨fun r => ?_, fun r₁ r₂ x hx1 hx2 => ?_⟩
  · rw [compSkel, List.nodup_flatMap]
    refine ⟨fun a _ => h₁.1 a, ?_⟩
    exact (h₂.1 r).imp fun {a b} hab => List.disjoint_left.2 fun x hxa hxb =>
      hab (h₁.2 a b x hxa hxb)
  · simp only [compSkel, List.mem_flatMap] at hx1 hx2
    rcases hx1 with ⟨a₁, ha₁, hx1⟩
    rcases hx2 with ⟨a₂, ha₂, hx2⟩
    have ha : a₁ = a₂ := h₁.2 a₁ a₂ x hx1 hx2
    subst ha
    exact h₂.2 r₁ r₂ a₁ ha₁ ha₂

theorem compSkel_assoc {R : Type*} (S₃ S₂ S₁ : Skel R) :
    compSkel (compSkel S₃ S₂) S₁ = compSkel S₃ (compSkel S₂ S₁) := by
  funext r
  simp only [compSkel, List.flatMap_assoc]; rfl

/-- Evaluate a single symbolic word `t : List (Δ ⊕ R)` under register valuation `vals`. -/
@[expose] def evalSymWord {R Δ : Type*} (t : List (Δ ⊕ R)) (vals : R → List Δ) : List Δ :=
  t.flatMap fun
    | .inl c => [c]
    | .inr r => vals r

theorem evalSymWord_eq_flatMap {R Δ : Type*} (t : List (Δ ⊕ R)) (vals : R → List Δ) :
    evalSymWord t vals = t.flatMap (fun | .inl c => [c] | .inr r => vals r) := rfl

/-- Evaluate a symbolic substitution `U` on register valuation `vals`. -/
@[expose] def evalSubst {R Δ : Type*} (U : Subst R Δ) (vals : R → List Δ) : R → List Δ :=
  fun r => evalSymWord (U r) vals

theorem evalSubst_eq {R Δ : Type*} (U : Subst R Δ) (vals : R → List Δ) (r : R) :
    evalSubst U vals r = evalSymWord (U r) vals := rfl

/-- Identity symbolic substitution. -/
@[expose] def idSubst {R Δ : Type*} : Subst R Δ := fun r => [.inr r]

/-- Composition of symbolic substitutions (`compSubst U₂ U₁` applies `U₁` first, then `U₂`). -/
@[expose] def compSubst {R Δ : Type*} (U₂ U₁ : Subst R Δ) : Subst R Δ :=
  fun r => (U₂ r).flatMap fun
    | .inl c => [.inl c]
    | .inr x => U₁ x

@[simp] theorem evalSymWord_nil {R Δ : Type*} (vals : R → List Δ) :
    evalSymWord ([] : List (Δ ⊕ R)) vals = [] := rfl

@[simp] theorem evalSymWord_append {R Δ : Type*} (t₁ t₂ : List (Δ ⊕ R)) (vals : R → List Δ) :
    evalSymWord (t₁ ++ t₂) vals = evalSymWord t₁ vals ++ evalSymWord t₂ vals :=
  List.flatMap_append

theorem evalSubst_id {R Δ : Type*} (vals : R → List Δ) :
    evalSubst (idSubst (R := R) (Δ := Δ)) vals = vals := by
  funext r; simp [evalSubst, evalSymWord, idSubst]

theorem compSubst_id_right {R Δ : Type*} (U : Subst R Δ) :
    compSubst U idSubst = U := by
  funext r; dsimp only [compSubst, idSubst]
  induction (U r) with
  | nil => rfl
  | cons a as ih => cases a <;> simp [ih]

theorem compSubst_id_left {R Δ : Type*} (U : Subst R Δ) :
    compSubst idSubst U = U := by
  funext r; simp [compSubst, idSubst]

theorem compSubst_assoc {R Δ : Type*} (U₃ U₂ U₁ : Subst R Δ) :
    compSubst (compSubst U₃ U₂) U₁ = compSubst U₃ (compSubst U₂ U₁) := by
  funext r; simp only [compSubst, List.flatMap_assoc]
  refine List.flatMap_congr fun a _ => ?_
  cases a <;> rfl

theorem evalSubst_comp {R Δ : Type*} (U₂ U₁ : Subst R Δ) (vals : R → List Δ) :
    evalSubst (compSubst U₂ U₁) vals = evalSubst U₂ (evalSubst U₁ vals) := by
  funext r
  simp only [evalSubst, evalSymWord, compSubst, List.flatMap_assoc]
  congr 1; funext x
  cases x <;> simp

theorem substSkel_id {R Δ : Type*} : substSkel (idSubst (R := R) (Δ := Δ)) = idSkel := by
  funext r; rfl

theorem substSkel_comp {R Δ : Type*} (U₂ U₁ : Subst R Δ) :
    substSkel (compSubst U₂ U₁) = compSkel (substSkel U₂) (substSkel U₁) := by
  funext r
  simp only [substSkel, compSubst, compSkel]
  induction U₂ r with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl c => simp [ih]
    | inr y => simp [List.filterMap_append, ih, substSkel]

/-- The set of copyless skeletons on a finite register set `R` is finite. -/
theorem finite_copyless_skel (R : Type*) [Finite R] :
    Finite { S : Skel R // IsCopyless S } := by
  classical
  have := Fintype.ofFinite R
  let f : { S : Skel R // IsCopyless S } → (R → Fin (Fintype.card R) → Option R) :=
    fun S r i => (S.1 r)[i.1]?
  refine Finite.of_injective f fun S₁ S₂ h => Subtype.ext (funext fun r => ?_)
  have h1 : (S₁.1 r).length ≤ Fintype.card R := List.Nodup.length_le_card (S₁.2.1 r)
  have h2 : (S₂.1 r).length ≤ Fintype.card R := List.Nodup.length_le_card (S₂.2.1 r)
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < Fintype.card R
  · exact congrFun (congrFun h r) ⟨i, hi⟩
  · have hn1 : (S₁.1 r)[i]? = none := List.getElem?_eq_none (by omega)
    have hn2 : (S₂.1 r)[i]? = none := List.getElem?_eq_none (by omega)
    rw [hn1, hn2]

/-- Number of persistent registers (`r ∈ S r`) of a skeleton `S`. -/
@[expose] def persistentRank {R : Type*} [Fintype R] [DecidableEq R] (S : Skel R) : ℕ :=
  (Finset.univ.filter (fun r => r ∈ S r)).card

theorem persistentRank_le {R : Type*} [Fintype R] [DecidableEq R] (S : Skel R) :
    persistentRank S ≤ Fintype.card R :=
  (Finset.card_filter_le _ _).trans (by simp)

/-! ## Classification and iteration of idempotent copyless substitutions -/

/-- Exact structure of an idempotent copyless skeleton: every nonempty row `S j` contains `j`,
and every other register `x ∈ S j` (`x ≠ j`) is dead (`S x = []`). -/
theorem copyless_idempotent_spec {R : Type*} {S : Skel R}
    (hcop : IsCopyless S) (hidem : compSkel S S = S) :
    (∀ j, S j ≠ [] → j ∈ S j) ∧
    (∀ j x, x ∈ S j → x ≠ j → S x = []) := by
  have hmem_self : ∀ j, S j ≠ [] → j ∈ S j := by
    intro j hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (S j) hne
    have hx' : x ∈ compSkel S S j := by rw [hidem]; exact hx
    simp only [compSkel, List.mem_flatMap] at hx'
    rcases hx' with ⟨r', hr', hxr'⟩
    have heq : r' = j := hcop.2 r' j x hxr' hx
    rwa [heq] at hr'
  refine ⟨hmem_self, fun j x hxj hne => ?_⟩
  by_contra hxne
  obtain ⟨y, hyx⟩ := List.exists_mem_of_ne_nil (S x) hxne
  have hyj : y ∈ S j := by
    rw [← hidem]; exact List.mem_flatMap.2 ⟨x, hxj, hyx⟩
  exact hne (hcop.2 x j y hyx hyj)

/-- If `U r` mentions no registers (`substSkel U r = []`), its evaluation is independent of the
register valuation. -/
theorem evalSymWord_congr_dead {R Δ : Type*} {t : List (Δ ⊕ R)} {v₁ v₂ : R → List Δ}
    (h : ∀ x, Sum.inr x ∈ t → v₁ x = v₂ x) :
    evalSymWord t v₁ = evalSymWord t v₂ := by
  induction t with
  | nil => rfl
  | cons a ts ih =>
    have hts := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases a with
    | inl c =>
      simp only [evalSymWord, List.flatMap_cons, List.singleton_append] at hts ⊢
      exact congrArg (c :: ·) hts
    | inr x =>
      simp only [evalSymWord, List.flatMap_cons] at hts ⊢
      rw [h x List.mem_cons_self, hts]

private theorem mem_substSkel_iff {R Δ : Type*} (U : Subst R Δ) (r x : R) :
    x ∈ substSkel U r ↔ Sum.inr x ∈ U r := by
  simp only [substSkel, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hsome⟩
    cases a with
    | inl _ => cases hsome
    | inr y => cases hsome; exact ha
  · intro hx; exact ⟨.inr x, hx, rfl⟩

/-- Exact iteration formula for an idempotent copyless substitution `U` starting from a valuation
`vals` that already matches `U` on all dead registers:
every dead register stays constant `vals r`, and every persistent register `r` evolves as
`(α r)^n ++ vals r ++ (β r)^n` for ALL `n : ℕ` (including `n = 0`). -/
theorem copyless_idempotent_iter {R Δ : Type*}
    (U : Subst R Δ) (vals : R → List Δ)
    (hcop : IsCopyless (substSkel U))
    (hidem : compSkel (substSkel U) (substSkel U) = substSkel U)
    (hdead : ∀ r, substSkel U r = [] → evalSubst U vals r = vals r) :
    ∃ (α β : R → List Δ),
      (∀ r, substSkel U r = [] → α r = [] ∧ β r = []) ∧
      (∀ (n : ℕ) (r : R),
        (evalSubst U)^[n] vals r =
          (List.replicate n (α r)).flatten ++ vals r ++ (List.replicate n (β r)).flatten) := by
  classical
  obtain ⟨hself, hother⟩ := copyless_idempotent_spec hcop hidem
  have hsplit : ∀ r, substSkel U r ≠ [] →
      ∃ L M : List (Δ ⊕ R), U r = L ++ [.inr r] ++ M ∧
        (∀ x, Sum.inr x ∈ L → substSkel U x = []) ∧
        (∀ x, Sum.inr x ∈ M → substSkel U x = []) := by
    intro r hne
    have hmem : Sum.inr r ∈ U r := (mem_substSkel_iff U r r).1 (hself r hne)
    obtain ⟨L, M, hLM⟩ := List.append_of_mem hmem
    refine ⟨L, M, by simpa [List.append_assoc] using hLM, fun x hx => ?_, fun x hx => ?_⟩
    · have hxr : x ∈ substSkel U r :=
        (mem_substSkel_iff U r x).2 (by rw [hLM]; exact List.mem_append_left _ hx)
      have hxne : x ≠ r := by
        intro heq; subst x
        have hnd := hcop.1 r
        have hsk : substSkel U r = (L.filterMap fun | .inl _ => none | .inr y => some y) ++
            r :: (M.filterMap fun | .inl _ => none | .inr y => some y) := by
          simp only [substSkel, hLM, List.filterMap_append, List.filterMap_cons]
        rw [hsk, List.nodup_append] at hnd
        have hmemL : r ∈ L.filterMap (fun | .inl _ => none | .inr y => some y) :=
          List.mem_filterMap.2 ⟨.inr r, hx, rfl⟩
        exact hnd.2.2 r hmemL r List.mem_cons_self rfl
      exact hother r x hxr hxne
    · have hxr : x ∈ substSkel U r :=
        (mem_substSkel_iff U r x).2 (by
          rw [hLM]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have hxne : x ≠ r := by
        intro heq; subst x
        have hnd := hcop.1 r
        have hsk : substSkel U r = (L.filterMap fun | .inl _ => none | .inr y => some y) ++
            r :: (M.filterMap fun | .inl _ => none | .inr y => some y) := by
          simp only [substSkel, hLM, List.filterMap_append, List.filterMap_cons]
        rw [hsk, List.nodup_append, List.nodup_cons] at hnd
        have hmemM : r ∈ M.filterMap (fun | .inl _ => none | .inr y => some y) :=
          List.mem_filterMap.2 ⟨.inr r, hx, rfl⟩
        exact hnd.2.1.1 hmemM
      exact hother r x hxr hxne
  let α : R → List Δ := fun r =>
    if h : substSkel U r = [] then []
    else evalSymWord (hsplit r h).choose vals
  let β : R → List Δ := fun r =>
    if h : substSkel U r = [] then []
    else evalSymWord (hsplit r h).choose_spec.choose vals
  refine ⟨α, β, fun r hr => by simp [α, β, hr], fun n => ?_⟩
  induction n with
  | zero => intro r; simp
  | succ n ih =>
    intro r
    rw [Function.iterate_succ_apply']
    by_cases hr : substSkel U r = []
    · have hα : α r = [] := by simp [α, hr]
      have hβ : β r = [] := by simp [β, hr]
      simp only [hα, hβ, List.flatten_replicate_nil, List.nil_append, List.append_nil]
      have hcongr : evalSubst U ((evalSubst U)^[n] vals) r = evalSubst U vals r := by
        refine evalSymWord_congr_dead fun x hx => ?_
        have hmem := (mem_substSkel_iff U r x).2 hx
        rw [hr] at hmem; cases hmem
      rw [hcongr, hdead r hr]
    · have hspec := (hsplit r hr).choose_spec.choose_spec
      let L := (hsplit r hr).choose
      let M := (hsplit r hr).choose_spec.choose
      have hUeq : U r = L ++ [.inr r] ++ M := hspec.1
      have hα : α r = evalSymWord L vals := by simp [α, hr, L]
      have hβ : β r = evalSymWord M vals := by simp [β, hr, M]
      have hL_eq : evalSymWord L ((evalSubst U)^[n] vals) = α r := by
        rw [hα]
        refine evalSymWord_congr_dead fun x hx => ?_
        have hxd := hspec.2.1 x hx
        have := ih x
        have hxα : α x = [] := by simp [α, hxd]
        have hxβ : β x = [] := by simp [β, hxd]
        simpa [hxα, hxβ] using this
      have hM_eq : evalSymWord M ((evalSubst U)^[n] vals) = β r := by
        rw [hβ]
        refine evalSymWord_congr_dead fun x hx => ?_
        have hxd := hspec.2.2 x hx
        have := ih x
        have hxα : α x = [] := by simp [α, hxd]
        have hxβ : β x = [] := by simp [β, hxd]
        simpa [hxα, hxβ] using this
      simp only [evalSubst, hUeq, evalSymWord_append, hL_eq, hM_eq]
      have hmid : evalSymWord [.inr r] ((evalSubst U)^[n] vals) = (evalSubst U)^[n] vals r := by
        simp [evalSymWord]
      rw [hmid, ih r, List.replicate_succ, List.flatten_cons]
      have hrep_right : (List.replicate n (β r)).flatten ++ β r =
          (List.replicate (n + 1) (β r)).flatten := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      simp only [List.append_assoc, hrep_right]

/-! ## Converting a symbolic output word over iterated registers into `pumpWord` -/

private theorem pumpWord_pad {Δ : Type*} {k : ℕ} (u : Fin (k + 1) → List Δ) (v : Fin k → List Δ) :
    ∀ (d : ℕ), ∃ (u' : Fin (k + d + 1) → List Δ) (v' : Fin (k + d) → List Δ),
      ∀ n, pumpWord u' v' n = pumpWord u v n := by
  intro d
  induction d with
  | zero => exact ⟨u, v, fun _ => rfl⟩
  | succ d ih =>
    rcases ih with ⟨u', v', huv⟩
    let u'' : Fin (k + d + 1 + 1) → List Δ := fun i =>
      if h : i.1 = 0 then [] else u' ⟨i.1 - 1, by omega⟩
    let v'' : Fin (k + d + 1) → List Δ := fun i =>
      if h : i.1 = 0 then [] else v' ⟨i.1 - 1, by omega⟩
    refine ⟨u'', v'', fun n => ?_⟩
    simp only [pumpWord, u'', v'', Fin.val_zero, ↓reduceDIte, List.flatten_replicate_nil,
      List.nil_append, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact huv n

private theorem pumpWord_cons {Δ : Type*} {m : ℕ} (c : Δ)
    (u : Fin (m + 1) → List Δ) (v : Fin m → List Δ) :
    ∃ u' : Fin (m + 1) → List Δ, ∀ n, c :: pumpWord u v n = pumpWord u' v n := by
  let u' : Fin (m + 1) → List Δ := fun i => if i.1 = 0 then c :: u i else u i
  refine ⟨u', fun n => ?_⟩
  cases m with
  | zero => simp [pumpWord, u']
  | succ m' =>
    simp only [pumpWord, u', Fin.val_zero, ↓reduceIte, List.cons_append]
    congr 1

private theorem evalSymWord_pump_aux {R Δ : Type*} (α β vals : R → List Δ) :
    ∀ (t : List (Δ ⊕ R)) (m : ℕ),
      2 * (t.filterMap fun | .inl _ => none | .inr r => some r).length = m →
      ∃ (u : Fin (m + 1) → List Δ) (v : Fin m → List Δ),
        ∀ n, evalSymWord t (fun r => (List.replicate n (α r)).flatten ++ vals r ++
            (List.replicate n (β r)).flatten) = pumpWord u v n := by
  intro t
  induction t with
  | nil =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm.symm
    subst hm0
    exact ⟨fun _ => [], fun i => i.elim0, fun _ => rfl⟩
  | cons a ts ih =>
    intro m hm
    cases a with
    | inl c =>
      have hm' : 2 * (ts.filterMap fun | .inl _ => none | .inr r => some r).length = m := by
        simpa using hm
      obtain ⟨u, v, huv⟩ := ih m hm'
      obtain ⟨u', hu'⟩ := pumpWord_cons c u v
      refine ⟨u', v, fun n => ?_⟩
      have hstep : evalSymWord (.inl c :: ts) (fun r =>
          (List.replicate n (α r)).flatten ++ vals r ++ (List.replicate n (β r)).flatten) =
          c :: evalSymWord ts (fun r =>
            (List.replicate n (α r)).flatten ++ vals r ++ (List.replicate n (β r)).flatten) := by
        simp [evalSymWord]
      rw [hstep, huv n, hu' n]
    | inr r =>
      let m' := 2 * (ts.filterMap fun | .inl _ => none | .inr x => some x).length
      have hm_eq : m = m' + 2 := by simp [m'] at hm ⊢; omega
      subst hm_eq
      obtain ⟨u, v, huv⟩ := ih m' rfl
      let u0 : Fin (m' + 2 + 1) → List Δ := fun i =>
        if h0 : i.1 = 0 then []
        else if h1 : i.1 = 1 then vals r
        else u ⟨i.1 - 2, by omega⟩
      let v0 : Fin (m' + 2) → List Δ := fun i =>
        if h0 : i.1 = 0 then α r
        else if h1 : i.1 = 1 then β r
        else v ⟨i.1 - 2, by omega⟩
      refine ⟨u0, v0, fun n => ?_⟩
      have hstep : evalSymWord (.inr r :: ts) (fun x =>
          (List.replicate n (α x)).flatten ++ vals x ++ (List.replicate n (β x)).flatten) =
          (List.replicate n (α r)).flatten ++ vals r ++ (List.replicate n (β r)).flatten ++
            evalSymWord ts (fun x =>
              (List.replicate n (α x)).flatten ++ vals x ++ (List.replicate n (β x)).flatten) := by
        simp [evalSymWord, List.append_assoc]
      rw [hstep, huv n]
      simp only [pumpWord, u0, v0, Fin.val_zero, Fin.val_succ, ↓reduceDIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.reduceEqDiff, List.nil_append, List.append_assoc]
      congr 3

/-- Evaluating a copyless output template `t` over iterated registers produces `pumpWord u v n`
with fixed slot count `2 * Fintype.card R`. -/
theorem evalSymWord_iter_eq_pumpWord {R Δ : Type*} [Fintype R]
    (t : List (Δ ⊕ R)) (α β vals : R → List Δ)
    (hnd : (t.filterMap fun | .inl _ => none | .inr r => some r).Nodup) :
    ∃ (u : Fin (2 * Fintype.card R + 1) → List Δ) (v : Fin (2 * Fintype.card R) → List Δ),
      ∀ n, evalSymWord t (fun r => (List.replicate n (α r)).flatten ++ vals r ++
          (List.replicate n (β r)).flatten) = pumpWord u v n := by
  let m := 2 * (t.filterMap fun | .inl _ => none | .inr r => some r).length
  obtain ⟨u, v, huv⟩ := evalSymWord_pump_aux α β vals t m rfl
  have hle : m ≤ 2 * Fintype.card R := by
    have := List.Nodup.length_le_card hnd; omega
  obtain ⟨u', v', huv'⟩ := pumpWord_pad u v (2 * Fintype.card R - m)
  have hcast : m + (2 * Fintype.card R - m) = 2 * Fintype.card R := by omega
  refine ⟨fun i => u' (i.cast (by omega)), fun i => v' (i.cast hcast.symm), fun n => ?_⟩
  rw [huv n, ← huv' n]
  have hcc : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (f : Fin (k₂ + 1) → List Δ) (g : Fin k₂ → List Δ),
      pumpWord f g n = pumpWord (fun i : Fin (k₁ + 1) => f (i.cast (by omega)))
        (fun i : Fin k₁ => g (i.cast hk)) n := by
    rintro k _ rfl f g; rfl
  exact hcc hcast.symm u' v'

end Papers.arxiv_2301_09234
