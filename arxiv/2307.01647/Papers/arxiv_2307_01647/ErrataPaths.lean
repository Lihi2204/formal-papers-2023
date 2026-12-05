module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "The degree and
   codegree threshold for generalized triangle and some trees covering", arXiv:2307.01647,
   https://arxiv.org/abs/2307.01647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01647.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2307_01647.Paths

/-!
# Linear-Path Errata, Sharp Repairs, and Non-Vacuity Witnesses (`arXiv:2307.01647`)

Standard-Lean-axiom refutations and sharp repairs for the linear `k`-path codegree lower bound
(`Obs \ref{lower pk2}` and `Prop \ref{pk2}(i)`, `document.tex:371, 846-865`), together with
standing-hypothesis non-vacuity witnesses on concrete finite hypergraphs and graphs for Ran Gu and
Shuaichao Wang (2023), *The degree and codegree threshold for generalized triangle and some trees
covering* (`arXiv:2307.01647`, `CC BY 4.0`).

## Main declarations

- Linear `k`-path codegree lower bound (`document.tex:371, 846-865`): `constG8_minCodegree_eq`,
  `constG8_hasCovering_linearPath`, `obs_lower_pk2_literal_false`,
  `coveringCodegThreshold_200000_linearPath_10_le_6`, `prop_pk2_i_lower_literal_false`,
  `constG8Repaired_minCodegree_ge`, `constG8Repaired_not_hasCovering`,
  `repaired_coveringCodegThreshold_linearPath_bounds`.
- Standing-hypothesis non-vacuity: `standing_hypotheses_nonvacuous`.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2307_01647

/-! ### 1. Disproof of Literal `Obs` and `Prop` Linear-Path Codegree Lower Bounds -/

section LinearPathErratum

private abbrev V200 := Fin 200000
private lemma card_nh2 {n : ℕ} (H : UniformHypergraph 3 (Fin n)) {x y : Fin n} (h : x ≠ y) :
    #(H.neighborhood {x, y}) = H.codegree {x, y} :=
  H.card_neighborhood_eq_codegree (by omega) (card_pair h)
private lemma mem_nh2 {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {x y c : Fin n} (h : x ≠ y) :
    c ∈ H.neighborhood {x, y} ↔ c ∉ ({x, y} : Finset (Fin n)) ∧
      ({c, x, y} : Finset (Fin n)) ∈ H.edges :=
  mem_neighborhood_iff_insert (by omega) (card_pair h)
private lemma mem_edges_of_nh {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {x y w : Fin n}
    (hxy : x ≠ y) (hw : w ∈ H.neighborhood {x, y}) : ({x, y, w} : Finset (Fin n)) ∈ H.edges := by
  have h := ((mem_nh2 hxy).mp hw).2; rwa [pair_comm y w, insert_comm x w {y}]
private lemma sub1_card_erase {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    #s - 1 ≤ #(s.erase a) := by
  by_cases ha : a ∈ s
  · rw [card_erase_of_mem ha]
  · rw [erase_eq_of_notMem ha]; omega
private lemma constG8Part_minCodegree_eq {n m : ℕ} (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n)
    (hm2 : m + 2 ≤ n) : (constG8Part n m).minCodegree = m := by
  let A := univ.filter fun v : Fin n ↦ v.1 < m; let B := univ.filter fun v : Fin n ↦ m ≤ v.1
  have hA_card : #A = m := (card_bij (fun (j : Fin m) _ ↦ (⟨j.1, by omega⟩ : Fin n))
    (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    (fun v hv ↦ ⟨⟨v.1, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩)).symm.trans (by simp)
  have hB_card : #B = n - m := by rw [show B = univ \ A by ext v; simp [A, B],
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hA_card]
  have hge : m ≤ (constG8Part n m).minCodegree := by
    rw [le_minCodegree_iff (by simp; omega)]; intro S hS
    rcases card_eq_two.mp hS with ⟨a, b, hab, rfl⟩; rw [← card_nh2 _ hab]
    have mem_nh : ∀ {x y c : Fin n}, x ≠ y → c ≠ x → c ≠ y →
        (∃ v ∈ ({x, y, c} : Finset (Fin n)), v.1 < m) →
        (∃ v ∈ ({x, y, c} : Finset (Fin n)), m ≤ v.1) →
        c ∈ (constG8Part n m).neighborhood {x, y} :=
      fun {x y c} hxy hcx hcy ⟨v₁, hv₁, h1⟩ ⟨v₂, hv₂, h2⟩ ↦ by
        have hr : ({x, y, c} : Finset (Fin n)) = {c, x, y} := by ext z; simp; tauto
        exact (mem_nh2 hxy).mpr ⟨by simp [hcx, hcy], mem_constG8Part_edges.mpr ⟨by rw
          [card_insert_of_notMem (by simp [hcx, hcy]), card_pair hxy], ⟨v₁, hr ▸ hv₁, h1⟩,
          ⟨v₂, hr ▸ hv₂, h2⟩⟩⟩
    have hmix : ∀ {x y : Fin n}, x ≠ y → x.1 < m → m ≤ y.1 →
        m ≤ #((constG8Part n m).neighborhood {x, y}) := fun {x y} hxy hx hy ↦ (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]; omega : m ≤ #((univ.erase x).erase y)).trans
      (card_le_card fun c hc ↦ mem_nh hxy (mem_erase.mp (mem_erase.mp hc).2).1
        (mem_erase.mp hc).1 ⟨x, mem_insert_self _ _, hx⟩ ⟨y, by simp, hy⟩)
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · refine (by omega : m ≤ #B).trans (card_le_card fun c hc ↦ ?_); have h := (mem_filter.mp hc).2
      exact mem_nh hab (by rintro rfl; omega) (by rintro rfl; omega)
        ⟨a, mem_insert_self _ _, ha⟩ ⟨c, by simp, h⟩
    · exact hmix hab ha (by omega)
    · simpa [pair_comm] using hmix hab.symm hb (by omega)
    · refine (by omega : m ≤ #A).trans (card_le_card fun c hc ↦ ?_); have h := (mem_filter.mp hc).2
      exact mem_nh hab (by rintro rfl; omega) (by rintro rfl; omega)
        ⟨c, by simp, h⟩ ⟨a, mem_insert_self _ _, by omega⟩
  let a₀ : Fin n := ⟨m, by omega⟩; let b₀ : Fin n := ⟨m + 1, by omega⟩
  have hab₀ : a₀ ≠ b₀ := Fin.ne_of_val_ne (by dsimp [a₀, b₀]; omega)
  have hle : (constG8Part n m).codegree {a₀, b₀} ≤ m := by
    rw [← card_nh2 _ hab₀]; refine (card_le_card (t := A) fun c hc ↦ ?_).trans hA_card.le
    rcases (mem_constG8Part_edges.mp ((mem_nh2 hab₀).mp hc).2).2.1 with ⟨v, hv, hvm⟩
    rcases (by simpa using hv : v = c ∨ v = a₀ ∨ v = b₀) with rfl | rfl | rfl
    exacts [mem_filter.mpr ⟨mem_univ _, hvm⟩, absurd hvm (by dsimp [a₀]; omega),
      absurd hvm (by dsimp [b₀]; omega)]
  exact le_antisymm (((constG8Part n m).minCodegree_le_codegree (card_pair hab₀)).trans hle) hge

/-- For `k ≥ 4` and `n ≥ 2k + 1`, `constG8 n k` has minimum codegree `k - 2` (not `k - 3`). -/
theorem constG8_minCodegree_eq {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (constG8 n k).minCodegree = k - 2 :=
  constG8Part_minCodegree_eq (by omega) (by omega) (by omega)

/-- For `k ≥ 4` and `n ≥ 2k + 1`, `constG8 n k` admits a `linearPath k`-covering. -/
theorem constG8_hasCovering_linearPath {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * k + 1 ≤ n) :
    HasCovering (linearPath k) (constG8 n k) := by
  classical
  let N := 1 + 2 * k
  let aFn : Fin (k - 2) → Fin N := fun i ↦ if _ : i.1 < k / 2 then ⟨4 * i.1 + 2, by omega⟩
    else if _ : i.1 = k / 2 ∧ k % 2 = 1 then ⟨2 * k - 1, by omega⟩
    else ⟨2 * (i.1 - (k + 1) / 2) + 1, by have := i.isLt; omega⟩
  have haFn_inj : Function.Injective aFn := fun i j hij ↦ by
    have hval := congrArg Fin.val hij; have := i.isLt; have := j.isLt
    dsimp only [aFn] at hval; split_ifs at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)
  let As : Finset (Fin N) := univ.image aFn; let Bs : Finset (Fin N) := univ \ As
  have hA_card : #As = k - 2 := (card_image_of_injective _ haFn_inj).trans (by simp)
  have hB_card : #Bs = k + 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hA_card]
    dsimp [N]; omega
  have hA_mod : ∀ x ∈ As, x.1 % 4 ≠ 0 ∧ x.1 ≠ 0 := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨i, _, rfl⟩; have := i.isLt
    dsimp only [aFn]; split_ifs <;> dsimp <;> omega
  let eA : As ≃ Fin (k - 2) := Fintype.equivFinOfCardEq (by simp [hA_card])
  let eB : Bs ≃ Fin (k + 3) := Fintype.equivFinOfCardEq (by simp [hB_card])
  let f₀ : Fin N → Fin n := fun i ↦ if hi : i ∈ As then
    ⟨(eA ⟨i, hi⟩).1, by have := (eA ⟨i, hi⟩).isLt; omega⟩ else
    ⟨(k - 2) + (eB ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩).1,
      by have := (eB ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩).isLt; omega⟩
  have hf0_lt : ∀ i : Fin N, (f₀ i).1 < k - 2 ↔ i ∈ As := fun i ↦ by
    dsimp only [f₀]; split_ifs with hi
    exacts [iff_of_true (eA ⟨i, hi⟩).isLt hi, iff_of_false (by dsimp; omega) hi]
  have hf0_inj : Function.Injective f₀ := fun i j hij ↦ by
    have hval := congrArg Fin.val hij; by_cases hi : i ∈ As <;> by_cases hj : j ∈ As <;>
      simp only [f₀, hi, hj, ↓reduceDIte] at hval
    exacts [congrArg Subtype.val (eA.injective (Fin.ext hval)),
      by have := (eA ⟨i, hi⟩).isLt; omega, by have := (eA ⟨j, hj⟩).isLt; omega,
      congrArg Subtype.val (eB.injective (Fin.ext (Nat.add_left_cancel hval)))]
  have edge_hit_A : ∀ j : Fin k, ∃ i ∈ ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩,
      ⟨2 * j.1 + 2, by omega⟩} : Finset (Fin N)), i ∈ As := fun j ↦ by
    by_cases hj : j.1 / 2 < k / 2
    · refine ⟨aFn ⟨j.1 / 2, by omega⟩, ?_, mem_image_of_mem aFn (mem_univ _)⟩
      simp only [aFn, hj, ↓reduceDIte, mem_insert, mem_singleton, Fin.ext_iff]; omega
    · refine ⟨aFn ⟨k / 2, by omega⟩, ?_, mem_image_of_mem aFn (mem_univ _)⟩; have := j.isLt
      simp only [aFn, show ¬ k / 2 < k / 2 from Nat.lt_irrefl _, show k / 2 = k / 2 ∧ k % 2 = 1
        from ⟨rfl, by omega⟩, and_self, ↓reduceDIte, mem_insert, mem_singleton, Fin.ext_iff]; omega
  have edge_hit_B : ∀ j : Fin k, ∃ i ∈ ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩,
      ⟨2 * j.1 + 2, by omega⟩} : Finset (Fin N)), i ∉ As := fun j ↦
    if h4 : (2 * j.1) % 4 = 0 then ⟨⟨2 * j.1, by omega⟩, by simp, fun hm ↦ (hA_mod _ hm).1 h4⟩
    else ⟨⟨2 * j.1 + 2, by omega⟩, by simp, fun hm ↦ (hA_mod _ hm).1 (by dsimp; omega)⟩
  have cov_swap : ∀ (u₀ : Fin N) (u : Fin n), ((f₀ u₀).1 < k - 2 ↔ u.1 < k - 2) →
      HasCoveringAt (linearPath k) (constG8 n k) u := fun u₀ u hiff ↦ by
    let σ := Equiv.swap u (f₀ u₀)
    have hσ_lt : ∀ w : Fin n, (σ w).1 < k - 2 ↔ w.1 < k - 2 := fun w ↦ by
      by_cases h1 : w = u
      · subst h1; simp [σ, hiff.symm]
      · by_cases h2 : w = f₀ u₀
        · subst h2; simp [σ, hiff]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine hasCoveringAt_iff.mpr ⟨σ ∘ f₀, σ.injective.comp hf0_inj, fun e he ↦ ?_, u₀, by simp [σ]⟩
    rcases mem_linearPath_edges_iff.mp he with ⟨j, rfl⟩
    refine mem_constG8Part_edges.mpr ⟨?_, ?_, ?_⟩
    · rw [card_image_of_injective _ (σ.injective.comp hf0_inj)]
      exact (linearPath k).edge_card _ (mem_linearPath_edges_iff.mpr ⟨j, rfl⟩)
    · rcases edge_hit_A j with ⟨i, hi, hiA⟩
      exact ⟨σ (f₀ i), mem_image_of_mem (σ ∘ f₀) hi, (hσ_lt _).mpr ((hf0_lt i).mpr hiA)⟩
    · rcases edge_hit_B j with ⟨i, hi, hiB⟩; exact ⟨σ (f₀ i), mem_image_of_mem (σ ∘ f₀) hi,
        by have := (hσ_lt (f₀ i)).not.mpr (mt (hf0_lt i).mp hiB); omega⟩
  refine hasCovering_iff.mpr fun u ↦ if hu : u.1 < k - 2 then cov_swap ⟨2, by omega⟩ u
    (iff_of_true ((hf0_lt _).mpr (mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, Fin.ext (by
      simp [aFn, show 0 < k / 2 by omega])⟩)) hu)
    else cov_swap 0 u (iff_of_false (mt (hf0_lt 0).mp fun h ↦ (hA_mod 0 h).2 rfl) hu)

/-- Refutation of the literal Construction 8 observation (`document.tex:849-850`): for `k = 4`,
`n = 10` (`n > 2k + 1`), `constG8 10 4` has `minCodegree = 2 ≠ 1` and admits a `linearPath 4`-
covering. -/
theorem obs_lower_pk2_literal_false :
    ¬ (∀ k n : ℕ, 4 ≤ k → 2 * k + 1 < n →
      (constG8 n k).minCodegree = k - 3 ∨ ¬ HasCovering (linearPath k) (constG8 n k)) := by
  intro h; rcases h 4 10 (by omega) (by omega) with hdeg | hno
  · rw [constG8_minCodegree_eq (by omega) (by omega)] at hdeg; omega
  · exact hno (constG8_hasCovering_linearPath (by omega) (by omega))

private lemma exists_inj_into_finset {V : Type*} (S : Finset V) (m : ℕ) (hm : m ≤ #S) :
    ∃ f : Fin m → V, Function.Injective f ∧ ∀ i : Fin m, f i ∈ S := by
  let e : S ≃ Fin #S := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact ⟨fun i ↦ (e.symm ⟨i.1, lt_of_lt_of_le i.isLt hm⟩).1, fun _ _ h ↦ Fin.ext
    (by simpa using congrArg Fin.val (e.symm.injective (Subtype.ext h))), fun _ ↦ (e.symm _).2⟩
private lemma exists_inj_disjoint_mem {V : Type*} :
    ∀ (k : ℕ) (A : Fin k → Finset V) (F₀ : Finset V), (∀ j : Fin k, #F₀ + j.1 < #(A j)) →
      ∃ w : Fin k → V, Function.Injective w ∧ (∀ j : Fin k, w j ∉ F₀) ∧ ∀ j : Fin k, w j ∈ A j
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1, A, F₀, hA => by
    classical
    rcases exists_inj_disjoint_mem k (fun j ↦ A j.castSucc) F₀ (fun j ↦ hA j.castSucc) with
      ⟨w', hw'_inj, hw'_not, hw'_mem⟩
    have hF' : #(F₀ ∪ univ.image w') ≤ #F₀ + k :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)
    rcases not_subset.mp (fun hs ↦ (card_le_card hs).not_gt
      (lt_of_le_of_lt hF' (hA (Fin.last k)))) with ⟨y, hyA, hyF'⟩
    let w : Fin (k + 1) → V := fun i ↦ if hi : i.1 < k then w' ⟨i.1, hi⟩ else y
    refine ⟨w, fun i₁ i₂ hEq ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k <;>
        simp only [w, h1, h2, ↓reduceDIte] at hEq
      exacts [Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hw'_inj hEq)),
        absurd (hEq ▸ mem_image_of_mem w' (mem_univ _)) (fun h ↦ hyF' (mem_union_right _ h)),
        absurd (hEq.symm ▸ mem_image_of_mem w' (mem_univ _)) (fun h ↦ hyF' (mem_union_right _ h)),
        Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)]
    · dsimp only [w]; split_ifs; exacts [hw'_not _, fun h ↦ hyF' (mem_union_left _ h)]
    · dsimp only [w]; split_ifs with hj
      exacts [(congrArg A (Fin.ext rfl : (⟨j.1, hj⟩ : Fin k).castSucc = j)) ▸
        hw'_mem ⟨j.1, hj⟩, (congrArg A (Fin.ext (by
          have := j.isLt; simp; omega) : Fin.last k = j)) ▸ hyA]
private lemma mk_linearPath10_of_spine {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u : V} (s : Fin 11 → V) (hs_inj : Function.Injective s)
    (hs0 : s 0 = u) (w : Fin 10 → V) (hw_inj : Function.Injective w)
    (hw_disj : ∀ j : Fin 10, w j ∉ univ.image s) (hw_edge : ∀ j : Fin 10,
      ({s ⟨j.1, by omega⟩, s ⟨j.1 + 1, by omega⟩, w j} : Finset V) ∈ H.edges) :
    HasCoveringAt (linearPath 10) H u := by
  let g : Fin 21 → V := fun t ↦ if ht : t.1 % 2 = 0 then s ⟨t.1 / 2, by have := t.isLt; omega⟩
    else w ⟨t.1 / 2, by have := t.isLt; omega⟩
  have hg_inj : Function.Injective g := fun t₁ t₂ hEq ↦ by
    dsimp only [g] at hEq; by_cases h1 : t₁.1 % 2 = 0 <;> by_cases h2 : t₂.1 % 2 = 0 <;>
      simp only [h1, h2, ↓reduceDIte] at hEq
    exacts [Fin.ext (by have := congrArg Fin.val (hs_inj hEq); dsimp at this; omega),
      absurd (hEq ▸ mem_image_of_mem s (mem_univ _)) (hw_disj _),
      absurd (hEq.symm ▸ mem_image_of_mem s (mem_univ _)) (hw_disj _),
      Fin.ext (by have := congrArg Fin.val (hw_inj hEq); dsimp at this; omega)]
  refine hasCoveringAt_iff.mpr ⟨g, hg_inj, fun e he ↦ ?_, 0, by simp [g, hs0]⟩
  rcases mem_linearPath_edges_iff.mp he with ⟨j, rfl⟩
  have ge : ∀ m (hm : 2 * m < 21), g ⟨2 * m, hm⟩ = s ⟨m, by omega⟩ := fun m hm ↦ by
    simp only [g, show (2 * m) % 2 = 0 by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
  have go : g ⟨2 * j.1 + 1, by omega⟩ = w j := by
    simp only [g, show (2 * j.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
  rw [image_insert, image_insert, image_singleton, ge j.1 (by omega), go,
    show (⟨2 * j.1 + 2, by omega⟩ : Fin 21) = ⟨2 * (j.1 + 1), by omega⟩ from rfl,
    ge (j.1 + 1) (by omega), pair_comm (w j) _]; exact hw_edge j
private lemma linearPath10_bipartite_mem {H : UniformHypergraph 3 V200}
    {P Q : Finset V200} (hdisj : Disjoint P Q) (hP : 6 ≤ #P) (hQ : 5 ≤ #Q) {u : V200} (hu : u ∈ P)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q ∧ 25 ≤ #(H.neighborhood {p, q})) :
    HasCoveringAt (linearPath 10) H u := by
  rcases exists_inj_into_finset (P.erase u) 5 (by rw [card_erase_of_mem hu]; omega) with
    ⟨a, ha_inj, ha_mem⟩; rcases exists_inj_into_finset Q 5 hQ with ⟨b, hb_inj, hb_mem⟩
  let s : Fin 11 → V200 := fun i ↦ if h0 : i.1 = 0 then u else if h1 : i.1 % 2 = 0 then
    a ⟨i.1 / 2 - 1, by have := i.isLt; omega⟩ else b ⟨i.1 / 2, by have := i.isLt; omega⟩
  have hsP : ∀ i : Fin 11, i.1 % 2 = 0 → s i ∈ P := fun i _ ↦ by
    dsimp only [s]; split_ifs; exacts [hu, (mem_erase.mp (ha_mem _)).2]
  have hsQ : ∀ i : Fin 11, i.1 % 2 ≠ 0 → s i ∈ Q := fun i _ ↦ by
    dsimp only [s]; split_ifs; exacts [by omega, hb_mem _]
  have hs_inj : Function.Injective s := fun i₁ i₂ hEq ↦ by
    by_cases he1 : i₁.1 % 2 = 0 <;> by_cases he2 : i₂.1 % 2 = 0
    · by_cases h01 : i₁.1 = 0 <;> by_cases h02 : i₂.1 = 0 <;>
        simp only [s, h01, h02, he1, he2, ↓reduceDIte] at hEq
      exacts [Fin.ext (h01.trans h02.symm), absurd hEq.symm (mem_erase.mp (ha_mem _)).1,
        absurd hEq (mem_erase.mp (ha_mem _)).1,
        Fin.ext (by have := congrArg Fin.val (ha_inj hEq); dsimp at this; omega)]
    · exact absurd (hEq ▸ hsP i₁ he1) (disjoint_right.mp hdisj (hsQ i₂ he2))
    · exact absurd (hEq.symm ▸ hsP i₂ he2) (disjoint_right.mp hdisj (hsQ i₁ he1))
    · simp only [s, show i₁.1 ≠ 0 from fun h ↦ he1 (by simp [h]),
        show i₂.1 ≠ 0 from fun h ↦ he2 (by simp [h]), he1, he2, ↓reduceDIte] at hEq
      exact Fin.ext (by have := congrArg Fin.val (hb_inj hEq); dsimp at this; omega)
  let A : Fin 10 → Finset V200 := fun j ↦ H.neighborhood {s ⟨j.1, by omega⟩, s ⟨j.1 + 1, by omega⟩}
  have hA : ∀ j : Fin 10, #(univ.image s) + j.1 < #(A j) := fun j ↦ by
    have hF0 : #(univ.image s) ≤ 11 := card_image_le.trans (by simp)
    have h25 : 25 ≤ #(A j) := by
      dsimp only [A]; by_cases hj : j.1 % 2 = 0
      · exact (hPQ _ (hsP ⟨j.1, by omega⟩ hj) _ (hsQ ⟨j.1 + 1, by omega⟩ (by dsimp; omega))).2
      · rw [pair_comm]
        exact (hPQ _ (hsP ⟨j.1 + 1, by omega⟩ (by dsimp; omega)) _ (hsQ ⟨j.1, by omega⟩ hj)).2
    have := j.isLt; omega
  rcases exists_inj_disjoint_mem 10 A (univ.image s) hA with ⟨w, hw_inj, hw_disj, hw_mem⟩
  refine mk_linearPath10_of_spine s hs_inj (by simp [s]) w hw_inj hw_disj fun j ↦ mem_edges_of_nh
    (fun h ↦ by have := congrArg Fin.val (hs_inj h); dsimp at this; omega) (hw_mem j)
private lemma linearPath10_case_bipartite {H : UniformHypergraph 3 V200}
    (hmin : 7 ≤ H.minCodegree) (X Y : Finset V200) (hdisj : Disjoint X Y)
    (hX : #X = 6) (hY : #Y = 7) (hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y ∧ 25 ≤ H.codegree {x, y})
    (u : V200) : HasCoveringAt (linearPath 10) H u := by
  have hXY_nh : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y ∧ 25 ≤ #(H.neighborhood {x, y}) := fun x hx y hy ↦ by
    obtain ⟨hne, _⟩ := hXY x hx y hy; exact ⟨hne, by rwa [card_nh2 _ hne]⟩
  by_cases huX : u ∈ X
  · exact linearPath10_bipartite_mem hdisj (by omega) (by omega) huX hXY_nh
  by_cases huY : u ∈ Y
  · refine linearPath10_bipartite_mem hdisj.symm (by omega) (by omega) huY fun y hy x hx ↦ ?_
    obtain ⟨hne, _⟩ := hXY_nh x hx y hy; exact ⟨hne.symm, by rwa [pair_comm]⟩
  rcases card_pos.mp (by omega : 0 < #X) with ⟨x₀, hx₀⟩
  have hux0 : u ≠ x₀ := fun h ↦ huX (h ▸ hx₀); rcases card_pos.mp ((card_nh2 _ hux0).symm ▸
    lt_of_lt_of_le (by omega : 0 < 7) (hmin.trans (H.minCodegree_le_codegree (card_pair hux0))))
    with ⟨v₁, hv₁⟩
  have hv1_nh := (mem_nh2 hux0).mp hv₁; have hv1u : v₁ ≠ u := fun h ↦ hv1_nh.1 (by simp [h])
  have hv1x0 : v₁ ≠ x₀ := fun h ↦ hv1_nh.1 (by simp [h])
  have hX' : 4 ≤ #((X.erase x₀).erase v₁) := by
    have := sub1_card_erase (X.erase x₀) v₁; rw [card_erase_of_mem hx₀, hX] at this; omega
  have hY' : 5 ≤ #(Y.erase v₁) := by have := sub1_card_erase Y v₁; rw [hY] at this; omega
  rcases exists_inj_into_finset ((X.erase x₀).erase v₁) 4 hX' with ⟨a', ha'_inj, ha'_mem⟩
  rcases exists_inj_into_finset (Y.erase v₁) 5 hY' with ⟨b, hb_inj, hb_mem⟩
  let s : Fin 11 → V200 := fun i ↦ if h0 : i.1 = 0 then u else if h1 : i.1 = 1 then x₀
    else if h2 : i.1 % 2 = 1 then a' ⟨(i.1 - 3) / 2, by have := i.isLt; omega⟩
    else b ⟨(i.1 - 2) / 2, by have := i.isLt; omega⟩
  have hsX : ∀ i : Fin 11, i.1 ≠ 0 → i.1 % 2 = 1 → s i ∈ X := fun i h0 hp ↦ by
    simp only [s, h0, hp, ↓reduceDIte]; split_ifs
    exacts [hx₀, (mem_erase.mp (mem_erase.mp (ha'_mem _)).2).2]
  have hsY : ∀ i : Fin 11, i.1 ≠ 0 → i.1 % 2 ≠ 1 → s i ∈ Y := fun i h0 hp ↦ by
    simp only [s, h0, show i.1 ≠ 1 from fun h ↦ hp (by omega), hp, ↓reduceDIte]
    exact (mem_erase.mp (hb_mem _)).2
  have hs_ne_u : ∀ i : Fin 11, i.1 ≠ 0 → s i ≠ u := fun i hi h ↦
    if hp : i.1 % 2 = 1 then huX (h ▸ hsX i hi hp) else huY (h ▸ hsY i hi hp)
  have hs_ne_v1 : ∀ i : Fin 11, s i ≠ v₁ := fun i ↦ by
    dsimp only [s]; split_ifs
    exacts [hv1u.symm, hv1x0.symm, (mem_erase.mp (ha'_mem _)).1, (mem_erase.mp (hb_mem _)).1]
  have hs_inj : Function.Injective s := fun i₁ i₂ hEq ↦ by
    by_cases h01 : i₁.1 = 0 <;> by_cases h02 : i₂.1 = 0
    · exact Fin.ext (h01.trans h02.symm)
    · exact absurd (hEq.symm.trans (by simp only [s, h01, ↓reduceDIte])) (hs_ne_u i₂ h02)
    · exact absurd (hEq.trans (by simp only [s, h02, ↓reduceDIte])) (hs_ne_u i₁ h01)
    · by_cases hp1 : i₁.1 % 2 = 1 <;> by_cases hp2 : i₂.1 % 2 = 1
      · by_cases e1 : i₁.1 = 1 <;> by_cases e2 : i₂.1 = 1 <;>
          simp only [s, h01, h02, e1, e2, hp1, hp2, ↓reduceDIte] at hEq
        exacts [Fin.ext (e1.trans e2.symm),
          absurd hEq.symm (mem_erase.mp (mem_erase.mp (ha'_mem _)).2).1,
          absurd hEq (mem_erase.mp (mem_erase.mp (ha'_mem _)).2).1,
          Fin.ext (by have := congrArg Fin.val (ha'_inj hEq); dsimp at this; omega)]
      · exact absurd (hEq ▸ hsX i₁ h01 hp1) (disjoint_right.mp hdisj (hsY i₂ h02 hp2))
      · exact absurd (hEq.symm ▸ hsX i₂ h02 hp2) (disjoint_right.mp hdisj (hsY i₁ h01 hp1))
      · simp only [s, h01, h02, show i₁.1 ≠ 1 from fun h ↦ hp1 (by omega),
          show i₂.1 ≠ 1 from fun h ↦ hp2 (by omega), hp1, hp2, ↓reduceDIte] at hEq
        exact Fin.ext (by have := congrArg Fin.val (hb_inj hEq); dsimp at this; omega)
  let F₀ : Finset V200 := insert v₁ (univ.image s)
  let A : Fin 9 → Finset V200 := fun j ↦
    H.neighborhood {s ⟨j.1 + 1, by omega⟩, s ⟨j.1 + 2, by omega⟩}
  have hA : ∀ j : Fin 9, #F₀ + j.1 < #(A j) := fun j ↦ by
    have hF0 : #F₀ ≤ 12 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
    have h25 : 25 ≤ #(A j) := by
      dsimp only [A]; by_cases hj : j.1 % 2 = 0
      · exact (hXY_nh _ (hsX ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) _
          (hsY ⟨j.1 + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega))).2
      · rw [pair_comm]; exact (hXY_nh _ (hsX ⟨j.1 + 2, by omega⟩ (by dsimp; omega)
          (by dsimp; omega)) _ (hsY ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))).2
    have := j.isLt; omega
  rcases exists_inj_disjoint_mem 9 A F₀ hA with ⟨w', hw'_inj, hw'_disj, hw'_mem⟩
  let w : Fin 10 → V200 := fun j ↦ if hj : j.1 = 0 then v₁ else w' ⟨j.1 - 1, by omega⟩
  have hw_inj : Function.Injective w := fun j₁ j₂ hEq ↦ by
    have hvF : v₁ ∈ F₀ := mem_insert_self _ _
    by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0 <;> simp only [w, h1, h2, ↓reduceDIte] at hEq
    exacts [Fin.ext (h1.trans h2.symm), False.elim (hw'_disj _ (hEq ▸ hvF)),
      False.elim (hw'_disj _ (hEq.symm ▸ hvF)),
      Fin.ext (by have := congrArg Fin.val (hw'_inj hEq); dsimp at this; omega)]
  have hw_disj : ∀ j : Fin 10, w j ∉ univ.image s := fun j hj ↦ by
    rcases mem_image.mp hj with ⟨i, _, hi⟩; dsimp only [w] at hi; split_ifs at hi
    exacts [hs_ne_v1 i hi, hw'_disj _ (mem_insert_of_mem (hi ▸ mem_image_of_mem s (mem_univ i)))]
  refine mk_linearPath10_of_spine s hs_inj (by simp [s]) w hw_inj hw_disj fun j ↦ ?_
  by_cases hj : j.1 = 0
  · rw [show (⟨j.1, by omega⟩ : Fin 11) = 0 from Fin.ext hj,
      show (⟨j.1 + 1, by omega⟩ : Fin 11) = 1 from Fin.ext (by dsimp; omega)]
    have hs0 : s 0 = u := (by simp [s]); have hs1 : s 1 = x₀ := (by simp [s])
    rw [hs0, hs1, show w j = v₁ by simp only [w, hj, ↓reduceDIte], pair_comm x₀ v₁,
      insert_comm u v₁ {x₀}]; exact hv1_nh.2
  · have hw'_j := hw'_mem ⟨j.1 - 1, by omega⟩; dsimp only [A] at hw'_j
    rw [show (⟨(j.1 - 1) + 1, by omega⟩ : Fin 11) = ⟨j.1, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨(j.1 - 1) + 2, by omega⟩ : Fin 11) = ⟨j.1 + 1, by omega⟩ from Fin.ext
      (by dsimp; omega), pair_comm] at hw'_j; simp only [w, hj, ↓reduceDIte]
    exact mem_edges_of_nh (fun h ↦ by have := congrArg Fin.val (hs_inj h); dsimp at this; omega)
      (by rwa [pair_comm] at hw'_j)
private lemma linearPath10_case_free {H : UniformHypergraph 3 V200} (hmin : 7 ≤ H.minCodegree)
    (hfree : ∀ X Y : Finset V200, Disjoint X Y → #X = 6 → #Y = 7 →
      ¬ (∀ x ∈ X, ∀ y ∈ Y, x ≠ y ∧ 25 ≤ H.codegree {x, y})) (u : V200) :
    HasCoveringAt (linearPath 10) H u := by
  let Heavy (x : V200) : Finset V200 := univ.filter fun w ↦ w ≠ x ∧ 25 ≤ H.codegree {x, w}
  have hHeavy_symm : ∀ {x y : V200}, y ∈ Heavy x → x ∈ Heavy y := fun {x y} hy ↦ by
    simp only [Heavy, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy.1.symm, by simpa [pair_comm] using hy.2⟩
  have hstep : ∀ i : ℕ, i ≤ 10 → ∃ g : Fin (2 * i + 1) → V200, Function.Injective g ∧ g 0 = u ∧
      (∀ j : Fin i, ({g ⟨2 * j.1, by omega⟩, g ⟨2 * j.1 + 1, by omega⟩,
        g ⟨2 * j.1 + 2, by omega⟩} : Finset V200) ∈ H.edges) ∧
      #(Heavy (g ⟨2 * i, by omega⟩) ∩ univ.image g) ≤ 6 := by
    intro i; induction i with
    | zero => exact fun _ ↦ ⟨fun _ ↦ u,
        fun a b _ ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega),
        rfl, fun j ↦ j.elim0, (card_le_card inter_subset_right).trans (by simp)⟩
    | succ i ih =>
      intro hi; rcases ih (by omega) with ⟨g, hg_inj, hg0, hg_edges, hg_heavy⟩
      let S : Finset V200 := univ.image g; let x : V200 := g ⟨2 * i, by omega⟩
      have hS_card : #S = 2 * i + 1 := (card_image_of_injective _ hg_inj).trans (by simp)
      have hxS : x ∈ S := mem_image_of_mem g (mem_univ _)
      let Y₀ (X' : Finset V200) : Finset V200 := univ.filter fun y ↦ y ∉ S ∧ ∀ s ∈ X', y ∈ Heavy s
      let Bad : Finset V200 := (S.powersetCard 6).biUnion Y₀
      have hBad_card : #Bad ≤ 162792 := by
        refine (card_biUnion_le.trans (sum_le_sum (g := fun _ ↦ 6) fun X' hX' ↦ ?_)).trans ?_
        · rcases mem_powersetCard.mp hX' with ⟨hX'S, hX'6⟩; by_contra hgt
          rcases exists_subset_card_eq (by omega : 7 ≤ #(Y₀ X')) with ⟨Y, hYsub, hY7⟩
          refine hfree X' Y (disjoint_left.mpr fun z hzX hzY ↦ (mem_filter.mp
            (hYsub hzY)).2.1 (hX'S hzX)) hX'6 hY7 fun s hs y hy ↦ by
            have hm := (mem_filter.mp (hYsub hy)).2.2 s hs
            simp only [Heavy, mem_filter, mem_univ, true_and] at hm; exact ⟨hm.1.symm, hm.2⟩
        · rw [sum_const, smul_eq_mul, card_powersetCard, hS_card]; exact (Nat.mul_le_mul_right 6
            (Nat.choose_le_choose 6 (show 2 * i + 1 ≤ 19 by omega))).trans (by decide)
      let Forbidden : Finset V200 :=
        ((S.erase x).filter fun s ↦ s ∉ Heavy x).biUnion fun s ↦ H.neighborhood {x, s}
      have hForb_card : #Forbidden ≤ 432 := by
        refine (card_biUnion_le.trans (sum_le_sum (g := fun _ ↦ 24) fun s hs ↦ ?_)).trans ?_
        · rcases mem_filter.mp hs with ⟨hs_er, hs_nh⟩; have hsx := (mem_erase.mp hs_er).1
          rw [card_nh2 _ hsx.symm]
          simp only [Heavy, mem_filter, mem_univ, true_and, not_and, not_le] at hs_nh
          exact Nat.le_of_lt_succ (hs_nh hsx)
        · rw [sum_const, smul_eq_mul]; exact (Nat.mul_le_mul_right 24 ((card_le_card
            (filter_subset _ _)).trans (by rw [card_erase_of_mem hxS]; omega :
              #(S.erase x) ≤ 18))).trans (by norm_num)
      have htot : #(S ∪ Bad ∪ Forbidden) < #(univ : Finset V200) := by
        have := (card_union_le (S ∪ Bad) Forbidden).trans (Nat.add_le_add_right
          (card_union_le S Bad) _); rw [card_univ, Fintype.card_fin]; omega
      rcases not_subset.mp fun hsub ↦ (card_le_card hsub).not_gt htot with ⟨y, _, hy_not⟩
      simp only [mem_union, not_or] at hy_not; obtain ⟨⟨hyS, hyBad⟩, hyForb⟩ := hy_not
      have hxy : x ≠ y := fun h ↦ hyS (h ▸ hxS); have hnh_ge7 : 7 ≤ #(H.neighborhood {x, y}) :=
        (card_nh2 H hxy).symm ▸ hmin.trans (H.minCodegree_le_codegree (card_pair hxy))
      have hnh_sub : H.neighborhood {x, y} ∩ S ⊆ Heavy x ∩ S := fun s hs ↦ by
        rcases mem_inter.mp hs with ⟨hs_nh, hsS⟩; have hs' := (mem_nh2 hxy).mp hs_nh
        have hsx : s ≠ x := fun h ↦ hs'.1 (by simp [h])
        have hne_xs : y ∉ ({x, s} : Finset V200) := by
          simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxy.symm, fun h ↦ hyS (h ▸ hsS)⟩
        refine mem_inter.mpr ⟨by_contra fun hs_not ↦ hyForb (mem_biUnion.mpr ⟨s, mem_filter.mpr
          ⟨mem_erase.mpr ⟨hsx, hsS⟩, hs_not⟩, (mem_nh2 hsx.symm).mpr ⟨hne_xs, ?_⟩⟩), hsS⟩
        rw [insert_comm y x {s}, pair_comm y s, insert_comm x s {y}]; exact hs'.2
      have hnh_sdiff : ¬ H.neighborhood {x, y} ⊆ S := fun hsub ↦ by
        have := (card_le_card hnh_sub).trans hg_heavy; rw [inter_eq_left.mpr hsub] at this; omega
      rcases not_subset.mp hnh_sdiff with ⟨w, hw_nh, hwS⟩
      have hw' := (mem_nh2 hxy).mp hw_nh; have hwy : w ≠ y := fun h ↦ hw'.1 (by simp [h])
      have hHyS : #(Heavy y ∩ S) ≤ 5 := by_contra fun h6 ↦ by
        rcases exists_subset_card_eq (by omega : 6 ≤ #(Heavy y ∩ S)) with ⟨X', hX'sub, hX'6⟩
        exact hyBad (mem_biUnion.mpr ⟨X', mem_powersetCard.mpr ⟨hX'sub.trans inter_subset_right,
          hX'6⟩, mem_filter.mpr ⟨mem_univ _, hyS, fun s hs ↦
            hHeavy_symm (mem_inter.mp (hX'sub hs)).1⟩⟩)
      let g' : Fin (2 * (i + 1) + 1) → V200 := fun t ↦
        if ht : t.1 < 2 * i + 1 then g ⟨t.1, ht⟩ else if t.1 = 2 * i + 1 then w else y
      have hg'_lt : ∀ t : Fin (2 * i + 1), g' ⟨t.1, by omega⟩ = g t := fun t ↦ by
        have := t.isLt; dsimp only [g']; split_ifs; rfl
      refine ⟨g', fun t₁ t₂ hEq ↦ ?_, by simpa [g'] using hg0, fun j ↦ ?_, ?_⟩
      · by_cases h1 : t₁.1 < 2 * i + 1 <;> by_cases h2 : t₂.1 < 2 * i + 1 <;>
          simp only [g', h1, h2, ↓reduceDIte] at hEq
        · exact Fin.ext (congrArg (Fin.val : Fin (2 * i + 1) → ℕ) (hg_inj hEq))
        · split_ifs at hEq <;> exact absurd (hEq ▸ mem_image_of_mem g (mem_univ _)) (by assumption)
        · split_ifs at hEq <;>
            exact absurd (hEq.symm ▸ mem_image_of_mem g (mem_univ _)) (by assumption)
        · by_cases e1 : t₁.1 = 2 * i + 1 <;> by_cases e2 : t₂.1 = 2 * i + 1 <;>
            simp only [e1, e2, ↓reduceIte] at hEq
          exacts [Fin.ext (e1.trans e2.symm), absurd hEq hwy, absurd hEq.symm hwy,
            Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega)]
      · by_cases hj : j.1 < i
        · rw [hg'_lt ⟨2 * j.1, by omega⟩, hg'_lt ⟨2 * j.1 + 1, by omega⟩,
            hg'_lt ⟨2 * j.1 + 2, by omega⟩]; exact hg_edges ⟨j.1, hj⟩
        · have hji : j.1 = i := by have := j.isLt; omega
          rw [show g' ⟨2 * j.1, by omega⟩ = x by simpa [hji] using hg'_lt ⟨2 * i, by omega⟩,
            show g' ⟨2 * j.1 + 1, by omega⟩ = w by dsimp only [g']; split_ifs <;> first|rfl|omega,
            show g' ⟨2 * j.1 + 2, by omega⟩ = y by dsimp only [g']; split_ifs <;> first|rfl|omega,
            insert_comm x w {y}]; exact hw'.2
      · rw [show g' ⟨2 * (i + 1), by omega⟩ = y by dsimp only [g']; split_ifs <;> first|rfl|omega]
        have hsub_img : Heavy y ∩ univ.image g' ⊆ insert w (Heavy y ∩ S) := fun z hz ↦ by
          rcases mem_inter.mp hz with ⟨hzH, hzimg⟩; rcases mem_image.mp hzimg with ⟨t, _, rfl⟩
          dsimp only [g'] at hzH ⊢
          by_cases ht : t.1 < 2 * i + 1 <;> simp only [ht, ↓reduceDIte] at hzH ⊢
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hzH, mem_image_of_mem g (mem_univ _)⟩)
          · split_ifs at hzH ⊢
            exacts [mem_insert_self w _, absurd rfl (mem_filter.mp hzH).2.1]
        exact (card_le_card hsub_img).trans ((card_insert_le _ _).trans (by omega))
  rcases hstep 10 (le_refl 10) with ⟨g, hg_inj, hg0, hg_edges, _⟩
  refine hasCoveringAt_iff.mpr ⟨g, hg_inj, fun e he ↦ ?_, 0, hg0⟩
  rcases mem_linearPath_edges_iff.mp he with ⟨j, rfl⟩
  rw [image_insert, image_insert, image_singleton]; exact hg_edges j

/-- At `n = 200_000` and `k = 10`, every `3`-uniform hypergraph with `minCodegree ≥ 7` admits a
`linearPath 10`-covering, so `coveringCodegThreshold 200000 (linearPath 10) ≤ 6`. -/
theorem coveringCodegThreshold_200000_linearPath_10_le_6 :
    coveringCodegThreshold 200000 (linearPath 10) ≤ 6 := by
  refine coveringCodegThreshold_le_of_forall fun H hmin ↦ hasCovering_iff.mpr fun u ↦ ?_
  by_cases hbip : ∃ X Y : Finset V200, Disjoint X Y ∧ #X = 6 ∧ #Y = 7 ∧
      ∀ x ∈ X, ∀ y ∈ Y, x ≠ y ∧ 25 ≤ H.codegree {x, y}
  · rcases hbip with ⟨X, Y, hdisj, hX, hY, hXY⟩
    exact linearPath10_case_bipartite hmin X Y hdisj hX hY hXY u
  · exact linearPath10_case_free hmin (fun X Y hdisj hX hY hXY ↦ hbip ⟨X, Y, hdisj, hX, hY, hXY⟩) u

/-- Refutation of the literal `Prop` bound (`document.tex:371`): for `k = 10` and `n = 200_000`,
`k - 3 = 7 > 6 ≥ coveringCodegThreshold 200000 (linearPath 10)`. -/
theorem prop_pk2_i_lower_literal_false :
    ¬ (∀ k n : ℕ, 4 ≤ k → 2 * k + 1 ≤ n → k - 3 ≤ coveringCodegThreshold n (linearPath k)) := by
  intro h; have h10 := h 10 200000 (by omega) (by omega)
  have hle := coveringCodegThreshold_200000_linearPath_10_le_6; omega

/-- The repaired Construction 8 (`constG8Repaired n k`) has minimum codegree at least
`(k - 1) / 2` for `k ≥ 4` and `n ≥ 2k + 1`. -/
theorem constG8Repaired_minCodegree_ge {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (k - 1) / 2 ≤ (constG8Repaired n k).minCodegree :=
  le_of_eq (constG8Part_minCodegree_eq (by omega) (by omega) (by omega)).symm

/-- For `k ≥ 4` and `n ≥ 2k + 1`, `constG8Repaired n k` admits no `linearPath k`-covering, giving
the sharp lower bound `(k - 1) / 2 ≤ coveringCodegThreshold n (linearPath k)`. -/
theorem constG8Repaired_not_hasCovering {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ¬ HasCovering (linearPath k) (constG8Repaired n k) := by
  intro hcov
  rcases hasCoveringAt_iff.mp (hasCovering_iff.mp hcov ⟨0, by omega⟩) with ⟨f, hfinj, hfhom, _⟩
  let m : ℕ := (k - 1) / 2; let A_sub := univ.filter fun v : Fin (1 + 2 * k) ↦ (f v).1 < m
  have hA_sub_card : #A_sub ≤ m := by
    have hsub : A_sub.image f ⊆ (univ : Finset (Fin m)).image fun i ↦ (⟨i.1, by omega⟩ : Fin n) :=
      fun w hw ↦ by
        rcases mem_image.mp hw with ⟨v, hv, rfl⟩
        exact mem_image.mpr ⟨⟨(f v).1, (mem_filter.mp hv).2⟩, mem_univ _, Fin.ext rfl⟩
    rw [← card_image_of_injective _ hfinj]
    exact (card_le_card hsub).trans (card_image_le.trans_eq (by simp))
  have hhit : ∀ e ∈ (linearPath k).edges, 1 ≤ #(A_sub.filter (· ∈ e)) := fun e he ↦ by
    rcases (mem_constG8Part_edges.mp (hfhom e he)).2.1 with ⟨w, hw, hwm⟩
    rcases mem_image.mp hw with ⟨v, hve, rfl⟩
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwm⟩, hve⟩⟩
  have hsum_ge : k ≤ ∑ e ∈ (linearPath k).edges, #(A_sub.filter (· ∈ e)) :=
    (card_edges_loosePath (b := 3) (by omega) k).symm.le.trans (by simpa using sum_le_sum hhit)
  have hsum_eq : ∑ e ∈ (linearPath k).edges, #(A_sub.filter (· ∈ e)) =
      ∑ v ∈ A_sub, (linearPath k).degree v := by
    simp only [card_filter, degree_def, incEdges_def]; rw [sum_comm]
  have hsum_le : ∑ v ∈ A_sub, (linearPath k).degree v ≤ 2 * m :=
    (sum_le_sum fun v _ ↦ degree_loosePath_le_two (b := 3) (by omega) k v).trans
      (by rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left 2 hA_sub_card)
  have hkm : k ≤ 2 * m := (hsum_ge.trans_eq hsum_eq).trans hsum_le; dsimp only [m] at hkm; omega

/-- Repaired Proposition `\ref{pk2}`(i): for `k ≥ 4` and `n ≥ 2k + 1`,
`⌊(k - 1) / 2⌋ ≤ coveringCodegThreshold n (linearPath k) ≤ 2k - 2`. -/
theorem repaired_coveringCodegThreshold_linearPath_bounds {n k : ℕ} (hk : 4 ≤ k)
    (hn : 2 * k + 1 ≤ n) :
    (k - 1) / 2 ≤ coveringCodegThreshold n (linearPath k) ∧
      coveringCodegThreshold n (linearPath k) ≤ 2 * k - 2 :=
  ⟨(constG8Repaired_minCodegree_ge hk hn).trans
      (minCodegree_le_coveringCodegThreshold (by simp) (constG8Repaired_not_hasCovering hk hn)),
    coveringCodegThreshold_linearPath_le hn⟩

end LinearPathErratum

/-! ### 2. Standing-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma constG3Balanced_six_minDegree : (constG3Balanced 6).minDegree = 4 := by
  have hed : (constG3Balanced 6).edges = {{1, 3, 0}, {1, 3, 5}, {1, 4, 0}, {1, 4, 5}, {2, 3, 0},
      {2, 3, 5}, {2, 4, 0}, {2, 4, 5}} := by
    ext e; rw [mem_constG3Part_edges_iff]; simp only [Nat.reduceAdd]; constructor
    · rintro (⟨hcard, hall⟩ | ⟨a₁, a₂, c, _, _, _, _, _, rfl⟩)
      · have hsub : e ⊆ {5} := fun v hv ↦ mem_singleton.mpr
          (Fin.ext (by have := hall v hv; have := v.isLt; dsimp; omega))
        have := (card_le_card hsub).trans_eq (card_singleton (5 : Fin 6)); omega
      · rcases (by simp only [Fin.ext_iff]; dsimp; omega : a₁ = 1 ∨ a₁ = 2) with rfl|rfl <;>
          rcases (by simp only [Fin.ext_iff]; dsimp; omega : a₂ = 3 ∨ a₂ = 4) with rfl|rfl <;>
          rcases (by have := c.isLt; simp only [Fin.ext_iff]; dsimp; omega :
            c = 0 ∨ c = 5) with rfl|rfl <;> simp
    · simp only [mem_insert, mem_singleton]; rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
        exact Or.inr ⟨_, _, _, by decide, by decide, by decide, by decide, by decide, rfl⟩
  exact le_antisymm ((minDegree_le_degree _ 0).trans
    (by rw [degree_def, incEdges_def, hed]; decide)) (le_minDegree_of_forall_le_degree fun v ↦ by
      fin_cases v <;> rw [degree_def, incEdges_def, hed] <;> decide)
private lemma constG2_four_minCodegree : (constG2 4).minCodegree = 2 := by
  let G := constG2 4
  have cnh : ∀ {x y : Option (Fin 4 × Fin 3)}, x ≠ y →
      #(G.neighborhood {x, y}) = G.codegree {x, y} := fun h ↦
    G.card_neighborhood_eq_codegree (by omega) (card_pair h)
  have mnh : ∀ {x y c : Option (Fin 4 × Fin 3)}, x ≠ y →
      (c ∈ G.neighborhood {x, y} ↔ c ∉ ({x, y} : Finset _) ∧ {c, x, y} ∈ G.edges) := fun h ↦
    mem_neighborhood_iff_insert (by omega) (card_pair h)
  have hle : G.codegree {none, some (0, 0)} ≤ 2 := by
    rw [← cnh (by decide)]; refine (card_le_card (t := {some (0, 1), some (0, 2)})
      fun c hc ↦ ?_).trans (by decide); rw [mnh (by decide)] at hc
    rcases mem_constG2_edges.mp hc.2 with ⟨i, _, hi⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he⟩
    · rcases hi (some (0, 0)) (by simp) with h | ⟨j, hj⟩; · simp at h
      have : i = 0 := (Prod.ext_iff.mp (Option.some.inj hj)).1.symm; subst this
      rcases hi c (mem_insert_self _ _) with rfl | ⟨jc, rfl⟩
      exacts [absurd (by simp) hc.1, by fin_cases jc <;> simp_all]
    · exact absurd (he ▸ mem_insert_of_mem (mem_insert_self _ _)) (by simp)
  have solve_none : ∀ p : Fin 4 × Fin 3, 2 ≤ #(G.neighborhood {none, some p}) := fun ⟨b, jb⟩ ↦ by
    rcases (by decide : ∀ j : Fin 3, ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ j ∧ j₂ ≠ j) jb
      with ⟨j₁, j₂, h12, h1b, h2b⟩
    have mk : ∀ {jc : Fin 3}, jc ≠ jb → some (b, jc) ∈ G.neighborhood {none, some (b, jb)} :=
      fun {jc} hjc ↦ (mnh (by simp)).mpr ⟨by simp [hjc], mem_constG2_edges.mpr (Or.inl ⟨b,
        by rw [card_insert_of_notMem (by simp [hjc]), card_pair (by simp)], fun w hw ↦ by
          rcases (by simpa using hw : w = some (b, jc) ∨ w = none ∨ w = some (b, jb)) with
            rfl|rfl|rfl; exacts [Or.inr ⟨jc, rfl⟩, Or.inl rfl, Or.inr ⟨jb, rfl⟩]⟩)⟩
    refine (by rw [card_pair (by simp [h12])] : 2 ≤ #({some (b, j₁), some (b, j₂)} :
      Finset _)).trans (card_le_card fun v hv ↦ ?_)
    rcases (by simpa using hv : v = some (b, j₁) ∨ v = some (b, j₂)) with rfl | rfl
    exacts [mk h1b, mk h2b]
  have hge : 2 ≤ G.minCodegree := by
    rw [le_minCodegree_iff (by decide : 2 ≤ Fintype.card (Option (Fin 4 × Fin 3)))]
    intro S hS; rcases card_eq_two.mp hS with ⟨x, y, hxy, rfl⟩; rw [← cnh hxy]
    rcases x with _ | ⟨a, ja⟩ <;> rcases y with _ | ⟨b, jb⟩
    · exact absurd rfl hxy
    · exact solve_none (b, jb)
    · simpa [pair_comm] using solve_none (a, ja)
    · by_cases hab : a = b
      · subst hab; have hjab : ja ≠ jb := fun h ↦ hxy (by rw [h])
        rcases (by decide : ∀ ja jb : Fin 3, ja ≠ jb → ∃ jc : Fin 3, jc ≠ ja ∧ jc ≠ jb)
          ja jb hjab with ⟨jc, hjca, hjcb⟩
        refine (by rw [card_pair (by simp)] : 2 ≤ #({none, some (a, jc)} : Finset _)).trans
          (card_le_card fun v hv ↦ ?_)
        have hne : v ∉ ({some (a, ja), some (a, jb)} : Finset _) := by
          rcases (by simpa using hv : v = none ∨ v = some (a, jc)) with rfl|rfl <;>
            simp [hjca, hjcb]
        refine (mnh hxy).mpr ⟨hne, mem_constG2_edges.mpr (Or.inl ⟨a,
          by rw [card_insert_of_notMem hne, card_pair hxy], fun w hw ↦ ?_⟩)⟩
        rcases (by simpa using hw : w = v ∨ w = some (a, ja) ∨ w = some (a, jb)) with rfl|rfl|rfl
        · rcases (by simpa using hv : w = none ∨ w = some (a, jc)) with rfl|rfl
          exacts [Or.inl rfl, Or.inr ⟨jc, rfl⟩]
        exacts [Or.inr ⟨ja, rfl⟩, Or.inr ⟨jb, rfl⟩]
      · have mk_diff : ∀ {k : Fin 4}, k ≠ a → k ≠ b →
            some (k, -(ja + jb)) ∈ G.neighborhood {some (a, ja), some (b, jb)} := fun {k} hka hkb ↦
          (mnh hxy).mpr ⟨by simp [hka, hkb], mem_constG2_edges.mpr (Or.inr ⟨a, b, k, ja, jb,
            -(ja + jb), hab, hka.symm, hkb.symm, by simp, by ext z; simp; tauto⟩)⟩
        rcases (by decide : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4,
            c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) a b hab with ⟨c, d, hcd, hca, hcb, hda, hdb⟩
        refine (by rw [card_pair (by simp [hcd])] : 2 ≤ #({some (c, -(ja + jb)),
          some (d, -(ja + jb))} : Finset _)).trans (card_le_card fun v hv ↦ ?_)
        rcases (by simpa using hv : v = some (c, -(ja + jb)) ∨ v = some (d, -(ja + jb))) with
          rfl | rfl; exacts [mk_diff hca hcb, mk_diff hda hdb]
  exact le_antisymm ((G.minCodegree_le_codegree (card_pair (by decide))).trans hle) hge
private lemma bookGraph_five_facts :
    Fintype.card (Fin 2 ⊕ Fin 5) = 7 ∧ (SimpleGraph.bookGraph 5).minDegree = 2 ∧
      ¬ (SimpleGraph.bookGraph 5).HasMatchingOfSize 3 := by
  let B5 := SimpleGraph.bookGraph 5
  refine ⟨by decide, le_antisymm ((SimpleGraph.minDegree_le_degree _ (.inr 0)).trans ?_) ?_, ?_⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (card_le_card (t := {Sum.inl 0, Sum.inl 1}) fun z hz ↦ ?_).trans (by decide)
    rw [SimpleGraph.mem_neighborFinset] at hz
    rcases z with u | _; exacts [by fin_cases u <;> simp, by simp at hz]
  · refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun w ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; rcases w with _ | _
      · exact (by decide : 2 ≤ #({Sum.inr 0, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 5))).trans
          (card_le_card (by simp [insert_subset_iff, SimpleGraph.mem_neighborFinset]))
      · exact (by decide : 2 ≤ #({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 5))).trans
          (card_le_card (by simp [insert_subset_iff, SimpleGraph.mem_neighborFinset]))
  · intro hm; rcases SimpleGraph.hasMatchingOfSize_iff.mp hm with ⟨M, hM, _⟩
    rcases (SimpleGraph.isMatchingSet_iff _ _).mp hM with ⟨hM_sub, hM_disj⟩
    have hex : ∀ e ∈ M, ∃ i : Fin 2, Sum.inl i ∈ e := fun e he ↦ by
      have hed := hM_sub he; induction e using Sym2.ind with | _ x y =>
      rcases x with u | _ <;> rcases y with u' | _ <;>
        first | exact ⟨u, Sym2.mem_mk_left _ _⟩ | exact ⟨u', Sym2.mem_mk_right _ _⟩ | simp at hed
    let g : M → Fin 2 := fun e ↦ Classical.choose (hex e.1 e.2)
    have hg_inj : Function.Injective g := fun e₁ e₂ hEq ↦ by_contra fun hne ↦ by
      have h1 : Sum.inl (g e₁) ∈ e₁.1 := Classical.choose_spec (hex e₁.1 e₁.2)
      have h2 : Sum.inl (g e₂) ∈ e₂.1 := Classical.choose_spec (hex e₂.1 e₂.2)
      rw [hEq] at h1; exact Set.disjoint_left.mp (hM_disj e₁.2 e₂.2 (mt Subtype.ext hne))
        (SetLike.mem_coe.mpr h1) (SetLike.mem_coe.mpr h2)
    have := Fintype.card_le_of_injective g hg_inj; simp_all
private lemma complete_eight_facts :
    (complete 3 (Fin 8)).minCodegree = 6 ∧ HasCovering (starHypergraph 3) (complete 3 (Fin 8)) ∧
      HasCovering (linearPath 3) (complete 3 (Fin 8)) := by
  let K := complete 3 (Fin 8)
  have cov_comp : ∀ F : UniformHypergraph 3 (Fin 7), HasCovering F K := fun F ↦
    hasCovering_iff.mpr fun u ↦ hasCoveringAt_iff.mpr <| by
      let f : Fin 7 → Fin 8 := fun i ↦ Equiv.swap 0 u ⟨i.1, by omega⟩
      have hfinj : Function.Injective f := fun _ _ h ↦
        Fin.ext (by simpa using congrArg Fin.val ((Equiv.swap 0 u).injective h))
      exact ⟨f, hfinj, fun e he ↦ isHom_iff.mp (isHom_complete_right_of_injective hfinj) e he,
        0, by simp [f]⟩
  refine ⟨le_antisymm ((K.minCodegree_le_codegree (card_pair (by decide : (0 : Fin 8) ≠ 1))).trans
      ?_) ?_, cov_comp _, cov_comp _⟩
  · rw [← K.card_neighborhood_eq_codegree (by omega) (card_pair (by decide))]
    refine (card_le_card (t := univ \ {0, 1}) fun c hc ↦ mem_sdiff.mpr ⟨mem_univ _,
      ((mem_neighborhood_iff_insert (by omega) (card_pair (by decide))).mp hc).1⟩).trans ?_
    decide
  · rw [le_minCodegree_iff (by decide : 2 ≤ Fintype.card (Fin 8))]
    intro S hS; rcases card_eq_two.mp hS with ⟨a, b, hab, rfl⟩
    rw [← K.card_neighborhood_eq_codegree (by omega) (card_pair hab)]
    have hc6 : #(univ \ ({a, b} : Finset (Fin 8))) = 6 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab]
    refine hc6 ▸ card_le_card fun c hc ↦ ?_
    exact (mem_neighborhood_iff_insert (by omega) (card_pair hab)).mpr ⟨(mem_sdiff.mp hc).2,
      mem_edges_complete.mpr (by rw [card_insert_of_notMem (mem_sdiff.mp hc).2, card_pair hab])⟩

/-- Non-vacuity witness showing that all standing assumptions on the hypergraphs and graphs in
Sections 1–2 hold simultaneously on concrete finite instances (`constG3Balanced 6`, `constG2 4`,
`bookGraph 5`, and `complete 3 (Fin 8)`). -/
theorem standing_hypotheses_nonvacuous :
    (constG3Balanced 6).minDegree = 4 ∧
    (Fintype.card (Option (Fin 4 × Fin 3)) = 13 ∧ (constG2 4).minCodegree = 2) ∧
    (Fintype.card (Fin 2 ⊕ Fin 5) = 7 ∧ (SimpleGraph.bookGraph 5).minDegree = 2 ∧
      ¬ (SimpleGraph.bookGraph 5).HasMatchingOfSize 3) ∧
    ((complete 3 (Fin 8)).minCodegree = 6 ∧ HasCovering (starHypergraph 3) (complete 3 (Fin 8)) ∧
      HasCovering (linearPath 3) (complete 3 (Fin 8))) :=
  ⟨constG3Balanced_six_minDegree, ⟨by decide, constG2_four_minCodegree⟩,
    bookGraph_five_facts, complete_eight_facts⟩

end NonVacuityWitnesses

end Papers.arxiv_2307_01647
