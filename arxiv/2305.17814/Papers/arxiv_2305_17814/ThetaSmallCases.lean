module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17814.Defs

/-!
# Fixed Small Theta Complement Constructions

This module formalizes the finite complement-triangle verification engine and fixed complement
seed graphs from Section 5 of the paper for
$\Theta\langle 2, 4, 4\rangle$, $\Theta\langle 3, 3, 4\rangle$, $\Theta\langle 3, 3, 5\rangle$,
$\Theta\langle 3, 4, 4\rangle$, $\Theta\langle 3, 5, 5\rangle$, $\Theta\langle 4, 4, 4\rangle$,
and $\Theta\langle j, k, 5\rangle$ for $4 \le j \le k \le 5$, together with their $i$-graph and
$\alpha$-graph realizability corollaries.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2305_17814

open PaperLib PaperLib.SimpleGraph SimpleGraph

public section

variable {V : Type*}

/-! ## Private Clique and Triple Helpers -/

private lemma card_triple_eq_three [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma isClique_triple_iff [DecidableEq V] {C : SimpleGraph V} {a b c : V} :
    C.IsClique (({a, b, c} : Finset V) : Set V) ↔
      (a ≠ b → C.Adj a b) ∧ (a ≠ c → C.Adj a c) ∧ (b ≠ c → C.Adj b c) := by
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ⟨fun hab ↦ h (Or.inl rfl) (Or.inr (Or.inl rfl)) hab,
      fun hac ↦ h (Or.inl rfl) (Or.inr (Or.inr rfl)) hac,
      fun hbc ↦ h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc⟩, ?_⟩
  rintro ⟨hab, hac, hbc⟩ x hx y hy hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | exact hab hxy | exact hac hxy | exact hbc hxy
          | exact (hab hxy.symm).symm | exact (hac hxy.symm).symm | exact (hbc hxy.symm).symm

private lemma card_eq_three_of_maximal_isClique_le_three [Nonempty V] {C : SimpleGraph V}
    (h1 : ∀ x : V, ∃ y : V, C.Adj x y)
    (h2 : ∀ x y : V, C.Adj x y → ∃ z : V, C.Adj x z ∧ C.Adj y z)
    {T : Finset V} (hT : Maximal C.IsClique (T : Set V)) (hTle : T.card ≤ 3) : T.card = 3 := by
  classical
  by_contra hne3
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with h0 | h1c | h2c
  · rw [Finset.card_eq_zero.mp h0] at hT; obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨u, hu, _⟩ := (maximal_isClique_iff.mp hT).2 v₀ (by simp); exact Finset.notMem_empty u hu
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1c; obtain ⟨y, hxy⟩ := h1 x
    obtain ⟨u, hu, hnu⟩ := (maximal_isClique_iff.mp hT).2 y (by simp [hxy.ne.symm])
    simp only [Finset.mem_coe, Finset.mem_singleton] at hu; exact hnu (hu ▸ hxy.symm)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2c
    obtain ⟨z, hxz, hyz⟩ := h2 x y (hT.prop (by simp) (by simp) hxy)
    obtain ⟨u, hu, hnu⟩ := (maximal_isClique_iff.mp hT).2 z (by simp [hxz.ne.symm, hyz.ne.symm])
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl; exacts [hnu hxz.symm, hnu hyz.symm]

/-! ## Finite Complement-Triangle Verification Engine -/

private def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allBelow k p

private def anyBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || anyBelow k p

private lemma allBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    refine ⟨fun ⟨hk, hlt⟩ i hi ↦ ?_, fun h ↦ ⟨h k (Nat.lt_succ_self k),
      fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact hlt i h
    · exact hk

private lemma anyBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    anyBelow n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ k ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    refine ⟨?_, ?_⟩
    · rintro (hk | ⟨i, hi, hp⟩)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inr ⟨i, h, hp⟩
      · exact Or.inl hp

private def symAdjNat (adj : ℕ → ℕ → Bool) (a b : ℕ) : Bool :=
  (a != b) && (adj a b || adj b a)

private def graphOfNat (m : ℕ) (adj : ℕ → ℕ → Bool) : SimpleGraph (Fin m) where
  Adj u v := symAdjNat adj u.1 v.1 = true
  symm := ⟨fun u v h ↦ by
    simp only [symAdjNat, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by simp [symAdjNat] at h⟩

private def tripleInterNat (p q : ℕ × ℕ × ℕ) : ℕ :=
  (if p.1 == q.1 || p.1 == q.2.1 || p.1 == q.2.2 then 1 else 0) +
  (if p.2.1 == q.1 || p.2.1 == q.2.1 || p.2.1 == q.2.2 then 1 else 0) +
  (if p.2.2 == q.1 || p.2.2 == q.2.1 || p.2.2 == q.2.2 then 1 else 0)

private lemma card_inter_triple_nat {m : ℕ} {a₁ a₂ a₃ b₁ b₂ b₃ : Fin m}
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    (({a₁, a₂, a₃} : Finset (Fin m)) ∩ {b₁, b₂, b₃}).card =
      tripleInterNat (a₁.1, a₂.1, a₃.1) (b₁.1, b₂.1, b₃.1) := by
  let Q : Finset (Fin m) := {b₁, b₂, b₃}
  have hne12 : a₁ ≠ a₂ := ne_of_lt h12
  have hne13 : a₁ ≠ a₃ := ne_of_lt (lt_trans h12 h23)
  have hne23 : a₂ ≠ a₃ := ne_of_lt h23
  have hmem : ∀ x : Fin m, x ∈ Q ↔ (x.1 == b₁.1 || x.1 == b₂.1 || x.1 == b₃.1) = true := by
    intro x; simp [Q, Fin.ext_iff, or_assoc]
  have hstep : ({a₁, a₂, a₃} : Finset (Fin m)) ∩ Q =
      ({a₁, a₂, a₃} : Finset (Fin m)).filter (· ∈ Q) := by ext x; simp
  rw [hstep, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp only [tripleInterNat, ← hmem]
  by_cases h1 : a₁ ∈ Q <;> by_cases h2 : a₂ ∈ Q <;> by_cases h3 : a₃ ∈ Q <;>
    simp [h1, h2, h3, hne12, hne13, hne23]

private def theta3DirAdj (j k l a b : ℕ) : Bool :=
  (a == 0 && (b == 2 || b == j + 1 || b == j + k)) ||
  (a == 1 && (b == j || b == j + k - 1 || b == j + k + l - 2)) ||
  (Nat.ble 2 a && Nat.ble b j && a + 1 == b) ||
  (Nat.ble (j + 1) a && Nat.ble b (j + k - 1) && a + 1 == b) ||
  (Nat.ble (j + k) a && Nat.ble b (j + k + l - 2) && a + 1 == b)

private lemma theta3DirAdj_iff {j k l a b : ℕ} :
    theta3DirAdj j k l a b = true ↔
      (a = 0 ∧ (b = 2 ∨ b = j + 1 ∨ b = j + k)) ∨
      (a = 1 ∧ (b = j ∨ b = j + k - 1 ∨ b = j + k + l - 2)) ∨
      (2 ≤ a ∧ b ≤ j ∧ a + 1 = b) ∨
      (j + 1 ≤ a ∧ b ≤ j + k - 1 ∧ a + 1 = b) ∨
      (j + k ≤ a ∧ b ≤ j + k + l - 2 ∧ a + 1 = b) := by
  simp only [theta3DirAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq,
    or_assoc, and_assoc]

private lemma theta3DirAdj_lt_two {j k l a b : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hb : b < 2) : theta3DirAdj j k l a b = false := by
  by_contra h; have := theta3DirAdj_iff.mp (Bool.eq_true_of_not_eq_false h); omega

private lemma theta3DirAdj_zero {j k l b : ℕ} :
    theta3DirAdj j k l 0 b = true ↔ b = 2 ∨ b = j + 1 ∨ b = j + k := by
  rw [theta3DirAdj_iff]; omega

private lemma theta3DirAdj_one {j k l b : ℕ} (hj : 2 ≤ j) :
    theta3DirAdj j k l 1 b = true ↔ b = j ∨ b = j + k - 1 ∨ b = j + k + l - 2 := by
  rw [theta3DirAdj_iff]; omega

private lemma theta3DirAdj_ge_two {j k l a b : ℕ} (ha : 2 ≤ a) :
    theta3DirAdj j k l a b = true ↔
      a + 1 = b ∧ ((2 ≤ a ∧ b ≤ j) ∨ (j + 1 ≤ a ∧ b ≤ j + k - 1) ∨
        (j + k ≤ a ∧ b ≤ j + k + l - 2)) := by
  rw [theta3DirAdj_iff]; omega

private def theta3ToNat (j k l : ℕ) :
    (Fin 2 ⊕ Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) → ℕ
  | Sum.inl 0 => 0
  | Sum.inl 1 => 1
  | Sum.inr ⟨0, i⟩ => 2 + i.1
  | Sum.inr ⟨1, i⟩ => j + 1 + i.1
  | Sum.inr ⟨2, i⟩ => j + k + i.1

private lemma theta3ToNat_lt {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (u : Fin 2 ⊕ Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) :
    theta3ToNat j k l u < j + k + l - 1 := by
  rcases u with a | ⟨e, i⟩
  · fin_cases a <;> dsimp [theta3ToNat] <;> omega
  · fin_cases e <;> (have := i.2; dsimp [theta3ToNat] at *; omega)

private def theta3IsoFin (j k l : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    theta3 j k l ≃g graphOfNat (j + k + l - 1) (theta3DirAdj j k l) where
  toFun u := ⟨theta3ToNat j k l u, theta3ToNat_lt hj hk hl u⟩
  invFun v :=
    if h0 : v.1 = 0 then Sum.inl 0
    else if h1 : v.1 = 1 then Sum.inl 1
    else if hA : v.1 ≤ j then Sum.inr ⟨0, ⟨v.1 - 2, by change v.1 - 2 < j - 1; omega⟩⟩
    else if hB : v.1 ≤ j + k - 1 then
      Sum.inr ⟨1, ⟨v.1 - (j + 1), by change v.1 - (j + 1) < k - 1; omega⟩⟩
    else Sum.inr ⟨2, ⟨v.1 - (j + k), by change v.1 - (j + k) < l - 1; omega⟩⟩
  left_inv u := by
    rcases u with a | ⟨e, i⟩
    · fin_cases a <;> rfl
    · fin_cases e <;>
        (have hi := i.2; dsimp only [theta3ToNat] at *; split_ifs <;>
          first
          | (dsimp at hi; omega)
          | exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))))
  right_inv v := by dsimp only; split_ifs <;> exact Fin.ext (by dsimp [theta3ToNat]; omega)
  map_rel_iff' {u v} := by
    have hsym : ∀ a b : ℕ, symAdjNat (theta3DirAdj j k l) a b = true ↔
        a ≠ b ∧ (theta3DirAdj j k l a b = true ∨ theta3DirAdj j k l b a = true) := fun a b ↦ by
      simp [symAdjNat]
    have h_inl_inr : ∀ (a : Fin 2) (q : Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)),
        symAdjNat (theta3DirAdj j k l) (theta3ToNat j k l (Sum.inl a))
          (theta3ToNat j k l (Sum.inr q)) = true ↔ (theta3 j k l).Adj (Sum.inl a) (Sum.inr q) := by
      intro a ⟨e, i⟩; rw [thetaGraph_adj_inl_inr, hsym]
      fin_cases a
      · fin_cases e
        all_goals
          have := i.2; dsimp [theta3ToNat] at *
          rw [theta3DirAdj_zero, theta3DirAdj_lt_two hj hk hl (by omega)]
          simp only [Bool.false_eq_true, or_false, Fin.ext_iff]; grind
      · fin_cases e
        all_goals
          have := i.2; dsimp [theta3ToNat] at *
          rw [theta3DirAdj_one hj, theta3DirAdj_lt_two hj hk hl (by omega)]
          simp only [Bool.false_eq_true, or_false, Fin.ext_iff]; grind
    change symAdjNat (theta3DirAdj j k l) (theta3ToNat j k l u) (theta3ToNat j k l v) = true ↔ _
    rcases u with a | ⟨e₁, i₁⟩ <;> rcases v with b | ⟨e₂, i₂⟩
    · rw [thetaGraph_adj_inl_inl, hsym]
      fin_cases a <;> fin_cases b
      all_goals
        first
        | (simp [theta3ToNat]; done)
        | (dsimp only [theta3ToNat]; rw [theta3DirAdj_lt_two hj hk hl (by omega),
            theta3DirAdj_lt_two hj hk hl (by omega)];
            simp only [Bool.false_eq_true, or_self, and_false, false_iff, not_and];
            rintro _ ⟨e, he⟩; fin_cases e <;> simp at he <;> omega)
    · exact h_inl_inr a ⟨e₂, i₂⟩
    · rw [(theta3 j k l).adj_comm, ← h_inl_inr b ⟨e₁, i₁⟩, hsym, hsym, ne_comm, or_comm]
    · rw [thetaGraph_adj_inr_inr, hsym]
      fin_cases e₁ <;> fin_cases e₂
      all_goals
        have := i₁.2; have := i₂.2; dsimp [theta3ToNat] at *
        rw [theta3DirAdj_ge_two (by omega), theta3DirAdj_ge_two (by omega)]
        simp only [Fin.ext_iff]; grind

private def checkSortedTriples (m j k l : ℕ) (adj : ℕ → ℕ → Bool)
    (t : List (ℕ × ℕ × ℕ)) : Bool :=
  let n := j + k + l - 1; let s := symAdjNat adj; let g := fun i ↦ t.getD i (0, 0, 0)
  (allBelow n fun u ↦ let (a, b, c) := g u; Nat.blt a b && Nat.blt b c && Nat.blt c m) &&
  (allBelow n fun u ↦ allBelow n fun v ↦ (u == v) || (g u != g v)) &&
  (allBelow n fun u ↦ let (a, b, c) := g u; s a b && s a c && s b c) &&
  (allBelow n fun u ↦ let (a, b, c) := g u;
    allBelow m fun d ↦ (d == a) || (d == b) || (d == c) || !(s d a && s d b && s d c)) &&
  (allBelow m fun x ↦ anyBelow m fun y ↦ s x y) &&
  (allBelow m fun x ↦ allBelow m fun y ↦
    !(Nat.blt x y && s x y) || anyBelow m fun z ↦ s x z && s y z) &&
  (allBelow m fun a ↦ allBelow m fun b ↦ !(Nat.blt a b && s a b) ||
    allBelow m fun c ↦ !(Nat.blt b c && s a c && s b c) ||
      anyBelow m (fun d ↦ (d != a) && (d != b) && (d != c) && s d a && s d b && s d c) ||
      anyBelow n (fun u ↦ g u == (a, b, c))) &&
  (allBelow n fun u ↦ allBelow n fun v ↦
    symAdjNat (theta3DirAdj j k l) u v == (tripleInterNat (g u) (g v) == 2))

private def checkK4Free (m : ℕ) (adj : ℕ → ℕ → Bool) : Bool :=
  let s := symAdjNat adj
  allBelow m fun a ↦ allBelow m fun b ↦ !(Nat.blt a b && s a b) ||
    allBelow m fun c ↦ !(Nat.blt b c && s a c && s b c) ||
      allBelow m fun d ↦ !(Nat.blt c d && s a d && s b d && s c d)

private lemma checkedTriples_props {m j k l : ℕ} [NeZero m]
    {adj : ℕ → ℕ → Bool} {t : List (ℕ × ℕ × ℕ)}
    (hchk : checkSortedTriples m j k l adj t = true) :
    ∃ φ : Fin (j + k + l - 1) ↪ Finset (Fin m),
      (∀ u, Maximal (graphOfNat m adj).IsClique (φ u : Set (Fin m))) ∧
      (∀ u, (φ u).card = 3) ∧
      (∀ T : Finset (Fin m), Maximal (graphOfNat m adj).IsClique (T : Set (Fin m)) →
        T.card ≤ 3 → ∃ u, φ u = T) ∧
      (∀ u v, (graphOfNat (j + k + l - 1) (theta3DirAdj j k l)).Adj u v ↔
        (φ u ∩ φ v).card = 2) := by
  simp only [checkSortedTriples, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  rw [allBelow_eq_true] at h1 h2 h3 h4 h5 h6 h7 h8
  let g := fun i ↦ t.getD i (0, 0, 0)
  have hlt : ∀ u : Fin (j + k + l - 1),
      (g u.1).1 < (g u.1).2.1 ∧ (g u.1).2.1 < (g u.1).2.2 ∧ (g u.1).2.2 < m := fun u ↦ by
    have hu := h1 u.1 u.2; simp only [Bool.and_eq_true, Nat.blt_eq] at hu
    exact ⟨hu.1.1, hu.1.2, hu.2⟩
  let mkF : Fin (j + k + l - 1) → Fin m × Fin m × Fin m := fun u ↦
    (⟨(g u.1).1, by have := hlt u; omega⟩, ⟨(g u.1).2.1, by have := hlt u; omega⟩,
      ⟨(g u.1).2.2, (hlt u).2.2⟩)
  let f : Fin (j + k + l - 1) → Finset (Fin m) := fun u ↦ {(mkF u).1, (mkF u).2.1, (mkF u).2.2}
  have hf_inj : Function.Injective f := by
    intro u v huv; have hu := hlt u; have hv := hlt v
    have hm1 : (mkF u).1 ∈ f v := huv ▸ by simp [f]
    have hm2 : (mkF u).2.1 ∈ f v := huv ▸ by simp [f]
    have hm3 : (mkF u).2.2 ∈ f v := huv ▸ by simp [f]
    have hm1' : (mkF v).1 ∈ f u := huv.symm ▸ by simp [f]
    have hm3' : (mkF v).2.2 ∈ f u := huv.symm ▸ by simp [f]
    simp only [f, mkF, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff] at hm1 hm2 hm3 hm1' hm3'
    have hge : g u.1 = g v.1 := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    have h2' := (allBelow_eq_true.mp (h2 u.1 u.2)) v.1 v.2
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2'
    exact h2'.elim Fin.ext (fun hne ↦ (hne hge).elim)
  refine ⟨⟨f, hf_inj⟩, ?_, ?_, ?_, ?_⟩
  · intro u; rw [maximal_isClique_iff]
    refine ⟨isClique_triple_iff.mpr ?_, fun d hd ↦ ?_⟩
    · have hu := h3 u.1 u.2; simp only [Bool.and_eq_true] at hu
      exact ⟨fun _ ↦ hu.1.1, fun _ ↦ hu.1.2, fun _ ↦ hu.2⟩
    · simp only [f, mkF, g, Function.Embedding.coeFn_mk, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hd
      have hd' := (allBelow_eq_true.mp (h4 u.1 u.2)) d.1 d.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
        hd.1, hd.2.1, hd.2.2, false_or] at hd'
      rcases hd' with (ha | hb) | hc
      · exact ⟨(mkF u).1, by simp [f], fun h ↦ Bool.false_ne_true (ha.symm.trans h)⟩
      · exact ⟨(mkF u).2.1, by simp [f], fun h ↦ Bool.false_ne_true (hb.symm.trans h)⟩
      · exact ⟨(mkF u).2.2, by simp [f], fun h ↦ Bool.false_ne_true (hc.symm.trans h)⟩
  · intro u; have hu := hlt u
    exact card_triple_eq_three (by simp [mkF, Fin.ext_iff]; omega)
      (by simp [mkF, Fin.ext_iff]; omega) (by simp [mkF, Fin.ext_iff]; omega)
  · intro T hT hTle
    have hno1 : ∀ x : Fin m, ∃ y : Fin m, (graphOfNat m adj).Adj x y := fun x ↦ by
      obtain ⟨y, hy, hadj⟩ := anyBelow_eq_true.mp (h5 x.1 x.2); exact ⟨⟨y, hy⟩, hadj⟩
    have hno2_lt : ∀ x y : Fin m, x < y → (graphOfNat m adj).Adj x y →
        ∃ z : Fin m, (graphOfNat m adj).Adj x z ∧ (graphOfNat m adj).Adj y z := fun x y hxy ha ↦ by
      have ha' : symAdjNat adj x.1 y.1 = true := ha
      have hxy' := (allBelow_eq_true.mp (h6 x.1 x.2)) y.1 y.2
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        Nat.blt_eq.mpr hxy, ha', or_self, Bool.true_eq_false, false_or] at hxy'
      obtain ⟨z, hz, hxz⟩ := anyBelow_eq_true.mp hxy'
      simp only [Bool.and_eq_true] at hxz; exact ⟨⟨z, hz⟩, hxz.1, hxz.2⟩
    have hno2 : ∀ x y : Fin m, (graphOfNat m adj).Adj x y →
        ∃ z : Fin m, (graphOfNat m adj).Adj x z ∧ (graphOfNat m adj).Adj y z := fun x y hxy ↦
      (lt_or_gt_of_ne hxy.ne).elim (fun h ↦ hno2_lt x y h hxy)
        (fun h ↦ let ⟨z, h1, h2⟩ := hno2_lt y x h hxy.symm; ⟨z, h2, h1⟩)
    have h3c : T.card = 3 := card_eq_three_of_maximal_isClique_le_three hno1 hno2 hT hTle
    let e := T.orderEmbOfFin h3c; let a := e 0; let b := e 1; let c := e 2
    have hab : a < b := e.strictMono (by decide); have hbc : b < c := e.strictMono (by decide)
    have hm : ∀ i : Fin 3, e i ∈ T := Finset.orderEmbOfFin_mem T h3c
    have hTeq : T = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                     rcases hx with rfl | rfl | rfl; exacts [hm 0, hm 1, hm 2])
      (by rw [h3c, card_triple_eq_three (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc))
            (ne_of_lt hbc)])).symm
    have h_ab : symAdjNat adj a.1 b.1 = true := hT.prop (hm 0) (hm 1) (ne_of_lt hab)
    have h_ac : symAdjNat adj a.1 c.1 = true := hT.prop (hm 0) (hm 2) (ne_of_lt (lt_trans hab hbc))
    have h_bc : symAdjNat adj b.1 c.1 = true := hT.prop (hm 1) (hm 2) (ne_of_lt hbc)
    have h7' := (allBelow_eq_true.mp (h7 a.1 a.2)) b.1 b.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Nat.blt_eq.mpr hab, h_ab, or_self, Bool.true_eq_false, false_or] at h7'
    have h7'' := (allBelow_eq_true.mp h7') c.1 c.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Nat.blt_eq.mpr hbc, h_ac, h_bc, or_self, Bool.true_eq_false, false_or] at h7''
    rcases h7'' with hex_d | hex_u
    · exfalso; obtain ⟨d, hd, hcond⟩ := anyBelow_eq_true.mp hex_d
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      have hdT : (⟨d, hd⟩ : Fin m) ∉ T := by
        rw [hTeq]; simp [Fin.ext_iff, hcond.1.1.1.1.1, hcond.1.1.1.1.2, hcond.1.1.1.2]
      obtain ⟨u, huT, hnu⟩ := (maximal_isClique_iff.mp hT).2 ⟨d, hd⟩ hdT
      simp only [hTeq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at huT
      rcases huT with rfl | rfl | rfl
      · exact hnu hcond.1.1.2
      · exact hnu hcond.1.2
      · exact hnu hcond.2
    · obtain ⟨u, hu, heq⟩ := anyBelow_eq_true.mp hex_u; simp only [beq_iff_eq] at heq
      refine ⟨⟨u, hu⟩, ?_⟩
      simp only [f, Function.Embedding.coeFn_mk, hTeq,
        show (mkF ⟨u, hu⟩).1 = a from Fin.ext (congrArg Prod.fst heq),
        show (mkF ⟨u, hu⟩).2.1 = b from Fin.ext (congrArg (fun p ↦ p.2.1) heq),
        show (mkF ⟨u, hu⟩).2.2 = c from Fin.ext (congrArg (fun p ↦ p.2.2) heq)]
  · intro u v
    have h8' := (allBelow_eq_true.mp (h8 u.1 u.2)) v.1 v.2; simp only [beq_iff_eq] at h8'
    change symAdjNat (theta3DirAdj j k l) u.1 v.1 = true ↔ (f u ∩ f v).card = 2
    rw [h8', beq_iff_eq, card_inter_triple_nat (show (mkF u).1 < (mkF u).2.1 from (hlt u).1)
      (show (mkF u).2.1 < (mkF u).2.2 from (hlt u).2.1)]

private theorem cliqueFree_four_of_check {m : ℕ} {adj : ℕ → ℕ → Bool}
    (hk4 : checkK4Free m adj = true) : (graphOfNat m adj).CliqueFree 4 := by
  intro S ⟨hcl, h4⟩; let e := S.orderEmbOfFin h4
  have hab : e 0 < e 1 := e.strictMono (by decide); have hbc : e 1 < e 2 := e.strictMono (by decide)
  have hcd : e 2 < e 3 := e.strictMono (by decide); have hm := Finset.orderEmbOfFin_mem S h4
  have hadj : ∀ i j : Fin 4, i < j → symAdjNat adj (e i).1 (e j).1 = true :=
    fun i j hij ↦ hcl (hm i) (hm j) (ne_of_lt (e.strictMono hij))
  have h1 := (allBelow_eq_true.mp ((allBelow_eq_true.mp hk4) (e 0).1 (e 0).2)) (e 1).1 (e 1).2
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Nat.blt_eq.mpr hab,
    hadj 0 1 (by decide), or_self, Bool.true_eq_false, false_or] at h1
  have h2 := (allBelow_eq_true.mp h1) (e 2).1 (e 2).2
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Nat.blt_eq.mpr hbc,
    hadj 0 2 (by decide), hadj 1 2 (by decide), or_self, Bool.true_eq_false, false_or] at h2
  have h3 := (allBelow_eq_true.mp h2) (e 3).1 (e 3).2
  simp [Nat.blt_eq.mpr hcd, hadj 0 3 (by decide), hadj 1 3 (by decide), hadj 2 3 (by decide)] at h3

private theorem iGraphComplIsoOfCheck {m j k l : ℕ} [NeZero m]
    (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) (adj : ℕ → ℕ → Bool) (t : List (ℕ × ℕ × ℕ))
    (hchk : checkSortedTriples m j k l adj t = true) :
    Nonempty (iGraph (graphOfNat m adj)ᶜ ≃g theta3 j k l) := by
  have : Nonempty (Fin (j + k + l - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨φ, hmaxC, hcard, hcompC, hadjC⟩ := checkedTriples_props hchk
  exact ⟨(iGraphComplIsoOfMaxTriangles (graphOfNat m adj)
    (graphOfNat (j + k + l - 1) (theta3DirAdj j k l)) φ
    hmaxC hcard hcompC hadjC).symm.trans (theta3IsoFin j k l hj hk hl).symm⟩

private theorem alphaGraphComplIsoOfCheck {m j k l : ℕ} [NeZero m]
    (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) (adj : ℕ → ℕ → Bool) (t : List (ℕ × ℕ × ℕ))
    (hchk : checkSortedTriples m j k l adj t = true) (hk4 : checkK4Free m adj = true) :
    Nonempty (iGraph (graphOfNat m adj)ᶜ ≃g theta3 j k l) ∧
      Nonempty (alphaGraph (graphOfNat m adj)ᶜ ≃g theta3 j k l) := by
  have : Nonempty (Fin (j + k + l - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨φ, hmaxC, hcard, hcompC, hadjC⟩ := checkedTriples_props hchk
  exact ⟨iGraphComplIsoOfCheck hj hk hl adj t hchk,
    ⟨(alphaGraphComplIsoOfMaxTriangles (graphOfNat m adj)
      (graphOfNat (j + k + l - 1) (theta3DirAdj j k l)) φ
      hmaxC hcard hcompC hadjC (cliqueFree_four_of_check hk4)).symm.trans
      (theta3IsoFin j k l hj hk hl).symm⟩⟩

/-! ## Fixed Complement Seed Graphs from Section 5 -/

/-! ### Construction 5.12 & Lemma 5.13: $\Theta\langle 2, 4, 4\rangle$ -/

private def adj244 (a b : ℕ) : Bool :=
  match a, b with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 => true
  | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 1 | 1, 4 => true
  | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 8, 7 | 8, 2 | 8, 3 | 9, 0 | 9, 1 | 9, 4 => true
  | _, _ => false

/-- The 10-vertex complement seed graph $\overline{G}$ of Construction 5.12 (`con:c:thet244`)
for $\Theta\langle 2, 4, 4\rangle$: `0..6` are $w_0, \dots, w_6$, `7` is $v$, `8` is $z$,
and `9` is $z'$. -/
def seedCompl244 : SimpleGraph (Fin 10) := graphOfNat 10 adj244

/-- Lemma 5.13 (`lem:c:thet244`): $\mathscr{I}(G) \cong \Theta\langle 2, 4, 4\rangle$. -/
theorem lem_c_thet244 : Nonempty (iGraph seedCompl244ᶜ ≃g theta3 2 4 4) :=
  iGraphComplIsoOfCheck (by omega) (by omega) (by omega) adj244
    [(0, 1, 2), (0, 3, 4), (0, 2, 3), (0, 1, 6), (0, 5, 6), (0, 4, 5),
      (1, 2, 7), (1, 4, 7), (3, 4, 7)] rfl

theorem isIGraph_theta3_2_4_4 : IsIGraph (theta3 2 4 4) :=
  let ⟨e⟩ := lem_c_thet244; isIGraph_of_finite_seed seedCompl244ᶜ e.symm

/-! ### Lemma 5.17: $\Theta\langle 3, 3, 4\rangle$ -/

private def adj334 (a b : ℕ) : Bool :=
  match a, b with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 => true
  | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 1 | 2, 5 => true
  | 7, 1 | 7, 2 | 7, 4 | 7, 5 | 8, 0 | 8, 2 | 8, 5 => true
  | _, _ => false

/-- The 9-vertex complement seed graph $\overline{G}$ of Figure `fig:c:thet334comp` for
$\Theta\langle 3, 3, 4\rangle$: `0..6` are the wheel $W_7$, `7` is $v_7$, and `8` is $v_0$. -/
def seedCompl334 : SimpleGraph (Fin 9) := graphOfNat 9 adj334

/-- Lemma 5.17 (`lem:c:thet334`): $\mathscr{I}(G) \cong \Theta\langle 3, 3, 4\rangle$. -/
theorem lem_c_thet334 : Nonempty (iGraph seedCompl334ᶜ ≃g theta3 3 3 4) :=
  iGraphComplIsoOfCheck (by omega) (by omega) (by omega) adj334
    [(0, 1, 2), (0, 4, 5), (0, 2, 3), (0, 3, 4), (0, 1, 6), (0, 5, 6),
      (1, 2, 7), (2, 5, 7), (4, 5, 7)] rfl

theorem isIGraph_theta3_3_3_4 : IsIGraph (theta3 3 3 4) :=
  let ⟨e⟩ := lem_c_thet334; isIGraph_of_finite_seed seedCompl334ᶜ e.symm

/-! ### Construction 5.18 & Lemma 5.19: $\Theta\langle 3, 3, 5\rangle$ -/

private def adj335 (a b : ℕ) : Bool :=
  match a, b with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 => true
  | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 1 => true
  | 7, 8 | 7, 1 | 7, 2 | 7, 5 | 8, 2 | 8, 4 | 8, 5 => true
  | _, _ => false

/-- The 9-vertex complement seed graph $\overline{G_{3,3,5}}$ of Construction 5.18
(`con:c:thet335`): `0..6` are $w_0, \dots, w_6$, `7` is $v_1$, and `8` is $v_2$. -/
def seedCompl335 : SimpleGraph (Fin 9) := graphOfNat 9 adj335

/-- Lemma 5.19 (`lem:c:thet335`): $\mathscr{I}(G_{3,3,5}) \cong \mathscr{A}(G_{3,3,5}) \cong
\Theta\langle 3, 3, 5\rangle$. -/
theorem lem_c_thet335 :
    Nonempty (iGraph seedCompl335ᶜ ≃g theta3 3 3 5) ∧
      Nonempty (alphaGraph seedCompl335ᶜ ≃g theta3 3 3 5) :=
  alphaGraphComplIsoOfCheck (by omega) (by omega) (by omega) adj335
    [(0, 1, 2), (0, 4, 5), (0, 2, 3), (0, 3, 4), (0, 1, 6), (0, 5, 6),
      (1, 2, 7), (2, 7, 8), (5, 7, 8), (4, 5, 8)] rfl rfl

theorem isIGraph_theta3_3_3_5 : IsIGraph (theta3 3 3 5) :=
  let ⟨⟨e⟩, _⟩ := lem_c_thet335; isIGraph_of_finite_seed seedCompl335ᶜ e.symm

theorem isAlphaGraph_theta3_3_3_5 : IsAlphaGraph (theta3 3 3 5) :=
  let ⟨_, ⟨e⟩⟩ := lem_c_thet335; isAlphaGraph_of_finite_seed seedCompl335ᶜ e.symm

/-! ### Construction 5.21 & Lemma 5.22: $\Theta\langle 3, 4, 4\rangle$ -/

private def adj344 (a b : ℕ) : Bool :=
  match a, b with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 => true
  | 1, 2 | 2, 7 | 7, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 1 | 1, 4 => true
  | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 9, 0 | 9, 1 | 9, 4 => true
  | _, _ => false

/-- The 10-vertex complement seed graph $\overline{G_{3,4,4}}$ of Construction 5.21
(`con:c:thet344`): `0..6` are $w_0, \dots, w_6$, `7` is $u_1$, `8` is $v$, and `9` is $z'$. -/
def seedCompl344 : SimpleGraph (Fin 10) := graphOfNat 10 adj344

/-- Lemma 5.22 (`lem:c:thet344`): $\mathscr{I}(G_{3,4,4}) \cong \Theta\langle 3, 4, 4\rangle$. -/
theorem lem_c_thet344 : Nonempty (iGraph seedCompl344ᶜ ≃g theta3 3 4 4) :=
  iGraphComplIsoOfCheck (by omega) (by omega) (by omega) adj344
    [(0, 1, 2), (0, 3, 4), (0, 2, 7), (0, 3, 7), (0, 1, 6), (0, 5, 6), (0, 4, 5),
      (1, 2, 8), (1, 4, 8), (3, 4, 8)] rfl

theorem isIGraph_theta3_3_4_4 : IsIGraph (theta3 3 4 4) :=
  let ⟨e⟩ := lem_c_thet344; isIGraph_of_finite_seed seedCompl344ᶜ e.symm

/-! ### Construction 5.25 & Lemma 5.26: $\Theta\langle 3, 5, 5\rangle$ -/

private def adj355 (a b : ℕ) : Bool :=
  match a, b with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 9 | 0, 10 => true
  | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 9 | 9, 10 | 10, 1 => true
  | 7, 8 | 7, 1 | 7, 2 | 7, 5 | 8, 2 | 8, 4 | 8, 5 => true
  | _, _ => false

/-- The 11-vertex complement seed graph $\overline{G_{3,5,5}}$ of Construction 5.25
(`con:c:thet355`): obtained from `seedCompl335` by subdividing $w_1 w_6$ twice with $w_7 = 9$ and
$w_8 = 10$ joined to $w_0 = 0$. -/
def seedCompl355 : SimpleGraph (Fin 11) := graphOfNat 11 adj355

/-- Lemma 5.26 (`lem:c:thet355`): $\mathscr{I}(G_{3,5,5}) \cong \mathscr{A}(G_{3,5,5}) \cong
\Theta\langle 3, 5, 5\rangle$. -/
theorem lem_c_thet355 :
    Nonempty (iGraph seedCompl355ᶜ ≃g theta3 3 5 5) ∧
      Nonempty (alphaGraph seedCompl355ᶜ ≃g theta3 3 5 5) :=
  alphaGraphComplIsoOfCheck (by omega) (by omega) (by omega) adj355
    [(0, 1, 2), (0, 4, 5), (0, 2, 3), (0, 3, 4), (0, 1, 10), (0, 9, 10), (0, 6, 9), (0, 5, 6),
      (1, 2, 7), (2, 7, 8), (5, 7, 8), (4, 5, 8)] rfl rfl

theorem isIGraph_theta3_3_5_5 : IsIGraph (theta3 3 5 5) :=
  let ⟨⟨e⟩, _⟩ := lem_c_thet355; isIGraph_of_finite_seed seedCompl355ᶜ e.symm

theorem isAlphaGraph_theta3_3_5_5 : IsAlphaGraph (theta3 3 5 5) :=
  let ⟨_, ⟨e⟩⟩ := lem_c_thet355; isAlphaGraph_of_finite_seed seedCompl355ᶜ e.symm

/-! ### Construction 5.27 & Lemma 5.28: $\Theta\langle 4, 4, 4\rangle$ -/

private def adj444 (a b : ℕ) : Bool :=
  match a, b with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 10 => true
  | 1, 2 | 2, 7 | 7, 10 | 10, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 1 | 1, 4 => true
  | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 9, 0 | 9, 1 | 9, 4 => true
  | _, _ => false

/-- The 11-vertex complement seed graph $\overline{G_{4,4,4}}$ of Construction 5.27
(`con:c:thet444`): obtained from `seedCompl344` by subdividing $u_1 w_3$ with $u_2 = 10$ joined
to $w_0 = 0$. -/
def seedCompl444 : SimpleGraph (Fin 11) := graphOfNat 11 adj444

/-- Lemma 5.28 (`lem:c:thet444`): $\mathscr{I}(G_{4,4,4}) \cong \Theta\langle 4, 4, 4\rangle$. -/
theorem lem_c_thet444 : Nonempty (iGraph seedCompl444ᶜ ≃g theta3 4 4 4) :=
  iGraphComplIsoOfCheck (by omega) (by omega) (by omega) adj444
    [(0, 1, 2), (0, 3, 4), (0, 2, 7), (0, 7, 10), (0, 3, 10), (0, 1, 6), (0, 5, 6), (0, 4, 5),
      (1, 2, 8), (1, 4, 8), (3, 4, 8)] rfl

theorem isIGraph_theta3_4_4_4 : IsIGraph (theta3 4 4 4) :=
  let ⟨e⟩ := lem_c_thet444; isIGraph_of_finite_seed seedCompl444ᶜ e.symm

/-! ### Construction 5.29 & Lemma 5.30: $\Theta\langle j, k, 5\rangle$ for $4 \le j \le k \le 5$ -/

private def adjjk5 (j k a b : ℕ) : Bool :=
  let kSub := k - 3; let jSub := j - 3; let kEnd := 9 + kSub
  (a == 0 && ((Nat.ble 1 b && Nat.ble b 6) || Nat.ble 9 b)) ||
  (a == 1 && b == 2) || (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 6) ||
  (if kSub == 0 then (a == 6 && b == 1)
   else (a == 6 && b == 9) || (a == kEnd - 1 && b == 1) ||
        (Nat.ble 9 a && Nat.blt (a + 1) kEnd && b == a + 1)) ||
  (if jSub == 0 then (a == 2 && b == 3)
   else (a == 2 && b == kEnd) || (a == kEnd + jSub - 1 && b == 3) ||
        (Nat.ble kEnd a && Nat.blt (a + 1) (kEnd + jSub) && b == a + 1)) ||
  (a == 7 && (b == 8 || b == 1 || b == 2 || b == 5)) ||
  (a == 8 && (b == 2 || b == 4 || b == 5))

/-- The $(j + k + 3)$-vertex complement seed graph $\overline{G_{j,k,5}}$ of Construction 5.29
(`con:c:thetjk5`) for $4 \le j \le k \le 5$: obtained from `seedCompl335` by subdividing
$w_1 w_6$ ($k - 3$) times and $w_2 w_3$ ($j - 3$) times and joining all new vertices to $w_0$. -/
def seedCompljk5 (j k : ℕ) : SimpleGraph (Fin (j + k + 3)) := graphOfNat (j + k + 3) (adjjk5 j k)

/-- Lemma 5.30 (`lem:c:thetjk5`): for $4 \le j \le k \le 5$,
$\mathscr{I}(G_{j,k,5}) \cong \mathscr{A}(G_{j,k,5}) \cong \Theta\langle j, k, 5\rangle$. -/
theorem lem_c_thetjk5 {j k : ℕ} (hj : 4 ≤ j) (hjk : j ≤ k) (hk : k ≤ 5) :
    Nonempty (iGraph (seedCompljk5 j k)ᶜ ≃g theta3 j k 5) ∧
      Nonempty (alphaGraph (seedCompljk5 j k)ᶜ ≃g theta3 j k 5) := by
  have hcases : (j = 4 ∧ k = 4) ∨ (j = 4 ∧ k = 5) ∨ (j = 5 ∧ k = 5) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact alphaGraphComplIsoOfCheck (by omega) (by omega) (by omega) (adjjk5 4 4)
      [(0, 1, 2), (0, 4, 5), (0, 2, 10), (0, 3, 10), (0, 3, 4), (0, 1, 9), (0, 6, 9), (0, 5, 6),
        (1, 2, 7), (2, 7, 8), (5, 7, 8), (4, 5, 8)] rfl rfl
  · exact alphaGraphComplIsoOfCheck (by omega) (by omega) (by omega) (adjjk5 4 5)
      [(0, 1, 2), (0, 4, 5), (0, 2, 11), (0, 3, 11), (0, 3, 4), (0, 1, 10), (0, 9, 10),
        (0, 6, 9), (0, 5, 6), (1, 2, 7), (2, 7, 8), (5, 7, 8), (4, 5, 8)] rfl rfl
  · exact alphaGraphComplIsoOfCheck (by omega) (by omega) (by omega) (adjjk5 5 5)
      [(0, 1, 2), (0, 4, 5), (0, 2, 11), (0, 11, 12), (0, 3, 12), (0, 3, 4), (0, 1, 10),
        (0, 9, 10), (0, 6, 9), (0, 5, 6), (1, 2, 7), (2, 7, 8), (5, 7, 8), (4, 5, 8)] rfl rfl

theorem isIGraph_theta3_jk5 {j k : ℕ} (hj : 4 ≤ j) (hjk : j ≤ k) (hk : k ≤ 5) :
    IsIGraph (theta3 j k 5) :=
  let ⟨⟨e⟩, _⟩ := lem_c_thetjk5 hj hjk hk; isIGraph_of_finite_seed (seedCompljk5 j k)ᶜ e.symm

theorem isAlphaGraph_theta3_jk5 {j k : ℕ} (hj : 4 ≤ j) (hjk : j ≤ k) (hk : k ≤ 5) :
    IsAlphaGraph (theta3 j k 5) :=
  let ⟨_, ⟨e⟩⟩ := lem_c_thetjk5 hj hjk hk; isAlphaGraph_of_finite_seed (seedCompljk5 j k)ᶜ e.symm

end

end Papers.arxiv_2305_17814
