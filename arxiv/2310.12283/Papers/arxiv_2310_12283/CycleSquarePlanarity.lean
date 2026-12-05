module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.Defs

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Planarity of Even Cycle Squares and Planar $(K_{3,3}+v)$-Minor-Freeness

This module establishes the topological planarity of even cycle squares $C_{2k}^2$ ($k \ge 3$),
the $4$-vertex-connectivity of all cycle squares $C_n^2$ ($n \ge 5$), and
$(K_{3,3}+v)$-minor-freeness of all topologically planar simple graphs under standard Lean axioms:

1. **`not_isMinor_k33PlusV_of_isTopologicallyPlanar`**: every topologically planar simple graph
   excludes $K_{3,3}+v$ as a minor.
2. **`cyclePowerGraph_two_adj_iff`, `cyclePowerShiftIso`**: cyclic adjacency characterization and
   shift automorphisms on `cyclePowerGraph n 2`.
3. **`isVertexConnected_four_cyclePowerGraph_two`**: every cycle square `cyclePowerGraph n 2`
   with `5 ≤ n` is $4$-vertex-connected.
4. **`isTopologicallyPlanar_cyclePowerGraph_even`,
   `isTopologicallyPlanar_of_inEvenCycleSquareClass`**: every even cycle square $C_{2k}^2$
   (`3 ≤ k`) admits an explicit Euler-characteristic-`2` rotation system and is therefore
   topologically planar.
-/

public section

namespace Papers.arxiv_2310_12283

open Equiv Equiv.Perm SimpleGraph TauCeti

/-- Every topologically planar simple graph excludes $K_{3,3}+v$ as a minor. -/
theorem not_isMinor_k33PlusV_of_isTopologicallyPlanar {V : Type*} {G : SimpleGraph V}
    (h : G.IsTopologicallyPlanar) : ¬ IsMinor k33PlusV G := fun hmin ↦
  h.not_isMinor_completeBipartiteGraph_fin3 (isMinor_completeBipartiteGraph_k33PlusV.trans hmin)

/-- Two vertices `x, y : Fin n` (`5 ≤ n`) are adjacent in `cyclePowerGraph n 2` iff `y` is reached
from `x`, or `x` from `y`, by advancing `1` or `2` steps modulo `n`. -/
theorem cyclePowerGraph_two_adj_iff {n : ℕ} (hn : 5 ≤ n) {x y : Fin n} :
    (cyclePowerGraph n 2).Adj x y ↔
      (x.val + 1) % n = y.val ∨ (x.val + 2) % n = y.val ∨
        (y.val + 1) % n = x.val ∨ (y.val + 2) % n = x.val := by
  rw [cyclePowerGraph_adj]
  have hx := x.isLt; have hy := y.isLt
  have hmod_ne : ∀ {a s : ℕ}, a < n → (s = 1 ∨ s = 2) → (a + s) % n ≠ a := fun {a s} ha hs ↦ by
    by_cases hlt : a + s < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨fun ⟨_, s, hs, hmod⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [Finset.mem_Icc] at hs
    rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl <;> rcases hmod with h1 | h1 <;>
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega)] at h1
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr (Or.inl h1.symm))
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr (Or.inr h1.symm))
  · refine ⟨?_, ?_⟩
    · rintro rfl; rcases h with h1 | h1 | h1 | h1
      · exact hmod_ne hx (Or.inl rfl) h1
      · exact hmod_ne hx (Or.inr rfl) h1
      · exact hmod_ne hx (Or.inl rfl) h1
      · exact hmod_ne hx (Or.inr rfl) h1
    · rcases h with h1 | h1 | h1 | h1
      · exact ⟨1, by simp, Or.inl (by rw [Nat.ModEq, Nat.mod_eq_of_lt hy, h1])⟩
      · exact ⟨2, by simp, Or.inl (by rw [Nat.ModEq, Nat.mod_eq_of_lt hy, h1])⟩
      · exact ⟨1, by simp, Or.inr (by rw [Nat.ModEq, Nat.mod_eq_of_lt hx, h1])⟩
      · exact ⟨2, by simp, Or.inr (by rw [Nat.ModEq, Nat.mod_eq_of_lt hx, h1])⟩

private def cycSucc {k : ℕ} (hk : 1 ≤ k) (m : Fin k) : Fin k :=
  if h : m.val + 1 < k then ⟨m.val + 1, h⟩ else ⟨0, hk⟩

private def cycPred {k : ℕ} (hk : 1 ≤ k) (m : Fin k) : Fin k :=
  if _ : 0 < m.val then ⟨m.val - 1, by omega⟩ else ⟨k - 1, by omega⟩

private lemma cycSucc_val {k : ℕ} (hk : 1 ≤ k) (m : Fin k) :
    (cycSucc hk m).val = if m.val + 1 < k then m.val + 1 else 0 := by
  dsimp only [cycSucc]; split_ifs <;> rfl

private lemma cycPred_val {k : ℕ} (hk : 1 ≤ k) (m : Fin k) :
    (cycPred hk m).val = if 0 < m.val then m.val - 1 else k - 1 := by
  dsimp only [cycPred]; split_ifs <;> rfl

private lemma cycPred_cycSucc {k : ℕ} (hk : 1 ≤ k) (m : Fin k) :
    cycPred hk (cycSucc hk m) = m := by
  have := m.isLt; ext; rw [cycPred_val, cycSucc_val]; split_ifs <;> omega

private lemma cycSucc_cycPred {k : ℕ} (hk : 1 ≤ k) (m : Fin k) :
    cycSucc hk (cycPred hk m) = m := by
  have := m.isLt; ext; rw [cycSucc_val, cycPred_val]; split_ifs <;> omega

private def evenRev {k : ℕ} (hk : 1 ≤ k) :
    (Fin k × Bool) × Fin 4 → (Fin k × Bool) × Fin 4
  | ((m, false), 0) => ((cycSucc hk m, false), 3)
  | ((m, false), 1) => ((m, true), 0)
  | ((m, false), 2) => ((cycPred hk m, true), 1)
  | ((m, false), 3) => ((cycPred hk m, false), 0)
  | ((m, true), 0) => ((m, false), 1)
  | ((m, true), 1) => ((cycSucc hk m, false), 2)
  | ((m, true), 2) => ((cycSucc hk m, true), 3)
  | ((m, true), 3) => ((cycPred hk m, true), 2)

private lemma evenRev_involutive {k : ℕ} (hk : 1 ≤ k) :
    Function.Involutive (evenRev hk) := fun ⟨⟨_, b⟩, i⟩ ↦ by
  cases b <;> fin_cases i <;> simp [evenRev, cycPred_cycSucc, cycSucc_cycPred]

private lemma cycSucc_ne_self {k : ℕ} (hk : 3 ≤ k) (m : Fin k) :
    cycSucc (by omega) m ≠ m := by
  have := m.isLt; intro h; have hv := congrArg Fin.val h
  rw [cycSucc_val] at hv; split_ifs at hv <;> omega

private lemma cycPred_ne_self {k : ℕ} (hk : 3 ≤ k) (m : Fin k) :
    cycPred (by omega) m ≠ m := by
  have := m.isLt; intro h; have hv := congrArg Fin.val h
  rw [cycPred_val] at hv; split_ifs at hv <;> omega

private lemma cycSucc_ne_cycPred {k : ℕ} (hk : 3 ≤ k) (m : Fin k) :
    cycSucc (by omega) m ≠ cycPred (by omega) m := by
  have := m.isLt; intro h; have hv := congrArg Fin.val h
  rw [cycSucc_val, cycPred_val] at hv; split_ifs at hv <;> omega

private lemma evenRev_fst_ne {k : ℕ} (hk : 3 ≤ k) (x : (Fin k × Bool) × Fin 4) :
    (evenRev (by omega) x).1 ≠ x.1 := by
  rcases x with ⟨⟨_, b⟩, i⟩
  cases b <;> fin_cases i <;> simp [evenRev, cycSucc_ne_self hk, cycPred_ne_self hk]

private lemma evenRev_fst_injective {k : ℕ} (hk : 3 ≤ k) (u : Fin k × Bool) :
    Function.Injective (fun i : Fin 4 ↦ (evenRev (by omega) (u, i)).1) := by
  rcases u with ⟨m, b⟩; intro i j hij
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [evenRev, cycSucc_ne_self hk, (cycSucc_ne_self hk m).symm, cycPred_ne_self hk,
      (cycPred_ne_self hk m).symm, cycSucc_ne_cycPred hk, (cycSucc_ne_cycPred hk m).symm] at hij ⊢

private def evenCycleSq {k : ℕ} (hk : 3 ≤ k) : SimpleGraph (Fin k × Bool) where
  Adj u v := ∃ i : Fin 4, (evenRev (by omega) (u, i)).1 = v
  symm := ⟨fun u v ⟨i, hi⟩ ↦ ⟨(evenRev (by omega) (u, i)).2, by
    have heq : (v, (evenRev (by omega) (u, i)).2) = evenRev (by omega) (u, i) :=
      Prod.ext hi.symm rfl
    rw [heq, evenRev_involutive (by omega) (u, i)]⟩⟩
  loopless := ⟨fun u ⟨i, hi⟩ ↦ evenRev_fst_ne hk (u, i) hi⟩

private def evenToFin {k : ℕ} (u : Fin k × Bool) : Fin (2 * k) :=
  ⟨2 * u.1.val + u.2.toNat, by have := u.1.isLt; cases u.2 <;> simp; omega⟩

private lemma evenToFin_val {k : ℕ} (u : Fin k × Bool) :
    (evenToFin u).val = 2 * u.1.val + u.2.toNat := rfl

private lemma mod_two_mul_of_lt {k a : ℕ} (ha : a < 4 * k) :
    a % (2 * k) = if a < 2 * k then a else a - 2 * k := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private def evenCycleSqIso {k : ℕ} (hk : 3 ≤ k) :
    evenCycleSq hk ≃g cyclePowerGraph (2 * k) 2 where
  toFun := evenToFin
  invFun x := (⟨x.val / 2, by have := x.isLt; omega⟩, decide (x.val % 2 = 1))
  left_inv := fun ⟨_, b⟩ ↦ by
    ext
    · cases b
      · simp [evenToFin]
      · simp [evenToFin]; omega
    · cases b <;> simp [evenToFin]
  right_inv x := by ext; simp [evenToFin]; by_cases h : x.val % 2 = 1 <;> simp [h] <;> omega
  map_rel_iff' := fun {u v} ↦ by
    rcases u with ⟨m₁, b₁⟩; rcases v with ⟨m₂, b₂⟩
    have hm₁ := m₁.isLt; have hm₂ := m₂.isLt
    change (cyclePowerGraph (2 * k) 2).Adj (evenToFin (m₁, b₁)) (evenToFin (m₂, b₂)) ↔
      ∃ i : Fin 4, (evenRev (by omega) ((m₁, b₁), i)).1 = (m₂, b₂)
    rw [cyclePowerGraph_two_adj_iff (by omega)]
    simp only [evenToFin_val]
    rw [mod_two_mul_of_lt (by cases b₁ <;> simp <;> omega),
      mod_two_mul_of_lt (by cases b₁ <;> simp <;> omega),
      mod_two_mul_of_lt (by cases b₂ <;> simp <;> omega),
      mod_two_mul_of_lt (by cases b₂ <;> simp <;> omega)]
    refine ⟨fun h ↦ ?_, fun ⟨i, heq⟩ ↦ ?_⟩
    · cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
      · rcases h with h | h | h | h
        · split_ifs at h <;> omega
        · exact ⟨0, Prod.ext (Fin.ext (by
            dsimp [evenRev]; rw [cycSucc_val]; split_ifs at h ⊢ <;> omega)) rfl⟩
        · split_ifs at h <;> omega
        · exact ⟨3, Prod.ext (Fin.ext (by
            dsimp [evenRev]; rw [cycPred_val]; split_ifs at h ⊢ <;> omega)) rfl⟩
      · rcases h with h | h | h | h
        · exact ⟨1, Prod.ext (Fin.ext (by dsimp [evenRev]; split_ifs at h <;> omega)) rfl⟩
        · split_ifs at h <;> omega
        · exact ⟨2, Prod.ext (Fin.ext (by
            dsimp [evenRev]; rw [cycPred_val]; split_ifs at h ⊢ <;> omega)) rfl⟩
        · split_ifs at h <;> omega
      · rcases h with h | h | h | h
        · exact ⟨1, Prod.ext (Fin.ext (by
            dsimp [evenRev]; rw [cycSucc_val]; split_ifs at h ⊢ <;> omega)) rfl⟩
        · split_ifs at h <;> omega
        · exact ⟨0, Prod.ext (Fin.ext (by dsimp [evenRev]; split_ifs at h <;> omega)) rfl⟩
        · split_ifs at h <;> omega
      · rcases h with h | h | h | h
        · split_ifs at h <;> omega
        · exact ⟨2, Prod.ext (Fin.ext (by
            dsimp [evenRev]; rw [cycSucc_val]; split_ifs at h ⊢ <;> omega)) rfl⟩
        · split_ifs at h <;> omega
        · exact ⟨3, Prod.ext (Fin.ext (by
            dsimp [evenRev]; rw [cycPred_val]; split_ifs at h ⊢ <;> omega)) rfl⟩
    · cases b₁ <;> fin_cases i <;>
        (obtain ⟨hm, hb⟩ := Prod.mk.inj heq; rw [← hm, ← hb];
         simp only [Bool.toNat_false, Bool.toNat_true])
      · right; left; rw [cycSucc_val]; split_ifs <;> omega
      · left; split_ifs <;> omega
      · right; right; left; rw [cycPred_val]; split_ifs <;> omega
      · right; right; right; rw [cycPred_val]; split_ifs <;> omega
      · right; right; left; split_ifs <;> omega
      · left; rw [cycSucc_val]; split_ifs <;> omega
      · right; left; rw [cycSucc_val]; split_ifs <;> omega
      · right; right; right; rw [cycPred_val]; split_ifs <;> omega

private noncomputable def evenDartEquiv {k : ℕ} (hk : 3 ≤ k) :
    ((Fin k × Bool) × Fin 4) ≃ (evenCycleSq hk).Dart :=
  Equiv.ofBijective (fun x ↦ ⟨(x.1, (evenRev (by omega) x).1), ⟨x.2, rfl⟩⟩)
    ⟨fun ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ h ↦ by
      have hu : u₁ = u₂ := congrArg (fun d : (evenCycleSq hk).Dart ↦ d.fst) h
      subst hu
      exact Prod.ext rfl (evenRev_fst_injective hk u₁
        (congrArg (fun d : (evenCycleSq hk).Dart ↦ d.snd) h)),
    fun ⟨⟨u, _⟩, ⟨i, hi⟩⟩ ↦ ⟨(u, i), Dart.ext _ _ (Prod.ext rfl hi)⟩⟩

private lemma evenDartEquiv_apply {k : ℕ} (hk : 3 ≤ k) (x : (Fin k × Bool) × Fin 4) :
    evenDartEquiv hk x = ⟨(x.1, (evenRev (by omega) x).1), ⟨x.2, rfl⟩⟩ := rfl

private def evenRot0 (k : ℕ) : Perm ((Fin k × Bool) × Fin 4) where
  toFun x := (x.1, x.2 + 1)
  invFun x := (x.1, x.2 - 1)
  left_inv x := Prod.ext rfl (add_sub_cancel_right x.2 1)
  right_inv x := Prod.ext rfl (sub_add_cancel x.2 1)

private def evenRevPerm {k : ℕ} (hk : 1 ≤ k) : Perm ((Fin k × Bool) × Fin 4) :=
  (evenRev_involutive hk).toPerm (evenRev hk)

private def evenFaceIdx {k : ℕ} (hk : 1 ≤ k) :
    (Fin k × Bool) × Fin 4 → (Fin k ⊕ Fin k) ⊕ Bool
  | ((m, false), 0) => .inl (.inl m)
  | ((m, false), 1) => .inl (.inr m)
  | ((m, false), 2) => .inl (.inl (cycPred hk m))
  | ((_m, false), 3) => .inr false
  | ((m, true), 0) => .inl (.inl m)
  | ((m, true), 1) => .inl (.inr (cycSucc hk m))
  | ((_m, true), 2) => .inr true
  | ((m, true), 3) => .inl (.inr m)

private def evenFaceRep {k : ℕ} (hk : 1 ≤ k) :
    (Fin k ⊕ Fin k) ⊕ Bool → (Fin k × Bool) × Fin 4
  | .inl (.inl m) => ((m, false), 0)
  | .inl (.inr m) => ((m, false), 1)
  | .inr false => ((⟨0, hk⟩, false), 3)
  | .inr true => ((⟨0, hk⟩, true), 2)

private lemma orbitCount_evenFacePerm {k : ℕ} (hk : 3 ≤ k) :
    orbitCount (evenRevPerm (by omega) * evenRot0 k) = 2 * k + 2 := by
  let hk1 : 1 ≤ k := by omega
  let φ : Perm ((Fin k × Bool) × Fin 4) := evenRevPerm hk1 * evenRot0 k
  have hφ_apply : ∀ x, φ x = evenRev hk1 (x.1, x.2 + 1) := fun _ ↦ rfl
  have hinv_step : ∀ x, evenFaceIdx hk1 (φ x) = evenFaceIdx hk1 x := fun ⟨⟨_, b⟩, i⟩ ↦ by
    rw [hφ_apply]; cases b <;> fin_cases i <;>
      simp [evenRev, evenFaceIdx, cycPred_cycSucc, cycSucc_cycPred]
  have hinv_zpow : ∀ (z : ℤ) (x), evenFaceIdx hk1 ((φ ^ z) x) = evenFaceIdx hk1 x := fun z ↦ by
    induction z using Int.induction_on with
    | zero => intro x; simp
    | succ n ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih, hinv_step]
    | pred n ih =>
      intro x
      have h1 := hinv_step ((φ ^ (-(n : ℤ) - 1)) x)
      have hstep : φ ((φ ^ (-(n : ℤ) - 1)) x) = (φ ^ (-(n : ℤ))) x := by
        rw [← Perm.mul_apply, ← zpow_one_add]; ring_nf
      rw [hstep, ih] at h1; exact h1.symm
  have hpow_false : ∀ (n : ℕ) (hn : n < k),
      (φ ^ n) ((⟨0, hk1⟩, false), 3) = ((⟨n, hn⟩, false), 3) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; rw [pow_succ', Perm.mul_apply, ih (by omega), hφ_apply]
      change evenRev hk1 ((⟨n, _⟩, false), 0) = _
      simp only [evenRev, cycSucc, hn, ↓reduceDIte]
  have hpow_true : ∀ (n : ℕ) (m : Fin k) (_ : n ≤ m.val),
      (φ ^ n) ((m, true), 2) = ((⟨m.val - n, by have := m.isLt; omega⟩, true), 2) := by
    intro n; induction n with
    | zero => intro m _; simp
    | succ n ih =>
      intro m hn; rw [pow_succ', Perm.mul_apply, ih m (by omega), hφ_apply]
      change evenRev hk1 ((⟨m.val - n, _⟩, true), 3) = _
      have hpos : 0 < m.val - n := by omega
      simp only [evenRev, cycPred, hpos, ↓reduceDIte]; ext <;> simp; omega
  have hrep_sc : ∀ x, φ.SameCycle (evenFaceRep hk1 (evenFaceIdx hk1 x)) x := fun ⟨⟨m, b⟩, i⟩ ↦ by
    cases b <;> fin_cases i
    · exact Perm.SameCycle.refl _ _
    · exact Perm.SameCycle.refl _ _
    · exact ⟨2, by
        change φ (φ ((cycPred hk1 m, false), 0)) = _
        simp [hφ_apply, evenRev, cycSucc_cycPred]⟩
    · exact ⟨(m.val : ℤ), by
        change (φ ^ (m.val : ℤ)) ((⟨0, hk1⟩, false), 3) = _
        rw [zpow_natCast, hpow_false m.val m.isLt]; ext <;> simp⟩
    · exact ⟨1, by change φ ((m, false), 0) = _; simp [hφ_apply, evenRev]⟩
    · exact ⟨1, by
        change φ ((cycSucc hk1 m, false), 1) = _
        simp [hφ_apply, evenRev, cycPred_cycSucc]⟩
    · refine Perm.SameCycle.symm ⟨(m.val : ℤ), ?_⟩
      change (φ ^ (m.val : ℤ)) ((m, true), 2) = ((⟨0, hk1⟩, true), 2)
      rw [zpow_natCast, hpow_true m.val m le_rfl]; simp
    · exact ⟨2, by change φ (φ ((m, false), 1)) = _; simp [hφ_apply, evenRev, cycSucc_cycPred]⟩
  let eqv : Quotient (SameCycle.setoid φ) ≃ (Fin k ⊕ Fin k) ⊕ Bool :=
    { toFun := Quotient.lift (evenFaceIdx hk1) fun x y ⟨z, hz⟩ ↦ by rw [← hz, hinv_zpow]
      invFun := fun c ↦ ⟦evenFaceRep hk1 c⟧
      left_inv := Quotient.ind fun x ↦ Quotient.sound (hrep_sc x)
      right_inv := fun c ↦ by rcases c with (m | m) | (_ | _) <;> rfl }
  rw [orbitCount_def, Nat.card_congr eqv, Nat.card_eq_fintype_card]; simp; omega

private noncomputable def evenCycleSqPlanarRotation {k : ℕ} (hk : 3 ≤ k) :
    PlanarRotation (evenCycleSq hk) := by
  let ed := evenDartEquiv hk
  let hk1 : 1 ≤ k := by omega
  let rot : Perm (evenCycleSq hk).Dart := ed.permCongr (evenRot0 k)
  have h0 : ∀ (u : Fin k × Bool) (i : Fin 4), (evenRot0 k).SameCycle (u, 0) (u, i) := fun u i ↦ by
    fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
  have hrev_eq : ed.permCongr (evenRevPerm hk1) = dartRev (evenCycleSq hk) := by
    ext d : 1; obtain ⟨x, rfl⟩ := ed.surjective d
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, dartRev_apply]
    apply Dart.ext; simp only [ed, evenDartEquiv_apply, Dart.symm]
    exact Prod.ext rfl (congrArg Prod.fst (evenRev_involutive hk1 x))
  refine
    { rot := rot
      fst_rot := fun d ↦ by
        obtain ⟨x, rfl⟩ := ed.surjective d
        change (ed.permCongr (evenRot0 k) (ed x)).fst = (ed x).fst
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
      sameCycle_of_fst_eq := fun d₁ d₂ h12 ↦ by
        obtain ⟨⟨u₁, i₁⟩, rfl⟩ := ed.surjective d₁
        obtain ⟨⟨u₂, i₂⟩, rfl⟩ := ed.surjective d₂
        simp only [ed, evenDartEquiv_apply] at h12; subst h12
        obtain ⟨z, hz⟩ := (h0 u₁ i₁).symm.trans (h0 u₁ i₂)
        have hcz : ed.permCongr (evenRot0 k ^ z) = rot ^ z := by
          simpa only [Equiv.permCongrHom_coe] using map_zpow ed.permCongrHom (evenRot0 k) z
        exact ⟨z, by rw [← hcz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hz]⟩
      euler_eq_two := ?_ }
  have horb_rot : orbitCount rot = 2 * k := by
    rw [show rot = ed.permCongr (evenRot0 k) from rfl, Equiv.orbitCount_permCongr]
    have hzf : ∀ (m : ℤ) p, ((evenRot0 k ^ m) p).1 = p.1 := fun m ↦ by
      induction m using Int.induction_on with
      | zero => intro p; simp
      | succ n ih => intro p; rw [zpow_add_one, Perm.mul_apply, ih]; rfl
      | pred n ih => intro p; rw [zpow_sub_one, Perm.mul_apply, ih]; rfl
    let eqvV : Quotient (SameCycle.setoid (evenRot0 k)) ≃ Fin k × Bool :=
      { toFun := Quotient.lift Prod.fst fun x y ⟨z, hz⟩ ↦ by rw [← hz, hzf]
        invFun := fun u ↦ ⟦(u, 0)⟧
        left_inv := Quotient.ind fun ⟨u, i⟩ ↦ Quotient.sound (h0 u i)
        right_inv := fun _ ↦ rfl }
    rw [orbitCount_def, Nat.card_congr eqvV, Nat.card_eq_fintype_card]; simp [mul_comm]
  have hdart_card : Nat.card (evenCycleSq hk).Dart = 8 * k := by
    rw [Nat.card_congr ed.symm, Nat.card_eq_fintype_card]; simp; omega
  have hpm := (dartRev_isPerfectMatching (evenCycleSq hk)).two_mul_orbitCount
  rw [hdart_card] at hpm
  have horb_face : orbitCount (dartRev (evenCycleSq hk) * rot) = 2 * k + 2 := by
    rw [← hrev_eq, show rot = ed.permCongr (evenRot0 k) from rfl, ← Equiv.permCongr_mul,
      Equiv.orbitCount_permCongr]
    exact orbitCount_evenFacePerm hk
  rw [horb_rot, horb_face, hdart_card]; omega

private def finShift {n : ℕ} (s : ℕ) (x : Fin n) : Fin n :=
  ⟨(x.val + s) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by subst h; exact x.elim0)⟩

private lemma finShift_cancel {n : ℕ} (a b x : ℕ) (hx : x < n)
    (hab : (a + b) % n = 0) : ((x + a) % n + b) % n = x := by
  have h1 : (x + a) % n + b ≡ x + (a + b) [MOD n] := by
    rw [← Nat.add_assoc]; exact (Nat.mod_modEq (x + a) n).add_right b
  have h2 : x + (a + b) ≡ x + 0 [MOD n] :=
    Nat.ModEq.add_left x (by rw [Nat.ModEq, hab, Nat.zero_mod])
  have h3 : ((x + a) % n + b) % n = x % n := h1.trans h2
  rwa [Nat.mod_eq_of_lt hx] at h3

/-- Cyclic vertex shift automorphism on `cyclePowerGraph n 2` advancing coordinates by `s`. -/
def cyclePowerShiftIso (n s : ℕ) : cyclePowerGraph n 2 ≃g cyclePowerGraph n 2 where
  toFun := finShift s
  invFun := finShift (n - s % n)
  left_inv x := by
    have hs : s % n < n := Nat.mod_lt s (Nat.pos_of_ne_zero fun h ↦ by subst h; exact x.elim0)
    ext; refine finShift_cancel s (n - s % n) x.val x.isLt ?_
    have hmod := (Nat.mod_modEq s n).symm.add_right (n - s % n)
    rw [show s % n + (n - s % n) = n by omega] at hmod; simpa [Nat.ModEq] using hmod
  right_inv y := by
    have hs : s % n < n := Nat.mod_lt s (Nat.pos_of_ne_zero fun h ↦ by subst h; exact y.elim0)
    ext; refine finShift_cancel (n - s % n) s y.val y.isLt ?_
    have hmod := Nat.ModEq.add_left (n - s % n) (Nat.mod_modEq s n).symm
    rw [show (n - s % n) + s % n = n by omega] at hmod; simpa [Nat.ModEq] using hmod
  map_rel_iff' := fun {x y} ↦ by
    change (cyclePowerGraph n 2).Adj (finShift s x) (finShift s y) ↔ (cyclePowerGraph n 2).Adj x y
    simp only [cyclePowerGraph_adj]
    have hinj : Function.Injective (finShift (n := n) s) := fun a b hab ↦
      Fin.ext ((Nat.ModEq.add_right_cancel' s (congrArg Fin.val hab)).eq_of_lt_of_lt
        a.isLt b.isLt)
    refine and_congr hinj.ne_iff (exists_congr fun t ↦ and_congr_right fun _ ↦ ?_)
    have hcong : ∀ a b : Fin n,
        (finShift s b).val ≡ (finShift s a).val + t [MOD n] ↔ b.val ≡ a.val + t [MOD n] :=
      fun a b ↦ ⟨fun h ↦ Nat.ModEq.add_right_cancel' s
          (((Nat.mod_modEq (b.val + s) n).symm.trans h).trans
            (by rw [show (a.val + t) + s = (a.val + s) + t by omega]
                exact (Nat.mod_modEq (a.val + s) n).add_right t)),
        fun h ↦ by
          have h' := h.add_right s
          rw [show (a.val + t) + s = (a.val + s) + t by omega] at h'
          exact (Nat.mod_modEq (b.val + s) n).trans
            (h'.trans ((Nat.mod_modEq (a.val + s) n).symm.add_right t))⟩
    exact or_congr (hcong x y) (hcong y x)

/-- Coordinate value of `cyclePowerShiftIso n s x`. -/
theorem cyclePowerShiftIso_val (n s : ℕ) (x : Fin n) :
    (cyclePowerShiftIso n s x).val = (x.val + s) % n := by rfl

private lemma reachable_zero_of_at_most_one_in_Ioo {n : ℕ} (hn : 5 ≤ n)
    {s : Set (Fin n)} {r : ℕ} (hr : r < n) (h0 : (⟨0, by omega⟩ : Fin n) ∈ sᶜ)
    (h1 : (s ∩ {x : Fin n | 0 < x.val ∧ x.val < r}).ncard ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ r) (hks : (⟨k, by omega⟩ : Fin n) ∈ sᶜ),
      ((cyclePowerGraph n 2).induce sᶜ).Reachable ⟨⟨0, by omega⟩, h0⟩ ⟨⟨k, by omega⟩, hks⟩ := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hks
    by_cases hk0 : k = 0
    · subst hk0; exact Reachable.refl _
    · by_cases hk1 : k = 1
      · subst hk1
        exact Adj.reachable (G := (cyclePowerGraph n 2).induce sᶜ)
          ((cyclePowerGraph_two_adj_iff hn).mpr
            (Or.inl (show (0 + 1) % n = 1 from Nat.mod_eq_of_lt (by omega))))
      · let prev1 : Fin n := ⟨k - 1, by omega⟩
        by_cases hp1 : prev1 ∈ sᶜ
        · exact (ih (k - 1) (by omega) (by omega) hp1).trans
            (Adj.reachable (G := (cyclePowerGraph n 2).induce sᶜ)
              ((cyclePowerGraph_two_adj_iff hn).mpr (Or.inl (by
                change (k - 1 + 1) % n = k
                rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]))))
        · let prev2 : Fin n := ⟨k - 2, by omega⟩
          have hp2 : prev2 ∈ sᶜ := by
            by_cases hk2 : k = 2
            · subst hk2; exact h0
            · intro hp2s
              have hsub : ({prev2, prev1} : Set (Fin n)) ⊆
                  s ∩ {x : Fin n | 0 < x.val ∧ x.val < r} := by
                rintro x (rfl | rfl)
                · exact ⟨hp2s, by dsimp [prev2]; omega, by dsimp [prev2]; omega⟩
                · exact ⟨Set.notMem_compl_iff.mp hp1, by dsimp [prev1]; omega,
                    by dsimp [prev1]; omega⟩
              have hpair : ({prev2, prev1} : Set (Fin n)).ncard = 2 := Set.ncard_pair
                (fun h ↦ by have := congrArg Fin.val h; dsimp [prev1, prev2] at this; omega)
              have hle := hpair ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
              omega
          exact (ih (k - 2) (by omega) (by omega) hp2).trans
            (Adj.reachable (G := (cyclePowerGraph n 2).induce sᶜ)
              ((cyclePowerGraph_two_adj_iff hn).mpr (Or.inr (Or.inl (by
                change (k - 2 + 2) % n = k
                rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)])))))

/-- Every cycle square `cyclePowerGraph n 2` with `5 ≤ n` is $4$-vertex-connected. -/
theorem isVertexConnected_four_cyclePowerGraph_two {n : ℕ} (hn : 5 ≤ n) :
    (cyclePowerGraph n 2).IsVertexConnected 4 := by
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_cast,
    fun s hs ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩
  have hshift : ∀ (a b : Fin n) (ha : a ∈ sᶜ) (hb : b ∈ sᶜ),
      (let φ := cyclePowerShiftIso n (n - a.val)
       (φ '' s ∩ {x : Fin n | 0 < x.val ∧ x.val < (φ b).val}).ncard ≤ 1) →
      ((cyclePowerGraph n 2).induce sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hle
    let φ := cyclePowerShiftIso n (n - a.val)
    have hφa : φ a = ⟨0, by omega⟩ := Fin.ext (by
      change (a.val + (n - a.val)) % n = 0; rw [Nat.add_sub_of_le a.isLt.le, Nat.mod_self])
    let s' : Set (Fin n) := φ '' s
    have ha' : (⟨0, by omega⟩ : Fin n) ∈ s'ᶜ :=
      hφa ▸ (not_congr φ.injective.mem_set_image).mpr ha
    have hb' : φ b ∈ s'ᶜ := (not_congr φ.injective.mem_set_image).mpr hb
    have hr := reachable_zero_of_at_most_one_in_Ioo hn (φ b).isLt ha' hle (φ b).val le_rfl hb'
    let unshift : (cyclePowerGraph n 2).induce s'ᶜ →g (cyclePowerGraph n 2).induce sᶜ :=
      { toFun := fun x ↦ ⟨φ.symm x.1, fun hxs ↦ x.2 ⟨φ.symm x.1, hxs, φ.apply_symm_apply x.1⟩⟩
        map_rel' := fun hadj ↦ φ.symm.map_rel_iff.mpr hadj }
    have hreach := Reachable.map unshift hr
    have h1 : unshift ⟨⟨0, by omega⟩, ha'⟩ = ⟨a, ha⟩ :=
      Subtype.ext (by change φ.symm ⟨0, _⟩ = a; rw [← hφa, φ.symm_apply_apply])
    have h2 : unshift ⟨φ b, hb'⟩ = ⟨b, hb⟩ := Subtype.ext (φ.symm_apply_apply b)
    rwa [h1, h2] at hreach
  by_cases hab : u₁ = u₂
  · subst hab; exact Reachable.refl _
  · let φ₁ := cyclePowerShiftIso n (n - u₁.val)
    let φ₂ := cyclePowerShiftIso n (n - u₂.val)
    let S₁ : Set (Fin n) := {z ∈ s | 0 < (φ₁ z).val ∧ (φ₁ z).val < (φ₁ u₂).val}
    let S₂ : Set (Fin n) := {z ∈ s | 0 < (φ₂ z).val ∧ (φ₂ z).val < (φ₂ u₁).val}
    have hval_shift : ∀ u z : Fin n, (cyclePowerShiftIso n (n - u.val) z).val =
        if u.val ≤ z.val then z.val - u.val else z.val + n - u.val := fun u z ↦ by
      have := u.isLt; have := z.isLt; change (z.val + (n - u.val)) % n = _
      split_ifs with hle
      · rw [show z.val + (n - u.val) = (z.val - u.val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun z ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩ ↦ by
      change 0 < (cyclePowerShiftIso n (n - u₁.val) z).val at h1a
      change (cyclePowerShiftIso n (n - u₁.val) z).val <
        (cyclePowerShiftIso n (n - u₁.val) u₂).val at h1b
      change 0 < (cyclePowerShiftIso n (n - u₂.val) z).val at h2a
      change (cyclePowerShiftIso n (n - u₂.val) z).val <
        (cyclePowerShiftIso n (n - u₂.val) u₁).val at h2b
      rw [hval_shift u₁ z, hval_shift u₁ u₂] at h1b; rw [hval_shift u₁ z] at h1a
      rw [hval_shift u₂ z, hval_shift u₂ u₁] at h2b; rw [hval_shift u₂ z] at h2a
      have := u₁.isLt; have := u₂.isLt; have := z.isLt
      split_ifs at h1a h1b h2a h2b <;> omega
    have hcard_s : s.ncard ≤ 3 := by
      rw [← (Set.toFinite s).cast_ncard_eq] at hs; exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hs)
    have hsum : S₁.ncard + S₂.ncard ≤ 3 := by
      rw [← Set.ncard_union_eq hdisj]
      exact (Set.ncard_le_ncard (by rintro z (hz | hz) <;> exact hz.1)
        (Set.toFinite s)).trans hcard_s
    have himg : ∀ (φ : cyclePowerGraph n 2 ≃g cyclePowerGraph n 2) (r : ℕ),
        (φ '' s ∩ {x : Fin n | 0 < x.val ∧ x.val < r}) =
          φ '' {z ∈ s | 0 < (φ z).val ∧ (φ z).val < r} := fun φ r ↦ by
      ext y; refine ⟨?_, ?_⟩
      · rintro ⟨⟨z, hzs, rfl⟩, hy⟩; exact ⟨z, ⟨hzs, hy⟩, rfl⟩
      · rintro ⟨z, ⟨hzs, hz⟩, rfl⟩; exact ⟨⟨z, hzs, rfl⟩, hz⟩
    rcases (by omega : S₁.ncard ≤ 1 ∨ S₂.ncard ≤ 1) with h1 | h2
    · refine hshift u₁ u₂ hu₁ hu₂ ?_
      dsimp only; rw [himg φ₁, Set.ncard_image_of_injective _ φ₁.injective]; exact h1
    · refine (hshift u₂ u₁ hu₂ hu₁ ?_).symm
      dsimp only; rw [himg φ₂, Set.ncard_image_of_injective _ φ₂.injective]; exact h2

/-- Every even cycle square `cyclePowerGraph (2 * k) 2` with `3 ≤ k` is topologically planar. -/
theorem isTopologicallyPlanar_cyclePowerGraph_even {k : ℕ} (hk : 3 ≤ k) :
    (cyclePowerGraph (2 * k) 2).IsTopologicallyPlanar := by
  have hconn := (isVertexConnected_four_cyclePowerGraph_two (n := 2 * k) (by omega)).connected
    (by norm_cast)
  have hne : Nonempty (cyclePowerGraph (2 * k) 2).Dart :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), (cyclePowerGraph_two_adj_iff (by omega)).mpr
      (Or.inl (show (0 + 1) % (2 * k) = 1 from Nat.mod_eq_of_lt (by omega)))⟩⟩
  exact (isTopologicallyPlanar_iff_isWagnerPlanar _).mpr
    (((evenCycleSqPlanarRotation hk).ofIso (evenCycleSqIso hk)).isWagnerPlanar hconn hne)

/-- Every graph in `InEvenCycleSquareClass` is topologically planar. -/
theorem isTopologicallyPlanar_of_inEvenCycleSquareClass {V : Type*} {G : SimpleGraph V}
    (h : InEvenCycleSquareClass G) : G.IsTopologicallyPlanar := by
  obtain ⟨k, hk, ⟨e⟩⟩ := inEvenCycleSquareClass_iff.mp h
  exact e.isTopologicallyPlanar_iff.mpr (isTopologicallyPlanar_cyclePowerGraph_even hk)

end Papers.arxiv_2310_12283
