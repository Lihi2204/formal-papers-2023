module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Elif Tan,
   "Generalized Pell graphs", arXiv:2307.13317 (v2), https://arxiv.org/abs/2307.13317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import PaperLib.Combinatorics.SimpleGraph.CubePolynomial
public import Papers.arxiv_2307_13317.Defs
import Papers.arxiv_2307_13317.Embedding

/-!
# The Cube Polynomial of Generalized Pell Graphs

This module formalizes Section 5.1 ("The cube polynomial", `main.tex:877-953`) of
`arXiv:2307.13317v2`, using `SimpleGraph.cubePolynomial` and `SimpleGraph.inducedCubeCount`
from `PaperLib.Combinatorics.SimpleGraph.CubePolynomial` under standard Lean axioms:
- Initial cube polynomials $C_{\Pi_{0,k}}(x) = 1$ and $C_{\Pi_{1,k}}(x) = k + (k - 1) x$.
- **Proposition 5.1** (`main.tex:901-910`): the cube-polynomial recurrence
  $C_{\Pi_{n+2,k}}(x) = (k + (k - 1) x) C_{\Pi_{n+1,k}}(x) + (1 + x) C_{\Pi_{n,k}}(x)$
  for all $n \ge 0$ and $k \ge 2$.
- **Proposition 5.2** (`main.tex:914-921`): the formal generating function
  $\sum_{n \ge 0} C_{\Pi_{n,k}}(x) t^n = (1 - (k + (k - 1) x) t - (1 + x) t^2)^{-1}$.
- **Proposition 5.3** (`main.tex:946-953`): the explicit binomial sum formula and exact degree
  $\deg C_{\Pi_{n,k}}(x) = n$ for all $n \ge 0$ and $k \ge 2$.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 1. General Induced-Cube Helpers -/

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem bool_eq_of_ne_not {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem image_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {S₁ S₂ : Finset α} (h : S₁.image f = S₂.image f) : S₁ = S₂ := by
  ext x; constructor <;> intro hx
  · rcases Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hyx⟩
    exact hf hyx ▸ hy
  · rcases Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hyx⟩
    exact hf hyx ▸ hy

private theorem image_union_inj {α β : Type*} [DecidableEq β] {f g : α → β}
    (hf : Function.Injective f) (hfg : ∀ u v, f u ≠ g v) {S₁ S₂ : Finset α}
    (h : S₁.image f ∪ S₁.image g = S₂.image f ∪ S₂.image g) : S₁ = S₂ := by
  have sub : ∀ {A B : Finset α}, A.image f ∪ A.image g = B.image f ∪ B.image g → A ⊆ B :=
    fun heq u hu => by
      rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem f hu))
        with hm | hm <;> rcases Finset.mem_image.mp hm with ⟨v, hv, hvu⟩
      · exact hf hvu ▸ hv
      · exact (hfg u v hvu.symm).elim
  exact Finset.Subset.antisymm (sub h) (sub h.symm)

private theorem isInducedHypercube_image_iff_of_embedding {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf_inj : Function.Injective f)
    (hadj : ∀ u v, H.Adj (f u) (f v) ↔ G.Adj u v)
    {S : Finset V} {d : ℕ} :
    G.IsInducedHypercube d (S : Set V) ↔
      H.IsInducedHypercube d ((S.image f : Finset W) : Set W) := by
  classical
  simp only [SimpleGraph.isInducedHypercube_iff]
  let eS : G.induce (S : Set V) ≃g H.induce ((S.image f : Finset W) : Set W) :=
    { toFun := fun x => ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem f x.2)⟩
      invFun := fun y =>
        let h := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        ⟨h.choose, Finset.mem_coe.mpr h.choose_spec.1⟩
      left_inv := fun x => Subtype.ext (hf_inj (Finset.mem_image.mp
        (Finset.mem_coe.mp (Finset.mem_coe.mpr (Finset.mem_image_of_mem f x.2)))).choose_spec.2)
      right_inv := fun y => Subtype.ext (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose_spec.2
      map_rel_iff' := fun {x y} => hadj x.1 y.1 }
  exact ⟨fun ⟨iso⟩ => ⟨eS.symm.trans iso⟩, fun ⟨iso⟩ => ⟨eS.trans iso⟩⟩

private theorem isInducedHypercube_succ_of_prism {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f₀ f₁ : V → W) (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (hdisj : ∀ u v, f₀ u ≠ f₁ v)
    (hadj₀ : ∀ u v, H.Adj (f₀ u) (f₀ v) ↔ G.Adj u v)
    (hadj₁ : ∀ u v, H.Adj (f₁ u) (f₁ v) ↔ G.Adj u v)
    (hcross : ∀ u v, H.Adj (f₀ u) (f₁ v) ↔ u = v)
    {S : Finset V} {d : ℕ}
    (hS : G.IsInducedHypercube d (S : Set V)) :
    H.IsInducedHypercube (d + 1) (((S.image f₀ ∪ S.image f₁ : Finset W)) : Set W) := by
  classical
  rcases SimpleGraph.isInducedHypercube_iff.mp hS with ⟨e⟩
  let toW : (Fin (d + 1) → Bool) → ((S.image f₀ ∪ S.image f₁ : Finset W) : Set W) := fun b =>
    let u := (e.symm (fun i : Fin d => b i.succ)).1
    let hu := Finset.mem_coe.mp (e.symm (fun i : Fin d => b i.succ)).2
    if b 0 then
      ⟨f₁ u, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem f₁ hu))⟩
    else ⟨f₀ u, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem f₀ hu))⟩
  have hbij : Function.Bijective toW := by
    refine ⟨fun b c h => ?_, fun w => ?_⟩
    · have hval := congrArg Subtype.val h; dsimp only [toW] at hval
      cases hb : b 0 <;> cases hc : c 0 <;>
        simp only [hb, hc, Bool.false_eq_true, ↓reduceIte] at hval
      · have ht := e.symm.injective (Subtype.ext (hf₀ hval))
        funext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact hb.trans hc.symm
        · exact congrFun ht j
      · exact (hdisj _ _ hval).elim
      · exact (hdisj _ _ hval.symm).elim
      · have ht := e.symm.injective (Subtype.ext (hf₁ hval))
        funext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact hb.trans hc.symm
        · exact congrFun ht j
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp w.2) with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨u, hu, huw⟩
        exact ⟨Fin.cons false (e ⟨u, Finset.mem_coe.mpr hu⟩), Subtype.ext (by simp [toW, huw])⟩
      · rcases Finset.mem_image.mp h1 with ⟨u, hu, huw⟩
        exact ⟨Fin.cons true (e ⟨u, Finset.mem_coe.mpr hu⟩), Subtype.ext (by simp [toW, huw])⟩
  have hrel : ∀ b c : Fin (d + 1) → Bool,
      H.Adj (toW b).1 (toW c).1 ↔ (SimpleGraph.hypercubeGraph (d + 1)).Adj b c := fun b c => by
    let b' : Fin d → Bool := fun i => b i.succ
    let c' : Fin d → Bool := fun i => c i.succ
    have hQ : (SimpleGraph.hypercubeGraph (d + 1)).Adj b c ↔
        (b 0 ≠ c 0 ∧ b' = c') ∨ (b 0 = c 0 ∧ (SimpleGraph.hypercubeGraph d).Adj b' c') := by
      rw [SimpleGraph.hypercubeGraph_adj, SimpleGraph.hypercubeGraph_adj]; constructor
      · rintro ⟨i, hne, hall⟩; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl ⟨hne, funext fun j => hall j.succ (Fin.succ_ne_zero j)⟩
        · exact Or.inr ⟨hall 0 (Fin.succ_ne_zero j).symm,
            ⟨j, hne, fun r hr => hall r.succ (fun h => hr (Fin.succ_injective _ h))⟩⟩
      · rintro (⟨h0, htail⟩ | ⟨h0, ⟨j, hne, hall⟩⟩)
        · exact ⟨0, h0, fun i hi => by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact (hi rfl).elim
            · exact congrFun htail j⟩
        · exact ⟨j.succ, hne, fun i hi => by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
            · exact h0
            · exact hall r (fun h => hi (congrArg Fin.succ h))⟩
    rw [hQ]; dsimp only [toW]
    cases hb : b 0 <;> cases hc : c 0
    · simp only [Bool.false_eq_true, ↓reduceIte, hadj₀, ne_eq, not_true_eq_false, false_and,
        true_and, false_or]; exact e.symm.map_rel_iff
    · simp only [Bool.false_eq_true, ↓reduceIte, hcross, ne_eq, not_false_eq_true, true_and,
        false_and, or_false]
      exact ⟨fun h => e.symm.injective (Subtype.ext h),
        fun h => congrArg (fun x => x.1) (congrArg e.symm h)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, ne_eq, not_false_eq_true,
        true_and, false_and, or_false]; rw [SimpleGraph.adj_comm, hcross]
      exact ⟨fun h => (e.symm.injective (Subtype.ext h)).symm,
        fun h => congrArg (fun x => x.1) (congrArg e.symm h.symm)⟩
    · simp only [↓reduceIte, hadj₁, ne_eq, not_true_eq_false, false_and, true_and, false_or]
      exact e.symm.map_rel_iff
  exact SimpleGraph.isInducedHypercube_iff.mpr
    ⟨(RelIso.symm ⟨Equiv.ofBijective toW hbij, fun {b c} => hrel b c⟩)⟩

/-! ### 2. Initial Values: $C_{\Pi_{0,k}}(x) = 1$ and $C_{\Pi_{1,k}}(x) = k + (k - 1) x$ -/

/-- The graph $\Pi_{0,k}$ has a single induced $0$-cube. -/
theorem inducedCubeCount_kPellGraph_zero_zero (k : ℕ) :
    (kPellGraph 0 k).inducedCubeCount 0 = 1 := by
  rw [SimpleGraph.inducedCubeCount_zero, Nat.card_eq_fintype_card, card_kPellString]
  simp [LinearRecurrence.kFib_one]

/-- The graph $\Pi_{0,k}$ has no induced $(d + 1)$-cubes. -/
theorem inducedCubeCount_kPellGraph_zero_succ (k d : ℕ) :
    (kPellGraph 0 k).inducedCubeCount (d + 1) = 0 := by
  apply SimpleGraph.inducedCubeCount_eq_zero_of_natCard_lt
  rw [Nat.card_eq_fintype_card, card_kPellString]
  simp only [zero_add, LinearRecurrence.kFib_one, Int.toNat_one, pow_succ]
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-- Initial value $C_{\Pi_{0,k}}(x) = 1$ (`main.tex:908-909`). -/
theorem cubePolynomial_kPellGraph_zero (k : ℕ) :
    (kPellGraph 0 k).cubePolynomial ℕ = 1 := by
  ext i
  rw [SimpleGraph.coeff_cubePolynomial]
  match i with
  | 0 => rw [inducedCubeCount_kPellGraph_zero_zero]; simp
  | d + 1 => rw [inducedCubeCount_kPellGraph_zero_succ]; simp [Polynomial.coeff_one]

/-- The graph $\Pi_{1,k}$ has $k$ induced $0$-cubes. -/
theorem inducedCubeCount_kPellGraph_one_zero (k : ℕ) :
    (kPellGraph 1 k).inducedCubeCount 0 = k := by
  rw [SimpleGraph.inducedCubeCount_zero, Nat.card_eq_fintype_card, card_kPellString]
  simp

/-- The graph $\Pi_{1,k}$ has $k - 1$ induced $1$-cubes (its edges). -/
theorem inducedCubeCount_kPellGraph_one_one (k : ℕ) :
    (kPellGraph 1 k).inducedCubeCount 1 = k - 1 := by
  classical
  rw [(kPellGraphOneIsoPathGraph k).inducedCubeCount_eq 1,
    ← (SimpleGraph.pathGraph k).card_inducedCubeFinset_eq_inducedCubeCount 1]
  have hcard : (Finset.univ : Finset (Fin (k - 1))).card = k - 1 := by simp
  rw [← hcard]
  refine (Finset.card_bij
    (fun (i : Fin (k - 1)) _ =>
      ({⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩} : Finset (Fin k)))
    ?_ ?_ ?_).symm
  · intro i _
    rw [SimpleGraph.mem_inducedCubeFinset_iff, SimpleGraph.isInducedHypercube_one_iff]
    exact ⟨⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩,
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), by simp⟩
  · intro i _ j _ hij
    have hi : (⟨i.val, by omega⟩ : Fin k) ∈
        ({⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩} : Finset (Fin k)) := by rw [← hij]; simp
    have hi1 : (⟨i.val + 1, by omega⟩ : Fin k) ∈
        ({⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩} : Finset (Fin k)) := by rw [← hij]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at hi hi1
    exact Fin.ext (by omega)
  · intro S hS
    rw [SimpleGraph.mem_inducedCubeFinset_iff, SimpleGraph.isInducedHypercube_one_iff] at hS
    rcases hS with ⟨u, v, hadj, hS⟩
    have hS' : S = {u, v} := Finset.coe_inj.mp (hS.trans (by simp))
    subst hS'
    rw [SimpleGraph.pathGraph_adj] at hadj
    rcases hadj with h | h
    · refine ⟨⟨u.val, by have := v.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · refine ⟨⟨v.val, by have := u.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega

/-- The path graph $\Pi_{1,k} \cong P_k$ has no induced $(d + 2)$-cubes. -/
theorem inducedCubeCount_kPellGraph_one_add_two (k d : ℕ) :
    (kPellGraph 1 k).inducedCubeCount (d + 2) = 0 := by
  classical
  rw [(kPellGraphOneIsoPathGraph k).inducedCubeCount_eq (d + 2),
    ← (SimpleGraph.pathGraph k).card_inducedCubeFinset_eq_inducedCubeCount (d + 2),
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [SimpleGraph.mem_inducedCubeFinset_iff] at hS
  have hne : S.Nonempty := Finset.coe_nonempty.mp hS.nonempty
  rcases SimpleGraph.isInducedHypercube_iff.mp hS with ⟨e⟩
  let m : Fin k := S.min' hne
  let b : Fin (d + 2) → Bool := e ⟨m, Finset.mem_coe.mpr (S.min'_mem hne)⟩
  let b₀ : Fin (d + 2) → Bool := Function.update b 0 (!b 0)
  let b₁ : Fin (d + 2) → Bool := Function.update b 1 (!b 1)
  have hbne : b₀ ≠ b₁ := fun h => by
    have h0 := congrFun h 0
    simp [b₀, b₁] at h0
  let v₀ := e.symm b₀
  let v₁ := e.symm b₁
  have hvne : v₀.1 ≠ v₁.1 := fun h => hbne (e.symm.injective (Subtype.ext h))
  have hm₀ : (SimpleGraph.pathGraph k).Adj m v₀.1 := by
    simpa [b, v₀] using e.symm.map_rel_iff.mpr
      (SimpleGraph.adj_hypercubeGraph_update b 0 (Bool.not_ne_self _))
  have hm₁ : (SimpleGraph.pathGraph k).Adj m v₁.1 := by
    simpa [b, v₁] using e.symm.map_rel_iff.mpr
      (SimpleGraph.adj_hypercubeGraph_update b 1 (Bool.not_ne_self _))
  have hle₀ : m.val ≤ v₀.1.val := S.min'_le v₀.1 (Finset.mem_coe.mp v₀.2)
  have hle₁ : m.val ≤ v₁.1.val := S.min'_le v₁.1 (Finset.mem_coe.mp v₁.2)
  rw [SimpleGraph.pathGraph_adj] at hm₀ hm₁
  exact hvne (Fin.ext (by omega))

/-- Initial value $C_{\Pi_{1,k}}(x) = k + (k - 1) x$ (`main.tex:908-909`). -/
theorem cubePolynomial_kPellGraph_one (k : ℕ) :
    (kPellGraph 1 k).cubePolynomial ℕ = Polynomial.C k + Polynomial.C (k - 1) * Polynomial.X := by
  ext i
  rw [SimpleGraph.coeff_cubePolynomial]
  match i with
  | 0 => rw [inducedCubeCount_kPellGraph_one_zero]; simp
  | 1 => rw [inducedCubeCount_kPellGraph_one_one]; simp
  | d + 2 => rw [inducedCubeCount_kPellGraph_one_add_two]; simp

/-! ### 3. Block-Metric Analysis and Recurrence Relation (Proposition 5.1) -/

private def blockOfLetter (k : ℕ) (c : Fin (k + 1)) : List Bool :=
  if c.val < k then singleBlock k c.val else kkBlockHead k

private theorem listHammingDist_blockOfLetter {k : ℕ} (hk : 2 ≤ k) (c₁ c₂ : Fin (k + 1)) :
    listHammingDist (blockOfLetter k c₁) (blockOfLetter k c₂) =
      (c₁.val - c₂.val) + (c₂.val - c₁.val) := by
  unfold blockOfLetter
  by_cases h1 : c₁.val < k <;> by_cases h2 : c₂.val < k
  · simp only [h1, h2, ↓reduceIte]; exact listHammingDist_singleBlock_singleBlock hk h1 h2
  · simp only [h1, h2, ↓reduceIte]
    have := c₂.isLt; rw [listHammingDist_comm, listHammingDist_kkBlockHead_singleBlock hk h1]; omega
  · simp only [h1, h2, ↓reduceIte]
    have := c₁.isLt; rw [listHammingDist_kkBlockHead_singleBlock hk h2]; omega
  · simp only [h1, h2, ↓reduceIte, listHammingDist_self]
    have := c₁.isLt; have := c₂.isLt; omega

private def firstBlock {n k : ℕ} (x : Fin ((2 * k - 2) * (n + 2)) → Bool) : List Bool :=
  List.ofFn fun j : Fin (2 * k - 2) => x ⟨j.val, by have := j.isLt; nlinarith⟩

private theorem firstBlock_phiPrime {n k : ℕ} (hk : 2 ≤ k) (u : KPellString (n + 2) k) :
    firstBlock (phiPrime hk u) = blockOfLetter k (u.1 0) := by
  have htake : firstBlock (phiPrime hk u) = (List.ofFn (phiPrime hk u)).take (2 * k - 2) := by
    apply List.ext_getElem
    · simp only [firstBlock, List.length_ofFn, List.length_take]
      have : 2 * k - 2 ≤ (2 * k - 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · intro i _ _; simp [firstBlock]
  rw [htake, ofFn_phiPrime hk u]
  rcases (kPellStringDecompEquiv n k).symm.surjective u with ⟨s, rfl⟩
  cases s with
  | inl p =>
    rcases p with ⟨a, u'⟩
    simp only [kPellStringDecompEquiv_symm_inl]
    have hlu : List.ofFn (consLetter a u').1 = ⟨a.val, by omega⟩ :: List.ofFn u'.1 := by
      rw [List.ofFn_succ]; simp
    rw [hlu, phiPrimeList_cons_of_lt a.isLt, ← length_singleBlock k a.val, List.take_left]
    simp [blockOfLetter, a.isLt]
  | inr u' =>
    simp only [kPellStringDecompEquiv_symm_inr]
    have hlu : List.ofFn (consKK u').1 =
        ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: List.ofFn u'.1 := by
      rw [List.ofFn_succ, List.ofFn_succ]; simp
    rw [hlu, phiPrimeList_cons_k_cons, kkBlock_eq_append hk, List.append_assoc,
      ← length_kkBlockHead k, List.take_left]
    simp [blockOfLetter]

private theorem listHammingDist_firstBlock_eq_card {n k : ℕ}
    (x y : Fin ((2 * k - 2) * (n + 2)) → Bool) (T : Finset (Fin (2 * k - 2)))
    (hT : ∀ j : Fin (2 * k - 2),
      x ⟨j.val, by have := j.isLt; nlinarith⟩ ≠ y ⟨j.val, by have := j.isLt; nlinarith⟩ ↔ j ∈ T) :
    listHammingDist (firstBlock x) (firstBlock y) = T.card := by
  unfold firstBlock; rw [listHammingDist_ofFn]; simp only [hammingDist]
  congr 1; ext j; simpa using hT j

private theorem listHammingDist_firstBlock_update {n k : ℕ}
    (z : Fin ((2 * k - 2) * (n + 2)) → Bool) (p : Fin ((2 * k - 2) * (n + 2)))
    (hp : p.val < 2 * k - 2) :
    listHammingDist (firstBlock z) (firstBlock (Function.update z p (!z p))) = 1 := by
  rw [listHammingDist_firstBlock_eq_card _ _ {⟨p.val, hp⟩}, Finset.card_singleton]
  intro j; simp only [Finset.mem_singleton]
  by_cases hjp : j.val = p.val
  · have hjeq : (⟨j.val, by have := j.isLt; nlinarith⟩ : Fin ((2 * k - 2) * (n + 2))) = p :=
      Fin.ext hjp
    rw [hjeq, Function.update_self]
    exact ⟨fun _ => Fin.ext hjp, fun _ => (Bool.not_ne_self _).symm⟩
  · have hjne : (⟨j.val, by have := j.isLt; nlinarith⟩ : Fin ((2 * k - 2) * (n + 2))) ≠ p :=
      fun h => hjp (congrArg Fin.val h)
    rw [Function.update_of_ne hjne]
    exact ⟨fun h => (h rfl).elim, fun h => (hjp (by simpa using congrArg Fin.val h)).elim⟩

private theorem eq_letter_zero_of_firstBlock_eq {n k : ℕ} (hk : 2 ≤ k)
    {u v : KPellString (n + 2) k}
    (h : firstBlock (phiPrime hk u) = firstBlock (phiPrime hk v)) : u.1 0 = v.1 0 := by
  rw [firstBlock_phiPrime hk, firstBlock_phiPrime hk] at h
  have hd := listHammingDist_blockOfLetter hk (u.1 0) (v.1 0)
  rw [h, listHammingDist_self] at hd; exact Fin.ext (by omega)

private theorem phiPrime_adj_iff {n k : ℕ} (hk : 2 ≤ k) (u v : KPellString (n + 2) k) :
    (SimpleGraph.hypercubeGraph ((2 * k - 2) * (n + 2))).Adj
      (phiPrime hk u) (phiPrime hk v) ↔ (kPellGraph (n + 2) k).Adj u v := by
  rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one,
    kPellGraph_adj_iff_hammingDist_phiPrime hk]

private theorem firstBlock_free_card_le_one {n k : ℕ} (hk : 2 ≤ k)
    {S : Finset (KPellString (n + 2) k)}
    (x₀ : Fin ((2 * k - 2) * (n + 2)) → Bool)
    (J : Finset (Fin ((2 * k - 2) * (n + 2))))
    (hmem : ∀ x, x ∈ S.image (phiPrime hk) ↔ ∀ i, i ∉ J → x i = x₀ i) :
    (J.filter fun i => i.val < 2 * k - 2).card ≤ 1 := by
  by_contra hgt
  rcases Finset.one_lt_card.mp (by omega : 1 < (J.filter fun i => i.val < 2 * k - 2).card)
    with ⟨p₁, hp₁, p₂, hp₂, hpne⟩
  simp only [Finset.mem_filter] at hp₁ hp₂
  let y₁ := Function.update x₀ p₁ (!x₀ p₁)
  let y₂ := Function.update x₀ p₂ (!x₀ p₂)
  let y₃ := Function.update y₁ p₂ (!y₁ p₂)
  rcases Finset.mem_image.mp ((hmem x₀).mpr fun _ _ => rfl) with ⟨u₀, _, hu₀⟩
  rcases Finset.mem_image.mp ((hmem y₁).mpr fun i hi =>
    Function.update_of_ne (fun h => by subst h; exact hi hp₁.1) _ _) with ⟨u₁, _, hu₁⟩
  rcases Finset.mem_image.mp ((hmem y₂).mpr fun i hi =>
    Function.update_of_ne (fun h => by subst h; exact hi hp₂.1) _ _) with ⟨u₂, _, hu₂⟩
  rcases Finset.mem_image.mp ((hmem y₃).mpr fun i hi => by
    dsimp only [y₃, y₁]
    rw [Function.update_of_ne (fun h => by subst h; exact hi hp₂.1),
      Function.update_of_ne (fun h => by subst h; exact hi hp₁.1)]) with ⟨u₃, _, hu₃⟩
  let q₁ : Fin (2 * k - 2) := ⟨p₁.val, hp₁.2⟩
  let q₂ : Fin (2 * k - 2) := ⟨p₂.val, hp₂.2⟩
  have hqne : q₁ ≠ q₂ := fun h => hpne (Fin.ext (by simpa [q₁, q₂] using congrArg Fin.val h))
  have hdist : ∀ a b : KPellString (n + 2) k,
      ((a.1 0).val - (b.1 0).val) + ((b.1 0).val - (a.1 0).val) =
        listHammingDist (firstBlock (phiPrime hk a)) (firstBlock (phiPrime hk b)) := fun a b => by
    rw [firstBlock_phiPrime hk, firstBlock_phiPrime hk, listHammingDist_blockOfLetter hk]
  have hd01 : ((u₀.1 0).val - (u₁.1 0).val) + ((u₁.1 0).val - (u₀.1 0).val) = 1 := by
    rw [hdist, hu₀, hu₁]; exact listHammingDist_firstBlock_update x₀ p₁ hp₁.2
  have hd02 : ((u₀.1 0).val - (u₂.1 0).val) + ((u₂.1 0).val - (u₀.1 0).val) = 1 := by
    rw [hdist, hu₀, hu₂]; exact listHammingDist_firstBlock_update x₀ p₂ hp₂.2
  have hd13 : ((u₁.1 0).val - (u₃.1 0).val) + ((u₃.1 0).val - (u₁.1 0).val) = 1 := by
    rw [hdist, hu₁, hu₃]; exact listHammingDist_firstBlock_update y₁ p₂ hp₂.2
  have hd23 : ((u₂.1 0).val - (u₃.1 0).val) + ((u₃.1 0).val - (u₂.1 0).val) = 1 := by
    rw [hdist, hu₂, hu₃]
    have hy3_eq : y₃ = Function.update y₂ p₁ (!y₂ p₁) := funext fun i => by
      by_cases h2 : i = p₂
      · subst h2; simp [y₃, y₁, y₂, Function.update_of_ne hpne.symm]
      · by_cases h1 : i = p₁
        · subst h1; simp [y₃, y₁, y₂, Function.update_of_ne hpne]
        · simp [y₃, y₁, y₂, Function.update_of_ne h1, Function.update_of_ne h2]
    rw [hy3_eq]; exact listHammingDist_firstBlock_update y₂ p₁ hp₁.2
  have htwo : ∀ z w : Fin ((2 * k - 2) * (n + 2)) → Bool,
      z p₁ ≠ w p₁ → z p₂ ≠ w p₂ → (∀ i, i ≠ p₁ → i ≠ p₂ → z i = w i) →
      listHammingDist (firstBlock z) (firstBlock w) = 2 := fun z w h1 h2 hrest => by
    rw [listHammingDist_firstBlock_eq_card _ _ {q₁, q₂}, Finset.card_pair hqne]
    intro j; simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hj1 : j = q₁
    · subst hj1
      have heq : (⟨q₁.val, by nlinarith⟩ : Fin ((2 * k - 2) * (n + 2))) = p₁ := Fin.ext rfl
      simp [heq, h1]
    · by_cases hj2 : j = q₂
      · subst hj2
        have heq : (⟨q₂.val, by nlinarith⟩ : Fin ((2 * k - 2) * (n + 2))) = p₂ := Fin.ext rfl
        simp [heq, h2]
      · have hn1 : (⟨j.val, by have := j.isLt; nlinarith⟩ : Fin ((2 * k - 2) * (n + 2))) ≠ p₁ :=
          fun h => hj1 (Fin.ext (by simpa [q₁] using congrArg Fin.val h))
        have hn2 : (⟨j.val, by have := j.isLt; nlinarith⟩ : Fin ((2 * k - 2) * (n + 2))) ≠ p₂ :=
          fun h => hj2 (Fin.ext (by simpa [q₂] using congrArg Fin.val h))
        simp [hrest _ hn1 hn2, hj1, hj2]
  have hd12 : ((u₁.1 0).val - (u₂.1 0).val) + ((u₂.1 0).val - (u₁.1 0).val) = 2 := by
    rw [hdist, hu₁, hu₂]
    exact htwo y₁ y₂ (by simp [y₁, y₂, Function.update_of_ne hpne])
      (by simp [y₁, y₂, Function.update_of_ne hpne.symm])
      (fun i h1 h2 => by simp [y₁, y₂, Function.update_of_ne h1, Function.update_of_ne h2])
  have hd03 : ((u₀.1 0).val - (u₃.1 0).val) + ((u₃.1 0).val - (u₀.1 0).val) = 2 := by
    rw [hdist, hu₀, hu₃]
    exact htwo x₀ y₃ (by simp [y₃, y₁, Function.update_of_ne hpne])
      (by simp [y₃, y₁, Function.update_of_ne hpne.symm])
      (fun i h1 h2 => by simp [y₃, y₁, Function.update_of_ne h1, Function.update_of_ne h2])
  omega

private theorem kFib_toNat_add_two (k n : ℕ) :
    (LinearRecurrence.kFib (k : ℤ) (n + 2)).toNat =
      k * (LinearRecurrence.kFib (k : ℤ) (n + 1)).toNat +
        (LinearRecurrence.kFib (k : ℤ) n).toNat := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  apply (Nat.cast_inj (R := ℤ)).mp
  push_cast
  rw [Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg hk0 _),
    Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg hk0 _),
    Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg hk0 _),
    LinearRecurrence.kFib_add_two]

/-- Recurrence for the number of induced $0$-cubes in $\Pi_{n+2,k}$. -/
theorem inducedCubeCount_kPellGraph_add_two_zero (n k : ℕ) :
    (kPellGraph (n + 2) k).inducedCubeCount 0 =
      k * (kPellGraph (n + 1) k).inducedCubeCount 0 + (kPellGraph n k).inducedCubeCount 0 := by
  simp only [SimpleGraph.inducedCubeCount_zero, Nat.card_eq_fintype_card, card_kPellString]
  exact kFib_toNat_add_two k (n + 1)

private theorem consLetter_inj_right {n k : ℕ} (a : Fin k) :
    Function.Injective (consLetter (n := n) a) :=
  fun u v h => congrArg Prod.snd (@consLetter_injective n k (a, u) (a, v) h)

private theorem consLetter_same_adj_iff {n k : ℕ} (a : Fin k) (u v : KPellString n k) :
    (kPellGraph (n + 1) k).Adj (consLetter a u) (consLetter a v) ↔ (kPellGraph n k).Adj u v := by
  rw [consLetter_adj_consLetter_iff]; simp

private def consDoubleKm1 {n k : ℕ} (hk : 2 ≤ k) (u : KPellString n k) :
    KPellString (n + 2) k :=
  consLetter ⟨k - 1, by omega⟩ (consLetter ⟨k - 1, by omega⟩ u)

private theorem consDoubleKm1_injective {n k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (consDoubleKm1 (n := n) hk) :=
  fun _ _ h => consLetter_inj_right _ (consLetter_inj_right _ h)

private theorem consDoubleKm1_adj_consDoubleKm1_iff {n k : ℕ} (hk : 2 ≤ k)
    (u v : KPellString n k) :
    (kPellGraph (n + 2) k).Adj (consDoubleKm1 hk u) (consDoubleKm1 hk v) ↔
      (kPellGraph n k).Adj u v := by
  unfold consDoubleKm1; rw [consLetter_adj_consLetter_iff, consLetter_adj_consLetter_iff]; simp

private theorem consDoubleKm1_adj_consKK_iff {n k : ℕ} (hk : 2 ≤ k)
    (u v : KPellString n k) :
    (kPellGraph (n + 2) k).Adj (consDoubleKm1 hk u) (consKK v) ↔ u = v := by
  unfold consDoubleKm1; rw [consLetter_adj_consKK_iff]
  exact ⟨fun ⟨_, h⟩ => consLetter_inj_right _ h, fun h => ⟨by dsimp only; omega, by rw [h]⟩⟩

private theorem kPellString_eq_consLetter_of_lt {n k : ℕ} (u : KPellString (n + 2) k)
    (a : Fin k) (h : (u.1 0).val = a.val) :
    ∃ u' : KPellString (n + 1) k, u = consLetter a u' := by
  rcases (kPellStringDecompEquiv n k).symm.surjective u with ⟨⟨b, u'⟩ | u', rfl⟩
  · simp only [kPellStringDecompEquiv_symm_inl, consLetter_val_zero] at h ⊢
    exact ⟨u', by rw [Fin.ext h]⟩
  · simp only [kPellStringDecompEquiv_symm_inr, consKK_val_zero] at h
    exact (Nat.ne_of_lt a.isLt h.symm).elim

private theorem kPellString_eq_consKK_of_eq {n k : ℕ} (u : KPellString (n + 2) k)
    (h : (u.1 0).val = k) : ∃ u' : KPellString n k, u = consKK u' := by
  rcases (kPellStringDecompEquiv n k).symm.surjective u with ⟨⟨b, u'⟩ | u', rfl⟩
  · simp only [kPellStringDecompEquiv_symm_inl, consLetter_val_zero] at h
    exact (Nat.ne_of_lt b.isLt h).elim
  · simp only [kPellStringDecompEquiv_symm_inr]; exact ⟨u', rfl⟩

private theorem classify_cube_case_zero {n k d : ℕ} (hk : 2 ≤ k)
    {S : Finset (KPellString (n + 2) k)}
    (hS : (kPellGraph (n + 2) k).IsInducedHypercube d (S : Set _))
    (x₀ : Fin ((2 * k - 2) * (n + 2)) → Bool)
    (J : Finset (Fin ((2 * k - 2) * (n + 2))))
    (hJmem : ∀ x, x ∈ S.image (phiPrime hk) ↔ ∀ i, i ∉ J → x i = x₀ i)
    (hJ₀_zero : (J.filter fun i => i.val < 2 * k - 2).card = 0) :
    (∃ (a : Fin k) (S₁ : Finset (KPellString (n + 1) k)),
        (kPellGraph (n + 1) k).IsInducedHypercube d (S₁ : Set _) ∧
        S = S₁.image (consLetter a)) ∨
    (∃ S₂ : Finset (KPellString n k),
        (kPellGraph n k).IsInducedHypercube d (S₂ : Set _) ∧
        S = S₂.image consKK) := by
  classical
  rcases Finset.mem_image.mp ((hJmem x₀).mpr fun _ _ => rfl) with ⟨u₀, _, hphi₀⟩
  have hsame : ∀ u ∈ S, u.1 0 = u₀.1 0 := fun u hu => eq_letter_zero_of_firstBlock_eq hk (by
    unfold firstBlock; congr 1; funext j; rw [hphi₀]
    apply (hJmem _).mp (Finset.mem_image_of_mem _ hu); intro hjJ
    have hm : (⟨j.val, by have := j.isLt; nlinarith⟩ : _) ∈
        J.filter fun i => i.val < 2 * k - 2 := Finset.mem_filter.mpr ⟨hjJ, j.isLt⟩
    rw [Finset.card_eq_zero.mp hJ₀_zero] at hm; exact Finset.notMem_empty _ hm)
  by_cases hlt : (u₀.1 0).val < k
  · left
    let a : Fin k := ⟨(u₀.1 0).val, hlt⟩
    let S₁ := Finset.univ.filter fun u' : KPellString (n + 1) k => consLetter a u' ∈ S
    have hS_img : S = S₁.image (consLetter a) := by
      ext u; simp only [Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => by
        rcases kPellString_eq_consLetter_of_lt u a (congrArg Fin.val (hsame u hu)) with ⟨u', rfl⟩
        exact ⟨u', hu, rfl⟩, fun ⟨_, hu', h⟩ => h ▸ hu'⟩
    refine ⟨a, S₁, ?_, hS_img⟩
    rw [isInducedHypercube_image_iff_of_embedding (consLetter a) (consLetter_inj_right a)
      (consLetter_same_adj_iff a), ← hS_img]
    exact hS
  · right
    have hkeq : (u₀.1 0).val = k := by have := (u₀.1 0).isLt; omega
    let S₂ := Finset.univ.filter fun u' : KPellString n k => consKK u' ∈ S
    have hS_img : S = S₂.image consKK := by
      ext u; simp only [Finset.mem_image, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => by
        rcases kPellString_eq_consKK_of_eq u ((congrArg Fin.val (hsame u hu)).trans hkeq)
          with ⟨u', rfl⟩
        exact ⟨u', hu, rfl⟩, fun ⟨_, hu', h⟩ => h ▸ hu'⟩
    refine ⟨S₂, ?_, hS_img⟩
    rw [isInducedHypercube_image_iff_of_embedding consKK consKK_injective consKK_adj_consKK_iff,
      ← hS_img]
    exact hS

private theorem classify_cube_case_one {n k d : ℕ} (hk : 2 ≤ k)
    {S : Finset (KPellString (n + 2) k)}
    (x₀ : Fin ((2 * k - 2) * (n + 2)) → Bool)
    (J : Finset (Fin ((2 * k - 2) * (n + 2))))
    (hJcard : J.card = d + 1)
    (hJmem : ∀ x, x ∈ S.image (phiPrime hk) ↔ ∀ i, i ∉ J → x i = x₀ i)
    (hJ₀_one : (J.filter fun i => i.val < 2 * k - 2).card = 1) :
    (∃ (a : Fin (k - 1)) (S₁ : Finset (KPellString (n + 1) k)),
        (kPellGraph (n + 1) k).IsInducedHypercube d (S₁ : Set _) ∧
        S = S₁.image (consLetter ⟨a.val, by omega⟩) ∪
          S₁.image (consLetter ⟨a.val + 1, by omega⟩)) ∨
    (∃ S₂ : Finset (KPellString n k),
        (kPellGraph n k).IsInducedHypercube d (S₂ : Set _) ∧
        S = S₂.image (consDoubleKm1 hk) ∪ S₂.image consKK) := by
  classical
  rcases Finset.card_eq_one.mp hJ₀_one with ⟨p, hp_eq⟩
  have hp_mem : p ∈ J.filter fun i => i.val < 2 * k - 2 := hp_eq ▸ Finset.mem_singleton_self p
  have hpJ : p ∈ J := (Finset.mem_filter.mp hp_mem).1
  have hplt : p.val < 2 * k - 2 := (Finset.mem_filter.mp hp_mem).2
  let x₁ := Function.update x₀ p (!x₀ p)
  rcases Finset.mem_image.mp ((hJmem x₀).mpr fun _ _ => rfl) with ⟨u₀, _, hphi₀⟩
  rcases Finset.mem_image.mp ((hJmem x₁).mpr fun i hi =>
    Function.update_of_ne (fun h => by subst h; exact hi hpJ) _ _) with ⟨u₁, _, hphi₁⟩
  have hd01 : ((u₀.1 0).val - (u₁.1 0).val) + ((u₁.1 0).val - (u₀.1 0).val) = 1 := by
    rw [← listHammingDist_blockOfLetter hk, ← firstBlock_phiPrime hk, ← firstBlock_phiPrime hk,
      hphi₀, hphi₁]
    exact listHammingDist_firstBlock_update x₀ p hplt
  have hletter : ∀ u ∈ S,
      (phiPrime hk u p = x₀ p → u.1 0 = u₀.1 0) ∧
      (phiPrime hk u p = !x₀ p → u.1 0 = u₁.1 0) := fun u hu => by
    have hother : ∀ j : Fin (2 * k - 2),
        (⟨j.val, by have := j.isLt; nlinarith⟩ : _) ≠ p →
        phiPrime hk u ⟨j.val, by have := j.isLt; nlinarith⟩ =
          x₀ ⟨j.val, by have := j.isLt; nlinarith⟩ := fun j hne => by
      apply (hJmem _).mp (Finset.mem_image_of_mem _ hu); intro hjJ
      have hm : (⟨j.val, by have := j.isLt; nlinarith⟩ : _) ∈
          J.filter fun i => i.val < 2 * k - 2 := Finset.mem_filter.mpr ⟨hjJ, j.isLt⟩
      rw [hp_eq, Finset.mem_singleton] at hm; exact hne hm
    refine ⟨fun hpeq => eq_letter_zero_of_firstBlock_eq hk ?_,
      fun hpeq => eq_letter_zero_of_firstBlock_eq hk ?_⟩
    · unfold firstBlock; congr 1; funext j
      by_cases hjp : (⟨j.val, by have := j.isLt; nlinarith⟩ : _) = p
      · rw [hjp, hphi₀, hpeq]
      · rw [hphi₀, hother j hjp]
    · unfold firstBlock; congr 1; funext j
      by_cases hjp : (⟨j.val, by have := j.isLt; nlinarith⟩ : _) = p
      · rw [hjp, hphi₁, hpeq]; simp [x₁]
      · rw [hphi₁, hother j hjp]; simp [x₁, Function.update_of_ne hjp]
  let c := min (u₀.1 0).val (u₁.1 0).val
  have hc_lt : c < k := by
    have := (u₀.1 0).isLt; have := (u₁.1 0).isLt; dsimp only [c]; omega
  have hall_c : ∀ u ∈ S, (u.1 0).val = c ∨ (u.1 0).val = c + 1 := fun u hu => by
    by_cases hpv : phiPrime hk u p = x₀ p
    · have h0 := congrArg Fin.val ((hletter u hu).1 hpv); dsimp only [c]; omega
    · have h0 := congrArg Fin.val ((hletter u hu).2 (bool_eq_not_of_ne hpv))
      dsimp only [c]; omega
  have hflip_val : ∀ u ∈ S, ∃ v ∈ S, (kPellGraph (n + 2) k).Adj u v ∧
      ((u.1 0).val = c → (v.1 0).val = c + 1) ∧
      ((u.1 0).val = c + 1 → (v.1 0).val = c) := fun u hu => by
    let y := Function.update (phiPrime hk u) p (!(phiPrime hk u p))
    have hy : y ∈ S.image (phiPrime hk) := (hJmem y).mpr fun i hi => by
      dsimp only [y]; rw [Function.update_of_ne (fun h => by subst h; exact hi hpJ)]
      exact (hJmem _).mp (Finset.mem_image_of_mem _ hu) i hi
    rcases Finset.mem_image.mp hy with ⟨v, hv, hphiv⟩
    have hadj : (kPellGraph (n + 2) k).Adj u v := by
      rw [← phiPrime_adj_iff hk, hphiv]
      exact SimpleGraph.adj_hypercubeGraph_update (phiPrime hk u) p (Bool.not_ne_self _)
    have hpflip : phiPrime hk v p = !(phiPrime hk u p) := by rw [hphiv]; simp [y]
    have hneq_val : (u.1 0).val ≠ (v.1 0).val := by
      by_cases hpu : phiPrime hk u p = x₀ p
      · have h0 := congrArg Fin.val ((hletter u hu).1 hpu)
        have h1 := congrArg Fin.val ((hletter v hv).2 (hpflip.trans (by rw [hpu])))
        omega
      · have hpu' := bool_eq_not_of_ne hpu
        have h0 := congrArg Fin.val ((hletter u hu).2 hpu')
        have h1 := congrArg Fin.val ((hletter v hv).1 (hpflip.trans (by rw [hpu']; simp)))
        omega
    have hvc := hall_c v hv
    exact ⟨v, hv, hadj, fun huc => by omega, fun huc => by omega⟩
  have hslice_val : ∀ (t : ℕ), t = c ∨ t = c + 1 →
      (kPellGraph (n + 2) k).IsInducedHypercube d
        (((S.filter fun u => (u.1 0).val = t : Finset _) : Set _)) := fun t ht => by
    let bval : Bool := if (u₀.1 0).val = t then x₀ p else !x₀ p
    have heq_f : (S.filter fun u => (u.1 0).val = t) =
        (S.filter fun u => phiPrime hk u p = bval) := by
      ext u; simp only [Finset.mem_filter]; refine and_congr_right fun hu => ?_
      have hl := hletter u hu; dsimp only [bval]; split_ifs with h0t
      · exact ⟨fun hut => by
          by_contra hne; have := congrArg Fin.val (hl.2 (bool_eq_not_of_ne hne))
          dsimp only [c] at ht; omega, fun hup => (congrArg Fin.val (hl.1 hup)).trans h0t⟩
      · exact ⟨fun hut => by
          by_contra hne; have := congrArg Fin.val (hl.1 (bool_eq_of_ne_not hne))
          dsimp only [c] at ht; omega,
          fun hup => by have := congrArg Fin.val (hl.2 hup); dsimp only [c] at ht; omega⟩
    rw [heq_f, isInducedHypercube_image_iff_of_embedding (phiPrime hk) (phiPrime_injective hk)
      (phiPrime_adj_iff hk), SimpleGraph.isInducedHypercube_hypercubeGraph_iff_exists_finset]
    let xb := Function.update x₀ p bval
    refine ⟨J.erase p, xb, by rw [Finset.card_erase_of_mem hpJ, hJcard]; omega, Set.ext fun x => ?_⟩
    simp only [Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hx i hi
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨huS, hup⟩
      by_cases hip : i = p
      · subst hip; simp [xb, hup]
      · simp [xb, Function.update_of_ne hip, (hJmem _).mp (Finset.mem_image_of_mem _ huS) i
          fun h => hi (Finset.mem_erase.mpr ⟨hip, h⟩)]
    · intro hagree
      have hxS : x ∈ S.image (phiPrime hk) := (hJmem x).mpr fun i hi => by
        have hip : i ≠ p := fun h => by subst h; exact hi hpJ
        simpa [xb, Function.update_of_ne hip] using hagree i
          fun h => hi (Finset.mem_of_mem_erase h)
      rcases Finset.mem_image.mp hxS with ⟨u, hu, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, by
        simpa [xb] using hagree p (Finset.notMem_erase p J)⟩)
  by_cases hc1 : c + 1 < k
  · left
    let a : Fin (k - 1) := ⟨c, by omega⟩
    let a₀ : Fin k := ⟨a.val, by omega⟩; let a₁ : Fin k := ⟨a.val + 1, by omega⟩
    let S₁ := Finset.univ.filter fun u' : KPellString (n + 1) k => consLetter a₀ u' ∈ S
    have hS_eq : S = S₁.image (consLetter a₀) ∪ S₁.image (consLetter a₁) := by
      ext u; simp only [Finset.mem_union, Finset.mem_image, S₁, Finset.mem_filter,
        Finset.mem_univ, true_and]; constructor
      · intro hu; rcases hall_c u hu with hc0 | hc1'
        · rcases kPellString_eq_consLetter_of_lt u a₀ hc0 with ⟨u', rfl⟩
          exact Or.inl ⟨u', hu, rfl⟩
        · rcases kPellString_eq_consLetter_of_lt u a₁ hc1' with ⟨u', rfl⟩
          rcases hflip_val (consLetter a₁ u') hu with ⟨v, hv, hadj, _, hv0⟩
          rcases kPellString_eq_consLetter_of_lt v a₀ (hv0 (by simp [a₁, a])) with ⟨v', rfl⟩
          rw [consLetter_adj_consLetter_iff] at hadj
          rcases hadj with ⟨_, rfl⟩ | ⟨heq', _⟩
          · exact Or.inr ⟨u', hv, rfl⟩
          · have := congrArg Fin.val heq'; dsimp [a₀, a₁] at this; omega
      · rintro (⟨_, hu', rfl⟩ | ⟨u', hu', rfl⟩)
        · exact hu'
        · rcases hflip_val (consLetter a₀ u') hu' with ⟨v, hv, hadj, hv0, _⟩
          rcases kPellString_eq_consLetter_of_lt v a₁ (hv0 (by simp [a₀, a])) with ⟨v', rfl⟩
          rw [consLetter_adj_consLetter_iff] at hadj
          rcases hadj with ⟨_, rfl⟩ | ⟨heq', _⟩
          · exact hv
          · have := congrArg Fin.val heq'; dsimp [a₀, a₁] at this; omega
    refine ⟨a, S₁, ?_, hS_eq⟩
    have hfeq : (S.filter fun u => (u.1 0).val = c) = S₁.image (consLetter a₀) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_image, S₁, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hu, h0⟩ => by
        rcases kPellString_eq_consLetter_of_lt u a₀ h0 with ⟨u', rfl⟩; exact ⟨u', hu, rfl⟩,
        fun ⟨_, hu', h⟩ => h ▸ ⟨hu', by simp [a₀, a]⟩⟩
    rw [isInducedHypercube_image_iff_of_embedding (consLetter a₀) (consLetter_inj_right a₀)
      (consLetter_same_adj_iff a₀), ← hfeq]
    exact hslice_val c (Or.inl rfl)
  · right
    have hck : c = k - 1 := by omega
    let km1 : Fin k := ⟨k - 1, by omega⟩
    let S₂ := Finset.univ.filter fun u' : KPellString n k => consKK u' ∈ S
    have hS_eq : S = S₂.image (consDoubleKm1 hk) ∪ S₂.image consKK := by
      ext u; simp only [Finset.mem_union, Finset.mem_image, S₂, Finset.mem_filter,
        Finset.mem_univ, true_and]; constructor
      · intro hu; rcases hall_c u hu with hc0 | hc1'
        · rcases kPellString_eq_consLetter_of_lt u km1 (by dsimp [km1]; omega) with ⟨u', rfl⟩
          rcases hflip_val (consLetter km1 u') hu with ⟨v, hv, hadj, hv0, _⟩
          rcases kPellString_eq_consKK_of_eq v (by
            have := hv0 (by simp [km1, hck]); omega) with ⟨v', rfl⟩
          rw [consLetter_adj_consKK_iff] at hadj; rcases hadj with ⟨_, rfl⟩
          exact Or.inl ⟨v', hv, rfl⟩
        · rcases kPellString_eq_consKK_of_eq u (by omega) with ⟨u', rfl⟩
          exact Or.inr ⟨u', hu, rfl⟩
      · rintro (⟨u', hu', rfl⟩ | ⟨_, hu', rfl⟩)
        · rcases hflip_val (consKK u') hu' with ⟨v, hv, hadj, _, hv0⟩
          rcases kPellString_eq_consLetter_of_lt v km1 (by
            have := hv0 (by simp; omega); dsimp [km1]; omega) with ⟨v', rfl⟩
          rw [SimpleGraph.adj_comm, consLetter_adj_consKK_iff] at hadj
          rcases hadj with ⟨_, rfl⟩; exact hv
        · exact hu'
    refine ⟨S₂, ?_, hS_eq⟩
    have hfeq : (S.filter fun u => (u.1 0).val = k) = S₂.image consKK := by
      ext u; simp only [Finset.mem_filter, Finset.mem_image, S₂, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hu, h0⟩ => by
        rcases kPellString_eq_consKK_of_eq u h0 with ⟨u', rfl⟩; exact ⟨u', hu, rfl⟩,
        fun ⟨_, hu', h⟩ => h ▸ ⟨hu', by simp⟩⟩
    rw [isInducedHypercube_image_iff_of_embedding consKK consKK_injective consKK_adj_consKK_iff,
      ← hfeq]
    exact hslice_val k (Or.inr (by omega))

/-- Recurrence for the number of induced $(d + 1)$-cubes in $\Pi_{n+2,k}$ for $k \ge 2$. -/
theorem inducedCubeCount_kPellGraph_add_two_succ (n k d : ℕ) (hk : 2 ≤ k) :
    (kPellGraph (n + 2) k).inducedCubeCount (d + 1) =
      k * (kPellGraph (n + 1) k).inducedCubeCount (d + 1) +
      (k - 1) * (kPellGraph (n + 1) k).inducedCubeCount d +
      (kPellGraph n k).inducedCubeCount (d + 1) +
      (kPellGraph n k).inducedCubeCount d := by
  classical
  rw [← (kPellGraph (n + 2) k).card_inducedCubeFinset_eq_inducedCubeCount (d + 1),
    ← (kPellGraph (n + 1) k).card_inducedCubeFinset_eq_inducedCubeCount (d + 1),
    ← (kPellGraph (n + 1) k).card_inducedCubeFinset_eq_inducedCubeCount d,
    ← (kPellGraph n k).card_inducedCubeFinset_eq_inducedCubeCount (d + 1),
    ← (kPellGraph n k).card_inducedCubeFinset_eq_inducedCubeCount d]
  let C := (kPellGraph (n + 2) k).inducedCubeFinset (d + 1)
  let C1_hi := (kPellGraph (n + 1) k).inducedCubeFinset (d + 1)
  let C1_lo := (kPellGraph (n + 1) k).inducedCubeFinset d
  let C0_hi := (kPellGraph n k).inducedCubeFinset (d + 1)
  let C0_lo := (kPellGraph n k).inducedCubeFinset d
  let F₁ : Finset (Finset (KPellString (n + 2) k)) :=
    ((Finset.univ : Finset (Fin k)) ×ˢ C1_hi).image fun p => p.2.image (consLetter p.1)
  let F₂ : Finset (Finset (KPellString (n + 2) k)) :=
    ((Finset.univ : Finset (Fin (k - 1))) ×ˢ C1_lo).image fun p =>
      p.2.image (consLetter ⟨p.1.val, by omega⟩) ∪ p.2.image (consLetter ⟨p.1.val + 1, by omega⟩)
  let F₃ : Finset (Finset (KPellString (n + 2) k)) := C0_hi.image fun S => S.image consKK
  let F₄ : Finset (Finset (KPellString (n + 2) k)) :=
    C0_lo.image fun S => S.image (consDoubleKm1 hk) ∪ S.image consKK
  have hF₁_card : F₁.card = k * C1_hi.card := by
    rw [Finset.card_image_of_injOn]; · simp
    rintro ⟨a₁, S₁⟩ h₁ ⟨a₂, S₂⟩ h₂ heq; dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, C1_hi,
      SimpleGraph.mem_inducedCubeFinset_iff] at h₁ h₂
    rcases Finset.coe_nonempty.mp h₁.nonempty with ⟨u₁, hu₁⟩
    rcases Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ hu₁) with ⟨u₂, _, hu12⟩
    have ha : a₁ = a₂ :=
      (congrArg Prod.fst (@consLetter_injective _ _ (a₂, u₂) (a₁, u₁) hu12)).symm
    subst ha; congr 1; exact image_inj (consLetter_inj_right a₁) heq
  have hF₂_card : F₂.card = (k - 1) * C1_lo.card := by
    rw [Finset.card_image_of_injOn]; · simp
    rintro ⟨a₁, S₁⟩ h₁ ⟨a₂, S₂⟩ h₂ heq; dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, C1_lo,
      SimpleGraph.mem_inducedCubeFinset_iff] at h₁ h₂
    rcases Finset.coe_nonempty.mp h₁.nonempty with ⟨u₁, hu₁⟩
    have hval_mem : ∀ (b : Fin k), consLetter b u₁ ∈
        S₂.image (consLetter ⟨a₂.val, by omega⟩) ∪ S₂.image (consLetter ⟨a₂.val + 1, by omega⟩) →
        b.val = a₂.val ∨ b.val = a₂.val + 1 := fun b hm => by
      rcases Finset.mem_union.mp hm with h | h <;>
        rcases Finset.mem_image.mp h with ⟨v, _, hv⟩ <;>
        (have := congrArg (fun w : KPellString (n + 2) k => (w.1 0).val) hv; simp at this; omega)
    have ha1 := hval_mem ⟨a₁.val, by omega⟩
      (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu₁))
    have ha2 := hval_mem ⟨a₁.val + 1, by omega⟩
      (heq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu₁))
    dsimp only at ha1 ha2; have ha : a₁ = a₂ := Fin.ext (by omega); subst ha; congr 1
    exact image_union_inj (consLetter_inj_right _) (fun u v h => by
      have := congrArg (fun w : KPellString (n + 2) k => (w.1 0).val) h; simp at this) heq
  have hF₃_card : F₃.card = C0_hi.card :=
    Finset.card_image_of_injOn fun _ _ _ _ h => image_inj consKK_injective h
  have hF₄_card : F₄.card = C0_lo.card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq =>
      image_union_inj (consDoubleKm1_injective hk) (fun _ _ => consLetter_ne_consKK _ _ _) heq
  let firstLetters (S : Finset (KPellString (n + 2) k)) : Finset ℕ := S.image fun u => (u.1 0).val
  have hL₁ : ∀ S ∈ F₁, ∃ a : ℕ, a < k ∧ firstLetters S = {a} := fun S hS => by
    rcases Finset.mem_image.mp hS with ⟨⟨a, S₁⟩, hmem, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, C1_hi,
      SimpleGraph.mem_inducedCubeFinset_iff] at hmem
    rcases Finset.coe_nonempty.mp hmem.nonempty with ⟨u, hu⟩
    refine ⟨a.val, a.isLt, by
      ext c; simp only [firstLetters, Finset.mem_image, Finset.mem_singleton]
      exact ⟨by rintro ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp,
        fun hc => ⟨consLetter a u, ⟨u, hu, rfl⟩, by simp [hc]⟩⟩⟩
  have hL₂ : ∀ S ∈ F₂, ∃ a : ℕ, a + 1 < k ∧ firstLetters S = {a, a + 1} := fun S hS => by
    rcases Finset.mem_image.mp hS with ⟨⟨a, S₁⟩, hmem, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, C1_lo,
      SimpleGraph.mem_inducedCubeFinset_iff] at hmem
    rcases Finset.coe_nonempty.mp hmem.nonempty with ⟨u, hu⟩
    refine ⟨a.val, by omega, by
      ext c; simp only [firstLetters, Finset.mem_image, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨by rintro ⟨_, (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩), rfl⟩ <;> simp,
        by rintro (rfl | rfl)
           · exact ⟨consLetter ⟨a.val, by omega⟩ u, Or.inl ⟨u, hu, rfl⟩, by simp⟩
           · exact ⟨consLetter ⟨a.val + 1, by omega⟩ u, Or.inr ⟨u, hu, rfl⟩, by simp⟩⟩⟩
  have hL₃ : ∀ S ∈ F₃, firstLetters S = {k} := fun S hS => by
    rcases Finset.mem_image.mp hS with ⟨S₂, hmem, rfl⟩
    simp only [C0_hi, SimpleGraph.mem_inducedCubeFinset_iff] at hmem
    rcases Finset.coe_nonempty.mp hmem.nonempty with ⟨u, hu⟩
    ext c; simp only [firstLetters, Finset.mem_image, Finset.mem_singleton]
    exact ⟨by rintro ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp, fun hc => ⟨consKK u, ⟨u, hu, rfl⟩, by simp [hc]⟩⟩
  have hL₄ : ∀ S ∈ F₄, firstLetters S = {k - 1, k} := fun S hS => by
    rcases Finset.mem_image.mp hS with ⟨S₂, hmem, rfl⟩
    simp only [C0_lo, SimpleGraph.mem_inducedCubeFinset_iff] at hmem
    rcases Finset.coe_nonempty.mp hmem.nonempty with ⟨u, hu⟩
    ext c; simp only [firstLetters, Finset.mem_image, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨by rintro ⟨_, (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩), rfl⟩ <;> simp [consDoubleKm1],
      by rintro (rfl | rfl)
         · exact ⟨consDoubleKm1 hk u, Or.inl ⟨u, hu, rfl⟩, by simp [consDoubleKm1]⟩
         · exact ⟨consKK u, Or.inr ⟨u, hu, rfl⟩, by simp⟩⟩
  have hcard12 : ∀ {a b c : ℕ}, b ≠ c → ({a} : Finset ℕ) ≠ {b, c} := fun hbc heq => by
    have := congrArg Finset.card heq; rw [Finset.card_singleton, Finset.card_pair hbc] at this
    omega
  have hd12 : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun S h1 h2 => by
    rcases hL₁ S h1 with ⟨_, _, e1⟩; rcases hL₂ S h2 with ⟨_, _, e2⟩
    exact hcard12 (by omega) (e1.symm.trans e2)
  have hd13 : Disjoint F₁ F₃ := Finset.disjoint_left.mpr fun S h1 h3 => by
    rcases hL₁ S h1 with ⟨a, ha, e1⟩
    have : a ∈ ({k} : Finset ℕ) := (e1.symm.trans (hL₃ S h3)) ▸ Finset.mem_singleton_self a
    simp only [Finset.mem_singleton] at this; omega
  have hd23 : Disjoint F₂ F₃ := Finset.disjoint_left.mpr fun S h2 h3 => by
    rcases hL₂ S h2 with ⟨_, _, e2⟩; exact hcard12 (by omega) ((hL₃ S h3).symm.trans e2)
  have hd14 : Disjoint F₁ F₄ := Finset.disjoint_left.mpr fun S h1 h4 => by
    rcases hL₁ S h1 with ⟨_, _, e1⟩; exact hcard12 (by omega) (e1.symm.trans (hL₄ S h4))
  have hd24 : Disjoint F₂ F₄ := Finset.disjoint_left.mpr fun S h2 h4 => by
    rcases hL₂ S h2 with ⟨b, hb, e2⟩
    have : k ∈ ({b, b + 1} : Finset ℕ) :=
      ((hL₄ S h4).symm.trans e2) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  have hd34 : Disjoint F₃ F₄ := Finset.disjoint_left.mpr fun S h3 h4 =>
    hcard12 (by omega) ((hL₃ S h3).symm.trans (hL₄ S h4))
  have hC_eq : C = F₁ ∪ F₂ ∪ F₃ ∪ F₄ := by
    ext S; constructor
    · intro hS; simp only [C, SimpleGraph.mem_inducedCubeFinset_iff] at hS
      have himg : (SimpleGraph.hypercubeGraph ((2 * k - 2) * (n + 2))).IsInducedHypercube
          (d + 1) ((S.image (phiPrime hk) : Finset _) : Set _) :=
        (isInducedHypercube_image_iff_of_embedding (phiPrime hk) (phiPrime_injective hk)
          (phiPrime_adj_iff hk)).mp hS
      obtain ⟨J, x₀, hJcard, hJset⟩ :=
        SimpleGraph.isInducedHypercube_hypercubeGraph_iff_exists_finset.mp himg
      have hJmem : ∀ x, x ∈ S.image (phiPrime hk) ↔ ∀ i, i ∉ J → x i = x₀ i := fun x => by
        simpa using Set.ext_iff.mp hJset x
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (firstBlock_free_card_le_one hk x₀ J hJmem)
        with hJ₀_zero | hJ₀_one
      · rcases classify_cube_case_zero hk hS x₀ J hJmem hJ₀_zero with
          ⟨a, S₁, hS₁, hSeq⟩ | ⟨S₂, hS₂, hSeq⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(a, S₁), Finset.mem_product.mpr ⟨Finset.mem_univ _,
              SimpleGraph.mem_inducedCubeFinset_iff.mpr hS₁⟩, hSeq.symm⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨S₂, SimpleGraph.mem_inducedCubeFinset_iff.mpr hS₂, hSeq.symm⟩))
      · rcases classify_cube_case_one hk x₀ J hJcard hJmem hJ₀_one with
          ⟨a, S₁, hS₁, hSeq⟩ | ⟨S₂, hS₂, hSeq⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(a, S₁), Finset.mem_product.mpr ⟨Finset.mem_univ _,
              SimpleGraph.mem_inducedCubeFinset_iff.mpr hS₁⟩, hSeq.symm⟩)))
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨S₂, SimpleGraph.mem_inducedCubeFinset_iff.mpr hS₂, hSeq.symm⟩)
    · intro hmem; simp only [C, SimpleGraph.mem_inducedCubeFinset_iff]
      rcases Finset.mem_union.mp hmem with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨⟨a, S₁⟩, hS₁, rfl⟩
            simp only [Finset.mem_product, Finset.mem_univ, true_and, C1_hi,
              SimpleGraph.mem_inducedCubeFinset_iff] at hS₁
            exact (isInducedHypercube_image_iff_of_embedding (consLetter a)
              (consLetter_inj_right a) (consLetter_same_adj_iff a)).mp hS₁
          · rcases Finset.mem_image.mp h2 with ⟨⟨a, S₁⟩, hS₁, rfl⟩
            simp only [Finset.mem_product, Finset.mem_univ, true_and, C1_lo,
              SimpleGraph.mem_inducedCubeFinset_iff] at hS₁
            let a₀ : Fin k := ⟨a.val, by omega⟩; let a₁ : Fin k := ⟨a.val + 1, by omega⟩
            refine isInducedHypercube_succ_of_prism (consLetter a₀) (consLetter a₁)
              (consLetter_inj_right a₀) (consLetter_inj_right a₁) ?_
              (consLetter_same_adj_iff a₀) (consLetter_same_adj_iff a₁) ?_ hS₁
            · intro u v h
              have := congrArg (fun w : KPellString (n + 2) k => (w.1 0).val) h
              simp [a₀, a₁] at this
            · intro u v; rw [consLetter_adj_consLetter_iff]
              have hne : a₀ ≠ a₁ := fun h => by
                have := congrArg Fin.val h; dsimp [a₀, a₁] at this; omega
              simp [a₀, a₁, hne]
        · rcases Finset.mem_image.mp h3 with ⟨S₂, hS₂, rfl⟩
          simp only [C0_hi, SimpleGraph.mem_inducedCubeFinset_iff] at hS₂
          exact (isInducedHypercube_image_iff_of_embedding consKK consKK_injective
            consKK_adj_consKK_iff).mp hS₂
      · rcases Finset.mem_image.mp h4 with ⟨S₂, hS₂, rfl⟩
        simp only [C0_lo, SimpleGraph.mem_inducedCubeFinset_iff] at hS₂
        exact isInducedHypercube_succ_of_prism (consDoubleKm1 hk) consKK
          (consDoubleKm1_injective hk) consKK_injective (fun _ _ => consLetter_ne_consKK _ _ _)
          (consDoubleKm1_adj_consDoubleKm1_iff hk) consKK_adj_consKK_iff
          (consDoubleKm1_adj_consKK_iff hk) hS₂
  change C.card = k * C1_hi.card + (k - 1) * C1_lo.card + C0_hi.card + C0_lo.card
  rw [hC_eq,
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, hF₁_card, hF₂_card, hF₃_card, hF₄_card]

/-- **Proposition 5.1** (`main.tex:901-910`): The cube polynomials $C_{\Pi_{n,k}}(x)$ satisfy
$C_{\Pi_{n+2,k}}(x) = (k + (k - 1) x) C_{\Pi_{n+1,k}}(x) + (1 + x) C_{\Pi_{n,k}}(x)$
for all $n \ge 0$ and $k \ge 2$. -/
theorem cubePolynomial_kPellGraph_add_two (n k : ℕ) (hk : 2 ≤ k) :
    (kPellGraph (n + 2) k).cubePolynomial ℕ =
      (Polynomial.C k + Polynomial.C (k - 1) * Polynomial.X) *
        (kPellGraph (n + 1) k).cubePolynomial ℕ +
      (1 + Polynomial.X) * (kPellGraph n k).cubePolynomial ℕ := by
  ext i
  rw [SimpleGraph.coeff_cubePolynomial]
  have hring :
      (Polynomial.C k + Polynomial.C (k - 1) * Polynomial.X) *
        (kPellGraph (n + 1) k).cubePolynomial ℕ +
      (1 + Polynomial.X) * (kPellGraph n k).cubePolynomial ℕ =
      Polynomial.C k * (kPellGraph (n + 1) k).cubePolynomial ℕ +
      Polynomial.C (k - 1) * (Polynomial.X * (kPellGraph (n + 1) k).cubePolynomial ℕ) +
      (kPellGraph n k).cubePolynomial ℕ +
      Polynomial.X * (kPellGraph n k).cubePolynomial ℕ := by ring
  rw [hring, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  match i with
  | 0 =>
    simp only [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, SimpleGraph.coeff_cubePolynomial]
    exact inducedCubeCount_kPellGraph_add_two_zero n k
  | d + 1 =>
    simp only [Polynomial.coeff_X_mul, SimpleGraph.coeff_cubePolynomial]
    exact inducedCubeCount_kPellGraph_add_two_succ n k d hk

/-! ### 4. Generating Function of Cube Polynomials (Proposition 5.2) -/

/-- The formal generating function $\sum_{n \ge 0} C_{\Pi_{n,k}}(x) t^n$ over
`PowerSeries (Polynomial ℤ)`. -/
noncomputable def cubePolyGF (k : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n => (kPellGraph n k).cubePolynomial ℤ

theorem cubePolyGF_def (k : ℕ) :
    cubePolyGF k = PowerSeries.mk fun n => (kPellGraph n k).cubePolynomial ℤ := by
  unfold cubePolyGF; rfl

@[simp] theorem coeff_cubePolyGF (k n : ℕ) :
    PowerSeries.coeff n (cubePolyGF k) = (kPellGraph n k).cubePolynomial ℤ := by
  simp [cubePolyGF_def]

/-- The denominator $1 - (k + (k - 1) x) t - (1 + x) t^2$ in `PowerSeries (Polynomial ℤ)`. -/
noncomputable def cubePolyGFDenom (k : ℕ) : PowerSeries (Polynomial ℤ) :=
  1 - PowerSeries.C (Polynomial.C (k : ℤ) + Polynomial.C ((k : ℤ) - 1) * Polynomial.X) *
      PowerSeries.X -
    PowerSeries.C (1 + Polynomial.X) * PowerSeries.X ^ 2

theorem cubePolyGFDenom_def (k : ℕ) :
    cubePolyGFDenom k =
      1 - PowerSeries.C (Polynomial.C (k : ℤ) + Polynomial.C ((k : ℤ) - 1) * Polynomial.X) *
          PowerSeries.X -
        PowerSeries.C (1 + Polynomial.X) * PowerSeries.X ^ 2 := by
  unfold cubePolyGFDenom; rfl

/-- The denominator `cubePolyGFDenom k` is a unit in `PowerSeries (Polynomial ℤ)`. -/
theorem isUnit_cubePolyGFDenom (k : ℕ) : IsUnit (cubePolyGFDenom k) := by
  rw [cubePolyGFDenom_def, PowerSeries.isUnit_iff_constantCoeff]; simp

/-- **Proposition 5.2** (`main.tex:914-921`, multiplicative form):
$(1 - (k + (k - 1) x) t - (1 + x) t^2) \sum_{n \ge 0} C_{\Pi_{n,k}}(x) t^n = 1$ for $k \ge 2$. -/
theorem cubePolyGF_mul_denom {k : ℕ} (hk : 2 ≤ k) :
    cubePolyGFDenom k * cubePolyGF k = 1 := by
  let A : Polynomial ℤ := Polynomial.C (k : ℤ) + Polynomial.C ((k : ℤ) - 1) * Polynomial.X
  let B : Polynomial ℤ := 1 + Polynomial.X
  have hcastA : (Polynomial.C k + Polynomial.C (k - 1) * Polynomial.X).map (Nat.castRingHom ℤ) =
      A := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X]
    simp only [eq_natCast, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, A]
  have hcastB : ((1 : Polynomial ℕ) + Polynomial.X).map (Nat.castRingHom ℤ) = B := by simp [B]
  apply PowerSeries.ext
  intro n
  have h1 : PowerSeries.coeff n (cubePolyGFDenom k * cubePolyGF k) =
      PowerSeries.coeff n (cubePolyGF k) -
        PowerSeries.coeff n (PowerSeries.C A * (PowerSeries.X * cubePolyGF k)) -
        PowerSeries.coeff n (PowerSeries.C B * (PowerSeries.X ^ 2 * cubePolyGF k)) := by
    have hmul : cubePolyGFDenom k * cubePolyGF k =
        cubePolyGF k - PowerSeries.C A * (PowerSeries.X * cubePolyGF k) -
          PowerSeries.C B * (PowerSeries.X ^ 2 * cubePolyGF k) := by
      rw [cubePolyGFDenom_def]; dsimp only [A, B]; ring
    rw [hmul, map_sub, map_sub]
  rw [h1]
  match n with
  | 0 =>
    have hX0 : PowerSeries.coeff 0 (PowerSeries.X * cubePolyGF k) = 0 := by
      simp [PowerSeries.coeff_zero_X_mul]
    have hX20 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * cubePolyGF k) = 0 := by
      rw [sq, mul_assoc]; simp [PowerSeries.coeff_zero_X_mul]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hX0, hX20, coeff_cubePolyGF,
      ← SimpleGraph.map_cubePolynomial (Nat.castRingHom ℤ), cubePolynomial_kPellGraph_zero]
    simp
  | 1 =>
    have hX21 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * cubePolyGF k) = 0 := by
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]; simp [PowerSeries.coeff_zero_X_mul]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX21,
      coeff_cubePolyGF, coeff_cubePolyGF,
      ← SimpleGraph.map_cubePolynomial (Nat.castRingHom ℤ),
      ← SimpleGraph.map_cubePolynomial (Nat.castRingHom ℤ),
      cubePolynomial_kPellGraph_one, cubePolynomial_kPellGraph_zero, hcastA]
    simp
  | m + 2 =>
    have hX2 : PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * cubePolyGF k) =
        PowerSeries.coeff m (cubePolyGF k) := by
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2,
      coeff_cubePolyGF, coeff_cubePolyGF, coeff_cubePolyGF,
      ← SimpleGraph.map_cubePolynomial (Nat.castRingHom ℤ),
      ← SimpleGraph.map_cubePolynomial (Nat.castRingHom ℤ),
      ← SimpleGraph.map_cubePolynomial (Nat.castRingHom ℤ),
      cubePolynomial_kPellGraph_add_two m k hk, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, hcastA, hcastB]
    have h10 : PowerSeries.coeff (m + 2) (1 : PowerSeries (Polynomial ℤ)) = 0 := by
      rw [PowerSeries.coeff_one]; simp
    rw [h10]; ring

/-- **Proposition 5.2** (`main.tex:914-921`, inverse form):
$\sum_{n \ge 0} C_{\Pi_{n,k}}(x) t^n = (1 - (k + (k - 1) x) t - (1 + x) t^2)^{-1}$
for $k \ge 2$. -/
theorem cubePolyGF_eq_inverse {k : ℕ} (hk : 2 ≤ k) :
    cubePolyGF k = Ring.inverse (cubePolyGFDenom k) := by
  have hu := isUnit_cubePolyGFDenom k
  exact hu.mul_left_cancel ((cubePolyGF_mul_denom hk).trans (Ring.mul_inverse_cancel _ hu).symm)

/-! ### 5. Explicit Binomial Formula and Degree (Proposition 5.3) -/

/-- **Proposition 5.3** (`main.tex:946-953`, binomial formula):
$C_{\Pi_{n,k}}(x) = \sum_{i = 0}^{\lfloor n / 2 \rfloor}
\binom{n - i}{i} (k + (k - 1) x)^{n - 2i} (1 + x)^i$ for all $n \ge 0$ and $k \ge 2$. -/
theorem cubePolynomial_kPellGraph_eq_sum (n k : ℕ) (hk : 2 ≤ k) :
    (kPellGraph n k).cubePolynomial ℕ =
      ∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.C (Nat.choose (n - i) i) *
          (Polynomial.C k + Polynomial.C (k - 1) * Polynomial.X) ^ (n - 2 * i) *
          (1 + Polynomial.X) ^ i := by
  let A : Polynomial ℕ := Polynomial.C k + Polynomial.C (k - 1) * Polynomial.X
  let B : Polynomial ℕ := 1 + Polynomial.X
  change (kPellGraph n k).cubePolynomial ℕ =
    ∑ i ∈ Finset.range (n / 2 + 1),
      Polynomial.C (Nat.choose (n - i) i) * A ^ (n - 2 * i) * B ^ i
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [cubePolynomial_kPellGraph_zero]; simp
    | 1 => rw [cubePolynomial_kPellGraph_one]; simp [A]
    | m + 2 =>
      rw [cubePolynomial_kPellGraph_add_two m k hk, ih (m + 1) (by omega), ih m (by omega)]
      have hdiv : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
      conv_rhs => rw [hdiv, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, map_one, mul_zero, pow_zero, one_mul, mul_one]
      have hpascal :
          ∑ i ∈ Finset.range (m / 2 + 1),
            Polynomial.C (Nat.choose (m + 2 - (i + 1)) (i + 1)) *
              A ^ (m + 2 - 2 * (i + 1)) * B ^ (i + 1) =
          (∑ i ∈ Finset.range (m / 2 + 1),
            Polynomial.C (Nat.choose (m - i) (i + 1)) * A ^ (m - 2 * i) * B ^ (i + 1)) +
          (∑ i ∈ Finset.range (m / 2 + 1),
            Polynomial.C (Nat.choose (m - i) i) * A ^ (m - 2 * i) * B ^ (i + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub1 : m + 2 - (i + 1) = (m - i) + 1 := by omega
        have hsub2 : m + 2 - 2 * (i + 1) = m - 2 * i := by omega
        rw [hsub1, hsub2, Nat.choose_succ_succ, map_add, add_comm]; ring
      rw [hpascal]
      have hB :
          B * ∑ i ∈ Finset.range (m / 2 + 1),
            Polynomial.C (Nat.choose (m - i) i) * A ^ (m - 2 * i) * B ^ i =
          ∑ i ∈ Finset.range (m / 2 + 1),
            Polynomial.C (Nat.choose (m - i) i) * A ^ (m - 2 * i) * B ^ (i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]; ring
      have hA :
          A * ∑ i ∈ Finset.range ((m + 1) / 2 + 1),
            Polynomial.C (Nat.choose (m + 1 - i) i) * A ^ (m + 1 - 2 * i) * B ^ i =
          (∑ i ∈ Finset.range (m / 2 + 1),
            Polynomial.C (Nat.choose (m - i) (i + 1)) * A ^ (m - 2 * i) * B ^ (i + 1)) +
          A ^ (m + 2) := by
        rw [Finset.sum_range_succ', mul_add]
        simp only [Nat.sub_zero, Nat.choose_zero_right, map_one, mul_zero, pow_zero, one_mul,
          mul_one]
        rw [show A * A ^ (m + 1) = A ^ (m + 2) from by ring]
        congr 1
        rw [Finset.mul_sum]
        have hinner :
            ∑ i ∈ Finset.range ((m + 1) / 2),
              A * (Polynomial.C (Nat.choose (m + 1 - (i + 1)) (i + 1)) *
                A ^ (m + 1 - 2 * (i + 1)) * B ^ (i + 1)) =
            ∑ i ∈ Finset.range ((m + 1) / 2),
              Polynomial.C (Nat.choose (m - i) (i + 1)) * A ^ (m - 2 * i) * B ^ (i + 1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hil : i < (m + 1) / 2 := Finset.mem_range.mp hi
          have hsub1 : m + 1 - (i + 1) = m - i := by omega
          have hexp : m - 2 * i = (m + 1 - 2 * (i + 1)) + 1 := by omega
          rw [hsub1, hexp, pow_succ]; ring
        rw [hinner]
        by_cases hpar : m % 2 = 0
        · rw [show m / 2 + 1 = (m + 1) / 2 + 1 from by omega, Finset.sum_range_succ]
          have hzero : Nat.choose (m - (m + 1) / 2) ((m + 1) / 2 + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [hzero]
        · rw [show (m + 1) / 2 = m / 2 + 1 from by omega]
      change A * _ + B * _ = _
      rw [hA, hB]; ring

private theorem natDegree_le_and_coeff_self_cubePolynomial_kPellGraph (n k : ℕ) (hk : 2 ≤ k) :
    ((kPellGraph n k).cubePolynomial ℕ).natDegree ≤ n ∧
      ((kPellGraph n k).cubePolynomial ℕ).coeff n = (k - 1) ^ n := by
  let A : Polynomial ℕ := Polynomial.C k + Polynomial.C (k - 1) * Polynomial.X
  let B : Polynomial ℕ := 1 + Polynomial.X
  have hdegA : A.natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
  have hdegB : B.natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [cubePolynomial_kPellGraph_zero]; simp
    | 1 => rw [cubePolynomial_kPellGraph_one]; exact ⟨hdegA, by simp⟩
    | m + 2 =>
      obtain ⟨hdeg1, hcoeff1⟩ := ih (m + 1) (by omega)
      obtain ⟨hdeg0, _⟩ := ih m (by omega)
      rw [cubePolynomial_kPellGraph_add_two m k hk]
      change (A * (kPellGraph (m + 1) k).cubePolynomial ℕ +
        B * (kPellGraph m k).cubePolynomial ℕ).natDegree ≤ m + 2 ∧
        (A * (kPellGraph (m + 1) k).cubePolynomial ℕ +
          B * (kPellGraph m k).cubePolynomial ℕ).coeff (m + 2) = (k - 1) ^ (m + 2)
      have hd1 : (A * (kPellGraph (m + 1) k).cubePolynomial ℕ).natDegree ≤ m + 2 :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      have hd2 : (B * (kPellGraph m k).cubePolynomial ℕ).natDegree ≤ m + 1 :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      refine ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le hd1 (by omega)), ?_⟩
      have hcB : (B * (kPellGraph m k).cubePolynomial ℕ).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hcA1 : ((kPellGraph (m + 1) k).cubePolynomial ℕ).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Polynomial.coeff_add, hcB, add_zero]
      have hring : A * (kPellGraph (m + 1) k).cubePolynomial ℕ =
          Polynomial.C k * (kPellGraph (m + 1) k).cubePolynomial ℕ +
          Polynomial.C (k - 1) * (Polynomial.X * (kPellGraph (m + 1) k).cubePolynomial ℕ) := by
        dsimp only [A]; ring
      rw [hring, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, hcA1, hcoeff1, pow_succ']; ring

/-- **Proposition 5.3** (`main.tex:946-947`, `natDegree`):
For all $n \ge 0$ and $k \ge 2$, the cube polynomial $C_{\Pi_{n,k}}(x)$ has `natDegree` $n$. -/
theorem natDegree_cubePolynomial_kPellGraph (n k : ℕ) (hk : 2 ≤ k) :
    ((kPellGraph n k).cubePolynomial ℕ).natDegree = n := by
  obtain ⟨hle, hcoeff⟩ := natDegree_le_and_coeff_self_cubePolynomial_kPellGraph n k hk
  refine le_antisymm hle (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [hcoeff]; exact pow_ne_zero n (by omega)

/-- **Proposition 5.3** (`main.tex:946-947`, `degree`):
For all $n \ge 0$ and $k \ge 2$, the cube polynomial $C_{\Pi_{n,k}}(x)$ has `degree` $n$. -/
theorem degree_cubePolynomial_kPellGraph (n k : ℕ) (hk : 2 ≤ k) :
    ((kPellGraph n k).cubePolynomial ℕ).degree = n := by
  obtain ⟨_, hcoeff⟩ := natDegree_le_and_coeff_self_cubePolynomial_kPellGraph n k hk
  have hne : (kPellGraph n k).cubePolynomial ℕ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact pow_ne_zero n (by omega) hcoeff.symm
  rw [Polynomial.degree_eq_natDegree hne, natDegree_cubePolynomial_kPellGraph n k hk]

end Papers.arxiv_2307_13317
