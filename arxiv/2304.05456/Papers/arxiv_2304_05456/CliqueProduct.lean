module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carmon, Amir Yehudayoff, "Dual
   Systolic Graphs", arXiv:2304.05456, https://arxiv.org/abs/2304.05456. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2304_05456.WeakDefs

/-!
# Clique Product Graphs and Hypercube Counterexamples

Recursive clique product construction $CP^{(d)}$, minimal size recurrence for weakly dual systolic
graphs, block decomposition, failure of color independence on $CP^{(3)}$, and pseudo-cube
and non-dual-systolic properties of the Boolean hypercube $Q_d$ from Daniel Carmon and Amir
Yehudayoff, "Dual systolic graphs" (`arXiv:2304.05456`):

- Sizes `cliqueProductSize`, vertex types `CliqueProductVertex`, and involution `flipPartner`.
- Graphs `cliqueProduct`, colorings `cliqueProductColoring`, regularity, proper coloring,
  connectedness, and weak dual systolicity `cliqueProduct_isWeaklyDualSystolic` (`clm:H`).
- Minimal size recurrence `cliqueProductSize_le_card_of_isWeaklyDualSystolic` (`simple_rec`) and
  exponent inequality `cliqueProductSize_pow_lt`.
- Block decomposition `CliqueProductBlockIdx`, `cliqueProductBlockEquiv`, and
  `cliqueProduct_adj_and_block_eq_iff`.
- Failure of color independence on `CP^{(3)}` (`not_isPseudoCube_cliqueProduct_three`).
- Boolean hypercube coloring `hypercubeColoring`, `hypercube_isPseudoCube`,
  `ncard_color_edges_hypercube`, and `not_isDualSystolic_hypercube_of_two_le`.

## Source correspondence

- `main.tex:205-210`, `main.tex:727-731`: `hypercubeColoring`, `hypercube_isPseudoCube`,
  `ncard_color_edges_hypercube`, `not_isDualSystolic_hypercube_of_two_le`.
- `main.tex:906-914` (`\eqref{simple_rec}`): `cliqueProductSize_le_card_of_isWeaklyDualSystolic`.
- `main.tex:916-922`, `main.tex:968-977` (`clm:H`): `cliqueProduct`, `cliqueProductColoring`,
  `cliqueProduct_isWeaklyDualSystolic`.
- `main.tex:940-942` (`fig:clique_prod`): `not_isPseudoCube_cliqueProduct_three`.
- `main.tex:1491-1492`: `cliqueProductSize_pow_lt`.

## Formalization Notes

None.
-/

universe u

public section

namespace Papers.arxiv_2304_05456

open Finset SimpleGraph

/-! ### 1. Clique Product Sizes, Vertex Types, and Flip Partner -/

section CliqueProductBasics

/-- Number of vertices `n^{(d)}` of `CP^{(d)}`: `n^{(0)} = 1`,
`n^{(d + 1)} = n^{(d)} * (n^{(d)} + 1)`. -/
@[expose] def cliqueProductSize : ℕ → ℕ
  | 0 => 1
  | d + 1 => cliqueProductSize d * (cliqueProductSize d + 1)

@[simp] theorem cliqueProductSize_zero : cliqueProductSize 0 = 1 := by rw [cliqueProductSize.eq_1]

@[simp] theorem cliqueProductSize_succ (d : ℕ) :
    cliqueProductSize (d + 1) = cliqueProductSize d * (cliqueProductSize d + 1) := by
  rw [cliqueProductSize.eq_2]

theorem cliqueProductSize_one : cliqueProductSize 1 = 2 := by simp
theorem cliqueProductSize_two : cliqueProductSize 2 = 6 := by simp
theorem cliqueProductSize_three : cliqueProductSize 3 = 42 := by simp

/-- Every `cliqueProductSize d` is strictly positive. -/
theorem cliqueProductSize_pos (d : ℕ) : 0 < cliqueProductSize d := by
  induction d with
  | zero => simp
  | succ d ih => rw [cliqueProductSize_succ]; exact Nat.mul_pos ih (Nat.succ_pos _)

/-- For `d ≥ 1`, `cliqueProductSize d ≥ 2`. -/
theorem cliqueProductSize_two_le {d : ℕ} (hd : 1 ≤ d) : 2 ≤ cliqueProductSize d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [cliqueProductSize_succ]; have hm := cliqueProductSize_pos m; nlinarith

/-- Vertex type of the `d`-dimensional clique product `CP^{(d)}`. -/
@[expose] def CliqueProductVertex : ℕ → Type
  | 0 => Unit
  | d + 1 => Fin (cliqueProductSize d + 1) × CliqueProductVertex d

instance instFintypeCliqueProductVertex : ∀ d : ℕ, Fintype (CliqueProductVertex d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => @instFintypeProd _ _ _ (instFintypeCliqueProductVertex d)

instance instDecidableEqCliqueProductVertex : ∀ d : ℕ, DecidableEq (CliqueProductVertex d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 => @instDecidableEqProd _ _ _ (instDecidableEqCliqueProductVertex d)

instance instNonemptyCliqueProductVertex : ∀ d : ℕ, Nonempty (CliqueProductVertex d)
  | 0 => inferInstanceAs (Nonempty Unit)
  | d + 1 => @instNonemptyProd _ _ _ (instNonemptyCliqueProductVertex d)

/-- Computable equivalence `CliqueProductVertex d ≃ Fin (cliqueProductSize d)`. -/
def cliqueProductEquiv : ∀ d : ℕ, CliqueProductVertex d ≃ Fin (cliqueProductSize d)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, cliqueProductSize_pos 0⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Fin.ext <| by
        have hlt : x.val < 1 := Nat.lt_of_lt_of_eq x.isLt cliqueProductSize_zero
        change 0 = x.val; omega }
  | d + 1 =>
    (Equiv.prodComm (Fin (cliqueProductSize d + 1)) (CliqueProductVertex d)).trans
      (((cliqueProductEquiv d).prodCongr (Equiv.refl _)).trans finProdFinEquiv)

@[simp] theorem card_cliqueProductVertex (d : ℕ) :
    Fintype.card (CliqueProductVertex d) = cliqueProductSize d :=
  (Fintype.card_congr (cliqueProductEquiv d)).trans (Fintype.card_fin _)

private lemma neg_succ_val_pos {n : ℕ} (k : Fin n) : 0 < (-k.succ).val :=
  Fin.pos_iff_ne_zero.mpr (neg_ne_zero.mpr (Fin.succ_ne_zero k))

/-- Involutive partner on `CliqueProductVertex d` sending `i ∈ {1, …, n^{(d)}}` to `-i`
modulo `n^{(d)} + 1`. -/
def flipPartner (d : ℕ) (u : CliqueProductVertex d) : CliqueProductVertex d :=
  (cliqueProductEquiv d).symm ⟨(-(cliqueProductEquiv d u).succ).val - 1, by
    have := neg_succ_val_pos (cliqueProductEquiv d u)
    have := (-(cliqueProductEquiv d u).succ).isLt; omega⟩

/-- Applying `cliqueProductEquiv` and `Fin.succ` to `flipPartner d u` negates
`(cliqueProductEquiv d u).succ` modulo `n^{(d)} + 1`. -/
@[simp] theorem cliqueProductEquiv_succ_flipPartner (d : ℕ) (u : CliqueProductVertex d) :
    (cliqueProductEquiv d (flipPartner d u)).succ = -(cliqueProductEquiv d u).succ := by
  rw [flipPartner.eq_1, Equiv.apply_symm_apply]; apply Fin.ext
  have hpos := neg_succ_val_pos (cliqueProductEquiv d u)
  simp only [Fin.val_succ]; omega

/-- `flipPartner d` is an involution on `CliqueProductVertex d`. -/
theorem flipPartner_involutive (d : ℕ) : Function.Involutive (flipPartner d) := fun u ↦
  (cliqueProductEquiv d).injective <| Fin.succ_injective _ <| by
    rw [cliqueProductEquiv_succ_flipPartner, cliqueProductEquiv_succ_flipPartner, neg_neg]

@[simp] theorem flipPartner_flipPartner (d : ℕ) (u : CliqueProductVertex d) :
    flipPartner d (flipPartner d u) = u :=
  flipPartner_involutive d u

end CliqueProductBasics

/-! ### 2. Clique Product Graphs and Edge Colorings (`clm:H`) -/

section CliqueProductGraphs

/-- The `d`-dimensional clique product graph `CP^{(d)}` (`main.tex:916-922, 968-977`). -/
def cliqueProduct : (d : ℕ) → SimpleGraph (CliqueProductVertex d)
  | 0 => ⊥
  | d + 1 =>
    { Adj := fun p₁ p₂ ↦
        (p₁.1 = p₂.1 ∧ (cliqueProduct d).Adj p₁.2 p₂.2) ∨
        (p₂.1 = p₁.1 + (cliqueProductEquiv d p₁.2).succ ∧ p₂.2 = flipPartner d p₁.2)
      symm := ⟨by
        rintro p₁ p₂ (⟨hj, hadj⟩ | ⟨hj, hu⟩)
        · exact Or.inl ⟨hj.symm, hadj.symm⟩
        · exact Or.inr ⟨by rw [hu, cliqueProductEquiv_succ_flipPartner, hj, add_neg_cancel_right],
            by rw [hu, flipPartner_flipPartner]⟩⟩
      loopless := ⟨by
        rintro p (⟨_, hadj⟩ | ⟨hj, _⟩)
        · exact (cliqueProduct d).loopless.irrefl p.2 hadj
        · simpa using hj.symm⟩ }

theorem cliqueProduct_zero : cliqueProduct 0 = ⊥ := by rw [cliqueProduct.eq_1]

/-- Adjacency characterization for `cliqueProduct (d + 1)`. -/
theorem cliqueProduct_succ_adj {d : ℕ} (p₁ p₂ : CliqueProductVertex (d + 1)) :
    (cliqueProduct (d + 1)).Adj p₁ p₂ ↔
      (p₁.1 = p₂.1 ∧ (cliqueProduct d).Adj p₁.2 p₂.2) ∨
      (p₂.1 = p₁.1 + (cliqueProductEquiv d p₁.2).succ ∧ p₂.2 = flipPartner d p₁.2) := by
  rw [cliqueProduct.eq_2]

instance instDecidableRelCliqueProductAdj : ∀ d : ℕ, DecidableRel (cliqueProduct d).Adj
  | 0 => fun _ _ ↦ isFalse fun h ↦ by rw [cliqueProduct_zero] at h; exact h
  | d + 1 => fun p₁ p₂ ↦
    let _ := instDecidableRelCliqueProductAdj d
    decidable_of_iff
      ((p₁.1 = p₂.1 ∧ (cliqueProduct d).Adj p₁.2 p₂.2) ∨
       (p₂.1 = p₁.1 + (cliqueProductEquiv d p₁.2).succ ∧ p₂.2 = flipPartner d p₁.2))
      (cliqueProduct_succ_adj p₁ p₂).symm

private lemma cliqueProduct_succ_adj_of_eq {d : ℕ} {p₁ p₂ : CliqueProductVertex (d + 1)}
    (h : (cliqueProduct (d + 1)).Adj p₁ p₂) (heq : p₁.1 = p₂.1) :
    (cliqueProduct d).Adj p₁.2 p₂.2 := by
  rcases (cliqueProduct_succ_adj p₁ p₂).mp h with ⟨_, hadj⟩ | ⟨hj, _⟩
  · exact hadj
  · exact False.elim (by simpa using (heq.trans hj).symm)

private lemma cliqueProduct_succ_adj_of_ne {d : ℕ} {p₁ p₂ : CliqueProductVertex (d + 1)}
    (h : (cliqueProduct (d + 1)).Adj p₁ p₂) (hne : p₁.1 ≠ p₂.1) :
    p₂.1 = p₁.1 + (cliqueProductEquiv d p₁.2).succ ∧ p₂.2 = flipPartner d p₁.2 := by
  rcases (cliqueProduct_succ_adj p₁ p₂).mp h with ⟨heq, _⟩ | hcross
  · exact False.elim (hne heq)
  · exact hcross

/-- Canonical `d`-edge coloring of `cliqueProduct d`, assigning `Fin.last d` to cross-copy
edges at level `d + 1` and lifting colors `0, …, d - 1` from copies of `cliqueProduct d`. -/
def cliqueProductColoring : (d : ℕ) → (cliqueProduct d).EdgeLabeling (Fin d)
  | 0 => SimpleGraph.EdgeLabeling.mk
      (fun _ _ h ↦ by rw [cliqueProduct_zero] at h; exact False.elim h)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  | d + 1 =>
    SimpleGraph.EdgeLabeling.mk
      (fun p₁ p₂ h ↦
        if hj : p₁.1 = p₂.1 then
          Fin.castSucc ((cliqueProductColoring d).get p₁.2 p₂.2
            (cliqueProduct_succ_adj_of_eq h hj))
        else Fin.last d)
      (fun p₁ p₂ h ↦ by
        split_ifs with hj₁ hj₂ hj₂
        · exact congrArg Fin.castSucc (SimpleGraph.EdgeLabeling.get_comm p₁.2 p₂.2 _)
        · exact False.elim (hj₂ hj₁.symm)
        · exact False.elim (hj₁ hj₂.symm)
        · rfl)

private lemma cliqueProductColoring_succ_get {d : ℕ} (p₁ p₂ : CliqueProductVertex (d + 1))
    (h : (cliqueProduct (d + 1)).Adj p₁ p₂) :
    (cliqueProductColoring (d + 1)).get p₁ p₂ h =
      if hj : p₁.1 = p₂.1 then
        Fin.castSucc ((cliqueProductColoring d).get p₁.2 p₂.2
          (cliqueProduct_succ_adj_of_eq h hj))
      else Fin.last d := by
  rw [cliqueProductColoring.eq_2, SimpleGraph.EdgeLabeling.get_mk]

/-- `cliqueProduct d` is `d`-regular. -/
theorem isRegularOfDegree_cliqueProduct :
    ∀ d : ℕ, (cliqueProduct d).IsRegularOfDegree d
  | 0 => fun v ↦ by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext w; simp [cliqueProduct_zero]
  | d + 1 => fun p ↦ by
    rw [← card_neighborFinset_eq_degree]
    let cross : CliqueProductVertex (d + 1) :=
      (p.1 + (cliqueProductEquiv d p.2).succ, flipPartner d p.2)
    let f : CliqueProductVertex d ↪ CliqueProductVertex (d + 1) :=
      ⟨fun v ↦ (p.1, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hf : ∀ v, f v = (p.1, v) := fun _ ↦ rfl
    have hpart : (cliqueProduct (d + 1)).neighborFinset p =
        insert cross (((cliqueProduct d).neighborFinset p.2).map f) := by
      ext q
      rw [mem_neighborFinset, cliqueProduct_succ_adj, Finset.mem_insert, Finset.mem_map]
      simp_rw [hf, mem_neighborFinset]
      constructor
      · rintro (⟨hj, hadj⟩ | ⟨hj, hflip⟩)
        · exact Or.inr ⟨q.2, hadj, Prod.ext (by simp [hj]) rfl⟩
        · exact Or.inl (Prod.ext hj hflip)
      · rintro (rfl | ⟨v, hadj, hv⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨by simpa using congrArg Prod.fst hv,
            by have hv2 : v = q.2 := congrArg Prod.snd hv; exact hv2 ▸ hadj⟩
    have hnotmem : cross ∉ ((cliqueProduct d).neighborFinset p.2).map f := by
      rw [Finset.mem_map]; rintro ⟨v, _, hv⟩; rw [hf] at hv
      simpa [cross] using (congrArg (fun z : CliqueProductVertex (d + 1) ↦ z.1) hv).symm
    rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_map,
      card_neighborFinset_eq_degree, isRegularOfDegree_cliqueProduct d p.2]

/-- `cliqueProductColoring d` is a proper `d`-edge coloring of `cliqueProduct d`. -/
theorem isProperEdgeColoring_cliqueProduct :
    ∀ d : ℕ, (cliqueProduct d).IsProperEdgeColoring (cliqueProductColoring d)
  | 0 => SimpleGraph.isProperEdgeColoring_iff_forall_adj.mpr fun _ _ _ h₁ ↦ by
    rw [cliqueProduct_zero] at h₁; exact False.elim h₁
  | d + 1 => SimpleGraph.isProperEdgeColoring_iff_forall_adj.mpr fun p q₁ q₂ h₁ h₂ hcol ↦ by
    change (cliqueProductColoring (d + 1)).get p q₁ h₁ =
      (cliqueProductColoring (d + 1)).get p q₂ h₂ at hcol
    rw [cliqueProductColoring_succ_get, cliqueProductColoring_succ_get] at hcol
    split_ifs at hcol with hj₁ hj₂ hj₂
    · have ih := (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp
        (isProperEdgeColoring_cliqueProduct d)) p.2 q₁.2 q₂.2
        (cliqueProduct_succ_adj_of_eq h₁ hj₁) (cliqueProduct_succ_adj_of_eq h₂ hj₂)
        (Fin.castSucc_injective d hcol)
      exact Prod.ext (hj₁.symm.trans hj₂) ih
    · exact False.elim ((Fin.castSucc_lt_last _).ne hcol)
    · exact False.elim ((Fin.castSucc_lt_last _).ne hcol.symm)
    · obtain ⟨h1a, h1b⟩ := cliqueProduct_succ_adj_of_ne h₁ hj₁
      obtain ⟨h2a, h2b⟩ := cliqueProduct_succ_adj_of_ne h₂ hj₂
      exact Prod.ext (h1a.trans h2a.symm) (h1b.trans h2b.symm)

private lemma cliqueProduct_copy_reachable {d : ℕ} (j : Fin (cliqueProductSize d + 1))
    (u₁ u₂ : CliqueProductVertex d) (hconn : (cliqueProduct d).Connected) :
    (cliqueProduct (d + 1)).Reachable (j, u₁) (j, u₂) :=
  let ⟨w⟩ := hconn.preconnected u₁ u₂
  ⟨w.map ⟨fun u ↦ (j, u),
    fun hadj ↦ (cliqueProduct_succ_adj (_, _) (_, _)).mpr (Or.inl ⟨rfl, hadj⟩)⟩⟩

/-- Every clique product graph `cliqueProduct d` is connected. -/
theorem connected_cliqueProduct : ∀ d : ℕ, (cliqueProduct d).Connected
  | 0 => ⟨fun () () ↦ SimpleGraph.Reachable.refl ()⟩
  | d + 1 => ⟨fun ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ ↦ by
    have ih := connected_cliqueProduct d
    by_cases hj : j₁ = j₂
    · subst hj; exact cliqueProduct_copy_reachable j₁ u₁ u₂ ih
    · let δ := j₂ - j₁
      have hδ_pos : 0 < δ.val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hj))
      let u := (cliqueProductEquiv d).symm ⟨δ.val - 1, by have := δ.isLt; omega⟩
      have hsucc : (cliqueProductEquiv d u).succ = δ := by
        rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp only [Fin.val_succ]; omega)
      have hadj : (cliqueProduct (d + 1)).Adj (j₁, u) (j₂, flipPartner d u) :=
        (cliqueProduct_succ_adj (_, _) (_, _)).mpr
          (Or.inr ⟨by rw [hsucc]; exact (add_sub_cancel j₁ j₂).symm, rfl⟩)
      exact (cliqueProduct_copy_reachable j₁ u₁ u ih).trans
        ((SimpleGraph.Adj.reachable hadj).trans
          (cliqueProduct_copy_reachable j₂ (flipPartner d u) u₂ ih))⟩

private lemma deleteColor_cliqueProduct_last_adj {d : ℕ}
    (p₁ p₂ : CliqueProductVertex (d + 2)) :
    (deleteColor (cliqueProductColoring (d + 2)) (Fin.last (d + 1))).Adj p₁ p₂ ↔
      p₁.1 = p₂.1 ∧ (cliqueProduct (d + 1)).Adj p₁.2 p₂.2 := by
  rw [deleteColor_adj]
  constructor
  · rintro ⟨hadj, hne⟩
    by_cases hj : p₁.1 = p₂.1
    · exact ⟨hj, cliqueProduct_succ_adj_of_eq hadj hj⟩
    · exfalso; apply hne; rw [cliqueProductColoring_succ_get]; split_ifs; rfl
  · rintro ⟨hj, hadj⟩
    refine ⟨(cliqueProduct_succ_adj p₁ p₂).mpr (Or.inl ⟨hj, hadj⟩), ?_⟩
    rw [cliqueProductColoring_succ_get]; split_ifs; exact (Fin.castSucc_lt_last _).ne

private lemma deleteColor_cliqueProduct_last_reachable_iff {d : ℕ}
    (p₁ p₂ : CliqueProductVertex (d + 2)) :
    (deleteColor (cliqueProductColoring (d + 2)) (Fin.last (d + 1))).Reachable p₁ p₂ ↔
      p₁.1 = p₂.1 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact ((deleteColor_cliqueProduct_last_adj _ _).mp hadj).1.trans ih
  · intro hj
    obtain ⟨w⟩ := (connected_cliqueProduct (d + 1)).preconnected p₁.2 p₂.2
    let φ : cliqueProduct (d + 1) →g
        deleteColor (cliqueProductColoring (d + 2)) (Fin.last (d + 1)) :=
      ⟨fun u ↦ (p₁.1, u), fun hadj ↦
        (deleteColor_cliqueProduct_last_adj (_, _) (_, _)).mpr ⟨rfl, hadj⟩⟩
    exact ⟨(Prod.ext rfl rfl : (p₁.1, p₁.2) = p₁) ▸
      (Prod.ext hj rfl : (p₁.1, p₂.2) = p₂) ▸ w.map φ⟩

private lemma simple_contractExceptColor_cliqueProduct_last (d : ℕ) :
    (contractExceptColor (cliqueProductColoring (d + 2)) (Fin.last (d + 1))).Simple := by
  have hne_col : ∀ {a b} (h : (cliqueProduct (d + 2)).Adj a b),
      (cliqueProductColoring (d + 2)).get a b h = Fin.last (d + 1) → a.1 ≠ b.1 :=
    fun h hc heq ↦ by
      rw [cliqueProductColoring_succ_get] at hc; split_ifs at hc
      exact (Fin.castSucc_lt_last _).ne hc
  rw [simple_contractExceptColor_iff]
  refine ⟨(loopless_contractExceptColor_iff _ _).mpr fun p₁ p₂ hadj hcol heq ↦ ?_,
    fun a₁ b₁ a₂ b₂ h₁ h₂ hc₁ hc₂ ha hb ↦ ?_⟩
  · rw [SimpleGraph.ConnectedComponent.eq, deleteColor_cliqueProduct_last_reachable_iff] at heq
    exact hne_col hadj hcol heq
  · rw [SimpleGraph.ConnectedComponent.eq, deleteColor_cliqueProduct_last_reachable_iff] at ha hb
    obtain ⟨h1a, h1b⟩ := cliqueProduct_succ_adj_of_ne h₁ (hne_col h₁ hc₁)
    obtain ⟨h2a, h2b⟩ := cliqueProduct_succ_adj_of_ne h₂ (hne_col h₂ hc₂)
    have ha₂ : a₁.2 = a₂.2 := (cliqueProductEquiv (d + 1)).injective <| Fin.succ_injective _ <|
      add_left_cancel (a := a₁.1) <| by rw [← h1a, ha, ← h2a, hb]
    rw [Prod.ext ha ha₂, Prod.ext hb (by rw [h1b, h2b, ha₂])]

/-- **Claim `clm:H`** (`main.tex:916-922, 968-977`): for every `d ≥ 1`, `cliqueProduct d` with
`cliqueProductColoring d` is weakly dual systolic. -/
theorem cliqueProduct_isWeaklyDualSystolic :
    ∀ {d : ℕ}, 1 ≤ d → IsWeaklyDualSystolic (cliqueProduct d) d (cliqueProductColoring d)
  | 0, hd => by omega
  | 1, _ => by
    rw [isWeaklyDualSystolic_one, isWeakPseudoCube_one]
    exact ⟨isRegularOfDegree_cliqueProduct 1, isProperEdgeColoring_cliqueProduct 1⟩
  | d + 2, _ => by
    have ih := cliqueProduct_isWeaklyDualSystolic (d := d + 1) (by omega)
    have hsimp := simple_contractExceptColor_cliqueProduct_last d
    have hcomps : ∀ C : (deleteColor (cliqueProductColoring (d + 2))
        (Fin.last (d + 1))).ConnectedComponent,
        IsWeaklyDualSystolic C.toSimpleGraph (d + 1)
          (restrictColoringLast (cliqueProductColoring (d + 2)) C) := fun C ↦ by
      obtain ⟨p₀, hp₀⟩ := C.exists_rep
      have hj_eq : ∀ p : C, p.1.1 = p₀.1 := fun p ↦
        (deleteColor_cliqueProduct_last_reachable_iff p.1 p₀).mp
          (SimpleGraph.ConnectedComponent.eq.mp (p.2.trans hp₀.symm))
      have hj_mem : ∀ u : CliqueProductVertex (d + 1), (p₀.1, u) ∈ C := fun u ↦
        (SimpleGraph.ConnectedComponent.eq.mpr
          ((deleteColor_cliqueProduct_last_reachable_iff (p₀.1, u) p₀).mpr rfl)).trans hp₀
      let φ : C.toSimpleGraph ≃g cliqueProduct (d + 1) :=
        { toFun := fun p ↦ p.1.2
          invFun := fun u ↦ ⟨(p₀.1, u), hj_mem u⟩
          left_inv := fun p ↦ Subtype.ext (Prod.ext (hj_eq p).symm rfl)
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {p q} ↦ by
            change (cliqueProduct (d + 1)).Adj p.1.2 q.1.2 ↔
              (deleteColor (cliqueProductColoring (d + 2)) (Fin.last (d + 1))).Adj p.1 q.1
            rw [deleteColor_cliqueProduct_last_adj]
            exact ⟨fun h ↦ ⟨(hj_eq p).trans (hj_eq q).symm, h⟩, fun ⟨_, h⟩ ↦ h⟩ }
      have hcol_eq : (cliqueProductColoring (d + 1)).pullback φ.toHom =
          restrictColoringLast (cliqueProductColoring (d + 2)) C := by
        apply SimpleGraph.EdgeLabeling.ext_get; intro p q hpq
        apply Fin.castSucc_injective; rw [restrictColoringLast_get]
        have hpb : ((cliqueProductColoring (d + 1)).pullback φ.toHom).get p q hpq =
            (cliqueProductColoring (d + 1)).get p.1.2 q.1.2 (φ.map_rel_iff.mpr hpq) := rfl
        rw [hpb]; conv_rhs => rw [cliqueProductColoring_succ_get]
        split_ifs with hj
        · rfl
        · exact False.elim (hj ((hj_eq p).trans (hj_eq q).symm))
      rw [← hcol_eq]; exact IsWeaklyDualSystolic.iso φ ih
    rw [isWeaklyDualSystolic_succ_succ]; refine ⟨?_, hsimp, hcomps⟩
    rw [isWeakPseudoCube_succ_succ]
    exact ⟨isRegularOfDegree_cliqueProduct (d + 2), isProperEdgeColoring_cliqueProduct (d + 2),
      ((simple_contractExceptColor_iff _ _).mp hsimp).1, fun C ↦ (hcomps C).isWeakPseudoCube⟩

end CliqueProductGraphs

/-! ### 3. Minimal Size Recurrence (`simple_rec`) and Exponent Bound -/

section SizeRecurrence

/-- **Recurrence lower bound `simple_rec`** (`main.tex:906-914`): every `d`-dimensional weakly
dual systolic graph on a nonempty finite vertex type has ≥ `cliqueProductSize d` vertices. -/
theorem cliqueProductSize_le_card_of_isWeaklyDualSystolic :
    ∀ {d : ℕ} {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V}
      {χ : G.EdgeLabeling (Fin d)},
      IsWeaklyDualSystolic G d χ → cliqueProductSize d ≤ Fintype.card V
  | 0, _, _, _, _, _, h => by rw [isWeaklyDualSystolic_zero] at h; exact False.elim h
  | 1, V, _, hne, G, χ, h => by
    classical
    let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
    rw [isWeaklyDualSystolic_one, isWeakPseudoCube_one] at h; obtain ⟨v⟩ := hne
    have hdeg : (G.neighborFinset v).card = 1 := by
      rw [card_neighborFinset_eq_degree, h.1.degree_eq v]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
    rw [cliqueProductSize_one]
    exact Fintype.one_lt_card_iff.mpr ⟨v, w, ((G.mem_neighborFinset v w).mp hw).ne⟩
  | d + 2, V, _, hne, G, χ, h => by
    classical
    let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
    rw [isWeaklyDualSystolic_succ_succ] at h; rcases h with ⟨hwp, hsimp, hcomps⟩
    rw [isWeakPseudoCube_succ_succ] at hwp; rcases hwp with ⟨hreg, hprop, -, -⟩
    let H := deleteColor χ (Fin.last (d + 1))
    have hih : ∀ C : H.ConnectedComponent, cliqueProductSize (d + 1) ≤ Fintype.card C := fun C ↦
      let _ : Nonempty C := ⟨⟨C.nonempty_supp.some, C.nonempty_supp.some_mem⟩⟩
      cliqueProductSize_le_card_of_isWeaklyDualSystolic (hcomps C)
    obtain ⟨v₀⟩ := hne; let C₀ : H.ConnectedComponent := H.connectedComponentMk v₀
    let nbr (u : C₀) := existsUnique_color_neighbor hreg hprop u.1 (Fin.last (d + 1))
    let w : C₀ → V := fun u ↦ (nbr u).exists.choose
    have hw_adj : ∀ u : C₀, G.Adj u.1 (w u) := fun u ↦ (nbr u).exists.choose_spec.choose
    have hw_col : ∀ u : C₀, χ.get u.1 (w u) (hw_adj u) = Fin.last (d + 1) :=
      fun u ↦ (nbr u).exists.choose_spec.choose_spec
    let comp : C₀ → H.ConnectedComponent := fun u ↦ H.connectedComponentMk (w u)
    obtain ⟨hloop, huniq⟩ := (simple_contractExceptColor_iff χ (Fin.last (d + 1))).mp hsimp
    have hcomp_ne : ∀ u : C₀, comp u ≠ C₀ := fun u heq ↦
      (loopless_contractExceptColor_iff χ (Fin.last (d + 1))).mp hloop
        (hw_adj u) (hw_col u) (u.2.trans heq.symm)
    have hcomp_inj : Function.Injective comp := fun u₁ u₂ heq ↦ by
      have hsym := huniq (hw_adj u₁) (hw_adj u₂) (hw_col u₁) (hw_col u₂)
        (u₁.2.trans u₂.2.symm) heq
      rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext h1
      · exact False.elim <| hcomp_ne u₂ <| by
          change H.connectedComponentMk (w u₂) = C₀; rw [← h1]; exact u₁.2
    let T : Finset H.ConnectedComponent := insert C₀ (Finset.univ.image comp)
    have hC₀_not_mem : C₀ ∉ Finset.univ.image comp := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨u, hu⟩; exact hcomp_ne u hu
    have hT_card : T.card = Fintype.card C₀ + 1 := by
      rw [Finset.card_insert_of_notMem hC₀_not_mem,
        Finset.card_image_of_injective Finset.univ hcomp_inj, Finset.card_univ, add_comm]
    let e_sigma : (Σ C : H.ConnectedComponent, C) ≃ V :=
      { toFun := fun ⟨_, u⟩ ↦ u.1, invFun := fun v ↦ ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩,
        left_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by
          have hcc : H.connectedComponentMk v = C := hv; subst hcc; rfl
        right_inv := fun _ ↦ rfl }
    have hsum_ge : T.card * cliqueProductSize (d + 1) ≤ Fintype.card V := by
      rw [← Fintype.card_congr e_sigma, Fintype.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun C _ ↦ hih C).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    rw [cliqueProductSize_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hih C₀) 1)).trans (hT_card ▸ hsum_ge)

/-- Strict doubly-exponential growth: `(n^{(m)})^{2^k} < n^{(m + k)}` for all `m` and `k ≥ 1`. -/
theorem cliqueProductSize_pow_lt_add (m : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → cliqueProductSize m ^ (2 ^ k) < cliqueProductSize (m + k)
  | 0, hk => by omega
  | 1, _ => by
    have hm := cliqueProductSize_pos m; rw [pow_one, pow_two, cliqueProductSize_succ]; nlinarith
  | k + 2, _ => by
    have hsq := Nat.pow_lt_pow_left
      (cliqueProductSize_pow_lt_add m (k := k + 1) (by omega)) (by decide : 2 ≠ 0)
    have hpos := cliqueProductSize_pos (m + (k + 1))
    have hnext : cliqueProductSize (m + (k + 1)) ^ 2 < cliqueProductSize (m + (k + 2)) := by
      rw [show m + (k + 2) = m + (k + 1) + 1 by omega, cliqueProductSize_succ, pow_two]; nlinarith
    rw [show 2 ^ (k + 2) = 2 ^ (k + 1) * 2 by ring, pow_mul]; exact hsq.trans hnext

/-- **Exponent inequality** (`main.tex:1491-1492`): for `1 ≤ k ≤ d`,
`(n^{(d - k)})^{2^k} < n^{(d)}`. -/
theorem cliqueProductSize_pow_lt {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    cliqueProductSize (d - k) ^ (2 ^ k) < cliqueProductSize d := by
  have h := cliqueProductSize_pow_lt_add (d - k) hk1
  rwa [Nat.sub_add_cancel hkd] at h

end SizeRecurrence

/-! ### 4. Block Decomposition for Threshold Rank -/

section BlockDecomposition

/-- Block index indexing the copies of `CP^{(m)}` inside `CP^{(m + k)}`. -/
@[expose] def CliqueProductBlockIdx (m : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin (cliqueProductSize (m + k) + 1) × CliqueProductBlockIdx m k

instance instFintypeCliqueProductBlockIdx (m : ℕ) :
    ∀ k : ℕ, Fintype (CliqueProductBlockIdx m k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ _ (instFintypeCliqueProductBlockIdx m k)

instance instDecidableEqCliqueProductBlockIdx (m : ℕ) :
    ∀ k : ℕ, DecidableEq (CliqueProductBlockIdx m k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqProd _ _ _ (instDecidableEqCliqueProductBlockIdx m k)

instance instNonemptyCliqueProductBlockIdx (m : ℕ) :
    ∀ k : ℕ, Nonempty (CliqueProductBlockIdx m k)
  | 0 => inferInstanceAs (Nonempty Unit)
  | k + 1 => @instNonemptyProd _ _ _ (instNonemptyCliqueProductBlockIdx m k)

/-- Block decomposition equivalence
`CliqueProductVertex (m + k) ≃ CliqueProductBlockIdx m k × CliqueProductVertex m`. -/
def cliqueProductBlockEquiv (m : ℕ) :
    ∀ k : ℕ, CliqueProductVertex (m + k) ≃ CliqueProductBlockIdx m k × CliqueProductVertex m
  | 0 => ⟨fun v ↦ ((), v), fun (_, v) ↦ v, fun _ ↦ rfl, fun (_, _) ↦ rfl⟩
  | k + 1 =>
    ((Equiv.refl (Fin (cliqueProductSize (m + k) + 1))).prodCongr
      (cliqueProductBlockEquiv m k)).trans (Equiv.prodAssoc _ _ _).symm

@[simp] theorem card_cliqueProductBlockIdx_mul (m k : ℕ) :
    Fintype.card (CliqueProductBlockIdx m k) * cliqueProductSize m =
      cliqueProductSize (m + k) := by
  have h := Fintype.card_congr (cliqueProductBlockEquiv m k)
  rw [Fintype.card_prod, card_cliqueProductVertex, card_cliqueProductVertex] at h; exact h.symm

/-- Inside each block of `cliqueProductBlockEquiv m k`, adjacency in `cliqueProduct (m + k)`
agrees with adjacency in `cliqueProduct m`. -/
theorem cliqueProduct_adj_and_block_eq_iff (m : ℕ) :
    ∀ (k : ℕ) (x y : CliqueProductVertex (m + k)),
      ((cliqueProduct (m + k)).Adj x y ∧
          (cliqueProductBlockEquiv m k x).1 = (cliqueProductBlockEquiv m k y).1) ↔
        ((cliqueProductBlockEquiv m k x).1 = (cliqueProductBlockEquiv m k y).1 ∧
          (cliqueProduct m).Adj (cliqueProductBlockEquiv m k x).2
            (cliqueProductBlockEquiv m k y).2)
  | 0, x, y => by
    change ((cliqueProduct m).Adj x y ∧ () = ()) ↔ (() = () ∧ (cliqueProduct m).Adj x y)
    exact and_comm
  | k + 1, x, y => by
    have ih := cliqueProduct_adj_and_block_eq_iff m k x.2 y.2
    have heq_block : (cliqueProductBlockEquiv m (k + 1) x).1 =
        (cliqueProductBlockEquiv m (k + 1) y).1 ↔
        x.1 = y.1 ∧ (cliqueProductBlockEquiv m k x.2).1 =
          (cliqueProductBlockEquiv m k y.2).1 := by
      change (x.1, (cliqueProductBlockEquiv m k x.2).1) =
        (y.1, (cliqueProductBlockEquiv m k y.2).1) ↔ _; exact Prod.ext_iff
    have hadj_succ : (cliqueProduct (m + (k + 1))).Adj x y ↔
        (x.1 = y.1 ∧ (cliqueProduct (m + k)).Adj x.2 y.2) ∨
        (y.1 = x.1 + (cliqueProductEquiv (m + k) x.2).succ ∧
          y.2 = flipPartner (m + k) x.2) :=
      cliqueProduct_succ_adj (d := m + k) x y
    change _ ↔ ((cliqueProductBlockEquiv m (k + 1) x).1 =
      (cliqueProductBlockEquiv m (k + 1) y).1 ∧
      (cliqueProduct m).Adj (cliqueProductBlockEquiv m k x.2).2
        (cliqueProductBlockEquiv m k y.2).2)
    rw [heq_block, hadj_succ]
    constructor
    · rintro ⟨(⟨_, hadj⟩ | ⟨hj, _⟩), hj', hb⟩
      · exact ⟨⟨hj', hb⟩, (ih.mp ⟨hadj, hb⟩).2⟩
      · exact False.elim (by simpa using (hj'.trans hj).symm)
    · rintro ⟨⟨hj', hb⟩, hadj⟩
      exact ⟨Or.inl ⟨hj', (ih.mpr ⟨hb, hadj⟩).1⟩, hj', hb⟩

end BlockDecomposition

/-! ### 5. `CP^{(3)}` Is Not a Pseudo-Cube (`fig:clique_prod`) -/

section CounterexampleCP3

private def cp1V (b : Fin 2) : CliqueProductVertex 1 := (b, ())
private def cp2V (a : Fin 3) (b : Fin 2) : CliqueProductVertex 2 := (a, cp1V b)
private def cp3V (k : Fin 7) (a : Fin 3) (b : Fin 2) : CliqueProductVertex 3 := (k, cp2V a b)

private lemma cp1V_equiv_val (b : Fin 2) : (cliqueProductEquiv 1 (cp1V b)).val = b.val := by
  fin_cases b <;> rfl

private lemma cp2V_equiv_val (a : Fin 3) (b : Fin 2) :
    (cliqueProductEquiv 2 (cp2V a b)).val = a.val + 3 * b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma cp3_del0_c1 (k : Fin 7) (a₁ a₂ : Fin 3) (b₁ b₂ : Fin 2)
    (h : a₂.val = (a₁.val + b₁.val + 1) % 3 ∧ b₂.val = 1 - b₁.val := by decide) :
    (deleteColor (cliqueProductColoring 3) 0).Adj (cp3V k a₁ b₁) (cp3V k a₂ b₂) := by
  have ha₁ := a₁.isLt; have ha₂ := a₂.isLt; have hb₁ := b₁.isLt; have hb₂ := b₂.isLt
  have ha : (cp2V a₂ b₂).1 = (cp2V a₁ b₁).1 + (cliqueProductEquiv 1 (cp1V b₁)).succ :=
    Fin.ext <| by
      rw [Fin.val_add, Fin.val_succ, cp1V_equiv_val b₁]
      change a₂.val = (a₁.val + (b₁.val + 1)) % (cliqueProductSize 1 + 1)
      rw [cliqueProductSize_one]; omega
  have hb : cp1V b₂ = flipPartner 1 (cp1V b₁) := by
    apply (cliqueProductEquiv 1).injective; apply Fin.succ_injective
    rw [cliqueProductEquiv_succ_flipPartner]; apply Fin.ext
    rw [Fin.val_neg, Fin.val_succ, Fin.val_succ, cp1V_equiv_val b₂, cp1V_equiv_val b₁]
    simp only [Fin.succ_ne_zero, ↓reduceIte]; rw [cliqueProductSize_one]; omega
  have hadj₃ : (cliqueProduct 3).Adj (cp3V k a₁ b₁) (cp3V k a₂ b₂) :=
    (cliqueProduct_succ_adj (d := 2) _ _).mpr <| Or.inl ⟨rfl,
      (cliqueProduct_succ_adj (d := 1) _ _).mpr (Or.inr ⟨ha, hb⟩)⟩
  refine deleteColor_adj.mpr ⟨hadj₃, ?_⟩
  rw [cliqueProductColoring_succ_get (d := 2) _ _ hadj₃]
  have hne : (cp2V a₁ b₁).1 ≠ (cp2V a₂ b₂).1 := fun heq ↦ by
    have hv : a₁.val = a₂.val := congrArg Fin.val heq; omega
  split_ifs with h3
  · rw [cliqueProductColoring_succ_get (d := 1)]; split_ifs with h2
    · exact False.elim (hne h2)
    · decide
  · exact False.elim (h3 rfl)

private lemma cp3_del0_c2 (k₁ k₂ : Fin 7) (a₁ a₂ : Fin 3) (b₁ b₂ : Fin 2)
    (h : k₂.val = (k₁.val + a₁.val + 3 * b₁.val + 1) % 7 ∧
      a₂.val + 3 * b₂.val = 5 - (a₁.val + 3 * b₁.val) := by decide) :
    (deleteColor (cliqueProductColoring 3) 0).Adj (cp3V k₁ a₁ b₁) (cp3V k₂ a₂ b₂) := by
  have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
  have ha₁ := a₁.isLt; have ha₂ := a₂.isLt; have hb₁ := b₁.isLt; have hb₂ := b₂.isLt
  have hk : (cp3V k₂ a₂ b₂).1 =
      (cp3V k₁ a₁ b₁).1 + (cliqueProductEquiv 2 (cp2V a₁ b₁)).succ :=
    Fin.ext <| by
      rw [Fin.val_add, Fin.val_succ, cp2V_equiv_val a₁ b₁]
      change k₂.val = (k₁.val + (a₁.val + 3 * b₁.val + 1)) % (cliqueProductSize 2 + 1)
      rw [cliqueProductSize_two]; omega
  have hq : cp2V a₂ b₂ = flipPartner 2 (cp2V a₁ b₁) := by
    apply (cliqueProductEquiv 2).injective; apply Fin.succ_injective
    rw [cliqueProductEquiv_succ_flipPartner]; apply Fin.ext
    rw [Fin.val_neg, Fin.val_succ, Fin.val_succ, cp2V_equiv_val a₂ b₂, cp2V_equiv_val a₁ b₁]
    simp only [Fin.succ_ne_zero, ↓reduceIte]; rw [cliqueProductSize_two]; omega
  have hadj₃ : (cliqueProduct 3).Adj (cp3V k₁ a₁ b₁) (cp3V k₂ a₂ b₂) :=
    (cliqueProduct_succ_adj (d := 2) _ _).mpr (Or.inr ⟨hk, hq⟩)
  have hne : (cp3V k₁ a₁ b₁).1 ≠ (cp3V k₂ a₂ b₂).1 := fun heq ↦ by
    have hk' := hk; rw [← heq] at hk'; exact absurd hk'.symm (by simp)
  refine deleteColor_adj.mpr ⟨hadj₃, ?_⟩
  rw [cliqueProductColoring_succ_get (d := 2) _ _ hadj₃]
  split_ifs with h3
  · exact False.elim (hne h3)
  · decide

/-- `CP^{(3)}` fails color independence for color `0` and is therefore not a pseudo-cube
(`main.tex:940-942`, `fig:clique_prod`). -/
theorem not_isPseudoCube_cliqueProduct_three :
    ¬ IsPseudoCube (cliqueProduct 3) 3 (cliqueProductColoring 3) := by
  intro hpc; rw [isPseudoCube_def] at hpc
  have hloop := (loopless_contractExceptColor_iff_not_reachable
    (cliqueProductColoring 3) 0).mp (hpc.2.2 0)
  have hadj3 : (cliqueProduct 3).Adj (cp3V 0 1 0) (cp3V 0 1 1) := by decide
  have hcol : (cliqueProductColoring 3).get (cp3V 0 1 0) (cp3V 0 1 1) hadj3 = 0 := by
    rw [cliqueProductColoring_succ_get (d := 2) _ _ hadj3]; split_ifs with h3
    · rw [cliqueProductColoring_succ_get (d := 1)]; split_ifs with h2
      · rw [cliqueProductColoring_succ_get (d := 0)]; split_ifs with h1
        · exact absurd h1 (by decide)
        · decide
      · exact False.elim (h2 rfl)
    · exact False.elim (h3 rfl)
  have hreach : (deleteColor (cliqueProductColoring 3) 0).Reachable
      (cp3V 0 1 0) (cp3V 0 1 1) :=
    let c := @Walk.cons _ (deleteColor (cliqueProductColoring 3) 0)
    ⟨c (cp3_del0_c1 0 1 2 0 1) <| c (cp3_del0_c2 0 6 2 0 1 0) <| c (cp3_del0_c1 6 0 1 0 1) <|
     c (cp3_del0_c2 6 4 1 1 1 0) <| c (cp3_del0_c1 4 1 2 0 1) <| c (cp3_del0_c2 4 3 2 0 1 0) <|
     c (cp3_del0_c1 3 0 1 0 1) <| c (cp3_del0_c2 3 1 1 1 1 0) <| c (cp3_del0_c1 1 1 2 0 1) <|
     c (cp3_del0_c2 1 0 2 0 1 0) <| c (cp3_del0_c1 0 0 1 0 1) .nil⟩
  exact hloop hadj3 hcol hreach

end CounterexampleCP3

/-! ### 6. Boolean Hypercube `Q_d` -/

section Hypercube

private lemma hypercube_unique_coord {d : ℕ} {x y : Fin d → Bool}
    (h : (hypercubeGraph d).Adj x y) (i : Fin d) (hi : x i ≠ y i) :
    Fin.find (fun j : Fin d ↦ x j ≠ y j)
      (let ⟨k, hk, _⟩ := hypercubeGraph_adj.mp h; ⟨k, hk⟩) = i :=
  (hypercubeGraph_adj_iff_existsUnique.mp h).unique
    (Fin.find_spec (let ⟨k, hk, _⟩ := hypercubeGraph_adj.mp h; ⟨k, hk⟩)) hi

/-- Canonical `d`-edge coloring of `Q_d = hypercubeGraph d`, mapping an edge `x ~ y` to the unique
coordinate `i : Fin d` where `x i ≠ y i`. -/
def hypercubeColoring (d : ℕ) : (hypercubeGraph d).EdgeLabeling (Fin d) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y h ↦ Fin.find (fun j : Fin d ↦ x j ≠ y j)
      (let ⟨k, hk, _⟩ := hypercubeGraph_adj.mp h; ⟨k, hk⟩))
    (fun x y h ↦ by
      obtain ⟨i, hi, _⟩ := hypercubeGraph_adj.mp h
      rw [hypercube_unique_coord h.symm i hi.symm, hypercube_unique_coord h i hi])

/-- An edge `x ~ y` in `hypercubeGraph d` receives color `i` iff `x i ≠ y i`. -/
theorem hypercubeColoring_get_eq_iff {d : ℕ} {x y : Fin d → Bool}
    (h : (hypercubeGraph d).Adj x y) (i : Fin d) :
    (hypercubeColoring d).get x y h = i ↔ x i ≠ y i := by
  rw [hypercubeColoring.eq_1, SimpleGraph.EdgeLabeling.get_mk]
  exact ⟨fun heq ↦ heq ▸ Fin.find_spec (let ⟨k, hk, _⟩ := hypercubeGraph_adj.mp h; ⟨k, hk⟩),
    fun hi ↦ hypercube_unique_coord h i hi⟩

@[simp] theorem hypercubeColoring_get_update {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (hypercubeColoring d).get x (Function.update x i (!x i))
      (adj_hypercubeGraph_update x i (Bool.not_ne_self _)) = i := by
  rw [hypercubeColoring_get_eq_iff]; simp

private lemma deleteColor_hypercube_coord_eq {d : ℕ} (i : Fin d) {a b : Fin d → Bool}
    (w : (deleteColor (hypercubeColoring d) i).Walk a b) : a i = b i := by
  induction w with
  | nil => rfl
  | @cons u v _ huv _ ih =>
    obtain ⟨hadj, hcol⟩ := deleteColor_adj.mp huv
    exact (by_contra fun hne ↦ hcol ((hypercubeColoring_get_eq_iff hadj i).mpr hne) : u i = v i)
      |>.trans ih

/-- The `d`-dimensional Boolean hypercube `Q_d` with `hypercubeColoring d` is a `d`-dimensional
pseudo-cube (`main.tex:205-210`). -/
theorem hypercube_isPseudoCube (d : ℕ) :
    IsPseudoCube (hypercubeGraph d) d (hypercubeColoring d) := by
  rw [isPseudoCube_def]
  refine ⟨isRegularOfDegree_hypercubeGraph d, ?_, fun i ↦ ?_⟩
  · rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro x y₁ y₂ h₁ h₂ hcol
    set i := (hypercubeColoring d).get x y₁ h₁
    obtain ⟨j₁, _, hj₁_eq⟩ := hypercubeGraph_adj.mp h₁
    obtain ⟨j₂, _, hj₂_eq⟩ := hypercubeGraph_adj.mp h₂
    have hi₁ : i = j₁ := by_contra fun hne ↦
      (hypercubeColoring_get_eq_iff h₁ i).mp rfl (hj₁_eq i hne)
    have hi₂ : i = j₂ := by_contra fun hne ↦
      (hypercubeColoring_get_eq_iff h₂ i).mp hcol.symm (hj₂_eq i hne)
    subst hi₁; funext k
    by_cases hk : k = i
    · subst hk
      have hne₁ := (hypercubeColoring_get_eq_iff h₁ i).mp rfl
      have hne₂ := (hypercubeColoring_get_eq_iff h₂ i).mp hcol.symm
      cases hxi : x i <;> cases hy₁ : y₁ i <;> cases hy₂ : y₂ i <;> simp_all
    · exact (hj₁_eq k hk).symm.trans (hj₂_eq k (hi₂ ▸ hk))
  · rw [loopless_contractExceptColor_iff_not_reachable]
    intro u v hadj hcol ⟨w⟩
    exact ((hypercubeColoring_get_eq_iff hadj i).mp hcol) (deleteColor_hypercube_coord_eq i w)

/-- For every color `i : Fin d`, `hypercubeGraph d` has exactly `2 ^ (d - 1)` edges of color
`i` (`main.tex:727-731`). -/
theorem ncard_color_edges_hypercube {d : ℕ} (i : Fin d) :
    {e : (hypercubeGraph d).edgeSet | hypercubeColoring d e = i}.ncard = 2 ^ (d - 1) := by
  let S : Set (hypercubeGraph d).edgeSet :=
    {e : (hypercubeGraph d).edgeSet | hypercubeColoring d e = i}
  let V₀ := {x : Fin d → Bool // x i = false}
  have e_sub : V₀ ≃ ({j : Fin d // j ≠ i} → Bool) :=
    { toFun := fun ⟨x, _⟩ j ↦ x j.1
      invFun := fun f ↦ ⟨fun j ↦ if hj : j = i then false else f ⟨j, hj⟩, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j = i <;> simp [hj, hx]
      right_inv := fun _ ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
  have hcard_V₀ : Fintype.card V₀ = 2 ^ (d - 1) := by
    rw [Fintype.card_congr e_sub, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  let φ : V₀ → (hypercubeGraph d).edgeSet := fun ⟨x, hx⟩ ↦
    ⟨s(x, Function.update x i true),
      (SimpleGraph.mem_edgeSet _).mpr (adj_hypercubeGraph_update x i (by simp [hx]))⟩
  have hφ_mem : ∀ x : V₀, φ x ∈ S := fun ⟨x, hx⟩ ↦ by
    have hadj : (hypercubeGraph d).Adj x (Function.update x i true) :=
      adj_hypercubeGraph_update x i (by simp [hx])
    change (hypercubeColoring d).get x (Function.update x i true) hadj = i
    rw [hypercubeColoring_get_eq_iff]; simp [hx]
  have hφ_inj : Function.Injective φ := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
    have hsym := congrArg Subtype.val hxy; rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exfalso; have hx' := congrFun h1 i; simp [hx] at hx'
  have hφ_surj : ∀ e ∈ S, ∃ x : V₀, φ x = e := by
    rintro ⟨e, he⟩ hcol
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have huv_ne : u i ≠ v i := (hypercubeColoring_get_eq_iff he i).mp hcol
      obtain ⟨k, _, hk_eq⟩ := hypercubeGraph_adj.mp he
      have hik : i = k := by_contra fun hne ↦ huv_ne (hk_eq i hne)
      subst hik
      cases hu : u i <;> cases hv : v i
      · exact False.elim (huv_ne (hu.trans hv.symm))
      · refine ⟨⟨u, hu⟩, Subtype.ext <| congrArg (fun z ↦ s(u, z)) <| funext fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; simp [hv]
        · simp [hj, hk_eq j hj]
      · refine ⟨⟨v, hv⟩, Subtype.ext <| (congrArg (fun z ↦ s(v, z)) <| funext fun j ↦ ?_).trans
          Sym2.eq_swap⟩
        by_cases hj : j = i
        · subst hj; simp [hu]
        · simp [hj, (hk_eq j hj).symm]
      · exact False.elim (huv_ne (hu.trans hv.symm))
  have hS_eq : S = Set.range φ := Set.ext fun e ↦ ⟨hφ_surj e, fun ⟨x, hx⟩ ↦ hx ▸ hφ_mem x⟩
  change S.ncard = 2 ^ (d - 1)
  rw [hS_eq, Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card, hcard_V₀]

/-- For `d ≥ 2`, the Boolean hypercube `Q_d` is not dual systolic (`main.tex:727-731`). -/
theorem not_isDualSystolic_hypercube_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsDualSystolic (hypercubeGraph d) d (hypercubeColoring d) := by
  rw [isDualSystolic_def]; rintro ⟨_, hsimp⟩
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have hval := congrArg Fin.val h; simp [i₀, i₁] at hval
  have hsimp₀ := (simple_contractExceptColor_iff (hypercubeColoring d) i₀).mp (hsimp i₀)
  let u₁ : Fin d → Bool := fun _ ↦ false
  let v₁ : Fin d → Bool := Function.update u₁ i₀ true
  let u₂ : Fin d → Bool := Function.update u₁ i₁ true
  let v₂ : Fin d → Bool := Function.update v₁ i₁ true
  have h1 : (hypercubeGraph d).Adj u₁ v₁ := adj_hypercubeGraph_update u₁ i₀ (by simp [u₁])
  have hv₂ : v₂ = Function.update u₂ i₀ true := funext fun j ↦ by
    by_cases hj₀ : j = i₀
    · subst hj₀; simp [v₂, v₁, u₂, Function.update_of_ne hi_ne]
    · by_cases hj₁ : j = i₁
      · subst hj₁; simp [v₂, v₁, u₂, Function.update_of_ne hi_ne.symm]
      · simp [v₂, v₁, u₂, hj₀, hj₁]
  have h2 : (hypercubeGraph d).Adj u₂ v₂ :=
    hv₂ ▸ adj_hypercubeGraph_update u₂ i₀ (by simp [u₂, hi_ne])
  have hdel_u : (deleteColor (hypercubeColoring d) i₀).Adj u₁ u₂ :=
    deleteColor_adj.mpr ⟨adj_hypercubeGraph_update u₁ i₁ (by simp [u₁]), fun hcol ↦ by
      rw [hypercubeColoring_get_eq_iff] at hcol
      simp [u₁, u₂, Function.update_of_ne hi_ne] at hcol⟩
  have hdel_v : (deleteColor (hypercubeColoring d) i₀).Adj v₁ v₂ :=
    deleteColor_adj.mpr ⟨adj_hypercubeGraph_update v₁ i₁ (by simp [v₁, u₁, hi_ne.symm]),
      fun hcol ↦ by
        rw [hypercubeColoring_get_eq_iff] at hcol
        simp [v₁, v₂, Function.update_of_ne hi_ne] at hcol⟩
  have hsym := hsimp₀.2 h1 h2
    ((hypercubeColoring_get_eq_iff h1 i₀).mpr (by simp [u₁, v₁]))
    ((hypercubeColoring_get_eq_iff h2 i₀).mpr (by simp [u₂, v₂, v₁, hi_ne]))
    (SimpleGraph.ConnectedComponent.sound hdel_u.reachable)
    (SimpleGraph.ConnectedComponent.sound hdel_v.reachable)
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨hu, _⟩ | ⟨hu, _⟩ <;> [have := congrFun hu i₁; have := congrFun hu i₁] <;>
    simp [u₁, u₂, v₂] at this

end Hypercube

end Papers.arxiv_2304_05456
