module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Lopuhaä-Zwakenberg, Mariëlle
   Stoelinga, "Cost-damage analysis of attack trees", arXiv:2304.05812 (v1),
   https://arxiv.org/abs/2304.05812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05812.Deterministic
public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Optimization.IntegerProgramming.BinaryKnapsack.Basic

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Relation to Knapsack Problems and NP-Completeness

Section 5 and Appendices A–B of Lopuhaä-Zwakenberg and Stoelinga (*Cost-damage analysis of attack
trees*, `arXiv:2304.05812v1`): `CddpSatisfiable` reductions to `dgc`/`cgd`/`cdpf`, unconditional
$\mathrm{NP}$-completeness of `CDDP` and treelike `CDDP`, and
realization of monotone functions vanishing at `0`.

## Source correspondence (`camready_heavy.tex`, `arXiv:2304.05812v1`)

- CDDP box (L494–496) & reductions (L498): `CddpSatisfiable`, `cddpSatisfiable_iff_le_dgc`,
  `cddpSatisfiable_iff_cgd_le`, `cddpSatisfiable_iff_exists_mem_cdpf`
- Theorem 1 (L500–502, Appendix B L1254–1264): `CddpInstance`, `encodeCddp`,
  `cddpLanguage_inNP`, `treelikeCddpLanguage_inNP`, `knapsackDecision_to_treelikeCddp`,
  `partitionToTreelikeCddp`, `treelikeCddpLanguage_isNPComplete`, `cddpLanguage_isNPComplete`
- Theorem 2 (L508–510, Appendix A L1228–1252):
  `increasingCdAT`, `increasingCdATBasEquiv`, `increasingCdAT_totalDamage_eq`,
  `increasing_counterexample_nonzero_bot`, `increasing_counterexample_empty`

## Formalization Notes

- Theorem 1 (`camready_heavy.tex:494-502`, Appendix B `1254-1264`): Turing-machine decision
  languages `cddpLanguage` and `treelikeCddpLanguage` specialize `CddpInstance` weights and
  thresholds from `ℝ≥0` to binary-encoded `ℕ` (`encodeCddp`), matching `BinaryKnapsack` and
  standard finite computational encoding (rational instances reduce to `ℕ` by clearing
  denominators).
- Theorem 2 (`camready_heavy.tex:508–510`, Appendix A L1233–1252): setting
  `A_1 = \mathrm{AND}(\varnothing)` for `x^1 = 0`, `d(O_1) = f(x^1)` evaluates an empty
  conjunction to `1`; under Def. 1, internal gates need `≥ 1` child, so
  `B ≠ \varnothing` and `\hat{d}(0) = 0` (`CdAttackTree.totalDamage_bot`). Thus `X ≠ \varnothing`,
  `f(0) = 0` needed (`increasing_counterexample_nonzero_bot`, `increasing_counterexample_empty`).
- Proof typos: Appendix A (L1247) writes `x^j \preceq x^i` for `x^k \preceq x^i`; Appendix B
  (L1263) writes `g(x) = \sum f_i x_i` for `\sum g_i x_i` (needing `n ≥ 1` for an `R_T` child).
-/
public section
namespace Papers.arxiv_2304_05812
open Finset Function Relation Computability PaperLib
section NondecreasingRealization
/-- Nodes of a 3-level DAG realizing monotone functions `f : (X → Bool) → ℝ≥0` vanishing at `0`. -/
inductive MonotoneRealizeNode (X : Type*) (m : ℕ) : Type _
  /-- Root `AND` gate `R_T`. -/ | top
  /-- Intermediate `AND` gate `A_i` for threshold attack `i`. -/ | andGate (i : Fin m)
  /-- Intermediate `OR` gate `O_j` carrying incremental damage. -/ | orGate (j : Fin m)
  /-- Basic attack step leaf corresponding to `x : X`. -/ | bas (x : X)
  deriving DecidableEq
/-- Canonical equivalence decomposing `MonotoneRealizeNode X m` into its four node layers. -/
@[expose] def monotoneRealizeNodeEquiv (X : Type*) (m : ℕ) :
    MonotoneRealizeNode X m ≃ Unit ⊕ Fin m ⊕ Fin m ⊕ X where
  toFun | .top => .inl () | .orGate j => .inr (.inl j)
        | .andGate i => .inr (.inr (.inl i)) | .bas x => .inr (.inr (.inr x))
  invFun | .inl () => .top | .inr (.inl j) => .orGate j
         | .inr (.inr (.inl i)) => .andGate i | .inr (.inr (.inr x)) => .bas x
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | j | i | x <;> rfl
/-- Finite node-set instance for `MonotoneRealizeNode X m` when `X` is finite. -/
instance instFintypeMonotoneRealizeNode {X : Type*} [Fintype X] (m : ℕ) :
    Fintype (MonotoneRealizeNode X m) := Fintype.ofEquiv _ (monotoneRealizeNodeEquiv X m).symm
private def monotoneRealizeAdj {X : Type*} {m : ℕ} (ord : Fin m → (X → Bool)) :
    MonotoneRealizeNode X m → MonotoneRealizeNode X m → Prop
  | .top, .orGate _ => True | .orGate j, .andGate i => j ≤ i
  | .andGate i, .bas x => ord i x = true | _, _ => False
private lemma monotoneRealize_acyclic {X : Type*} {m : ℕ} (ord : Fin m → (X → Bool)) :
    (Digraph.mk (monotoneRealizeAdj ord)).IsAcyclic := fun _ hv ↦ lt_irrefl _ (by
  let rk : MonotoneRealizeNode X m → ℕ
    | .top => 0 | .orGate _ => 1 | .andGate _ => 2 | .bas _ => 3
  have hrk : ∀ {u w}, monotoneRealizeAdj ord u w → rk u < rk w := fun {u w} h ↦ by
    cases u <;> cases w <;> simp [monotoneRealizeAdj, rk] at h ⊢
  have hlt : ∀ {u w}, TransGen (monotoneRealizeAdj ord) u w → rk u < rk w := fun h ↦ by
    induction h with | single h => exact hrk h | tail _ h ih => exact ih.trans (hrk h)
  exact hlt hv)
/-- Given a finite type `X` and a monotone function `f : (X → Bool) → ℝ≥0`, there exists a linear
ordering `e : Fin (Fintype.card (X → Bool)) ≃ (X → Bool)` that simultaneously respects `≤` on
`X → Bool` and `f (e i) ≤ f (e j)`. -/
theorem exists_monotone_enum {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) :
    ∃ e : Fin (Fintype.card (X → Bool)) ≃ (X → Bool),
      (∀ i j, e i ≤ e j → i ≤ j) ∧ (∀ i j, i ≤ j → f (e i) ≤ f (e j)) := by
  classical
  let S := X → Bool; let cardBool (x : S) : ℕ := #{v : X | x v = true}
  have hcard_lt : ∀ {x y : S}, x < y → cardBool x < cardBool y := fun {x y} hxy ↦
    card_lt_card ⟨fun v hv ↦ by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact Bool.eq_true_of_true_le (hv ▸ hxy.1 v), fun hsub ↦ by
      rcases Pi.lt_def.mp hxy with ⟨_, v₀, hv₀⟩
      have hxy0 : x v₀ = false ∧ y v₀ = true := by
        cases hx : x v₀ <;> cases hy : y v₀ <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd (hx ▸ hy ▸ hv₀) (by decide)
      exact (by simp [hxy0.1] : v₀ ∉ univ.filter fun v ↦ x v = true) (hsub (by simp [hxy0.2]))⟩
  let key (x : S) : NNReal ×ₗ ℕ ×ₗ ℕ := toLex (f x, toLex (cardBool x, (Fintype.equivFin S x).1))
  have hkey_inj : Injective key := fun _ _ h ↦ (Fintype.equivFin S).injective (Fin.ext (congrArg
    (fun q : ℕ ×ₗ ℕ ↦ (ofLex q).2) (congrArg (fun p : NNReal ×ₗ ℕ ×ₗ ℕ ↦ (ofLex p).2) h)))
  let s : Finset (NNReal ×ₗ ℕ ×ₗ ℕ) := univ.image key
  let iso : Fin (Fintype.card S) ≃o s := s.orderIsoOfFin (card_image_of_injective univ hkey_inj)
  let eInv : S → Fin (Fintype.card S) := fun x ↦ iso.symm ⟨key x, mem_image_of_mem key (mem_univ x)⟩
  have heInv : Bijective eInv := (Fintype.bijective_iff_injective_and_card eInv).mpr
    ⟨fun _ _ h ↦ hkey_inj (congrArg Subtype.val (iso.symm.injective h)), by simp⟩
  let e : Fin (Fintype.card S) ≃ S := (Equiv.ofBijective eInv heInv).symm
  have hle_iff : ∀ i j, i ≤ j ↔ key (e i) ≤ key (e j) := fun i j ↦ by
    have hiso : ∀ k, (iso k).1 = key (e k) := fun k ↦ congrArg Subtype.val ((congrArg iso
      ((Equiv.ofBijective eInv heInv).right_inv k)).symm.trans (iso.apply_symm_apply _))
    rw [← iso.le_iff_le, Subtype.mk_le_mk, hiso i, hiso j]
  refine ⟨e, fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun heq ↦ (e.injective heq).le) fun hlt ↦
      (hle_iff i j).mpr (?_ : key (e i) < key (e j)).le, fun i j hij ↦
    le_of_not_gt fun hlt ↦ (Prod.Lex.lt_iff.mpr (.inl hlt)).not_ge ((hle_iff i j).mp hij)⟩
  exact (eq_or_lt_of_le (hf hij)).elim (fun hfeq ↦ Prod.Lex.lt_iff.mpr (.inr ⟨hfeq,
    Prod.Lex.lt_iff.mpr (.inl (hcard_lt hlt))⟩)) fun hflt ↦ Prod.Lex.lt_iff.mpr (.inl hflt)
private noncomputable def increasingEnum {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) : Fin (Fintype.card (X → Bool)) ≃ (X → Bool) :=
  Classical.choose (exists_monotone_enum f hf)
private lemma increasingEnum_mono_ord {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) {i j : Fin (Fintype.card (X → Bool))}
    (hle : increasingEnum f hf i ≤ increasingEnum f hf j) : i ≤ j :=
  (Classical.choose_spec (exists_monotone_enum f hf)).1 _ _ hle
private lemma increasingEnum_mono_f {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) {i j : Fin (Fintype.card (X → Bool))}
    (hle : i ≤ j) : f (increasingEnum f hf i) ≤ f (increasingEnum f hf j) :=
  (Classical.choose_spec (exists_monotone_enum f hf)).2 _ _ hle
private lemma increasingEnum_zero_eq_bot {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) :
    increasingEnum f hf ⟨0, Fintype.card_pos⟩ = fun _ ↦ false := by
  let e := increasingEnum f hf; let i₀ := e.symm (fun _ ↦ false)
  have hle : e i₀ ≤ e ⟨0, Fintype.card_pos⟩ := by
    rw [Equiv.apply_symm_apply]; exact fun _ ↦ Bool.false_le _
  have hi₀ : i₀ = ⟨0, Fintype.card_pos⟩ :=
    Fin.ext (Nat.eq_zero_of_le_zero (increasingEnum_mono_ord f hf hle))
  have happ := e.apply_symm_apply (fun _ ↦ false); change e i₀ = _ at happ; rwa [hi₀] at happ
private lemma increasingEnum_last_eq_top {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) :
    increasingEnum f hf ⟨Fintype.card (X → Bool) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      fun _ ↦ true := by
  let e := increasingEnum f hf; let k := e.symm (fun _ ↦ true)
  let lst : Fin (Fintype.card (X → Bool)) := ⟨_, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hle : e lst ≤ e k := by rw [Equiv.apply_symm_apply]; exact fun _ ↦ Bool.le_true _
  have hlk : lst.1 ≤ k.1 := increasingEnum_mono_ord f hf hle
  have hk_eq : k = lst := Fin.ext (by have := k.isLt; dsimp [lst] at hlk ⊢; omega)
  have happ := e.apply_symm_apply (fun _ ↦ true); change e k = _ at happ; rwa [hk_eq] at happ
private lemma two_le_card_bool_fun (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    2 ≤ Fintype.card (X → Bool) := Fintype.one_lt_card_iff.mpr
  ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h (Classical.arbitrary X))⟩
private noncomputable def increasingOrd' {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) : Fin (Fintype.card (X → Bool) - 1) → (X → Bool) :=
  have := two_le_card_bool_fun X; fun i ↦ increasingEnum f hf ⟨i.1 + 1, by omega⟩
/-- Explicit cd-AT realization of any nondecreasing function `f : (X → Bool) → ℝ≥0` satisfying
`f (fun _ ↦ false) = 0` on a nonempty finite set `X`. -/
noncomputable def increasingCdAT (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) :
    CdAttackTree (MonotoneRealizeNode X (Fintype.card (X → Bool) - 1)) :=
  let m := Fintype.card (X → Bool); have hm2 : 2 ≤ m := two_le_card_bool_fun X
  let e := increasingEnum f hf; let ord' := increasingOrd' f hf
  { tree :=
      { graph := ⟨monotoneRealizeAdj ord'⟩, root := .top
        nodeType | .top => .and | .orGate _ => .or | .andGate _ => .and | .bas _ => .bas
        acyclic := monotoneRealize_acyclic ord'
        reachable_from_root := fun v ↦ by
          cases v with
          | top => exact .refl | orGate _ => exact .single trivial
          | andGate i =>
            exact (ReflTransGen.single (b := MonotoneRealizeNode.orGate i) trivial).tail
              (Fin.le_refl i)
          | bas x =>
            let iLast : Fin (m - 1) := ⟨m - 2, by omega⟩
            have hlast : ord' iLast = fun _ ↦ true := by
              dsimp only [ord', increasingOrd', iLast]; rw [show (⟨m - 2 + 1, by omega⟩ : Fin m) =
                ⟨m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Fin.ext (by dsimp; omega)]
              exact increasingEnum_last_eq_top f hf
            exact ((ReflTransGen.single (b := MonotoneRealizeNode.orGate iLast) trivial).tail
              (Fin.le_refl _)).tail
              (show (Digraph.mk (monotoneRealizeAdj ord')).Adj (.andGate iLast) (.bas x) by
                change ord' iLast x = true; rw [hlast])
        bas_iff_isSink := fun v ↦ by
          cases v with
          | top => exact ⟨fun h ↦ (nomatch h), fun hs ↦
              False.elim (Digraph.IsSink.not_adj hs (.orGate ⟨0, by omega⟩) trivial)⟩
          | orGate j => exact ⟨fun h ↦ (nomatch h), fun hs ↦
              False.elim (Digraph.IsSink.not_adj hs (.andGate j) (Fin.le_refl j))⟩
          | andGate i =>
            refine ⟨fun h ↦ (nomatch h), fun hs ↦ ?_⟩
            have hne : ord' i ≠ fun _ ↦ false := by
              dsimp only [ord', increasingOrd']; rw [← increasingEnum_zero_eq_bot f hf]
              exact fun h ↦ Fin.ne_of_val_ne (by dsimp; omega) (e.injective h)
            obtain ⟨x, hx⟩ : ∃ x : X, ord' i x = true := Classical.byContradiction fun hall ↦
              hne (funext fun x ↦ Bool.eq_false_iff.mpr fun h ↦ hall ⟨x, h⟩)
            exact False.elim (Digraph.IsSink.not_adj hs (.bas x) hx)
          | bas _ => exact ⟨fun _ w hw ↦ by cases w <;> simp [monotoneRealizeAdj] at hw,
              fun _ ↦ rfl⟩ }, cost := fun _ ↦ 0
    damage | .orGate j => f (e ⟨j.1 + 1, by omega⟩) - f (e ⟨j.1, by omega⟩) | _ => 0 }
/-- Canonical bijection between the basic attack steps of `increasingCdAT` and `X`. -/
noncomputable def increasingCdATBasEquiv (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) : (increasingCdAT X f hf).tree.Bas ≃ X where
  toFun | ⟨.bas x, _⟩ => x | ⟨.top, h⟩ | ⟨.orGate _, h⟩ | ⟨.andGate _, h⟩ => nomatch h
  invFun x := ⟨.bas x, rfl⟩
  left_inv | ⟨.bas _, _⟩ => rfl | ⟨.top, h⟩ | ⟨.orGate _, h⟩ | ⟨.andGate _, h⟩ => nomatch h
  right_inv _ := rfl
private lemma increasingCdAT_orGate_iff {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) (x : X → Bool)
    (hkpos : 0 < ((increasingEnum f hf).symm x).1) (j : Fin (Fintype.card (X → Bool) - 1)) :
    (increasingCdAT X f hf).tree.structureFun
      (fun b ↦ x (increasingCdATBasEquiv X f hf b)) (.orGate j) = true ↔
      j.1 ≤ ((increasingEnum f hf).symm x).1 - 1 := by
  let m := Fintype.card (X → Bool); have hm2 : 2 ≤ m := two_le_card_bool_fun X
  let e := increasingEnum f hf; let C := increasingCdAT X f hf
  let x' : C.tree.Attack := fun b ↦ x (increasingCdATBasEquiv X f hf b)
  let k : Fin m := e.symm x; have hkx : e k = x := e.apply_symm_apply x
  have hkpos' : 0 < k.1 := hkpos; have hklt : k.1 < m := k.isLt
  let i₀ : Fin (m - 1) := ⟨k.1 - 1, by omega⟩
  have hi₀_succ : (⟨i₀.1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [i₀]; omega)
  have hbas : ∀ v : X, C.tree.structureFun x' (.bas v) = x v := fun v ↦
    AttackTree.structureFun_bas x' (v := .bas v) rfl
  have hand : ∀ i : Fin (m - 1),
      C.tree.structureFun x' (.andGate i) = true ↔ e ⟨i.1 + 1, by omega⟩ ≤ x := fun i ↦ by
    rw [AttackTree.structureFun_and_eq_true x' (v := .andGate i) rfl]
    refine ⟨fun h w hwx ↦ ?_, fun hle w hw ↦ ?_⟩
    · by_contra hcon; have ht := h (.bas w) hwx
      rw [hbas w, Bool.eq_false_iff.mpr hcon] at ht; exact Bool.false_ne_true ht
    · have hadj : monotoneRealizeAdj (increasingOrd' f hf) (.andGate i) w := hw
      cases w with
      | top | orGate _ | andGate _ => simp [monotoneRealizeAdj] at hadj
      | bas v => rw [hbas v]; exact Bool.eq_true_of_true_le ((hadj : e _ v = true) ▸ hle v)
  rw [AttackTree.structureFun_or_eq_true x' (v := .orGate j) rfl]
  refine ⟨fun ⟨w, hw, hwt⟩ ↦ ?_, fun hji₀ ↦
    ⟨.andGate i₀, Fin.mk_le_mk.mpr hji₀, (hand i₀).mpr (by rw [hi₀_succ, hkx])⟩⟩
  have hadj : monotoneRealizeAdj (increasingOrd' f hf) (.orGate j) w := hw
  cases w with | top | orGate _ | bas _ => simp [monotoneRealizeAdj] at hadj | andGate i =>
    have hji : j.1 ≤ i.1 := hadj
    have hik : (⟨i.1 + 1, by omega⟩ : Fin m) ≤ k :=
      increasingEnum_mono_ord f hf (by rw [hkx]; exact (hand i).mp hwt)
    have hik' : i.1 + 1 ≤ k.1 := Fin.le_def.mp hik; change j.1 ≤ k.1 - 1; omega
/-- For any nonempty finite set `X` and any nondecreasing function `f : (X → Bool) → ℝ≥0` with
`f (fun _ ↦ false) = 0`, the total damage function of `increasingCdAT X f hf` equals `f` under
`increasingCdATBasEquiv`. -/
theorem increasingCdAT_totalDamage_eq (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (f : (X → Bool) → NNReal) (hf : Monotone f) (hf0 : f (fun _ ↦ false) = 0) (x : X → Bool) :
    (increasingCdAT X f hf).totalDamage (fun b ↦ x (increasingCdATBasEquiv X f hf b)) = f x := by
  let m := Fintype.card (X → Bool); have hm2 : 2 ≤ m := two_le_card_bool_fun X
  let e := increasingEnum f hf; let C := increasingCdAT X f hf
  let x' : C.tree.Attack := fun b ↦ x (increasingCdATBasEquiv X f hf b)
  let k : Fin m := e.symm x; have hkx : e k = x := e.apply_symm_apply x
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hxbot : x = fun _ ↦ false := by
      rw [← hkx, show k = ⟨0, Fintype.card_pos⟩ from Fin.ext hk0, increasingEnum_zero_eq_bot f hf]
    have hx'bot : x' = fun _ ↦ false := funext fun b ↦ by simp [x', hxbot]
    change C.totalDamage x' = f x; rw [hx'bot, C.totalDamage_bot, hxbot, hf0]
  · have hklt := k.isLt; let i₀ : Fin (m - 1) := ⟨k.1 - 1, by omega⟩
    have hi₀_succ : (⟨i₀.1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [i₀]; omega)
    rw [CdAttackTree.totalDamage_def]
    let gSum (v : MonotoneRealizeNode X (m - 1)) : NNReal :=
      if C.tree.structureFun x' v then C.damage v else 0; change (∑ v, gSum v) = f x
    rw [Fintype.sum_equiv (monotoneRealizeNodeEquiv X (m - 1)) gSum
      (Sum.elim (fun _ ↦ gSum .top) (Sum.elim (fun j ↦ gSum (.orGate j))
        (Sum.elim (fun i ↦ gSum (.andGate i)) (fun v ↦ gSum (.bas v)))))
      (fun v ↦ by cases v <;> rfl)]
    have hzero : ∀ v, C.damage v = 0 → gSum v = 0 := fun v hv ↦ by simp [gSum, hv]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
    rw [hzero .top rfl, sum_eq_zero fun i _ ↦ hzero (.andGate i) rfl,
      sum_eq_zero fun v _ ↦ hzero (.bas v) rfl, zero_add, add_zero, add_zero]
    let g (t : ℕ) : NNReal := if ht : t < m then f (e ⟨t, ht⟩) else 0
    have horSum : (∑ j : Fin (m - 1), gSum (.orGate j)) =
        ∑ j ∈ range (i₀.1 + 1), (g (j + 1) - g j) := by
      have hcongr : (∑ j : Fin (m - 1), gSum (.orGate j)) =
          ∑ j : Fin (m - 1), if j.1 ≤ i₀.1 then g (j.1 + 1) - g j.1 else 0 :=
        sum_congr rfl fun j _ ↦ by
          have hdmg : C.damage (.orGate j) = g (j.1 + 1) - g j.1 := by
            simp [C, increasingCdAT, e, g, show j.1 + 1 < m by omega, show j.1 < m by omega]
          have hj' : C.tree.structureFun x' (.orGate j) = true ↔ j.1 ≤ i₀.1 :=
            increasingCdAT_orGate_iff f hf x hkpos j
          dsimp only [gSum]; rw [hdmg]; simp only [hj']
      rw [hcongr, Fin.sum_univ_eq_sum_range (fun t ↦ if t ≤ i₀.1 then g (t + 1) - g t else 0) _,
        ← sum_filter]
      exact sum_congr (by ext j; simp only [mem_filter, mem_range]; omega) fun _ _ ↦ rfl
    have hg_mono : ∀ {a b}, a ≤ b → b < m → g a ≤ g b := fun {a b} hab hb ↦ by
      simp only [g, lt_of_le_of_lt hab hb, hb, ↓reduceDIte]
      exact increasingEnum_mono_f f hf (Fin.mk_le_mk.mpr hab)
    have htele : ∀ t, t + 1 < m → ∑ j ∈ range (t + 1), (g (j + 1) - g j) = g (t + 1) - g 0 :=
      fun t ht ↦ by induction t with | zero => simp | succ t ih =>
        rw [sum_range_succ, ih (by omega)]
        have h1 := hg_mono (Nat.zero_le (t + 1)) (by omega)
        have h2 := hg_mono (Nat.le_succ (t + 1)) ht
        exact NNReal.coe_inj.mp (by rw [NNReal.coe_add, NNReal.coe_sub h1, NNReal.coe_sub h2,
          NNReal.coe_sub (h1.trans h2)]; ring)
    have hg0 : g 0 = 0 := by
      dsimp only [g, e]; rw [dite_eq_left Fintype.card_pos, increasingEnum_zero_eq_bot f hf, hf0]
    rw [horSum, htele i₀.1 (by omega), hg0, tsub_zero]
    simp only [g, show i₀.1 + 1 < m by omega, ↓reduceDIte, hi₀_succ, hkx]
/-- Counterexample showing `f (fun _ ↦ false) = 0` is necessary for cd-AT damage realization:
`f ≡ 1` on `Fin 1 → Bool` is nondecreasing, yet `d̂(0) = 0 ≠ 1`. -/
theorem increasing_counterexample_nonzero_bot :
    let f : (Fin 1 → Bool) → NNReal := fun _ ↦ 1
    Monotone f ∧ ∀ (V : Type) [Fintype V] (C : CdAttackTree V) (e : C.tree.Bas ≃ Fin 1),
      ¬ ∀ x : Fin 1 → Bool, C.totalDamage (fun b ↦ x (e b)) = f x := by
  refine ⟨fun _ _ _ ↦ le_rfl, fun V _ C e h ↦ ?_⟩; have hbot := h (fun _ ↦ false)
  rw [show (fun b : C.tree.Bas ↦ (fun _ : Fin 1 ↦ false) (e b)) = fun _ ↦ false from rfl,
    C.totalDamage_bot] at hbot; exact one_ne_zero hbot.symm
/-- Counterexample showing `Nonempty X` is necessary for cd-AT damage realization:
every finite attack tree has `Nonempty T.Bas`, so no cd-AT can have `Bas ≃ Empty`. -/
theorem increasing_counterexample_empty :
    let f : (Empty → Bool) → NNReal := fun _ ↦ 0
    Monotone f ∧ ∀ (V : Type) [Fintype V] (C : CdAttackTree V), IsEmpty (C.tree.Bas ≃ Empty) :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ C ↦
    ⟨fun e ↦ by obtain ⟨b⟩ := C.tree.nonempty_bas; exact IsEmpty.false (e b)⟩⟩
end NondecreasingRealization
section CddpDecision
/-- General Cost-Damage Decision Problem (`CDDP`): decide whether there exists an attack
`x : C.tree.Attack` with `C.totalCost x ≤ U` and `L ≤ C.totalDamage x`. -/
@[expose] def CddpSatisfiable {V : Type*} [Fintype V] (C : CdAttackTree V) (U L : NNReal) : Prop :=
  ∃ x : C.tree.Attack, C.totalCost x ≤ U ∧ L ≤ C.totalDamage x
/-- Definitional unfolding of `CddpSatisfiable`. -/
lemma cddpSatisfiable_def {V : Type*} [Fintype V] (C : CdAttackTree V) (U L : NNReal) :
    CddpSatisfiable C U L = (∃ x : C.tree.Attack, C.totalCost x ≤ U ∧ L ≤ C.totalDamage x) := rfl
/-- Characterization of `CddpSatisfiable`. -/
@[simp, grind =] theorem cddpSatisfiable_iff {V : Type*} [Fintype V] {C : CdAttackTree V}
    {U L : NNReal} :
    CddpSatisfiable C U L ↔ ∃ x : C.tree.Attack, C.totalCost x ≤ U ∧ L ≤ C.totalDamage x := Iff.rfl
/-- Reduction of `CDDP` to `DgC`: `CDDP(C, U, L)` holds iff `L ≤ C.dgc U`. -/
theorem cddpSatisfiable_iff_le_dgc {V : Type*} [Fintype V] (C : CdAttackTree V) (U L : NNReal) :
    CddpSatisfiable C U L ↔ L ≤ C.dgc U := by
  refine ⟨fun ⟨x, hxU, hxL⟩ ↦ ?_,
    fun hL ↦ let ⟨x, hxU, hxd⟩ := C.exists_attack_dgc U; ⟨x, hxU, hxd ▸ hL⟩⟩
  rw [CdAttackTree.dgc_def]
  exact hxL.trans (le_csSup ((Set.finite_range C.totalDamage).bddAbove.mono
    (by rintro _ ⟨y, _, hy⟩; exact ⟨y, hy⟩)) ⟨x, hxU, rfl⟩)
/-- Reduction of `CDDP` to `CgD`: `CDDP(C, U, L)` iff `C.cgd L ≤ U`. -/
theorem cddpSatisfiable_iff_cgd_le {V : Type*} [Fintype V] (C : CdAttackTree V) (U L : NNReal) :
    CddpSatisfiable C U L ↔ C.cgd L ≤ (U : WithTop NNReal) := by
  classical
  refine ⟨fun ⟨x, hxU, hxL⟩ ↦ ?_, fun hU ↦ ?_⟩
  · rw [CdAttackTree.cgd_def]; exact le_trans (sInf_le ⟨x, hxL, rfl⟩) (WithTop.coe_le_coe.mpr hxU)
  · let S : Finset C.tree.Attack := univ.filter fun x ↦ L ≤ C.totalDamage x
    rcases S.eq_empty_or_nonempty with hEmp | hNe
    · rw [CdAttackTree.cgd_def, show ((fun x : C.tree.Attack ↦ (C.totalCost x : WithTop NNReal))
          '' {x : C.tree.Attack | L ≤ C.totalDamage x}) = ∅ from by
        rw [Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]; intro x hx
        exact notMem_empty x (hEmp ▸ mem_filter.mpr ⟨mem_univ _, hx⟩), sInf_empty] at hU
      exact absurd hU (not_le_of_gt (WithTop.coe_lt_top U))
    · obtain ⟨x₀, hx₀, hmin⟩ := S.exists_min_image C.totalCost hNe
      have hle : (C.totalCost x₀ : WithTop NNReal) ≤ C.cgd L := by
        rw [CdAttackTree.cgd_def]; exact le_sInf fun _ ⟨x, hxL, hxc⟩ ↦
          hxc ▸ WithTop.coe_le_coe.mpr (hmin x (mem_filter.mpr ⟨mem_univ _, hxL⟩))
      exact ⟨x₀, WithTop.coe_le_coe.mp (hle.trans hU), (mem_filter.mp hx₀).2⟩
/-- Reduction of `CDDP` to `CDPF`: `CDDP(C, U, L)` iff `∃ p ∈ C.cdpf` feasible. -/
theorem cddpSatisfiable_iff_exists_mem_cdpf {V : Type*} [Fintype V] (C : CdAttackTree V)
    (U L : NNReal) : CddpSatisfiable C U L ↔ ∃ p ∈ C.cdpf, p.cost ≤ U ∧ L ≤ p.damage := by
  refine ⟨fun ⟨x, hxU, hxL⟩ ↦ ?_, fun ⟨p, hp, hpU, hpL⟩ ↦ ?_⟩
  · obtain ⟨p, hp, hple⟩ := exists_mem_paretoMin_le (Set.finite_range C.evalAttr) ⟨x, rfl⟩
    have hle := (AttrPair.le_iff p (C.evalAttr x)).mp hple
    rw [C.evalAttr_cost, C.evalAttr_damage] at hle
    exact ⟨p, C.cdpf_def ▸ hp, hle.1.trans hxU, hxL.trans hle.2⟩
  · rw [C.cdpf_def] at hp
    rcases paretoMin_subset _ hp with ⟨x, hx⟩
    exact ⟨x, le_of_eq_of_le ((C.evalAttr_cost x).symm.trans (congrArg AttrPair.cost hx)) hpU,
      le_of_le_of_eq hpL ((C.evalAttr_damage x).symm.trans (congrArg AttrPair.damage hx)).symm⟩
/-- Finite, binary-encodable instance of the Cost-Damage Decision Problem (`CDDP`). -/
@[ext] structure CddpInstance : Type where
  /-- Number of nodes `|N| ≥ 1`. -/ numNodes : ℕ
  /-- Every attack tree has at least its root node. -/ numNodes_pos : 0 < numNodes
  /-- Distinguished root node `R_T`. -/ root : Fin numNodes
  /-- Node types `γ : N → {bas, or, and}`. -/ nodeType : Fin numNodes → NodeType
  /-- Directed adjacency indicator `adj u v = true ↔ (u, v) ∈ E`. -/
  adj : Fin numNodes → Fin numNodes → Bool
  /-- Natural-number cost `c(v)` (`0` on internal gates). -/ cost : Fin numNodes → ℕ
  /-- Natural-number damage `d(v)` of each node. -/ damage : Fin numNodes → ℕ
  /-- Cost upper bound `U`. -/ boundU : ℕ
  /-- Damage lower bound `L`. -/ boundL : ℕ
  /-- Directed acyclicity of `adj`. -/
  acyclic : (Digraph.mk (fun u v ↦ adj u v = true)).IsAcyclic
  /-- Every node is reachable from `root`. -/
  reachable_from_root : ∀ v : Fin numNodes, ReflTransGen (fun u w ↦ adj u w = true) root v
  /-- A node has type `bas` iff it is a sink (leaf). -/
  bas_iff_isSink : ∀ v : Fin numNodes,
    nodeType v = .bas ↔ (Digraph.mk (fun u w ↦ adj u w = true)).IsSink v
  /-- Internal nodes carry zero cost. -/
  cost_non_bas : ∀ v : Fin numNodes, nodeType v ≠ .bas → cost v = 0
namespace CddpInstance
/-- Underlying `CdAttackTree (Fin I.numNodes)` represented by a `CddpInstance`. -/
@[expose] def toCdAttackTree (I : CddpInstance) : CdAttackTree (Fin I.numNodes) where
  tree := { graph := ⟨fun u v ↦ I.adj u v = true⟩, root := I.root, nodeType := I.nodeType,
            acyclic := I.acyclic, reachable_from_root := I.reachable_from_root,
            bas_iff_isSink := I.bas_iff_isSink }
  cost b := (I.cost b.1 : NNReal); damage v := (I.damage v : NNReal)
/-- Predicate asserting that `I`'s underlying attack tree is treelike. -/
def IsTreelike (I : CddpInstance) : Prop := I.toCdAttackTree.tree.IsTreelike
/-- Definitional unfolding of `CddpInstance.IsTreelike`. -/
lemma isTreelike_def (I : CddpInstance) : I.IsTreelike = I.toCdAttackTree.tree.IsTreelike := by rfl
/-- Characterization of `CddpInstance.IsTreelike`. -/
@[simp, grind =] theorem isTreelike_iff {I : CddpInstance} :
    I.IsTreelike ↔ I.toCdAttackTree.tree.IsTreelike := by rfl
/-- Decidable characterization of `CddpInstance.IsTreelike` via in-degree at most `1`. -/
theorem isTreelike_iff_inDegree_le_one (I : CddpInstance) : I.IsTreelike ↔
    ∀ v : Fin I.numNodes, ((List.finRange I.numNodes).filter fun u ↦ I.adj u v).length ≤ 1 := by
  rw [isTreelike_iff, AttackTree.isTreelike_iff, Digraph.isOutForest_iff]
  refine ⟨fun ⟨_, huniq⟩ v ↦ ?_, fun h ↦ ⟨I.acyclic, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩⟩
  · set L := (List.finRange I.numNodes).filter fun u ↦ I.adj u v
    have hnodup : L.Nodup := (List.nodup_finRange I.numNodes).filter _
    by_contra hgt; have h2 : 2 ≤ L.length := by omega
    obtain ⟨u₁, hu1, u₂, hu2, hne⟩ : ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
      cases hL : L with | nil => simp [hL] at h2 | cons a t => cases t with
        | nil => simp [hL] at h2
        | cons b _ => refine ⟨a, by simp, b, by simp, fun hab ↦ ?_⟩; subst hab; simp [hL] at hnodup
    exact hne (huniq u₁ u₂ v (List.mem_filter.mp hu1).2 (List.mem_filter.mp hu2).2)
  · by_contra hne; have h₁' : I.adj u₁ v = true := h₁; have h₂' : I.adj u₂ v = true := h₂
    let S := univ.filter fun u : Fin I.numNodes ↦ I.adj u v = true
    have hcard : S.card = ((List.finRange I.numNodes).filter fun u ↦ I.adj u v).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange I.numNodes).filter _)]
      congr 1; ext u; simp [S]
    have h1lt : 1 < S.card := one_lt_card.mpr ⟨u₁, by simp [S, h₁'], u₂, by simp [S, h₂'], hne⟩
    have hv := h v; omega
end CddpInstance
/-- Unary token list encoding the graph structure `(numNodes, root, nodeType, adj)` of `I`. -/
def CddpInstance.graphTokens (I : CddpInstance) : List ℕ := I.numNodes :: I.root.1 ::
  ((List.finRange I.numNodes).map (fun v ↦ (nodeTypeEquivFinThree (I.nodeType v)).1) ++
    (List.finRange I.numNodes).flatMap (fun u ↦
      (List.finRange I.numNodes).map (fun v ↦ if I.adj u v then 1 else 0)))
/-- Natural-number weight list `[boundU, boundL, cost 0, ..., damage (n - 1)]` of `I`. -/
def CddpInstance.weightList (I : CddpInstance) : List ℕ := I.boundU :: I.boundL ::
  ((List.finRange I.numNodes).map I.cost ++ (List.finRange I.numNodes).map I.damage)
/-- Canonical encoding of a `CddpInstance` over `Bool ⊕ Bool`: unary tokens for the graph paired
with `encodeBinaryNatList` for `(boundU, boundL, cost, damage)`. -/
def encodeCddp (I : CddpInstance) : List (Bool ⊕ Bool) :=
  encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
    ((I.graphTokens).flatMap encodeUnaryNat, encodeBinaryNatList I.weightList)
/-- Definitional unfolding of `encodeCddp`. -/
lemma encodeCddp_def (I : CddpInstance) :
    encodeCddp I = encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
      ((I.graphTokens).flatMap encodeUnaryNat, encodeBinaryNatList I.weightList) := by rfl
private lemma list_eq_of_finRange_map_eq {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : (List.finRange n).map f = (List.finRange n).map g) : f = g :=
  funext fun i ↦ by simpa using congrArg (fun l : List α ↦ l[i.1]?) h
private lemma list_flatMap_finRange_eq {α : Type*} {n : ℕ} {f g : Fin n → List α}
    (hlen : ∀ u, (f u).length = n ∧ (g u).length = n)
    (h : (List.finRange n).flatMap f = (List.finRange n).flatMap g) : f = g := by
  have haux : ∀ (l : List (Fin n)), (∀ u ∈ l, (f u).length = (g u).length) →
      l.flatMap f = l.flatMap g → ∀ u ∈ l, f u = g u := fun l ↦ by
    induction l with | nil => exact fun _ _ _ hu ↦ nomatch hu | cons a l ih =>
      intro hl heq; simp only [List.flatMap_cons] at heq
      have hs := List.append_inj heq (hl a List.mem_cons_self)
      intro u hu; rcases List.mem_cons.mp hu with rfl | hul
      · exact hs.1
      · exact ih (fun w hw ↦ hl w (List.mem_cons_of_mem a hw)) hs.2 u hul
  exact funext fun u ↦ haux (List.finRange n)
    (fun w _ ↦ (hlen w).1.trans (hlen w).2.symm) h u (List.mem_finRange u)
/-- `encodeCddp` is injective on `CddpInstance`. -/
theorem encodeCddp_injective : Function.Injective encodeCddp := fun I₁ I₂ h ↦ by
  have hg : (I₁.graphTokens).flatMap encodeUnaryNat = (I₂.graphTokens).flatMap encodeUnaryNat := by
    simpa [encodeCddp, encodeProdList_apply, List.filterMap_append, List.filterMap_map] using
      congrArg (List.filterMap fun | .inl x => some x | .inr _ => none) h
  have hw_eq : I₁.weightList = I₂.weightList := encodeBinaryNatList_injective (by
    simpa [encodeCddp, encodeProdList_apply, List.filterMap_append, List.filterMap_map] using
      congrArg (List.filterMap fun | .inl _ => none | .inr y => some y) h)
  have htok : ∀ r, (I₁.graphTokens).getD r 0 = (I₂.graphTokens).getD r 0 := fun r ↦ by
    rw [← nthUnaryToken_flatMap_encodeUnaryNat, ← nthUnaryToken_flatMap_encodeUnaryNat, hg]
  have hn : I₁.numNodes = I₂.numNodes := htok 0
  have hg_list : I₁.graphTokens = I₂.graphTokens := List.ext_getElem
    (by simp [CddpInstance.graphTokens, show I₁.numNodes = I₂.numNodes from hn]) fun i hi₁ hi₂ ↦ by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂] using htok i
  rcases I₁ with ⟨n₁, hp₁, r₁, nt₁, adj₁, c₁, d₁, u₁, l₁, ac₁, rch₁, bs₁, cn₁⟩
  rcases I₂ with ⟨n₂, hp₂, r₂, nt₂, adj₂, c₂, d₂, u₂, l₂, ac₂, rch₂, bs₂, cn₂⟩
  dsimp only at hn; subst hn; rcases Fin.ext (htok 1) with rfl
  dsimp only [CddpInstance.graphTokens] at hg_list
  have hsg := List.append_inj (List.cons.inj (List.cons.inj hg_list).2).2 (by simp)
  have hnt : nt₁ = nt₂ := funext fun v ↦
    nodeTypeEquivFinThree.injective (Fin.ext (congrFun (list_eq_of_finRange_map_eq hsg.1) v))
  subst hnt; have hadj_rows := list_flatMap_finRange_eq (fun _ ↦ ⟨by simp, by simp⟩) hsg.2
  have hadj : adj₁ = adj₂ := funext fun u ↦ funext fun v ↦ by
    have hv := congrFun (list_eq_of_finRange_map_eq (congrFun hadj_rows u)) v
    cases h1 : adj₁ u v <;> cases h2 : adj₂ u v <;> simp_all
  subst hadj; dsimp only [CddpInstance.weightList] at hw_eq
  have hsw := List.append_inj (List.cons.inj (List.cons.inj hw_eq).2).2 (by simp)
  rcases (List.cons.inj hw_eq).1 with rfl; rcases (List.cons.inj (List.cons.inj hw_eq).2).1 with rfl
  rcases list_eq_of_finRange_map_eq hsw.1 with rfl; rcases list_eq_of_finRange_map_eq hsw.2 with rfl
  rfl
/-- Decision language of satisfiable Cost-Damage Decision Problem (`CDDP`) instances. -/
def cddpLanguage : Set CddpInstance :=
  {I : CddpInstance | CddpSatisfiable I.toCdAttackTree I.boundU I.boundL}
/-- Definitional unfolding of `cddpLanguage`. -/
lemma cddpLanguage_def :
    cddpLanguage = {I : CddpInstance | CddpSatisfiable I.toCdAttackTree I.boundU I.boundL} := by rfl
/-- Membership characterization for `cddpLanguage`. -/
@[simp, grind =] theorem mem_cddpLanguage_iff {I : CddpInstance} :
    I ∈ cddpLanguage ↔ CddpSatisfiable I.toCdAttackTree I.boundU I.boundL := by rfl
/-- Decision language of treelike satisfiable Cost-Damage Decision Problem (`CDDP`) instances. -/
def treelikeCddpLanguage : Set CddpInstance :=
  {I : CddpInstance | I.IsTreelike ∧ CddpSatisfiable I.toCdAttackTree I.boundU I.boundL}
/-- Definitional unfolding of `treelikeCddpLanguage`. -/
lemma treelikeCddpLanguage_def : treelikeCddpLanguage =
    {I : CddpInstance | I.IsTreelike ∧ CddpSatisfiable I.toCdAttackTree I.boundU I.boundL} := by rfl
/-- Membership characterization for `treelikeCddpLanguage`. -/
@[simp, grind =] theorem mem_treelikeCddpLanguage_iff {I : CddpInstance} :
    I ∈ treelikeCddpLanguage ↔
      I.IsTreelike ∧ CddpSatisfiable I.toCdAttackTree I.boundU I.boundL := by rfl
/-- Natural-number sum characterization of `I ∈ cddpLanguage`. -/
theorem mem_cddpLanguage_iff_nat (I : CddpInstance) :
    I ∈ cddpLanguage ↔ ∃ x : I.toCdAttackTree.tree.Attack,
      (∑ b : I.toCdAttackTree.tree.Bas, if x b then I.cost b.1 else 0) ≤ I.boundU ∧
      I.boundL ≤ ∑ v : Fin I.numNodes,
        if I.toCdAttackTree.tree.structureFun x v then I.damage v else 0 := by
  rw [mem_cddpLanguage_iff, cddpSatisfiable_iff]; refine exists_congr fun x ↦ ?_
  rw [show I.toCdAttackTree.totalCost x = ((∑ b : I.toCdAttackTree.tree.Bas,
        if x b then I.cost b.1 else 0 : ℕ) : NNReal) by
      rw [CdAttackTree.totalCost_def, Nat.cast_sum]
      exact sum_congr rfl fun b _ ↦ by cases x b <;> simp [CddpInstance.toCdAttackTree],
    show I.toCdAttackTree.totalDamage x = ((∑ v : Fin I.numNodes,
        if I.toCdAttackTree.tree.structureFun x v then I.damage v else 0 : ℕ) : NNReal) by
      rw [CdAttackTree.totalDamage_def, Nat.cast_sum]; exact sum_congr rfl fun v _ ↦ by
        cases I.toCdAttackTree.tree.structureFun x v <;> simp [CddpInstance.toCdAttackTree],
    Nat.cast_le, Nat.cast_le]
/-- Explicit treelike `CddpInstance` realizing the binary knapsack decision problem on `n ≥ 1`
items with weights `g`, values `f`, capacity `U`, and value target `L`. -/
def knapsackToTreelikeCddp (n : ℕ) (hn : 0 < n) (g f : Fin n → ℕ) (U L : ℕ) : CddpInstance where
  numNodes := n + 1; numNodes_pos := Nat.succ_pos n; root := ⟨0, Nat.succ_pos n⟩
  nodeType v := if v.1 = 0 then .and else .bas; adj u v := decide (u.1 = 0 ∧ 0 < v.1)
  cost v := if h : 0 < v.1 then g ⟨v.1 - 1, by omega⟩ else 0
  damage v := if h : 0 < v.1 then f ⟨v.1 - 1, by omega⟩ else 0
  boundU := U; boundL := L; acyclic _ hv := lt_irrefl _ (by
    have hlt : ∀ {u w : Fin (n + 1)},
        TransGen (fun a b : Fin (n + 1) ↦ decide (a.1 = 0 ∧ 0 < b.1) = true) u w → u.1 < w.1 :=
      fun h ↦ by induction h with | single hab | tail _ hab _ => simp at hab; omega
    exact hlt hv)
  reachable_from_root v := by
    by_cases hv0 : v.1 = 0 <;> [exact (Fin.ext hv0 : v = ⟨0, Nat.succ_pos n⟩) ▸ .refl;
      exact .single (decide_eq_true ⟨rfl, Nat.pos_of_ne_zero hv0⟩)]
  bas_iff_isSink v := by
    by_cases hv0 : v.1 = 0
    · exact ⟨fun h ↦ by simp [hv0] at h, fun hs ↦
        False.elim (Digraph.IsSink.not_adj hs ⟨1, by omega⟩ (decide_eq_true ⟨hv0, Nat.one_pos⟩))⟩
    · exact ⟨fun _ _ hw ↦ hv0 (of_decide_eq_true hw).1, fun _ ↦ by simp [hv0]⟩
  cost_non_bas v hv := by by_cases hv0 : v.1 = 0 <;> [simp [hv0]; exact absurd (by simp [hv0]) hv]
/-- `knapsackToTreelikeCddp` always produces a treelike attack tree. -/
theorem knapsackToTreelikeCddp_isTreelike (n : ℕ) (hn : 0 < n) (g f : Fin n → ℕ) (U L : ℕ) :
    (knapsackToTreelikeCddp n hn g f U L).IsTreelike := by
  rw [CddpInstance.isTreelike_iff, AttackTree.isTreelike_iff]
  refine ⟨(knapsackToTreelikeCddp n hn g f U L).acyclic, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  change decide (u₁.1 = 0 ∧ 0 < v.1) = true at h₁; change decide (u₂.1 = 0 ∧ 0 < v.1) = true at h₂
  simp only [decide_eq_true_eq] at h₁ h₂; exact Fin.ext (h₁.1.trans h₂.1.symm)
private lemma knapsackValue_nat {m : ℕ} (w : Fin m → ℕ) (x : Fin m → Bool) :
    Optimization.knapsackValue (fun i ↦ (w i : ℝ)) x =
      ((∑ i : Fin m, if x i then w i else 0 : ℕ) : ℝ) := by
  rw [Optimization.knapsackValue_def, Nat.cast_sum]
  exact sum_congr rfl fun i _ ↦ by cases x i <;> simp
/-- Explicit reduction from the binary knapsack decision problem (`IsBinaryKnapsackFeasible`,
`knapsackValue`) to `treelikeCddpLanguage`. -/
theorem knapsackDecision_to_treelikeCddp (n : ℕ) (hn : 0 < n) (g f : Fin n → ℕ) (U L : ℕ) :
    knapsackToTreelikeCddp n hn g f U L ∈ treelikeCddpLanguage ↔
      ∃ x : Fin n → Bool, Optimization.IsBinaryKnapsackFeasible g U x ∧
        (L : ℝ) ≤ Optimization.knapsackValue (fun i ↦ (f i : ℝ)) x := by
  set I := knapsackToTreelikeCddp n hn g f U L
  rw [mem_treelikeCddpLanguage_iff, and_iff_right (knapsackToTreelikeCddp_isTreelike n hn g f U L),
    ← mem_cddpLanguage_iff, mem_cddpLanguage_iff_nat]
  have hbas_pos : ∀ b : I.toCdAttackTree.tree.Bas, 0 < b.1.1 := fun b ↦ Nat.pos_of_ne_zero
    fun h0 ↦ by have hb : (if b.1.1 = 0 then NodeType.and else NodeType.bas) = .bas := b.2
                simp [h0] at hb
  let basEquiv : I.toCdAttackTree.tree.Bas ≃ Fin n :=
    { toFun := fun b ↦ ⟨b.1.1 - 1, by have hlt : b.1.1 < n + 1 := b.1.2; have := hbas_pos b; omega⟩
      invFun := fun i ↦ ⟨⟨i.1 + 1, by dsimp [I, knapsackToTreelikeCddp]; omega⟩, by
        change (if i.1 + 1 = 0 then NodeType.and else NodeType.bas) = NodeType.bas; simp⟩
      left_inv := fun b ↦ Subtype.ext (Fin.ext (by have := hbas_pos b; dsimp; omega))
      right_inv := fun _ ↦ Fin.ext rfl }
  have hcost_eq : ∀ x : I.toCdAttackTree.tree.Attack,
      (∑ b : I.toCdAttackTree.tree.Bas, if x b then I.cost b.1 else 0) =
        Optimization.knapsackWeight g (fun i ↦ x (basEquiv.symm i)) := fun x ↦ by
    rw [Optimization.knapsackWeight_def]; refine Fintype.sum_equiv basEquiv _ _ fun b ↦ ?_
    have hcb : I.cost b.1 = g (basEquiv b) := dite_eq_left (hbas_pos b)
    rw [basEquiv.symm_apply_apply b, hcb]
  have hdmg_eq : ∀ x : I.toCdAttackTree.tree.Attack, (∑ v : Fin I.numNodes,
      if I.toCdAttackTree.tree.structureFun x v then I.damage v else 0) =
        ∑ i : Fin n, if x (basEquiv.symm i) then f i else 0 := fun x ↦ by
    let g0 : Fin (n + 1) → ℕ :=
      fun v ↦ if I.toCdAttackTree.tree.structureFun x v then I.damage v else 0
    change (∑ v : Fin (n + 1), g0 v) = _
    rw [Fin.sum_univ_succ, show g0 0 = 0 from ite_eq_right_iff.mpr fun _ ↦ rfl, zero_add]
    refine sum_congr rfl fun i _ ↦ ?_
    have hbas : I.toCdAttackTree.tree.nodeType i.succ = .bas := by
      change (if i.succ.1 = 0 then NodeType.and else NodeType.bas) = NodeType.bas; simp
    have hdi : I.damage i.succ = f i := by
      have hpos : 0 < i.succ.1 := Nat.succ_pos i.1
      dsimp only [I, knapsackToTreelikeCddp]; rw [dite_eq_left hpos]; rfl
    dsimp only [g0]; rw [AttackTree.structureFun_bas x hbas,
      show (⟨i.succ, hbas⟩ : I.toCdAttackTree.tree.Bas) = basEquiv.symm i from
        Subtype.ext (Fin.ext rfl), hdi]
  refine ⟨fun ⟨x, hxU, hxL⟩ ↦ ⟨fun i ↦ x (basEquiv.symm i),
      by rwa [Optimization.isBinaryKnapsackFeasible_def, ← hcost_eq x],
      by rwa [knapsackValue_nat, Nat.cast_le, ← hdmg_eq x]⟩, fun ⟨y, hyU, hyL⟩ ↦ ?_⟩
  let x : I.toCdAttackTree.tree.Attack := fun b ↦ y (basEquiv b)
  refine ⟨x, ?_, ?_⟩
  · change (∑ b, if x b then I.cost b.1 else 0) ≤ U
    rw [hcost_eq x]; rw [Optimization.isBinaryKnapsackFeasible_def] at hyU
    simpa [x] using hyU
  · change L ≤ ∑ v : Fin I.numNodes,
      if I.toCdAttackTree.tree.structureFun x v then I.damage v else 0
    rw [hdmg_eq x]; rw [knapsackValue_nat, Nat.cast_le] at hyL; simpa [x] using hyL
section PolyTimeHelpers
variable {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
private abbrev pfst [Finite βΓ] := computableInPolyTime_fst ea eb
private abbrev psnd [Finite βΓ] := computableInPolyTime_snd ea eb
private abbrev pconst (b : β) := computableInPolyTime_const ea eb b
omit [Finite αΓ] in
private lemma pbin {β₁ β₂ γ β₁Γ β₂Γ γΓ : Type} [Finite β₁Γ] [Finite β₂Γ]
    {e₁ : β₁ → List β₁Γ} {e₂ : β₂ → List β₂Γ} {eg : γ → List γΓ}
    {f : α → β₁} {g : α → β₂} {h : β₁ × β₂ → γ} (hf : ComputableInPolyTime ea e₁ f)
    (hg : ComputableInPolyTime ea e₂ g) (hh : ComputableInPolyTime (encodeProdList e₁ e₂) eg h) :
    ComputableInPolyTime ea eg (fun x ↦ h (f x, g x)) := (hf.prodMk hg).comp hh
private abbrev pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) := pbin hf hg computableInPolyTime_list_getD
private abbrev papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) := pbin hf hg computableInPolyTime_list_append
private abbrev plen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
variable {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
  (hg : ComputableInPolyTime ea unaryUnit g)
private abbrev padd := pbin hf hg computableInPolyTime_add_unary
private abbrev pmul := pbin hf hg computableInPolyTime_mul_unary
private abbrev psub := pbin hf hg computableInPolyTime_sub_unary
private abbrev pdiv := pbin hf hg computableInPolyTime_div_unary
private abbrev peq := pbin hf hg computableInPolyTime_eq_unary
private abbrev ple := pbin hf hg computableInPolyTime_le_unary
private abbrev plt := pbin hf hg computableInPolyTime_lt_unary
private abbrev pmod2 := pbin hf (pconst 2) computableInPolyTime_mod_unary
end PolyTimeHelpers
private lemma nodeTypeCode_bas : (nodeTypeEquivFinThree .bas).1 = 0 := by rfl
private lemma nodeTypeCode_or : (nodeTypeEquivFinThree .or).1 = 1 := by rfl
private lemma nodeTypeCode_and : (nodeTypeEquivFinThree .and).1 = 2 := by rfl
private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]
private lemma bitSum_lt_two_pow (m : ℕ) (b : ℕ → Bool) :
    (∑ j ∈ range m, if b j then 2 ^ j else 0) < 2 ^ m := by
  induction m with | zero => simp | succ m ih =>
    rw [sum_range_succ, pow_succ']; cases b m <;> simp <;> omega
private lemma encodeBinaryNat_cons_of_pos (n : ℕ) (hpos : 0 < n) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl
private lemma nat_eq_sum_encodeBinaryNat (d : ℕ) : ∀ K : ℕ, (encodeBinaryNat d).length ≤ K →
    (∑ j ∈ range K, if (encodeBinaryNat d).getD j false then 2 ^ j else 0) = d := by
  have hexact : ∀ n : ℕ, (∑ j ∈ range (encodeBinaryNat n).length,
      if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := fun n ↦ by
    induction n using Nat.strongRecOn with | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [encodeBinaryNat_zero]
      · rw [encodeBinaryNat_cons_of_pos n hpos, List.length_cons, sum_range_succ']
        have htail : (∑ k ∈ range (encodeBinaryNat (n / 2)).length,
            if (decide (n % 2 = 1) :: encodeBinaryNat (n / 2)).getD (k + 1) false then
              2 ^ (k + 1) else 0) = 2 * (n / 2) := by
          calc _ = 2 * ∑ k ∈ range (encodeBinaryNat (n / 2)).length,
                if (encodeBinaryNat (n / 2)).getD k false then 2 ^ k else 0 := by
                rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_; simp only [List.getD_cons_succ]
                cases (encodeBinaryNat (n / 2)).getD k false <;> simp [pow_succ']
            _ = 2 * (n / 2) := by rw [ih (n / 2) (Nat.div_lt_self hpos (by decide))]
        rw [htail]; simp only [List.getD_cons_zero, pow_zero]
        by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega
  intro K hK; set m := (encodeBinaryNat d).length
  rw [show K = m + (K - m) by omega, sum_range_add, hexact d, sum_eq_zero fun x _ ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : m ≤ m + x)], add_zero]
private lemma d_lt_two_pow_encodeBinaryNat (d : ℕ) : d < 2 ^ (encodeBinaryNat d).length := by
  have h := bitSum_lt_two_pow (encodeBinaryNat d).length (fun j ↦ (encodeBinaryNat d).getD j false)
  rwa [nat_eq_sum_encodeBinaryNat d _ le_rfl] at h
private lemma enc_pair_props (d : ℕ) (ds : List ℕ) :
    (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 ∧
    (∀ p < (encodeBinaryNat d).length,
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (∀ p, (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp at ih ⊢; omega
  have hev : ∀ l : List ℕ, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with | nil => simp [encodeBinaryNatList_nil] | cons _ _ ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => exact fun q ↦ ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, by
        simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2⟩
      cases q with
      | zero => simp
      | succ q' => simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
          show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
  refine ⟨by have := hev ds; rw [encodeBinaryNatList_cons, List.length_append,
      List.length_append, hfm]; simp; omega, fun p hp ↦ ?_, ?_, fun p ↦ ⟨?_, ?_⟩⟩ <;>
    rw [encodeBinaryNatList_cons, List.append_assoc]
  · exact (haux _ _ p).1 hp
  · simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  · simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) = 2 * (encodeBinaryNat d).length +
      (2 * p + 2) by omega] using (haux _ ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  · simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 = 2 * (encodeBinaryNat d).length +
      (2 * p + 3) by omega] using (haux _ ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
private def wEntryIdx (W : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(W.getD (2 * q) false)).length
private def wBitIdx (W : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ decide (wEntryIdx W q = wEntryIdx W p)).length
private def wColCount (W : List Bool) (sel : ℕ → Bool) (j : ℕ) : ℕ :=
  ((List.range (W.length / 2)).filter fun p ↦ W.getD (2 * p) false && W.getD (2 * p + 1) false &&
    decide (wBitIdx W p = j) && sel (wEntryIdx W p)).length
private def wCarry (W : List Bool) (sel : ℕ → Bool) : ℕ → ℕ
  | 0 => 0 | j + 1 => (wCarry W sel j + wColCount W sel j) / 2
private def wSumBit (W : List Bool) (sel : ℕ → Bool) (j : ℕ) : Bool :=
  decide ((wCarry W sel j + wColCount W sel j) % 2 = 1)
private lemma wCarry_le_length (W : List Bool) (sel : ℕ → Bool) (j : ℕ) :
    wCarry W sel j ≤ W.length / 2 := by
  induction j with | zero => simp [wCarry] | succ j ih =>
    have hcol : wColCount W sel j ≤ W.length / 2 := (List.length_filter_le _ _).trans (by simp)
    rw [wCarry]; omega
private lemma wEntryBitIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, wEntryIdx (encodeBinaryNatList (d :: ds)) p = 0) ∧
    (∀ p < (encodeBinaryNat d).length, wBitIdx (encodeBinaryNatList (d :: ds)) p = p) ∧
    (∀ q, wEntryIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
        wEntryIdx (encodeBinaryNatList ds) q + 1 ∧
      wBitIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
        wBitIdx (encodeBinaryNatList ds) q) := by
  set m := (encodeBinaryNat d).length; set W := encodeBinaryNatList (d :: ds)
  set W' := encodeBinaryNatList ds; have hp := enc_pair_props d ds
  have h1 : ∀ p ≤ m, wEntryIdx W p = 0 := fun p hpm ↦ by
    rw [wEntryIdx, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    exact fun q hq ↦ by rw [(hp.2.1 q (lt_of_lt_of_le (List.mem_range.mp hq) hpm)).1]; simp
  have h2 : ∀ p < m, wBitIdx W p = p := fun p hpm ↦ by
    rw [wBitIdx, List.filter_eq_self.mpr fun q hq ↦ ?_, List.length_range]
    rw [h1 q (le_of_lt (lt_trans (List.mem_range.mp hq) hpm)), h1 p hpm.le]; rfl
  have h3 : ∀ q, wEntryIdx W (m + 1 + q) = wEntryIdx W' q + 1 := fun q ↦ by
    rw [wEntryIdx, list_range_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    have ha : ((List.range m).filter fun r ↦ !(W.getD (2 * r) false)).length = 0 := h1 m le_rfl
    have hb : ([m].filter fun r ↦ !(W.getD (2 * r) false)).length = 1 := by
      rw [List.filter_cons, List.filter_nil, hp.2.2.1]; rfl
    have hc : (((List.range q).map (m + 1 + ·)).filter fun r ↦ !(W.getD (2 * r) false)).length =
        wEntryIdx W' q := by
      rw [List.filter_map, List.length_map, wEntryIdx]; congr 1
      exact List.filter_congr fun r _ ↦ by dsimp only [Function.comp_def]; rw [(hp.2.2.2 r).1]
    omega
  refine ⟨h1, h2, fun q ↦ ⟨h3 q, ?_⟩⟩
  rw [wBitIdx, list_range_add (m + 1), List.filter_append, List.length_append]
  have hpre : ((List.range (m + 1)).filter fun r ↦
      decide (wEntryIdx W r = wEntryIdx W (m + 1 + q))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr; rw [h1 r (Nat.lt_succ_iff.mp (List.mem_range.mp hr)), h3 q]; simp
  have hpost : (((List.range q).map (m + 1 + ·)).filter fun r ↦
      decide (wEntryIdx W r = wEntryIdx W (m + 1 + q))).length = wBitIdx W' q := by
    rw [List.filter_map, List.length_map, wBitIdx]; congr 1
    exact List.filter_congr fun r _ ↦ by dsimp only [Function.comp_def]; simp [h3 r, h3 q]
  omega
private lemma sum_wColCount_eq (ws : List ℕ) (sel : ℕ → Bool) {K : ℕ}
    (hK : (encodeBinaryNatList ws).length / 2 ≤ K) :
    (∑ j ∈ range K, wColCount (encodeBinaryNatList ws) sel j * 2 ^ j) =
      ∑ r ∈ range ws.length, if sel r then ws.getD r 0 else 0 := by
  have hfreq : ∀ m j, ((List.range m).filter (fun p ↦ decide (p = j))).length =
      if j < m then 1 else 0 := fun m j ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases h : m = j; · subst h; simp
      by_cases hlt : j < m <;> simp [h, hlt, show (j < m + 1) ↔ (j < m) by omega]
  induction ws generalizing sel with
  | nil => simp [encodeBinaryNatList_nil, wColCount]
  | cons d ds ih =>
    have hp := enc_pair_props d ds; have heb := wEntryBitIdx_cons d ds
    set m := (encodeBinaryNat d).length; set W := encodeBinaryNatList (d :: ds)
    set W' := encodeBinaryNatList ds
    have hcol : ∀ j, wColCount W sel j =
        (if sel 0 && (encodeBinaryNat d).getD j false then 1 else 0) +
          wColCount W' (fun r ↦ sel (r + 1)) j := fun j ↦ by
      rw [wColCount, hp.1, list_range_add (m + 1), List.range_succ, List.filter_append,
        List.filter_append, List.length_append, List.length_append]
      have hmid : ([m].filter fun p ↦ W.getD (2 * p) false && W.getD (2 * p + 1) false &&
          decide (wBitIdx W p = j) && sel (wEntryIdx W p)).length = 0 := by
        rw [List.filter_cons, List.filter_nil, hp.2.2.1]; rfl
      have hpre : ((List.range m).filter fun p ↦ W.getD (2 * p) false && W.getD (2 * p + 1) false &&
          decide (wBitIdx W p = j) && sel (wEntryIdx W p)).length =
          if sel 0 && (encodeBinaryNat d).getD j false then 1 else 0 := by
        rw [List.filter_congr (q := fun p ↦ (encodeBinaryNat d).getD j false &&
            decide (p = j) && sel 0) fun p hpm ↦ by
          have hlt := List.mem_range.mp hpm
          rw [(hp.2.1 p hlt).1, (hp.2.1 p hlt).2, heb.1 p hlt.le, heb.2.1 p hlt]
          by_cases hpj : p = j <;> [subst hpj; skip] <;> simp [*]]
        cases hs0 : sel 0 <;> cases hbj : (encodeBinaryNat d).getD j false <;>
          [simp; simp; simp; skip]
        rw [List.filter_congr (q := fun p ↦ decide (p = j)) fun _ _ ↦ by simp, hfreq m j]
        have hj : j < m := Nat.lt_of_not_ge fun hge ↦ by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hbj
        simp [hj]
      have hpost : (((List.range (W'.length / 2)).map (m + 1 + ·)).filter fun p ↦
          W.getD (2 * p) false && W.getD (2 * p + 1) false && decide (wBitIdx W p = j) &&
            sel (wEntryIdx W p)).length = wColCount W' (fun r ↦ sel (r + 1)) j := by
        rw [List.filter_map, List.length_map, wColCount]; congr 1
        exact List.filter_congr fun q _ ↦ by dsimp only [Function.comp_def]; rw [(hp.2.2.2 q).1,
          (hp.2.2.2 q).2, (heb.2.2 q).1, (heb.2.2 q).2]
      omega
    rw [show (∑ j ∈ range K, wColCount W sel j * 2 ^ j) =
        (∑ j ∈ range K, (if sel 0 && (encodeBinaryNat d).getD j false then 1 else 0) * 2 ^ j) +
          ∑ j ∈ range K, wColCount W' (fun r ↦ sel (r + 1)) j * 2 ^ j by
        rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by rw [hcol j, Nat.add_mul],
      ih (fun r ↦ sel (r + 1)) (by have := hp.1; omega), List.length_cons, sum_range_succ',
      show (∑ j ∈ range K, (if sel 0 && (encodeBinaryNat d).getD j false then 1 else 0) *
          2 ^ j) = if sel 0 then d else 0 by
        cases sel 0 with | false => simp | true =>
          simpa using nat_eq_sum_encodeBinaryNat d K (by have := hp.1; omega)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
private lemma sum_wColCount_eq_sum_wSumBit (W : List Bool) (sel : ℕ → Bool) (m : ℕ) :
    (∑ j ∈ range m, wColCount W sel j * 2 ^ j) =
      (∑ j ∈ range m, if wSumBit W sel j then 2 ^ j else 0) + wCarry W sel m * 2 ^ m := by
  induction m with | zero => simp [wCarry] | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih, wCarry, pow_succ']
    have hdm := Nat.div_add_mod (wCarry W sel m + wColCount W sel m) 2
    have hbit : (if wSumBit W sel m then 2 ^ m else 0) =
        ((wCarry W sel m + wColCount W sel m) % 2) * 2 ^ m := by
      dsimp only [wSumBit]
      rcases Nat.mod_two_eq_zero_or_one (wCarry W sel m + wColCount W sel m) with h | h <;> simp [h]
    rw [hbit, Nat.add_assoc, Nat.add_assoc]; congr 1
    (conv_lhs => rw [← Nat.add_mul, ← hdm]); ring
private lemma sum_wSumBit_eq (ws : List ℕ) (sel : ℕ → Bool) :
    (∑ j ∈ range (2 * (encodeBinaryNatList ws).length + 1),
        if wSumBit (encodeBinaryNatList ws) sel j then 2 ^ j else 0) =
      ∑ r ∈ range ws.length, if sel r then ws.getD r 0 else 0 := by
  set W := encodeBinaryNatList ws; set K := 2 * W.length + 1
  have hentry_lt : ∀ (l : List ℕ) (r : ℕ), l.getD r 0 < 2 ^ (encodeBinaryNatList l).length := by
    have h2 : ∀ a b, a ≤ b → 2 ^ a ≤ 2 ^ b := fun _ _ ↦ Nat.pow_le_pow_right (by decide)
    intro l; induction l with | nil => intro _; simp | cons d ds ih =>
      intro r; have hp := (enc_pair_props d ds).1; cases r with
      | zero => exact (d_lt_two_pow_encodeBinaryNat d).trans_le (h2 _ _ (by omega))
      | succ r' => exact (ih r').trans_le (h2 _ _ (by omega))
  have hrhs_lt : (∑ r ∈ range ws.length, if sel r then ws.getD r 0 else 0) < 2 ^ K := by
    have hsum_le : (∑ r ∈ range ws.length, if sel r then ws.getD r 0 else 0) ≤
        ws.length * 2 ^ W.length := (sum_le_sum fun r _ ↦ by
      split_ifs <;> [exact (hentry_lt ws r).le; exact Nat.zero_le _]).trans (by simp [W])
    have hlt_pow : W.length * 2 ^ W.length < 2 ^ K := by
      have h1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := W.length))
        (by positivity : 0 < 2 ^ W.length)
      rw [← pow_add, ← Nat.two_mul] at h1; exact h1.trans (by dsimp [K]; rw [pow_succ']; omega)
    exact lt_of_le_of_lt (hsum_le.trans
      (Nat.mul_le_mul_right _ (length_le_length_encodeBinaryNatList ws))) hlt_pow
  have hid := sum_wColCount_eq_sum_wSumBit W sel K
  have hcol := sum_wColCount_eq ws sel (K := K) (by dsimp only [W, K]; omega)
  change (∑ j ∈ range K, wColCount W sel j * 2 ^ j) = _ at hcol; rw [hcol] at hid
  have hc0 : wCarry W sel K = 0 := Nat.eq_zero_of_not_pos fun hne ↦ by
    have := Nat.le_mul_of_pos_left (2 ^ K) hne; omega
  rw [hc0, zero_mul, add_zero] at hid; exact hid.symm
private def bitLeScan (b₁ b₂ : ℕ → Bool) : ℕ → Bool
  | 0 => true | j + 1 => if b₁ j == b₂ j then bitLeScan b₁ b₂ j else !(b₁ j)
private lemma bitSum_le_iff_scan (K : ℕ) (b₁ b₂ : ℕ → Bool) :
    (∑ j ∈ range K, if b₁ j then 2 ^ j else 0) ≤
      (∑ j ∈ range K, if b₂ j then 2 ^ j else 0) ↔ bitLeScan b₁ b₂ K = true := by
  induction K with | zero => simp [bitLeScan] | succ K ih =>
    rw [sum_range_succ, sum_range_succ, bitLeScan]
    have hs1 := bitSum_lt_two_pow K b₁; have hs2 := bitSum_lt_two_pow K b₂
    cases hb1 : b₁ K <;> cases hb2 : b₂ K <;> simp [ih] <;> omega
private lemma computableInPolyTime_wSumBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {W : α → List Bool} {sel : α × ℕ → Bool}
    (hW : ComputableInPolyTime ea (id : List Bool → List Bool) W)
    (hsel : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool sel)
    (hWlen : ∀ a, (W a).length ≤ (ea a).length) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p ↦ wSumBit (W p.1) (fun r ↦ sel (p.1, r)) p.2) := by
  let enc1 := encodeProdList ea unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 (id : List Bool → List Bool)
  have hwEntry : ComputableInPolyTime enc1 unaryUnit (fun p ↦ wEntryIdx (W p.1) p.2) :=
    psnd.count_lt (pgetD ((pfst.comp pfst).comp hW) (pmul (pconst 2) psnd)).not
  have hwBit : ComputableInPolyTime enc1 unaryUnit (fun p ↦ wBitIdx (W p.1) p.2) :=
    psnd.count_lt (peq (((pfst.comp pfst).prodMk psnd).comp hwEntry) (pfst.comp hwEntry))
  have hwCol : ComputableInPolyTime enc1 unaryUnit
      (fun p ↦ wColCount (W p.1) (fun r ↦ sel (p.1, r)) p.2) :=
    have hWa : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun q ↦ W q.1.1) :=
      (pfst.comp pfst).comp hW
    (pdiv (pfst.comp (plen hW)) (pconst 2)).count_lt ((((pgetD hWa (pmul (pconst 2) psnd)).and
      (pgetD hWa (padd (pmul (pconst 2) psnd) (pconst 1)))).and
      (peq (((pfst.comp pfst).prodMk psnd).comp hwBit) (pfst.comp psnd))).and
      (((pfst.comp pfst).prodMk (((pfst.comp pfst).prodMk psnd).comp hwEntry)).comp hsel))
  let step : ((α × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    List.replicate ((q.2.length + wColCount (W q.1.1.1) (fun r ↦ sel (q.1.1.1, r)) q.1.2) / 2) true
  have hstep : ComputableInPolyTime enc3 (id : List Bool → List Bool) step :=
    have hq1 : ComputableInPolyTime enc3 enc2 Prod.fst := pfst
    pbin (pdiv (padd (plen psnd) ((((hq1.comp pfst).comp pfst).prodMk (hq1.comp psnd)).comp hwCol))
      (pconst 2)) (pconst true) computableInPolyTime_list_replicate
  have hinv : ∀ (x : α × ℕ) (k : ℕ), iterUnary step (fun _ ↦ []) x k =
      List.replicate (wCarry (W x.1) (fun r ↦ sel (x.1, r)) k) true := fun x k ↦ by
    induction k with | zero => simp [wCarry] | succ k ih =>
      rw [iterUnary_succ, ih]; simp [step, wCarry]
  have hwCarry : ComputableInPolyTime enc1 unaryUnit
      (fun p ↦ wCarry (W p.1) (fun r ↦ sel (p.1, r)) p.2) :=
    (plen (psnd.iterate_unary (pconst []) hstep Polynomial.X fun x k _ ↦ by
      rw [hinv x k, List.length_replicate]
      have := wCarry_le_length (W x.1) (fun r ↦ sel (x.1, r)) k; have := hWlen x.1
      simp only [Polynomial.eval_X, length_encodeProdList, length_unaryUnit]; omega)).of_eq
      fun p ↦ by dsimp only [Function.comp_apply, id_eq]; rw [hinv p p.2, List.length_replicate]
  exact peq (pmod2 (padd hwCarry hwCol)) (pconst 1)
private lemma computableInPolyTime_bitLeScan {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {K : α → ℕ} {b₁ b₂ : α × ℕ → Bool} (hK : ComputableInPolyTime ea unaryUnit K)
    (hb₁ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool b₁)
    (hb₂ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool b₂) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ bitLeScan (fun j ↦ b₁ (a, j)) (fun j ↦ b₂ (a, j)) (K a)) := by
  let enc1 := encodeProdList ea unaryUnit
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    [if b₁ q.1 == b₂ q.1 then q.2.headD false else !(b₁ q.1)]
  have hstep : ComputableInPolyTime (encodeProdList enc1 (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite ((pfst.comp hb₁).beq_bool (pfst.comp hb₂))
      (psnd.comp computableInPolyTime_list_headD) (pfst.comp hb₁).not).comp
      computableInPolyTime_list_encodeBool_to_list
  have hinv : ∀ a k, iterUnary step (fun _ ↦ [true]) a k =
      [bitLeScan (fun j ↦ b₁ (a, j)) (fun j ↦ b₂ (a, j)) k] := fun a k ↦ by
    induction k with | zero => simp [bitLeScan] | succ k ih =>
      rw [iterUnary_succ, ih]; simp [step, bitLeScan]
  exact ((hK.iterate_unary (pconst (eb := (id : List Bool → List Bool)) [true]) hstep
    (Polynomial.C 1) fun a k _ ↦ by rw [hinv a k]; simp).comp
    computableInPolyTime_list_headD).of_eq fun a ↦ by
    dsimp only [Function.comp_apply]; rw [hinv a (K a)]; rfl
private lemma getD_cons2 {α : Type*} (a b : α) (l : List α) (k : ℕ) (d : α) :
    (a :: b :: l).getD (2 + k) d = l.getD k d := by
  rw [show 2 + k = k + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
private lemma cddpProjPoly {f : CddpInstance → List Bool} (g : Bool ⊕ Bool → Option Bool)
    (hf : ∀ I, (encodeCddp I).filterMap g = f I) :
    ComputableInPolyTime encodeCddp (id : List Bool → List Bool) f :=
  (computableInPolyTime_filterMap g).reencode fun I ↦ by simp [hf I]
private lemma computableInPolyTime_cddpGraph : ComputableInPolyTime encodeCddp
    (id : List Bool → List Bool) (fun I ↦ (I.graphTokens).flatMap encodeUnaryNat) :=
  cddpProjPoly (fun | .inl x => some x | .inr _ => none) fun I ↦ by
    simp [encodeCddp_def, encodeProdList_apply, List.filterMap_append, List.filterMap_map]
private lemma computableInPolyTime_cddpWeights : ComputableInPolyTime encodeCddp
    (id : List Bool → List Bool) (fun I ↦ encodeBinaryNatList I.weightList) :=
  cddpProjPoly (fun | .inl _ => none | .inr y => some y) fun I ↦ by
    simp [encodeCddp_def, encodeProdList_apply, List.filterMap_append, List.filterMap_map]
private def rawNodeType (I : CddpInstance) (v : ℕ) : ℕ := (I.graphTokens).getD (2 + v) 0
private def rawAdj (I : CddpInstance) (u v : ℕ) : Bool :=
  decide ((I.graphTokens).getD (2 + I.numNodes + u * I.numNodes + v) 0 = 1)
private lemma rawNodeType_fin (I : CddpInstance) (v : Fin I.numNodes) :
    rawNodeType I v.1 = (nodeTypeEquivFinThree (I.nodeType v)).1 := by
  dsimp only [rawNodeType, CddpInstance.graphTokens]
  rw [getD_cons2, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [v.2])]; simp [v.2]
private lemma flatMap_finRange_getD {n : ℕ} (g : Fin n → Fin n → ℕ) (b : Fin n) :
    ∀ (l : List (Fin n)) (k : ℕ) (_ : k < l.length),
      ((l.flatMap fun x ↦ (List.finRange n).map (g x)).getD (k * n + b.1) 0) = g (l[k]) b
  | [], _, hk => absurd hk (by simp)
  | x :: _, 0, _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, b.2]
  | x :: xs, k + 1, hk => by
    have hlen : ((List.finRange n).map (g x)).length = n := by simp
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hlen, Nat.succ_mul]; omega),
      show (k + 1) * n + b.1 - ((List.finRange n).map (g x)).length = k * n + b.1 by
        rw [hlen, Nat.succ_mul]; omega,
      ← List.getD_eq_getElem?_getD, flatMap_finRange_getD g b xs k (by simpa using hk)]; rfl
private lemma rawAdj_fin (I : CddpInstance) (u v : Fin I.numNodes) :
    rawAdj I u.1 v.1 = I.adj u v := by
  have hval : (I.graphTokens).getD (2 + I.numNodes + u.1 * I.numNodes + v.1) 0 =
      if I.adj u v then 1 else 0 := by
    dsimp only [CddpInstance.graphTokens]
    rw [show 2 + I.numNodes + u.1 * I.numNodes + v.1 =
        2 + (I.numNodes + (u.1 * I.numNodes + v.1)) by omega, getD_cons2,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      show I.numNodes + (u.1 * I.numNodes + v.1) - ((List.finRange I.numNodes).map
        fun w ↦ (nodeTypeEquivFinThree (I.nodeType w)).1).length = u.1 * I.numNodes + v.1 by simp,
      ← List.getD_eq_getElem?_getD]
    simpa using flatMap_finRange_getD
      (fun a b ↦ if I.adj a b then 1 else 0) v (List.finRange _) u.1 (by simp)
  dsimp only [rawAdj]; rw [hval]; cases I.adj u v <;> simp
private lemma computableInPolyTime_numNodes :
    ComputableInPolyTime encodeCddp unaryUnit CddpInstance.numNodes :=
  ((computableInPolyTime_cddpGraph.prodMk (pconst 0)).comp
    computableInPolyTime_nthUnaryToken).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [nthUnaryToken_flatMap_encodeUnaryNat]; rfl
private lemma computableInPolyTime_rawNodeType :
    ComputableInPolyTime (encodeProdList encodeCddp unaryUnit) unaryUnit
      (fun p ↦ rawNodeType p.1 p.2) :=
  (pbin (pfst.comp computableInPolyTime_cddpGraph) (padd (pconst 2) psnd)
    computableInPolyTime_nthUnaryToken).of_eq fun p ↦ by
    dsimp only [Function.comp_apply, rawNodeType]; rw [nthUnaryToken_flatMap_encodeUnaryNat]
private lemma computableInPolyTime_rawAdj :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeCddp unaryUnit) unaryUnit)
      encodeBool (fun q ↦ rawAdj q.1.1 q.1.2 q.2) := by
  let enc2 := encodeProdList (encodeProdList encodeCddp unaryUnit) unaryUnit
  have hG := (pfst.comp pfst : ComputableInPolyTime enc2 _ _).comp computableInPolyTime_cddpGraph
  have hn := (pfst.comp pfst : ComputableInPolyTime enc2 _ _).comp computableInPolyTime_numNodes
  exact (peq (pbin hG (padd (padd (padd (pconst 2) hn) (pmul (pfst.comp psnd) hn)) psnd)
    computableInPolyTime_nthUnaryToken) (pconst 1)).of_eq fun q ↦ by
    simp [rawAdj, nthUnaryToken_flatMap_encodeUnaryNat]
/-- Recognizing treelike `CDDP` instances belongs to `Computability.InP encodeCddp`. -/
theorem isTreelike_inP : InP encodeCddp {I : CddpInstance | I.IsTreelike} := by
  let decTree (I : CddpInstance) : Bool := (List.range I.numNodes).all fun v ↦
    decide (((List.range I.numNodes).filter fun u ↦ rawAdj I u v).length ≤ 1)
  have hdec : ComputableInPolyTime encodeCddp encodeBool decTree :=
    computableInPolyTime_numNodes.forall_lt (ple ((pfst.comp computableInPolyTime_numNodes).count_lt
      ((((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)).comp computableInPolyTime_rawAdj))
      (pconst 1))
  refine (show {I : CddpInstance | I.IsTreelike} = {I | decTree I = true} by
    ext I; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, CddpInstance.isTreelike_iff_inDegree_le_one]
    simp only [decTree, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    have hmap : ∀ v : Fin I.numNodes, ((List.finRange I.numNodes).filter fun u ↦ I.adj u v).length =
        ((List.range I.numNodes).filter fun u ↦ rawAdj I u v.1).length := fun v ↦ by
      rw [show List.range I.numNodes = (List.finRange I.numNodes).map Fin.val from
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map, List.length_map]
      congr 1; exact List.filter_congr fun u _ ↦ by dsimp only [Function.comp_def]; rw [rawAdj_fin]
    exact ⟨fun h v hv ↦ by simpa [hmap ⟨v, hv⟩] using h ⟨v, hv⟩, fun h v ↦ hmap v ▸ h v.1 v.2⟩) ▸
    InP.of_bool_computableInPolyTime decTree hdec
private def cddpSelCost (q : (CddpInstance × List Bool) × ℕ) : Bool :=
  decide (2 ≤ q.2) && decide (q.2 < 2 + q.1.1.numNodes) && q.1.2.getD (q.2 - 2) false
private def cddpSelDmg (q : (CddpInstance × List Bool) × ℕ) : Bool :=
  decide (2 + q.1.1.numNodes ≤ q.2) && decide (q.2 < 2 + 2 * q.1.1.numNodes) &&
    q.1.2.getD (q.2 - (2 + q.1.1.numNodes)) false
private def cddpGateOk (I : CddpInstance) (w : List Bool) : Bool :=
  (List.range I.numNodes).all fun v ↦
    (!(decide (rawNodeType I v = 1)) ||
      (w.getD v false == (List.range I.numNodes).any fun u ↦ rawAdj I v u && w.getD u false)) &&
    (!(decide (rawNodeType I v = 2)) ||
      (w.getD v false == (List.range I.numNodes).all fun u ↦ !(rawAdj I v u) || w.getD u false))
private def cddpVerify (p : CddpInstance × List Bool) : Bool :=
  let W := encodeBinaryNatList p.1.weightList; let K := 2 * W.length + 1
  (cddpGateOk p.1 p.2 &&
    bitLeScan (fun j ↦ wSumBit W (fun r ↦ cddpSelCost (p, r)) j)
      (fun j ↦ wSumBit W (fun r ↦ decide (r = 0)) j) K) &&
    bitLeScan (fun j ↦ wSumBit W (fun r ↦ decide (r = 1)) j)
      (fun j ↦ wSumBit W (fun r ↦ cddpSelDmg (p, r)) j) K
private lemma computableInPolyTime_cddpVerify :
    ComputableInPolyTime (encodeProdList encodeCddp (id : List Bool → List Bool))
      encodeBool cddpVerify := by
  let enc := encodeProdList encodeCddp (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hI : ComputableInPolyTime enc encodeCddp Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hn := hI.comp computableInPolyTime_numNodes
  have hW := hI.comp computableInPolyTime_cddpWeights
  have hWlen : ∀ p : CddpInstance × List Bool,
      (encodeBinaryNatList p.1.weightList).length ≤ (enc p).length := fun p ↦ by
    rw [length_encodeProdList, encodeCddp_def, length_encodeProdList]; dsimp; omega
  have hK := padd (pmul (pconst 2) (plen hW)) (pconst 1)
  have hsu2 : ComputableInPolyTime enc2 encodeBool (fun q ↦ q.1.1.2.getD q.2 false) :=
    pgetD ((pfst (ea := enc1) (eb := unaryUnit)).comp (pfst.comp hw)) psnd
  have hadj2 : ComputableInPolyTime enc2 encodeBool (fun q ↦ rawAdj q.1.1.1 q.1.2 q.2) :=
    ((((pfst (ea := enc1) (eb := unaryUnit)).comp (pfst.comp hI)).prodMk
      (pfst.comp psnd)).prodMk psnd).comp computableInPolyTime_rawAdj
  have hnt1 := ((pfst.comp hI).prodMk psnd).comp computableInPolyTime_rawNodeType
  have hsv1 := pgetD (pfst.comp hw) psnd
  have hgate := hn.forall_lt (((peq hnt1 (pconst 1)).not.or
      (hsv1.beq_bool ((pfst.comp hn).exists_lt (hadj2.and hsu2)))).and
    ((peq hnt1 (pconst 2)).not.or (hsv1.beq_bool ((pfst.comp hn).forall_lt (hadj2.not.or hsu2)))))
  have hq2 : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
  have hI1 : ComputableInPolyTime enc1 encodeCddp (fun q ↦ q.1.1) := pfst.comp hI
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2) := pfst.comp hw
  have hn1 := padd (pconst 2) (hI1.comp computableInPolyTime_numNodes)
  have hselCost : ComputableInPolyTime enc1 encodeBool cddpSelCost :=
    ((ple (pconst 2) hq2).and (plt hq2 hn1)).and (pgetD hw1 (psub hq2 (pconst 2)))
  have hselDmg : ComputableInPolyTime enc1 encodeBool cddpSelDmg :=
    ((ple hn1 hq2).and (plt hq2 (padd (pconst 2) (pmul (pconst 2)
      (hI1.comp computableInPolyTime_numNodes))))).and (pgetD hw1 (psub hq2 hn1))
  exact ((hgate.and (computableInPolyTime_bitLeScan hK
      (computableInPolyTime_wSumBit hW hselCost hWlen)
      (computableInPolyTime_wSumBit hW (peq hq2 (pconst 0)) hWlen))).and
    (computableInPolyTime_bitLeScan hK (computableInPolyTime_wSumBit hW (peq hq2 (pconst 1)) hWlen)
      (computableInPolyTime_wSumBit hW hselDmg hWlen))).of_eq fun _ ↦ rfl
private lemma cddpWeightList_eval (I : CddpInstance) (w : List Bool) :
    (∑ r ∈ range I.weightList.length, if decide (r = 0) then I.weightList.getD r 0 else 0) =
      I.boundU ∧
    (∑ r ∈ range I.weightList.length, if decide (r = 1) then I.weightList.getD r 0 else 0) =
      I.boundL ∧
    (∑ r ∈ range I.weightList.length, if cddpSelCost ((I, w), r) then I.weightList.getD r 0
      else 0) = (∑ v : Fin I.numNodes, if w.getD v.1 false = true then I.cost v else 0) ∧
    (∑ r ∈ range I.weightList.length, if cddpSelDmg ((I, w), r) then I.weightList.getD r 0
      else 0) = (∑ v : Fin I.numNodes, if w.getD v.1 false = true then I.damage v else 0) := by
  set n := I.numNodes
  have hwl : I.weightList.length = 2 + 2 * n := by
    simp only [CddpInstance.weightList, List.length_cons, List.length_append, List.length_map,
      List.length_finRange, n]; omega
  have hget_c : ∀ v : Fin n, I.weightList.getD (2 + v.1) 0 = I.cost v := fun v ↦ by
    have hv : v.1 < I.numNodes := v.2; dsimp only [CddpInstance.weightList]
    rw [getD_cons2, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hv])]; simp [hv]
  have hget_d : ∀ v : Fin n, I.weightList.getD (2 + n + v.1) 0 = I.damage v := fun v ↦ by
    have hv : v.1 < I.numNodes := v.2; dsimp only [CddpInstance.weightList]
    rw [show 2 + n + v.1 = 2 + (n + v.1) by omega, getD_cons2, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [n]),
      show n + v.1 - ((List.finRange I.numNodes).map I.cost).length = v.1 by simp [n]]; simp [hv]
  refine ⟨by rw [hwl, show 2 + 2 * n = (2 * n + 1) + 1 by omega, sum_range_succ']
             simp [CddpInstance.weightList],
    by rw [hwl, show 2 + 2 * n = (2 * n + 1) + 1 by omega, sum_range_succ', sum_range_succ']
       simp [CddpInstance.weightList], ?_, ?_⟩
  · rw [hwl, show 2 + 2 * n = 2 + n + n by omega, sum_range_add, sum_range_add]
    have h0 : (∑ r ∈ range 2, if cddpSelCost ((I, w), r) then I.weightList.getD r 0 else 0) = 0 :=
      sum_eq_zero fun r hr ↦ by have := mem_range.mp hr; simp [cddpSelCost, show ¬ 2 ≤ r by omega]
    have h2 : (∑ x ∈ range n,
        if cddpSelCost ((I, w), 2 + n + x) then I.weightList.getD (2 + n + x) 0 else 0) = 0 :=
      sum_eq_zero fun x _ ↦ by simp [cddpSelCost, n, show ¬ (2 + n + x < 2 + n) by omega]
    rw [h0, h2, zero_add, add_zero, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun v _ ↦ by rw [show cddpSelCost ((I, w), 2 + v.1) = w.getD v.1 false by
      have hv : v.1 < I.numNodes := v.2; simp [cddpSelCost, hv], hget_c v]
  · rw [hwl, show 2 + 2 * n = (2 + n) + n by omega, sum_range_add]
    have h0 : (∑ r ∈ range (2 + n),
        if cddpSelDmg ((I, w), r) then I.weightList.getD r 0 else 0) = 0 :=
      sum_eq_zero fun r hr ↦ by
        have := mem_range.mp hr; simp [cddpSelDmg, n, show ¬ 2 + n ≤ r by omega]
    rw [h0, zero_add, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun v _ ↦ by rw [show cddpSelDmg ((I, w), 2 + n + v.1) = w.getD v.1 false
      by simp [cddpSelDmg, n, show 2 + n + v.1 < 2 + 2 * n by have := v.2; omega], hget_d v]
private lemma cddpGateStep_eq (I : CddpInstance) (w : List Bool)
    (x : I.toCdAttackTree.tree.Attack) (v : Fin I.numNodes)
    (hch : ∀ u : Fin I.numNodes, I.toCdAttackTree.tree.graph.Adj v u →
      w.getD u.1 false = I.toCdAttackTree.tree.structureFun x u) :
    (I.nodeType v = .or → ((List.range I.numNodes).any fun u ↦
        rawAdj I v.1 u && w.getD u false) = I.toCdAttackTree.tree.structureFun x v) ∧
    (I.nodeType v = .and → ((List.range I.numNodes).all fun u ↦
        !(rawAdj I v.1 u) || w.getD u false) = I.toCdAttackTree.tree.structureFun x v) := by
  refine ⟨fun hnt ↦ Bool.eq_iff_iff.mpr ?_, fun hnt ↦ Bool.eq_iff_iff.mpr ?_⟩
  · rw [List.any_eq_true, AttackTree.structureFun_or_eq_true x hnt]
    refine ⟨fun ⟨u, hu, ht⟩ ↦ ?_, fun ⟨u, ha, hu⟩ ↦ ⟨u.1, List.mem_range.mpr u.2, ?_⟩⟩
    · let uf : Fin I.numNodes := ⟨u, List.mem_range.mp hu⟩
      rw [show rawAdj I v.1 u = rawAdj I v.1 uf.1 from rfl, rawAdj_fin, Bool.and_eq_true_iff] at ht
      exact ⟨uf, ht.1, (hch uf ht.1).symm.trans ht.2⟩
    · rw [rawAdj_fin, hch u ha]; exact Bool.and_eq_true_iff.mpr ⟨ha, hu⟩
  · rw [List.all_eq_true, AttackTree.structureFun_and_eq_true x hnt]
    refine ⟨fun hall u ha ↦ ?_, fun hall u hu ↦ ?_⟩
    · have h := hall u.1 (List.mem_range.mpr u.2)
      rw [rawAdj_fin, hch u ha, (ha : I.adj v u = true)] at h; simpa using h
    · let uf : Fin I.numNodes := ⟨u, List.mem_range.mp hu⟩
      rw [show rawAdj I v.1 u = rawAdj I v.1 uf.1 from rfl, rawAdj_fin]
      by_cases ha : I.adj v uf = true
      · rw [ha, (hch uf ha).trans (hall uf ha)]; rfl
      · simp [Bool.eq_false_iff.mpr ha]
/-- Unconditional $\mathrm{NP}$ membership of `cddpLanguage` under `encodeCddp`. -/
theorem cddpLanguage_inNP : InNP encodeCddp cddpLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X, cddpVerify, computableInPolyTime_cddpVerify, fun I ↦ ?_⟩
  set n := I.numNodes; set T := I.toCdAttackTree.tree
  have hn_le : n ≤ (encodeCddp I).length := by
    simp only [encodeCddp_def, length_encodeProdList, id_eq, CddpInstance.graphTokens,
      List.flatMap_cons, List.length_append, length_encodeUnaryNat, n]; omega
  have hcost_bas : ∀ x : T.Attack,
      (∑ v : Fin n, if T.structureFun x v = true then I.cost v else 0) =
        ∑ b : T.Bas, if x b = true then I.cost b.1 else 0 := fun x ↦ by
    rw [← sum_filter_add_sum_filter_not univ (fun v : Fin n ↦ I.nodeType v = .bas)]
    have hnon : (∑ v ∈ univ.filter (fun v : Fin n ↦ ¬ I.nodeType v = .bas),
        if T.structureFun x v = true then I.cost v else 0) = 0 :=
      sum_eq_zero fun v hv ↦ by rw [I.cost_non_bas v (mem_filter.mp hv).2, ite_self]
    rw [hnon, add_zero, sum_subtype (univ.filter fun v : Fin n ↦ I.nodeType v = .bas)
      (p := fun v : Fin n ↦ I.nodeType v = .bas) (fun _ ↦ by simp)]
    exact sum_congr rfl fun b _ ↦ by rw [AttackTree.structureFun_bas x b.2]; rfl
  let W := encodeBinaryNatList I.weightList; let K := 2 * W.length + 1
  have hscan (w : List Bool) (x : T.Attack)
      (hw : ∀ v : Fin n, w.getD v.1 false = T.structureFun x v) :
      (bitLeScan (fun j ↦ wSumBit W (fun r ↦ cddpSelCost ((I, w), r)) j)
          (fun j ↦ wSumBit W (fun r ↦ decide (r = 0)) j) K = true ↔
        (∑ b : T.Bas, if x b = true then I.cost b.1 else 0) ≤ I.boundU) ∧
      (bitLeScan (fun j ↦ wSumBit W (fun r ↦ decide (r = 1)) j)
          (fun j ↦ wSumBit W (fun r ↦ cddpSelDmg ((I, w), r)) j) K = true ↔
        I.boundL ≤ ∑ v : Fin n, if T.structureFun x v = true then I.damage v else 0) := by
    have hev := cddpWeightList_eval I w
    rw [← bitSum_le_iff_scan, ← bitSum_le_iff_scan, sum_wSumBit_eq, sum_wSumBit_eq,
      sum_wSumBit_eq, sum_wSumBit_eq, hev.1, hev.2.1, hev.2.2.1, hev.2.2.2, ← hcost_bas x]
    simp only [hw]; exact ⟨Iff.rfl, Iff.rfl⟩
  rw [mem_cddpLanguage_iff_nat]; refine ⟨fun ⟨x, hxU, hxL⟩ ↦ ?_, fun ⟨w, _, hV⟩ ↦ ?_⟩
  · let w : List Bool := (List.finRange n).map (T.structureFun x)
    have hwg : ∀ v : Fin n, w.getD v.1 false = T.structureFun x v := fun v ↦ by
      simp [w, List.getD_eq_getElem?_getD, v.2]
    refine ⟨w, by simpa [w, Polynomial.eval_X] using hn_le, ?_⟩
    have hgates : cddpGateOk I w = true := by
      rw [cddpGateOk, List.all_eq_true]; intro v hv; let vf : Fin n := ⟨v, List.mem_range.mp hv⟩
      have hstep := cddpGateStep_eq I w x vf (fun u _ ↦ hwg u)
      rw [show rawNodeType I v = rawNodeType I vf.1 from rfl, rawNodeType_fin,
        show w.getD v false = w.getD vf.1 false from rfl, hwg vf]
      cases hnt : I.nodeType vf with
      | bas => rw [nodeTypeCode_bas]; rfl
      | or => rw [nodeTypeCode_or, hstep.1 hnt]; simp [T]
      | and => rw [nodeTypeCode_and, hstep.2 hnt]; simp [T]
    dsimp only [cddpVerify]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hgates, (hscan w x hwg).1.mpr hxU⟩,
      (hscan w x hwg).2.mpr hxL⟩
  · simp only [cddpVerify, Bool.and_eq_true] at hV; rcases hV with ⟨⟨hgates, hKc⟩, hKd⟩
    let x : T.Attack := fun b ↦ w.getD b.1.1 false
    have hwsf : ∀ v : Fin n, w.getD v.1 false = T.structureFun x v := fun v ↦ by
      induction v using (AttackTree.wellFounded_revTransGen T).induction with | h v ih =>
        have hgv := (List.all_eq_true.mp hgates) v.1 (List.mem_range.mpr v.2)
        rw [rawNodeType_fin] at hgv; rcases Bool.and_eq_true_iff.mp hgv with ⟨hgor, hgand⟩
        have hstep := cddpGateStep_eq I w x v (fun u ha ↦ ih u (TransGen.single ha))
        cases hnt : I.nodeType v with
        | bas => exact (AttackTree.structureFun_bas x hnt).symm
        | or => simp [hnt, nodeTypeCode_or] at hgor; exact hgor.trans (hstep.1 hnt)
        | and => simp [hnt, nodeTypeCode_and] at hgand; exact hgand.trans (hstep.2 hnt)
    exact ⟨x, (hscan w x hwsf).1.mp hKc, (hscan w x hwsf).2.mp hKd⟩
/-- Unconditional $\mathrm{NP}$ membership of `treelikeCddpLanguage` under `encodeCddp`. -/
theorem treelikeCddpLanguage_inNP : InNP encodeCddp treelikeCddpLanguage :=
  (show treelikeCddpLanguage = cddpLanguage ∩ {I : CddpInstance | I.IsTreelike} by
    ext; simp [and_comm]) ▸ cddpLanguage_inNP.inter_inP isTreelike_inP
private lemma maskedSum_true_eq_sum_fin (ds : List ℕ) (mask : List Bool)
    (h : mask.length = ds.length) :
    maskedSum ds mask true = ∑ i : Fin ds.length, if mask.getD i.1 false then ds[i] else 0 := by
  induction ds generalizing mask with | nil => simp | cons d ds ih =>
    cases mask with | nil => simp at h | cons b bs =>
      have hs : (∑ i : Fin (d :: ds).length,
          if (b :: bs).getD i.1 false then (d :: ds)[i] else 0) = (if b = true then d else 0) +
          ∑ i : Fin ds.length, if bs.getD i.1 false then ds[i] else 0 := Fin.sum_univ_succ _
      rw [maskedSum_cons, hs, ih bs (by simpa using h)]
/-- Explicit polynomial-time Karp reduction from `partitionLanguage` to `treelikeCddpLanguage`
via `knapsackToTreelikeCddp`. -/
def partitionToTreelikeCddp (ds : List ℕ) : CddpInstance :=
  if h0 : ds.length = 0 then knapsackToTreelikeCddp 1 Nat.one_pos (fun _ ↦ 0) (fun _ ↦ 0) 0 0
  else if ds.sum % 2 = 0 then
    knapsackToTreelikeCddp ds.length (Nat.pos_of_ne_zero h0) (fun i ↦ ds[i]) (fun i ↦ ds[i])
      (ds.sum / 2) (ds.sum / 2)
  else knapsackToTreelikeCddp 1 Nat.one_pos (fun _ ↦ 1) (fun _ ↦ 0) 0 1
/-- Every image of `partitionToTreelikeCddp` is treelike. -/
theorem partitionToTreelikeCddp_isTreelike (ds : List ℕ) :
    (partitionToTreelikeCddp ds).IsTreelike := by
  dsimp only [partitionToTreelikeCddp]; split_ifs <;> exact knapsackToTreelikeCddp_isTreelike ..
/-- Exact soundness and completeness of `partitionToTreelikeCddp` for `treelikeCddpLanguage`. -/
theorem partitionToTreelikeCddp_mem_iff (ds : List ℕ) :
    partitionToTreelikeCddp ds ∈ treelikeCddpLanguage ↔ ds ∈ partitionLanguage := by
  dsimp only [partitionToTreelikeCddp]; by_cases h0 : ds.length = 0
  · rw [dite_eq_left h0, List.eq_nil_of_length_eq_zero h0, knapsackDecision_to_treelikeCddp,
      mem_partitionLanguage_iff]
    exact ⟨fun _ ↦ ⟨[], rfl, by rw [maskedSum_nil, maskedSum_nil]⟩, fun _ ↦ ⟨fun _ ↦ false,
      by simp [Optimization.knapsackWeight_def],
      by simp [Optimization.knapsackValue_def]⟩⟩
  · rw [dite_eq_right h0]; by_cases hev : ds.sum % 2 = 0
    · rw [ite_eq_left hev, knapsackDecision_to_treelikeCddp, mem_partitionLanguage_iff]
      refine ⟨fun ⟨x, hU, hL⟩ ↦ ?_, fun ⟨mask, hmlen, hmeq⟩ ↦ ?_⟩
      · simp only [Optimization.isBinaryKnapsackFeasible_def,
          Optimization.knapsackWeight_def, knapsackValue_nat, Nat.cast_le] at hU hL
        let mask : List Bool := (List.finRange ds.length).map x
        have hmlen : mask.length = ds.length := by simp [mask]
        have hmsum : maskedSum ds mask true = ∑ i : Fin ds.length, if x i then ds[i] else 0 := by
          rw [maskedSum_true_eq_sum_fin ds mask hmlen]; exact sum_congr rfl fun i _ ↦ by simp [mask]
        have hcomp := maskedSum_true_add_false ds mask hmlen; exact ⟨mask, hmlen, by omega⟩
      · let x : Fin ds.length → Bool := fun i ↦ mask.getD i.1 false
        have hmsum := maskedSum_true_eq_sum_fin ds mask hmlen
        have hcomp := maskedSum_true_add_false ds mask hmlen
        have hhalf : (∑ i : Fin ds.length, if x i then ds[i] else 0) = ds.sum / 2 := by
          dsimp only [x]; omega
        exact ⟨x, by rw [Optimization.isBinaryKnapsackFeasible_def,
          Optimization.knapsackWeight_def, hhalf], by rw [knapsackValue_nat, hhalf]⟩
    · rw [ite_eq_right hev, knapsackDecision_to_treelikeCddp, mem_partitionLanguage_iff]
      refine ⟨fun ⟨_, _, hL⟩ ↦ ?_, fun ⟨mask, hmlen, hmeq⟩ ↦ ?_⟩
      · simp only [Optimization.knapsackValue_def, Nat.cast_zero, ite_self,
          sum_const_zero] at hL; norm_num at hL
      · have hcomp := maskedSum_true_add_false ds mask hmlen; omega
/-- Exact soundness and completeness of `partitionToTreelikeCddp` for `cddpLanguage`. -/
theorem partitionToTreelikeCddp_mem_cddpLanguage_iff (ds : List ℕ) :
    partitionToTreelikeCddp ds ∈ cddpLanguage ↔ ds ∈ partitionLanguage := by
  rw [← partitionToTreelikeCddp_mem_iff ds, mem_treelikeCddpLanguage_iff, mem_cddpLanguage_iff,
    and_iff_right (partitionToTreelikeCddp_isTreelike ds)]
private def pairPush (b : Bool) (acc : List Bool) : List Bool :=
  if !b && decide (acc.length = 0) then [] else [true, b] ++ acc
private lemma pairPush_encodeBinaryNat (b : Bool) (q : ℕ) :
    pairPush b ((encodeBinaryNat q).flatMap fun x ↦ [true, x]) =
      (encodeBinaryNat ((if b then 1 else 0) + 2 * q)).flatMap fun x ↦ [true, x] := by
  cases b with
  | true =>
    rw [pairPush]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [encodeBinaryNat_cons_of_pos _ (by omega : 0 < 1 + 2 * q),
      show decide ((1 + 2 * q) % 2 = 1) = true by simp, show (1 + 2 * q) / 2 = q by omega]; rfl
  | false =>
    by_cases hq : q = 0
    · subst hq; simp [pairPush, encodeBinaryNat_zero]
    · have hlen : 0 < (encodeBinaryNat q).length := by
        have := d_lt_two_pow_encodeBinaryNat q
        by_contra hz; rw [Nat.eq_zero_of_not_pos hz] at this; omega
      have hcond : (!false &&
          decide (((encodeBinaryNat q).flatMap fun x ↦ [true, x]).length = 0)) = false := by
        cases he : encodeBinaryNat q with | nil => simp [he] at hlen | cons _ _ => simp
      rw [pairPush, hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeBinaryNat_cons_of_pos _ (by omega : 0 < 0 + 2 * q),
        show decide ((0 + 2 * q) % 2 = 1) = false by simp, show (0 + 2 * q) / 2 = q by simp]; rfl
private lemma ds_sum_eq_wSumBit (ds : List ℕ) :
    ds.sum = (if wSumBit (encodeBinaryNatList ds) (fun _ ↦ true) 0 then 1 else 0) +
      2 * ∑ j ∈ range (2 * (encodeBinaryNatList ds).length),
        if wSumBit (encodeBinaryNatList ds) (fun _ ↦ true) (j + 1) then 2 ^ j else 0 := by
  have haux : ∀ l : List ℕ, (∑ r ∈ range l.length, l.getD r 0) = l.sum := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih =>
      rw [List.length_cons, sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih, List.sum_cons, add_comm]
  have hs := sum_wSumBit_eq ds (fun _ ↦ true)
  simp only [↓reduceIte, haux ds] at hs; rw [sum_range_succ', pow_zero] at hs
  have hmul : (∑ j ∈ range (2 * (encodeBinaryNatList ds).length),
      if wSumBit (encodeBinaryNatList ds) (fun _ ↦ true) (j + 1) then 2 ^ (j + 1) else 0) =
      2 * ∑ j ∈ range (2 * (encodeBinaryNatList ds).length),
        if wSumBit (encodeBinaryNatList ds) (fun _ ↦ true) (j + 1) then 2 ^ j else 0 := by
    rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    cases wSumBit (encodeBinaryNatList ds) (fun _ ↦ true) (j + 1) <;> simp [pow_succ']
  rw [hmul, add_comm] at hs; exact hs.symm
private lemma enc_ds_length (ds : List ℕ) :
    wEntryIdx (encodeBinaryNatList ds) ((encodeBinaryNatList ds).length / 2) = ds.length := by
  induction ds with | nil => simp [encodeBinaryNatList_nil, wEntryIdx] | cons d ds ih =>
    rw [(enc_pair_props d ds).1, ((wEntryBitIdx_cons d ds).2.2 _).1, ih, List.length_cons]
private lemma knapsackGraph_flatMap_eq (n : ℕ) (hn : 0 < n) (g f : Fin n → ℕ) (U L : ℕ) :
    ((knapsackToTreelikeCddp n hn g f U L).graphTokens).flatMap encodeUnaryNat =
      encodeUnaryNat (n + 1) ++ encodeUnaryNat 0 ++ encodeUnaryNat 2 ++
      ((List.range n).flatMap fun _ ↦ encodeUnaryNat 0) ++
      encodeUnaryNat 0 ++ ((List.range n).flatMap fun _ ↦ encodeUnaryNat 1) ++
      ((List.range (n * (n + 1))).flatMap fun _ ↦ encodeUnaryNat 0) := by
  have hnt : (List.finRange (n + 1)).map (fun v : Fin (n + 1) ↦
      (nodeTypeEquivFinThree (if v.1 = 0 then NodeType.and else NodeType.bas)).1) =
      2 :: List.replicate n 0 := by
    rw [List.finRange_succ, List.map_cons, List.map_map]; congr 1
    exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [nodeTypeCode_bas]
  have hadj : (List.finRange (n + 1)).flatMap (fun u : Fin (n + 1) ↦
      (List.finRange (n + 1)).map (fun v : Fin (n + 1) ↦
        if decide (u.1 = 0 ∧ 0 < v.1) then 1 else 0)) =
      0 :: List.replicate n 1 ++ List.replicate (n * (n + 1)) 0 := by
    have hrow0 : (List.finRange (n + 1)).map (fun v : Fin (n + 1) ↦
        if decide ((0 : Fin (n + 1)).1 = 0 ∧ 0 < v.1) then 1 else 0) =
        0 :: List.replicate n 1 := by
      rw [List.finRange_succ, List.map_cons, List.map_map]; congr 1
      exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hrep : ∀ k : ℕ, (List.finRange k).flatMap (fun _ ↦ List.replicate (n + 1) 0) =
        List.replicate (k * (n + 1)) 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, ih,
          ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
    conv_lhs => arg 2; rw [List.finRange_succ]
    rw [List.flatMap_cons, List.flatMap_map, hrow0]; congr 1
    rw [List.flatMap_congr fun u _ ↦ (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
      _ = List.replicate (n + 1) 0), hrep n]
  have hrep_fm : ∀ k a : ℕ, (List.replicate k a).flatMap encodeUnaryNat =
      (List.range k).flatMap fun _ ↦ encodeUnaryNat a := fun k a ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, show k + 1 = 1 + k by omega,
        list_range_add 1 k, List.flatMap_append, List.flatMap_map]; simp
  dsimp only [CddpInstance.graphTokens, knapsackToTreelikeCddp]
  rw [hnt, hadj, List.flatMap_cons, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
    List.flatMap_append, List.flatMap_cons, hrep_fm, hrep_fm, hrep_fm]
  simp only [List.append_assoc]
private lemma encodeBinaryNatList_append (a b : List ℕ) :
    encodeBinaryNatList (a ++ b) = encodeBinaryNatList a ++ encodeBinaryNatList b := by
  simp only [encodeBinaryNatList_def, List.flatMap_append]
private def halfSumStep (q : (List ℕ × ℕ) × List Bool) : List Bool :=
  let W := encodeBinaryNatList q.1.1
  pairPush (wSumBit W (fun _ ↦ true) (2 * W.length - 1 - q.1.2 + 1)) q.2
private lemma computableInPolyTime_encodeHalfSum :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds ↦ (encodeBinaryNat (ds.sum / 2)).flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
  let ea := encodeBinaryNatList
  let enc3 := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hW : ComputableInPolyTime ea (id : List Bool → List Bool) ea :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  have hK := pmul (pconst 2) (computableInPolyTime_length ea)
  have hbitAll := computableInPolyTime_wSumBit hW (pconst true) (fun _ ↦ le_rfl)
  have hstep : ComputableInPolyTime enc3 (id : List Bool → List Bool) halfSumStep :=
    have hds : ComputableInPolyTime enc3 ea (fun q ↦ q.1.1) := pfst.comp pfst
    have hacc : ComputableInPolyTime enc3 (id : List Bool → List Bool) Prod.snd := psnd
    have hb := (hds.prodMk (padd (psub (psub (hds.comp hK) (pconst 1)) (pfst.comp psnd))
      (pconst 1))).comp hbitAll
    have hpair := ((pconst true).prodMk
      (hb.comp computableInPolyTime_list_encodeBool_to_list)).comp computableInPolyTime_list_cons
    (ComputableInPolyTime.ite (hb.not.and (peq (plen hacc) (pconst 0))) (pconst [])
      (papp hpair hacc)).of_eq fun _ ↦ rfl
  have hlen_le : ∀ ds k, (iterUnary halfSumStep (fun _ ↦ []) ds k).length ≤ 2 * k := fun ds k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [iterUnary_succ]; dsimp only [halfSumStep, pairPush]
      split_ifs <;> simp only [List.length_nil, List.length_append, List.length_cons] <;> omega
  have hinv : ∀ ds k, k ≤ 2 * (ea ds).length → iterUnary halfSumStep (fun _ ↦ []) ds k =
      (encodeBinaryNat (∑ j ∈ range k, if wSumBit (ea ds) (fun _ ↦ true)
        (2 * (ea ds).length - k + j + 1) then 2 ^ j else 0)).flatMap fun x ↦ [true, x] :=
    fun ds k ↦ by induction k with | zero => intro _; simp [encodeBinaryNat_zero] | succ k ih =>
      intro hk; rw [iterUnary_succ, ih (by omega)]; dsimp only [halfSumStep]
      set s := 2 * (ea ds).length - (k + 1)
      rw [show 2 * (encodeBinaryNatList ds).length - 1 - k = s by dsimp [ea, s]; omega,
        show 2 * (ea ds).length - k = s + 1 by omega, pairPush_encodeBinaryNat]
      congr 2; rw [sum_range_succ', pow_zero, add_comm]; congr 1; rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by
        rw [show s + 1 + j + 1 = s + (j + 1) + 1 by omega]
        cases wSumBit (ea ds) (fun _ ↦ true) (s + (j + 1) + 1) <;> simp [pow_succ']
  have hiter := hK.iterate_unary (pconst []) hstep (Polynomial.C 4 * Polynomial.X) fun ds k hk ↦ by
    have := hlen_le ds k; simp; omega
  refine (papp hiter (pconst [false, false])).of_eq fun ds ↦ ?_
  rw [hinv ds (2 * (ea ds).length) le_rfl]; have hsplit := ds_sum_eq_wSumBit ds
  rw [show (∑ j ∈ range (2 * (ea ds).length), if wSumBit (ea ds) (fun _ ↦ true)
      (2 * (ea ds).length - 2 * (ea ds).length + j + 1) then 2 ^ j else 0) = ds.sum / 2 by
    simp only [Nat.sub_self, zero_add]; dsimp only [ea]
    cases hw : wSumBit (encodeBinaryNatList ds) (fun _ ↦ true) 0 <;> rw [hw] at hsplit <;>
      simp only [↓reduceIte, Bool.false_eq_true] at hsplit <;> omega]
/-- `partitionToTreelikeCddp` is computable in polynomial time from `encodeBinaryNatList` to
`encodeCddp`. -/
theorem computableInPolyTime_partitionToTreelikeCddp :
    ComputableInPolyTime encodeBinaryNatList encodeCddp partitionToTreelikeCddp := by
  let ea := encodeBinaryNatList
  have hW : ComputableInPolyTime ea (id : List Bool → List Bool) ea :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  have hlen : ComputableInPolyTime ea unaryUnit List.length :=
    ((pdiv (computableInPolyTime_length ea) (pconst 2)).count_lt
      (pgetD (pfst.comp hW) (pmul (pconst 2) psnd)).not).of_eq enc_ds_length
  have hbitAll := computableInPolyTime_wSumBit hW (pconst true) (fun _ ↦ le_rfl)
  have heven := (((computableInPolyTime_id ea).prodMk (pconst 0)).comp hbitAll).not
  have hencH := computableInPolyTime_encodeHalfSum
  have hG_good := papp (papp (papp (papp (papp (papp
      ((hlen.comp computableInPolyTime_succ_unary).comp computableInPolyTime_encodeUnaryNat)
      (pconst (encodeUnaryNat 0))) (pconst (encodeUnaryNat 2)))
      (hlen.build_flatMap_bool (pconst (encodeUnaryNat 0))))
      (pconst (encodeUnaryNat 0))) (hlen.build_flatMap_bool (pconst (encodeUnaryNat 1))))
    ((pmul hlen (hlen.comp computableInPolyTime_succ_unary)).build_flatMap_bool
      (pconst (encodeUnaryNat 0)))
  have hW_good := papp (papp (papp (papp (papp hencH hencH) (pconst [false, false])) hW)
      (pconst [false, false])) hW
  let Isat := knapsackToTreelikeCddp 1 Nat.one_pos (fun _ ↦ 0) (fun _ ↦ 0) 0 0
  let Ibad := knapsackToTreelikeCddp 1 Nat.one_pos (fun _ ↦ 1) (fun _ ↦ 0) 0 1
  have hG_all := ComputableInPolyTime.ite (peq hlen (pconst 0))
    (pconst ((Isat.graphTokens).flatMap encodeUnaryNat))
    (ComputableInPolyTime.ite heven hG_good (pconst ((Ibad.graphTokens).flatMap encodeUnaryNat)))
  have hW_all := ComputableInPolyTime.ite (peq hlen (pconst 0))
    (pconst (encodeBinaryNatList Isat.weightList))
    (ComputableInPolyTime.ite heven hW_good (pconst (encodeBinaryNatList Ibad.weightList)))
  refine ((hG_all.prodMk hW_all).comp ((computableInPolyTime_id
      (id : List (Bool ⊕ Bool) → _)).reencode fun _ ↦ rfl)).of_encode_eq fun ds ↦ ?_
  dsimp only [Function.comp_apply]
  have hev_eq : (!(wSumBit (ea ds) (fun _ ↦ true) 0)) = decide (ds.sum % 2 = 0) := by
    have hsplit := ds_sum_eq_wSumBit ds; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    cases hw : wSumBit (encodeBinaryNatList ds) (fun _ ↦ true) 0 <;> rw [hw] at hsplit <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsplit <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, true_iff, false_iff] <;> omega
  dsimp only [partitionToTreelikeCddp]; by_cases h0 : ds.length = 0
  · rw [dite_eq_left h0, encodeCddp_def]; simp only [decide_eq_true h0, ↓reduceIte]; rfl
  · rw [dite_eq_right h0]
    simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, id_eq, hev_eq]
    by_cases hev : ds.sum % 2 = 0
    · rw [ite_eq_left hev, encodeCddp_def]; simp only [decide_eq_true hev, ↓reduceIte]
      let g : Fin ds.length → ℕ := fun i ↦ ds[i]; let K :=
        knapsackToTreelikeCddp ds.length (Nat.pos_of_ne_zero h0) g g (ds.sum / 2) (ds.sum / 2)
      have hcd_map : (List.finRange (ds.length + 1)).map (fun v : Fin (ds.length + 1) ↦
          if h : 0 < v.1 then g ⟨v.1 - 1, by omega⟩ else 0) = 0 :: ds := by
        rw [List.finRange_succ, List.map_cons, List.map_map]; congr 1
        exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [g]; rfl
      have hwt : encodeBinaryNatList K.weightList =
          ((encodeBinaryNat (ds.sum / 2)).flatMap (fun b ↦ [true, b]) ++ [false, false]) ++
            ((encodeBinaryNat (ds.sum / 2)).flatMap (fun b ↦ [true, b]) ++ [false, false]) ++
            [false, false] ++ ea ds ++ [false, false] ++ ea ds := by
        rw [show K.weightList = (ds.sum / 2) :: (ds.sum / 2) :: ((0 :: ds) ++ (0 :: ds)) by
            dsimp only [CddpInstance.weightList, K, knapsackToTreelikeCddp]; rw [hcd_map],
          encodeBinaryNatList_cons, encodeBinaryNatList_cons, encodeBinaryNatList_append,
          encodeBinaryNatList_cons, encodeBinaryNat_zero]
        simp only [ea, List.flatMap_nil, List.nil_append, List.append_assoc]
      exact congrArg (encodeProdList id id) (Prod.ext (knapsackGraph_flatMap_eq _ _ _ _ _ _) hwt)
    · rw [ite_eq_right hev, encodeCddp_def]
      simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte]; rfl
/-- Polynomial-time many-one reduction `partitionLanguage ≤_m^p treelikeCddpLanguage`. -/
theorem polyTimeManyOneReducible_partition_treelikeCddp :
    PolyTimeManyOneReducible
      encodeBinaryNatList encodeCddp partitionLanguage treelikeCddpLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨partitionToTreelikeCddp,
    computableInPolyTime_partitionToTreelikeCddp,
    fun ds ↦ (partitionToTreelikeCddp_mem_iff ds).symm⟩
/-- Polynomial-time many-one reduction `partitionLanguage ≤_m^p cddpLanguage`. -/
theorem polyTimeManyOneReducible_partition_cddp :
    PolyTimeManyOneReducible encodeBinaryNatList encodeCddp partitionLanguage cddpLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨partitionToTreelikeCddp,
    computableInPolyTime_partitionToTreelikeCddp,
    fun ds ↦ (partitionToTreelikeCddp_mem_cddpLanguage_iff ds).symm⟩
/-- Unconditional $\mathrm{NP}$-completeness of `treelikeCddpLanguage` under `encodeCddp`. -/
theorem treelikeCddpLanguage_isNPComplete : IsNPComplete encodeCddp treelikeCddpLanguage :=
  IsNPComplete.of_threeSAT_reducible treelikeCddpLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_partition.trans
      polyTimeManyOneReducible_partition_treelikeCddp)
/-- Unconditional $\mathrm{NP}$-completeness of `cddpLanguage` under `encodeCddp`. -/
theorem cddpLanguage_isNPComplete : IsNPComplete encodeCddp cddpLanguage :=
  IsNPComplete.of_threeSAT_reducible cddpLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_partition.trans polyTimeManyOneReducible_partition_cddp)
/-- Concrete non-vacuity separation witness for `treelikeCddpLanguage` and `cddpLanguage`:
`partitionToTreelikeCddp [5, 5, 2, 2]` is a treelike satisfiable `CDDP` instance whereas
`partitionToTreelikeCddp [4, 3, 3]` is treelike yet unsatisfiable even in `cddpLanguage`. -/
theorem cddpLanguage_witness_separation :
    partitionToTreelikeCddp [5, 5, 2, 2] ∈ treelikeCddpLanguage ∧
    partitionToTreelikeCddp [4, 3, 3] ∉ cddpLanguage :=
  ⟨(partitionToTreelikeCddp_mem_iff [5, 5, 2, 2]).mpr ((mem_posPartitionLanguage_iff
      [5, 5, 2, 2]).mp threeSAT_partition_witness_separation.2.1).2.2,
    fun h ↦ threeSAT_partition_witness_separation.2.2
      ((partitionToTreelikeCddp_mem_cddpLanguage_iff [4, 3, 3]).mp h)⟩
end CddpDecision
end Papers.arxiv_2304_05812
