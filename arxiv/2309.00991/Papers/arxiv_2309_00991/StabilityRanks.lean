module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00991.Defs

import all Papers.arxiv_2309_00991.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Stability Ranks, Ultraproduct Saturation, and Leading-Monomial Arithmetic (`arXiv:2309.00991v1`)

General stability-theoretic rank inequalities, countable-language ultraproduct
$\aleph_1$-saturation, and lexicographic leading-monomial / Hessenberg ordinal arithmetic for
Darío García & Melissa Robles, *"Pseudofiniteness and measurability of the everywhere infinite
forest"*, *Journal of Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172`
(`arXiv:2309.00991v1`), verified under standard Lean axioms:

* **Section 1**: Boolean-algebra $k$-inconsistency pigeonhole lemma, strict decrease of ordinal
  Morley rank under dividing and forking in $\kappa$-saturated structures, base-set restriction of
  `SURankGe`, and the inequality $\mathrm{SU}(p) \le \mathrm{RM}(p)$ for complete types over small
  parameter sets.
* **Section 2**: Type-realization compactness and minimal-formula characterizations for
  `Formula.OrdMorleyRankGeIn` and `Formula.HasOrdMorleyRankIn`, together with upward monotonicity
  of `SURankGe` along elementary embeddings.
* **Section 3**: $\aleph_1$-saturation (`IsTypeSaturated` and `IsLambdaSaturated`) of
  non-principal `ℕ`-ultraproducts in countable languages, specialized to `Language.graph` and
  `distLang`.
* **Section 4**: Lexicographic leading-monomial arithmetic for `leadingPairDeg`, `leadingExpLex`,
  `leadingCoeffLex`, and `leadingMonomialLex` in $\mathbb{Z}[t_1, t_2]$, together with the
  strictly monotone Hessenberg ordinal bridge `pairDegToOrdinal`.

## Main declarations

- `ordMorleyRankGe_succ_of_kInconsistent`, `ordMorleyRankGeIn_succ_of_dividesOver`,
  `ordMorleyRankGeIn_succ_of_forksOver`, `SURankGe.restrict_base`, `ordMorleyRankGeIn_of_suRankGe`,
  `suRank_le_ordMorleyRank`, `hasSURank_and_hasTypeOrdMorleyRank_of_bounds`
- `ordMorleyRankGeIn_iff_exists_type`, `hasOrdMorleyRankIn_iff_exists_max_type`,
  `exists_minimal_formula_of_hasTypeOrdMorleyRank`, `mapCompleteTypeElementary`,
  `SURankGe.mono_elementary`, `SURankGe.mono_elementary_typeOf`
- `isTypeSaturated_ultraproduct_aleph1_of_cofinite`,
  `isLambdaSaturated_ultraproduct_aleph1_of_cofinite`,
  `isTypeSaturated_ultraproduct_graph_aleph1_of_cofinite`,
  `isTypeSaturated_ultraproduct_distLang_aleph1_of_cofinite`
- `leadingPairDeg_zero`, `leadingCoeffLex_zero`, `leadingExpLex_mem_support`,
  `leadingPairDeg_eq_iff`, `leadingPairDeg_avoidBranchPoly`,
  `leadingPairDeg_X_zero_sub_of_degreeOf_zero_eq_zero`, `leadingPairDeg_mul`,
  `leadingPairDeg_sum_of_leadingCoeffLex_pos`, `pairDegToOrdinal`, `strictMono_pairDegToOrdinal`,
  `pairDegToOrdinal_add`

## Source correspondence

- `main.tex` (`arXiv:2309.00991v1`):
  - §3.2 Fact 3.8 `\label{SU-leq-RM}` (`L824–844`): `ordMorleyRankGe_succ_of_kInconsistent`,
    `ordMorleyRankGeIn_succ_of_dividesOver`, `ordMorleyRankGeIn_succ_of_forksOver`,
    `ordMorleyRankGeIn_of_suRankGe`, `suRank_le_ordMorleyRank`
  - §4–6 ultraproduct $\aleph_1$-saturation: `isTypeSaturated_ultraproduct_aleph1_of_cofinite`,
    `isLambdaSaturated_ultraproduct_aleph1_of_cofinite`
  - §6 Def (`L1251–1254`): `leadingPairDeg_eq_iff`, `leadingPairDeg_mul`,
    `leadingPairDeg_sum_of_leadingCoeffLex_pos`, `pairDegToOrdinal`, `pairDegToOrdinal_add`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u v w w' uO

/-! ## Section 1: Dividing, Forking, and the Inequality $\mathrm{SU}(p) \le \mathrm{RM}(p)$ -/

/-- Unfolding lemma for `IsForkingTypeExtension`. -/
theorem isForkingTypeExtension_def {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {α : Type*} {A B : Set M} (hAB : A ⊆ B)
    (p : (L[[A]].completeTheory M).CompleteType α)
    (q : (L[[B]].completeTheory M).CompleteType α) :
    IsForkingTypeExtension M hAB p q =
      ((∀ ψ : L[[A]].Formula α, Formula.equivSentence ψ ∈ p →
        Formula.equivSentence ((L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula ψ) ∈ q) ∧
      ∃ χ : L[[B]].Formula α, Formula.equivSentence χ ∈ q ∧ (χ.toAmbient).ForksOver A) := by
  rfl

@[simp]
theorem isForkingTypeExtension_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} {A B : Set M} {hAB : A ⊆ B}
    {p : (L[[A]].completeTheory M).CompleteType α}
    {q : (L[[B]].completeTheory M).CompleteType α} :
    IsForkingTypeExtension M hAB p q ↔
      (∀ ψ : L[[A]].Formula α, Formula.equivSentence ψ ∈ p →
        Formula.equivSentence ((L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula ψ) ∈ q) ∧
      ∃ χ : L[[B]].Formula α, Formula.equivSentence χ ∈ q ∧ (χ.toAmbient).ForksOver A := by
  exact Iff.rfl

private lemma finset_inf_inf_const {B : Type*} [SemilatticeInf B] [OrderTop B]
    {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) (f : ι → B) (c : B) :
    J.inf (fun i ↦ f i ⊓ c) = J.inf f ⊓ c := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s has hs ih =>
    rw [Finset.inf_cons, Finset.inf_cons, ih]
    calc (f a ⊓ c) ⊓ (s.inf f ⊓ c) = f a ⊓ (s.inf f ⊓ (c ⊓ c)) := by ac_rfl
      _ = (f a ⊓ s.inf f) ⊓ c := by rw [inf_idem, inf_assoc]

private lemma inf_finset_sup_eq {B : Type*} [DistribLattice B] [OrderBot B]
    {ι : Type*} (x : B) (s : Finset ι) (f : ι → B) :
    x ⊓ s.sup f = s.sup (fun i ↦ x ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

private lemma strictMono_from_infinite_nat {G : Set ℕ} (hG : G.Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n : ℕ, g n ∈ G := by
  classical
  let step : ℕ → ℕ := fun x ↦ Classical.choose (hG.exists_gt x)
  let g : ℕ → ℕ := Nat.rec (Classical.choose hG.nonempty) (fun _ prev ↦ step prev)
  refine ⟨g, strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hG.exists_gt (g n))).2,
    fun n ↦ ?_⟩
  cases n with
  | zero => exact Classical.choose_spec hG.nonempty
  | succ m => exact (Classical.choose_spec (hG.exists_gt (g m))).1

/-- **Boolean-algebra $k$-inconsistency pigeonhole lemma**: if a sequence `y : ℕ → B` below `x`
has every term of ordinal Morley rank at least `γ` and every `k`-element intersection (`1 ≤ k`)
equal to `⊥`, then `x` has ordinal Morley rank at least `γ + 1`. -/
theorem ordMorleyRankGe_succ_of_kInconsistent {B : Type*} [BooleanAlgebra B]
    {γ : Ordinal.{uO}} {x : B} {y : ℕ → B} {k : ℕ} (hk : 1 ≤ k) (hle : ∀ i : ℕ, y i ≤ x)
    (hrank : ∀ i : ℕ, BooleanAlgebra.OrdMorleyRankGe γ (y i))
    (hinc : ∀ J : Finset ℕ, J.card = k → J.inf y = ⊥) :
    BooleanAlgebra.OrdMorleyRankGe (γ + 1) x := by
  induction k, hk using Nat.le_induction generalizing x y with
  | base =>
    have hy0 : y 0 = ⊥ := by simpa using hinc {0} rfl
    exact False.elim (BooleanAlgebra.not_ordMorleyRankGe_bot γ (hy0 ▸ hrank 0))
  | succ k hk ih =>
    by_contra hnot
    let goodChain (r : ℕ) : Prop := ∃ idx : Fin r → ℕ, StrictMono idx ∧ ∀ a : Fin r,
      BooleanAlgebra.OrdMorleyRankGe γ
        (y (idx a) \ (Finset.univ.filter (· < a)).sup (fun b ↦ y (idx b)))
    have hnot_all : ¬ ∀ m : ℕ, goodChain m := fun hall ↦
      hnot <| BooleanAlgebra.ordMorleyRankGe_succ_iff.mpr fun m ↦ by
        obtain ⟨idx, -, hidx⟩ := hall m
        refine ⟨fun a ↦ y (idx a) \ (Finset.univ.filter (· < a)).sup (fun b ↦ y (idx b)),
          fun a b hab ↦ ?_, fun a ↦ ⟨sdiff_le.trans (hle (idx a)), hidx a⟩⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact disjoint_sdiff_self_right.mono_left <| sdiff_le.trans <|
            Finset.le_sup (f := fun c ↦ y (idx c)) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
        · exact (disjoint_sdiff_self_right.mono_left <| sdiff_le.trans <| Finset.le_sup
            (f := fun c ↦ y (idx c)) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩)).symm
    have hg0 : goodChain 0 := ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
    have hg1 : goodChain 1 := ⟨fun _ ↦ 0,
      fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne, fun a ↦ by
        have hfilt : (Finset.univ.filter (· < a) : Finset (Fin 1)) = ∅ := by
          ext b; simp [Subsingleton.elim b a]
        rw [hfilt, Finset.sup_empty, sdiff_bot]; exact hrank 0⟩
    have hex_stop : ∃ t : ℕ, 1 ≤ t ∧ goodChain t ∧ ¬ goodChain (t + 1) := by
      by_contra hno_stop; push Not at hno_stop; refine hnot_all fun m ↦ ?_
      induction m with
      | zero => exact hg0
      | succ n ihn => cases n with
        | zero => exact hg1
        | succ n' => exact hno_stop (n' + 1) (Nat.succ_le_succ (Nat.zero_le n')) ihn
    obtain ⟨t, -, ⟨idx, hmono, hidx⟩, hnot_succ⟩ := hex_stop
    let M₀ : ℕ := Finset.univ.sup idx
    let S : B := Finset.univ.sup (fun s : Fin t ↦ y (idx s))
    have hnot_diff : ∀ j : ℕ, M₀ < j → ¬ BooleanAlgebra.OrdMorleyRankGe γ (y j \ S) := by
      intro j hj hdiff
      let idx' : Fin (t + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) idx j
      refine hnot_succ ⟨idx', fun a b ↦ ?_, fun a ↦ ?_⟩
      · refine Fin.lastCases (fun hab ↦ absurd hab (not_lt_of_ge (Fin.le_last b))) (fun a₀ ↦ ?_) a
        refine Fin.lastCases (fun _ ↦ ?_) (fun b₀ hab ↦ ?_) b
        · simpa [idx', Fin.snoc_castSucc, Fin.snoc_last] using
            (Finset.le_sup (f := idx) (Finset.mem_univ a₀)).trans_lt hj
        · simpa [idx', Fin.snoc_castSucc] using hmono (Fin.castSucc_lt_castSucc_iff.mp hab)
      · refine Fin.lastCases ?_ (fun s ↦ ?_) a
        · have hsup_eq :
              (Finset.univ.filter (· < Fin.last t)).sup (fun b ↦ y (idx' b)) = S := by
            refine le_antisymm (Finset.sup_le fun b hb ↦ ?_) (Finset.sup_le fun s _ ↦ ?_)
            · have hblt : b < Fin.last t := (Finset.mem_filter.mp hb).2
              have hb_eq : idx' b = idx (b.castPred hblt.ne) := by
                conv_lhs => rw [← Fin.castSucc_castPred b hblt.ne]
                exact Fin.snoc_castSucc _ _ _
              rw [hb_eq]
              exact Finset.le_sup (f := fun s : Fin t ↦ y (idx s))
                (Finset.mem_univ (b.castPred hblt.ne))
            · have hmem : Fin.castSucc s ∈ Finset.univ.filter (· < Fin.last t) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last s⟩
              have hs_eq : y (idx s) = y (idx' (Fin.castSucc s)) := by simp [idx']
              rw [hs_eq]; exact Finset.le_sup (f := fun b ↦ y (idx' b)) hmem
          simpa [idx', Fin.snoc_last, hsup_eq] using hdiff
        · have hsup_eq :
              (Finset.univ.filter (· < Fin.castSucc s)).sup (fun b ↦ y (idx' b)) =
                (Finset.univ.filter (· < s)).sup (fun b ↦ y (idx b)) := by
            refine le_antisymm (Finset.sup_le fun b hb ↦ ?_) (Finset.sup_le fun u hu ↦ ?_)
            · have hblt : b < Fin.castSucc s := (Finset.mem_filter.mp hb).2
              have hblast : b < Fin.last t := hblt.trans_le (Fin.le_last _)
              let u : Fin t := b.castPred hblast.ne
              have hb_eq : b = Fin.castSucc u := (Fin.castSucc_castPred b hblast.ne).symm
              have hult : u < s := Fin.castSucc_lt_castSucc_iff.mp (hb_eq ▸ hblt)
              have hmem : u ∈ Finset.univ.filter (· < s) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ u, hult⟩
              rw [hb_eq]; dsimp only [idx']; rw [Fin.snoc_castSucc]
              exact Finset.le_sup (f := fun c ↦ y (idx c)) hmem
            · have hmem : Fin.castSucc u ∈ Finset.univ.filter (· < Fin.castSucc s) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hu).2⟩
              have hu_eq : y (idx u) = y (idx' (Fin.castSucc u)) := by simp [idx']
              rw [hu_eq]; exact Finset.le_sup (f := fun b ↦ y (idx' b)) hmem
          simpa [idx', Fin.snoc_castSucc, hsup_eq] using hidx s
    have hex_s : ∀ j : ℕ, M₀ < j →
        ∃ s : Fin t, BooleanAlgebra.OrdMorleyRankGe γ (y j ⊓ y (idx s)) := by
      intro j hj
      have hdecomp : y j = (y j \ S) ⊔ (y j ⊓ S) := by
        rw [_root_.sdiff_eq, ← inf_sup_left, compl_sup_eq_top, inf_top_eq]
      have hrank_j := hrank j; rw [hdecomp, BooleanAlgebra.ordMorleyRankGe_sup_iff] at hrank_j
      have hinfS := hrank_j.resolve_left (hnot_diff j hj)
      rw [inf_finset_sup_eq, BooleanAlgebra.ordMorleyRankGe_finset_sup_iff] at hinfS
      obtain ⟨s, -, hs⟩ := hinfS; exact ⟨s, hs⟩
    let D := {j : ℕ // M₀ < j}
    have _ : Infinite D := Infinite.of_injective (fun n : ℕ ↦ (⟨M₀ + 1 + n, by omega⟩ : D))
      fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega
    let chooseS : D → Fin t := fun d ↦ Classical.choose (hex_s d.1 d.2)
    obtain ⟨s₀, hs₀_inf⟩ := Finite.exists_infinite_fiber chooseS
    obtain ⟨g, hg_mono, hg_mem⟩ := strictMono_from_infinite_nat
      ((Set.infinite_coe_iff.mp hs₀_inf).image Subtype.val_injective.injOn)
    have hg_prop : ∀ n : ℕ, idx s₀ < g n ∧
        BooleanAlgebra.OrdMorleyRankGe γ (y (g n) ⊓ y (idx s₀)) := fun n ↦ by
      rcases hg_mem n with ⟨d, hd, hdg⟩
      have hd_eq : chooseS d = s₀ := by simpa using hd
      rw [← hdg]
      exact ⟨(Finset.le_sup (f := idx) (Finset.mem_univ s₀)).trans_lt d.2,
        hd_eq ▸ Classical.choose_spec (hex_s d.1 d.2)⟩
    refine hnot ((ih (fun _ ↦ inf_le_right) (fun n ↦ (hg_prop n).2) fun J hJ ↦ ?_).mono
      (hle (idx s₀)))
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    let J' : Finset ℕ := insert (idx s₀) (J.image g)
    have hnotMem : idx s₀ ∉ J.image g := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨n, -, hn⟩; exact (hg_prop n).1.ne hn.symm
    have hJ'card : J'.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnotMem,
        Finset.card_image_of_injective J hg_mono.injective, hJ]
    rw [finset_inf_inf_const hJne (fun n ↦ y (g n)) (y (idx s₀)), inf_comm]
    change y (idx s₀) ⊓ J.inf (y ∘ g) = ⊥
    rw [← Finset.inf_image, ← Finset.inf_insert, hinc J' hJ'card]

private lemma sameTupleTypeOver_sum_const {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {γ₀ β : Type*} (c : γ₀ → ↥A) {b₁ b₂ : β → M}
    (htp : L.SameTupleTypeOver A b₁ b₂) :
    L.SameTupleTypeOver A (Sum.elim (Subtype.val ∘ c) b₁) (Sum.elim (Subtype.val ∘ c) b₂) := by
  rw [sameTupleTypeOver_iff]; intro ψ
  let f : ↥A ⊕ (γ₀ ⊕ β) → ↥A ⊕ β := Sum.elim Sum.inl (Sum.elim (fun i ↦ Sum.inl (c i)) Sum.inr)
  let ψ' : L[[A]].Formula β :=
    BoundedFormula.constantsVarsEquiv.symm (Formula.relabel f (BoundedFormula.constantsVarsEquiv ψ))
  have hreal : ∀ w : β → M, ψ.Realize (Sum.elim (Subtype.val ∘ c) w) ↔ ψ'.Realize w := fun w ↦ by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.Realize,
      ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [ψ']
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, ← Formula.Realize,
      Formula.realize_relabel]
    exact Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv ψ))
      (by ext (_ | (_ | _)) <;> rfl))
  exact (hreal b₁).trans ((sameTupleTypeOver_iff.mp htp ψ').trans (hreal b₂).symm)

/-- **Dividing decreases ordinal Morley rank in $\kappa$-saturated models**: if `φ(x; y)` divides
over `A` (`#A < κ`, `ℵ₀ ≤ κ`) at `b` and `θ(x) ∧ φ(x; b)` (`θ` over `A`) has ordinal Morley rank
at least `γ`, then `θ(x)` has ordinal Morley rank at least `γ + 1`. -/
theorem ordMorleyRankGeIn_succ_of_dividesOver {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ)
    {α : Type*} [Finite α] {β : Type*} [Finite β] {φ : L.Formula (α ⊕ β)} {b : β → M}
    (hdiv : φ.DividesOver M A b) (θ : L[[A]].Formula α) {γ : Ordinal.{uO}}
    (hrank : (θ.toAmbient ⊓ φ.instParam b).OrdMorleyRankGeIn M γ) :
    (θ.toAmbient).OrdMorleyRankGeIn M (γ + 1) := by
  classical
  rcases Formula.dividesOver_iff.mp hdiv with ⟨k, hk2, seq, htp, hinc⟩
  let S : Finset ↥A :=
    (BoundedFormula.constantsVarsEquiv θ).freeVarFinset.biUnion (Sum.elim ({·}) fun _ ↦ ∅)
  let idx : ↥(BoundedFormula.constantsVarsEquiv θ).freeVarFinset → α ⊕ ↥S := fun z ↦ match z with
    | ⟨Sum.inl x, hx⟩ =>
      Sum.inr ⟨x, Finset.mem_biUnion.mpr ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩⟩
    | ⟨Sum.inr u, _⟩ => Sum.inl u
  let θL : L.Formula (α ⊕ ↥S) := (BoundedFormula.constantsVarsEquiv θ).restrictFreeVar idx
  let cS : ↥S → ↥A := Subtype.val
  have hθL : ∀ a : α → M,
      (θL.instParam (Subtype.val ∘ cS)).Realize a ↔ θ.toAmbient.Realize a := fun a ↦ by
    rw [Formula.realize_instParam, Formula.realize_toAmbient, Formula.Realize, Formula.Realize]
    exact (BoundedFormula.realize_restrictFreeVar (φ := BoundedFormula.constantsVarsEquiv θ)
      (f := idx) (v := Sum.elim a (Subtype.val ∘ cS)) (xs := (default : Fin 0 → M))
      (Sum.elim Subtype.val a) fun z ↦ by rcases z with ⟨_ | _, _⟩ <;> rfl).trans
      (BoundedFormula.realize_constantsVarsEquiv (φ := θ) (v := a) (xs := (default : Fin 0 → M)))
  let Φ : L.Formula (α ⊕ (↥S ⊕ β)) :=
    θL.relabel (Sum.map id Sum.inl) ⊓ φ.relabel (Sum.map id Sum.inr)
  have hΦ : ∀ (w : β → M) (a : α → M), (Φ.instParam (Sum.elim (Subtype.val ∘ cS) w)).Realize a ↔
      (θ.toAmbient ⊓ φ.instParam w).Realize a := fun w a ↦ by
    simp only [Φ, Formula.realize_instParam, Formula.realize_inf, Formula.realize_relabel, ← hθL a]
    exact and_congr (Eq.to_iff (congrArg θL.Realize (by ext (_ | _) <;> rfl)))
      (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)))
  have hrank_b : (Φ.instParam (Sum.elim (Subtype.val ∘ cS) b)).OrdMorleyRankGeIn M γ :=
    (Formula.OrdMorleyRankGeIn.congr (hΦ b)).mpr hrank
  have hrank_seq : ∀ i : ℕ, (θ.toAmbient ⊓ φ.instParam (seq i)).OrdMorleyRankGeIn M γ := fun i ↦
    (Formula.OrdMorleyRankGeIn.congr (hΦ (seq i))).mp
      ((Formula.ordMorleyRankGeIn_instParam_iff_of_sameTupleTypeOver
        hM hκ hA (sameTupleTypeOver_sum_const cS (htp i)) Φ γ).mpr hrank_b)
  rw [Formula.ordMorleyRankGeIn_iff]
  refine ordMorleyRankGe_succ_of_kInconsistent (k := k)
    (y := fun i ↦ (θ.toAmbient ⊓ φ.instParam (seq i)).toDefinableSet M) (by omega)
    (fun i ↦ by rw [Formula.toDefinableSet_inf]; exact inf_le_left)
    (fun i ↦ Formula.ordMorleyRankGeIn_iff.mp (hrank_seq i)) fun J hJ ↦ ?_
  rw [← Formula.toDefinableSet_bot, SetLike.ext_iff]; intro a
  simp only [Formula.mem_toDefinableSet_iff, Formula.realize_bot, iff_false]; intro ha
  refine Formula.isKInconsistentIn_iff.mp hinc J hJ ⟨a, fun i hi ↦ ?_⟩
  have hai := IsConcreteLE.le_iff.mp (Finset.inf_le hi) ha
  rw [Formula.mem_toDefinableSet_iff, Formula.realize_inf, Formula.realize_instParam] at hai
  exact hai.2

/-- **Forking decreases ordinal Morley rank in $\kappa$-saturated models**: if `χ(x)` forks over
`A` (`#A < κ`, `ℵ₀ ≤ κ`) and `θ(x) ∧ χ(x)` (`θ` over `A`) has ordinal Morley rank at least `γ`,
then `θ(x)` has ordinal Morley rank at least `γ + 1`. -/
theorem ordMorleyRankGeIn_succ_of_forksOver {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ)
    {α : Type*} [Finite α] (θ : L[[A]].Formula α) {χ : L[[M]].Formula α}
    (hfork : χ.ForksOver A) {γ : Ordinal.{uO}}
    (hrank : (θ.toAmbient ⊓ χ).OrdMorleyRankGeIn M γ) :
    (θ.toAmbient).OrdMorleyRankGeIn M (γ + 1) := by
  rcases Formula.forksOver_iff.mp hfork with ⟨D, hD, hcov⟩
  let f : Fin D.length → L[[M]].Formula α :=
    fun idx ↦ θ.toAmbient ⊓ (D[idx]).2.1.instParam (D[idx]).2.2
  have himp : ∀ a : α → M, (θ.toAmbient ⊓ χ).Realize a → (Formula.iSup f).Realize a := fun a ha ↦ by
    rw [Formula.realize_inf] at ha
    obtain ⟨item, hmem, hreal⟩ := hcov a ha.2
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    exact Formula.realize_iSup.mpr ⟨⟨idx, hidx⟩,
      Formula.realize_inf.mpr ⟨ha.1, (Formula.realize_instParam _ _).mpr hreal⟩⟩
  have hsup := Formula.OrdMorleyRankGeIn.of_imp himp hrank
  rw [Formula.ordMorleyRankGeIn_iSup_iff] at hsup; obtain ⟨idx, hidx_rank⟩ := hsup
  exact ordMorleyRankGeIn_succ_of_dividesOver hM hκ hA
    (hD (D[idx]) (List.getElem_mem idx.2)) θ hidx_rank

private lemma completeType_inf_mem {L' : Language.{u, v}} {M : Type w} [L'.Structure M]
    {α : Type*} (p : (L'.completeTheory M).CompleteType α) {ψ₁ ψ₂ : L'.Formula α}
    (h₁ : Formula.equivSentence ψ₁ ∈ p) (h₂ : Formula.equivSentence ψ₂ ∈ p) :
    Formula.equivSentence (ψ₁ ⊓ ψ₂) ∈ p := by
  obtain ⟨N, aN, haN⟩ := (L'.completeTheory M).exists_modelType_is_realized_in p
  rw [← haN, Theory.CompleteType.formula_mem_typeOf, Formula.realize_inf]
  exact ⟨by rwa [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN],
    by rwa [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN]⟩

private lemma completeType_mem_of_imp_realize_finite {L' : Language.{u, v}} {M : Type w}
    [L'.Structure M] {α : Type*} [Finite α] (p : (L'.completeTheory M).CompleteType α)
    {ψ₁ ψ₂ : L'.Formula α} (himp : ∀ a : α → M, ψ₁.Realize a → ψ₂.Realize a)
    (h₁ : Formula.equivSentence ψ₁ ∈ p) : Formula.equivSentence ψ₂ ∈ p := by
  let σ : L'.Sentence := Formula.iAlls α (Formula.relabel Sum.inr (ψ₁.imp ψ₂))
  have hM : M ⊨ σ := by
    rw [Sentence.Realize, Formula.realize_iAlls]; intro a
    rw [Formula.realize_relabel, Formula.realize_imp]; exact himp _
  obtain ⟨N, aN, haN⟩ := (L'.completeTheory M).exists_modelType_is_realized_in p
  have hN := (Formula.realize_iAlls.mp (N.is_model.realize_of_mem σ hM)) aN
  rw [Formula.realize_relabel, Formula.realize_imp] at hN
  have haN₁ : ψ₁.Realize aN := by
    rwa [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN]
  rw [← haN, Theory.CompleteType.formula_mem_typeOf]; exact hN haN₁

private lemma lhomWithConstantsMap_comp_local {L : Language.{u, v}} {γ δ ε : Type*}
    (g : δ → ε) (f : γ → δ) :
    (L.lhomWithConstantsMap g).comp (L.lhomWithConstantsMap f) =
      L.lhomWithConstantsMap (g ∘ f) := by
  ext (_ | _) (_ | c) <;> first | rfl | exact isEmptyElim c

private lemma reduct_models_completeTheory_inclusion {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {B₀ B : Set M} (hB₀B : B₀ ⊆ B)
    (N : (L[[B]].completeTheory M).ModelType) :
    @Theory.Model L[[B₀]] N ((L.lhomWithConstantsMap (Set.inclusion hB₀B)).reduct N)
      (L[[B₀]].completeTheory M) := by
  let g : L[[B₀]] →ᴸ L[[B]] := L.lhomWithConstantsMap (Set.inclusion hB₀B)
  let _ : L[[B₀]].Structure N := g.reduct N
  have _ : g.IsExpansionOn N := LHom.isExpansionOn_reduct g N
  have _ : g.IsExpansionOn M := by
    let _ : (LHom.constantsOnMap (Set.inclusion hB₀B)).IsExpansionOn M :=
      constantsOnMap_isExpansionOn rfl
    exact LHom.sumMap_isExpansionOn _ _ M
  exact ⟨fun σ hσ ↦ (g.realize_onSentence N σ).mp
    (N.is_model.realize_of_mem (g.onSentence σ) ((g.realize_onSentence M σ).mpr hσ))⟩

private noncomputable def chooseModel {L' : Language} {T : L'.Theory} {α : Type*}
    (q : T.CompleteType α) : T.ModelType :=
  Classical.choose (T.exists_modelType_is_realized_in q)

private noncomputable def chooseTuple {L' : Language} {T : L'.Theory} {α : Type*}
    (q : T.CompleteType α) : α → chooseModel q :=
  Classical.choose (Classical.choose_spec (T.exists_modelType_is_realized_in q))

private lemma typeOf_chooseTuple {L' : Language} {T : L'.Theory} {α : Type*}
    (q : T.CompleteType α) : T.typeOf (chooseTuple q) = q :=
  Classical.choose_spec (Classical.choose_spec (T.exists_modelType_is_realized_in q))

/-- Restriction of a complete type `q` over `B` in `M` to a subset `B₀ ⊆ B`. -/
noncomputable def restrictCompleteType {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {α : Type*} {B₀ B : Set M} (hB₀B : B₀ ⊆ B)
    (q : (L[[B]].completeTheory M).CompleteType α) :
    (L[[B₀]].completeTheory M).CompleteType α :=
  let _ : L[[B₀]].Structure (chooseModel q) :=
    (L.lhomWithConstantsMap (Set.inclusion hB₀B)).reduct (chooseModel q)
  have _ := reduct_models_completeTheory_inclusion hB₀B (chooseModel q)
  (L[[B₀]].completeTheory M).typeOf (chooseTuple q)

@[simp]
theorem formula_mem_restrictCompleteType_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} {B₀ B : Set M} (hB₀B : B₀ ⊆ B)
    (q : (L[[B]].completeTheory M).CompleteType α) (ψ : L[[B₀]].Formula α) :
    Formula.equivSentence ψ ∈ restrictCompleteType M hB₀B q ↔
      Formula.equivSentence ((L.lhomWithConstantsMap (Set.inclusion hB₀B)).onFormula ψ) ∈ q := by
  let g : L[[B₀]] →ᴸ L[[B]] := L.lhomWithConstantsMap (Set.inclusion hB₀B)
  dsimp only [restrictCompleteType]
  let _ : L[[B₀]].Structure (chooseModel q) := g.reduct (chooseModel q)
  have _ : g.IsExpansionOn (chooseModel q) := LHom.isExpansionOn_reduct g (chooseModel q)
  have _ := reduct_models_completeTheory_inclusion hB₀B (chooseModel q)
  rw [Theory.CompleteType.formula_mem_typeOf]
  conv_rhs => rw [← typeOf_chooseTuple q, Theory.CompleteType.formula_mem_typeOf]
  exact (g.realize_onFormula (M := chooseModel q) (v := chooseTuple q) ψ).symm

/-- Anti-monotonicity of `SURankGe` in the ordinal argument. -/
theorem SURankGe.anti_left {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    {α₀ β₀ : Ordinal.{uO}} {A : Set M} {p : (L[[A]].completeTheory M).CompleteType α}
    (hαβ : α₀ ≤ β₀) (hp : SURankGe M β₀ p) : SURankGe M α₀ p := by
  rw [suRankGe_iff] at hp ⊢; exact fun δ hδ ↦ hp δ (hδ.trans_le hαβ)

/-- Base-set restriction of `SURankGe`: if `q` over `B` has `SU(q) ≥ γ` and `B₀ ⊆ B`, then the
restricted complete type `q|_{B₀}` also has `SU(q|_{B₀}) ≥ γ`. -/
theorem SURankGe.restrict_base {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    {γ : Ordinal.{uO}} {B₀ B : Set M} (hB₀B : B₀ ⊆ B)
    {q : (L[[B]].completeTheory M).CompleteType α} (hq : SURankGe M γ q) :
    SURankGe M γ (restrictCompleteType M hB₀B q) := by
  rw [suRankGe_iff] at hq ⊢; intro β hβ
  obtain ⟨B₁, hBB₁, q₁, hfork, hsu₁⟩ := hq β hβ
  obtain ⟨hext, χ₁, hχ₁_mem, hχ₁_fork⟩ := isForkingTypeExtension_iff.mp hfork
  refine ⟨B₁, hB₀B.trans hBB₁, q₁, isForkingTypeExtension_iff.mpr ⟨fun ψ hψ ↦ ?_,
    ⟨χ₁, hχ₁_mem, hχ₁_fork.anti_base hB₀B⟩⟩, hsu₁⟩
  rw [formula_mem_restrictCompleteType_iff] at hψ
  have hcomp : (L.lhomWithConstantsMap (Set.inclusion hBB₁)).onFormula
      ((L.lhomWithConstantsMap (Set.inclusion hB₀B)).onFormula ψ) =
      (L.lhomWithConstantsMap (Set.inclusion (hB₀B.trans hBB₁))).onFormula ψ := by
    change ((L.lhomWithConstantsMap (Set.inclusion hBB₁)).onBoundedFormula ∘
      (L.lhomWithConstantsMap (Set.inclusion hB₀B)).onBoundedFormula) ψ = _
    rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_local]; rfl
  rw [← hcomp]; exact hext _ hψ

/-- **Fact 3.8** (`\label{SU-leq-RM}`, lower-bound form): in a $\kappa$-type-saturated structure
`M` (`ℵ₀ ≤ κ`), for any parameter set `A` with `#A < κ`, finite variable index `α`, complete type
`p ∈ S_α(A)`, and ordinal `γ`, `SURankGe M γ p` implies `p.OrdMorleyRankGeIn M A γ`. -/
theorem ordMorleyRankGeIn_of_suRankGe {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ) {α : Type*} [Finite α]
    {γ : Ordinal.{uO}} {A : Set M} (hA : #A < κ)
    {p : (L[[A]].completeTheory M).CompleteType α} (hp : SURankGe M γ p) :
    p.OrdMorleyRankGeIn M A γ := by
  induction γ using Ordinal.limitRecOn generalizing A with
  | zero => exact Theory.CompleteType.ordMorleyRankGeIn_zero p
  | add_one β ih =>
    classical
    obtain ⟨B, hAB, q, hfork, hsu⟩ := suRankGe_iff.mp hp β (Order.lt_add_one_iff.mpr le_rfl)
    obtain ⟨hext, χ, hχ_mem, hχ_fork⟩ := isForkingTypeExtension_iff.mp hfork
    let SB : Finset ↥B :=
      (BoundedFormula.constantsVarsEquiv χ).freeVarFinset.biUnion (Sum.elim ({·}) fun _ ↦ ∅)
    let C₀ : Set M := Subtype.val '' (SB : Set ↥B)
    let B₀ : Set M := A ∪ C₀
    have hAB₀ : A ⊆ B₀ := Set.subset_union_left
    have hB₀B : B₀ ⊆ B := Set.union_subset hAB (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    have : Finite ↥C₀ := ((SB.finite_toSet).image Subtype.val).to_subtype
    have hB₀_card : #B₀ < κ := (Cardinal.mk_union_le A C₀).trans_lt
      (Cardinal.add_lt_of_lt hκ hA ((Cardinal.lt_aleph0_of_finite ↥C₀).trans_le hκ))
    let idxB₀ : ↥(BoundedFormula.constantsVarsEquiv χ).freeVarFinset → ↥B₀ ⊕ α := fun z ↦
      match z with
      | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x.1, Or.inr ⟨x, Finset.mem_biUnion.mpr
          ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩, rfl⟩⟩
      | ⟨Sum.inr u, _⟩ => Sum.inr u
    let χ₀ : L[[B₀]].Formula α := BoundedFormula.constantsVarsEquiv.symm
      ((BoundedFormula.constantsVarsEquiv χ).restrictFreeVar idxB₀)
    have hχ₀_amb : ∀ a : α → M, χ₀.toAmbient.Realize a ↔ χ.toAmbient.Realize a := fun a ↦ by
      rw [Formula.realize_toAmbient, Formula.realize_toAmbient, Formula.Realize, Formula.Realize,
        ← BoundedFormula.realize_constantsVarsEquiv, ← BoundedFormula.realize_constantsVarsEquiv]
      dsimp only [χ₀]; rw [_root_.Equiv.apply_symm_apply]
      exact BoundedFormula.realize_restrictFreeVar (φ := BoundedFormula.constantsVarsEquiv χ)
        (f := idxB₀) (v := Sum.elim Subtype.val a) (xs := (default : Fin 0 → M))
        (Sum.elim Subtype.val a) fun z ↦ by rcases z with ⟨_ | _, _⟩ <;> rfl
    let q₀ := restrictCompleteType M hB₀B q
    have hχ₀_mem : Formula.equivSentence χ₀ ∈ q₀ := by
      rw [formula_mem_restrictCompleteType_iff]
      refine completeType_mem_of_imp_realize_finite q (fun a ha ↦ ?_) hχ_mem
      have ha' : χ₀.toAmbient.Realize a :=
        (hχ₀_amb a).mpr ((Formula.realize_toAmbient χ).mpr ha)
      rwa [← Formula.toAmbient_onFormula_inclusion hB₀B χ₀, Formula.realize_toAmbient] at ha'
    have hq₀_rm : q₀.OrdMorleyRankGeIn M B₀ β := ih hB₀_card (hsu.restrict_base hB₀B)
    rw [Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula]; intro θ hθ
    let θB₀ : L[[B₀]].Formula α := (L.lhomWithConstantsMap (Set.inclusion hAB₀)).onFormula θ
    have hθB₀_mem : Formula.equivSentence θB₀ ∈ q₀ := by
      rw [formula_mem_restrictCompleteType_iff]
      have hcomp : (L.lhomWithConstantsMap (Set.inclusion hB₀B)).onFormula θB₀ =
          (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula θ := by
        change ((L.lhomWithConstantsMap (Set.inclusion hB₀B)).onBoundedFormula ∘
          (L.lhomWithConstantsMap (Set.inclusion hAB₀)).onBoundedFormula) θ = _
        rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_local]; rfl
      rw [hcomp]; exact hext θ hθ
    have hinf_rm : ((θB₀ ⊓ χ₀).toAmbient).OrdMorleyRankGeIn M β :=
      (Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula.mp hq₀_rm) (θB₀ ⊓ χ₀)
        (completeType_inf_mem q₀ hθB₀_mem hχ₀_mem)
    rw [Formula.toAmbient_inf, Formula.toAmbient_onFormula_inclusion hAB₀ θ] at hinf_rm
    exact ordMorleyRankGeIn_succ_of_forksOver hM hκ hA θ
      (hχ_fork.of_imp fun a ha ↦ (hχ₀_amb a).mp ha) hinf_rm
  | limit γ hγ ih =>
    rw [Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula]; intro θ hθ
    rw [Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_limit_iff hγ]; intro β hβ
    exact Formula.ordMorleyRankGeIn_iff.mp
      ((Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula.mp
        (ih β hβ hA (hp.anti_left hβ.le))) θ hθ)

/-- `IsLambdaSaturated` variant of `ordMorleyRankGeIn_of_suRankGe`. -/
theorem ordMorleyRankGeIn_of_suRankGe_lambdaSaturated {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {κ : Cardinal.{w}} (hM : L.IsLambdaSaturated M κ) (hκ : ℵ₀ ≤ κ)
    {α : Type*} [Finite α] {γ : Ordinal.{uO}} {A : Set M} (hA : #A < κ)
    {p : (L[[A]].completeTheory M).CompleteType α} (hp : SURankGe M γ p) :
    p.OrdMorleyRankGeIn M A γ :=
  ordMorleyRankGeIn_of_suRankGe (.of_isLambdaSaturated hM) hκ hA hp

/-- **Fact 3.8** (`\label{SU-leq-RM}`, exact-rank inequality): if `SU(p) = α₀` and `RM(p) = β₀`
in a $\kappa$-saturated structure (`ℵ₀ ≤ κ`, `#A < κ`, `[Finite α]`), then `α₀ ≤ β₀`. -/
theorem suRank_le_ordMorleyRank {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ) {α : Type*} [Finite α]
    {A : Set M} (hA : #A < κ) {p : (L[[A]].completeTheory M).CompleteType α}
    {α₀ β₀ : Ordinal.{uO}} (hsu : HasSURank M p α₀) (hrm : HasTypeOrdMorleyRank M A p β₀) :
    α₀ ≤ β₀ := by
  by_contra hnot
  exact hrm.2 (ordMorleyRankGeIn_of_suRankGe hM hκ hA
    (hsu.1.anti_left (Order.add_one_le_of_lt (not_le.mp hnot))))

/-- Sandwich criterion for simultaneous exact SU-rank and ordinal Morley rank: if `SU(p) ≥ γ`
and `¬ RM(p) ≥ γ + 1` in a $\kappa$-saturated structure (`ℵ₀ ≤ κ`, `#A < κ`, `[Finite α]`),
then `SU(p) = γ` and `RM(p) = γ`. -/
theorem hasSURank_and_hasTypeOrdMorleyRank_of_bounds {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {κ : Cardinal.{w}} (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ)
    {α : Type*} [Finite α] {A : Set M} (hA : #A < κ)
    {p : (L[[A]].completeTheory M).CompleteType α} {γ : Ordinal.{uO}}
    (hsu : SURankGe M γ p) (hrm : ¬ p.OrdMorleyRankGeIn M A (γ + 1)) :
    HasSURank M p γ ∧ HasTypeOrdMorleyRank M A p γ :=
  ⟨⟨hsu, fun hsu_succ ↦ hrm (ordMorleyRankGeIn_of_suRankGe hM hκ hA hsu_succ)⟩,
   ⟨ordMorleyRankGeIn_of_suRankGe hM hκ hA hsu, hrm⟩⟩

/-! ## Section 2: Type Compactness, Minimal Formulas, and Elementary Transfer of `SURankGe` -/

/-- **Type-realization characterization of `Formula.OrdMorleyRankGeIn`**: in a nonempty
$\kappa$-type-saturated structure `M` (`ℵ₀ ≤ κ`, `#A < κ`, `[Finite α]`), an `L[[A]]`-formula `φ`
has ordinal Morley rank at least `γ` iff `φ` is realized in `M` by a tuple `b` whose complete type
over `A` has ordinal Morley rank at least `γ`. -/
theorem ordMorleyRankGeIn_iff_exists_type {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {κ : Cardinal.{w}} (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ)
    {A : Set M} (hA : #A < κ) {α : Type*} [Finite α]
    (φ : L[[A]].Formula α) (γ : Ordinal.{uO}) :
    (φ.toAmbient).OrdMorleyRankGeIn M γ ↔
      ∃ b : α → M, φ.Realize b ∧
        ((L[[A]].completeTheory M).typeOf b).OrdMorleyRankGeIn M A γ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨b, hb, htp⟩ ↦ ?_⟩
  · by_contra hno; classical
    let Φ : Set (L[[A]].Formula α) :=
      insert φ {χ | ∃ ψ : L[[A]].Formula α, ¬ (ψ.toAmbient).OrdMorleyRankGeIn M γ ∧ χ = ∼ψ}
    have hnot_fin : ¬ ∀ Δ : Finset (L[[A]].Formula α), (Δ : Set (L[[A]].Formula α)) ⊆ Φ →
        ∃ b : α → M, ∀ χ ∈ Δ, χ.Realize b := fun hfin ↦ by
      obtain ⟨b, hb⟩ := hM.realize_finite hκ hA hfin
      refine hno ⟨b, hb φ (Set.mem_insert φ _), ?_⟩
      rw [Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula]; intro ψ hψ
      rw [Theory.CompleteType.formula_mem_typeOf] at hψ
      by_contra hnot_γ
      exact (Formula.realize_not.mp (hb (∼ψ) (Set.mem_insert_of_mem φ ⟨ψ, hnot_γ, rfl⟩))) hψ
    push Not at hnot_fin; obtain ⟨Δ, hΔ_sub, hno_b⟩ := hnot_fin
    let Δ' : Finset (L[[A]].Formula α) := Δ.erase φ
    have hΔ'_prop : ∀ χ : ↥Δ',
        ∃ ψ : L[[A]].Formula α, ¬ (ψ.toAmbient).OrdMorleyRankGeIn M γ ∧ χ.1 = ∼ψ := by
      intro χ
      rcases Finset.mem_erase.mp χ.2 with ⟨hne, hmem⟩
      rcases hΔ_sub hmem with h_eq | hneg
      · exact absurd h_eq hne
      · exact hneg
    let pickΨ : ↥Δ' → L[[A]].Formula α := fun χ ↦ Classical.choose (hΔ'_prop χ)
    have himp : ∀ a : α → M, φ.toAmbient.Realize a →
        (Formula.iSup fun χ : ↥Δ' ↦ (pickΨ χ).toAmbient).Realize a := fun a ha ↦ by
      rw [Formula.realize_toAmbient] at ha; by_contra hnot_sup
      obtain ⟨χ, hχ_mem, hχ_not⟩ := hno_b a
      by_cases hχφ : χ = φ
      · exact hχ_not (hχφ ▸ ha)
      · let χ' : ↥Δ' := ⟨χ, Finset.mem_erase.mpr ⟨hχφ, hχ_mem⟩⟩
        have hspec := Classical.choose_spec (hΔ'_prop χ')
        change ¬ χ'.1.Realize a at hχ_not
        rw [hspec.2, Formula.realize_not] at hχ_not; push Not at hχ_not
        exact hnot_sup (Formula.realize_iSup.mpr
          ⟨χ', (Formula.realize_toAmbient (pickΨ χ')).mpr hχ_not⟩)
    have hsup := Formula.OrdMorleyRankGeIn.of_imp himp hφ
    rw [Formula.ordMorleyRankGeIn_iSup_iff] at hsup; obtain ⟨χ, hχ_rank⟩ := hsup
    exact (Classical.choose_spec (hΔ'_prop χ)).1 hχ_rank
  · exact (Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula.mp htp) φ
      (Theory.CompleteType.formula_mem_typeOf.mpr hb)

/-- **Maximum-type characterization of `Formula.HasOrdMorleyRankIn`**: in a nonempty
$\kappa$-type-saturated structure `M` (`ℵ₀ ≤ κ`, `#A < κ`, `[Finite α]`), `φ` has exact ordinal
Morley rank `γ` iff some realization of `φ` has complete type over `A` of exact rank `γ` and no
realization of `φ` has complete type over `A` of rank at least `γ + 1`. -/
theorem hasOrdMorleyRankIn_iff_exists_max_type {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {κ : Cardinal.{w}} (hM : L.IsTypeSaturated M κ) (hκ : ℵ₀ ≤ κ)
    {A : Set M} (hA : #A < κ) {α : Type*} [Finite α]
    (φ : L[[A]].Formula α) (γ : Ordinal.{uO}) :
    (φ.toAmbient).HasOrdMorleyRankIn M γ ↔
      (∃ b : α → M, φ.Realize b ∧
        HasTypeOrdMorleyRank M A ((L[[A]].completeTheory M).typeOf b) γ) ∧
      (∀ b : α → M, φ.Realize b →
        ¬ ((L[[A]].completeTheory M).typeOf b).OrdMorleyRankGeIn M A (γ + 1)) := by
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff,
    ordMorleyRankGeIn_iff_exists_type hM hκ hA φ γ,
    ordMorleyRankGeIn_iff_exists_type hM hκ hA φ (γ + 1)]
  refine ⟨fun ⟨⟨b, hb, hbγ⟩, hno_succ⟩ ↦ ?_, fun ⟨⟨b, hb, hb_exact⟩, hall⟩ ↦
    ⟨⟨b, hb, hb_exact.1⟩, fun ⟨b', hb', hsucc⟩ ↦ hall b' hb' hsucc⟩⟩
  have hall : ∀ b' : α → M, φ.Realize b' →
      ¬ ((L[[A]].completeTheory M).typeOf b').OrdMorleyRankGeIn M A (γ + 1) :=
    fun b' hb' hsucc ↦ hno_succ ⟨b', hb', hsucc⟩
  exact ⟨⟨b, hb, hbγ, hall b hb⟩, hall⟩

/-- **Minimal-formula witness for complete-type ordinal Morley rank**: if a complete type `p` over
`A` has exact ordinal Morley rank `γ`, there exists a formula `φ ∈ p` over `A` of exact ordinal
Morley rank `γ`. -/
theorem exists_minimal_formula_of_hasTypeOrdMorleyRank {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Set M} {α : Type*}
    {p : (L[[A]].completeTheory M).CompleteType α} {γ : Ordinal.{uO}}
    (hp : HasTypeOrdMorleyRank M A p γ) :
    ∃ φ : L[[A]].Formula α, Formula.equivSentence φ ∈ p ∧
      (φ.toAmbient).HasOrdMorleyRankIn M γ := by
  obtain ⟨φ, hφ_mem, hφ_not⟩ :=
    Theory.CompleteType.exists_mem_completeType_not_ordMorleyRankGeIn hp.2
  refine ⟨φ, hφ_mem, ?_⟩
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
  exact ⟨(Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula.mp hp.1) φ hφ_mem, hφ_not⟩

private lemma realize_lhomWithConstantsMap_formula_local {L : Language.{u, v}} {N : Type w'}
    [L.Structure N] {I : Type*} (g : I → N) {α : Type*}
    (φ : L[[I]].Formula α) (a : α → N) :
    ((L.lhomWithConstantsMap g).onFormula φ).Realize a ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv φ) (Sum.elim g a) := by
  let _ : (constantsOn I).Structure N := constantsOn.structure g
  let _ : (LHom.constantsOnMap g).IsExpansionOn N := constantsOnMap_isExpansionOn rfl
  let _ : (L.lhomWithConstantsMap g).IsExpansionOn N := LHom.sumMap_isExpansionOn _ _ N
  rw [LHom.realize_onFormula, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]; rfl

private lemma apply_equivSetImage_symm {M : Type w} {N : Type w'} {f : M → N}
    (hf : Function.Injective f) {A : Set M} (y : ↥(f '' A)) :
    f ((Equiv.Set.image f A hf).symm y).1 = y.1 := by
  obtain ⟨m, hm, hfm⟩ := y.2
  have hy : y = Equiv.Set.image f A hf ⟨m, hm⟩ := Subtype.ext hfm.symm
  rw [hy, _root_.Equiv.symm_apply_apply]; rfl

private lemma realize_elem_image_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {A : Set M} {α : Type*}
    (ψ : L[[f '' A]].Formula α) (v : α → M) :
    ψ.Realize (f ∘ v) ↔
      ((L.lhomWithConstantsMap (Equiv.Set.image f A f.injective).symm).onFormula ψ).Realize v := by
  let eA := Equiv.Set.image f A f.injective
  have hN : ψ.Realize (f ∘ v) ↔ Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
      (f ∘ Sum.elim (Subtype.val ∘ eA.symm) v) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
    refine Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)) ?_)
    ext (y | _)
    · exact (apply_equivSetImage_symm f.injective y).symm
    · rfl
  have hM : ((L.lhomWithConstantsMap eA.symm).onFormula ψ).Realize v ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
        (Sum.elim (Subtype.val ∘ eA.symm) v) := by
    rw [← Formula.realize_toAmbient]
    have hcomp : ((L.lhomWithConstantsMap eA.symm).onFormula ψ).toAmbient =
        (L.lhomWithConstantsMap (Subtype.val ∘ eA.symm)).onFormula ψ := by
      rw [Formula.toAmbient_def]
      change ((L.lhomWithConstantsMap Subtype.val).onBoundedFormula ∘
        (L.lhomWithConstantsMap eA.symm).onBoundedFormula) ψ = _
      rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_local]; rfl
    rw [hcomp, realize_lhomWithConstantsMap_formula_local]
  exact hN.trans ((f.map_formula _ _).trans hM.symm)

private lemma reduct_models_completeTheory_elem {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {A : Set M}
    (K : (L[[A]].completeTheory M).ModelType) :
    @Theory.Model L[[f '' A]] K
      ((L.lhomWithConstantsMap (Equiv.Set.image f A f.injective).symm).reduct K)
      (L[[f '' A]].completeTheory N) := by
  let g : L[[f '' A]] →ᴸ L[[A]] :=
    L.lhomWithConstantsMap (Equiv.Set.image f A f.injective).symm
  let _ : L[[f '' A]].Structure K := g.reduct K
  have _ : g.IsExpansionOn K := LHom.isExpansionOn_reduct g K
  refine ⟨fun σ hσ ↦ (g.realize_onSentence K σ).mp (K.is_model.realize_of_mem _ ?_)⟩
  rw [mem_completeTheory, Sentence.Realize] at hσ
  have hσ' : Formula.Realize σ (f ∘ (default : Empty → M)) := by
    rwa [Subsingleton.elim (f ∘ (default : Empty → M)) default]
  exact (realize_elem_image_iff f σ default).mp hσ'

/-- Pushforward of a complete type `p` over `A ⊆ M` along an elementary embedding `f : M ↪ₑ[L] N`
to a complete type over `f '' A ⊆ N`. -/
noncomputable def mapCompleteTypeElementary {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {A : Set M} {α : Type*}
    (p : (L[[A]].completeTheory M).CompleteType α) :
    (L[[f '' A]].completeTheory N).CompleteType α :=
  let _ : L[[f '' A]].Structure (chooseModel p) :=
    (L.lhomWithConstantsMap (Equiv.Set.image f A f.injective).symm).reduct (chooseModel p)
  have _ := reduct_models_completeTheory_elem f (chooseModel p)
  (L[[f '' A]].completeTheory N).typeOf (chooseTuple p)

@[simp]
theorem formula_mem_mapCompleteTypeElementary_iff {L : Language.{u, v}} {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {A : Set M} {α : Type*}
    (p : (L[[A]].completeTheory M).CompleteType α) (ψ : L[[f '' A]].Formula α) :
    Formula.equivSentence ψ ∈ mapCompleteTypeElementary f p ↔
      Formula.equivSentence
        ((L.lhomWithConstantsMap (Equiv.Set.image f A f.injective).symm).onFormula ψ) ∈ p := by
  let g : L[[f '' A]] →ᴸ L[[A]] :=
    L.lhomWithConstantsMap (Equiv.Set.image f A f.injective).symm
  dsimp only [mapCompleteTypeElementary]
  let _ : L[[f '' A]].Structure (chooseModel p) := g.reduct (chooseModel p)
  have _ : g.IsExpansionOn (chooseModel p) := LHom.isExpansionOn_reduct g (chooseModel p)
  have _ := reduct_models_completeTheory_elem f (chooseModel p)
  rw [Theory.CompleteType.formula_mem_typeOf]
  conv_rhs => rw [← typeOf_chooseTuple p, Theory.CompleteType.formula_mem_typeOf]
  exact (g.realize_onFormula (M := chooseModel p) (v := chooseTuple p) ψ).symm

/-- Agreement of `mapCompleteTypeElementary` with `Theory.typeOf` on realized tuples. -/
theorem mapCompleteTypeElementary_typeOf {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] (f : M ↪ₑ[L] N) (A : Set M)
    {α : Type*} (b : α → M) :
    mapCompleteTypeElementary f ((L[[A]].completeTheory M).typeOf b) =
      (L[[f '' A]].completeTheory N).typeOf (f ∘ b) := by
  refine SetLike.ext fun σ ↦ ?_
  let ψ : L[[f '' A]].Formula α := Formula.equivSentence.symm σ
  rw [(Formula.equivSentence.apply_symm_apply σ).symm, formula_mem_mapCompleteTypeElementary_iff,
    Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
  exact (realize_elem_image_iff f ψ b).symm

private lemma lhomWithConstantsMap_id_onFormula {L : Language.{u, v}} {I : Type*} {α : Type*}
    (φ : L[[I]].Formula α) : (L.lhomWithConstantsMap (id : I → I)).onFormula φ = φ := by
  have hid : L.lhomWithConstantsMap (id : I → I) = LHom.id L[[I]] := by
    ext (_ | _) (_ | c) <;> first | rfl | exact isEmptyElim c
  rw [hid]; exact congrFun LHom.id_onBoundedFormula φ

private lemma dividesOver_map_elementary {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {α : Type*} [Finite α] {β : Type*}
    {φ : L.Formula (α ⊕ β)} {A : Set M} {b : β → M} (hdiv : φ.DividesOver M A b) :
    φ.DividesOver N (f '' A) (f ∘ b) := by
  rcases Formula.dividesOver_iff.mp hdiv with ⟨k, hk2, seq, htp, hinc⟩
  refine Formula.dividesOver_iff.mpr ⟨k, hk2, fun i ↦ f ∘ seq i, fun i ↦ ?_, ?_⟩
  · rw [sameTupleTypeOver_iff]; intro ψ
    exact (realize_elem_image_iff f ψ (seq i)).trans
      ((sameTupleTypeOver_iff.mp (htp i) _).trans (realize_elem_image_iff f ψ b).symm)
  · rw [Formula.isKInconsistentIn_iff]; intro J hJ ⟨aN, haN⟩
    let η : L.Formula (↥J × β) := Formula.iExs α (Formula.iInf fun i : ↥J ↦
      Formula.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (i, j)) φ)
    have hN : η.Realize (f ∘ fun p : ↥J × β ↦ seq p.1.1 p.2) := Formula.realize_iExs.mpr
      ⟨aN, Formula.realize_iInf.mpr fun i ↦ Formula.realize_relabel.mpr <|
        Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)) |>.mpr (haN i.1 i.2)⟩
    obtain ⟨aM, haM⟩ := Formula.realize_iExs.mp ((f.map_formula η _).mp hN)
    rw [Formula.realize_iInf] at haM
    refine Formula.isKInconsistentIn_iff.mp hinc J hJ ⟨aM, fun i hi ↦ ?_⟩
    exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)) |>.mp
      (Formula.realize_relabel.mp (haM ⟨i, hi⟩))

private lemma forksOver_map_elementary {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {α : Type*} [Finite α]
    {A B : Set M} (χ : L[[B]].Formula α) (hfork : (χ.toAmbient).ForksOver A) :
    (((L.lhomWithConstantsMap (Equiv.Set.image f B f.injective)).onFormula χ).toAmbient).ForksOver
      (f '' A) := by
  rcases Formula.forksOver_iff.mp hfork with ⟨D, hD, hcov⟩
  let eB := Equiv.Set.image f B f.injective
  refine Formula.forksOver_iff.mpr ⟨D.map fun item ↦ ⟨item.1, item.2.1, f ∘ item.2.2⟩,
    fun item' hmem' ↦ ?_, fun aN haN ↦ ?_⟩
  · rcases List.mem_map.mp hmem' with ⟨item, hmem, rfl⟩
    exact dividesOver_map_elementary f (hD item hmem)
  · let P := Σ idx : Fin D.length, Fin (D[idx]).1
    let ξ : L.Formula ((↥B ⊕ P) ⊕ α) :=
      (Formula.relabel (Sum.map Sum.inl id) (BoundedFormula.constantsVarsEquiv χ)).imp
        (Formula.iSup fun idx : Fin D.length ↦
          Formula.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (Sum.inr ⟨idx, j⟩)) (D[idx]).2.1)
    let σ : L.Formula (↥B ⊕ P) := Formula.iAlls α ξ
    let uM : ↥B ⊕ P → M := Sum.elim Subtype.val fun p ↦ (D[p.1]).2.2 p.2
    have hM : σ.Realize uM := Formula.realize_iAlls.mpr fun aM ↦ by
      dsimp only [ξ]; rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_iSup]
      intro hχM
      have hχ_amb : χ.toAmbient.Realize aM := by
        rw [Formula.toAmbient_def, realize_lhomWithConstantsMap_formula_local]
        exact Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv χ))
          (by ext (_ | _) <;> rfl)) |>.mp hχM
      obtain ⟨item, hmem, hreal⟩ := hcov aM hχ_amb
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, hidx⟩, Formula.realize_relabel.mpr <|
        Eq.to_iff (congrArg (D[idx]).2.1.Realize (by ext (_ | _) <;> rfl)) |>.mpr hreal⟩
    have hNa := (Formula.realize_iAlls.mp ((f.map_formula σ uM).mpr hM)) aN
    dsimp only [ξ] at hNa; rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_iSup]
      at hNa
    have hcomp : ((L.lhomWithConstantsMap eB).onFormula χ).toAmbient =
        (L.lhomWithConstantsMap (fun b : ↥B ↦ f b.1)).onFormula χ := by
      rw [Formula.toAmbient_def]
      change ((L.lhomWithConstantsMap Subtype.val).onBoundedFormula ∘
        (L.lhomWithConstantsMap eB).onBoundedFormula) χ = _
      rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_local]; rfl
    rw [hcomp, realize_lhomWithConstantsMap_formula_local] at haN
    obtain ⟨idx, hidx_real⟩ := hNa (Eq.to_iff (congrArg (Formula.Realize
      (BoundedFormula.constantsVarsEquiv χ)) (by ext (_ | _) <;> rfl)) |>.mp haN)
    refine ⟨⟨(D[idx]).1, (D[idx]).2.1, f ∘ (D[idx]).2.2⟩,
      List.mem_map_of_mem (List.getElem_mem idx.2), ?_⟩
    exact Eq.to_iff (congrArg (D[idx]).2.1.Realize (by ext (_ | _) <;> rfl)) |>.mp
      (Formula.realize_relabel.mp hidx_real)

/-- **Upward elementary monotonicity of `SURankGe`**: if `f : M ↪ₑ[L] N` is an elementary
embedding and `α` is finite, then `SURankGe M γ p` implies
`SURankGe N γ (mapCompleteTypeElementary f p)`. -/
theorem SURankGe.mono_elementary {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {α : Type*} [Finite α]
    {γ : Ordinal.{uO}} {A : Set M} {p : (L[[A]].completeTheory M).CompleteType α}
    (hp : SURankGe M γ p) : SURankGe N γ (mapCompleteTypeElementary f p) := by
  induction γ using WellFounded.induction (wellFounded_lt (α := Ordinal.{uO})) generalizing A with
  | h γ ih =>
    rw [suRankGe_iff] at hp ⊢; intro β hβ
    obtain ⟨B, hAB, q, hfork, hsu⟩ := hp β hβ
    obtain ⟨hext, χ, hχ_mem, hχ_fork⟩ := isForkingTypeExtension_iff.mp hfork
    let hAB' : f '' A ⊆ f '' B := Set.image_mono hAB
    let eA := Equiv.Set.image f A f.injective
    let eB := Equiv.Set.image f B f.injective
    refine ⟨f '' B, hAB', mapCompleteTypeElementary f q,
      isForkingTypeExtension_iff.mpr ⟨fun ψ hψ ↦ ?_, ?_⟩, ih β hβ hsu⟩
    · rw [formula_mem_mapCompleteTypeElementary_iff] at hψ ⊢
      have hfn : eB.symm ∘ Set.inclusion hAB' = Set.inclusion hAB ∘ eA.symm := by
        ext y; apply f.injective
        change f (eB.symm ⟨y.1, hAB' y.2⟩).1 = f (eA.symm y).1
        rw [apply_equivSetImage_symm f.injective ⟨y.1, hAB' y.2⟩,
          apply_equivSetImage_symm f.injective y]
      have hcomp : (L.lhomWithConstantsMap eB.symm).onFormula
          ((L.lhomWithConstantsMap (Set.inclusion hAB')).onFormula ψ) =
          (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula
            ((L.lhomWithConstantsMap eA.symm).onFormula ψ) := by
        change ((L.lhomWithConstantsMap eB.symm).onBoundedFormula ∘
          (L.lhomWithConstantsMap (Set.inclusion hAB')).onBoundedFormula) ψ =
          ((L.lhomWithConstantsMap (Set.inclusion hAB)).onBoundedFormula ∘
            (L.lhomWithConstantsMap eA.symm).onBoundedFormula) ψ
        rw [← LHom.comp_onBoundedFormula, ← LHom.comp_onBoundedFormula,
          lhomWithConstantsMap_comp_local, lhomWithConstantsMap_comp_local, hfn]
      rw [hcomp]; exact hext _ hψ
    · refine ⟨(L.lhomWithConstantsMap eB).onFormula χ, ?_, forksOver_map_elementary f χ hχ_fork⟩
      rw [formula_mem_mapCompleteTypeElementary_iff]
      have hcomp : (L.lhomWithConstantsMap eB.symm).onFormula
          ((L.lhomWithConstantsMap eB).onFormula χ) = χ := by
        have h1 : (L.lhomWithConstantsMap eB.symm).onFormula
            ((L.lhomWithConstantsMap eB).onFormula χ) =
            (L.lhomWithConstantsMap (id : ↥B → ↥B)).onFormula χ := by
          change ((L.lhomWithConstantsMap eB.symm).onBoundedFormula ∘
            (L.lhomWithConstantsMap eB).onBoundedFormula) χ = _
          rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_local,
            show eB.symm ∘ eB = id from funext eB.symm_apply_apply]; rfl
        exact h1.trans (lhomWithConstantsMap_id_onFormula χ)
      rwa [hcomp]

/-- Realized-tuple form of `SURankGe.mono_elementary`. -/
theorem SURankGe.mono_elementary_typeOf {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] (f : M ↪ₑ[L] N) {α : Type*}
    [Finite α] {γ : Ordinal.{uO}} {A : Set M} {b : α → M}
    (hp : SURankGe M γ ((L[[A]].completeTheory M).typeOf b)) :
    SURankGe N γ ((L[[f '' A]].completeTheory N).typeOf (f ∘ b)) := by
  rw [← mapCompleteTypeElementary_typeOf f A b]
  exact hp.mono_elementary f

/-! ## Section 3: $\aleph_1$-Saturation of Non-Principal `ℕ`-Ultraproducts -/

/-- **$\aleph_1$-type-saturation of non-principal `ℕ`-ultraproducts in countable languages**:
for any language `L` with countably many function and relation symbols, family `V : ℕ → Type w` of
nonempty `L`-structures, and non-principal (`≤ Filter.cofinite`) ultrafilter `U` on `ℕ`, the
ultraproduct `(U : Filter ℕ).Product V` is `ℵ₁`-type-saturated. -/
theorem isTypeSaturated_ultraproduct_aleph1_of_cofinite {L : Language.{u, v}}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    (V : ℕ → Type w) [∀ k, L.Structure (V k)] [∀ k, Nonempty (V k)]
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    L.IsTypeSaturated ((U : Filter ℕ).Product V) (ℵ₁ : Cardinal.{w}) := by
  classical
  rw [isTypeSaturated_iff]; intro A hA Φ hfin
  let M := (U : Filter ℕ).Product V
  let mkU (z : ∀ k, V k) : M := (z : (U : Filter ℕ).Product V)
  rcases Φ.eq_empty_or_nonempty with rfl | hΦ_ne
  · exact ⟨Classical.arbitrary M, fun _ h ↦ False.elim h⟩
  have hA_le : #A ≤ ℵ₀ := by simpa [← Cardinal.succ_aleph0] using hA
  have : Countable ↥A := Cardinal.mk_le_aleph0_iff.mp hA_le
  have : Countable L.Symbols :=
    inferInstanceAs (Countable ((Σ n, L.Functions n) ⊕ (Σ n, L.Relations n)))
  obtain ⟨ψ, hψ_eq⟩ := (Set.to_countable Φ).exists_eq_range hΦ_ne
  let rep : ↥A → ∀ k, V k := fun a ↦ Quotient.out a.1
  let vec (y : ∀ k, V k) : ↥A ⊕ Unit → ∀ k, V k := Sum.elim rep (fun _ ↦ y)
  let φ : ℕ → L.Formula (↥A ⊕ Unit) := fun m ↦ BoundedFormula.constantsVarsEquiv (ψ m)
  have hφ_real : ∀ (m : ℕ) (y : ∀ k, V k), (ψ m).Realize (fun _ : Unit ↦ mkU y) ↔
      ∀ᶠ k in (U : Filter ℕ), (φ m).Realize (fun z : ↥A ⊕ Unit ↦ vec y z k) := by
    intro m y
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
    have hval : Sum.elim (fun a : ↥A ↦ (L.con a : M)) (fun _ : Unit ↦ mkU y) =
        fun z : ↥A ⊕ Unit ↦ (vec y z : (U : Filter ℕ).Product V) := by
      ext (a | _)
      · exact (Quotient.out_eq a.1).symm
      · rfl
    rw [hval]; exact Ultraproduct.realize_formula_cast (u := U) (φ m) (vec y)
  let P (n k : ℕ) : Prop :=
    n ≤ k ∧ ∃ v : V k, ∀ j ≤ n, (φ j).Realize (Sum.elim (fun a ↦ rep a k) (fun _ ↦ v))
  have hP_mem : ∀ n : ℕ, {k : ℕ | P n k} ∈ (U : Filter ℕ) := fun n ↦ by
    have hcof : {k : ℕ | n ≤ k} ∈ (U : Filter ℕ) := hU <| Filter.mem_cofinite.mpr <| by
      convert Set.finite_Iio n using 1; ext k; simp
    let Δ : Finset (L[[A]].Formula Unit) := (Finset.range (n + 1)).image ψ
    have hΔ_sub : (Δ : Set (L[[A]].Formula Unit)) ⊆ Φ := fun χ hχ ↦ by
      rcases Finset.mem_image.mp hχ with ⟨j, -, rfl⟩; exact hψ_eq ▸ Set.mem_range_self j
    obtain ⟨d₀, hd₀⟩ := hfin Δ hΔ_sub
    let y₀ : ∀ k, V k := Quotient.out d₀
    have hd₀_eq : mkU y₀ = d₀ := Quotient.out_eq d₀
    let θ : L.Formula ↥A := Formula.iExs Unit (Formula.iInf fun j : Fin (n + 1) ↦ φ j.1)
    have hθ_M : θ.Realize (fun a : ↥A ↦ (rep a : (U : Filter ℕ).Product V)) := by
      rw [Formula.realize_iExs]
      refine ⟨fun _ ↦ mkU y₀, Formula.realize_iInf.mpr fun j ↦ ?_⟩
      have hj := hd₀ (ψ j.1) (Finset.mem_image_of_mem ψ (Finset.mem_range.mpr j.2))
      rw [← hd₀_eq, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
        ← Formula.Realize] at hj
      refine Eq.to_iff (congrArg (φ j.1).Realize ?_) |>.mp hj
      ext (a | _)
      · exact (Quotient.out_eq a.1).symm
      · rfl
    have hθ_U : ∀ᶠ k in (U : Filter ℕ), θ.Realize (fun a : ↥A ↦ rep a k) :=
      (Ultraproduct.realize_formula_cast (u := U) θ rep).mp hθ_M
    refine Filter.mem_of_superset (Filter.inter_mem hcof hθ_U) fun k ⟨hnk, hkθ⟩ ↦ ⟨hnk, ?_⟩
    obtain ⟨v, hv⟩ := Formula.realize_iExs.mp hkθ
    rw [Formula.realize_iInf] at hv
    exact ⟨v (), fun j hj ↦ Eq.to_iff (congrArg (φ j).Realize (by ext (_ | _) <;> rfl)) |>.mp
      (hv ⟨j, Nat.lt_succ_of_le hj⟩)⟩
  let good (k : ℕ) : Finset ℕ := (Finset.range (k + 1)).filter fun n ↦ P n k
  let x : ∀ k, V k := fun k ↦
    if h : (good k).Nonempty then
      Classical.choose ((Finset.mem_filter.mp (Finset.max'_mem (good k) h)).2).2
    else Classical.arbitrary (V k)
  refine ⟨mkU x, fun χ hχ ↦ ?_⟩
  rw [hψ_eq] at hχ; rcases hχ with ⟨m, rfl⟩; rw [hφ_real m x]
  refine Filter.Eventually.mono (hP_mem m) fun k hPmk ↦ ?_
  have hm_good : m ∈ good k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hPmk.1), hPmk⟩
  have hne : (good k).Nonempty := ⟨m, hm_good⟩
  have hx_eq : x k =
      Classical.choose ((Finset.mem_filter.mp (Finset.max'_mem (good k) hne)).2).2 := by
    dsimp only [x]; split_ifs; rfl
  have hspec := Classical.choose_spec
    ((Finset.mem_filter.mp (Finset.max'_mem (good k) hne)).2).2 m
    (Finset.le_max' (good k) m hm_good)
  refine Eq.to_iff (congrArg (φ m).Realize ?_) |>.mp hspec
  ext (_ | _)
  · rfl
  · exact hx_eq.symm

/-- `IsLambdaSaturated` counterpart of `isTypeSaturated_ultraproduct_aleph1_of_cofinite`. -/
theorem isLambdaSaturated_ultraproduct_aleph1_of_cofinite {L : Language.{u, v}}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    (V : ℕ → Type w) [∀ k, L.Structure (V k)] [∀ k, Nonempty (V k)]
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    L.IsLambdaSaturated ((U : Filter ℕ).Product V) (ℵ₁ : Cardinal.{w}) :=
  isLambdaSaturated_iff_isTypeSaturated.mpr
    (isTypeSaturated_ultraproduct_aleph1_of_cofinite V U hU)

private lemma countable_graph_functions : Countable (Σ n, Language.graph.Functions n) :=
  have : IsEmpty (Σ n, Language.graph.Functions n) := ⟨fun ⟨_, f⟩ ↦ Empty.elim f⟩
  inferInstance

private lemma countable_graph_relations : Countable (Σ n, Language.graph.Relations n) :=
  Function.Surjective.countable
    (f := fun _ : Unit ↦ (⟨2, Language.graphRel.adj⟩ : Σ n, Language.graph.Relations n))
    fun ⟨_, .adj⟩ ↦ ⟨(), rfl⟩

/-- Countability of `distLang` function symbols (empty). -/
instance instCountableDistLangFunctions : Countable (Σ n, distLang.Functions n) :=
  have : IsEmpty (Σ n, distLang.Functions n) := ⟨fun ⟨_, f⟩ ↦ Empty.elim f⟩
  inferInstance

/-- Countability of `distLang` relation symbols $\{D_k : k < \omega\}$. -/
instance instCountableDistLangRelations : Countable (Σ n, distLang.Relations n) :=
  Function.Surjective.countable
    (f := fun k : ℕ ↦ (⟨2, DistRel.dist k⟩ : Σ n, distLang.Relations n))
    fun ⟨_, .dist k⟩ ↦ ⟨k, rfl⟩

/-- $\aleph_1$-type-saturation of any non-principal `ℕ`-ultraproduct of nonempty
`Language.graph`-structures. -/
theorem isTypeSaturated_ultraproduct_graph_aleph1_of_cofinite
    (V : ℕ → Type w) [∀ k, Language.graph.Structure (V k)] [∀ k, Nonempty (V k)]
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    Language.graph.IsTypeSaturated ((U : Filter ℕ).Product V) (ℵ₁ : Cardinal.{w}) := by
  have _ := countable_graph_functions; have _ := countable_graph_relations
  exact isTypeSaturated_ultraproduct_aleph1_of_cofinite V U hU

/-- $\aleph_1$-$\lambda$-saturation of any non-principal `ℕ`-ultraproduct of nonempty
`Language.graph`-structures. -/
theorem isLambdaSaturated_ultraproduct_graph_aleph1_of_cofinite
    (V : ℕ → Type w) [∀ k, Language.graph.Structure (V k)] [∀ k, Nonempty (V k)]
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    Language.graph.IsLambdaSaturated ((U : Filter ℕ).Product V) (ℵ₁ : Cardinal.{w}) :=
  isLambdaSaturated_iff_isTypeSaturated.mpr
    (isTypeSaturated_ultraproduct_graph_aleph1_of_cofinite V U hU)

/-- $\aleph_1$-type-saturation of any non-principal `ℕ`-ultraproduct of nonempty
`distLang`-structures. -/
theorem isTypeSaturated_ultraproduct_distLang_aleph1_of_cofinite
    (V : ℕ → Type w) [∀ k, distLang.Structure (V k)] [∀ k, Nonempty (V k)]
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    distLang.IsTypeSaturated ((U : Filter ℕ).Product V) (ℵ₁ : Cardinal.{w}) :=
  isTypeSaturated_ultraproduct_aleph1_of_cofinite V U hU

/-- $\aleph_1$-$\lambda$-saturation of any non-principal `ℕ`-ultraproduct of nonempty
`distLang`-structures. -/
theorem isLambdaSaturated_ultraproduct_distLang_aleph1_of_cofinite
    (V : ℕ → Type w) [∀ k, distLang.Structure (V k)] [∀ k, Nonempty (V k)]
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    distLang.IsLambdaSaturated ((U : Filter ℕ).Product V) (ℵ₁ : Cardinal.{w}) :=
  isLambdaSaturated_iff_isTypeSaturated.mpr
    (isTypeSaturated_ultraproduct_distLang_aleph1_of_cofinite V U hU)

/-! ## Section 4: Lexicographic Leading-Monomial and Hessenberg Ordinal Arithmetic -/

@[simp]
theorem monomialPairDeg_apply (s : Fin 2 →₀ ℕ) :
    monomialPairDeg s = toLex (s 0, s 1) := by
  rw [← toLex_ofLex (monomialPairDeg s), ofLex_monomialPairDeg]

theorem monomialPairDeg_zero : monomialPairDeg 0 = toLex (0, 0) := by simp

theorem monomialPairDeg_add (s t : Fin 2 →₀ ℕ) :
    monomialPairDeg (s + t) = toLex (s 0 + t 0, s 1 + t 1) := by simp

@[simp]
theorem leadingPairDeg_zero : leadingPairDeg 0 = (0, 0) := by rw [leadingPairDeg_def]; simp

@[simp]
theorem leadingCoeffLex_zero : leadingCoeffLex 0 = 0 := by rw [leadingCoeffLex_def]; simp

@[simp]
theorem leadingMonomialLex_zero : leadingMonomialLex 0 = 0 := by
  rw [leadingMonomialLex_def, leadingCoeffLex_zero, MvPolynomial.monomial_zero]

theorem monomialPairDeg_leadingExpLex_eq (p : MvPolynomial (Fin 2) ℤ) :
    monomialPairDeg (leadingExpLex p) = toLex (leadingPairDeg p) := by
  rw [monomialPairDeg_apply, leadingExpLex_zero, leadingExpLex_one, Prod.mk.eta]

/-- For `p ≠ 0`, `leadingExpLex p` belongs to `p.support`. -/
theorem leadingExpLex_mem_support {p : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0) :
    leadingExpLex p ∈ p.support := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := p.support.exists_mem_eq_sup' hne monomialPairDeg
  have hdeg : leadingPairDeg p = ofLex (monomialPairDeg s₀) := by
    rw [leadingPairDeg_def]; split_ifs; rw [hs₀_eq]
  have hexp : leadingExpLex p = s₀ := monomialPairDeg_injective
    (by rw [monomialPairDeg_leadingExpLex_eq, hdeg, toLex_ofLex])
  exact hexp ▸ hs₀_mem

/-- For `p ≠ 0`, the lexicographic leading coefficient `leadingCoeffLex p` is nonzero. -/
theorem leadingCoeffLex_ne_zero {p : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0) :
    leadingCoeffLex p ≠ 0 := by
  rw [leadingCoeffLex_def]
  exact MvPolynomial.mem_support_iff.mp (leadingExpLex_mem_support hp)

/-- Every monomial in `p.support` has pair-degree `≤ toLex (leadingPairDeg p)`. -/
theorem monomialPairDeg_le_leadingPairDeg {p : MvPolynomial (Fin 2) ℤ} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ p.support) : monomialPairDeg s ≤ toLex (leadingPairDeg p) := by
  have hne : p.support.Nonempty := ⟨s, hs⟩
  rw [leadingPairDeg_def]; split_ifs; rw [toLex_ofLex]
  exact Finset.le_sup' monomialPairDeg hs

/-- Every non-leading monomial in `p.support` has pair-degree `< toLex (leadingPairDeg p)`. -/
theorem monomialPairDeg_lt_of_ne_leadingExpLex {p : MvPolynomial (Fin 2) ℤ} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ p.support) (hne : s ≠ leadingExpLex p) :
    monomialPairDeg s < toLex (leadingPairDeg p) :=
  lt_of_le_of_ne (monomialPairDeg_le_leadingPairDeg hs) fun heq ↦
    hne (monomialPairDeg_injective (heq.trans (monomialPairDeg_leadingExpLex_eq p).symm))

/-- Characterization of `leadingPairDeg p = (m, n)` for `p ≠ 0`. -/
theorem leadingPairDeg_eq_iff {p : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0) {m n : ℕ} :
    leadingPairDeg p = (m, n) ↔
      Finsupp.equivFunOnFinite.symm ![m, n] ∈ p.support ∧
        ∀ s ∈ p.support, toLex (s 0, s 1) ≤ toLex (m, n) := by
  let e : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m, n]
  have he0 : e 0 = m := rfl
  have he1 : e 1 = n := rfl
  refine ⟨fun h ↦ ?_, fun ⟨he_mem, hall⟩ ↦ ?_⟩
  · have hexp : leadingExpLex p = e := by ext i; fin_cases i <;> simp [h, e]
    exact ⟨by change e ∈ p.support; rw [← hexp]; exact leadingExpLex_mem_support hp,
      fun s hs ↦ by simpa [h] using monomialPairDeg_le_leadingPairDeg hs⟩
  · have h1 : toLex (m, n) ≤ toLex (leadingPairDeg p) := by
      simpa [he0, he1] using monomialPairDeg_le_leadingPairDeg he_mem
    have h2 : toLex (leadingPairDeg p) ≤ toLex (m, n) := by
      simpa [Prod.mk.eta] using hall (leadingExpLex p) (leadingExpLex_mem_support hp)
    exact toLex.injective (le_antisymm h2 h1)

private lemma leadingPairDeg_and_leadingCoeffLex_of_coeff {p : MvPolynomial (Fin 2) ℤ}
    {m n : ℕ} {c : ℤ} (hc_eq : p.coeff (Finsupp.equivFunOnFinite.symm ![m, n]) = c)
    (hc_ne : c ≠ 0) (hub : ∀ s ∈ p.support, toLex (s 0, s 1) ≤ toLex (m, n)) :
    p ≠ 0 ∧ leadingPairDeg p = (m, n) ∧ leadingCoeffLex p = c := by
  let e : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m, n]
  have he_mem : e ∈ p.support := MvPolynomial.mem_support_iff.mpr (hc_eq ▸ hc_ne)
  have hp : p ≠ 0 := MvPolynomial.support_nonempty.mp ⟨e, he_mem⟩
  have hdeg : leadingPairDeg p = (m, n) := (leadingPairDeg_eq_iff hp).mpr ⟨he_mem, hub⟩
  have hexp : leadingExpLex p = e := by ext i; fin_cases i <;> simp [hdeg, e]
  exact ⟨hp, hdeg, by rw [leadingCoeffLex_def, hexp, hc_eq]⟩

private lemma mem_support_add_or {p q : MvPolynomial (Fin 2) ℤ} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (p + q).support) : s ∈ p.support ∨ s ∈ q.support := by
  rw [MvPolynomial.mem_support_iff] at hs
  by_contra h; rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff] at h
  push Not at h; simp [h.1, h.2] at hs

private lemma mem_support_sub_or {p q : MvPolynomial (Fin 2) ℤ} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (p - q).support) : s ∈ p.support ∨ s ∈ q.support := by
  rw [MvPolynomial.mem_support_iff] at hs
  by_contra h; rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff] at h
  push Not at h; simp [h.1, h.2] at hs

private lemma equivFun_symm_zero_zero :
    Finsupp.equivFunOnFinite.symm ![(0 : ℕ), 0] = (0 : Fin 2 →₀ ℕ) := by
  ext i; fin_cases i <;> simp

private lemma equivFun_symm_one_zero :
    Finsupp.equivFunOnFinite.symm ![(1 : ℕ), 0] = Finsupp.single (0 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp

private lemma equivFun_symm_zero_one :
    Finsupp.equivFunOnFinite.symm ![(0 : ℕ), 1] = Finsupp.single (1 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp

/-- Leading pair-degree and leading coefficient of a nonzero constant polynomial `C c`. -/
theorem leadingPairDeg_C {c : ℤ} (hc : c ≠ 0) :
    leadingPairDeg (MvPolynomial.C c) = (0, 0) ∧ leadingCoeffLex (MvPolynomial.C c) = c := by
  have h := leadingPairDeg_and_leadingCoeffLex_of_coeff (p := MvPolynomial.C c) (m := 0) (n := 0)
    (c := c) (by rw [equivFun_symm_zero_zero, MvPolynomial.coeff_C]; simp) hc fun s hs ↦ by
      have hs0 : s = 0 := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hs
        by_contra hne; exact hs (ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hne)
      simp [hs0]
  exact ⟨h.2.1, h.2.2⟩

/-- Leading pair-degree `(1, 0)` and leading coefficient `1` of $t_1 = X_0$. -/
theorem leadingPairDeg_X_zero :
    leadingPairDeg (MvPolynomial.X 0) = (1, 0) ∧ leadingCoeffLex (MvPolynomial.X 0) = 1 := by
  have h := leadingPairDeg_and_leadingCoeffLex_of_coeff (p := MvPolynomial.X 0) (m := 1) (n := 0)
    (c := 1) (by simp [equivFun_symm_one_zero, MvPolynomial.coeff_X]) one_ne_zero fun s hs ↦ by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hs; subst hs; simp
  exact ⟨h.2.1, h.2.2⟩

/-- Leading pair-degree `(0, 1)` and leading coefficient `1` of $t_2 = X_1$. -/
theorem leadingPairDeg_X_one :
    leadingPairDeg (MvPolynomial.X 1) = (0, 1) ∧ leadingCoeffLex (MvPolynomial.X 1) = 1 := by
  have h := leadingPairDeg_and_leadingCoeffLex_of_coeff (p := MvPolynomial.X 1) (m := 0) (n := 1)
    (c := 1) (by simp [equivFun_symm_zero_one, MvPolynomial.coeff_X]) one_ne_zero fun s hs ↦ by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hs; subst hs; simp
  exact ⟨h.2.1, h.2.2⟩

private lemma prod_lex_add_le_add {a₁ b₁ m₁ n₁ a₂ b₂ m₂ n₂ : ℕ}
    (h₁ : toLex (a₁, b₁) ≤ toLex (m₁, n₁)) (h₂ : toLex (a₂, b₂) ≤ toLex (m₂, n₂)) :
    toLex (a₁ + a₂, b₁ + b₂) ≤ toLex (m₁ + m₂, n₁ + n₂) := by
  simp only [Prod.Lex.le_iff, ofLex_toLex] at h₁ h₂ ⊢; omega

private lemma prod_lex_eq_of_add_eq {a₁ b₁ m₁ n₁ a₂ b₂ m₂ n₂ : ℕ}
    (h₁ : toLex (a₁, b₁) ≤ toLex (m₁, n₁)) (h₂ : toLex (a₂, b₂) ≤ toLex (m₂, n₂))
    (heq0 : a₁ + a₂ = m₁ + m₂) (heq1 : b₁ + b₂ = n₁ + n₂) :
    (a₁, b₁) = (m₁, n₁) ∧ (a₂, b₂) = (m₂, n₂) := by
  simp only [Prod.Lex.le_iff, ofLex_toLex] at h₁ h₂
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

/-- **Product law for `leadingPairDeg` and `leadingCoeffLex`**: for `p ≠ 0` and `q ≠ 0` in
$\mathbb{Z}[t_1, t_2]$, `p * q ≠ 0`, the leading pair-degree adds coordinatewise, and the leading
coefficient multiplies. -/
theorem leadingPairDeg_mul {p q : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 ∧
      leadingPairDeg (p * q) =
        ((leadingPairDeg p).1 + (leadingPairDeg q).1,
         (leadingPairDeg p).2 + (leadingPairDeg q).2) ∧
      leadingCoeffLex (p * q) = leadingCoeffLex p * leadingCoeffLex q := by
  obtain ⟨m₁, n₁, hdp⟩ : ∃ m₁ n₁, leadingPairDeg p = (m₁, n₁) := ⟨_, _, Prod.mk.eta.symm⟩
  obtain ⟨m₂, n₂, hdq⟩ : ∃ m₂ n₂, leadingPairDeg q = (m₂, n₂) := ⟨_, _, Prod.mk.eta.symm⟩
  obtain ⟨u, hu⟩ : ∃ u, leadingExpLex p = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, leadingExpLex q = v := ⟨_, rfl⟩
  obtain ⟨cp, hcp⟩ : ∃ cp, leadingCoeffLex p = cp := ⟨_, rfl⟩
  obtain ⟨cq, hcq⟩ : ∃ cq, leadingCoeffLex q = cq := ⟨_, rfl⟩
  have hu0 : u 0 = m₁ := by rw [← hu, leadingExpLex_zero, hdp]
  have hu1 : u 1 = n₁ := by rw [← hu, leadingExpLex_one, hdp]
  have hv0 : v 0 = m₂ := by rw [← hv, leadingExpLex_zero, hdq]
  have hv1 : v 1 = n₂ := by rw [← hv, leadingExpLex_one, hdq]
  have hcp_eq : p.coeff u = cp := by rw [← hcp, ← hu, leadingCoeffLex_def]
  have hcq_eq : q.coeff v = cq := by rw [← hcq, ← hv, leadingCoeffLex_def]
  have hcp_ne : cp ≠ 0 := hcp ▸ leadingCoeffLex_ne_zero hp
  have hcq_ne : cq ≠ 0 := hcq ▸ leadingCoeffLex_ne_zero hq
  have hp_ub : ∀ s ∈ p.support, toLex (s 0, s 1) ≤ toLex (m₁, n₁) := fun s hs ↦ by
    have := monomialPairDeg_le_leadingPairDeg hs; rwa [monomialPairDeg_apply, hdp] at this
  have hq_ub : ∀ s ∈ q.support, toLex (s 0, s 1) ≤ toLex (m₂, n₂) := fun s hs ↦ by
    have := monomialPairDeg_le_leadingPairDeg hs; rwa [monomialPairDeg_apply, hdq] at this
  rw [hdp, hdq, hcp, hcq]; dsimp only
  have huv_eq : Finsupp.equivFunOnFinite.symm ![m₁ + m₂, n₁ + n₂] = u + v := by
    ext i; fin_cases i <;> simp [hu0, hu1, hv0, hv1]
  have hcoeff : (p * q).coeff (Finsupp.equivFunOnFinite.symm ![m₁ + m₂, n₁ + n₂]) = cp * cq := by
    rw [huv_eq, MvPolynomial.coeff_mul, Finset.sum_eq_single (u, v)]
    · rw [hcp_eq, hcq_eq]
    · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
      by_cases hmem : x.1 ∈ p.support ∧ x.2 ∈ q.support
      · have h0 : x.1 0 + x.2 0 = m₁ + m₂ := by
          simpa [hu0, hv0] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
        have h1 : x.1 1 + x.2 1 = n₁ + n₂ := by
          simpa [hu1, hv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
        obtain ⟨hx1, hx2⟩ := prod_lex_eq_of_add_eq (hp_ub _ hmem.1) (hq_ub _ hmem.2) h0 h1
        have heq1 : x.1 = u := by
          ext i; fin_cases i
          · exact (Prod.mk.inj hx1).1.trans hu0.symm
          · exact (Prod.mk.inj hx1).2.trans hu1.symm
        have heq2 : x.2 = v := by
          ext i; fin_cases i
          · exact (Prod.mk.inj hx2).1.trans hv0.symm
          · exact (Prod.mk.inj hx2).2.trans hv1.symm
        exact absurd (Prod.ext heq1 heq2) hne
      · rw [not_and_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hmem
        push Not at hmem; rcases hmem with h0 | h0 <;> simp [h0]
    · intro hnot; rw [Finset.mem_antidiagonal] at hnot; exact absurd rfl hnot
  refine leadingPairDeg_and_leadingCoeffLex_of_coeff hcoeff (mul_ne_zero hcp_ne hcq_ne)
    fun w hw ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hw
  obtain ⟨x, hx_anti, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [Finset.mem_antidiagonal] at hx_anti
  have hw0 : w 0 = x.1 0 + x.2 0 := by rw [← hx_anti]; rfl
  have hw1 : w 1 = x.1 1 + x.2 1 := by rw [← hx_anti]; rfl
  rw [hw0, hw1]
  exact prod_lex_add_le_add (hp_ub _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx_ne)))
    (hq_ub _ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hx_ne)))

private lemma leadingPairDeg_X_one_sub_C (c : ℤ) :
    (MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
      leadingPairDeg (MvPolynomial.X 1 - MvPolynomial.C c) = (0, 1) ∧
      leadingCoeffLex (MvPolynomial.X 1 - MvPolynomial.C c) = 1 := by
  have he_ne_zero : Finsupp.single (1 : Fin 2) 1 ≠ 0 := fun h ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
  have hsub : (MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℤ).coeff
      (Finsupp.single (1 : Fin 2) 1) =
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single (1 : Fin 2) 1) -
        (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single (1 : Fin 2) 1) := by
    simp
  refine leadingPairDeg_and_leadingCoeffLex_of_coeff (m := 0) (n := 1) (c := 1) ?_ one_ne_zero ?_
  · rw [equivFun_symm_zero_one, hsub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
      ite_eq_right_iff.mpr fun h0 : 0 = Finsupp.single 1 1 ↦ absurd h0.symm he_ne_zero]; simp
  · intro s hs
    rcases mem_support_sub_or hs with hsX | hsC
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hsX; subst hsX; simp
    · have hs0 : s = 0 := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hsC
        by_contra hne; exact hsC (ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hne)
      subst hs0; simp [Prod.Lex.le_iff]

private lemma leadingPairDeg_X_one_sub_one_pow (k : ℕ) :
    (MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ) ^ k ≠ 0 ∧
      leadingPairDeg ((MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ) ^ k) = (0, k) ∧
      leadingCoeffLex ((MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ) ^ k) = 1 := by
  have hbase : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 1 - MvPolynomial.C 1 := by simp
  induction k with
  | zero =>
    have h1 := leadingPairDeg_C (c := 1) one_ne_zero
    simpa using (⟨one_ne_zero, h1.1, h1.2⟩ :
      (1 : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧ leadingPairDeg 1 = (0, 0) ∧ leadingCoeffLex 1 = 1)
  | succ k ih =>
    rw [pow_succ]
    obtain ⟨h1_ne, h1_deg, h1_lc⟩ := leadingPairDeg_X_one_sub_C 1
    rw [← hbase] at h1_ne h1_deg h1_lc
    obtain ⟨hm_ne, hm_deg, hm_lc⟩ := leadingPairDeg_mul ih.1 h1_ne
    exact ⟨hm_ne, by rw [hm_deg, ih.2.1, h1_deg]; simp, by rw [hm_lc, ih.2.2, h1_lc, mul_one]⟩

/-- Leading pair-degree `(0, ℓ)` and leading coefficient `1` of the avoided-branch sphere counting
polynomial $(t_2 - d_0)(t_2 - 1)^{\ell - 1}$ for `1 ≤ ℓ`. -/
theorem leadingPairDeg_avoidBranchPoly (d₀ : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let p : MvPolynomial (Fin 2) ℤ :=
      (MvPolynomial.X 1 - MvPolynomial.C d₀) * (MvPolynomial.X 1 - 1) ^ (ℓ - 1)
    p ≠ 0 ∧ leadingPairDeg p = (0, ℓ) ∧ leadingCoeffLex p = 1 := by
  dsimp only
  obtain ⟨h1_ne, h1_deg, h1_lc⟩ := leadingPairDeg_X_one_sub_C d₀
  obtain ⟨h2_ne, h2_deg, h2_lc⟩ := leadingPairDeg_X_one_sub_one_pow (ℓ - 1)
  obtain ⟨hm_ne, hm_deg, hm_lc⟩ := leadingPairDeg_mul h1_ne h2_ne
  refine ⟨hm_ne, ?_, by rw [hm_lc, h1_lc, h2_lc, mul_one]⟩
  rw [hm_deg, h1_deg, h2_deg]
  exact Prod.ext (by simp) (by simp; omega)

/-- Leading pair-degree `(1, 0)` and leading coefficient `1` of $t_1 - q(t_2)$ whenever `q` has
degree `0` in $t_1$ (`∀ s ∈ q.support, s 0 = 0`). -/
theorem leadingPairDeg_X_zero_sub_of_degreeOf_zero_eq_zero {q : MvPolynomial (Fin 2) ℤ}
    (hq : ∀ s ∈ q.support, s 0 = 0) :
    MvPolynomial.X 0 - q ≠ 0 ∧
      leadingPairDeg (MvPolynomial.X 0 - q) = (1, 0) ∧
      leadingCoeffLex (MvPolynomial.X 0 - q) = 1 := by
  have hq_coeff : q.coeff (Finsupp.single (0 : Fin 2) 1) = 0 := by
    by_contra hne; have h0 := hq _ (MvPolynomial.mem_support_iff.mpr hne); simp at h0
  refine leadingPairDeg_and_leadingCoeffLex_of_coeff (m := 1) (n := 0) (c := 1)
    (by simp [equivFun_symm_one_zero, hq_coeff]) one_ne_zero fun s hs ↦ ?_
  rcases mem_support_sub_or hs with hsX | hsq
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hsX; subst hsX; simp
  · have hs0 := hq s hsq; simp only [Prod.Lex.le_iff, ofLex_toLex]; omega

private lemma leadingPairDeg_add_of_lt {p q : MvPolynomial (Fin 2) ℤ}
    (hq : 0 < leadingCoeffLex q) (hlt : toLex (leadingPairDeg p) < toLex (leadingPairDeg q)) :
    leadingPairDeg (p + q) = leadingPairDeg q ∧
      leadingCoeffLex (p + q) = leadingCoeffLex q := by
  have hp_coeff : p.coeff (leadingExpLex q) = 0 := by
    by_contra hne
    have hle := monomialPairDeg_le_leadingPairDeg (MvPolynomial.mem_support_iff.mpr hne)
    rw [monomialPairDeg_leadingExpLex_eq] at hle; exact not_lt_of_ge hle hlt
  have hexp_eq : Finsupp.equivFunOnFinite.symm ![(leadingPairDeg q).1, (leadingPairDeg q).2] =
      leadingExpLex q := by
    ext i; fin_cases i
    · exact (leadingExpLex_zero q).symm
    · exact (leadingExpLex_one q).symm
  have hres := leadingPairDeg_and_leadingCoeffLex_of_coeff (p := p + q)
    (m := (leadingPairDeg q).1) (n := (leadingPairDeg q).2) (c := leadingCoeffLex q)
    (by simp [hexp_eq, hp_coeff, leadingCoeffLex_def]) hq.ne' fun s hs ↦ by
      rw [Prod.mk.eta]
      rcases mem_support_add_or hs with hsp | hsq
      · have := (monomialPairDeg_le_leadingPairDeg hsp).trans hlt.le
        rwa [monomialPairDeg_apply] at this
      · have := monomialPairDeg_le_leadingPairDeg hsq
        rwa [monomialPairDeg_apply] at this
  exact ⟨by rw [hres.2.1, Prod.mk.eta], hres.2.2⟩

private lemma leadingPairDeg_add_of_leadingCoeffLex_pos {p q : MvPolynomial (Fin 2) ℤ}
    (hp : 0 < leadingCoeffLex p) (hq : 0 < leadingCoeffLex q) :
    0 < leadingCoeffLex (p + q) ∧
      toLex (leadingPairDeg (p + q)) =
        max (toLex (leadingPairDeg p)) (toLex (leadingPairDeg q)) := by
  rcases lt_trichotomy (toLex (leadingPairDeg p)) (toLex (leadingPairDeg q)) with hlt | heq | hgt
  · obtain ⟨hdeg, hlc⟩ := leadingPairDeg_add_of_lt hq hlt
    exact ⟨hlc ▸ hq, by rw [hdeg, max_eq_right hlt.le]⟩
  · have hexp_pq : leadingExpLex p = leadingExpLex q := monomialPairDeg_injective
      ((monomialPairDeg_leadingExpLex_eq p).trans
        (heq.trans (monomialPairDeg_leadingExpLex_eq q).symm))
    have hexp_eq : Finsupp.equivFunOnFinite.symm ![(leadingPairDeg p).1, (leadingPairDeg p).2] =
        leadingExpLex p := by
      ext i; fin_cases i
      · exact (leadingExpLex_zero p).symm
      · exact (leadingExpLex_one p).symm
    have hpos : 0 < leadingCoeffLex p + leadingCoeffLex q := add_pos hp hq
    have hres := leadingPairDeg_and_leadingCoeffLex_of_coeff (p := p + q)
      (m := (leadingPairDeg p).1) (n := (leadingPairDeg p).2)
      (c := leadingCoeffLex p + leadingCoeffLex q)
      (by simp [hexp_eq, hexp_pq, leadingCoeffLex_def]) hpos.ne' fun s hs ↦ by
        rw [Prod.mk.eta]
        rcases mem_support_add_or hs with hsp | hsq
        · have := monomialPairDeg_le_leadingPairDeg hsp
          rwa [monomialPairDeg_apply] at this
        · have := monomialPairDeg_le_leadingPairDeg hsq
          rwa [monomialPairDeg_apply, ← heq] at this
    exact ⟨hres.2.2 ▸ hpos, by rw [hres.2.1, Prod.mk.eta, ← heq, max_self]⟩
  · obtain ⟨hdeg, hlc⟩ := leadingPairDeg_add_of_lt hp hgt
    rw [add_comm q p] at hdeg hlc
    exact ⟨hlc ▸ hp, by rw [hdeg, max_eq_left hgt.le]⟩

/-- **Positive-sum law for `leadingPairDeg` and `leadingCoeffLex`**: a nonempty finite sum of
polynomials with strictly positive leading coefficients has strictly positive leading coefficient
and leading pair-degree equal to the maximum of the summands' leading pair-degrees. -/
theorem leadingPairDeg_sum_of_leadingCoeffLex_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → MvPolynomial (Fin 2) ℤ) (hf : ∀ i ∈ s, 0 < leadingCoeffLex (f i)) :
    0 < leadingCoeffLex (∑ i ∈ s, f i) ∧
      toLex (leadingPairDeg (∑ i ∈ s, f i)) =
        s.sup' hs (fun i ↦ toLex (leadingPairDeg (f i))) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [hf a (Finset.mem_singleton_self a)]
  | cons a t hat ht ih =>
    obtain ⟨hsum_pos, hsum_deg⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sup'_cons ht]
    obtain ⟨hadd_pos, hadd_deg⟩ :=
      leadingPairDeg_add_of_leadingCoeffLex_pos (hf a (Finset.mem_cons_self a t)) hsum_pos
    exact ⟨hadd_pos, by rw [hadd_deg, hsum_deg]⟩

/-- Hessenberg ordinal encoding $(m, n) \mapsto (\omega \cdot m) \oplus n$ of a pair-degree
`d : ℕ × ℕ`. -/
noncomputable def pairDegToOrdinal (d : ℕ × ℕ) : Ordinal.{0} :=
  Ordinal.nadd (ω * (d.1 : Ordinal.{0})) (d.2 : Ordinal.{0})

/-- Unfolding lemma for `pairDegToOrdinal`. -/
theorem pairDegToOrdinal_def (d : ℕ × ℕ) :
    pairDegToOrdinal d = Ordinal.nadd (ω * (d.1 : Ordinal.{0})) (d.2 : Ordinal.{0}) := by rfl

@[simp]
theorem pairDegToOrdinal_apply (m n : ℕ) :
    pairDegToOrdinal (m, n) = Ordinal.nadd (ω * (m : Ordinal.{0})) (n : Ordinal.{0}) := by rfl

/-- Agreement of `pairDegToOrdinal (m, n)` with standard ordinal addition `ω * m + n`. -/
theorem pairDegToOrdinal_eq_add (d : ℕ × ℕ) :
    pairDegToOrdinal d = ω * (d.1 : Ordinal.{0}) + (d.2 : Ordinal.{0}) := by
  rw [pairDegToOrdinal_def, Ordinal.nadd_natCast]

/-- Strict monotonicity of `pairDegToOrdinal` from the lexicographic order `ℕ ×ₗ ℕ` to `Ordinal`. -/
theorem strictMono_pairDegToOrdinal :
    StrictMono (fun x : ℕ ×ₗ ℕ ↦ pairDegToOrdinal (ofLex x)) := by
  intro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ hxy
  change pairDegToOrdinal (m₁, n₁) < pairDegToOrdinal (m₂, n₂)
  rw [pairDegToOrdinal_eq_add, pairDegToOrdinal_eq_add]; dsimp only
  rcases Prod.Lex.lt_iff.mp hxy with hm | ⟨rfl, hn⟩
  · have hlt1 : ω * (m₁ : Ordinal.{0}) + (n₁ : Ordinal.{0}) < ω * (m₁ : Ordinal.{0}) + ω :=
      add_lt_add_right (Ordinal.natCast_lt_omega0 n₁) _
    have hmul : ω * (m₁ : Ordinal.{0}) + ω = ω * ((m₁ + 1 : ℕ) : Ordinal.{0}) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact (hlt1.trans_le (hmul ▸ mul_le_mul_right (Nat.cast_le.mpr hm) ω)).trans_le le_self_add
  · exact add_lt_add_right (Nat.cast_lt.mpr hn) _

@[simp]
theorem pairDegToOrdinal_le_iff {d₁ d₂ : ℕ × ℕ} :
    pairDegToOrdinal d₁ ≤ pairDegToOrdinal d₂ ↔ toLex d₁ ≤ toLex d₂ :=
  strictMono_pairDegToOrdinal.le_iff_le

@[simp]
theorem pairDegToOrdinal_lt_iff {d₁ d₂ : ℕ × ℕ} :
    pairDegToOrdinal d₁ < pairDegToOrdinal d₂ ↔ toLex d₁ < toLex d₂ :=
  strictMono_pairDegToOrdinal.lt_iff_lt

theorem pairDegToOrdinal_max (d₁ d₂ : ℕ × ℕ) :
    max (pairDegToOrdinal d₁) (pairDegToOrdinal d₂) =
      pairDegToOrdinal (ofLex (max (toLex d₁) (toLex d₂))) := by
  rcases le_total (toLex d₁) (toLex d₂) with h | h
  · rw [max_eq_right h, ofLex_toLex, max_eq_right (pairDegToOrdinal_le_iff.mpr h)]
  · rw [max_eq_left h, ofLex_toLex, max_eq_left (pairDegToOrdinal_le_iff.mpr h)]

theorem pairDegToOrdinal_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ × ℕ) :
    s.sup' hs (fun i ↦ pairDegToOrdinal (f i)) =
      pairDegToOrdinal (ofLex (s.sup' hs (fun i ↦ toLex (f i)))) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, ih]
    exact pairDegToOrdinal_max (f a) (ofLex (t.sup' ht (fun i ↦ toLex (f i))))

/-- **Hessenberg additivity of `pairDegToOrdinal`**: coordinatewise addition of pair-degrees maps
to the Hessenberg natural sum `Ordinal.nadd`. -/
theorem pairDegToOrdinal_add (m₁ m₂ n₁ n₂ : ℕ) :
    pairDegToOrdinal (m₁ + m₂, n₁ + n₂) =
      Ordinal.nadd (pairDegToOrdinal (m₁, n₁)) (pairDegToOrdinal (m₂, n₂)) := by
  have hω : ∀ k : ℕ, ω * (k : Ordinal.{0}) = ω ^ (1 : Ordinal.{0}) * (k : Ordinal.{0}) :=
    fun k ↦ by rw [Ordinal.opow_one]
  have hn : ∀ k : ℕ, (k : Ordinal.{0}) = ω ^ (0 : Ordinal.{0}) * (k : Ordinal.{0}) :=
    fun k ↦ by rw [Ordinal.opow_zero, one_mul]
  rw [pairDegToOrdinal_apply, pairDegToOrdinal_apply, pairDegToOrdinal_apply,
    Ordinal.nadd_assoc, ← Ordinal.nadd_assoc (n₁ : Ordinal.{0}),
    Ordinal.nadd_comm (n₁ : Ordinal.{0}) (ω * (m₂ : Ordinal.{0})),
    Ordinal.nadd_assoc, ← Ordinal.nadd_assoc,
    hω m₁, hω m₂, Ordinal.nadd_omega0_opow_mul_natCast 1 m₁ m₂, ← hω (m₁ + m₂),
    hn n₁, hn n₂, Ordinal.nadd_omega0_opow_mul_natCast 0 n₁ n₂, ← hn (n₁ + n₂)]

end Papers.arxiv_2309_00991
